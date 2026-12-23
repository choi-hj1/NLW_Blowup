module

public import NLW.Acoustic.SeedTaperResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residual of the inward potential plus a layer potential

Section 4.2, (4.10). This file computes, for a smooth function of the null height whose restriction
to the graphs is `ε⁴ R̂₀ H`, its null, time and rotation derivatives on the graphs. They are used in
`SeedTaperModel` for the residual of the model equation.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A}

/-- The height of the graphs. -/
@[expose] def SeedTaperGraph.height (g : SeedTaperGraph C) (k : K) (q : Lift) : ℝ :=
  1 + A.eps (A.base k) ^ 2 * g.rise k q

/-- The graph point over a point of the layer coordinates. -/
@[expose] def SeedTaperGraph.map (g : SeedTaperGraph C) (k : K) : Lift → Lift :=
  seedTaperGraphMap (g.height k)

namespace SeedTaperCoeff

theorem twist_mul {F G : K → Lift → ℝ} (hF : A.Good F) (hG : A.Good G) (a : Plane) {k : K}
    {q : Lift} (hq : q ∈ A.dom k) : C.twist a (fun k q ↦ F k q * G k q) k q =
      C.twist a F k q * G k q + F k q * A.rot a G k q := by
  simp only [twist, SeedTaperAtlas.rot_mul hF.reg hG.reg a hq]
  ring

theorem vel_good (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    {H : K → Lift → ℝ} (hH : A.Good H) : A.Good (C.vel H) :=
  ((SeedTaperAtlas.Good.const A 2).mul (C.speed_one_good.inv (by norm_num) hd)).mul
    ((C.rate_good.mul hH).add hH.dirR)

end SeedTaperCoeff

namespace SeedTaperGraph

variable (g : SeedTaperGraph C)

theorem height_good : A.Good g.height :=
  (SeedTaperAtlas.Good.const A 1).add ((SeedTaperAtlas.Good.eps_pow A 2).mul g.rise_good)

theorem dir_height (d : Lift) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    fderiv ℝ (g.height k) q d = A.eps (A.base k) ^ 2 * seedTaperDir d g.rise k q := by
  have h1 := seedTaperDir_add (W := A.toSeedTaperWindow) (SeedTaperAtlas.Good.const A 1).reg
    ((SeedTaperAtlas.Good.eps_pow A 2).mul g.rise_good).reg d hq
  rw [seedTaperDir_const (fun _ ↦ 1), zero_add,
    seedTaperDir_const_mul g.rise_good.reg (fun k ↦ A.eps (A.base k) ^ 2) d hq] at h1
  exact h1

theorem height_differentiableAt {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    DifferentiableAt ℝ (g.height k) q := g.height_good.reg.differentiableAt hq

/-- A smooth function of the null height, whose restriction to the graphs is the layer potential `ε⁴
R̂₀ H` (Section 4.2). -/
structure Extends (H Q : K → Lift → ℝ) : Prop where
  smooth : ∀ k, ∀ q ∈ A.dom k, ContDiffAt ℝ ∞ (Q k) (g.map k q)
  trace : ∀ k, ∀ q ∈ A.dom k, Q k (g.map k q) = A.eps (A.base k) ^ 4 * (C.root k q * H k q)

variable {g} {H Q : K → Lift → ℝ}

theorem eventually_trace {S F : K → Lift → ℝ} (h : ∀ k, ∀ q ∈ A.dom k, F k (g.map k q) = S k q)
    {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    S k =ᶠ[𝓝 q] F k ∘ seedTaperGraphMap (g.height k) := by
  filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp
  exact (h k p hp).symm

section Parts

variable (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
  (hH : A.Good H) (hQ : g.Extends H Q)
include hd hH hQ

/-- The velocity of the layer (Section 4.2). -/
theorem Extends.null_eq {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    fderiv ℝ (Q k) (g.map k q) seedTaperNull =
      -A.eps (A.base k) ^ 2 / 2 * (C.root k q * C.vel H k q) := by
  have hUH := C.root_good.mul hH
  have h1 := seedTaper_fderiv_comp_graph_radial (g.height_differentiableAt hq)
    ((hQ.smooth k q hq).differentiableAt (by simp)) (eventually_trace hQ.trace hq)
  have h2 := seedTaperDir_const_mul hUH.reg (fun k ↦ A.eps (A.base k) ^ 4) seedTaperNull hq
  rw [SeedTaperCoeff.dir_null_root_mul hH hq] at h2
  have h3 := g.dir_height seedTaperNull hq
  rw [g.speed_eq k q hq] at h3
  have h4 : A.eps (A.base k) ^ 4 * (C.root k q * (C.rate k q * H k q +
      seedTaperDir seedTaperNull H k q)) = A.eps (A.base k) ^ 2 *
        -(1 + A.eps (A.base k) * C.speed k q) * fderiv ℝ (Q k) (g.map k q) seedTaperNull :=
    (h2.symm.trans h1).trans (congrArg (· * _) h3)
  have he := A.eps_pos (A.base k)
  have hd0 : 1 + A.eps (A.base k) * C.speed k q ≠ 0 := by
    have := hd k q hq
    intro h0
    rw [h0] at this
    norm_num at this
  unfold SeedTaperCoeff.vel
  generalize fderiv ℝ (Q k) (g.map k q) seedTaperNull = X at h4 ⊢
  generalize 1 + A.eps (A.base k) * C.speed k q = D at h4 hd0 ⊢
  have h5 : A.eps (A.base k) ^ 2 * D ≠ 0 := mul_ne_zero (pow_ne_zero 2 he.ne') hd0
  apply mul_left_cancel₀ h5
  have h6 : A.eps (A.base k) ^ 2 * D * (-A.eps (A.base k) ^ 2 / 2 * (C.root k q * (2 * D⁻¹ *
      (C.rate k q * H k q + seedTaperDir seedTaperNull H k q)))) =
        -(A.eps (A.base k) ^ 4 * (C.root k q * (C.rate k q * H k q +
          seedTaperDir seedTaperNull H k q))) * (D * D⁻¹) := by ring
  rw [h6, mul_inv_cancel₀ hd0, h4]
  ring

omit hd hH in
private theorem null_smooth {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    ContDiffAt ℝ ∞ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) :=
  ((hQ.smooth k q hq).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The second null derivative of the layer. -/
theorem Extends.null_null_eq {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) seedTaperNull =
      C.root k q * (C.rate k q * C.vel H k q + seedTaperDir seedTaperNull (C.vel H) k q) /
        (2 * (1 + A.eps (A.base k) * C.speed k q)) := by
  have hf := SeedTaperCoeff.vel_good hd hH
  have hUf := C.root_good.mul hf
  have h1 := seedTaper_fderiv_comp_graph_radial (g.height_differentiableAt hq)
    ((null_smooth hQ hq).differentiableAt (by simp))
    (eventually_trace (S := fun k q ↦ -A.eps (A.base k) ^ 2 / 2 * (C.root k q * C.vel H k q))
      (F := fun k p ↦ fderiv ℝ (Q k) p seedTaperNull)
      (fun k q hq ↦ Extends.null_eq hd hH hQ hq) hq)
  have h2 := seedTaperDir_const_mul hUf.reg (fun k ↦ -A.eps (A.base k) ^ 2 / 2) seedTaperNull hq
  rw [SeedTaperCoeff.dir_null_root_mul hf hq] at h2
  have h3 := g.dir_height seedTaperNull hq
  rw [g.speed_eq k q hq] at h3
  have h4 := (h2.symm.trans h1).trans (congrArg (· * _) h3)
  have he := A.eps_pos (A.base k)
  have hd0 : 0 < 1 + A.eps (A.base k) * C.speed k q := by linarith only [hd k q hq]
  rw [eq_div_iff (by positivity)]
  have h5 : A.eps (A.base k) ^ 2 ≠ 0 := pow_ne_zero 2 he.ne'
  apply mul_left_cancel₀ h5
  change -A.eps (A.base k) ^ 2 / 2 * (C.root k q * (C.rate k q * C.vel H k q +
    seedTaperDir seedTaperNull (C.vel H) k q)) = A.eps (A.base k) ^ 2 *
      -(1 + A.eps (A.base k) * C.speed k q) *
        fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) seedTaperNull at h4
  linear_combination 2 * h4

/-- The time derivative of the layer velocity at fixed null height. -/
theorem Extends.time_null_eq {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) (seedTaperTimeDir A.time) =
      -A.eps (A.base k) ^ 2 / 2 * (C.root k q * seedTaperDir (seedTaperTimeDir A.time)
          (C.vel H) k q) -
        A.eps (A.base k) ^ 2 * seedTaperDir (seedTaperTimeDir A.time) g.rise k q *
          fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) seedTaperNull := by
  have hf := SeedTaperCoeff.vel_good hd hH
  have hUf := C.root_good.mul hf
  have h1 := seedTaper_fderiv_comp_graph (g.height_differentiableAt hq)
    ((null_smooth hQ hq).differentiableAt (by simp))
    (eventually_trace (S := fun k q ↦ -A.eps (A.base k) ^ 2 / 2 * (C.root k q * C.vel H k q))
      (F := fun k p ↦ fderiv ℝ (Q k) p seedTaperNull)
      (fun k q hq ↦ Extends.null_eq hd hH hQ hq) hq) (seedTaperTimeDir A.time)
  have h2 := seedTaperDir_const_mul hUf.reg (fun k ↦ -A.eps (A.base k) ^ 2 / 2)
    (seedTaperTimeDir A.time) hq
  rw [SeedTaperCoeff.dir_time_root_mul hf hq] at h2
  rw [g.dir_height _ hq] at h1
  have h3 : seedTaperTangent (seedTaperTimeDir A.time) = seedTaperTimeDir A.time := rfl
  rw [h3] at h1
  have h4 := h2.symm.trans h1
  change _ = _ * fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) seedTaperNull +
    fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) (seedTaperTimeDir A.time) at h4
  linarith only [h4]

/-- A scaled rotation of the layer at fixed null height. -/
theorem Extends.rot_eq (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a Q k (g.map k q) = A.eps (A.base k) ^ 4 * (C.root k q *
      (C.twist a H k q + 1 / 2 * (C.vel H k q * C.transport a k q))) := by
  have hUH := C.root_good.mul hH
  have h1 := SeedTaperAtlas.rot_comp_graph (A := A) (B := g.height)
    (S := fun k q ↦ A.eps (A.base k) ^ 4 * (C.root k q * H k q)) (g.height_differentiableAt hq)
    ((hQ.smooth k q hq).differentiableAt (by simp)) (eventually_trace hQ.trace hq) a
  have h2 := SeedTaperAtlas.rot_const_mul hUH.reg (fun k ↦ A.eps (A.base k) ^ 4) a hq
  rw [SeedTaperCoeff.rot_root_mul hH a k hq] at h2
  have h3 : A.rot a g.height k q = A.eps (A.base k) ^ 2 * C.transport a k q := by
    rw [g.transport_eq a k q hq]
    exact g.dir_height _ hq
  have h4 := Extends.null_eq hd hH hQ hq
  rw [h2, h3] at h1
  refine h1.trans ?_
  change _ - _ * fderiv ℝ (Q k) (g.map k q) seedTaperNull = _
  rw [h4]
  ring

end Parts

end SeedTaperGraph

end NLW
