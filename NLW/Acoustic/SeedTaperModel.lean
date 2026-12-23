module

public import NLW.Acoustic.SeedTaperIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The model residual of a layer potential

Section 4.2, (4.10): the conclusion of the computation on the graphs. Given a `SeedTaperGraph`, `1/2
≤ 1 + ε speed`, `H` in the algebra and an extension of `ε⁴ R̂₀ H` off the graphs, the residual of
the inward potential plus this layer potential equals the residual of the inward potential minus `ε²
R̂₀ / (d_B R (R - ε² u))` times the residual of the layer equation, at points where `R` and `R - ε²
u` do not vanish.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} {g : SeedTaperGraph C}
  {H Q : K → Lift → ℝ}

namespace SeedTaperGraph

/-- The squares of the scaled rotations of the layer at fixed null height. -/
theorem Extends.rot_rot_eq
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hH : A.Good H)
    (hQ : g.Extends H Q) (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (A.rot a Q) k (g.map k q) = A.eps (A.base k) ^ 4 *
      (C.root k q * C.twist a (C.twist a H) k q +
        C.root k q * (C.transport a k q * C.twist a (C.vel H) k q) +
        1 / 2 * (C.root k q * C.vel H k q) * A.rot a (C.transport a) k q +
        C.transport a k q ^ 2 * fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q)
          seedTaperNull) := by
  have hf := SeedTaperCoeff.vel_good hd hH
  have hUf := C.root_good.mul hf
  have ht := C.transport_good a
  have hF : A.Good fun k q ↦ C.twist a H k q + 1 / 2 * (C.vel H k q * C.transport a k q) :=
    (SeedTaperCoeff.twist_good hH a).add
      ((SeedTaperAtlas.Good.const A (1 / 2)).mul (hf.mul ht))
  have hS := C.root_good.mul hF
  have hdisk {q : Lift} (hq : q ∈ A.dom k) : (g.map k q).1.2 ∈ A.disk k := hq.1.2
  have h1 := SeedTaperAtlas.rot_comp_graph (A := A) (B := g.height) (F := A.rot a Q)
    (S := fun k q ↦ A.eps (A.base k) ^ 4 * (C.root k q *
      (C.twist a H k q + 1 / 2 * (C.vel H k q * C.transport a k q))))
    (g.height_differentiableAt hq)
    ((SeedTaperAtlas.contDiffAt_rot (hQ.smooth k q hq) (hdisk hq) a).differentiableAt (by simp))
    (eventually_trace (fun k q hq ↦ Extends.rot_eq hd hH hQ a hq) hq) a
  have h2 := SeedTaperAtlas.rot_const_mul hS.reg (fun k ↦ A.eps (A.base k) ^ 4) a hq
  rw [SeedTaperCoeff.rot_root_mul hF a k hq] at h2
  have h3 : A.rot a g.height k q = A.eps (A.base k) ^ 2 * C.transport a k q := by
    rw [g.transport_eq a k q hq]
    exact g.dir_height _ hq
  have h4 : C.twist a (fun k q ↦ C.twist a H k q + 1 / 2 * (C.vel H k q * C.transport a k q)) k q =
      C.twist a (C.twist a H) k q + 1 / 2 * (C.twist a (C.vel H) k q * C.transport a k q +
        C.vel H k q * A.rot a (C.transport a) k q) := by
    have h5 := SeedTaperCoeff.twist_add_mul (C := C) (SeedTaperCoeff.twist_good (C := C) hH a)
      ((SeedTaperAtlas.Good.const A (1 / 2)).mul (hf.mul ht)) 0 a k hq
    simp only [pow_zero, one_mul] at h5
    rw [h5]
    refine congrArg (C.twist a (C.twist a H) k q + ·) ?_
    have h6 := SeedTaperAtlas.rot_const_mul (hf.mul ht).reg (fun _ ↦ (1 / 2 : ℝ)) a hq
    have h7 := SeedTaperCoeff.twist_mul (C := C) hf ht a hq
    simp only [SeedTaperCoeff.twist] at h7 ⊢
    rw [h6]
    linear_combination 1 / 2 * h7
  have h5 := SeedTaperAtlas.fderiv_rot_null (A := A) (F := Q) (hQ.smooth k q hq) (hdisk hq) a
  have h6 := SeedTaperAtlas.rot_comp_graph (A := A) (B := g.height)
    (F := fun k p ↦ fderiv ℝ (Q k) p seedTaperNull)
    (S := fun k q ↦ -A.eps (A.base k) ^ 2 / 2 * (C.root k q * C.vel H k q))
    (g.height_differentiableAt hq)
    (((hQ.smooth k q hq).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const |>.differentiableAt (by simp))
    (eventually_trace (S := fun k q ↦ -A.eps (A.base k) ^ 2 / 2 * (C.root k q * C.vel H k q))
      (F := fun k p ↦ fderiv ℝ (Q k) p seedTaperNull)
      (fun k q hq ↦ Extends.null_eq hd hH hQ hq) hq) a
  have h7 := SeedTaperAtlas.rot_const_mul hUf.reg (fun k ↦ -A.eps (A.base k) ^ 2 / 2) a hq
  rw [SeedTaperCoeff.rot_root_mul hf a k hq] at h7
  rw [h7, h3] at h6
  rw [h2, h3] at h1
  beta_reduce at h1
  rw [h4] at h1
  refine h1.trans ?_
  change _ - _ * fderiv ℝ (A.rot a Q k) (g.map k q) ((1, 0), 0) = _
  rw [h5]
  change _ - _ * A.rot a (fun k p ↦ fderiv ℝ (Q k) p seedTaperNull) k (g.map k q) = _
  change A.rot a (fun k p ↦ fderiv ℝ (Q k) p seedTaperNull) k (g.map k q) = _ -
    _ * fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) seedTaperNull at h6
  rw [h6]
  ring

private theorem model_add {L : ι → ℝ} {G Q : K → Lift → ℝ} {k : K} {p : Lift}
    (hG : ContDiffAt ℝ ∞ (G k) p) (hQ : ContDiffAt ℝ ∞ (Q k) p) (hp : p.1.2 ∈ A.disk k) :
    A.model L (fun k p ↦ G k p + Q k p) k p =
      (fderiv ℝ (fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull) p (seedTaperTimeDir A.time) +
          2 * fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) p (seedTaperTimeDir A.time)) /
            A.eps (A.base k) +
        (p.1.1 - 1 / (2 * fderiv ℝ (G k) p seedTaperNull + 2 * fderiv ℝ (Q k) p seedTaperNull)) *
          (fderiv ℝ (fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull) p seedTaperNull +
            2 * fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) p seedTaperNull) +
        1 / (2 * A.eps (A.base k) ^ 2) * (1 / 2 * ∑ a, A.rot a (A.rot a G) k p +
          1 / 2 * ∑ a, A.rot a (A.rot a Q) k p) + 2 * L (A.base k) := by
  have hev : ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 (G k) p' ∧ ContDiffAt ℝ 2 (Q k) p' :=
    ((hG.of_le (by simp)).eventually (by simp)).and ((hQ.of_le (by simp)).eventually (by simp))
  have hR : (fun p' ↦ 2 * fderiv ℝ (fun p ↦ G k p + Q k p) p' seedTaperNull) =ᶠ[𝓝 p]
      fun p' ↦ 2 * fderiv ℝ (G k) p' seedTaperNull + 2 * fderiv ℝ (Q k) p' seedTaperNull := by
    filter_upwards [hev] with p' hp'
    have h1 := DFunLike.congr_fun (fderiv_fun_add (hp'.1.differentiableAt (by simp))
      (hp'.2.differentiableAt (by simp))) seedTaperNull
    rw [h1]
    exact mul_add _ _ _
  have hGn : DifferentiableAt ℝ (fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull) p :=
    (contDiffAt_const.mul ((hG.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const)).differentiableAt (by simp)
  have hQn : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) p :=
    ((hQ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have h1 (d : Lift) : fderiv ℝ (fun p' ↦ 2 * fderiv ℝ (fun p ↦ G k p + Q k p) p' seedTaperNull)
      p d = fderiv ℝ (fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull) p d +
        2 * fderiv ℝ (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) p d := by
    rw [hR.fderiv_eq, fderiv_fun_add hGn (hQn.const_mul 2), fderiv_const_mul hQn]
    rfl
  have h2 (a : Plane) : A.rot a (A.rot a fun k p ↦ G k p + Q k p) k p =
      A.rot a (A.rot a G) k p + A.rot a (A.rot a Q) k p := by
    have h3 : A.rot a (fun k p ↦ G k p + Q k p) k =ᶠ[𝓝 p]
        fun p ↦ A.rot a G k p + A.rot a Q k p := by
      filter_upwards [hev] with p' hp'
      exact DFunLike.congr_fun (fderiv_fun_add (hp'.1.differentiableAt (by simp))
        (hp'.2.differentiableAt (by simp))) _
    have h4 : A.rot a (A.rot a fun k p ↦ G k p + Q k p) k p =
        fderiv ℝ (fun p ↦ A.rot a G k p + A.rot a Q k p) p (A.rotDir a k p) :=
      DFunLike.congr_fun h3.fderiv_eq _
    rw [h4]
    exact DFunLike.congr_fun (fderiv_fun_add
      ((SeedTaperAtlas.contDiffAt_rot hG hp a).differentiableAt (by simp))
      ((SeedTaperAtlas.contDiffAt_rot hQ hp a).differentiableAt (by simp))) _
  simp only [SeedTaperAtlas.model, h1, h2, Finset.sum_add_distrib, hR.self_of_nhds]
  ring

/-- Section 4.2, (4.10): the residual of the model equation at the inward potential plus the layer
potential on the graphs. -/
theorem Extends.model_eq
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hH : A.Good H)
    (hQ : g.Extends H Q) (L : ι → ℝ) {k : K} {q : Lift} (hq : q ∈ A.dom k)
    (hV : 1 + A.eps (A.base k) * C.velocity k q ≠ 0)
    (hu : 1 + A.eps (A.base k) * C.velocity k q -
      A.eps (A.base k) ^ 2 * (C.root k q * C.vel H k q) ≠ 0) :
    A.model L (fun k p ↦ g.inward k p + Q k p) k (g.map k q) =
      A.model L g.inward k (g.map k q) - A.eps (A.base k) ^ 2 * C.root k q *
        C.raw (C.vel H) H k q / ((1 + A.eps (A.base k) * C.speed k q) * C.dens (C.vel H) k q) := by
  have hd0 : 1 + A.eps (A.base k) * C.speed k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hd k q hq)).ne'
  have he := (A.eps_pos (A.base k)).ne'
  have hin : ContDiffAt ℝ ∞ (g.inward k) (g.map k q) := g.inward_smooth k q hq
  have hn := Extends.null_eq hd hH hQ hq
  have hnn := Extends.null_null_eq hd hH hQ hq
  have ht := Extends.time_null_eq hd hH hQ hq
  have hsum : 1 / 2 * ∑ a, A.rot a (A.rot a Q) k (g.map k q) = A.eps (A.base k) ^ 4 *
      (C.root k q * C.lap H k q + C.root k q * C.pair (C.vel H) k q +
        1 / 2 * (C.root k q * C.vel H k q) *
          (-4 * (C.charge k q + A.eps (A.base k) * C.curvature k q)) +
        1 / 2 * ∑ a, C.transport a k q ^ 2 * fderiv ℝ
          (fun p ↦ fderiv ℝ (Q k) p seedTaperNull) (g.map k q) seedTaperNull) := by
    rw [← g.curvature_eq k q hq]
    simp only [Extends.rot_rot_eq hd hH hQ _ hq, ← Finset.mul_sum, Finset.sum_add_distrib,
      SeedTaperCoeff.lap, SeedTaperCoeff.pair]
    ring
  have hv := g.velocity_eq k q hq
  have hs := g.slope_eq k q hq
  change 2 * fderiv ℝ (g.inward k) (g.map k q) seedTaperNull = _ at hv
  change 2 * fderiv ℝ (fun p ↦ fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q) seedTaperNull = _
    at hs
  have hs' : fderiv ℝ (fun p ↦ 2 * fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
      seedTaperNull = -1 + C.charge k q + A.eps (A.base k) * C.slope k q := by
    have h1 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q) :=
      ((hin.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    rw [fderiv_const_mul h1]
    exact hs
  have hκ : (g.map k q).1.1 = 1 + A.eps (A.base k) ^ 2 * g.rise k q := rfl
  have halg := SeedTaperCoeff.residual_algebra (e := A.eps (A.base k)) (b := g.rise k q)
    (db := seedTaperDir (seedTaperTimeDir A.time) g.rise k q)
    (V := 1 + A.eps (A.base k) * C.velocity k q)
    (V' := -1 + C.charge k q + A.eps (A.base k) * C.slope k q)
    (d := 1 + A.eps (A.base k) * C.speed k q) (g := C.gap k q + A.eps (A.base k) * C.tilt k q)
    (U := C.root k q)
    (ρ := C.rate k q * C.vel H k q + seedTaperDir seedTaperNull (C.vel H) k q)
    (f := C.vel H k q) (T := seedTaperDir (seedTaperTimeDir A.time) (C.vel H) k q)
    (P := C.pair (C.vel H) k q) (Λ := C.lap H k q)
    (Z := C.charge k q + A.eps (A.base k) * C.curvature k q)
    (S₂ := 1 / 2 * ∑ a, C.transport a k q ^ 2)
    (X := fderiv ℝ (fun p ↦ 2 * fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
      (seedTaperTimeDir A.time))
    (M := 1 / 2 * ∑ a, A.rot a (A.rot a g.inward) k (g.map k q)) he hd0 hV hu (g.tilt_eq k q hq)
  rw [model_add hin (hQ.smooth k q hq) hq.1.2, hsum, ← Finset.sum_mul, ht, hnn, hn, hv, hs', hκ]
  simp only [SeedTaperAtlas.model, hv, hs', hκ]
  unfold SeedTaperCoeff.raw SeedTaperCoeff.dens
  have hR : 1 + A.eps (A.base k) * C.velocity k q + 2 * (-A.eps (A.base k) ^ 2 / 2 *
      (C.root k q * C.vel H k q)) = 1 + A.eps (A.base k) * C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.root k q * C.vel H k q) := by ring
  have hD (x : ℝ) : 2 * (x / (2 * (1 + A.eps (A.base k) * C.speed k q))) =
      x / (1 + A.eps (A.base k) * C.speed k q) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
  have hT (x y z : ℝ) : 2 * (-A.eps (A.base k) ^ 2 / 2 * x - y *
      (z / (2 * (1 + A.eps (A.base k) * C.speed k q)))) = -A.eps (A.base k) ^ 2 * x - y *
        (z / (1 + A.eps (A.base k) * C.speed k q)) := by
    rw [← hD z]
    ring
  rw [hR, hD, hT]
  linear_combination halg

end SeedTaperGraph

end NLW
