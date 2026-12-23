module

public import NLW.Acoustic.SeedTaperExpansion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Derivatives on a moving graph

Section 4.2: the layer equation comes from the equation for the potential by restriction to the
graphs `κ = B`. This module contains the chain rule between the derivatives at a fixed radius on the
graph and the derivatives at a fixed null height, for functions on one chart.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {ι K : Type*} {A : SeedTaperAtlas ι K}

/-- The point of the graph `κ = B` over a point of the layer coordinates. -/
@[expose] def seedTaperGraphMap (B : Lift → ℝ) (q : Lift) : Lift := ((B q, q.1.2), q.2)

theorem hasFDerivAt_seedTaperGraphMap {B : Lift → ℝ} {q : Lift} (hB : DifferentiableAt ℝ B q) :
    HasFDerivAt (seedTaperGraphMap B) (((fderiv ℝ B q).prod ((ContinuousLinearMap.snd ℝ ℝ
      (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))).prod
        (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))) q :=
  (hB.hasFDerivAt.prodMk (hasFDerivAt_snd.comp q hasFDerivAt_fst)).prodMk hasFDerivAt_snd

private theorem split_dir (b : ℝ) (d : Lift) :
    (((b, d.1.2), d.2) : Lift) = b • ((1, 0), 0) + seedTaperTangent d := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change b = b * 1 + 0
    ring
  · change d.1.2 = b • (0 : ℝ × ℝ) + d.1.2
    rw [smul_zero, zero_add]
  · change d.2 = b • (0 : ℝ × ℝ) + d.2
    rw [smul_zero, zero_add]

/-- The chain rule on the graph: a tangential derivative of the restriction is
the tangential derivative at fixed null height plus the null derivative times
the derivative of the graph. -/
theorem seedTaper_fderiv_comp_graph {F S B : Lift → ℝ} {q : Lift} (hB : DifferentiableAt ℝ B q)
    (hF : DifferentiableAt ℝ F (seedTaperGraphMap B q))
    (hS : S =ᶠ[𝓝 q] F ∘ seedTaperGraphMap B) (d : Lift) :
    fderiv ℝ S q d = fderiv ℝ B q d * fderiv ℝ F (seedTaperGraphMap B q) ((1, 0), 0) +
      fderiv ℝ F (seedTaperGraphMap B q) (seedTaperTangent d) := by
  have h1 := (hF.hasFDerivAt.comp q (hasFDerivAt_seedTaperGraphMap hB)).congr_of_eventuallyEq hS
  rw [h1.fderiv]
  change fderiv ℝ F (seedTaperGraphMap B q) ((fderiv ℝ B q d, d.1.2), d.2) = _
  rw [split_dir, map_add, map_smul, smul_eq_mul]

/-- The null derivative on the graph. -/
theorem seedTaper_fderiv_comp_graph_radial {F S B : Lift → ℝ} {q : Lift}
    (hB : DifferentiableAt ℝ B q)
    (hF : DifferentiableAt ℝ F (seedTaperGraphMap B q))
    (hS : S =ᶠ[𝓝 q] F ∘ seedTaperGraphMap B) :
    fderiv ℝ S q ((1, 0), 0) =
      fderiv ℝ B q ((1, 0), 0) * fderiv ℝ F (seedTaperGraphMap B q) ((1, 0), 0) := by
  rw [seedTaper_fderiv_comp_graph hB hF hS]
  have h1 : seedTaperTangent ((1, 0), 0) = 0 := rfl
  rw [h1, map_zero, add_zero]

namespace SeedTaperAtlas

/-- The direction of a scaled rotation over a chart position. -/
@[expose] def rotDir (A : SeedTaperAtlas ι K) (a : Plane) (k : K) (q : Lift) : Lift :=
  ((0, A.eps (A.base k) • A.frame a k q), A.shear • A.frame a k q)

theorem rot_apply (a : Plane) (F : K → Lift → ℝ) (k : K) (q : Lift) :
    A.rot a F k q = fderiv ℝ (F k) q (A.rotDir a k q) := rfl

theorem rotDir_graph (a : Plane) (k : K) (B : Lift → ℝ) (q : Lift) :
    A.rotDir a k (seedTaperGraphMap B q) = A.rotDir a k q := rfl

/-- The scaled rotations on the graph. -/
theorem rot_comp_graph {F S B : K → Lift → ℝ} {k : K} {q : Lift}
    (hB : DifferentiableAt ℝ (B k) q) (hF : DifferentiableAt ℝ (F k) (seedTaperGraphMap (B k) q))
    (hS : S k =ᶠ[𝓝 q] F k ∘ seedTaperGraphMap (B k)) (a : Plane) :
    A.rot a F k (seedTaperGraphMap (B k) q) = A.rot a S k q -
      A.rot a B k q * fderiv ℝ (F k) (seedTaperGraphMap (B k) q) ((1, 0), 0) := by
  have h1 := seedTaper_fderiv_comp_graph hB hF hS (A.rotDir a k q)
  have h2 : seedTaperTangent (A.rotDir a k q) = A.rotDir a k q := rfl
  rw [h2] at h1
  rw [rot_apply, rotDir_graph, rot_apply, rot_apply, h1]
  ring

/-- The rotation directions are smooth functions of the chart position. -/
theorem contDiffAt_rotDir (a : Plane) (k : K) {p : Lift} (hp : p.1.2 ∈ A.disk k) :
    ContDiffAt ℝ ∞ (A.rotDir a k) p := by
  let j : Lift → Lift := fun p ↦ ((A.start k, p.1.2), p.2)
  have hj : ContDiff ℝ ∞ j := by
    unfold j
    fun_prop
  have hm : j p ∈ A.dom k := ⟨⟨A.start_mem k, hp⟩, mem_univ _⟩
  have h1 : ContDiffAt ℝ ∞ (fun q ↦ (A.frame a k q).1) p :=
    ((A.frame_class a).1.reg.contDiffAt hm).comp p hj.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q ↦ (A.frame a k q).2) p :=
    ((A.frame_class a).2.reg.contDiffAt hm).comp p hj.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (A.frame a k) p := h1.prodMk h2
  exact ((contDiffAt_const (c := (0 : ℝ))).prodMk
    ((contDiffAt_const (c := A.eps (A.base k))).smul h3)).prodMk
      ((contDiffAt_const (c := A.shear)).smul h3)

theorem contDiffAt_rot {F : K → Lift → ℝ} {k : K} {p : Lift} (hF : ContDiffAt ℝ ∞ (F k) p)
    (hp : p.1.2 ∈ A.disk k) (a : Plane) : ContDiffAt ℝ ∞ (A.rot a F k) p :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_rotDir a k hp)

/-- The null derivative commutes with the scaled rotations. -/
theorem fderiv_rot_null {F : K → Lift → ℝ} {k : K} {p : Lift} (hF : ContDiffAt ℝ ∞ (F k) p)
    (hp : p.1.2 ∈ A.disk k) (a : Plane) : fderiv ℝ (A.rot a F k) p ((1, 0), 0) =
      A.rot a (fun k p ↦ fderiv ℝ (F k) p ((1, 0), 0)) k p := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (F k)) p :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hr := (contDiffAt_rotDir (A := A) a k hp).differentiableAt (by simp)
  have h1 : fderiv ℝ (A.rotDir a k) p ((1, 0), 0) = 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ p + s • (((1, 0), 0) : Lift)) ((1, 0), 0) 0 := by
      have h3 := ((hasDerivAt_id' (0 : ℝ)).smul_const (((1, 0), 0) : Lift)).const_add p
      rwa [one_smul] at h3
    have h4 : HasFDerivAt (A.rotDir a k) (fderiv ℝ (A.rotDir a k) p)
        (p + (0 : ℝ) • (((1, 0), 0) : Lift)) := by
      rw [zero_smul, add_zero]
      exact hr.hasFDerivAt
    have h5 := h4.comp_hasDerivAt (0 : ℝ) h2
    have h6 : (A.rotDir a k ∘ fun s : ℝ ↦ p + s • (((1, 0), 0) : Lift)) =
        fun _ ↦ A.rotDir a k p := by
      funext s
      have h7 : (p + s • (((1, 0), 0) : Lift)).1.2 = p.1.2 := by
        change p.1.2 + s • (0 : ℝ × ℝ) = _
        rw [smul_zero, add_zero]
      simp only [Function.comp_apply, rotDir, frame, h7]
    rw [h6] at h5
    exact h5.unique (hasDerivAt_const _ _)
  have h2 := (hD.hasFDerivAt.clm_apply hr.hasFDerivAt).fderiv
  have h3 : fderiv ℝ (A.rot a F k) p ((1, 0), 0) =
      fderiv ℝ (F k) p (fderiv ℝ (A.rotDir a k) p ((1, 0), 0)) +
        fderiv ℝ (fderiv ℝ (F k)) p ((1, 0), 0) (A.rotDir a k p) :=
    DFunLike.congr_fun h2 _
  rw [h3, h1, map_zero, zero_add]
  have h4 := ((ContinuousLinearMap.apply ℝ ℝ (((1, 0), 0) : Lift)).hasFDerivAt.comp p
    hD.hasFDerivAt).fderiv
  have h5 : A.rot a (fun k p ↦ fderiv ℝ (F k) p ((1, 0), 0)) k p =
      fderiv ℝ (fderiv ℝ (F k)) p (A.rotDir a k p) ((1, 0), 0) :=
    DFunLike.congr_fun h4 _
  rw [h5]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

end SeedTaperAtlas

end NLW
