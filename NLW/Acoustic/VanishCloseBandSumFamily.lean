module

public import NLW.Acoustic.VanishCloseBandSumJets
public import NLW.Acoustic.VanishCloseSlotCovPhase

import all NLW.Acoustic.VanishCloseSlotCovTime
import all NLW.Scalar.WeylCompactCovector
import Mathlib.Tactic.Linarith

/-! # Symbols which are smooth functions on a compact set of parameters

Section 8.9, (8.34): the comparison symbols are smooth functions of the slow phase, the position,
the direction and the compactified magnitudes. In the dilated covector they are evaluated at
parameters in a fixed compact set, and the evolution in time is the flow of a smooth vector field on
it. This file proves the general jet bounds for such functions, from which it follows that these
symbols and their time derivatives have order zero.

* `norm_iteratedFDeriv_partial_le`: the jets in one of two variables.
* `VanishCloseBandSumFamily`: functions smooth near a compact set of parameters.
* `VanishCloseBandSumFamily.exists_jet_bound`, `VanishCloseBandSumFamily.flowDeriv`: uniform jets,
  and the derivative along a vector field.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

section Partial

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The jets in one of two variables are bounded by the joint jets. -/
theorem norm_iteratedFDeriv_partial_le {f : E × G → F} {e : E} {x : G}
    (hf : ContDiffAt ℝ ∞ f (e, x)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f (e, y)) x‖ ≤ ‖iteratedFDeriv ℝ j f (e, x)‖ := by
  let L := ContinuousLinearMap.inr ℝ E G
  have h := iteratedFDeriv_affine_at_zero L j (hf.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
  have he : (fun z : G ↦ f ((e, x) + L z)) = fun z ↦ (fun y ↦ f (e, y)) (x + z) := by
    funext z
    simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero]
  have h' : iteratedFDeriv ℝ j (fun z : G ↦ (fun y ↦ f (e, y)) (x + z)) 0 =
      iteratedFDeriv ℝ j (fun y ↦ f (e, y)) x := by
    have h₁ := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun y : G ↦ f (e, y)) j x 0
    rwa [add_zero] at h₁
  rw [he, h'] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    fun _ _ ↦ ContinuousLinearMap.norm_inr_le_one ℝ E G)

end Partial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function of a parameter and of a position with a covector which is smooth near every point of
a set and vanishes for positions outside a closed set. -/
structure VanishCloseBandSumFamily (W : Set (E × Space × Space)) (K : Set Space)
    (Φ : E × Space × Space → ℝ) : Prop where
  contDiffAt : ∀ w ∈ W, ContDiffAt ℝ ∞ Φ w
  eq_zero : ∀ e, ∀ y ∉ K, ∀ v, Φ (e, y, v) = 0

namespace VanishCloseBandSumFamily

variable {W : Set (E × Space × Space)} {K : Set Space} {Φ : E × Space × Space → ℝ}

/-- The derivative along a vector field in the parameter is a function of the same kind. -/
theorem flowDeriv (hΦ : VanishCloseBandSumFamily W K Φ) (hK : IsClosed K) {X : E → E}
    (hX : ContDiff ℝ ∞ X) :
    VanishCloseBandSumFamily W K (fun w ↦ fderiv ℝ Φ w (X w.1, 0)) := by
  refine ⟨fun w hw ↦ ((hΦ.contDiffAt w hw).fderiv_right (by simp)).clm_apply
    ((hX.comp contDiff_fst).prodMk contDiff_const).contDiffAt, fun e y hy v ↦ ?_⟩
  have h : Φ =ᶠ[𝓝 (e, y, v)] fun _ ↦ 0 := by
    have hc : Continuous fun w : E × Space × Space ↦ w.2.1 := continuous_fst.comp continuous_snd
    filter_upwards [(hc.continuousAt (x := (e, y, v))).eventually
      (hK.isOpen_compl.mem_nhds hy)] with w hw
    exact hΦ.eq_zero w.1 w.2.1 hw w.2.2
  rw [h.fderiv_eq]
  simp

/-- Uniform jets in the position and the covector on a compact set of parameters. -/
theorem exists_jet_bound (hΦ : VanishCloseBandSumFamily W K Φ) (hW : IsCompact W) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ 14, ∀ e x, (e, x) ∈ W →
      ‖iteratedFDeriv ℝ r (fun z : Space × Space ↦ Φ (e, z)) x‖ ≤ C := by
  have hj (r : ℕ) : ∃ C : ℝ, ∀ w ∈ W, ‖iteratedFDeriv ℝ r Φ w‖ ≤ C :=
    hW.exists_bound_of_continuousOn fun w hw ↦
      ((hΦ.contDiffAt w hw).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose C hC using hj
  refine ⟨∑ r ∈ Finset.range 15, |C r|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun r hr e x hx ↦ ?_⟩
  refine (norm_iteratedFDeriv_partial_le (hΦ.contDiffAt _ hx) r).trans ?_
  exact ((hC r _ hx).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun r ↦ |C r|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))

/-- For positions outside the closed set all jets vanish. -/
theorem iteratedFDeriv_eq_zero (hΦ : VanishCloseBandSumFamily W K Φ) (hK : IsClosed K) (e : E)
    {x : Space × Space} (hx : x.1 ∉ K) (r : ℕ) :
    iteratedFDeriv ℝ r (fun z : Space × Space ↦ Φ (e, z)) x = 0 := by
  have h : (fun z : Space × Space ↦ Φ (e, z)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(continuous_fst.continuousAt (x := x)).eventually
      (hK.isOpen_compl.mem_nhds hx)] with z hz
    exact hΦ.eq_zero e z.1 hz z.2
  rw [(h.iteratedFDeriv ℝ r).eq_of_nhds]
  simp

end VanishCloseBandSumFamily
end NLW
