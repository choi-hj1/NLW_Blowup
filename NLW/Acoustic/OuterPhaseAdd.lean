module

public import NLW.Acoustic.OuterPhaseBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Adding descriptions of the phase

Theorem 2 (Section 6.4). The exact phase is a reference plus a difference, and on the transition the
reference is the inward profile plus the layer term. This file proves that the description of the
first two derivatives by a radial part and waves (`OuterPhaseLeading`) is additive when the second
term has no waves, that it depends only on the profile near the point, and that its error may be
enlarged. The description of a small difference from its rotation words is in `OuterPhaseWords`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε η η' g₁ g₂ g₁' g₂' κ : ℝ} {s : Finset ι} {w w' : ι → OuterPhaseWave}
  {G E : Profile → ℝ} {n : UnitSphere}

theorem outerPhaseSecond_add {p : Profile} (hG : ContDiffAt ℝ 2 G p) (hE : ContDiffAt ℝ 2 E p)
    (v v' : Profile) : outerPhaseSecond (fun q ↦ G q + E q) p v v' =
      outerPhaseSecond G p v v' + outerPhaseSecond E p v v' := by
  have h₁ : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 G q ∧ ContDiffAt ℝ 1 E q :=
    ((hG.of_le (by norm_num) : ContDiffAt ℝ 1 G p).eventually (by simp)).and
      ((hE.of_le (by norm_num) : ContDiffAt ℝ 1 E p).eventually (by simp))
  have h₂ : fderiv ℝ (fun q ↦ G q + E q) =ᶠ[𝓝 p] fun q ↦ fderiv ℝ G q + fderiv ℝ E q :=
    h₁.mono fun q hq ↦ fderiv_fun_add (hq.1.differentiableAt (by simp))
      (hq.2.differentiableAt (by simp))
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hE' : DifferentiableAt ℝ (fderiv ℝ E) p :=
    (hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [outerPhaseSecond, h₂.fderiv_eq, fderiv_fun_add hG' hE']
  rfl

/-- The description of the first two derivatives is additive, for a second term without waves. -/
theorem OuterPhaseLeading.add (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n)
    (h' : OuterPhaseLeading J ε η' g₁' g₂' ∅ w' E κ n) :
    OuterPhaseLeading J ε (η + η') (g₁ + g₁') (g₂ + g₂') s w (fun q ↦ G q + E q) κ n := by
  have hG := h.regular
  have hE := h'.regular
  have hd : fderiv ℝ (fun q ↦ G q + E q) (0, κ, (n : Space)) =
      fderiv ℝ G (0, κ, (n : Space)) + fderiv ℝ E (0, κ, (n : Space)) :=
    fderiv_fun_add (hG.differentiableAt (by norm_num)) (hE.differentiableAt (by norm_num))
  refine ⟨hG.add hE, ?_, fun t v hv ↦ ?_, fun t r t' r' v hv ↦ ?_, fun Y e hY he ↦ ?_⟩
  · rw [hd, add_apply, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h.radial_first h'.radial_first)
  · have h₁ := h'.slow_first t v hv
    rw [Finset.sum_empty, mul_zero, sub_zero] at h₁
    rw [hd, add_apply, add_sub_right_comm]
    exact ((abs_add_le _ _).trans (add_le_add (h.slow_first t v hv) h₁)).trans_eq (by ring)
  · have h₁ := h'.second t r t' r' v hv
    rw [Finset.sum_empty, add_zero] at h₁
    rw [outerPhaseSecond_add hG hE]
    have h₂ := (abs_add_le _ _).trans (add_le_add (h.second t r t' r' v hv) h₁)
    refine le_trans (le_of_eq ?_) (h₂.trans_eq (by ring))
    congr 1
    ring
  · have h₁ := h'.hessian Y e hY he
    rw [Finset.sum_empty, sub_zero] at h₁
    have h₂ : ⟪rayGeomHess J (fun q ↦ G q + E q) 0 κ n Y, e⟫_ℝ =
        ⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ + ⟪rayGeomHess J E 0 κ n Y, e⟫_ℝ := by
      rw [inner_outerPhase_hessian (hG.add hE) hY he, inner_outerPhase_hessian hG hY he,
        inner_outerPhase_hessian hE hY he, outerPhaseSecond_add hG hE, hd, add_apply]
      ring
    rw [h₂, add_sub_right_comm]
    exact ((abs_add_le _ _).trans (add_le_add (h.hessian Y e hY he) h₁)).trans_eq (by ring)

/-- The description depends only on the profile near the point. -/
theorem OuterPhaseLeading.congr (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n)
    (he : E =ᶠ[𝓝 (0, κ, (n : Space))] G) : OuterPhaseLeading J ε η g₁ g₂ s w E κ n := by
  have hE := h.regular.congr_of_eventuallyEq he
  have hs (v v' : Profile) : outerPhaseSecond E (0, κ, (n : Space)) v v' =
      outerPhaseSecond G (0, κ, (n : Space)) v v' := by
    rw [outerPhaseSecond, outerPhaseSecond, he.fderiv.fderiv_eq]
  have hf : fderiv ℝ E (0, κ, (n : Space)) = fderiv ℝ G (0, κ, (n : Space)) := he.fderiv_eq
  refine ⟨hE, by rw [hf]; exact h.radial_first, fun t v hv ↦ by rw [hf]; exact h.slow_first t v hv,
    fun t r t' r' v hv ↦ by rw [hs]; exact h.second t r t' r' v hv, fun Y e hY he' ↦ ?_⟩
  have h₁ := h.hessian Y e hY he'
  rwa [inner_outerPhase_hessian h.regular hY he', ← hs, ← hf,
    ← inner_outerPhase_hessian hE hY he'] at h₁

/-- A larger error is allowed. -/
theorem OuterPhaseLeading.mono (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n) (hε : 0 ≤ ε)
    (hη : η ≤ η') : OuterPhaseLeading J ε η' g₁ g₂ s w G κ n :=
  ⟨h.regular, h.radial_first.trans hη,
    fun t v hv ↦ (h.slow_first t v hv).trans (by gcongr),
    fun t r t' r' v hv ↦ (h.second t r t' r' v hv).trans (by gcongr),
    fun Y e hY he ↦ (h.hessian Y e hY he).trans (by gcongr)⟩

end NLW
