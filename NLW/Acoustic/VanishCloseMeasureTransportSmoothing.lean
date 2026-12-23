module

public import NLW.Acoustic.VanishCloseFixedRowsSmoothing

import all NLW.Acoustic.VanishCloseFixedRowsSmoothing
import Mathlib.Tactic.Linarith

/-! # Smooth approximation with one derivative

(8.13): the magnitude of the limiting metric has finite regularity only. Tests which contain it are
approximated by smooth tests, uniformly with their first derivatives and with supports in a given
neighborhood.

* `exists_measureTransport_smoothing`: the approximation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution Topology

namespace NLW

/-- A compactly supported function of class `C¹` is approximated by smooth functions, uniformly with the first
derivative, and with compact supports in a given open neighborhood of its support. -/
theorem exists_measureTransport_smoothing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → ℝ} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) {U : Set E}
    (hU : IsOpen U) (hGU : tsupport G ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : E → ℝ, ContDiff ℝ ∞ G' ∧ HasCompactSupport G' ∧ tsupport G' ⊆ U ∧
      ∀ x, |G' x - G x| ≤ ε ∧ ‖fderiv ℝ G' x - fderiv ℝ G x‖ ≤ ε := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨r, hr, h⟩ := exists_fixedRows_mollification (E := E) 1 ℝ G (by exact_mod_cast hG) hc ε hε
  obtain ⟨ρ, hρ, hρU⟩ := hc.isCompact.exists_cthickening_subset_open hU hGU
  let r' := min r (ρ / 2)
  have hr' : 0 < r' := lt_min hr (half_pos hρ)
  obtain ⟨ψ, hψ⟩ := exists_fixedRowsKernel (E := E) hr'
  let G' : E → ℝ := ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] G
  have hsm : ContDiff ℝ ∞ G' := hψ.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hψ.smooth hG.continuous.locallyIntegrable
  have hcs : HasCompactSupport G' := hψ.compact.convolution _ hc
  have hsub : tsupport G' ⊆ cthickening ρ (tsupport G) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset_swap (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := (Measure.addHaar : Measure E)) hx
    refine mem_cthickening_of_dist_le _ y ρ _ (subset_tsupport _ hy) ?_
    have hz' := mem_ball_zero_iff.mp (hψ.support_subset hz)
    have h₁ : r' ≤ ρ / 2 := min_le_right _ _
    change dist (y + z) y ≤ ρ
    rw [dist_self_add_left]
    linarith only [hz', h₁, hρ]
  refine ⟨G', hsm, hcs, hsub.trans hρU, fun x ↦ ⟨?_, ?_⟩⟩
  · have h₀ := h r' (min_le_left _ _) ψ hψ x 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at h₀
  · have h₁ := h r' (min_le_left _ _) ψ hψ x 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h₁
    have he : fderiv ℝ (fun x ↦ G' x - G x) x = fderiv ℝ G' x - fderiv ℝ G x :=
      fderiv_fun_sub (hsm.differentiable (by simp) x) (hG.differentiable (by simp) x)
    rw [← he]
    exact h₁

end NLW
