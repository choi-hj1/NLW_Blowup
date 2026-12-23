module

public import NLW.Acoustic.VanishCloseHighFaceCarrier
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The collapsed identity with the cutoff in the relative magnitude

Section 8.9, (8.33), (8.34) and (8.14). The band sums use the cutoff `χ₀ (n_j / N)` with `N = |log
h| / a_p`. In the rows of `LogFaceActualBalance` this is the parameter `α` of `bandLog`. The limit
weight is then `χ₀ (τ l')` for the slot magnitude `l'` and `τ = α`, the function
`vanishCloseStripCutoff τ`. The theorem `vanishCloseSignedLaw_band_of_approx` is the case `τ = 1`,
which covers only `k̂ ≤ 10⁻⁷ τ` for the relative frequency `k̂` of the paper.

* `GraphJoinFailureSequence.vanishCloseSignedLaw_stripBand_of_approx`: the collapsed identity with
  this weight, in the comparison metric of the extraction, from small finite-scale pairings.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "BandPoint" => WeylPhaseAmbient × Space × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- (8.34) and (8.14): the collapsed identity weighted by `χ₀ (l)`, `l = τ r / (1 - r)`, for the
sign measures in the comparison metric. For every ray test and every `η > 0` it suffices to have one
smooth compactly supported symbol within `η` of the readout at the unit-direction comparison points,
whose band sums with the cutoff `χ₀ (τ ·)` have pairings at most `η` for large `J` and then large
`m`. -/
theorem vanishCloseSignedLaw_stripBand_of_approx (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {τ δ' c' : ℝ} (hτ : 0 < τ) (hBcomp : ContDiff ℝ ∞ Bcomp) {c : ℝ} (hc : 0 < c) {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hw : ∀ J, 0 < w J) (hw₁ : ∀ᶠ J in atTop, w J ≤ 1)
    (happ : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ η > (0 : ℝ), ∃ Q : BandPoint → Mat₂,
      (∀ i j, ContDiff ℝ ∞ fun y ↦ Q y i j) ∧ (∀ i j, HasCompactSupport fun y ↦ Q y i j) ∧
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → ∀ i j,
        ‖Q (graphJoinBandComparisonPoint Bcomp c x.val) i j -
          L.readout δ' c' f (graphJoinRayCoordinates (fun _ ↦ 1) x.val) i j‖ ≤ η) ∧
      ∀ᶠ J in atTop, ∀ᶠ m in atTop, |(S.vanishClosePairing (logBandSmoothCompactMatrix Bcomp
        graphJoinBandStep (fun l ↦ graphJoinBandTopCutoff (τ * l)) c (n J) (w J) Q) m).re| ≤ η) :
    vanishCloseSignedLaw (L.field δ' c')
      (vanishCloseBandMeasure outer (S.μPlus + S.μMinus) (vanishCloseStripCutoff τ))
      (vanishCloseBandMeasure outer S.μPlus (vanishCloseStripCutoff τ))
      (vanishCloseBandMeasure outer S.μMinus (vanishCloseStripCutoff τ)) := by
  obtain ⟨hF, hF₀, hFl, hFr, -⟩ := graph_join_band_step_spec
  have hφ := graph_join_log_band_cutoff_spec
  have hφs : ContDiff ℝ ∞ fun l ↦ graphJoinBandTopCutoff (τ * l) :=
    hφ.1.comp (contDiff_const.mul contDiff_id)
  have hφz : ∀ l ≥ narrowWindowB / 5 / τ, graphJoinBandTopCutoff (τ * l) = 0 := fun l hl ↦
    hφ.2.2.2.2.2.1 _ (by
      have h := (div_le_iff₀ hτ).mp hl
      rwa [mul_comm] at h)
  have hb : 0 ≤ narrowWindowB / 5 / τ := div_nonneg (by norm_num [narrowWindowB]) hτ.le
  intro f hf
  rw [S.vanishCloseBandSignedExpr_eq_readouts L (measurable_vanishCloseStripCutoff τ)
    (vanishCloseStripCutoff_le_one τ) hf]
  obtain ⟨C, hC, htr⟩ := exists_norm_trace_sub_trace_le
  refine S.vanishClose_band_readout_eq_zero hBcomp hc hF hF₀ hFl hFr hφs hb hφz
    (measurable_vanishCloseStripCutoff τ) (vanishCloseStripCutoff_le_one τ)
    (coe_vanishCloseStripCutoff τ) hn hw hw₁
    (M := L.readout δ' c' f) (fun j ↦ S.aestronglyMeasurable_band_readout L δ' c' hf j)
    fun η hη ↦ ?_
  have hη' : 0 < min η (η / C) := lt_min hη (div_pos hη hC)
  obtain ⟨Q, hQ, hQc, hQL, hQm⟩ := happ f hf _ hη'
  refine ⟨Q, hQ, hQc, fun j x hx ↦ (htr _ _ j (hQL x hx)).trans ?_, ?_⟩
  · calc C * min η (η / C) ≤ C * (η / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = η := mul_div_cancel₀ _ hC.ne'
  · exact hQm.mono fun J hJ ↦ hJ.mono fun m hm ↦ hm.trans (min_le_left _ _)

end GraphJoinFailureSequence

end NLW
