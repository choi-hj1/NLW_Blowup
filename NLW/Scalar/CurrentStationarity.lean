module

public import NLW.Scalar.BoundedCurrent
public import NLW.Scalar.StationaryCutoff

import Mathlib.Tactic.Ring

/-! # Weak stationarity from a signed current

On a compact concentration set, a two-measures identity for directional
derivatives becomes a stationary transport identity with a bounded measurable
current density. The stationary identity extends to all ambient `C¹` tests.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem integrable_continuous_of_compact_concentration
    {η : Measure E} [IsFiniteMeasure η] {K : Set E} {f : E → ℝ}
    (hK : IsCompact K) (hηK : ∀ᵐ x ∂η, x ∈ K) (hf : Continuous f) :
    Integrable f η := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (hηK.mono fun x hx ↦ hM x hx)

omit [FiniteDimensional ℝ E] in
/-- For a compactly concentrated finite measure, both terms of the current
test and their difference are integrable for every ambient `C¹` test. -/
theorem integrable_current_test_of_compact_concentration
    {η : Measure E} [IsFiniteMeasure η] {K : Set E} {T : E → E} {e Q : E → ℝ} {c : ℝ}
    (hK : IsCompact K) (hηK : ∀ᵐ x ∂η, x ∈ K)
    (hT : Continuous T) (he : Continuous e) (hQ : ContDiff ℝ 1 Q) :
    Integrable (fun x ↦ fderiv ℝ Q x (T x)) η ∧
    Integrable (fun x ↦ (2 * c + e x) * Q x) η ∧
    Integrable (fun x ↦ fderiv ℝ Q x (T x) - (2 * c + e x) * Q x) η := by
  have hderiv := integrable_continuous_of_compact_concentration hK hηK
    ((hQ.continuous_fderiv one_ne_zero).clm_apply hT)
  have hrate := integrable_continuous_of_compact_concentration hK hηK
    (((continuous_const : Continuous fun _ : E ↦ 2 * c).add he).mul hQ.continuous)
  exact ⟨hderiv, hrate, hderiv.sub' hrate⟩

/-- A dominated signed current in the two-measures identity has a single
everywhere bounded measurable density. For every ambient `C¹` test, the mass
pairing, the two signed-current pairings, the density pairing, and the
stationary pairing are integrable. The transport and rate terms of the
stationary pairing are also separately integrable. The density represents
the current and the stationary pairing has integral zero. -/
theorem exists_bounded_current_density_stationary_of_two_measures
    {μ νPlus νMinus : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure νPlus] [IsFiniteMeasure νMinus]
    {K : Set E} {H T : E → E} {e : E → ℝ} {c C : ℝ}
    (hK : IsCompact K) (hμK : ∀ᵐ x ∂μ, x ∈ K)
    (hPlusK : ∀ᵐ x ∂νPlus, x ∈ K) (hMinusK : ∀ᵐ x ∂νMinus, x ∈ K)
    (hH : Continuous H) (hT : Continuous T) (he : Continuous e) (hC : 0 ≤ C)
    (hdom : ∀ B, MeasurableSet B → |νPlus.real B - νMinus.real B| ≤ C * μ.real B)
    (hIdentity : ∀ Q : E → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      (∫ x, fderiv ℝ Q x (H x) ∂μ) =
        (∫ x, (fderiv ℝ Q x (T x) - (2 * c + e x) * Q x) ∂νPlus) -
        (∫ x, (fderiv ℝ Q x (T x) - (2 * c + e x) * Q x) ∂νMinus)) :
    ∃ v : E → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      ∀ Q : E → ℝ, ContDiff ℝ 1 Q →
        let F := fun x ↦ fderiv ℝ Q x (T x) - (2 * c + e x) * Q x
        let Z := fun x ↦ H x - v x • T x
        let q := fun x ↦ (2 * c + e x) * v x
        Integrable (fun x ↦ fderiv ℝ Q x (H x)) μ ∧
        Integrable F μ ∧ Integrable F νPlus ∧ Integrable F νMinus ∧
        Integrable (fun x ↦ v x * F x) μ ∧
        ((∫ x, F x ∂νPlus) - (∫ x, F x ∂νMinus) = ∫ x, v x * F x ∂μ) ∧
        Integrable (fun x ↦ fderiv ℝ Q x (Z x)) μ ∧
        Integrable (fun x ↦ q x * Q x) μ ∧
        Integrable (stationaryIntegrand Z q Q) μ ∧
        (∫ x, stationaryIntegrand Z q Q x ∂μ) = 0 := by
  obtain ⟨v, hv, hvBound, hDensity⟩ := exists_bounded_current_density μ νPlus νMinus hC hdom
  refine ⟨v, hv, hvBound, ?_⟩
  let Z : E → E := fun x ↦ H x - v x • T x
  let q : E → ℝ := fun x ↦ (2 * c + e x) * v x
  have hZ : Measurable Z := hH.measurable.sub (hv.smul hT.measurable)
  have hq : Measurable q := (measurable_const.add he.measurable).mul hv
  let A : E × ℝ → E × ℝ := fun p ↦
    (H p.1 - p.2 • T p.1, (2 * c + e p.1) * p.2)
  have hA : Continuous A :=
    ((hH.comp continuous_fst).sub (continuous_snd.smul (hT.comp continuous_fst))).prodMk
      ((continuous_const.add (he.comp continuous_fst)).mul continuous_snd)
  obtain ⟨R, hR⟩ := (hK.prod (isCompact_Icc (a := -C) (b := C))).exists_bound_of_continuousOn
    hA.continuousOn
  have hcoeff : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R :=
    hμK.mono fun x hx ↦ hR (x, v x) ⟨hx, abs_le.mp (hvBound x)⟩
  have hvNorm : ∀ᵐ x ∂μ, ‖v x‖ ≤ C :=
    Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hvBound x
  have hPairings (Q : E → ℝ) (hQ : ContDiff ℝ 1 Q) :
      let F := fun x ↦ fderiv ℝ Q x (T x) - (2 * c + e x) * Q x
      Integrable (fun x ↦ fderiv ℝ Q x (H x)) μ ∧
      Integrable F μ ∧ Integrable F νPlus ∧ Integrable F νMinus ∧
      Integrable (fun x ↦ v x * F x) μ := by
    have hHQ := integrable_continuous_of_compact_concentration hK hμK
      ((hQ.continuous_fderiv one_ne_zero).clm_apply hH)
    have hF := (integrable_current_test_of_compact_concentration hK hμK hT he hQ
      (c := c)).2.2
    have hFPlus := (integrable_current_test_of_compact_concentration hK hPlusK hT he hQ
      (c := c)).2.2
    have hFMinus := (integrable_current_test_of_compact_concentration hK hMinusK hT he hQ
      (c := c)).2.2
    exact ⟨hHQ, hF, hFPlus, hFMinus, hF.bdd_mul hv.aestronglyMeasurable hvNorm⟩
  have hSmooth (Q : E → ℝ) (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) :
      (∫ x, stationaryIntegrand Z q Q x ∂μ) = 0 := by
    obtain ⟨hHQ, hF, hFPlus, hFMinus, hvF⟩ := hPairings Q (hQ.of_le (by simp))
    have hsplit (x : E) : stationaryIntegrand Z q Q x =
        fderiv ℝ Q x (H x) - v x * (fderiv ℝ Q x (T x) - (2 * c + e x) * Q x) := by
      simp only [stationaryIntegrand, Z, q, map_sub, map_smul, smul_eq_mul]
      ring
    simp_rw [hsplit]
    rw [integral_sub hHQ hvF, hIdentity Q hQ hQc, hDensity _ hF hFPlus hFMinus, sub_self]
  intro Q hQ
  obtain ⟨hHQ, hF, hFPlus, hFMinus, hvF⟩ := hPairings Q hQ
  obtain ⟨hTQ, heQ, _⟩ := integrable_current_test_of_compact_concentration hK hμK hT he hQ
    (c := c)
  have hZQ : Integrable (fun x ↦ fderiv ℝ Q x (Z x)) μ := by
    simpa only [Z, map_sub, map_smul, smul_eq_mul] using
      hHQ.sub' (hTQ.bdd_mul hv.aestronglyMeasurable hvNorm)
  have hqQ : Integrable (fun x ↦ q x * Q x) μ := by
    refine (heQ.bdd_mul hv.aestronglyMeasurable hvNorm).congr ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [q]
      rw [← mul_assoc, mul_comm (v x) (2 * c + e x)]
  exact ⟨hHQ, hF, hFPlus, hFMinus, hvF, hDensity _ hF hFPlus hFMinus, hZQ, hqQ,
    stationaryIntegrand_eq_zero_of_smooth_of_compact_concentration hK hμK isOpen_univ
      hZ hq hcoeff (fun g hg hgc _ ↦ hSmooth g hg hgc) hQ (subset_univ _)⟩

end NLW
