module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.TemporalMovingCell
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import NLW.Scalar.TemporalLocal
import NLW.Scalar.TemporalRectangle
import NLW.Scalar.TemporalSum
import Mathlib.Tactic.Positivity

/-! # The weighted time derivative estimate (9.27)

The Bochner equation uses the order-minus-two Fourier chart, as in
`temporalPDE_weak_second`. The weighted estimates are on the unlowered joint
Fourier profiles.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

variable {A t K : ℕ → ℝ} {γ h δ s s₁ s₂ a : ℝ}

private theorem measurable_pos_temporalWeightFactor
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (p : ℕ) :
    let c := fun z : ST ↦ smoothScheduleWeight hB t K γ h δ s z.1 (japaneseBracket z.2) *
      (sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2))⁻¹ ^ p
    Measurable c ∧ ∀ z, 0 < c z := by
  intro c
  have hw := measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s
  have hscale : Continuous (sourceScheduleScale h δ) := by
    unfold sourceScheduleScale
    fun_prop
  have hm : Measurable (fun z : ST ↦ sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2)) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).add
      (hscale.measurable.comp measurable_fst).inv
  refine ⟨hw.1.mul (hm.inv.pow_const p), fun z ↦ mul_pos (hw.2 z) (pow_pos (inv_pos.mpr ?_) _)⟩
  unfold sourceTemporalMultiplier sourceScheduleScale
  exact add_pos (japaneseBracket_pos _) (inv_pos.mpr (mul_pos hh (Real.exp_pos _)))

private theorem aemeasurable_of_weighted_temporalProfile
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) {p : ℕ} {f : ST → ℂ}
    (hf : MemLp (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2 (sourceTailMeasure a)) :
    AEMeasurable f (sourceTailMeasure a) := by
  obtain ⟨hm, hc⟩ := measurable_pos_temporalWeightFactor (K := K) (γ := γ) (δ := δ)
    (s := s) hB ht hh p
  exact ((hm.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable).congr
    (Eventually.of_forall fun z ↦ inv_smul_smul₀ (hc z).ne' (f z))).aemeasurable

private theorem memLp_and_lpNorm_le_of_temporal_threshold_le
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ) (hK : ∀ i, 0 ≤ K i)
    (hs : s₂ ≤ s) {p : ℕ} {f : ST → ℂ}
    (hf : MemLp (sourceTemporalWeightedProfile hB t K γ h δ s₂ p f) 2 (sourceTailMeasure a)) :
    MemLp (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2 (sourceTailMeasure a) ∧
    lpNorm (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2 (sourceTailMeasure a) ≤
      lpNorm (sourceTemporalWeightedProfile hB t K γ h δ s₂ p f) 2 (sourceTailMeasure a) := by
  obtain ⟨hm, _⟩ := measurable_pos_temporalWeightFactor (K := K) (γ := γ) (δ := δ)
    (s := s) hB ht hh p
  have hmeas : AEStronglyMeasurable (sourceTemporalWeightedProfile hB t K γ h δ s p f)
      (sourceTailMeasure a) :=
    hm.aestronglyMeasurable.smul
      (aemeasurable_of_weighted_temporalProfile hB ht hh hf).aestronglyMeasurable
  have hbound : ∀ z : ST, ‖sourceTemporalWeightedProfile hB t K γ h δ s p f z‖ ≤
      ‖sourceTemporalWeightedProfile hB t K γ h δ s₂ p f z‖ := by
    intro z
    have hw (q : ℝ) : 0 < smoothScheduleWeight hB t K γ h δ q z.1 (japaneseBracket z.2) :=
      (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ q).2 z
    have hle : smoothScheduleWeight hB t K γ h δ s z.1 (japaneseBracket z.2) ≤
        smoothScheduleWeight hB t K γ h δ s₂ z.1 (japaneseBracket z.2) :=
      thresholdWeight_antitone_scale hs (fun i _ ↦ hK i)
        (fun i _ ↦ mul_nonneg (by positivity) (levelActivation_nonneg (ht i) _))
    have hμ : 0 < sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2) :=
      add_pos (japaneseBracket_pos _) (inv_pos.mpr (mul_pos hh (Real.exp_pos _)))
    have hc := pow_nonneg (inv_nonneg.mpr hμ.le) p
    simpa only [sourceTemporalWeightedProfile, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (hw s).le hc),
      Real.norm_of_nonneg (mul_nonneg (hw s₂).le hc)] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hc) (norm_nonneg (f z))
  have hb := Eventually.of_forall (f := ae (sourceTailMeasure a)) hbound
  refine ⟨hf.of_le hmeas hb, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_ae hmeas hb)

private theorem restrict_prod_eq_sourceTailMeasure (a : ℝ) :
    ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Ioi a ×ˢ (univ : Set Space)) =
      sourceTailMeasure a := by
  rw [← Measure.prod_restrict, Measure.restrict_univ, sourceTailMeasure]

private theorem memLp_local_of_temporalProfile
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {p : ℕ} (hp : p ≤ 2) {f : ST → ℂ} {u : ℝ → L²}
    (hf : MemLp (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2 (sourceTailMeasure a))
    (hu : ∀ᵐ x ∂volume.restrict (Ioi a),
      u x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • f (x, ξ)) :
    ∀ b, a < b → MemLp u 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨v, _, hv, hloc⟩ := exists_temporalHnegTwo_representative hB ht hh hγ hδ ha hp hf
  have heq : v =ᵐ[volume.restrict (Ioi a)] u := by
    filter_upwards [hv, hu] with x hvx hux
    exact Lp.ext (hvx.trans hux.symm)
  intro b hb
  exact (hloc b hb).1.ae_eq
    (ae_mono (Measure.restrict_mono_set _ Ioo_subset_Ioi_self) heq)

/-- On every sufficiently late tail, a weak second-time equation in the order-minus-two Fourier
chart yields one joint velocity profile and an absolutely continuous representative of the field.
The velocity estimate holds at every output threshold at least as large as the fixed intermediate
threshold. The lower bound on starting times is uniform over the activation schedules satisfying the
displayed hypotheses. Taking `γ = 100 * δ` gives the weight used in Section 9.3. -/
theorem exists_weighted_temporal_estimate
    (hh : 0 < h) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hs₂ : 0 < s₂) (hs₁s₂ : s₂ < s₁) :
    ∃ T : ℝ, 0 ≤ T ∧
    ∀ {A t K : ℕ → ℝ} (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i b, A i - Real.sqrt (A i) ≤ b →
        K i ≤ Real.log (sourceScheduleScale h δ b)⁻¹ ^ (1 / 16 : ℝ)) →
    ∀ a, T ≤ a →
    ∀ {g h₁ h₂ : ℝ → L²} {gF h₁F h₂F : ST → ℂ},
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
        (∫ x, deriv (deriv φ) x • g x) + (∫ x, deriv φ x • h₁ x) = ∫ x, φ x • h₂ x) →
      (∀ᵐ x ∂volume.restrict (Ioi a),
        g x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • gF (x, ξ)) →
      (∀ᵐ x ∂volume.restrict (Ioi a),
        h₁ x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • h₁F (x, ξ)) →
      (∀ᵐ x ∂volume.restrict (Ioi a),
        h₂ x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • h₂F (x, ξ)) →
      let ν := sourceTailMeasure a
      let W := sourceTemporalWeightedProfile hB t K γ h δ
      MemLp (W s₂ 0 gF) 2 ν → MemLp (W s₂ 1 h₁F) 2 ν → MemLp (W s₂ 2 h₂F) 2 ν →
      ∃ (C : L²) (G : ℝ → L²) (V : ST → ℂ),
        let v (x : ℝ) := h₁ x + (∫ y in a..x, h₂ y) + C
        Measurable V ∧
        (∀ᵐ x ∂volume.restrict (Ioi a),
          v x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (x, ξ)) ∧
        (∀ b, a < b → MemLp v 2 (volume.restrict (Ioo a b))) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ x, deriv φ x • g x) = -(∫ x, φ x • v x)) ∧
        G =ᵐ[volume.restrict (Ioi a)] g ∧
        (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r) ∧
        (∀ᵐ x ∂volume.restrict (Ioi a), HasDerivAt G (v x) x) ∧
        ∀ s, s₁ ≤ s →
          let B := 432 * lpNorm (W s₂ 0 gF) 2 ν ^ 2 + 6912 * lpNorm (W s₂ 1 h₁F) 2 ν ^ 2 +
            110592 * lpNorm (W s₂ 2 h₂F) 2 ν ^ 2
          MemLp (W s 0 gF) 2 ν ∧ lpNorm (W s 0 gF) 2 ν ≤ lpNorm (W s₂ 0 gF) 2 ν ∧
          MemLp (W s 1 V) 2 ν ∧ lpNorm (W s 1 V) 2 ν ^ 2 ≤ B ∧
          lpNorm (W s 0 gF) 2 ν + lpNorm (W s 1 V) 2 ν ≤
            lpNorm (W s₂ 0 gF) 2 ν + Real.sqrt B := by
  obtain ⟨T, hT⟩ := exists_sourceTimeCell_moving_bound_of_frozen (E := ℂ)
    hh hδ hγ hs₂ (le_rfl : s₁ ≤ s₁) hs₁s₂
  refine ⟨max 0 T, le_max_left _ _, ?_⟩
  intro A t K hB ht hgap hK₀ hK hcap a ha g h₁ h₂ gF h₁F h₂F
    hsecond hg_rep h₁_rep h₂_rep ν W hgF h₁F_lp h₂F_lp
  have ha₀ := (le_max_left 0 T).trans ha
  have hg := memLp_local_of_temporalProfile hB ht hh hγ hδ.le ha₀ (by norm_num) hgF hg_rep
  have hh₁ := memLp_local_of_temporalProfile hB ht hh hγ hδ.le ha₀ (by norm_num) h₁F_lp h₁_rep
  have hh₂ := memLp_local_of_temporalProfile hB ht hh hγ hδ.le ha₀ (by norm_num) h₂F_lp h₂_rep
  obtain ⟨C, G, V, hV, hV_rep, hv, hweak, hG, hAC, hd, hrect⟩ :=
    exists_temporal_fourier_velocity_with_frozen_rect_bound hg hh₁ hh₂ hsecond
      (aemeasurable_of_weighted_temporalProfile hB ht hh hgF)
      (aemeasurable_of_weighted_temporalProfile hB ht hh h₁F_lp)
      (aemeasurable_of_weighted_temporalProfile hB ht hh h₂F_lp) hg_rep h₁_rep h₂_rep
  have hK_nn (i : ℕ) : 0 ≤ K i := by
    induction i with
    | zero => exact zero_le_one.trans hK₀
    | succ i hi => exact (mul_nonneg (by norm_num) hi).trans (hK i)
  obtain ⟨hm, _⟩ := measurable_pos_temporalWeightFactor (K := K) (γ := γ) (δ := δ)
    (s := s₁) hB ht hh 1
  have hmV : Measurable (W s₁ 1 V) := hm.smul hV
  have hsum := memLp_and_lpNorm_sq_le_of_weighted_temporal_cell (a := a) (μ :=
      (volume : Measure ℝ).prod (volume : Measure Space)) hh hδ.le hmV.aestronglyMeasurable
    ((restrict_prod_eq_sourceTailMeasure a).symm ▸ hgF)
    ((restrict_prod_eq_sourceTailMeasure a).symm ▸ h₁F_lp)
    ((restrict_prod_eq_sourceTailMeasure a).symm ▸ h₂F_lp)
    (fun m k j ↦ hT hB ht hgap hK₀ hK hcap a ((le_max_right _ _).trans ha) _ m k j V gF h₁F h₂F
      (hrect hB t K γ h δ s₁ hh m k j))
  rw [restrict_prod_eq_sourceTailMeasure] at hsum
  refine ⟨C, G, V, hV, hV_rep, hv, hweak, hG, hAC, hd, ?_⟩
  intro s hss₁ B
  obtain ⟨hg_s, hg_le⟩ :=
    memLp_and_lpNorm_le_of_temporal_threshold_le hB ht hh hδ.le hK_nn
      (hs₁s₂.le.trans hss₁) hgF
  obtain ⟨hv_s, hv_le⟩ :=
    memLp_and_lpNorm_le_of_temporal_threshold_le hB ht hh hδ.le hK_nn hss₁ hsum.1
  have hsquared : lpNorm (W s 1 V) 2 ν ^ 2 ≤ B :=
    (pow_le_pow_left₀ lpNorm_nonneg hv_le 2).trans hsum.2
  have hroot := Real.sqrt_le_sqrt hsquared
  rw [Real.sqrt_sq lpNorm_nonneg] at hroot
  exact ⟨hg_s, hg_le, hv_s, hsquared, add_le_add hg_le hroot⟩

end NLW
