module

public import NLW.Scalar.LevelGapCommutatorDecomposition
public import NLW.Scalar.OscillatorCycleThresholds
public import NLW.Scalar.HighSignedGenerator
public import NLW.Scalar.LevelScheduleBadOutput

import all NLW.Scalar.WeylPairOrder
import NLW.Scalar.LowFourierTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common Hill cutoff for the level commutator -/

public section

noncomputable section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Topology FourierTransform Matrix RealInnerProductSpace

local notation "ST" => ℝ × Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "κ" => (2 * Real.pi)
local notation "Σ" => ((volume : Measure Space) + Measure.dirac 0)

/-- The scalar diagonal of the identity square factor of the selected Hill gap. -/
@[expose] def levelGapCommonCutoff (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (V : ℝ → ℝ) (S : ℝ → Mat) (H θ : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (y ξ : Space) : ℂ :=
  (levelGapPhysicalProfile V S (levelGapRadialCutoff (n (σ i)) (w (σ i))) 1
    (fun p ↦ levelScheduleMetric g p.1 p.2) H θ a y ξ 0 0 : ℝ)

/-- The selected square factor agrees with the scalar radial cutoff. -/
theorem levelGapCommonCutoff_eq_radial (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (V : ℝ → ℝ) (S : ℝ → Mat) (H θ : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (y ξ : Space) :
    levelGapCommonCutoff n w σ i V S H θ g a y ξ =
      (levelGapRadialCutoff (n (σ i)) (w (σ i))
        (levelGapAngularRadius (levelScheduleMetric g a y) (H a) ξ) : ℂ) := by
  simp only [levelGapCommonCutoff, levelGapPhysicalProfile, levelGapProfiles,
    show (1 : Fin 3) = Fin.succ 0 from rfl, Matrix.cons_val_succ, Matrix.cons_val_zero,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- The selected square factor equals one on the closed physical transition. -/
theorem levelGapCommonCutoff_eq_one_on_cycleSchedule
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ) (hw : 0 < w (σ i))
    (V : ℝ → ℝ) (S : ℝ → Mat) (H θ : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (y ξ : Space)
    (hs : Real.sqrt (levelMetricSq (levelScheduleMetric g a y) (H a • ξ)) ∈ Icc
      (levelTransitionLo (fun j ↦ n (σ j) / κ) (fun j ↦ w (σ j) / κ) i)
      (levelTransitionHi (fun j ↦ n (σ j) / κ) (fun j ↦ w (σ j) / κ) i)) :
    levelGapCommonCutoff n w σ i V S H θ g a y ξ = 1 := by
  rw [levelGapCommonCutoff_eq_radial,
    levelGapRadialCutoff_eq_one_on_cycleSchedule n w σ i hw
      (levelScheduleMetric g a y) (H a) ξ hs]
  exact Complex.ofReal_one

/-- Strict ellipticity margins give a common buffer in the scaled covector
for both plateaux outside the enlarged bracket annulus. -/
theorem exists_levelGap_common_plateau_buffer
    {H c C lo hi K Cb : ℝ} (hH : 0 < H)
    (houter : 0 < 2 * Cb * K - H)
    (hlow : C * (K / (2 * Cb)) ^ 2 < lo ^ 2)
    (hhigh : hi ^ 2 < c * (2 * Cb * K - H) ^ 2) :
    ∃ l r ρ : ℝ, 0 ≤ r ∧ 0 < ρ ∧ C * l ^ 2 ≤ lo ^ 2 ∧ hi ^ 2 ≤ c * r ^ 2 ∧
      ∀ x ∉ enlargedAnnularBand H K Cb,
        H * ‖x‖ + 2 * ρ < l ∨ r + 2 * ρ < H * ‖x‖ := by
  let L := K / (2 * Cb)
  let U := 2 * Cb * K - H
  have hL : {t : ℝ | C * t ^ 2 < lo ^ 2} ∈ 𝓝 L :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousAt.eventually_lt
      continuousAt_const hlow)
  have hU : {t : ℝ | hi ^ 2 < c * t ^ 2} ∈ 𝓝 U :=
    (continuousAt_const.eventually_lt
      (continuous_const.mul (continuous_id.pow 2)).continuousAt hhigh)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hL
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hU
  let d := min (min ε δ) U / 4
  have hd : 0 < d := div_pos (lt_min (lt_min hε hδ) houter) (by norm_num)
  have hdε : d < ε := by
    have h := (min_le_left (min ε δ) U).trans (min_le_left ε δ)
    dsimp only [d]
    linarith only [h, hε]
  have hdδ : d < δ := by
    have h := (min_le_left (min ε δ) U).trans (min_le_right ε δ)
    dsimp only [d]
    linarith only [h, hδ]
  have hdU : d < U := by
    have h := min_le_right (min ε δ) U
    dsimp only [d]
    linarith only [h, houter]
  have hl : C * (L + d) ^ 2 < lo ^ 2 := hεsub (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    exact hdε)
  have hu : hi ^ 2 < c * (U - d) ^ 2 := hδsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
    exact hdδ)
  refine ⟨L + d, U - d, d / 4, (sub_pos.mpr hdU).le, by positivity, hl.le, hu.le, ?_⟩
  intro x hx
  have hx' : H * japaneseBracket x < L ∨ 2 * Cb * K < H * japaneseBracket x := by
    change ¬ (L ≤ H * japaneseBracket x ∧ H * japaneseBracket x ≤ 2 * Cb * K) at hx
    push Not at hx
    by_cases hb : L ≤ H * japaneseBracket x
    · exact Or.inr (hx hb)
    · exact Or.inl (lt_of_not_ge hb)
  rcases hx' with hx' | hx'
  · have hnorm := (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket x) hH.le).trans_lt hx'
    exact Or.inl (by linarith only [hnorm, hd])
  · have hnorm := mul_le_mul_of_nonneg_left (sqrt_one_add_norm_sq_le x) hH.le
    change H * japaneseBracket x ≤ H * (1 + ‖x‖) at hnorm
    rw [mul_add, mul_one] at hnorm
    exact Or.inr (by dsimp only [U]; linarith only [hnorm, hx', hd])


/-- The size assumptions of the scheduled annulus give strict squared
ellipticity margins at both edges of its enlargement. -/
theorem levelGap_enlargedAnnulus_strict_margins
    {H c M Cb : ℝ} {K width : ℕ → ℝ} {i : ℕ}
    (hH : H ≤ 1) (hc : 0 < c) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hCb : 100 * M ≤ Cb)
    (hK : 1 ≤ K i) (hw : 0 < width i) :
    0 < 2 * Cb * K i - H ∧
      M ^ 2 * (K i / (2 * Cb)) ^ 2 < levelTransitionLo K width i ^ 2 ∧
      levelTransitionHi K width i ^ 2 < c * (2 * Cb * K i - H) ^ 2 := by
  have hKpos := zero_lt_one.trans_le hK
  have hMpos := zero_lt_one.trans_le hM
  have hCbpos : 0 < Cb := by linarith only [hCb, hM]
  obtain ⟨hlo, _, hmid', hhi, _⟩ := levelTransition_bounds hKpos hw
  have hl₀ : 0 ≤ M * (K i / (2 * Cb)) :=
    mul_nonneg hMpos.le (div_nonneg hKpos.le (by positivity))
  have hl : M * (K i / (2 * Cb)) ≤ K i / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * Cb)]
    have h := mul_le_mul_of_nonneg_right (show M ≤ Cb by linarith only [hCb, hM]) hKpos.le
    linarith only [h]
  have hu : M * levelTransitionHi K width i < 2 * Cb * K i - H := by
    have h₁ := mul_lt_mul_of_pos_left hhi hMpos
    have h₂ := mul_le_mul_of_nonneg_right
      (show 4 * M ≤ 2 * Cb by linarith only [hCb, hM]) hKpos.le
    have h₃ := one_le_mul_of_one_le_of_one_le hM hK
    linarith only [h₁, h₂, h₃, hH]
  have hhi₀ := hKpos.trans hmid'
  have hu₀ : 0 < 2 * Cb * K i - H := (mul_pos hMpos hhi₀).trans hu
  have hu₁ : levelTransitionHi K width i < Real.sqrt c * (2 * Cb * K i - H) := by
    calc
      _ ≤ (M * Real.sqrt c) * levelTransitionHi K width i :=
        le_mul_of_one_le_left hhi₀.le hcM
      _ = Real.sqrt c * (M * levelTransitionHi K width i) := by ring
      _ < _ := mul_lt_mul_of_pos_left hu (Real.sqrt_pos.2 hc)
  refine ⟨hu₀, ?_, ?_⟩
  · rw [← mul_pow]
    exact pow_lt_pow_left₀ (hl.trans_lt hlo) hl₀ (by decide)
  · rw [← Real.sq_sqrt hc.le, ← mul_pow]
    exact pow_lt_pow_left₀ hu₁ hhi₀.le (by decide)

private theorem levelGapShiftAmplitude_eq_atom_of_const
    {f : Space → Space → ℂ} {e : Space → ℂ} {ξ : Space} {b : ℂ}
    (hf : ∀ y, f y ξ = b) (he : e ξ = b) (z : Space) :
    levelGapShiftAmplitude f e z ξ = if z = 0 then b else 0 := by
  simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, hf, he, sub_self,
    Real.fourier_eq, smul_zero, integral_zero]

/-- The first two fixed-covector time jets use the same compact Fourier
representation as the undifferentiated metric complement. -/
@[expose] def levelMetricComplementTimeJetAmplitude
    (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a : ℝ)
    (y₀ : Space) (j : ℕ) (z ξ : Space) : ℂ :=
  levelGapShiftAmplitude
    (fun y ν ↦ (iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ν)) a : ℝ))
    (fun ν ↦ (iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y₀), ν)) a : ℝ)) z ξ

/-- On the two uniform open plateaux both time jets vanish at every shift,
including the exterior atom. -/
theorem levelMetricComplementTimeJetAmplitude_eq_zero_of_plateau
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {a lo hi c C l r : ℝ} {ξ : Space}
    (hH : ∀ t, 0 < H t) (hcont : Continuous H)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 ≤ c) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hEll : ∀ (t : ℝ) (y ν : Space),
      c * ‖ν‖ ^ 2 ≤ (∑ i, ∑ j, g i j (t, y) * ν i * ν j) ∧
        (∑ i, ∑ j, g i j (t, y) * ν i * ν j) ≤ C * ‖ν‖ ^ 2)
    (hl : C * l ^ 2 ≤ lo ^ 2) (hu : hi ^ 2 ≤ c * r ^ 2)
    (hx : H a * ‖ξ‖ < l ∨ r < H a * ‖ξ‖)
    (y₀ z : Space) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j z ξ = 0 := by
  have hjet (y : Space) :
      ((iteratedDeriv j (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ) = 0 := by
    have h := physicalLevelMetricComplement_timeJets_eq_zero_of_plateau
      (y := y) hH hcont hlo hhi hc hC hr hEll hl hu hx
    rcases hj with rfl | rfl
    · rw [iteratedDeriv_one, h.1, Complex.ofReal_zero]
    · rw [iteratedDeriv_succ, iteratedDeriv_one, h.2, Complex.ofReal_zero]
  unfold levelMetricComplementTimeJetAmplitude
  simpa only [ite_self] using levelGapShiftAmplitude_eq_atom_of_const
    (f := fun y ν ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ν)) a : ℝ) : ℂ))
    (e := fun ν ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y₀), ν)) a : ℝ) : ℂ))
    hjet (hjet y₀) z

/-- A buffered uniform plateau kills every time-jet factor and every scaled
Poisson factor used in the velocity and displacement rows. -/
theorem levelGap_principal_factors_eq_zero_of_buffer
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {a lo hi c C l r ρ : ℝ} {x : Space}
    (hH : ∀ t, 0 < H t) (hcont : Continuous H)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 ≤ c) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hEll : ∀ (t : ℝ) (y ν : Space),
      c * ‖ν‖ ^ 2 ≤ (∑ i, ∑ j, g i j (t, y) * ν i * ν j) ∧
        (∑ i, ∑ j, g i j (t, y) * ν i * ν j) ≤ C * ‖ν‖ ^ 2)
    (hl : C * l ^ 2 ≤ lo ^ 2) (hu : hi ^ 2 ≤ c * r ^ 2) (hρ : 0 < ρ)
    (hx : H a * ‖x‖ + 2 * ρ < l ∨ r + 2 * ρ < H a * ‖x‖)
    (y₀ : Space) :
    let q := levelMetricComplementWeylAmplitude H g lo hi a y₀
    ∀ ξ, ‖ξ - x‖ ≤ ρ / H a →
      (∀ z, levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 1 z ξ = 0 ∧
        levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 2 z ξ = 0) ∧
      (∀ f p, levelScaledWeylPoissonAmplitude (H a) q f p ξ = 0) := by
  intro q ξ hξ
  have hs : H a * ‖ξ - x‖ ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (hH a)).mp hξ
  have hop : H a * ‖ξ‖ < l ∨ r < H a * ‖ξ‖ := by
    rcases hx with hx | hx
    · have h := mul_le_mul_of_nonneg_left (norm_add_le (ξ - x) x) (hH a).le
      rw [sub_add_cancel, mul_add] at h
      exact Or.inl (by linarith only [h, hs, hx, hρ])
    · have h := mul_le_mul_of_nonneg_left (norm_add_le (x - ξ) ξ) (hH a).le
      rw [sub_add_cancel, norm_sub_rev x ξ, mul_add] at h
      exact Or.inr (by linarith only [h, hs, hx, hρ])
  refine ⟨fun z ↦ ⟨?_, ?_⟩, fun f p ↦ ?_⟩
  · exact levelMetricComplementTimeJetAmplitude_eq_zero_of_plateau
      hH hcont hlo hhi hc hC hr hEll hl hu hop y₀ z (Or.inl rfl)
  · exact levelMetricComplementTimeJetAmplitude_eq_zero_of_plateau
      hH hcont hlo hhi hc hC hr hEll hl hu hop y₀ z (Or.inr rfl)
  · apply levelScaledWeylPoissonAmplitude_eq_zero_of_plateau_buffer
      (div_pos hρ (hH a)) hξ _ p
    simp_rw [← mul_div_assoc]
    exact levelMetricComplementWeylAmplitude_plateau_ball (hH a) hlo hhi hc hC hr
      (hEll a) hl hu y₀ (hx.imp le_of_lt le_of_lt)


private theorem commonPlateau_radianPhase (y z : Space) :
    radianPhase (κ • y) z = shiftPhase z y := by
  rw [radianPhase, shiftPhase, real_inner_smul_left, real_inner_comm y z]

/-- An arbitrary positive integrable shift weight can be absorbed into the
measure without changing the reconstructed symbol or its zero-shift value
in the integral. -/
theorem weylShiftSymbol_weighted_levelGapShiftAmplitude
    {f : Space → Space → ℂ} {e : Space → ℂ} {W : Space → ℝ}
    (hWm : Measurable W) (hW : ∀ z, 0 < W z)
    (y ξ : Space) (hf : ContDiff ℝ 8 (fun x ↦ f x ξ - e ξ))
    (hs : HasCompactSupport (fun x ↦ f x ξ - e ξ)) :
    weylShiftSymbol (Σ.withDensity fun z ↦ ENNReal.ofReal (W z))
      (fun z η ↦ levelGapShiftAmplitude f e z η / (W z : ℂ)) (κ • y) ξ = f y ξ := by
  unfold weylShiftSymbol
  rw [integral_withDensity_eq_integral_toReal_smul hWm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _]
  refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans
    (integral_levelGapShiftAmplitude f e y ξ hf hs)
  rw [ENNReal.toReal_ofReal (hW z).le, Complex.real_smul, commonPlateau_radianPhase,
    ← mul_div_assoc, mul_comm (W z : ℂ), div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (hW z).ne')]

private theorem commonPlateau_metricSq_eq (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (y ξ : Space) :
    levelMetricSq (levelScheduleMetric g a y) (H a • ξ) =
      H a ^ 2 * (∑ i, ∑ j, g i j (a, y) * ξ i * ξ j) := by
  simp only [levelScheduleMetric_sq, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A strict physical metric plateau persists locally in time and in both
symbol variables. The same scalar complement determines all those jets. -/
theorem physicalLevelMetricComplement_eventually_const_of_metric_plateau
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j))
    {a lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) {y ξ : Space}
    (h : levelMetricSq (levelScheduleMetric g a y) (H a • ξ) < lo ^ 2 ∨
      hi ^ 2 < levelMetricSq (levelScheduleMetric g a y) (H a • ξ)) :
    ∃ b : ℝ, physicalLevelMetricComplement H g lo hi =ᶠ[𝓝 ((a, y), ξ)] fun _ ↦ b := by
  let s := fun p : ST × Space ↦ H p.1.1 ^ 2 *
    ∑ i, ∑ j, g i j p.1 * p.2 i * p.2 j
  have hs : Continuous s :=
    ((hH.comp (continuous_fst.comp continuous_fst)).pow 2).mul
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (((hg i j).comp continuous_fst).mul
          ((EuclideanSpace.proj i).continuous.comp continuous_snd)).mul
          ((EuclideanSpace.proj j).continuous.comp continuous_snd))
  rw [commonPlateau_metricSq_eq] at h
  rcases h with h | h
  · refine ⟨1, ?_⟩
    filter_upwards [hs.continuousAt.eventually_lt continuousAt_const h] with p hp
    exact physicalLevelMetricComplement_eq_one hlo hhi hp.le
  · refine ⟨0, ?_⟩
    filter_upwards [continuousAt_const.eventually_lt hs.continuousAt h] with p hp
    exact physicalLevelMetricComplement_eq_zero hlo hhi hp.le

/-- Both principal row symbols use the fixed-frequency derivatives of the
low complement and the same two Poisson commutators. The spatial variable
here is the one in the synthesis phase. -/
@[expose] def levelGapPrincipalRowSymbols
    (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a : ℝ)
    (F G D : Space × Space → ℂ) (y ξ : Space) : ℂ × ℂ :=
  let q := fun p : Space × Space ↦
    (physicalLevelMetricComplement H g lo hi ((a, κ⁻¹ • p.1), p.2) : ℂ)
  let qₜ := fun t ↦ physicalLevelMetricComplement H g lo hi ((t, κ⁻¹ • y), ξ)
  let v := 2 * ((deriv qₜ a : ℝ) : ℂ) + highSignedHamilton F q (y, ξ) / Complex.I
  (v, v * D (y, ξ) - (H a : ℂ) * (((deriv (deriv qₜ) a : ℝ) : ℂ) +
    F (y, ξ) * ((deriv qₜ a : ℝ) : ℂ) + highSignedHamilton G q (y, ξ) / Complex.I))

/-- On a strict local plateau the time terms and both spatial Poisson
brackets of the physical principal rows vanish. -/
theorem levelGapPrincipalRowSymbols_eq_zero_of_metric_plateau
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j))
    {a lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) {y ξ : Space}
    (h : levelMetricSq (levelScheduleMetric g a (κ⁻¹ • y)) (H a • ξ) < lo ^ 2 ∨
      hi ^ 2 < levelMetricSq (levelScheduleMetric g a (κ⁻¹ • y)) (H a • ξ))
    (F G D : Space × Space → ℂ) :
    levelGapPrincipalRowSymbols H g lo hi a F G D y ξ = (0, 0) := by
  obtain ⟨b, hb⟩ := physicalLevelMetricComplement_eventually_const_of_metric_plateau
    hH hg hlo hhi h
  let q := fun p : Space × Space ↦
    (physicalLevelMetricComplement H g lo hi ((a, κ⁻¹ • p.1), p.2) : ℂ)
  let qₜ := fun t ↦ physicalLevelMetricComplement H g lo hi ((t, κ⁻¹ • y), ξ)
  have hspace : q =ᶠ[𝓝 (y, ξ)] fun _ ↦ (b : ℂ) := by
    have hm : Continuous (fun p : Space × Space ↦ ((a, κ⁻¹ • p.1), p.2)) :=
      (continuous_const.prodMk ((continuous_const_smul κ⁻¹).comp continuous_fst)).prodMk continuous_snd
    have ht : Tendsto (fun p : Space × Space ↦ ((a, κ⁻¹ • p.1), p.2))
        (𝓝 (y, ξ)) (𝓝 ((a, κ⁻¹ • y), ξ)) := hm.continuousAt
    exact (hb.comp_tendsto ht).mono fun _ hp ↦ congrArg Complex.ofReal hp
  have htime : qₜ =ᶠ[𝓝 a] fun _ ↦ b := by
    have hm : Continuous (fun t : ℝ ↦ ((t, κ⁻¹ • y), ξ)) :=
      (continuous_id.prodMk continuous_const).prodMk continuous_const
    exact hm.continuousAt.preimage_mem_nhds hb
  have hq : fderiv ℝ q (y, ξ) = 0 := by
    rw [hspace.fderiv_eq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (x := (y, ξ)) (b : ℂ)).fderiv
  have h₁ : deriv qₜ a = 0 := htime.deriv.eq_of_nhds.trans (deriv_const _ _)
  have h₂ : deriv (deriv qₜ) a = 0 := htime.deriv.deriv.eq_of_nhds.trans (by simp)
  have hbracket (A : Space × Space → ℂ) : highSignedHamilton A q (y, ξ) = 0 := by
    simp only [highSignedHamilton, hq, zero_apply, mul_zero,
      sub_zero, Finset.sum_const_zero]
  change (2 * ((deriv qₜ a : ℝ) : ℂ) + highSignedHamilton F q (y, ξ) / Complex.I,
    (2 * ((deriv qₜ a : ℝ) : ℂ) + highSignedHamilton F q (y, ξ) / Complex.I) * D (y, ξ) -
      (H a : ℂ) * (((deriv (deriv qₜ) a : ℝ) : ℂ) + F (y, ξ) * ((deriv qₜ a : ℝ) : ℂ) +
        highSignedHamilton G q (y, ξ) / Complex.I)) = (0, 0)
  simp only [h₁, h₂, hbracket, Complex.ofReal_zero, mul_zero, zero_mul, zero_div,
    add_zero, sub_zero]

/-- Before quantization, multiplication by the scalar Hill square factor
preserves each of the two physical principal row symbols. -/
theorem levelGapPrincipalRowSymbols_mul_commonCutoff
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (hn : 0 < n (σ i)) (hw : 0 < w (σ i))
    (V : ℝ → ℝ) (S : ℝ → Mat) (θ : ℝ → ℝ)
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j))
    (a : ℝ) (y ξ : Space)
    (hg₀ : 0 ≤ levelMetricSq (levelScheduleMetric g a y) (H a • ξ))
    (F G D : Space × Space → ℂ) :
    let K := fun j ↦ n (σ j) / κ
    let width := fun j ↦ w (σ j) / κ
    let χ := levelGapCommonCutoff n w σ i V S H θ g a y ξ
    let rs := levelGapPrincipalRowSymbols H g (levelTransitionLo K width i)
      (levelTransitionHi K width i) a F G D (κ • y) ξ
    (rs.1 * χ = rs.1 ∧ rs.2 * χ = rs.2) ∧
      (rs.1 ≠ 0 → χ = 1) ∧ (rs.2 ≠ 0 → χ = 1) := by
  intro K width χ rs
  have hκ : 0 < κ := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨hlo, hlow, hhigh, _, _⟩ :=
    levelTransition_bounds (i := i) (K := K) (width := width)
      (div_pos hn hκ) (div_pos hw hκ)
  have hlo₀ := (half_pos (show 0 < K i from div_pos hn hκ)).le.trans hlo.le
  have hhi := hlow.trans hhigh
  let s := Real.sqrt (levelMetricSq (levelScheduleMetric g a y) (H a • ξ))
  by_cases hs : s ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i)
  · have hχ : χ = 1 := levelGapCommonCutoff_eq_one_on_cycleSchedule n w σ i hw V S H θ g a y ξ hs
    simp only [hχ, mul_one, true_and, implies_true]
  · have hs' : s < levelTransitionLo K width i ∨ levelTransitionHi K width i < s := by
      change ¬ (_ ≤ s ∧ s ≤ _) at hs
      push Not at hs
      by_cases h : levelTransitionLo K width i ≤ s
      · exact Or.inr (hs h)
      · exact Or.inl (lt_of_not_ge h)
    have hy : κ⁻¹ • (κ • y) = y := by rw [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    have hp : levelMetricSq (levelScheduleMetric g a y) (H a • ξ) <
          levelTransitionLo K width i ^ 2 ∨
        levelTransitionHi K width i ^ 2 <
          levelMetricSq (levelScheduleMetric g a y) (H a • ξ) := by
      rcases hs' with h | h
      · have hh := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
        exact Or.inl ((Real.sq_sqrt hg₀) ▸ hh)
      · have hh := pow_lt_pow_left₀ h (hlo₀.trans hhi.le) (by decide : (2 : ℕ) ≠ 0)
        exact Or.inr ((Real.sq_sqrt hg₀) ▸ hh)
    have hz : rs = (0, 0) :=
      levelGapPrincipalRowSymbols_eq_zero_of_metric_plateau hH hg hlo₀ hhi
        (by rw [hy]; exact hp) F G D
    rw [hz]
    simp only [zero_mul, ne_eq, not_true_eq_false, false_implies, and_self]


/-- Reconstruction with a zero second shift leaves the one-shift symbol
unchanged. This places a localized physical symbol in the pair API. -/
theorem weylPairShiftSymbol_dirac_zero (μ : Measure Space) [SFinite μ]
    (q : Space → Space → ℂ) (y ξ : Space) :
    weylPairShiftSymbol μ (Measure.dirac 0) (fun p η ↦ q p.1 η) y ξ =
      weylShiftSymbol μ q y ξ := by
  unfold weylPairShiftSymbol weylShiftSymbol
  have h (p : Space × Space) :
      radianPhase y (p.1 + p.2) * q p.1 ξ =
        (radianPhase y p.1 * q p.1 ξ) * radianPhase y p.2 := by
    rw [radianPhase_add]
    ring
  calc
    _ = ∫ p : Space × Space, (radianPhase y p.1 * q p.1 ξ) * radianPhase y p.2
        ∂(μ.prod (Measure.dirac 0)) := integral_congr_ae (.of_forall h)
    _ = _ := by
      rw [integral_prod_mul (fun z ↦ radianPhase y z * q z ξ) (radianPhase y)]
      simp only [integral_dirac, radianPhase, inner_zero_right, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero, mul_one]

/-- Both pair reconstructions, with a zero second shift, use one weighted
Hill cutoff. The pointwise product and the two implications are the exact
symbol premises for gap insertion. -/
theorem levelGapPrincipalRows_pair_symbol_insertion
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (hn : 0 < n (σ i)) (hw : 0 < w (σ i))
    (V : ℝ → ℝ) (S : ℝ → Mat) (θ : ℝ → ℝ)
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ j k, Continuous (g j k))
    (a : ℝ) (y₀ : Space) (F G D : Space × Space → ℂ)
    (hg₀ : ∀ y ξ, 0 ≤ levelMetricSq (levelScheduleMetric g a y) (H a • ξ))
    {W : Space → ℝ} (hWm : Measurable W) (hW : ∀ z, 0 < W z) :
    let K := fun j ↦ n (σ j) / κ
    let width := fun j ↦ w (σ j) / κ
    let χ := levelGapCommonCutoff n w σ i V S H θ g a
    let rs := levelGapPrincipalRowSymbols H g (levelTransitionLo K width i)
      (levelTransitionHi K width i) a F G D
    let vel := fun y ξ ↦ (rs (κ • y) ξ).1
    let disp := fun y ξ ↦ (rs (κ • y) ξ).2
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (W z)
    let amp := fun f z ξ ↦ levelGapShiftAmplitude f (f y₀) z ξ / (W z : ℂ)
    (∀ f ∈ ({χ, vel, disp} : Set (Space → Space → ℂ)), ∀ ξ,
      ContDiff ℝ 8 (fun x ↦ f x ξ - f y₀ ξ) ∧
        HasCompactSupport (fun x ↦ f x ξ - f y₀ ξ)) →
    ∀ Y ξ,
      let q := weylShiftSymbol μ (amp χ) Y ξ
      let v := weylPairShiftSymbol μ (Measure.dirac 0)
        (fun p η ↦ amp vel p.1 η) Y ξ
      let d := weylPairShiftSymbol μ (Measure.dirac 0)
        (fun p η ↦ amp disp p.1 η) Y ξ
      (v * q = v ∧ d * q = d) ∧ (v ≠ 0 → q = 1) ∧ (d ≠ 0 → q = 1) := by
  intro K width χ rs vel disp μ amp hdata Y ξ q v d
  let y := κ⁻¹ • Y
  have hy : κ • y = Y := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (mul_pos zero_lt_two Real.pi_pos).ne', one_smul]
  have hrec (f : Space → Space → ℂ) (hf : f ∈ ({χ, vel, disp} : Set (Space → Space → ℂ))) :
      weylShiftSymbol μ (amp f) Y ξ = f y ξ := by
    rw [← hy]
    exact weylShiftSymbol_weighted_levelGapShiftAmplitude hWm hW y ξ
      (hdata f hf ξ).1 (hdata f hf ξ).2
  have hq : q = χ y ξ := hrec χ (Or.inl rfl)
  have hv : v = vel y ξ :=
    (weylPairShiftSymbol_dirac_zero μ (amp vel) Y ξ).trans (hrec vel (Or.inr (Or.inl rfl)))
  have hd : d = disp y ξ :=
    (weylPairShiftSymbol_dirac_zero μ (amp disp) Y ξ).trans (hrec disp (Or.inr (Or.inr rfl)))
  rw [hq, hv, hd]
  exact levelGapPrincipalRowSymbols_mul_commonCutoff n w σ i hn hw V S θ hH hg
    a y ξ (hg₀ y ξ) F G D


/-- The phase-coordinate row symbols vanish uniformly on buffered frequency
balls outside the enlarged annulus. Consequently their compact Fourier
representations vanish there at all shifts, including zero. -/
theorem exists_levelGapPrincipalRows_pair_buffer
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ j k, Continuous (g j k))
    {a lo hi c C K Cb : ℝ} (hHa : 0 < H a)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hC : 0 < C)
    (hEll : ∀ y ν : Space,
      c * ‖ν‖ ^ 2 ≤ (∑ i, ∑ j, g i j (a, y) * ν i * ν j) ∧
        (∑ i, ∑ j, g i j (a, y) * ν i * ν j) ≤ C * ‖ν‖ ^ 2)
    (houter : 0 < 2 * Cb * K - H a)
    (hlow : C * (K / (2 * Cb)) ^ 2 < lo ^ 2)
    (hhigh : hi ^ 2 < c * (2 * Cb * K - H a) ^ 2)
    (y₀ : Space) (F G D : Space × Space → ℂ) (W : Space → ℝ) :
    let rs := levelGapPrincipalRowSymbols H g lo hi a F G D
    let vel := fun y ξ ↦ (rs (κ • y) ξ).1
    let disp := fun y ξ ↦ (rs (κ • y) ξ).2
    ∃ ρ > (0 : ℝ), ∀ x ∉ enlargedAnnularBand (H a) K Cb,
      ∀ p : Space × Space, ∀ ξ, ‖ξ - x‖ ≤ ρ / H a →
        levelGapShiftAmplitude vel (vel y₀) p.1 ξ / (W p.1 : ℂ) = 0 ∧
        levelGapShiftAmplitude disp (disp y₀) p.1 ξ / (W p.1 : ℂ) = 0 := by
  intro rs vel disp
  obtain ⟨l, r, ρ, hr, hρ, hl, hu, hx⟩ :=
    exists_levelGap_common_plateau_buffer hHa houter hlow hhigh
  refine ⟨ρ, hρ, fun x hxG p ξ hξ ↦ ?_⟩
  have hscaled : H a * ‖ξ - x‖ ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ hHa).mp hξ
  have hop : H a * ‖ξ‖ < l ∨ r < H a * ‖ξ‖ := by
    rcases hx x hxG with h | h
    · have ht := mul_le_mul_of_nonneg_left (norm_add_le (ξ - x) x) hHa.le
      rw [sub_add_cancel, mul_add] at ht
      exact Or.inl (by linarith only [ht, hscaled, h, hρ])
    · have ht := mul_le_mul_of_nonneg_left (norm_add_le (x - ξ) ξ) hHa.le
      rw [sub_add_cancel, norm_sub_rev x ξ, mul_add] at ht
      exact Or.inr (by linarith only [ht, hscaled, h, hρ])
  have hm (y : Space) : levelMetricSq (levelScheduleMetric g a y) (H a • ξ) < lo ^ 2 ∨
      hi ^ 2 < levelMetricSq (levelScheduleMetric g a y) (H a • ξ) := by
    rw [commonPlateau_metricSq_eq]
    rcases hop with h | h
    · left
      calc
        _ ≤ H a ^ 2 * (C * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hEll y ξ).2 (sq_nonneg _)
        _ = C * (H a * ‖ξ‖) ^ 2 := by ring
        _ < C * l ^ 2 := mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ h (mul_nonneg hHa.le (norm_nonneg _)) (by decide)) hC
        _ ≤ _ := hl
    · right
      calc
        _ ≤ c * r ^ 2 := hu
        _ < c * (H a * ‖ξ‖) ^ 2 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hr (by decide)) hc
        _ = H a ^ 2 * (c * ‖ξ‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hEll y ξ).1 (sq_nonneg _)
  have hκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hz (y : Space) : rs (κ • y) ξ = (0, 0) :=
    levelGapPrincipalRowSymbols_eq_zero_of_metric_plateau hH hg hlo hhi
      (by rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]; exact hm y) F G D
  have hv (y : Space) : vel y ξ = 0 := congrArg Prod.fst (hz y)
  have hd (y : Space) : disp y ξ = 0 := congrArg Prod.snd (hz y)
  simp only [levelGapShiftAmplitude_eq_atom_of_const hv (hv y₀),
    levelGapShiftAmplitude_eq_atom_of_const hd (hd y₀), ite_self, zero_div, and_self]


private theorem levelGap_synthesis_jets {μ : Measure Space} [IsFiniteMeasure μ]
    {q : Space → Space → ℂ} {P : Space × Space → ℂ} {m : ℝ}
    (hq : WeylAmplitudeBounds q m) (hμ : Integrable (fun z : Space ↦ ‖z‖) μ)
    (hP : Differentiable ℝ P) (hrec : ∀ y ξ, weylShiftSymbol μ q y ξ = P (y, ξ))
    (y ξ e : Space) :
    Integrable (signedFrequencyJet q y ξ e) μ ∧
    Integrable (signedSpaceJet q y ξ e) μ ∧
    fderiv ℝ P (y, ξ) (0, e) = (∫ z, signedFrequencyJet q y ξ e z ∂μ) ∧
    fderiv ℝ P (y, ξ) (e, 0) = ∫ z, signedSpaceJet q y ξ e z ∂μ := by
  have hd z := (hq.contDiff z).differentiable (by norm_num)
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hm (x : Space) : Measurable (fun z ↦ q z x) :=
    hq.measurable.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable (fun z ↦ fderiv ℝ (q z) ξ e) :=
    measurable_weyl_fderiv_apply hq.measurable hd measurable_id measurable_const measurable_const
  let b := fun t : ℝ ↦ hq.C₁ * japaneseBracket (ξ + t • e) ^ (m - 1) * ‖e‖
  have hb : Continuous b := by
    exact (continuous_const.mul
      (((lipschitzWith_japaneseBracket (E := Space)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).rpow_const
        (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))).mul continuous_const
  let s := {t : ℝ | b t < b 0 + 1}
  have hs : s ∈ 𝓝 (0 : ℝ) := hb.continuousAt.eventually_lt continuousAt_const (by linarith)
  have hbnd (z : Space) (t : ℝ) (ht : t ∈ s) :
      ‖fderiv ℝ (q z) (ξ + t • e) e‖ ≤ b 0 + 1 :=
    (((fderiv ℝ (q z) (ξ + t • e)).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (hq.norm_fderiv_le z _) (norm_nonneg e))).trans
        (le_of_lt ht)
  have hi : Integrable (fun z ↦ q z ξ) μ :=
    (integrable_const _).mono' (hm ξ).aestronglyMeasurable (.of_forall fun z ↦ hq.norm_le z ξ)
  have hz : Integrable (fun z ↦ ‖z‖ * ‖q z ξ‖) μ :=
    (hμ.mul_const (hq.C₀ * japaneseBracket ξ ^ m)).mono'
      (continuous_norm.aestronglyMeasurable.mul (hm ξ).aestronglyMeasurable.norm)
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hq.norm_le z ξ) (norm_nonneg z))
  have hfreq := hasDerivAt_weylShiftSymbol_frequency
    (ξ := ξ) (e := e) (y := y) (bound := fun _ ↦ b 0 + 1) hs
    (.of_forall fun t ↦ (hm (ξ + t • e)).aestronglyMeasurable)
    hi hf.aestronglyMeasurable (.of_forall hbnd) (integrable_const _)
    (.of_forall fun z t _ ↦ hd z _)
  have hspace := hasDerivAt_weylShiftSymbol_space y ξ e hi hz
  simp_rw [hrec] at hfreq hspace
  have hline (x : Space) : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x)
  have hfreqP := (hP (y, ξ + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) y) (hline ξ))
  have hspaceP := (hP (y + (0 : ℝ) • e, ξ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.prodMk (hline y) (hasDerivAt_const (0 : ℝ) ξ))
  simp only [zero_smul, add_zero, Function.comp_def] at hfreqP hspaceP
  refine ⟨?_, ?_, hfreqP.unique hfreq, hspaceP.unique hspace⟩
  · unfold signedFrequencyJet
    refine (integrable_const (b 0 + 1)).mono' (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    have h0 : (0 : ℝ) ∈ s := by change b 0 < b 0 + 1; linarith
    simpa only [norm_mul, norm_radianPhase, one_mul, zero_smul, add_zero] using hbnd z 0 h0
  · unfold signedSpaceJet
    have hinner : Measurable (fun z : Space ↦ Complex.I * (inner ℝ e z : ℂ)) := by fun_prop
    refine (hz.const_mul ‖e‖).mono' (hp.aestronglyMeasurable.mul
      (hinner.aestronglyMeasurable.mul (hm ξ).aestronglyMeasurable)) (.of_forall fun z ↦ ?_)
    simp only [norm_mul, norm_radianPhase, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e z) (norm_nonneg (q z ξ))

/-- First-order Weyl synthesis applies to both differential factors in
the level commutator, including the quadratic displacement coefficient. -/
theorem weylPairShiftSymbol_levelGap_poisson
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {Q F : Space × Space → ℂ} {m j : ℝ}
    (hq : WeylAmplitudeBounds q m) (hf : WeylAmplitudeBounds f j)
    (hμ : Integrable (fun z : Space ↦ ‖z‖) μ)
    (hν : Integrable (fun z : Space ↦ ‖z‖) ν)
    (hQ : Differentiable ℝ Q) (hF : Differentiable ℝ F)
    (hqrec : ∀ y ξ, weylShiftSymbol μ q y ξ = Q (y, ξ))
    (hfrec : ∀ y ξ, weylShiftSymbol ν f y ξ = F (y, ξ)) (y ξ : Space) :
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude q f) y ξ =
      -highSignedHamilton F Q (y, ξ) := by
  have hqj e := levelGap_synthesis_jets hq hμ hQ hqrec y ξ e
  have hfj e := levelGap_synthesis_jets hf hν hF hfrec y ξ e
  exact weyl_pair_poisson_eq_neg_highSignedHamilton y ξ
    (fun e ↦ (hqj e).1) (fun e ↦ (hqj e).2.1)
    (fun e ↦ (hfj e).1) (fun e ↦ (hfj e).2.1)
    (fun e ↦ (hqj e).2.2.1) (fun e ↦ (hqj e).2.2.2)
    (fun e ↦ (hfj e).2.2.1) (fun e ↦ (hfj e).2.2.2)


/-- The compact amplitude of the zeroth jet is the metric complement used
in the physical commutator. -/
theorem levelMetricComplementTimeJetAmplitude_zero
    (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a : ℝ)
    (y₀ z ξ : Space) :
    levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 0 z ξ =
      levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ := by
  simp only [levelMetricComplementTimeJetAmplitude, iteratedDeriv_zero,
    levelMetricComplementWeylAmplitude, levelGapShiftAmplitude, compactWeylShiftAmplitude]

/-- Synthesizing the principal factors of the physical commutator yields
the two row symbols. The velocity Poisson term has the sign of the
commutator with the differential coefficient on the left. Its right
product with the scaled drift enters the displacement row. -/
theorem levelGapPrincipalRowSymbols_eq_synthesis
    {ν : Measure Space} [IsFiniteMeasure ν]
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (lo hi a : ℝ) (y₀ : Space)
    {W : Space → ℝ} (hWm : Measurable W) (hW : ∀ z, 0 < W z) (hWi : Integrable W Σ)
    {f k d : Space → Space → ℂ} {F G D : Space × Space → ℂ} {m₁ m₂ : ℝ}
    (hf : WeylAmplitudeBounds f m₁) (hk : WeylAmplitudeBounds k m₂)
    (hν : Integrable (fun z : Space ↦ ‖z‖) ν)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hfrec : ∀ y ξ, weylShiftSymbol ν f y ξ = F (y, ξ))
    (hkrec : ∀ y ξ, weylShiftSymbol ν k y ξ = G (y, ξ))
    (hdrec : ∀ y ξ, weylShiftSymbol ν d y ξ = D (y, ξ)) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (W z)
    let jphys := fun j y ξ ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ)
    let q := fun j z ξ ↦ levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j z ξ / (W z : ℂ)
    (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun y ↦ jphys j y ξ - jphys j y₀ ξ) ∧
      HasCompactSupport (fun y ↦ jphys j y ξ - jphys j y₀ ξ)) →
    WeylAmplitudeBounds (q 0) 0 →
    Integrable (fun z : Space ↦ ‖z‖) μ →
    ∀ y ξ,
      let Y := κ • y
      let J := fun j ↦ weylShiftSymbol μ (q j) Y ξ
      let P := fun b ↦ weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (q 0) b) Y ξ / Complex.I
      let v := 2 * J 1 - P f
      let u := v * weylShiftSymbol ν d Y ξ - (H a : ℂ) *
        (J 2 + weylPairShiftSymbol μ ν (fun p η ↦ q 1 p.1 η * f p.2 η) Y ξ - P k)
      (v, u) = levelGapPrincipalRowSymbols H g lo hi a F G D Y ξ := by
  intro μ jphys q hdata hq hμ y ξ Y J P v u
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hWi.hasFiniteIntegral
  have hκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hJ (j : ℕ) (hj : j ≤ 2) (x η : Space) :
      weylShiftSymbol μ (q j) (κ • x) η = jphys j x η :=
    weylShiftSymbol_weighted_levelGapShiftAmplitude hWm hW x η
      (hdata j hj η).1 (hdata j hj η).2
  let Q := fun p : Space × Space ↦
    (physicalLevelMetricComplement H g lo hi ((a, κ⁻¹ • p.1), p.2) : ℂ)
  have hQ : Differentiable ℝ Q := by
    have hm : ContDiff ℝ ∞ (fun p : Space × Space ↦ ((a, κ⁻¹ • p.1), p.2)) :=
      (contDiff_const.prodMk ((contDiff_const_smul κ⁻¹).comp contDiff_fst)).prodMk contDiff_snd
    exact (Complex.ofRealCLM.contDiff.comp
      ((contDiff_physicalLevelMetricComplement hH hg lo hi).comp hm)).differentiable (by simp)
  have hqrec (x η : Space) : weylShiftSymbol μ (q 0) x η = Q (x, η) := by
    have hx : κ • (κ⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
    simpa only [hx, jphys, iteratedDeriv_zero, id_eq, Q] using hJ 0 (by decide) (κ⁻¹ • x) η
  have hPf : P f = -highSignedHamilton F Q (Y, ξ) / Complex.I := by
    dsimp only [P]
    rw [weylPairShiftSymbol_levelGap_poisson hq hf hμ hν hQ hF hqrec hfrec]
  have hPk : P k = -highSignedHamilton G Q (Y, ξ) / Complex.I := by
    dsimp only [P]
    rw [weylPairShiftSymbol_levelGap_poisson hq hk hμ hν hQ hG hqrec hkrec]
  have hJ₁ : J 1 = jphys 1 y ξ := hJ 1 (by decide) y ξ
  have hJ₂ : J 2 = jphys 2 y ξ := hJ 2 (by decide) y ξ
  have hY : κ⁻¹ • Y = y := by
    dsimp only [Y]
    rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]
  dsimp only [u, v]
  rw [weyl_pair_shift_symbol_mul, hfrec, hdrec, hPf, hPk, hJ₁, hJ₂,
    show weylShiftSymbol μ (q 1) Y ξ = jphys 1 y ξ from hJ₁]
  simp only [levelGapPrincipalRowSymbols, jphys, iteratedDeriv_succ, iteratedDeriv_zero,
    hY, neg_div, sub_neg_eq_add, Q, mul_comm _ (F (Y, ξ))]

end NLW
