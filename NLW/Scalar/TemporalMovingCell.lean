module

public import NLW.Scalar.TemporalCover
public import NLW.Scalar.TemporalFreeze
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Moving weights on temporal cells

The weight is frozen only in time. The dyadic endpoint enters the cell scale
used in the frozen estimate, while all weights use the actual frequency.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

local notation "ST" => ℝ × Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A t K : ℕ → ℝ} {γ h δ s s₁ s₂ : ℝ}

/-- The moving temporal multiplier, the sum of the actual frequency and the inverse source scale. -/
@[expose] noncomputable def sourceTemporalMultiplier (h δ b freq : ℝ) : ℝ :=
  freq + (sourceScheduleScale h δ b)⁻¹

/-- A joint profile with the moving schedule weight and `p` inverse temporal factors. -/
@[expose] noncomputable def sourceTemporalWeightedProfile
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s : ℝ) (p : ℕ) (f : ST → E) (z : ST) : E :=
  (smoothScheduleWeight hB t K γ h δ s z.1 (japaneseBracket z.2) *
    (sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2))⁻¹ ^ p) • f z

/-- A joint profile with the weight evaluated at time `b` and the actual frequency,
and with `p` inverse factors of the constant cell scale `M`. -/
@[expose] noncomputable def sourceTemporalFrozenProfile
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s b M : ℝ) (p : ℕ) (f : ST → E) (z : ST) : E :=
  (smoothScheduleWeight hB t K γ h δ s b (japaneseBracket z.2) * M⁻¹ ^ p) • f z

private theorem lintegral_sq_smul_le {μ : Measure ST} {R : Set ST}
    (hR : MeasurableSet R) {u v : ST → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ z ∈ R, 0 ≤ u z) (h : ∀ z ∈ R, u z ≤ c * v z) (f : ST → E) :
    (∫⁻ z in R, ‖u z • f z‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal (c ^ 2) * (∫⁻ z in R, ‖v z • f z‖ₑ ^ (2 : ℕ) ∂μ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hR
  intro z hz
  have hnorm : ‖u z • f z‖ ≤ c * ‖v z • f z‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hu z hz), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((h z hz).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) hc
  have hs := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  simpa only [mul_pow, ENNReal.ofReal_pow (norm_nonneg _) 2,
    ENNReal.ofReal_mul (sq_nonneg c), ofReal_norm] using hs

/-- At sufficiently late starts, each rectangle has a squared weighted integral
sandwich. The moving output with threshold `s` is bounded by four times the
frozen integral with threshold `s₁`. The frozen integral in turn is bounded
by `4 ^ p` times the moving integral with threshold `s₂`. -/
theorem exists_sourceTimeCell_weighted_lintegral_sandwich
    (hh : 0 < h) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hs₂ : 0 < s₂) (hss₁ : s₁ ≤ s) (hs₁s₂ : s₂ < s₁) :
    ∃ T : ℝ, ∀ {A t K : ℕ → ℝ}
      (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i b, A i - Real.sqrt (A i) ≤ b →
        K i ≤ Real.log (sourceScheduleScale h δ b)⁻¹ ^ (1 / 16 : ℝ)) →
      ∀ a, T ≤ a → ∀ (μ : Measure ST) (m k : ℕ)
        (j : Fin (sourceCellCount h δ a m k)) (p : ℕ) (f : ST → E),
      let R := sourceTimeCell h δ a m k j ×ˢ sourceDyadicShell japaneseBracket k
      let b := sourceTimeNode h δ a m
      let M := sourceCellFrequency h δ a m k
      let W := sourceTemporalWeightedProfile hB t K γ h δ
      let F := sourceTemporalFrozenProfile hB t K γ h δ s₁ b M
      (∫⁻ z in R, ‖W s p f z‖ₑ ^ (2 : ℕ) ∂μ) ≤
        4 * (∫⁻ z in R, ‖F p f z‖ₑ ^ (2 : ℕ) ∂μ) ∧
      (∫⁻ z in R, ‖F p f z‖ₑ ^ (2 : ℕ) ∂μ) ≤
        (4 : ℝ≥0∞) ^ p * (∫⁻ z in R, ‖W s₂ p f z‖ₑ ^ (2 : ℕ) ∂μ) := by
  obtain ⟨T, hT⟩ := exists_smoothScheduleWeight_time_sandwich (r := 1) hh hδ hγ
    le_rfl hs₂ (by simpa only [one_mul] using hss₁) (by simpa only [one_mul] using hs₁s₂)
  obtain ⟨T', hT'⟩ := eventually_atTop.mp (eventually_sourceTimeInterval_scale_small hh hδ)
  refine ⟨max T T', ?_⟩
  intro A t K hB ht hgap hK₀ hK hcap a ha μ m k j p f R b M W F
  have hb : T ≤ b := ((le_max_left _ _).trans ha).trans (by
    change a ≤ sourceTimeNode h δ a m
    rw [← sourceTimeNode_zero h δ a]
    exact (strictMono_sourceTimeNode hh).monotone (Nat.zero_le m))
  have hsub : sourceTimeCell h δ a m k j ⊆ sourceTimeInterval h δ a m := by
    rw [← iUnion_sourceTimeCell hh m k]
    exact subset_iUnion _ j
  have hR : MeasurableSet R := measurableSet_sourceTimeCell_prod_shell
    lipschitzWith_japaneseBracket.continuous.measurable h δ a m k j
  have hMpos : 0 < M := by
    change 0 < (2 : ℝ) ^ k + (h * Real.exp (-δ * b))⁻¹
    positivity
  have hM := (inv_pos.mpr hMpos).le
  have hscale (c : ℝ) : 0 < sourceScheduleScale h δ c := mul_pos hh (Real.exp_pos _)
  have hμ (z : ST) : 0 < sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2) :=
    add_pos (japaneseBracket_pos z.2) (inv_pos.mpr (hscale z.1))
  have hμpos (z : ST) : 0 ≤ (sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2))⁻¹ :=
    (inv_pos.mpr (hμ z)).le
  have hweight (q c freq : ℝ) : 0 ≤ smoothScheduleWeight hB t K γ h δ q c freq :=
    (Real.exp_pos _).le
  have hcomp (z : ST) (hz : z ∈ R) :
      let freq := japaneseBracket z.2
      let u := (sourceTemporalMultiplier h δ z.1 freq)⁻¹
      smoothScheduleWeight hB t K γ h δ s z.1 freq ≤
        2 * smoothScheduleWeight hB t K γ h δ s₁ b freq ∧
      smoothScheduleWeight hB t K γ h δ s₁ b freq ≤
        smoothScheduleWeight hB t K γ h δ s₂ z.1 freq ∧
      u ≤ M⁻¹ ∧ M⁻¹ ≤ 2 * u := by
    have hztime := hsub hz.1
    change b < z.1 ∧ z.1 ≤ sourceTimeNode h δ a (m + 1) at hztime
    have htime : z.1 ∈ Icc b (b + 2 * sourceScheduleScale h δ b) :=
      ⟨hztime.1.le, (sourceTimeNode_succ h δ a m) ▸ hztime.2⟩
    have hfreq := (japaneseBracket_pos z.2).le
    obtain ⟨hw₁, hw₂, hu₁, _⟩ :=
      hT hB ht hgap hK₀ hK hcap b hb z.1 htime _ _ hfreq hfreq
        (by rw [one_mul]) (by rw [one_mul])
    have hdyadic := (source_schedule_mu_inv_dyadic (δ := δ) (a := b) hh k hz.2).1
    refine ⟨hw₁, hw₂, hu₁.trans hdyadic, ?_⟩
    -- Bound the two summands of the moving multiplier on the same cell.
    have hratio := (sourceTimeInterval_scale_ratio hh hδ.le
      (hT' a ((le_max_right _ _).trans ha)) (hsub hz.1)).2
    have hinv : (sourceScheduleScale h δ z.1)⁻¹ ≤ 2 * (sourceScheduleScale h δ b)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (hscale z.1) (hscale b), one_mul]
      exact (div_le_iff₀ (hscale z.1)).mp hratio
    have hfreq_upper : japaneseBracket z.2 ≤ 2 * (2 : ℝ) ^ k := by
      have hup : japaneseBracket z.2 < (2 : ℝ) ^ (k + 1) := hz.2.2
      simpa only [pow_succ, mul_comm] using hup.le
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hMpos (hμ z), one_mul]
    change japaneseBracket z.2 + (sourceScheduleScale h δ z.1)⁻¹ ≤
      2 * ((2 : ℝ) ^ k + (sourceScheduleScale h δ b)⁻¹)
    rw [mul_add]
    exact add_le_add hfreq_upper hinv
  constructor
  · have hbnd := lintegral_sq_smul_le (μ := μ) hR (c := 2) (by norm_num)
      (u := fun z ↦ smoothScheduleWeight hB t K γ h δ s z.1 (japaneseBracket z.2) *
        (sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2))⁻¹ ^ p)
      (v := fun z ↦ smoothScheduleWeight hB t K γ h δ s₁ b (japaneseBracket z.2) * M⁻¹ ^ p)
      (fun z _ ↦ mul_nonneg (hweight ..) (pow_nonneg (hμpos z) _))
      (fun z hz ↦ by
        rw [← mul_assoc]
        exact mul_le_mul (hcomp z hz).1
          (pow_le_pow_left₀ (hμpos z) (hcomp z hz).2.2.1 p)
          (pow_nonneg (hμpos z) _) (mul_nonneg (by norm_num) (hweight ..))) f
    change (∫⁻ z in R, ‖W s p f z‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 : ℕ)) * (∫⁻ z in R, ‖F p f z‖ₑ ^ (2 : ℕ) ∂μ) at hbnd
    norm_num at hbnd
    exact hbnd
  · have hbnd := lintegral_sq_smul_le (μ := μ) hR (c := (2 : ℝ) ^ p) (by positivity)
      (u := fun z ↦ smoothScheduleWeight hB t K γ h δ s₁ b (japaneseBracket z.2) * M⁻¹ ^ p)
      (v := fun z ↦ smoothScheduleWeight hB t K γ h δ s₂ z.1 (japaneseBracket z.2) *
        (sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2))⁻¹ ^ p)
      (fun z _ ↦ mul_nonneg (hweight ..) (pow_nonneg hM _))
      (fun z hz ↦ by
        have hp := pow_le_pow_left₀ hM (hcomp z hz).2.2.2 p
        rw [mul_pow] at hp
        rw [mul_left_comm]
        exact mul_le_mul (hcomp z hz).2.1 hp (pow_nonneg hM _) (hweight ..)) f
    change (∫⁻ z in R, ‖F p f z‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal (((2 : ℝ) ^ p) ^ (2 : ℕ)) *
        (∫⁻ z in R, ‖W s₂ p f z‖ₑ ^ (2 : ℕ) ∂μ) at hbnd
    rw [← pow_mul, Nat.mul_comm, pow_mul, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2 ^ 2)] at hbnd
    norm_num at hbnd
    exact hbnd

/-- The frozen rectangle estimate at scale `M⁻¹` gives the moving cell
estimate required by `memLp_and_lpNorm_sq_le_of_weighted_temporal_cell`. -/
theorem exists_sourceTimeCell_moving_bound_of_frozen
    (hh : 0 < h) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hs₂ : 0 < s₂) (hss₁ : s₁ ≤ s) (hs₁s₂ : s₂ < s₁) :
    ∃ T : ℝ, ∀ {A t K : ℕ → ℝ}
      (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i b, A i - Real.sqrt (A i) ≤ b →
        K i ≤ Real.log (sourceScheduleScale h δ b)⁻¹ ^ (1 / 16 : ℝ)) →
      ∀ a, T ≤ a → ∀ (μ : Measure ST) (m k : ℕ)
        (j : Fin (sourceCellCount h δ a m k)) (v g h₁ h₂ : ST → E),
      let R := sourceTimeCell h δ a m k j ×ˢ sourceDyadicShell japaneseBracket k
      let b := sourceTimeNode h δ a m
      let M := sourceCellFrequency h δ a m k
      let W := sourceTemporalWeightedProfile hB t K γ h δ
      let F := sourceTemporalFrozenProfile hB t K γ h δ s₁ b M
      (∫⁻ z in R, ‖F 1 v z‖ₑ ^ (2 : ℕ) ∂μ) ≤
        108 * (∫⁻ z in R, ‖F 0 g z‖ₑ ^ (2 : ℕ) ∂μ) +
        432 * (∫⁻ z in R, ‖F 1 h₁ z‖ₑ ^ (2 : ℕ) ∂μ) +
        1728 * (∫⁻ z in R, ‖F 2 h₂ z‖ₑ ^ (2 : ℕ) ∂μ) →
      (∫⁻ z in R, ‖W s 1 v z‖ₑ ^ (2 : ℕ) ∂μ) ≤
        432 * (∫⁻ z in R, ‖W s₂ 0 g z‖ₑ ^ (2 : ℕ) ∂μ) +
        6912 * (∫⁻ z in R, ‖W s₂ 1 h₁ z‖ₑ ^ (2 : ℕ) ∂μ) +
        110592 * (∫⁻ z in R, ‖W s₂ 2 h₂ z‖ₑ ^ (2 : ℕ) ∂μ) := by
  obtain ⟨T, hT⟩ := exists_sourceTimeCell_weighted_lintegral_sandwich (E := E)
    hh hδ hγ hs₂ hss₁ hs₁s₂
  refine ⟨T, ?_⟩
  intro A t K hB ht hgap hK₀ hK hcap a ha μ m k j v g h₁ h₂ R b M W F hfrozen
  have hsand := hT hB ht hgap hK₀ hK hcap a ha μ m k j
  have hg := (hsand 0 g).2
  have hh₁ := (hsand 1 h₁).2
  have hh₂ := (hsand 2 h₂).2
  have hbound := (hsand 1 v).1.trans (mul_le_mul_right hfrozen 4)
  have hdata := add_le_add (add_le_add (mul_le_mul_right hg 108) (mul_le_mul_right hh₁ 432))
    (mul_le_mul_right hh₂ 1728)
  have hscaled := hbound.trans (mul_le_mul_right hdata 4)
  simpa only [mul_add, pow_zero, one_mul, pow_one, ← mul_assoc,
    show (4 : ℝ≥0∞) * 108 = 432 by norm_num,
    show (4 : ℝ≥0∞) * 432 * 4 = 6912 by norm_num,
    show (4 : ℝ≥0∞) * 1728 * (4 ^ (2 : ℕ)) = 110592 by norm_num] using hscaled

end NLW
