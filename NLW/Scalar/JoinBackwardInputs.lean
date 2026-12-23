module

public import NLW.Scalar.JoinError
public import NLW.Scalar.JoinedSchedule

import all NLW.Scalar.BackwardSlope
import NLW.Scalar.JoinErrorDelay
import NLW.Scalar.JoinedErrorWeights

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Backward input bounds for the joined source

The complementary joining multiplier acts on the same decoded source and schedule as the four
backward wave weights in Section 9.3.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal SchwartzMap Topology

namespace NLW

variable {A t K : ℕ → ℝ} {h δ γ C : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "f" => smoothLevelLimit γ (δ / 32) A t
local notation "B" => (fun i ↦ A i - Real.sqrt (A i))
local notation "N[" hB "]" => (fun a ↦ Finset.card (sourceActiveLevels B hB a))
local notation "W[" hB "]" =>
  sourcePlusWeight (sourceActiveLevels B hB) K (smoothStageIncrement A t δ) (fun a ↦ γ * a) H C

/-- The actual complementary joining multiplier applied to a Fourier source. -/
@[expose] noncomputable def joinBackwardSource (χ : 𝓢(Space, ℂ)) (h δ : ℝ)
    (F : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  (1 - (joinSymbol h δ z : ℂ) - joinError χ h δ z.1 z.2) * F z

/-- Split the actual complementary multiplier into the cutoff and smoothing
parts at each of the backward source weights. -/
theorem terminalInputProfile_joinBackwardSource_eq_add (χ : 𝓢(Space, ℂ))
    (F : ℝ × Space → ℂ) (p : ℤ × ℤ) :
    terminalInputProfile h δ γ A t p (fun _ ↦ 1) (joinBackwardSource χ h δ F) =
      terminalInputProfile h δ γ A t p (fun z ↦ 1 - joinSymbol h δ z) F +
        terminalInputProfile h δ γ A t p (fun _ ↦ 1)
          (fun z ↦ -joinError χ h δ z.1 z.2 * F z) := by
  funext z
  simp only [Pi.add_apply, terminalInputProfile, joinBackwardSource, one_smul,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The cutoff part vanishes below the fourth inverse power of the scale. -/
theorem terminalInputProfile_one_sub_joinSymbol_eq_zero
    (hh : 0 < h) {z : ℝ × Space} (hH : H z.1 < 1)
    (hz : japaneseBracket z.2 < H z.1 ^ (-4 : ℤ))
    (p : ℤ × ℤ) (F : ℝ × Space → ℂ) :
    terminalInputProfile h δ γ A t p (fun z ↦ 1 - joinSymbol h δ z) F z = 0 := by
  have he : joinSymbol h δ z = 1 := by
    by_contra hne
    exact hz.not_ge (inv_pow_four_le_japaneseBracket_of_joinSymbol_ne_one hh hH hne)
  rw [terminalInputProfile, he, sub_self, zero_smul, smul_zero]

/-- The full exponential costs at most the active-count power of the inverse
scale relative to the plus weight, at every frequency on a nonnegative slice. -/
theorem exp_smoothLevelLimit_le_sourcePlusWeight_mul_rpow
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) {z : ℝ × Space} (ha : 0 ≤ z.1) :
    Real.exp (f z.1) ≤ W[hB] z * H z.1 ^ (-((N[hB] z.1 : ℝ) / 32)) := by
  have hbase : Real.exp (γ * z.1) ≤ W[hB] z := by
    rw [sourcePlusWeight, thresholdWeightPlus, thresholdWeight, Real.exp_le_exp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha).1)
  have hH : 0 < H z.1 := mul_pos hh (Real.exp_pos _)
  rw [Real.rpow_def_of_pos hH]
  calc
    _ = Real.exp (γ * z.1) * Real.exp (f z.1 - γ * z.1) := by
      rw [← Real.exp_add, add_comm, sub_add_cancel]
    _ ≤ Real.exp (γ * z.1) *
        Real.exp (Real.log (H z.1) * (-((N[hB] z.1 : ℝ) / 32))) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.exp_nonneg _)
      have hcost := smoothLevelLimit_sub_le_active_card ht hA hB hh hh₁ hδ ha γ
      rw [Real.log_inv] at hcost
      convert hcost using 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg _)

/-- The actual complementary symbol preserves almost-everywhere strong
measurability of a Fourier source. -/
theorem aestronglyMeasurable_joinBackwardSource
    {μ : Measure (ℝ × Space)} (χ : 𝓢(Space, ℂ)) {F : ℝ × Space → ℂ}
    (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (joinBackwardSource χ h δ F) μ := by
  have hp : Measurable (fun z ↦ (joinSymbol h δ z : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_joinSymbol h δ)
  exact ((measurable_const.sub hp).sub (measurable_joinError χ h δ)).aestronglyMeasurable.mul hF

/-- A single set of time and stage delays suffices for all four backward
input bounds for the complementary joined source. The constants are uniform
over the schedules satisfying the delays. For each prescribed scale power,
the smoothing part retains that power and uses only the full-frequency
source norm. -/
theorem exists_joinBackwardSource_input_delays (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ (aStar : ℝ) (b : ℕ → ℝ), a₀ ≤ aStar ∧ 0 ≤ aStar ∧ (∀ i, b₀ i ≤ b i) ∧
      ∀ R : ℕ, ∃ D : ℝ, 1 ≤ D ∧
        ∀ (A t K : ℕ → ℝ) (γ C : ℝ),
          (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) → Tendsto A atTop atTop →
          let starts := fun i ↦ A i - Real.sqrt (A i)
          ∀ (hB : Tendsto starts atTop atTop), Monotone starts → (∀ i, b i ≤ starts i) →
          1 ≤ C → (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ starts i) →
          ∀ (μ : Measure (ℝ × Space)), (∀ᵐ z ∂μ, aStar < z.1) → ∀ u : Lp ℂ 2 μ,
            let exponent := smoothLevelLimit γ (δ / 32) A t
            let plus := sourcePlusWeight (sourceActiveLevels starts hB) K
              (smoothStageIncrement A t δ) (fun a ↦ γ * a) H C
            let F := sourceDecode H exponent plus u
            let P := fun p ↦ terminalInputProfile h δ γ A t p (fun _ ↦ 1)
              (joinBackwardSource χ h δ F)
            (∀ p ∈ backwardWavePairs, MemLp (P p) 2 μ ∧
              lpNorm (P p) 2 μ ≤ sourceXNorm μ H exponent plus u +
                (D * H aStar ^ R) * sourceX0 μ H plus F) ∧
            (∑ p ∈ backwardWavePairs, lpNorm (P p) 2 μ) ≤
              4 * (1 + D * H aStar ^ R) * sourceXNorm μ H exponent plus u := by
  obtain ⟨aStar, b, haStar, hb, herror⟩ :=
    exists_join_error_delay_bounds χ hχ (max a₀ 0) b₀ hh hδ
  have haStar₀ := (le_max_right a₀ 0).trans haStar
  refine ⟨aStar, b, (le_max_left a₀ 0).trans haStar, haStar₀, hb, ?_⟩
  intro R
  obtain ⟨D, hD, herror⟩ := herror 0 4 (R + 4)
  refine ⟨D, hD, ?_⟩
  intro A t K γ C ht hA hlim starts hB hmono hb' hC hdelay μ ha u exponent plus F P
  have hcut := memLp_terminalInputProfile_one_sub_joinSymbol (γ := γ)
    ht hA hlim hB hh hh₁ hδ hC hdelay
    (ha.mono fun _ hz ↦ haStar₀.trans_lt hz) u
  have hW : ∀ᵐ z ∂μ, Real.exp (exponent z.1) ≤ plus z *
      H z.1 ^ (-(((sourceActiveLevels starts hB z.1).card : ℝ) / 32)) :=
    ha.mono fun _ hz ↦ exp_smoothLevelLimit_le_sourcePlusWeight_mul_rpow
      ht hA hB hh hh₁ hδ.le (haStar₀.trans hz.le)
  have he : ∀ᵐ z ∂μ,
      H z.1 ^ (-(((sourceActiveLevels starts hB z.1).card : ℝ) / 32)) *
        ‖joinError χ h δ z.1 z.2‖ ≤
      D * H z.1 ^ (R + 4) * (japaneseBracket z.2 ^ (4 : ℕ))⁻¹ := by
    filter_upwards [ha] with z hz
    simpa only [iteratedDeriv_zero, neg_div] using herror starts hB hmono hb' z.1 hz.le z.2
  have herr := memLp_terminalInputProfile_neg_joinError χ ht hlim hB hh hh₁ hδ
    haStar₀ (zero_le_one.trans hD) R ha hW he u
  have hp (p : ℤ × ℤ) (hpair : p ∈ backwardWavePairs) :
      MemLp (P p) 2 μ ∧ lpNorm (P p) 2 μ ≤ sourceXNorm μ H exponent plus u +
        (D * H aStar ^ R) * sourceX0 μ H plus F := by
    obtain ⟨h₁, h₁norm⟩ := hcut p hpair
    obtain ⟨h₂, h₂norm⟩ := herr p hpair
    dsimp only [P]
    rw [terminalInputProfile_joinBackwardSource_eq_add]
    exact ⟨h₁.add h₂, (lpNorm_add_le h₁ fact_one_le_two_ennreal.elim).trans
      (add_le_add h₁norm h₂norm)⟩
  refine ⟨hp, ?_⟩
  have h0 : sourceX0 μ H plus F ≤ sourceXNorm μ H exponent plus u :=
    le_add_of_nonneg_right lpNorm_nonneg
  have hfactor : 0 ≤ D * H aStar ^ R :=
    mul_nonneg (zero_le_one.trans hD) (pow_nonneg (mul_nonneg hh.le (Real.exp_nonneg _)) _)
  have hcard : backwardWavePairs.card = 4 := by
    norm_num [backwardWavePairs, Finset.card_insert_of_notMem]
  calc
    _ ≤ ∑ _p ∈ backwardWavePairs, (1 + D * H aStar ^ R) * sourceXNorm μ H exponent plus u := by
      apply Finset.sum_le_sum
      intro p hpair
      rw [add_mul, one_mul]
      exact (hp p hpair).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 hfactor))
    _ = _ := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

end NLW
