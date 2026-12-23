module

public import NLW.Scalar.LowCoefficient
public import NLW.Scalar.CoefficientHigh
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Scalar.ThresholdMonotone
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Weighted coefficient slice estimates

At a fixed time, the low-frequency part uses the unweighted coefficient
estimate. The complementary part uses the prescribed derivative order for
that stage and the delay inequality to pay for the threshold weight.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Frequencies strictly below the first scaled threshold. Equality belongs to the high part. -/
@[expose] def coefficientLowSet (freq : X → ℝ) (H c : ℝ) : Set X :=
  {x | H * freq x < c}

/-- The Fourier profile of a coefficient with the fixed-time multiplier `W_+ d₄`. -/
@[expose] noncomputable def coefficientSliceProfile (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H : ℝ) (freq : X → ℝ) (U : X → E) : X → E :=
  fun x ↦ (thresholdWeightPlus levels K Δ F₀ C H (freq x) * thresholdD4 H (freq x)) • U x

private theorem memLp_and_lpNorm_le_of_norm_le_smul
    {μ : Measure X} {f g : X → E} {A : ℝ}
    (hg : MemLp g 2 μ) (hf : AEStronglyMeasurable f μ) (hA : 0 ≤ A)
    (hfg : ∀ x, ‖f x‖ ≤ A * ‖g x‖) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ A * lpNorm g 2 μ := by
  have hscaled := hg.const_smul A
  have hnorm : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(A • g) x‖ :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hA] using hfg x
  refine ⟨hscaled.of_le hf hnorm, ?_⟩
  calc
    lpNorm f 2 μ ≤ lpNorm (A • g) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hscaled.eLpNorm_ne_top (eLpNorm_mono_ae hf hnorm)
    _ = A * lpNorm g 2 μ := by
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hA]

private theorem thresholdD4_le_of_scaled_freq_lt {H x c : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hx : 0 ≤ x) (hc : H * x < c) :
    thresholdD4 H x ≤ 1 + c ^ 4 := by
  have hH5 : H ^ (5 : ℕ) ≤ H := pow_le_of_le_one hH.le hH₁ (by decide)
  exact add_le_add_right (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hH.le _) hx)
    ((mul_le_mul_of_nonneg_right hH5 hx).trans hc.le) 4) 1

/-- An explicit delay can pay for any finite nonnegative coefficient constant
when the derivative estimate leaves a strictly positive exponent gap. -/
private theorem exists_scale_for_pos_gap {A gap : ℝ} (hgap : 0 < gap) :
    ∃ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ H, 0 < H → H ≤ ε → A * H ^ gap ≤ 1 := by
  let B : ℝ := max 1 A
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  refine ⟨B⁻¹ ^ gap⁻¹, ⟨Real.rpow_pos_of_pos (inv_pos.mpr hB) _,
    Real.rpow_le_one (inv_nonneg.mpr hB.le) (inv_le_one_of_one_le₀ hB₁) (inv_nonneg.mpr hgap.le)⟩,
    ?_⟩
  intro H hH hHε
  calc
    A * H ^ gap ≤ B * (B⁻¹ ^ gap⁻¹) ^ gap :=
      mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hH.le hHε hgap.le)
        (Real.rpow_nonneg hH.le _) hB.le
    _ = 1 := by
      rw [← Real.rpow_mul (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hgap.ne',
        Real.rpow_one, mul_inv_cancel₀ hB.ne']

/-- For each stage and derivative constant, all sufficiently small positive scales
satisfy the delay inequality used for the high-frequency estimate. -/
theorem exists_scale_for_coefficient_delay (i : ℕ) (c M : ℝ) :
    let n := 365 + i
    ∃ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ H, 0 < H → H ≤ ε →
      (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M *
        H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1 :=
  exists_scale_for_pos_gap (sub_pos.mpr (coefficient_high_order_bounds i).2)

/-- Splitting at the first scaled threshold gives the weighted Fourier slice
bound for one coefficient. The low input is its unweighted low projection.
The high input is the full Fourier norm with `n` spatial derivatives, where
`n = 365 + i` at stage `i`. The delay absorbs the resulting high-frequency
constant in the strict exponent surplus above `180`. -/
theorem coefficient_slice_bound
    {μ : Measure X} {levels : Finset ℕ} {K Δ : ℕ → ℝ} {freq : X → ℝ} {U : X → E}
    {F₀ C H K₁ M B : ℝ} {i : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (hK : ∀ j ∈ levels, K₁ ≤ K j) (hcount : levels.card ≤ i)
    (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hfreq : Measurable freq) (hfreq₀ : ∀ x, 0 ≤ freq x)
    (hU : AEStronglyMeasurable U μ)
    (hLow : MemLp ((coefficientLowSet freq H (K₁ / C)).indicator U) 2 μ)
    (hB : lpNorm ((coefficientLowSet freq H (K₁ / C)).indicator U) 2 μ ≤ B)
    (hDeriv : MemLp (fun x ↦ freq x ^ (365 + i : ℕ) • U x) 2 μ)
    (hM : lpNorm (fun x ↦ freq x ^ (365 + i : ℕ) • U x) 2 μ ≤
      M * H ^ (-2 - ((365 + i : ℕ) : ℝ) / 2))
    (hDelay :
      ((K₁ / C) ^ (-((365 + i : ℕ) : ℝ)) + (K₁ / C) ^ (4 - ((365 + i : ℕ) : ℝ))) *
        M * H ^ (((365 + i : ℕ) : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) :
    MemLp (coefficientSliceProfile levels K Δ F₀ C H freq U) 2 μ ∧
      lpNorm (coefficientSliceProfile levels K Δ F₀ C H freq U) 2 μ ≤
        Real.exp F₀ * ((1 + (K₁ / C) ^ 4) * B + H ^ (180 : ℝ)) := by
  let c := K₁ / C
  let n := 365 + i
  let S := coefficientLowSet freq H c
  let V := coefficientSliceProfile levels K Δ F₀ C H freq U
  let D : X → E := fun x ↦ freq x ^ n • U x
  let A : ℝ := c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))
  let L : ℝ := Real.exp F₀ * (1 + c ^ 4)
  let T : ℝ := Real.exp F₀ * A * H ^ ((n : ℝ) - (i : ℝ) / 32)
  have hc : 0 < c := div_pos hK₁ (zero_lt_one.trans_le hC)
  have hA : 0 ≤ A := add_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hc.le _)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hT : 0 ≤ T :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) hA) (Real.rpow_nonneg hH.le _)
  have hS : MeasurableSet S := measurableSet_lt (measurable_const.mul hfreq) measurable_const
  have hV : AEStronglyMeasurable V μ := by
    have hw : Measurable (fun x ↦ thresholdWeightPlus levels K Δ F₀ C H (freq x) *
        thresholdD4 H (freq x)) :=
      ((measurable_thresholdWeight levels K Δ F₀ C⁻¹ H).mul
        (continuous_thresholdD4 H).measurable).comp hfreq
    exact hw.aestronglyMeasurable.smul hU
  have hlow : ∀ x, ‖S.indicator V x‖ ≤ L * ‖S.indicator U x‖ := by
    intro x
    by_cases hx : x ∈ S
    · have hx' : H * freq x < c := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      change ‖(thresholdWeightPlus levels K Δ F₀ C H (freq x) *
        thresholdD4 H (freq x)) • U x‖ ≤ L * ‖U x‖
      rw [thresholdWeightPlus_eq_exp_of_lt hC hK hx', norm_smul,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (thresholdD4_pos H _).le)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (thresholdD4_le_of_scaled_freq_lt hH hH₁ (hfreq₀ x) hx')
          (Real.exp_nonneg _)) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, mul_zero]
  have hhigh : ∀ x, ‖Sᶜ.indicator V x‖ ≤ T * ‖D x‖ := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_notMem (show x ∉ Sᶜ from fun h ↦ h hx), norm_zero]
      exact mul_nonneg hT (norm_nonneg _)
    have hx' : c ≤ H * freq x := le_of_not_gt hx
    have hxpos : 0 < freq x := pos_of_mul_pos_right (hc.trans_le hx') hH.le
    have hcard : (levels.card : ℝ) ≤ i := Nat.cast_le.mpr hcount
    have hw : thresholdWeightPlus levels K Δ F₀ C H (freq x) ≤
        Real.exp F₀ * H ^ (-(i : ℝ) / 32) :=
      (thresholdWeight_le_exp_mul_rpow (s := C⁻¹) hH hH₁ hΔ).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hH hH₁
          (by linarith only [hcard])) (Real.exp_nonneg _))
    have hd := rpow_neg_mul_thresholdD4_le hH hH₁ hc hx'
      (coefficient_high_order_bounds i).1
    have hpow : freq x ^ (n : ℕ) * freq x ^ (-(n : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero]
    have hd' : thresholdD4 H (freq x) ≤ A * H ^ (n : ℝ) * freq x ^ n := by
      calc
        _ = freq x ^ n * (freq x ^ (-(n : ℝ)) * thresholdD4 H (freq x)) := by
          rw [← mul_assoc, hpow, one_mul]
        _ ≤ _ := by
          exact (mul_le_mul_of_nonneg_left hd (pow_nonneg hxpos.le n)).trans_eq
            (mul_comm _ _)
    rw [Set.indicator_of_mem (show x ∈ Sᶜ from hx)]
    change ‖(thresholdWeightPlus levels K Δ F₀ C H (freq x) *
      thresholdD4 H (freq x)) • U x‖ ≤ T * ‖(freq x ^ n) • U x‖
    have hw₀ : 0 ≤ thresholdWeightPlus levels K Δ F₀ C H (freq x) := Real.exp_nonneg _
    rw [norm_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hw₀ (thresholdD4_pos H _).le),
      Real.norm_of_nonneg (pow_nonneg hxpos.le _)]
    calc
      _ ≤ ((Real.exp F₀ * H ^ (-(i : ℝ) / 32)) *
          (A * H ^ (n : ℝ) * freq x ^ n)) * ‖U x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hw hd' (thresholdD4_pos H _).le
          (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hH.le _))) (norm_nonneg _)
      _ = _ := by
        dsimp [T]
        rw [sub_eq_neg_add, Real.rpow_add hH]
        ring_nf
  obtain ⟨hLm, hLn⟩ := memLp_and_lpNorm_le_of_norm_le_smul hLow
    (hV.indicator hS) hL hlow
  obtain ⟨hTm, hTn⟩ := memLp_and_lpNorm_le_of_norm_le_smul hDeriv
    (hV.indicator hS.compl) hT hhigh
  have hsplit : S.indicator V + Sᶜ.indicator V = V := by
    ext x
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (show x ∉ Sᶜ from fun h ↦ h hx)]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ Sᶜ from hx)]
  have hTbound : T * lpNorm D 2 μ ≤ Real.exp F₀ * H ^ (180 : ℝ) := by
    calc
      _ ≤ T * (M * H ^ (-2 - (n : ℝ) / 2)) := mul_le_mul_of_nonneg_left hM hT
      _ = (Real.exp F₀ * A * M) * (H ^ ((n : ℝ) - (i : ℝ) / 32) *
          H ^ (-2 - (n : ℝ) / 2)) := by dsimp [T]; ring_nf
      _ = (Real.exp F₀ * H ^ (180 : ℝ)) *
          (A * M * H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180)) := by
        rw [← Real.rpow_add hH, show (n : ℝ) - (i : ℝ) / 32 + (-2 - (n : ℝ) / 2) =
            180 + ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) by ring_nf, Real.rpow_add hH]
        ring_nf
      _ ≤ _ := mul_le_of_le_one_right
        (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hH.le _)) hDelay
  constructor
  · change MemLp V 2 μ
    rw [← hsplit]
    exact hLm.add hTm
  change lpNorm V 2 μ ≤ _
  rw [← hsplit]
  calc
    _ ≤ lpNorm (S.indicator V) 2 μ + lpNorm (Sᶜ.indicator V) 2 μ :=
      lpNorm_add_le hLm (by norm_num)
    _ ≤ L * B + Real.exp F₀ * H ^ (180 : ℝ) :=
      add_le_add (hLn.trans (mul_le_mul_of_nonneg_left hB hL)) (hTn.trans hTbound)
    _ = _ := by dsimp [L, c]; ring_nf

/-- The two weighted slice estimates of Section 9.4 for the residual and one nonlinear coefficient.
The residual's low profile is of order `H ^ 199`. The nonlinear coefficient's low profile is
uniformly bounded. Each profile has its own stage derivative constant and corresponding delay
inequality. -/
theorem residual_and_coefficient_slice_bounds
    {μ : Measure X} {levels : Finset ℕ} {K Δ : ℕ → ℝ} {freq : X → ℝ} {Rhat Chat : X → E}
    {F₀ C H K₁ M_R M_C B_R B_C : ℝ} {i : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (hK : ∀ j ∈ levels, K₁ ≤ K j) (hcount : levels.card ≤ i)
    (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hfreq : Measurable freq) (hfreq₀ : ∀ x, 0 ≤ freq x)
    (hR : AEStronglyMeasurable Rhat μ) (hChat : AEStronglyMeasurable Chat μ)
    (hLowR : MemLp ((coefficientLowSet freq H (K₁ / C)).indicator Rhat) 2 μ)
    (hLowC : MemLp ((coefficientLowSet freq H (K₁ / C)).indicator Chat) 2 μ)
    (hBR : lpNorm ((coefficientLowSet freq H (K₁ / C)).indicator Rhat) 2 μ ≤
      B_R * H ^ (199 : ℝ))
    (hBC : lpNorm ((coefficientLowSet freq H (K₁ / C)).indicator Chat) 2 μ ≤ B_C)
    (hDerivR : MemLp (fun x ↦ freq x ^ (365 + i : ℕ) • Rhat x) 2 μ)
    (hDerivC : MemLp (fun x ↦ freq x ^ (365 + i : ℕ) • Chat x) 2 μ)
    (hMR : lpNorm (fun x ↦ freq x ^ (365 + i : ℕ) • Rhat x) 2 μ ≤
      M_R * H ^ (-2 - ((365 + i : ℕ) : ℝ) / 2))
    (hMC : lpNorm (fun x ↦ freq x ^ (365 + i : ℕ) • Chat x) 2 μ ≤
      M_C * H ^ (-2 - ((365 + i : ℕ) : ℝ) / 2))
    (hDelayR : let n := 365 + i; let c := K₁ / C
      (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M_R *
        H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1)
    (hDelayC : let n := 365 + i; let c := K₁ / C
      (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M_C *
        H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) :
    let R := coefficientSliceProfile levels K Δ F₀ C H freq Rhat
    let Cl := coefficientSliceProfile levels K Δ F₀ C H freq Chat
    MemLp R 2 μ ∧ MemLp Cl 2 μ ∧
      lpNorm R 2 μ ≤ Real.exp F₀ * ((1 + (K₁ / C) ^ 4) * B_R + 1) * H ^ (180 : ℝ) ∧
      lpNorm Cl 2 μ ≤ Real.exp F₀ * ((1 + (K₁ / C) ^ 4) * B_C + 1) := by
  obtain ⟨hRm, hRn⟩ := coefficient_slice_bound hH hH₁ hC hK₁ hK hcount hΔ hfreq hfreq₀ hR
    hLowR hBR hDerivR hMR hDelayR
  obtain ⟨hCm, hCn⟩ := coefficient_slice_bound hH hH₁ hC hK₁ hK hcount hΔ hfreq hfreq₀ hChat
    hLowC hBC hDerivC hMC hDelayC
  have hBR₀ : 0 ≤ B_R :=
    nonneg_of_mul_nonneg_left (lpNorm_nonneg.trans hBR) (Real.rpow_pos_of_pos hH _)
  have hd₄ : 0 ≤ 1 + (K₁ / C) ^ (4 : ℕ) := by positivity
  have hres : H ^ (199 : ℝ) ≤ H ^ (180 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hcoef : H ^ (180 : ℝ) ≤ 1 := Real.rpow_le_one hH.le hH₁ (by norm_num)
  refine ⟨hRm, hCm, hRn.trans ?_, hCn.trans ?_⟩
  · calc
      _ ≤ Real.exp F₀ * ((1 + (K₁ / C) ^ 4) * (B_R * H ^ (180 : ℝ)) +
          H ^ (180 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hres hBR₀) hd₄) _) (Real.exp_nonneg _)
      _ = _ := by ring_nf
  · exact mul_le_mul_of_nonneg_left (add_le_add_right hcoef _) (Real.exp_nonneg _)

end NLW
