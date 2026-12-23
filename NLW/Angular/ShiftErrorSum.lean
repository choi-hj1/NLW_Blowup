module

public import NLW.Angular.FilteredModulations
public import NLW.Angular.ShiftFourier

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Operator-norm summation of the frequency-shift cancellation

The amplitude derivative, the commutator with the left multiplier, and the
commutator with the final cone cutoff contribute separately to the error.
The harmonic series converge in the norm of bounded operators on chart L².
-/

public section

open MeasureTheory
open scoped FourierTransform InnerProductSpace NNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "𝓕₂" => Lp.fourierTransformₗᵢ Space ℂ
local notation "Harmonic" => {l : ℤ // l ≠ 0}

/-- The coefficient of the harmonic in the radial derivative of the wave. -/
@[expose] noncomputable def waveShiftRadialFactor (l : ℤ) (s : ℝ) : ℂ :=
  -Complex.I * ((l : ℝ) * s : ℝ)

/-- The bounded pure-wave contribution of the two multiplier orders. -/
@[expose] noncomputable def waveShiftPureOperator (l : ℤ) (s k₁ k₂ σ : ℝ)
    (j : Space → ℝ) (hj : Measurable j) (hjb : ∀ ξ, |j ξ| ≤ 1) : Op :=
  let E : Op := l2Modulation (waveShiftFrequency l s k₁ k₂)
  let J : Op := l2FourierCutoffCLM j hj hjb
  ((-2 * σ : ℝ) : ℂ) • (waveShiftRadialFactor l s • (E - J * E * J))

/-- On Fourier transforms the bounded pure-wave operator has the original
two-multiplier symbol, including the frequencies on the cone axis. -/
theorem wave_shift_pure_operator_fourier_ae (l : ℤ) {n s k₁ k₂ : ℝ} (σ : ℝ)
    (j : Space → ℝ) (hj : Measurable j) (hjb : ∀ ξ, |j ξ| ≤ 1) (u : L²)
    (hs : s ≠ 0) (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2)
    (hline : ∀ ξ, waveShiftDenominator s k₁ k₂ ξ = 0 → j ξ = 1) :
    waveShiftFourierProfile l n s k₁ k₂ σ 1 j (𝓕₂ u) =ᵐ[volume]
      (𝓕₂ (waveShiftPureOperator l s k₁ k₂ σ j hj hjb u) : Space → ℂ) := by
  refine (wave_shift_fourier_profile_ae l σ 1 j hj hjb (𝓕₂ u) hs hdisp hline).trans ?_
  suffices waveShiftCancelledL2 l s k₁ k₂ σ 1 j hj hjb (𝓕₂ u) =
      𝓕₂ (waveShiftPureOperator l s k₁ k₂ σ j hj hjb u) by rw [this]
  let M : Op := l2Modulation (waveShiftFrequency l s k₁ k₂)
  let J : Op := l2FourierCutoffCLM j hj hjb
  simp only [waveShiftCancelledL2, waveShiftPureOperator, LinearIsometryEquiv.symm_apply_apply]
  change _ = 𝓕₂ (((-2 * σ : ℝ) : ℂ) •
    (waveShiftRadialFactor l s • (M u - J (M (J u)))))
  simp only [J, l2FourierCutoffCLM_apply, map_smul, map_sub, smul_smul, mul_one]
  congr 1
  unfold waveShiftRadialFactor
  push_cast
  ring

/-- Weighting the amplitude before modulation is equivalent to weighting the
bounded modulated multiplication operator by the radial factor. -/
theorem modulatedCoefficientL2_waveShiftRadialFactor (w : Space) (l : ℤ) (s : ℝ)
    (a : Space → ℂ) (ha : Measurable a) {b b' : ℝ}
    (hb : ∀ x, ‖a x‖ ≤ b) (hb' : ∀ x, ‖waveShiftRadialFactor l s * a x‖ ≤ b') :
    modulatedCoefficientL2 w (fun x ↦ waveShiftRadialFactor l s * a x)
      (measurable_const.mul ha) hb' =
      waveShiftRadialFactor l s • modulatedCoefficientL2 w a ha hb := by
  ext u : 1
  apply Lp.ext
  filter_upwards [coe_modulatedCoefficientL2_ae w (fun x ↦ waveShiftRadialFactor l s * a x)
      (measurable_const.mul ha) hb' u,
    Lp.coeFn_smul (waveShiftRadialFactor l s) (modulatedCoefficientL2 w a ha hb u),
    coe_modulatedCoefficientL2_ae w a ha hb u] with x h₁ h₂ h₃
  change _ = ((waveShiftRadialFactor l s • modulatedCoefficientL2 w a ha hb u : L²) :
    Space → ℂ) x
  simp only [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, mul_assoc]

/-- The inverse-square majorant sums over the nonzero harmonics. -/
theorem summable_shift_harmonic_inverse_square :
    Summable (fun l : Harmonic ↦ 1 / (1 + |(l.1 : ℝ)|) ^ 2) := by
  have h := (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective
    (fun _ _ h ↦ Subtype.ext h : Function.Injective (Subtype.val : Harmonic → ℤ))
  apply h.of_nonneg_of_le (fun _ ↦ by positivity)
  intro l
  change 1 / (1 + |(l.1 : ℝ)|) ^ 2 ≤ 1 / (l.1 : ℝ) ^ 2
  rw [← sq_abs (l.1 : ℝ)]
  have hl : (l.1 : ℝ) ≠ 0 := by exact_mod_cast l.property
  exact one_div_le_one_div_of_le (pow_pos (abs_pos.mpr hl) 2)
    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)

private theorem shift_harmonic_polynomial_div (l : Harmonic) (p : ℕ) :
    (1 + |(l.1 : ℝ)|) ^ p / (1 + |(l.1 : ℝ)|) ^ (p + 2) =
      1 / (1 + |(l.1 : ℝ)|) ^ 2 := by
  rw [pow_add]
  rw [div_mul_cancel_left₀ (pow_ne_zero p (by positivity)), one_div]

private theorem norm_waveShiftRadialFactor_le (l : ℤ) (s : ℝ) :
    ‖waveShiftRadialFactor l s‖ ≤ |s| * (1 + |(l : ℝ)|) := by
  rw [waveShiftRadialFactor, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm |(l : ℝ)|]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg s)

private theorem tsum_sandwich {κ : Type*} (J : Op) (f : κ → Op) (hf : Summable f) :
    (∑' k, J * f k * J) = J * (∑' k, f k) * J := by
  rw [(hf.mul_left J).tsum_mul_right J, hf.tsum_mul_left J]

private theorem summable_sandwich {κ : Type*} (J : Op) (f : κ → Op)
    (hf : Summable fun k ↦ ‖f k‖) : Summable fun k ↦ J * f k * J :=
  ((hf.mul_left (‖J‖ * ‖J‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
    calc
      ‖J * f k * J‖ ≤ (‖J‖ * ‖f k‖) * ‖J‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖J‖ * ‖J‖) * ‖f k‖ := mul_right_comm _ _ _).of_norm

private theorem norm_sum_tsum_shift_residual_le {ι κ : Type*} (S : Finset ι)
    (C W : ι → κ → Op) (J : ι → Op) (c : ℂ)
    (hW : ∀ i ∈ S, Summable fun k ↦ ‖W i k‖)
    (g : κ → ℝ) (hg : Summable g) (K : ι → ℝ)
    (h : ∀ i ∈ S, ∀ k, ‖C i k - c • (W i k - J i * W i k * J i)‖ ≤ K i * g k) :
    (∀ i ∈ S, Summable (C i)) ∧
    ‖(∑ i ∈ S, ∑' k, C i k) -
      c • (∑ i ∈ S, ((∑' k, W i k) - J i * (∑' k, W i k) * J i))‖ ≤
      (∑ i ∈ S, K i) * ∑' k, g k := by
  let F (i : ι) (k : κ) := c • (W i k - J i * W i k * J i)
  have herror (i : ι) (hi : i ∈ S) : Summable fun k ↦ ‖C i k - F i k‖ :=
    (hg.mul_left (K i)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (h i hi)
  have hF (i : ι) (hi : i ∈ S) : Summable (F i) :=
    ((hW i hi).of_norm.sub (summable_sandwich (J i) (W i) (hW i hi))).const_smul c
  have hC (i : ι) (hi : i ∈ S) : Summable (C i) := by
    have he := (herror i hi).of_norm.add (hF i hi)
    simpa only [sub_add_cancel] using he
  refine ⟨hC, ?_⟩
  have hsum (i : ι) (hi : i ∈ S) :
      (∑' k, (C i k - F i k)) =
        (∑' k, C i k) - c • ((∑' k, W i k) - J i * (∑' k, W i k) * J i) := by
    have hw := (hW i hi).of_norm
    have hj := summable_sandwich (J i) (W i) (hW i hi)
    rw [(hC i hi).tsum_sub (hF i hi)]
    congr 1
    simp only [F, (hw.sub hj).tsum_const_smul c, hw.tsum_sub hj, tsum_sandwich _ _ hw]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← hsum i hi]
  exact (norm_tsum_le_tsum_norm (herror i hi)).trans
    (((herror i hi).tsum_le_tsum (h i hi) (hg.mul_left _)).trans_eq tsum_mul_left)

private theorem shift_residual_algebra (A E J D B : Op) (c β : ℂ) :
    D + B + A * (c • (β • (E - J * E * J))) -
      c • ((β • (A * E)) - J * (β • (A * E)) * J) =
    D + B + c • (β • ((J * A - A * J) * E * J)) := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_assoc, smul_sub]
  abel

local notation "ω[" l "]" => (1 + |((l : Harmonic).1 : ℝ)|)

/-- The sum of the original harmonic contributions differs from
`-2σ ∑ᵢ (Wᵢ - Jᵢ Wᵢ Jᵢ)` by an operator of order `ε^(7/8)` in norm.

The individual identity records the amplitude derivative and the movement
through the left multiplier. The final cutoff commutator is estimated before
multiplying by the radial harmonic coefficient. Each error allows an arbitrary
fixed polynomial loss, paid for by taking the indicated decay order. -/
theorem norm_sum_tsum_wave_shift_error_le {ι : Type*} (S : Finset ι)
    {ε : ℝ} (σ : ℝ) (s k₁ k₂ : ι → ℝ)
    (j : ι → Space → ℝ) (hj : ∀ i, Measurable (j i)) (hjb : ∀ i ξ, |j i ξ| ≤ 1)
    (a : ι → Harmonic → Space → ℂ) (ha : ∀ i l, Measurable (a i l))
    (b : ι → Harmonic → ℝ) (hb : ∀ i l x, ‖a i l x‖ ≤ b i l)
    (b' : ι → Harmonic → ℝ≥0)
    (hb' : ∀ i l x, ‖waveShiftRadialFactor l.1 (s i) * a i l x‖ ≤ b' i l)
    (hsb' : ∀ i ∈ S, Summable fun l ↦ (b' i l : ℝ))
    (C D B : ι → Harmonic → Op) (K_D K_B K_J : ι → ℝ) (p_D p_B p_J : ℕ)
    (hid : ∀ i ∈ S, ∀ l : Harmonic,
      C i l = D i l + B i l +
        mulCoefficientL2CLM (a i l) (ha i l) (hb i l) *
          waveShiftPureOperator l.1 (s i) (k₁ i) (k₂ i) σ (j i) (hj i) (hjb i))
    (hD : ∀ i ∈ S, ∀ l : Harmonic, ‖D i l‖ ≤
      (ε ^ (7 / 8 : ℝ) * K_D i) * (ω[l] ^ p_D / ω[l] ^ (p_D + 2)))
    (hB : ∀ i ∈ S, ∀ l : Harmonic, ‖B i l‖ ≤
      (ε ^ (7 / 8 : ℝ) * K_B i) * (ω[l] ^ p_B / ω[l] ^ (p_B + 2)))
    (hJ : ∀ i ∈ S, ∀ l : Harmonic,
      let A := mulCoefficientL2CLM (a i l) (ha i l) (hb i l)
      let J : Op := l2FourierCutoffCLM (j i) (hj i) (hjb i)
      ‖J * A - A * J‖ ≤
        (ε ^ (7 / 8 : ℝ) * K_J i) * (ω[l] ^ p_J / ω[l] ^ (p_J + 3))) :
    let J (i : ι) : Op := l2FourierCutoffCLM (j i) (hj i) (hjb i)
    let W (i : ι) := ∑' l : Harmonic,
      modulatedCoefficientL2 (waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i))
        (fun x ↦ waveShiftRadialFactor l.1 (s i) * a i l x)
        (measurable_const.mul (ha i l)) (hb' i l)
    (∀ i ∈ S, Summable (C i)) ∧
    ‖(∑ i ∈ S, ∑' l, C i l) - ((-2 * σ : ℝ) : ℂ) •
      (∑ i ∈ S, (W i - J i * W i * J i))‖ ≤
      ε ^ (7 / 8 : ℝ) *
        (∑ i ∈ S, (K_D i + K_B i + ‖((-2 * σ : ℝ) : ℂ)‖ * |s i| * K_J i)) *
        ∑' l : Harmonic, 1 / ω[l] ^ 2 := by
  dsimp only
  let c : ℂ := ((-2 * σ : ℝ) : ℂ)
  let K (i : ι) := K_D i + K_B i + ‖c‖ * |s i| * K_J i
  rw [Finset.mul_sum]
  apply norm_sum_tsum_shift_residual_le (K := fun i ↦ ε ^ (7 / 8 : ℝ) * K i)
    (hg := summable_shift_harmonic_inverse_square)
  · intro i hi
    exact summable_norm_modulatedCoefficientL2 _ _ _ _ _ (hsb' i hi)
  · intro i hi l
    let β := waveShiftRadialFactor l.1 (s i)
    let E : Op := l2Modulation (waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i))
    let A := mulCoefficientL2CLM (a i l) (ha i l) (hb i l)
    let J : Op := l2FourierCutoffCLM (j i) (hj i) (hjb i)
    rw [hid i hi l, modulatedCoefficientL2_waveShiftRadialFactor _ _ _ _ _ (hb i l)]
    change ‖D i l + B i l + A * (c • (β • (E - J * E * J))) -
      c • ((β • (A * E)) - J * (β • (A * E)) * J)‖ ≤ _
    rw [shift_residual_algebra]
    have hJ₀ : ‖J‖ ≤ 1 := norm_l2FourierCutoffCLM_le (F := ℂ) (j i) (hj i) (hjb i)
    have hE₀ : ‖E‖ ≤ 1 := norm_l2Modulation_le (F := ℂ) _
    have hcomm : ‖(J * A - A * J) * E * J‖ ≤ ‖J * A - A * J‖ :=
      (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hJ₀).trans
          ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hE₀)))
    have hJ₁ : ‖J * A - A * J‖ ≤
        (ε ^ (7 / 8 : ℝ) * K_J i) * (ω[l] ^ p_J / ω[l] ^ (p_J + 3)) := hJ i hi l
    have hf (l : Harmonic) (p : ℕ) :
        ω[l] * (ω[l] ^ p / ω[l] ^ (p + 3)) = 1 / ω[l] ^ 2 := by
      rw [← mul_div_assoc, ← pow_succ', show p + 3 = (p + 1) + 2 by omega,
        shift_harmonic_polynomial_div]
    have hback : ‖c • (β • ((J * A - A * J) * E * J))‖ ≤
        (ε ^ (7 / 8 : ℝ) * (‖c‖ * |s i| * K_J i)) * (1 / ω[l] ^ 2) := by
      rw [norm_smul, norm_smul]
      calc
        _ ≤ ‖c‖ * ((|s i| * ω[l]) *
            ((ε ^ (7 / 8 : ℝ) * K_J i) * (ω[l] ^ p_J / ω[l] ^ (p_J + 3)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_waveShiftRadialFactor_le _ _) (hcomm.trans hJ₁)
              (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = (ε ^ (7 / 8 : ℝ) * (‖c‖ * |s i| * K_J i)) *
            (ω[l] * (ω[l] ^ p_J / ω[l] ^ (p_J + 3))) := by ring
        _ = _ := by rw [hf]
    have hD₁ := hD i hi l
    have hB₁ := hB i hi l
    rw [shift_harmonic_polynomial_div] at hD₁ hB₁
    calc
      _ ≤ (‖D i l‖ + ‖B i l‖) + ‖c • (β • ((J * A - A * J) * E * J))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := (add_le_add (add_le_add hD₁ hB₁) hback).trans_eq (by dsimp only [K]; ring)

/-- After subtracting the unfiltered wave term, the quadratic form is controlled
by the cone-counting estimate and the norm of the shift residual. The latter is
the quantity bounded by `norm_sum_tsum_wave_shift_error_le`. -/
theorem norm_inner_wave_shift_sub_unfiltered_le {ι κ : Type*}
    (S : Finset ι) (N : ℕ) (hcard : S.card ≤ 4 * N) {r ε : ℝ} (hε : 0 ≤ ε)
    (j : ι → Space → ℝ) (hj : ∀ i, Measurable (j i)) (hjb : ∀ i ξ, |j i ξ| ≤ 1)
    (hdisj : (↑S : Set ι).PairwiseDisjoint
      (fun i ↦ Function.support (j i) ∩ (Metric.closedBall (0 : Space) r)ᶜ))
    (χ : 𝓢(Space, ℂ)) (hone : ∀ ξ ∈ Metric.closedBall (0 : Space) r, χ ξ = 1)
    (hzero : ∀ ξ ∉ Metric.closedBall (0 : Space) (2 * r), χ ξ = 0)
    (w : ι → κ → Space) (hw : ∀ i ∈ S, ∀ k, 3 * r < ‖w i k‖)
    (a : ι → κ → Space → ℂ) (b d : ι → κ → ℝ≥0)
    (ha : ∀ i k, Differentiable ℝ (a i k))
    (hb : ∀ i k x, ‖a i k x‖ ≤ b i k)
    (hsb : ∀ i ∈ S, Summable fun k ↦ (b i k : ℝ))
    (hsd : ∀ i ∈ S, Summable fun k ↦ (d i k : ℝ))
    (hDa : ∀ i ∈ S, ∀ k x, ‖fderiv ℝ (a i k) x‖ ≤ ε ^ (7 / 8 : ℝ) * (d i k : ℝ))
    (Q : Op) (c : ℂ) (U : L²) {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ i ∈ S, ‖∑' k, modulatedCoefficientL2 (w i k) (a i k)
      (ha i k).continuous.measurable (hb i k)‖ ≤ M) :
    let W (i : ι) := ∑' k, modulatedCoefficientL2 (w i k) (a i k)
      (ha i k).continuous.measurable (hb i k)
    let J (i : ι) : Op := l2FourierCutoffCLM (j i) (hj i) (hjb i)
    ‖⟪(Q - c • (∑ i ∈ S, W i)) U, U⟫_ℂ‖ ≤
      (‖Q - c • (∑ i ∈ S, (W i - J i * W i * J i))‖ +
        ‖c‖ * ((1 + 2 * Real.sqrt (4 * (N : ℝ))) * M +
          ∑ i ∈ S, (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) *
            ε ^ (7 / 8 : ℝ) * ∑' k, (d i k : ℝ))) * ‖U‖ ^ 2 := by
  dsimp only
  let W (i : ι) := ∑' k, modulatedCoefficientL2 (w i k) (a i k)
    (ha i k).continuous.measurable (hb i k)
  let J (i : ι) : Op := l2FourierCutoffCLM (j i) (hj i) (hjb i)
  let P : Op := ∑ i ∈ S, J i * W i * J i
  let R : Op := Q - c • (∑ i ∈ S, (W i - J i * W i * J i))
  let K := (1 + 2 * Real.sqrt (4 * (N : ℝ))) * M +
    ∑ i ∈ S, (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) *
      ε ^ (7 / 8 : ℝ) * ∑' k, (d i k : ℝ)
  have hP : ‖⟪P U, U⟫_ℂ‖ ≤ K * ‖U‖ ^ 2 := by
    change ‖⟪ContinuousLinearMap.apply ℂ L² U (∑ i ∈ S, J i * W i * J i), U⟫_ℂ‖ ≤ _
    rw [map_sum, sum_inner]
    change ‖∑ i ∈ S, ⟪(J i * W i * J i) U, U⟫_ℂ‖ ≤ _
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      J, l2FourierCutoffCLM_apply] using
      norm_sum_inner_filtered_modulations_le S N hcard hε j hj hjb hdisj χ hone hzero
        w hw a b d ha hb hsb hsd hDa U hM hW
  have heq : Q - c • (∑ i ∈ S, W i) = R - c • P := by
    dsimp only [R, P]
    rw [Finset.sum_sub_distrib, smul_sub]
    abel
  change ‖⟪(Q - c • (∑ i ∈ S, W i)) U, U⟫_ℂ‖ ≤ (‖R‖ + ‖c‖ * K) * ‖U‖ ^ 2
  rw [heq]
  change ‖⟪R U - c • P U, U⟫_ℂ‖ ≤ _
  rw [inner_sub_left, inner_smul_left, add_mul]
  have hR : ‖⟪R U, U⟫_ℂ‖ ≤ ‖R‖ * ‖U‖ ^ 2 := by
    calc
      _ ≤ ‖R U‖ * ‖U‖ := norm_inner_le_norm _ _
      _ ≤ (‖R‖ * ‖U‖) * ‖U‖ :=
        mul_le_mul_of_nonneg_right (R.le_opNorm U) (norm_nonneg _)
      _ = _ := by rw [pow_two, mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add hR ?_)
  rw [norm_mul, Complex.norm_conj, mul_assoc]
  exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)

end NLW
