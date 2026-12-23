module

public import NLW.Radial.WavePacketActualAmplitude

import all NLW.Radial.JoinedWavePremise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The incident waves of one chart

(5.5) and (5.6). The amplitudes of the harmonics of one chart, at torus phase zero, are described by
the hypotheses `IsWavePacketAmplitude`: they are smooth and compactly supported, opposite harmonics
are conjugate, the amplitudes are at most `D / (1 + |l|)^9`, their derivatives of orders `1` to `12`
at most `η D / (1 + |l|)^9`, and each wave `Wᵢ` is at most `cW / N`, where `cW` is a parameter.
These are finite-order input bounds, assumed here. The quadratic form of the sum of the bounded
operators of a summable family of harmonics is the integral against the wave.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace NNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)

/-- The spatial frequency of the harmonic `l` of the direction `i`. -/
@[expose] noncomputable def wavePacketFrequency (N : ℕ) (Λ : ℝ) (i : AngularIndex N) (l : ℤ) :
    Space :=
  waveShiftFrequency l (angularRadial N Λ i) (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2

/-- The amplitude at the torus phase `θ`, from its value at phase zero. -/
@[expose] noncomputable def wavePacketTwist {N : ℕ}
    (a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ) (θ : OuterTorus) :
    AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ :=
  fun i l y => ballTimeCharacter (l.1 • angularLabel N i) θ * a i l y

/-- (5.5): the wave `Wᵢ` of one direction, the radial derivative of the incident wave without the
derivatives of its amplitudes. -/
@[expose] noncomputable def wavePacketDirectionWave (N : ℕ) (Λ : ℝ)
    (a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ) (θ : OuterTorus) (i : AngularIndex N)
    (y : Space) : ℂ :=
  ∑' l : Harm, waveShiftRadialFactor l.1 (angularRadial N Λ i) * wavePacketTwist a θ i l y *
    l2ModulationPhase (wavePacketFrequency N Λ i l.1) y

/-- (5.5): the sum `W` of the waves of one chart. -/
@[expose] noncomputable def wavePacketWave (N : ℕ) (Λ : ℝ)
    (a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ) (θ : OuterTorus) (y : Space) : ℂ :=
  ∑ i, wavePacketDirectionWave N Λ a θ i y

/-- Section 5.1, (5.6): amplitudes of one chart at phase zero, with slow scale `η`, a constant `D`
which may depend on the angular construction, and the bound `cW / N` for each wave `Wᵢ`, uniform in
the torus phase. -/
structure IsWavePacketAmplitude (N : ℕ) (Λ D cW η : ℝ)
    (a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ) : Prop where
  smooth : ∀ i l, ContDiff ℝ ∞ (a i l)
  compact : ∀ i l, HasCompactSupport (a i l)
  opposite : ∀ i l y, a i (wavePacketOpposite l) y = conj (a i l y)
  size : ∀ i (l : {l : ℤ // l ≠ 0}) y, ‖a i l y‖ ≤ D / (1 + |(l.1 : ℝ)|) ^ 9
  jets : ∀ i (l : {l : ℤ // l ≠ 0}) (j : ℕ), 1 ≤ j → j ≤ 12 → ∀ y,
    ‖iteratedFDeriv ℝ j (a i l) y‖ ≤ η * D / (1 + |(l.1 : ℝ)|) ^ 9
  wave : ∀ i θ y, ‖wavePacketDirectionWave N Λ a θ i y‖ ≤ cW / N

/-- The twist has modulus one. -/
theorem norm_wavePacketTwist {N : ℕ} (a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ)
    (θ : OuterTorus) (i : AngularIndex N) (l : {l : ℤ // l ≠ 0}) (y : Space) :
    ‖wavePacketTwist a θ i l y‖ = ‖a i l y‖ := by
  rw [wavePacketTwist, norm_mul, norm_joinedWave_character, one_mul]

/-- The radial factor of a harmonic grows linearly. -/
theorem norm_waveShiftRadialFactor_le (s : ℝ) (l : ℤ) :
    ‖waveShiftRadialFactor l s‖ ≤ |s| * (1 + |(l : ℝ)|) := by
  rw [waveShiftRadialFactor, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm |(l : ℝ)|]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

/-- The inverse powers of the harmonic weight of order at least two are summable. -/
theorem summable_wavePacket_harmonic {k : ℕ} (hk : 2 ≤ k) (C : ℝ) :
    Summable fun l : {l : ℤ // l ≠ 0} => C / (1 + |(l.1 : ℝ)|) ^ k := by
  have h : Summable fun l : Harm => 1 / ω[l.1] ^ k := by
    refine summable_shift_harmonic_inverse_square.of_nonneg_of_le (fun _ => by positivity)
      fun l => ?_
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hk)
  simpa only [mul_one_div] using h.mul_left C

section Amplitude

variable {N : ℕ} {Λ D cW η : ℝ} {a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ}

theorem IsWavePacketAmplitude.nonneg (h : IsWavePacketAmplitude N Λ D cW η a)
    (i : AngularIndex N) : 0 ≤ D := by
  have h₁ := (norm_nonneg _).trans (h.size i ⟨1, one_ne_zero⟩ 0)
  exact (div_nonneg_iff.mp h₁).elim (fun h => h.1)
    fun h => absurd h.2 (not_le_of_gt (by positivity))

/-- Section 5.1, (5.6): the modulated amplitudes have five jets decaying like the fourth power of
the harmonic. -/
theorem IsWavePacketAmplitude.modulated_jets (h : IsWavePacketAmplitude N Λ D cW η a)
    (hη : η ≤ 1) (i : AngularIndex N) (l : {l : ℤ // l ≠ 0}) (j : ℕ) (hj : j ≤ 5) (y : Space) :
    ‖iteratedFDeriv ℝ j (a i l * l2ModulationPhase (wavePacketFrequency N Λ i l.1)) y‖ ≤
      D * (1 + ‖waveShiftVector (angularRadial N Λ i) (angularWaveVector N Λ i).1
        (angularWaveVector N Λ i).2‖) ^ 5 / (1 + |(l.1 : ℝ)|) ^ 4 := by
  have hD := h.nonneg i
  have hw : 0 < ω[l.1] := by positivity
  have hG (n : ℕ) (hn : n ≤ j) (y : Space) : ‖iteratedFDeriv ℝ n (a i l) y‖ ≤ D / ω[l.1] ^ 9 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · rw [norm_iteratedFDeriv_zero]
      exact h.size i l y
    · exact (h.jets i l n hn₀ (by omega) y).trans
        (div_le_div_of_nonneg_right (mul_le_of_le_one_left hD hη) (by positivity))
  refine (norm_iteratedFDeriv_mul_l2ModulationPhase_le (h.smooth i l) _ hG y).trans ?_
  refine (mul_le_mul_of_nonneg_left (one_add_norm_waveShiftFrequency_pow_le l.1 _ _ _ j hj)
    (div_nonneg hD (by positivity))).trans_eq ?_
  field_simp

/-- The modulated amplitudes are temperate. -/
theorem IsWavePacketAmplitude.temperate (h : IsWavePacketAmplitude N Λ D cW η a)
    (i : AngularIndex N) (l : {l : ℤ // l ≠ 0}) (w : Space) :
    (a i l * l2ModulationPhase w).HasTemperateGrowth := by
  have hphase : ContDiff ℝ ∞ (l2ModulationPhase w) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      ((innerSL ℝ w).contDiff.const_smul (2 * Real.pi))).mul contDiff_const)
  exact ((h.compact i l).mul_right).toSchwartzMap ((h.smooth i l).mul hphase) |>.hasTemperateGrowth

/-- The twisted amplitudes are smooth. -/
theorem IsWavePacketAmplitude.twist_smooth (h : IsWavePacketAmplitude N Λ D cW η a)
    (θ : OuterTorus) (i : AngularIndex N) (l : {l : ℤ // l ≠ 0}) :
    ContDiff ℝ ∞ (wavePacketTwist a θ i l) :=
  contDiff_const.mul (h.smooth i l)

/-- The twisted amplitudes are compactly supported. -/
theorem IsWavePacketAmplitude.twist_compact (h : IsWavePacketAmplitude N Λ D cW η a)
    (θ : OuterTorus) (i : AngularIndex N) (l : {l : ℤ // l ≠ 0}) :
    HasCompactSupport (wavePacketTwist a θ i l) :=
  (h.compact i l).mul_left

/-- The twisted amplitudes have the slow jets of the amplitudes. -/
theorem IsWavePacketAmplitude.twist_jets (h : IsWavePacketAmplitude N Λ D cW η a)
    (θ : OuterTorus) (i : AngularIndex N) (l : {l : ℤ // l ≠ 0}) (j : ℕ) (hj : 1 ≤ j)
    (hj' : j ≤ 12) (y : Space) :
    ‖iteratedFDeriv ℝ j (wavePacketTwist a θ i l) y‖ ≤ η * D / (1 + |(l.1 : ℝ)|) ^ 9 := by
  change ‖iteratedFDeriv ℝ j (fun y => ballTimeCharacter (l.1 • angularLabel N i) θ • a i l y) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((h.smooth i l).contDiffAt.of_le (by simp)), norm_smul,
    norm_joinedWave_character, one_mul]
  exact h.jets i l j hj hj' y

end Amplitude

/-- The quadratic form of a summable family of modulated coefficients is the integral
against the real part of the pointwise sum of the waves, and this integrand, weighted by `‖v y‖²`,
is integrable, under the hypotheses of `re_inner_tsum_modulatedCoefficientL2`. -/
theorem re_inner_tsum_modulatedCoefficientL2 {κ : Type*} [Countable κ] (w : κ → Space)
    (a : κ → Space → ℂ) (ha : ∀ k, Continuous (a k)) (b : κ → ℝ≥0)
    (hb : ∀ k x, ‖a k x‖ ≤ b k) (hsb : Summable fun k => (b k : ℝ)) (v : L²) :
    Integrable (fun y => (∑' k, a k y * l2ModulationPhase (w k) y).re * ‖v y‖ ^ 2) ∧
    (⟪(∑' k, modulatedCoefficientL2 (w k) (a k) (ha k).measurable (hb k)) v, v⟫_ℂ).re =
      ∫ y, (∑' k, a k y * l2ModulationPhase (w k) y).re * ‖v y‖ ^ 2 := by
  let T (k : κ) := modulatedCoefficientL2 (w k) (a k) (ha k).measurable (hb k)
  let f (k : κ) (x : Space) := a k x * l2ModulationPhase (w k) x
  have hT : Summable T :=
    (summable_norm_modulatedCoefficientL2 w a (fun k => (ha k).measurable) b hb hsb).of_norm
  have hf (k : κ) (x : Space) : ‖f k x‖ ≤ (b k : ℝ) := by
    change ‖a k x * l2ModulationPhase (w k) x‖ ≤ (b k : ℝ)
    rw [norm_mul, norm_l2ModulationPhase, mul_one]
    exact hb k x
  have hfs (x : Space) : Summable fun k => f k x := hsb.of_norm_bounded fun k => hf k x
  have hv : Integrable (fun y => ‖v y‖ ^ 2) (volume : Measure Space) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  let F (k : κ) (y : Space) : ℂ := conj (f k y) * ((‖v y‖ ^ 2 : ℝ) : ℂ)
  have hfc (k : κ) : Continuous (f k) := by
    refine (ha k).mul ?_
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((innerSL ℝ (w k)).continuous.const_smul (2 * Real.pi))).mul continuous_const)
  have hF (k : κ) : Integrable (F k) :=
    hv.ofReal.bdd_mul (Complex.continuous_conj.comp (hfc k)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [RCLike.norm_conj]
      exact hf k y)
  have hFn (k : κ) (y : Space) : ‖F k y‖ ≤ (b k : ℝ) * ‖v y‖ ^ 2 := by
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hf k y) (sq_nonneg _)
  have hsum : Summable fun k => ∫ y, ‖F k y‖ := by
    refine (hsb.mul_right (∫ y, ‖v y‖ ^ 2)).of_nonneg_of_le
      (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    rw [← integral_const_mul]
    exact integral_mono (hF k).norm (hv.const_mul _) (hFn k)
  have hinner (k : κ) : ⟪T k v, v⟫_ℂ = ∫ y, F k y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coe_modulatedCoefficientL2_ae (w k) (a k) (ha k).measurable (hb k) v] with y hy
    change ⟪(modulatedCoefficientL2 (w k) (a k) (ha k).measurable (hb k) v) y, v y⟫_ℂ = F k y
    rw [hy, RCLike.inner_apply, map_mul]
    change v y * (conj (f k y) * conj (v y)) = conj (f k y) * ((‖v y‖ ^ 2 : ℝ) : ℂ)
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have htotal : ⟪(∑' k, T k) v, v⟫_ℂ = ∫ y, ∑' k, F k y := by
    rw [← (hasSum_integral_of_summable_integral_norm hF hsum).tsum_eq]
    have h₁ : (∑' k, T k) v = ∑' k, T k v := (ContinuousLinearMap.apply ℂ L² v).map_tsum hT
    have h₂ : Summable fun k => T k v := (ContinuousLinearMap.apply ℂ L² v).summable hT
    rw [h₁, ← inner_conj_symm, ← innerSL_apply_apply ℂ, (innerSL ℂ v).map_tsum h₂,
      Complex.conj_tsum]
    exact tsum_congr fun k => by rw [innerSL_apply_apply, inner_conj_symm, hinner]
  have hFt (y : Space) : ∑' k, F k y = conj (∑' k, f k y) * ((‖v y‖ ^ 2 : ℝ) : ℂ) := by
    rw [tsum_mul_right, Complex.conj_tsum]
  have hint : Integrable fun y => ∑' k, F k y := by
    refine (hv.const_mul (∑' k, (b k : ℝ))).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · simp_rw [hFt]
      exact (Complex.continuous_conj.comp (continuous_tsum hfc hsb hf)).aestronglyMeasurable.mul
        hv.ofReal.aestronglyMeasurable
    · rw [hFt, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (tsum_of_norm_bounded hsb.hasSum fun k => hf k y)
        (sq_nonneg _)
  have hre (y : Space) : (∑' k, F k y).re = (∑' k, f k y).re * ‖v y‖ ^ 2 := by
    rw [hFt, Complex.re_mul_ofReal, Complex.conj_re]
  refine ⟨hint.re.congr (Filter.Eventually.of_forall hre), ?_⟩
  change (⟪(∑' k, T k) v, v⟫_ℂ).re = _
  rw [htotal]
  exact (integral_re hint).symm.trans (integral_congr_ae (Filter.Eventually.of_forall hre))

end NLW
