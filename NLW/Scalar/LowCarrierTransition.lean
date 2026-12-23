module

public import NLW.Scalar.PositiveMetricDrift
public import NLW.Scalar.PositiveMetricProduct
import NLW.Scalar.PositiveMetricRemainder

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Low carrier transition estimates

The low cutoff is an ordinary Fourier multiplier. Its spatial commutators
can be estimated by the exact shift increment of the cutoff profile.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform

local notation "J" => japaneseBracket
local notation "P" => carrierP

/-- If the cutoff increment is nonzero, both endpoints of the shift have
scaled bracket at most the upper edge of the transition plus the shift size. -/
theorem scaled_bracket_le_of_carrierP_ne {H b : ℝ} {χ : ℝ → ℝ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hzero : ∀ t, b ≤ t → χ t = 0)
    {x z : Space} (hd : P χ H (x - z) ≠ P χ H x) :
    H * J x ≤ b + ‖z‖ ∧ H * J (x - z) ≤ b + ‖z‖ := by
  have hg := abs_japaneseBracket_add_sub_le (x - z) z
  rw [sub_add_cancel] at hg
  have hs := mul_le_mul_of_nonneg_left (abs_le.mp hg).2 hH
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hH
  have hz := mul_le_of_le_one_left (norm_nonneg z) hH₁
  by_cases hx : b ≤ H * J x
  · have hy : H * J (x - z) < b := by
      by_contra! hy
      exact hd ((hzero _ hy).trans (hzero _ hx).symm)
    constructor <;> nlinarith only [hs, ht, hz, hy, norm_nonneg z]
  · have hx' := lt_of_not_ge hx
    constructor <;> nlinarith only [hs, ht, hz, hx', norm_nonneg z]

private theorem lowCarrierIncrement_le {H b : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hχ : LipschitzWith L χ)
    (hzero : ∀ t, b ≤ t → χ t = 0) (x z : Space) :
    |P χ H (x - z) - P χ H x| * J (x - z) ≤
      ((L : ℝ) * (2 + b) * Real.sqrt 2) * J z ^ 2 * carrierR H (x - z) := by
  have hcomp : LipschitzWith L (fun t ↦ 1 - χ t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]
    exact hχ.dist_le_mul x y
  have he := abs_high_carrierP_sub_mul_bracket_le hH hH₁ hb hcomp
    (fun t ht ↦ by rw [hzero t ht, sub_zero]) x z
  simp only [carrierP, sub_sub_sub_cancel_left, abs_sub_comm (χ (H * J x))] at he
  apply he.trans
  have hz := norm_le_japaneseBracket z
  have hsum : 1 + b + ‖z‖ ≤ (2 + b) * J z := by
    calc
      _ ≤ (1 + b) * J z + J z := add_le_add
        (le_mul_of_one_le_right (by positivity) (one_le_japaneseBracket z)) hz
      _ = _ := by ring
  have hprod := mul_le_mul hz hsum (by positivity : 0 ≤ 1 + b + ‖z‖)
    (japaneseBracket_pos z).le
  have hr : 0 ≤ carrierR H (x - z) := mul_nonneg hH (carrierQ_pos_le_bracket H _).1.le
  calc
    _ = ((L : ℝ) * Real.sqrt 2) * (‖z‖ * (1 + b + ‖z‖)) * carrierR H (x - z) := by ring
    _ ≤ ((L : ℝ) * Real.sqrt 2) * (J z * ((2 + b) * J z)) * carrierR H (x - z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) hr
    _ = _ := by ring

/-- The commutator increment cancels one input derivative. With an output
bracket it costs only the saturated input bracket. With a scaled output
bracket it costs no additional input derivative. -/
theorem low_carrier_increment_weighted_le {H b : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hχ : LipschitzWith L χ)
    (hzero : ∀ t, b ≤ t → χ t = 0) (x z : Space) :
    let d := |P χ H (x - z) - P χ H x|
    let C := (L : ℝ) * (2 + b) * Real.sqrt 2
    d * J (x - z) ≤ C * J z ^ 2 ∧
    J x * (d * J (x - z)) ≤ (C * (b + 1)) * J z ^ 3 * carrierQ H (x - z) ∧
    (H * J x) * (d * J (x - z)) ≤ (C * (b + 1)) * J z ^ 3 := by
  intro d C
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hd : d * J (x - z) ≤ C * J z ^ 2 * carrierR H (x - z) :=
    lowCarrierIncrement_le hH hH₁ hb hχ hzero x z
  have hr : carrierR H (x - z) ≤ 1 := (carrierR_compare hH _).2.trans (min_le_left ..)
  have hA : 0 ≤ C * J z ^ 2 := mul_nonneg hC (sq_nonneg _)
  refine ⟨hd.trans (mul_le_of_le_one_right hA hr), ?_⟩
  by_cases he : P χ H (x - z) = P χ H x
  · simp only [d, he, sub_self, abs_zero, zero_mul, mul_zero]
    exact ⟨by positivity [japaneseBracket_pos z, (carrierQ_pos_le_bracket H (x - z)).1],
      by positivity [japaneseBracket_pos z]⟩
  have hj : H * J x ≤ (b + 1) * J z := calc
    _ ≤ b + ‖z‖ := (scaled_bracket_le_of_carrierP_ne hH hH₁ hzero he).1
    _ ≤ b * J z + J z := add_le_add (le_mul_of_one_le_right hb (one_le_japaneseBracket z))
      (norm_le_japaneseBracket z)
    _ = _ := by ring
  have hq : 0 ≤ carrierQ H (x - z) := (carrierQ_pos_le_bracket H _).1.le
  constructor
  · calc
      _ ≤ J x * (C * J z ^ 2 * carrierR H (x - z)) :=
        mul_le_mul_of_nonneg_left hd (japaneseBracket_pos x).le
      _ = (C * J z ^ 2 * carrierQ H (x - z)) * (H * J x) := by rw [carrierR]; ring
      _ ≤ (C * J z ^ 2 * carrierQ H (x - z)) * ((b + 1) * J z) :=
        mul_le_mul_of_nonneg_left hj (mul_nonneg hA hq)
      _ = _ := by ring
  · calc
      _ ≤ (H * J x) * (C * J z ^ 2) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_of_le_one_right hA hr))
          (mul_nonneg hH (japaneseBracket_pos x).le)
      _ ≤ ((b + 1) * J z) * (C * J z ^ 2) := mul_le_mul_of_nonneg_right hj hA
      _ = _ := by ring

/-- The moving multiplier contributes its exact time derivative to the drift
commutator in angular Fourier coordinates. -/
theorem weylFourierDrift_carrierP_sub {σ : Measure Space}
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) {h δ a : ℝ}
    (q : ℝ → Space → Space → ℂ) (u : ℝ → Space → ℂ) (x : Space)
    (hu : DifferentiableAt ℝ (fun t ↦ u t x) a)
    (h₀ : Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) * u a (x - z)) σ)
    (h₁ : Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      ((P χ (carrierScale h δ a) (x - z) : ℂ) * u a (x - z))) σ) :
    let H := carrierScale h δ a
    weylFourierDrift σ q (fun t ξ ↦ (P χ (carrierScale h δ t) ξ : ℂ) * u t ξ) a x -
      (P χ H x : ℂ) * weylFourierDrift σ q u a x =
      (↑(deriv χ (H * J x) * (-δ * (H * J x))) : ℂ) * u a x +
        Complex.I * ∫ z, highCutoffCommutatorKernel H χ (fun _ ↦ 1) (q a) (u a) x z ∂σ := by
  intro H
  have hs : Differentiable ℝ (carrierScale h δ) := by
    unfold carrierScale
    fun_prop
  have hp : DifferentiableAt ℝ (fun t ↦ P χ (carrierScale h δ t) x) a :=
    (hχ _).comp a ((hs a).mul_const (J x))
  have hd := (hp.hasDerivAt.ofReal_comp).mul hu.hasDerivAt
  change HasDerivAt (fun t ↦ (P χ (carrierScale h δ t) x : ℂ) * u t x) _ a at hd
  rw [deriv_carrierP hχ] at hd
  rw [weylFourierDrift, weylFourierDrift, hd.deriv,
    integral_high_cutoff_commutator_eq _ _ _ _ _ _ h₀ h₁]
  simp only [carrierP, Complex.ofReal_one, one_mul]
  ring

local notation "norm₂" => (fun f : Space → ℂ ↦ lpNorm f 2 volume)

/-- The Fourier integral of the spatial cutoff commutator, in the order
`[Op(q), P₀]`. -/
@[expose] noncomputable def lowCarrierCommutator (σ : Measure Space)
    (H : ℝ) (χ : ℝ → ℝ) (q : Space → Space → ℂ) (v : Space → ℂ) (x : Space) : ℂ :=
  ∫ z, highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v x z ∂σ

/-- Passing to the complementary cutoff changes the sign of the commutator.
This applies to the unsmoothed shift kernel, including the constant shift. -/
theorem lowCarrierCommutator_eq_neg_complement (σ : Measure Space)
    (H : ℝ) (χ : ℝ → ℝ) (q : Space → Space → ℂ) (v : Space → ℂ) (x : Space) :
    lowCarrierCommutator σ H χ q v x =
      -(∫ z, highCutoffCommutatorKernel H (fun t ↦ 1 - χ t) (fun _ ↦ 1) q v x z ∂σ) := by
  rw [lowCarrierCommutator, ← integral_neg]
  congr 1
  funext z
  simp only [highCutoffCommutatorKernel, carrierP, sub_sub_sub_cancel_left, Complex.ofReal_sub]
  ring

private theorem low_lipschitz_complement {χ : ℝ → ℝ} {L : ℝ≥0}
    (hχ : LipschitzWith L χ) : LipschitzWith L (fun t ↦ 1 - χ t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]
  exact hχ.dist_le_mul x y

/-- The drift commutator on the second carrier amplitude is bounded by
its saturated velocity norm. The spatial coefficient has order one. -/
theorem memLp_lowCarrierCommutator_velocity {σ : Measure Space} [SFinite σ]
    {H b A : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0} {q : Space → Space → ℂ} {v : Space → ℂ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hχ : LipschitzWith L χ) (hzero : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (Function.uncurry q)) (hv : Measurable v)
    (hqA : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hM : Integrable (fun z : Space ↦ J z ^ (3 : ℕ)) σ)
    (hv₂ : MemLp (fun x ↦ carrierR H x • v x) 2 volume) :
    MemLp (lowCarrierCommutator σ H χ q v) 2 volume ∧
      norm₂ (lowCarrierCommutator σ H χ q v) ≤
        (A * 2 * ((L : ℝ) * (2 + b) * Real.sqrt 2) * ∫ z, J z ^ (3 : ℕ) ∂σ) *
          norm₂ (fun x ↦ carrierR H x • v x) := by
  have h :=
    memLp_high_cutoff_commutator_saturated (ℓ := fun _ ↦ 1) (σ := σ) (q := q) (v := v)
      0 hH hH₁ hb hA (low_lipschitz_complement hχ) measurable_const hv (fun _ ↦ by norm_num)
      (fun t ht ↦ by rw [hzero t ht, sub_zero]) hq
      (by simpa only [Nat.zero_add, pow_one] using hqA)
      (by simpa only [Nat.zero_add] using hM) (by simpa only [pow_zero, one_smul] using hv₂)
  obtain ⟨_, hm, hn⟩ := h
  rw [show lowCarrierCommutator σ H χ q v =
      -fun x ↦ ∫ z, highCutoffCommutatorKernel H (fun t ↦ 1 - χ t) (fun _ ↦ 1) q v x z ∂σ
      from funext (lowCarrierCommutator_eq_neg_complement σ H χ q v)]
  exact ⟨hm.neg, by simpa only [lpNorm_neg, Nat.zero_add, pow_one, pow_zero, one_smul] using hn⟩

/-- An ordinary Fourier cutoff supported a fixed scaled distance below
the transition makes the commutator kernel vanish for small shifts. -/
theorem highCutoffCommutatorKernel_eq_zero_of_low_output {H K c : ℝ}
    {χ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    (hH : 0 < H) (hone : ∀ t, t ≤ K → χ t = 1)
    {x z : Space} (hx : H * J x ≤ K - c) (hz : ‖z‖ < c / H) :
    highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v x z = 0 := by
  have hg := abs_japaneseBracket_add_sub_le (x - z) z
  rw [sub_add_cancel] at hg
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hH.le
  have hs := (lt_div_iff₀ hH).mp hz
  have hc : 0 < c := (mul_nonneg (norm_nonneg z) hH.le).trans_lt hs
  have hxin : H * J (x - z) ≤ K := by nlinarith only [ht, hs, hx]
  have hxout : H * J x ≤ K := hx.trans (sub_le_self _ hc.le)
  simp only [highCutoffCommutatorKernel, carrierP, hone _ hxin, hone _ hxout,
    sub_self, Complex.ofReal_zero, mul_zero, zero_mul]

/-- The Japanese bracket at the Weyl midpoint is controlled by the input
bracket and one absolute shift moment. -/
theorem japaneseBracket_midpoint_le (x z : Space) :
    J (x - (1 / 2 : ℝ) • z) ≤ (2 * J z) * J (x - z) := by
  have he : x - (1 / 2 : ℝ) • z = (x - z) + (1 / 2 : ℝ) • z := by module
  rw [he]
  simpa only [abs_one, Real.rpow_one] using japaneseBracket_add_smul_rpow_le
    (x - z) z (s := 1 / 2) (by norm_num) 1

private theorem measurable_lowCarrierKernel {H : ℝ} {χ : ℝ → ℝ}
    {q : Space → Space → ℂ} {v : Space → ℂ}
    (hχ : Measurable χ) (hq : Measurable (Function.uncurry q)) (hv : Measurable v) :
    Measurable (Function.uncurry (highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v)) := by
  have hj := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hx : Measurable (fun p : Space × Space ↦ H * J p.1) := (hj.comp measurable_fst).const_mul H
  have hy : Measurable (fun p : Space × Space ↦ H * J (p.1 - p.2)) :=
    (hj.comp (measurable_fst.sub measurable_snd)).const_mul H
  have hm := hq.comp (measurable_snd.prodMk
    (measurable_fst.sub (measurable_snd.fun_const_smul (1 / 2 : ℝ))))
  have hd := Complex.continuous_ofReal.measurable.comp ((hχ.comp hy).sub (hχ.comp hx))
  change Measurable (fun p : Space × Space ↦
    highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v p.1 p.2)
  simp only [highCutoffCommutatorKernel, carrierP, Complex.ofReal_one, one_mul]
  exact (hm.mul hd).mul (hv.comp (measurable_fst.sub measurable_snd))

private theorem lowCarrier_weighted_kernel_le {H A C : ℝ} {χ : ℝ → ℝ}
    {q : Space → Space → ℂ} {v : Space → ℂ} {w e : Space → ℝ} (n m : ℕ)
    (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (he : ∀ x, 0 ≤ e x)
    (hq : ∀ z η, ‖q z η‖ ≤ A * J η ^ (n + 1))
    (hd : ∀ x z : Space, w x * (|P χ H (x - z) - P χ H x| * J (x - z)) ≤
      C * J z ^ m * e (x - z)) (x z : Space) :
    ‖w x • highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v x z‖ ≤
      (A * 2 ^ (n + 1) * C * J z ^ (n + 1 + m)) *
        ‖(J (x - z) ^ n * e (x - z)) • v (x - z)‖ := by
  let y := x - z
  let d := |P χ H y - P χ H x|
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hq' : ‖q z (x - (1 / 2 : ℝ) • z)‖ ≤ A * ((2 * J z) * J y) ^ (n + 1) :=
    (hq _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (japaneseBracket_pos _).le (japaneseBracket_midpoint_le x z) _) hA)
  have hJ : 0 ≤ J y ^ n := pow_nonneg (japaneseBracket_pos y).le _
  simp only [highCutoffCommutatorKernel, show P (fun _ ↦ 1) H x = 1 from rfl,
    Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hw x)]
  change w x * (‖q z (x - (1 / 2 : ℝ) • z)‖ * d * ‖v y‖) ≤
    _ * (|J y ^ n| * |e y| * ‖v y‖)
  rw [abs_of_nonneg hJ, abs_of_nonneg (he y)]
  calc
    _ ≤ w x * (A * ((2 * J z) * J y) ^ (n + 1) * d * ‖v y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq' hd₀) (norm_nonneg _)) (hw x)
    _ = (A * (2 * J z) ^ (n + 1) * J y ^ n * ‖v y‖) * (w x * (d * J y)) := by
      rw [mul_pow, pow_succ (J y)]
      ring
    _ ≤ (A * (2 * J z) ^ (n + 1) * J y ^ n * ‖v y‖) * (C * J z ^ m * e y) :=
      mul_le_mul_of_nonneg_left (hd x z) (by positivity [japaneseBracket_pos z, japaneseBracket_pos y])
    _ = _ := by rw [mul_pow, pow_add]; ring

private theorem memLp_lowCarrier_weighted {σ : Measure Space} [SFinite σ]
    {H A C : ℝ} {χ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    {w e : Space → ℝ} (n m : ℕ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ w x) (he : ∀ x, 0 ≤ e x)
    (hχ : Measurable χ) (hq : Measurable (Function.uncurry q)) (hv : Measurable v)
    (hwm : Measurable w)
    (hqA : ∀ z η, ‖q z η‖ ≤ A * J η ^ (n + 1))
    (hd : ∀ x z : Space, w x * (|P χ H (x - z) - P χ H x| * J (x - z)) ≤
      C * J z ^ m * e (x - z))
    (hM : Integrable (fun z : Space ↦ J z ^ (n + 1 + m)) σ)
    (hv₂ : MemLp (fun x ↦ (J x ^ n * e x) • v x) 2 volume) :
    MemLp (fun x ↦ w x • lowCarrierCommutator σ H χ q v x) 2 volume ∧
      norm₂ (fun x ↦ w x • lowCarrierCommutator σ H χ q v x) ≤
        (A * 2 ^ (n + 1) * C * ∫ z, J z ^ (n + 1 + m) ∂σ) *
          norm₂ (fun x ↦ (J x ^ n * e x) • v x) := by
  have hmeas := (hwm.comp measurable_fst).smul (measurable_lowCarrierKernel (H := H) hχ hq hv)
  obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_shift (μ := σ)
    (K := fun x z ↦ w x • highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v x z)
    hmeas.aestronglyMeasurable (hM.const_mul (A * 2 ^ (n + 1) * C))
    (.of_forall fun z ↦ by positivity [japaneseBracket_pos z]) hv₂
    (.of_forall fun x ↦ .of_forall (lowCarrier_weighted_kernel_le n m hA hw he hqA hd x))
  simpa only [integral_smul, lowCarrierCommutator, integral_const_mul] using And.intro hm hn

/-- One output spatial derivative of the drift commutator is uniformly
bounded on the saturated first carrier amplitude. -/
theorem memLp_lowCarrierCommutator_displacement {σ : Measure Space} [SFinite σ]
    {H b A : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0} {q : Space → Space → ℂ} {u : Space → ℂ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hχ : LipschitzWith L χ) (hzero : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (Function.uncurry q)) (hu : Measurable u)
    (hqA : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hM : Integrable (fun z : Space ↦ J z ^ (4 : ℕ)) σ)
    (hu₂ : MemLp (fun x ↦ carrierQ H x • u x) 2 volume) :
    let C := (L : ℝ) * (2 + b) * Real.sqrt 2 * (b + 1)
    MemLp (fun x ↦ J x • lowCarrierCommutator σ H χ q u x) 2 volume ∧
      norm₂ (fun x ↦ J x • lowCarrierCommutator σ H χ q u x) ≤
        (A * 2 * C * ∫ z, J z ^ (4 : ℕ) ∂σ) * norm₂ (fun x ↦ carrierQ H x • u x) := by
  intro C
  simpa only [Nat.zero_add, pow_zero, one_mul, pow_one] using
    memLp_lowCarrier_weighted (e := carrierQ H) (w := J) 0 3 hA
      (show 0 ≤ C by dsimp only [C]; positivity)
      (fun x ↦ (japaneseBracket_pos x).le) (fun x ↦ (carrierQ_pos_le_bracket H x).1.le)
      hχ.continuous.measurable hq hu lipschitzWith_japaneseBracket.continuous.measurable
      (by simpa only [Nat.zero_add, pow_one] using hqA)
      (fun x z ↦ (low_carrier_increment_weighted_le hH hH₁ hb hχ hzero x z).2.1)
      hM (by simpa only [pow_zero, one_mul] using hu₂)

/-- The order-two metric commutator is bounded on the spatial energy
space, both before and after one scaled output derivative. -/
theorem memLp_lowCarrierCommutator_metric {σ : Measure Space} [SFinite σ]
    {H b A : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0} {q : Space → Space → ℂ} {v : Space → ℂ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hχ : LipschitzWith L χ) (hzero : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (Function.uncurry q)) (hv : Measurable v)
    (hqA : ∀ z x, ‖q z x‖ ≤ A * J x ^ (2 : ℕ))
    (hM : Integrable (fun z : Space ↦ J z ^ (5 : ℕ)) σ)
    (hv₂ : MemLp (fun x ↦ J x • v x) 2 volume) :
    let C := (L : ℝ) * (2 + b) * Real.sqrt 2
    let E := lowCarrierCommutator σ H χ q v
    (MemLp E 2 volume ∧ norm₂ E ≤
      (A * 2 ^ (2 : ℕ) * C * ∫ z, J z ^ (4 : ℕ) ∂σ) * norm₂ (fun x ↦ J x • v x)) ∧
    (MemLp (fun x ↦ (H * J x) • E x) 2 volume ∧
      norm₂ (fun x ↦ (H * J x) • E x) ≤
        (A * 2 ^ (2 : ℕ) * (C * (b + 1)) * ∫ z, J z ^ (5 : ℕ) ∂σ) *
          norm₂ (fun x ↦ J x • v x)) := by
  intro C E
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  constructor
  · simpa only [one_mul, mul_one, pow_one, one_smul, E] using
      memLp_lowCarrier_weighted (w := fun _ ↦ 1) (e := fun _ ↦ 1) 1 2 hA hC
        (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hχ.continuous.measurable hq hv measurable_const
        hqA (fun x z ↦ by simpa only [one_mul, mul_one] using
          (low_carrier_increment_weighted_le hH hH₁ hb hχ hzero x z).1)
        (integrable_japaneseBracket_pow_of_le hM (by decide)) (by simpa only [pow_one, mul_one] using hv₂)
  · simpa only [mul_one, pow_one, E] using
      memLp_lowCarrier_weighted (w := fun x ↦ H * J x) (e := fun _ ↦ 1) 1 3 hA
        (mul_nonneg hC (by positivity)) (fun x ↦ mul_nonneg hH (japaneseBracket_pos x).le)
        (fun _ ↦ zero_le_one) hχ.continuous.measurable hq hv (hJ.const_mul H)
        hqA (fun x z ↦ by simpa only [mul_one] using
          (low_carrier_increment_weighted_le hH hH₁ hb hχ hzero x z).2.2)
        hM (by simpa only [pow_one, mul_one] using hv₂)


/-- The exact divergence-form metric has a diagonal multiplier and a
midpoint amplitude. The second term in the amplitude is the full
multiplication correction, including its sign. -/
theorem fourier_positiveMetricDivergence_transition
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (u : 𝓢(Space, ℂ)) (x : Space) :
    unitaryAngularFourier (positiveMetricDivergence b₀ b u) x =
      (∑ i : Fin 3, ∑ j : Fin 3, b₀ i j * (x i : ℂ) * (x j : ℂ)) *
        unitaryAngularFourier u x +
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) : ℝ) : ℂ) *
          ∫ z : Space,
            (((x - (1 / 2 : ℝ) • z) i : ℂ) * ((x - (1 / 2 : ℝ) • z) j : ℂ) -
              (1 / 4 : ℂ) * (z i : ℂ) * (z j : ℂ)) *
              unitaryAngularFourier (b i j) z * unitaryAngularFourier u (x - z) := by
  let U := unitaryAngularFourier
  let c : ℂ := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
  let B (i j : Fin 3) (z : Space) := U (b i j) z
  let M (i j : Fin 3) (z : Space) :=
    ((x - (1 / 2 : ℝ) • z) i : ℂ) * ((x - (1 / 2 : ℝ) • z) j : ℂ) * B i j z * U u (x - z)
  let C (i j : Fin 3) (z : Space) :=
    (1 / 4 : ℂ) * (z i : ℂ) * (z j : ℂ) * B i j z * U u (x - z)
  have hd (f : 𝓢(Space, ℂ)) (i : Fin 3) (z : Space) :
      U (metricCoordDeriv i f) z = Complex.I * (z i : ℂ) * U f z := by
    dsimp only [U]
    rw [unitaryAngularFourier_apply, unitaryAngularFourier_apply]
    change _ * angularFourier ((JoinSpatialMonomial.first i).apply f) z = _
    rw [JoinSpatialMonomial.angularFourier_apply, JoinSpatialMonomial.symbol]
    ring
  have hμ (f : 𝓢(Space, ℂ)) :
      Integrable (fun z : Space ↦ U f z * U u (x - z)) :=
    (U f).integrable.mul_bdd ((U u).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (.of_forall fun z ↦ (U u).norm_le_seminorm ℝ (x - z))
  have hC (i j : Fin 3) : Integrable (C i j) := by
    refine ((hμ (metricCoordDeriv i (metricCoordDeriv j (b i j)))).const_mul
      (-(1 / 4 : ℂ))).congr (.of_forall fun z ↦ ?_)
    simp only [C, B, hd]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hM (i j : Fin 3) : Integrable (M i j) := by
    have he (z : Space) : M i j z =
        (x i : ℂ) * (x j : ℂ) * (B i j z * U u (x - z)) +
        ((1 / 2 : ℂ) * Complex.I * (x i : ℂ)) *
          (U (metricCoordDeriv j (b i j)) z * U u (x - z)) +
        ((1 / 2 : ℂ) * Complex.I * (x j : ℂ)) *
          (U (metricCoordDeriv i (b i j)) z * U u (x - z)) + C i j z := by
      simp only [M, C, B, hd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have h₁ := (hμ (b i j)).const_mul ((x i : ℂ) * (x j : ℂ))
    have h₂ := (hμ (metricCoordDeriv j (b i j))).const_mul ((1 / 2 : ℂ) * Complex.I * (x i : ℂ))
    have h₃ := (hμ (metricCoordDeriv i (b i j))).const_mul ((1 / 2 : ℂ) * Complex.I * (x j : ℂ))
    exact (((h₁.add h₂).add h₃).add (hC i j)).congr (.of_forall fun z ↦ (he z).symm)
  have hcorr : U (positiveMetricCorrection b u) x =
      -(∑ i : Fin 3, ∑ j : Fin 3, c * ∫ z, C i j z) - U u x := by
    have hc (i j : Fin 3) :
        U ((1 / 4 : ℂ) • schwartzMul (metricCoordDeriv i (metricCoordDeriv j (b i j))) u) x =
          -(c * ∫ z, C i j z) := by
      have hsmul (f : 𝓢(Space, ℂ)) : U ((1 / 4 : ℂ) • f) x = (1 / 4 : ℂ) * U f x := by
        simp only [U, unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
          FourierTransform.fourier_smul, smul_apply, smul_eq_mul]
        ring
      rw [hsmul]
      dsimp only [U]
      rw [unitaryAngularFourier_schwartzMul_apply, ← mul_assoc, mul_comm (1 / 4 : ℂ), mul_assoc,
        ← integral_const_mul, ← mul_neg, ← integral_neg]
      congr 1
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        change _ = -C i j z
        simp only [C, B, ← show U = unitaryAngularFourier from rfl, hd]
        ring_nf
        rw [Complex.I_sq]
        ring
    have hsum (s : Finset (Fin 3)) (f : Fin 3 → 𝓢(Space, ℂ)) :
        U (∑ i ∈ s, f i) x = ∑ i ∈ s, U (f i) x := by
      classical
      have hadd (f g : 𝓢(Space, ℂ)) : U (f + g) x = U f x + U g x := by
        simp only [U, unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
          FourierTransform.fourier_add, add_apply, mul_add]
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, U, unitaryAngularFourier_apply, angularFourier,
          ← SchwartzMap.fourier_coe, FourierTransform.fourier_zero, zero_apply, mul_zero]
      | insert y t hy ih => simp only [Finset.sum_insert hy, hadd, ih]
    unfold positiveMetricCorrection
    have hsub (f g : 𝓢(Space, ℂ)) : U (f - g) x = U f x - U g x := by
      simp only [U, unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
        FourierTransform.fourier_sub, sub_apply, mul_sub]
    rw [hsub, hsum Finset.univ]
    simp_rw [hsum Finset.univ, hc, Finset.sum_neg_distrib]
  have hmain := fourier_positiveMetricDivergence_sub_correction b₀ b u x
  change U (_ - _) x = _ + ∑ i : Fin 3, ∑ j : Fin 3, c * ∫ z, M i j z at hmain
  have hsub (f g : 𝓢(Space, ℂ)) : U (f - g) x = U f x - U g x := by
    simp only [U, unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_sub, sub_apply, mul_sub]
  rw [hsub, hcorr] at hmain
  have he (i j : Fin 3) (z : Space) :
      (((x - (1 / 2 : ℝ) • z) i : ℂ) * ((x - (1 / 2 : ℝ) • z) j : ℂ) -
        (1 / 4 : ℂ) * (z i : ℂ) * (z j : ℂ)) * U (b i j) z * U u (x - z) =
        M i j z - C i j z := by simp only [M, C, B, sub_mul]
  simp_rw [← show U = unitaryAngularFourier from rfl, he]
  change _ = _ + ∑ i : Fin 3, ∑ j : Fin 3, c * ∫ z, M i j z - C i j z
  simp_rw [integral_sub (hM _ _) (hC _ _), mul_sub, Finset.sum_sub_distrib]
  rw [add_mul, one_mul] at hmain
  linear_combination hmain


section ProductTail

variable {ι : Type*} [Fintype ι]

/-- The separated shift estimate for a Fourier integral with finitely many
independent coefficient shifts. The exponent `d` counts all polynomial
shift losses before spending `m` additional moments for the gain. -/
theorem memLp_lowCarrier_product_tail {f : ι → Space → ℂ} {A : ι → ℝ}
    {H c C : ℝ} {g : Space → ℂ} {K : Space → (ι → Space) → ℂ} {d m : ℕ}
    (hH : 0 < H) (hc : 0 < c) (hC : 0 ≤ C)
    (hf : ∀ i, Measurable (f i))
    (hfA : ∀ i, ∀ᵐ z ∂(volume : Measure Space), ‖f i z‖ ≤ A i * J z ^ (-60 : ℤ))
    (hK : Measurable (Function.uncurry K)) (hg : Measurable g) (hg₂ : MemLp g 2 volume)
    (hdm : d + m ≤ 55)
    (hs : ∀ x z, totalShiftSize z < c / H → K x z = 0)
    (hdom : ∀ x z, ‖K x z‖ ≤
      (C * ((1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖)) * ‖g (x - ∑ i, z i)‖) :
    let μ := Measure.pi (fun _ : ι ↦ (volume : Measure Space))
    let E := fun x ↦ ∫ z, K x z ∂μ
    (∀ᵐ x ∂(volume : Measure Space), Integrable (K x) μ) ∧
    MemLp E 2 volume ∧ norm₂ E ≤
      (C * ((H / c) ^ m * (((Fintype.card ι : ℝ) + 1) ^ (d + m) *
        ∏ i, (A i * weylMomentConstant)))) * norm₂ g := by
  intro μ E
  let S : Set (ι → Space) := {z | c / H ≤ totalShiftSize z}
  let B : (ι → Space) → ℝ := fun z ↦ (1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_totalShiftSize
  have hB : Measurable B := ((measurable_const.add measurable_totalShiftSize).pow_const d).mul
    (Finset.measurable_prod _ fun i _ ↦ (hf i).norm.comp (measurable_pi_apply i))
  have hB₀ (z : ι → Space) : 0 ≤ B z :=
    mul_nonneg (pow_nonneg (by positivity [totalShiftSize_nonneg z]) d)
      (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
  have hiB : Integrable (S.indicator (fun z ↦ C * B z)) μ :=
    (((weyl_product_shift_moment (fun i ↦ (hf i).aestronglyMeasurable) hfA
      (show d ≤ 55 by omega)).1).const_mul C).indicator hS
  have hsum : Measurable (fun z : ι → Space ↦ ∑ i, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  obtain ⟨hi, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := μ) hsum hK ((measurable_const.mul hB).indicator hS) hiB
    (indicator_nonneg (fun z _ ↦ mul_nonneg hC (hB₀ z))) hg hg₂ (fun x z ↦ by
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        exact hdom x z
      · rw [indicator_of_notMem hz, zero_mul, hs x z (lt_of_not_ge hz), norm_zero])
  refine ⟨hi, hm, hn.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  rw [integral_indicator hS]
  change (∫ z in S, C * B z ∂μ) ≤ _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (weyl_product_shift_tail
    (fun i ↦ (hf i).aestronglyMeasurable) hfA hS hc hH (fun _ hz ↦ hz) hdm) hC

/-- A uniform, positive scaled separation gives strong convergence to zero
on spacetime when the input energy is uniformly bounded. The product
weights can be read directly from the number of moments spent per slice. -/
theorem tendsto_lpNorm_lowCarrier_product_tail {τ : Measure ℝ} [SFinite τ]
    {f : ι → Space → ℂ} {A : ι → ℝ} {c C B : ℝ} {h : ℕ → ℝ}
    {H : ℕ → ℝ → ℝ} {g : ℕ → ℝ × Space → ℂ}
    {K : ℕ → (ℝ × Space) × (ι → Space) → ℂ} {d m : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (hA : ∀ i, 0 ≤ A i)
    (hh : Tendsto h atTop (𝓝 0)) (hm : m ≠ 0)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n) (hh₀ : ∀ n, 0 ≤ h n)
    (hf : ∀ i, Measurable (f i))
    (hfA : ∀ i, ∀ᵐ z ∂(volume : Measure Space), ‖f i z‖ ≤ A i * J z ^ (-60 : ℤ))
    (hK : ∀ n, Measurable (K n)) (hg : ∀ n, Measurable (g n))
    (hg₂ : ∀ n, MemLp (g n) 2 (τ.prod volume)) (hgB : ∀ n, lpNorm (g n) 2 (τ.prod volume) ≤ B)
    (hdm : d + m ≤ 55)
    (hs : ∀ n, ∀ᵐ a ∂τ, ∀ x z, totalShiftSize z < c / H n a → K n ((a, x), z) = 0)
    (hdom : ∀ n, ∀ᵐ a ∂τ, ∀ x z, ‖K n ((a, x), z)‖ ≤
      (C * ((1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖)) * ‖g n (a, x - ∑ i, z i)‖) :
    let μ := Measure.pi (fun _ : ι ↦ (volume : Measure Space))
    let E := fun n ax ↦ ∫ z, K n (ax, z) ∂μ
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro μ E
  let D := ((Fintype.card ι : ℝ) + 1) ^ (d + m) * ∏ i, (A i * weylMomentConstant)
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (hA i) weylMomentConstant_nonneg)
  let M (n : ℕ) := C * ((h n / c) ^ m * D)
  have hM (n : ℕ) : 0 ≤ M n :=
    mul_nonneg hC (mul_nonneg (pow_nonneg (div_nonneg (hh₀ n) hc.le) _) hD)
  have hbound (n : ℕ) : MemLp (E n) 2 (τ.prod volume) ∧
      lpNorm (E n) 2 (τ.prod volume) ≤ M n * lpNorm (g n) 2 (τ.prod volume) := by
    have hgm : ∀ᵐ a ∂τ, MemLp (fun x ↦ g n (a, x)) 2 volume := by
      have hi := (memLp_two_iff_integrable_sq_norm (hg₂ n).aestronglyMeasurable).mp (hg₂ n)
      filter_upwards [hi.prod_right_ae] with a ha
      exact (memLp_two_iff_integrable_sq_norm
        ((hg n).comp measurable_prodMk_left).aestronglyMeasurable).mpr ha
    apply memLp_metric_remainder_of_slice_bound (hM n) (hg₂ n)
      (hK n).stronglyMeasurable.integral_prod_right'.measurable
    filter_upwards [hH n, hgm, hs n, hdom n] with a ha hga hsa hda
    have ht := memLp_lowCarrier_product_tail (K := fun x z ↦ K n ((a, x), z)) ha.1 hc hC hf hfA
      ((hK n).comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd))
      ((hg n).comp measurable_prodMk_left) hga hdm hsa hda
    refine ⟨ht.2.1, ht.2.2.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg ha.1.le hc.le)
        (div_le_div_of_nonneg_right ha.2 hc.le) _) hD) hC
  refine ⟨fun n ↦ (hbound n).1, squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (fun n ↦ (hbound n).2.trans (mul_le_mul_of_nonneg_left (hgB n) (hM n))) ?_⟩
  have hh' : Tendsto (fun n ↦ (h n / c) ^ m) atTop (𝓝 0) := by
    simpa only [zero_div, zero_pow hm] using (hh.div_const c).pow m
  simpa only [M, zero_mul, mul_zero] using
    (tendsto_const_nhds (x := C)).mul (hh'.mul (tendsto_const_nhds (x := D))) |>.mul
      (tendsto_const_nhds (x := B))

end ProductTail

/-- Insert the intermediate Fourier cutoff at `3K₀/4`. Below it the
commutator requires a large shift. Above it any left factor supported
at midpoint bracket at most `K₀/2` requires a large shift. -/
theorem low_carrier_intermediate_cutoff_separation {H K₀ : ℝ} {χ : ℝ → ℝ}
    {q : Space → Space → ℂ} {v : Space → ℂ}
    (hH : 0 < H) (hone : ∀ t, t ≤ K₀ → χ t = 1)
    (x z s : Space) (hlow : H * J (x - (1 / 2 : ℝ) • z) ≤ K₀ / 2)
    (hs : ‖z‖ + ‖s‖ < (K₀ / 4) / H) :
    highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v (x - z) s = 0 := by
  by_cases hcut : H * J (x - z) ≤ 3 * K₀ / 4
  · exact highCutoffCommutatorKernel_eq_zero_of_low_output hH hone
      (by linarith only [hcut]) ((le_add_of_nonneg_left (norm_nonneg z)).trans_lt hs)
  · have he : x - (1 / 2 : ℝ) • z = (x - z) + (1 / 2 : ℝ) • z := by module
    have hd := (abs_le.mp (abs_japaneseBracket_add_sub_le (x - z) ((1 / 2 : ℝ) • z))).1
    rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hd
    have hf := mul_le_mul_of_nonneg_left hd hH.le
    have hz := (lt_div_iff₀ hH).mp ((le_add_of_nonneg_right (norm_nonneg s)).trans_lt hs)
    exfalso
    have hcut' := lt_of_not_ge hcut
    nlinarith only [hf, hz, hcut', hlow, mul_nonneg hH.le (norm_nonneg z)]


/-- On the transition of the moving cutoff, the true bracket is controlled
by the saturated bracket. This gives both time multiplier bounds with
their exact transition support. -/
theorem exists_low_carrier_time_multiplier_bound {χ : ℝ → ℝ} {K₀ : ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hone : ∀ t, t ≤ K₀ → χ t = 1) (hzero : ∀ t, 2 * K₀ ≤ t → χ t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h δ a : ℝ), 0 ≤ h → ∀ x : Space,
      let m := deriv (fun t ↦ P χ (carrierScale h δ t) x) a
      let H := carrierScale h δ a
      |m| ≤ C * |δ| ∧
      J x * |m| ≤ (C * Real.sqrt (1 + (2 * K₀) ^ 2)) * |δ| * carrierQ H x ∧
      (H * J x < K₀ → m = 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_timeDerivs_carrierP_le (E := Space) hχ hone hzero
  refine ⟨C, hC, fun h δ a hh x ↦ ?_⟩
  intro m H
  have hm : |m| ≤ C * |δ| := (hbound h δ a x).1
  refine ⟨hm, ?_, fun hx ↦ (timeDerivs_carrierP_eq_zero hχ hone hzero (Or.inl hx)).1⟩
  by_cases ht : H * J x ≤ 2 * K₀
  · have hH : 0 ≤ H := mul_nonneg hh (Real.exp_pos _).le
    have he : J x = Real.sqrt (1 + (H * J x) ^ 2) * carrierQ H x := by
      rw [carrierQ, mul_div_cancel₀]
      exact (Real.sqrt_pos.2 (by positivity)).ne'
    have hs : Real.sqrt (1 + (H * J x) ^ 2) ≤ Real.sqrt (1 + (2 * K₀) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add_right
        (pow_le_pow_left₀ (mul_nonneg hH (japaneseBracket_pos x).le) ht 2) 1)
    have hq : 0 ≤ carrierQ H x := (carrierQ_pos_le_bracket H x).1.le
    calc
      _ ≤ J x * (C * |δ|) := mul_le_mul_of_nonneg_left hm (japaneseBracket_pos x).le
      _ = (Real.sqrt (1 + (H * J x) ^ 2) * carrierQ H x) * (C * |δ|) :=
        congrArg (· * (C * |δ|)) he
      _ ≤ (Real.sqrt (1 + (2 * K₀) ^ 2) * carrierQ H x) * (C * |δ|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hq)
          (mul_nonneg hC (abs_nonneg δ))
      _ = _ := by ring
  · have hz : m = 0 := (timeDerivs_carrierP_eq_zero hχ hone hzero (Or.inr (lt_of_not_ge ht))).1
    rw [hz, abs_zero, mul_zero]
    positivity [(carrierQ_pos_le_bracket H x).1]

/-- The order-one Weyl dispersion converts the bracket estimate to the
estimate with the actual outer `Λᵧ`. The shift measure can include the
constant part of the dispersion. -/
theorem memLp_lowCarrier_outer_dispersion {ν : Measure Space}
    {l : Space → Space → ℂ} {A : Space → ℝ} {E : Space → ℂ}
    (hl : Measurable (Function.uncurry l))
    (hA : ∀ᵐ z ∂ν, ∀ x, ‖l z x‖ ≤ A z * J x)
    (hM : Integrable (fun z ↦ A z * (2 * J z)) ν)
    (hE : MemLp (fun x ↦ J x • E x) 2 volume) :
    MemLp (weylShiftIntegral ν l E) 2 volume ∧
      norm₂ (weylShiftIntegral ν l E) ≤
        (∫ z, A z * (2 * J z) ∂ν) * norm₂ (fun x ↦ J x • E x) := by
  obtain ⟨_, hm, hn⟩ := memLp_weylShiftIntegral 1 1 hl
    (by simpa only [Real.rpow_one] using hA)
    (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hM)
    (by simpa only [Real.rpow_one] using hE)
  exact ⟨by simpa only [sub_self, Real.rpow_zero, one_smul] using hm,
    by simpa only [sub_self, Real.rpow_zero, one_smul, abs_zero, abs_one,
      zero_add, Real.rpow_one] using hn⟩


/-- Ellipticity transfers the support (Hλ ≤ 1/2) of a smooth
metric localization to a fixed Fourier support margin. This applies
before the spatial Fourier transform of the symbol. -/
theorem metric_low_symbol_eq_zero_of_bracket {H K₀ : ℝ}
    {b : ℝ → Space → Space →L[ℝ] Space} {a : ℝ} {q : Space → Space → ℂ}
    (hH : 0 ≤ H) (hK : 0 ≤ K₀)
    (hell : ∀ y ξ, J ξ ≤ K₀ * metricDispersion b a y ξ)
    (hsupp : ∀ y ξ, (1 / 2 : ℝ) < H * metricDispersion b a y ξ → q y ξ = 0)
    {ξ : Space} (hξ : K₀ / 2 < H * J ξ) :
    (fun y ↦ q y ξ) = 0 := by
  funext y
  apply hsupp
  by_contra! hh
  have he := mul_le_mul_of_nonneg_left (hell y ξ) hH
  have ht := mul_le_mul_of_nonneg_left hh hK
  nlinarith only [he, ht, hξ]

/-- The normalized dispersion amplitude costs one absolute shift moment
when it acts on a bracket-weighted output of the commutator. -/
theorem norm_outer_dispersion_div_bracket_le {l : Space → Space → ℂ} {A : ℝ}
    {x z : Space} (hA : 0 ≤ A)
    (hl : ‖l z (x - (1 / 2 : ℝ) • z)‖ ≤ A * J (x - (1 / 2 : ℝ) • z)) :
    ‖l z (x - (1 / 2 : ℝ) • z) / (J (x - z) : ℂ)‖ ≤ A * (2 * J z) := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_pos _).le]
  apply (div_le_iff₀ (japaneseBracket_pos _)).2
  exact hl.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (japaneseBracket_midpoint_le x z) hA)

/-- The localizer and the outer dispersion may both shift frequencies.
The intermediate Fourier cutoff is applied on the output of the inner
commutator, with a gap to each of the two supports. -/
theorem low_carrier_three_shift_kernel_eq_zero {H K₀ : ℝ} {χ : ℝ → ℝ}
    {p l q : Space → Space → ℂ} {v : Space → ℂ}
    (hH : 0 < H) (hone : ∀ t, t ≤ K₀ → χ t = 1)
    (hp : ∀ z ξ, K₀ / 2 < H * J ξ → p z ξ = 0)
    (x : Space) (z : Fin 3 → Space) (hz : totalShiftSize z < (K₀ / 4) / H) :
    p (z 0) (x - (1 / 2 : ℝ) • z 0) *
      l (z 1) (x - z 0 - (1 / 2 : ℝ) • z 1) *
      highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v (x - z 0 - z 1) (z 2) = 0 := by
  let y := x - z 0 - z 1
  have hs : ‖z 0‖ + ‖z 1‖ + ‖z 2‖ < (K₀ / 4) / H := by
    simpa only [totalShiftSize, Fin.sum_univ_three, add_assoc] using hz
  by_cases hcut : H * J y ≤ 3 * K₀ / 4
  · rw [highCutoffCommutatorKernel_eq_zero_of_low_output hH hone
      (x := y) (z := z 2) (by linarith only [hcut])
        ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt hs), mul_zero]
  · suffices K₀ / 2 < H * J (x - (1 / 2 : ℝ) • z 0) by rw [hp _ _ this, zero_mul, zero_mul]
    have hd : ‖(1 / 2 : ℝ) • z 0 + z 1‖ ≤ ‖z 0‖ + ‖z 1‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [norm_nonneg (z 0)]
    have he : y + ((1 / 2 : ℝ) • z 0 + z 1) = x - (1 / 2 : ℝ) • z 0 := by
      dsimp only [y]
      module
    have hg := (abs_le.mp (abs_japaneseBracket_add_sub_le y ((1 / 2 : ℝ) • z 0 + z 1))).1
    rw [he] at hg
    have ht := mul_le_mul_of_nonneg_left ((neg_le_neg hd).trans hg) hH.le
    have hr := (lt_div_iff₀ hH).mp ((le_add_of_nonneg_right (norm_nonneg (z 2))).trans_lt hs)
    have hcut' := lt_of_not_ge hcut
    nlinarith only [ht, hr, hcut']


private theorem bracket_le_one_add_norm (z : Space) : J z ≤ 1 + ‖z‖ := by
  unfold japaneseBracket
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith only [norm_nonneg z]

/-- The three-shift kernel for a smooth left localization of a commutator
with one outer dispersion. In addition to the inner commutator moments,
one shift moment is spent on moving the dispersion to the input bracket. -/
theorem norm_lowCarrier_three_shift_kernel_le {H α C : ℝ} {χ : ℝ → ℝ}
    {p l q : Space → Space → ℂ} {v : Space → ℂ} {e : Space → ℝ}
    {f : Fin 3 → Space → ℂ} (n m : ℕ) (hα : 0 ≤ α) (hC : 0 ≤ C) (he : ∀ x, 0 ≤ e x)
    (hp : ∀ z x, ‖p z x‖ ≤ ‖f 0 z‖)
    (hl : ∀ z x, ‖l z x‖ ≤ ‖f 1 z‖ * J x)
    (hq : ∀ z x, ‖q z x‖ ≤ ‖f 2 z‖ * J x ^ (n + 1))
    (hd : ∀ y s : Space, (α * J y) * (|P χ H (y - s) - P χ H y| * J (y - s)) ≤
      C * J s ^ m * e (y - s))
    (x : Space) (z : Fin 3 → Space) :
    let y := x - z 0 - z 1
    let g := fun ξ ↦ (J ξ ^ n * e ξ) • v ξ
    ‖p (z 0) (x - (1 / 2 : ℝ) • z 0) *
      l (z 1) (x - z 0 - (1 / 2 : ℝ) • z 1) *
      (α • highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v y (z 2))‖ ≤
      (2 ^ (n + 2) * C * ((1 + totalShiftSize z) ^ (n + 1 + m + 1) *
        ∏ i, ‖f i (z i)‖)) * ‖g (x - ∑ i, z i)‖ := by
  intro y g
  let B := highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v y (z 2)
  have hinner' : ‖(α * J y) • B‖ ≤
      (‖f 2 (z 2)‖ * 2 ^ (n + 1) * C * J (z 2) ^ (n + 1 + m)) * ‖g (y - z 2)‖ := by
    exact lowCarrier_weighted_kernel_le n m (norm_nonneg _)
      (fun t ↦ mul_nonneg hα (japaneseBracket_pos t).le) he
      (q := fun _ t ↦ q (z 2) t) (fun _ t ↦ hq (z 2) t) hd y (z 2)
  have hl' := (hl (z 1) (x - z 0 - (1 / 2 : ℝ) • z 1)).trans
    (mul_le_mul_of_nonneg_left (japaneseBracket_midpoint_le (x - z 0) (z 1)) (norm_nonneg _))
  have hJn (i : Fin 3) : J (z i) ≤ 1 + totalShiftSize z :=
    (bracket_le_one_add_norm (z i)).trans (add_le_add_right
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ i)) 1)
  have hweight : J (z 1) * J (z 2) ^ (n + 1 + m) ≤
      (1 + totalShiftSize z) ^ (n + 1 + m + 1) := by
    rw [pow_succ, mul_comm ((1 + totalShiftSize z) ^ (n + 1 + m))]
    exact mul_le_mul (hJn 1) (pow_le_pow_left₀ (japaneseBracket_pos _).le (hJn 2) _)
      (pow_nonneg (japaneseBracket_pos _).le _) (by positivity [totalShiftSize_nonneg z])
  have hy : y - z 2 = x - ∑ i, z i := by
    dsimp only [y]
    rw [Fin.sum_univ_three]
    abel
  simp only [norm_mul, norm_smul, Real.norm_of_nonneg hα]
  change ‖p _ _‖ * ‖l _ _‖ * (α * ‖B‖) ≤ _
  calc
    _ ≤ ‖f 0 (z 0)‖ * (‖f 1 (z 1)‖ * ((2 * J (z 1)) * J y)) * (α * ‖B‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hp _ _) hl' (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hα (norm_nonneg _))
    _ = (‖f 0 (z 0)‖ * ‖f 1 (z 1)‖ * (2 * J (z 1))) * ‖(α * J y) • B‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hα (japaneseBracket_pos y).le)]
      ring
    _ ≤ (‖f 0 (z 0)‖ * ‖f 1 (z 1)‖ * (2 * J (z 1))) *
        ((‖f 2 (z 2)‖ * 2 ^ (n + 1) * C * J (z 2) ^ (n + 1 + m)) * ‖g (y - z 2)‖) :=
      mul_le_mul_of_nonneg_left hinner' (by positivity [japaneseBracket_pos (z 1)])
    _ = (2 ^ (n + 2) * C * (∏ i, ‖f i (z i)‖) * ‖g (x - ∑ i, z i)‖) *
        (J (z 1) * J (z 2) ^ (n + 1 + m)) := by
      rw [hy, Fin.prod_univ_three, show n + 2 = (n + 1) + 1 by omega, pow_succ (2 : ℝ) (n + 1)]
      ring
    _ ≤ (2 ^ (n + 2) * C * (∏ i, ‖f i (z i)‖) * ‖g (x - ∑ i, z i)‖) *
        (1 + totalShiftSize z) ^ (n + 1 + m + 1) :=
      mul_le_mul_of_nonneg_left hweight
        (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          (norm_nonneg _))
    _ = _ := by ring


/-- The Fourier shift integrand for left Weyl localization of a low
commutator after one outer dispersion. The shifts are ordered from
the left operator to the right operator. -/
@[expose] noncomputable def lowCarrierLocalizedKernel
    (H α : ℝ) (χ : ℝ → ℝ) (p l q : Space → Space → ℂ) (v : Space → ℂ)
    (x : Space) (z : Fin 3 → Space) : ℂ :=
  p (z 0) (x - (1 / 2 : ℝ) • z 0) *
    l (z 1) (x - z 0 - (1 / 2 : ℝ) • z 1) *
      (α • highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v (x - z 0 - z 1) (z 2))

/-- Localized commutators with an outer dispersion tend to zero in joint
spacetime `L²`. With `scaled = false` the estimate uses the saturated
input bracket and with `scaled = true` it uses the ordinary spatial
energy. For order-one drift take `r = 0`; for the metric take `r = 1`.
The bound spends three increment moments, `r + 1` midpoint moments,
one dispersion moment and one moment for the separated gain. -/
theorem tendsto_lpNorm_lowCarrierLocalized {τ : Measure ℝ} [SFinite τ]
    (scaled : Bool) (r : ℕ) (hr : r + 6 ≤ 55)
    {K₀ B : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0} {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ}
    {p l q : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → Space → ℂ}
    {f : Fin 3 → Space → ℂ} {A : Fin 3 → ℝ}
    (hK : 0 < K₀) (hχ : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K₀ → χ t = 1) (hzero : ∀ t, 2 * K₀ ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1)
    (hf : ∀ i, Measurable (f i)) (hA : ∀ i, 0 ≤ A i)
    (hfA : ∀ i, ∀ᵐ z ∂(volume : Measure Space), ‖f i z‖ ≤ A i * J z ^ (-60 : ℤ))
    (hsupp : ∀ n a z x, K₀ / 2 < H n a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ ‖f 0 z‖)
    (hl : ∀ n a z x, ‖l n a z x‖ ≤ ‖f 1 z‖ * J x)
    (hq : ∀ n a z x, ‖q n a z x‖ ≤ ‖f 2 z‖ * J x ^ (r + 1)) :
    let α (n : ℕ) (a : ℝ) := if scaled then H n a else 1
    let e (n : ℕ) (a : ℝ) (x : Space) := if scaled then 1 else carrierQ (H n a) x
    let g := fun n (ax : ℝ × Space) ↦ (J ax.2 ^ r * e n ax.1 ax.2) • v n ax.1 ax.2
    let K := fun n (t : (ℝ × Space) × (Fin 3 → Space)) ↦
      lowCarrierLocalizedKernel (H n t.1.1) (α n t.1.1) χ
        (p n t.1.1) (l n t.1.1) (q n t.1.1) (v n t.1.1) t.1.2 t.2
    let E := fun n ax ↦ ∫ z, K n (ax, z) ∂(Measure.pi (fun _ : Fin 3 ↦ (volume : Measure Space)))
    (∀ n, Measurable (K n)) → (∀ n, Measurable (g n)) →
    (∀ n, MemLp (g n) 2 (τ.prod volume)) →
    (∀ n, lpNorm (g n) 2 (τ.prod volume) ≤ B) →
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro α e g K E hKm hgm hg₂ hgB
  let C : ℝ := (L : ℝ) * (2 + 2 * K₀) * Real.sqrt 2 * (2 * K₀ + 1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply tendsto_lpNorm_lowCarrier_product_tail (c := K₀ / 4) (d := r + 1 + 3 + 1) (m := 1)
    (C := 2 ^ (r + 2) * C) (by positivity) (by positivity) hA hh one_ne_zero
    (fun n ↦ (hH n).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩) hh₀ hf hfA hKm hgm hg₂ hgB
    (by omega)
  · intro n
    filter_upwards [hH n] with a ha x z hz
    have hz' := low_carrier_three_shift_kernel_eq_zero
      (q := q n a) (v := v n a) (l := l n a) ha.1 hone (hsupp n a) x z hz
    have he : K n ((a, x), z) = (α n a : ℂ) *
        (p n a (z 0) (x - (1 / 2 : ℝ) • z 0) *
          l n a (z 1) (x - z 0 - (1 / 2 : ℝ) • z 1) *
          highCutoffCommutatorKernel (H n a) χ (fun _ ↦ 1) (q n a) (v n a)
            (x - z 0 - z 1) (z 2)) := by
      simp only [K, lowCarrierLocalizedKernel, Complex.real_smul]
      ring
    rw [he, hz', mul_zero]
  · intro n
    filter_upwards [hH n] with a ha x z
    have hα : 0 ≤ α n a := by cases scaled <;> simp [α, ha.1.le]
    have he : ∀ y, 0 ≤ e n a y := by
      intro y
      cases scaled <;> simp [e, (carrierQ_pos_le_bracket (H n a) y).1.le]
    exact norm_lowCarrier_three_shift_kernel_le r 3 hα hC he (hp n a) (hl n a) (hq n a)
      (fun y s ↦ by
        have hb := low_carrier_increment_weighted_le ha.1.le ha.2.2
          (show 0 ≤ 2 * K₀ by positivity) hχ hzero y s
        cases scaled
        · simpa only [α, e, Bool.false_eq_true, ite_false, one_mul, C] using hb.2.1
        · simpa only [α, e, ite_true, mul_one, C] using hb.2.2)
      x z


/-- The Fourier shift integrand for direct left Weyl localization of
a low commutator. -/
@[expose] noncomputable def lowCarrierDirectLocalizedKernel
    (H : ℝ) (χ : ℝ → ℝ) (p q : Space → Space → ℂ) (v : Space → ℂ)
    (x : Space) (z : Fin 2 → Space) : ℂ :=
  p (z 0) (x - (1 / 2 : ℝ) • z 0) *
    highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v (x - z 0) (z 1)

/-- Directly localized drift and metric cutoff commutators vanish in joint
spacetime `L²`. Order-one drift uses `r = 0` and the unweighted velocity
bound. Order-two metric uses `r = 1` and one spatial energy derivative. -/
theorem tendsto_lpNorm_lowCarrierDirectLocalized {τ : Measure ℝ} [SFinite τ]
    (r : ℕ) (hr : r + 4 ≤ 55)
    {K₀ B : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0} {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ}
    {p q : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → Space → ℂ}
    {f : Fin 2 → Space → ℂ} {A : Fin 2 → ℝ}
    (hK : 0 < K₀) (hχ : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K₀ → χ t = 1) (hzero : ∀ t, 2 * K₀ ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1)
    (hf : ∀ i, Measurable (f i)) (hA : ∀ i, 0 ≤ A i)
    (hfA : ∀ i, ∀ᵐ z ∂(volume : Measure Space), ‖f i z‖ ≤ A i * J z ^ (-60 : ℤ))
    (hsupp : ∀ n a z x, K₀ / 2 < H n a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ ‖f 0 z‖)
    (hq : ∀ n a z x, ‖q n a z x‖ ≤ ‖f 1 z‖ * J x ^ (r + 1)) :
    let g := fun n (ax : ℝ × Space) ↦ J ax.2 ^ r • v n ax.1 ax.2
    let K := fun n (t : (ℝ × Space) × (Fin 2 → Space)) ↦
      lowCarrierDirectLocalizedKernel (H n t.1.1) χ
        (p n t.1.1) (q n t.1.1) (v n t.1.1) t.1.2 t.2
    let E := fun n ax ↦ ∫ z, K n (ax, z) ∂(Measure.pi (fun _ : Fin 2 ↦ (volume : Measure Space)))
    (∀ n, Measurable (K n)) → (∀ n, Measurable (g n)) →
    (∀ n, MemLp (g n) 2 (τ.prod volume)) →
    (∀ n, lpNorm (g n) 2 (τ.prod volume) ≤ B) →
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro g K E hKm hgm hg₂ hgB
  let C : ℝ := (L : ℝ) * (2 + 2 * K₀) * Real.sqrt 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply tendsto_lpNorm_lowCarrier_product_tail (c := K₀ / 4) (d := r + 1 + 2) (m := 1)
    (C := 2 ^ (r + 1) * C) (by positivity) (by positivity) hA hh one_ne_zero
    (fun n ↦ (hH n).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩) hh₀ hf hfA hKm hgm hg₂ hgB
    (by omega)
  · intro n
    filter_upwards [hH n] with a ha x z hz
    by_cases hp' : K₀ / 2 < H n a * J (x - (1 / 2 : ℝ) • z 0)
    · simp only [K, lowCarrierDirectLocalizedKernel, hsupp n a _ _ hp', zero_mul]
    · have he := low_carrier_intermediate_cutoff_separation
        (q := q n a) (v := v n a) ha.1 hone x (z 0) (z 1) (le_of_not_gt hp')
        (by simpa only [totalShiftSize, Fin.sum_univ_two] using hz)
      simp only [K, lowCarrierDirectLocalizedKernel, he, mul_zero]
  · intro n
    filter_upwards [hH n] with a ha x z
    have hi := lowCarrier_weighted_kernel_le (A := ‖f 1 (z 1)‖)
      (q := fun _ ξ ↦ q n a (z 1) ξ) (v := v n a) (w := fun _ ↦ 1) (e := fun _ ↦ 1)
      r 2 (norm_nonneg _) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ξ ↦ hq n a (z 1) ξ)
      (fun y s ↦ by simpa only [one_mul, mul_one, C] using
        (low_carrier_increment_weighted_le ha.1.le ha.2.2
          (show 0 ≤ 2 * K₀ by positivity) hχ hzero y s).1) (x - z 0) (z 1)
    simp only [one_smul, mul_one] at hi
    have hj : J (z 1) ≤ 1 + totalShiftSize z := by
      simp only [totalShiftSize, Fin.sum_univ_two]
      linarith only [bracket_le_one_add_norm (z 1), norm_nonneg (z 0)]
    have he : x - z 0 - z 1 = x - ∑ i, z i := by rw [Fin.sum_univ_two]; abel
    simp only [K, lowCarrierDirectLocalizedKernel, norm_mul]
    refine (mul_le_mul (hp n a _ _) hi (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [he]
    simp only [g, Fin.prod_univ_two]
    calc
      _ = (2 ^ (r + 1) * C * (‖f 0 (z 0)‖ * ‖f 1 (z 1)‖) *
          ‖J (x - ∑ i, z i) ^ r • v n a (x - ∑ i, z i)‖) * J (z 1) ^ (r + 1 + 2) := by ring
      _ ≤ (2 ^ (r + 1) * C * (‖f 0 (z 0)‖ * ‖f 1 (z 1)‖) *
          ‖J (x - ∑ i, z i) ^ r • v n a (x - ∑ i, z i)‖) *
            (1 + totalShiftSize z) ^ (r + 1 + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (japaneseBracket_pos _).le hj _) (by positivity)
      _ = _ := by ring


/-- The exact shift amplitude of the nonconstant part of the divergence
metric for one matrix entry. -/
@[expose] noncomputable def lowCarrierMetricAmplitude
    (b : 𝓢(Space, ℂ)) (i j : Fin 3) (z ξ : Space) : ℂ :=
  (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) : ℂ) *
    (((ξ i : ℂ) * (ξ j : ℂ)) - (1 / 4 : ℂ) * (z i : ℂ) * (z j : ℂ)) *
      unitaryAngularFourier b z

/-- The divergence correction costs two shift powers. Its contribution
fits the same order-two midpoint estimate as the principal term. -/
theorem norm_lowCarrierMetricAmplitude_le
    (b : 𝓢(Space, ℂ)) (i j : Fin 3) (z ξ : Space) :
    ‖lowCarrierMetricAmplitude b i j z ξ‖ ≤
      (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) *
        (1 + (1 / 4 : ℝ) * ‖z‖ ^ 2) * ‖unitaryAngularFourier b z‖) * J ξ ^ (2 : ℕ) := by
  have hcoord (y : Space) (i : Fin 3) : ‖(y i : ℂ)‖ ≤ ‖y‖ := by
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le y i
  have h₁ : ‖(ξ i : ℂ) * (ξ j : ℂ)‖ ≤ J ξ ^ (2 : ℕ) := by
    rw [norm_mul, sq]
    exact mul_le_mul ((hcoord ξ i).trans (norm_le_japaneseBracket ξ))
      ((hcoord ξ j).trans (norm_le_japaneseBracket ξ)) (norm_nonneg _) (japaneseBracket_pos ξ).le
  have h₂ : ‖(1 / 4 : ℂ) * (z i : ℂ) * (z j : ℂ)‖ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num [norm_div], sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hcoord z i) (hcoord z j) (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  rw [lowCarrierMetricAmplitude, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (Real.sqrt_nonneg _)) (norm_nonneg _)).trans ?_
  have hJ : 1 ≤ J ξ ^ (2 : ℕ) := one_le_pow₀ (one_le_japaneseBracket ξ)
  calc
    _ ≤ Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) *
        (J ξ ^ (2 : ℕ) + (1 / 4 : ℝ) * ‖z‖ ^ 2 * J ξ ^ (2 : ℕ)) *
          ‖unitaryAngularFourier b z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (le_mul_of_one_le_right
          (show 0 ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 by positivity) hJ) _) (Real.sqrt_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

/-- The exact metric commutator on Schwartz inputs. The constant metric
multiplier cancels and the remaining commutator has the order opposite
to `lowCarrierCommutator`. -/
theorem fourier_positiveMetricDivergence_carrierP_sub
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (H : ℝ) (χ : ℝ → ℝ) (u u₀ : 𝓢(Space, ℂ))
    (hu₀ : ∀ x, unitaryAngularFourier u₀ x = (P χ H x : ℂ) * unitaryAngularFourier u x)
    (x : Space) :
    (P χ H x : ℂ) * unitaryAngularFourier (positiveMetricDivergence b₀ b u) x -
      unitaryAngularFourier (positiveMetricDivergence b₀ b u₀) x =
      -∑ i : Fin 3, ∑ j : Fin 3,
        lowCarrierCommutator volume H χ (lowCarrierMetricAmplitude (b i j) i j)
          (unitaryAngularFourier u) x := by
  have hw (w : 𝓢(Space, ℂ)) :
      unitaryAngularFourier (positiveMetricDivergence b₀ b w) x =
        (∑ i : Fin 3, ∑ j : Fin 3, b₀ i j * (x i : ℂ) * (x j : ℂ)) *
          unitaryAngularFourier w x +
        ∑ i : Fin 3, ∑ j : Fin 3, weylFourierOp volume
          (lowCarrierMetricAmplitude (b i j) i j) (unitaryAngularFourier w) x := by
    rw [fourier_positiveMetricDivergence_transition]
    simp only [weylFourierOp, lowCarrierMetricAmplitude, mul_assoc, integral_const_mul]
  have hi (i j : Fin 3) (w : 𝓢(Space, ℂ)) : Integrable (fun z : Space ↦
      lowCarrierMetricAmplitude (b i j) i j z (x - (1 / 2 : ℝ) • z) *
        unitaryAngularFourier w (x - z)) := by
    let f := unitaryAngularFourier (b i j)
    let c := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
    let S := SchwartzMap.seminorm ℝ 0 0 (unitaryAngularFourier w)
    have hI : Integrable (fun z : Space ↦ J z ^ (4 : ℕ) * ‖f z‖) := by
      have he (z : Space) : J z ^ (4 : ℕ) = 1 + 2 * ‖z‖ ^ (2 : ℕ) + ‖z‖ ^ (4 : ℕ) := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, japaneseBracket, Real.sq_sqrt (by positivity)]
        ring
      simp_rw [he, add_mul, mul_assoc, one_mul]
      exact (((f.integrable_pow_mul volume 0).congr
        (.of_forall fun _ ↦ by simp only [pow_zero, one_mul])).add
        ((f.integrable_pow_mul volume 2).const_mul 2)).add (f.integrable_pow_mul volume 4)
    have hm : Continuous (fun z : Space ↦
        lowCarrierMetricAmplitude (b i j) i j z (x - (1 / 2 : ℝ) • z) *
          unitaryAngularFourier w (x - z)) := by
      unfold lowCarrierMetricAmplitude
      fun_prop
    apply (hI.const_mul (c * (2 * J x) ^ (2 : ℕ) * S)).mono' hm.aestronglyMeasurable
    refine .of_forall fun z ↦ ?_
    have hS : ‖unitaryAngularFourier w (x - z)‖ ≤ S :=
      (unitaryAngularFourier w).norm_le_seminorm ℝ (x - z)
    have hmid : J (x - (1 / 2 : ℝ) • z) ≤ 2 * J z * J x := by
      simpa only [neg_smul, ← sub_eq_add_neg, abs_one, Real.rpow_one] using
        japaneseBracket_add_smul_rpow_le x z (s := -(1 / 2 : ℝ)) (by norm_num) 1
    have hz : 1 + (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ J z ^ (2 : ℕ) := by
      rw [japaneseBracket, Real.sq_sqrt (by positivity)]
      nlinarith only [sq_nonneg ‖z‖]
    rw [norm_mul]
    calc
      _ ≤ (c * (1 + (1 / 4 : ℝ) * ‖z‖ ^ 2) * ‖f z‖) *
          J (x - (1 / 2 : ℝ) • z) ^ (2 : ℕ) * S :=
        mul_le_mul (norm_lowCarrierMetricAmplitude_le (b i j) i j z _) hS
          (norm_nonneg _) (by positivity [japaneseBracket_pos (x - (1 / 2 : ℝ) • z)])
      _ ≤ (c * J z ^ (2 : ℕ) * ‖f z‖) * (2 * J z * J x) ^ (2 : ℕ) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)) (norm_nonneg _))
          (pow_le_pow_left₀ (japaneseBracket_pos _).le hmid 2)
          (sq_nonneg _) (by positivity [japaneseBracket_pos z]))
          ((norm_nonneg _).trans hS)
      _ = _ := by ring
  have hc (i j : Fin 3) :
      lowCarrierCommutator volume H χ (lowCarrierMetricAmplitude (b i j) i j)
          (unitaryAngularFourier u) x =
        weylFourierOp volume (lowCarrierMetricAmplitude (b i j) i j) (unitaryAngularFourier u₀) x -
        (P χ H x : ℂ) * weylFourierOp volume (lowCarrierMetricAmplitude (b i j) i j)
          (unitaryAngularFourier u) x := by
    rw [lowCarrierCommutator, integral_high_cutoff_commutator_eq _ _ _ _ _ _ (hi i j u)]
    · simp only [carrierP, Complex.ofReal_one, one_mul]
      congr 2
      exact funext fun y ↦ (hu₀ y).symm
    · simpa only [hu₀] using hi i j u₀
  rw [hw, hw, hu₀ x]
  simp only [hc, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]
  ring


private theorem integral_fin_two_eq_iterated
    (F : (Fin 2 → Space) → ℂ) (hF : Integrable F (Measure.pi (fun _ ↦ volume))) :
    (∫ z, F z ∂(Measure.pi (fun _ ↦ volume))) =
      ∫ z₀ : Space, ∫ z₁ : Space, F ![z₀, z₁] := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Space)
  have he : MeasurePreserving e (Measure.pi (fun _ ↦ volume))
      ((volume : Measure Space).prod volume) := measurePreserving_piFinTwo _
  have hi := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  rw [← he.symm.integral_comp' F]
  exact integral_prod _ hi

/-- The two-shift localized kernel integrates to the composed Fourier
operators wherever the joint shift integrand is integrable. -/
theorem integral_lowCarrierDirectLocalizedKernel_eq
    (H : ℝ) (χ : ℝ → ℝ) (p q : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (hi : Integrable (lowCarrierDirectLocalizedKernel H χ p q v x)
      (Measure.pi (fun _ ↦ volume))) :
    (∫ z, lowCarrierDirectLocalizedKernel H χ p q v x z ∂(Measure.pi (fun _ ↦ volume))) =
      weylShiftIntegral volume p (lowCarrierCommutator volume H χ q v) x := by
  rw [integral_fin_two_eq_iterated _ hi, weylShiftIntegral]
  congr 1
  funext z
  simp only [lowCarrierDirectLocalizedKernel, Matrix.cons_val_zero, Matrix.cons_val_one,
    integral_const_mul, lowCarrierCommutator]

/-- The three-shift localized kernel integrates to localization of the
dispersion applied to the commutator. The integrability hypothesis is
on the joint shift integrand, as in the absolute shift estimate. -/
theorem integral_lowCarrierLocalizedKernel_eq
    (H α : ℝ) (χ : ℝ → ℝ) (p l q : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (hi : Integrable (lowCarrierLocalizedKernel H α χ p l q v x)
      (Measure.pi (fun _ ↦ volume))) :
    (∫ z, lowCarrierLocalizedKernel H α χ p l q v x z ∂(Measure.pi (fun _ ↦ volume))) =
      weylShiftIntegral volume p
        (weylShiftIntegral volume l (fun y ↦ α • lowCarrierCommutator volume H χ q v y)) x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Space) 0
  let F := lowCarrierLocalizedKernel H α χ p l q v x
  have he : MeasurePreserving e (Measure.pi (fun _ ↦ volume))
      ((volume : Measure Space).prod (Measure.pi (fun _ : Fin 2 ↦ volume))) :=
    measurePreserving_piFinSuccAbove _ 0
  have hF := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hi
  change (∫ z, F z ∂(Measure.pi (fun _ ↦ volume))) = _
  rw [← he.symm.integral_comp' F]
  change (∫ z, (F ∘ e.symm) z ∂((volume : Measure Space).prod (Measure.pi (fun _ ↦ volume)))) = _
  rw [integral_prod _ hF, weylShiftIntegral]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with z hz
  rw [integral_fin_two_eq_iterated _ hz, weylShiftIntegral]
  simp only [← integral_const_mul, ← integral_smul, lowCarrierCommutator]
  congr 1
  funext s
  congr 1
  funext t
  change F ![z, s, t] = _
  simp only [F, lowCarrierLocalizedKernel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_assoc]


/-- The separated product estimate with a general finite shift measure for
each factor. This version includes the zero-shift atoms of an exterior
constant metric or a localization constant in space. -/
theorem memLp_lowCarrier_measure_product_tail {ι : Type*} [Fintype ι]
    {μ : ι → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    {H c C : ℝ} {g : Space → ℂ} {K : Space → (ι → Space) → ℂ} {d m : ℕ}
    (hH : 0 < H) (hc : 0 < c) (hC : 0 ≤ C)
    (hK : Measurable (Function.uncurry K)) (hg : Measurable g) (hg₂ : MemLp g 2 volume)
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (d + m)) (μ i))
    (hs : ∀ x z, totalShiftSize z < c / H → K x z = 0)
    (hdom : ∀ x z, ‖K x z‖ ≤
      (C * (1 + totalShiftSize z) ^ d) * ‖g (x - ∑ i, z i)‖) :
    let E := fun x ↦ ∫ z, K x z ∂(Measure.pi μ)
    (∀ᵐ x ∂(volume : Measure Space), Integrable (K x) (Measure.pi μ)) ∧
    MemLp E 2 volume ∧ norm₂ E ≤
      (C * ((H / c) ^ m * (((Fintype.card ι : ℝ) + 1) ^ (d + m) *
        ∏ i, ∫ z, J z ^ (d + m) ∂(μ i)))) * norm₂ g := by
  intro E
  let S : Set (ι → Space) := {z | c / H ≤ totalShiftSize z}
  let W : (ι → Space) → ℝ := fun z ↦ C * (1 + totalShiftSize z) ^ d
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_totalShiftSize
  have hW : Measurable W :=
    measurable_const.mul ((measurable_const.add measurable_totalShiftSize).pow_const d)
  have hW₀ (z : ι → Space) : 0 ≤ W z := by dsimp only [W]; positivity [totalShiftSize_nonneg z]
  have hI : Integrable (S.indicator W) (Measure.pi μ) :=
    ((weyl_measure_product_shift_moment (μ := μ)
      (fun i ↦ integrable_japaneseBracket_pow_of_le (hM i) (Nat.le_add_right d m))).1.const_mul C).indicator hS
  have hsum : Measurable (fun z : ι → Space ↦ ∑ i, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  obtain ⟨hi, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift hsum hK
    (hW.indicator hS) hI (indicator_nonneg fun z _ ↦ hW₀ z) hg hg₂ (fun x z ↦ by
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        exact hdom x z
      · rw [indicator_of_notMem hz, zero_mul, hs x z (lt_of_not_ge hz), norm_zero])
  refine ⟨hi, hm, hn.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
  rw [integral_indicator hS]
  change (∫ z in S, C * (1 + totalShiftSize z) ^ d ∂(Measure.pi μ)) ≤ _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (weyl_measure_product_shift_tail (μ := μ)
    hS hc hH (fun _ hz ↦ hz) hM) hC


/-- The actual skew transport component has the order-one envelope used
in the carrier estimates, with the Fourier coefficient of the drift
as its shift density. -/
theorem norm_linearDriftAmplitude_le_bracket
    (β : Space → ℂ) (e z ξ : Space) :
    ‖linearDriftAmplitude β e z ξ‖ ≤ (‖β z‖ * ‖e‖) * J ξ := by
  rw [linearDriftAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm e ξ).trans
      (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) (norm_nonneg _))) (norm_nonneg _)

end NLW
