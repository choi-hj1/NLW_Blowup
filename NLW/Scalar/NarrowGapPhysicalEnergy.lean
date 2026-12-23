module

public import NLW.Scalar.AtomicTail
public import NLW.Scalar.LevelGapCommutator
public import NLW.Scalar.NarrowWindowComposition

import NLW.Scalar.FourierField
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separated generator tails for narrow-gap physical energy -/

public section

namespace NLW

open MeasureTheory Set FourierTransform
open scoped ContDiff Matrix Matrix.Norms.Elementwise

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- In the ordered product of the narrow test and an order-one generator, cutting
the generator down to a wider scaled annulus changes the Fourier product by a
bounded tail operator. The separation is imposed in the scaled covector, and
the shifted generator is evaluated at its own displaced midpoint. Both shift
measures can have a Dirac mass at zero. -/
private theorem exists_narrow_gap_order_one_tail
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H c R Q A d : ℝ} (hd : |d| ≤ 1 / 2) (hH : 0 < H) (hH₁ : H ≤ 1) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {U : Set Space} {q a : Space → Space → ℂ} {χ : Space → ℝ}
    (hqm : Measurable (Function.uncurry q)) (ham : Measurable (Function.uncurry a))
    (hχm : Measurable χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hq : ∀ l x, ‖q l x‖ ≤ Q)
    (ha : ∀ l x, ‖a l x‖ ≤ A * (1 + ‖H • x‖))
    (hs : ∀ l x, q l x ≠ 0 → H • x ∈ U)
    (hU : ∀ z ∈ U, ‖z‖ ≤ R)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    let e := fun p : Space × Space ↦ fun y : Space ↦
      q p.1 (y + d • p.2) *
        (((1 - χ (H • (y - d • p.1)) : ℝ) : ℂ) * a p.2 (y - d • p.1))
    ∃ E : L² →L[ℂ] L²,
      (∀ u : L², E u =ᵐ[volume] weylPairIntegral μ ν e u) ∧
      ‖E‖ ≤ Q * A * (1 + R) * (H / c) ^ 5 * 3 ^ (6 : ℕ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν) := by
  intro e
  let C := Q * A * (1 + R) * (H / c) ^ 5 * 3 ^ (6 : ℕ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hj : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hEm : Measurable (Function.uncurry e) := by
    have hleft : Measurable (fun xy : (Space × Space) × Space ↦
        (xy.1.1, xy.2 + d • xy.1.2)) := by fun_prop
    have hright : Measurable (fun xy : (Space × Space) × Space ↦
        (xy.1.2, xy.2 - d • xy.1.1)) := by fun_prop
    have hcut : Measurable (fun xy : (Space × Space) × Space ↦
        H • (xy.2 - d • xy.1.1)) := by fun_prop
    exact (hqm.comp hleft).mul
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.sub (hχm.comp hcut))).mul (ham.comp hright))
  have hbound (p : Space × Space) (y : Space) :
      ‖e p y‖ ≤ C * (japaneseBracket p.1 ^ (6 : ℕ) * japaneseBracket p.2 ^ (6 : ℕ)) := by
    let x := y + d • p.2
    let v := y - d • p.1
    let s := ‖p.1‖ + ‖p.2‖
    have hs₀ : 0 ≤ s := by dsimp only [s]; positivity
    change ‖q p.1 x * (((1 - χ (H • v) : ℝ) : ℂ) * a p.2 v)‖ ≤ _
    by_cases hq₀ : q p.1 x = 0
    · rw [hq₀, zero_mul, norm_zero]
      exact mul_nonneg hC (mul_nonneg (pow_nonneg (japaneseBracket_pos _).le _)
        (pow_nonneg (japaneseBracket_pos _).le _))
    by_cases hχ₀ : χ (H • v) = 1
    · rw [hχ₀, sub_self, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg hC (mul_nonneg (pow_nonneg (japaneseBracket_pos _).le _)
        (pow_nonneg (japaneseBracket_pos _).le _))
    have hx := hs _ _ hq₀
    have hdist : ‖H • x - H • v‖ ≤ H * s := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hH.le]
      apply mul_le_mul_of_nonneg_left _ hH.le
      have he : x - v = d • (p.2 + p.1) := by
        dsimp only [x, v]
        rw [smul_add]
        abel
      rw [he, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg d)).trans
        (by
          rw [add_comm ‖p.2‖ ‖p.1‖]
          exact mul_le_of_le_one_left hs₀ (hd.trans (by norm_num)))
    have hs₁ : 1 ≤ (H / c) * s := by
      have h := (hsep _ hx _ hχ₀).trans hdist
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul]
      exact h
    have hv : ‖H • v‖ ≤ R + s := by
      calc
        ‖H • v‖ ≤ ‖H • x‖ + ‖H • x - H • v‖ := by
          simpa only [← norm_neg (H • v - H • x), neg_sub, sub_add_cancel] using
            (norm_add_le (H • v - H • x) (H • x)).trans_eq (add_comm _ _)
        _ ≤ R + H * s := add_le_add (hU _ hx) hdist
        _ ≤ R + s := add_le_add_right (mul_le_of_le_one_left hs₀ hH₁) R
    have hχnorm : ‖((1 - χ (H • v) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hχ _).2)]
      exact sub_le_self _ (hχ _).1
    have hj₁ : 1 + s ≤ 3 * (japaneseBracket p.1 * japaneseBracket p.2) := by
      have hp₁ := le_mul_of_one_le_right (japaneseBracket_pos p.1).le (one_le_japaneseBracket p.2)
      have hp₂ := le_mul_of_one_le_left (japaneseBracket_pos p.2).le (one_le_japaneseBracket p.1)
      have hp := (one_le_japaneseBracket p.1).trans hp₁
      dsimp only [s]
      linarith only [hp, (norm_le_japaneseBracket p.1).trans hp₁,
        (norm_le_japaneseBracket p.2).trans hp₂]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ Q * (1 * (A * (1 + (R + s)))) :=
        mul_le_mul (hq _ _) (mul_le_mul hχnorm
          ((ha _ _).trans (mul_le_mul_of_nonneg_left (add_le_add_right hv 1) hA))
          (norm_nonneg _) zero_le_one) (by positivity) hQ
      _ ≤ Q * A * (1 + R) * (1 + s) := by
        have h := mul_nonneg hR hs₀
        nlinarith only [mul_nonneg (mul_nonneg hQ hA) h]
      _ ≤ Q * A * (1 + R) * (H / c) ^ 5 * (1 + s) ^ 6 := by
        calc
          _ ≤ Q * A * (1 + R) * (1 + s) * ((H / c) * (1 + s)) ^ 5 :=
            le_mul_of_one_le_right (by positivity)
              (one_le_pow₀ (hs₁.trans (mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_left zero_le_one) (div_nonneg hH.le hc.le))))
          _ = _ := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj₁ 6)
          (show 0 ≤ Q * A * (1 + R) * (H / c) ^ 5 by positivity)
        simpa only [C, mul_pow, mul_assoc] using h
  obtain ⟨E, hE, hnorm⟩ := exists_weyl_pair_integral_clm hEm
    (measurable_const.mul ((hj.comp measurable_fst).pow_const 6 |>.mul
      ((hj.comp measurable_snd).pow_const 6)))
    ((hμ.mul_prod hν).const_mul C) hbound
  refine ⟨E, hE, hnorm.trans ?_⟩
  change (∫ p : Space × Space, C * (japaneseBracket p.1 ^ (6 : ℕ) *
    japaneseBracket p.2 ^ (6 : ℕ)) ∂(μ.prod ν)) ≤ _
  rw [integral_const_mul, integral_prod_mul (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ))
    (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)), mul_assoc C]

/-- Restricting the generator in the ordered product with the test on the
left leaves a bounded Fourier tail. The estimate retains the zero-shift
atom in each moment. -/
theorem exists_narrow_gap_order_one_right_tail
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H c R Q A : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {U : Set Space} {q a : Space → Space → ℂ} {χ : Space → ℝ}
    (hqm : Measurable (Function.uncurry q)) (ham : Measurable (Function.uncurry a))
    (hχm : Measurable χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hq : ∀ l x, ‖q l x‖ ≤ Q)
    (ha : ∀ l x, ‖a l x‖ ≤ A * (1 + ‖H • x‖))
    (hs : ∀ l x, q l x ≠ 0 → H • x ∈ U)
    (hU : ∀ z ∈ U, ‖z‖ ≤ R)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    let e := fun p : Space × Space ↦ fun y : Space ↦
      weylComposeAmplitude q
        (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * a l x) p.1 p.2 y
    ∃ E : L² →L[ℂ] L²,
      (∀ u : L², E u =ᵐ[volume] weylPairIntegral μ ν e u) ∧
      ‖E‖ ≤ Q * A * (1 + R) * (H / c) ^ 5 * 3 ^ (6 : ℕ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν) :=
  exists_narrow_gap_order_one_tail (d := 1 / 2) (by norm_num) hH hH₁ hc hR hQ hA
    hqm ham hχm hχ hq ha hs hU hsep hμ hν

/-- Restricting the generator in the ordered product with the test on the
right leaves a bounded Fourier tail with the same power of the scale. -/
theorem exists_narrow_gap_order_one_left_tail
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H c R Q A : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {U : Set Space} {q a : Space → Space → ℂ} {χ : Space → ℝ}
    (hqm : Measurable (Function.uncurry q)) (ham : Measurable (Function.uncurry a))
    (hχm : Measurable χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hq : ∀ l x, ‖q l x‖ ≤ Q)
    (ha : ∀ l x, ‖a l x‖ ≤ A * (1 + ‖H • x‖))
    (hs : ∀ l x, q l x ≠ 0 → H • x ∈ U)
    (hU : ∀ z ∈ U, ‖z‖ ≤ R)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    let e := fun p : Space × Space ↦ fun y : Space ↦
      weylComposeAmplitude
        (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * a l x) q p.1 p.2 y
    ∃ E : L² →L[ℂ] L²,
      (∀ u : L², E u =ᵐ[volume] weylPairIntegral μ ν e u) ∧
      ‖E‖ ≤ Q * A * (1 + R) * (H / c) ^ 5 * 3 ^ (6 : ℕ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
        (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν) := by
  intro e
  obtain ⟨E, hE, hnorm⟩ := exists_narrow_gap_order_one_tail (d := -(1 / 2)) (by norm_num)
    hH hH₁ hc hR hQ hA hqm ham hχm hχ hq ha hs hU hsep hν hμ
  refine ⟨E, fun u ↦ (hE u).trans (.of_forall fun x ↦ ?_), hnorm.trans_eq (by ring)⟩
  let f (p : Space × Space) :=
    e p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2))
  rw [weylPairIntegral, weylPairIntegral]
  refine (integral_congr_ae (.of_forall fun p ↦ ?_)).trans
    (integral_prod_swap (μ := μ) (ν := ν) f)
  dsimp only [f, e, Prod.swap, weylComposeAmplitude]
  rw [add_comm p.2 p.1, neg_smul, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  congr 1
  exact mul_comm _ _

/-- On bounded Fourier profiles the tail integral is exactly the difference
between using the full order-one generator and its annular restriction. -/
theorem narrow_gap_order_one_right_tail_eq
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H Q A B : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {q a : Space → Space → ℂ} {χ : Space → ℝ} {u : Space → ℂ}
    (hqm : Measurable (Function.uncurry q)) (ham : Measurable (Function.uncurry a))
    (hχm : Measurable χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hq : ∀ l x, ‖q l x‖ ≤ Q)
    (ha : ∀ l x, ‖a l x‖ ≤ A * (1 + ‖H • x‖))
    (hum : Measurable u) (hu : ∀ x, ‖u x‖ ≤ B)
    (hμ : Integrable (fun l : Space ↦ 1 + ‖l‖) μ)
    (hν : Integrable (fun l : Space ↦ 1 + ‖l‖) ν) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν a u) x -
      weylFourierOp μ q (weylFourierOp ν (fun l v ↦ (χ (H • v) : ℂ) * a l v) u) x =
      weylPairIntegral μ ν (fun p y ↦ weylComposeAmplitude q
        (fun l v ↦ ((1 - χ (H • v) : ℝ) : ℂ) * a l v) p.1 p.2 y) u x := by
  let aχ (l v : Space) := (χ (H • v) : ℂ) * a l v
  have haχ : Measurable (Function.uncurry aχ) := by
    have hscale : Measurable (fun p : Space × Space ↦ H • p.2) := by fun_prop
    exact (Complex.continuous_ofReal.measurable.comp (hχm.comp hscale)).mul ham
  have hqg (l v : Space) : ‖q l v‖ ≤ Q * (1 + ‖l‖ + ‖v‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hq l v
  have hag (l v : Space) : ‖a l v‖ ≤ A * (1 + ‖l‖ + ‖v‖) ^ (1 : ℕ) := by
    apply (ha l v).trans
    rw [pow_one, norm_smul, Real.norm_of_nonneg hH]
    apply mul_le_mul_of_nonneg_left _ hA
    exact (add_le_add_right (mul_le_of_le_one_left (norm_nonneg v) hH₁) 1).trans
      (add_le_add_left (le_add_of_nonneg_right (norm_nonneg l)) ‖v‖)
  have haχg (l v : Space) : ‖aχ l v‖ ≤ A * (1 + ‖l‖ + ‖v‖) ^ (1 : ℕ) := by
    have hn : ‖(χ (H • v) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hχ _).1]
      exact (hχ _).2
    exact ((norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) hn)).trans (hag l v)
  have hμ' : Integrable (fun l : Space ↦ (1 + ‖l‖) ^ ((0 : ℕ) + 1)) μ := by
    simpa only [zero_add, pow_one] using hμ
  have hν' : Integrable (fun l : Space ↦ (1 + ‖l‖) ^ (1 : ℕ)) ν := by
    simpa only [pow_one] using hν
  have hi := integrable_weyl_compose_integrand hqm ham hum hQ hA hqg hag hu hμ' hν' x
  have hiχ := integrable_weyl_compose_integrand hqm haχ hum hQ hA hqg haχg hu hμ' hν' x
  rw [weyl_fourier_op_comp hqm ham hum hQ hA hqg hag hu hμ' hν' x,
    weyl_fourier_op_comp hqm haχ hum hQ hA hqg haχg hu hμ' hν' x,
    ← integral_sub hi hiχ, weylPairIntegral]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    simp only [weylComposeAmplitude, aχ, Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- An order-twelve compact Fourier density supplies the sixth absolute
bracket moment needed for the separated generator estimate. A constant
spatial part contributes its full zero-shift mass to that moment. -/
theorem narrow_gap_generator_sixth_moment {f : Space → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hf : AEStronglyMeasurable f volume)
    (hdec : ∀ᵐ l ∂(volume : Measure Space), ‖f l‖ ≤ A * japaneseBracket l ^ (-12 : ℤ))
    (a : NNReal) :
    Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) (atomicShiftMeasure a f) ∧
    (∫ l, japaneseBracket l ^ (6 : ℕ) ∂(atomicShiftMeasure a f)) =
      (a : ℝ) + ∫ l, japaneseBracket l ^ (6 : ℕ) * ‖f l‖ := by
  apply atomic_shift_moment_eq hf
  refine (integrable_japaneseBracket_neg_four.const_mul A).mono'
    ((lipschitzWith_japaneseBracket.continuous.pow 6).aestronglyMeasurable.mul hf.norm) ?_
  filter_upwards [hdec] with l hl
  have hp := japaneseBracket_pos l
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.le _) (norm_nonneg _))]
  calc
    _ ≤ japaneseBracket l ^ (6 : ℕ) * (A * japaneseBracket l ^ (-12 : ℤ)) :=
      mul_le_mul_of_nonneg_left hl (pow_nonneg hp.le _)
    _ = A * japaneseBracket l ^ (-6 : ℤ) := by
      rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ hp.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (one_le_japaneseBracket l) (by norm_num)) hA

/-- The actual weighted Hill symbol is supported in a scaled annulus with
a fixed positive inner radius and a logarithmic outer radius. The bounds
are stated in squared radius so that they use the two ellipticity constants
directly. -/
theorem narrow_gap_weighted_symbol_mem_squared_annulus
    {Y : Type*} {n w : ℕ → ℝ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 0 < α) {J₀ : ℕ} {χ ψ : ℝ → ℝ}
    {S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {H κ Λ θ : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1 / 2) (hκ : 0 < κ) (hΛ : 0 < Λ)
    {b : Y → Matrix (Fin 3) (Fin 3) ℝ} {y : Y} {z : Space}
    (hell : let p := WithLp.ofLp z
      κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b y i j * p i * p j)
    (hup : let p := WithLp.ofLp z
      (∑ i, ∑ j, b y i j * p i * p j) ≤ Λ * ‖z‖ ^ 2)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j, J₀ ≤ j → w j ≤ 1)
    (hhigh : ∀ j, J₀ ≤ j → 1 ≤ n j - 3 * w j)
    (hχ : ∀ t, 3 ≤ |t| → χ t = 0)
    (hs : narrowGapS hn hα J₀ w χ ψ S H (narrowGapFrequency b H y (WithLp.ofLp z)) θ ≠ 0) :
    ‖z‖ ^ 2 ∈ Icc (3 / (4 * Λ))
      ((narrowWindowB * (Real.log (1 / H) / α) + 3) ^ 2 / κ) := by
  let k := narrowGapFrequency b H y (WithLp.ofLp z)
  have hj : ∃ j ∈ scaledNarrowWindowActive n hn hα J₀ H, |k - n j| < 3 * w j := by
    by_contra! hz
    apply hs
    unfold narrowGapS
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hcut : 3 ≤ |(k - n j) / w j| := by
      rw [abs_div, abs_of_pos (hw j), le_div_iff₀ (hw j)]
      exact hz j hj
    change narrowGapFormWeight χ ψ α H (n j) (w j) k • S j k θ = 0
    rw [narrowGapFormWeight, hχ _ hcut, zero_pow (by decide), mul_zero, zero_smul]
  obtain ⟨j, hj, hjk⟩ := hj
  obtain ⟨hj₀, hnj⟩ := mem_scaledNarrowWindowActive.mp hj
  have hlow : 1 ≤ k := by
    linarith only [hhigh j hj₀, (abs_lt.mp hjk).1]
  have htop : k ≤ narrowWindowB * (Real.log (1 / H) / α) + 3 := by
    linarith only [hnj, hw₁ j hj₀, (abs_lt.mp hjk).2]
  have hk : k ^ 2 = H ^ 2 + ∑ i, ∑ j,
      b y i j * (WithLp.ofLp z) i * (WithLp.ofLp z) j := by
    apply Real.sq_sqrt
    exact add_nonneg (sq_nonneg _)
      ((mul_nonneg hκ.le (sq_nonneg _)).trans hell)
  have hHsq : H ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq₀ hH.le (by norm_num)).2 hH₁
  have hklo : 1 ^ 2 ≤ k ^ 2 := (sq_le_sq₀ zero_le_one (zero_le_one.trans hlow)).2 hlow
  have hkhi := (sq_le_sq₀ (zero_le_one.trans hlow)
    (zero_le_one.trans (hlow.trans htop))).2 htop
  refine ⟨(div_le_iff₀ (by positivity : 0 < 4 * Λ)).2 ?_, (le_div_iff₀ hκ).2 ?_⟩
  · nlinarith only [hk, hklo, hHsq, hup]
  · nlinarith only [hk, hkhi, hell, sq_nonneg H]

/-- Each Fourier entry of the physical weighted test inherits the same
annulus as the symbol. At zero shift this applies to the exterior
coefficient, and for a nonzero shift it applies to the compact Fourier
density at its angular midpoint. -/
theorem narrow_gap_weighted_fourier_entry_mem_squared_annulus
    {n w : ℕ → ℝ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 0 < α) {J₀ : ℕ} {χ ψ : ℝ → ℝ}
    {S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {H κ Λ θ : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1 / 2) (hκ : 0 < κ) (hΛ : 0 < Λ)
    {b : Space → Matrix (Fin 3) (Fin 3) ℝ} {y₀ l z : Space}
    (hell : ∀ y (x : Space), let p := WithLp.ofLp x
      κ * ‖x‖ ^ 2 ≤ ∑ i, ∑ j, b y i j * p i * p j)
    (hup : ∀ y (x : Space), let p := WithLp.ofLp x
      (∑ i, ∑ j, b y i j * p i * p j) ≤ Λ * ‖x‖ ^ 2)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j, J₀ ≤ j → w j ≤ 1)
    (hhigh : ∀ j, J₀ ≤ j → 1 ≤ n j - 3 * w j)
    (hχ : ∀ t, 3 ≤ |t| → χ t = 0) (i j : Fin 2) :
    let q := narrowWindowMetricSymbol b H (fun k ↦ narrowGapS hn hα J₀ w χ ψ S H k θ)
    narrowWindowEntryAmplitude (fun y x ↦ q y x i j) y₀ H l z ≠ 0 →
    ‖(2 * Real.pi * H) • z‖ ^ 2 ∈ Icc (3 / (4 * Λ))
      ((narrowWindowB * (Real.log (1 / H) / α) + 3) ^ 2 / κ) := by
  intro q h
  by_contra hz
  let x := (2 * Real.pi * H) • z
  have hzero (y : Space) : q y x i j = 0 := by
    have hs : narrowGapS hn hα J₀ w χ ψ S H (narrowGapFrequency b H y (WithLp.ofLp x)) θ = 0 :=
      not_not.mp fun hne ↦ hz (narrow_gap_weighted_symbol_mem_squared_annulus hn hα
        hH hH₁ hκ hΛ (hell y x) (hup y x) hw hw₁ hhigh hχ hne)
    simp only [q, narrowWindowMetricSymbol, hs, Matrix.map_apply, Matrix.zero_apply,
      Complex.ofReal_zero]
  apply h
  by_cases hl : l = 0
  · rw [narrowWindowEntryAmplitude, ite_eq_left hl]
    exact hzero y₀
  · rw [narrowWindowEntryAmplitude, ite_eq_right hl, windowSpatialFourier]
    have hes : (fun y : Space ↦ q y x i j - q y₀ x i j) = 0 :=
      funext fun y ↦ by rw [hzero y, hzero y₀, sub_zero, Pi.zero_apply]
    change 𝓕 (fun y : Space ↦ q y x i j - q y₀ x i j) l = 0
    rw [hes, Real.fourier_eq']
    simp

/-- The physical metric and metric-rate estimates give a uniform derivative
bound for the slow part of the weighted Hill test, before the separate drift
commutator is added when the rate is taken at fixed Fourier frequency. -/
theorem exists_narrow_gap_physical_slow_symbol_jet_bound
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
    {b τ : ℝ → Y → Matrix (Fin d) (Fin d) ℝ} {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ H i j, ContDiff ℝ 30 (fun y ↦ b H y i j))
    (hτ : ∀ H i j, ContDiff ℝ 30 (fun y ↦ τ H y i j))
    (hbB : ∀ H i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b H z i j) y‖ ≤ B)
    (hτB : ∀ H i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ τ H z i j) y‖ ≤ B)
    (hell : ∀ H y (z : Fin d → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b H y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {J₀ : ℕ}
    (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j)
    (hw₁ : ∀ j, J₀ ≤ j → w j ≤ 1)
    (hhigh : ∀ j, J₀ ≤ j → 1 ≤ n j - 3 * w j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    {χ ψ : ℝ → ℝ} (hχ : ∀ u, 3 ≤ |u| → χ u = 0)
    (hχ₀ : ContDiff ℝ 30 (fun u ↦ χ u ^ 2))
    (hχ₁ : ContDiff ℝ 30 (fun u ↦ 2 * χ u * deriv χ u))
    {A M BS : ℝ} (hA : 0 < A) (hBS : 0 < BS) (hM : 0 ≤ M)
    (hψ : ∀ u, |ψ u| ≤ 1) (hψ' : ∀ u, |deriv ψ u| ≤ M)
    (hχB₀ : ∀ i ≤ 30, ∀ u, ‖iteratedDeriv i (fun v ↦ χ v ^ 2) u‖ ≤ A)
    (hχB₁ : ∀ i ≤ 30, ∀ u, ‖iteratedDeriv i (fun v ↦ 2 * χ v * deriv χ v) u‖ ≤ A)
    {S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : ∀ θ j u, u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j) →
      ContDiffAt ℝ 31 (fun z ↦ S j z θ) u ∧
      ∀ i ≤ 31, ‖iteratedDeriv i (fun z ↦ S j z θ) u‖ ≤ BS)
    (hn₀ : ∀ j, 0 ≤ n j) (δ : ℝ) :
    let k (H : ℝ) (x : Y × (Fin d → ℝ)) := narrowGapFrequency (b H) H x.1 x.2
    let R (H : ℝ) (x : Y × (Fin d → ℝ)) :=
      narrowGapQuadraticLogRate (b H) (τ H) δ H x.1 x.2 * k H x
    ∃ C > (0 : ℝ), ∀ θ H, 0 < H → H ≤ 1 → ∀ x r, r ≤ 30 →
      ‖iteratedFDeriv ℝ r (fun y ↦
        narrowGapSlowS hn hα J₀ w χ ψ S δ H (k H y) (R H y) θ) x‖ ≤
          C * H ^ (-(1 / 100 : ℝ)) := by
  obtain ⟨D, hD, U, hU, hdata⟩ :=
    narrowGap_trial_physical_jet_data hB hκ hb hτ hbB hτB hell hn hα hw₁ hhigh δ
  refine narrowGapSlowS_jet_le hn hα hc hw hw₁ hdisj hχ hχ₀ hχ₁ hA hBS hD hU hM
    hψ hψ' hχB₀ hχB₁ (e := 1) (d := 1) (fun H hH hh ↦ (hdata H hH hh).1)
    (fun H hH hh ↦ (hdata H hH hh).2.1) ?_ hS hn₀ ?_ δ
  · intro H hH hh j hj x hx
    simpa only [pow_one] using (hdata H hH hh).2.2 j hj x hx
  · intro j hj
    have hwpos : 0 < w j := (mul_pos hc (Real.exp_pos _)).trans_le (hw j)
    linarith only [hhigh j hj, hwpos]

/-- The separated fifth-power tail still gains at least three scale powers
after the inverse scale, logarithmic radius, and symbol loss are included. -/
theorem exists_narrow_gap_divided_tail_le {α : ℝ} (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      H⁻¹ * H ^ (-(1 / 100 : ℝ)) * (1 + Real.log (1 / H) / α) * H ^ (5 : ℕ) ≤
        C * H ^ (3 : ℕ) := by
  obtain ⟨C, hC, hlog⟩ := narrow_log_pow_le_rpow 1 hα (ε := 1 / 2) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro H hH hH₁
  have h := hlog hH hH₁
  rw [pow_one] at h
  calc
    _ ≤ H⁻¹ * H ^ (-(1 / 100 : ℝ)) * (C * H ^ (-(1 / 2 : ℝ))) * H ^ (5 : ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = C * (H ^ (-1 : ℝ) * H ^ (-(1 / 100 : ℝ)) * H ^ (-(1 / 2 : ℝ)) *
        H ^ (5 : ℝ)) := by
      rw [Real.rpow_neg_one, show H ^ (5 : ℝ) = H ^ (5 : ℕ) from Real.rpow_natCast H 5]
      ring
    _ = C * H ^ ((-1 : ℝ) + -(1 / 100) + -(1 / 2) + 5) := by
      rw [← Real.rpow_add hH, ← Real.rpow_add hH, ← Real.rpow_add hH]
    _ ≤ _ := by
      rw [← show H ^ (3 : ℝ) = H ^ (3 : ℕ) from Real.rpow_natCast H 3]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)) hC.le

/-- A cutoff depending only on the scaled covector multiplies each
Fourier entry at the same midpoint, including the exterior atom. -/
theorem narrow_window_entry_amplitude_smul_covector_cutoff
    (q : Space → Space → ℂ) (χ : Space → ℝ) (y₀ : Space) (H : ℝ) (l z : Space) :
    narrowWindowEntryAmplitude (fun y x ↦ χ x • q y x) y₀ H l z =
      χ ((2 * Real.pi * H) • z) • narrowWindowEntryAmplitude q y₀ H l z := by
  by_cases hl : l = 0
  · simp only [narrowWindowEntryAmplitude, hl, ite_true]
  · simp only [narrowWindowEntryAmplitude, hl, ite_false, windowSpatialFourier, ← smul_sub]
    simp only [Real.fourier_eq,
      smul_comm (Real.fourierChar _) (χ ((2 * Real.pi * H) • z)), integral_smul]

end NLW
