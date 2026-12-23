module

public import NLW.Acoustic.VanishCloseFixedRowsCommutator

import NLW.Scalar.WeylMetricGradient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The drift in the pairing with a localized symbol

Lemma 8.8: assume the drift is skew and the localized symbol is real. In the real part of the
pairing `⟨Op(Q) K U, U⟩`, where `K` is the drift, only the commutator of the weight with the drift
remains. It is bounded, uniformly in the scale; multiplied by the scale it is a small term of the
rows.

* `fixedRows_drift_pairing`: the drift is skew for the pairing.
* `FixedRowsSym.pairing_le`: the symmetrized pairing is bounded by the product of the norms.
-/

public section

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate

namespace NLW

local notation "J" => japaneseBracket

/-- Cauchy–Schwarz for the pairing on a time slice. -/
theorem fixedRows_norm_integral_mul_conj_le {f g : Space → ℂ} {a b : ℝ} (hf : FixedRowsLe f a)
    (hg : FixedRowsLe g b) : ‖∫ x, f x * conj (g x)‖ ≤ a * b := by
  have hi : (∫ x, f x * conj (g x)) = inner ℂ (hg.1.toLp g) (hf.1.toLp f) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.1.coeFn_toLp, hg.1.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  rw [hi, mul_comm a]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm]
  exact mul_le_mul hg.2 hf.2 lpNorm_nonneg hg.nonneg

theorem fixedRows_integrable_mul_conj {f g : Space → ℂ} {a b : ℝ} (hf : FixedRowsLe f a)
    (hg : FixedRowsLe g b) : Integrable fun x ↦ f x * conj (g x) :=
  hf.1.integrable_mul (hg.1.star)

/-- A shift kernel paired with a square integrable function is absolutely integrable. -/
theorem fixedRows_integrable_pair {K : Space → Space → ℂ} {F g : Space → ℂ} {c a b : ℝ}
    (hK : Measurable (uncurry K)) (hF : FixedRowsLe F a) (hgm : Measurable g)
    (hg : FixedRowsLe g b) (hc : 0 ≤ c)
    (hdom : ∀ x z, ‖K x z‖ ≤ c * (J z ^ (4 : ℕ))⁻¹ * ‖F (x - z)‖) :
    Integrable (fun p : Space × Space ↦ K p.2 p.1 * conj (g p.2))
      ((volume : Measure Space).prod volume) := by
  have hm : Measurable fun p : Space × Space ↦ K p.1 p.2 * conj (g p.1) :=
    hK.mul (Complex.continuous_conj.measurable.comp (hgm.comp measurable_fst))
  have hK' : Measurable (uncurry fun x z : Space ↦ ((‖K x z‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp hK.norm
  have hn := (fixedRows_kernel hK' hF hc fun x z ↦ by
    rw [Complex.norm_real, norm_norm]
    exact hdom x z).2
  have h : Integrable (fun p : Space × Space ↦ K p.1 p.2 * conj (g p.1))
      ((volume : Measure Space).prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨(fixedRows_kernel hK hF hc hdom).1.mono fun x hx ↦ hx.mul_const (conj (g x)), ?_⟩
    refine (fixedRows_integrable_mul_conj hn hg).norm.congr (.of_forall fun x ↦ ?_)
    simp only [norm_mul, RCLike.norm_conj, integral_mul_const]
    have e : (∫ z, ((‖K x z‖ : ℝ) : ℂ)) = ((∫ z, ‖K x z‖ : ℝ) : ℂ) := integral_ofReal
    rw [e, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
  exact h.swap

/-- A rapidly decaying function has a square integrable first moment. -/
theorem exists_fixedRowsLe_bracket {f : Space → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, J x ^ 4 * ‖f x‖ ≤ B) : ∃ a, FixedRowsLe (fun x ↦ (J x : ℂ) * f x) a := by
  have hm : Measurable fun x ↦ (J x : ℂ) * f x :=
    (Complex.measurable_ofReal.comp measurable_fixedRows_japaneseBracket).mul hf
  refine ⟨_, (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    ((integrable_fixedRows_weight.const_mul (B ^ 2)).mono'
      (hm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)), le_rfl⟩
  have hx := japaneseBracket_pos x
  have hx₁ := one_le_japaneseBracket x
  rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = (J x ^ 3 * ‖f x‖) ^ 2 := by ring
    _ ≤ (J x ^ 4 * ‖f x‖) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) 2
      exact pow_le_pow_right₀ hx₁ (by norm_num)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hB x) 2

/-- The action of an amplitude of order zero preserves the first moment. -/
theorem FixedRowsAmp.bracket_op_le {q : Space → Space → ℂ} {C : ℝ} (hq : FixedRowsAmp C q)
    {f : Space → ℂ} (hf : Measurable f) {a : ℝ} (ha : FixedRowsLe (fun x ↦ (J x : ℂ) * f x) a) :
    FixedRowsLe (fun x ↦ (J x : ℂ) * weylFourierOp volume q f x) (fixedRowsMass * (2 * C) * a) := by
  have hJ : Measurable fun x : Space ↦ (J x : ℂ) :=
    Complex.measurable_ofReal.comp measurable_fixedRows_japaneseBracket
  have hK : Measurable (uncurry fun x z : Space ↦
      (J x : ℂ) * (q z (x - (1 / 2 : ℝ) • z) * f (x - z))) :=
    (hJ.comp measurable_fst).mul (hq.measurable_kernel hf)
  refine (fixedRows_kernel hK ha (mul_nonneg zero_le_two hq.nonneg) fun x z ↦ ?_).2.congr
    (.of_forall fun x ↦ ?_)
  · have hz := japaneseBracket_pos z
    have hz₁ := one_le_japaneseBracket z
    have hy := japaneseBracket_pos (x - z)
    have hy₁ := one_le_japaneseBracket (x - z)
    have hx := japaneseBracket_pos x
    have h₁ : J x ≤ 2 * J z * J (x - z) := by
      have h := japaneseBracket_add_le (x - z) z
      rw [sub_add_cancel] at h
      nlinarith [norm_le_japaneseBracket z, mul_nonneg (sub_nonneg.mpr hz₁) (sub_nonneg.mpr hy₁)]
    have h₂ := fixedRows_weight_le (z := z) (k := 1) (by norm_num)
    have hC := hq.nonneg
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hy.le]
    calc
      _ ≤ 2 * J z * J (x - z) * (C * (J z ^ (8 : ℕ))⁻¹ * ‖f (x - z)‖) :=
        mul_le_mul h₁ (mul_le_mul_of_nonneg_right (hq.norm_le _ _) (norm_nonneg _))
          (by positivity) (by positivity)
      _ = 2 * C * (J z ^ 1 * (J z ^ (8 : ℕ))⁻¹) * (J (x - z) * ‖f (x - z)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity))
        (by positivity)
  · exact integral_const_mul _ _

namespace FixedRowsDrift

variable {k : Space → Space → ℂ} {D : ℝ}

theorem norm_kernel_le' (hk : FixedRowsDrift D k) (f : Space → ℂ) (x z : Space) :
    ‖k z (x - (1 / 2 : ℝ) • z) * f (x - z)‖ ≤
      2 * D * (J z ^ (4 : ℕ))⁻¹ * ‖(J (x - z) : ℂ) * f (x - z)‖ := by
  have h := fixedRows_weight_le (z := z) (k := 1) (by norm_num)
  rw [pow_one] at h
  rw [norm_mul (J (x - z) : ℂ), Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_pos _).le]
  exact (hk.norm_kernel_le x z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (mul_nonneg zero_le_two hk.nonneg)) (mul_nonneg (japaneseBracket_pos _).le (norm_nonneg _)))

/-- The drift is bounded from the first moment to `L²`. -/
theorem op_le (hk : FixedRowsDrift D k) {f : Space → ℂ} (hf : Measurable f) {a : ℝ}
    (ha : FixedRowsLe (fun x ↦ (J x : ℂ) * f x) a) :
    FixedRowsLe (weylFourierOp volume k f) (fixedRowsMass * (2 * D) * a) :=
  (fixedRows_kernel (hk.measurable_kernel hf) ha (mul_nonneg zero_le_two hk.nonneg)
    (hk.norm_kernel_le' f)).2

end FixedRowsDrift

theorem measurable_fixedRows_op {q : Space → Space → ℂ} (hq : Measurable (uncurry q))
    {f : Space → ℂ} (hf : Measurable f) : Measurable (weylFourierOp volume q f) := by
  have h : Measurable fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2) := by fun_prop
  exact (((hq.comp h).mul (hf.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
    |>.integral_prod_right' (ν := (volume : Measure Space))).measurable

/-- Lemma 8.8: the drift is skew for the pairing. -/
theorem fixedRows_drift_pairing {k : Space → Space → ℂ} {D : ℝ} (hk : FixedRowsDrift D k)
    (hks : ∀ z ξ, conj (k (-z) ξ) = -k z ξ) {f g : Space → ℂ} (hf : Measurable f)
    (hg : Measurable g) {a b : ℝ} (ha : FixedRowsLe (fun x ↦ (J x : ℂ) * f x) a)
    (hb : FixedRowsLe g b) :
    (∫ x, weylFourierOp volume k f x * conj (g x)) =
      -∫ x, f x * conj (weylFourierOp volume k g x) := by
  let q (z ξ : Space) : ℂ := Complex.I * k z ξ
  have hop (u : Space → ℂ) (x : Space) :
      weylFourierOp volume q u x = Complex.I * weylFourierOp volume k u x := by
    unfold weylFourierOp
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ mul_assoc _ _ _)
  have hqm : Measurable (uncurry fun x z : Space ↦ q z (x - (1 / 2 : ℝ) • z) * f (x - z)) := by
    have e : (uncurry fun x z : Space ↦ q z (x - (1 / 2 : ℝ) • z) * f (x - z)) = fun p ↦
        Complex.I * uncurry (fun x z : Space ↦ k z (x - (1 / 2 : ℝ) • z) * f (x - z)) p :=
      funext fun p ↦ mul_assoc _ _ _
    rw [e]
    exact (hk.measurable_kernel hf).const_mul Complex.I
  have hint := fixedRows_integrable_pair hqm ha hg hb (mul_nonneg zero_le_two hk.nonneg)
    fun x z ↦ by
      rw [show q z (x - (1 / 2 : ℝ) • z) * f (x - z) =
        Complex.I * (k z (x - (1 / 2 : ℝ) • z) * f (x - z)) from mul_assoc _ _ _, norm_mul,
        Complex.norm_I, one_mul]
      exact hk.norm_kernel_le' f x z
  have h := integral_weylFourierOp_mul_conj_eq_of_hermitian (μ := (volume : Measure Space))
    (q := q) (v := f) (w := g) (Measure.map_neg_eq_self _) (fun z ξ ↦ by
      change conj (Complex.I * k (-z) ξ) = Complex.I * k z ξ
      rw [map_mul, hks, Complex.conj_I, neg_mul_neg]) hint
  simp only [hop, map_mul, Complex.conj_I] at h
  have h₁ : (∫ x, Complex.I * weylFourierOp volume k f x * conj (g x)) =
      Complex.I * ∫ x, weylFourierOp volume k f x * conj (g x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ mul_assoc _ _ _)
  have h₂ : (∫ x, f x * (-Complex.I * conj (weylFourierOp volume k g x))) =
      Complex.I * -∫ x, f x * conj (weylFourierOp volume k g x) := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    ring
  rw [h₁, h₂] at h
  exact mul_left_cancel₀ Complex.I_ne_zero h

/-- A real localized symbol is symmetric for the pairing. -/
theorem FixedRowsAmp.pairing {q : Space → Space → ℂ} {C : ℝ} (hq : FixedRowsAmp C q)
    (hqs : ∀ z ξ, conj (q (-z) ξ) = q z ξ) {f g : Space → ℂ} (hf : Measurable f)
    (hg : Measurable g) {a b : ℝ} (ha : FixedRowsLe f a) (hb : FixedRowsLe g b) :
    (∫ x, weylFourierOp volume q f x * conj (g x)) =
      ∫ x, f x * conj (weylFourierOp volume q g x) := by
  refine integral_weylFourierOp_mul_conj_eq_of_hermitian (μ := (volume : Measure Space))
    (Measure.map_neg_eq_self _) hqs
    (fixedRows_integrable_pair (hq.measurable_kernel hf) ha hg hb hq.nonneg fun x z ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((hq.norm_le _ _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hq.nonneg
  simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)

/-- Lemma 8.8: in the symmetrized pairing of a localized real symbol with the drift only their
commutator remains. -/
theorem FixedRowsSym.pairing_le {q k : Space → Space → ℂ} {C H c₁ c₂ D : ℝ}
    (hq : FixedRowsSym C H c₁ c₂ q) (hk : FixedRowsDrift D k) (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (hc₂ : 0 ≤ c₂) (hqs : ∀ z ξ, conj (q (-z) ξ) = q z ξ) (hks : ∀ z ξ, conj (k (-z) ξ) = -k z ξ)
    {f g : Space → ℂ} (hf : Measurable f) (hg : Measurable g) {B B' a b : ℝ}
    (hB : ∀ x, J x ^ 4 * ‖f x‖ ≤ B) (hB' : ∀ x, J x ^ 4 * ‖g x‖ ≤ B') (ha : FixedRowsLe f a)
    (hb : FixedRowsLe g b) :
    ‖(∫ x, weylFourierOp volume q (weylFourierOp volume k f) x * conj (g x)) +
        conj (∫ x, weylFourierOp volume q (weylFourierOp volume k g) x * conj (f x))‖ ≤
      a * (fixedRowsMass * (C * D * (c₂ + 3)) * (fixedRowsMass * b)) := by
  obtain ⟨a₁, ha₁⟩ := exists_fixedRowsLe_bracket hf hB
  obtain ⟨b₁, hb₁⟩ := exists_fixedRowsLe_bracket hg hB'
  have hq₀ := hq.toFixedRowsAmp
  have hkf := hk.op_le hf ha₁
  have hkg := hk.op_le hg hb₁
  have hqg := (hq₀.op_le hg hb).2
  have hqgm := measurable_fixedRows_op hq.measurable hg
  have hkqg := hk.op_le hqgm (hq₀.bracket_op_le hg hb₁)
  have hqkg := (hq₀.op_le (measurable_fixedRows_op hk.measurable hg) hkg).2
  have e₁ : (∫ x, weylFourierOp volume q (weylFourierOp volume k f) x * conj (g x)) =
      -∫ x, f x * conj (weylFourierOp volume k (weylFourierOp volume q g) x) :=
    (hq₀.pairing hqs (measurable_fixedRows_op hk.measurable hf) hg hkf hb).trans
      (fixedRows_drift_pairing hk hks hf hqgm ha₁ hqg)
  have e₂ : conj (∫ x, weylFourierOp volume q (weylFourierOp volume k g) x * conj (f x)) =
      ∫ x, f x * conj (weylFourierOp volume q (weylFourierOp volume k g) x) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hBg (x : Space) : J x * ‖g x‖ ≤ B' := by
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hB' x)
    simpa only [pow_one] using
      pow_le_pow_right₀ (one_le_japaneseBracket x) (show 1 ≤ 4 by norm_num)
  have e : (∫ x, weylFourierOp volume q (weylFourierOp volume k f) x * conj (g x)) +
      conj (∫ x, weylFourierOp volume q (weylFourierOp volume k g) x * conj (f x)) =
      ∫ x, f x * conj (weylFourierOp volume q (weylFourierOp volume k g) x -
        weylFourierOp volume k (weylFourierOp volume q g) x) := by
    rw [e₁, e₂, neg_add_eq_sub, ← integral_sub (fixedRows_integrable_mul_conj ha hqkg)
      (fixedRows_integrable_mul_conj ha hkqg)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_sub, mul_sub]
  rw [e]
  exact fixedRows_norm_integral_mul_conj_le ha (hq.commutator_le hk hH hH₁ hc₂ hg hBg hb)

end NLW
