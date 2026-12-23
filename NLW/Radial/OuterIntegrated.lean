module

public import NLW.Radial.OuterQuadratic
public import NLW.Radial.OuterTrace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrated coercivity of the outer bulk quadratic form -/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

/-- The actual outer bulk form integrated in the radial variable. The left Dirichlet
condition and the interval length bound allow the potential error to spend only
`ε / 10` of the radial derivative coefficient. -/
theorem intervalIntegral_outer_quadratic_le
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a c ε lam K g δ : ℝ} {k B b P q F U V : ℝ → ℝ} {W G : ℝ → E}
    (hac : a ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hK : 1 ≤ K) (hsmall : lam * K ≤ 1 / 250)
    (hlength : c - a ≤ 4 * K / ε) (habsorb : 16 * K ^ 2 * δ / ε ^ 2 ≤ ε / 10)
    (hk : ∀ x ∈ Icc a c, 9 / 10 ≤ k x ∧ k x ≤ 11 / 10)
    (hB : ∀ x ∈ Icc a c, 9 / 10 ≤ B x ∧ B x ≤ 11 / 10)
    (hb : ∀ x ∈ Icc a c, 9 / 10 ≤ b x ∧ b x ≤ 11 / 10)
    (hP : ∀ x ∈ Icc a c, 0 ≤ P x ∧ P x ≤ K / 10)
    (hP' : ∀ x ∈ Icc a c, |deriv P x| ≤ ε / 10)
    (hb' : ∀ x ∈ Icc a c, |deriv b x| ≤ ε * lam / 10)
    (hW : ∀ x ∈ Icc a c, ‖W x‖ ≤ g) (hg : g ≤ ε * lam / (20 * K))
    (hq : ∀ x ∈ Icc a c, |deriv q x| / 2 + ε * lam * |q x| + ε * lam * g / 6 ≤ δ)
    (hFa : F a = 0) (hF : ContinuousOn F (Icc a c))
    (hFU : ∀ x ∈ Ioo a c, HasDerivAt F (U x) x)
    (hU : IntervalIntegrable U volume a c)
    (hU₂ : IntervalIntegrable (fun x => U x ^ 2) volume a c)
    (hV₂ : IntervalIntegrable (fun x => V x ^ 2) volume a c)
    (hG₂ : IntervalIntegrable (fun x => ‖G x‖ ^ 2) volume a c)
    (hQ : IntervalIntegrable (fun x =>
      outerQuadratic ε lam K (k x) (B x) (b x) (P x) (deriv P x) (deriv b x)
        (q x) (deriv q x) (1 + ε * (c - x) / K) (U x) (V x) (F x) (W x) (G x))
      volume a c) :
    (∫ x in a..c, outerQuadratic ε lam K (k x) (B x) (b x) (P x) (deriv P x)
      (deriv b x) (q x) (deriv q x) (1 + ε * (c - x) / K) (U x) (V x) (F x) (W x) (G x)) ≤
    -ε * (∫ x in a..c, 7 / 30 * U x ^ 2 + (lam / K / 5) * V x ^ 2 + (lam / 8) * ‖G x‖ ^ 2) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hg₀ := (norm_nonneg (W a)).trans (hW a ⟨le_rfl, hac⟩)
  have hδ : 0 ≤ δ := le_trans (by positivity) (hq a ⟨le_rfl, hac⟩)
  have hU₂₀ : 0 ≤ ∫ x in a..c, U x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hac (fun x => sq_nonneg (U x))
  have hscale : δ * (c - a) ^ 2 ≤ ε / 10 := calc
    _ ≤ δ * (4 * K / ε) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hac) hlength 2) hδ
    _ = 16 * K ^ 2 * δ / ε ^ 2 := by ring
    _ ≤ _ := habsorb
  have hF₂ : IntervalIntegrable (fun x => F x ^ 2) volume a c :=
    (hF.pow 2).intervalIntegrable_of_Icc hac
  have hpotential : δ * (∫ x in a..c, F x ^ 2) ≤ ε / 10 * (∫ x in a..c, U x ^ 2) := calc
    _ ≤ δ * ((c - a) ^ 2 * (∫ x in a..c, U x ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral_sq_le_length_sq_mul_intervalIntegral_sq hac hFa hF hFU hU hU₂) hδ
    _ = (δ * (c - a) ^ 2) * (∫ x in a..c, U x ^ 2) := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale hU₂₀
  let energy (x : ℝ) := 7 / 30 * U x ^ 2 + (lam / K / 5) * V x ^ 2 + (lam / 8) * ‖G x‖ ^ 2
  have henergy : IntervalIntegrable energy volume a c :=
    ((hU₂.const_mul (7 / 30)).add (hV₂.const_mul (lam / K / 5))).add (hG₂.const_mul (lam / 8))
  change _ ≤ -ε * (∫ x in a..c, energy x)
  calc
    _ ≤ ∫ x in a..c, (-ε * energy x - (ε / 10) * U x ^ 2) + δ * F x ^ 2 := by
      apply intervalIntegral.integral_mono_on hac hQ
        (((henergy.const_mul (-ε)).sub (hU₂.const_mul (ε / 10))).add (hF₂.const_mul δ))
      intro x hx
      have hs : 1 ≤ 1 + ε * (c - x) / K :=
        le_add_of_nonneg_right (div_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hx.2)) hKpos.le)
      have hratio : ε * (c - x) / K ≤ 4 := by
        apply (div_le_iff₀ hKpos).mpr
        calc
          ε * (c - x) ≤ (c - a) * ε := by
            rw [mul_comm ε]
            exact mul_le_mul_of_nonneg_right (sub_le_sub_left hx.1 c) hε.le
          _ ≤ 4 * K := (le_div_iff₀ hε).mp hlength
      have hs₁ : 1 + ε * (c - x) / K ≤ 5 := by linarith only [hratio]
      refine (outer_quadratic_le (U x) (V x) (F x) (W x) (G x)
        hε hε₁ hlam hlam₁ hK (hk x hx).1 (hk x hx).2 (hB x hx).1 (hB x hx).2
        (hb x hx).1 (hb x hx).2 (hP x hx).1 (hP x hx).2 (hP' x hx) (hb' x hx)
        hs hs₁ hsmall (hW x hx) hg (hq x hx)).trans_eq ?_
      dsimp only [energy]
      ring
    _ = -ε * (∫ x in a..c, energy x) - (ε / 10) * (∫ x in a..c, U x ^ 2)
        + δ * (∫ x in a..c, F x ^ 2) := by
      rw [intervalIntegral.integral_add
          ((henergy.const_mul (-ε)).sub (hU₂.const_mul (ε / 10))) (hF₂.const_mul δ),
        intervalIntegral.integral_sub (henergy.const_mul (-ε)) (hU₂.const_mul (ε / 10)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    _ ≤ _ := by linarith only [hpotential]

/-- Integrating the radial coercivity estimate against a nonnegative transverse weight
preserves its constants. The weighted bulk and weighted energy must be integrable
for the chosen transverse measure. -/
theorem weighted_intervalIntegral_outer_quadratic_le
    {Y E : Type*} [MeasurableSpace Y] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Y) {w : Y → ℝ} {a c ε lam K g δ : ℝ}
    {k B b P q F U V : Y → ℝ → ℝ} {W G : Y → ℝ → E}
    (hac : a ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hK : 1 ≤ K) (hsmall : lam * K ≤ 1 / 250)
    (hlength : c - a ≤ 4 * K / ε) (habsorb : 16 * K ^ 2 * δ / ε ^ 2 ≤ ε / 10)
    (hk : ∀ y x, x ∈ Icc a c → 9 / 10 ≤ k y x ∧ k y x ≤ 11 / 10)
    (hB : ∀ y x, x ∈ Icc a c → 9 / 10 ≤ B y x ∧ B y x ≤ 11 / 10)
    (hb : ∀ y x, x ∈ Icc a c → 9 / 10 ≤ b y x ∧ b y x ≤ 11 / 10)
    (hP : ∀ y x, x ∈ Icc a c → 0 ≤ P y x ∧ P y x ≤ K / 10)
    (hP' : ∀ y x, x ∈ Icc a c → |deriv (P y) x| ≤ ε / 10)
    (hb' : ∀ y x, x ∈ Icc a c → |deriv (b y) x| ≤ ε * lam / 10)
    (hW : ∀ y x, x ∈ Icc a c → ‖W y x‖ ≤ g) (hg : g ≤ ε * lam / (20 * K))
    (hq : ∀ y x, x ∈ Icc a c →
      |deriv (q y) x| / 2 + ε * lam * |q y x| + ε * lam * g / 6 ≤ δ)
    (hFa : ∀ y, F y a = 0) (hF : ∀ y, ContinuousOn (F y) (Icc a c))
    (hFU : ∀ y x, x ∈ Ioo a c → HasDerivAt (F y) (U y x) x)
    (hU : ∀ y, IntervalIntegrable (U y) volume a c)
    (hU₂ : ∀ y, IntervalIntegrable (fun x => U y x ^ 2) volume a c)
    (hV₂ : ∀ y, IntervalIntegrable (fun x => V y x ^ 2) volume a c)
    (hG₂ : ∀ y, IntervalIntegrable (fun x => ‖G y x‖ ^ 2) volume a c)
    (hQ : ∀ y, IntervalIntegrable (fun x =>
      outerQuadratic ε lam K (k y x) (B y x) (b y x) (P y x) (deriv (P y) x) (deriv (b y) x)
        (q y x) (deriv (q y) x) (1 + ε * (c - x) / K) (U y x) (V y x) (F y x) (W y x) (G y x))
      volume a c)
    (hw : 0 ≤ᵐ[μ] w)
    (hbulk : Integrable (fun y => w y * (∫ x in a..c,
      outerQuadratic ε lam K (k y x) (B y x) (b y x) (P y x) (deriv (P y) x) (deriv (b y) x)
        (q y x) (deriv (q y) x) (1 + ε * (c - x) / K) (U y x) (V y x) (F y x) (W y x) (G y x))) μ)
    (henergy : Integrable (fun y => w y * (∫ x in a..c,
      7 / 30 * U y x ^ 2 + (lam / K / 5) * V y x ^ 2 + (lam / 8) * ‖G y x‖ ^ 2)) μ) :
    (∫ y, w y * (∫ x in a..c,
      outerQuadratic ε lam K (k y x) (B y x) (b y x) (P y x) (deriv (P y) x) (deriv (b y) x)
        (q y x) (deriv (q y) x) (1 + ε * (c - x) / K) (U y x) (V y x) (F y x) (W y x) (G y x)) ∂μ) ≤
    -ε * (∫ y, w y * (∫ x in a..c,
      7 / 30 * U y x ^ 2 + (lam / K / 5) * V y x ^ 2 + (lam / 8) * ‖G y x‖ ^ 2) ∂μ) := by
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_ae hbulk (henergy.const_mul (-ε))
  filter_upwards [hw] with y hy
  have hradial := intervalIntegral_outer_quadratic_le hac hε hε₁ hlam hlam₁ hK hsmall
    hlength habsorb (hk y) (hB y) (hb y) (hP y) (hP' y) (hb' y) (hW y) hg (hq y) (hFa y)
    (hF y) (hFU y) (hU y) (hU₂ y) (hV₂ y) (hG₂ y) (hQ y)
  dsimp only [Pi.zero_apply] at hy
  convert mul_le_mul_of_nonneg_left hradial hy using 1
  ring

end NLW
