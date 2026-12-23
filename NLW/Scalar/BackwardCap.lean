module

public import NLW.Scalar.BackwardBesselDeriv

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Capped Japanese brackets in backward Fourier coordinates

The cap gives bounded spatial multipliers and cutoff-independent estimates for their
first differences, including the ratio of output to input brackets.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The order-`k` Japanese bracket capped at radius `R` before taking the power. -/
@[expose] noncomputable def backwardCap (R : ℝ) (k : ℕ) (ξ : Space) : ℝ :=
  (min (japaneseBracket ξ) R) ^ k

/-- The capped symbol is continuous in frequency. -/
theorem continuous_backwardCap (R : ℝ) (k : ℕ) : Continuous (backwardCap R k) :=
  (lipschitzWith_japaneseBracket.continuous.min continuous_const).pow k

/-- Below the cap the symbol agrees with the full bracket power. -/
theorem backwardCap_eq_pow {R : ℝ} (k : ℕ) {ξ : Space} (h : japaneseBracket ξ ≤ R) :
    backwardCap R k ξ = japaneseBracket ξ ^ k := by
  rw [backwardCap, min_eq_left h]

/-- At and above the cap the symbol is constant. -/
theorem backwardCap_eq_radius_pow {R : ℝ} (k : ℕ) {ξ : Space} (h : R ≤ japaneseBracket ξ) :
    backwardCap R k ξ = R ^ k := by
  rw [backwardCap, min_eq_right h]

/-- A cap at radius at least one preserves the pointwise lower bound by one. -/
theorem one_le_backwardCap {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (ξ : Space) :
    1 ≤ backwardCap R k ξ :=
  one_le_pow₀ (le_min (one_le_japaneseBracket ξ) hR)

/-- For a radius at least one, the cap is dominated by the full bracket power. -/
theorem backwardCap_le_pow {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (ξ : Space) :
    backwardCap R k ξ ≤ japaneseBracket ξ ^ k :=
  pow_le_pow_left₀ (zero_le_one.trans (le_min (one_le_japaneseBracket ξ) hR))
    (min_le_left _ _) k

/-- The cap symbol is bounded in absolute value for every real radius. -/
theorem abs_backwardCap_le (R : ℝ) (k : ℕ) (ξ : Space) :
    |backwardCap R k ξ| ≤ |R| ^ k := by
  rw [backwardCap, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rcases le_total (japaneseBracket ξ) R with h | h
  · rw [min_eq_left h, abs_of_pos (japaneseBracket_pos ξ)]
    exact h.trans (le_abs_self R)
  · rw [min_eq_right h]

private theorem memLp_backwardCap (R : ℝ) (k : ℕ) :
    MemLp (fun ξ : Space ↦ (backwardCap R k ξ : ℂ)) ∞ volume :=
  memLp_top_of_bound
    (Complex.continuous_ofReal.comp (continuous_backwardCap R k)).aestronglyMeasurable
    (|R| ^ k) (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_backwardCap_le R k ξ)

private noncomputable def backwardCapLinear (R : ℝ) (k : ℕ) : L² →ₗ[ℂ] L² where
  toFun u := (memLp_backwardCap R k).toLp _ • u
  map_add' _ _ := Lp.add_smul _ _ _
  map_smul' c u := (Lp.smul_comm c ((memLp_backwardCap R k).toLp _) u).symm

private theorem backwardCapLinear_ae (R : ℝ) (k : ℕ) (u : L²) :
    (backwardCapLinear R k u : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ (backwardCap R k ξ : ℂ) * u ξ := by
  let h := memLp_backwardCap R k
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (h.toLp _) u, h.coeFn_toLp] with ξ hu hξ
  change ((h.toLp _ • u : L²) : Space → ℂ) ξ = _
  exact hu.trans (congrArg (fun c : ℂ ↦ c * u ξ) hξ)

/-- Multiplication by the capped bracket on spatial Fourier `L²`. -/
noncomputable def backwardCapMap (R : ℝ) (k : ℕ) : L² →L[ℂ] L² :=
  (backwardCapLinear R k).mkContinuous (|R| ^ k) fun u ↦ by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [backwardCapLinear_ae R k u] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_backwardCap_le R k ξ) (norm_nonneg _)

/-- The map acts by pointwise multiplication on almost-everywhere representatives. -/
theorem backwardCapMap_ae (R : ℝ) (k : ℕ) (u : L²) :
    (backwardCapMap R k u : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ (backwardCap R k ξ : ℂ) * u ξ :=
  backwardCapLinear_ae R k u

/-- The operator norm of the cap is bounded by the radius to its order. -/
theorem norm_backwardCapMap_le {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    ‖backwardCapMap R k‖ ≤ R ^ k := by
  calc
    ‖backwardCapMap R k‖ ≤ |R| ^ k :=
      LinearMap.mkContinuous_norm_le _ (pow_nonneg (abs_nonneg R) k) _
    _ = R ^ k := by rw [abs_of_nonneg (zero_le_one.trans hR)]

/-- For a radius at least one, capping does not decrease the `L²` norm. -/
theorem le_norm_backwardCapMap_apply {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (u : L²) :
    ‖u‖ ≤ ‖backwardCapMap R k u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [backwardCapMap_ae R k u] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (zero_le_one.trans (one_le_backwardCap hR k ξ))]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_backwardCap hR k ξ)

/-- Capping commutes with lowering the Bessel order. -/
theorem backwardCapMap_commute_lower (R : ℝ) (k n : ℕ) :
    Function.Commute (backwardCapMap R k) (backwardBesselLower n) := by
  intro u
  apply Lp.ext
  filter_upwards [backwardCapMap_ae R k (backwardBesselLower n u),
    backwardBesselLower_ae n (backwardCapMap R k u), backwardCapMap_ae R k u,
    backwardBesselLower_ae n u] with ξ hcl hlc hc hl
  rw [hcl, hlc, hc, hl, ← smul_eq_mul]
  exact smul_comm _ _ _

/-- Capping commutes with the coordinate derivative between successive Bessel charts. -/
theorem backwardCapMap_commute_deriv (R : ℝ) (k : ℕ) (i : Fin 3) :
    Function.Commute (backwardCapMap R k) (backwardBesselDeriv i) := by
  intro u
  apply Lp.ext
  filter_upwards [backwardCapMap_ae R k (backwardBesselDeriv i u),
    backwardBesselDeriv_ae i (backwardCapMap R k u), backwardCapMap_ae R k u,
    backwardBesselDeriv_ae i u] with ξ hcd hdc hc hd
  rw [hcd, hdc, hc, hd, mul_left_comm]

/-- Capping after lowering by the cap order is contractive uniformly in the radius. -/
theorem norm_backwardCapMap_lower_apply_le {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (u : L²) :
    ‖backwardCapMap R k (backwardBesselLower k u)‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [backwardCapMap_ae R k (backwardBesselLower k u),
    backwardBesselLower_ae k u] with ξ hc hl
  have hJ := japaneseBracket_pos ξ
  have hcap := zero_le_one.trans (one_le_backwardCap hR k ξ)
  rw [hc, hl, norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hcap,
    Real.norm_of_nonneg (zpow_nonneg hJ.le _), ← mul_assoc]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (pow_pos hJ k), one_mul]
  exact backwardCap_le_pow hR k ξ

/-- The cap composed with lowering by its order has operator norm at most one. -/
theorem norm_backwardCapMap_comp_lower_le {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    ‖(backwardCapMap R k).comp (backwardBesselLower k)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [ContinuousLinearMap.comp_apply, one_mul]
  exact norm_backwardCapMap_lower_apply_le hR k u

/-- The first-order capped bracket is 1-Lipschitz in the frequency norm. -/
theorem abs_min_japaneseBracket_sub_le (R : ℝ) (ξ η : Space) :
    |min (japaneseBracket ξ) R - min (japaneseBracket η) R| ≤ ‖ξ - η‖ := by
  have h := abs_min_sub_min_le_max (japaneseBracket ξ) R (japaneseBracket η) R
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h
  exact h.trans (by simpa only [add_sub_cancel] using
    abs_japaneseBracket_add_sub_le η (ξ - η))

/-- The input-bracket-weighted difference of the order-`k+1` cap has a tame bound
uniform in `R`. Nearby frequencies use the order-`k+1` input cap. Distant
frequencies use the order-`k` input cap and a higher shift moment. -/
theorem backwardCap_tame {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (ξ η : Space) :
    |backwardCap R (k + 1) ξ - backwardCap R (k + 1) η| * japaneseBracket η ≤
      (2 * ((k : ℝ) + 1) * 3 ^ k) *
        (japaneseBracket (ξ - η) * backwardCap R (k + 1) η +
          japaneseBracket (ξ - η) ^ (k + 2) * backwardCap R k η) := by
  let a := min (japaneseBracket ξ) R
  let b := min (japaneseBracket η) R
  let d := japaneseBracket (ξ - η)
  have ha : 1 ≤ a := le_min (one_le_japaneseBracket ξ) hR
  have hb : 1 ≤ b := le_min (one_le_japaneseBracket η) hR
  have ha₀ := zero_le_one.trans ha
  have hb₀ := zero_le_one.trans hb
  have hd : 1 ≤ d := one_le_japaneseBracket _
  have hd₀ := zero_le_one.trans hd
  have hη := (japaneseBracket_pos η).le
  have hξ : japaneseBracket ξ ≤ japaneseBracket η + ‖ξ - η‖ := by
    simpa only [add_sub_cancel] using japaneseBracket_add_le η (ξ - η)
  have hshift : ‖ξ - η‖ ≤ d := norm_le_japaneseBracket _
  have habs : |a - b| ≤ ‖ξ - η‖ := abs_min_japaneseBracket_sub_le R ξ η
  have hdiff : |a ^ (k + 1) - b ^ (k + 1)| ≤ d * ((k : ℝ) + 1) * max a b ^ k := by
    calc
      _ ≤ |a - b| * ((k : ℝ) + 1) * max a b ^ k := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, abs_of_nonneg ha₀,
          abs_of_nonneg hb₀] using
          (abs_pow_sub_pow_le (a := a) (b := b) (n := k + 1))
      _ ≤ _ := by gcongr; exact habs.trans hshift
  change |a ^ (k + 1) - b ^ (k + 1)| * japaneseBracket η ≤
    (2 * ((k : ℝ) + 1) * 3 ^ k) * (d * b ^ (k + 1) + d ^ (k + 2) * b ^ k)
  have hC : 0 ≤ 2 * ((k : ℝ) + 1) * 3 ^ k := by positivity
  by_cases hs : R ≤ japaneseBracket ξ ∧ R ≤ japaneseBracket η
  · have heq : a = b := (min_eq_right hs.1).trans (min_eq_right hs.2).symm
    rw [heq, sub_self, abs_zero, zero_mul]
    positivity
  rcases le_total ‖ξ - η‖ (japaneseBracket η / 2) with hn | hf
  · have hηR : japaneseBracket η ≤ 2 * R := by
      by_cases hRη : japaneseBracket η ≤ R
      · linarith only [hRη, hR]
      · have hξR : japaneseBracket ξ ≤ R := le_of_not_ge
          (fun h ↦ hs ⟨h, (le_of_not_ge hRη)⟩)
        have hrev : -‖ξ - η‖ ≤ japaneseBracket ξ - japaneseBracket η :=
          (abs_le.mp (by simpa only [add_sub_cancel] using
            abs_japaneseBracket_add_sub_le η (ξ - η))).1
        linarith only [hrev, hξR, hn]
    have hηb : japaneseBracket η ≤ 2 * b := by
      change japaneseBracket η ≤ 2 * min (japaneseBracket η) R
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_min (by linarith only [hη]) hηR
    have hmax : max a b ≤ 3 * b := by
      refine max_le ?_ (by linarith only [hb])
      rcases le_total R (japaneseBracket η) with hRη | hηR
      · rw [show b = R from min_eq_right hRη]
        exact (min_le_right _ _).trans (by linarith only [hR])
      · have hbJ : b = japaneseBracket η := min_eq_left hηR
        exact (min_le_left _ _).trans (by linarith only [hξ, hn, hbJ, hη])
    calc
      _ ≤ (d * ((k : ℝ) + 1) * (3 * b) ^ k) * (2 * b) := by
        refine mul_le_mul (hdiff.trans ?_) hηb hη (by positivity)
        gcongr
      _ = (2 * ((k : ℝ) + 1) * 3 ^ k) * (d * b ^ (k + 1)) := by
        rw [mul_pow, pow_succ b]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC
  · have hfar : japaneseBracket η ≤ 2 * d := by linarith only [hf, hshift]
    have hmax : max a b ≤ 3 * d * b := by
      refine max_le (le_trans (min_le_left _ _) ?_) ?_
      · apply le_trans (show japaneseBracket ξ ≤ 3 * d by linarith only [hξ, hfar, hshift])
        exact le_mul_of_one_le_right (by positivity) hb
      · exact le_mul_of_one_le_left hb₀ (by linarith only [hd])
    calc
      _ ≤ (d * ((k : ℝ) + 1) * (3 * d * b) ^ k) * (2 * d) := by
        refine mul_le_mul (hdiff.trans ?_) hfar hη (by positivity)
        gcongr
      _ = (2 * ((k : ℝ) + 1) * 3 ^ k) * (d ^ (k + 2) * b ^ k) := by
        rw [mul_pow, mul_pow, pow_add d k 2]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC

/-- The output-to-input bracket ratio costs one additional shift moment on each term. -/
theorem backwardCap_tame_ratio {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (ξ η : Space) :
    (|backwardCap R (k + 1) ξ - backwardCap R (k + 1) η| * japaneseBracket η) *
        (japaneseBracket ξ / japaneseBracket η) ≤
      (4 * ((k : ℝ) + 1) * 3 ^ k) *
        (japaneseBracket (ξ - η) ^ (2 : ℕ) * backwardCap R (k + 1) η +
          japaneseBracket (ξ - η) ^ (k + 3) * backwardCap R k η) := by
  have hratio : japaneseBracket ξ / japaneseBracket η ≤ 2 * japaneseBracket (ξ - η) :=
    (div_le_iff₀ (japaneseBracket_pos η)).2 (by
      simpa only [add_sub_cancel] using japaneseBracket_add_le_mul η (ξ - η))
  have hξ := (japaneseBracket_pos ξ).le
  have hη := (japaneseBracket_pos η).le
  have hshift := (japaneseBracket_pos (ξ - η)).le
  have hk := zero_le_one.trans (one_le_backwardCap hR k η)
  have hsucc := zero_le_one.trans (one_le_backwardCap hR (k + 1) η)
  calc
    _ ≤ ((2 * ((k : ℝ) + 1) * 3 ^ k) *
        (japaneseBracket (ξ - η) * backwardCap R (k + 1) η +
          japaneseBracket (ξ - η) ^ (k + 2) * backwardCap R k η)) *
        (2 * japaneseBracket (ξ - η)) :=
      mul_le_mul (backwardCap_tame hR k ξ η) hratio (div_nonneg hξ hη) (by positivity)
    _ = _ := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ (japaneseBracket (ξ - η)) (k + 2)]
      ring

end NLW
