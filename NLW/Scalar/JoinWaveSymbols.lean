module

public import NLW.Scalar.JoinWaveIteration

import NLW.Scalar.JoinedErrorWeights
import NLW.Scalar.JoinOrderGain
import Mathlib.Tactic.Positivity

/-! # Tail estimates for the actual joining multipliers -/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "λ₀" => japaneseBracket
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "L[" h "," δ "]" => (fun s : ℝ ↦ Real.log (sourceScheduleScale h δ s)⁻¹)

/-- The actual cutoff and error on a late tail, with measurable representatives
of their first time derivatives. -/
structure JoinWaveTailSymbolBounds (χ : 𝓢(Space, ℂ)) (h δ a : ℝ) where
  cutoffDt : ST → ℝ
  errorDt : ST → ℝ
  measurable_cutoffDt : Measurable cutoffDt
  measurable_errorDt : Measurable errorDt
  cutoffDt_eq : ∀ x : ST, x.1 ∈ Ioi a → cutoffDt x = joinSymbolDt h δ x
  errorDt_eq : ∀ x : ST, x.1 ∈ Ioi a →
    errorDt x = (deriv (fun s ↦ joinError χ h δ s x.2) x.1).re
  complement_bound : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ᵐ x ∂sourceTailMeasure a,
    ‖1 - joinSymbol h δ x - (joinError χ h δ x.1 x.2).re‖ ≤ B₁
  complement_support : ∀ x : ST, x.1 ∈ Ioi a →
    λ₀ x.2 < (H[h, δ] x.1 ^ 4)⁻¹ → 1 - joinSymbol h δ x = 0
  error_decay : ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂sourceTailMeasure a,
    ‖(joinError χ h δ x.1 x.2).re‖ ≤ C * H[h, δ] x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹
  localized_bound : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST, x.1 ∈ Ioi a →
    ‖joinSymbol h δ x + (joinError χ h δ x.1 x.2).re‖ ≤
      C * H[h, δ] x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹
  localized_dt_bound : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST, x.1 ∈ Ioi a →
    ‖cutoffDt x + errorDt x‖ ≤ C * H[h, δ] x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹

private theorem join_high_symbol_weight {r : ℝ} {ξ : Space}
    (hξ : λ₀ ξ ≤ (r ^ 5)⁻¹) (j : ℕ) :
    1 ≤ r ^ (-(5 * (j : ℝ))) * (λ₀ ξ ^ j)⁻¹ := by
  have hb : 0 < λ₀ ξ ^ j := pow_pos (japaneseBracket_pos ξ) _
  rw [← div_eq_mul_inv, le_div_iff₀ hb, one_mul]
  calc
    λ₀ ξ ^ j ≤ ((r ^ 5)⁻¹) ^ j := pow_le_pow_left₀ (japaneseBracket_pos ξ).le hξ _
    _ = r ^ (-(5 * (j : ℝ))) := by
      rw [← inv_pow, ← pow_mul, ← zpow_natCast, inv_zpow, ← zpow_neg, ← Real.rpow_intCast]
      push_cast
      rfl

/-- All symbol assumptions of the physical terminal Sobolev iteration follow
on every tail with initial logarithmic scale at least one. -/
noncomputable def joinWaveTailSymbolBounds_of_log (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {h δ a : ℝ} (hh : 0 < h) (hδ : 0 < δ) (ha : 1 ≤ L[h, δ] a) :
    JoinWaveTailSymbolBounds χ h δ a := by
  have hlog (s : ℝ) (hs : s ∈ Ioi a) : 1 < L[h, δ] s := by
    change a < s at hs
    exact ha.trans_lt (by
      simp only [log_inv_sourceScheduleScale hh]
      linarith only [mul_lt_mul_of_pos_left hs hδ])
  have hH (s : ℝ) : 0 < H[h, δ] s := mul_pos hh (Real.exp_pos _)
  have hH₁ (s : ℝ) (hs : s ∈ Ioi a) : H[h, δ] s ≤ 1 := by
    have hls := zero_lt_one.trans (hlog s hs)
    change 0 < Real.log (H[h, δ] s)⁻¹ at hls
    rw [Real.log_inv, Left.neg_pos_iff] at hls
    exact ((Real.log_neg_iff (hH s)).mp hls).le
  have hHmeas : Measurable H[h, δ] :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hl : Measurable (fun x : ST ↦ L[h, δ] x.1) :=
    Real.measurable_log.comp (hHmeas.comp measurable_fst).inv
  have hu : Measurable (fun x : ST ↦ Real.log (λ₀ x.2)) :=
    Real.measurable_log.comp (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)
  let dp (x : ST) := deriv joinCutoff (Real.log (λ₀ x.2) / L[h, δ] x.1 - 4) *
    (-(Real.log (λ₀ x.2) * δ) / L[h, δ] x.1 ^ 2)
  have hdp : Measurable dp := ((measurable_deriv joinCutoff).comp ((hu.div hl).sub measurable_const)).mul
    ((hu.mul_const δ).neg.div (hl.pow_const (2 : ℕ)))
  have hdp_eq (x : ST) (hx : x.1 ∈ Ioi a) : dp x = joinSymbolDt h δ x :=
    (joinSymbolDt_eq hh (zero_lt_one.trans (hlog x.1 hx)).ne').symm
  let v (s : ℝ) (ξ : Space) := (dp (s, ξ) : ℂ)
  let k (s : ℝ) (ξ : Space) := (𝓕 χ : 𝓢(Space, ℂ)) ξ
  let de (x : ST) := (complexConvolution (k x.1) (v x.1) x.2 - v x.1 x.2).re
  have hv : Measurable (Function.uncurry v) := Complex.continuous_ofReal.measurable.comp hdp
  have hk : Measurable (Function.uncurry k) :=
    (𝓕 χ : 𝓢(Space, ℂ)).continuous.measurable.comp measurable_snd
  have hde : Measurable de := Complex.continuous_re.measurable.comp
    ((measurable_complexConvolution hk hv).sub hv)
  have hde_eq (x : ST) (hx : x.1 ∈ Ioi a) :
      de x = (deriv (fun s ↦ joinError χ h δ s x.2) x.1).re := by
    have hjetEq := iteratedDeriv_joinError_eq χ hh 1 (hlog x.1 hx) x.2
    simp only [iteratedDeriv_one] at hjetEq
    rw [hjetEq]
    have heq (ξ : Space) : dp (x.1, ξ) = deriv (fun s ↦ joinSymbol h δ (s, ξ)) x.1 :=
      hdp_eq (x.1, ξ) hx
    change (complexConvolution (k x.1) (v x.1) x.2 - v x.1 x.2).re = _
    simp only [k, v, heq]
  have htail : ∀ᵐ x ∂sourceTailMeasure a, x.1 ∈ Ioi a := by
    rw [sourceTailMeasure]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have herror (N j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST, x.1 ∈ Ioi a →
      ‖(joinError χ h δ x.1 x.2).re‖ ≤ C * H[h, δ] x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹ := by
    obtain ⟨C, hC, hb⟩ := exists_iteratedDeriv_joinError_le χ hχ δ 0 j N
    refine ⟨C, hC, fun x hx ↦ (Complex.abs_re_le_norm _).trans ?_⟩
    simpa only [iteratedDeriv_zero, Real.rpow_natCast] using hb h x.1 hh (hlog x.1 hx) x.2
  have herrorDt (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST, x.1 ∈ Ioi a →
      ‖de x‖ ≤ C * (λ₀ x.2 ^ j)⁻¹ := by
    obtain ⟨C, hC, hb⟩ := exists_iteratedDeriv_joinError_le χ hχ δ 1 j 0
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    rw [hde_eq x hx]
    apply (Complex.abs_re_le_norm _).trans
    simpa only [iteratedDeriv_one, pow_zero, mul_one] using hb h x.1 hh (hlog x.1 hx) x.2
  have hweight (j : ℕ) (x : ST) (hx : x.1 ∈ Ioi a) :
      1 ≤ H[h, δ] x.1 ^ (-(5 * (j : ℝ))) := by
    rw [← Real.rpow_zero (H[h, δ] x.1)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH _) (hH₁ _ hx)
      (neg_nonpos.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hinv (x : ST) (j : ℕ) : 0 ≤ (λ₀ x.2 ^ j)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos _).le _)
  have hw₀ (x : ST) (j : ℕ) : 0 ≤ H[h, δ] x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (hH _).le _) (hinv x j)
  refine ⟨dp, de, hdp, hde, hdp_eq, hde_eq, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, hb⟩ := herror 0 0
    refine ⟨1 + C, add_nonneg zero_le_one hC, ?_⟩
    filter_upwards [htail] with x hx
    have hj := joinSymbol_mem_Icc (h := h) (δ := δ) x
    have he := hb x hx
    simp only [Nat.cast_zero, Real.rpow_zero, pow_zero, inv_one, mul_one] at he
    exact (norm_sub_le _ _).trans (add_le_add
      (by rw [Real.norm_of_nonneg (sub_nonneg.mpr hj.2)]; exact sub_le_self _ hj.1) he)
  · intro x hx hf
    rw [joinSymbol_eq_one hh (zero_lt_one.trans (hlog x.1 hx)) hf.le, sub_self]
  · intro N j
    obtain ⟨C, hC, hb⟩ := herror N j
    exact ⟨C, hC, htail.mono hb⟩
  · intro j
    obtain ⟨C, hC, hb⟩ := herror 0 j
    refine ⟨1 + C, add_nonneg zero_le_one hC, fun x hx ↦ ?_⟩
    have hp : ‖joinSymbol h δ x‖ ≤ H[h, δ] x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹ := by
      by_cases hξ : λ₀ x.2 ≤ (H[h, δ] x.1 ^ 5)⁻¹
      · have hj := joinSymbol_mem_Icc (h := h) (δ := δ) x
        rw [Real.norm_of_nonneg hj.1]
        exact hj.2.trans (join_high_symbol_weight hξ j)
      · rw [joinSymbol_eq_zero hh (zero_lt_one.trans (hlog x.1 hx)) (le_of_not_ge hξ), norm_zero]
        exact hw₀ x j
    have he : ‖(joinError χ h δ x.1 x.2).re‖ ≤ C *
        (H[h, δ] x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹) := by
      have he₀ := hb x hx
      simp only [Nat.cast_zero, Real.rpow_zero, mul_one] at he₀
      exact he₀.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hinv x j) (hweight j x hx)) hC)
    simpa only [mul_assoc, add_mul, one_mul] using (norm_add_le _ _).trans (add_le_add hp he)
  · intro j
    obtain ⟨M, hM, hdt⟩ := exists_joinSymbol_time_derivative_bounds δ
    obtain ⟨C, hC, hb⟩ := herrorDt j
    refine ⟨M + C, add_nonneg hM hC, fun x hx ↦ ?_⟩
    have hp : ‖dp x‖ ≤ M * (H[h, δ] x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹) := by
      rw [hdp_eq x hx]
      by_cases hξ : λ₀ x.2 ≤ (H[h, δ] x.1 ^ 5)⁻¹
      · have hs := (hlog x.1 hx).le
        exact ((hdt h hh x hs).1.trans (div_le_self hM hs)).trans
          (le_mul_of_one_le_right hM (join_high_symbol_weight hξ j))
      · rw [(joinSymbol_time_derivatives_eq_zero hh (zero_lt_one.trans (hlog x.1 hx))
          (Or.inr (lt_of_not_ge hξ))).1, norm_zero]
        exact mul_nonneg hM (hw₀ x j)
    have he := (hb x hx).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (hinv x j) (hweight j x hx)) hC)
    simpa only [mul_assoc, add_mul] using (norm_add_le _ _).trans (add_le_add hp he)

/-- One late threshold works simultaneously for every Sobolev order and for
both differentiated multiplier terms. -/
theorem exists_joinWaveTailSymbolBounds (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (a₀ : ℝ) :
    ∃ aStar ≥ a₀, ∀ a ≥ aStar, Nonempty (JoinWaveTailSymbolBounds χ h δ a) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_join_order_gain_tail hh hδ zero_lt_one)
  refine ⟨max a₀ b, le_max_left _ _, fun a ha ↦ ?_⟩
  exact ⟨joinWaveTailSymbolBounds_of_log χ hχ hh hδ (hb a ((le_max_right _ _).trans ha)).2.1⟩

end NLW
