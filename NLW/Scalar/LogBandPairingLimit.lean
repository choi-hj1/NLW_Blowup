module

public import NLW.Scalar.LogBandTransport
public import NLW.Scalar.NarrowWindowQuantization
public import NLW.Scalar.WeylJointExtraction

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Logarithmic band pairing limits -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped Topology BigOperators Matrix Matrix.Norms.L2Operator NNReal ENNReal

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

attribute [local instance] Classical.propDecidable

private theorem logBandWeight_nonneg_of_separated {F : ℝ → ℝ} {n w : ℕ → ℝ}
    (h₀ : ∀ u, 0 ≤ F u) (h₁ : ∀ u, F u ≤ 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (j : ℕ) (k : ℝ) : 0 ≤ logBandWeight F n w j k := by
  unfold logBandWeight
  by_cases hj : n j + w j ≤ k
  · rw [hr _ ((le_div_iff₀ (hw j)).2 (by linarith only [hj]))]
    exact sub_nonneg.mpr (h₁ _)
  · rw [hl _ ((div_le_iff₀ (hw (j + 1))).2 (by linarith only [ho j, lt_of_not_ge hj])),
      sub_zero]
    exact h₀ _

/-- An active band compares the center-rescaled covector with the metric unit
covector, with a quadratic contribution from the semiclassical scale. -/
theorem norm_logBand_covector_sub_le
    {z : Space} {H k r n N d B : ℝ}
    (hH : 0 < H) (hk : 0 ≤ k) (hr : 0 < r) (hn : N ≤ n) (hN : 0 < N)
    (hB : 0 ≤ B) (hz : ‖z‖ ≤ B * r) (hd : d ≤ 1 / 2)
    (hδ : |k - n| ≤ d * n) (hsq : k ^ 2 = H ^ 2 + r ^ 2) :
    ‖n⁻¹ • z - r⁻¹ • z‖ ≤ B * (d + 2 * H ^ 2 / N ^ 2) := by
  have hn₀ : 0 < n := hN.trans_le hn
  obtain ⟨hlo, hhi⟩ := abs_le.mp hδ
  have hkhalf : n / 2 ≤ k := by nlinarith only [hlo, mul_le_mul_of_nonneg_right hd hn₀.le]
  have hden : 0 < k + r := add_pos_of_nonneg_of_pos hk hr
  have hkr : k - r = H ^ 2 / (k + r) := by
    apply (eq_div_iff hden.ne').2
    nlinarith only [hsq]
  have he : |k - r| ≤ 2 * H ^ 2 / n := by
    rw [hkr, abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
    calc
      _ ≤ H ^ 2 / (n / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (hkhalf.trans (le_add_of_nonneg_right hr.le))
      _ = _ := by ring
  have hsub : |r - n| ≤ d * n + 2 * H ^ 2 / n := by
    calc
      |r - n| = |(r - k) + (k - n)| := by congr 1; ring
      _ ≤ |r - k| + |k - n| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm r k]; exact add_le_add he hδ |>.trans_eq (add_comm _ _)
  have habs : |n⁻¹ - r⁻¹| = |r - n| / (n * r) := by
    rw [show n⁻¹ - r⁻¹ = (r - n) / (n * r) by field_simp, abs_div,
      abs_of_pos (mul_pos hn₀ hr)]
  calc
    _ = |n⁻¹ - r⁻¹| * ‖z‖ := by rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ (|r - n| / (n * r)) * (B * r) := by
      rw [habs]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    _ = B * (|r - n| / n) := by field_simp
    _ ≤ B * (d + 2 * H ^ 2 / N ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hB
      calc
        _ ≤ (d * n + 2 * H ^ 2 / n) / n := div_le_div_of_nonneg_right hsub hn₀.le
        _ = d + 2 * H ^ 2 / n ^ 2 := by field_simp
        _ ≤ _ := add_le_add_right
          (div_le_div_of_nonneg_left (show 0 ≤ 2 * H ^ 2 by positivity) (pow_pos hN 2) (pow_le_pow_left₀ hN.le hn 2)) _

/-- A contributing logarithmic argument changes by at most the relative gap
error times twice the upper cutoff location. -/
theorem abs_logBand_logarithmic_argument_sub_le
    {n k N d b : ℝ} {φ : ℝ → ℝ} (hn : 0 < n) (hN : 0 < N) (hb : 0 ≤ b)
    (hd : d ≤ 1 / 2) (hδ : |k - n| ≤ d * n)
    (hφ : ∀ u ≥ b, φ u = 0) (hactive : φ (n / N) ≠ 0 ∨ φ (k / N) ≠ 0) :
    |n / N - k / N| ≤ 2 * b * d := by
  have hd₀ : 0 ≤ d := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hδ) hn
  have hkhalf : n / 2 ≤ k := by
    nlinarith only [(abs_le.mp hδ).1, mul_le_mul_of_nonneg_right hd hn.le]
  have hn' : n / N ≤ 2 * b := by
    rcases hactive with h | h
    · have hb' := le_of_lt (lt_of_not_ge (fun hu => h (hφ _ hu)))
      linarith only [hb', hb]
    · have hb' := le_of_lt (lt_of_not_ge (fun hu => h (hφ _ hu)))
      have hk' := (div_le_iff₀ hN).1 hb'
      exact (div_le_iff₀ hN).2 (by nlinarith only [hkhalf, hk'])
  rw [← sub_div, abs_div, abs_sub_comm n k, abs_of_pos hN]
  calc
    _ ≤ d * n / N := div_le_div_of_nonneg_right hδ hN.le
    _ = n / N * d := by ring
    _ ≤ 2 * b * d := mul_le_mul_of_nonneg_right hn' hd₀

/-- The actual matrix band symbol, with each covector divided by its band center. -/
@[expose] noncomputable def logBandMatrixSymbol {X : Type*} {n : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J : ℕ)
    (F φ : ℝ → ℝ) (w : ℕ → ℝ) (H k : ℝ) (x : X) (z : Space)
    (Q : X × Space → Mat₂) : Mat₂ :=
  ∑ j ∈ scaledNarrowWindowActive n hn ha J H,
    (φ (n j / (Real.log (1 / H) / a)) * logBandWeight F n w j k) •
      Q (x, (n j)⁻¹ • z)

/-- The matrix band test evaluates each real and imaginary entry by the scalar band sum. -/
theorem logBandMatrixSymbol_apply {X : Type*} {n : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J : ℕ)
    (F φ : ℝ → ℝ) (w : ℕ → ℝ) (H k : ℝ) (x : X) (z : Space)
    (Q : X × Space → Mat₂) (i j : Fin 2) :
    logBandMatrixSymbol hn ha J F φ w H k x z Q i j =
      ⟨logBandSymbol hn ha J F φ w H k x z (fun p => (Q p i j).re),
        logBandSymbol hn ha J F φ w H k x z (fun p => (Q p i j).im)⟩ := by
  apply Complex.ext <;>
    simp [logBandMatrixSymbol, logBandSymbol, Matrix.sum_apply, Complex.re_sum,
      Complex.im_sum, Complex.real_smul, Complex.mul_re, Complex.mul_im, mul_assoc]


/-- Finite intervals containing the active set give the same band symbol. -/
theorem logBandMatrixSymbol_eq_sum_Ico {X : Type*} {n : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J L : ℕ)
    (F : ℝ → ℝ) {φ : ℝ → ℝ} (w : ℕ → ℝ) {H : ℝ} (hH : 0 < H) (hH₁ : H < 1)
    (k : ℝ) (x : X) (z : Space) (Q : X × Space → Mat₂)
    (hφ : ∀ u ≥ narrowWindowB, φ u = 0)
    (hL : ∀ j ≥ L, narrowWindowB * (Real.log (1 / H) / a) < n j) :
    logBandMatrixSymbol hn ha J F φ w H k x z Q =
      ∑ j ∈ Finset.Ico J L, (φ (n j / (Real.log (1 / H) / a)) * logBandWeight F n w j k) •
        Q (x, (n j)⁻¹ • z) := by
  have hN : 0 < Real.log (1 / H) / a :=
    div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  have hs (q : X × Space → ℝ) :
      logBandSymbol hn ha J F φ w H k x z q =
        ∑ j ∈ Finset.Ico J L, φ (n j / (Real.log (1 / H) / a)) *
          (logBandWeight F n w j k * q (x, (n j)⁻¹ • z)) := by
    rw [logBandSymbol_eq_tsum hn ha J F w hH hH₁ k x z q hφ, tsum_eq_sum (s := Finset.Ico J L)]
    · exact Finset.sum_congr rfl (fun j hj => by rw [ite_eq_left (Finset.mem_Ico.mp hj).1])
    · intro j hj
      by_cases hJ : J ≤ j
      · have hjL : L ≤ j := le_of_not_gt (fun h => hj (Finset.mem_Ico.mpr ⟨hJ, h⟩))
        rw [ite_eq_left hJ, hφ _ ((le_div_iff₀ hN).2 (hL j hjL).le), zero_mul]
      · rw [ite_eq_right hJ]
  ext i j
  rw [logBandMatrixSymbol_apply, hs, hs]
  apply Complex.ext <;>
    simp [Matrix.sum_apply, Complex.re_sum, Complex.im_sum,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, mul_assoc]

/-- Truncating above the final contributing edge gives the exact telescoping
weight of the left edge. -/
theorem sum_Ico_logBandWeight_eq {F : ℝ → ℝ} {n w : ℕ → ℝ} {J L : ℕ} {k : ℝ}
    (hJL : J ≤ L) (hl : ∀ u ≤ -1, F u = 0) (hw : 0 < w L)
    (hk : k ≤ n L - w L) :
    ∑ j ∈ Finset.Ico J L, logBandWeight F n w j k = F ((k - n J) / w J) := by
  unfold logBandWeight
  rw [Finset.sum_Ico_eq_sub _ hJL,
    Finset.sum_range_sub' (fun j => F ((k - n j) / w j)),
    Finset.sum_range_sub' (fun j => F ((k - n j) / w j)),
    hl _ ((div_le_iff₀ hw).2 (by linarith only [hk]))]
  ring

/-- The rescaled matrix symbol differs from the fixed-edge logarithmic test
by a bound linear in the relative gap error and quadratic in the scale. -/
theorem norm_logBandMatrixSymbol_sub_le {X : Type*} {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J : ℕ)
    {F φ : ℝ → ℝ} {H k r d b B A P D : ℝ} (hH : 0 < H) (hH₁ : H < 1)
    (h₀ : ∀ u, 0 ≤ F u) (h₁ : ∀ u, F u ≤ 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1)
    (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hnJ : 0 < n J) (hd : 0 ≤ d) (hd₁ : d ≤ 1 / 2)
    (hgap : ∀ j ≥ J, n (j + 1) - n j + (w j + w (j + 1)) ≤ d * n j)
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφ : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ P * |u - v|) (hP : 0 ≤ P)
    (hk : 0 ≤ k) (hr₀ : 0 < r) (hsq : k ^ 2 = H ^ 2 + r ^ 2)
    (x : X) (z : Space) (hB : 0 ≤ B) (hz : ‖z‖ ≤ B * r)
    (Q : X × Space → Mat₂) (hQ : ∀ ζ, ‖Q (x, ζ)‖ ≤ A) (hA : 0 ≤ A)
    (hQLip : ∀ ζ ζ', ‖Q (x, ζ) - Q (x, ζ')‖ ≤ D * ‖ζ - ζ'‖) (hD : 0 ≤ D) :
    ‖logBandMatrixSymbol hn ha J F φ w H k x z Q -
      (F ((k - n J) / w J) * φ (k / (Real.log (1 / H) / a))) • Q (x, r⁻¹ • z)‖ ≤
      D * B * (d + 2 * H ^ 2 / (n J) ^ 2) + A * P * (2 * b * d) := by
  let N := Real.log (1 / H) / a
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  have hmono : Monotone n := monotone_nat_of_le_succ fun j => by
    linarith only [ho j, hw j, hw (j + 1)]
  obtain ⟨L, hJL, hL⟩ : ∃ L : ℕ, J ≤ L ∧
      ∀ j ≥ L, max (narrowWindowB * N) (k + 1) < n j := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_atTop.1 hn) (max (narrowWindowB * N) (k + 1) + 1))
    exact ⟨max J m, le_max_left _ _, fun j hj =>
      (lt_add_one _).trans_le (hm j ((le_max_right _ _).trans hj))⟩
  let s := Finset.Ico J L
  let ω := fun j => logBandWeight F n w j k
  let T := (φ (k / N)) • Q (x, r⁻¹ • z)
  let E := D * B * (d + 2 * H ^ 2 / (n J) ^ 2) + A * P * (2 * b * d)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hsum : ∑ j ∈ s, ω j = F ((k - n J) / w J) :=
    sum_Ico_logBandWeight_eq hJL hl (hw L) (by
      have he := (le_max_right (narrowWindowB * N) (k + 1)).trans_lt (hL L le_rfl)
      linarith only [he, hw₁ L hJL])
  have hterm (j : ℕ) (hj : j ∈ s) (hω : ω j ≠ 0) :
      ‖φ (n j / N) • Q (x, (n j)⁻¹ • z) - T‖ ≤ E := by
    have hjJ := (Finset.mem_Ico.mp hj).1
    have hnj := hmono hjJ
    have hkl : n j - w j ≤ k := by
      by_contra! h
      have hleft : F ((k - n j) / w j) = 0 :=
        hl _ ((div_le_iff₀ (hw j)).2 (by linarith only [h]))
      have hright : F ((k - n (j + 1)) / w (j + 1)) = 0 :=
        hl _ ((div_le_iff₀ (hw _)).2 (by linarith only [h, ho j, hw j]))
      exact hω (by simp [ω, logBandWeight, hleft, hright])
    have hku : k ≤ n (j + 1) + w (j + 1) := by
      by_contra! h
      have hleft : F ((k - n j) / w j) = 1 :=
        hr _ ((le_div_iff₀ (hw j)).2 (by linarith only [h, ho j, hw (j + 1)]))
      have hright : F ((k - n (j + 1)) / w (j + 1)) = 1 :=
        hr _ ((le_div_iff₀ (hw _)).2 (by linarith only [h]))
      exact hω (by simp [ω, logBandWeight, hleft, hright])
    have hδ : |k - n j| ≤ d * n j := by
      apply abs_le.mpr
      have hh := hgap j hjJ
      have hmn := hmono (Nat.le_succ j)
      constructor <;> linarith only [hkl, hku, hh, hmn, hw j, hw (j + 1)]
    by_cases hactive : φ (n j / N) ≠ 0 ∨ φ (k / N) ≠ 0
    · have harg := abs_logBand_logarithmic_argument_sub_le (hnJ.trans_le hnj) hN hb hd₁ hδ hφ hactive
      have hvec := norm_logBand_covector_sub_le hH hk hr₀ hnj hnJ hB hz hd₁ hδ hsq
      calc
        _ = ‖φ (n j / N) • (Q (x, (n j)⁻¹ • z) - Q (x, r⁻¹ • z)) +
            (φ (n j / N) - φ (k / N)) • Q (x, r⁻¹ • z)‖ := by
          congr 1
          rw [smul_sub, sub_smul, sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ E := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hvec' := (hQLip _ _).trans (mul_le_mul_of_nonneg_left hvec hD)
          have harg' := (hφLip _ _).trans (mul_le_mul_of_nonneg_left harg hP)
          exact (add_le_add (mul_le_mul (hφ₁ _) hvec' (norm_nonneg _) zero_le_one)
            (mul_le_mul harg' (hQ _) (norm_nonneg _) (by positivity))).trans_eq (by
              dsimp [E]
              ring)
    · push Not at hactive
      simpa [T, hactive.1, hactive.2] using hE
  rw [logBandMatrixSymbol_eq_sum_Ico hn ha J L F w hH hH₁ k x z Q
    (fun u hu => hφ u (hb'.trans hu)) (fun j hj => (le_max_left _ _).trans_lt (hL j hj))]
  change ‖(∑ j ∈ s, (φ (n j / N) * ω j) • Q (x, (n j)⁻¹ • z)) -
    (F ((k - n J) / w J) * φ (k / N)) • Q (x, r⁻¹ • z)‖ ≤ E
  rw [← hsum, mul_smul, Finset.sum_smul, ← Finset.sum_sub_distrib]
  calc
    _ = ‖∑ j ∈ s, ω j • (φ (n j / N) • Q (x, (n j)⁻¹ • z) - T)‖ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_sub, mul_smul, smul_comm (φ (n j / N))]
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, ω j * E := Finset.sum_le_sum fun j hj => by
      have hω₀ := logBandWeight_nonneg_of_separated h₀ h₁ hl hr hw ho j k
      change 0 ≤ ω j at hω₀
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω₀]
      by_cases hω : ω j = 0
      · simp [hω]
      · exact mul_le_mul_of_nonneg_left (hterm j hj hω) hω₀
    _ ≤ E := by
      rw [← Finset.sum_mul]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sum_logBandWeight_le_one s h₀ h₁ hl hr hw ho) hE


/-- The fixed lower edges select the infinite-frequency face of the extracted
measure. The weight can be nonzero at logarithmic coordinate zero. -/
theorem tendsto_integral_logBand_edge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s)
    {k : X → ℝ} (hk : Measurable k) {g : X → Y} (hg : Measurable g)
    {φ : X → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ x, (φ x : ℝ) ≤ 1)
    {Q : Y → ℂ} (hQ : Measurable Q) {B : ℝ} (hQB : ∀ y, ‖Q y‖ ≤ B)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hw : ∀ j, 0 < w j)
    (hw₁ : ∀ᶠ j in atTop, w j ≤ 1) {F : ℝ → ℝ} (hF : Measurable F)
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1) (hl : ∀ u ≤ -1, F u = 0) :
    Tendsto (fun J => ∫ x, (if x ∈ s then (1 : ℝ) else F ((k x - n J) / w J)) •
      ((φ x : ℝ) • Q (g x)) ∂μ) atTop
      (𝓝 (∫ y, Q y ∂Measure.map g ((μ.restrict s).withDensity fun x => (φ x : ℝ≥0∞)))) := by
  classical
  rw [integral_map hg.aemeasurable hQ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hφ]
  change Tendsto _ _ (𝓝 (∫ x in s, (φ x : ℝ) • Q (g x) ∂μ))
  rw [← integral_indicator hs]
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro J
    have he : Measurable (fun x => if x ∈ s then (1 : ℝ) else F ((k x - n J) / w J)) :=
      measurable_const.piecewise hs (hF.comp ((hk.sub measurable_const).div_const _))
    exact (he.smul (hφ.coe_nnreal_real.smul (hQ.comp hg))).aestronglyMeasurable
  · exact integrable_const _
  · intro J
    apply Eventually.of_forall
    intro x
    have hφx : ‖(φ x : ℝ) • Q (g x)‖ ≤ B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact (mul_le_mul (hφ₁ x) (hQB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    by_cases hx : x ∈ s
    · simpa only [ite_eq_left hx, one_smul] using hφx
    · rw [ite_eq_right hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF₀ _)]
      exact (mul_le_mul (hF₁ _) hφx (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ s
    · simpa only [ite_eq_left hx, one_smul, indicator_of_mem hx] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (φ x : ℝ) • Q (g x)) atTop
          (𝓝 ((φ x : ℝ) • Q (g x))))
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw₁, (tendsto_atTop.mp hn) (k x + 1)] with J hwidth hcenter
      rw [ite_eq_right hx, hl _ ((div_le_iff₀ (hw J)).2 (by linarith only [hwidth, hcenter])),
        zero_smul]

private theorem tendsto_limsup_liminf_of_eventual_error
    {u v : ℕ → ℕ → ℝ} {V e : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {L : ℝ}
    (hv : ∀ J, Tendsto (v J) atTop (𝓝 (V J)))
    (hV : Tendsto V atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (herror : ∀ J, ∀ᶠ m in atTop, |u J m - v J m| ≤ e J + r J m) :
    Tendsto (fun J => limsup (u J) atTop) atTop (𝓝 L) ∧
      Tendsto (fun J => liminf (u J) atTop) atTop (𝓝 L) := by
  have hbracket (J : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ m in atTop, V J - e J - δ ≤ u J m ∧ u J m ≤ V J + e J + δ := by
    have hlow : Tendsto (fun m => v J m - (e J + r J m)) atTop (𝓝 (V J - e J)) := by
      simpa only [add_zero] using (hv J).sub (tendsto_const_nhds.add (hr J))
    have hupp : Tendsto (fun m => v J m + (e J + r J m)) atTop (𝓝 (V J + e J)) := by
      simpa only [add_zero] using (hv J).add (tendsto_const_nhds.add (hr J))
    filter_upwards [herror J, hlow.eventually_const_lt (sub_lt_self _ hδ),
      hupp.eventually_lt_const (lt_add_of_pos_right _ hδ)] with m hm hlo hup
    exact ⟨by linarith only [(abs_le.mp hm).1, hlo], by linarith only [(abs_le.mp hm).2, hup]⟩
  have hbounds (J : ℕ) :
      V J - e J ≤ liminf (u J) atTop ∧ liminf (u J) atTop ≤ limsup (u J) atTop ∧
        limsup (u J) atTop ≤ V J + e J := by
    have hlo : IsBoundedUnder (· ≥ ·) atTop (u J) :=
      ⟨_, (hbracket J 1 zero_lt_one).mono fun _ hm => hm.1⟩
    have hup : IsBoundedUnder (· ≤ ·) atTop (u J) :=
      ⟨_, (hbracket J 1 zero_lt_one).mono fun _ hm => hm.2⟩
    refine ⟨?_, liminf_le_limsup hup hlo, ?_⟩
    · by_contra! h
      let δ := (V J - e J - liminf (u J) atTop) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith only [h]
      have hs := le_liminf_of_le hup.isCobounded_flip ((hbracket J δ hδ).mono fun _ hm => hm.1)
      dsimp [δ] at hs
      linarith only [h, hs]
    · by_contra! h
      let δ := (limsup (u J) atTop - (V J + e J)) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith only [h]
      have hs := limsup_le_of_le hlo.isCobounded_flip ((hbracket J δ hδ).mono fun _ hm => hm.2)
      dsimp [δ] at hs
      linarith only [h, hs]
  have hlo : Tendsto (fun J => V J - e J) atTop (𝓝 L) := by simpa using hV.sub he
  have hup : Tendsto (fun J => V J + e J) atTop (𝓝 L) := by simpa using hV.add he
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
      (fun J => (hbounds J).1.trans (hbounds J).2.1) (fun J => (hbounds J).2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
      (fun J => (hbounds J).1) (fun J => (hbounds J).2.1.trans (hbounds J).2.2)⟩

/-- Both inner upper and lower limits of each component converge when the
fixed-edge comparison pairings converge with a vanishing outer error. -/
theorem tendsto_logBand_component_limits
    {u v : ℕ → ℕ → ℂ} {V : ℕ → ℂ} {e : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {L : ℂ}
    (hv : ∀ J, Tendsto (v J) atTop (𝓝 (V J)))
    (hV : Tendsto V atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (herror : ∀ J, ∀ᶠ m in atTop, ‖u J m - v J m‖ ≤ e J + r J m) :
    (Tendsto (fun J => limsup (fun m => (u J m).re) atTop) atTop (𝓝 L.re) ∧
     Tendsto (fun J => liminf (fun m => (u J m).re) atTop) atTop (𝓝 L.re)) ∧
    (Tendsto (fun J => limsup (fun m => (u J m).im) atTop) atTop (𝓝 L.im) ∧
     Tendsto (fun J => liminf (fun m => (u J m).im) atTop) atTop (𝓝 L.im)) := by
  constructor
  · apply tendsto_limsup_liminf_of_eventual_error
      (fun J => Complex.continuous_re.continuousAt.tendsto.comp (hv J))
      (Complex.continuous_re.continuousAt.tendsto.comp hV) he hr
    exact fun J => (herror J).mono fun m hm => by
      change |(u J m).re - (v J m).re| ≤ _
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hm
  · apply tendsto_limsup_liminf_of_eventual_error
      (fun J => Complex.continuous_im.continuousAt.tendsto.comp (hv J))
      (Complex.continuous_im.continuousAt.tendsto.comp hV) he hr
    exact fun J => (herror J).mono fun m hm => by
      change |(u J m).im - (v J m).im| ≤ _
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans hm


open scoped InnerProductSpace ContDiff

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- The physical matrix Weyl pairing difference is bounded by the matrix
operator norm of the symbol difference and the semiclassical jet error. -/
theorem exists_norm_narrowWindowWeylPairing_sub_le {K : Set Space} (hK : IsCompact K)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ∃ C ≥ (0 : ℝ), ∀ {q p : Space → Space → Mat₂} {y₀ : Space} {H M : ℝ},
      0 < H →
      (∀ i j, ContDiff ℝ 10 (fun t : Space × Space => q t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 10 (fun t : Space × Space => p t.1 t.2 i j)) →
      (∀ r ≤ 10, ∀ t i j,
        ‖iteratedFDeriv ℝ r (fun v : Space × Space => q v.1 v.2 i j) t‖ ≤
          L₁ * H ^ (-(1 / 100 : ℝ))) →
      (∀ r ≤ 10, ∀ t i j,
        ‖iteratedFDeriv ℝ r (fun v : Space × Space => p v.1 v.2 i j) t‖ ≤
          L₂ * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) →
      (∀ y ∉ K, ∀ z, p y z = p y₀ z) →
      (∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q y z - p y z)‖ ≤ M) →
      ∀ u : PairL²,
        ‖narrowWindowWeylPairing y₀ H q u u - narrowWindowWeylPairing y₀ H p u u‖ ≤
          (M + C * H ^ (1 - 1 / 100 : ℝ)) * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hW⟩ := exists_narrowWindow_weyl_of_jets hK (add_nonneg hL₁ hL₂)
  refine ⟨C, hC, ?_⟩
  intro q p y₀ H M hH hq hp hjq hjp hqe hpe hM u
  let d := fun y z => q y z - p y z
  have hd (i j : Fin 2) : ContDiff ℝ 10 (fun t : Space × Space => d t.1 t.2 i j) :=
    (hq i j).sub (hp i j)
  have hdjet (r : ℕ) (hr : r ≤ 10) (t : Space × Space) (i j : Fin 2) :
      ‖iteratedFDeriv ℝ r (fun v : Space × Space => d v.1 v.2 i j) t‖ ≤
        (L₁ + L₂) * H ^ (-(1 / 100 : ℝ)) := by
    change ‖iteratedFDeriv ℝ r (fun v : Space × Space => q v.1 v.2 i j - p v.1 v.2 i j) t‖ ≤ _
    have horder : (r : ℕ∞ω) ≤ 10 := by exact_mod_cast hr
    rw [fun_iteratedFDeriv_sub_apply ((hq i j).of_le horder).contDiffAt
      ((hp i j).of_le horder).contDiffAt, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hjq r hr t i j) (hjp r hr t i j))
  obtain ⟨W, hWpair, hWnorm, _⟩ := hW (y₀ := y₀) hH hd hdjet
    (fun y hy z => by simp only [d, hqe y hy z, hpe y hy z]) hM
  have hdiff := narrowWindowWeylPairing_sub_smul hK hq hp hjq hjp hqe hpe 1 H u u
  simp only [one_smul, one_mul] at hdiff
  rw [← hdiff, ← hWpair]
  calc
    _ ≤ ‖u‖ * ‖W u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖W‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (W.le_opNorm u) (norm_nonneg _)
    _ ≤ ‖u‖ * ((M + C * H ^ (1 - 1 / 100 : ℝ)) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWnorm (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring


/-- Every positive-order derivative of a smooth metric edge vanishes off its
transition strip. On the strip each derivative costs one reciprocal width and
one logarithmic factor. -/
theorem exists_logBand_metric_edge_jet_bound
    {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
    {b : ι → Y → Matrix (Fin d) (Fin d) ℝ} {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ τ i j, ContDiff ℝ 30 (fun y => b τ y i j))
    (hbB : ∀ τ i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z => b τ z i j) y‖ ≤ B)
    (hell : ∀ τ y (z : Fin d → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) {J : ℕ}
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1)
    (hhigh : ∀ j ≥ J, 1 ≤ n j - 3 * w j)
    {F : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hF : ContDiff ℝ 30 F)
    (hFA : ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r F u‖ ≤ A)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1) :
    ∃ D ≥ (1 : ℝ), ∀ τ H, 0 < H → H ≤ 1 →
      ∀ j ∈ scaledNarrowWindowActive n hn ha J H, ∀ x : Y × (Fin d → ℝ),
        ∀ r ≤ 30,
          ‖iteratedFDeriv ℝ r (fun y : Y × (Fin d → ℝ) =>
            F ((narrowGapFrequency (b τ) H y.1 y.2 - n j) / w j)) x‖ ≤
            (r.factorial : ℝ) * A * (D * (1 + Real.log (1 / H) / a) / w j) ^ r := by
  obtain ⟨D, hD, hd⟩ := narrowGapFrequency_active_jet_le hB hκ hb hbB hell hn ha hw₁ hhigh
  refine ⟨D, hD, ?_⟩
  intro τ H hH hH₁ j hj x r hr₃₀
  let k := fun y : Y × (Fin d → ℝ) => narrowGapFrequency (b τ) H y.1 y.2
  have hk : ContDiff ℝ 30 k := contDiff_narrowGapFrequency hH (hb τ)
    (fun y z => (mul_nonneg hκ.le (sq_nonneg _)).trans (hell τ y z))
  have hN : 0 ≤ Real.log (1 / H) / a :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa))) ha.le
  have hnonneg (i : ℕ) : 0 ≤ (i.factorial : ℝ) * A *
      (D * (1 + Real.log (1 / H) / a) / w j) ^ i :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) (pow_nonneg
      (div_nonneg (mul_nonneg (zero_le_one.trans hD) (add_nonneg zero_le_one hN)) (hw j).le) _)
  by_cases hs : |k x - n j| ≤ 3 * w j
  · have horder : (r : ℕ∞ω) ≤ 30 := by exact_mod_cast hr₃₀
    exact norm_iteratedFDeriv_narrow_profile_le (hw j)
      (hw₁ j (mem_scaledNarrowWindowActive.mp hj).1) (hk.of_le horder).contDiffAt
      (hF.of_le horder).contDiffAt (fun i hi => hFA i (hi.trans hr₃₀) _)
      (fun i hi hir => hd τ H hH hH₁ j hj x hs i hi (hir.trans hr₃₀))
  · let f := fun y => (k y - n j) / w j
    have hf : ContinuousAt f x := (hk.continuous.continuousAt.sub continuousAt_const).div_const _
    have he : |f x| > 3 := by
      dsimp [f]
      rw [abs_div, abs_of_pos (hw j)]
      exact (lt_div_iff₀ (hw j)).2 (lt_of_not_ge hs)
    cases r with
    | zero =>
      simpa only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, one_mul,
        norm_iteratedFDeriv_zero, iteratedDeriv_zero] using hFA 0 (by omega) (f x)
    | succ r =>
      rcases le_abs.mp he.le with h | h
      · have hconst : (fun y => F (f y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [hf.eventually_const_lt (show (1 : ℝ) < f x by linarith only [h])] with y hy
          exact hr _ hy.le
        rw [(hconst.iteratedFDeriv ℝ (r + 1)).eq_of_nhds,
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
        exact hnonneg _
      · have hconst : (fun y => F (f y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hf.eventually_lt_const (show f x < -1 by linarith only [h])] with y hy
          exact hl _ hy.le
        rw [(hconst.iteratedFDeriv ℝ (r + 1)).eq_of_nhds,
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
        exact hnonneg _


/-- The metric can be replaced in the normalized direction with a loss
proportional to the difference of its two squared lengths. -/
theorem norm_logBand_metric_normalization_sub_le {v : Space} {r s c ε : ℝ}
    (hv : ‖v‖ ≤ 1) (hc : 0 < c) (hr : c ≤ r) (hs : c ≤ s)
    (hε : |r ^ 2 - s ^ 2| ≤ ε) :
    ‖r⁻¹ • v - s⁻¹ • v‖ ≤ ε / (2 * c ^ 3) := by
  have hr₀ := hc.trans_le hr
  have hs₀ := hc.trans_le hs
  have hε₀ := (abs_nonneg _).trans hε
  have he : r⁻¹ - s⁻¹ = (s ^ 2 - r ^ 2) / (r * s * (s + r)) := by
    field_simp
    ring
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, he, abs_div, abs_sub_comm,
    abs_of_pos (show 0 < r * s * (s + r) by positivity)]
  calc
    _ ≤ ε / (r * s * (s + r)) * 1 :=
      mul_le_mul (div_le_div_of_nonneg_right hε (by positivity)) hv (norm_nonneg _)
        (by positivity)
    _ = ε / (r * s * (s + r)) := mul_one _
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hε₀ (by positivity)
      calc
        2 * c ^ 3 = (c * c) * (c + c) := by ring
        _ ≤ r * s * (s + r) :=
          mul_le_mul (mul_le_mul hr hs hc.le hr₀.le) (add_le_add hs hr) (by positivity)
            (by positivity)

/-- Uniform Weyl errors on time slices give an error for the integrated
pairing with only an integrated energy bound. -/
theorem norm_integral_narrowWindowWeylPairing_sub_le {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Z : T → PairL²} {H : T → ℝ} {y₀ : Space}
    {q p : T → Space → Space → Mat₂} {M E : ℝ}
    (hM : 0 ≤ M) (hZ : Integrable (fun t => ‖Z t‖ ^ 2) μ)
    (hE : (∫ t, ‖Z t‖ ^ 2 ∂μ) ≤ E)
    (hq : Integrable (fun t => narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t)) μ)
    (hp : Integrable (fun t => narrowWindowWeylPairing y₀ (H t) (p t) (Z t) (Z t)) μ)
    (hbound : ∀ᵐ t ∂μ,
      ‖narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t) -
        narrowWindowWeylPairing y₀ (H t) (p t) (Z t) (Z t)‖ ≤ M * ‖Z t‖ ^ 2) :
    ‖(∫ t, narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t) ∂μ) -
      (∫ t, narrowWindowWeylPairing y₀ (H t) (p t) (Z t) (Z t) ∂μ)‖ ≤ M * E := by
  rw [← integral_sub hq hp]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t, M * ‖Z t‖ ^ 2 ∂μ := integral_mono_ae (hq.sub hp).norm (hZ.const_mul _) hbound
    _ ≤ M * E := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hE hM


/-- Both edges of every band that contributes to the low logarithmic test are
inside the range in which the reciprocal-width bound is available. -/
theorem mem_scaledNarrowWindowActive_adjacent_of_logBand_cutoff
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    {J j : ℕ} (hj : J ≤ j) {H : ℝ} (hH : 0 < H) (hH₁ : H < 1)
    {φ : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hb' : 2 * b ≤ narrowWindowB)
    (hφ : ∀ u ≥ b, φ u = 0) (hactive : φ (n j / (Real.log (1 / H) / a)) ≠ 0)
    (hgap : n (j + 1) ≤ 2 * n j) :
    j ∈ scaledNarrowWindowActive n hn ha J H ∧
      j + 1 ∈ scaledNarrowWindowActive n hn ha J H := by
  let N := Real.log (1 / H) / a
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  have hjN : n j ≤ b * N := (div_le_iff₀ hN).1
    (le_of_lt (lt_of_not_ge (fun he => hactive (hφ _ he))))
  refine ⟨mem_scaledNarrowWindowActive.mpr ⟨hj, ?_⟩,
    mem_scaledNarrowWindowActive.mpr ⟨hj.trans (Nat.le_succ _), ?_⟩⟩
  · exact hjN.trans (mul_le_mul_of_nonneg_right (by linarith only [hb, hb']) hN.le)
  · exact hgap.trans ((mul_le_mul_of_nonneg_left hjN (by norm_num)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb' hN.le))

/-- The weighted pushforward retains the intersection with the zero
logarithmic face when the logarithmic cutoff is one there. -/
theorem logBand_pushforward_zero_face_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {s z : Set X} (hz : MeasurableSet z)
    {g : X → Y} (hg : Measurable g) {φ : X → ℝ≥0}
    (hφz : ∀ x ∈ z, φ x = 1) {A : Set Y} (hA : MeasurableSet A) :
    Measure.map g (((μ.restrict s).withDensity (fun x => (φ x : ℝ≥0∞))).restrict z) A =
      (μ.restrict s) (g ⁻¹' A ∩ z) := by
  rw [Measure.map_apply hg hA, Measure.restrict_apply (hg hA),
    withDensity_apply _ ((hg hA).inter hz)]
  have hm : MeasurableSet (g ⁻¹' A ∩ z) := (hg hA).inter hz
  have he : (∫⁻ x in g ⁻¹' A ∩ z, (φ x : ℝ≥0∞) ∂μ.restrict s) =
      ∫⁻ x in g ⁻¹' A ∩ z, (1 : ℝ≥0∞) ∂μ.restrict s := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hm] with x hx
    simp only [hφz x hx.2, ENNReal.coe_one]
  rw [he, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]


/-- The extracted trace pairing can be represented by finitely many finite
measures with constant matrix coefficients. Each measure is weighted and
pushed forward under the same normalized direction map. -/
theorem tendsto_logBand_matrix_trace {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (C : I → Mat₂) {s : Set X} (hs : MeasurableSet s) {k : X → ℝ} (hk : Measurable k)
    {g : X → Y} (hg : Measurable g) {φ : X → ℝ≥0} (hφ : Measurable φ)
    (hφ₁ : ∀ x, (φ x : ℝ) ≤ 1) (Q : Y → Mat₂)
    (hQ : ∀ i, Measurable (fun y => Matrix.trace (Q y * C i)))
    (B : I → ℝ) (hQB : ∀ i y, ‖Matrix.trace (Q y * C i)‖ ≤ B i)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hw : ∀ j, 0 < w j)
    (hw₁ : ∀ᶠ j in atTop, w j ≤ 1) {F : ℝ → ℝ} (hF : Measurable F)
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1) (hl : ∀ u ≤ -1, F u = 0) :
    Tendsto (fun J => ∑ i, ∫ x,
      (if x ∈ s then (1 : ℝ) else F ((k x - n J) / w J)) •
        ((φ x : ℝ) • Matrix.trace (Q (g x) * C i)) ∂μ i) atTop
      (𝓝 (∑ i, ∫ y, Matrix.trace (Q y * C i)
        ∂Measure.map g (((μ i).restrict s).withDensity fun x => (φ x : ℝ≥0∞)))) := by
  exact tendsto_finsetSum _ fun i _ => tendsto_integral_logBand_edge hs hk hg hφ hφ₁
    (hQ i) (hQB i) hn hw hw₁ hF hF₀ hF₁ hl


/-- The frequency derivative budget can absorb an additional fixed
logarithmic power, for example that from counting the active centers. -/
theorem exists_logBand_edge_weighted_jet_le
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c A D : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (m r : ℕ) (hr : r ≤ 30) :
    ∃ C ≥ (0 : ℝ), ∀ {J H j}, 0 < H → H ≤ 1 →
      j ∈ scaledNarrowWindowActive n hn ha J H →
      (1 + Real.log (1 / H) / a) ^ m *
          ((r.factorial : ℝ) * A * (D * (1 + Real.log (1 / H) / a) / w j) ^ r) ≤
        C * H ^ (-(1 / 100 : ℝ)) := by
  obtain ⟨L, hL, hbound⟩ := narrow_log_pow_mul_inv_width_le (m + r) r (hr.trans (by omega))
    hn ha hc hw
  let P := (r.factorial : ℝ) * A * D ^ r
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨P * L, mul_nonneg hP hL.le, ?_⟩
  intro J H j hH hH₁ hj
  let W := 1 + Real.log (1 / H) / a
  calc
    _ = P * (W ^ (m + r) * (w j)⁻¹ ^ r) := by
      change W ^ m * ((r.factorial : ℝ) * A * (D * W / w j) ^ r) = _
      rw [div_eq_mul_inv, mul_pow, mul_pow, pow_add]
      dsimp only [P]
      ring
    _ ≤ P * (L * H ^ (-(1 / 100 : ℝ))) := mul_le_mul_of_nonneg_left (hbound hH hH₁ hj) hP
    _ = _ := by dsimp only [P]; ring


/-- At the zero covector the metric frequency equals the scale. The high left
edge forces every band weight and the comparison symbol to vanish there. -/
theorem logBandMatrixSymbol_zero_covector {X : Type*} {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) {J : ℕ}
    (F φ : ℝ → ℝ) (H : ℝ) (x : X) (Q : X × Space → Mat₂)
    (hH : H ≤ 1) (hw : ∀ j, 0 < w j) (hstart : ∀ j ≥ J, 1 ≤ n j - w j)
    (hl : ∀ u ≤ -1, F u = 0) :
    logBandMatrixSymbol hn ha J F φ w H H x 0 Q = 0 ∧ F ((H - n J) / w J) = 0 := by
  have hedge (j : ℕ) (hj : J ≤ j) : F ((H - n j) / w j) = 0 :=
    hl _ ((div_le_iff₀ (hw j)).2 (by linarith only [hH, hstart j hj]))
  refine ⟨?_, hedge J le_rfl⟩
  unfold logBandMatrixSymbol
  apply Finset.sum_eq_zero
  intro j hj
  have hjJ := (mem_scaledNarrowWindowActive.mp hj).1
  rw [logBandWeight, hedge j hjJ, hedge (j + 1) (hjJ.trans (Nat.le_succ _)), sub_self,
    mul_zero, zero_smul]


/-- Metric unit normalization of the scaled covector is the same as metric
unit normalization of its ordinary Euclidean direction. -/
theorem logBand_normalized_direction_eq {d : ℕ} (b : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (Real.sqrt (∑ i, ∑ j, b i j * z i * z j))⁻¹ • z =
      (Real.sqrt (∑ i, ∑ j, b i j * (ρ⁻¹ • z) i * (ρ⁻¹ • z) j))⁻¹ • (ρ⁻¹ • z) := by
  have hform :
      (∑ i, ∑ j, b i j * (ρ⁻¹ • z) i * (ρ⁻¹ • z) j) =
        ρ⁻¹ ^ 2 * ∑ i, ∑ j, b i j * z i * z j := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hform, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hρ.le),
    smul_smul, mul_inv_rev, mul_assoc, inv_inv, mul_inv_cancel₀ hρ.ne', mul_one]


/-- The supremum of the relative gap errors over all later bands tends to
zero whenever the individual nonnegative errors tend to zero. -/
theorem tendsto_logBand_gap_tail_sup {g : ℕ → ℝ} (hg₀ : ∀ j, 0 ≤ g j)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun J => sSup (g '' Ici J)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (hg.eventually_lt_const hε')
  apply eventually_atTop.2
  refine ⟨J₀, ?_⟩
  intro J hJ
  have hb : BddAbove (g '' Ici J) := ⟨ε / 2, by
    rintro _ ⟨j, hj, rfl⟩
    exact (hJ₀ j (hJ.trans hj)).le⟩
  have hmem : g J ∈ g '' Ici J := ⟨J, mem_Ici.mpr le_rfl, rfl⟩
  have hlo : 0 ≤ sSup (g '' Ici J) := (hg₀ J).trans (le_csSup hb hmem)
  have hup := csSup_le ⟨_, hmem⟩ (show ∀ x ∈ g '' Ici J, x ≤ ε / 2 by
    rintro _ ⟨j, hj, rfl⟩
    exact (hJ₀ j (hJ.trans hj)).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
  exact hup.trans_lt (by linarith only [hε])


/-- A finite band sum preserves a derivative budget when the edge jets
absorb the number of bands and the rescaled tests have bounded jets. -/
theorem norm_iteratedFDeriv_logBand_weighted_sum_le
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → E → ℝ) (U : ℕ → E → V)
    (x : E) (r : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hc : ∀ j ∈ s, |c j| ≤ 1)
    (hF : ∀ j, ContDiff ℝ r (F j)) (hU : ∀ j, ContDiff ℝ r (U j))
    (hleft : ∀ j ∈ s, ∀ i ≤ r, ‖iteratedFDeriv ℝ i (F j) x‖ ≤ A)
    (hright : ∀ j ∈ s, ∀ i ≤ r, ‖iteratedFDeriv ℝ i (F (j + 1)) x‖ ≤ A)
    (hUB : ∀ j ∈ s, ∀ i ≤ r, ‖iteratedFDeriv ℝ i (U j) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ r (fun y => ∑ j ∈ s, c j • ((F j y - F (j + 1) y) • U j y)) x‖ ≤
      s.card * ((2 : ℝ) ^ r * (2 * A) * B) := by
  have hs (j : ℕ) :
      ContDiff ℝ r (fun y => (F j y - F (j + 1) y) • U j y) :=
    ((hF j).sub (hF (j + 1))).smul (hU j)
  have hterm (j : ℕ) (hj : j ∈ s) :
      ‖iteratedFDeriv ℝ r (fun y => c j • ((F j y - F (j + 1) y) • U j y)) x‖ ≤
        (2 : ℝ) ^ r * (2 * A) * B := by
    rw [iteratedFDeriv_const_smul_apply' (hs j).contDiffAt, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hc j hj)).trans ?_
    refine (norm_iteratedFDeriv_smul_le ((hF j).sub (hF (j + 1))) (hU j) x le_rfl).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (2 * A) * B := by
        apply Finset.sum_le_sum
        intro i hi
        have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hi' : (i : ℕ∞ω) ≤ r := by exact_mod_cast hir
        have he : ‖iteratedFDeriv ℝ i (F j - F (j + 1)) x‖ ≤ 2 * A := by
          rw [iteratedFDeriv_sub_apply ((hF j).of_le hi').contDiffAt
            ((hF (j + 1)).of_le hi').contDiffAt, two_mul]
          exact (norm_sub_le _ _).trans (add_le_add (hleft j hj i hir) (hright j hj i hir))
        exact mul_le_mul (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
          (hUB j hj (r - i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
          Nat.cast_pow, Nat.cast_ofNat]
  rw [iteratedFDeriv_fun_sum_apply (fun j _ => ((hs j).const_smul (c j)).contDiffAt)]
  exact (norm_sum_le _ _).trans (by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s _ _ hterm)


/-- The logarithmic loss for the growing metric band sum includes both
transition edges, the varying number of bands, and the derivatives of the
rescaled test on each band. -/
theorem exists_logBand_metric_sum_jet_le
    {ι Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {b : ι → Y → Matrix (Fin d) (Fin d) ℝ} {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ τ i j, ContDiff ℝ 30 (fun y => b τ y i j))
    (hbB : ∀ τ i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z => b τ z i j) y‖ ≤ B)
    (hell : ∀ τ y (z : Fin d → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (J : ℕ) (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J, w j ≤ 1) (hhigh : ∀ j ≥ J, 1 ≤ n j - 3 * w j)
    (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {F φ : ℝ → ℝ} {A U₀ C₀ u₀ : ℝ} (hA : 0 ≤ A) (hU₀ : 0 ≤ U₀) (hC₀ : 0 ≤ C₀)
    (hF : ContDiff ℝ 30 F) (hFA : ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r F u‖ ≤ A)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hu₀ : 0 ≤ u₀) (hu₀' : 2 * u₀ ≤ narrowWindowB)
    (hφ : ∀ u ≥ u₀, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hcard : ∀ H, 0 < H → H < 1 → (scaledNarrowWindowActive n hn ha J H).card ≤
      C₀ * (1 + Real.log (1 / H) / a))
    (U : ι → ℕ → Y × (Fin d → ℝ) → V)
    (hU : ∀ τ j, ContDiff ℝ 30 (U τ j))
    (hUB : ∀ τ j r, r ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ r (U τ j) x‖ ≤ U₀) :
    ∃ L ≥ (0 : ℝ), ∀ τ H, 0 < H → H < 1 →
      ∀ r ≤ 30, ∀ x : Y × (Fin d → ℝ),
        ‖iteratedFDeriv ℝ r (fun y => ∑ j ∈ scaledNarrowWindowActive n hn ha J H,
          φ (n j / (Real.log (1 / H) / a)) •
            (logBandWeight F n w j (narrowGapFrequency (b τ) H y.1 y.2) • U τ j y)) x‖ ≤
          L * H ^ (-(1 / 100 : ℝ)) := by
  classical
  have hwp (j : ℕ) : 0 < w j := (mul_pos hc (Real.exp_pos _)).trans_le (hw j)
  obtain ⟨D, hD, hDjet⟩ := exists_logBand_metric_edge_jet_bound hB hκ hb hbB hell
    hn ha hwp hw₁ hhigh hA hF hFA hl hr
  have hbudget (i : Fin 31) := exists_logBand_edge_weighted_jet_le hn ha hc hA
    (zero_le_one.trans hD) hw 1 i.val (Nat.le_of_lt_succ i.isLt)
  choose C hC hCjet using hbudget
  let S := ∑ i, C i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hC i
  refine ⟨C₀ * ((2 : ℝ) ^ 30 * (2 * S) * U₀), by positivity, ?_⟩
  intro τ H hH hH₁ r hr₃₀ x
  let N := Real.log (1 / H) / a
  let W := 1 + N
  have hN : 0 ≤ N := div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁.le))) ha.le
  have hW : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one hN
  let s := (scaledNarrowWindowActive n hn ha J H).filter fun j => φ (n j / N) ≠ 0
  let edge := fun j (y : Y × (Fin d → ℝ)) => F ((narrowGapFrequency (b τ) H y.1 y.2 - n j) / w j)
  have hfreq : ContDiff ℝ 30 (fun y : Y × (Fin d → ℝ) => narrowGapFrequency (b τ) H y.1 y.2) :=
    contDiff_narrowGapFrequency hH (hb τ) fun y z => (by positivity : 0 ≤ κ * ‖z‖ ^ 2).trans (hell τ y z)
  have heSmooth (j : ℕ) : ContDiff ℝ 30 (edge j) := hF.comp ((hfreq.sub contDiff_const).div_const _)
  have heJet (j : ℕ) (hj : j ∈ scaledNarrowWindowActive n hn ha J H) (i : ℕ) (hi : i ≤ 30) :
      ‖iteratedFDeriv ℝ i (edge j) x‖ ≤ S * H ^ (-(1 / 100 : ℝ)) / W := by
    let ii : Fin 31 := ⟨i, Nat.lt_succ_of_le hi⟩
    apply (le_div_iff₀ hW).2
    rw [mul_comm _ W]
    exact (mul_le_mul_of_nonneg_left (hDjet τ H hH hH₁.le j hj x i hi) hW.le).trans
      ((by simpa only [pow_one] using hCjet ii hH hH₁.le hj :
        W * ((i.factorial : ℝ) * A * (D * W / w j) ^ i) ≤ C ii * H ^ (-(1 / 100 : ℝ))).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ ii))
          (Real.rpow_nonneg hH.le _)))
  have hactive (j : ℕ) (hj : j ∈ s) :
      j ∈ scaledNarrowWindowActive n hn ha J H ∧ j + 1 ∈ scaledNarrowWindowActive n hn ha J H := by
    obtain ⟨hm, hφj⟩ := Finset.mem_filter.mp hj
    exact mem_scaledNarrowWindowActive_adjacent_of_logBand_cutoff hn ha
      (mem_scaledNarrowWindowActive.mp hm).1 hH hH₁ hu₀ hu₀' hφ hφj
      (hgap j (mem_scaledNarrowWindowActive.mp hm).1)
  have hsCard : (s.card : ℝ) ≤ C₀ * W :=
    (by exact_mod_cast Finset.card_filter_le _ _ : (s.card : ℝ) ≤
      (scaledNarrowWindowActive n hn ha J H).card).trans (hcard H hH hH₁)
  have heq : (fun y : Y × (Fin d → ℝ) => ∑ j ∈ scaledNarrowWindowActive n hn ha J H,
      φ (n j / N) • (logBandWeight F n w j (narrowGapFrequency (b τ) H y.1 y.2) • U τ j y)) =
      fun y => ∑ j ∈ s, φ (n j / N) • ((edge j y - edge (j + 1) y) • U τ j y) := by
    funext y
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : φ (n j / N) = 0
    · simp [hj]
    · simp [hj, edge, logBandWeight]
  change ‖iteratedFDeriv ℝ r _ x‖ ≤ _
  rw [heq]
  have hcast : (r : ℕ∞ω) ≤ 30 := by exact_mod_cast hr₃₀
  refine (norm_iteratedFDeriv_logBand_weighted_sum_le s (fun j => φ (n j / N)) edge (U τ)
    x r (div_nonneg (mul_nonneg hS (Real.rpow_nonneg hH.le _)) hW.le) (fun j _ => hφ₁ _)
    (fun j => (heSmooth j).of_le hcast) (fun j => (hU τ j).of_le hcast)
    (fun j hj i hi => heJet j (hactive j hj).1 i (hi.trans hr₃₀))
    (fun j hj i hi => heJet (j + 1) (hactive j hj).2 i (hi.trans hr₃₀))
    (fun j _ i hi => hUB τ j i (hi.trans hr₃₀) x)).trans ?_
  have hp : (2 : ℝ) ^ r ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) hr₃₀
  calc
    _ ≤ (C₀ * W) * ((2 : ℝ) ^ 30 * (2 * (S * H ^ (-(1 / 100 : ℝ)) / W)) * U₀) := by
      apply mul_le_mul hsCard _ (by positivity) (mul_nonneg hC₀ hW.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) hU₀
    _ = _ := by field_simp [hW.ne']


/-- Uniform center separation bounds the number of active bands by a linear
function of the logarithmic window. -/
theorem card_scaledNarrowWindowActive_le_of_separated
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {J : ℕ} (hnJ : 0 ≤ n J) (hsep : ∀ j ≥ J, c ≤ n (j + 1) - n j)
    {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) :
    (scaledNarrowWindowActive n hn ha J H).card ≤
      (2 + narrowWindowB / c) * (1 + Real.log (1 / H) / a) := by
  let N := Real.log (1 / H) / a
  let V := narrowWindowB / c
  have hN : 0 ≤ N := div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa))) ha.le
  have hV : 0 ≤ V := div_nonneg (by norm_num [narrowWindowB]) hc.le
  have hlin (m : ℕ) : c * (m : ℝ) ≤ n (J + m) := by
    induction m with
    | zero => simpa only [Nat.cast_zero, mul_zero, add_zero] using hnJ
    | succ m ih =>
      have hs := hsep (J + m) (Nat.le_add_right _ _)
      rw [Nat.cast_succ, mul_add, mul_one, ← Nat.add_assoc]
      linarith only [hs, ih]
  let K := ⌈V * N⌉₊
  have hsub : scaledNarrowWindowActive n hn ha J H ⊆ Finset.Ico J (J + K + 1) := by
    intro j hj
    obtain ⟨hjJ, hjN⟩ := mem_scaledNarrowWindowActive.mp hj
    have hjlin := hlin (j - J)
    rw [Nat.add_sub_of_le hjJ] at hjlin
    have hjbound : ((j - J : ℕ) : ℝ) ≤ V * N := by
      rw [show V * N = narrowWindowB * N / c by dsimp [V]; ring]
      exact (le_div_iff₀' hc).2 (hjlin.trans hjN)
    have hjK : j - J ≤ K := by exact_mod_cast hjbound.trans (Nat.le_ceil _)
    exact Finset.mem_Ico.mpr ⟨hjJ, by omega⟩
  have hcard : (scaledNarrowWindowActive n hn ha J H).card ≤ K + 1 := by
    simpa only [Nat.card_Ico, show J + K + 1 - J = K + 1 by omega] using Finset.card_le_card hsub
  calc
    _ ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ V * N + 2 := by
      have hK := (Nat.ceil_lt_add_one (mul_nonneg hV hN)).le
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hK]
    _ ≤ (2 + V) * (1 + N) := by nlinarith only [hV, hN]


/-- The extracted matrix measure is a finite sum of the polarization measures
against their constant matrix coefficients. -/
theorem weylMatrixMeasure_eq_sum_polarization {X : Type*} [MeasurableSpace X]
    (μ : Fin 4 → Measure X) (s : Set X) :
    weylMatrixMeasure μ s =
      ∑ i : Fin 4, (μ i).real s • weylPolarizationMatrix (Pi.single i 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [weylMatrixMeasure, weylPolarizationMatrix, Fin.sum_univ_succ,
      Matrix.sum_apply, Pi.single_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

/-- Pushforward and weighting preserve the polarization representation of the
extracted matrix measure, with the weight applied after restriction to the
infinite-frequency face. -/
theorem weylMatrixMeasure_logBand_pushforward_apply {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin 4 → Measure X) (s : Set X) {g : X → Y} (hg : Measurable g)
    {φ : X → ℝ≥0} {A : Set Y} (hA : MeasurableSet A) :
    weylMatrixMeasure
      (fun j => Measure.map g (((μ j).restrict s).withDensity fun x => (φ x : ℝ≥0∞))) A =
      weylPolarizationMatrix (fun j =>
        (((μ j).restrict s).withDensity fun x => (φ x : ℝ≥0∞)).real (g ⁻¹' A)) := by
  rw [weylMatrixMeasure]
  simp only [measureReal_def, Measure.map_apply hg hA]

/-- On the zero logarithmic face the pushed matrix measure carries the
original restricted mass under the normalized direction map. -/
theorem weylMatrixMeasure_logBand_pushforward_zero_face_apply {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin 4 → Measure X) (s : Set X) {z : Set X} (hz : MeasurableSet z)
    {g : X → Y} (hg : Measurable g) {φ : X → ℝ≥0}
    (hφz : ∀ x ∈ z, φ x = 1) {A : Set Y} (hA : MeasurableSet A) :
    weylMatrixMeasure
      (fun j => Measure.map g ((((μ j).restrict s).withDensity fun x => (φ x : ℝ≥0∞)).restrict z)) A =
      weylMatrixMeasure μ ((g ⁻¹' A ∩ z) ∩ s) := by
  simp only [weylMatrixMeasure, measureReal_def, logBand_pushforward_zero_face_apply hz hg hφz hA,
    Measure.restrict_apply ((hg hA).inter hz)]


/-- The fixed-edge comparison test on compactified frequencies. The limiting
metric acts on the direction argument and the two compact coordinates carry
the edge and the logarithmic cutoff. -/
@[expose] noncomputable def logBandFixedCompactTest {P : Type*}
    (Blim : P × Space → Space →L[ℝ] Space) (F φ : ℝ → ℝ) (n w : ℝ)
    (Q : P × Space × Space → ℂ) (x : P × Space × Space × (ℝ × ℝ)) : ℂ :=
  let (p, y, d, u, l) := x
  let edge := if u < 1 then F ((u / (1 - u) - n) / w) else 1
  let cutoff := if l < 1 then φ (l / (1 - l)) else 0
  ((edge * cutoff : ℝ) : ℂ) * Q (p, y, (Real.sqrt (inner ℝ d (Blim (p, y) d)))⁻¹ • d)

/-- Evaluation at finite compactified coordinates recovers the physical
edge and logarithmic cutoff. The metric in the frequency is the actual one. -/
theorem compactWeylTestWithDirection_logBandFixedCompactTest {P : Type*}
    (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℂ)
    (F φ : ℝ → ℝ) (n w : ℝ) (Q : P × Space × Space → ℂ)
    (p : P) {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N) (ξ y : Space) :
    let k := H * Real.sqrt (1 + inner ℝ ξ (B (p, y) ξ))
    let d := ‖ξ‖⁻¹ • ξ
    compactWeylTestWithDirection B χ ρ (logBandFixedCompactTest Blim F φ n w Q) p H N ξ y =
      ρ ξ * (χ y * ((F ((k - n) / w) * φ (k / N) : ℝ) : ℂ) *
        Q (p, y, (Real.sqrt (inner ℝ d (Blim (p, y) d)))⁻¹ • d)) := by
  intro k d
  have hk : 0 ≤ k := mul_nonneg hH (Real.sqrt_nonneg _)
  have hl : 0 ≤ k / N := div_nonneg hk hN.le
  have hcoord (a : ℝ) (ha : 0 ≤ a) :
      a / (1 + a) < 1 ∧ (a / (1 + a)) / (1 - a / (1 + a)) = a := by
    have hd : 0 < 1 + a := by positivity
    refine ⟨(div_lt_one hd).2 (by linarith only), ?_⟩
    rw [show 1 - a / (1 + a) = 1 / (1 + a) by field_simp; ring]
    field_simp
  obtain ⟨h₁, he₁⟩ := hcoord k hk
  obtain ⟨h₂, he₂⟩ := hcoord (k / N) hl
  change ρ ξ * (χ y * logBandFixedCompactTest Blim F φ n w Q
    (p, y, d, twoScaleCoordinates k N)) = _
  simp only [logBandFixedCompactTest, twoScaleCoordinates, ite_eq_left h₁, ite_eq_left h₂,
    he₁, he₂, mul_assoc]

end NLW
