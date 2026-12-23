module

public import NLW.Acoustic.VanishCloseLowActualPositionLimit

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The length of a direction in the frozen metric

Step 4 of the proof of Lemma 8.11. If the metrics of the members approach the frozen metric, then at
high frequencies and late in the sequence the symbol `λ / ⟨ξ⟩` is close to the length `⟨d, B d⟩ ^ (1
/ 2)` of the direction `d` in the frozen metric.

* `eventually_lowActual_length_small`: the comparison with a smooth approximation of the length.
* `abs_integral_vanishCloseLowTest_length_le`: the integrals against the approximation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

private theorem sqrt_le_sqrt_add {a b E : ℝ} (hb : 0 ≤ b) (hE : 0 ≤ E) (h : a ≤ b + E ^ 2) :
    √a ≤ √b + E := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg b) hE, h.trans ?_⟩
  have h₁ := Real.sq_sqrt hb
  have h₂ := mul_nonneg (Real.sqrt_nonneg b) hE
  linarith only [h₁, h₂, add_sq (√b) E]

variable {outer c D κ : ℝ} {ho : 0 < outer} {f G : Ray → ℝ} {B : Metric₃}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {A : ℕ → ℝ → Space → Mat} {H : ℕ → ℝ → ℝ}

private theorem ratio_eq (M : ℝ → Space → Mat) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualRatio M t y ξ =
      ((√((J ξ)⁻¹ ^ 2 + ⟪(J ξ)⁻¹ • ξ, M t y ((J ξ)⁻¹ • ξ)⟫_ℝ) : ℝ) : ℂ) := by
  have h₂ : vanishCloseLowActualRatio M t y ξ =
      (((J ξ)⁻¹ * √(1 + ⟪ξ, M t y ξ⟫_ℝ) : ℝ) : ℂ) :=
    (mul_comm _ _).trans (Complex.ofReal_mul _ _).symm
  have hJ : 0 ≤ (J ξ)⁻¹ := inv_nonneg.2 (japaneseBracket_pos ξ).le
  rw [h₂, map_smul, real_inner_smul_left, real_inner_smul_right]
  refine congrArg _ ?_
  rw [← Real.sqrt_sq hJ, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ]
  exact congrArg _ (by ring)

/-- At high frequencies the symbol of a test, multiplied by `λ / ⟨ξ⟩`, is close to the symbol of the
product of the test and an approximation `G` of the length of the direction in the metric. -/
theorem eventually_lowActual_length_small (hc : 0 < c) (hκ : 0 < κ)
    (hE : ∀ k t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A k t y v⟫_ℝ)
    (hEll : ∀ q ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (q, y) v⟫_ℝ)
    (hph : ∀ k t, phase k t ∈ weylPhaseTorus)
    (hA : VanishCloseLowActualMetric outer c D B phase A) {F e : ℝ} (hF : ∀ x, |f x| ≤ F)
    (he : 0 < e) (hG : ∀ x, |G x - √(vanishCloseLowRayQuad B x)| ≤ e) :
    ∀ᶠ k in atTop, ∀ t > 0, ∀ y ξ, e⁻¹ + 1 ≤ ‖ξ‖ →
      ‖vanishCloseLowActualRatio (A k) t y ξ *
          vanishCloseLowAngleSymbol ho (fun x ↦ f x.2) (phase k) (A k) (H k) (fun _ ↦ 0) t y ξ +
        -1 * vanishCloseLowAngleSymbol ho (fun x ↦ f x.2 * G x.2) (phase k) (A k) (H k)
          (fun _ ↦ 0) t y ξ‖ ≤ F * (3 * e) := by
  filter_upwards [hA.close 0 (Nat.zero_le _) (e ^ 2) (by positivity)] with k hk t ht y ξ hξ
  have hF₀ : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  obtain ⟨-, -, hχK, hχ₁, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  set d : Space := (J ξ)⁻¹ • ξ with hd
  set r : Ray := vanishCloseLowRayPoint (phase k t) y d
    ((2 * Real.pi)⁻¹ * (H k t * vanishCloseLowActualRoot (A k t y) ξ)) with hr
  set χ : ℝ := graphSourceCutoff ho (lt_add_one outer) y with hχ
  have h₁ : vanishCloseLowAngleSymbol ho (fun x ↦ f x.2) (phase k) (A k) (H k) (fun _ ↦ 0) t y ξ =
      ((χ * f r : ℝ) : ℂ) := rfl
  have h₂ : vanishCloseLowAngleSymbol ho (fun x ↦ f x.2 * G x.2) (phase k) (A k) (H k)
      (fun _ ↦ 0) t y ξ = ((χ * (f r * G r) : ℝ) : ℂ) := rfl
  rw [h₁, h₂, ratio_eq, ← hd]
  set q₁ := (J ξ)⁻¹ ^ 2 + ⟪d, A k t y d⟫_ℝ with hq₁
  have h₃ : ((√q₁ : ℝ) : ℂ) * ((χ * f r : ℝ) : ℂ) + -1 * ((χ * (f r * G r) : ℝ) : ℂ) =
      ((χ * (f r * (√q₁ - G r)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h₃, Complex.norm_real, Real.norm_eq_abs]
  by_cases hy : y ∈ closedBall (0 : Space) (outer + 1)
  swap
  · have h : χ = 0 := image_eq_zero_of_notMem_tsupport
      (f := graphSourceCutoff ho (lt_add_one outer)) fun h ↦ hy (ball_subset_closedBall (hχK h))
    rw [h, zero_mul, abs_zero]
    positivity
  have hJ₁ : 1 ≤ J ξ := one_le_japaneseBracket ξ
  have hξJ : ‖ξ‖ ≤ J ξ := norm_le_japaneseBracket ξ
  have hJ : (J ξ)⁻¹ ≤ e := by
    refine inv_le_of_inv_le₀ he ?_
    linarith only [hξ, hξJ]
  have hJ₂ : (J ξ)⁻¹ ^ 2 ≤ e ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 (zero_le_one.trans hJ₁)) hJ 2
  have hd₁ : ‖d‖ ≤ 1 := by
    rw [hd, norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans hJ₁),
      inv_mul_le_iff₀ (zero_lt_one.trans_le hJ₁), mul_one]
    exact hξJ
  set q₂ := ⟪d, B (phase k t, y) d⟫_ℝ with hq₂
  have hAB : |⟪d, A k t y d⟫_ℝ - q₂| ≤ e ^ 2 := by
    have h : ‖A k t y - B (phase k t, y)‖ ≤ e ^ 2 :=
      norm_sub_le_of_iteratedFDeriv_zero (hk t ht.le y hy)
    have h₄ : ⟪d, A k t y d⟫_ℝ - q₂ = ⟪d, (A k t y - B (phase k t, y)) d⟫_ℝ :=
      (inner_sub_right _ _ _).symm
    rw [h₄]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans
      ((ContinuousLinearMap.le_of_opNorm_le_of_le _ h hd₁).trans_eq (mul_one _)))
  have hq₁₀ : 0 ≤ q₁ := add_nonneg (sq_nonneg _)
    ((by positivity : 0 ≤ κ * ‖d‖ ^ 2).trans (hE k t y d))
  have hq₂₀ : 0 ≤ q₂ := (by positivity : 0 ≤ c * ‖d‖ ^ 2).trans (hEll _ (hph k t) y d)
  have h₅ := abs_le.1 hAB
  have h₇ : 0 ≤ (J ξ)⁻¹ ^ 2 := by positivity
  have he₂ : 0 ≤ e ^ 2 := by positivity
  have h₈ := sqrt_le_sqrt_add hq₂₀ (E := 2 * e) (by positivity)
    (show q₁ ≤ q₂ + (2 * e) ^ 2 by
      rw [hq₁]
      linarith only [h₅.2, hJ₂, he₂, mul_pow 2 e 2])
  have h₉ := sqrt_le_sqrt_add hq₁₀ (E := 2 * e) (by positivity)
    (show q₂ ≤ q₁ + (2 * e) ^ 2 by
      rw [hq₁]
      linarith only [h₅.1, h₇, he₂, mul_pow 2 e 2])
  have hGr : |G r - √q₂| ≤ e := by
    have h := hG r
    rwa [hr, vanishCloseLowRayQuad_point, ← hr] at h
  have h₄ : |√q₁ - G r| ≤ 3 * e := by
    have h₆ := abs_le.1 hGr
    exact abs_le.2 ⟨by linarith only [h₉, h₆.2], by linarith only [h₈, h₆.1]⟩
  rw [abs_mul, abs_mul]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans
    (mul_le_mul (hF r) h₄ (abs_nonneg _) hF₀)
  rw [abs_of_nonneg (hχ₁ y).1]
  exact (hχ₁ y).2

/-- The integral against the approximation of the length. -/
theorem abs_integral_vanishCloseLowTest_length_le {F e : ℝ} (hf : ContDiff ℝ ∞ f)
    (hG : ContDiff ℝ ∞ G) (hB : Continuous B) (hF : ∀ x, |f x| ≤ F)
    (hGe : ∀ x, |G x - √(vanishCloseLowRayQuad B x)| ≤ e) (μ : Measure (Carrier outer))
    [IsFiniteMeasure μ] :
    |(∫ x : Carrier outer, vanishCloseLowTest (fun r ↦ f r * G r) x ∂μ) -
      ∫ x : Carrier outer, vanishCloseLowTest f x *
        √⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂μ| ≤ F * e * μ.real univ := by
  have hint {u : (Carrier outer) → ℝ} (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc₁ : Continuous fun x : Carrier outer ↦ vanishCloseLowTest (fun r ↦ f r * G r) x :=
    (contDiff_vanishCloseLowTest (hf.mul hG)).continuous.comp continuous_subtypeVal
  have hd : Continuous fun x : WeylTestAmbient ↦ x.2.2.1 := by fun_prop
  have hp : Continuous fun x : WeylTestAmbient ↦ (x.1, x.2.1) := by fun_prop
  have hc₂ : Continuous fun x : Carrier outer ↦ vanishCloseLowTest f x *
      √⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ :=
    ((contDiff_vanishCloseLowTest hf).continuous.mul
      (hd.inner ((hB.comp hp).clm_apply hd)).sqrt).comp continuous_subtypeVal
  have hF₀ : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have htest (x : WeylTestAmbient) : |vanishCloseLowTest f x| ≤ F := by
    rw [vanishCloseLowTest, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hF _)
  rw [← integral_sub (hint hc₁) (hint hc₂), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (.of_forall fun x ↦ ?_)
  rw [vanishCloseLowTest_mul, ← mul_sub, Real.norm_eq_abs, abs_mul]
  have h := hGe (vanishCloseLowRayPoint x.val.1 x.val.2.1 x.val.2.2.1
    (graphJoinCompactMagnitude x.val))
  rw [vanishCloseLowRayQuad_point] at h
  exact mul_le_mul (htest _) h (abs_nonneg _) hF₀

end NLW
