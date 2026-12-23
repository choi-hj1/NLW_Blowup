module

public import NLW.Acoustic.JoinedLinearLineMulti
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages in the angles and in space

Proposition 5.3(ii). A function of the angles and of space is averaged with a smooth kernel of small
support in all variables. The average of a locally integrable function is smooth, also in the
directions transverse to the time. The averages of a continuous function keep the bounds of the
derivatives along `∂_τ` and in space: this is proved with difference quotients along the four
physical directions, so that no measurability or continuity of the directional derivatives in the
transverse variable is used.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Convolution ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

local instance joinedLinearLineAverage_isAddHaar₀ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)

local instance joinedLinearLineAverage_isAddHaar : (volume : Measure Cell).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure (ℝ × ℝ)).prod (volume : Measure Space)).IsAddHaarMeasure)

local instance joinedLinearLineAverage_isNeg : (volume : Measure Cell).IsNegInvariant :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular _

/-- A smooth averaging kernel in the angles and in space with support in the ball of radius `r`. -/
structure LineKernel (K : Cell → ℝ) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K
  nonneg : ∀ w, 0 ≤ K w
  support : ∀ w, r ≤ ‖w‖ → K w = 0
  integral : ∫ w, K w = 1

theorem exists_lineKernel {r : ℝ} (hr : 0 < r) : ∃ K : Cell → ℝ, LineKernel K r := by
  let φ : ContDiffBump (0 : Cell) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hpos : 0 < ∫ w, φ w := by
    refine (integral_pos_iff_support_of_nonneg (fun w => φ.nonneg)
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)).2 ?_
    rw [φ.support_eq]
    exact Metric.measure_ball_pos _ _ hr
  refine ⟨fun w => (∫ w, φ w)⁻¹ * φ w, contDiff_const.mul φ.contDiff,
    fun w => mul_nonneg (inv_nonneg.2 hpos.le) φ.nonneg, fun w hw => ?_, ?_⟩
  · refine mul_eq_zero_of_right _ (φ.zero_of_le_dist ?_)
    rwa [dist_zero_right]
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

namespace LineKernel

variable {K : Cell → ℝ} {r : ℝ} (hK : LineKernel K r)

include hK

theorem hasCompactSupport : HasCompactSupport K :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Cell) r) fun w hw =>
    hK.support w (not_le.1 fun h => hw (mem_closedBall_zero_iff.2 h)).le

theorem integrable : Integrable K :=
  hK.smooth.continuous.integrable_of_hasCompactSupport hK.hasCompactSupport

end LineKernel

/-- The average of a function with a kernel. -/
@[expose] noncomputable def lineAverage (K F : Cell → ℝ) (y : Cell) : ℝ := ∫ w, K w * F (y - w)

variable {K : Cell → ℝ} {r : ℝ}

/-- The average of a locally integrable function is smooth. -/
theorem LineKernel.contDiff_average (hK : LineKernel K r) {F : Cell → ℝ}
    (hF : LocallyIntegrable F volume) : ContDiff ℝ ∞ (lineAverage K F) :=
  hK.hasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hK.smooth hF

/-- The average of a function whose values near a point are close to the value at the point. -/
theorem LineKernel.abs_average_sub_le (hK : LineKernel K r) {F : Cell → ℝ} (hF : Continuous F)
    {y : Cell} {δ : ℝ} (h : ∀ w : Cell, ‖w‖ ≤ r → |F (y - w) - F y| ≤ δ) :
    |lineAverage K F y - F y| ≤ δ := by
  have h₁ : Continuous fun w => F (y - w) := hF.comp (continuous_const.sub continuous_id)
  have hi : Integrable fun w => K w * F (y - w) :=
    (hK.smooth.continuous.mul h₁).integrable_of_hasCompactSupport hK.hasCompactSupport.mul_right
  have h₂ : lineAverage K F y - F y = ∫ w, K w * (F (y - w) - F y) := by
    simp only [mul_sub]
    rw [integral_sub hi (hK.integrable.mul_const _), integral_mul_const, hK.integral, one_mul]
    rfl
  rw [h₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hK.integrable.mul_const δ)
    (Eventually.of_forall fun w => ?_)).trans_eq (by rw [integral_mul_const, hK.integral, one_mul])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg w)]
  rcases le_or_gt ‖w‖ r with hw | hw
  · exact mul_le_mul_of_nonneg_left (h w hw) (hK.nonneg w)
  · rw [hK.support w hw.le, zero_mul, zero_mul]

section Quotients

variable (q : JoinedParams)

/-- All difference quotients of order `n` in the four physical directions are bounded by `M`. -/
@[expose] def LineQuotients (M : ℝ) : ℕ → (Cell → ℝ) → Prop
  | 0, G => ∀ y, |G y| ≤ M
  | n + 1, G => ∀ (i : Fin 4) (h : ℝ), h ≠ 0 →
      LineQuotients M n fun y => h⁻¹ * (G (y + h • q.lineStep i) - G y)

variable {q} {M : ℝ}

/-- The bound of the difference quotients is preserved by averages. -/
theorem LineQuotients.average (hK : LineKernel K r) {n : ℕ} {F : Cell → ℝ} (hF : Continuous F)
    (h : LineQuotients q M n F) : LineQuotients q M n (lineAverage K F) := by
  have hi {F : Cell → ℝ} (hF : Continuous F) (y : Cell) : Integrable fun w => K w * F (y - w) :=
    (hK.smooth.continuous.mul (hF.comp (continuous_const.sub
      continuous_id))).integrable_of_hasCompactSupport hK.hasCompactSupport.mul_right
  induction n generalizing F with
  | zero =>
    intro y
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hK.integrable.mul_const M)
      (Eventually.of_forall fun w => ?_)).trans_eq (by rw [integral_mul_const, hK.integral, one_mul])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg w)]
    exact mul_le_mul_of_nonneg_left (h _) (hK.nonneg w)
  | succ n ih =>
    intro i t ht
    have hF' : Continuous fun y => t⁻¹ * (F (y + t • q.lineStep i) - F y) :=
      continuous_const.mul ((hF.comp (continuous_id.add continuous_const)).sub hF)
    have h₁ := ih hF' (h i t ht)
    have h₂ : lineAverage K (fun y => t⁻¹ * (F (y + t • q.lineStep i) - F y)) =
        fun y => t⁻¹ * (lineAverage K F (y + t • q.lineStep i) - lineAverage K F y) := by
      funext y
      unfold lineAverage
      rw [← integral_sub (hi hF _) (hi hF _), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      change K w * (t⁻¹ * (F (y - w + t • q.lineStep i) - F (y - w))) =
        t⁻¹ * (K w * F (y + t • q.lineStep i - w) - K w * F (y - w))
      rw [add_sub_right_comm]
      ring
    rwa [h₂] at h₁

/-- The bound of the difference quotients is preserved by pointwise limits. -/
theorem LineQuotients.of_tendsto {n : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Cell → ℝ}
    {G : Cell → ℝ} (hlim : ∀ y, Tendsto (fun j => F j y) l (𝓝 (G y)))
    (h : ∀ᶠ j in l, LineQuotients q M n (F j)) : LineQuotients q M n G := by
  induction n generalizing F G with
  | zero =>
    intro y
    exact le_of_tendsto (hlim y).abs (h.mono fun j hj => hj y)
  | succ n ih =>
    intro i t ht
    exact ih (fun y => ((hlim _).sub (hlim y)).const_mul t⁻¹) (h.mono fun j hj => hj i t ht)

/-- The words of a smooth function are bounded by its difference quotients. -/
theorem LineQuotients.word_le {G : Ball} (b : List (Fin 4))
    (h : LineQuotients q M b.length (G : Cell → ℝ)) (y : Cell) :
    |(derivationWord q.linePhys b G : Cell → ℝ) y| ≤ M := by
  induction b using List.reverseRecOn generalizing G with
  | nil => exact h y
  | append_singleton b i ih =>
    rw [derivationWord_append]
    refine ih (G := q.linePhys i G) ?_
    rw [List.length_append, List.length_singleton] at h
    refine LineQuotients.of_tendsto (l := 𝓝[≠] (0 : ℝ))
      (F := fun t y => t⁻¹ * ((G : Cell → ℝ) (y + t • q.lineStep i) - (G : Cell → ℝ) y)) (fun y => ?_)
        (eventually_mem_nhdsWithin.mono fun t ht => h i t ht)
    have hd := hasDerivAt_lineStep q G i y 0
    rw [zero_smul, add_zero] at hd
    have hs := hd.tendsto_slope_zero
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hs

/-- A function which along every orbit of the time direction and in space is of class `C^n` with
derivatives of order `n` at most `M` has difference quotients of order `n` at most `M`. -/
theorem lineQuotients_of_contDiff {n : ℕ} {F : Cell → ℝ}
    (hF : ∀ Θ : ℝ × ℝ, ContDiff ℝ n fun w : ST => F (Θ + w.1 • q.ε⁻¹ • q.Ω, w.2))
    (hM : ∀ (Θ : ℝ × ℝ) (w : ST),
      ‖iteratedFDeriv ℝ n (fun w : ST => F (Θ + w.1 • q.ε⁻¹ • q.Ω, w.2)) w‖ ≤ M) :
    LineQuotients q M n F := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  induction n generalizing F with
  | zero =>
    intro y
    have h := hM y.1 (0, y.2)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    simpa only [zero_smul, add_zero] using h
  | succ n ih =>
    intro i t ht
    let d : ST := spacetimeBasisDirection i
    have hd : ‖d‖ ≤ 1 := by
      have h : d = spacetimeBasisDirection i := rfl
      rw [h]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [spacetimeBasisDirection_zero, Prod.norm_def]
        simp
      · rw [spacetimeBasisDirection_succ, Prod.norm_def]
        simp
    have hshift (Θ : ℝ × ℝ) (w : ST) :
        F ((Θ + w.1 • q.ε⁻¹ • q.Ω, w.2) + t • q.lineStep i) =
          F (Θ + (w + t • d).1 • q.ε⁻¹ • q.Ω, (w + t • d).2) := by
      refine congrArg F (Prod.ext ?_ rfl)
      change Θ + w.1 • q.ε⁻¹ • q.Ω + t • d.1 • q.ε⁻¹ • q.Ω = Θ + (w.1 + t * d.1) • q.ε⁻¹ • q.Ω
      rw [add_smul, mul_smul, add_assoc]
    have hn (Θ : ℝ × ℝ) : ContDiff ℝ n fun w : ST => F (Θ + w.1 • q.ε⁻¹ • q.Ω, w.2) :=
      (hF Θ).of_le (by exact_mod_cast Nat.le_succ n)
    refine ih (fun Θ => ?_) (fun Θ w => ?_)
    · simp only [hshift]
      exact contDiff_const.mul (((hn Θ).comp (contDiff_id.add contDiff_const)).sub (hn Θ))
    · simp only [hshift]
      let f : ST → ℝ := fun w => F (Θ + w.1 • q.ε⁻¹ • q.Ω, w.2)
      change ‖iteratedFDeriv ℝ n (fun w => t⁻¹ • (f (w + t • d) - f w)) w‖ ≤ M
      have hf : ContDiff ℝ n f := hn Θ
      have hf' : ContDiff ℝ n fun w => f (w + t • d) := hf.comp (contDiff_id.add contDiff_const)
      have h₁ : iteratedFDeriv ℝ n (fun w => t⁻¹ • (f (w + t • d) - f w)) w =
          t⁻¹ • (iteratedFDeriv ℝ n f (w + t • d) - iteratedFDeriv ℝ n f w) := by
        have h₂ := iteratedFDeriv_sub_apply (x := w) hf'.contDiffAt hf.contDiffAt
        rw [iteratedFDeriv_comp_add_right] at h₂
        exact (iteratedFDeriv_const_smul_apply' (hf'.sub hf).contDiffAt).trans
          (congrArg (t⁻¹ • ·) h₂)
      have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
        (hF Θ).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
      have h₂ := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := M)
        (fun w _ => hdiff w) (fun w _ => by
          rw [norm_fderiv_iteratedFDeriv]
          exact hM Θ w) (mem_univ w) (mem_univ (w + t • d))
      rw [add_sub_cancel_left, norm_smul] at h₂
      rw [h₁, norm_smul, norm_inv]
      have h₃ : M * (‖t‖ * ‖d‖) ≤ ‖t‖ * M := by
        rw [mul_comm M, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hM₀ hd) (norm_nonneg _)
      rw [inv_mul_le_iff₀ (norm_pos_iff.2 ht)]
      exact h₂.trans h₃

end Quotients

end NLW
