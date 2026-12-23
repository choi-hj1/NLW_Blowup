module

public import NLW.Radial.SmallProductBallAveraged
public import NLW.Radial.JoinedLinearDefsAverage
import all NLW.Radial.JoinedLinearDefsKernel
import NLW.Radial.HyperbolicWeightedRegularization
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The average of the ball as a kernel average

Lemma B.1(iv). The average `Π_τ` on the ball is the composition of the averages in the two torus
variables with the average over the hyperbolic ball of radius `arsinh τ`. Each of the three is a
kernel average whose law is invariant under the rotations. The kernel of the last one is symmetric
with respect to the hyperbolic volume, since the density depends only on the distance and the boosts
preserve the volume. Hence `Π_τ` is bounded in the weighted norms of all orders, uniformly for `|τ|
≤ 1`, including `τ = 0`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

private theorem dist_eq (x y : Space) :
    hyperbolicChartDist x y = Real.arsinh ‖joinedHyperboloidBoost x y‖ := rfl

section Torus

/-- The average in a torus variable is a kernel average. -/
theorem smallBallKernel_torus (e : ℝ × ℝ) (τ : ℝ) : SmallBallKernel joinedKernelMeasure
    (fun k : Icc (-1 : ℝ) 1 => (τ * (k : ℝ)) • e) (fun _ => (0 : Space)) 0 where
  continuous_torus := by fun_prop
  continuous_space := continuous_const
  near _ := (hyperbolicChartDist_self 0).le
  rotation R φ _ := by simp only [map_zero]
  schur r H _ := by
    have h (x : Space) : joinedHyperboloidBoost 0 (-x) = x := seedLocal_boost_pole x
    simp only [h, lintegral_const, measure_univ, mul_one, add_zero, le_refl]

theorem smallKernelAverage_torus (e : ℝ × ℝ) (τ : ℝ) : SmallKernelAverage joinedKernelMeasure
    (fun k : Icc (-1 : ℝ) 1 => (τ * (k : ℝ)) • e) (fun _ => (0 : Space))
      (joinedSmoothAverage ((e, 0) : Cell) τ) := fun g z => by
  rw [joinedSmoothAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => congrArg (g : Cell → ℝ) ?_)
  rw [seedLocal_boost_pole]
  refine Prod.ext rfl ?_
  change z.2 + (τ * (k : ℝ)) • (0 : Space) = z.2
  rw [smul_zero, add_zero]

end Torus

section Boost

/-- Integration of a nonnegative function against the kernel measure. -/
private theorem lintegral_kernel {g : Space → ℝ≥0∞} :
    ∫⁻ w : closedBall (0 : Space) 1, g w ∂joinedLinearKernel =
      ∫⁻ w : Space, ENNReal.ofReal (joinedLinearDensity w) * g w := by
  have hm : Measurable fun w : closedBall (0 : Space) 1 => ENNReal.ofReal (joinedLinearDensity w) :=
    (contDiff_joinedLinearDensity.continuous.measurable.comp measurable_subtypeVal).ennreal_ofReal
  rw [joinedLinearKernel, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_closedBall
    fun w => ENNReal.ofReal (joinedLinearDensity w) * g w, ← lintegral_indicator
      measurableSet_closedBall]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ closedBall (0 : Space) 1
  · rw [indicator_of_mem hw]
  · rw [indicator_of_notMem hw, joinedLinearDensity_eq_zero hw, ENNReal.ofReal_zero, zero_mul]

variable {τ : ℝ}

/-- The density of the kernel with respect to the hyperbolic volume. -/
private noncomputable def boostDensity (τ : ℝ) (y : Space) : ℝ≥0∞ :=
  ENNReal.ofReal |(τ ^ 3)⁻¹| * (ENNReal.ofReal (joinedLinearDensity (τ⁻¹ • y)) *
    ENNReal.ofReal (joinedHyperboloidTime y))

private theorem continuous_time : Continuous joinedHyperboloidTime := by
  unfold joinedHyperboloidTime
  fun_prop

private theorem measurable_scaled (τ : ℝ) :
    Measurable fun y : Space => ENNReal.ofReal (joinedLinearDensity (τ⁻¹ • y)) := by
  have h : Continuous fun y : Space => τ⁻¹ • y := continuous_const_smul _
  exact (contDiff_joinedLinearDensity.continuous.comp h).measurable.ennreal_ofReal

private theorem measurable_boostDensity (τ : ℝ) : Measurable (boostDensity τ) := by
  have h := (measurable_scaled τ).mul continuous_time.measurable.ennreal_ofReal
  exact h.const_mul (ENNReal.ofReal |(τ ^ 3)⁻¹|)

private theorem boostDensity_eq_zero (hτ : τ ≠ 0) {y : Space} (hy : |τ| < Real.arsinh ‖y‖) :
    boostDensity τ y = 0 := by
  have h₀ : 0 < |τ| := abs_pos.2 hτ
  have h : τ⁻¹ • y ∉ closedBall (0 : Space) 1 := by
    rw [mem_closedBall_zero_iff, not_le, norm_smul, norm_inv, Real.norm_eq_abs,
      lt_inv_mul_iff₀ h₀, mul_one]
    have h₁ := Real.sinh_lt_sinh.2 hy
    rw [Real.sinh_arsinh] at h₁
    exact (Real.self_le_sinh_iff.2 h₀.le).trans_lt h₁
  rw [boostDensity, joinedLinearDensity_eq_zero h, ENNReal.ofReal_zero, zero_mul, mul_zero]

private theorem boostDensity_congr (τ : ℝ) {y y' : Space} (h : ‖y‖ = ‖y'‖) :
    boostDensity τ y = boostDensity τ y' := by
  simp only [boostDensity, joinedLinearDensity, joinedHyperboloidTime, norm_smul, h]

private theorem lintegral_kernel_smul (hτ : τ ≠ 0) {g : Space → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w : closedBall (0 : Space) 1, g (τ • (w : Space)) ∂joinedLinearKernel =
      ∫⁻ y, boostDensity τ y * g y ∂hyperbolicChartVolume := by
  let G : Space → ℝ≥0∞ := fun y => ENNReal.ofReal (joinedLinearDensity (τ⁻¹ • y)) * g y
  have hG : Measurable G := (measurable_scaled τ).mul hg
  have hbg : Measurable fun y => boostDensity τ y * g y := (measurable_boostDensity τ).mul hg
  have hT : Measurable fun y => ENNReal.ofReal (joinedHyperboloidTime y)⁻¹ :=
    continuous_time.measurable.inv.ennreal_ofReal
  calc
    _ = ∫⁻ w : Space, G (τ • w) := by
      rw [lintegral_kernel (g := fun w => g (τ • w))]
      refine lintegral_congr fun w => ?_
      simp only [G, inv_smul_smul₀ hτ]
    _ = ∫⁻ y, G y ∂(Measure.map (τ • ·) (volume : Measure Space)) :=
      (lintegral_map hG (measurable_const_smul τ)).symm
    _ = ENNReal.ofReal |(τ ^ 3)⁻¹| * ∫⁻ y, G y := by
      rw [Measure.map_addHaar_smul _ hτ, lintegral_smul_measure, finrank_euclideanSpace_fin]
      rfl
    _ = _ := by
      rw [hyperbolicChartVolume, lintegral_withDensity_eq_lintegral_mul₀ hT.aemeasurable
        hbg.aemeasurable, ← lintegral_const_mul _ hG]
      refine lintegral_congr fun y => ?_
      have hy : 0 < joinedHyperboloidTime y := Real.sqrt_pos.2 (by positivity)
      have h₁ : ENNReal.ofReal (joinedHyperboloidTime y)⁻¹ *
          ENNReal.ofReal (joinedHyperboloidTime y) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_pos.2 hy).le, inv_mul_cancel₀ hy.ne', ENNReal.ofReal_one]
      simp only [Pi.mul_apply, G, boostDensity]
      calc
        _ = ENNReal.ofReal |(τ ^ 3)⁻¹| * (ENNReal.ofReal (joinedLinearDensity (τ⁻¹ • y)) * g y) *
            1 := (mul_one _).symm
        _ = _ := by
          rw [← h₁]
          ring

private theorem lintegral_boost (c : Space) {g : Space → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g (joinedHyperboloidBoost y c) ∂hyperbolicChartVolume =
      ∫⁻ y, g y ∂hyperbolicChartVolume :=
  (measurePreserving_hyperbolicChartBoost c).lintegral_comp hg

/-- The kernel of the average over hyperbolic balls is symmetric. -/
private theorem boost_schur (hτ : τ ≠ 0) (r : ℝ) {H : Space → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in hyperbolicChartClosedBall 0 r, ∫⁻ w : closedBall (0 : Space) 1,
      H (joinedHyperboloidBoost (τ • (w : Space)) (-x)) ∂joinedLinearKernel ∂hyperbolicChartVolume ≤
    ∫⁻ x in hyperbolicChartClosedBall 0 (r + |τ|), H x ∂hyperbolicChartVolume := by
  have hB : Continuous fun p : Space × Space => joinedHyperboloidBoost p.1 p.2 :=
    contDiff_joinedHyperboloidBoost_pair.continuous
  have hk := measurable_boostDensity τ
  have hfix (x : Space) : ∫⁻ w : closedBall (0 : Space) 1,
      H (joinedHyperboloidBoost (τ • (w : Space)) (-x)) ∂joinedLinearKernel =
        ∫⁻ z, boostDensity τ (joinedHyperboloidBoost x z) * H z ∂hyperbolicChartVolume := by
    have hm : Measurable fun y => H (joinedHyperboloidBoost y (-x)) :=
      hH.comp (contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.measurable
    have hm' : Measurable fun y => boostDensity τ y * H (joinedHyperboloidBoost y (-x)) := hk.mul hm
    rw [lintegral_kernel_smul hτ hm, ← lintegral_boost x hm']
    refine lintegral_congr fun z => ?_
    have h : ‖joinedHyperboloidBoost z x‖ = ‖joinedHyperboloidBoost x z‖ :=
      Real.arsinh_injective (hyperbolicChartDist_comm z x)
    rw [joinedHyperboloidBoost_neg_inverse, boostDensity_congr τ h]
  have hjoint : Measurable fun p : Space × Space =>
      boostDensity τ (joinedHyperboloidBoost p.1 p.2) * H p.2 :=
    (hk.comp hB.measurable).mul (hH.comp measurable_snd)
  simp only [hfix]
  have : SFinite hyperbolicChartVolume := by
    unfold hyperbolicChartVolume
    infer_instance
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hmass (z : Space) : ∫⁻ x, boostDensity τ (joinedHyperboloidBoost x z)
      ∂hyperbolicChartVolume = 1 := by
    rw [lintegral_boost z hk]
    have h := lintegral_kernel_smul hτ (measurable_const (a := (1 : ℝ≥0∞)))
    simp only [mul_one, lintegral_const, measure_univ] at h
    exact h.symm
  have hz (z : Space) : ∫⁻ x in hyperbolicChartClosedBall 0 r,
      boostDensity τ (joinedHyperboloidBoost x z) * H z ∂hyperbolicChartVolume ≤
        (hyperbolicChartClosedBall 0 (r + |τ|)).indicator H z := by
    have hm : Measurable fun x => boostDensity τ (joinedHyperboloidBoost x z) :=
      hk.comp (contDiff_joinedHyperboloidBoost_fixed z).continuous.measurable
    by_cases h : z ∈ hyperbolicChartClosedBall 0 (r + |τ|)
    · rw [indicator_of_mem h, lintegral_mul_const _ hm]
      refine (mul_le_mul_left ((setLIntegral_le_lintegral _ _).trans (hmass z).le) _).trans ?_
      rw [one_mul]
    · rw [indicator_of_notMem h]
      refine le_of_eq ?_
      refine (setLIntegral_congr_fun (measurableSet_hyperbolicChartClosedBall 0 r)
        fun x hx => ?_).trans (lintegral_zero (μ := hyperbolicChartVolume.restrict _))
      have h₁ : hyperbolicChartDist x 0 ≤ r := hx
      have h₂ : r + |τ| < hyperbolicChartDist z 0 := lt_of_not_ge h
      have h₃ := hyperbolicChartDist_triangle z x 0
      rw [hyperbolicChartDist_comm z x] at h₃
      have h₄ : |τ| < Real.arsinh ‖joinedHyperboloidBoost x z‖ := by
        rw [← dist_eq]
        linarith
      change boostDensity τ (joinedHyperboloidBoost x z) * H z = 0
      rw [boostDensity_eq_zero hτ h₄, zero_mul]
  refine (lintegral_mono hz).trans (le_of_eq ?_)
  rw [lintegral_indicator (measurableSet_hyperbolicChartClosedBall 0 _)]

/-- The average over hyperbolic balls is a kernel average of width `|τ|`. -/
theorem smallBallKernel_boost (τ : ℝ) : SmallBallKernel joinedLinearKernel
    (fun _ : closedBall (0 : Space) 1 => (0 : ℝ × ℝ)) (fun w => τ • (w : Space)) |τ| where
  continuous_torus := continuous_const
  continuous_space := continuous_subtypeVal.const_smul τ
  near w := by
    have h : ‖τ • (w : Space)‖ ≤ |τ| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg τ) (mem_closedBall_zero_iff.1 w.2)
    rw [hyperbolicChartDist_zero, ← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact h.trans (Real.self_le_sinh_iff.2 (abs_nonneg τ))
  rotation R φ _ := by
    have h := integral_joinedLinearKernel_isometry (R.toLinearIsometryEquiv rfl)
      fun w => φ (0, τ • w)
    simpa only [map_smul, LinearIsometry.coe_toLinearIsometryEquiv] using h
  schur r H hH := by
    by_cases hτ : τ = 0
    · have h (x : Space) : joinedHyperboloidBoost 0 (-x) = x := seedLocal_boost_pole x
      simp only [hτ, zero_smul, h, lintegral_const, measure_univ, mul_one, abs_zero, add_zero,
        le_refl]
    · exact boost_schur hτ r hH

theorem smallKernelAverage_boost (τ : ℝ) : SmallKernelAverage joinedLinearKernel
    (fun _ : closedBall (0 : Space) 1 => (0 : ℝ × ℝ)) (fun w => τ • (w : Space))
      (joinedLinearBoostAverage τ) := fun g z => by
  rw [joinedLinearBoostAverage_apply]
  simp only [add_zero]

end Boost

/-- Lemma B.1(iv): the average `Π_τ` on the ball commutes with the letters and is bounded in the
weighted norms of order at most `m`. The constant depends only on `m`, on the number of torus
directions of the derivatives and on the comparison constant of the weight. It is uniform for `|τ| ≤
1`, including `τ = 0`. -/
theorem exists_smallBallAverage_ballAverage (T : Type*) [Fintype T] (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (S : ℝ) {w : Space → ℝ} (_ : Continuous w) (_ : ∀ x, 0 ≤ w x)
      {W : ℝ} (_ : 1 ≤ W) (_ : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x') {τ : ℝ}
      (_ : |τ| ≤ 1), SmallBallAverage t Ω S w m |τ| (C * W ^ 3) (joinedLinearBallAverage τ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallBallAverage T joinedKernelMeasure m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallBallAverage T joinedLinearKernel m
  refine ⟨C₁ * C₁ * C₂, by positivity, fun t Ω S {w} hw hw₀ {W} hW₁ hW {τ} hτ => ?_⟩
  have ht (e : ℝ × ℝ) := h₁ t Ω S hw hw₀ hW₁ hW (smallBallKernel_torus e τ) zero_le_one
    (smallKernelAverage_torus e τ)
  have hb := h₂ t Ω S hw hw₀ hW₁ hW (smallBallKernel_boost τ) hτ (smallKernelAverage_boost τ)
  have h := (ht (if (0 : Fin 2) = 0 then (1, 0) else (0, 1))).comp
    ((ht (if (1 : Fin 2) = 0 then (1, 0) else (0, 1))).comp hb)
  have e₁ : (0 : ℝ) + (0 + |τ|) = |τ| := by ring
  have e₂ : C₁ * W * (C₁ * W * (C₂ * W)) = C₁ * C₁ * C₂ * W ^ 3 := by ring
  rw [e₁, e₂] at h
  exact h

end NLW
