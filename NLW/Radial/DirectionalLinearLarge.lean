module

public import NLW.Radial.JoinedLinearOrderBounds

import all NLW.Radial.JoinedLinearOrderBounds

/-! # The large coefficient between two averages with a general tangential part

Section 5.5, step 3 of the proof of Proposition 5.8. Let `Π` be a tangential average with norm at
most three in the weighted norm of a center, followed by the radial average of width `|τ| ≤ 1`. The
derivatives `c = ∂_x^n Y^b P₁`, `n + |b| ≤ m + 1`, of a large coefficient with
`JoinedLargeCoefficient m C₁` between two averages `Π c Π` are bounded by `(3 κ)² C₁ ε`, `κ` the
kernel constant, and the averages do not distinguish the cutoff `θ` from one near the support of
`c`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

/-- The derivatives `∂_x^n Y^b P₁` of the large coefficient. -/
@[expose] noncomputable def largeDerivative (P₁ : Smooth) (n : ℕ) (b : List (Fin 2 ⊕ Fin 3)) : Smooth :=
  derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b P₁)

/-- The cutoff `θ` of (5.42) as a smooth function. -/
@[expose] noncomputable def thetaSmooth : Smooth :=
  joinedSmoothRadialFunction (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε)

variable {q} (hq : JoinedLinearOrderRange q) {P₁ : Smooth} {m : ℕ} {C₁ τ : ℝ}
  {i : Option UnitSphere} (hL : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁)
  {T : Smooth →ₗ[ℝ] Smooth} (hT : SmallTangentialAverage q.S (q.continuous_outerWeight i) T 3)
  (hτ : |τ| ≤ 1)

include hL in
theorem largeDerivative_support (n : ℕ) (b : List (Fin 2 ⊕ Fin 3)) :
    JoinedRadialSupport (Icc q.largeInterval.1 q.largeInterval.2) (q.largeDerivative P₁ n b) :=
  (hL.support.word isClosed_Icc q.S b).power isClosed_Icc n

theorem largeDerivative_periodic (hP₁ : P₁ ∈ smallPeriodic) (n : ℕ) (b : List (Fin 2 ⊕ Fin 3)) :
    q.largeDerivative P₁ n b ∈ smallPeriodic := by
  have hW : derivationWord (joinedSmoothLetter q.S) b P₁ ∈ smallPeriodic := by
    induction b with
    | nil => exact hP₁
    | cons j b ih => exact letter_mem_smallPeriodic q.S j ih
  unfold largeDerivative
  induction n with
  | zero => exact hW
  | succ n ih => exact radial_mem_smallPeriodic ih

private theorem thetaSmooth_pow_mul (hq : JoinedLinearOrderRange q) (l : ℕ) (u : Smooth) {z : Outer}
    (hz : z.1 ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1)) :
    ((q.thetaSmooth ^ l * u : Smooth) : Outer → ℝ) z = (u : Outer → ℝ) z := by
  change joinedOuterTheta q.ε z.1 ^ l * (u : Outer → ℝ) z = _
  rw [theta_eq hq hz, one_pow, one_mul]

include hL hT hτ in
/-- Fields which agree near the support of the coefficient are not distinguished. -/
theorem largeDerivative_mul_congr (n : ℕ) (b : List (Fin 2 ⊕ Fin 3)) {u u' : Smooth}
    (h : ∀ z : Outer, z.1 ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1) →
      (u : Outer → ℝ) z = (u' : Outer → ℝ) z) :
    q.largeDerivative P₁ n b * smallOuterAverage T τ u =
      q.largeDerivative P₁ n b * smallOuterAverage T τ u' := by
  refine Subtype.ext <| funext fun z => ?_
  change (_ : ℝ) * (_ : ℝ) = (_ : ℝ) * (_ : ℝ)
  by_cases hz : z.1 ∈ Icc q.largeInterval.1 q.largeInterval.2
  · exact congrArg _ (smallOuterAverage_congr hT hτ h hz)
  · rw [largeDerivative_support hL n b z hz, zero_mul, zero_mul]

include hq hL hT hτ in
/-- A derivative `∂_x^n Y^b P₁`, `n + |b| ≤ m + 1`, of the large coefficient between two averages of
a periodic function `v` is bounded by `(3 κ)² C₁ ε` times the norm of `θ ^ l v`. -/
theorem largeDerivative_average_le (hP₁ : P₁ ∈ smallPeriodic) (hC₁ : 0 ≤ C₁) (n : ℕ)
    (b : List (Fin 2 ⊕ Fin 3)) (hn : b.length + n ≤ m + 1) {v : Smooth} (hv : v ∈ smallPeriodic)
    (l : ℕ) : q.orderOuter i (smallOuterAverage T τ (q.largeDerivative P₁ n b *
      smallOuterAverage T τ v)) ≤ (smallKernelConstant * 3) ^ 2 * (C₁ * q.ε) *
        q.orderOuter i (q.thetaSmooth ^ l * v) := by
  have hB : 0 ≤ C₁ * q.ε := mul_nonneg hC₁ q.eps_pos.le
  have hsub : (Icc q.largeInterval.1 q.largeInterval.2 ×ˢ univ : Set Outer) ⊆
      Icc q.left q.right ×ˢ univ := by
    refine prod_mono (fun x hx => interval_subset hq ⟨?_, ?_⟩) subset_rfl
    · exact (sub_le_self _ zero_le_one).trans hx.1
    · exact hx.2.trans (le_add_of_nonneg_right zero_le_one)
  have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (smallCellMeasure q.S)).restrict
      (Icc q.largeInterval.1 q.largeInterval.2 ×ˢ univ),
      |(q.largeDerivative P₁ n b : Outer → ℝ) z| ≤ C₁ * q.ε := by
    refine ae_restrict_of_ae_restrict_of_subset hsub ?_
    have hm : Measurable fun z : Outer => ENNReal.ofReal (q.outerWeight i z.2) :=
      ((q.continuous_outerWeight i).comp continuous_snd).measurable.ennreal_ofReal
    filter_upwards [(ae_withDensity_iff hm).1 (hL.bound b n hn)] with z hz
    exact hz (ENNReal.ofReal_pos.2 (q.outerWeight_pos i z.2)).ne'
  have h₁ := smallOuterAverage_mul_average_le hT (by norm_num) hτ
    (largeDerivative_periodic hP₁ n b) hv (largeDerivative_support hL n b) hB hae q.left q.right
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hB))
  have hsub' := interval_subset hq
  rw [smallSeminorm_le_iff _ (apply_nonneg _ _)]
  refine le_trans ?_ ((smallSeminorm_le_iff (q.continuous_outerWeight i) (apply_nonneg _ _)
    (q.thetaSmooth ^ l * v)).1 (le_refl (q.orderOuter i (q.thetaSmooth ^ l * v))))
  refine le_trans (setLIntegral_mono' (measurableSet_Icc.prod .univ) fun z hz => ?_)
    (lintegral_mono_set (prod_mono hsub' subset_rfl))
  rw [thetaSmooth_pow_mul hq l v hz.1]

include hq hL hT hτ in
/-- The cutoff `θ` is one near the support of the averaged term. -/
theorem thetaSmooth_mul_average (n : ℕ) (b : List (Fin 2 ⊕ Fin 3)) (v : Smooth) :
    q.thetaSmooth * smallOuterAverage T τ (q.largeDerivative P₁ n b * v) =
      smallOuterAverage T τ (q.largeDerivative P₁ n b * v) := by
  refine Subtype.ext <| funext fun z => ?_
  have hsupp := smallOuterAverage_support hT hτ
    (joinedLinearOrder_support_mul (largeDerivative_support hL n b) v)
  by_cases hz : z.1 ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1)
  · have h₁ := thetaSmooth_pow_mul hq 1 (smallOuterAverage T τ (q.largeDerivative P₁ n b * v)) hz
    rwa [pow_one] at h₁
  · change (_ : ℝ) * (_ : ℝ) = (_ : ℝ)
    rw [hsupp z hz, mul_zero]

include hq hL hT hτ in
theorem largeDerivative_mul_theta (n : ℕ) (b : List (Fin 2 ⊕ Fin 3)) (v : Smooth) :
    q.largeDerivative P₁ n b * smallOuterAverage T τ (q.thetaSmooth * v) =
      q.largeDerivative P₁ n b * smallOuterAverage T τ v :=
  largeDerivative_mul_congr hL hT hτ n b fun z hz => by
    have h₁ := thetaSmooth_pow_mul hq 1 v hz
    rwa [pow_one] at h₁

include hq hL hT hτ in
theorem largeDerivative_mul_deriv_theta (n : ℕ) (b : List (Fin 2 ⊕ Fin 3)) (v : Smooth) :
    q.largeDerivative P₁ n b * smallOuterAverage T τ (joinedSmoothRadial q.thetaSmooth * v) = 0 := by
  rw [largeDerivative_mul_congr hL hT hτ n b (u' := 0) fun z hz => ?_, map_zero, mul_zero]
  change (_ : ℝ) * (_ : ℝ) = 0
  have h₁ : (joinedSmoothRadial q.thetaSmooth : Outer → ℝ) z = deriv (joinedOuterTheta q.ε) z.1 := by
    rw [thetaSmooth, joinedSmoothRadial_radialFunction]
    rfl
  rw [h₁, deriv_theta_eq hq hz, zero_mul]

include hq hL hT hτ in
/-- The averaged large term vanishes, with its derivatives, off the region where the cutoff is
one. -/
theorem orderOuter_restrict_large_eq_zero (n : ℕ) (b : List (Fin 2 ⊕ Fin 3)) (v : Smooth) :
    joinedWeightedSeminorm (fun f => (q.outerMeasure_memLp i f).restrict (joinedThetaRegion q.ε)ᶜ)
      (derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
        (joinedSmoothRadial (smallOuterAverage T τ (P₁ * v))))) = 0 := by
  have h₁ : JoinedRadialSupport (Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1))
      (joinedSmoothRadial (smallOuterAverage T τ (P₁ * v))) :=
    (smallOuterAverage_support hT hτ (joinedLinearOrder_support_mul hL.support v)).radial isClosed_Icc
  have h₂ := (h₁.word isClosed_Icc q.S b).power isClosed_Icc n
  have hRm : MeasurableSet (joinedThetaRegion q.ε) := measurableSet_Icc.prod .univ
  refine joinedWeightedSeminorm_eq_zero _ ((ae_restrict_mem hRm.compl).mono fun z hz => ?_)
  exact h₂ z fun h => hz (region_subset hq ⟨h, mem_univ _⟩)

end JoinedParams

end NLW
