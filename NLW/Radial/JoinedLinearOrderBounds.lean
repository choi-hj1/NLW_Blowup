module

public import NLW.Radial.JoinedLinearOrderLarge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bound of the large coefficient between two full averages

Proposition 5.8, step 3 of the proof (the waves). For the calculus of the joined problem with the
full average `Π_τ` in `x`, the torus and the rotations, the file bounds `Π_τ ((∂_x^n Y^a P₁) Π_τ v)`
for periodic `v` by `C₁ ε` times a numerical constant times the outer norm of `θ^l v`, where `|a| +
n ≤ m + 1`. It assumes the conditions `JoinedLinearOrderRange`, a periodic `P₁` with the bound
`JoinedLargeCoefficient m C₁`, `C₁ ≥ 0` and `|τ| ≤ 1`. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The left and right ends of the support of the large coefficient, `κ = 1 / 2` and
`κ = K / 2`. -/
@[expose] noncomputable def JoinedParams.largeInterval (q : JoinedParams) : ℝ × ℝ :=
  (-(1 / 2) / q.ε, (q.K / 2 - 1) / q.ε)

section Interval

variable {q : JoinedParams} (hq : JoinedLinearOrderRange q)

include hq

/-- One unit around the support of the large coefficient the cutoff `θ` is one. -/
private theorem mem_region {x : ℝ} (hx : x ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1)) :
    -q.K < 1 + q.ε * x ∧ 1 + q.ε * x < 13 / 20 * q.K := by
  have hε := q.eps_pos
  have h₁ : q.ε * q.largeInterval.1 = -(1 / 2) := mul_div_cancel₀ _ hε.ne'
  have h₂ : q.ε * q.largeInterval.2 = q.K / 2 - 1 := mul_div_cancel₀ _ hε.ne'
  have h₃ := mul_le_mul_of_nonneg_left hx.1 hε.le
  have h₄ := mul_le_mul_of_nonneg_left hx.2 hε.le
  rw [mul_sub, h₁] at h₃
  rw [mul_add, h₂] at h₄
  have h₅ := hq.eps_le
  have h₆ := hq.four_le_K
  constructor <;> linarith only [h₃, h₄, h₅, h₆]

private theorem theta_eq {x : ℝ} (hx : x ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1)) :
    joinedOuterTheta q.ε x = 1 :=
  joinedOuterTheta_eq_one q.K_pos (mem_region hq hx).1.le (mem_region hq hx).2.le

private theorem deriv_theta_eq {x : ℝ}
    (hx : x ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1)) :
    deriv (joinedOuterTheta q.ε) x = 0 := by
  have hc : Continuous fun y : ℝ => 1 + q.ε * y := by fun_prop
  have h : joinedOuterTheta q.ε =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds (mem_region hq hx).1
      (mem_region hq hx).2)] with y hy
    exact joinedOuterTheta_eq_one q.K_pos hy.1.le hy.2.le
  rw [h.deriv_eq, deriv_const]

private theorem interval_subset :
    Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1) ⊆ Icc q.left q.right := by
  intro x hx
  have h₁ := mem_region hq hx
  have h₂ := hq.four_le_K
  constructor
  · change -3 * q.K / q.ε ≤ x
    rw [div_le_iff₀ q.eps_pos]
    linarith only [h₁.1, h₂, mul_comm x q.ε]
  · change x ≤ (q.K - 1) / q.ε
    rw [le_div_iff₀ q.eps_pos]
    linarith only [h₁.2, h₂, mul_comm x q.ε]

private theorem region_subset : (Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1) ×ˢ univ :
    Set Outer) ⊆ joinedThetaRegion q.ε := by
  refine fun z hz => ⟨⟨?_, ?_⟩, mem_univ _⟩
  · change (-q.K - 1) / q.ε ≤ z.1
    rw [div_le_iff₀ q.eps_pos]
    linarith only [(mem_region hq hz.1).1, mul_comm z.1 q.ε]
  · change z.1 ≤ (13 / 20 * q.K - 1) / q.ε
    rw [le_div_iff₀ q.eps_pos]
    linarith only [(mem_region hq hz.1).2, mul_comm z.1 q.ε]

end Interval

section Large

variable {q : JoinedParams} (hq : JoinedLinearOrderRange q) {P₁ : Smooth} {m : ℕ} {C₁ τ : ℝ}
  {i : Option UnitSphere} (hP₁ : P₁ ∈ smallPeriodic)
  (hL : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁) (hτ : |τ| ≤ 1)

private theorem coefficient_support (hL : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁)
    (b : List (Fin 2 ⊕ Fin 3)) (n : ℕ) :
    JoinedRadialSupport (Icc q.largeInterval.1 q.largeInterval.2)
      ((q.calculus P₁ τ).D n ((q.calculus P₁ τ).W b P₁)) :=
  (hL.support.word isClosed_Icc q.S b).power isClosed_Icc n

private theorem coefficient_periodic (hq : JoinedLinearOrderRange q) (hP₁ : P₁ ∈ smallPeriodic)
    (b : List (Fin 2 ⊕ Fin 3)) (n : ℕ) :
    (q.calculus P₁ τ).D n ((q.calculus P₁ τ).W b P₁) ∈ smallPeriodic := by
  have h := ((q.calculus P₁ τ).restrict (q.calculus_stable hq hP₁ τ)).D n
    (((q.calculus P₁ τ).restrict (q.calculus_stable hq hP₁ τ)).W b ⟨P₁, hP₁⟩) |>.2
  rwa [JoinedOuterCalculus.coe_restrict_D, JoinedOuterCalculus.coe_restrict_W] at h

include hq hτ in
/-- Fields which agree near the support of the coefficient are not distinguished. -/
private theorem inner_congr (b : List (Fin 2 ⊕ Fin 3)) (n : ℕ)
    (hL : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁) {u u' : Smooth}
    (h : ∀ z : Outer, z.1 ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1) →
      (u : Outer → ℝ) z = (u' : Outer → ℝ) z) :
    (q.calculus P₁ τ).D n ((q.calculus P₁ τ).W b P₁) * (q.calculus P₁ τ).av u =
      (q.calculus P₁ τ).D n ((q.calculus P₁ τ).W b P₁) * (q.calculus P₁ τ).av u' := by
  refine Subtype.ext <| funext fun z => ?_
  change (_ : ℝ) * (_ : ℝ) = (_ : ℝ) * (_ : ℝ)
  by_cases hz : z.1 ∈ Icc q.largeInterval.1 q.largeInterval.2
  · exact congrArg _ (smallOuterAverage_congr (hq.tangentialAverage i τ) hτ h hz)
  · rw [coefficient_support hL b n z hz, zero_mul, zero_mul]

private theorem theta_mul (hq : JoinedLinearOrderRange q) (P₁ : Smooth) (τ : ℝ) (l : ℕ) (u : Smooth)
    {z : Outer} (hz : z.1 ∈ Icc (q.largeInterval.1 - 1) (q.largeInterval.2 + 1)) :
    (((q.calculus P₁ τ).θ ^ l * u : Smooth) : Outer → ℝ) z = (u : Outer → ℝ) z := by
  change joinedOuterTheta q.ε z.1 ^ l * (u : Outer → ℝ) z = _
  rw [theta_eq hq hz, one_pow, one_mul]

include hq hP₁ hL hτ in
/-- The large coefficient between two full averages, on the periodic functions. -/
theorem joinedLinearOrder_large (hC₁ : 0 ≤ C₁) (a : List (Fin 2 ⊕ Fin 3)) (n : ℕ)
    (hn : a.length + n ≤ m + 1) {v : Smooth} (hv : v ∈ smallPeriodic) (l : ℕ) :
    q.orderOuter i ((q.calculus P₁ τ).av ((q.calculus P₁ τ).D n ((q.calculus P₁ τ).W a P₁) *
      (q.calculus P₁ τ).av v)) ≤ (smallKernelConstant * 3) ^ 2 * (C₁ * q.ε) *
        q.orderOuter i ((q.calculus P₁ τ).θ ^ l * v) := by
  have hT := hq.tangentialAverage i τ
  have hB : 0 ≤ C₁ * q.ε := mul_nonneg hC₁ q.eps_pos.le
  have hsub : (Icc q.largeInterval.1 q.largeInterval.2 ×ˢ univ : Set Outer) ⊆
      Icc q.left q.right ×ˢ univ := by
    refine prod_mono (fun x hx => interval_subset hq ⟨?_, ?_⟩) subset_rfl
    · exact (sub_le_self _ zero_le_one).trans hx.1
    · exact hx.2.trans (le_add_of_nonneg_right zero_le_one)
  have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (smallCellMeasure q.S)).restrict
      (Icc q.largeInterval.1 q.largeInterval.2 ×ˢ univ),
      |((q.calculus P₁ τ).D n ((q.calculus P₁ τ).W a P₁) : Outer → ℝ) z| ≤ C₁ * q.ε := by
    refine ae_restrict_of_ae_restrict_of_subset hsub ?_
    have hm : Measurable fun z : Outer => ENNReal.ofReal (q.outerWeight i z.2) :=
      ((q.continuous_outerWeight i).comp continuous_snd).measurable.ennreal_ofReal
    filter_upwards [(ae_withDensity_iff hm).1 (hL.bound a n hn)] with z hz
    exact hz (ENNReal.ofReal_pos.2 (q.outerWeight_pos i z.2)).ne'
  have h₁ := smallOuterAverage_mul_average_le hT (by norm_num) hτ
    (coefficient_periodic hq hP₁ a n) hv (coefficient_support (τ := τ) hL a n) hB hae q.left q.right
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sq_nonneg _) hB))
  have hsub' := interval_subset hq
  rw [smallSeminorm_le_iff _ (apply_nonneg _ _)]
  refine le_trans ?_ ((smallSeminorm_le_iff (q.continuous_outerWeight i) (apply_nonneg _ _)
    ((q.calculus P₁ τ).θ ^ l * v)).1 (le_refl (q.orderOuter i ((q.calculus P₁ τ).θ ^ l * v))))
  refine le_trans (setLIntegral_mono' (measurableSet_Icc.prod .univ) fun z hz => ?_)
    (lintegral_mono_set (prod_mono hsub' subset_rfl))
  rw [theta_mul hq P₁ τ l v hz.1]

end Large

end NLW
