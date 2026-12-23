module

public import NLW.Radial.PhysicalBallEllipticJets
public import NLW.Radial.JoinedRegularizationCompact
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Local charts for hyperbolic balls

Cartesian Lorentz boosts recenter the charts and preserve hyperbolic volume.
Compactness gives a finite separated cover, and comparison of the volumes of
two concentric balls bounds the number of enlarged charts through any point.
-/

public section

open Function MeasureTheory Metric Set
open Module
open scoped BigOperators ContDiff ENNReal InnerProductSpace

namespace NLW

/-- The unit-scale template for the chart cutoffs. -/
@[expose] noncomputable def unitChartBump : ContDiffBump (0 : Space) := default

/-- The fixed smooth chart bump dilated to Cartesian radius `sinh r`. -/
@[expose] noncomputable def hyperbolicChartBump (r : ℝ) (x : Space) : ℝ :=
  unitChartBump ((Real.sinh r)⁻¹ • x)

/-- The dilated bump is smooth in the Cartesian chart. -/
theorem contDiff_hyperbolicChartBump (r : ℝ) :
    ContDiff ℝ ∞ (hyperbolicChartBump r) :=
  unitChartBump.contDiff.comp (contDiff_id.const_smul _)

/-- The chart bump is one throughout the closed Cartesian ball of radius `sinh r`. -/
theorem hyperbolicChartBump_eq_one {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : ‖x‖ ≤ Real.sinh r) : hyperbolicChartBump r x = 1 := by
  have hs := Real.sinh_pos_iff.mpr hr
  apply unitChartBump.one_of_mem_closedBall
  rw [mem_closedBall_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  change (Real.sinh r)⁻¹ * ‖x‖ ≤ 1
  rwa [← div_eq_inv_mul, div_le_one hs]

/-- The Euclidean support closes at radius `2 * sinh r` in the chart. -/
theorem support_hyperbolicChartBump {r : ℝ} (hr : 0 < r) :
    support (hyperbolicChartBump r) = ball 0 (2 * Real.sinh r) := by
  have hs := Real.sinh_pos_iff.mpr hr
  ext x
  change ((Real.sinh r)⁻¹ • x) ∈ support unitChartBump ↔ _
  rw [unitChartBump.support_eq, mem_ball_iff_norm, mem_ball_iff_norm, sub_zero, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  change (Real.sinh r)⁻¹ * ‖x‖ < 2 ↔ _
  rw [← div_eq_inv_mul, div_lt_iff₀ hs, mul_comm]

/-- The order-`j` jet in the recentered Cartesian chart costs at most `C * r⁻¹ ^ j`. -/
theorem exists_norm_iteratedFDeriv_hyperbolicChartBump_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ x : Space,
      ‖iteratedFDeriv ℝ j (hyperbolicChartBump r) x‖ ≤ C * r⁻¹ ^ j := by
  obtain ⟨C, hC, hbound⟩ :=
    unitChartBump.hasCompactSupport.exists_bound_iteratedFDeriv unitChartBump.contDiff j
  refine ⟨C, hC, fun r hr x ↦ ?_⟩
  have hs : r ≤ Real.sinh r := Real.self_le_sinh_iff.mpr hr.le
  have hs' : 0 < Real.sinh r := hr.trans_le hs
  change ‖iteratedFDeriv ℝ j (fun z : Space ↦ unitChartBump ((Real.sinh r)⁻¹ • z)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul _ (unitChartBump.contDiff : ContDiff ℝ j _), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs'.le) _)]
  calc
    _ ≤ (Real.sinh r)⁻¹ ^ j * C :=
      mul_le_mul_of_nonneg_left (hbound j le_rfl _) (pow_nonneg (inv_nonneg.mpr hs'.le) _)
    _ ≤ r⁻¹ ^ j * C :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hs'.le)
        (inv_anti₀ hr hs) _) hC
    _ = _ := mul_comm _ _

/-- A bound on the logarithmic gradient compares a positive weight to its value at the chart
center. The estimate is uniform whenever the product of the gradient bound and radius is
uniformly bounded, including for a polynomial bound and its reciprocal radius. -/
theorem chart_weight_comparable_of_log_fderiv_le {w : Space → ℝ} {B R A : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hscale : B * R ≤ A)
    (hpos : ∀ x ∈ closedBall (0 : Space) R, 0 < w x)
    (hd : ∀ x ∈ closedBall (0 : Space) R, DifferentiableAt ℝ (fun y ↦ Real.log (w y)) x)
    (hgrad : ∀ x ∈ closedBall (0 : Space) R, ‖fderiv ℝ (fun y ↦ Real.log (w y)) x‖ ≤ B)
    {x : Space} (hx : x ∈ closedBall (0 : Space) R) :
    Real.exp (-A) * w 0 ≤ w x ∧ w x ≤ Real.exp A * w 0 := by
  have hzero := mem_closedBall_self (x := (0 : Space)) hR
  have h := (convex_closedBall (0 : Space) R).norm_image_sub_le_of_norm_fderiv_le
    hd hgrad hzero hx
  rw [Real.norm_eq_abs, sub_zero] at h
  have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall_iff_norm, sub_zero] using hx
  have hA := abs_le.mp (h.trans ((mul_le_mul_of_nonneg_left hx' hB).trans hscale))
  have heq : Real.exp (Real.log (w x) - Real.log (w 0)) * w 0 = w x := by
    rw [Real.exp_sub, Real.exp_log (hpos _ hx), Real.exp_log (hpos _ hzero),
      div_mul_cancel₀ _ (hpos _ hzero).ne']
  constructor
  · rw [← heq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA.1) (hpos _ hzero).le
  · calc
      w x = Real.exp (Real.log (w x) - Real.log (w 0)) * w 0 := heq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA.2) (hpos _ hzero).le

/-- A compact set has a finite, maximal separated subset for any continuous pseudodistance.
The ambient topology is used for compactness. -/
theorem exists_finset_separated_cover_of_isCompact {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s) (d : X → X → ℝ)
    (hc : ∀ c, Continuous (fun x ↦ d x c))
    (hd : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset X, (↑t : Set X) ⊆ s ∧
      (↑t : Set X).Pairwise (fun x y ↦ r ≤ d x y) ∧
      ∀ x ∈ s, ∃ c ∈ t, d x c < r := by
  classical
  let U (c : X) := {x | d x c < r / 2}
  obtain ⟨u, hu⟩ := hs.elim_finite_subcover U (fun c ↦ isOpen_lt (hc c) continuous_const)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, by change d x x < r / 2; rw [hd]; positivity⟩)
  let P (t : Finset X) : Prop :=
    (↑t : Set X) ⊆ s ∧ (↑t : Set X).Pairwise (fun x y ↦ r ≤ d x y)
  have hcard (t : Finset X) (ht : P t) : t.card ≤ u.card := by
    have hp (x : t) : ∃ c ∈ u, d x c < r / 2 := by
      obtain ⟨c, hcx⟩ := mem_iUnion.mp (hu (ht.1 x.property))
      obtain ⟨hcu, hxc⟩ := mem_iUnion.mp hcx
      exact ⟨c, hcu, hxc⟩
    choose f hfu hfx using hp
    apply Finset.card_le_card_of_injective (f := fun x ↦ ⟨f x, hfu x⟩)
    intro x y heq
    apply Subtype.ext
    by_contra hne
    have hfxy : f x = f y := congrArg Subtype.val heq
    have hxy := htri (x : X) (f x) (y : X)
    rw [hsymm (f x) y, hfxy] at hxy
    have hxr := hfx x
    rw [hfxy] at hxr
    have hyr := hfx y
    linarith only [hxy, hxr, hyr, ht.2 x.property y.property hne]
  have himage : (Finset.card '' {t | P t}).Finite :=
    (Set.finite_le_nat u.card).subset (by rintro _ ⟨t, ht, rfl⟩; exact hcard t ht)
  have hnonempty : {t | P t}.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨t, ht, hmax⟩ := Set.Finite.exists_maximalFor' Finset.card _ himage hnonempty
  refine ⟨t, ht.1, ht.2, fun x hx ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hxt : x ∉ t := fun h ↦ hr.not_ge (hd x ▸ hnone x h)
  have hins : P (insert x t) := by
    simp only [P, Finset.coe_insert, Set.insert_subset_iff, Set.pairwise_insert]
    exact ⟨⟨hx, ht.1⟩, ht.2,
      fun y hy _ ↦ ⟨hnone y hy, hsymm x y ▸ hnone y hy⟩⟩
  have hlt := Finset.card_lt_card (Finset.ssubset_insert hxt)
  exact hlt.not_ge (hmax hins hlt.le)

/-- Adding a rank-one map to the identity changes the determinant by its trace. -/
private theorem det_id_add_smulRight_space (f : Space →ₗ[ℝ] ℝ) (y : Space) :
    LinearMap.det (LinearMap.id + f.smulRight y) = 1 + f y := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, LinearMap.toMatrix_smulRight,
    Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  calc
    _ = f (∑ i, b.repr y i • b i) := by
      simp only [dotProduct, Function.comp_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = f y := congrArg f (b.sum_repr y)

/-- Packing disjoint half-radius balls bounds the indicator sum of enlarged balls.
The comparison uses only the masses of balls at the two packing scales. -/
theorem sum_indicator_closedBall_le_of_packing {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (d : X → X → ℝ) (c : ι → X)
    (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {r m N : ℝ}
    (hsep : Pairwise (fun i j ↦ r ≤ d (c i) (c j)))
    (hmeas : ∀ i, MeasurableSet {x | d x (c i) < r / 2})
    (hm : 0 < m) (hlower : ∀ i, m ≤ μ.real {x | d x (c i) < r / 2})
    (hfinite : ∀ x, μ {y | d y x < 5 * r / 2} ≠ (⊤ : ℝ≥0∞))
    (hupper : ∀ x, μ.real {y | d y x < 5 * r / 2} ≤ N * m) (x : X) :
    (∑ i, ({y | d y (c i) ≤ 2 * r} : Set X).indicator (fun _ ↦ (1 : ℝ)) x) ≤ N := by
  classical
  let t : Finset ι := Finset.univ.filter (fun i ↦ d x (c i) ≤ 2 * r)
  let S (i : t) : Set X := {y | d y (c i) < r / 2}
  let B : Set X := {y | d y x < 5 * r / 2}
  have hsub (i : t) : S i ⊆ B := by
    intro y hy
    have hxy := htri y (c i) x
    rw [hsymm (c i) x] at hxy
    have hi := (Finset.mem_filter.mp i.property).2
    change d y (c i) < r / 2 at hy
    change d y x < 5 * r / 2
    linarith only [hxy, hi, hy]
  have hdisj : Pairwise (Disjoint on S) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun y hy hz ↦ ?_
    have ht := htri (c i) y (c j)
    rw [hsymm (c i) y] at ht
    change d y (c i) < r / 2 at hy
    change d y (c j) < r / 2 at hz
    exact (not_lt_of_ge (hsep (fun heq ↦ hij (Subtype.ext heq))))
      (by linarith only [ht, hy, hz])
  have hbound : (t.card : ℝ) * m ≤ N * m := calc
    _ = ∑ _ : t, m := by simp
    _ ≤ ∑ i : t, μ.real (S i) := Finset.sum_le_sum fun i _ ↦ hlower i
    _ = μ.real (⋃ i : t, S i) := (measureReal_iUnion_fintype hdisj
      (fun i ↦ hmeas i) (fun i ↦ measure_ne_top_of_subset (hsub i) (hfinite x))).symm
    _ ≤ μ.real B := measureReal_mono (iUnion_subset hsub) (hfinite x)
    _ ≤ _ := hupper x
  convert (le_of_mul_le_mul_right hbound hm) using 1
  have ht : (t.card : ℝ) = ∑ _i ∈ t, (1 : ℝ) := by simp
  rw [ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d x (c i) ≤ 2 * r <;> simp [Set.indicator, hi]

private theorem coverTime_pos (x : Space) : 0 < joinedHyperboloidTime x :=
  Real.sqrt_pos.2 (by positivity)

private theorem coverTime_sq (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem coverTime_neg (x : Space) : joinedHyperboloidTime (-x) = joinedHyperboloidTime x := by
  simp only [joinedHyperboloidTime, norm_neg]

/-- The hyperbolic distance computed in the spatial hyperboloid coordinates. -/
@[expose] noncomputable def hyperbolicChartDist (x y : Space) : ℝ :=
  Real.arsinh ‖joinedHyperboloidBoost x y‖

/-- This distance is nonnegative. -/
theorem hyperbolicChartDist_nonneg (x y : Space) : 0 ≤ hyperbolicChartDist x y :=
  Real.arsinh_nonneg_iff.mpr (norm_nonneg _)

private theorem cosh_coverDist_inj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Real.cosh a = Real.cosh b) : a = b := by
  have h₁ := Real.cosh_le_cosh.mp h.le
  have h₂ := Real.cosh_le_cosh.mp h.ge
  rw [abs_of_nonneg ha, abs_of_nonneg hb] at h₁ h₂
  exact h₁.antisymm h₂

/-- The distance is symmetric by the Lorentz-product formula. -/
theorem hyperbolicChartDist_comm (x y : Space) :
    hyperbolicChartDist x y = hyperbolicChartDist y x := by
  apply cosh_coverDist_inj (hyperbolicChartDist_nonneg _ _) (hyperbolicChartDist_nonneg _ _)
  unfold hyperbolicChartDist
  rw [cosh_arsinh_norm_joinedHyperboloidBoost, cosh_arsinh_norm_joinedHyperboloidBoost,
    real_inner_comm x y, mul_comm]

/-- The distance of a point from itself is zero. -/
theorem hyperbolicChartDist_self (x : Space) : hyperbolicChartDist x x = 0 := by
  apply cosh_coverDist_inj (hyperbolicChartDist_nonneg _ _) le_rfl
  unfold hyperbolicChartDist
  rw [cosh_arsinh_norm_joinedHyperboloidBoost, Real.cosh_zero, real_inner_self_eq_norm_sq,
    ← sq, coverTime_sq, add_sub_cancel_right]

private theorem boost_time (x c : Space) :
    joinedHyperboloidTime (joinedHyperboloidBoost x c) =
      joinedHyperboloidTime x * joinedHyperboloidTime c - ⟪x, c⟫_ℝ := by
  rw [← cosh_arsinh_norm_joinedHyperboloidBoost, Real.cosh_arsinh, joinedHyperboloidTime]

/-- Simultaneously boosting both arguments preserves their hyperbolic distance. -/
theorem hyperbolicChartDist_boost (x y c : Space) :
    hyperbolicChartDist (joinedHyperboloidBoost x c) (joinedHyperboloidBoost y c) =
      hyperbolicChartDist x y := by
  apply cosh_coverDist_inj (hyperbolicChartDist_nonneg _ _) (hyperbolicChartDist_nonneg _ _)
  unfold hyperbolicChartDist
  rw [cosh_arsinh_norm_joinedHyperboloidBoost, cosh_arsinh_norm_joinedHyperboloidBoost,
    boost_time, boost_time, joinedHyperboloidBoost, joinedHyperboloidBoost]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm c y, real_inner_self_eq_norm_sq]
  have hden : 1 + joinedHyperboloidTime c ≠ 0 := by linarith only [coverTime_pos c]
  have hc : ‖c‖ ^ 2 = joinedHyperboloidTime c ^ 2 - 1 := by linarith only [coverTime_sq c]
  rw [hc]
  field_simp [hden]
  ring

private theorem boost_radius (x c : Space) :
    ‖joinedHyperboloidBoost x c‖ = Real.sinh (hyperbolicChartDist x c) :=
  (Real.sinh_arsinh _).symm

/-- The hyperbolic triangle inequality follows by boosting the middle point to the pole. -/
theorem hyperbolicChartDist_triangle (x y z : Space) :
    hyperbolicChartDist x z ≤ hyperbolicChartDist x y + hyperbolicChartDist y z := by
  have hd₁ := hyperbolicChartDist_nonneg x y
  have hd₂ := hyperbolicChartDist_nonneg y z
  suffices h : Real.cosh (hyperbolicChartDist x z) ≤
      Real.cosh (hyperbolicChartDist x y + hyperbolicChartDist y z) by
    simpa only [abs_of_nonneg (hyperbolicChartDist_nonneg x z),
      abs_of_nonneg (add_nonneg hd₁ hd₂)] using Real.cosh_le_cosh.mp h
  conv_lhs => rw [← hyperbolicChartDist_boost x z y]
  change Real.cosh (Real.arsinh ‖joinedHyperboloidBoost
    (joinedHyperboloidBoost x y) (joinedHyperboloidBoost z y)‖) ≤ _
  rw [cosh_arsinh_norm_joinedHyperboloidBoost, Real.cosh_add]
  have h₁ : joinedHyperboloidTime (joinedHyperboloidBoost x y) =
      Real.cosh (hyperbolicChartDist x y) := by
    unfold hyperbolicChartDist
    rw [Real.cosh_arsinh, joinedHyperboloidTime]
  have h₂ : joinedHyperboloidTime (joinedHyperboloidBoost z y) =
      Real.cosh (hyperbolicChartDist y z) := by
    rw [hyperbolicChartDist_comm y z]
    unfold hyperbolicChartDist
    rw [Real.cosh_arsinh, joinedHyperboloidTime]
  rw [h₁, h₂, ← boost_radius x y, hyperbolicChartDist_comm y z, ← boost_radius z y]
  have hinner := abs_real_inner_le_norm (joinedHyperboloidBoost x y) (joinedHyperboloidBoost z y)
  rw [sub_eq_add_neg]
  exact add_le_add_right ((neg_le_abs _).trans hinner) _

/-- Boosting by the opposite chart center inverts the chart map. -/
theorem joinedHyperboloidBoost_neg_inverse (x c : Space) :
    joinedHyperboloidBoost (joinedHyperboloidBoost x c) (-c) = x := by
  let k := ⟪x, c⟫_ℝ / (1 + joinedHyperboloidTime c) - joinedHyperboloidTime x
  have hc : ‖c‖ ^ 2 = (joinedHyperboloidTime c - 1) * (1 + joinedHyperboloidTime c) := by
    nlinarith only [coverTime_sq c]
  have hd : 1 + joinedHyperboloidTime c ≠ 0 := by linarith only [coverTime_pos c]
  have hk : ⟪joinedHyperboloidBoost x c, -c⟫_ℝ / (1 + joinedHyperboloidTime (-c)) -
      joinedHyperboloidTime (joinedHyperboloidBoost x c) = k := by
    rw [coverTime_neg, boost_time, joinedHyperboloidBoost, inner_neg_right, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hc]
    dsimp only [k]
    field_simp [hd]
    ring
  rw [joinedHyperboloidBoost, hk, smul_neg, joinedHyperboloidBoost]
  exact add_neg_cancel_right x (k • c)

/-- The Cartesian chart for a fixed hyperbolic center is globally smooth. -/
theorem contDiff_joinedHyperboloidBoost_fixed (c : Space) :
    ContDiff ℝ ∞ (fun x : Space ↦ joinedHyperboloidBoost x c) := by
  unfold joinedHyperboloidBoost joinedHyperboloidTime
  exact contDiff_id.add
    ((((contDiff_id.inner ℝ contDiff_const).div_const _).sub
      ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ by positivity)).smul
      contDiff_const)

/-- Open hyperbolic balls in spatial coordinates. -/
@[expose] def hyperbolicChartBall (c : Space) (r : ℝ) : Set Space :=
  {x | hyperbolicChartDist x c < r}

/-- Closed hyperbolic balls in spatial coordinates. -/
@[expose] def hyperbolicChartClosedBall (c : Space) (r : ℝ) : Set Space :=
  {x | hyperbolicChartDist x c ≤ r}

private theorem continuous_hyperbolicChartDist (c : Space) :
    Continuous (fun x ↦ hyperbolicChartDist x c) :=
  Real.continuous_arsinh.comp (contDiff_joinedHyperboloidBoost_fixed c).continuous.norm

/-- The open hyperbolic balls are measurable in the ambient Cartesian space. -/
theorem measurableSet_hyperbolicChartBall (c : Space) (r : ℝ) :
    MeasurableSet (hyperbolicChartBall c r) :=
  (isOpen_lt (continuous_hyperbolicChartDist c) continuous_const).measurableSet

/-- The closed hyperbolic balls are measurable in the ambient Cartesian space. -/
theorem measurableSet_hyperbolicChartClosedBall (c : Space) (r : ℝ) :
    MeasurableSet (hyperbolicChartClosedBall c r) :=
  (isClosed_le (continuous_hyperbolicChartDist c) continuous_const).measurableSet

private theorem boost_euclideanDist (x c : Space) :
    dist (joinedHyperboloidBoost x c) (0 : Space) = Real.sinh (hyperbolicChartDist x c) := calc
  _ = ‖joinedHyperboloidBoost x c - 0‖ := dist_eq_norm _ _
  _ = ‖joinedHyperboloidBoost x c‖ := congrArg norm (sub_zero _)
  _ = _ := boost_radius x c

private theorem boost_preimage_ball (c : Space) (r : ℝ) :
    (fun x ↦ joinedHyperboloidBoost x c) ⁻¹' ball 0 (Real.sinh r) = hyperbolicChartBall c r := by
  ext x
  change dist (joinedHyperboloidBoost x c) 0 < Real.sinh r ↔ hyperbolicChartDist x c < r
  rw [boost_euclideanDist x c]
  exact Real.sinh_lt_sinh

private theorem boost_preimage_closedBall (c : Space) (r : ℝ) :
    (fun x ↦ joinedHyperboloidBoost x c) ⁻¹' closedBall 0 (Real.sinh r) =
      hyperbolicChartClosedBall c r := by
  ext x
  change dist (joinedHyperboloidBoost x c) 0 ≤ Real.sinh r ↔ hyperbolicChartDist x c ≤ r
  rw [boost_euclideanDist x c]
  exact Real.sinh_le_sinh

/-- Every closed hyperbolic ball is compact in the spatial Cartesian topology. -/
theorem isCompact_hyperbolicChartClosedBall (c : Space) (r : ℝ) :
    IsCompact (hyperbolicChartClosedBall c r) := by
  have heq : hyperbolicChartClosedBall c r =
      (fun x ↦ joinedHyperboloidBoost x (-c)) '' closedBall 0 (Real.sinh r) := by
    rw [← boost_preimage_closedBall]
    ext x
    constructor
    · intro hx
      exact ⟨joinedHyperboloidBoost x c, hx, joinedHyperboloidBoost_neg_inverse x c⟩
    · rintro ⟨y, hy, rfl⟩
      change joinedHyperboloidBoost (joinedHyperboloidBoost y (-c)) c ∈
        closedBall (0 : Space) (Real.sinh r)
      have hi := joinedHyperboloidBoost_neg_inverse y (-c)
      rw [neg_neg] at hi
      rwa [hi]
  rw [heq]
  exact (isCompact_closedBall _ _).image (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous

/-- The cutoff transported to a chart centered at `c`. -/
@[expose] noncomputable def hyperbolicChartCutoff (c : Space) (r : ℝ) (x : Space) : ℝ :=
  hyperbolicChartBump r (joinedHyperboloidBoost x c)

/-- The transported cutoff equals the model bump in recentered coordinates. -/
theorem hyperbolicChartCutoff_inverse (c : Space) (r : ℝ) (x : Space) :
    hyperbolicChartCutoff c r (joinedHyperboloidBoost x (-c)) = hyperbolicChartBump r x := by
  unfold hyperbolicChartCutoff
  congr 1
  simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse x (-c)

/-- The transported cutoff is smooth in the original coordinates. -/
theorem contDiff_hyperbolicChartCutoff (c : Space) (r : ℝ) :
    ContDiff ℝ ∞ (hyperbolicChartCutoff c r) :=
  (contDiff_hyperbolicChartBump r).comp (contDiff_joinedHyperboloidBoost_fixed c)

/-- The transported cutoff equals one on the closed radius-`r` ball. -/
theorem hyperbolicChartCutoff_eq_one {c x : Space} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ hyperbolicChartClosedBall c r) : hyperbolicChartCutoff c r x = 1 := by
  apply hyperbolicChartBump_eq_one hr
  rw [boost_radius, Real.sinh_le_sinh]
  exact hx

/-- The topological support of the transported cutoff lies in the closed
ball of hyperbolic radius `2 * r`. -/
theorem tsupport_hyperbolicChartCutoff_subset {c : Space} {r : ℝ} (hr : 0 < r) :
    tsupport (hyperbolicChartCutoff c r) ⊆ hyperbolicChartClosedBall c (2 * r) := by
  apply closure_minimal _ (isClosed_le (continuous_hyperbolicChartDist c) continuous_const)
  unfold hyperbolicChartCutoff
  change support (hyperbolicChartBump r ∘ fun x ↦ joinedHyperboloidBoost x c) ⊆ _
  rw [support_comp_eq_preimage, support_hyperbolicChartBump hr]
  change _ ⊆ hyperbolicChartClosedBall c (2 * r)
  rw [← boost_preimage_closedBall c (2 * r)]
  apply preimage_mono
  apply ball_subset_closedBall.trans
  apply closedBall_subset_closedBall
  rw [Real.sinh_two_mul]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_cosh r)

/-- In recentered coordinates, the transported cutoff has uniformly rescaled jets. -/
theorem exists_norm_iteratedFDeriv_hyperbolicChartCutoff_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Space) (r : ℝ), 0 < r → ∀ x : Space,
      ‖iteratedFDeriv ℝ j (fun y ↦ hyperbolicChartCutoff c r
        (joinedHyperboloidBoost y (-c))) x‖ ≤ C * r⁻¹ ^ j := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_hyperbolicChartBump_le j
  refine ⟨C, hC, fun c r hr x ↦ ?_⟩
  simp only [hyperbolicChartCutoff_inverse]
  exact h r hr x

private noncomputable def boostLinearPart (x c : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space +
    (((1 + joinedHyperboloidTime c)⁻¹ • innerSL ℝ c) -
      ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x)).smulRight c

private theorem boost_hasFDerivAt (x c : Space) :
    HasFDerivAt (fun z ↦ joinedHyperboloidBoost z c) (boostLinearPart x c) x := by
  have ht : HasFDerivAt joinedHyperboloidTime
      ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x) x := by
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt
      (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)
    change HasFDerivAt joinedHyperboloidTime _ x at h
    refine h.congr_fderiv ?_
    change (1 / (2 * joinedHyperboloidTime x)) • ((2 : ℕ) • innerSL ℝ x) =
      (joinedHyperboloidTime x)⁻¹ • innerSL ℝ x
    rw [two_nsmul, ← two_smul ℝ, smul_smul]
    congr 1
    field_simp [(coverTime_pos x).ne']
  have hl := ((innerSL ℝ c).hasFDerivAt.const_smul (1 + joinedHyperboloidTime c)⁻¹).sub ht
  have hd := (hasFDerivAt_id x).add (hl.smul_const c)
  convert hd using 1
  · funext z
    change z + (⟪z, c⟫_ℝ / (1 + joinedHyperboloidTime c) - joinedHyperboloidTime z) • c =
      z + ((1 + joinedHyperboloidTime c)⁻¹ * ⟪c, z⟫_ℝ - joinedHyperboloidTime z) • c
    rw [real_inner_comm z c, div_eq_inv_mul]
  · ext z
    simp [boostLinearPart]

private theorem det_boostLinearPart (x c : Space) :
    (boostLinearPart x c).det =
      joinedHyperboloidTime (joinedHyperboloidBoost x c) / joinedHyperboloidTime x := by
  let f : Space →L[ℝ] ℝ := (1 + joinedHyperboloidTime c)⁻¹ • innerSL ℝ c -
    (joinedHyperboloidTime x)⁻¹ • innerSL ℝ x
  change LinearMap.det (LinearMap.id + f.toLinearMap.smulRight c) = _
  rw [det_id_add_smulRight_space, boost_time]
  change 1 + ((1 + joinedHyperboloidTime c)⁻¹ * ⟪c, c⟫_ℝ -
    (joinedHyperboloidTime x)⁻¹ * ⟪x, c⟫_ℝ) = _
  rw [real_inner_self_eq_norm_sq]
  rw [show ‖c‖ ^ 2 = (joinedHyperboloidTime c - 1) * (1 + joinedHyperboloidTime c) by
    nlinarith only [coverTime_sq c]]
  have h : 1 + joinedHyperboloidTime c ≠ 0 := by linarith only [coverTime_pos c]
  field_simp [h, (coverTime_pos x).ne']
  ring

/-- Hyperbolic volume is Euclidean volume weighted by the reciprocal time component. -/
@[expose] noncomputable def hyperbolicChartVolume : Measure Space :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (joinedHyperboloidTime x)⁻¹)

/-- The Cartesian boosts preserve the hyperbolic volume of every measurable set. -/
theorem hyperbolicChartVolume_boost_image (c : Space) {s : Set Space} (hs : MeasurableSet s) :
    hyperbolicChartVolume ((fun x ↦ joinedHyperboloidBoost x c) '' s) =
      hyperbolicChartVolume s := by
  let f := fun x ↦ joinedHyperboloidBoost x c
  have hd : ∀ x ∈ s, HasFDerivWithinAt f (boostLinearPart x c) s x :=
    fun x _ ↦ (boost_hasFDerivAt x c).hasFDerivWithinAt
  have hinv : LeftInverse (fun x ↦ joinedHyperboloidBoost x (-c)) f :=
    fun x ↦ joinedHyperboloidBoost_neg_inverse x c
  have hi := hinv.injective.injOn (s := s)
  have hmeas := measurable_image_of_fderivWithin hs hd hi
  rw [hyperbolicChartVolume, withDensity_apply _ hmeas, withDensity_apply _ hs,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hi]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [det_boostLinearPart, abs_of_pos (div_pos (coverTime_pos _) (coverTime_pos _)),
    ← ENNReal.ofReal_mul (div_nonneg (coverTime_pos _).le (coverTime_pos _).le)]
  congr 1
  change (joinedHyperboloidTime (f x) / joinedHyperboloidTime x) *
    (joinedHyperboloidTime (f x))⁻¹ = (joinedHyperboloidTime x)⁻¹
  field_simp [(coverTime_pos (f x)).ne', (coverTime_pos x).ne']

/-- Ball volume is independent of the hyperbolic chart center. -/
theorem hyperbolicChartVolume_ball (c : Space) (r : ℝ) :
    hyperbolicChartVolume (hyperbolicChartBall c r) =
      hyperbolicChartVolume (ball 0 (Real.sinh r)) := by
  have hinv : RightInverse (fun x ↦ joinedHyperboloidBoost x (-c))
      (fun x ↦ joinedHyperboloidBoost x c) := fun x ↦ by
    simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse x (-c)
  have heq : (fun x ↦ joinedHyperboloidBoost x c) '' hyperbolicChartBall c r =
      ball 0 (Real.sinh r) := by
    rw [← boost_preimage_ball]
    exact image_preimage_eq _ hinv.surjective
  rw [← heq, hyperbolicChartVolume_boost_image c (measurableSet_hyperbolicChartBall c r)]

private theorem hyperbolicChartVolume_le_volume : hyperbolicChartVolume ≤ volume := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hyperbolicChartVolume, withDensity_apply _ hs, ← setLIntegral_one s]
  apply lintegral_mono
  intro x
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have ht : 1 ≤ joinedHyperboloidTime x := Real.le_sqrt_of_sq_le (by
    rw [one_pow]
    exact le_add_of_nonneg_right (sq_nonneg (‖x‖)))
  exact inv_le_one_of_one_le₀ ht

private theorem cartesianBallVolume (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Space).real (ball 0 r) =
      r ^ 3 * (volume : Measure Space).real (ball 0 1) := by
  rw [Measure.real, Measure.addHaar_ball volume _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin, Measure.real]

private theorem hyperbolicChartVolume_lower {r : ℝ} (hr : 0 < r) (hR : r ≤ 1)
    (c : Space) :
    (Real.cosh 1)⁻¹ * ((r / 2) ^ 3 * (volume : Measure Space).real (ball 0 1)) ≤
      hyperbolicChartVolume.real (hyperbolicChartBall c (r / 2)) := by
  simp only [Measure.real, hyperbolicChartVolume_ball]
  let B := ball (0 : Space) (Real.sinh (r / 2))
  have hB : ∀ x ∈ B, joinedHyperboloidTime x ≤ Real.cosh 1 := by
    intro x hx
    have hnorm : ‖x‖ ≤ Real.sinh (r / 2) :=
      (by simpa only [B, mem_ball_iff_norm, sub_zero] using hx : ‖x‖ < Real.sinh (r / 2)).le
    rw [joinedHyperboloidTime, ← Real.cosh_arsinh]
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (norm_nonneg x)), abs_one]
    rw [← Real.arsinh_sinh 1]
    exact Real.arsinh_le_arsinh.mpr (hnorm.trans (Real.sinh_le_sinh.mpr (by linarith only [hR])))
  have hl : ENNReal.ofReal (Real.cosh 1)⁻¹ * volume B ≤ hyperbolicChartVolume B := by
    rw [← setLIntegral_const, hyperbolicChartVolume, withDensity_apply _ measurableSet_ball]
    exact setLIntegral_mono' measurableSet_ball fun x hx ↦
      ENNReal.ofReal_le_ofReal (inv_anti₀ (coverTime_pos x) (hB x hx))
  have hu : hyperbolicChartVolume B ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt ((hyperbolicChartVolume_le_volume B).trans_lt measure_ball_lt_top)
  have hh := ENNReal.toReal_mono hu hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.cosh_pos _).le)] at hh
  have hsb := Real.self_le_sinh_iff.mpr (show 0 ≤ r / 2 by positivity)
  have hm : (volume : Measure Space).real (ball 0 (r / 2)) ≤ volume.real B :=
    measureReal_mono (ball_subset_ball hsb) measure_ball_lt_top.ne
  rw [cartesianBallVolume _ (by positivity)] at hm
  exact (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (Real.cosh_pos _).le)).trans hh

private theorem sinh_le_mul_cosh {s R : ℝ} (hs : 0 < s) (hR : s ≤ R) :
    Real.sinh s ≤ s * Real.cosh R := by
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hs
    Real.continuous_sinh.continuousOn (fun x _ ↦ Real.hasDerivAt_sinh x)
  rw [Real.sinh_zero, sub_zero, sub_zero] at heq
  have htR := ht.2.le.trans hR
  have hc : Real.cosh t ≤ Real.cosh R := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg ht.1.le, abs_of_nonneg (hs.le.trans hR)]
    exact htR)
  rw [heq] at hc
  simpa only [mul_comm] using (div_le_iff₀ hs).mp hc

private theorem hyperbolicChartVolume_upper {r : ℝ} (hr : 0 < r) (hR : r ≤ 1)
    (c : Space) :
    hyperbolicChartVolume.real (hyperbolicChartBall c (5 * r / 2)) ≤
      ((5 * r / 2) * Real.cosh (5 / 2)) ^ 3 * (volume : Measure Space).real (ball 0 1) := by
  have hs : 0 < 5 * r / 2 := by positivity
  have hrad : Real.sinh (5 * r / 2) ≤ (5 * r / 2) * Real.cosh (5 / 2) :=
    sinh_le_mul_cosh hs (by linarith only [hR])
  have hvol := (hyperbolicChartVolume_le_volume (ball 0 (Real.sinh (5 * r / 2)))).trans
    (measure_mono (ball_subset_ball hrad))
  have hm := ENNReal.toReal_mono measure_ball_lt_top.ne hvol
  rw [← hyperbolicChartVolume_ball c, ← Measure.real, ← Measure.real,
    cartesianBallVolume _ (mul_nonneg hs.le (Real.cosh_pos _).le)] at hm
  exact hm

/-- Every closed inner hyperbolic ball has a finite cover by open radius-`r` balls.
The closed radius-`2r` support balls lie in the open outer ball and their indicators
have uniformly bounded sum for `0 < r ≤ 1`. -/
theorem exists_hyperbolicChart_cover :
    ∃ N : ℝ, ∀ (a : Space) (R R' r : ℝ), 0 < r → r ≤ 1 → R + 2 * r < R' →
      ∃ t : Finset Space, (↑t : Set Space) ⊆ hyperbolicChartClosedBall a R ∧
        (↑t : Set Space).Pairwise (fun x y ↦ r ≤ hyperbolicChartDist x y) ∧
        (∀ x ∈ hyperbolicChartClosedBall a R, ∃ c ∈ t, x ∈ hyperbolicChartBall c r) ∧
        (∀ c : t, hyperbolicChartClosedBall c (2 * r) ⊆ hyperbolicChartBall a R') ∧
        (∀ x : Space, ∑ c : t,
          (hyperbolicChartClosedBall c (2 * r)).indicator (fun _ ↦ (1 : ℝ)) x ≤ N) := by
  let N := Real.cosh 1 * (5 * Real.cosh (5 / 2)) ^ 3
  refine ⟨N, fun a R R' r hr hr1 hmargin ↦ ?_⟩
  obtain ⟨t, ht, hsep, hcover⟩ := exists_finset_separated_cover_of_isCompact
    (isCompact_hyperbolicChartClosedBall a R) hyperbolicChartDist continuous_hyperbolicChartDist
    hyperbolicChartDist_self hyperbolicChartDist_comm hyperbolicChartDist_triangle hr
  refine ⟨t, ht, hsep, hcover, ?_, ?_⟩
  · intro c x hx
    have hxc : hyperbolicChartDist x c ≤ 2 * r := hx
    have hca : hyperbolicChartDist c a ≤ R := ht c.property
    change hyperbolicChartDist x a < R'
    linarith only [hxc, hca, hmargin, hyperbolicChartDist_triangle x c a]
  · intro x
    let V := (volume : Measure Space).real (ball 0 1)
    let m := (Real.cosh 1)⁻¹ * ((r / 2) ^ 3 * V)
    have hV : 0 < V := ENNReal.toReal_pos
      (measure_ball_pos volume (0 : Space) zero_lt_one).ne' measure_ball_lt_top.ne
    have hm : 0 < m :=
      mul_pos (inv_pos.mpr (Real.cosh_pos _)) (mul_pos (pow_pos (by positivity) _) hV)
    apply sum_indicator_closedBall_le_of_packing hyperbolicChartVolume hyperbolicChartDist
      (fun c : t ↦ (c : Space)) hyperbolicChartDist_comm hyperbolicChartDist_triangle
      (r := r) (m := m) (N := N)
    · intro i j hij
      exact hsep i.property j.property fun heq ↦ hij (Subtype.ext heq)
    · exact fun i ↦ measurableSet_hyperbolicChartBall i _
    · exact hm
    · exact fun i ↦ hyperbolicChartVolume_lower hr hr1 i
    · intro y
      change hyperbolicChartVolume (hyperbolicChartBall y (5 * r / 2)) ≠ ⊤
      rw [hyperbolicChartVolume_ball y]
      exact ne_of_lt ((hyperbolicChartVolume_le_volume _).trans_lt measure_ball_lt_top)
    · intro y
      refine (hyperbolicChartVolume_upper hr hr1 y).trans_eq ?_
      dsimp only [N, m, V]
      field_simp [(Real.cosh_pos 1).ne']

/-- The radius-`2r` support sets give measurable indicators for summing local integrals. -/
theorem sum_integral_hyperbolicChartClosedBall_le {ι : Type*} [Fintype ι]
    {μ : Measure Space} (c : ι → Space) (r : ℝ) {N : ℝ}
    (hN : ∀ x : Space, ∑ i, (hyperbolicChartClosedBall (c i) (2 * r)).indicator
      (fun _ ↦ (1 : ℝ)) x ≤ N) {w : Space → ℝ} (hw : Integrable w μ)
    (hw₀ : ∀ᵐ x ∂μ, 0 ≤ w x) :
    (∑ i, ∫ x, (hyperbolicChartClosedBall (c i) (2 * r)).indicator w x ∂μ) ≤
      N * ∫ x, w x ∂μ :=
  sum_integral_indicator_le_of_overlap _ (fun i ↦ measurableSet_hyperbolicChartClosedBall (c i) _)
    hw hw₀ (Filter.Eventually.of_forall hN)


/-- The weight (5.11) in regular hyperboloid coordinates. For the cutoff of the paper, its vanishing
at the pole makes the angular factor irrelevant there. -/
@[expose] noncomputable def hyperbolicBallRho (ε : ℝ) (N : ℕ) (ψ : ℝ → ℝ)
    (ystar x : Space) : ℝ :=
  (1 + ε ^ (2 * N) * ψ (Real.arsinh ‖x‖) *
    Real.exp ((2 - 2 * ε ^ 3) * Real.arsinh ‖x‖) * ‖‖x‖⁻¹ • x - ystar‖ ^ 2)⁻¹

/-- The angular envelope is positive for a nonnegative radial cutoff. -/
theorem hyperbolicBallRho_pos (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ}
    (hψ : ∀ s, 0 ≤ ψ s) (ystar x : Space) :
    0 < hyperbolicBallRho ε N ψ ystar x := by
  unfold hyperbolicBallRho
  have hpow : 0 ≤ ε ^ (2 * N) := by rw [pow_mul]; positivity
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg (mul_nonneg hpow (hψ _)) (Real.exp_pos _).le) (sq_nonneg _)))

private theorem boost_pole (c : Space) : joinedHyperboloidBoost 0 (-c) = c := by
  simp [joinedHyperboloidBoost, joinedHyperboloidTime]

/-- The angular envelope is uniformly comparable to its central value when the
chart radius times its logarithmic gradient bound is bounded. The factor
`2 * cosh 2` converts a closed hyperbolic support radius `2r` to a Cartesian radius. -/
theorem hyperbolicBallRho_comparable_on_chart
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar c : Space)
    {r B A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * r) * Real.cosh 2) ≤ A)
    (hd : ∀ y ∈ closedBall (0 : Space) (Real.sinh (2 * r)),
      DifferentiableAt ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ y ∈ closedBall (0 : Space) (Real.sinh (2 * r)),
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    {x : Space} (hx : x ∈ hyperbolicChartClosedBall c (2 * r)) :
    Real.exp (-A) * hyperbolicBallRho ε N ψ ystar c ≤ hyperbolicBallRho ε N ψ ystar x ∧
    hyperbolicBallRho ε N ψ ystar x ≤ Real.exp A * hyperbolicBallRho ε N ψ ystar c := by
  let w := fun y ↦ hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost y (-c))
  have hs : 0 < 2 * r := by positivity
  have hx' : joinedHyperboloidBoost x c ∈ closedBall (0 : Space) (Real.sinh (2 * r)) := by
    rwa [← boost_preimage_closedBall] at hx
  have hb : B * Real.sinh (2 * r) ≤ A :=
    (mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hs (by linarith only [hr1])) hB).trans hscale
  have h := chart_weight_comparable_of_log_fderiv_le (w := w)
    (Real.sinh_nonneg_iff.mpr hs.le) hB hb (fun _ _ ↦ hyperbolicBallRho_pos ε N hψ ystar _)
    hd hgrad hx'
  simpa only [w, joinedHyperboloidBoost_neg_inverse, boost_pole] using h

/-- A reciprocal polynomial bound on the logarithmic gradient gives the
required scale bound on charts of polynomial radius. -/
theorem hyperbolicChart_log_gradient_scale_of_pow {ε r C : ℝ} (k : ℕ)
    (hε : 0 < ε) (hC : 0 ≤ C) (hr : (2 * r) * Real.cosh 2 ≤ ε ^ k) :
    (C * ε⁻¹ ^ k) * ((2 * r) * Real.cosh 2) ≤ C := calc
  _ ≤ (C * ε⁻¹ ^ k) * ε ^ k := mul_le_mul_of_nonneg_left hr (by positivity)
  _ = C := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, mul_one]

/-- The actual topological supports also satisfy the indicator bound supplied by the
closed support balls. -/
theorem sum_integral_hyperbolicChartCutoff_support_le {ι : Type*} [Fintype ι]
    {μ : Measure Space} (c : ι → Space) {r : ℝ} (hr : 0 < r) {N : ℝ}
    (hN : ∀ x : Space, ∑ i, (hyperbolicChartClosedBall (c i) (2 * r)).indicator
      (fun _ ↦ (1 : ℝ)) x ≤ N) {w : Space → ℝ} (hw : Integrable w μ)
    (hw₀ : ∀ᵐ x ∂μ, 0 ≤ w x) :
    (∑ i, ∫ x, (tsupport (hyperbolicChartCutoff (c i) r)).indicator w x ∂μ) ≤
      N * ∫ x, w x ∂μ := by
  apply sum_integral_indicator_le_of_overlap _
    (fun _ ↦ isClosed_closure.measurableSet) hw hw₀
  filter_upwards with x
  apply (Finset.sum_le_sum fun i _ ↦ ?_).trans (hN x)
  exact Set.indicator_le_indicator_of_subset
    (tsupport_hyperbolicChartCutoff_subset hr) (fun _ ↦ zero_le_one) x

end NLW
