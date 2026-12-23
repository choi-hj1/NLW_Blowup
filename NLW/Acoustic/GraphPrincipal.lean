module

public import NLW.Acoustic.GraphWavePullback
public import NLW.Acoustic.GraphProfileBounds
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! # The principal coefficients of the wave operator in physical graph coordinates -/

public section

open scoped BigOperators ContDiff RealInnerProductSpace

namespace NLW

/-- Coordinate directions in the graph chart, with time at index zero. -/
@[expose] noncomputable def graphCoordinateDirection : Fin 4 → ℝ × Space :=
  Fin.cases (1, 0) (fun i => (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

/-- Coordinate projections in the graph chart, with time at index zero. -/
@[expose] noncomputable def graphCoordinateComponent : Fin 4 → (ℝ × Space →L[ℝ] ℝ) :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ Space)
    (fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Space))

/-- The coefficient of an ordered Hessian entry is the Cartesian time product
minus the sum of the Cartesian spatial products. -/
@[expose] noncomputable def graphPrincipalCoefficient (ψ : ℝ × Space → ℝ)
    (j k : Fin 4) (z : ℝ × Space) : ℝ :=
  graphCoordinateComponent j (graphPhysicalVector ψ (1, 0) z) *
    graphCoordinateComponent k (graphPhysicalVector ψ (1, 0) z) -
  ∑ i : Fin 3,
    let v := ((0, EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ × Space)
    graphCoordinateComponent j (graphPhysicalVector ψ v z) *
      graphCoordinateComponent k (graphPhysicalVector ψ v z)

/-- The coefficient of the pure time derivative is the signed trace of the
squared graph-time components. -/
theorem graph_principal_coefficient_time_time (ψ : ℝ × Space → ℝ) (z : ℝ × Space) :
    graphPrincipalCoefficient ψ 0 0 z =
      (graphPhysicalVector ψ (1, 0) z).1 ^ 2 -
        ∑ i : Fin 3, (graphPhysicalVector ψ (0, EuclideanSpace.basisFun (Fin 3) ℝ i) z).1 ^ 2 := by
  simp only [graphPrincipalCoefficient, graphCoordinateComponent, Fin.cases_zero,
    ContinuousLinearMap.coe_fst', pow_two]

/-- The coefficient of the ordered time-space Hessian entry. -/
theorem graph_principal_coefficient_time_space (ψ : ℝ × Space → ℝ) (z : ℝ × Space) (j : Fin 3) :
    graphPrincipalCoefficient ψ 0 j.succ z =
      (graphPhysicalVector ψ (1, 0) z).1 * (graphPhysicalVector ψ (1, 0) z).2 j -
        ∑ i : Fin 3,
          let v := graphPhysicalVector ψ (0, EuclideanSpace.basisFun (Fin 3) ℝ i) z
          v.1 * v.2 j := by
  rfl

/-- The coefficient of the ordered spatial Hessian entry. -/
theorem graph_principal_coefficient_space_space (ψ : ℝ × Space → ℝ) (z : ℝ × Space)
    (j k : Fin 3) :
    graphPrincipalCoefficient ψ j.succ k.succ z =
      (graphPhysicalVector ψ (1, 0) z).2 j * (graphPhysicalVector ψ (1, 0) z).2 k -
        ∑ i : Fin 3,
          let v := graphPhysicalVector ψ (0, EuclideanSpace.basisFun (Fin 3) ℝ i) z
          v.2 j * v.2 k := by
  rfl

/-- Reversing the order of the indices gives the same principal coefficient. -/
theorem graph_principal_coefficient_comm (ψ : ℝ × Space → ℝ) (z : ℝ × Space) (j k : Fin 4) :
    graphPrincipalCoefficient ψ j k z = graphPrincipalCoefficient ψ k j z := by
  simp only [graphPrincipalCoefficient, mul_comm]

private theorem sum_graph_coordinate_components (v : ℝ × Space) :
    ∑ j : Fin 4, graphCoordinateComponent j v • graphCoordinateDirection j = v := by
  rw [Fin.sum_univ_succ]
  have hspace : ∑ i : Fin 3, v.2 i • EuclideanSpace.basisFun (Fin 3) ℝ i = v.2 := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v.2
  have hsum : ∑ i : Fin 3, graphCoordinateComponent i.succ v • graphCoordinateDirection i.succ =
      ((0, v.2) : ℝ × Space) := by
    simp only [graphCoordinateDirection, graphCoordinateComponent, Fin.cases_succ,
      Prod.smul_mk, smul_zero]
    change ∑ i : Fin 3, ((0, v.2 i • EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ × Space) = _
    exact Prod.ext (by simp only [Prod.fst_sum, Finset.sum_const_zero])
      (by simpa only [Prod.snd_sum] using hspace)
  rw [hsum]
  simp only [graphCoordinateDirection, graphCoordinateComponent, Fin.cases_zero,
    ContinuousLinearMap.coe_fst', Prod.smul_mk, smul_eq_mul, mul_one, smul_zero,
    Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

private theorem bilinear_apply_eq_sum
    (B : (ℝ × Space) →L[ℝ] (ℝ × Space) →L[ℝ] ℝ) (v : ℝ × Space) :
    B v v = ∑ j : Fin 4, ∑ k : Fin 4,
      (graphCoordinateComponent j v * graphCoordinateComponent k v) *
        B (graphCoordinateDirection j) (graphCoordinateDirection k) := by
  have hexpand (L : (ℝ × Space) →L[ℝ] ℝ) :
      L v = ∑ j : Fin 4, graphCoordinateComponent j v * L (graphCoordinateDirection j) := by
    conv_lhs => rw [← sum_graph_coordinate_components v]
    simp only [map_sum, map_smul, smul_eq_mul]
  calc
    B v v = ∑ j : Fin 4, graphCoordinateComponent j v * B (graphCoordinateDirection j) v :=
      hexpand (B.flip v)
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hexpand (B (graphCoordinateDirection j)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- The first-order term from differentiating the graph velocity fields. -/
@[expose] noncomputable def graphWaveFirstOrder (ψ U : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  fderiv ℝ U z (fderiv ℝ (graphPhysicalVector ψ (1, 0)) z (graphPhysicalVector ψ (1, 0) z)) -
    ∑ i : Fin 3,
      let v := ((0, EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ × Space)
      fderiv ℝ U z (fderiv ℝ (graphPhysicalVector ψ v) z (graphPhysicalVector ψ v z))

/-- The graph wave operator is the contraction of the coordinate Hessian with
the principal coefficient matrix, plus the term linear in the first derivative. -/
theorem graph_wave_operator_eq_principal_add_first_order {ψ U : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hU : ContDiffAt ℝ 2 U z)
    (hw : phaseGraphSlope 1 ψ z ≠ 0) :
    graphWaveOperator ψ U z =
      (∑ j : Fin 4, ∑ k : Fin 4, graphPrincipalCoefficient ψ j k z *
        fderiv ℝ (fderiv ℝ U) z (graphCoordinateDirection j) (graphCoordinateDirection k)) +
      graphWaveFirstOrder ψ U z := by
  let B := fderiv ℝ (fderiv ℝ U) z
  have hD : DifferentiableAt ℝ (fderiv ℝ U) z :=
    (hU.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have hsecond (v : ℝ × Space) :
      graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v U) z =
        fderiv ℝ U z (fderiv ℝ (graphPhysicalVector ψ v) z (graphPhysicalVector ψ v z)) +
          B (graphPhysicalVector ψ v z) (graphPhysicalVector ψ v z) := by
    unfold graphPhysicalDerivative
    rw [fderiv_clm_apply hD
      ((contDiffAt_graphPhysicalVector hψ hw v).differentiableAt (by simp))]
    rfl
  simp only [graphWaveOperator, hsecond, graphWaveFirstOrder, Finset.sum_add_distrib]
  rw [add_sub_add_comm, add_comm]
  congr 1
  simp only [bilinear_apply_eq_sum, graphPrincipalCoefficient, sub_mul, Finset.sum_mul,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The pure time coefficient is the squared physical graph mass whenever
the Lorentzian radicand is nonnegative. -/
theorem graph_principal_coefficient_time_time_eq_mass_sq {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : DifferentiableAt ℝ ψ z) (hrad : 0 ≤ physicalGraphRadicand ψ z) :
    graphPrincipalCoefficient ψ 0 0 z = physicalGraphMass ψ z ^ 2 := by
  rcases z with ⟨a, y⟩
  let g := gradient (fun u => ψ (a, u)) y
  have hgrad (v : Space) : fderiv ℝ ψ (a, y) (0, v) = ⟪g, v⟫ := by
    rw [show ⟪g, v⟫ = fderiv ℝ (fun u => ψ (a, u)) y v from inner_gradient_left]
    exact (DFunLike.congr_fun
      (hψ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right a y)).fderiv v).symm
  rw [graph_principal_coefficient_time_time]
  simp only [graphPhysicalVector, one_smul, zero_add, zero_smul, add_zero, zero_sub,
    hgrad, neg_div, even_two.neg_pow, div_pow, ← Finset.sum_div,
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left, ← sub_div]
  change physicalGraphRadicand ψ (a, y) /
    (Real.exp (-(a + ψ (a, y))) * phaseGraphSlope 1 ψ (a, y)) ^ 2 = _
  simp only [physicalGraphMass, mul_pow, Real.sq_sqrt hrad, Real.exp_neg,
    inv_pow, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- All principal coefficients are smooth wherever the graph is smooth and
its slope is nonzero. -/
theorem contDiffAt_graph_principal_coefficient {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0) (j k : Fin 4) :
    ContDiffAt ℝ ∞ (graphPrincipalCoefficient ψ j k) z := by
  have hproduct (v : ℝ × Space) :
      ContDiffAt ℝ ∞ (fun r => graphCoordinateComponent j (graphPhysicalVector ψ v r) *
        graphCoordinateComponent k (graphPhysicalVector ψ v r)) z := by
    have hv := contDiffAt_graphPhysicalVector hψ hw v
    exact (((graphCoordinateComponent j).contDiff.contDiffAt).comp z hv).mul
      (((graphCoordinateComponent k).contDiff.contDiffAt).comp z hv)
  exact (hproduct (1, 0)).sub (ContDiffAt.sum fun i _ =>
    hproduct (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

/-- A positive timelike gap and positive slope make the canonical graph mass
and the pure time coefficient strictly positive. -/
theorem graph_time_coefficient_pos_of_timelike_gap {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    {ε : ℝ} (hψ : DifferentiableAt ℝ ψ z) (hε : 0 < ε)
    (hgap : let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫) (hw : 0 < phaseGraphSlope 1 ψ z) :
    0 < physicalGraphMass ψ z ∧ 0 < graphPrincipalCoefficient ψ 0 0 z := by
  have hrad := (pow_pos hε 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap hε.le hgap)
  have hm : 0 < physicalGraphMass ψ z :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hrad) hw)
  rw [graph_principal_coefficient_time_time_eq_mass_sq hψ hrad.le]
  exact ⟨hm, pow_pos hm 2⟩

/-- An upper slope bound gives a quantitative lower bound on the pure time
coefficient after scaling out the square of the physical time. -/
theorem scaled_graph_time_coefficient_lower {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    {ε wMax : ℝ} (hψ : DifferentiableAt ℝ ψ z) (hε : 0 < ε)
    (hgap : let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : 0 < phaseGraphSlope 1 ψ z) (hhi : phaseGraphSlope 1 ψ z ≤ wMax) :
    (ε / wMax) ^ 2 ≤
      Real.exp (-(z.1 + ψ z)) ^ 2 * graphPrincipalCoefficient ψ 0 0 z := by
  have hrad := sq_le_physicalGraphRadicand_of_timelike_gap hε.le hgap
  have hroot := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_sq hε.le] at hroot
  have hmass : ε / wMax ≤ Real.exp (-(z.1 + ψ z)) * physicalGraphMass ψ z := by
    rw [exp_neg_mul_physicalGraphMass]
    exact (div_le_div_of_nonneg_left hε.le hw hhi).trans
      (div_le_div_of_nonneg_right hroot hw.le)
  rw [graph_principal_coefficient_time_time_eq_mass_sq hψ ((sq_nonneg ε).trans hrad), ← mul_pow]
  exact pow_le_pow_left₀ (div_nonneg hε.le (hw.le.trans hhi)) hmass 2

/-- Dividing by the squared graph mass gives a unit coefficient on the pure
second time derivative. -/
theorem graph_time_coefficient_div_mass_sq {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    {ε : ℝ} (hψ : DifferentiableAt ℝ ψ z) (hε : 0 < ε)
    (hgap : let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫) (hw : 0 < phaseGraphSlope 1 ψ z) :
    graphPrincipalCoefficient ψ 0 0 z / physicalGraphMass ψ z ^ 2 = 1 := by
  have hrad := (pow_pos hε 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap hε.le hgap)
  have hm := (graph_time_coefficient_pos_of_timelike_gap hψ hε hgap hw).1
  rw [graph_principal_coefficient_time_time_eq_mass_sq hψ hrad.le,
    div_self (pow_ne_zero 2 hm.ne')]

/-- The normalized wave operator has a unit pure time term, twice each ordered
time-space term, all ordered spatial terms, and the scaled first-order term. -/
theorem graph_wave_operator_div_mass_sq {ψ U : ℝ × Space → ℝ} {z : ℝ × Space}
    {ε : ℝ} (hψ : ContDiffAt ℝ ∞ ψ z) (hU : ContDiffAt ℝ 2 U z) (hε : 0 < ε)
    (hgap : let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫) (hw : 0 < phaseGraphSlope 1 ψ z) :
    graphWaveOperator ψ U z / physicalGraphMass ψ z ^ 2 =
      fderiv ℝ (fderiv ℝ U) z (1, 0) (1, 0) +
      2 * (∑ j : Fin 3, (graphPrincipalCoefficient ψ 0 j.succ z / physicalGraphMass ψ z ^ 2) *
        fderiv ℝ (fderiv ℝ U) z (1, 0) (graphCoordinateDirection j.succ)) +
      (∑ j : Fin 3, ∑ k : Fin 3,
        (graphPrincipalCoefficient ψ j.succ k.succ z / physicalGraphMass ψ z ^ 2) *
          fderiv ℝ (fderiv ℝ U) z (graphCoordinateDirection j.succ)
            (graphCoordinateDirection k.succ)) +
      graphWaveFirstOrder ψ U z / physicalGraphMass ψ z ^ 2 := by
  have hunit := graph_time_coefficient_div_mass_sq (hψ.differentiableAt (by simp)) hε hgap hw
  have hsymm := hU.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [graph_wave_operator_eq_principal_add_first_order hψ hU hw.ne', add_div]
  simp_rw [Finset.sum_div, mul_div_right_comm]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := 3), hunit, one_mul, Finset.sum_add_distrib]
  have hmixed (j : Fin 3) :
      graphPrincipalCoefficient ψ j.succ 0 z / physicalGraphMass ψ z ^ 2 *
          fderiv ℝ (fderiv ℝ U) z (graphCoordinateDirection j.succ) (graphCoordinateDirection 0) =
        graphPrincipalCoefficient ψ 0 j.succ z / physicalGraphMass ψ z ^ 2 *
          fderiv ℝ (fderiv ℝ U) z (graphCoordinateDirection 0) (graphCoordinateDirection j.succ) := by
    rw [graph_principal_coefficient_comm ψ z j.succ 0, hsymm.eq]
  simp_rw [hmixed]
  have hzero : graphCoordinateDirection 0 = (1, 0) := rfl
  rw [hzero]
  ring

/-- The normalized coefficients are smooth under the timelike gap and positive
slope assumptions, locally at any smooth graph point. -/
theorem contDiffAt_graph_principal_coefficient_div_mass_sq {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    {ε : ℝ} (hψ : ContDiffAt ℝ ∞ ψ z) (hε : 0 < ε)
    (hgap : let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫) (hw : 0 < phaseGraphSlope 1 ψ z) (j k : Fin 4) :
    ContDiffAt ℝ ∞ (fun r => graphPrincipalCoefficient ψ j k r / physicalGraphMass ψ r ^ 2) z := by
  have hrad := (pow_pos hε 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap hε.le hgap)
  have hm := (graph_time_coefficient_pos_of_timelike_gap
    (hψ.differentiableAt (by simp)) hε hgap hw).1
  exact (contDiffAt_graph_principal_coefficient hψ hw.ne' j k).div
    (((contDiffAt_physicalGraphMass_sigma 2 hψ hrad hw).1).pow 2) (pow_ne_zero 2 hm.ne')

end NLW

end
