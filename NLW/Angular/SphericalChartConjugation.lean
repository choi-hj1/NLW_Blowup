module

public import NLW.Angular.ChartDensity
public import NLW.Angular.ProjectionLaplacian
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The angular Laplacian in density coordinates

The projection chart has a rank-one second-order correction. Conjugation by
the half-density changes its first-order term and adds a scalar potential.
-/

public section

open scoped ContDiff BigOperators InnerProductSpace Topology
open Filter Set

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The square of the normalized height in the projection chart. -/
@[expose] noncomputable def chartHeightFactor (R : ℝ) (z : Plane) : ℝ :=
  1 - (R ^ 2)⁻¹ * ‖z‖ ^ 2

/-- The reciprocal half-density on the open projection disk. -/
@[expose] noncomputable def chartInvHalfDensity (R : ℝ) (z : Plane) : ℝ :=
  chartHeightFactor R z ^ (1 / 4 : ℝ)

/-- The scalar potential after conjugating the negative spherical Laplacian. -/
@[expose] noncomputable def chartConjugationPotential (R : ℝ) (z : Plane) : ℝ :=
  (R ^ 2)⁻¹ * (3 + (chartHeightFactor R z)⁻¹) / 4

private theorem chartHeightFactor_pos {R : ℝ} {z : Plane} (hz : ‖z‖ < R) :
    0 < chartHeightFactor R z := by
  have hR := (norm_nonneg z).trans_lt hz
  rw [chartHeightFactor, inv_mul_eq_div, sub_pos, div_lt_one (sq_pos_of_pos hR)]
  exact pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero

/-- In the scaled orthogonal projection chart the density is the normalized
height to the power `-1/2`. -/
theorem projection_chart_density_eq_rpow {R : ℝ} {z : Plane} (hz : ‖z‖ < R) :
    projectionChartDensity R z = chartHeightFactor R z ^ (-(1 / 2) : ℝ) := by
  have hR := (norm_nonneg z).trans_lt hz
  have hs := chartHeightFactor_pos hz
  have hheight := projection_chart_height_pos hz
  have hh : projectionChartHeight R z = R * Real.sqrt (chartHeightFactor R z) := by
    apply (sq_eq_sq₀ hheight.le (mul_nonneg hR.le (Real.sqrt_nonneg _))).mp
    rw [projection_chart_height_sq hz.le, mul_pow, Real.sq_sqrt hs.le, chartHeightFactor]
    field_simp
  rw [projection_chart_density_eq hR hz, hh, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  field_simp

/-- The reciprocal half-density is the density to the power `-1/2`. -/
theorem chart_inv_half_density_eq {R : ℝ} {z : Plane} (hz : ‖z‖ < R) :
    chartInvHalfDensity R z = projectionChartDensity R z ^ (-(1 / 2) : ℝ) := by
  unfold chartInvHalfDensity
  rw [projection_chart_density_eq_rpow hz, ← Real.rpow_mul (chartHeightFactor_pos hz).le]
  congr 1
  norm_num

private theorem hasFDerivAt_chartHeightFactor (R : ℝ) (z : Plane) :
    HasFDerivAt (chartHeightFactor R) ((-2 * (R ^ 2)⁻¹) • innerSL ℝ z) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul ((R ^ 2)⁻¹)).const_sub 1
  apply h.congr_fderiv
  ext v
  simp [smul_eq_mul]
  ring

private theorem contDiff_chartHeightFactor {n : WithTop ℕ∞} (R : ℝ) :
    ContDiff ℝ n (chartHeightFactor R) :=
  contDiff_const.sub (contDiff_const.mul ((contDiff_id (E := Plane) (n := n)).norm_sq ℝ))

private theorem contDiffAt_chartInvHalfDensity {n : WithTop ℕ∞} {R : ℝ} {z : Plane}
    (hz : ‖z‖ < R) : ContDiffAt ℝ n (chartInvHalfDensity R) z :=
  (contDiff_chartHeightFactor R).contDiffAt.rpow_const_of_ne (chartHeightFactor_pos hz).ne'

private theorem chartInvHalfDensity_fderiv {R : ℝ} {z : Plane} (hz : ‖z‖ < R) (v : Plane) :
    fderiv ℝ (chartInvHalfDensity R) z v =
      (-(R ^ 2)⁻¹ / 2) * chartHeightFactor R z ^ (-(3 / 4) : ℝ) * ⟪z, v⟫_ℝ := by
  have hd := (hasFDerivAt_chartHeightFactor R z).rpow_const (p := (1 / 4 : ℝ))
    (Or.inl (chartHeightFactor_pos hz).ne')
  unfold chartInvHalfDensity
  rw [hd.fderiv]
  change (1 / 4 * chartHeightFactor R z ^ ((1 / 4 : ℝ) - 1)) *
    ((-2 * (R ^ 2)⁻¹) * ⟪z, v⟫_ℝ) = _
  rw [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num]
  ring

private theorem hessian_diag_eq (f : Plane → ℝ) {z : Plane} (hf : ContDiffAt ℝ 2 f z)
    (v : Plane) :
    iteratedFDeriv ℝ 2 f z ![v, v] = fderiv ℝ (fun y => fderiv ℝ f y v) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

private theorem chartInvHalfDensity_hessian {R : ℝ} {z : Plane} (hz : ‖z‖ < R) (v : Plane) :
    iteratedFDeriv ℝ 2 (chartInvHalfDensity R) z ![v, v] =
      (-(R ^ 2)⁻¹ / 2) * chartHeightFactor R z ^ (-(3 / 4) : ℝ) * ‖v‖ ^ 2 -
        (3 * ((R ^ 2)⁻¹) ^ 2 / 4) * chartHeightFactor R z ^ (-(7 / 4) : ℝ) *
          ⟪z, v⟫_ℝ ^ 2 := by
  rw [hessian_diag_eq _ (contDiffAt_chartInvHalfDensity hz)]
  have hlocal : (fun y => fderiv ℝ (chartInvHalfDensity R) y v) =ᶠ[𝓝 z]
      (fun y => (-(R ^ 2)⁻¹ / 2) * chartHeightFactor R y ^ (-(3 / 4) : ℝ) * ⟪y, v⟫_ℝ) :=
    Filter.Eventually.mono ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
      (fun _ hy => chartInvHalfDensity_fderiv hy v)
  rw [hlocal.fderiv_eq]
  have hp := (hasFDerivAt_chartHeightFactor R z).rpow_const (p := (-(3 / 4) : ℝ))
    (Or.inl (chartHeightFactor_pos hz).ne')
  have hv : HasFDerivAt (fun y : Plane => ⟪y, v⟫_ℝ) (innerSL ℝ v) z := by
    have heq : (fun y : Plane => ⟪y, v⟫_ℝ) = ⇑(innerSL ℝ v) := by
      funext y
      rw [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ v).hasFDerivAt
  rw [((hp.const_mul (-(R ^ 2)⁻¹ / 2)).fun_mul hv).fderiv]
  change (-(R ^ 2)⁻¹ / 2 * chartHeightFactor R z ^ (-(3 / 4) : ℝ)) * ⟪v, v⟫_ℝ +
    ⟪z, v⟫_ℝ * (-(R ^ 2)⁻¹ / 2 *
      ((-(3 / 4) * chartHeightFactor R z ^ ((-(3 / 4) : ℝ) - 1)) *
        ((-2 * (R ^ 2)⁻¹) * ⟪z, v⟫_ℝ))) = _
  rw [real_inner_self_eq_norm_sq]
  rw [show (-(3 / 4) : ℝ) - 1 = -(7 / 4) by norm_num]
  ring

private theorem hessian_diag_mul {f g : Plane → ℝ} {z : Plane}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (v : Plane) :
    iteratedFDeriv ℝ 2 (fun y => f y * g y) z ![v, v] =
      f z * iteratedFDeriv ℝ 2 g z ![v, v] +
      g z * iteratedFDeriv ℝ 2 f z ![v, v] +
      2 * fderiv ℝ f z v * fderiv ℝ g z v := by
  rw [hessian_diag_eq _ (hf.mul hg), hessian_diag_eq _ hf, hessian_diag_eq _ hg]
  have hloc : (fun y => fderiv ℝ (fun x => f x * g x) y v) =ᶠ[𝓝 z]
      (fun y => f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hy hy'
    rw [fderiv_fun_mul (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))]
    rfl
  have hdf := hf.differentiableAt (by norm_num)
  have hdg := hg.differentiableAt (by norm_num)
  have hdf' := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const v)
  have hdg' := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const v)
  rw [hloc.fderiv_eq]
  change fderiv ℝ ((f * (fun y => fderiv ℝ g y v)) + (g * (fun y => fderiv ℝ f y v))) z v = _
  rw [fderiv_add (hdf.mul hdg') (hdg.mul hdf'), fderiv_mul hdf hdg', fderiv_mul hdg hdf']
  change (f z * fderiv ℝ (fun y => fderiv ℝ g y v) z v +
    fderiv ℝ g z v * fderiv ℝ f z v) +
    (g z * fderiv ℝ (fun y => fderiv ℝ f y v) z v +
    fderiv ℝ f z v * fderiv ℝ g z v) = _
  ring

private theorem sum_coord_smul_basis (z : Plane) : ∑ i, z i • e i = z := by
  simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr z

private theorem inv_half_density_jets {R : ℝ} {z : Plane} (hz : ‖z‖ < R) (v : Plane) :
    let a := (R ^ 2)⁻¹
    let s := chartHeightFactor R z
    let w := chartInvHalfDensity R z
    fderiv ℝ (chartInvHalfDensity R) z v = w * (-(a / (2 * s)) * ⟪z, v⟫_ℝ) ∧
    iteratedFDeriv ℝ 2 (chartInvHalfDensity R) z ![v, v] =
      w * (-(a / (2 * s)) * ‖v‖ ^ 2 - (3 * a ^ 2 / (4 * s ^ 2)) * ⟪z, v⟫_ℝ ^ 2) := by
  intro a s w
  have hs : 0 < s := chartHeightFactor_pos hz
  have h₁ : s ^ (-(3 / 4) : ℝ) = w / s := by
    change s ^ (-(3 / 4) : ℝ) = s ^ (1 / 4 : ℝ) / s
    rw [← Real.rpow_sub_one hs.ne']
    congr 1
    norm_num
  have h₂ : s ^ (-(7 / 4) : ℝ) = w / s ^ 2 := by
    rw [show (-(7 / 4) : ℝ) = -(3 / 4) - 1 by norm_num, Real.rpow_sub_one hs.ne', h₁]
    ring
  constructor
  · rw [chartInvHalfDensity_fderiv hz]
    change (-a / 2) * s ^ (-(3 / 4) : ℝ) * _ = _
    rw [h₁]
    ring
  · rw [chartInvHalfDensity_hessian hz]
    change (-a / 2) * s ^ (-(3 / 4) : ℝ) * _ -
      (3 * a ^ 2 / 4) * s ^ (-(7 / 4) : ℝ) * _ = _
    rw [h₁, h₂]
    ring

/-- Conjugation of the chart differential expression by the reciprocal
half-density. The Hessian and gradient corrections are both rank-one
contractions with the chart position. -/
theorem chart_conjugation_eq {R : ℝ} {z : Plane} (hz : ‖z‖ < R)
    {f : Plane → ℝ} (hf : ContDiffAt ℝ 2 f z) :
    let g := fun y => chartInvHalfDensity R y * f y
    (chartInvHalfDensity R z)⁻¹ *
      (-(Laplacian.laplacian g z) + (R ^ 2)⁻¹ *
        (iteratedFDeriv ℝ 2 g z ![z, z] + 2 * fderiv ℝ g z z)) +
      Laplacian.laplacian f z =
        (R ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f z ![z, z] + 3 * fderiv ℝ f z z) +
          chartConjugationPotential R z * f z := by
  intro g
  let a := (R ^ 2)⁻¹
  let s := chartHeightFactor R z
  let w := chartInvHalfDensity R z
  have hs : 0 < s := chartHeightFactor_pos hz
  have hw : 0 < w := Real.rpow_pos_of_pos hs _
  have hW : ContDiffAt ℝ 2 (chartInvHalfDensity R) z := contDiffAt_chartInvHalfDensity hz
  have hD (v : Plane) : fderiv ℝ g z v =
      w * fderiv ℝ f z v + f z * (w * (-(a / (2 * s)) * ⟪z, v⟫_ℝ)) := by
    dsimp only [g]
    rw [fderiv_fun_mul (hW.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num))]
    change w * fderiv ℝ f z v + f z * fderiv ℝ (chartInvHalfDensity R) z v = _
    rw [(inv_half_density_jets hz v).1]
  have hH (v : Plane) :
      iteratedFDeriv ℝ 2 g z ![v, v] =
        w * iteratedFDeriv ℝ 2 f z ![v, v] +
        f z * (w * (-(a / (2 * s)) * ‖v‖ ^ 2 -
          (3 * a ^ 2 / (4 * s ^ 2)) * ⟪z, v⟫_ℝ ^ 2)) +
        2 * (w * (-(a / (2 * s)) * ⟪z, v⟫_ℝ)) * fderiv ℝ f z v := by
    dsimp only [g]
    rw [hessian_diag_mul hW hf, (inv_half_density_jets hz v).1, (inv_half_density_jets hz v).2]
  have hlin : (∑ i, z i * fderiv ℝ f z (e i)) = fderiv ℝ f z z := by
    simp only [← smul_eq_mul, ← map_smul, ← map_sum, sum_coord_smul_basis]
  have hLap : Laplacian.laplacian g z =
      w * Laplacian.laplacian f z +
        f z * (w * (-(a / (2 * s)) * 2 - (3 * a ^ 2 / (4 * s ^ 2)) * ‖z‖ ^ 2)) +
        2 * w * (-(a / (2 * s))) * fderiv ℝ f z z := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
    have he (i : Fin 2) : ‖e i‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [← hlin]
    simp only [hH, EuclideanSpace.inner_basisFun_real, he, one_pow, Fin.sum_univ_two]
    ring
  rw [hLap, hH z, hD z, real_inner_self_eq_norm_sq]
  change w⁻¹ * (-_ + a * _) + _ = a * _ + a * (3 + s⁻¹) / 4 * _
  field_simp [hw.ne', hs.ne']
  dsimp only [s, chartHeightFactor, a]
  ring

private theorem bump_one_of_norm_le (b : ContDiffBump (0 : Plane)) {z : Plane}
    (hz : ‖z‖ ≤ b.rIn) : b z = 1 :=
  b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)

private theorem bump_zero_of_le_norm (b : ContDiffBump (0 : Plane)) {z : Plane}
    (hz : b.rOut ≤ ‖z‖) : b z = 0 :=
  b.zero_of_le_dist (by simpa only [dist_zero_right] using hz)

private theorem contDiff_bump_mul {R : ℝ} {f : Plane → ℝ}
    (b : ContDiffBump (0 : Plane)) (hb : b.rOut < R)
    (hf : ∀ z, ‖z‖ < R → ContDiffAt ℝ ∞ f z) :
    ContDiff ℝ ∞ (fun z => b z * f z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < R
  · exact b.contDiffAt.mul (hf z hz)
  · have hmem : ∀ᶠ y : Plane in 𝓝 z, b.rOut < ‖y‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds
        (hb.trans_le (le_of_not_gt hz))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    rw [bump_zero_of_le_norm b hy.le, zero_mul]

private theorem sphericalLaplaceAt_congr_nhds {F G : Space → ℝ} {u : Space}
    (h : F =ᶠ[𝓝 u] G) : sphericalLaplaceAt F u = sphericalLaplaceAt G u := by
  simp only [sphericalLaplaceAt, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    _ (EuclideanSpace.basisFun (Fin 3) ℝ), (h.iteratedFDeriv ℝ 2).eq_of_nhds,
    h.fderiv_eq (𝕜 := ℝ), (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

/-- At any center and frame, the density-conjugated angular operator of radius
`R` differs from the flat negative Laplacian by the explicit chart corrections.
Taking `R = J / ε` gives the scaled chart. -/
theorem spherical_chart_conjugation_eq (Q : Space ≃ₗᵢ[ℝ] Space)
    {R : ℝ} (u : Space) {f : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (hz : ‖planeProjectionEuclidean (Q (R • u))‖ < R) :
    let P := fun v => planeProjectionEuclidean (Q (R • v))
    let z := P u
    (chartInvHalfDensity R z)⁻¹ *
        (-((R ^ 2)⁻¹ * sphericalLaplaceAt
          (fun v => chartInvHalfDensity R (P v) * f (P v)) u)) +
        Laplacian.laplacian f z =
      (R ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f z ![z, z] + 3 * fderiv ℝ f z z) +
        chartConjugationPotential R z * f z := by
  intro P z
  have hR := (norm_nonneg z).trans_lt hz
  let b : ContDiffBump (0 : Plane) :=
    ⟨(‖z‖ + R) / 2, (‖z‖ + 3 * R) / 4,
      by linarith only [norm_nonneg z, hR], by linarith only [hz]⟩
  have hb : b.rOut < R := by dsimp [b]; linarith only [hz]
  let g := fun y => chartInvHalfDensity R y * f y
  let G := fun y => (b y * chartInvHalfDensity R y) * f y
  have hG : ContDiff ℝ 2 G :=
    ((contDiff_bump_mul b hb (fun _ hy => contDiffAt_chartInvHalfDensity hy)).of_le
      (by norm_num)).mul hf
  have heq : g =ᶠ[𝓝 z] G := by
    have hmem : ∀ᶠ y : Plane in 𝓝 z, ‖y‖ < b.rIn :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by dsimp [b]; linarith only [hz])
    filter_upwards [hmem] with y hy
    dsimp [g, G]
    rw [bump_one_of_norm_le b hy.le, one_mul]
  have hP : Continuous P :=
    planeProjectionEuclidean.continuous.comp (Q.continuous.comp (continuous_const_smul R))
  have hSphere := sphericalLaplaceAt_congr_nhds (heq.comp_tendsto (hP.tendsto u))
  change (chartInvHalfDensity R z)⁻¹ *
      (-((R ^ 2)⁻¹ * sphericalLaplaceAt (g ∘ P) u)) + _ = _
  rw [hSphere]
  have hformula := inv_sq_mul_sphericalLaplaceAt_planeProjectionEuclidean Q hG hR.ne' u
  change (R ^ 2)⁻¹ * sphericalLaplaceAt (G ∘ P) u = _ at hformula
  rw [hformula, neg_sub]
  have hhess := (heq.iteratedFDeriv ℝ 2).eq_of_nhds
  have hlap : Laplacian.laplacian g z = Laplacian.laplacian G z := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, hhess]
  rw [← hlap, ← hhess, ← heq.fderiv_eq (𝕜 := ℝ)]
  convert chart_conjugation_eq hz hf.contDiffAt using 1
  ring

/-- The scalar coefficients of the three derivative orders in the chart error. -/
inductive ChartMetricTerm
  | second (i j : Fin 2)
  | first (i : Fin 2)
  | zeroth

private instance : Finite ChartMetricTerm :=
  Finite.of_injective (fun
    | .second i j => Sum.inl (i, j)
    | .first i => Sum.inr (some i)
    | .zeroth => Sum.inr (none : Option (Fin 2)))
    (by intro x y h; cases x <;> cases y <;> cases h <;> rfl)

/-- Coordinate coefficients of the conjugated angular error, indexed by the
derivative they multiply. -/
@[expose] noncomputable def chartMetricCoefficient (R : ℝ) : ChartMetricTerm → Plane → ℝ
  | .second i j => fun z => (R ^ 2)⁻¹ * (z i * z j)
  | .first i => fun z => (R ^ 2)⁻¹ * (3 * z i)
  | .zeroth => chartConjugationPotential R

/-- The intrinsic expression for the chart error equals the sum of the
coordinate derivatives with the stated second-, first-, and zeroth-order
coefficients. -/
theorem chart_metric_coefficient_expansion (R : ℝ) (z : Plane) (f : Plane → ℝ) :
    (R ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f z ![z, z] + 3 * fderiv ℝ f z z) +
      chartConjugationPotential R z * f z =
    (∑ i, ∑ j, chartMetricCoefficient R (.second i j) z *
      iteratedFDeriv ℝ 2 f z ![e i, e j]) +
      (∑ i, chartMetricCoefficient R (.first i) z * fderiv ℝ f z (e i)) +
      chartMetricCoefficient R .zeroth z * f z := by
  let H := fderiv ℝ (fderiv ℝ f) z
  let L := fderiv ℝ f z
  have hL : L z = ∑ i, z i * L (e i) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_sum, sum_coord_smul_basis]
  have hH : H z z = ∑ i, ∑ j, (z i * z j) * H (e i) (e j) := by
    have h₁ : H z z = ∑ i, z i * H (e i) z := by
      conv_lhs => arg 1; rw [← sum_coord_smul_basis z]
      rw [map_sum]
      simp [map_smul, smul_eq_mul]
    have h₂ (i : Fin 2) : H (e i) z = ∑ j, z j * H (e i) (e j) := by
      simp only [← smul_eq_mul, ← map_smul, ← map_sum, sum_coord_smul_basis]
    simp only [h₁, h₂, Finset.mul_sum, mul_assoc]
  simp only [chartMetricCoefficient, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change (R ^ 2)⁻¹ * (H z z + 3 * L z) + _ = _
  rw [hL, hH, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, mul_assoc]
  rfl

private noncomputable def chartMetricBump : ContDiffBump (0 : Plane) :=
  ⟨5, 6, by norm_num, by norm_num⟩

/-- Angular cutoff for the enlarged chart, with `d = D / ε`. -/
noncomputable def chartMetricCutoff (d : ℝ) (z : Plane) : ℝ :=
  chartMetricBump (d⁻¹ • z)

/-- The enlarged-chart cutoff is smooth on the plane. -/
theorem contDiff_chartMetricCutoff (d : ℝ) : ContDiff ℝ ∞ (chartMetricCutoff d) :=
  chartMetricBump.contDiff.comp (contDiff_const_smul _)

/-- Plane extension of the angular metric coefficients by the enlarged-chart
cutoff. These coefficients depend only on the angular chart variable. -/
@[expose] noncomputable def extendedChartMetricCoefficient
    (R d : ℝ) (t : ChartMetricTerm) (z : Plane) : ℝ :=
  chartMetricCutoff d z * chartMetricCoefficient R t z

private theorem norm_inv_smul_plane {r : ℝ} (hr : 0 < r) (z : Plane) :
    ‖r⁻¹ • z‖ = ‖z‖ / r := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]

/-- The cutoff is one on the closed disk of radius `5d`. -/
theorem chart_metric_cutoff_eq_one {d : ℝ} (hd : 0 < d) {z : Plane} (hz : ‖z‖ ≤ 5 * d) :
    chartMetricCutoff d z = 1 := by
  unfold chartMetricCutoff
  apply bump_one_of_norm_le
  rw [norm_inv_smul_plane hd, div_le_iff₀ hd]
  exact hz

/-- The cutoff vanishes from radius `6d` onwards. -/
theorem chart_metric_cutoff_eq_zero {d : ℝ} (hd : 0 < d) {z : Plane} (hz : 6 * d ≤ ‖z‖) :
    chartMetricCutoff d z = 0 := by
  unfold chartMetricCutoff
  apply bump_zero_of_le_norm
  rw [norm_inv_smul_plane hd, le_div_iff₀ hd]
  exact hz

/-- The extension agrees with every exact coefficient on the closed core disk. -/
theorem extended_chart_metric_coefficient_eq {R d : ℝ} (hd : 0 < d)
    (t : ChartMetricTerm) {z : Plane} (hz : ‖z‖ ≤ 5 * d) :
    extendedChartMetricCoefficient R d t z = chartMetricCoefficient R t z := by
  rw [extendedChartMetricCoefficient, chart_metric_cutoff_eq_one hd hz, one_mul]

/-- Every extended coefficient vanishes outside the enlarged chart. -/
theorem extended_chart_metric_coefficient_eq_zero {R d : ℝ} (hd : 0 < d)
    (t : ChartMetricTerm) {z : Plane} (hz : 6 * d ≤ ‖z‖) :
    extendedChartMetricCoefficient R d t z = 0 := by
  rw [extendedChartMetricCoefficient, chart_metric_cutoff_eq_zero hd hz, zero_mul]

private noncomputable def chartPotentialBump : ContDiffBump (0 : Plane) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private noncomputable def chartMetricAngularProfile : ChartMetricTerm → Plane → ℝ
  | .second i j => fun z => chartMetricBump z * (z i * z j)
  | .first i => fun z => chartMetricBump z * (3 * z i)
  | .zeroth => chartMetricBump

private noncomputable def chartMetricRadiusProfile : ChartMetricTerm → Plane → ℝ
  | .zeroth => fun z => chartPotentialBump z * chartConjugationPotential 1 z
  | .first _ | .second _ _ => fun _ => 1

private def chartMetricDegree : ChartMetricTerm → ℕ
  | .second _ _ => 2
  | .first _ => 1
  | .zeroth => 0

private theorem contDiff_chartMetricAngularProfile (t : ChartMetricTerm) :
    ContDiff ℝ ∞ (chartMetricAngularProfile t) := by
  have hc (i : Fin 2) : ContDiff ℝ ∞ (fun z : Plane => z i) := by
    change ContDiff ℝ ∞ (⇑(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i))
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).contDiff
  cases t with
  | second i j => exact chartMetricBump.contDiff.mul ((hc i).mul (hc j))
  | first i => exact chartMetricBump.contDiff.mul (contDiff_const.mul (hc i))
  | zeroth => exact chartMetricBump.contDiff

private theorem contDiff_chartMetricRadiusProfile (t : ChartMetricTerm) :
    ContDiff ℝ ∞ (chartMetricRadiusProfile t) := by
  cases t with
  | second | first => exact contDiff_const
  | zeroth =>
    apply contDiff_bump_mul (R := 1) chartPotentialBump (by norm_num [chartPotentialBump])
    intro z hz
    have hi : ContDiffAt ℝ ∞ (fun y => (chartHeightFactor 1 y)⁻¹) z :=
      (contDiff_chartHeightFactor 1).contDiffAt.inv (chartHeightFactor_pos hz).ne'
    unfold chartConjugationPotential
    exact (contDiffAt_const.mul (contDiffAt_const.add hi)).div_const 4

private theorem hasCompactSupport_chartMetricAngularProfile (t : ChartMetricTerm) :
    HasCompactSupport (chartMetricAngularProfile t) := by
  cases t with
  | second | first => exact chartMetricBump.hasCompactSupport.mul_right
  | zeroth => exact chartMetricBump.hasCompactSupport

private theorem chartMetricRadiusProfile_bound (t : ChartMetricTerm) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j (chartMetricRadiusProfile t) z‖ ≤ C := by
  cases t with
  | second | first =>
    refine ⟨1, zero_le_one, ?_⟩
    intro j _ z
    cases j <;> simp [chartMetricRadiusProfile, iteratedFDeriv_succ_const]
  | zeroth =>
    have hsupport : HasCompactSupport (chartMetricRadiusProfile .zeroth) :=
      chartPotentialBump.hasCompactSupport.mul_right
    exact hsupport.exists_bound_iteratedFDeriv (contDiff_chartMetricRadiusProfile .zeroth) n

private theorem chart_height_factor_inv_smul {R : ℝ} (hR : 0 < R) (z : Plane) :
    chartHeightFactor 1 (R⁻¹ • z) = chartHeightFactor R z := by
  rw [chartHeightFactor, chartHeightFactor, norm_inv_smul_plane hR]
  simp only [one_pow, inv_one, one_mul, div_pow, inv_mul_eq_div]

private theorem extended_chart_metric_coefficient_factor {R d : ℝ}
    (hd : 0 < d) (hR : 12 * d ≤ R) (t : ChartMetricTerm) (z : Plane) :
    extendedChartMetricCoefficient R d t z =
      ((R ^ 2)⁻¹ * d ^ chartMetricDegree t) *
        (chartMetricAngularProfile t (d⁻¹ • z) * chartMetricRadiusProfile t (R⁻¹ • z)) := by
  cases t <;> dsimp only [extendedChartMetricCoefficient, chartMetricCoefficient,
    chartMetricAngularProfile, chartMetricRadiusProfile, chartMetricDegree]
  case second i j =>
    unfold chartMetricCutoff
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hd.ne']
  case first i =>
    unfold chartMetricCutoff
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hd.ne']
  case zeroth =>
    have hR' : 0 < R := (by linarith only [hd] : 0 < 12 * d).trans_le hR
    change chartMetricCutoff d z * chartConjugationPotential R z =
      ((R ^ 2)⁻¹ * d ^ 0) *
        (chartMetricCutoff d z * (chartPotentialBump (R⁻¹ • z) *
          chartConjugationPotential 1 (R⁻¹ • z)))
    by_cases hz : 6 * d ≤ ‖z‖
    · simp [chart_metric_cutoff_eq_zero hd hz]
    · have hsmall : ‖R⁻¹ • z‖ ≤ (1 / 2 : ℝ) := by
        rw [norm_inv_smul_plane hR', div_le_iff₀ hR']
        linarith only [lt_of_not_ge hz, hR]
      rw [bump_one_of_norm_le chartPotentialBump hsmall, one_mul,
        chartConjugationPotential, chartConjugationPotential, chart_height_factor_inv_smul hR']
      simp only [pow_zero, mul_one, one_pow, inv_one, one_mul]
      ring

/-- The extended coefficients are smooth if the enlarged disk lies in the
half-radius projection disk. -/
theorem contDiff_extendedChartMetricCoefficient {R d : ℝ} (hd : 0 < d)
    (hR : 12 * d ≤ R) (t : ChartMetricTerm) :
    ContDiff ℝ ∞ (extendedChartMetricCoefficient R d t) := by
  rw [funext (extended_chart_metric_coefficient_factor hd hR t)]
  have hscale (r : ℝ) : ContDiff ℝ ∞ (fun z : Plane => r⁻¹ • z) :=
    contDiff_const_smul _
  exact contDiff_const.mul (((contDiff_chartMetricAngularProfile t).comp (hscale d)).mul
    ((contDiff_chartMetricRadiusProfile t).comp (hscale R)))

private theorem norm_iteratedFDeriv_inv_smul_le {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 1 ≤ r) {C : ℝ}
    {j : ℕ} (h : ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ C) (z : Plane) :
    ‖iteratedFDeriv ℝ j (fun y => f (r⁻¹ • y)) z‖ ≤ C := by
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_le_one.trans hr)
  rw [iteratedFDeriv_comp_const_smul _ (hf.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr' _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ hr' (inv_le_one_of_one_le₀ hr)) |>.trans (h _)

/-- All angular coefficient derivatives through order `n` satisfy a common
bound. The constant is independent of the radius, the core scale, and the
chart frame. -/
theorem norm_iteratedFDeriv_extendedChartMetricCoefficient_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃R d : ℝ⦄, 1 ≤ d → 12 * d ≤ R →
      ∀ (t : ChartMetricTerm) (j : ℕ), j ≤ n → ∀ z,
        ‖iteratedFDeriv ℝ j (extendedChartMetricCoefficient R d t) z‖ ≤
          C * (R ^ 2)⁻¹ * (1 + d) ^ 2 := by
  choose A hA using fun t : ChartMetricTerm =>
    (hasCompactSupport_chartMetricAngularProfile t).exists_bound_iteratedFDeriv
      (contDiff_chartMetricAngularProfile t) n
  choose B hB using fun t : ChartMetricTerm => chartMetricRadiusProfile_bound t n
  let sums := fun t (j : Fin (n + 1)) =>
    ∑ i ∈ Finset.range (j.val + 1), (j.val.choose i : ℝ) * A t * B t
  obtain ⟨M, hM⟩ := (Set.finite_range (fun p : ChartMetricTerm × Fin (n + 1) =>
    sums p.1 p.2)).bddAbove
  let C := max 0 M
  refine ⟨C, le_max_left _ _, ?_⟩
  intro R d hd hR t j hj z
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hR₁ : 1 ≤ R := by linarith only [hd, hR]
  let F := fun y => chartMetricAngularProfile t (d⁻¹ • y)
  let G := fun y => chartMetricRadiusProfile t (R⁻¹ • y)
  have hf : ContDiff ℝ ∞ F :=
    (contDiff_chartMetricAngularProfile t).comp (contDiff_const_smul _)
  have hg : ContDiff ℝ ∞ G :=
    (contDiff_chartMetricRadiusProfile t).comp (contDiff_const_smul _)
  have hprod : ‖iteratedFDeriv ℝ j (fun y => F y * G y) z‖ ≤ C := by
    refine (norm_iteratedFDeriv_mul_le hf hg z (by simp)).trans ?_
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      ((hM ⟨(t, ⟨j, Nat.lt_succ_of_le hj⟩), rfl⟩).trans (le_max_right _ _))
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_inv_smul_le (contDiff_chartMetricAngularProfile t) hd
          ((hA t).2 i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj)) z)
        (Nat.cast_nonneg _))
      (norm_iteratedFDeriv_inv_smul_le (contDiff_chartMetricRadiusProfile t) hR₁
        ((hB t).2 (j - i) ((Nat.sub_le j i).trans hj)) z)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA t).1)
  have hdegree : d ^ chartMetricDegree t ≤ (1 + d) ^ 2 := by
    cases t <;> simp only [chartMetricDegree, pow_zero, pow_one] <;> nlinarith only [hd, sq_nonneg d]
  have ha : 0 ≤ (R ^ 2)⁻¹ := by positivity
  have hfactor : 0 ≤ (R ^ 2)⁻¹ * d ^ chartMetricDegree t := by positivity
  have heq : extendedChartMetricCoefficient R d t =
      fun y => ((R ^ 2)⁻¹ * d ^ chartMetricDegree t) • (F y * G y) :=
    funext (extended_chart_metric_coefficient_factor hd' hR t)
  rw [heq, iteratedFDeriv_const_smul_apply' ((hf.mul hg).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg hfactor]
  calc
    _ ≤ ((R ^ 2)⁻¹ * d ^ chartMetricDegree t) * C :=
      mul_le_mul_of_nonneg_left hprod hfactor
    _ ≤ ((R ^ 2)⁻¹ * (1 + d) ^ 2) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdegree ha) (le_max_left _ _)
    _ = C * (R ^ 2)⁻¹ * (1 + d) ^ 2 := by ring

/-- The coefficient estimate in physical chart parameters, with
`R = J / ε` and `d = D / ε`. -/
theorem norm_iteratedFDeriv_scaled_chart_metric_coefficient_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃J D ε : ℝ⦄, 0 < ε → ε ≤ D → 12 * D ≤ J →
      ∀ (t : ChartMetricTerm) (j : ℕ), j ≤ n → ∀ z,
        ‖iteratedFDeriv ℝ j (extendedChartMetricCoefficient (J / ε) (D / ε) t) z‖ ≤
          C * ((J / ε) ^ 2)⁻¹ * (1 + D / ε) ^ 2 := by
  obtain ⟨C, hC, h⟩ := norm_iteratedFDeriv_extendedChartMetricCoefficient_le n
  refine ⟨C, hC, ?_⟩
  intro J D ε hε hd hJ
  refine h ((one_le_div hε).2 hd) ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hJ hε.le

/-- Every coefficient has zero derivative in the independent radial coordinate,
at every angular point, including the cutoff transition. -/
theorem hasDerivAt_extendedChartMetricCoefficient_radial (R d : ℝ) (t : ChartMetricTerm)
    (z : Plane) (x : ℝ) :
    HasDerivAt (fun _ : ℝ => extendedChartMetricCoefficient R d t z) 0 x :=
  hasDerivAt_const x _

/-- The physical projection chart density at `y = ε • z` is the scaled
density at `z` for the radius `J / ε`. -/
theorem projection_chart_density_scaled_eq {J ε : ℝ} (hε : 0 < ε)
    {z : Plane} (hz : ‖z‖ < J / ε) :
    projectionChartDensity J (ε • z) =
      chartHeightFactor (J / ε) z ^ (-(1 / 2) : ℝ) := by
  have hy : ‖ε • z‖ < J := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
    exact (lt_div_iff₀ hε).mp hz
  rw [projection_chart_density_eq_rpow hy]
  congr 1
  rw [chartHeightFactor, chartHeightFactor, norm_smul, Real.norm_of_nonneg hε.le,
    mul_pow, div_pow, inv_div]
  ring

/-- The extended coefficients give the exact conjugated error on the core
disk in every orthogonal frame. -/
theorem spherical_chart_conjugation_eq_extended (Q : Space ≃ₗᵢ[ℝ] Space)
    {R d : ℝ} (hd : 0 < d) (hR : 12 * d ≤ R) (u : Space)
    {f : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (hz : ‖planeProjectionEuclidean (Q (R • u))‖ ≤ 5 * d) :
    let P := fun v => planeProjectionEuclidean (Q (R • v))
    let z := P u
    (chartInvHalfDensity R z)⁻¹ *
        (-((R ^ 2)⁻¹ * sphericalLaplaceAt
          (fun v => chartInvHalfDensity R (P v) * f (P v)) u)) +
        Laplacian.laplacian f z =
      (∑ i, ∑ j, extendedChartMetricCoefficient R d (.second i j) z *
        iteratedFDeriv ℝ 2 f z ![e i, e j]) +
        (∑ i, extendedChartMetricCoefficient R d (.first i) z * fderiv ℝ f z (e i)) +
        extendedChartMetricCoefficient R d .zeroth z * f z := by
  intro P z
  have hz' : ‖z‖ < R := by change ‖z‖ ≤ 5 * d at hz; linarith only [hz, hd, hR]
  have he (t : ChartMetricTerm) : extendedChartMetricCoefficient R d t z =
      chartMetricCoefficient R t z := extended_chart_metric_coefficient_eq hd t hz
  simp only [he]
  exact (spherical_chart_conjugation_eq Q u hf hz').trans (chart_metric_coefficient_expansion R z f)

end NLW
