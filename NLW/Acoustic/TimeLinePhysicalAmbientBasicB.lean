module

public import NLW.Acoustic.TimeLineAmbientDirichletSolve

import all NLW.Acoustic.TimeLineChartSourceLift
import all NLW.Acoustic.TimeLineFromBasicB

/-! # Physical ambient solve and compact corrections for time-line Dirichlet jets

Section 5.4, (5.40), Proposition 5.3(ii), (5.13), and Section 6.5, Theorem 3(ii). Continuing
`NLW.Acoustic.TimeLineAmbientDirichletSolve`, this module constructs the ambient solve operator,
compact source corrections, and regularized weak test functionals from chart-level data:

1. `timeLinePhysicalSourceCLM`: the isometric zero extension from the chart
   source space `L²(μ)` into the fixed ambient source space `L²(μa)`,
   inverted on core-supported sources by `timeLineChartRhs`;
2. `timeLinePhysicalAmbientSolve`: the ambient solver obtained by composing
   a chart-level Dirichlet solver `G₀ : S →L[ℝ] X` with
   `timeLineChartJetExtension`, recovering `G₀` under `timeLineChartRead`
   and thereby discharging `hDir`;
3. `timeLinePhysicalCompactCorrection`: the ambient compact perturbation
   family obtained by conjugating compact core-supported chart corrections
   `P₀ i : X →L[ℝ] Y` with `timeLineChartRead` and
   `timeLinePhysicalSourceCLM`, preserving `IsCompactOperator` and
   satisfying the exact core readback needed for `htrial`;
4. `tendsto_acousticWeakTubeOperator_of_tendsto_coeff` and
   `tendsto_timeLinePhysicalTubeTest_of_tendsto_operator`: operator-norm
   convergence of `acousticWeakTubeOperator` from `L^∞` coefficient
   convergence, and dual-norm convergence of the induced weak tests,
   discharging `hlim`;
5. `tubeBasicB_of_norm_bound`: derives `TubeBasicB` on a dense set `D`
   directly from the uniform commuted tube estimate with explicit real
   witnesses, discharging `hB`;
6. `exists_timeLineDirichletJet_of_physicalAmbientSolve` and
   `exists_timeLineDirichletJet_of_physicalCoeffLimit`: restatements of
   `TimeLineAmbientDirichletSolve.exists_timeLineDirichletJet_of_ambientBasicB`
   with `hB`, `hDir`, `hlim`, and `htrial` discharged for the constructed
   ambient solve, compact corrections, and regularized weak tests.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

section PhysicalAmbient

variable (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ)

local notation "I" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "B" => Metric.ball (0 : Space) R
local notation "J" => Set.ofPred (fun η : ℝ ↦ |η| < r)
local notation "Q" => TubeJetIndex (Fin 4)
local notation "ν" => timeLineChartMeasure v e r
local notation "μ" => timeLineSourceChartMeasure v e n r R
local notation "μa" => timeLineAmbientMeasure v e
local notation "Y" => Lp ℝ 2 μ
local notation "S" => Lp ℝ 2 μa
local notation "X" => AcousticWeakTubeJet 41 I B ν
local notation "E" => TimeLineAmbientJet v e

private theorem ae_timeLinePhysicalSource (u : Y) :
    (timeLineChartSource (v := v) (e := e) (n := n) (r := r) (R := R) u :
      (ℝ × Space) × ℝ → ℝ) =ᵐ[μa]
      (timeLineSourceChartDomain n r R).indicator u :=
  MemLp.coeFn_toLp _

/-- Zero extension from the chart source space `L²(μ)` into the ambient
source space `L²(μa)`, bundled as a linear isometry. -/
noncomputable def timeLinePhysicalSourceLI : Y →ₗᵢ[ℝ] S where
  toLinearMap :=
    { toFun := timeLineChartSource (v := v) (e := e) (n := n) (r := r) (R := R)
      map_add' := fun u w ↦ by
        have hchart : ∀ᵐ z ∂μa, z ∈ timeLineSourceChartDomain n r R →
            (u + w) z = u z + w z := by
          apply (ae_restrict_iff' (measurableSet_chartDomain n r R)).mp
          rw [← chartMeasure_eq_restrict v e n r R]
          exact Lp.coeFn_add u w
        apply Lp.ext
        filter_upwards [ae_timeLinePhysicalSource v e n r R (u + w),
          Lp.coeFn_add (timeLineChartSource u) (timeLineChartSource w),
          ae_timeLinePhysicalSource v e n r R u,
          ae_timeLinePhysicalSource v e n r R w, hchart] with z huw hsum hu hw hz
        change timeLineChartSource (u + w) z =
          (timeLineChartSource u + timeLineChartSource w) z
        by_cases hz' : z ∈ timeLineSourceChartDomain n r R
        · simpa only [huw, hsum, Pi.add_apply, hu, hw, indicator_of_mem hz'] using hz hz'
        · simp only [huw, hsum, Pi.add_apply, hu, hw, indicator_of_notMem hz', add_zero]
      map_smul' := fun c u ↦ by
        have hchart : ∀ᵐ z ∂μa, z ∈ timeLineSourceChartDomain n r R →
            (c • u) z = c • u z := by
          apply (ae_restrict_iff' (measurableSet_chartDomain n r R)).mp
          rw [← chartMeasure_eq_restrict v e n r R]
          exact Lp.coeFn_smul c u
        apply Lp.ext
        filter_upwards [ae_timeLinePhysicalSource v e n r R (c • u),
          Lp.coeFn_smul c (timeLineChartSource u),
          ae_timeLinePhysicalSource v e n r R u, hchart] with z hcu hsmul hu hz
        change timeLineChartSource (c • u) z = (c • timeLineChartSource u) z
        by_cases hz' : z ∈ timeLineSourceChartDomain n r R
        · simpa only [hcu, hsmul, Pi.smul_apply, hu, indicator_of_mem hz'] using hz hz'
        · simp only [hcu, hsmul, Pi.smul_apply, hu, indicator_of_notMem hz', smul_zero] }
  norm_map' u := norm_timeLineChartSource u

/-- Continuous linear map form of zero extension into the ambient source space. -/
noncomputable def timeLinePhysicalSourceCLM : Y →L[ℝ] S :=
  (timeLinePhysicalSourceLI v e n r R).toContinuousLinearMap

/-- Zero extension into the ambient source space preserves the `L²` norm. -/
theorem norm_timeLinePhysicalSourceCLM_apply (u : Y) :
    ‖timeLinePhysicalSourceCLM v e n r R u‖ = ‖u‖ :=
  norm_timeLineChartSource u

/-- `timeLineChartRhs` recovers any core-supported chart source after ambient
zero extension. -/
theorem timeLineChartRhs_physicalSourceCLM (u : Y)
    (hu : ∀ᵐ z ∂μ, z ∉ timeLineSourceCore r → u z = 0) :
    timeLineChartRhs v e n r R (timeLinePhysicalSourceCLM v e n r R u) = u :=
  timeLineChartRhs_source u hu

/-- Ambient solver obtained by extending a chart-level directional jet solver
`G₀ : S →L[ℝ] X` by zero on every jet slot. -/
noncomputable def timeLinePhysicalAmbientSolve (G₀ : S →L[ℝ] X) : S →L[ℝ] E :=
  (timeLineChartJetExtension v e n r R).toContinuousLinearMap.comp G₀

/-- Reading the ambient solve back on the chart recovers the chart solver `G₀`. -/
theorem timeLineChartRead_physicalAmbientSolve (G₀ : S →L[ℝ] X) (g : S) :
    timeLineChartRead v e n r R (timeLinePhysicalAmbientSolve v e n r R G₀ g) = G₀ g :=
  timeLineChartRead_jetExtension v e n r R (G₀ g)

/-- Ambient zero extension preserves the norm of the chart solver output. -/
theorem norm_timeLinePhysicalAmbientSolve_apply (G₀ : S →L[ℝ] X) (g : S) :
    ‖timeLinePhysicalAmbientSolve v e n r R G₀ g‖ = ‖G₀ g‖ :=
  (timeLineChartJetExtension v e n r R).norm_map (G₀ g)

/-- Discharges `hDir` for `timeLinePhysicalAmbientSolve` from the lateral
Dirichlet condition on the chart solver `G₀`. -/
theorem isAcousticDirichletTubeJet_physicalAmbientSolve (G₀ : S →L[ℝ] X)
    (hDir₀ : ∀ g, IsAcousticDirichletTubeJet J (G₀ g)) (g : S) :
    IsAcousticDirichletTubeJet J
      (timeLineChartRead v e n r R (timeLinePhysicalAmbientSolve v e n r R G₀ g)) := by
  rw [timeLineChartRead_physicalAmbientSolve]
  exact hDir₀ g

/-- Ambient compact perturbation family built from chart-level compact
corrections `P₀ i : X →L[ℝ] Y` via chart readout and zero extension. -/
noncomputable def timeLinePhysicalCompactCorrection {ι : Type*}
    (P₀ : ι → X →L[ℝ] Y) (i : ι) : E →L[ℝ] S :=
  (timeLinePhysicalSourceCLM v e n r R).comp
    ((P₀ i).comp (timeLineChartRead v e n r R))

/-- Compactness of each chart correction transfers to the ambient correction. -/
theorem isCompactOperator_timeLinePhysicalCompactCorrection {ι : Type*}
    (P₀ : ι → X →L[ℝ] Y) (hP₀ : ∀ i, IsCompactOperator (P₀ i)) (i : ι) :
    IsCompactOperator (timeLinePhysicalCompactCorrection v e n r R P₀ i) :=
  ((hP₀ i).comp_clm (timeLineChartRead v e n r R)).clm_comp
    (timeLinePhysicalSourceCLM v e n r R)

/-- Exact core readback of the regularized source for the constructed ambient
solve and compact corrections. -/
theorem timeLineChartRhs_physicalCompactCorrection {ι : Type*}
    (G₀ : S →L[ℝ] X) (P₀ : ι → X →L[ℝ] Y)
    (hP₀core : ∀ i U, ∀ᵐ z ∂μ, z ∉ timeLineSourceCore r → P₀ i U z = 0)
    (i : ι) (g : S) :
    timeLineChartRhs v e n r R
        (g + timeLinePhysicalCompactCorrection v e n r R P₀ i
          (timeLinePhysicalAmbientSolve v e n r R G₀ g)) =
      timeLineChartRhs v e n r R g + P₀ i (G₀ g) := by
  rw [map_add]
  congr 1
  change timeLineChartRhs v e n r R
    (timeLinePhysicalSourceCLM v e n r R
      (P₀ i (timeLineChartRead v e n r R
        (timeLinePhysicalAmbientSolve v e n r R G₀ g)))) = P₀ i (G₀ g)
  rw [timeLineChartRead_physicalAmbientSolve,
    timeLineChartRhs_physicalSourceCLM v e n r R _ (hP₀core i (G₀ g))]

/-- Regularized weak test functionals associated with a family of continuous
linear operators `A_reg : ι → X →L[ℝ] Y`. -/
noncomputable def timeLinePhysicalTubeTest {ι : Type*}
    (A_reg : ι → X →L[ℝ] Y) (i : ι) (y : Y) : X →L[ℝ] ℝ :=
  (innerSL ℝ y).comp (A_reg i)

/-- Discharges `hlim` from operator-norm convergence `A_reg i → A`. -/
theorem tendsto_timeLinePhysicalTubeTest_of_tendsto_operator {ι : Type*} {l : Filter ι}
    (A_reg : ι → X →L[ℝ] Y) (A : X →L[ℝ] Y)
    (hA : Tendsto A_reg l (𝓝 A)) (y : Y) :
    Tendsto (fun i ↦ timeLinePhysicalTubeTest v e n r R A_reg i y) l
      (𝓝 ((innerSL ℝ y).comp A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun i ↦ ‖y‖ * ‖A_reg i - A‖) (fun i ↦ norm_nonneg _) (fun i ↦ ?_) ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg y) (norm_nonneg _))
      fun U ↦ ?_
    change |⟪y, A_reg i U⟫_ℝ - ⟪y, A U⟫_ℝ| ≤ (‖y‖ * ‖A_reg i - A‖) * ‖U‖
    rw [← inner_sub_right]
    calc |⟪y, (A_reg i - A) U⟫_ℝ|
        ≤ ‖y‖ * ‖(A_reg i - A) U‖ := abs_real_inner_le_norm y _
      _ ≤ ‖y‖ * (‖A_reg i - A‖ * ‖U‖) :=
          mul_le_mul_of_nonneg_left ((A_reg i - A).le_opNorm U) (norm_nonneg y)
      _ = (‖y‖ * ‖A_reg i - A‖) * ‖U‖ := by ring
  · simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hA).const_mul ‖y‖

/-- Discharges `htrial` from the exact restricted weak identity on the chart
solver `G₀` and core support of `P₀`. -/
theorem timeLinePhysicalTubeTest_apply_solve {ι : Type*}
    (G₀ : S →L[ℝ] X) (P₀ : ι → X →L[ℝ] Y) (A_reg : ι → X →L[ℝ] Y)
    (hP₀core : ∀ i U, ∀ᵐ z ∂μ, z ∉ timeLineSourceCore r → P₀ i U z = 0)
    (hEq : ∀ i g, A_reg i (G₀ g) = timeLineChartRhs v e n r R g + P₀ i (G₀ g))
    (i : ι) (y : Y) (g : S) :
    timeLinePhysicalTubeTest v e n r R A_reg i y
        (timeLineChartRead v e n r R (timeLinePhysicalAmbientSolve v e n r R G₀ g)) =
      ⟪y, timeLineChartRhs v e n r R
        (g + timeLinePhysicalCompactCorrection v e n r R P₀ i
          (timeLinePhysicalAmbientSolve v e n r R G₀ g))⟫_ℝ := by
  change ⟪y, A_reg i (timeLineChartRead v e n r R
    (timeLinePhysicalAmbientSolve v e n r R G₀ g))⟫_ℝ = _
  rw [timeLineChartRead_physicalAmbientSolve, hEq i g,
    timeLineChartRhs_physicalCompactCorrection v e n r R G₀ P₀ hP₀core i g]

/-- Linearity in coefficients of `acousticWeakTubeOperator`. -/
theorem acousticWeakTubeOperator_sub {k : ℕ} (hk : 2 ≤ k) [SFinite ν]
    (b₁ b₂ : Q → Lp ℝ ∞ μ) :
    acousticWeakTubeOperator hk b₁ - acousticWeakTubeOperator hk b₂ =
      acousticWeakTubeOperator hk (fun q ↦ b₁ q - b₂ q) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  have h1 := acousticWeakTubeOperator_apply_ae hk b₁ u
  have h2 := acousticWeakTubeOperator_apply_ae hk b₂ u
  have h3 := acousticWeakTubeOperator_apply_ae hk (fun q ↦ b₁ q - b₂ q) u
  have hsub := Lp.coeFn_sub
    (acousticWeakTubeOperator hk b₁ u)
    (acousticWeakTubeOperator hk b₂ u)
  have hq : ∀ᵐ z ∂μ, ∀ q : Q, (b₁ q - b₂ q) z = b₁ q z - b₂ q z :=
    ae_all_iff.mpr fun q ↦ Lp.coeFn_sub (b₁ q) (b₂ q)
  filter_upwards [h1, h2, h3, hsub, hq] with z hz1 hz2 hz3 hsz hqz
  change (acousticWeakTubeOperator hk b₁ u - acousticWeakTubeOperator hk b₂ u) z = _
  rw [hsz, Pi.sub_apply, hz1, hz2, hz3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hqz q, sub_mul]

/-- Operator-norm difference bound for `acousticWeakTubeOperator` in terms of
the `L^∞` differences of the coefficients. -/
theorem norm_acousticWeakTubeOperator_sub_le {k : ℕ} (hk : 2 ≤ k) [SFinite ν]
    (b₁ b₂ : Q → Lp ℝ ∞ μ) :
    ‖acousticWeakTubeOperator hk b₁ - acousticWeakTubeOperator hk b₂‖ ≤
      ∑ q : Q, ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖b₁ q - b₂ q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun q _ ↦ by positivity) fun u ↦ ?_
  rw [acousticWeakTubeOperator_sub]
  exact norm_acousticWeakTubeOperator_le hk (fun q ↦ b₁ q - b₂ q) u

/-- Convergence of the `L^∞` coefficient family implies operator-norm
convergence of `acousticWeakTubeOperator`. -/
theorem tendsto_acousticWeakTubeOperator_of_tendsto_coeff {ι : Type*} {l : Filter ι}
    {k : ℕ} (hk : 2 ≤ k) [SFinite ν]
    (b_reg : ι → Q → Lp ℝ ∞ μ) (b : Q → Lp ℝ ∞ μ)
    (hb : ∀ q, Tendsto (fun i ↦ b_reg i q) l (𝓝 (b q))) :
    Tendsto (fun i ↦ acousticWeakTubeOperator hk (b_reg i)) l
      (𝓝 (acousticWeakTubeOperator hk b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun i ↦ ∑ q : Q, ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖b_reg i q - b q‖)
    (fun i ↦ norm_nonneg _)
    (fun i ↦ norm_acousticWeakTubeOperator_sub_le v e n r R hk (b_reg i) b) ?_
  have hsum : ∀ s : Finset Q, Tendsto
      (fun i ↦ ∑ q ∈ s, ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖b_reg i q - b q‖) l (𝓝 0) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ)) l (𝓝 0))
    | insert q s hqs ih =>
      have hq : Tendsto (fun i ↦ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖b_reg i q - b q‖) l (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp (hb q)).const_mul ‖ContinuousLinearMap.mul ℝ ℝ‖
      simpa only [Finset.sum_insert hqs, add_zero] using hq.add ih
  exact hsum Finset.univ

/-- Derives `TubeBasicB` on a dense set `D` from the uniform commuted tube
estimate `‖G g‖ ≤ ρ * (32 * (k + s) / εB) * σ * ‖g + P i (G g)‖` using explicit
scalar witnesses in `ℝ`. -/
theorem tubeBasicB_of_norm_bound {ι : Type*}
    {εB k Cb s ρ σ : ℝ}
    (hεB : 0 < εB) (hCb : 0 < Cb) (hρ : 0 < ρ) (hσ : 0 < σ)
    (G : S →L[ℝ] E) (P : ι → E →L[ℝ] S) (D : Set S)
    (hEst : ∀ i g, g ∈ D →
      ‖G g‖ ≤ ρ * (32 * (k + s) / εB) * σ * ‖g + P i (G g)‖) :
    TubeBasicB ℝ G P D εB k Cb s ρ σ := by
  unfold TubeBasicB
  intro i g hg
  let U : ℝ := ‖G g‖ / ρ
  let hx : ℝ := σ * ‖g + P i (G g)‖
  let E₀ : ℝ := εB * U ^ 2
  let Sb : ℝ := s * hx / Cb
  have hU_nn : 0 ≤ U := div_nonneg (norm_nonneg (G g)) hρ.le
  have hhx_nn : 0 ≤ hx := mul_nonneg hσ.le (norm_nonneg _)
  have hU_norm : ‖U‖ = U := Real.norm_of_nonneg hU_nn
  have hhx_norm : ‖hx‖ = hx := Real.norm_of_nonneg hhx_nn
  refine ⟨U, hx, E₀, Sb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU_norm]
    exact (mul_div_cancel₀ ‖G g‖ hρ.ne').symm.le
  · rw [hU_norm]
  · rw [hhx_norm]
  · rw [hhx_norm]
    exact (mul_div_cancel₀ (s * hx) hCb.ne').le
  · have hsqrt : Real.sqrt E₀ = Real.sqrt εB * U := by
      dsimp only [E₀]
      rw [Real.sqrt_mul hεB.le, Real.sqrt_sq hU_nn]
    rw [hsqrt, ← mul_assoc (Real.sqrt εB)⁻¹, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hεB),
      one_mul, hhx_norm]
    have hSb : Cb * Sb = s * hx := mul_div_cancel₀ (s * hx) hCb.ne'
    rw [hSb]
    have hRHS : (k * hx + s * hx) / (1 / 32 : ℝ) = 32 * (k + s) * σ * ‖g + P i (G g)‖ := by
      dsimp only [hx]
      ring
    rw [hRHS]
    have hbound := hEst i g hg
    calc εB * U = εB / ρ * ‖G g‖ := by dsimp only [U]; ring
      _ ≤ εB / ρ * (ρ * (32 * (k + s) / εB) * σ * ‖g + P i (G g)‖) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 32 * (k + s) * σ * ‖g + P i (G g)‖ := by
          field_simp [hρ.ne', hεB.ne']

/-- Section 5.4, (5.40) and Proposition 5.3(ii), (5.13): instantiates
`TimeLineAmbientDirichletSolve.exists_timeLineDirichletJet_of_ambientBasicB` with the constructed
ambient solve `timeLinePhysicalAmbientSolve`, compact corrections
`timeLinePhysicalCompactCorrection`, and regularized weak tests `timeLinePhysicalTubeTest`,
discharging `hB`, `hDir`, `hlim`, and `htrial`. -/
theorem exists_timeLineDirichletJet_of_physicalAmbientSolve
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {εB k Cb s ρ σ : ℝ}
    (hεB : 0 < εB) (hk : 0 ≤ k) (hCb : 0 < Cb) (hs : 0 ≤ s) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hks : 0 < k + s)
    (G₀ : S →L[ℝ] X) (P₀ : ι → X →L[ℝ] Y) (hP₀ : ∀ i, IsCompactOperator (P₀ i))
    (hP₀core : ∀ i U, ∀ᵐ z ∂μ, z ∉ timeLineSourceCore r → P₀ i U z = 0)
    (hDir₀ : ∀ g, IsAcousticDirichletTubeJet J (G₀ g))
    {D : Set S} (hD : Dense D)
    (hEst : ∀ i g, g ∈ D →
      ‖G₀ g‖ ≤ ρ * (32 * (k + s) / εB) * σ *
        ‖g + timeLinePhysicalCompactCorrection v e n r R P₀ i
          (timeLinePhysicalAmbientSolve v e n r R G₀ g)‖)
    (A : X →L[ℝ] Y) (A_reg : ι → X →L[ℝ] Y)
    (hA : Tendsto A_reg l (𝓝 A))
    (hEq : ∀ i g, A_reg i (G₀ g) = timeLineChartRhs v e n r R g + P₀ i (G₀ g))
    (u : Y) (hu : ∀ᵐ z ∂μ, z ∉ timeLineSourceCore r → u z = 0) :
    ∃ U : X, IsAcousticDirichletTubeJet J U ∧ A U = u ∧
      ‖U‖ ≤ (ρ * (32 * (k + s) / εB) * σ) * ‖u‖ := by
  let G := timeLinePhysicalAmbientSolve v e n r R G₀
  let P := timeLinePhysicalCompactCorrection v e n r R P₀
  let test := timeLinePhysicalTubeTest v e n r R A_reg
  have hB : TubeBasicB ℝ G P D εB k Cb s ρ σ :=
    tubeBasicB_of_norm_bound v e hεB hCb hρ hσ G P D fun i g hg ↦ by
      rw [norm_timeLinePhysicalAmbientSolve_apply]
      exact hEst i g hg
  exact exists_timeLineDirichletJet_of_ambientBasicB v e n r R
    hεB hk hs hρ hσ hks G P
    (isCompactOperator_timeLinePhysicalCompactCorrection v e n r R P₀ hP₀)
    hD hB
    (isAcousticDirichletTubeJet_physicalAmbientSolve v e n r R G₀ hDir₀)
    A test
    (tendsto_timeLinePhysicalTubeTest_of_tendsto_operator v e n r R A_reg A hA)
    (timeLinePhysicalTubeTest_apply_solve v e n r R G₀ P₀ A_reg hP₀core hEq)
    u hu

/-- Section 5.4, (5.40) and Proposition 5.3(ii), (5.13): specialization of
`exists_timeLineDirichletJet_of_physicalAmbientSolve` to `acousticWeakTubeOperator (by decide : 2 ≤
41) b`, obtaining `hlim` from `L^∞` convergence of the regularized tube coefficients `b_reg i → b`.
-/
theorem exists_timeLineDirichletJet_of_physicalCoeffLimit
    {ι : Type*} {l : Filter ι} [l.NeBot] [SFinite ν]
    {εB k Cb s ρ σ : ℝ}
    (hεB : 0 < εB) (hk : 0 ≤ k) (hCb : 0 < Cb) (hs : 0 ≤ s) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hks : 0 < k + s)
    (G₀ : S →L[ℝ] X) (P₀ : ι → X →L[ℝ] Y) (hP₀ : ∀ i, IsCompactOperator (P₀ i))
    (hP₀core : ∀ i U, ∀ᵐ z ∂μ, z ∉ timeLineSourceCore r → P₀ i U z = 0)
    (hDir₀ : ∀ g, IsAcousticDirichletTubeJet J (G₀ g))
    {D : Set S} (hD : Dense D)
    (hEst : ∀ i g, g ∈ D →
      ‖G₀ g‖ ≤ ρ * (32 * (k + s) / εB) * σ *
        ‖g + timeLinePhysicalCompactCorrection v e n r R P₀ i
          (timeLinePhysicalAmbientSolve v e n r R G₀ g)‖)
    (b_reg : ι → Q → Lp ℝ ∞ μ) (b : Q → Lp ℝ ∞ μ)
    (hb : ∀ q, Tendsto (fun i ↦ b_reg i q) l (𝓝 (b q)))
    (hEq : ∀ i g,
      acousticWeakTubeOperator (by decide : 2 ≤ 41) (b_reg i) (G₀ g) =
        timeLineChartRhs v e n r R g + P₀ i (G₀ g))
    (u : Y) (hu : ∀ᵐ z ∂μ, z ∉ timeLineSourceCore r → u z = 0) :
    ∃ U : X, IsAcousticDirichletTubeJet J U ∧
      acousticWeakTubeOperator (by decide : 2 ≤ 41) b U = u ∧
      ‖U‖ ≤ (ρ * (32 * (k + s) / εB) * σ) * ‖u‖ :=
  exists_timeLineDirichletJet_of_physicalAmbientSolve v e n r R
    hεB hk hCb hs hρ hσ hks G₀ P₀ hP₀ hP₀core hDir₀ hD hEst
    (acousticWeakTubeOperator (by decide : 2 ≤ 41) b)
    (fun i ↦ acousticWeakTubeOperator (by decide : 2 ≤ 41) (b_reg i))
    (tendsto_acousticWeakTubeOperator_of_tendsto_coeff v e n r R (by decide : 2 ≤ 41) b_reg b hb)
    hEq u hu

end PhysicalAmbient

end NLW
