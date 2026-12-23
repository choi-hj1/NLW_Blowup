module

public import NLW.Acoustic.TimeLineChartSourceLift

import all NLW.Acoustic.TimeLineChartSourceLift

/-! # Ambient extension and a necessary estimate for the time-line chart solve

Zero extension of every chart slot gives an isometric section of the fixed
ambient jet restriction. Compact source inversion and exact test readback
would give a bounded Dirichlet 41-jet solution for every core-supported
chart source in `L²`. This implies a lower bound for the corresponding
test pairings.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

section Chart

variable (v e : ℝ × ℝ) (n : ℕ) (r R : ℝ)

local notation "I" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "B" => Metric.ball (0 : Space) R
local notation "J" => Set.ofPred (fun η : ℝ ↦ |η| < r)
local notation "ν" => timeLineChartMeasure v e r
local notation "μ" => timeLineSourceChartMeasure v e n r R
local notation "μa" => timeLineAmbientMeasure v e
local notation "Y" => Lp ℝ 2 μ
local notation "S" => Lp ℝ 2 μa
local notation "X" => AcousticWeakTubeJet 41 I B ν
local notation "E" => TimeLineAmbientJet v e

private theorem ae_timeLineChartSource (u : Y) :
    (timeLineChartSource (v := v) (e := e) (n := n) (r := r) (R := R) u :
      (ℝ × Space) × ℝ → ℝ) =ᵐ[μa]
      (timeLineSourceChartDomain n r R).indicator u := by
  exact MemLp.coeFn_toLp _

private noncomputable def timeLineChartSourceLinear : Y →ₗ[ℝ] S where
  toFun := timeLineChartSource (v := v) (e := e) (n := n) (r := r) (R := R)
  map_add' u w := by
    have hchart : ∀ᵐ z ∂μa, z ∈ timeLineSourceChartDomain n r R →
        (u + w) z = u z + w z := by
      apply (ae_restrict_iff' (measurableSet_chartDomain n r R)).mp
      rw [← chartMeasure_eq_restrict v e n r R]
      exact Lp.coeFn_add u w
    apply Lp.ext
    filter_upwards [ae_timeLineChartSource v e n r R (u + w),
      Lp.coeFn_add (timeLineChartSource u) (timeLineChartSource w),
      ae_timeLineChartSource v e n r R u, ae_timeLineChartSource v e n r R w,
      hchart] with z huw hsum hu hw hz
    change timeLineChartSource (u + w) z = (timeLineChartSource u + timeLineChartSource w) z
    by_cases hz' : z ∈ timeLineSourceChartDomain n r R
    · simpa only [huw, hsum, Pi.add_apply, hu, hw, indicator_of_mem hz'] using hz hz'
    · simp only [huw, hsum, Pi.add_apply, hu, hw, indicator_of_notMem hz', add_zero]
  map_smul' c u := by
    have hchart : ∀ᵐ z ∂μa, z ∈ timeLineSourceChartDomain n r R →
        (c • u) z = c • u z := by
      apply (ae_restrict_iff' (measurableSet_chartDomain n r R)).mp
      rw [← chartMeasure_eq_restrict v e n r R]
      exact Lp.coeFn_smul c u
    apply Lp.ext
    filter_upwards [ae_timeLineChartSource v e n r R (c • u),
      Lp.coeFn_smul c (timeLineChartSource u),
      ae_timeLineChartSource v e n r R u, hchart] with z hcu hsmul hu hz
    change timeLineChartSource (c • u) z = (c • timeLineChartSource u) z
    by_cases hz' : z ∈ timeLineSourceChartDomain n r R
    · simpa only [hcu, hsmul, Pi.smul_apply, hu, indicator_of_mem hz'] using hz hz'
    · simp only [hcu, hsmul, Pi.smul_apply, hu, indicator_of_notMem hz', smul_zero]

/-- Componentwise zero extension preserves the square-sum chart jet norm. -/
noncomputable def timeLineChartJetExtension : X →ₗᵢ[ℝ] E where
  toLinearMap :=
    { toFun := fun U ↦ WithLp.toLp 2 (fun j ↦ timeLineChartSourceLinear v e n r R (U j))
      map_add' := fun U V ↦ PiLp.ext fun j ↦
        map_add (timeLineChartSourceLinear v e n r R) (U j) (V j)
      map_smul' := fun c U ↦ PiLp.ext fun j ↦
        map_smul (timeLineChartSourceLinear v e n r R) c (U j) }
  norm_map' U := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖timeLineChartSource (U j)‖ ^ 2 = ‖U j‖ ^ 2
    rw [norm_timeLineChartSource]

/-- Restricting the ambient extension recovers all chart slots, including
the slots used in the lateral Dirichlet condition. -/
theorem timeLineChartRead_jetExtension (U : X) :
    timeLineChartRead v e n r R (timeLineChartJetExtension v e n r R U) = U := by
  apply PiLp.ext
  intro j
  change restrictTimeLineL2 (chartMeasure_le v e n r R) (timeLineChartSource (U j)) = U j
  have hmem : ∀ᵐ z ∂μ, z ∈ timeLineSourceChartDomain n r R := by
    rw [chartMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_chartDomain n r R)
  apply Lp.ext
  refine (coeFn_restrictTimeLineL2 (chartMeasure_le v e n r R)
    (timeLineChartSource (U j))).trans ?_
  filter_upwards [(ae_timeLineChartSource v e n r R (U j)).filter_mono
    (ae_mono (chartMeasure_le v e n r R)), hmem] with z hz hmemz
  rw [hz, indicator_of_mem hmemz]

/-- (5.13). The fixed ambient solver clauses force solvability for every core-supported chart `L²`
datum, with an order-41 jet bound in terms of its `L²` norm. The argument uses the compact source
inverse on the zero extension of the datum. -/
theorem exists_timeLineDirichletJet_of_ambientBasicB
    {ι H : Type*} [NormedAddCommGroup H] {l : Filter ι} [l.NeBot]
    {εB k Cb s ρ σ : ℝ}
    (hεB : 0 < εB) (hk : 0 ≤ k) (hs : 0 ≤ s) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hks : 0 < k + s)
    (G : S →L[ℝ] E) (P : ι → E →L[ℝ] S) (hP : ∀ i, IsCompactOperator (P i))
    {D : Set S} (hD : Dense D) (hB : TubeBasicB H G P D εB k Cb s ρ σ)
    (hDir : ∀ g, IsAcousticDirichletTubeJet J (timeLineChartRead v e n r R (G g)))
    (A : X →L[ℝ] Y) (test : ι → Y → X →L[ℝ] ℝ)
    (hlim : ∀ y, Tendsto (fun i ↦ test i y) l (𝓝 ((innerSL ℝ y).comp A)))
    (htrial : ∀ i y g, test i y (timeLineChartRead v e n r R (G g)) =
      ⟪y, timeLineChartRhs v e n r R (g + P i (G g))⟫_ℝ)
    (u : Y) (hu : ∀ᵐ z ∂μ, z ∉ timeLineSourceCore r → u z = 0) :
    ∃ U : X, IsAcousticDirichletTubeJet J U ∧ A U = u ∧
      ‖U‖ ≤ (ρ * (32 * (k + s) / εB) * σ) * ‖u‖ := by
  let timeLineAmbientDirichletSolveScaledVolume :
      IsLocallyFiniteMeasure (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) :=
    (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  let timeLineAmbientDirichletSolveChartMeasure : IsLocallyFiniteMeasure ν := by
    dsimp only [timeLineChartMeasure]
    infer_instance
  let K := ρ * (32 * (k + s) / εB) * σ
  have hK : 0 < K := tubeBasicBConst_pos hεB hρ hσ hks
  have hpair := pairedEnergyInequality_of_tubeBasicB hB hD hεB hk hs hρ.le hK
  obtain ⟨U, hU, heq, hnorm⟩ :=
    exists_acousticDirichletTubeJet_of_pairedEnergyInequality
      (l := l) G P hP (fun _ f w ↦ ‖f‖ * ‖w‖) hpair
      (timeLineChartRead v e n r R) hDir A test hlim
      (timeLineChartRhs v e n r R) htrial (timeLineChartSource u)
  refine ⟨U, hU, heq.trans (timeLineChartRhs_source u hu), ?_⟩
  change ‖U‖ ≤ ‖timeLineChartRead v e n r R‖ * (1 / (1 / K)) * ‖timeLineChartSource u‖
    at hnorm
  rw [one_div_one_div, norm_timeLineChartSource, mul_assoc] at hnorm
  exact hnorm.trans (((mul_le_mul_of_nonneg_right (norm_timeLineChartRead_le_one v e n r R))
    (mul_nonneg hK.le (norm_nonneg u))).trans_eq (one_mul _))

/-- (5.13). A unit core source with small pairings against all Dirichlet jets gives a lower bound on
any uniform `L²`-to-jet solution constant. -/
theorem one_le_timeLineDirichlet_test_bound_mul
    (A : X →L[ℝ] Y) {u : Y} (hu : ‖u‖ = 1) {η K : ℝ} (hη : 0 ≤ η)
    (htest : ∀ U : X, IsAcousticDirichletTubeJet J U → |⟪u, A U⟫_ℝ| ≤ η * ‖U‖)
    (hsolve : ∃ U : X, IsAcousticDirichletTubeJet J U ∧ A U = u ∧ ‖U‖ ≤ K) :
    1 ≤ η * K := by
  obtain ⟨U, hU, heq, hnorm⟩ := hsolve
  have h := htest U hU
  rw [heq, real_inner_self_eq_norm_sq, hu, one_pow, abs_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left hnorm hη)

end Chart

end NLW
