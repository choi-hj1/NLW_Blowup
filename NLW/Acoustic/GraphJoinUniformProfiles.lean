module

public import NLW.Acoustic.GraphJoinFrozenProfiles
public import NLW.Acoustic.GraphCarrierUniformFamily

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A common energy constant for the actual frozen graph-join profiles -/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space

private theorem graph_join_fast_phase_eq {h δ : ℝ} (hh : 0 < h) (hδ : δ ≠ 0) :
    acousticFastPhase h δ = fun a ↦ 1 / (δ * sourceScheduleScale h δ a) := by
  funext a
  rw [acousticFastPhase, ite_eq_right hδ, sourceScheduleScale, neg_mul, Real.exp_neg]
  field_simp [hh.ne', hδ, Real.exp_ne_zero]

variable {E G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- The realized smoothed trial family supplies the graph-join profile hypotheses
with one energy constant across all reference scales. The bounds hold on the
whole cylinder after the time extension, for arbitrary angle parameters. -/
theorem exists_graph_join_uniform_frozen_profiles
    (rate : E) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] Y)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {wave : ℕ → Y → ℝ}
    {Pwave : Y → ℝ} {P : ℝ → ℝ}
    {δ t₀ η r R w ε h₀ : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε) (p : ℕ)
    (hP : ContDiff ℝ ∞ P) (hPper : Function.Periodic P (2 * Real.pi))
    (hangle : ∀ q : (E × ℝ) × ST, Pwave (Q q) = P q.1.2)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C)
    (hreg : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hjets : ∀ i ∈ Finset.Icc 2 200, ∀ n ≤ 200, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (wave i) y‖ ≤ C) :
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ (h : ℝ) := graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ
    (∀ h ∈ Ioo (0 : ℝ) h₀, ∃ graph : RegularGraphTrial h δ t₀,
      graph.r = R ∧ w ≤ graph.wMin ∧ ε ≤ graph.ε ∧ graph.ψ = ψ h ∧ graph.V = Φ h) →
    let B := fun h i z ↦ graphGlobalDrift t₀ η hr hrR (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr hrR (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr hrR p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun a ↦ P (1 / (δ * sourceScheduleScale h δ a)))
    let V := fun a ↦ (p : ℝ) * P a ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    ∃ J ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ (Ω : Fin 2 → ℝ) (Ωε : ℝ)
      (θ : Fin 2 → AddCircle (2 * Real.pi)),
      (F h).EnergyBounds δ Ω Ωε J ∧
      (∀ q i, (F h).B δ Ω Ωε h θ i q = B h i (levelPhysicalCoordinates q)) ∧
      (∀ q i j, (F h).b δ Ω Ωε h θ i j q = d h i j (levelPhysicalCoordinates q)) ∧
      (∀ a, (F h).V₀ δ h a = V (1 / (δ * sourceScheduleScale h δ a))) ∧
      (∀ q, (F h).W₀ δ Ω Ωε h θ q = W h (levelPhysicalCoordinates q)) := by
  intro ψ Φ hrealize B d W V F
  obtain ⟨_, _, D, hD, hmetric⟩ :=
    exists_graph_trial_uniform_metric_bounds rate L hη hr hrR hw hε hscale hf hbd
  obtain ⟨Cg, hCg, hgeom⟩ := exists_graph_trial_uniform_geometric_potential_bound
    rate L hr hrR hw hε hscale
    (fun i hi ↦ (hf i hi).of_le (by decide))
    (fun i hi n hn ↦ hbd i hi n (hn.trans (by decide)))
  obtain ⟨M, hM⟩ := (hPper.isBounded_of_continuous
    (mul_ne_zero (by norm_num) Real.pi_ne_zero) hP.continuous).exists_norm_le
  have hPb (a : ℝ) : |P a| ≤ M := hM _ (mem_range_self a)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hPb 0)
  obtain ⟨Cw, hCw, hwave⟩ := exists_graph_trial_uniform_waveform_potential_bound
    rate Q hangle hreg hjets δ p hM₀ hPb
  let Vmax := (p : ℝ) * M ^ (p - 1)
  have hVm : 0 ≤ Vmax := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM₀ _)
  let J := 2 * D + Cg + Cw + Vmax
  have hJ : 0 ≤ J := by dsimp only [J]; linarith only [hD, hCg, hCw, hVm]
  have hDJ : D ≤ J := by dsimp only [J]; linarith only [hD, hCg, hCw, hVm]
  refine ⟨J, hJ, fun h hh Ω Ωε θ ↦ ⟨?_,
    graph_join_frozen_profiles_match Ω Ωε θ hh.1 hδ.ne'⟩⟩
  obtain ⟨graph, hR, hw', hε', hψ, hΦ⟩ := hrealize h hh
  obtain ⟨hBs, hds, _, _, hdb, _, hBjet, _⟩ := hmetric h hh graph hR hw' hε' hψ
  let H := sourceScheduleScale h δ
  let P₀ := fun a ↦ P (1 / (δ * H a))
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHne (a : ℝ) : H a ≠ 0 := (mul_pos hh.1 (Real.exp_pos _)).ne'
  have hP₀ : ContDiff ℝ ∞ P₀ := hP.comp
    (contDiff_const.div (contDiff_const.mul hH) fun a ↦ mul_ne_zero hδ.ne' (hHne a))
  have hW : ContDiff ℝ ∞ (W h) := by
    have hsψ := graph.phase_smooth
    have hsΦ := graph.trial_smooth
    rw [hψ, hR] at hsψ
    rw [hΦ, hR] at hsΦ
    apply contDiff_graph_global_potential hη hr hrR p hsψ hsΦ hH.contDiffOn hP₀.contDiffOn
      (fun a _ ↦ hHne a)
    · intro z hz
      rw [← hR] at hz
      rw [← hψ]
      exact graph.slope_pos hz
    · intro z hz
      rw [← hR] at hz
      rw [← hψ]
      exact (sq_pos_of_pos graph.gap_pos).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  have hB (i : Fin 3) : ContDiff ℝ ∞ (B h i) := by
    rw [show B h i = fun z ↦ graphGlobalDrift t₀ η hr hrR graph.ψ z i by rw [hψ]]
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hBs
  have hBj (i : Fin 3) (a : ℝ) (x : Space) (n : ℕ) (hn : n ≤ 102) :
      ‖iteratedFDeriv ℝ n (fun y ↦ B h i (a, y)) x‖ ≤ D := by
    rw [show B h i = fun z ↦ graphGlobalDrift t₀ η hr hrR graph.ψ z i by rw [hψ]]
    exact (norm_iteratedFDeriv_graph_drift_component_le hBs a x i n).trans (hBjet n hn a x)
  refine graph_join_frozen_profiles_energyBounds Ω Ωε hh.1 hδ.ne' hJ hB
    (by simpa only [hψ] using hds) (continuous_const.mul (hP.continuous.pow _)) hW.continuous
    (fun i z ↦ ?_) (fun z ↦ ?_) (fun i j z ↦ ?_) (fun a ↦ ?_) (fun z ↦ ?_)
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hBj i z.1 z.2 0 (by decide)).trans hDJ
  · obtain ⟨a, x⟩ := z
    have hterm (i : Fin 3) :
        |fderiv ℝ (B h i) (a, x) (levelPhysicalCoordinates (scalarSpatialDirection i))| ≤ D := by
      let T := ContinuousLinearMap.inr ℝ ℝ Space
      have hT : HasFDerivAt (fun y : Space ↦ (a, y)) T x := by
        simpa only [T, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
          using (T.hasFDerivAt.const_add (a, 0))
      have hcomp : fderiv ℝ (fun y ↦ B h i (a, y)) x = (fderiv ℝ (B h i) (a, x)).comp T :=
        (((hB i).differentiable (by simp) (a, x)).hasFDerivAt.comp x hT).fderiv
      have he : levelPhysicalCoordinates (scalarSpatialDirection i) =
          T (EuclideanSpace.basisFun (Fin 3) ℝ i) := by rw [EuclideanSpace.basisFun_apply]; rfl
      rw [he, ← ContinuousLinearMap.comp_apply, ← hcomp, ← Real.norm_eq_abs]
      refine ((fderiv ℝ (fun y ↦ B h i (a, y)) x).le_opNorm _).trans ?_
      rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i, mul_one,
        ← norm_iteratedFDeriv_one]
      exact hBj i a x 1 (by decide)
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    dsimp only [J]
    linarith only [hD, hCg, hCw, hVm]
  · exact (by simpa only [hψ] using hdb z i j : |d h i j z| ≤ D).trans hDJ
  · change |(p : ℝ) * P a ^ (p - 1)| ≤ J
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p), abs_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hPb a) _) (Nat.cast_nonneg p)).trans
      (show Vmax ≤ J by dsimp only [J]; linarith only [hD, hCg, hCw])
  · let z' : ST := (graphCoefficientTime t₀ η z.1, z.2)
    have hz' : t₀ < z'.1 := lt_graph_coefficient_time hη z.1
    let A := graphAdjointExtendedPotential t₀ hr hrR p (ψ h) (P₀ ∘ Prod.fst) H P₀ z'
    let K := graphAdjointExtendedPotential t₀ hr hrR p (ψ h) (Φ h) H P₀ z'
    have hA : |A| ≤ Cg := by
      have hg := hgeom h hh graph hR hw' hε' hψ p H P₀ z' hz'
      rwa [hψ] at hg
    have hcorr := hwave h hh.1 z' (hscale h hh z'.1 hz') (ψ h)
    have hPfast : P ∘ acousticFastPhase h δ = P₀ := by rw [graph_join_fast_phase_eq hh.1 hδ.ne']; rfl
    rw [hPfast] at hcorr
    have hKA : |K - A| ≤ Cw := by
      dsimp only [K, A]
      simp only [graphAdjointExtendedPotential, graphAdjointExtend, graphSourceExtend, ite_eq_left hz',
        sub_zero, zero_add, ← mul_sub, abs_mul]
      have hcut := (graph_source_cutoff_spec hr hrR).2.2.2.1 z'.2
      rw [abs_of_nonneg hcut.1]
      exact (mul_le_mul_of_nonneg_left hcorr hcut.1).trans (mul_le_of_le_one_left hCw hcut.2)
    change |K| ≤ J
    rw [← sub_add_cancel K A]
    exact (abs_add_le _ _).trans ((add_le_add hKA hA).trans
      (by dsimp only [J]; linarith only [hD, hVm]))

end NLW
