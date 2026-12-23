module

public import NLW.Acoustic.GraphAdjointExtension
public import NLW.Acoustic.GraphTransposeMatch
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Tactic.Linarith

/-! # Smooth time extensions of the all-space graph coefficients

A smooth time map takes values in the original open time domain and agrees with
the original time on a late tail. The spatial cutoff and exterior coefficients
are independent of this change of time.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- A smooth time map that freezes early times at `t₀ + η`. -/
@[expose] def graphCoefficientTime (t₀ η a : ℝ) : ℝ :=
  t₀ + η + (a - t₀ - η) * Real.smoothTransition ((a - t₀ - η) / η)

/-- The time map stays in the original open time domain. -/
theorem lt_graph_coefficient_time {t₀ η : ℝ} (hη : 0 < η) (a : ℝ) :
    t₀ < graphCoefficientTime t₀ η a := by
  unfold graphCoefficientTime
  by_cases h : a - t₀ - η ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hη.le), mul_zero,
      add_zero]
    exact lt_add_of_pos_right _ hη
  · exact (lt_add_of_pos_right t₀ hη).trans_le
      (le_add_of_nonneg_right (mul_nonneg (le_of_not_ge h) (Real.smoothTransition.nonneg _)))

/-- The time map is the identity from `t₀ + 2 * η` onward. -/
theorem graph_coefficient_time_eq {t₀ η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) :
    graphCoefficientTime t₀ η a = a := by
  have h : 1 ≤ (a - t₀ - η) / η := (le_div_iff₀ hη).2 (by linarith only [ha])
  rw [graphCoefficientTime, Real.smoothTransition.one_of_one_le h, mul_one]
  linarith

/-- The time map is smooth on the whole real line. -/
theorem contDiff_graph_coefficient_time (t₀ η : ℝ) :
    ContDiff ℝ ∞ (graphCoefficientTime t₀ η) := by
  have hs : ContDiff ℝ ∞ (fun a : ℝ ↦ a - t₀ - η) :=
    (contDiff_id.sub contDiff_const).sub contDiff_const
  exact contDiff_const.add
    (hs.mul (Real.smoothTransition.contDiff.comp (hs.div_const η)))

/-- Extend a spacetime coefficient by composing only its time coordinate. -/
@[expose] def graphCoefficientTimeExtend {E : Type*} (t₀ η : ℝ) (f : ST → E) (z : ST) : E :=
  f (graphCoefficientTime t₀ η z.1, z.2)

/-- Pulling back a smooth coefficient on the open time domain gives a globally smooth one. -/
theorem contDiff_graph_coefficient_time_extend
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ η : ℝ}
    (hη : 0 < η) {f : ST → E} (hf : ContDiffOn ℝ ∞ f (Ioi t₀ ×ˢ univ)) :
    ContDiff ℝ ∞ (graphCoefficientTimeExtend t₀ η f) :=
  hf.comp_contDiff
    (((contDiff_graph_coefficient_time t₀ η).comp contDiff_fst).prodMk contDiff_snd)
    (fun z ↦ ⟨lt_graph_coefficient_time hη z.1, mem_univ z.2⟩)

/-- Coefficient values agree on the closed late tail. -/
theorem graph_coefficient_time_extend_eq {E : Type*} {t₀ η : ℝ} (hη : 0 < η)
    (f : ST → E) {z : ST} (hz : t₀ + 2 * η ≤ z.1) :
    graphCoefficientTimeExtend t₀ η f z = f z := by
  rw [graphCoefficientTimeExtend, graph_coefficient_time_eq hη hz]

/-- All graph time derivatives agree locally on the open late tail. -/
theorem graph_coefficient_time_extend_time_jet_eqOn {t₀ η : ℝ} (hη : 0 < η)
    (f : ST → ℝ) (m : ℕ) :
    EqOn (graphAdjointTimeJet m (graphCoefficientTimeExtend t₀ η f))
      (graphAdjointTimeJet m f) (Ioi (t₀ + 2 * η) ×ˢ univ) := by
  induction m with
  | zero => exact fun _ hz ↦ graph_coefficient_time_extend_eq hη f hz.1.le
  | succ m ih =>
    intro z hz
    have hloc : graphAdjointTimeJet m (graphCoefficientTimeExtend t₀ η f) =ᶠ[𝓝 z]
        graphAdjointTimeJet m f :=
      Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz) fun _ hy ↦ ih hy
    rw [graphAdjointTimeJet, graphAdjointTimeJet, spacetimeBasisPartial, spacetimeBasisPartial,
      hloc.fderiv_eq]

/-- Entire spatial slices of each time jet agree on the late tail. This equality
also preserves every spatial derivative after subtraction of an exterior constant. -/
theorem graph_coefficient_time_extend_time_jet_slice_eq {t₀ η a : ℝ} (hη : 0 < η)
    (ha : t₀ + 2 * η < a) (f : ST → ℝ) (m : ℕ) :
    (fun x ↦ graphAdjointTimeJet m (graphCoefficientTimeExtend t₀ η f) (a, x)) =
      fun x ↦ graphAdjointTimeJet m f (a, x) :=
  funext fun x ↦ graph_coefficient_time_extend_time_jet_eqOn hη f m ⟨ha, mem_univ x⟩

/-- Spatial jets of each time derivative have exactly their original values,
also when taken after subtracting the spatially constant part. -/
theorem iteratedFDeriv_graph_coefficient_time_extend_time_jet {t₀ η a : ℝ} (hη : 0 < η)
    (ha : t₀ + 2 * η < a) (f : ST → ℝ) (m n : ℕ) (c : ℝ) (x : Space) :
    iteratedFDeriv ℝ n (fun y ↦ graphAdjointTimeJet m
      (graphCoefficientTimeExtend t₀ η f) (a, y) - c) x =
    iteratedFDeriv ℝ n (fun y ↦ graphAdjointTimeJet m f (a, y) - c) x :=
  congrArg (fun g : Space → ℝ ↦ iteratedFDeriv ℝ n (fun y ↦ g y - c) x)
    (graph_coefficient_time_extend_time_jet_slice_eq hη ha f m)

/-- The mixed jet in the physical wave bounds uses the time direction `(1, 0)`. -/
theorem iteratedFDeriv_graph_coefficient_time_extend_fderiv_time {t₀ η a : ℝ}
    (hη : 0 < η) (ha : t₀ + 2 * η < a) (f : ST → ℝ) (n : ℕ) (c : ℝ) (x : Space) :
    iteratedFDeriv ℝ n (fun y ↦
      fderiv ℝ (graphCoefficientTimeExtend t₀ η f) (a, y) (1, 0) - c) x =
    iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f (a, y) (1, 0) - c) x := by
  simpa only [graphAdjointTimeJet, spacetimeBasisPartial, spacetimeBasisDirection_zero] using
    iteratedFDeriv_graph_coefficient_time_extend_time_jet hη ha f 1 n c x

/-- Late-tail restriction of the spatial estimates for a time jet, including
the original constants and the original time-dependent cost. -/
theorem GraphAdjointGlobalJets.time_extend {t₀ η : ℝ} (hη : 0 < η)
    {ρ : ℝ → ℝ} {N : WithTop ℕ} {f : ST → ℝ} {m : ℕ}
    (hf : GraphAdjointGlobalJets t₀ ρ N (graphAdjointTimeJet m f)) :
    GraphAdjointGlobalJets (t₀ + 2 * η) ρ N
      (graphAdjointTimeJet m (graphCoefficientTimeExtend t₀ η f)) := by
  have htime (a : ℝ) (ha : t₀ + 2 * η < a) : t₀ < a := by linarith only [hη, ha]
  obtain ⟨C, hC, hb⟩ := hf.bounds
  refine ⟨fun a ha ↦ ?_, ⟨C, hC, fun n hn a ha x ↦ ?_⟩⟩
  · rw [graph_coefficient_time_extend_time_jet_slice_eq hη ha f m]
    exact hf.smooth a (htime a ha)
  · rw [graph_coefficient_time_extend_time_jet_slice_eq hη ha f m]
    exact hb n hn a (htime a ha) x

/-- Globally defined drift with the spatially compact extension in each slice. -/
@[expose] def graphGlobalDrift {r R : ℝ} (t₀ η : ℝ) (hr : 0 < r) (hrR : r < R)
    (ψ : ST → ℝ) (z : ST) : Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
    (fun i ↦ graphCoefficientTimeExtend t₀ η (graphAdjointExtendedDrift t₀ hr hrR ψ i) z)

/-- Globally defined spatial matrix, with identity exterior value. -/
@[expose] def graphGlobalMatrix {r R : ℝ} (t₀ η : ℝ) (hr : 0 < r) (hrR : r < R)
    (ψ : ST → ℝ) (i j : Fin 3) : ST → ℝ :=
  graphCoefficientTimeExtend t₀ η (graphAdjointExtendedMatrix t₀ hr hrR ψ i j)

/-- Globally defined compact potential remainder. -/
@[expose] def graphGlobalPotential {r R : ℝ} (t₀ η : ℝ) (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) : ST → ℝ :=
  graphCoefficientTimeExtend t₀ η (graphAdjointExtendedPotential t₀ hr hrR p ψ V H P)

/-- Each drift coordinate is the time extension of its original spatial extension. -/
theorem graph_global_drift_apply {t₀ η r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (ψ : ST → ℝ) (z : ST) (i : Fin 3) :
    graphGlobalDrift t₀ η hr hrR ψ z i =
      graphCoefficientTimeExtend t₀ η (graphAdjointExtendedDrift t₀ hr hrR ψ i) z :=
  rfl

/-- The globally extended drift and matrix have the smoothness required by
the backward wave construction. -/
theorem contDiff_graph_global_metric {t₀ η r R : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z) :
    ContDiff ℝ ∞ (graphGlobalDrift t₀ η hr hrR ψ) ∧
      ∀ i j, ContDiff ℝ ∞ (graphGlobalMatrix t₀ η hr hrR ψ i j) := by
  obtain ⟨hB, hg⟩ := contDiffOn_graph_adjoint_extended_metric hr hrR hψ hw hd
  exact ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ contDiff_graph_coefficient_time_extend hη (hB i)),
    fun i j ↦ contDiff_graph_coefficient_time_extend hη (hg i j)⟩

/-- The globally extended compact potential remainder is jointly smooth. -/
theorem contDiff_graph_global_potential {t₀ η r R : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ V : ST → ℝ} {H P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hH : ContDiffOn ℝ ∞ H (Ioi t₀)) (hP : ContDiffOn ℝ ∞ P (Ioi t₀))
    (hHne : ∀ a > t₀, H a ≠ 0)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z) :
    ContDiff ℝ ∞ (graphGlobalPotential t₀ η hr hrR p ψ V H P) :=
  contDiff_graph_coefficient_time_extend hη
    (contDiffOn_graph_adjoint_extended_potential hr hrR p hψ hV hH hP hHne hw hd)

/-- The exterior drift and remainder still vanish, and the matrix is still the identity. -/
theorem graph_global_coefficients_eq_exterior {t₀ η r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) {z : ST}
    (hz : z.2 ∉ tsupport (graphSourceCutoff hr hrR)) :
    graphGlobalDrift t₀ η hr hrR ψ z = 0 ∧
      (∀ i j, graphGlobalMatrix t₀ η hr hrR ψ i j z = if i = j then 1 else 0) ∧
      graphGlobalPotential t₀ η hr hrR p ψ V H P z = 0 := by
  refine ⟨?_, fun i j ↦ graph_adjoint_extend_eq_const hz, graph_adjoint_extend_eq_const hz⟩
  ext i
  rw [graph_global_drift_apply]
  exact graph_adjoint_extend_eq_const hz

/-- Time extension preserves symmetry globally. -/
theorem graph_global_matrix_symm {t₀ η r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (ψ : ST → ℝ) (i j : Fin 3) (z : ST) :
    graphGlobalMatrix t₀ η hr hrR ψ i j z = graphGlobalMatrix t₀ η hr hrR ψ j i z :=
  graph_adjoint_extended_matrix_symm hr hrR ψ i j (graphCoefficientTime t₀ η z.1, z.2)

/-- The same ellipticity constant as for the spatial extension works at every time. -/
theorem graph_global_matrix_elliptic {t₀ η r R : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} {ell : ℝ}
    (hlocal : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, ∀ ξ : Fin 3 → ℝ,
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j z * (ξ i * ξ j))
    (z : ST) (ξ : Fin 3 → ℝ) :
    min ell 1 * (∑ i, ξ i ^ 2) ≤
      ∑ i, ∑ j, graphGlobalMatrix t₀ η hr hrR ψ i j z * (ξ i * ξ j) :=
  graph_adjoint_extended_matrix_elliptic hr hrR hlocal (lt_graph_coefficient_time hη z.1) ξ

/-- The original drift and matrix jet estimates apply on the late tail for
both uniform and time-scaled spatial costs. -/
theorem graph_global_metric_jets {t₀ η r R : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    (hρ : ∀ a > t₀, 1 ≤ ρ a) (hN : 0 ≤ N)
    (hψ : GraphFixedJets t₀ R ρ N 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {m : ℕ} (hm : m ≤ 3) :
    (∀ i, GraphAdjointGlobalJets (t₀ + 2 * η) ρ N
      (graphAdjointTimeJet m (fun z ↦ graphGlobalDrift t₀ η hr hrR ψ z i))) ∧
    ∀ i j, GraphAdjointGlobalJets (t₀ + 2 * η) ρ N
      (graphAdjointTimeJet m (graphGlobalMatrix t₀ η hr hrR ψ i j)) := by
  obtain ⟨hB, hg⟩ := graph_adjoint_extended_metric_jets hr hrR hρ hN hψ hw hd hwlo hdlo hm
  exact ⟨fun i ↦ (hB i).time_extend hη, fun i j ↦ (hg i j).time_extend hη⟩

/-- On the late inner ball all three coefficients agree with the physical graph. -/
theorem graph_global_coefficients_eqOn_inner {t₀ η r R : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hrR : r < R) (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) :
    let D := Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r
    (∀ i, EqOn (fun z ↦ graphGlobalDrift t₀ η hr hrR ψ z i) (graphTrialDrift ψ i) D) ∧
    (∀ i j, EqOn (graphGlobalMatrix t₀ η hr hrR ψ i j) (graphTrialSpatialMatrix ψ i j) D) ∧
    EqOn (graphGlobalPotential t₀ η hr hrR p ψ V H P) (graphTrialPotential p ψ V H P) D := by
  intro D
  have he {c : ℝ} {f : ST → ℝ} {z : ST} (hz : z ∈ D) :
      graphCoefficientTimeExtend t₀ η (graphAdjointExtend t₀ (graphSourceCutoff hr hrR) c f) z =
        f z := by
    have ha : t₀ + 2 * η < z.1 := hz.1
    rw [graph_coefficient_time_extend_eq hη _ ha.le]
    exact graph_adjoint_extend_eq (by linarith only [hη, ha])
      ((graph_source_cutoff_spec hr hrR).2.2.2.2 _ (ball_subset_closedBall hz.2))
  exact ⟨fun i z hz ↦ (graph_global_drift_apply hr hrR ψ z i).trans (he hz),
    fun _ _ _ hz ↦ he hz, fun _ hz ↦ he hz⟩

/-- With any constant shift, the global coefficients give the physical graph
adjoint on the late inner ball. -/
theorem graph_global_selection_adjoint_eqOn {t₀ η r R : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hrR : r < R) {p : ℕ} {ψ V : ST → ℝ} {H P : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ (graphGlobalDrift t₀ η hr hrR ψ))
    (hd : ∀ i j, ContDiff ℝ ∞ (graphGlobalMatrix t₀ η hr hrR ψ i j))
    (b : ℝ) {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    EqOn (joinWaveSelectionAdjoint (graphGlobalDrift t₀ η hr hrR ψ) b
      (graphGlobalMatrix t₀ η hr hrR ψ) H (fun a ↦ (p : ℝ) * P a ^ (p - 1))
      (graphGlobalPotential t₀ η hr hrR p ψ V H P) (fun z ↦ (φ z : ℂ)))
      (fun z ↦ (graphTrialAdjoint p ψ V H P b φ z : ℂ))
      (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r) := by
  obtain ⟨hDrift, hMatrix, hPotential⟩ := graph_global_coefficients_eqOn_inner hη hr hrR p ψ V H P
  exact joinWaveSelectionAdjoint_eq_graphTrialAdjoint_on (isOpen_Ioi.prod isOpen_ball)
    hB hd hDrift hMatrix (fun _ ↦ rfl) hPotential b hφ

/-- For compact tests supported in the late inner ball, the unweighted
selection adjoint equals the physical graph transpose on all spacetime. -/
theorem graph_global_selection_adjoint_eq_graphLinearWaveTranspose {t₀ η r R : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) {p : ℕ} (hp : 1 < p)
    {ψ V φ : ST → ℝ} {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε) {P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - inner ℝ g z.2)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r) :
    joinWaveSelectionAdjoint (graphGlobalDrift t₀ η hr hrR ψ) (graphTrialDensityRate p δ)
      (graphGlobalMatrix t₀ η hr hrR ψ) (acousticScale h δ)
      (fun a ↦ (p : ℝ) * P a ^ (p - 1))
      (graphGlobalPotential t₀ η hr hrR p ψ V (acousticScale h δ) P)
      (fun z ↦ (φ z : ℂ)) = fun z ↦ (graphLinearWaveTranspose p ψ h δ V φ z : ℂ) := by
  have hsub : Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r ⊆ Ioi t₀ ×ˢ ball (0 : Space) R := by
    intro z hz
    have ha : t₀ + 2 * η < z.1 := hz.1
    have ha' : t₀ < z.1 := by linarith only [hη, ha]
    exact ⟨ha', ball_subset_ball hrR.le hz.2⟩
  have hrad z hz := (pow_pos hε 2).trans_le
    (sq_le_physicalGraphRadicand_of_timelike_gap hε.le (hgap z hz))
  obtain ⟨hB, hd⟩ := contDiff_graph_global_metric hη hr hrR hψ hw hrad
  obtain ⟨hDrift, hMatrix, hPotential⟩ :=
    graph_global_coefficients_eqOn_inner hη hr hrR p ψ V (acousticScale h δ) P
  exact joinWaveSelectionAdjoint_eq_graphLinearWaveTranspose (isOpen_Ioi.prod isOpen_ball)
    hp hh hε (hψ.mono hsub) (hV.mono hsub) (fun z hz ↦ hgap z (hsub hz))
    (fun z hz ↦ hw z (hsub hz)) hB hd hDrift hMatrix (fun _ ↦ rfl) hPotential hφ hc hs


end NLW
