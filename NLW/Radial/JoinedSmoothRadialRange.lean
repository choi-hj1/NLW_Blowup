module

public import NLW.Radial.JoinedPhysicalInverse
public import NLW.Radial.JoinedAnnularJets
public import NLW.Radial.PhysicalBallSobolevBootstrap
public import NLW.Acoustic.TorusSphereProjectionSobolev

import all NLW.Radial.BallForcingDensity
import all NLW.Radial.JoinedEnergyInverse
import all NLW.Radial.ShellForcingDensity
import NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tangential actions and chart regularity for the joined radial inverse

The separated source realization intertwines torus and sphere pullbacks.
Compact source curves can be differentiated in the physical source norm.
Radial recovery in the shell and the interior elliptic estimate provide
normal derivatives and weak spatial jets, respectively.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace NLW

/-- Tangential pullback keeps the radial coordinate and acts on phase and direction. -/
@[expose] def joinedTangentialTransform (I : Type*) [TopologicalSpace I]
    (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) :
    C((I × OuterTorus) × UnitSphere, (I × OuterTorus) × UnitSphere) :=
  ⟨fun z ↦ ((z.1.1, z.1.2 + θ), sphereMap Q z.2),
    (continuous_id.prodMap (continuous_id.add continuous_const)).prodMap
      ((Q.continuous.comp continuous_subtypeVal).subtype_mk _)⟩

private theorem measurePreserving_joinedTangentialTransform {I : Type*}
    [TopologicalSpace I] [MeasurableSpace I] (μ : Measure I) [SFinite μ]
    (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (joinedTangentialTransform I θ Q)
      ((μ.prod outerTorusMeasure).prod sphereProb)
      ((μ.prod outerTorusMeasure).prod sphereProb) := by
  have hθ : MeasurePreserving (fun x : OuterTorus ↦ x + θ)
      outerTorusMeasure outerTorusMeasure :=
    (measurePreserving_add_right (volume : Measure UnitAddCircle) θ.1).prod
      (measurePreserving_add_right (volume : Measure UnitAddCircle) θ.2)
  exact ((MeasurePreserving.id μ).prod hθ).prod (measurePreserving_sphereMap Q)

private theorem measurePreserving_of_invariant_density {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    {w : X → ℝ≥0∞} (hw : Measurable w) (h : ∀ x, w (T x) = w x) :
    MeasurePreserving T (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨hT.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hT.measurable hs), ← lintegral_indicator hs]
  conv_rhs => rw [← hT.map_eq, lintegral_map (hw.indicator hs) hT.measurable]
  congr 1
  funext x
  by_cases hx : T x ∈ s
  · rw [indicator_of_mem (show x ∈ T ⁻¹' s from hx), indicator_of_mem hx, h]
  · rw [indicator_of_notMem (show x ∉ T ⁻¹' s from hx), indicator_of_notMem hx]

private theorem isFiniteMeasure_interval_comap (a b : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)) := by
  constructor
  rw [comap_subtypeVal_apply measurableSet_Icc volume univ, image_univ, Subtype.range_coe]
  exact isCompact_Icc.measure_lt_top

/-- The unweighted physical ball measure is invariant under tangential pullback. -/
theorem measurePreserving_joinedBallTangentialTransform (R : ℝ) (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (joinedTangentialTransform (Icc (0 : ℝ) R) θ Q)
      (ballForcingMeasure R 1) (ballForcingMeasure R 1) := by
  let _ := isFiniteMeasure_interval_comap 0 R
  unfold ballForcingMeasure
  apply measurePreserving_of_invariant_density
    (measurePreserving_joinedTangentialTransform _ θ Q)
  · simp only [one_apply, one_mul]
    exact measurable_const.mul ((((Real.continuous_sinh.measurable.comp
      (measurable_subtypeVal.comp (measurable_fst.comp measurable_fst))).pow_const 2)).ennreal_ofReal)
  · intro z
    rfl

/-- The unweighted physical shell measure is invariant under tangential pullback. -/
theorem measurePreserving_joinedShellTangentialTransform (a b S : ℝ) (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (joinedTangentialTransform (Icc a b) θ Q)
      (shellForcingMeasure a b S 1) (shellForcingMeasure a b S 1) := by
  let _ := isFiniteMeasure_interval_comap a b
  rw [shellForcingMeasure_eq_withDensity]
  apply measurePreserving_of_invariant_density
    (measurePreserving_joinedTangentialTransform _ θ Q)
  · simp only [one_apply, one_mul]
    exact measurable_const
  · intro z
    rfl

/-- Pullback on the two components of the unweighted joined source space. -/
@[expose] noncomputable def joinedTangentialSourcePullback (R a b S : ℝ) (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) : JoinedL2Source R a b S 1 1 →L[ℝ] JoinedL2Source R a b S 1 1 :=
  let e := WithLp.prodContinuousLinearEquiv 1 ℝ
    (Lp ℝ 2 (ballForcingMeasure R 1)) (Lp ℝ 2 (shellForcingMeasure a b S 1))
  let Tb := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    (measurePreserving_joinedBallTangentialTransform R θ Q)).toContinuousLinearMap
  let Tx := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    (measurePreserving_joinedShellTangentialTransform a b S θ Q)).toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp ((Tb.prodMap Tx).comp e.toContinuousLinearMap)

/-- Tangential pullback preserves the sum of the two physical (L^2) norms. -/
theorem norm_joinedTangentialSourcePullback {R a b S : ℝ} (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) (f : JoinedL2Source R a b S 1 1) :
    ‖joinedTangentialSourcePullback R a b S θ Q f‖ = ‖f‖ := by
  rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1]
  change ‖Lp.compMeasurePreserving _ _ f.fst‖ + ‖Lp.compMeasurePreserving _ _ f.snd‖ =
    ‖f.fst‖ + ‖f.snd‖
  rw [Lp.norm_compMeasurePreserving, Lp.norm_compMeasurePreserving]

/-- Orthogonal pullback preserves the support and degree of a ball forcing mode. -/
@[expose] def BallForcingMode.comp_isometry {R : ℝ} (m : BallForcingMode R)
    (Q : Space ≃ₗᵢ[ℝ] Space) : BallForcingMode R :=
  { m with
    harmonic := m.harmonic ∘ Q
    isSolidHarmonic := m.isSolidHarmonic.comp_isometry Q }

/-- Orthogonal pullback preserves the support and degree of a shell forcing mode. -/
@[expose] def ShellForcingMode.comp_isometry {a b : ℝ} (m : ShellForcingMode a b)
    (Q : Space ≃ₗᵢ[ℝ] Space) : ShellForcingMode a b :=
  { m with
    harmonic := m.harmonic ∘ Q
    isSolidHarmonic := m.isSolidHarmonic.comp_isometry Q }

/-- A translated, rotated ball mode has the original radial profile and its
Fourier coefficient multiplied by the translating phase character. -/
theorem BallForcingMode.source_joinedTangentialTransform {R : ℝ} (m : BallForcingMode R)
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R)) (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) (z : BallForcingDomain R) :
    m.source hA (joinedTangentialTransform _ θ Q z) =
      ballTimeCharacter m.frequency θ * (m.comp_isometry Q).source hA z := by
  simp only [BallForcingMode.source_apply, joinedTangentialTransform, ContinuousMap.coe_mk,
    BallForcingMode.comp_isometry, sphereMap, Function.comp_apply, ballTimeCharacter_phase_add]
  ring

/-- A translated, rotated shell mode has the original radial profile and its
Fourier coefficient multiplied by the translating phase character. -/
theorem ShellForcingMode.source_joinedTangentialTransform {a b : ℝ} (m : ShellForcingMode a b)
    (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) (z : ShellForcingDomain a b) :
    m.source (joinedTangentialTransform _ θ Q z) =
      ballTimeCharacter m.frequency θ * (m.comp_isometry Q).source z := by
  simp only [ShellForcingMode.source_apply, joinedTangentialTransform, ContinuousMap.coe_mk,
    ShellForcingMode.comp_isometry, sphereMap, Function.comp_apply, ballTimeCharacter_phase_add]
  ring

/-- The physical ball orbit operator commutes with phase translation and
orthogonal pullback, including its spherical Laplacian. -/
theorem BallCoefficients.operator_ballOrbitFields_translate_rotate
    (c : BallCoefficients) (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (θ σ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) (y : UnitSphere) (r t : ℝ)
    (hF : ContDiff ℝ ∞ (F r ((θ + σ) + outerPhaseShift Ω t))) :
    c.operator (ballOrbitFields Ω
      (fun r ζ ↦ F r (ζ + σ) ∘ Q) (fun r ζ ↦ U r (ζ + σ) ∘ Q)
      (fun r ζ ↦ V r (ζ + σ) ∘ Q) θ y) r t =
    c.operator (ballOrbitFields Ω F U V (θ + σ) (sphereMap Q y)) r t := by
  have hshift (s : ℝ) : (θ + outerPhaseShift Ω s) + σ = (θ + σ) + outerPhaseShift Ω s :=
    add_right_comm _ _ _
  have hFQ : ContDiff ℝ ∞ (F r ((θ + σ) + outerPhaseShift Ω t) ∘ Q) :=
    hF.comp Q.toContinuousLinearEquiv.contDiff
  have hLap : sphereLaplacian
        (fun z : UnitSphere ↦ (F r ((θ + σ) + outerPhaseShift Ω t) ∘ Q) z) y =
      sphereLaplacian (fun z : UnitSphere ↦ F r ((θ + σ) + outerPhaseShift Ω t) z)
        (sphereMap Q y) := by
    rw [sphereLaplacian_restrict hFQ, sphereLaplacian_restrict hF,
      sphericalLaplaceAt_comp_linearIsometryEquiv hF Q]
    rfl
  simp only [BallCoefficients.operator, ballOrbitFields, hshift, Function.comp_apply]
  exact congrArg (fun L ↦ _ + c.C r * L - c.Q r * F r
    ((θ + σ) + outerPhaseShift Ω t) (Q y)) hLap

/-- A physical Dirichlet mode with its spatial harmonic rotated retains the
same regular radial amplitudes, matching conditions, and Dirichlet trace. -/
@[expose] noncomputable def PhysicalJoinedDirichletMode.rotateHarmonic
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (Q : Space ≃ₗᵢ[ℝ] Space) (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    (hA : ∀ r ∈ Icc (-R) R, radialA α (v r) ≠ 0)
    (hY : IsSolidHarmonic l Y) (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (ha : a < c.xc) (hP : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) :
    PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l (Y ∘ Q) h g := by
  have hYQ := hY.comp_isometry Q
  have hball := f.regular.acousticModePair_cartesian hR hv ho hden hA hYQ hh he
  exact ⟨f.center, f.ballAmplitude, f.ballSlope, f.shellAmplitude, f.shellFlux,
    f.regular, f.matched, f.dirichlet, f.smoothShell, f.smoothFlux, hball.1, hball.2,
    f.matched.shell.acousticShellPair_equation hYQ ha hP⟩

/-- Simultaneous phase translation and spatial rotation of a physical
Dirichlet mode, in the same ball and shell coordinates. -/
@[expose] noncomputable def PhysicalJoinedDirichletMode.tangentialPullback
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (σ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space)
    (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    (hA : ∀ r ∈ Icc (-R) R, radialA α (v r) ≠ 0)
    (hY : IsSolidHarmonic l Y) (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (ha : a < c.xc) (hP : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) :
    PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l (Y ∘ Q)
      (fun r ↦ ballTimeCharacter m σ * h r) (fun x ↦ ballTimeCharacter m σ * g x) :=
  (f.rotateHarmonic Q hR hv ho hden hA hY hh he ha hP).translatePhase σ
    hR hv ho hden hA (hY.comp_isometry Q) hh he ha hP

private noncomputable def separatedTangentialCoefficients {ι : Type*}
    (rotate : ι → ι) (phase : ι → ℂ) : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) :=
  Finsupp.lsum ℂ fun m ↦ (Finsupp.lsingle (rotate m)).comp
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (phase m))

private theorem sum_separatedTangentialCoefficients {ι : Type*}
    (rotate : ι → ι) (phase f g : ι → ℂ)
    (h : ∀ m, f m = phase m * g (rotate m)) (c : ι →₀ ℂ) :
    (separatedTangentialCoefficients rotate phase c).sum (fun m v ↦ v * g m) =
      c.sum (fun m v ↦ v * f m) := by
  let E (p : ι → ℂ) : (ι →₀ ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.lsum ℂ fun m ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (p m)
  have he : (E g).comp (separatedTangentialCoefficients rotate phase) = E f := by
    apply Finsupp.lhom_ext
    intro m v
    simp only [E, separatedTangentialCoefficients, LinearMap.comp_apply, Finsupp.lsum_single,
      LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul, Finsupp.lsingle_apply, h]
    ring
  have hE (p : ι → ℂ) (d : ι →₀ ℂ) : E p d = d.sum (fun m v ↦ v * p m) := by
    rw [show E p d = Finsupp.lsum ℂ (fun m ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (p m)) d
      from rfl, Finsupp.lsum_apply]
    rfl
  have hc := LinearMap.congr_fun he c
  rw [LinearMap.comp_apply, hE, hE] at hc
  exact hc

/-- The simultaneous tangential transform on finite forcing pairs. -/
noncomputable def joinedSeparatedTangentialPair {R a b : ℝ} (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) (p : (BallForcingMode R →₀ ℂ) × (ShellForcingMode a b →₀ ℂ)) :
    (BallForcingMode R →₀ ℂ) × (ShellForcingMode a b →₀ ℂ) :=
  (separatedTangentialCoefficients (fun m ↦ m.comp_isometry Q)
    (fun m ↦ ballTimeCharacter m.frequency θ) p.1,
   separatedTangentialCoefficients (fun m ↦ m.comp_isometry Q)
    (fun m ↦ ballTimeCharacter m.frequency θ) p.2)

/-- The ball component of a transformed finite forcing pair is the pullback
of its original continuous representative. -/
theorem ballForcingSum_joinedSeparatedTangentialPair {R a b : ℝ} {A : ℝ → ℂ}
    (hA : ContinuousOn A (Icc 0 R)) (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space)
    (p : (BallForcingMode R →₀ ℂ) × (ShellForcingMode a b →₀ ℂ)) :
    ballForcingSum hA (joinedSeparatedTangentialPair θ Q p).1 =
      (ballForcingSum hA p.1).comp (joinedTangentialTransform _ θ Q) := by
  ext z
  simp only [ContinuousMap.comp_apply, ballForcingSum, realForcingPart,
    ContinuousMap.coe_mk, joinedSeparatedTangentialPair]
  congr 1
  have hEval (c : BallForcingMode R →₀ ℂ) (x : BallForcingDomain R) :
      (c.sum (fun m u ↦ u • m.source hA)) x = c.sum (fun m u ↦ u * m.source hA x) := by
    simpa only [Finsupp.sum, ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul]
      using map_sum (ContinuousMap.evalCLM (M := ℂ) ℂ x) (fun m ↦ c m • m.source hA) c.support
  rw [hEval, hEval]
  exact sum_separatedTangentialCoefficients (fun m : BallForcingMode R ↦ m.comp_isometry Q)
    (fun m ↦ ballTimeCharacter m.frequency θ) _ _
    (fun m ↦ m.source_joinedTangentialTransform hA θ Q z) p.1

/-- The shell component of a transformed finite forcing pair is the pullback
of its original continuous representative. -/
theorem shellForcingSum_joinedSeparatedTangentialPair {R a b : ℝ}
    (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space)
    (p : (BallForcingMode R →₀ ℂ) × (ShellForcingMode a b →₀ ℂ)) :
    shellForcingSum (joinedSeparatedTangentialPair θ Q p).2 =
      (shellForcingSum p.2).comp (joinedTangentialTransform _ θ Q) := by
  ext z
  simp only [ContinuousMap.comp_apply, shellForcingSum, realForcingPart,
    ContinuousMap.coe_mk, joinedSeparatedTangentialPair]
  congr 1
  have hEval (c : ShellForcingMode a b →₀ ℂ) (x : ShellForcingDomain a b) :
      (c.sum (fun m u ↦ u • m.source)) x = c.sum (fun m u ↦ u * m.source x) := by
    simpa only [Finsupp.sum, ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul]
      using map_sum (ContinuousMap.evalCLM (M := ℂ) ℂ x) (fun m ↦ c m • m.source) c.support
  rw [hEval, hEval]
  exact sum_separatedTangentialCoefficients (fun m : ShellForcingMode a b ↦ m.comp_isometry Q)
    (fun m ↦ ballTimeCharacter m.frequency θ) _ _
    (fun m ↦ m.source_joinedTangentialTransform θ Q z) p.2

private theorem compMeasurePreserving_toLp_comp {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (T : C(X, X)) (hT : MeasurePreserving T μ μ) (f : C(X, ℝ)) :
    Lp.compMeasurePreserving T hT (ContinuousMap.toLp 2 μ ℝ f) =
      ContinuousMap.toLp 2 μ ℝ (f.comp T) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μ ℝ f) hT,
    hT.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (f.comp T)] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- The bounded realization of a pair of continuous source representatives
in the unweighted joined source norm. -/
@[expose] noncomputable def joinedContinuousSource (R a b S : ℝ) :
    C(BallForcingDomain R, ℝ) × C(ShellForcingDomain a b, ℝ) →L[ℝ]
      JoinedL2Source R a b S 1 1 :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap.comp
    ((ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ).prodMap
      (ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ))

/-- Pullback in the unweighted source norm agrees with pullback of both
continuous representatives. The representatives may have arbitrary seam values. -/
theorem joinedTangentialSourcePullback_continuous {R a b S : ℝ} (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) (f : C(BallForcingDomain R, ℝ))
    (g : C(ShellForcingDomain a b, ℝ)) :
    joinedTangentialSourcePullback R a b S θ Q (joinedContinuousSource R a b S (f, g)) =
      joinedContinuousSource R a b S
        (f.comp (joinedTangentialTransform _ θ Q), g.comp (joinedTangentialTransform _ θ Q)) := by
  change WithLp.toLp 1
    (Lp.compMeasurePreserving _ _ (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ f),
     Lp.compMeasurePreserving _ _ (ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ g)) = _
  exact congrArg (WithLp.toLp 1)
    (Prod.ext (compMeasurePreserving_toLp_comp _ _ _) (compMeasurePreserving_toLp_comp _ _ _))

/-- Tangential pullback on unweighted (L^2) takes a separated forcing pair
to the corresponding pair of rotated and translated modes. -/
theorem joinedTangentialSourcePullback_separated {R a b S : ℝ} {A : ℝ → ℂ}
    (hA : ContinuousOn A (Icc 0 R)) (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space)
    (p : (BallForcingMode R →₀ ℂ) × (ShellForcingMode a b →₀ ℂ)) :
    joinedTangentialSourcePullback R a b S θ Q (joinedSeparatedSource 1 1 hA p.1 p.2) =
      joinedSeparatedSource 1 1 hA (joinedSeparatedTangentialPair θ Q p).1
        (joinedSeparatedTangentialPair θ Q p).2 := by
  unfold joinedSeparatedSource joinedTangentialSourcePullback
  rw [ballForcingSum_joinedSeparatedTangentialPair, shellForcingSum_joinedSeparatedTangentialPair]
  change WithLp.toLp 1 (Lp.compMeasurePreserving _ _ _, Lp.compMeasurePreserving _ _ _) = _
  exact congrArg (WithLp.toLp 1)
    (Prod.ext (compMeasurePreserving_toLp_comp _ _ _) (compMeasurePreserving_toLp_comp _ _ _))

/-- The tangential action on real linear combinations of separated forcing pairs. -/
noncomputable def joinedSeparatedTangentialCore {R a b : ℝ} (θ : OuterTorus)
    (Q : Space ≃ₗᵢ[ℝ] Space) :
    JoinedSeparatedCombinations R a b →ₗ[ℝ] JoinedSeparatedCombinations R a b :=
  Finsupp.lsum ℝ fun p ↦ Finsupp.lsingle (joinedSeparatedTangentialPair θ Q p)

/-- The realization of the separated core intertwines its algebraic action
and the isometric pullback in the physical source norm. -/
theorem joinedSeparatedSourceLinear_intertwines {R a b S : ℝ} {A : ℝ → ℂ}
    (hA : ContinuousOn A (Icc 0 R)) (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space)
    (v : JoinedSeparatedCombinations R a b) :
    joinedSeparatedSourceLinear 1 1 hA (joinedSeparatedTangentialCore θ Q v) =
      joinedTangentialSourcePullback R a b S θ Q (joinedSeparatedSourceLinear 1 1 hA v) := by
  let L := joinedSeparatedSourceLinear (a := a) (xc := b) (S := S) 1 1 hA
  have he : L.comp (joinedSeparatedTangentialCore θ Q) =
      (joinedTangentialSourcePullback R a b S θ Q).toLinearMap.comp L := by
    apply Finsupp.lhom_ext
    intro p c
    have hsingle (q : (BallForcingMode R →₀ ℂ) × (ShellForcingMode a b →₀ ℂ)) :
        L (Finsupp.single q c) = c • joinedSeparatedSource 1 1 hA q.1 q.2 := by
      rw [show Finsupp.single q c = c • Finsupp.single q (1 : ℝ) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul]
      exact congrArg (c • ·) (joinedSeparatedSourceLinear_single 1 1 hA q.1 q.2)
    simp only [LinearMap.comp_apply, joinedSeparatedTangentialCore, Finsupp.lsum_single,
      Finsupp.lsingle_apply, ContinuousLinearMap.coe_coe, hsingle, map_smul]
    rw [joinedTangentialSourcePullback_separated hA θ Q p]
  exact LinearMap.congr_fun he v

/-- Continuous maps out of the unweighted source space are determined by
their values on the concrete separated forcing sums. -/
theorem joinedSource_eq_of_agree_on_separated {R a b S : ℝ}
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R))
    (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    {E : Type*} [TopologicalSpace E] [T2Space E]
    {F G : JoinedL2Source R a b S 1 1 → E} (hF : Continuous F) (hG : Continuous G)
    (heq : ∀ v, F (joinedSeparatedSourceLinear 1 1 hA.continuousOn v) =
      G (joinedSeparatedSourceLinear 1 1 hA.continuousOn v)) : F = G :=
  (denseRange_joinedSeparatedSourceLinear 1 1 hA hA₀).equalizer hF hG (funext heq)

/-- Core intertwining of an energy realization passes to its bounded
extension on the unweighted source space. -/
theorem joinedInverse_intertwines_of_core {R a b S : ℝ}
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R))
    (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : JoinedL2Source R a b S 1 1 →L[ℝ] E) (T : E →L[ℝ] E)
    (energy : JoinedSeparatedCombinations R a b →ₗ[ℝ] E)
    (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space)
    (hG : ∀ v, G (joinedSeparatedSourceLinear 1 1 hA.continuousOn v) = energy v)
    (hT : ∀ v, T (energy v) = energy (joinedSeparatedTangentialCore θ Q v)) :
    G.comp (joinedTangentialSourcePullback R a b S θ Q) = T.comp G := by
  have he := joinedSource_eq_of_agree_on_separated hA hA₀
    (G.comp (joinedTangentialSourcePullback R a b S θ Q)).continuous (T.comp G).continuous
    (fun v ↦ show G (joinedTangentialSourcePullback R a b S θ Q
        (joinedSeparatedSourceLinear 1 1 hA.continuousOn v)) =
          T (G (joinedSeparatedSourceLinear 1 1 hA.continuousOn v)) from by
      rw [← joinedSeparatedSourceLinear_intertwines, hG, hG, hT])
  exact ContinuousLinearMap.ext fun x ↦ congrFun he x

section CompactSources

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A compact family with a jointly continuous pointwise derivative is
differentiable in the uniform norm. -/
theorem hasDerivAt_compact_source {F D : ℝ → C(K, V)}
    (hD : Continuous (Function.uncurry fun t x ↦ D t x))
    (hd : ∀ t x, HasDerivAt (fun s ↦ F s x) (D t x) t) (t : ℝ) :
    HasDerivAt F (D t) t := by
  have hcont : Continuous D := ContinuousMap.continuous_of_continuous_uncurry D hD
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδbound⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt : ContinuousAt D t) c hc
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro x
  let E : ℝ → V := fun u ↦ F u x - (u - t) • D t x
  have hE (u : ℝ) : HasDerivAt E (D u x - D t x) u := by
    have hh := (hd u x).sub (((hasDerivAt_id u).sub_const t).smul_const (D t x))
    rw [one_smul] at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hval := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := E) (s := Metric.ball t δ) (C := c)
    (fun u _ ↦ (hE u).hasDerivWithinAt)
    (fun u hu ↦ ((D u - D t).norm_coe_le_norm x).trans (by
      simpa only [dist_eq_norm] using (hδbound hu).le))
    (convex_ball t δ) (Metric.mem_ball_self hδ) hs
  simpa only [E, sub_self, zero_smul, sub_zero, sub_apply, smul_apply,
    sub_right_comm] using hval

/-- Bounded inversion takes the uniform derivative of the source to the
energy derivative after the continuous inclusion into the source norm. -/
theorem hasDerivAt_joinedInverse_compact_source
    {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : S →L[ℝ] E) (toSource : C(K, V) →L[ℝ] S) {F D : ℝ → C(K, V)}
    (hD : Continuous (Function.uncurry fun t x ↦ D t x))
    (hd : ∀ t x, HasDerivAt (fun s ↦ F s x) (D t x) t) (t : ℝ) :
    HasDerivAt (fun s ↦ G (toSource (F s))) (G (toSource (D t))) t :=
  (G.comp toSource).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_compact_source hD hd t)

/-- All orders of tangential differentiation pass to the energy space along a
compact source curve with jointly continuous pointwise derivatives. -/
theorem iteratedDeriv_joinedInverse_compact_source
    {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : S →L[ℝ] E) (toSource : C(K, V) →L[ℝ] S) (F : ℕ → ℝ → C(K, V))
    (hc : ∀ n, Continuous (Function.uncurry fun t x ↦ F n t x))
    (hd : ∀ n t x, HasDerivAt (fun s ↦ F n s x) (F (n + 1) t x) t) (n : ℕ) :
    iteratedDeriv n (fun t ↦ G (toSource (F 0 t))) = fun t ↦ G (toSource (F n t)) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t ↦ (hasDerivAt_joinedInverse_compact_source G toSource
      (hc (n + 1)) (hd n) t).deriv

end CompactSources

/-- Jointly continuous pointwise derivatives on the two compact charts give
the derivative of the translated pair in the physical unweighted (L^2) norm. -/
theorem hasDerivAt_joinedTangentialSourcePullback {R a b S : ℝ}
    (θ : ℝ → OuterTorus) (Q : ℝ → Space ≃ₗᵢ[ℝ] Space)
    (f : C(BallForcingDomain R, ℝ)) (g : C(ShellForcingDomain a b, ℝ))
    {Df : ℝ → C(BallForcingDomain R, ℝ)} {Dg : ℝ → C(ShellForcingDomain a b, ℝ)}
    (hf : Continuous (Function.uncurry fun t x ↦ Df t x))
    (hg : Continuous (Function.uncurry fun t x ↦ Dg t x))
    (hDf : ∀ t x, HasDerivAt (fun s ↦ f (joinedTangentialTransform _ (θ s) (Q s) x)) (Df t x) t)
    (hDg : ∀ t x, HasDerivAt (fun s ↦ g (joinedTangentialTransform _ (θ s) (Q s) x)) (Dg t x) t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ joinedTangentialSourcePullback R a b S (θ s) (Q s)
      (joinedContinuousSource R a b S (f, g))) (joinedContinuousSource R a b S (Df t, Dg t)) t := by
  simp_rw [joinedTangentialSourcePullback_continuous]
  exact (joinedContinuousSource R a b S).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_compact_source (F := fun s ↦ f.comp (joinedTangentialTransform _ (θ s) (Q s)))
      hf hDf t).prodMk
      (hasDerivAt_compact_source (F := fun s ↦ g.comp (joinedTangentialTransform _ (θ s) (Q s)))
        hg hDg t))

/-- A matched complex mode in a common shell coordinate has smooth radial
position and flux through the seam, including when its common source has
nonzero value there. Positivity on the closed interval also supplies the
one-sided derivatives at the artificial endpoint. -/
theorem IsComplexShellMode.contDiffOn_of_adjacent {a c b : ℝ} (hab : a < b)
    (hac : a ≤ c) (hcb : c ≤ b) {P : ℝ → ℝ} {D : ℂ} {V g F J : ℝ → ℂ}
    (hleft : IsComplexShellMode a c P D V g F J)
    (hright : IsComplexShellMode c b P D V g F J)
    (hP : ContDiffOn ℝ ∞ (fun x ↦ (P x : ℂ)) (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < P x)
    (hV : ContDiffOn ℝ ∞ V (Icc a b)) (hg : ContDiffOn ℝ ∞ g (Icc a b)) :
    ContDiffOn ℝ ∞ F (Icc a b) ∧ ContDiffOn ℝ ∞ J (Icc a b) := by
  have hmode := IsComplexShellMode.of_adjacent hac hcb hleft hright
  have hjets (n : ℕ) := hmode.contDiffOn_radialJets hab hP
    (fun x hx ↦ (hpos x hx).ne') hV (hg.of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp))
  exact ⟨contDiffOn_infty.mpr fun n ↦ (hjets n).1.of_le
    (le_self_add.trans le_self_add),
    contDiffOn_infty.mpr fun n ↦ (hjets n).2.of_le le_self_add⟩

/-- The shell equation determines the second normal derivative from the
source, the first normal derivative, and tangential terms. -/
theorem OuterHasDerivatives.radial_velocity_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : OuterCoefficients} {f : OuterFields E} {x t s : ℝ}
    (h : OuterHasDerivatives c f x t) (hP : 0 < c.P x) (heq : c.operator f x t = s) :
    deriv (fun y ↦ f.U y t) x =
      (s - deriv c.P x * f.U x t - c.k * deriv (f.U x) t +
        c.eps * c.B * f.U x t - c.b x / 4 * f.lap x t + c.q x * f.F x t) / c.P x := by
  have hprod := (h.P.hasDerivAt.mul h.Ur.hasDerivAt).congr_of_eventuallyEq
    (f₁ := fun y ↦ c.P y * f.U y t)
    (Eventually.of_forall fun y ↦ (Pi.mul_apply c.P (fun z ↦ f.U z t) y).symm)
  rw [OuterCoefficients.operator, hprod.deriv] at heq
  apply (eq_div_iff hP.ne').mpr
  rw [mul_comm _ (c.P x)]
  linarith only [heq]

/-- The normal derivative recovered from the physical ball source is the
shell normal derivative in the common coordinate. The source value is
retained in the formula, including at the matching radius. -/
theorem radial_outer_radial_velocity_deriv_of_ball {ε ℓ α r s : ℝ} {v ξ : ℝ → ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ r) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ r)) (hv₁ : v (ξ r) < 1 - α)
    (hphysical : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hclock : HasDerivAt ξ (radialA α (v (ξ r))) r)
    (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (θ : OuterTorus) (y : UnitSphere) :
    let c := radialOuterCoefficients ε ℓ α v
    let b := localizedBallCoefficients α ξ (fun u ↦ radialA α (v (ξ u)))
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
    let f := outerOrbitFields (radialOuterRadius ε ℓ α) Ω F U V θ y
    let g := ballOrbitFields (ε⁻¹ • Ω) (F ∘ X)
      (fun u θ' y' ↦ -(2 * c.P (X u) / ε) * U (X u) θ' y')
      (fun u θ' y' ↦ V (X u) θ' y' / ε) θ y
    let x := X r
    OuterHasDerivatives c f x 0 → b.operator g r 0 = s →
      deriv (fun y ↦ f.U y 0) x =
        (ε ^ 2 / (4 * c.P x) * s - deriv c.P x * f.U x 0 -
          c.k * deriv (f.U x) 0 + c.eps * c.B * f.U x 0 -
          c.b x / 4 * f.lap x 0 + c.q x * f.F x 0) / c.P x := by
  intro c b X f g x hjet hs
  have hP : 0 < c.P x :=
    (radial_outer_physical_coefficients hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical).2.2.1
  have heq : c.operator f x 0 = ε ^ 2 / (4 * c.P x) * b.operator g r 0 :=
    radial_outer_operator_eq_scaled_ball hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical hclock
      Ω F U V θ y hjet
  exact hjet.radial_velocity_deriv hP (heq.trans (congrArg (_ * ·) hs))

/-- The localized elliptic estimate produces compatible weak spatial jets
of the energy limit in the smaller ball. The integral identities test the
same limits against every smooth function supported in that ball. -/
theorem exists_ballChart_weakJets_of_principal_equation {J : Type*} [Fintype J]
    (b : J × J → Space → ℝ) (e : J → Space) (z : Space) {R B ell : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hell : 0 < ell)
    (hpos : ∀ ξ : Space, ell * ‖ξ‖ ^ 2 ≤
      ∑ i : J × J, b i z * inner ℝ ξ (e i.1) * inner ℝ ξ (e i.2))
    (he : ∀ i, ‖e i‖ ≤ 1) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hb' : ∀ i, ∀ x ∈ Metric.closedBall z R, ‖fderiv ℝ (b i) x‖ ≤ B)
    (m : ℕ) (r : ℕ → ℝ) (hr : ∀ k ≤ m, 0 < r k)
    (hrs : ∀ k < m, r (k + 1) < r k)
    (hr₀ : r 0 ≤ min R (ell / (2 * ((Fintype.card (J × J) : ℝ) + 1) * B)))
    {u f : ℕ → Space → ℂ} (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (heq : ∀ n, ballChartPrincipal b (e ∘ Prod.fst) (e ∘ Prod.snd) (u n) = f n)
    (h₀ : ballChartL2Cauchy (Metric.closedBall z (r 0)) u)
    (h₁ : ∀ i, ballChartL2Cauchy (Metric.closedBall z (r 0))
      (fun n ↦ ballChartDerivative (e i) (u n)))
    (hsource : ∀ ps : List Space, ps.length < m → (∀ p ∈ ps, p ∈ Set.range e) →
      ballChartL2Cauchy (Metric.closedBall z (r 0)) (fun n ↦ ballChartJet ps (f n))) :
    let S := Metric.closedBall z (r m)
    let hS := isCompact_closedBall z (r m)
    let W := {ps : List Space // ps.length ≤ m + 1 ∧ ∀ p ∈ ps, p ∈ Set.range e}
    ∃ L : W → Lp ℂ 2 ((volume : Measure Space).restrict S),
      (∀ ps : W, Tendsto (fun n ↦ ballChartToL2 hS (ballChartJet ps.val (u n))
        (contDiff_ballChartJet ps.val (hu n)).continuous) atTop (𝓝 (L ps))) ∧
      ∀ (ps : W) (p : Space)
        (hp : (p :: ps.val).length ≤ m + 1 ∧ ∀ q ∈ p :: ps.val, q ∈ Set.range e)
        (φ : Space → ℂ) (hφ : ContDiff ℝ ∞ φ), tsupport φ ⊆ S →
          inner ℂ (ballChartToL2 hS φ hφ.continuous) (L ⟨p :: ps.val, hp⟩) =
            -inner ℂ (ballChartToL2 hS (ballChartDerivative p φ)
              (contDiff_ballChartDerivative p hφ).continuous) (L ps) :=
  exists_ballChartL2_weakJets (isCompact_closedBall z (r m)) (m + 1) (Set.range e) hu
    (ballChartL2Cauchy_spatialJet b e z hR hB hell hpos he hb hb' m r hr hrs hr₀
      hu hf heq h₀ h₁ hsource)

end NLW
