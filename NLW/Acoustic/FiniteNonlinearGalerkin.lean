module

public import NLW.Acoustic.FiniteClock
public import NLW.Acoustic.ShiftedCompletedGalerkin
public import NLW.Acoustic.ShiftedRotationBracket
import all NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Acoustic.ShiftedOuterSystemRealization
import NLW.Scalar.SmoothComposition
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Units

/-! # Nonlinear acoustic Galerkin evolution at a fixed cutoff -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "L" => ShiftedAcousticTangentialLetter

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : sphereProb.IsOpenPosMeasure := by
  unfold sphereProb
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

local instance : outerTransverseMeasure.IsOpenPosMeasure := by
  unfold outerTransverseMeasure outerTorusMeasure
  infer_instance

private noncomputable def scalarTrialLift (N : ℕ) :
    torusSphereTrialL2 N →L[ℝ] C(X, ℝ) := by
  classical
  let V := torusSphereTrialL2 N
  let b := Module.finBasis ℝ V
  have hb (i : Fin (Module.finrank ℝ V)) :
      ∃ g ∈ torusSphereTrial N, ContinuousMap.toLp 2 outerTransverseMeasure ℝ g =
        (b i : Lp ℝ 2 outerTransverseMeasure) := (b i).property
  choose g hg hge using hb
  exact (b.constr ℝ g).toContinuousLinearMap

private theorem toLp_scalarTrialLift (N : ℕ) (v : torusSphereTrialL2 N) :
    ContinuousMap.toLp 2 outerTransverseMeasure ℝ (scalarTrialLift N v) =
      (v : Lp ℝ 2 outerTransverseMeasure) := by
  unfold scalarTrialLift
  classical
  let V := torusSphereTrialL2 N
  let b := Module.finBasis ℝ V
  have hb (i : Fin (Module.finrank ℝ V)) :
      ∃ g ∈ torusSphereTrial N, ContinuousMap.toLp 2 outerTransverseMeasure ℝ g =
        (b i : Lp ℝ 2 outerTransverseMeasure) := (b i).property
  let g (i : Fin (Module.finrank ℝ V)) := (hb i).choose
  change ContinuousMap.toLp 2 outerTransverseMeasure ℝ ((b.constr ℝ g) v) = _
  have he : (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).toLinearMap.comp
      (b.constr ℝ g) = V.subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, b.constr_basis]
    exact (hb i).choose_spec.2
  exact DFunLike.congr_fun he v

/-- Each trial component has a continuous linear lift to its real continuous
torus–sphere representative. -/
noncomputable def shiftedAcousticTrialLift (N : ℕ) (i : Fin 6) :
    shiftedAcousticTrial N →L[ℝ] C(X, ℝ) :=
  scalarTrialLift N ∘L (torusSphereTrialL2 N).orthogonalProjectionOnto ∘L
    (PiLp.proj 2 (fun _ : Fin 6 => Lp ℝ 2 outerTransverseMeasure) i) ∘L
    (shiftedAcousticTrial N).subtypeL

/-- The lift represents the actual Galerkin component in `L²`. -/
theorem toLp_shiftedAcousticTrialLift (N : ℕ) (u : shiftedAcousticTrial N) (i : Fin 6) :
    ContinuousMap.toLp 2 outerTransverseMeasure ℝ (shiftedAcousticTrialLift N i u) =
      (u : H) i := by
  change ContinuousMap.toLp 2 outerTransverseMeasure ℝ
    (scalarTrialLift N ((torusSphereTrialL2 N).orthogonalProjectionOnto ((u : H) i))) = _
  rw [toLp_scalarTrialLift]
  exact Submodule.starProjection_eq_self_iff.mpr
    ((mem_shiftedAcousticTrial_iff N (u : H)).mp u.property i)

private noncomputable def ambientTrialLift (N : ℕ) (i : Fin 6) :
    H →L[ℝ] C(X, ℝ) :=
  shiftedAcousticTrialLift N i ∘L (shiftedAcousticTrial N).orthogonalProjectionOnto

/-- The representative of a trial generator is the derivative of the lifted
function along the actual translation or rotation flow, in the supremum norm. -/
theorem hasDerivAt_shiftedAcousticTrialLift (N : ℕ) (J : ℝ) (j : L)
    (u : shiftedAcousticTrial N) (i : Fin 6) :
    HasDerivAt (fun s => (shiftedAcousticTrialLift N i u).comp
      (torusSphereTransform (shiftedAcousticTangentialPhase j s)
        (shiftedAcousticTangentialRotation J j s)))
      (shiftedAcousticTrialLift N i (D N J j u)) 0 := by
  let V := shiftedAcousticTrial N
  let B (s : ℝ) := shiftedAcousticPullback (shiftedAcousticTangentialPhase j s)
    (shiftedAcousticTangentialRotation J j s)
  have hmem (s : ℝ) : B s (u : H) ∈ V := by
    apply (mem_shiftedAcousticTrial_iff N _).mpr
    intro k
    obtain ⟨f, hf, he⟩ := (mem_shiftedAcousticTrial_iff N _).mp u.property k
    let θ := shiftedAcousticTangentialPhase j s
    let Q := shiftedAcousticTangentialRotation J j s
    refine ⟨f.comp (torusSphereTransform θ Q), comp_torusSphereTransform_mem_trial hf θ Q, ?_⟩
    change ContinuousMap.toLp 2 outerTransverseMeasure ℝ
      (f.comp (torusSphereTransform θ Q)) = torusSpherePullback θ Q ((u : H) k)
    rw [← torusSpherePullback_toLp]
    exact congrArg (fun g : Lp ℝ 2 outerTransverseMeasure => torusSpherePullback θ Q g) he
  have he (s : ℝ) : ambientTrialLift N i (B s (u : H)) =
      (shiftedAcousticTrialLift N i u).comp
        (torusSphereTransform (shiftedAcousticTangentialPhase j s)
          (shiftedAcousticTangentialRotation J j s)) := by
    apply ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) outerTransverseMeasure
    change ContinuousMap.toLp 2 outerTransverseMeasure ℝ
      (shiftedAcousticTrialLift N i (V.orthogonalProjectionOnto (B s (u : H)))) = _
    rw [toLp_shiftedAcousticTrialLift, ← torusSpherePullback_toLp, toLp_shiftedAcousticTrialLift]
    have hp : (V.orthogonalProjectionOnto (B s (u : H)) : H) = B s (u : H) :=
      Submodule.starProjection_eq_self_iff.mpr (hmem s)
    rw [hp]
    rfl
  have hv : ambientTrialLift N i (D N J j u : H) =
      shiftedAcousticTrialLift N i (D N J j u) := by
    change shiftedAcousticTrialLift N i (V.orthogonalProjectionOnto (D N J j u : H)) = _
    rw [V.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hh := (ambientTrialLift N i).hasFDerivAt.comp_hasDerivAt 0
    (hasShiftedAcousticTangentialDeriv_trial N J j u)
  change HasDerivAt (fun s => ambientTrialLift N i (B s (u : H))) _ 0 at hh
  simpa only [he, hv] using hh

/-- Iterated derivatives of continuous section representatives along the five
section flows, with the head of the list acting outermost. -/
noncomputable def shiftedAcousticRepresentativeWord (J : ℝ) :
    List L → (X → ℝ) → X → ℝ
  | [], f => f
  | j :: w, f => fun x => deriv (fun s =>
      shiftedAcousticRepresentativeWord J w f
        (torusSphereTransform (shiftedAcousticTangentialPhase j s)
          (shiftedAcousticTangentialRotation J j s) x)) 0

/-- Every word of trial generators has the actual pointwise representative. -/
theorem shiftedAcousticRepresentativeWord_trial (N : ℕ) (J : ℝ) (w : List L)
    (u : shiftedAcousticTrial N) (i : Fin 6) (x : X) :
    shiftedAcousticRepresentativeWord J w (shiftedAcousticTrialLift N i u) x =
      shiftedAcousticTrialLift N i
        (graphTangentialWord (D N J) w u) x := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
      simp only [shiftedAcousticRepresentativeWord, ih]
      exact ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_shiftedAcousticTrialLift N J j
          (graphTangentialWord (D N J) w u) i)).deriv

private theorem exists_smooth_eqOn_open_near_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U K : Set E} {f : E → F}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f V := by
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨W, hW, hVW, hWU⟩ := normal_exists_closure_subset
    (isClosed_closure : IsClosed (closure V)) hU hVU
  obtain ⟨χ, hχ, _, hs, hχ₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    hW isClosed_closure hVW
  let g : E → F := fun x => χ x • f x
  refine ⟨V, hV, hKV, g, ?_, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hx' : x ∈ (closure W)ᶜ := fun h => hx (hWU h)
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      have hzero : χ y = 0 := by
        by_contra hn
        have hh : y ∈ Function.support χ := hn
        rw [hs] at hh
        exact hy (subset_closure hh)
      simp [g, hzero]
  · change χ x • f x = f x
    rw [(hχ₁ x).mp (subset_closure hx), one_smul]

private theorem contDiffAt_section_postcomp
    {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set E} {f : E → F} {a : P → C(X, E)} {b : P → C(X, F)} {q : P}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (ha : ContDiffAt ℝ ∞ a q)
    (hq : ∀ x, a q x ∈ U)
    (hb : ∀ p, (∀ x, a p x ∈ U) → ∀ x, b p x = f (a p x)) :
    ContDiffAt ℝ ∞ b q := by
  obtain ⟨V, hV, hKV, g, hg, hge⟩ := exists_smooth_eqOn_open_near_compact hU
    (isCompact_range (map_continuous (a q))) (Set.range_subset_iff.mpr hq) hf
  have hVev : ∀ᶠ p in 𝓝 q, MapsTo (a p) univ V :=
    ha.continuousAt.eventually_mem ((ContinuousMap.isOpen_setOfPred_mapsTo
      isCompact_univ hV).mem_nhds (fun x _ => hKV ⟨x, rfl⟩))
  have hUev : ∀ᶠ p in 𝓝 q, MapsTo (a p) univ U :=
    ha.continuousAt.eventually_mem ((ContinuousMap.isOpen_setOfPred_mapsTo
      isCompact_univ hU).mem_nhds (fun x _ => hq x))
  have hpost := (contDiff_continuousMap_postcomp (K := X) hg).contDiffAt.comp q ha
  apply hpost.congr_of_eventuallyEq
  filter_upwards [hVev, hUev] with p hpV hpU
  ext x
  exact (hb p (fun y => hpU (mem_univ y)) x).trans (hge (hpV (mem_univ x))).symm

/-- Height, actual and comparison first jets, and the comparison second jet. -/
abbrev FiniteAcousticSecantData :=
  ℝ × AcousticOuterFirstJet × AcousticOuterFirstJet × AcousticOuterSecondJet

private abbrev ResidualData := ℝ × AcousticOuterFirstJet × AcousticOuterSecondJet

private def residualDomain (α ℓ : ℝ) : Set ResidualData :=
  {z | ScaledAcousticJet.chartDenom α ℓ z.1 ≠ 0 ∧
    acousticOuterNumerator α ℓ z.1 z.2.1 ≠ 0 ∧ acousticOuterSlope α z.2.1 ≠ 0}

private theorem isOpen_residualDomain (α ℓ : ℝ) : IsOpen (residualDomain α ℓ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨hd, hN, hw⟩ := hz
  have hd' : ContinuousAt (fun w : ResidualData => ScaledAcousticJet.chartDenom α ℓ w.1) z := by
    unfold ScaledAcousticJet.chartDenom
    fun_prop
  have hN' : ContinuousAt (fun w : ResidualData => acousticOuterNumerator α ℓ w.1 w.2.1) z := by
    simp only [acousticOuterNumerator, ScaledAcousticJet.numerator, ScaledAcousticJet.gradSq,
      ScaledAcousticJet.angularCoeff, acousticOuterJet]
    fun_prop (disch := exact hd)
  have hw' : ContinuousAt (fun w : ResidualData => acousticOuterSlope α w.2.1) z := by
    unfold acousticOuterSlope ScaledAcousticJet.slope acousticOuterJet
    fun_prop
  filter_upwards [hd'.eventually_ne hd, hN'.eventually_ne hN, hw'.eventually_ne hw] with w hdw hNw hww
  exact ⟨hdw, hNw, hww⟩

private theorem contDiffOn_outerResidual (α ℓ δ : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ResidualData => acousticOuterResidual α ℓ z.1 δ z.2.1 z.2.2)
      (residualDomain α ℓ) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hd, hN, hw⟩ := hz
  have hN₂ := mul_ne_zero two_ne_zero hN
  have hw₂ := pow_ne_zero 2 hw
  have hd₃ := pow_ne_zero 3 hd
  have hc : ContDiffAt ℝ ∞ (fun z : ResidualData => ScaledAcousticJet.chartDenom α ℓ z.1) z := by
    unfold ScaledAcousticJet.chartDenom
    fun_prop
  simp only [acousticOuterResidual, ScaledAcousticJet.scaledRhs,
    ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGNumerator,
    ScaledAcousticJet.numeratorA, ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa,
    ScaledAcousticJet.hessGG, ScaledAcousticJet.lapG, ScaledAcousticJet.numerator,
    ScaledAcousticJet.slope, ScaledAcousticJet.gradSq, ScaledAcousticJet.angularCoeff,
    ScaledAcousticJet.angularCoeffκ, acousticOuterJet]
  fun_prop (disch := first | assumption | exact hN | exact hN₂ | exact hw | exact hw₂ | exact hd | exact hd₃)

private noncomputable def secantSegment (z : FiniteAcousticSecantData) (s : ℝ) : ResidualData :=
  (z.1, AffineMap.lineMap z.2.2.1 z.2.1 s, z.2.2.2)

private theorem contDiff_secantSegment :
    ContDiff ℝ ∞ (Function.uncurry secantSegment) := by
  change ContDiff ℝ ∞ (fun z : FiniteAcousticSecantData × ℝ =>
    (z.1.1, AffineMap.lineMap z.1.2.2.1 z.1.2.1 z.2, z.1.2.2.2))
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

/-- The chart denominator, Lorentz numerator and slope are nonzero all along
the closed first-jet comparison segment. -/
def finiteAcousticSecantDomain (α ℓ : ℝ) : Set FiniteAcousticSecantData :=
  {z | ∀ s ∈ Icc (0 : ℝ) 1, secantSegment z s ∈ residualDomain α ℓ}

private theorem isOpen_secantDomain (α ℓ : ℝ) : IsOpen (finiteAcousticSecantDomain α ℓ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change ∀ᶠ w in 𝓝 z, ∀ s ∈ Icc (0 : ℝ) 1,
    secantSegment w s ∈ residualDomain α ℓ
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  exact ((contDiff_secantSegment.continuous.continuousAt).eventually_mem
    ((isOpen_residualDomain α ℓ).mem_nhds (hz s hs)))

/-- The actual averaged residual differential is smooth jointly in the
height, the two first jets and the comparison Hessian on its segment domain. -/
theorem contDiffOn_acousticOuterFirstSecant_nonlinear (α ℓ δ : ℝ) :
    ContDiffOn ℝ ∞ (fun z : FiniteAcousticSecantData =>
      acousticOuterFirstSecant α ℓ z.1 δ z.2.1 z.2.2.1 z.2.2.2)
      (finiteAcousticSecantDomain α ℓ) := by
  let F (z : ResidualData) := acousticOuterResidual α ℓ z.1 δ z.2.1 z.2.2
  let inj : AcousticOuterFirstJet →L[ℝ] ResidualData :=
    (0 : AcousticOuterFirstJet →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ AcousticOuterFirstJet).prod 0)
  have hF : ContDiffOn ℝ ∞ F (residualDomain α ℓ) := contDiffOn_outerResidual α ℓ δ
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) (residualDomain α ℓ) :=
    hF.fderiv_of_isOpen (isOpen_residualDomain α ℓ) (by simp)
  let G (z : FiniteAcousticSecantData) (s : ℝ) := (fderiv ℝ F (secantSegment z s)).comp inj
  have hmaps : MapsTo (Function.uncurry secantSegment)
      (finiteAcousticSecantDomain α ℓ ×ˢ Icc (0 : ℝ) 1) (residualDomain α ℓ) :=
    fun z hz => hz.1 _ hz.2
  have hg : ContDiffOn ℝ ∞ (Function.uncurry G) (finiteAcousticSecantDomain α ℓ ×ˢ Icc (0 : ℝ) 1) :=
    (hDF.comp contDiff_secantSegment.contDiffOn hmaps).clm_comp
      contDiffOn_const
  have hI := hg.parametric_integral (μ := volume) (isOpen_secantDomain α ℓ) isCompact_Icc
    (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply hI.congr
  intro z hz
  rw [acousticOuterFirstSecant, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  let r := secantSegment z s
  have hr : r ∈ residualDomain α ℓ := hz s (Ioc_subset_Icc_self hs)
  have hfr := (hF.contDiffAt ((isOpen_residualDomain α ℓ).mem_nhds hr)).differentiableAt
    (by simp)
  let insertP (p : AcousticOuterFirstJet) : ResidualData := (r.1, p, r.2.2)
  have hP : HasFDerivAt insertP inj r.2.1 :=
    hasFDerivAt_const _ _ |>.prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  exact (hfr.hasFDerivAt.comp r.2.1 hP).fderiv

/-- The continuous map of all six trial components, viewed as one real array. -/
noncomputable def shiftedAcousticTrialArrayLift (N : ℕ) :
    shiftedAcousticTrial N →L[ℝ] C(X, Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ContinuousMap.pi (fun i => shiftedAcousticTrialLift N i u)
      map_add' := fun u v => by ext x i; exact congrArg (fun g : C(X, ℝ) => g x) (map_add _ _ _)
      map_smul' := fun c u => by ext x i; exact congrArg (fun g : C(X, ℝ) => g x) (map_smul _ _ _) }

/-- The real continuous array is mapped to the section Hilbert space
componentwise. -/
noncomputable def shiftedAcousticArrayToL2 : C(X, Fin 6 → ℝ) →L[ℝ] H :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => Lp ℝ 2 outerTransverseMeasure)
  e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi (fun i =>
    ContinuousMap.toLp 2 outerTransverseMeasure ℝ ∘L
      (ContinuousLinearMap.proj i).compLeftContinuous ℝ X)

/-- Taking square-integrable classes of the six continuous representatives
recovers the original trial state. -/
theorem shiftedAcousticArrayToL2_trial (N : ℕ) (u : shiftedAcousticTrial N) :
    shiftedAcousticArrayToL2 (shiftedAcousticTrialArrayLift N u) = (u : H) := by
  apply PiLp.ext
  intro i
  exact toLp_shiftedAcousticTrialLift N u i

/-- The pointwise coefficients evaluated after sectionwise substitution:
mass, four graph fluxes, lower matrix and inhomogeneous force. -/
abbrev FiniteAcousticSectionCoefficients :=
  C(X, Fin 6 → Fin 6 → ℝ) × (Fin 4 → C(X, Fin 6 → Fin 6 → ℝ)) ×
    C(X, Fin 6 → Fin 6 → ℝ) × C(X, Fin 6 → ℝ)

/-- The projected mass on the six-component trial space. -/
noncomputable def acousticTrialCompressedMass (N : ℕ)
    (C : FiniteAcousticSectionCoefficients) :
    shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N :=
  graphGalerkinCompression (shiftedAcousticTrial N)
    (continuousMatrixMultiplier (ν := outerTransverseMeasure) C.1)

private noncomputable def acousticTrialSectionRhs (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (u : shiftedAcousticTrial N) : H :=
  continuousMatrixMultiplier C.2.2.1 (u : H) + shiftedAcousticArrayToL2 C.2.2.2 -
    ∑ j, continuousMatrixMultiplier (C.2.1 j)
      (finiteAcousticTrialFluxDeriv Ω N J j u : H)

/-- The exact projected evolution with the coefficient sections evaluated at
the current state. -/
noncomputable def finiteAcousticTrialField (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : ℝ × shiftedAcousticTrial N → FiniteAcousticSectionCoefficients)
    (q : ℝ × shiftedAcousticTrial N) : shiftedAcousticTrial N :=
  Ring.inverse (acousticTrialCompressedMass N (C q))
    ((shiftedAcousticTrial N).orthogonalProjectionOnto (acousticTrialSectionRhs N J Ω (C q) q.2))

/-- A strict pointwise mass bound implies that the compression is invertible. -/
theorem finiteAcousticTrialMass_unit (N : ℕ) (C : FiniteAcousticSectionCoefficients) {c : ℝ}
    (hc : 0 < c) (hC : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) :
    IsUnit (acousticTrialCompressedMass N C) := by
  let A : H →L[ℝ] H := continuousMatrixMultiplier (ν := outerTransverseMeasure) C.1
  have hA (v : H) : c * ‖v‖ ^ 2 ≤ inner ℝ v (A v) := by
    change _ ≤ inner ℝ v (continuousMatrixAction C.1 v)
    unfold continuousMatrixAction
    exact mul_norm_sq_le_inner_l2MatrixMultiplier _ _ hC v
  obtain ⟨e, he, _⟩ := graphGalerkinCompression_exists_inverse (shiftedAcousticTrial N)
    A hc (fun v => hA (v : H))
  rw [acousticTrialCompressedMass, ← he]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective

/-- The compressed mass depends smoothly on the coefficient sections. -/
theorem contDiff_acousticTrialCompressedMass (N : ℕ) :
    ContDiff ℝ ∞ (acousticTrialCompressedMass N) := by
  let P : C(X, Fin 6 → Fin 6 → ℝ) →L[ℝ] (H →L[ℝ] H) :=
    continuousMatrixMultiplier (ν := outerTransverseMeasure)
  let V := shiftedAcousticTrial N
  have hp : ContDiff ℝ ∞ (fun C : FiniteAcousticSectionCoefficients => P C.1) :=
    (P.contDiff : ContDiff ℝ ∞ P).comp contDiff_fst
  exact contDiff_const.clm_comp (hp.clm_comp contDiff_const)

/-- The compressed nonlinear field is smooth as soon as the substituted
coefficient sections are smooth and the mass at the current state is a unit. -/
theorem contDiffAt_finiteAcousticTrialField (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    {C : ℝ × shiftedAcousticTrial N → FiniteAcousticSectionCoefficients}
    {q : ℝ × shiftedAcousticTrial N} (hC : ContDiffAt ℝ ∞ C q)
    (hu : IsUnit (acousticTrialCompressedMass N (C q))) :
    ContDiffAt ℝ ∞ (finiteAcousticTrialField N J Ω C) q := by
  let V := shiftedAcousticTrial N
  let M (p : ℝ × V) := acousticTrialCompressedMass N (C p)
  have hM : ContDiffAt ℝ ∞ M q := (contDiff_acousticTrialCompressedMass N).contDiffAt.comp q hC
  obtain ⟨e, he⟩ := hu
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : (V →L[ℝ] V) → _) (M q) := by
    change (e : V →L[ℝ] V) = M q at he
    rw [← he]
    exact contDiffAt_ringInverse ℝ (R := V →L[ℝ] V) e
  have hop {k : ℕ∞ω} {f : ℝ × V → C(X, Fin 6 → Fin 6 → ℝ)} (hf : ContDiffAt ℝ k f q) :
      ContDiffAt ℝ k (fun p => continuousMatrixMultiplier (ν := outerTransverseMeasure) (f p)) q :=
    (continuousMatrixMultiplier (ν := outerTransverseMeasure)).contDiff.contDiffAt.comp q hf
  have hr (j : Fin 4) :
      ContDiffAt ℝ ∞ (fun p : ℝ × V =>
        continuousMatrixMultiplier ((C p).2.1 j) (finiteAcousticTrialFluxDeriv Ω N J j p.2 : H)) q :=
    (hop ((contDiffAt_pi.mp hC.snd.fst) j)).clm_apply
      ((V.subtypeL.comp (finiteAcousticTrialFluxDeriv Ω N J j)).contDiff.contDiffAt.comp q
        contDiff_snd.contDiffAt)
  have hF : ContDiffAt ℝ ∞ (fun p : ℝ × V => acousticTrialSectionRhs N J Ω (C p) p.2) q :=
    ((hop hC.snd.snd.fst).clm_apply (V.subtypeL.contDiff.contDiffAt.comp q contDiff_snd.contDiffAt)
      |>.add (shiftedAcousticArrayToL2.contDiff.contDiffAt.comp q hC.snd.snd.snd)).sub
        (ContDiffAt.sum fun j _ => hr j)
  exact (hi.comp q hM).clm_apply (V.orthogonalProjectionOnto.contDiff.contDiffAt.comp q hF)

/-- At each admissible state the inverse-mass formula satisfies the actual
orthogonally projected six-component equation. -/
theorem finiteAcousticTrialField_projected (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : ℝ × shiftedAcousticTrial N → FiniteAcousticSectionCoefficients)
    (q : ℝ × shiftedAcousticTrial N) (hu : IsUnit (acousticTrialCompressedMass N (C q))) :
    let V := shiftedAcousticTrial N
    let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
    V.orthogonalProjectionOnto (P (C q).1 (finiteAcousticTrialField N J Ω C q : H) +
      ∑ j, P ((C q).2.1 j) (finiteAcousticTrialFluxDeriv Ω N J j q.2 : H)) =
      V.orthogonalProjectionOnto
        (P (C q).2.2.1 (q.2 : H) + shiftedAcousticArrayToL2 (C q).2.2.2) := by
  let V := shiftedAcousticTrial N
  let M := acousticTrialCompressedMass N (C q)
  let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
  let F := ∑ j, P ((C q).2.1 j) (finiteAcousticTrialFluxDeriv Ω N J j q.2 : H)
  let B := P (C q).2.2.1 (q.2 : H) + shiftedAcousticArrayToL2 (C q).2.2.2
  let f := V.orthogonalProjectionOnto (B - F)
  have he : M (finiteAcousticTrialField N J Ω C q) = f := by
    change (M * Ring.inverse M) f = f
    rw [Ring.mul_inverse_cancel M hu]
    rfl
  change V.orthogonalProjectionOnto
    (P (C q).1 (finiteAcousticTrialField N J Ω C q : H) + F) = V.orthogonalProjectionOnto B
  rw [map_add]
  change M (finiteAcousticTrialField N J Ω C q) + V.orthogonalProjectionOnto F = _
  rw [he]
  simp [f]

/-- Joint local Lipschitz continuity in time and the trial state. -/
theorem exists_lipschitzOnWith_finiteAcousticTrialField (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    {C : ℝ × shiftedAcousticTrial N → FiniteAcousticSectionCoefficients}
    {q : ℝ × shiftedAcousticTrial N} (hC : ContDiffAt ℝ ∞ C q)
    (hu : IsUnit (acousticTrialCompressedMass N (C q))) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 q, LipschitzOnWith K (finiteAcousticTrialField N J Ω C) U :=
  ContDiffAt.exists_lipschitzOnWith
    ((contDiffAt_finiteAcousticTrialField N J Ω hC hu).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))

private theorem exists_hasDerivAt_trial_field
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {F : ℝ × E → E}
    {a : ℝ} {u₀ : E} (h₀ : (a, u₀) ∈ U) (hF : ContDiffAt ℝ 1 F (a, u₀)) :
    ∃ u : ℝ → E, u a = u₀ ∧ ∃ b > (0 : ℝ), ∀ t ∈ Ioo (a - b) (a + b),
      (t, u t) ∈ U ∧ HasDerivAt u (F (t, u t)) t := by
  let G (p : ℝ × E) : ℝ × E := (1, F p)
  have hG : ContDiffAt ℝ 1 G (a, u₀) := contDiffAt_const.prodMk hF
  obtain ⟨z, hz, b, hb, hder⟩ := hG.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ a
  let I := Ioo (a - b) (a + b)
  have ha : a ∈ I := ⟨by linarith, by linarith⟩
  have hclock (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun r => (z r).1) 1 t :=
    (hder t ht).fst
  have he : EqOn (fun t => (z t).1) id I :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun t ht => (hclock t ht).differentiableAt.differentiableWithinAt)
      differentiableOn_id (fun t ht => (hclock t ht).deriv.trans (congrFun deriv_id'' t).symm)
      ha (congrArg Prod.fst hz)
  have hnear : ∀ᶠ t in 𝓝 a, z t ∈ U :=
    (hder a ha).continuousAt.eventually_mem (hU.mem_nhds (by rwa [hz]))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hnear.and (isOpen_Ioo.mem_nhds ha))
  refine ⟨fun t => (z t).2, congrArg Prod.snd hz, r, hr, fun t ht => ?_⟩
  have hrt : t ∈ ball a r := by rw [Real.ball_eq_Ioo]; exact ht
  have htU := hrsub hrt
  have hzt : z t = (t, (z t).2) := Prod.ext (he htU.2) rfl
  exact ⟨hzt ▸ htU.1, hzt ▸ (hder t htU.2).snd⟩

/-- The fixed-degree projected IVP starts from any positive-tube state,
including the orthogonal projection of an ambient Cauchy trace. -/
theorem exists_finiteAcousticTrial_ivp (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : ℝ × shiftedAcousticTrial N → FiniteAcousticSectionCoefficients)
    {U : Set (ℝ × shiftedAcousticTrial N)} (hU : IsOpen U)
    {a : ℝ} (v₀ : H) (ha : (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) ∈ U)
    (hC : ∀ q ∈ U, ContDiffAt ℝ ∞ C q)
    (hM : ∀ q ∈ U, IsUnit (acousticTrialCompressedMass N (C q))) :
    ∃ u : ℝ → shiftedAcousticTrial N, u a = (shiftedAcousticTrial N).orthogonalProjectionOnto v₀ ∧
      ∃ b > a, ∀ t ∈ Icc a b, (t, u t) ∈ U ∧
        HasDerivAt u (finiteAcousticTrialField N J Ω C (t, u t)) t ∧
        (shiftedAcousticTrial N).orthogonalProjectionOnto
          (continuousMatrixMultiplier (C (t, u t)).1
            (finiteAcousticTrialField N J Ω C (t, u t) : H) +
            ∑ j, continuousMatrixMultiplier ((C (t, u t)).2.1 j)
              (finiteAcousticTrialFluxDeriv Ω N J j (u t) : H)) =
        (shiftedAcousticTrial N).orthogonalProjectionOnto
          (continuousMatrixMultiplier (C (t, u t)).2.2.1 (u t : H) +
            shiftedAcousticArrayToL2 (C (t, u t)).2.2.2) := by
  obtain ⟨u, hu, r, hr, h⟩ := exists_hasDerivAt_trial_field hU ha
    ((contDiffAt_finiteAcousticTrialField N J Ω (hC _ ha) (hM _ ha)).of_le (by simp))
  refine ⟨u, hu, a + r / 2, by linarith, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (a - r) (a + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨(h t ht').1, (h t ht').2, finiteAcousticTrialField_projected N J Ω C _ (hM _ (h t ht').1)⟩

private noncomputable def sectionSubstitute
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Zero F]
    {U : Set E} {f : E → F} (hf : ContinuousOn f U) (a : C(X, E)) : C(X, F) := by
  classical
  exact if ha : ∀ x, a x ∈ U then
    ⟨fun x => f (a x), hf.comp_continuous a.continuous ha⟩ else 0

private theorem sectionSubstitute_apply
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Zero F]
    {U : Set E} {f : E → F} (hf : ContinuousOn f U) (a : C(X, E))
    (ha : ∀ x, a x ∈ U) (x : X) :
    sectionSubstitute hf a x = f (a x) := by
  classical
  simp [sectionSubstitute, ha]

private theorem contDiffAt_sectionSubstitute
    {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {a : P → C(X, E)} {q : P} (ha : ContDiffAt ℝ ∞ a q) (hq : ∀ x, a q x ∈ U) :
    ContDiffAt ℝ ∞ (fun p => sectionSubstitute hf.continuousOn (a p)) q :=
  contDiffAt_section_postcomp hU hf ha hq
    (fun p hp => sectionSubstitute_apply hf.continuousOn (a p) hp)

private noncomputable def sectionPair
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : C(X, E) × C(X, F) →L[ℝ] C(X, E × F) :=
  LinearMap.mkContinuous
    { toFun := fun v => v.1.prodMk v.2
      map_add' := fun u v => by ext x <;> rfl
      map_smul' := fun c u => by ext x <;> rfl } 1
    (fun v => by
      rw [one_mul]
      apply (ContinuousMap.norm_le (v.1.prodMk v.2) (norm_nonneg v)).2
      intro x
      exact max_le_max (v.1.norm_coe_le_norm x) (v.2.norm_coe_le_norm x))

/-- Prescribed smooth geometric and comparison section data. The entries are
the height speed and height, shear, physical tangent frame, derivatives of the
potential coefficient, connection, comparison jets, inverse conjugation factor,
and ambient spherical coordinate. -/
abbrev FiniteAcousticBackground :=
  (((ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ))) ×
    (((Fin 4 → ℝ) × ℝ) × ((Fin 4 → Fin 4 → Fin 5 → ℝ) × Space))) ×
    ((AcousticOuterFirstJet × AcousticOuterSecondJet) × ℝ)

/-- The prescribed background and the six values of the lifted current trial state. -/
abbrev FiniteAcousticPoint := FiniteAcousticBackground × (Fin 6 → ℝ)

namespace FiniteAcousticPoint

abbrev speed (p : FiniteAcousticPoint) := p.1.1.1.1.1
abbrev height (p : FiniteAcousticPoint) := p.1.1.1.1.2
abbrev shear (p : FiniteAcousticPoint) := p.1.1.1.2.1
abbrev frame (p : FiniteAcousticPoint) := p.1.1.1.2.2
abbrev weightGrad (p : FiniteAcousticPoint) := p.1.1.2.1.1
abbrev weightTime (p : FiniteAcousticPoint) := p.1.1.2.1.2
abbrev connection (p : FiniteAcousticPoint) := p.1.1.2.2.1
abbrev prevFirst (p : FiniteAcousticPoint) := p.1.2.1.1
abbrev prevSecond (p : FiniteAcousticPoint) := p.1.2.1.2
abbrev undoShift (p : FiniteAcousticPoint) := p.1.2.2
abbrev sphere (p : FiniteAcousticPoint) := p.1.1.2.2.2

end FiniteAcousticPoint

private noncomputable def acousticTrialPointFrame (mode : FiniteGraphNormalization)
    (ε : ℝ) (p : FiniteAcousticPoint) : Matrix (Fin 4) (Fin 5) ℝ :=
  acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)

/-- The first jet of the actual field is the comparison jet plus the physical
pullback of the reconstructed normalized potential differential. The velocity
and the four rescaled gradients are read from the six-component trial state. -/
noncomputable def finiteAcousticPointJet (mode : FiniteGraphNormalization)
    (ε γ : ℝ) (p : FiniteAcousticPoint) : AcousticOuterFirstJet :=
  let q : Fin 4 → ℝ := fun i => p.2 i.succ.succ
  let u := finiteGraphOrdinaryVelocity ε (mode.eta ε) (p.2 1) q
  let W : Fin 5 → ℝ := Fin.cases (mode.b ε p.speed * u)
    (fun i => (finiteGraphWeight ε i)⁻¹ * q i)
  let w := acousticTrialPointFrame mode ε p *ᵥ W
  p.prevFirst + (mode.potentialVariationScale ε * p.undoShift) •
    acousticOuterShiftFirst γ (p.2 0) (2 * w 0, w 1, w 2, w 3)

/-- The actual real state in the coefficient formula, with the prescribed
geometry and comparison data in its first factor. -/
noncomputable def finiteAcousticTrialPoint (N : ℕ)
    (background : ℝ → C(X, FiniteAcousticBackground)) (q : ℝ × shiftedAcousticTrial N) :
    C(X, FiniteAcousticPoint) :=
  sectionPair _ _ (background q.1, shiftedAcousticTrialArrayLift N q.2)

/-- The physical point fed to the nonlinear coefficients depends smoothly
on time and the current trial coordinates in the section supremum norm. -/
theorem contDiff_finiteAcousticTrialPoint (N : ℕ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (h : ContDiff ℝ ∞ background) :
    ContDiff ℝ ∞ (finiteAcousticTrialPoint N background) := by
  have hb : ContDiff ℝ ∞ (fun q : ℝ × shiftedAcousticTrial N => background q.1) :=
    h.comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun q : ℝ × shiftedAcousticTrial N => shiftedAcousticTrialArrayLift N q.2) :=
    (shiftedAcousticTrialArrayLift N).contDiff.comp contDiff_snd
  exact (hb.prodMk hv).continuousLinearMap_comp (sectionPair FiniteAcousticBackground (Fin 6 → ℝ))

private theorem contDiffAt_finCases_fixed
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {k : ℕ∞ω}
    {f : E → F} {g : E → Fin n → F} {p : E} (i : Fin (n + 1))
    (hf : ContDiffAt ℝ k f p) (hg : ∀ j, ContDiffAt ℝ k (fun q => g q j) p) :
    ContDiffAt ℝ k (fun q => Fin.cases (motive := fun _ => F) (f q) (g q) i) p := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hf
  · exact hg j

private theorem contDiffAt_acousticTrialPointFrame (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) {p : FiniteAcousticPoint} (hp : p.speed ≠ 0) (i : Fin 4) (j : Fin 5) :
    ContDiffAt ℝ ∞ (fun q => acousticTrialPointFrame mode ε q i j) p := by
  have hrate : mode.heightRate ε p.speed ≠ 0 := by
    cases mode
    · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hε)) hp
    · exact neg_ne_zero.mpr hp
  have hs : ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint => mode.heightRate ε q.speed) p := by
    cases mode <;> simp only [FiniteGraphNormalization.heightRate, FiniteAcousticPoint.speed] <;> fun_prop
  let W (q : FiniteAcousticPoint) : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of (Fin.cases (ε⁻¹ • finiteGraphE0)
      (fun i => Fin.cases 0 ((ε⁻¹ • Matrix.of q.frame) i)))
  have hW (i : Fin 3) (j : Fin 4) : ContDiffAt ℝ ∞ (fun q => W q i j) p := by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact contDiffAt_const
    · refine Fin.cases ?_ (fun l => ?_) j
      · exact contDiffAt_const
      · change ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint => ε⁻¹ * q.frame k l) p
        unfold FiniteAcousticPoint.frame
        fun_prop
  change ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint =>
    acousticOuterSectionFrame (mode.heightRate ε q.speed) q.shear (W q) i j) p
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact hs.inv hrate
    · exact contDiffAt_const
  · refine Fin.cases ?_ (fun l => ?_) j
    · apply (ContDiffAt.neg (ContDiffAt.sum fun l _ => (hW k l).mul ?_)).div hs hrate
      unfold FiniteAcousticPoint.shear
      fun_prop
    · exact hW k l

private theorem contDiffAt_finiteAcousticPointJet (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (γ : ℝ) {p : FiniteAcousticPoint} (hp : p.speed ≠ 0) :
    ContDiffAt ℝ ∞ (finiteAcousticPointJet mode ε γ) p := by
  have hw (i : Fin 4) : ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint =>
      (acousticTrialPointFrame mode ε q *ᵥ
        Fin.cases (mode.b ε q.speed * finiteGraphOrdinaryVelocity ε (mode.eta ε) (q.2 1)
          (fun j => q.2 j.succ.succ))
          (fun j => (finiteGraphWeight ε j)⁻¹ * q.2 j.succ.succ)) i) p := by
    unfold Matrix.mulVec dotProduct
    apply ContDiffAt.sum
    intro j _
    apply (contDiffAt_acousticTrialPointFrame mode hε hp i j).mul
    apply contDiffAt_finCases_fixed
    · cases mode <;> simp only [FiniteGraphNormalization.b, finiteGraphOrdinaryVelocity,
        FiniteAcousticPoint.speed] <;> fun_prop (disch := exact mul_ne_zero two_ne_zero hε)
    · intro j
      fun_prop
  unfold finiteAcousticPointJet acousticOuterShiftFirst
  dsimp only
  apply (contDiffAt_fst.snd.fst.fst).add
  apply (contDiffAt_const.mul contDiffAt_fst.snd.snd).smul
  have hvalue : ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint => q.2 0) p := by fun_prop
  exact (contDiffAt_const.mul (hw 0)).prodMk
    (((hw 1).sub (contDiffAt_const.mul hvalue)).prodMk ((hw 2).prodMk (hw 3)))

private noncomputable def finiteAcousticPointSecant (mode : FiniteGraphNormalization)
    (ε γ : ℝ) (p : FiniteAcousticPoint) : FiniteAcousticSecantData :=
  (p.height, finiteAcousticPointJet mode ε γ p, p.prevFirst, p.prevSecond)

/-- The open pointwise region for the nonlinear coefficient substitution. -/
def finiteAcousticPointDomain (mode : FiniteGraphNormalization) (ε α ℓ γ : ℝ) :
    Set FiniteAcousticPoint :=
  {p | p.speed ≠ 0 ∧ finiteAcousticPointSecant mode ε γ p ∈ finiteAcousticSecantDomain α ℓ}

private theorem contDiffAt_finiteAcousticPointSecant (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (γ : ℝ) {p : FiniteAcousticPoint} (hp : p.speed ≠ 0) :
    ContDiffAt ℝ ∞ (finiteAcousticPointSecant mode ε γ) p :=
  contDiffAt_fst.fst.fst.fst.snd.prodMk ((contDiffAt_finiteAcousticPointJet mode hε γ hp).prodMk
    (contDiffAt_fst.snd.fst.fst.prodMk contDiffAt_fst.snd.fst.snd))

/-- The actual jet stays inside the segment domain under small changes of
the geometry and trial coordinates. -/
theorem isOpen_finiteAcousticPointDomain (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ γ : ℝ) :
    IsOpen (finiteAcousticPointDomain mode ε α ℓ γ) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨hs, hsec⟩ := hp
  have hc : ContinuousAt (fun q : FiniteAcousticPoint => q.speed) p :=
    continuous_fst.fst.fst.fst.fst.continuousAt
  exact (hc.eventually_ne hs).and
    ((contDiffAt_finiteAcousticPointSecant mode hε γ hs).continuousAt.eventually_mem
      ((isOpen_secantDomain α ℓ).mem_nhds hsec))

/-- The normal mass, graph fluxes, lower term and source obtained by
substituting the reconstructed first jet in the completed secant system. -/
noncomputable def finiteAcousticPointCoefficients (mode : FiniteGraphNormalization)
    (ε α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) :
    (Fin 6 → Fin 6 → ℝ) × (Fin 4 → Fin 6 → Fin 6 → ℝ) ×
      (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ) :=
  let P := finiteAcousticPointJet mode ε γ p
  let (A, T, M₀) := acousticOuterPhysicalSignedPrincipal mode ε p.speed α ℓ p.height P
    p.shear (Matrix.of p.frame)
  let M := finiteGraphComplete (shiftedRotationKernel p.sphere) M₀
  let b := mode.b ε p.speed
  let η := mode.eta ε
  let Q := acousticOuterSignedSecantLower mode ε p.speed α ℓ p.height δ γ P
    p.prevFirst p.prevSecond p.shear p.weightGrad p.weightTime (ε⁻¹ • Matrix.of p.frame) p.connection
  let F := acousticOuterResidual α ℓ p.height δ p.prevFirst p.prevSecond
  (finiteGraphOverlapMass mode ε p.speed A T M,
    fun k => finiteGraphOverlapFlux mode ε p.speed A T M k,
    finiteGraphLowerMatrix ε η A b Q.1 Q.2.2 Q.2.1 p.weightGrad
      (finiteGraphModifiedMatrix ε η A b T M),
    acousticOuterSignedComparisonForcing mode ε p.speed F)

private theorem contDiffAt_acousticTrialPointTensor (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) {α ℓ γ : ℝ} {p : FiniteAcousticPoint}
    (hp : p ∈ finiteAcousticPointDomain mode ε α ℓ γ) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint =>
      acousticOuterPhysicalTensor α ℓ q.height (finiteAcousticPointJet mode ε γ q) i j) p := by
  let R (K : AcousticOuterSecondJet) (q : FiniteAcousticPoint) : ResidualData :=
    (q.height, finiteAcousticPointJet mode ε γ q, K)
  have hR (K : AcousticOuterSecondJet) : ContDiffAt ℝ ∞ (R K) p :=
    contDiffAt_fst.fst.fst.fst.snd.prodMk
      ((contDiffAt_finiteAcousticPointJet mode hε γ hp.1).prodMk contDiffAt_const)
  have hmem (K : AcousticOuterSecondJet) : R K p ∈ residualDomain α ℓ := by
    have hh := hp.2 1 (right_mem_Icc.mpr zero_le_one)
    simpa only [secantSegment, finiteAcousticPointSecant, AffineMap.lineMap_apply_one,
      residualDomain, mem_ofPred_eq, R] using hh
  have hh (K : AcousticOuterSecondJet) :
      ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint =>
        acousticOuterResidual α ℓ q.height 0 (finiteAcousticPointJet mode ε γ q) K) p :=
    ((contDiffOn_outerResidual α ℓ 0).contDiffAt
      ((isOpen_residualDomain α ℓ).mem_nhds (hmem K))).comp p (hR K)
  have hs (i : Fin 10) :
      ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint =>
        acousticOuterSecondSlot α ℓ q.height (finiteAcousticPointJet mode ε γ q) i) p :=
    (hh (Pi.single i 1)).sub (hh 0)
  fin_cases i <;> fin_cases j <;> first
    | exact hs _
    | exact contDiffAt_const.mul (hs _)
    | exact (hs _).div contDiffAt_const two_ne_zero

private theorem finiteAcousticPoint_raw_smooth (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) {α ℓ δ γ : ℝ} {p : FiniteAcousticPoint}
    (hp : p ∈ finiteAcousticPointDomain mode ε α ℓ γ) :
    let P (q : FiniteAcousticPoint) := finiteAcousticPointJet mode ε γ q
    let C (q : FiniteAcousticPoint) := acousticOuterSignedTensor mode ε q.speed α ℓ q.height (P q)
      q.shear (ε⁻¹ • Matrix.of q.frame)
    let S (q : FiniteAcousticPoint) := acousticOuterSignedSecantFirst mode ε q.speed α ℓ q.height δ
      (P q) q.prevFirst q.prevSecond q.shear (ε⁻¹ • Matrix.of q.frame) q.connection
    (∀ i j, ContDiffAt ℝ ∞ (fun q => C q i j) p) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun q => S q i) p) ∧
      ContDiffAt ℝ ∞ (fun q => acousticOuterResidual α ℓ q.height δ q.prevFirst q.prevSecond) p := by
  intro P C S
  have hscale : ContDiffAt ℝ ∞
      (fun q : FiniteAcousticPoint => mode.signedResidualScale ε q.speed) p := by
    cases mode <;> simp only [FiniteGraphNormalization.signedResidualScale,
      FiniteAcousticPoint.speed] <;> fun_prop
  have hframe := contDiffAt_acousticTrialPointFrame mode hε hp.1
  have htensor := contDiffAt_acousticTrialPointTensor mode hε hp
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · change ContDiffAt ℝ ∞ (fun q => mode.signedResidualScale ε q.speed *
      acousticOuterSectionTensor (acousticOuterPhysicalTensor α ℓ q.height (P q))
        (acousticTrialPointFrame mode ε q) i j) p
    apply hscale.mul
    simp only [acousticOuterSectionTensor, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun l _ => (hframe l i).mul (htensor l k)).mul (hframe k j)
  · let sec (q : FiniteAcousticPoint) := acousticOuterFirstSecant α ℓ q.height δ (P q)
      q.prevFirst q.prevSecond
    have hd : ContDiffAt ℝ ∞ sec p :=
      ((contDiffOn_acousticOuterFirstSecant_nonlinear α ℓ δ).contDiffAt
        ((isOpen_secantDomain α ℓ).mem_nhds hp.2)).comp p
          (contDiffAt_finiteAcousticPointSecant mode hε γ hp.1)
    have he (j : Fin 4) : ContDiffAt ℝ ∞
        (fun q => ![sec q (2, 0, 0, 0), sec q (0, 1, 0, 0),
          sec q (0, 0, 1, 0), sec q (0, 0, 0, 1)] j) p := by
      fin_cases j <;> exact hd.clm_apply contDiffAt_const
    change ContDiffAt ℝ ∞ (fun q => mode.signedResidualScale ε q.speed *
      acousticOuterSectionFirst (acousticOuterPhysicalTensor α ℓ q.height (P q))
        (fun j => ![sec q (2, 0, 0, 0), sec q (0, 1, 0, 0),
          sec q (0, 0, 1, 0), sec q (0, 0, 0, 1)] j)
        (acousticTrialPointFrame mode ε q) q.connection i) p
    apply hscale.mul
    unfold acousticOuterSectionFirst
    apply (ContDiffAt.sum fun j _ => (he j).mul (hframe j i)).add
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.sum
    intro k _
    apply (htensor j k).mul
    unfold FiniteAcousticPoint.connection
    fun_prop
  · let r (q : FiniteAcousticPoint) : ResidualData := (q.height, q.prevFirst, q.prevSecond)
    have hr : ContDiffAt ℝ ∞ r p := contDiffAt_fst.fst.fst.fst.snd.prodMk
      (contDiffAt_fst.snd.fst.fst.prodMk contDiffAt_fst.snd.fst.snd)
    have hm : r p ∈ residualDomain α ℓ := by
      have hh := hp.2 0 (left_mem_Icc.mpr zero_le_one)
      simpa only [secantSegment, finiteAcousticPointSecant, AffineMap.lineMap_apply_zero, r] using hh
    exact ((contDiffOn_outerResidual α ℓ δ).contDiffAt
      ((isOpen_residualDomain α ℓ).mem_nhds hm)).comp p hr

/-- The exact completed pointwise mass, fluxes, lower matrix and forcing
are smooth when the moving-frame speed and all secant denominators stay
away from zero. -/
theorem contDiffOn_finiteAcousticPointCoefficients (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) :
    ContDiffOn ℝ ∞ (finiteAcousticPointCoefficients mode ε α ℓ δ γ)
      (finiteAcousticPointDomain mode ε α ℓ γ) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  let P (q : FiniteAcousticPoint) := finiteAcousticPointJet mode ε γ q
  let C (q : FiniteAcousticPoint) := acousticOuterSignedTensor mode ε q.speed α ℓ q.height (P q)
    q.shear (ε⁻¹ • Matrix.of q.frame)
  let S (q : FiniteAcousticPoint) := acousticOuterSignedSecantFirst mode ε q.speed α ℓ q.height δ
    (P q) q.prevFirst q.prevSecond q.shear (ε⁻¹ • Matrix.of q.frame) q.connection
  let b (q : FiniteAcousticPoint) := mode.b ε q.speed
  let η := mode.eta ε
  let A (q : FiniteAcousticPoint) := b q * C q 0 0
  let T (q : FiniteAcousticPoint) (i : Fin 4) := b q * (C q 0 i.succ + C q i.succ 0)
  let M₀ (q : FiniteAcousticPoint) : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => -C q i.succ j.succ / b q
  let M (q : FiniteAcousticPoint) := finiteGraphComplete (shiftedRotationKernel q.sphere) (M₀ q)
  let N (q : FiniteAcousticPoint) := finiteGraphModifiedMatrix ε η (A q) (b q) (T q) (M q)
  let Q (q : FiniteAcousticPoint) := acousticOuterGraphLower (b q) q.weightTime q.weightGrad
    (C q) (S q) 0 (ε * γ)
  obtain ⟨hc, hs, hf⟩ := finiteAcousticPoint_raw_smooth (δ := δ) mode hε hp
  have hb : ContDiffAt ℝ ∞ b p := by
    unfold b
    cases mode <;> simp only [FiniteGraphNormalization.b, FiniteAcousticPoint.speed] <;>
      fun_prop (disch := exact mul_ne_zero two_ne_zero hε)
  have hb₀ : b p ≠ 0 := finite_graph_normalization_b_ne_zero mode hε hp.1
  have hA : ContDiffAt ℝ ∞ A p := hb.mul (hc 0 0)
  have hT (i : Fin 4) : ContDiffAt ℝ ∞ (fun q => T q i) p :=
    hb.mul ((hc 0 i.succ).add (hc i.succ 0))
  have hK (i : Fin 4) : ContDiffAt ℝ ∞
      (fun q : FiniteAcousticPoint => finiteGraphKernel (shiftedRotationKernel q.sphere) i) p := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiffAt_const
    · change ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint => q.sphere (j + 2)) p
      let ev : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (j + 2)
      have hev : ContDiffAt ℝ ∞ ev (p.sphere) := ev.contDiff.contDiffAt
      exact hev.comp p contDiffAt_fst.fst.snd.snd.snd
  have hM (i j : Fin 4) : ContDiffAt ℝ ∞ (fun q => M q i j) p :=
    (((hc i.succ j.succ).neg).div hb hb₀).add ((hK i).mul (hK j))
  have hN (i j : Fin 4) : ContDiffAt ℝ ∞ (fun q => N q i j) p := by
    simp only [N, finite_graph_modified_matrix_apply, finiteGraphShiftedMatrix, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine contDiffAt_const.mul (((hM i j).add ?_).sub ?_) |>.mul contDiffAt_const
    · exact ((contDiffAt_const.div hb hb₀).div contDiffAt_const two_ne_zero).mul
        (((hT i).mul contDiffAt_const).add (contDiffAt_const.mul (hT j)))
    · exact (hA.mul contDiffAt_const).mul contDiffAt_const
  have hYb (i : Fin 4) : ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint => q.weightGrad i) p := by
    unfold FiniteAcousticPoint.weightGrad
    fun_prop
  have hbt : ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint => q.weightTime) p :=
    contDiffAt_fst.fst.snd.fst.snd
  have hQ₁ : ContDiffAt ℝ ∞ (fun q => (Q q).1) p :=
    ((hc 0 0).mul hbt |>.add (ContDiffAt.sum fun j _ =>
      ((hc 0 j.succ).add (hc j.succ 0)).mul (hYb j))).add
        (hb.mul ((hs 0).sub (contDiffAt_const.mul ((hc 0 1).add (hc 1 0)))))
  have hQ₂ (i : Fin 4) : ContDiffAt ℝ ∞ (fun q => (Q q).2.1 i) p :=
    (hs i.succ).sub (contDiffAt_const.mul ((hc i.succ 1).add (hc 1 i.succ)))
  have hQ₃ : ContDiffAt ℝ ∞ (fun q => (Q q).2.2) p :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hs 1))).add
      (contDiffAt_const.mul (hc 1 1))
  have hmass (i j : Fin 6) : ContDiffAt ℝ ∞ (fun q =>
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ q).1 i j) p := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j <;> exact contDiffAt_const
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact contDiffAt_const
      · refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact hA
          · exact contDiffAt_const
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact contDiffAt_const
          · exact hN i j
  have hflux (k : Fin 4) (i j : Fin 6) : ContDiffAt ℝ ∞ (fun q =>
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ q).2.1 k i j) p := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact contDiffAt_const
    refine Fin.cases ?_ (fun j => ?_) j
    · exact contDiffAt_const
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact (hT k).sub (((hA.mul contDiffAt_const).mul hb).mul contDiffAt_const)
      · change ContDiffAt ℝ ∞ (fun q => -b q * (finiteGraphJ ε * N q) k j) p
        simp only [Matrix.mul_apply]
        exact hb.neg.mul (ContDiffAt.sum fun l _ => contDiffAt_const.mul (hN l j))
    · refine Fin.cases ?_ (fun j => ?_) j
      · change ContDiffAt ℝ ∞ (fun q => -b q * (N q * finiteGraphJ ε) i k) p
        simp only [Matrix.mul_apply]
        exact hb.neg.mul (ContDiffAt.sum fun l _ => (hN i l).mul contDiffAt_const)
      · change ContDiffAt ℝ ∞ (fun q => if k = 0 then η * b q * N q i j else 0) p
        by_cases hk : k = 0
        · simpa only [hk, ite_true] using (contDiffAt_const.mul hb).mul (hN i j)
        · simpa only [hk, ite_false] using (contDiffAt_const : ContDiffAt ℝ ∞
            (fun _ : FiniteAcousticPoint => (0 : ℝ)) p)
  have hlower (i j : Fin 6) : ContDiffAt ℝ ∞ (fun q =>
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ q).2.2.1 i j) p := by
    let c (q : FiniteAcousticPoint) := finiteGraphModifiedC η (A q) (Q q).1 (q.weightGrad 0)
    let g (q : FiniteAcousticPoint) := finiteGraphSourceVector ε η (c q) (Q q).2.1
    let n (q : FiniteAcousticPoint) := N q *ᵥ (finiteGraphJ ε *ᵥ q.weightGrad)
    let w := η * (finiteGraphWeight ε 0)⁻¹
    have hc' : ContDiffAt ℝ ∞ c p :=
      hQ₁.sub ((hA.mul contDiffAt_const).mul (hYb 0))
    have hg (i : Fin 4) : ContDiffAt ℝ ∞ (fun q => g q i) p := by
      simp only [g, finiteGraphSourceVector, Matrix.mulVec, dotProduct]
      exact ContDiffAt.sum fun l _ => contDiffAt_const.mul
        (((hc'.mul contDiffAt_const).mul contDiffAt_const).sub (hQ₂ l))
    have hn (i : Fin 4) : ContDiffAt ℝ ∞ (fun q => n q i) p := by
      simp only [n, Matrix.mulVec, dotProduct]
      exact ContDiffAt.sum fun l _ => (hN i l).mul
        (ContDiffAt.sum fun k _ => contDiffAt_const.mul (hYb k))
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact contDiffAt_const
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact hb
        · exact (hb.neg.mul contDiffAt_const).mul contDiffAt_const
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact hQ₃.neg
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact hc'.neg
          · exact hg j
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact contDiffAt_const
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact hn i
          · exact ((hn i).neg.mul contDiffAt_const).mul contDiffAt_const
  have hforce (i : Fin 6) : ContDiffAt ℝ ∞ (fun q =>
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ q).2.2.2 i) p := by
    have hm : ContDiffAt ℝ ∞ (fun q : FiniteAcousticPoint => mode.signedResidualMultiplier ε q.speed) p := by
      cases mode <;> simp only [FiniteGraphNormalization.signedResidualMultiplier,
        FiniteAcousticPoint.speed] <;> fun_prop (disch := exact pow_ne_zero 2 hε)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact contDiffAt_const
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hm.neg.mul hf
      · exact contDiffAt_const
  exact (contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (hmass i))).prodMk
    ((contDiffAt_pi.mpr (fun k => contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (hflux k i)))).prodMk
      ((contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (hlower i))).prodMk (contDiffAt_pi.mpr hforce)))

/-- The secant domain on the whole torus–sphere section. -/
def finiteAcousticTrialDomain (N : ℕ) (mode : FiniteGraphNormalization) (ε α ℓ γ : ℝ)
    (background : ℝ → C(X, FiniteAcousticBackground)) :
    Set (ℝ × shiftedAcousticTrial N) :=
  {q | ∀ x, finiteAcousticTrialPoint N background q x ∈ finiteAcousticPointDomain mode ε α ℓ γ}

/-- Compactness of the section upgrades the strict pointwise denominator
conditions to an open joint time/state neighborhood. -/
theorem isOpen_finiteAcousticTrialDomain (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ γ : ℝ) {background : ℝ → C(X, FiniteAcousticBackground)}
    (h : ContDiff ℝ ∞ background) :
    IsOpen (finiteAcousticTrialDomain N mode ε α ℓ γ background) := by
  let U := finiteAcousticPointDomain mode ε α ℓ γ
  have hU : IsOpen U := isOpen_finiteAcousticPointDomain mode hε α ℓ γ
  have hpre := (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU).preimage
    (contDiff_finiteAcousticTrialPoint N h).continuous
  convert hpre using 1
  ext q
  exact ⟨fun hq x _ => hq x, fun hq x => hq (mem_univ x)⟩

/-- Coefficients of the genuine nonlinear trial equation evaluated at each
lifted state, in the section supremum norm. -/
noncomputable def finiteAcousticTrialCoefficients (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (background : ℝ → C(X, FiniteAcousticBackground)) (q : ℝ × shiftedAcousticTrial N) :
    FiniteAcousticSectionCoefficients :=
  let h := contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ
  let a := finiteAcousticTrialPoint N background q
  (sectionSubstitute h.fst.continuousOn a,
    fun j => sectionSubstitute ((contDiffOn_pi.mp h.snd.fst) j).continuousOn a,
    sectionSubstitute h.snd.snd.fst.continuousOn a,
    sectionSubstitute h.snd.snd.snd.continuousOn a)

/-- Evaluation of the substituted section coefficients gives the actual
state-dependent pointwise coefficients on the whole admissible section. -/
theorem finiteAcousticTrialCoefficients_apply (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (background : ℝ → C(X, FiniteAcousticBackground))
    {q : ℝ × shiftedAcousticTrial N} (hq : q ∈ finiteAcousticTrialDomain N mode ε α ℓ γ background)
    (x : X) :
    let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background q
    (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x) =
      finiteAcousticPointCoefficients mode ε α ℓ δ γ (finiteAcousticTrialPoint N background q x) := by
  simp only [finiteAcousticTrialCoefficients, sectionSubstitute_apply _ _ hq]

/-- The joint substitution into the actual completed coefficient formulas
is smooth on the secant domain. -/
theorem contDiffAt_finiteAcousticTrialCoefficients (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {q : ℝ × shiftedAcousticTrial N} (hq : q ∈ finiteAcousticTrialDomain N mode ε α ℓ γ background) :
    ContDiffAt ℝ ∞ (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background) q := by
  let h := contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ
  have hU := isOpen_finiteAcousticPointDomain mode hε α ℓ γ
  have ha := (contDiff_finiteAcousticTrialPoint N hb).contDiffAt (x := q)
  exact (contDiffAt_sectionSubstitute hU h.fst ha hq).prodMk
    ((contDiffAt_pi.mpr fun j => contDiffAt_sectionSubstitute hU
      ((contDiffOn_pi.mp h.snd.fst) j) ha hq).prodMk
      ((contDiffAt_sectionSubstitute hU h.snd.snd.fst ha hq).prodMk
        (contDiffAt_sectionSubstitute hU h.snd.snd.snd ha hq)))

/-- Coercive continuous section matrices form an open set in the supremum norm. -/
theorem isOpen_finiteAcousticCoerciveMass :
    IsOpen {A : C(X, Fin 6 → Fin 6 → ℝ) | ∃ c > (0 : ℝ), ∀ v : H,
      c * ‖v‖ ^ 2 ≤ inner ℝ v (continuousMatrixMultiplier A v)} := by
  let P : C(X, Fin 6 → Fin 6 → ℝ) →L[ℝ] (H →L[ℝ] H) :=
    continuousMatrixMultiplier (ν := outerTransverseMeasure)
  rw [isOpen_iff_mem_nhds]
  intro A hA
  obtain ⟨c, hc, hcoer⟩ := hA
  have hev : ∀ᶠ B in 𝓝 A, ‖P A - P B‖ < c / 2 :=
    (continuous_const.sub P.continuous).norm.continuousAt.eventually_lt continuousAt_const
      (by simp [hc])
  filter_upwards [hev] with B hB
  refine ⟨c / 2, by linarith, fun v => ?_⟩
  have hdiff : inner ℝ v ((P A - P B) v) ≤ (c / 2) * ‖v‖ ^ 2 := calc
    _ ≤ ‖v‖ * ‖(P A - P B) v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖P A - P B‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((P A - P B).le_opNorm v) (norm_nonneg _)
    _ ≤ (c / 2) * ‖v‖ ^ 2 := by
      rw [← mul_assoc, mul_comm ‖v‖ _, mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_right hB.le (sq_nonneg _)
  change inner ℝ v (P A v - P B v) ≤ _ at hdiff
  rw [inner_sub_right] at hdiff
  have h := hcoer v
  change c * ‖v‖ ^ 2 ≤ inner ℝ v (P A v) at h
  change (c / 2) * ‖v‖ ^ 2 ≤ inner ℝ v (P B v)
  linarith

/-- The positive fixed-cutoff tube imposes the actual secant domain and an
ambient coercivity margin before compressing the normal mass. -/
def finiteAcousticPositiveTube (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (background : ℝ → C(X, FiniteAcousticBackground)) :
    Set (ℝ × shiftedAcousticTrial N) :=
  {q ∈ finiteAcousticTrialDomain N mode ε α ℓ γ background |
    ∃ c > (0 : ℝ), ∀ v : H, c * ‖v‖ ^ 2 ≤ inner ℝ v
      (continuousMatrixMultiplier (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background q).1 v)}

/-- Positivity and the section denominator margins persist on an open
joint time/state tube at fixed cutoff. -/
theorem isOpen_finiteAcousticPositiveTube (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background) :
    IsOpen (finiteAcousticPositiveTube N mode hε α ℓ δ γ background) := by
  have hU := isOpen_finiteAcousticTrialDomain N mode hε α ℓ γ hb
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨hq, hmass⟩ := hq
  have hc := (contDiffAt_finiteAcousticTrialCoefficients N mode hε α ℓ δ γ hb hq).fst.continuousAt
  exact Filter.inter_mem (hU.mem_nhds hq)
    (hc.eventually_mem (isOpen_finiteAcousticCoerciveMass.mem_nhds hmass))

/-- A prescribed strict pointwise lower bound puts the state in the positive
tube with the same coercivity margin. -/
theorem mem_finiteAcousticPositiveTube_of_pointwise (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} {q : ℝ × shiftedAcousticTrial N}
    (hq : q ∈ finiteAcousticTrialDomain N mode ε α ℓ γ background) {c : ℝ} (hc : 0 < c)
    (hm : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of ((finiteAcousticPointCoefficients mode ε α ℓ δ γ
        (finiteAcousticTrialPoint N background q x)).1) *ᵥ z)) :
    q ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background := by
  refine ⟨hq, c, hc, fun v => ?_⟩
  change _ ≤ inner ℝ v (continuousMatrixAction _ v)
  unfold continuousMatrixAction
  apply mul_norm_sq_le_inner_l2MatrixMultiplier _ _ _ v
  intro x z
  have he := congrArg Prod.fst (finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ background hq x)
  change (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background q).1 x =
    (finiteAcousticPointCoefficients mode ε α ℓ δ γ (finiteAcousticTrialPoint N background q x)).1 at he
  rw [he]
  exact hm x z

/-- The actual nonlinear field uses compressed mass inversion on the
positive tube. -/
noncomputable def finiteAcousticNonlinearField (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    (background : ℝ → C(X, FiniteAcousticBackground)) :
    (ℝ × shiftedAcousticTrial N) → shiftedAcousticTrial N :=
  finiteAcousticTrialField N J Ω (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background)

private theorem finiteAcousticPositiveTube_mass_unit (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} {q : ℝ × shiftedAcousticTrial N}
    (hq : q ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background) :
    IsUnit (acousticTrialCompressedMass N
      (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background q)) := by
  obtain ⟨_, c, hc, hm⟩ := hq
  let A : H →L[ℝ] H := continuousMatrixMultiplier
    (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background q).1
  obtain ⟨e, he, _⟩ := graphGalerkinCompression_exists_inverse (shiftedAcousticTrial N)
    A hc (fun v => hm (v : H))
  rw [acousticTrialCompressedMass, show continuousMatrixMultiplier _ = A from rfl, ← he]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective

/-- The nonlinear finite-dimensional field is jointly smooth throughout the
actual positive tube. -/
theorem contDiffAt_finiteAcousticNonlinearField (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {q : ℝ × shiftedAcousticTrial N}
    (hq : q ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background) :
    ContDiffAt ℝ ∞ (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background) q :=
  contDiffAt_finiteAcousticTrialField N J Ω
    (contDiffAt_finiteAcousticTrialCoefficients N mode hε α ℓ δ γ hb hq.1)
    (finiteAcousticPositiveTube_mass_unit N mode hε α ℓ δ γ hq)

/-- The actual projected equation at a time and trial state of the nonlinear
six-component acoustic evolution. -/
def FiniteAcousticProjectedEquation (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (u v : shiftedAcousticTrial N) : Prop :=
  let V := shiftedAcousticTrial N
  let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
  V.orthogonalProjectionOnto (P C.1 (v : H) +
    ∑ j, P (C.2.1 j) (finiteAcousticTrialFluxDeriv Ω N J j u : H)) =
    V.orthogonalProjectionOnto (P C.2.2.1 (u : H) + shiftedAcousticArrayToL2 C.2.2.2)

/-- Expand the section flux term into the two independent angle
derivatives and the three rotation derivatives. -/
theorem sum_finiteAcousticTrialFlux_eq_generatorFlux (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (u : shiftedAcousticTrial N) :
    (∑ j, continuousMatrixMultiplier (ν := outerTransverseMeasure) (C.2.1 j)
      (finiteAcousticTrialFluxDeriv Ω N J j u : H)) =
      ∑ i : L, continuousMatrixMultiplier (ν := outerTransverseMeasure)
        (finiteAcousticGeneratorFlux Ω C.2.1 i) (D N J i u : H) := by
  let P : C(X, Fin 6 → Fin 6 → ℝ) →L[ℝ] (H →L[ℝ] H) :=
    continuousMatrixMultiplier (ν := outerTransverseMeasure)
  simp only [finiteAcousticTrialFluxDeriv_coe_apply]
  rw [sum_finiteAcousticClockDirections_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun M : H →L[ℝ] H => M (D N J i u : H))
      (map_finiteAcousticGeneratorFlux P.toLinearMap Ω C.2.1 i).symm

/-- At each nonlinear state in the tube, the field advances the exact
projected secant equation. -/
theorem finiteAcousticNonlinearField_projected (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} {q : ℝ × shiftedAcousticTrial N}
    (hq : q ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background) :
    FiniteAcousticProjectedEquation N J Ω
      (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background q) q.2
      (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background q) :=
  finiteAcousticTrialField_projected N J Ω _ q
    (finiteAcousticPositiveTube_mass_unit N mode hε α ℓ δ γ hq)

/-- The actual nonlinear Galerkin IVP on its positive tube, with prescribed
projected interior trace at fixed cutoff. -/
theorem exists_finiteAcousticNonlinear_ivp (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {a : ℝ} (v₀ : H)
    (ha : (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) ∈
      finiteAcousticPositiveTube N mode hε α ℓ δ γ background) :
    let V := shiftedAcousticTrial N
    let U := finiteAcousticPositiveTube N mode hε α ℓ δ γ background
    let F := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background
    let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background
    ∃ u : ℝ → V, u a = V.orthogonalProjectionOnto v₀ ∧ ∃ b > a, ∀ t ∈ Icc a b,
      (t, u t) ∈ U ∧ HasDerivAt u (F (t, u t)) t ∧
        FiniteAcousticProjectedEquation N J Ω (C (t, u t)) (u t) (F (t, u t)) :=
  exists_finiteAcousticTrial_ivp N J Ω _ (isOpen_finiteAcousticPositiveTube N mode hε α ℓ δ γ hb)
    v₀ ha (fun _ hq => contDiffAt_finiteAcousticTrialCoefficients N mode hε α ℓ δ γ hb hq.1)
    (fun _ hq => finiteAcousticPositiveTube_mass_unit N mode hε α ℓ δ γ hq)

private theorem exists_extend_trial_field_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    {U K : Set (ℝ × E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : ℝ × E → E} (hF : ∀ q ∈ U, ContDiffAt ℝ 1 F q)
    {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ∀ t ∈ Ico a b, (t, u t) ∈ K)
    (hdu : ∀ t ∈ Ico a b, HasDerivAt u (F (t, u t)) t) :
    ∃ c > b, ∃ v : ℝ → E, EqOn v u (Ico a b) ∧ ∀ t ∈ Icc a c,
      (t, v t) ∈ U ∧ HasDerivAt v (F (t, v t)) t := by
  have hFc : ContinuousOn F K := fun q hq => (hF q (hKU hq)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.bddAbove_image hFc.norm
  let B' : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hbnd (q : ℝ × E) (hq : q ∈ K) : ‖F q‖₊ ≤ B' :=
    (hB (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  have hL : LipschitzOnWith B' u (Ico a b) :=
    (convex_Ico a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hdu t ht).hasDerivWithinAt) (fun t ht => hbnd (t, u t) (hu t ht))
  obtain ⟨g, hg, hge⟩ := hL.extend_finite_dimension
  have hgraph : Continuous (fun t => (t, g t)) := continuous_id.prodMk hg.continuous
  have hgb : (b, g b) ∈ K := by
    apply hK.isClosed.mem_of_tendsto
      (hgraph.continuousAt.continuousWithinAt : Tendsto (fun t => (t, g t)) (𝓝[<] b) (𝓝 (b, g b)))
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    have ht' : t ∈ Ico a b := ⟨ht.1.le, ht.2⟩
    rw [← hge ht']
    exact hu t ht'
  have hgd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (F (t, g t)) t := by
    have ht' : t ∈ Ico a b := ⟨ht.1.le, ht.2⟩
    rw [← hge ht']
    apply (hdu t ht').congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hge ⟨hr.1.le, hr.2⟩ |>.symm
  have hFlim : Tendsto (fun t => F (t, g t)) (𝓝[<] b) (𝓝 (F (b, g b))) :=
    Tendsto.comp
      ((hF _ (hKU hgb)).continuousAt : Tendsto F (𝓝 (b, g b)) (𝓝 (F (b, g b))))
      (hgraph.continuousAt.continuousWithinAt :
        Tendsto (fun t => (t, g t)) (𝓝[<] b) (𝓝 (b, g b)))
  have hlim : Tendsto (deriv g) (𝓝[<] b) (𝓝 (F (b, g b))) := by
    apply hFlim.congr'
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact (hgd t ht).deriv.symm
  have hleft : HasDerivWithinAt g (F (b, g b)) (Iic b) b :=
    hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt)
      hg.continuous.continuousWithinAt (Ioo_mem_nhdsLT hab) hlim
  obtain ⟨w, hw, r, hr, hwsol⟩ :=
    exists_hasDerivAt_trial_field hU (hKU hgb) (hF _ (hKU hgb))
  let v (t : ℝ) := if t < b then u t else w t
  have hvleft : EqOn v g (Icc a b) := by
    intro t ht
    by_cases htb : t < b
    · exact (ite_eq_left htb).trans (hge ⟨ht.1, htb⟩)
    · have htb' : t = b := ht.2.antisymm (le_of_not_gt htb)
      subst t
      exact (ite_eq_right (lt_irrefl b)).trans hw
  have hvright : EqOn v w (Ici b) := fun t ht => ite_eq_right (not_lt.mpr ht)
  have hvb : v b = g b := hvleft ⟨hab.le, le_rfl⟩
  refine ⟨b + r / 2, by linarith, v, (fun t ht => ite_eq_left ht.2), fun t ht => ?_⟩
  rcases lt_trichotomy t b with htb | htb | hbt
  · have ht' : t ∈ Ico a b := ⟨ht.1, htb⟩
    have he : v =ᶠ[𝓝 t] u := by
      filter_upwards [Iio_mem_nhds htb] with s hs using ite_eq_left hs
    exact ⟨by rw [he.eq_of_nhds]; exact hKU (hu t ht'),
      by rw [he.eq_of_nhds]; exact (hdu t ht').congr_of_eventuallyEq he⟩
  · subst t
    have hb' : b ∈ Ioo (b - r) (b + r) := ⟨by linarith, by linarith⟩
    have hv₁ : HasDerivWithinAt v (F (b, g b)) (Iic b) b := by
      apply ((hleft.mono (Icc_subset_Iic_self : Icc a b ⊆ Iic b)).congr
        (fun t ht => hvleft ht) hvb).mono_of_mem_nhdsWithin
      exact Icc_mem_nhdsLE hab
    have hv₂ : HasDerivWithinAt v (F (b, g b)) (Ici b) b := by
      have hh := (hwsol b hb').2.hasDerivWithinAt (s := Ici b)
      rw [hw] at hh
      exact hh.congr (fun t ht => hvright ht) (hvright le_rfl)
    refine ⟨by rw [hvb]; exact hKU hgb, ?_⟩
    rw [hvb]
    have hh := hv₁.union hv₂
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hh
  · have ht' : t ∈ Ioo (b - r) (b + r) := ⟨by linarith, by linarith [ht.2]⟩
    have he : v =ᶠ[𝓝 t] w := by
      filter_upwards [Ioi_mem_nhds hbt] with s hs using hvright (le_of_lt hs)
    exact ⟨by rw [he.eq_of_nhds]; exact (hwsol t ht').1,
      by rw [he.eq_of_nhds]; exact (hwsol t ht').2.congr_of_eventuallyEq he⟩

/-- A fixed-cutoff nonlinear solution extends beyond a finite endpoint if
its time/state graph stays in a compact subset of the actual positive tube.
In particular, a maximal finite-time trajectory must leave every such compact set. -/
theorem exists_extend_finiteAcousticNonlinear_of_isCompact
    (N : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {K : Set (ℝ × shiftedAcousticTrial N)} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPositiveTube N mode hε α ℓ δ γ background)
    {a b : ℝ} (hab : a < b) {u : ℝ → shiftedAcousticTrial N}
    (hu : ∀ t ∈ Ico a b, (t, u t) ∈ K)
    (hdu : ∀ t ∈ Ico a b,
      HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background (t, u t)) t) :
    let U := finiteAcousticPositiveTube N mode hε α ℓ δ γ background
    let F := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background
    let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background
    ∃ c > b, ∃ v : ℝ → shiftedAcousticTrial N, EqOn v u (Ico a b) ∧ ∀ t ∈ Icc a c,
      (t, v t) ∈ U ∧ HasDerivAt v (F (t, v t)) t ∧
        FiniteAcousticProjectedEquation N J Ω (C (t, v t)) (v t) (F (t, v t)) := by
  obtain ⟨c, hc, v, hv, h⟩ := exists_extend_trial_field_of_isCompact
    (isOpen_finiteAcousticPositiveTube N mode hε α ℓ δ γ hb) hK hKU
    (fun _ hq => (contDiffAt_finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω hb hq).of_le (by simp))
    hab hu hdu
  exact ⟨c, hc, v, hv, fun t ht => ⟨(h t ht).1, (h t ht).2,
    finiteAcousticNonlinearField_projected N mode hε α ℓ δ γ J Ω (h t ht).1⟩⟩

/-- The polynomial representative really lies in the retained real torus
and spherical modes, for every component of the Hilbert-space trial. -/
theorem shiftedAcousticTrialLift_mem (N : ℕ) (u : shiftedAcousticTrial N) (i : Fin 6) :
    shiftedAcousticTrialLift N i u ∈ torusSphereTrial N := by
  obtain ⟨f, hf, he⟩ := (mem_shiftedAcousticTrial_iff N _).mp u.property i
  have hfg : shiftedAcousticTrialLift N i u = f :=
    (ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) outerTransverseMeasure)
      ((toLp_shiftedAcousticTrialLift N u i).trans he.symm)
  exact hfg ▸ hf

/-- When the spherical coordinate is the section point, the substituted
matrix formulas are exactly the completed physical mass, fluxes and secant
lower matrix used in the scalar residual identity. -/
theorem finiteAcousticPointCoefficients_physical (mode : FiniteGraphNormalization)
    (ε α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) (y : UnitSphere) (hy : p.sphere = (y : Space)) :
    let jet := finiteAcousticPointJet mode ε γ p
    finiteAcousticPointCoefficients mode ε α ℓ δ γ p =
      ((acousticOuterCompletedMass mode ε p.speed α ℓ p.height jet p.shear
        (Matrix.of p.frame) y : Fin 6 → Fin 6 → ℝ),
      fun j => (acousticOuterCompletedFlux mode ε p.speed α ℓ p.height jet p.shear
        (Matrix.of p.frame) y j : Fin 6 → Fin 6 → ℝ),
      (acousticOuterCompletedSecantLower mode ε p.speed α ℓ p.height δ γ jet p.prevFirst
        p.prevSecond p.shear (Matrix.of p.frame) y p.weightGrad p.weightTime p.connection :
        Fin 6 → Fin 6 → ℝ),
      acousticOuterSignedComparisonForcing mode ε p.speed
        (acousticOuterResidual α ℓ p.height δ p.prevFirst p.prevSecond)) := by
  simp only [finiteAcousticPointCoefficients, acousticOuterCompletedMass, acousticOuterCompletedFlux,
    acousticOuterCompletedSecantLower, acousticOuterCompletedLowerMatrix,
    acousticOuterCompletedPrincipal, hy]
  rfl

/-- The actual nonlinear field is jointly locally Lipschitz at every point of
its positive tube. -/
theorem exists_lipschitzOnWith_finiteAcousticNonlinearField (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {q : ℝ × shiftedAcousticTrial N}
    (hq : q ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 q,
      LipschitzOnWith K (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background) U :=
  exists_lipschitzOnWith_finiteAcousticTrialField N J Ω
    (contDiffAt_finiteAcousticTrialCoefficients N mode hε α ℓ δ γ hb hq.1)
    (finiteAcousticPositiveTube_mass_unit N mode hε α ℓ δ γ hq)

private theorem eqOn_trial_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (ℝ × E))
    {F : ℝ × E → E} (hF : ∀ q ∈ U, ContDiffAt ℝ 1 F q)
    {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E}
    (hu : ∀ t ∈ Icc a b, (t, u t) ∈ U ∧ HasDerivAt u (F (t, u t)) t)
    (hv : ∀ t ∈ Icc a b, (t, v t) ∈ U ∧ HasDerivAt v (F (t, v t)) t)
    (h₀ : u a = v a) : EqOn u v (Icc a b) := by
  let I := Icc a b
  let A : Set I := {t | u t = v t}
  have huc : ContinuousOn u I := HasDerivAt.continuousOn fun t ht => (hu t ht).2
  have hvc : ContinuousOn v I := HasDerivAt.continuousOn fun t ht => (hv t ht).2
  have hcl : IsClosed A := isClosed_eq huc.domRestrict hvc.domRestrict
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have heq : u t = v t := ht
    obtain ⟨K, V, hV, hLip⟩ := (hF (t, u t) (hu t t.property).1).exists_lipschitzOnWith
    let W (s : ℝ) := {x : E | (s, x) ∈ V}
    have hwL (s : ℝ) : LipschitzOnWith K (fun x => F (s, x)) (W s) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg (x := x) (y := y))]
        using hLip.dist_le_mul (x := (s, x)) hx (y := (s, y)) hy
    have hnear (f : ℝ → E) (hf : ContinuousAt f t) (hft : f t = u t) :
        ∀ᶠ s in 𝓝 (t : ℝ), f s ∈ W s := by
      have hg : ContinuousAt (fun s => (s, f s)) t := continuousAt_id.prodMk hf
      apply hg.eventually_mem
      rwa [hft]
    have hu' := hnear u (hu t t.property).2.continuousAt rfl
    have hv' := hnear v (hv t t.property).2.continuousAt heq.symm
    obtain ⟨r, hr, hsub⟩ := eventually_nhds_iff_ball.mp (hu'.and hv')
    have hball : ∀ s ∈ ball (t : ℝ) r ∩ I, u s = v s := by
      intro s hs
      rcases le_total (t : ℝ) s with hts | hst
      · have hss : Icc (t : ℝ) s ⊆ ball (t : ℝ) r ∩ I :=
          ((convex_ball _ _).inter (convex_Icc _ _)).ordConnected.out
            ⟨mem_ball_self hr, t.property⟩ hs
        have h := ODE_solution_unique_of_mem_Icc_right (v := fun s x => F (s, x))
          (s := W) (fun s _ => hwL s)
          (huc.mono (hss.trans inter_subset_right))
          (fun r hr => (hu r (hss (Ico_subset_Icc_self hr)).2).2.hasDerivWithinAt)
          (fun r hr => (hsub r (hss (Ico_subset_Icc_self hr)).1).1)
          (hvc.mono (hss.trans inter_subset_right))
          (fun r hr => (hv r (hss (Ico_subset_Icc_self hr)).2).2.hasDerivWithinAt)
          (fun r hr => (hsub r (hss (Ico_subset_Icc_self hr)).1).2) heq
        exact h ⟨hts, le_rfl⟩
      · have hss : Icc s (t : ℝ) ⊆ ball (t : ℝ) r ∩ I :=
          ((convex_ball _ _).inter (convex_Icc _ _)).ordConnected.out
            hs ⟨mem_ball_self hr, t.property⟩
        have h := ODE_solution_unique_of_mem_Icc_left (v := fun s x => F (s, x))
          (s := W) (fun s _ => hwL s)
          (huc.mono (hss.trans inter_subset_right))
          (fun r hr => (hu r (hss (Ioc_subset_Icc_self hr)).2).2.hasDerivWithinAt)
          (fun r hr => (hsub r (hss (Ioc_subset_Icc_self hr)).1).1)
          (hvc.mono (hss.trans inter_subset_right))
          (fun r hr => (hv r (hss (Ioc_subset_Icc_self hr)).2).2.hasDerivWithinAt)
          (fun r hr => (hsub r (hss (Ioc_subset_Icc_self hr)).1).2) heq
        exact h ⟨le_rfl, hst⟩
    have htball : t ∈ (Subtype.val : I → ℝ) ⁻¹' ball (t : ℝ) r := mem_ball_self hr
    exact mem_of_superset ((isOpen_ball.preimage continuous_subtypeVal).mem_nhds htball)
      (fun s hs => hball s ⟨hs, s.property⟩)
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (convex_Icc a b).isPreconnected
  have hI : (univ : Set I) ⊆ A :=
    isPreconnected_univ.subset_isClopen ⟨hcl, hopen⟩ ⟨⟨a, le_rfl, hab⟩, mem_univ _, h₀⟩
  intro t ht
  exact hI (mem_univ (⟨t, ht⟩ : I))

/-- Finite-cutoff solutions with the same trace agree wherever both
trajectories stay in the positive tube. -/
theorem eqOn_finiteAcousticNonlinear (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {a b : ℝ} (hab : a ≤ b) {u v : ℝ → shiftedAcousticTrial N}
    (hu : ∀ t ∈ Icc a b, (t, u t) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background ∧
      HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background (t, u t)) t)
    (hv : ∀ t ∈ Icc a b, (t, v t) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background ∧
      HasDerivAt v (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background (t, v t)) t)
    (h₀ : u a = v a) : EqOn u v (Icc a b) :=
  eqOn_trial_field _ (fun _ hq =>
    (contDiffAt_finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω hb hq).of_le (by simp))
      hab hu hv h₀

private theorem exists_maximal_trial_field
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {F : ℝ × E → E}
    (hF : ∀ q ∈ U, ContDiffAt ℝ 1 F q) {a : ℝ} {u₀ : E} (ha : (a, u₀) ∈ U) :
    ∃ u : ℝ → E, u a = u₀ ∧
      ((∀ t ∈ Ici a, (t, u t) ∈ U ∧ HasDerivAt u (F (t, u t)) t) ∨
      ∃ b > a, (∀ t ∈ Ico a b, (t, u t) ∈ U ∧ HasDerivAt u (F (t, u t)) t) ∧
        ∀ c > b, ¬ ∃ v : ℝ → E, v a = u₀ ∧
          ∀ t ∈ Icc a c, (t, v t) ∈ U ∧ HasDerivAt v (F (t, v t)) t) := by
  classical
  let T : Set ℝ := {b | a < b ∧ ∃ v : ℝ → E, v a = u₀ ∧
    ∀ t ∈ Icc a b, (t, v t) ∈ U ∧ HasDerivAt v (F (t, v t)) t}
  obtain ⟨v₀, hv₀, r, hr, hsol⟩ := exists_hasDerivAt_trial_field hU ha (hF _ ha)
  let b₀ := a + r / 2
  have hab₀ : a < b₀ := by dsimp [b₀]; linarith
  have hb₀ : b₀ ∈ T := ⟨hab₀, v₀, hv₀, fun t ht =>
    hsol t ⟨by linarith [ht.1], by dsimp [b₀] at ht; linarith [ht.2]⟩⟩
  let g (t : ℝ) := if h : ∃ b ∈ T, t < b then h.choose_spec.1.2.choose t else 0
  let u (t : ℝ) := if t < a then v₀ t else g t
  have hpatch {b : ℝ} (hb : b ∈ T) {v : ℝ → E} (hv : v a = u₀)
      (hs : ∀ t ∈ Icc a b, (t, v t) ∈ U ∧ HasDerivAt v (F (t, v t)) t) :
      EqOn u v (Ico a b) := by
    intro t ht
    have he : ∃ b ∈ T, t < b := ⟨b, hb, ht.2⟩
    rw [show u t = g t from ite_eq_right (not_lt.mpr ht.1)]
    dsimp only [g]
    rw [dite_eq_left he]
    let d := he.choose
    have hd : d ∈ T := he.choose_spec.1
    let w := hd.2.choose
    have hwa : w a = u₀ := hd.2.choose_spec.1
    have hws := hd.2.choose_spec.2
    have ht' : t ∈ Icc a (min b d) := ⟨ht.1, le_min ht.2.le he.choose_spec.2.le⟩
    exact eqOn_trial_field U hF (ht'.1.trans ht'.2)
      (fun s hs' => hws s ⟨hs'.1, hs'.2.trans (min_le_right b d)⟩)
      (fun s hs' => hs s ⟨hs'.1, hs'.2.trans (min_le_left b d)⟩)
      (hwa.trans hv.symm) ht'
  have hseed' : EqOn u v₀ (Ico a b₀) :=
    hpatch hb₀ hv₀ (fun t ht => hsol t ⟨by linarith [ht.1], by dsimp [b₀] at ht; linarith [ht.2]⟩)
  have hinit : u a = u₀ := (hseed' ⟨le_rfl, hab₀⟩).trans hv₀
  have hu (t : ℝ) (ht : a ≤ t) (he : ∃ b ∈ T, t < b) :
      (t, u t) ∈ U ∧ HasDerivAt u (F (t, u t)) t := by
    by_cases hta : t = a
    · subst t
      have heq : u =ᶠ[𝓝 a] v₀ := by
        filter_upwards [Iio_mem_nhds hab₀] with s hs
        by_cases hsa : s < a
        · exact ite_eq_left hsa
        · exact hseed' ⟨le_of_not_gt hsa, hs⟩
      have ha' : a ∈ Ioo (a - r) (a + r) := ⟨by linarith, by linarith⟩
      exact ⟨by rw [heq.eq_of_nhds]; exact (hsol a ha').1,
        by rw [heq.eq_of_nhds]; exact (hsol a ha').2.congr_of_eventuallyEq heq⟩
    · obtain ⟨b, hb, htb⟩ := he
      let v := hb.2.choose
      have hv := hb.2.choose_spec
      have h := hpatch hb hv.1 hv.2
      have heq : u =ᶠ[𝓝 t] v := by
        filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht (Ne.symm hta)) htb] with s hs
        exact h ⟨hs.1.le, hs.2⟩
      have ht' : t ∈ Icc a b := ⟨ht, htb.le⟩
      exact ⟨by rw [heq.eq_of_nhds]; exact (hv.2 t ht').1,
        by rw [heq.eq_of_nhds]; exact (hv.2 t ht').2.congr_of_eventuallyEq heq⟩
  refine ⟨u, hinit, ?_⟩
  by_cases hT : BddAbove T
  · have hb : a < sSup T := hab₀.trans_le (le_csSup hT hb₀)
    refine Or.inr ⟨sSup T, hb, fun t ht => hu t ht.1 ?_, fun c hc hv => ?_⟩
    · exact (lt_csSup_iff hT ⟨b₀, hb₀⟩).mp ht.2
    · exact (not_lt_of_ge (le_csSup hT (show c ∈ T from ⟨hb.trans hc, hv⟩))) hc
  · exact Or.inl fun t ht => hu t ht ((not_bddAbove_iff.mp hT) t)

/-- A projected nonlinear solution at fixed cutoff either exists for every
forward time in its tube or has a finite maximal endpoint. In the latter
case its graph cannot be contained in any compact subset of the tube. -/
theorem exists_maximal_finiteAcousticNonlinear (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {a : ℝ} (v₀ : H)
    (ha : (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) ∈
      finiteAcousticPositiveTube N mode hε α ℓ δ γ background) :
    let V := shiftedAcousticTrial N
    let U := finiteAcousticPositiveTube N mode hε α ℓ δ γ background
    let F := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background
    let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background
    let Sol (u : ℝ → V) (t : ℝ) := (t, u t) ∈ U ∧ HasDerivAt u (F (t, u t)) t ∧
      FiniteAcousticProjectedEquation N J Ω (C (t, u t)) (u t) (F (t, u t))
    ∃ u : ℝ → V, u a = V.orthogonalProjectionOnto v₀ ∧
      ((∀ t ∈ Ici a, Sol u t) ∨ ∃ b > a, (∀ t ∈ Ico a b, Sol u t) ∧
        (∀ c > b, ¬ ∃ v : ℝ → V, v a = V.orthogonalProjectionOnto v₀ ∧
          ∀ t ∈ Icc a c, Sol v t) ∧
        ∀ K ⊆ U, IsCompact K → ∃ t ∈ Ico a b, (t, u t) ∉ K) := by
  intro V U F C Sol
  have hU := isOpen_finiteAcousticPositiveTube N mode hε α ℓ δ γ hb
  have hF : ∀ q ∈ U, ContDiffAt ℝ 1 F q := fun q hq =>
    (contDiffAt_finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω hb hq).of_le (by simp)
  obtain ⟨u, hu, hglob | ⟨b, hab, hloc, hmax⟩⟩ := exists_maximal_trial_field hU hF ha
  · exact ⟨u, hu, Or.inl fun t ht => ⟨(hglob t ht).1, (hglob t ht).2,
      finiteAcousticNonlinearField_projected N mode hε α ℓ δ γ J Ω (hglob t ht).1⟩⟩
  · refine ⟨u, hu, Or.inr ⟨b, hab, fun t ht => ⟨(hloc t ht).1, (hloc t ht).2,
        finiteAcousticNonlinearField_projected N mode hε α ℓ δ γ J Ω (hloc t ht).1⟩, ?_, ?_⟩⟩
    · rintro c hc ⟨v, hv, h⟩
      exact hmax c hc ⟨v, hv, fun t ht => ⟨(h t ht).1, (h t ht).2.1⟩⟩
    · intro K hKU hK
      by_contra! hcon
      obtain ⟨c, hc, v, heq, hv⟩ := exists_extend_trial_field_of_isCompact hU hK hKU hF
        hab hcon (fun t ht => (hloc t ht).2)
      exact hmax c hc ⟨v, (heq ⟨le_rfl, hab⟩).trans hu, hv⟩

/-- The inverse compressed mass is smooth in joint time and state on the
positive tube, as an operator on the entire trial space. -/
theorem contDiffAt_finiteAcousticNonlinearInvertedMass (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {q : ℝ × shiftedAcousticTrial N}
    (hq : q ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background) :
    ContDiffAt ℝ ∞ (fun p =>
      Ring.inverse (acousticTrialCompressedMass N
        (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background p))) q := by
  let V := shiftedAcousticTrial N
  let M (p : ℝ × V) := acousticTrialCompressedMass N
    (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ background p)
  obtain ⟨w, hw⟩ := finiteAcousticPositiveTube_mass_unit N mode hε α ℓ δ γ hq
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : (V →L[ℝ] V) → _) (M q) := by
    change (w : V →L[ℝ] V) = M q at hw
    rw [← hw]
    exact contDiffAt_ringInverse ℝ (R := V →L[ℝ] V) w
  exact hi.comp q ((contDiff_acousticTrialCompressedMass N).contDiffAt.comp q
    (contDiffAt_finiteAcousticTrialCoefficients N mode hε α ℓ δ γ hb hq.1))

/-- Every actual Galerkin trajectory in the positive tube is smooth up to
both endpoints of any closed interval where it solves the projected IVP. -/
theorem contDiffOn_finiteAcousticNonlinear_trajectory (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {a b : ℝ} (hab : a < b) {u : ℝ → shiftedAcousticTrial N}
    (hu : ∀ t ∈ Icc a b, (t, u t) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ background ∧
      HasDerivWithinAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background (t, u t))
        (Icc a b) t) :
    ContDiffOn ℝ ∞ u (Icc a b) := by
  let F := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω background
  have hdiff : DifferentiableOn ℝ u (Icc a b) := fun t ht => (hu t ht).2.differentiableWithinAt
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ k hk =>
    have hF : ContDiffOn ℝ (k : ℕ∞ω) (fun t => F (t, u t)) (Icc a b) := by
      intro t ht
      have hf : ContDiffAt ℝ (k : ℕ∞ω) F (t, u t) :=
        (contDiffAt_finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω hb (hu t ht).1).of_le
          (by simp)
      exact hf.comp_contDiffWithinAt (f := fun s => (s, u s)) t
        (contDiffWithinAt_id.prodMk (hk t ht))
    have hd : ContDiffOn ℝ (k : ℕ∞ω) (derivWithin u (Icc a b)) (Icc a b) :=
      hF.congr fun t ht => (hu t ht).2.derivWithin (uniqueDiffOn_Icc hab t ht)
    simpa only [Nat.cast_succ] using
      (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).2 ⟨hdiff, by simp, hd⟩

end NLW
