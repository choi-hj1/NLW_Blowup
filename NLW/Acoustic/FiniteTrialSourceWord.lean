module

public import NLW.Acoustic.FiniteTrialCoefficientJets
import NLW.Acoustic.FiniteTrialMultiplierDeriv
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation

/-! # Strong tangential words of continuous acoustic sources -/

public section

namespace NLW

open Filter MeasureTheory
open scoped ENNReal NNReal

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "μ" => outerTransverseMeasure
local notation "H" => L2Array (Fin 6) μ

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem source_array_component (g : C(X, Fin 6 → ℝ)) (i : Fin 6) :
    shiftedAcousticArrayToL2 g i =
      ContinuousMap.toLp 2 μ ℝ ((ContinuousLinearMap.proj i).compLeftContinuous ℝ X g) := rfl

/-- Pointwise differentiation along a tangential flow with a continuous
derivative field gives the strong derivative in the acoustic section space. -/
theorem hasShiftedAcousticTangentialDeriv_arrayToL2_of_pointwise
    (J : ℝ) (j : L) (f g : C(X, Fin 6 → ℝ))
    (hd : ∀ x, HasDerivAt (fun s => f (finiteTrialFlow J j s x)) (g x) 0) :
    HasShiftedAcousticTangentialDeriv J j (shiftedAcousticArrayToL2 f)
      (shiftedAcousticArrayToL2 g) := by
  -- Evaluate the transported matrix on a pullback-invariant coordinate vector.
  let R : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → Fin 6 → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i
  let A (u : C(X, Fin 6 → ℝ)) := R.compLeftContinuous ℝ X u
  let e : Fin 6 → ℝ := fun k => if k = 0 then 1 else 0
  let v : H := shiftedAcousticArrayToL2 (ContinuousMap.const X e)
  have hv (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) :
      shiftedAcousticPullback θ Q v = v := by
    apply PiLp.ext
    intro i
    change torusSpherePullback θ Q (shiftedAcousticArrayToL2 (ContinuousMap.const X e) i) = _
    rw [source_array_component]
    change torusSpherePullback θ Q (ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const X (e i))) =
      ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const X (e i))
    rw [torusSpherePullback_toLp, ContinuousMap.const_comp]
  have hact (u : C(X, Fin 6 → ℝ)) :
      continuousMatrixMultiplier (ν := μ) (A u) v = shiftedAcousticArrayToL2 u := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    have hconst : ∀ᵐ x ∂μ, ∀ k, v k x = e k := by
      apply eventually_all.mpr
      intro k
      change ∀ᵐ x ∂μ, shiftedAcousticArrayToL2 (ContinuousMap.const X e) k x = e k
      rw [source_array_component]
      exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X (e k))
    rw [source_array_component]
    filter_upwards [continuous_matrix_multiplier_ae (A u) v, hconst,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
        ((ContinuousLinearMap.proj i).compLeftContinuous ℝ X u)] with x ha he hu
    rw [ha i, hu]
    change ∑ k, u x i * v k x = u x i
    simp only [he, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨a, _, ha, hatrans⟩ :=
    hasShiftedCoefficientDeriv_continuous_matrix_multiplier J j (A f) (A g)
      (fun x => R.hasFDerivAt.comp_hasDerivAt 0 (hd x))
  have h := (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt 0 ha
  change HasDerivAt (fun s => a s v) (continuousMatrixMultiplier (A g) v) 0 at h
  rw [hact] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hatrans v] with s hs
  change shiftedAcousticPullback (shiftedAcousticTangentialPhase j s)
    (shiftedAcousticTangentialRotation J j s) (continuousMatrixMultiplier (A f) v) =
      a s (shiftedAcousticPullback (shiftedAcousticTangentialPhase j s)
        (shiftedAcousticTangentialRotation J j s) v) at hs
  rwa [hact, hv] at hs

/-- Continuous finite trial words through order `m` represent the strong
tangential words of the array whenever the pointwise flow derivatives exist. -/
theorem hasShiftedAcousticTangentialWord_arrayToL2_finiteTrialWord
    (J : ℝ) (m : ℕ) (f : C(X, Fin 6 → ℝ))
    (hc : ∀ w : List L, w.length ≤ m → Continuous (finiteTrialWord J w f))
    (hd : ∀ (w : List L) (j : L) (x : X), w.length < m →
      DifferentiableAt ℝ (fun s => finiteTrialWord J w f (finiteTrialFlow J j s x)) 0)
    (w : List L) (hw : w.length ≤ m) :
    HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 f)
      (shiftedAcousticArrayToL2 ⟨finiteTrialWord J w f, hc w hw⟩) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hlt : w.length < m := Nat.lt_of_succ_le hw
    exact ⟨_, ih hlt.le, hasShiftedAcousticTangentialDeriv_arrayToL2_of_pointwise J j _ _
      (fun x => (hd w j x hlt).hasDerivAt)⟩

/-- The trial generators applied to a projected section compute the projection
of its strong word derivative. -/
theorem shifted_trial_word_projection {J : ℝ} {w : List L} {x y : H}
    (h : HasShiftedAcousticTangentialWord J w x y) (N : ℕ) :
    (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w
      ((shiftedAcousticTrial N).orthogonalProjectionOnto x) : H) =
        (shiftedAcousticTrial N).starProjection y := by
  induction w generalizing y with
  | nil =>
    change x = y at h
    subst y
    rfl
  | cons j w ih =>
    obtain ⟨z, hz, hj⟩ := h
    have he : graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w
        ((shiftedAcousticTrial N).orthogonalProjectionOnto x) =
          (shiftedAcousticTrial N).orthogonalProjectionOnto z := Subtype.ext (ih hz)
    simp only [graphTangentialWord, ContinuousLinearMap.comp_apply, he]
    exact shifted_trial_deriv_projection hj N

/-- An `L²` bound for the pointwise maximum norm gives a Hilbert section
bound, with the factor for converting six components to the Euclidean norm. -/
theorem norm_shiftedAcousticArrayToL2_le_of_eLpNorm_le (f : C(X, Fin 6 → ℝ)) (B : ℝ≥0)
    (hB : eLpNorm f 2 μ ≤ (B : ℝ≥0∞)) :
    ‖shiftedAcousticArrayToL2 f‖ ≤ Real.sqrt 6 * (B : ℝ) := by
  have hi (i : Fin 6) : ‖shiftedAcousticArrayToL2 f i‖ ≤ (B : ℝ) := by
    let g : C(X, ℝ) := (ContinuousLinearMap.proj i).compLeftContinuous ℝ X f
    have hg : eLpNorm g 2 μ ≤ (B : ℝ≥0∞) :=
      (eLpNorm_mono g.continuous.aestronglyMeasurable fun x => norm_le_pi_norm (f x) i).trans hB
    rw [source_array_component, Lp.norm_def, eLpNorm_congr_ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g)]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hg
  rw [PiLp.norm_eq_of_L2]
  calc
    _ ≤ Real.sqrt (∑ _i : Fin 6, (B : ℝ) ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)
    _ = Real.sqrt 6 * (B : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_sq B.coe_nonneg]

/-- Uniform pointwise-array `L²` bounds through order `m` bound each
concrete projected source word independently of the Galerkin cutoff. -/
theorem norm_shifted_projected_finiteTrialSourceWord_le
    (J : ℝ) (m : ℕ) (f : C(X, Fin 6 → ℝ)) (B : ℝ≥0)
    (hc : ∀ w : List L, w.length ≤ m → Continuous (finiteTrialWord J w f))
    (hd : ∀ (w : List L) (j : L) (x : X), w.length < m →
      DifferentiableAt ℝ (fun s => finiteTrialWord J w f (finiteTrialFlow J j s x)) 0)
    (hB : ∀ w : List L, w.length ≤ m → eLpNorm (finiteTrialWord J w f) 2 μ ≤ (B : ℝ≥0∞))
    (N : ℕ) (w : List L) (hw : w.length ≤ m) :
    ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w
      ((shiftedAcousticTrial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 f))‖ ≤
        Real.sqrt 6 * (B : ℝ) :=
  (norm_shifted_projected_word_le_of_has_word
    (hasShiftedAcousticTangentialWord_arrayToL2_finiteTrialWord J m f hc hd w hw) N).trans
    (norm_shiftedAcousticArrayToL2_le_of_eLpNorm_le _ B (hB w hw))

end NLW
