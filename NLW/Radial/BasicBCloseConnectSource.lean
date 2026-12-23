module

public import NLW.Radial.BasicBCloseConnectActualClock
public import NLW.Radial.BasicBCloseFieldBase
public import NLW.Radial.JoinedCombinedError

import all NLW.Radial.JoinedPhysicalNormComparison
import all NLW.Radial.JoinedCombinedError
import all NLW.Radial.JoinedCoefficientProfiles
import all NLW.Radial.JoinedNativeBasic
import NLW.Radial.BasicBCloseEnergy
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical source norms in the coordinates of the basic estimate

Section 5.4, (5.40). The basic estimate uses the ball source along the normalized clock and the
shell source with the weight `√ρ`. Here an arbitrary square integrable physical ball source is
transported along the clock without change of its norm, and the weighted shell source is bounded by
the unweighted one. No smoothness of the sources is used, so the results apply to the sources of the
regularized perturbations.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- Section 5.2: change of the radial clock and translation of the phase for a nonnegative
measurable function. -/
theorem lintegral_joined_clock_phase_change {rc R : ℝ} {ξ A : ℝ → ℝ} {shift : ℝ → OuterTorus}
    (area : ℝ≥0) (hξ : Measurable ξ) (hA : Measurable A) (hA₀ : ∀ r, 0 ≤ A r)
    (hclock : ∀ r, HasDerivAt ξ (A r) r) (hinj : Injective ξ)
    (himg : ξ '' Ioc 0 rc = Ioc 0 R) (hs : Measurable shift) {f : ℝ × Z → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (A z.1) * f (ξ z.1, z.2.1 + shift z.1, z.2.2)
      ∂((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure))) =
    ∫⁻ z, f z ∂((volume.restrict (Ioc 0 R)).prod (area • outerTransverseMeasure)) := by
  let Φ := fun x : ℝ => ∫⁻ z, f (x, z) ∂(area • outerTransverseMeasure)
  have hK : Measurable (fun z : ℝ × Z => (ξ z.1, z.2.1 + shift z.1, z.2.2)) :=
    (hξ.comp measurable_fst).prodMk
      (((measurable_fst.comp measurable_snd).add (hs.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have hm : Measurable (fun z : ℝ × Z => ENNReal.ofReal (A z.1) *
      f (ξ z.1, z.2.1 + shift z.1, z.2.2)) :=
    (hA.comp measurable_fst).ennreal_ofReal.mul (hf.comp hK)
  have hslice (r : ℝ) : (∫⁻ z : Z, ENNReal.ofReal (A r) * f (ξ r, z.1 + shift r, z.2)
      ∂(area • outerTransverseMeasure)) = ENNReal.ofReal (A r) * Φ (ξ r) := by
    have htr : MeasurePreserving (fun z : Z => (z.1 + shift r, z.2))
        outerTransverseMeasure outerTransverseMeasure :=
      ((measurePreserving_add_right (volume : Measure UnitAddCircle) (shift r).1).prod
        (measurePreserving_add_right (volume : Measure UnitAddCircle) (shift r).2)).prod
        (MeasurePreserving.id sphereProb)
    have hfr : Measurable (fun z : Z => f (ξ r, z)) := hf.comp measurable_prodMk_left
    have h := htr.lintegral_comp hfr
    have hfm : Measurable (fun z : Z => f (ξ r, z.1 + shift r, z.2)) := hfr.comp htr.measurable
    dsimp only [Φ]
    rw [lintegral_const_mul _ hfm, lintegral_smul_measure,
      lintegral_smul_measure]
    exact congrArg (fun x => ENNReal.ofReal (A r) * (area • x)) h
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hf.aemeasurable]
  simp only [hslice]
  change _ = ∫⁻ x in Ioc 0 R, Φ x
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
    (fun r _ => (hclock r).hasDerivWithinAt) hinj.injOn Φ]
  exact lintegral_congr fun r => by rw [abs_of_nonneg (hA₀ r)]

/-- The angular area normalization of the ball density. -/
private theorem ballForcing_area_identity {S : ℝ} (hS : S ≠ 0) (s k : ℝ) :
    (volume : Measure Space).toSphere univ * ENNReal.ofReal (s ^ 2) * ENNReal.ofReal k =
      (joinedAngularArea S : ℝ≥0∞) * ENNReal.ofReal (s ^ 2 / S ^ 2 * k) := by
  have harea : ((joinedAngularArea S : ℝ≥0) : ℝ≥0∞) =
      (volume : Measure Space).toSphere univ * ENNReal.ofReal (S ^ 2) := by
    rw [joinedAngularArea, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _)]
    rfl
  have h : s ^ 2 * k = S ^ 2 * (s ^ 2 / S ^ 2 * k) := by field_simp
  rw [harea, mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg s),
    ← ENNReal.ofReal_mul (sq_nonneg S), h]

private theorem lintegral_ballForcing_eq_base {R : ℝ} {k : ℝ × Z → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ z, k (z.1.1, z.1.2, z.2) ∂ballForcingMeasure R 1) =
      ∫⁻ z : BallForcingDomain R, (volume : Measure Space).toSphere univ *
        ENNReal.ofReal (Real.sinh z.1.1 ^ 2) * k (z.1.1, z.1.2, z.2)
          ∂((((volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ)).prod
            outerTorusMeasure).prod sphereProb) := by
  have he : Measurable (fun z : BallForcingDomain R => ((z.1.1 : ℝ), z.1.2, z.2)) :=
    (joined_strip_embedding 0 R).measurable
  have hm : Measurable (fun z : BallForcingDomain R => (volume : Measure Space).toSphere univ *
      ENNReal.ofReal (Real.sinh z.1.1 ^ 2)) :=
    measurable_const.mul ((Real.measurable_sinh.comp
      (measurable_fst.comp he)).pow_const 2).ennreal_ofReal
  have hkm : Measurable (fun z : BallForcingDomain R => k (z.1.1, z.1.2, z.2)) := hk.comp he
  rw [ballForcingMeasure_eq_withDensity]
  simp only [one_apply, one_mul]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hkm]
  rfl

private theorem lintegral_strip_eq_base {R : ℝ} (area : ℝ≥0) {F : ℝ × Z → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ z, F z ∂((volume.restrict (Ioc 0 R)).prod (area • outerTransverseMeasure))) =
      ∫⁻ z : BallForcingDomain R, (area : ℝ≥0∞) * F (z.1.1, z.1.2, z.2)
        ∂((((volume : Measure ℝ).comap (Subtype.val : Icc 0 R → ℝ)).prod
          outerTorusMeasure).prod sphereProb) := by
  have hFe : Measurable (fun z : BallForcingDomain R => F (z.1.1, z.1.2, z.2)) :=
    hF.comp (joined_strip_embedding 0 R).measurable
  rw [Measure.prod_smul_right, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    lintegral_const_mul _ hFe]
  exact congrArg _ ((joined_strip_measure_preserving 0 R).lintegral_comp hF).symm

/-- The physical ball integral of a nonnegative function in strip coordinates. -/
private theorem lintegral_ballForcing_eq_strip {R S : ℝ} (hS : S ≠ 0) {k : ℝ × Z → ℝ}
    (hk : Measurable k) :
    (∫⁻ z, ENNReal.ofReal (k (z.1.1, z.1.2, z.2)) ∂ballForcingMeasure R 1) =
      ∫⁻ z, ENNReal.ofReal (Real.sinh z.1 ^ 2 / S ^ 2 * k z)
        ∂((volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  have hF : Measurable (fun z : ℝ × Z => ENNReal.ofReal (Real.sinh z.1 ^ 2 / S ^ 2 * k z)) :=
    ((((Real.measurable_sinh.comp measurable_fst).pow_const 2).div_const _).mul hk).ennreal_ofReal
  rw [lintegral_ballForcing_eq_base hk.ennreal_ofReal, lintegral_strip_eq_base _ hF]
  exact lintegral_congr fun z => ballForcing_area_identity hS _ _

/-- Section 5.2: the physical ball function `T`, transported along the normalized clock with the
phase displacement of the conjugation. -/
@[expose] noncomputable def ballClockSource (α ε rc : ℝ) (Ω : ℝ × ℝ) (v ξ : ℝ → ℝ)
    (T : ℝ × Z → ℝ) (z : ℝ × Z) : ℝ :=
  T (ξ z.1, z.2.1 + outerPhaseShift (ballPhysicalTorusVelocity Ω ε)
    (-radialConjugationShift α rc (v ∘ ξ) z.1), z.2.2)

private theorem measurable_clock_shift {α ε rc : ℝ} {Ω : ℝ × ℝ} {v ξ : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hξ : ContDiff ℝ ∞ ξ) :
    Measurable (fun r => outerPhaseShift (ballPhysicalTorusVelocity Ω ε)
      (-radialConjugationShift α rc (v ∘ ξ) r)) := by
  have hH := (contDiff_radialConjugationShift (α := α) (rc := rc) (hv.comp hξ)).continuous.neg
  have h : Continuous (fun r => outerPhaseShift (ballPhysicalTorusVelocity Ω ε)
      (-radialConjugationShift α rc (v ∘ ξ) r)) := by
    unfold outerPhaseShift
    exact ((AddCircle.continuous_mk' 1).comp (continuous_const.mul hH)).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul hH))
  exact h.measurable

/-- Section 5.4, (5.40), the ball source: for the actual clock, an arbitrary square integrable
physical ball source `t` with measurable representative `T` is transported to a source along the
clock with the same norm. -/
theorem integral_ballClockSource {ε ℓ α a₀ Cρ rc R S : ℝ} {Ω : ℝ × ℝ} {v ξ q : ℝ → ℝ}
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hR : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hS : S ≠ 0)
    (t : Lp ℝ 2 (ballForcingMeasure R 1)) {T : ℝ × Z → ℝ} (hT : Measurable T)
    (ht : (fun z : BallForcingDomain R => T (z.1.1, z.1.2, z.2)) =ᵐ[ballForcingMeasure R 1] t) :
    let ν := (volume.restrict (Ioc 0 rc)).prod (joinedAngularArea S • outerTransverseMeasure)
    let source := ballClockSource α ε rc Ω v ξ T
    let density := fun z : ℝ × Z => ballPhysicalDensity S 1 (ξ z.1) (radialA α (v (ξ z.1)))
    AEMeasurable source ν ∧ Integrable (fun z => density z * source z ^ 2) ν ∧
      (∫ z, density z * source z ^ 2 ∂ν) = ‖t‖ ^ 2 := by
  intro ν source density
  let A := fun r => radialA α (v (ξ r))
  have hA₀ (r : ℝ) : 0 ≤ A r := (H.coefficient (ξ r)).2.1.le
  have hAc : Continuous A := by
    have hd (x : ℝ) : 1 - v x ^ 2 ≠ 0 := (H.coefficient x).1.ne'
    have h : Continuous (fun x => radialA α (v x)) := by
      unfold radialA
      exact (continuous_const.sub (continuous_const.mul (hv.smooth.continuous.pow 2))).div
        (continuous_const.sub (hv.smooth.continuous.pow 2)) hd
    exact h.comp H.smooth.continuous
  have hshift := measurable_clock_shift (α := α) (ε := ε) (rc := rc) (Ω := Ω) hv.smooth H.smooth
  have hξm := H.smooth.continuous.measurable
  have hsm : Measurable source :=
    hT.comp ((hξm.comp measurable_fst).prodMk
      (((measurable_fst.comp measurable_snd).add (hshift.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))
  have hdm : Measurable density := by
    unfold density ballPhysicalDensity
    exact ((measurable_const.mul ((Real.measurable_sinh.comp
      (hξm.comp measurable_fst)).pow_const 2)).mul (hAc.measurable.comp measurable_fst)).div_const _
  have hnn (z : ℝ × Z) : 0 ≤ density z * source z ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_one (sq_nonneg _)) (hA₀ z.1))
      (sq_nonneg _)) (sq_nonneg _)
  have himg : ξ '' Ioc 0 rc = Ioc 0 R := by
    rw [hR, ← H.seam]
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨H.zero ▸ H.strictMono hr.1, H.strictMono.monotone hr.2⟩
    · intro y hy
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc H.time_pos.le
        H.smooth.continuous.continuousOn (show y ∈ Icc (ξ 0) (ξ rc) from
          ⟨by rw [H.zero]; exact hy.1.le, hy.2⟩)
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => ?_, hr.2⟩, rfl⟩
      rw [← h, H.zero] at hy
      exact lt_irrefl _ hy.1
  let F := fun z : ℝ × Z => ENNReal.ofReal (Real.sinh z.1 ^ 2 / S ^ 2 * T z ^ 2)
  have hF : Measurable F :=
    ((((Real.measurable_sinh.comp measurable_fst).pow_const 2).div_const _).mul
      (hT.pow_const 2)).ennreal_ofReal
  have hi : Integrable (fun z => t z ^ 2) (ballForcingMeasure R 1) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable t)).mp (Lp.memLp t)
  have hnorm : (∫ z, t z ^ 2 ∂ballForcingMeasure R 1) = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change t z ^ 2 = ⟪t z, t z⟫_ℝ
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hlint : (∫⁻ z, ENNReal.ofReal (density z * source z ^ 2) ∂ν) =
      ENNReal.ofReal (‖t‖ ^ 2) := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (A z.1) * F (ξ z.1, z.2.1 +
          outerPhaseShift (ballPhysicalTorusVelocity Ω ε)
            (-radialConjugationShift α rc (v ∘ ξ) z.1), z.2.2) ∂ν := by
        refine lintegral_congr fun z => ?_
        dsimp only [F]
        rw [← ENNReal.ofReal_mul (hA₀ z.1)]
        congr 1
        dsimp only [density, source, ballClockSource, ballPhysicalDensity, A]
        ring
      _ = ∫⁻ z, F z ∂((volume.restrict (Ioc 0 R)).prod
          (joinedAngularArea S • outerTransverseMeasure)) :=
        lintegral_joined_clock_phase_change _ hξm hAc.measurable hA₀ H.hasDerivAt
          H.strictMono.injective himg hshift hF
      _ = ∫⁻ z : BallForcingDomain R, ENNReal.ofReal (T (z.1.1, z.1.2, z.2) ^ 2)
          ∂ballForcingMeasure R 1 :=
        (lintegral_ballForcing_eq_strip hS (hT.pow_const 2)).symm
      _ = ∫⁻ z, ENNReal.ofReal (t z ^ 2) ∂ballForcingMeasure R 1 :=
        lintegral_congr_ae (ht.mono fun z hz => congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) hz)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => sq_nonneg _),
          hnorm]
  have hmeas : Measurable (fun z => density z * source z ^ 2) := hdm.mul (hsm.pow_const 2)
  refine ⟨hsm.aemeasurable, ?_, ?_⟩
  · refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Eventually.of_forall hnn)).mp ?_
    rw [hlint]
    exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable,
      hlint, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Every square integrable physical ball source has a measurable representative
on the full strip. -/
theorem exists_measurable_ball_representative {R : ℝ} (t : Lp ℝ 2 (ballForcingMeasure R 1)) :
    ∃ T : ℝ × Z → ℝ, Measurable T ∧
      ∀ z : BallForcingDomain R, T (z.1.1, z.1.2, z.2) = t z := by
  obtain ⟨T, hT, h⟩ := (joined_strip_embedding 0 R).exists_stronglyMeasurable_extend
    (Lp.stronglyMeasurable t) (fun _ => ⟨0⟩)
  exact ⟨T, hT.measurable, congrFun h⟩

private instance instFiniteShellIntervalBasicBConnectSource (a b : ℝ) :
    IsFiniteMeasure (shellIntervalMeasure a b) := by
  unfold shellIntervalMeasure
  infer_instance

private instance instSecondCountableTransverseBasicBConnectSource (S : ℝ) :
    SecondCountableTopology (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) :=
  have : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  secondCountableLp_compact _

/-- Section 5.4: the strip isometry reads back the slices of any representative of the shell source.
-/
theorem joinedShellForcingStripIsometry_ae {a b S : ℝ} (g : Lp ℝ 2 (shellForcingMeasure a b S 1))
    {k : ℝ × Z → ℝ} (hg : g =ᵐ[shellForcingMeasure a b S 1] fun z => k (z.1.1, z.1.2, z.2)) :
    ∀ᵐ r ∂shellIntervalMeasure a b, joinedShellForcingStripIsometry a b S g r
      =ᵐ[joinedAngularArea S • outerTransverseMeasure] fun z => k (r, z) := by
  let hm := measurePreserving_joined_shell_forcing_strip a b S
  let G := (joinedLpCurryEquiv (E := ℝ) (shellIntervalMeasure a b)
    (joinedAngularArea S • outerTransverseMeasure)).symm (joinedShellForcingStripIsometry a b S g)
  have hG : Lp.compMeasurePreservingₗᵢ ℝ _ hm G = g := by
    unfold G joinedShellForcingStripIsometry
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    exact LinearIsometryEquiv.apply_symm_apply (LinearIsometryEquiv.ofSurjective
      (Lp.compMeasurePreservingₗᵢ ℝ _ hm) _) g
  have hGk : G =ᵐ[(shellIntervalMeasure a b).prod
      (joinedAngularArea S • outerTransverseMeasure)] k := by
    have h₁ : (fun z : ShellForcingDomain a b => G ((z.1.1 : ℝ), z.1.2, z.2))
        =ᵐ[shellForcingMeasure a b S 1] fun z => k (z.1.1, z.1.2, z.2) := by
      have h₂ := (Lp.coeFn_compMeasurePreserving G hm).symm
      change _ =ᵐ[_] (Lp.compMeasurePreservingₗᵢ ℝ _ hm G : ShellForcingDomain a b → ℝ) at h₂
      rw [hG] at h₂
      exact h₂.trans hg
    have hlift (u : ℝ × Z → ℝ) (h : (fun z : ShellForcingDomain a b => u ((z.1.1 : ℝ), z.1.2, z.2))
        =ᵐ[shellForcingMeasure a b S 1] fun z => k (z.1.1, z.1.2, z.2)) :
        u =ᵐ[(shellIntervalMeasure a b).prod
          (joinedAngularArea S • outerTransverseMeasure)] k := by
      rw [← hm.map_eq]
      exact (joined_shell_strip_embedding a b).ae_map_iff.mpr h
    exact hlift G h₁
  have h := joinedLpCurry_ae _ _ G hGk
  have he : joinedLpCurryEquiv (E := ℝ) (shellIntervalMeasure a b)
      (joinedAngularArea S • outerTransverseMeasure) G =
        joinedShellForcingStripIsometry a b S g :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have he' : joinedLpCurryEquiv (E := ℝ) (shellIntervalMeasure a b)
      (joinedAngularArea S • outerTransverseMeasure) G =
        joinedLpCurry (shellIntervalMeasure a b)
          (joinedAngularArea S • outerTransverseMeasure) G := by
    unfold joinedLpCurryEquiv
    rfl
  rw [← he', he] at h
  exact h

/-- Section 5.4: the weight `√ρ` as a bounded operator on the shell space. -/
theorem exists_joinedOuterRhoWeight_mul (ε ℓ α a b S : ℝ) (N : ℕ) (ystar : UnitSphere) :
    ∃ M : JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S,
      ‖M‖ ≤ 1 ∧ ∀ u, ∀ᵐ r ∂shellIntervalMeasure a b,
        M u r =ᵐ[joinedAngularArea S • outerTransverseMeasure] fun z =>
          Real.sqrt (radialOuterRho ε ℓ α N ystar z.2) * u r z := by
  let bump : ContDiffBump ((a + b) / 2) := ⟨|b - a| + 1, |b - a| + 2, by positivity, by linarith⟩
  have hone (x : ℝ) (hx : x ∈ Ioc a b) : bump x = 1 := by
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |x - (a + b) / 2| ≤ |b - a| + 1
    have h := le_abs_self (b - a)
    have h₂ := abs_nonneg (b - a)
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, h, h₂]
  let w := joinedOuterRhoWeight ε ℓ α N ystar
  let p : ℝ → C(Z, ℝ) := fun x => bump x • w
  have hp : Continuous p := bump.continuous.smul continuous_const
  have hpc : HasCompactSupport p := bump.hasCompactSupport.smul_right
  refine ⟨joinedCoefficientMul a b S p hp hpc, ?_, fun u => ?_⟩
  · refine norm_joinedCoefficientMul_le_of_bound hp hpc zero_le_one fun x hx z => ?_
    change |bump x * Real.sqrt (radialOuterRho ε ℓ α N ystar z.2)| ≤ 1
    rw [hone x hx, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_one.mpr ?_
    unfold radialOuterRho ballInterfaceRho
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  · filter_upwards [joinedCoefficientMul_ae hp hpc u,
      (ae_restrict_mem measurableSet_Ioc : ∀ᵐ r ∂shellIntervalMeasure a b, r ∈ Ioc a b)] with r h hr
    refine h.trans (Eventually.of_forall fun z => ?_)
    change bump r * Real.sqrt (radialOuterRho ε ℓ α N ystar z.2) * u r z = _
    rw [hone r hr, one_mul]

end NLW
