module

public import NLW.Radial.JoinedPrincipalIdentification
public import NLW.Radial.JoinedCoefficientProfiles

import all NLW.Radial.JoinedCoefficientProfiles
import all NLW.Radial.JoinedNativeBasic

/-! # Realization of the native principal coefficient

Proposition 5.7, (5.7), (5.37) and (5.40). A real transverse coefficient `q`, acting on the native
shell by `joinedCoefficientMul`, is the compression of the phase family of multiplications by `q` on
the full-line physical shell. This realizes the operator `∂ₓP₁` in the form consumed by
`joined_basic_B_of_principal_identification`. For a profile `p` with `tsupport p ⊆ Ioc a b` the
translation derivative `hdP` is also proved, with `P' = joinedCoefficientMul (deriv p)`.

The comparison of the phase multiplier with `ε` times the chart sum of the
wave test multipliers (the content of the `hsmooth` budget) is not proved here.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace NLW

private local instance joinedPrincipalRealization_compactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private local instance joinedPrincipalRealization_secondCountable (S : ℝ) :
    SecondCountableTopology (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) :=
  secondCountableLp_compact _

local notation "Y" => OuterTorus × UnitSphere

section Profile

variable {q : ℝ → C(Y, ℝ)}

private theorem continuous_joinedPrincipalRealization_uncurry (hq : Continuous q) :
    Continuous (fun w : ℝ × Y => q w.1 w.2) :=
  hq.fst'.eval continuous_snd

private theorem hasCompactSupport_joinedPrincipalRealization_uncurry
    (hqc : HasCompactSupport q) : HasCompactSupport (fun w : ℝ × Y => q w.1 w.2) := by
  refine IsCompact.of_isClosed_subset (IsCompact.prod hqc (isCompact_univ (X := Y)))
    (isClosed_tsupport _) ?_
  refine closure_minimal (fun w hw => ⟨subset_tsupport q fun h => hw ?_, mem_univ _⟩)
    ((isClosed_tsupport q).prod isClosed_univ)
  change q w.1 w.2 = 0
  rw [h]
  rfl

/-- The coefficient at a fixed phase, on the physical sphere times the full line. -/
noncomputable def joinedPhaseProfile (q : ℝ → C(Y, ℝ)) (θ : OuterTorus)
    (z : UnitSphere × ℝ) : ℂ :=
  ((q z.2 (θ, z.1) : ℝ) : ℂ)

variable (S : ℝ)

private theorem memLp_joinedPhaseProfile (hq : Continuous q) (hqc : HasCompactSupport q)
    (θ : OuterTorus) :
    MemLp (joinedPhaseProfile q θ) ∞ ((physicalSphereArea S).prod (volume : Measure ℝ)) := by
  obtain ⟨C, hC⟩ := (continuous_joinedPrincipalRealization_uncurry hq).bounded_above_of_compact_support
    (hasCompactSupport_joinedPrincipalRealization_uncurry hqc)
  refine memLp_top_of_bound ?_ C (ae_of_all _ fun z => ?_)
  · exact (Complex.continuous_ofReal.comp ((continuous_joinedPrincipalRealization_uncurry hq).comp
      (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)))).aestronglyMeasurable
  · rw [joinedPhaseProfile, Complex.norm_real]
    exact hC (z.2, (θ, z.1))

/-- The phase profile as an essentially bounded function. -/
noncomputable def joinedPhaseProfileLp (q : ℝ → C(Y, ℝ)) (hq : Continuous q)
    (hqc : HasCompactSupport q) (θ : OuterTorus) :
    Lp ℂ ∞ ((physicalSphereArea S).prod (volume : Measure ℝ)) :=
  (memLp_joinedPhaseProfile S hq hqc θ).toLp _

private theorem continuous_joinedPhaseProfileLp (hq : Continuous q) (hqc : HasCompactSupport q) :
    Continuous (joinedPhaseProfileLp S q hq hqc) := by
  have hu := Metric.uniformContinuous_iff.mp
    ((hasCompactSupport_joinedPrincipalRealization_uncurry hqc).uniformContinuous_of_continuous
      (continuous_joinedPrincipalRealization_uncurry hq))
  refine Metric.continuous_iff.mpr fun θ₀ ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun θ hθ => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound_top (half_pos hε).le ?_) (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub (joinedPhaseProfileLp S q hq hqc θ) (joinedPhaseProfileLp S q hq hqc θ₀),
    (memLp_joinedPhaseProfile S hq hqc θ).coeFn_toLp,
    (memLp_joinedPhaseProfile S hq hqc θ₀).coeFn_toLp] with z h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, show joinedPhaseProfileLp S q hq hqc θ z = _ from h₂,
    show joinedPhaseProfileLp S q hq hqc θ₀ z = _ from h₃, joinedPhaseProfile, joinedPhaseProfile,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
  have hdist : dist ((z.2, (θ, z.1)) : ℝ × Y) (z.2, (θ₀, z.1)) = dist θ θ₀ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self]
    rw [max_eq_left dist_nonneg, max_eq_right dist_nonneg]
  exact (hd (a := (z.2, (θ, z.1))) (b := (z.2, (θ₀, z.1))) (hdist ▸ hθ)).le

/-- Proposition 5.7, (5.40): the phase family of multiplications by a real coefficient on the
full-line physical shell. -/
noncomputable def joinedPhaseShellMul (q : ℝ → C(Y, ℝ)) (hq : Continuous q)
    (hqc : HasCompactSupport q) :
    C(OuterTorus, Lp ℂ 2 ((physicalSphereArea S).prod (volume : Measure ℝ)) →L[ℂ]
      Lp ℂ 2 ((physicalSphereArea S).prod (volume : Measure ℝ))) :=
  ⟨fun θ => (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
      ((physicalSphereArea S).prod (volume : Measure ℝ)) ∞ 2 2 (joinedPhaseProfileLp S q hq hqc θ),
    (ContinuousLinearMap.continuous _).comp (continuous_joinedPhaseProfileLp S hq hqc)⟩

theorem joinedPhaseShellMul_ae (hq : Continuous q) (hqc : HasCompactSupport q) (θ : OuterTorus)
    (w : Lp ℂ 2 ((physicalSphereArea S).prod (volume : Measure ℝ))) :
    joinedPhaseShellMul S q hq hqc θ w =ᵐ[(physicalSphereArea S).prod (volume : Measure ℝ)]
      fun z => joinedPhaseProfile q θ z * w z := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2)
      (joinedPhaseProfileLp S q hq hqc θ) w,
    (memLp_joinedPhaseProfile S hq hqc θ).coeFn_toLp] with z hz hp
  change joinedPhaseShellMul S q hq hqc θ w z = joinedPhaseProfileLp S q hq hqc θ z • w z at hz
  rw [hz, show joinedPhaseProfileLp S q hq hqc θ z = _ from hp, smul_eq_mul]

end Profile

section Realization

variable {a b S : ℝ} {q : ℝ → C(Y, ℝ)}
local notation "μ" => joinedAngularArea S • outerTransverseMeasure
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

private theorem exists_measurable_joinedPrincipalRealization_rep (u : Hx) :
    ∃ f : ℝ × Y → ℝ, Measurable f ∧
      ∀ᵐ x ∂shellIntervalMeasure a b, u x =ᵐ[μ] fun z => f (x, z) := by
  let A := nativeShellCurry a b S
  let U := A.symm u
  refine ⟨U, (Lp.stronglyMeasurable U).measurable, ?_⟩
  have h := joinedLpCurry_ae (shellIntervalMeasure a b) μ U (Filter.EventuallyEq.rfl : U =ᵐ[_] U)
  change ∀ᵐ x ∂shellIntervalMeasure a b, A U x =ᵐ[μ] fun z => U (x, z) at h
  rwa [show A U = u from A.apply_symm_apply u] at h

/-- Proposition 5.7, (5.40): phase slicing intertwines the native coefficient with the phase family
of full-line multiplications. -/
theorem joinedNativePhaseSliceLine_joinedCoefficientMul (hq : Continuous q)
    (hqc : HasCompactSupport q) (u : Hx) :
    joinedNativePhaseSliceLine a b S (joinedCoefficientMul a b S q hq hqc u) =
      joinedActualWavePhaseLift (joinedPhaseShellMul S q hq hqc)
        (joinedNativePhaseSliceLine a b S u) := by
  obtain ⟨f, hf, hu⟩ := exists_measurable_joinedPrincipalRealization_rep u
  let g : ℝ × Y → ℝ := fun w => q w.1 w.2 * f w
  have hg : Measurable g := (continuous_joinedPrincipalRealization_uncurry hq).measurable.mul hf
  have hPu : ∀ᵐ x ∂shellIntervalMeasure a b,
      joinedCoefficientMul a b S q hq hqc u x =ᵐ[μ] fun z => g (x, z) := by
    filter_upwards [joinedCoefficientMul_ae hq hqc u, hu] with x h₁ h₂
    filter_upwards [h₁, h₂] with z e₁ e₂
    rw [e₁, e₂, smul_eq_mul]
  apply Lp.ext
  filter_upwards [joinedNativePhaseSliceLine_ae _ hg hPu, joinedNativePhaseSliceLine_ae u hf hu,
    joinedActualWavePhaseLift_ae (joinedPhaseShellMul S q hq hqc)
      (joinedNativePhaseSliceLine a b S u)] with θ h₁ h₂ h₃
  rw [h₃]
  apply Lp.ext
  filter_upwards [h₁, h₂, joinedPhaseShellMul_ae S hq hqc θ (joinedNativePhaseSliceLine a b S u θ)]
    with z e₁ e₂ e₃
  rw [e₁, e₃, e₂]
  by_cases hz : z ∈ (univ : Set UnitSphere) ×ˢ Icc a b
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    simp only [g, joinedPhaseProfile, Complex.ofReal_mul]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

private theorem re_inner_joinedNativePhaseSliceLine (x y : Hx) :
    (⟪joinedNativePhaseSliceLine a b S x, joinedNativePhaseSliceLine a b S y⟫_ℂ).re =
      ⟪x, y⟫_ℝ := by
  let P := joinedNativePhaseSliceLine a b S
  have h := re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (𝕜 := ℂ) (P x) (P y)
  rw [← map_add, P.norm_map, P.norm_map, P.norm_map] at h
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  exact h

/-- (5.7), realization: the native coefficient is the compression of the phase family of full-line
multiplications by `q`. -/
theorem joinedCoefficientMul_eq_joinedActualWaveCompression (hq : Continuous q)
    (hqc : HasCompactSupport q) :
    joinedCoefficientMul a b S q hq hqc =
      joinedActualWaveCompression (a := a) (b := b) (joinedPhaseShellMul S q hq hqc) := by
  ext u : 1
  apply ext_inner_right ℝ
  intro v
  rw [inner_joinedActualWaveCompression, ← joinedNativePhaseSliceLine_joinedCoefficientMul]
  exact (re_inner_joinedNativePhaseSliceLine _ v).symm

/-- The native coefficient is symmetric (the inputs `hP`, `hP'`). -/
theorem inner_joinedCoefficientMul_comm (hq : Continuous q) (hqc : HasCompactSupport q)
    (u v : Hx) :
    ⟪joinedCoefficientMul a b S q hq hqc u, v⟫_ℝ = ⟪u, joinedCoefficientMul a b S q hq hqc v⟫_ℝ :=
  inner_joinedNativeFibreMul measurableSet_Ioc _ _
    (fun x _ u v => inner_joinedNativeTransverseMul μ (ContinuousMap.toLp ∞ μ ℝ (q x)) u v) u v

/-- Section 5.4, (5.37): the translation derivative `hdP` of
`joined_basic_B_of_principal_identification` for an interior coefficient, with `P' =
joinedCoefficientMul (deriv p)`. -/
theorem hasDerivAt_joinedCoefficientMul_translate {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p)
    (hpc : HasCompactSupport p) (hps : tsupport p ⊆ Ioc a b) :
    let E := (shellZeroExtend (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
        (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
    let R := LpToLpRestrictCLM ℝ _ ℝ (volume : Measure ℝ) 2 (Ioc a b)
    HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
      ((E.comp ((joinedCoefficientMul a b S p hp.continuous hpc).comp R)).comp
        (shellLineTranslate (-t)).toContinuousLinearMap))
      (E.comp ((joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num))
        hpc.deriv).comp R)) 0 := by
  intro E R
  let A := joinedCoefficientSliceMul S
  have hdp : deriv (A ∘ p) = A ∘ deriv p := by
    funext x
    exact (A.hasFDerivAt.comp_hasDerivAt x ((hp.differentiable (by norm_num)) x).hasDerivAt).deriv
  have h₁ : ContDiff ℝ 1 (A ∘ p) := A.contDiff.comp (hp.of_le (by norm_num))
  have h₂ : ContDiff ℝ 1 (deriv (A ∘ p)) := by
    rw [hdp]
    exact A.contDiff.comp (hp.deriv' (n := 1))
  have h := hasDerivAt_joinedNativeFibreMul_translate (s := Ioc a b) measurableSet_Ioc h₁ h₂
    (hpc.comp_left A.map_zero) ((tsupport_comp_subset A.map_zero p).trans hps)
  simp only [hdp] at h
  exact h

local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)

/-- Proposition 5.7, (5.37) with (5.7): the radial premise of
`joined_basic_B_of_principal_identification` for an actual interior coefficient `P =
joinedCoefficientMul p`, `P' = joinedCoefficientMul (deriv p)`. The inputs `hP`, `hP'`, `hdP`, the
realization of `P'` and `hchart` (with `Dp = ε W`, `r₁ = 0`) are proved; the remaining hypothesis
`hM` is the phasewise comparison of the multiplication by `deriv p` with `ε` times the chart sum of
`W`, i.e. the `hsmooth` budget for `Esm = M - chart(ε W)`. -/
theorem abs_inner_joinedCoefficientMul_radial_sub_chartCompression_le {ι : Type*}
    (I : Finset ι) (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (W : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2)) {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p)
    (hpc : HasCompactSupport p) (hps : tsupport p ⊆ Ioc a b) {τ ε r₂ : ℝ} (hτ : τ ≠ 0)
    (he : 0 ≤ ε) (hr₂ : 0 ≤ r₂) {j m : ℕ} (hj : j ≤ m) (U : Hx) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let P := joinedCoefficientMul a b S p hp.continuous hpc
    let P' := joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
    let M := joinedPhaseShellMul S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
    let Dp := fun i => (ε : ℂ) • W i
    (∀ θ, ‖M θ - joinedActualWaveChartFamily I B Dp θ‖ ≤ ε * r₂) →
    |⟪joinedShellAverageDeriv a b S τ (P (joinedShellAverage a b S τ U)) +
        (j : ℝ) • joinedSmoothedDefect (joinedShellAverage a b S τ) P' U, U⟫_ℝ -
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier (joinedShellAverage a b S τ)
        (joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)) U,
          U⟫_ℝ| ≤
      ε * (((m : ℝ) + 1 / 2) * r₂) * ‖U‖ ^ 2 := by
  intro B P P' M Dp hM
  have hreal : P' = joinedActualWaveCompression (a := a) (b := b)
      (joinedActualWaveChartFamily I B Dp + (M - joinedActualWaveChartFamily I B Dp)) := by
    rw [add_sub_cancel]
    exact joinedCoefficientMul_eq_joinedActualWaveCompression _ _
  have h := abs_inner_joinedPrincipal_radial_sub_chartCompression_le I hS y χ hχ hχb hk Dp W
    (M - joinedActualWaveChartFamily I B Dp) hτ P P' (inner_joinedCoefficientMul_comm _ _)
    (inner_joinedCoefficientMul_comm _ _) (hasDerivAt_joinedCoefficientMul_translate hp hpc hps)
    he le_rfl hr₂ hj (fun θ i _ => by
      rw [smul_apply, sub_self, norm_zero, mul_zero]) hM U hreal
  simpa only [zero_add] using h

end Realization

end NLW
