module

public import NLW.Acoustic.SeedModalPhysicalSolve
public import NLW.Radial.JoinedLocalCoercivity

import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedFullDomainLoads
import all NLW.Radial.JoinedNativeBasic
import all NLW.Radial.JoinedPhysicalNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Physical weak tests and seam cancellation for the radial seed

Section 5.6. The ball value slot contains the square root of the polar density. The test map divides
out this factor while changing to the physical source measure. The shell test comes from the value
slot under the Fubini isometry. The matched conormal cancels the interface correction against every
smooth compatible seam value.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Interval Topology

namespace NLW

private theorem seedRadialWeak_div_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {d : X → ℝ} (hn : ∀ᵐ x ∂μ, d x ≠ 0)
    (u : Lp ℝ 2 μ) :
    (fun x => (ENNReal.ofReal (d x ^ 2)).toReal • ‖u x / d x‖ ^ 2) =ᵐ[μ]
      fun x => ‖u x‖ ^ 2 := by
  filter_upwards [hn] with x hx
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Real.norm_eq_abs, sq_abs]
  field_simp [hx]

private theorem seedRadialWeak_div_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {d : X → ℝ} (hd : Measurable d) (hn : ∀ᵐ x ∂μ, d x ≠ 0)
    (u : Lp ℝ 2 μ) :
    MemLp (fun x => u x / d x) 2 (μ.withDensity fun x => ENNReal.ofReal (d x ^ 2)) := by
  have hac := withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (d x ^ 2))
  have hm : Measurable (fun x => u x / d x) :=
    (Lp.stronglyMeasurable u).measurable.div hd
  apply (memLp_two_iff_integrable_sq_norm (hm.aestronglyMeasurable.mono_ac hac)).mpr
  apply (integrable_withDensity_iff_integrable_smul' (hd.pow_const 2).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp
    (Lp.memLp u)).congr (seedRadialWeak_div_sq hn u).symm

/-- Moving the square of a nonvanishing density factor into the measure
allows division by the factor as an isometry on `L²`. -/
noncomputable def seedRadialWeakDensityIsometry {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {d : X → ℝ} (hd : Measurable d) (hn : ∀ᵐ x ∂μ, d x ≠ 0) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 (μ.withDensity fun x => ENNReal.ofReal (d x ^ 2)) := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (d x ^ 2)
  have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  let T (u : Lp ℝ 2 μ) : Lp ℝ 2 ν := (seedRadialWeak_div_memLp hd hn u).toLp _
  have hT (u : Lp ℝ 2 μ) : T u =ᵐ[ν] fun x => u x / d x :=
    (seedRadialWeak_div_memLp hd hn u).coeFn_toLp
  refine { toFun := T, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro u w
    apply Lp.ext
    filter_upwards [hT (u + w), hT u, hT w, Lp.coeFn_add (T u) (T w),
      hac.ae_eq (Lp.coeFn_add u w)] with x hx hu hw hadd hsrc
    rw [hx, hadd, hsrc]
    change (u x + w x) / d x = T u x + T w x
    rw [hu, hw, add_div]
  · intro r u
    change T (r • u) = r • T u
    apply Lp.ext
    filter_upwards [hT (r • u), hT u, Lp.coeFn_smul r (T u),
      hac.ae_eq (Lp.coeFn_smul r u)] with x hx hu hs hsrc
    rw [hx, hs, hsrc]
    change (r * u x) / d x = r * T u x
    rw [hu, mul_div_assoc]
  · intro u
    change ‖T u‖ = ‖u‖
    rw [norm_two_eq_sqrt, norm_two_eq_sqrt u]
    apply congrArg Real.sqrt
    calc
      _ = ∫ x, ‖u x / d x‖ ^ 2 ∂ν :=
        integral_congr_ae ((hT u).mono fun x hx => by rw [hx])
      _ = _ := by
        rw [show ν = μ.withDensity (fun x => ENNReal.ofReal (d x ^ 2)) from rfl,
          integral_withDensity_eq_integral_toReal_smul (hd.pow_const 2).ennreal_ofReal
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (seedRadialWeak_div_sq hn u)

private noncomputable def seedRadialWeakBase (a b S : ℝ) :
    Measure (ShellForcingDomain a b) :=
  (joinedAngularArea S : ℝ≥0∞) •
    ((((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)).prod
      outerTorusMeasure).prod sphereProb)

private def seedRadialWeakStrip {a b : ℝ} (z : ShellForcingDomain a b) :
    ℝ × (OuterTorus × UnitSphere) :=
  (z.1.1, z.1.2, z.2)

private theorem seedRadialWeakStrip_measurePreserving (a b S : ℝ) :
    MeasurePreserving (seedRadialWeakStrip (a := a) (b := b)) (seedRadialWeakBase a b S)
      ((shellIntervalMeasure a b).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  have h := joined_strip_measure_preserving a b
  change MeasurePreserving (seedRadialWeakStrip (a := a) (b := b)) _ _ at h
  refine ⟨h.measurable, ?_⟩
  rw [seedRadialWeakBase, Measure.map_smul (joinedAngularArea S : ℝ≥0∞)
    h.measurable.aemeasurable, h.map_eq, shellIntervalMeasure, Measure.prod_smul_right]
  rfl

private theorem seedRadialWeak_area (S : ℝ) :
    (joinedAngularArea S : ℝ≥0∞) =
      (volume : Measure Space).toSphere univ * ENNReal.ofReal (S ^ 2) := by
  rw [joinedAngularArea, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  rfl

private theorem seedRadialWeak_shellMeasure (a b S : ℝ) :
    shellForcingMeasure a b S 1 = seedRadialWeakBase a b S := by
  rw [shellForcingMeasure_eq_withDensity]
  simp only [one_apply, one_mul, withDensity_const,
    seedRadialWeakBase, seedRadialWeak_area]

private noncomputable def seedRadialWeakBallFactor (R S : ℝ) (z : BallForcingDomain R) : ℝ :=
  S⁻¹ * Real.sinh z.1.1

private theorem seedRadialWeakBallFactor_measurable (R S : ℝ) :
    Measurable (seedRadialWeakBallFactor R S) :=
  measurable_const.mul (Real.continuous_sinh.measurable.comp
    (measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)))

private theorem seedRadialWeak_ballMeasure {R S : ℝ} (hS : S ≠ 0) :
    ballForcingMeasure R 1 =
      (seedRadialWeakBase 0 R S).withDensity
        (fun z => ENNReal.ofReal (seedRadialWeakBallFactor R S z ^ 2)) := by
  rw [ballForcingMeasure_eq_withDensity, seedRadialWeakBase, withDensity_smul_measure,
    ← withDensity_smul _ ((seedRadialWeakBallFactor_measurable R S).pow_const 2).ennreal_ofReal]
  congr 1
  funext z
  simp only [one_apply, one_mul, Pi.smul_apply, smul_eq_mul,
    seedRadialWeak_area, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg S)]
  congr 2
  unfold seedRadialWeakBallFactor
  field_simp [hS]

private noncomputable def seedRadialWeakBallValues {R S : ℝ} (hS : S ≠ 0) :
    Lp ℝ 2 ((shellIntervalMeasure 0 R).prod (joinedAngularArea S • outerTransverseMeasure))
      →L[ℝ] Lp ℝ 2 (ballForcingMeasure R 1) := by
  let P := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    (seedRadialWeakStrip_measurePreserving 0 R S)
  have hn : ∀ᵐ z ∂seedRadialWeakBase 0 R S, seedRadialWeakBallFactor R S z ≠ 0 := by
    filter_upwards [(seedRadialWeakStrip_measurePreserving 0 R S).quasiMeasurePreserving.ae
      (joined_strip_ae_mem 0 R (joinedAngularArea S))] with z hz
    have hpos : 0 < (z.1.1 : ℝ) := hz.1
    exact mul_ne_zero (inv_ne_zero hS) (Real.sinh_pos_iff.mpr hpos).ne'
  rw [seedRadialWeak_ballMeasure hS]
  exact LinearIsometry.toContinuousLinearMap
    ((seedRadialWeakDensityIsometry (seedRadialWeakBallFactor_measurable R S) hn).comp P)

private noncomputable def seedRadialWeakShellValues (a b S : ℝ) :
    JoinedPhysicalShellScalarL2 a b S →L[ℝ] Lp ℝ 2 (shellForcingMeasure a b S 1) := by
  rw [seedRadialWeak_shellMeasure]
  exact ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    (seedRadialWeakStrip_measurePreserving a b S)).comp
      (nativeShellCurry a b S).symm.toLinearIsometry).toContinuousLinearMap

/-- Section 5.6. The physical test map uses the value slots of both domains. Its signs are those of
the negative strong loads in the full-domain Green form. -/
noncomputable def seedRadialWeakTest {R a b S ε : ℝ} (hS : S ≠ 0) :
    JoinedPhysicalModalL2 R a b S →L[ℝ]
      WithLp 2 (Lp ℝ 2 (ballForcingMeasure R 1) × Lp ℝ 2 (shellForcingMeasure a b S 1)) :=
  let B := (- (S ^ 2 / Real.sinh R ^ 2)) •
    (seedRadialWeakBallValues (R := R) hS).comp (fullBallScalarSlot (a := a) (b := b) 2)
  let X := (-(2 / ε)) •
    (seedRadialWeakShellValues a b S).comp (fullShellScalarSlot (R := R) 0)
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp (B.prod X)

section Green

open JoinedSmoothJetMode

variable {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
  {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}

variable (f : PhysicalJoinedDirichletMode ε α a R K S v c m Ω l Y h g)
  (hR : 0 < R) (ha : a < c.xc) (hY : IsSolidHarmonic l Y)
  (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
  (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
  (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
  (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)

local notation "⟪" x ", " y "⟫" => inner ℝ x y

include ha

private theorem seedRadialWeak_shellRadial (x : ℝ) (hx : x ∈ Icc a c.xc) :
    let p := f.toJoinedSmoothJetMode hR hY hv ho hden hA hh he
    p.shellRadial x = f.shellFlux x / (c.P x : ℂ) :=
  (f.matched.shell.hasDerivWithinAt_position x hx).derivWithin (uniqueDiffOn_Icc ha x hx)

/-- Section 5.6. The normalized ball flux, scaled shell flux and interface correction cancel on the
value of any smooth test. -/
theorem PhysicalJoinedDirichletMode.seedRadialWeak_seam_cancel
    (hε : ε ≠ 0) (hK : K ≠ 0) (hP : c.P c.xc ≠ 0)
    (hPc : c.P c.xc = K * radialA α (v R)) (q : JoinedSmoothJetMode R a c.xc) :
    let p := f.toJoinedSmoothJetMode hR hY hv ho hden hA hh he
    ⟪radialA α (v R) • p.shellSlice S (p.ballRadial R), q.valueSlice S c.xc⟫ +
      (2 / ε) * (c.P c.xc * ⟪p.radialSlice S c.xc, q.valueSlice S c.xc⟫) +
      p.joinedSeamInterface q ε Ω S α (v R) = 0 := by
  intro p
  let A := radialA α (v R)
  let L := radialConjugationLogRate α R
  let H := radialConjugationShiftRate α (v R)
  let ν := matchedBallFrequency m Ω ε
  have hA₀ : A ≠ 0 := hA R ⟨(neg_nonpos.mpr hR.le).trans hR.le, le_rfl⟩
  have hcast : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 R := Complex.ofRealCLM.hasDerivAt
  have hsub : Icc 0 R ⊆ Icc (-R) R :=
    fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩
  have hpos := (f.regular.hasDerivWithinAt_position R
    (hsub ⟨hR.le, le_rfl⟩)).mono hsub
  have hrad : p.ballRadial R =
      (l : ℂ) * (R : ℂ) ^ (l - 1) * f.ballAmplitude R + (R : ℂ) ^ l * f.ballSlope R := by
    change derivWithin (fun x : ℝ => (x : ℂ) ^ l * f.ballAmplitude x) (Icc 0 R) R = _
    simpa only [mul_one] using
      (((hcast.fun_pow l).hasDerivWithinAt (s := Icc 0 R)).fun_mul hpos).derivWithin
        (uniqueDiffOn_Icc hR R ⟨hR.le, le_rfl⟩)
  have hvalue : (R : ℂ) ^ l * f.ballAmplitude R = p.shellValue c.xc := p.seam
  have hshell : p.shellRadial c.xc = f.shellFlux c.xc / (c.P c.xc : ℂ) :=
    seedRadialWeak_shellRadial f hR ha hY hv ho hden hA hh he c.xc ⟨ha.le, le_rfl⟩
  have hflux := (f.multiplier_interface_amplitudes hε hK hP hPc).2.1
  change (A : ℂ) * ballToShellModeSlope l ν R (L / A) (H / A)
      (f.ballAmplitude R) (f.ballSlope R) =
    ((-(2 * c.P c.xc / ε) : ℝ) : ℂ) * (f.shellFlux c.xc / (c.P c.xc : ℂ)) at hflux
  rw [← hshell] at hflux
  have hmatch :
      (A : ℂ) * p.ballRadial R +
        ((L : ℂ) * p.shellValue c.xc -
          ((H / ε : ℝ) : ℂ) * (Complex.I * ((ε * ν : ℝ) : ℂ) * p.shellValue c.xc)) =
      (A : ℂ) * ballToShellModeSlope l ν R (L / A) (H / A)
        (f.ballAmplitude R) (f.ballSlope R) := by
    rw [hrad, ← hvalue, ballToShellModeSlope]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hA₀, Complex.ofReal_ne_zero.mpr hε] <;> ring
  have hzero :
      A • p.ballRadial R + (2 / ε : ℝ) • (c.P c.xc • p.shellRadial c.xc) +
        (L • p.shellValue c.xc -
          (H / ε : ℝ) • (Complex.I * ((ε * ν : ℝ) : ℂ) * p.shellValue c.xc)) = 0 := by
    simp only [Complex.real_smul]
    rw [add_right_comm, hmatch, hflux]
    push_cast
    ring
  have hslice := congrArg (p.shellSlice S) hzero
  simp only [map_add, map_sub, map_smul, map_zero] at hslice
  have hpair := congrArg (fun z => ⟪z, q.valueSlice S c.xc⟫) hslice
  have hfrequency : p.frequency = m := rfl
  simpa only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left,
    joinedSeamInterface, valueSlice, radialSlice, timeSlice, hfrequency, A, L, H, ν] using hpair

/-- Section 5.6. The native shell bulk of a matched shoot reads back the negative shell forcing and
the seam conormal. The test has zero value at the Dirichlet endpoint. -/
theorem PhysicalJoinedDirichletMode.seedRadialWeak_shellBulk_eq_source
    (hε : ε ≠ 0) (hc : c.eps = ε) (hS : S ≠ 0)
    (hP : ContDiffOn ℝ ∞ c.P (Icc a c.xc))
    (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hb : ContinuousOn c.b (Icc a c.xc)) (hq : ContinuousOn c.q (Icc a c.xc))
    (q : JoinedSmoothJetMode R a c.xc) :
    let p := f.toJoinedSmoothJetMode hR hY hv ho hden hA hh he
    p.joinedShellBulk q ε Ω S c =
      c.P c.xc * ⟪p.radialSlice S c.xc, q.valueSlice S c.xc⟫ -
        ∫ x in a..c.xc, ⟪p.shellSlice S (g x), q.valueSlice S x⟫ := by
  intro p
  let I := Icc a c.xc
  let P' := derivWithin c.P I
  let lapScale : ℝ := (S ^ 2)⁻¹ * (-(l : ℝ) * (l + 1))
  let L := fun x => p.shellSlice S ((lapScale : ℂ) * p.shellValue x)
  let ν := matchedBallFrequency m Ω ε
  have huniq := uniqueDiffOn_Icc ha
  have hP' : ContinuousOn P' I := hP.continuousOn_derivWithin huniq (by simp)
  have hdP (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt c.P (P' x) I x :=
    ((hP.differentiableOn (by simp)) x hx).hasDerivWithinAt
  have hu : ContDiffOn ℝ ∞ p.shellRadial I :=
    ((contDiffOn_infty_iff_derivWithin huniq).mp p.shell_smooth).2
  have hrad (x : ℝ) (hx : x ∈ I) : p.shellRadial x = f.shellFlux x / (c.P x : ℂ) :=
    seedRadialWeak_shellRadial f hR ha hY hv ho hden hA hh he x hx
  have hJ (x : ℝ) (hx : x ∈ I) : f.shellFlux x = (c.P x : ℂ) * p.shellRadial x := by
    rw [hrad x hx, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hP₀ x hx))]
  have hread (x : ℝ) (hx : x ∈ Ioo a c.xc) :
      p.joinedShellLoad ε Ω S c P' L x = p.shellSlice S (g x) := by
    have hxi : x ∈ I := Ioo_subset_Icc_self hx
    have hdu := ((hu.differentiableOn (by simp)) x hxi).hasDerivWithinAt
    have hprod := (hdP x hxi).ofReal_comp.fun_mul hdu
    have hder := (hprod.congr_of_mem hJ hxi).derivWithin (huniq x hxi)
    have hode := (f.matched.shell.hasDerivWithinAt_flux x hxi).derivWithin (huniq x hxi)
    have hval : p.shellValue x = f.shellAmplitude x := rfl
    have hflux :
        (P' x : ℂ) * p.shellRadial x + (c.P x : ℂ) * derivWithin p.shellRadial I x =
          g x - shellFourierDrift ε ν c.k c.B * p.shellRadial x +
            shellFourierPotential l S c.b c.q x * p.shellValue x := by
      calc
        _ = derivWithin f.shellFlux I x := hder.symm
        _ = _ := by rw [hode, ← hrad x hxi, hval]
    have hstrong :
        (((c.P x : ℂ) * derivWithin p.shellRadial I x + (P' x : ℂ) * p.shellRadial x) +
          (c.k : ℂ) * (Complex.I * ((ε * ν : ℝ) : ℂ) * p.shellRadial x) +
          ((c.b x / 4 : ℝ) : ℂ) * ((lapScale : ℂ) * p.shellValue x) -
          ((c.eps * c.B : ℝ) : ℂ) * p.shellRadial x -
          (c.q x : ℂ) * p.shellValue x) = g x := by
      rw [add_comm ((c.P x : ℂ) * _) ((P' x : ℂ) * _), hflux, hc]
      unfold shellFourierDrift shellFourierPotential
      dsimp only [lapScale, ν]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hS]
      ring
    have hpair := congrArg (p.shellSlice S) hstrong
    simp only [joinedShellLoad, radialRadialSlice, radialSlice, timeSlice, valueSlice,
      L, ← map_smul, ← map_add, ← map_sub, Complex.real_smul]
    exact hpair
  have hL : ContinuousOn L (Icc a c.xc) :=
    (p.shellSlice S).continuous.comp_continuousOn (p.shell_smooth.continuousOn.const_mul _)
  have hAng (x : ℝ) (_ : x ∈ Ioo a c.xc) :
      ⟪L x, q.valueSlice S x⟫ = -⟪p.gradientSlice S x, q.gradientSlice S x⟫ :=
    p.shellSlice_angular_green q (p.shellValue x) (q.shellValue x)
  rw [p.joinedShellBulk_eq_load q ha hε c hP.continuousOn hb hq hP'
    (fun x hx => (hdP x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    hL hAng]
  rw [intervalIntegral.integral_congr_Ioo_of_le ha.le (fun x hx => by rw [hread x hx])]

end Green

end NLW
