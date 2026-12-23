module

public import NLW.Acoustic.BaseFamilyInverseLoad

import all NLW.Acoustic.BaseFamilyInverseBallForm
import all NLW.Acoustic.SeedRadialWeakCore
import all NLW.Acoustic.SeedModalPhysicalSolve
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedPhysicalNormComparison
import all NLW.Radial.JoinedNativeBasic
import Mathlib.Tactic.FieldSimp

/-! # The physical value test of the joined seed

Section 5.6. The value slots of the compatible energy contain the square root of the polar density.
The test divides out this factor and passes to the physical source measures. Against the source of a
separated shoot it returns the two physical load integrals.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace NLW

local notation "⟪" x ", " y "⟫" => inner ℝ x y

section Ball

variable {R S : ℝ}

local notation "μS" => (Measure.prod (Measure.restrict volume (Ioc 0 R))
  (joinedAngularArea S • outerTransverseMeasure))
local notation "Wt" => (Measure.withDensity (seedRadialWeakBase 0 R S)
  fun z => ENNReal.ofReal (seedRadialWeakBallFactor R S z ^ 2))

private theorem baseFamilyInverse_ballFactor_ae (hS : S ≠ 0) :
    ∀ᵐ z ∂seedRadialWeakBase 0 R S, seedRadialWeakBallFactor R S z ≠ 0 := by
  filter_upwards [(seedRadialWeakStrip_measurePreserving 0 R S).quasiMeasurePreserving.ae
    (joined_strip_ae_mem 0 R (joinedAngularArea S))] with z hz
  have hpos : 0 < (z.1.1 : ℝ) := hz.1
  exact mul_ne_zero (inv_ne_zero hS) (Real.sinh_pos_iff.mpr hpos).ne'

private theorem baseFamilyInverse_ballId (hS : S ≠ 0) :
    MeasurePreserving id (ballForcingMeasure R 1) Wt := by
  rw [seedRadialWeak_ballMeasure hS]
  exact MeasurePreserving.id _

/-- Section 5.6. Division of a ball value slot by the square root `S⁻¹ sinh r` of the polar density,
as a map into the physical ball source space. -/
noncomputable def baseFamilyInverseBallValues (hS : S ≠ 0) :
    Lp ℝ 2 μS →L[ℝ] Lp ℝ 2 (ballForcingMeasure R 1) :=
  ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ id (baseFamilyInverse_ballId hS)).comp
    ((seedRadialWeakDensityIsometry (seedRadialWeakBallFactor_measurable R S)
      (baseFamilyInverse_ballFactor_ae hS)).comp
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
        (seedRadialWeakStrip_measurePreserving 0 R S)))).toContinuousLinearMap

private theorem baseFamilyInverseBallValues_ae (hS : S ≠ 0) (w : Lp ℝ 2 μS) :
    baseFamilyInverseBallValues hS w =ᵐ[ballForcingMeasure R 1]
      fun z => w (seedRadialWeakStrip z) / seedRadialWeakBallFactor R S z := by
  let P := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    (seedRadialWeakStrip_measurePreserving 0 R S)
  let D := seedRadialWeakDensityIsometry (seedRadialWeakBallFactor_measurable R S)
    (baseFamilyInverse_ballFactor_ae (R := R) hS)
  have hae : ae (ballForcingMeasure R 1) = ae Wt := by rw [seedRadialWeak_ballMeasure hS]
  have h₁ := Lp.coeFn_compMeasurePreserving (D (P w)) (baseFamilyInverse_ballId hS)
  have h₂ : (D (P w) : _ → ℝ) =ᵐ[Wt] fun z => P w z / seedRadialWeakBallFactor R S z :=
    (seedRadialWeak_div_memLp (seedRadialWeakBallFactor_measurable R S)
      (baseFamilyInverse_ballFactor_ae hS) (P w)).coeFn_toLp
  have h₃ : (P w : _ → ℝ) =ᵐ[seedRadialWeakBase 0 R S] w ∘ seedRadialWeakStrip :=
    Lp.coeFn_compMeasurePreserving _ _
  have h₃' : (P w : _ → ℝ) =ᵐ[Wt] w ∘ seedRadialWeakStrip :=
    (withDensity_absolutelyContinuous _ _).ae_eq h₃
  have h₂' : ∀ᵐ z ∂ballForcingMeasure R 1,
      D (P w) z = P w z / seedRadialWeakBallFactor R S z := by
    rw [hae]
    exact h₂
  have h₃'' : ∀ᵐ z ∂ballForcingMeasure R 1, P w z = w (seedRadialWeakStrip z) := by
    rw [hae]
    exact h₃'
  filter_upwards [h₁, h₂', h₃''] with z hz₁ hz₂ hz₃
  change (Lp.compMeasurePreserving id (baseFamilyInverse_ballId hS) (D (P w))) z = _
  rw [hz₁, Function.comp_apply, id, hz₂, hz₃]

/- The ball value test of a smooth compatible jet `q` against a separated
ball source with amplitude `u` is the polar integral of the transverse
pairing of the two slices. -/
private theorem baseFamilyInverseBallValues_inner {a b ε : ℝ} {Ω : ℝ × ℝ} (hR : 0 < R) (hab : a < b)
    (hS : S ≠ 0) (p q : JoinedSmoothJetMode R a b) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 R)) (src : C(BallForcingDomain R, ℝ))
    (hsrc : ∀ z, src z = matchedTorusPair p.frequency z.1.2 (p.harmonic z.2) (u z.1.1)) :
    ⟪ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ src,
        baseFamilyInverseBallValues hS (fullBallScalarSlot 2 (q.jet ε Ω S hR hab))⟫ =
      (S ^ 2)⁻¹ * ∫ x in 0..R, Real.sinh x ^ 2 *
        ⟪p.shellSlice S (u x), q.shellSlice S (q.ballValue x)⟫ := by
  let w := fullBallScalarSlot (a := a) (b := b) 2 (q.jet ε Ω S hR hab)
  let Ps := fun y : ℝ × (OuterTorus × UnitSphere) =>
    matchedTorusPair p.frequency y.2.1 (p.harmonic y.2.2) (u y.1)
  let k := fun y : ℝ × (OuterTorus × UnitSphere) => Ps y * w y / (S⁻¹ * Real.sinh y.1)
  have hk := seedBallModal_scalar_integral (k := fun _ => 1) (u := u) (w := q.ballValue)
    (P := fun y => S⁻¹ * Real.sinh y.1 * Ps y)
    (Q := q.ballScalarProfile ε Ω S 2) p q hR hS (fun _ => rfl) (fun _ => rfl)
    continuousOn_const hu (q.ballValue_smooth hR).continuousOn
  simp only [one_mul, mul_one] at hk
  rw [L2.inner_def]
  calc
    _ = ∫ z, k (z.1.1, z.1.2, z.2) ∂ballForcingMeasure R 1 := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ballForcingMeasure R 1) src,
        baseFamilyInverseBallValues_ae hS w] with z hz hz'
      rw [hz, hz', Real.inner_apply, hsrc]
      simp only [k, Ps, seedRadialWeakStrip, seedRadialWeakBallFactor]
      ring
    _ = ∫ y, (1 * Real.sinh y.1 ^ 2 / S ^ 2) * k y ∂μS :=
      integral_ballForcingMeasure_eq_strip hS k 1 (fun _ => zero_le_one) (fun _ => 1)
        (fun _ => rfl)
    _ = ∫ y, (S⁻¹ * Real.sinh y.1 * Ps y) * q.ballScalarProfile ε Ω S 2 y ∂μS := by
      apply integral_congr_ae
      filter_upwards [q.ballScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab 2,
        joined_strip_ae_mem 0 R (joinedAngularArea S)] with y hy hy'
      have hs : Real.sinh y.1 ≠ 0 := (Real.sinh_pos_iff.mpr hy'.1).ne'
      simp only [k]
      rw [hy]
      simp only [JoinedSmoothJetMode.ballScalarProfile, JoinedSmoothJetMode.ballScalarAmplitude,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      field_simp
    _ = _ := by
      rw [← hk]
      field_simp

end Ball

section Shell

local instance instCompactSphereBaseFamilyInverseTest : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance instSecondCountableTransverseBaseFamilyInverseTest (S : ℝ) :
    SecondCountableTopology (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) :=
  secondCountableLp_compact _

variable {a b S : ℝ}

local notation "ν" => (joinedAngularArea S • outerTransverseMeasure)
local notation "τ" => (shellIntervalMeasure a b)

private theorem baseFamilyInverse_shellId :
    MeasurePreserving id (shellForcingMeasure a b S 1) (seedRadialWeakBase a b S) := by
  rw [seedRadialWeak_shellMeasure]
  exact MeasurePreserving.id _

/-- Section 5.6. The shell value slot, uncurried and read in the physical shell source measure. -/
noncomputable def baseFamilyInverseShellValues (a b S : ℝ) :
    JoinedPhysicalShellScalarL2 a b S →ₗᵢ[ℝ] Lp ℝ 2 (shellForcingMeasure a b S 1) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ id baseFamilyInverse_shellId).comp
    ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
      (seedRadialWeakStrip_measurePreserving a b S)).comp
      (nativeShellCurry a b S).symm.toLinearIsometry)

private theorem baseFamilyInverseShellValues_ae (w : JoinedPhysicalShellScalarL2 a b S) :
    baseFamilyInverseShellValues a b S w =ᵐ[shellForcingMeasure a b S 1]
      fun z => (nativeShellCurry a b S).symm w (seedRadialWeakStrip z) := by
  let W := (nativeShellCurry a b S).symm w
  let P := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    (seedRadialWeakStrip_measurePreserving a b S)
  have hae : ae (shellForcingMeasure a b S 1) = ae (seedRadialWeakBase a b S) := by
    rw [seedRadialWeak_shellMeasure]
  have h₁ := Lp.coeFn_compMeasurePreserving (P W) (baseFamilyInverse_shellId (a := a) (b := b)
    (S := S))
  have h₂ : ∀ᵐ z ∂shellForcingMeasure a b S 1, P W z = W (seedRadialWeakStrip z) := by
    rw [hae]
    exact Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  change (Lp.compMeasurePreserving id baseFamilyInverse_shellId (P W)) z = _
  rw [hz₁, Function.comp_apply, id, hz₂]

/- The shell value test of a smooth compatible jet `q` against a separated
shell source with amplitude `g` is the integral of the transverse pairing
in the native abscissa. -/
private theorem baseFamilyInverseShellValues_inner {R ε : ℝ} {Ω : ℝ × ℝ} (hR : 0 < R)
    (hab : a < b) (p q : JoinedSmoothJetMode R a b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) (src : C(ShellForcingDomain a b, ℝ))
    (hsrc : ∀ z, src z = matchedTorusPair p.frequency z.1.2 (p.harmonic z.2) (g z.1.1)) :
    ⟪ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ src,
        baseFamilyInverseShellValues a b S (fullShellScalarSlot 0 (q.jet ε Ω S hR hab))⟫ =
      ∫ x in a..b, ⟪p.shellSlice S (g x), q.valueSlice S x⟫ := by
  let g' := fun x => g (projIcc a b hab.le x)
  have hg' : Continuous g' := hg.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun x => (projIcc a b hab.le x).2)
  let Ps := fun y : ℝ × (OuterTorus × UnitSphere) =>
    matchedTorusPair p.frequency y.2.1 (p.harmonic y.2.2) (g' y.1)
  have hPs : Continuous Ps := by
    have h := continuousOn_matchedTorusPair_transverse (hg'.continuousOn (s := univ)) p.frequency
      p.solid.contDiff.continuous
    rw [univ_prod_univ] at h
    exact continuousOn_univ.mp h
  have hGc : ContinuousOn (fun x => p.shellSlice S (g' x)) (Icc a b) :=
    ((p.shellSlice S).continuous.comp hg').continuousOn
  let G : JoinedPhysicalShellScalarL2 a b S :=
    (joined_shell_energy_test_memLp hGc).toLp _
  let C := nativeShellCurry a b S
  let W := C.symm G
  have hcurry : ∀ᵐ x ∂τ, G x =ᵐ[ν] fun t => W (x, t) := by
    have h := joinedLpCurry_ae τ ν W (g := W) (Filter.EventuallyEq.refl _ _)
    have hCW : joinedLpCurry τ ν W = G := C.apply_symm_apply G
    rwa [hCW] at h
  have hG : ∀ᵐ x ∂τ, G x = p.shellSlice S (g' x) :=
    (joined_shell_energy_test_memLp hGc).coeFn_toLp
  have hfiber : ∀ᵐ x ∂τ, ∀ᵐ t ∂ν, W (x, t) = Ps (x, t) := by
    filter_upwards [hcurry, hG] with x hx hx'
    filter_upwards [hx, joinedShellModalSlice_ae_eq S p.frequency p.solid.contDiff.continuous
      (g' x)] with t ht ht'
    rw [← ht, hx']
    exact ht'
  have hW : W =ᵐ[Measure.prod τ ν] Ps :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_eq_fun
      (Lp.stronglyMeasurable W).measurable hPs.measurable)).2 hfiber
  have hsv : ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ src =
      baseFamilyInverseShellValues a b S G := by
    apply Lp.ext
    have hW' : ∀ᵐ z ∂shellForcingMeasure a b S 1,
        W (seedRadialWeakStrip z) = Ps (seedRadialWeakStrip z) := by
      rw [seedRadialWeak_shellMeasure]
      exact (seedRadialWeakStrip_measurePreserving a b S).quasiMeasurePreserving.ae_eq_comp hW
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (shellForcingMeasure a b S 1) src,
      baseFamilyInverseShellValues_ae G, hW'] with z hz hz' hz''
    rw [hz, hz', hz'', hsrc]
    simp only [Ps, g', seedRadialWeakStrip, projIcc_val]
  rw [hsv, LinearIsometry.inner_map_map, L2.inner_def, intervalIntegral.integral_of_le hab.le]
  change ∫ x, _ ∂τ = _
  apply integral_congr_ae
  filter_upwards [hG, q.shellScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab 0,
    ae_restrict_mem measurableSet_Ioc] with x hx hx' hxI
  rw [hx, hx']
  simp only [g', projIcc_of_mem hab.le (Ioc_subset_Icc_self hxI), Function.comp_apply,
    JoinedSmoothJetMode.shellScalarAmplitude, JoinedSmoothJetMode.valueSlice,
    Matrix.cons_val_zero]

end Shell

section Test

/-- Section 5.6. The physical value test: the ball value slot divided by the polar density factor,
and the shell value slot, with the signs and weights `-(S²/sinh²R)` and `-(2/ε)` of the negative
strong loads in the full-domain Green form. -/
noncomputable def baseFamilyInverseTest {R a b S : ℝ} (ε : ℝ) (hS : S ≠ 0) :
    JoinedPhysicalModalL2 R a b S →L[ℝ]
      WithLp 2 (Lp ℝ 2 (ballForcingMeasure R 1) × Lp ℝ 2 (shellForcingMeasure a b S 1)) :=
  let B := (-(S ^ 2 / Real.sinh R ^ 2)) •
    (baseFamilyInverseBallValues hS).comp (fullBallScalarSlot (a := a) (b := b) 2)
  let X := (-(2 / ε)) •
    (baseFamilyInverseShellValues a b S).toContinuousLinearMap.comp
      (fullShellScalarSlot (R := R) 0)
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp (B.prod X)

/-- Section 5.6, the weak equation of an actual shoot. For a matched physical shoot of the seed and
every smooth compatible jet `q`, the full-domain form equals the pairing of the physical source of
the shoot with the value test of `q`. -/
theorem PhysicalJoinedDirichletMode.seedJoinedPhysical_form_eq_test
    {ι : Type*} [DecidableEq ι] {ε ℓ α a R rc T : ℝ} {v ξ : ℝ → ℝ}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ} {i : ι}
    (f : PhysicalJoinedDirichletMode ε α a R (radialCut ε) (radialOuterRadius ε ℓ α)
      v (radialOuterCoefficients ε ℓ α v) (m i) Ω (l i) (Y i) (h i) (g i))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) (hRc : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hY : IsSolidHarmonic (l i) (Y i)) (hYc : ∀ j, Continuous (Y j))
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ x, 0 < x → 0 < v x ∧ v x < 1 - α)
    (hh : ContDiffOn ℝ ∞ (h i) (Icc (-R) R)) (he : Function.Even (h i))
    (hc : rc ∈ Ioo 0 T) (hξ : Continuous ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r)) :
    let c := radialOuterCoefficients ε ℓ α v
    let S := radialOuterRadius ε ℓ α
    ∀ (ha : a < c.xc)
      (hcoeff : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧
        ContDiffAt ℝ ∞ c.b x ∧ ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x)
      (hu : ∀ j, ContinuousOn (fun x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l j * h j x)
        (Icc 0 R))
      (hg : ∀ j, ContinuousOn (g j) (Icc a c.xc))
      (q : JoinedSmoothJetMode R a c.xc),
    let hden := fun x (_ : x ∈ Icc (-R) R) =>
      (physical_clock_coefficient_bounds hα hα₁ ho hvp x).1.ne'
    let hA := fun x (_ : x ∈ Icc (-R) R) =>
      (physical_clock_coefficient_bounds hα hα₁ ho hvp x).2.1.ne'
    let hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
    let hden₀ := fun x (_ : x ∈ Icc 0 R) =>
      (physical_clock_coefficient_bounds hα hα₁ ho hvp x).1.ne'
    let hP : ContDiffOn ℝ ∞ c.P (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).1.contDiffWithinAt
    let hb : ContinuousOn c.b (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.1.continuousAt.continuousWithinAt
    let hq : ContinuousOn c.q (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.2.1.continuousAt.continuousWithinAt
    let hS : S ≠ 0 := div_ne_zero (Real.sinh_pos_iff.mpr hξ₁).ne' hε.1.ne'
    let u := f.toJoinedSmoothJetMode hR hY hv ho hden hA hh he
    joinedFullDomainEnergyForm α v c hv₁ hden₀ hP.continuousOn hb hq
        (u.jet ε Ω S hR ha) (q.jet ε Ω S hR ha) =
      ⟪seedModalPhysicalSourceEquiv R a c.xc S
          (joinedPhysicalModalSource {i} S m Y
            (fun j x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l j * h j x) g
            (fun j _ => hYc j) (fun j _ => hu j) (fun j _ => hg j)),
        baseFamilyInverseTest ε hS (q.jet ε Ω S hR ha)⟫ := by
  intro c S ha hcoeff hu hg q hden hA hv₁ hden₀ hP hb hq hS u
  rw [f.seedJoinedPhysical_form_eq_neg_loads hε hℓ hα hα₁ hR hRc hξ₁ hY hv ho hvp hh he hc hξ
    hξ₀ hξc hode ha hcoeff q]
  let sb : C(BallForcingDomain R, ℝ) :=
    ⟨fun z => joinedModalTrace {i} m Y
      (fun j x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l j * h j x) z.1.1 z.1.2 z.2,
      continuous_joinedModalTrace_subtype {i} (fun j _ => hYc j) (fun j _ => hu j)⟩
  let sx : C(ShellForcingDomain a c.xc, ℝ) :=
    ⟨fun z => joinedModalTrace {i} m Y g z.1.1 z.1.2 z.2,
      continuous_joinedModalTrace_subtype {i} (fun j _ => hYc j) (fun j _ => hg j)⟩
  have hball := baseFamilyInverseBallValues_inner (ε := ε) (Ω := Ω) hR ha hS u q (hu i) sb
    (fun z => by simp only [sb, ContinuousMap.coe_mk, joinedModalTrace, Finset.sum_singleton]; rfl)
  have hshell := baseFamilyInverseShellValues_inner (S := S) (ε := ε) (Ω := Ω) hR ha u q (hg i)
    sx (fun z => by
      simp only [sx, ContinuousMap.coe_mk, joinedModalTrace, Finset.sum_singleton]; rfl)
  have hsR : Real.sinh R ≠ 0 := (Real.sinh_pos_iff.mpr hR).ne'
  change _ = ⟪ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ sb,
      (-(S ^ 2 / Real.sinh R ^ 2)) •
        baseFamilyInverseBallValues hS (fullBallScalarSlot 2 (q.jet ε Ω S hR ha))⟫ +
    ⟪ContinuousMap.toLp 2 (shellForcingMeasure a c.xc S 1) ℝ sx,
      (-(2 / ε)) • baseFamilyInverseShellValues a c.xc S
        (fullShellScalarSlot 0 (q.jet ε Ω S hR ha))⟫
  rw [inner_smul_right, inner_smul_right, hball, hshell]
  field_simp
  ring

end Test

end NLW
