module

public import NLW.Radial.JoinedBaseAssembly

import all NLW.Radial.JoinedBasePairing
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm

/-! # Full-domain core and load identities for joined jets

Section 5.6. For two smooth compatible joined jets `p` (the field) and `q` (the test), the native
full-domain form `joinedFullDomainEnergyForm` is read back as

* the ball bulk integrals (`joinedFullDomainBallEnergyForm_jet_eq_integrals`),
* `2 / ε` times the five native shell integrals
  (`joinedFullDomainShellEnergyForm_jet_eq_integrals`), and
* the lifted interface correction, which reduces to the two seam traces
  (`joinedFullDomainInterfaceForm_jet_eq_endpoint`).

The load identity then integrates the shell bulk by parts: the shell part is
`P(b) ⟪U(b), T(b)⟫ - ∫ ⟪load, T⟫`. The seam boundary term `P(b) ⟪U(b), T(b)⟫`
is the term produced by differentiating the zero extension across a nonzero
seam trace; the Dirichlet end contributes nothing because the test vanishes
there. The angular operator `L` of the field enters only through its weak
angular Green identity against the test slice.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

namespace NLW

namespace JoinedSmoothJetMode

variable {R a b : ℝ}

local notation "Slice[" s "]" => (Lp ℝ 2 (joinedAngularArea s • outerTransverseMeasure))
local notation "GradSlice[" s "]" => (Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2
  (joinedAngularArea s • outerTransverseMeasure))
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The transverse slice of the native shell value. -/
noncomputable def valueSlice (p : JoinedSmoothJetMode R a b) (S x : ℝ) : Slice[S] :=
  p.shellSlice S (p.shellValue x)

/-- The transverse slice of the native shell radial derivative. -/
noncomputable def radialSlice (p : JoinedSmoothJetMode R a b) (S x : ℝ) : Slice[S] :=
  p.shellSlice S (p.shellRadial x)

/-- The transverse slice of the second native shell radial derivative. -/
noncomputable def radialRadialSlice (p : JoinedSmoothJetMode R a b) (S x : ℝ) : Slice[S] :=
  p.shellSlice S (derivWithin p.shellRadial (Icc a b) x)

/-- The transverse slice of the shell time derivative `∂_Ω` of a profile. -/
noncomputable def timeSlice (p : JoinedSmoothJetMode R a b) (ε : ℝ) (Ω : ℝ × ℝ) (S : ℝ)
    (f : ℝ → ℂ) (x : ℝ) : Slice[S] :=
  p.shellSlice S (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * f x)

/-- The rotation-gradient slice of the native shell value. -/
noncomputable def gradientSlice (p : JoinedSmoothJetMode R a b) (S x : ℝ) : GradSlice[S] :=
  joinedShellModalGradient S p.frequency p.solid.contDiff (p.shellValue x)

local notation "μb[" r "," s "]" => (Measure.prod (volume.restrict (Ioc 0 r))
  (joinedAngularArea s • outerTransverseMeasure))

/-- The five native ball bulk integrals of a field jet `p` against a test
jet `q`, in physical radius and rotation area. -/
noncomputable def joinedBallBulk (p q : JoinedSmoothJetMode R a b) (ε : ℝ) (Ω : ℝ × ℝ)
    (S α : ℝ) (v : ℝ → ℝ) : ℝ :=
  (∫ z, radialA α (v z.1) * p.ballScalarProfile ε Ω S 0 z * q.ballScalarProfile ε Ω S 0 z
      ∂μb[R,S]) +
    (∫ z, (-2 * (1 + 2 * α) * v z.1) * p.ballScalarProfile ε Ω S 0 z *
      q.ballScalarProfile ε Ω S 1 z ∂μb[R,S]) +
    (∫ z, (-(1 + 2 * α) * (1 - v z.1 ^ 2)) * p.ballScalarProfile ε Ω S 1 z *
      q.ballScalarProfile ε Ω S 1 z ∂μb[R,S]) +
    (∫ z, joinedBallGreenDrift α v z.1 * p.ballScalarProfile ε Ω S 0 z *
      q.ballScalarProfile ε Ω S 2 z ∂μb[R,S]) +
    (∫ z, ⟪p.ballAngularProfile S z, q.ballAngularProfile S z⟫ ∂μb[R,S])

/-- The five native shell bulk integrals of a field jet `p` against a test
jet `q`, in native abscissa. -/
noncomputable def joinedShellBulk (p q : JoinedSmoothJetMode R a b) (ε : ℝ) (Ω : ℝ × ℝ)
    (S : ℝ) (c : OuterCoefficients) : ℝ :=
  (∫ x in a..b, c.P x * ⟪p.radialSlice S x, q.radialSlice S x⟫) +
    c.k * (∫ x in a..b, ⟪p.radialSlice S x, q.timeSlice ε Ω S q.shellValue x⟫) +
    (c.eps * c.B) * (∫ x in a..b, ⟪p.radialSlice S x, q.valueSlice S x⟫) +
    (1 / 4 : ℝ) * (∫ x in a..b, c.b x * ⟪p.gradientSlice S x, q.gradientSlice S x⟫) +
    (∫ x in a..b, c.q x * ⟪p.valueSlice S x, q.valueSlice S x⟫)

/-- The interface correction at the seam `b`. -/
noncomputable def joinedSeamInterface (p q : JoinedSmoothJetMode R a b) (ε : ℝ) (Ω : ℝ × ℝ)
    (S α vR : ℝ) : ℝ :=
  radialConjugationLogRate α R * ⟪p.valueSlice S b, q.valueSlice S b⟫ -
    (radialConjugationShiftRate α vR / ε) * ⟪p.timeSlice ε Ω S p.shellValue b, q.valueSlice S b⟫

/-- The strong native shell load of the field jet `p`. Here `P'` is the
derivative of the radial coefficient and `L` is the angular operator. -/
noncomputable def joinedShellLoad (p : JoinedSmoothJetMode R a b) (ε : ℝ) (Ω : ℝ × ℝ)
    (S : ℝ) (c : OuterCoefficients) (P' : ℝ → ℝ) (L : ℝ → Slice[S]) (x : ℝ) : Slice[S] :=
  (c.P x • p.radialRadialSlice S x + P' x • p.radialSlice S x) +
    c.k • p.timeSlice ε Ω S p.shellRadial x + (c.b x / 4) • L x -
    (c.eps * c.B) • p.radialSlice S x - c.q x • p.valueSlice S x

end JoinedSmoothJetMode

section Identities

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

open JoinedSmoothJetMode in
/-- Section 5.6, full-domain core identity. On smooth compatible jets the native form is the scaled
ball bulk, plus `2 / ε` times the shell bulk, plus the seam interface correction. -/
theorem joinedFullDomainEnergyForm_jet_eq_core
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) (hε : ε ≠ 0) (hc : c.eps = ε) :
    joinedFullDomainEnergyForm α v c hv hden hP hb hq (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) =
      (S ^ 2 / Real.sinh R ^ 2) * joinedBallBulk p q ε Ω S α v +
        (2 / ε) * joinedShellBulk p q ε Ω S c + joinedSeamInterface p q ε Ω S α (v R) := by
  have hB := joinedFullDomainBallEnergyForm_jet_eq_integrals (ε := ε) (Ω := Ω) (S := S)
    p q hR hab α v hv hden
  have hS := joinedFullDomainShellEnergyForm_jet_eq_integrals (ε := ε) (Ω := Ω) (S := S)
    p q hR hab c hP hb hq
  have hI := joinedFullDomainInterfaceForm_jet_eq_endpoint (Ω := Ω) (S := S)
    p q hR hab hε α (v R)
  change (S ^ 2 / Real.sinh R ^ 2) * joinedFullDomainBallEnergyForm (a := a) (b := b) (S := S)
      α v hv hden (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) +
    (2 / c.eps) * joinedFullDomainShellEnergyForm (R := R) (S := S) c hP hb hq
      (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) +
    joinedFullDomainInterfaceForm (R := R) (a := a) (b := b) (S := S) c.eps α (v R)
      (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) = _
  rw [hc, hB, hS, hI]
  rfl

local notation "Slice" => (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))

open JoinedSmoothJetMode in
/-- The shell bulk as a single native integral. -/
theorem JoinedSmoothJetMode.joinedShellBulk_eq_integral
    (p q : JoinedSmoothJetMode R a b) (hab : a < b) (c : OuterCoefficients)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    joinedShellBulk p q ε Ω S c =
      ∫ x in a..b, c.P x * ⟪p.radialSlice S x, q.radialSlice S x⟫ +
        c.k * ⟪p.radialSlice S x, q.timeSlice ε Ω S q.shellValue x⟫ +
        (c.eps * c.B) * ⟪p.radialSlice S x, q.valueSlice S x⟫ +
        (c.b x / 4) * ⟪p.gradientSlice S x, q.gradientSlice S x⟫ +
        c.q x * ⟪p.valueSlice S x, q.valueSlice S x⟫ := by
  have hF : ContinuousOn (p.valueSlice S) (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn p.shell_smooth.continuousOn
  have hU : ContinuousOn (p.radialSlice S) (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn (p.shellRadial_continuousOn hab)
  have hT : ContinuousOn (q.valueSlice S) (Icc a b) :=
    (q.shellSlice S).continuous.comp_continuousOn q.shell_smooth.continuousOn
  have hTd : ContinuousOn (q.radialSlice S) (Icc a b) :=
    (q.shellSlice S).continuous.comp_continuousOn (q.shellRadial_continuousOn hab)
  have hVt : ContinuousOn (q.timeSlice ε Ω S q.shellValue) (Icc a b) :=
    (q.shellSlice S).continuous.comp_continuousOn (q.shell_smooth.continuousOn.const_mul _)
  have hG : ContinuousOn (p.gradientSlice S) (Icc a b) :=
    (joinedShellModalGradient S p.frequency p.solid.contDiff).continuous.comp_continuousOn
      p.shell_smooth.continuousOn
  have hGt : ContinuousOn (q.gradientSlice S) (Icc a b) :=
    (joinedShellModalGradient S q.frequency q.solid.contDiff).continuous.comp_continuousOn
      q.shell_smooth.continuousOn
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :=
    hf.intervalIntegrable_of_Icc (μ := volume) hab.le
  have h₁ := hi (fun x => c.P x * ⟪p.radialSlice S x, q.radialSlice S x⟫) (hP.mul (hU.inner hTd))
  have h₂ := hi (fun x => c.k * ⟪p.radialSlice S x, q.timeSlice ε Ω S q.shellValue x⟫)
    ((hU.inner hVt).const_mul c.k)
  have h₃ := hi (fun x => c.eps * c.B * ⟪p.radialSlice S x, q.valueSlice S x⟫)
    ((hU.inner hT).const_mul (c.eps * c.B))
  have h₄ := hi (fun x => 1 / 4 * (c.b x * ⟪p.gradientSlice S x, q.gradientSlice S x⟫))
    ((hb.mul (hG.inner hGt)).const_mul (1 / 4 : ℝ))
  have h₅ := hi (fun x => c.q x * ⟪p.valueSlice S x, q.valueSlice S x⟫) (hq.mul (hF.inner hT))
  rw [joinedShellBulk]
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add h₁ h₂,
    ← intervalIntegral.integral_add (h₁.add h₂) h₃,
    ← intervalIntegral.integral_add ((h₁.add h₂).add h₃) h₄,
    ← intervalIntegral.integral_add (((h₁.add h₂).add h₃).add h₄) h₅]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

open JoinedSmoothJetMode in
/-- Section 5.6, shell load identity. The shell bulk of a smooth compatible field against a smooth
compatible test equals the seam boundary term minus the native integral of the strong shell load
against the test. The test vanishes at the Dirichlet end, so only the seam trace survives. This is
conditional on the coefficient derivative hypothesis `hdP` (`P'` is the derivative of `c.P` on the
open shell interval) and on the angular Green hypothesis `hAng`, which is assumed and not proved
here. -/
theorem JoinedSmoothJetMode.joinedShellBulk_eq_load
    (p q : JoinedSmoothJetMode R a b) (hab : a < b) (hε : ε ≠ 0) (c : OuterCoefficients)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) {P' : ℝ → ℝ} (hP' : ContinuousOn P' (Icc a b))
    (hdP : ∀ x ∈ Ioo a b, HasDerivAt c.P (P' x) x)
    {L : ℝ → Slice} (hL : ContinuousOn L (Icc a b))
    (hAng : ∀ x ∈ Ioo a b,
      ⟪L x, q.valueSlice S x⟫ = -⟪p.gradientSlice S x, q.gradientSlice S x⟫) :
    joinedShellBulk p q ε Ω S c =
      c.P b * ⟪p.radialSlice S b, q.valueSlice S b⟫ -
        ∫ x in a..b, ⟪joinedShellLoad p ε Ω S c P' L x, q.valueSlice S x⟫ := by
  have hF : ContinuousOn (p.valueSlice S) (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn p.shell_smooth.continuousOn
  have hU : ContinuousOn (p.radialSlice S) (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn (p.shellRadial_continuousOn hab)
  have hT : ContinuousOn (q.valueSlice S) (Icc a b) :=
    (q.shellSlice S).continuous.comp_continuousOn q.shell_smooth.continuousOn
  have hTd : ContinuousOn (q.radialSlice S) (Icc a b) :=
    (q.shellSlice S).continuous.comp_continuousOn (q.shellRadial_continuousOn hab)
  have hVt : ContinuousOn (q.timeSlice ε Ω S q.shellValue) (Icc a b) :=
    (q.shellSlice S).continuous.comp_continuousOn (q.shell_smooth.continuousOn.const_mul _)
  have hG : ContinuousOn (p.gradientSlice S) (Icc a b) :=
    (joinedShellModalGradient S p.frequency p.solid.contDiff).continuous.comp_continuousOn
      p.shell_smooth.continuousOn
  have hGt : ContinuousOn (q.gradientSlice S) (Icc a b) :=
    (joinedShellModalGradient S q.frequency q.solid.contDiff).continuous.comp_continuousOn
      q.shell_smooth.continuousOn
  have hDtU : ContinuousOn (p.timeSlice ε Ω S p.shellRadial) (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn
      ((p.shellRadial_continuousOn hab).const_mul _)
  have hu := ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp p.shell_smooth).2
  have hu₂ := ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hu).2
  have hUU : ContinuousOn (p.radialRadialSlice S) (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn hu₂.continuousOn
  have hJ' : ContinuousOn (fun x => c.P x • p.radialRadialSlice S x + P' x • p.radialSlice S x)
      (Icc a b) := (hP.smul hUU).add (hP'.smul hU)
  have hdJ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun y => c.P y • p.radialSlice S y)
      (c.P x • p.radialRadialSlice S x + P' x • p.radialSlice S x) x := by
    have hr : HasDerivAt p.shellRadial (derivWithin p.shellRadial (Icc a b) x) x :=
      ((hu.differentiableOn (by simp) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    exact (hdP x hx).smul ((p.shellSlice S).hasFDerivAt.comp_hasDerivAt x hr)
  have hdT (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (q.valueSlice S) (q.radialSlice S x) x :=
    shellSlice_hasDerivAt q hx
  have hTime (x : ℝ) (_ : x ∈ Ioo a b) :
      ⟪p.timeSlice ε Ω S p.shellRadial x, q.valueSlice S x⟫ =
        -⟪p.radialSlice S x, q.timeSlice ε Ω S q.shellValue x⟫ :=
    shellSlice_time_skew (S := S) (Ω := Ω) hε p q (p.shellRadial x) (q.shellValue x)
  have hgreen := integral_joined_shell_strong_eq_green c hab.le hP hb hq hF hU hJ' hDtU hL
    hT hTd hVt hG hGt hdJ hdT hTime hAng
  have hT0 : q.valueSlice S a = 0 := by
    simp only [valueSlice, q.outer, map_zero]
  rw [hT0, inner_zero_right, mul_zero, sub_zero] at hgreen
  rw [p.joinedShellBulk_eq_integral q hab c hP hb hq]
  have hload : (∫ x in a..b, ⟪joinedShellLoad p ε Ω S c P' L x, q.valueSlice S x⟫) =
      ∫ x in a..b, ⟪(c.P x • p.radialRadialSlice S x + P' x • p.radialSlice S x) +
        c.k • p.timeSlice ε Ω S p.shellRadial x + (c.b x / 4) • L x -
        (c.eps * c.B) • p.radialSlice S x - c.q x • p.valueSlice S x, q.valueSlice S x⟫ := rfl
  rw [hload]
  linarith only [hgreen]

open JoinedSmoothJetMode in
/-- Section 5.6, full-domain load identity. On smooth compatible jets the native form equals the
scaled ball bulk, plus `2 / ε` times (shell seam boundary term minus shell load integral against the
test), plus the seam interface correction. This is conditional on the coefficient derivative
hypothesis `hdP` (`P'` is the derivative of `c.P` on the open shell interval) and on the angular
Green hypothesis `hAng`, which is assumed and not proved here. -/
theorem joinedFullDomainEnergyForm_jet_eq_load
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) (hε : ε ≠ 0) (hc : c.eps = ε)
    {P' : ℝ → ℝ} (hP' : ContinuousOn P' (Icc a b))
    (hdP : ∀ x ∈ Ioo a b, HasDerivAt c.P (P' x) x)
    {L : ℝ → Slice} (hL : ContinuousOn L (Icc a b))
    (hAng : ∀ x ∈ Ioo a b,
      ⟪L x, q.valueSlice S x⟫ = -⟪p.gradientSlice S x, q.gradientSlice S x⟫) :
    joinedFullDomainEnergyForm α v c hv hden hP hb hq (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) =
      (S ^ 2 / Real.sinh R ^ 2) * joinedBallBulk p q ε Ω S α v +
        (2 / ε) * (c.P b * ⟪p.radialSlice S b, q.valueSlice S b⟫ -
          ∫ x in a..b, ⟪joinedShellLoad p ε Ω S c P' L x, q.valueSlice S x⟫) +
        joinedSeamInterface p q ε Ω S α (v R) := by
  rw [joinedFullDomainEnergyForm_jet_eq_core p q hR hab α v c hv hden hP hb hq hε hc,
    p.joinedShellBulk_eq_load q hab hε c hP hb hq hP' hdP hL hAng]

end Identities

end NLW
