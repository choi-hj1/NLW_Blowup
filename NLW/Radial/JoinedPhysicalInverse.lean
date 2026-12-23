module

public import NLW.Radial.PhysicalJoinedCore
public import NLW.Radial.JoinedAnnularJets
public import NLW.Radial.UnweightedJoinedEnergy

import NLW.Angular.HeatPolynomial
import NLW.Angular.InverseEquation
import NLW.Angular.InverseWords
import NLW.Angular.MixedLaplacian
import NLW.Cauchy.IntervalTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Physical time flow and energy data for the joined radial inverse -/

public section

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace NLW

/-- Translating the initial phase multiplies the complex Fourier coefficient
by the character at the translating phase. -/
theorem matchedTorusPair_add_phase (m : ℤ × ℤ) (θ ψ : OuterTorus) (Y : ℝ) (z : ℂ) :
    matchedTorusPair m (θ + ψ) Y z =
      matchedTorusPair m ψ Y (ballTimeCharacter m θ * z) := by
  simp only [matchedTorusPair, ballTimeCharacter_phase_add]
  congr 3
  ring

/-- A Cartesian ball mode on the physical time line starting at an arbitrary
torus phase, represented by its translated complex amplitude. -/
theorem matchedTorusPair_cartesianFlow_from_phase (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (θ : OuterTorus) (Y : Space → ℝ) (u : ℝ → ℂ) (t : ℝ) (y : Space) :
    matchedTorusPair m (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) (Y y)
      (u ‖y‖) =
      acousticModePair (matchedBallFrequency m Ω ε) Y (fun r => ballTimeCharacter m θ * u r)
        t y := by
  rw [matchedTorusPair_add_phase]
  exact matchedTorusPair_cartesianFlow m Ω hε Y (fun r => ballTimeCharacter m θ * u r) t y

/-- A shell mode on the slow time line starting at an arbitrary torus phase. -/
theorem matchedTorusPair_shellFlow_from_phase (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (θ : OuterTorus) (Y : Space → ℝ) (u : ℝ → ℂ) (t x : ℝ) (y : UnitSphere) :
    matchedTorusPair m (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t))
      (Y y) (u x) =
      acousticShellPair (ε * matchedBallFrequency m Ω ε) Y
        (fun r => ballTimeCharacter m θ * u r) t x y := by
  rw [matchedTorusPair_add_phase]
  exact matchedTorusPair_shellFlow m Ω hε Y (fun r => ballTimeCharacter m θ * u r) t x y

/-- The ball orbit in the multiplier estimate uses the physical velocity.
The shell orbit uses the same velocity scaled by the ratio of the two times. -/
theorem outerPhaseShift_ballPhysicalTorusVelocity_slow (Ω : ℝ × ℝ) (ε t : ℝ) :
    outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t) =
      outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) t := by
  simp only [outerPhaseShift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 2 <;> ring

/-- The regular center equation is complex linear in the forcing, center value
and two solution amplitudes. -/
theorem IsComplexRegularCenterSolution.const_mul {l : ℕ} {R : ℝ}
    {a : ℂ} {h c₁ c₀ u p : ℝ → ℂ} (hs : IsComplexRegularCenterSolution l R a h c₁ c₀ u p)
    (z : ℂ) :
    IsComplexRegularCenterSolution l R (z * a) (fun r => z * h r) c₁ c₀
      (fun r => z * u r) (fun r => z * p r) := by
  refine ⟨by rw [hs.value_zero], by rw [hs.velocity_zero, mul_zero],
    continuousOn_const.mul hs.continuous_velocity, ?_, ?_⟩
  · exact fun r hr => (hs.hasDerivWithinAt_position r hr).const_mul z
  · intro r hr hr₀
    convert (hs.hasDerivWithinAt_velocity r hr hr₀).const_mul z using 1
    simp only [complexRegularCenterSource, Complex.real_smul]
    ring

/-- A constant complex multiple preserves both matched Cauchy conditions. -/
theorem IsMatchedShellMode.const_mul {l : ℕ} {ν R dξ Hξ ε K a b : ℝ} {P : ℝ → ℝ}
    {D : ℂ} {V g u p F J : ℝ → ℂ}
    (hs : IsMatchedShellMode l ν R dξ Hξ ε K a b P D V g u p F J) (z : ℂ) :
    IsMatchedShellMode l ν R dξ Hξ ε K a b P D V (fun x => z * g x)
      (fun r => z * u r) (fun r => z * p r) (fun x => z * F x) (fun x => z * J x) := by
  refine ⟨hs.shell.const_mul z, ?_, ?_⟩
  · rw [hs.value_match]
    ring
  · rw [hs.flux_match]
    unfold ballToShellModeSlope
    ring

/-- A matched mode with its initial phase translated has the translated
forcing, exact physical equations and the same homogeneous Dirichlet condition. -/
@[expose] noncomputable def PhysicalJoinedDirichletMode.translatePhase
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (θ : OuterTorus) (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    (hA : ∀ r ∈ Icc (-R) R, radialA α (v r) ≠ 0)
    (hY : IsSolidHarmonic l Y) (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (ha : a < c.xc) (hP : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) :
    PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y
      (fun r => ballTimeCharacter m θ * h r) (fun x => ballTimeCharacter m θ * g x) := by
  let z := ballTimeCharacter m θ
  have hb := (f.regular.const_mul z).acousticModePair_cartesian hR hv ho hden hA hY
    (contDiffOn_const.mul hh) (fun r => congrArg (z * ·) (he r))
  refine
    { center := z * f.center
      ballAmplitude := fun r => z * f.ballAmplitude r
      ballSlope := fun r => z * f.ballSlope r
      shellAmplitude := fun x => z * f.shellAmplitude x
      shellFlux := fun x => z * f.shellFlux x
      regular := f.regular.const_mul z
      matched := f.matched.const_mul z
      dirichlet := by rw [f.dirichlet, mul_zero]
      smoothShell := contDiffOn_const.mul f.smoothShell
      smoothFlux := contDiffOn_const.mul f.smoothFlux
      smoothBall := hb.1
      ballEquation := hb.2
      shellEquation := (f.matched.shell.const_mul z).acousticShellPair_equation hY ha hP }

/-- The physical equations for the original finite sum hold along the orbit
through every initial phase. The two coordinate systems use their own time. -/
theorem physicalJoinedDirichletMode_sum_equations_from_phase {ι : Type*} (s : Finset ι)
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hε : ε ≠ 0) (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    (hA : ∀ r ∈ Icc (-R) R, radialA α (v r) ≠ 0)
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R)) (he : ∀ i, Function.Even (h i))
    (ha : a < c.xc) (hP : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) (θ : OuterTorus) :
    let θb := fun t => θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t
    let θx := fun t => θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t)
    let Ub := fun (t : ℝ) (y : Space) =>
      ∑ i ∈ s, matchedTorusPair (m i) (θb t) (Y i y) ((f i).ballAmplitude ‖y‖)
    let Ux := fun (t x : ℝ) (y : UnitSphere) =>
      ∑ i ∈ s, matchedTorusPair (m i) (θx t) (Y i y) ((f i).shellAmplitude x)
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => Ub z.1 z.2) (univ ×ˢ Metric.ball 0 R) ∧
    (∀ t y, y ∈ Metric.ball (0 : Space) R →
      acousticCartesianBallOperator α v Ub t y =
        ∑ i ∈ s, matchedTorusPair (m i) (θb t) (Y i y)
          (radialA α (v ‖y‖) • h i ‖y‖)) ∧
    (∀ t x, x ∈ Icc a c.xc → ∀ y,
      acousticShellOperator (Icc a c.xc) ε c.k c.B Rstar c.P c.b c.q Ux t x y =
        ∑ i ∈ s, matchedTorusPair (m i) (θx t) (Y i y) (g i x)) ∧
    ∀ t y, Ux t a y = 0 := by
  intro θb θx Ub Ux
  let fθ := fun i => (f i).translatePhase θ hR hv ho hden hA (hY i) (hh i) (he i) ha hP
  have hb : Ub = fun t y => ∑ i ∈ s, acousticModePair (matchedBallFrequency (m i) Ω ε)
      (Y i) (fθ i).ballAmplitude t y := by
    funext t y
    apply Finset.sum_congr rfl
    intro i _
    exact matchedTorusPair_cartesianFlow_from_phase (m i) Ω hε θ (Y i) (f i).ballAmplitude t y
  have hx : Ux = fun t x y => ∑ i ∈ s, acousticShellPair (ε * matchedBallFrequency (m i) Ω ε)
      (Y i) (fθ i).shellAmplitude t x y := by
    funext t x y
    apply Finset.sum_congr rfl
    intro i _
    exact matchedTorusPair_shellFlow_from_phase (m i) Ω hε θ (Y i) (f i).shellAmplitude t x y
  rw [hb, hx]
  obtain ⟨hsm, hbe, hxe, hzero⟩ :=
    physicalJoinedDirichletMode_sum_equations s fθ (fun i _ => hY i) ha hP
  refine ⟨hsm, ?_, ?_, hzero⟩
  · intro t y hy
    rw [hbe t y hy]
    apply Finset.sum_congr rfl
    intro i _
    rw [matchedTorusPair_cartesianFlow_from_phase (m i) Ω hε θ (Y i)
      (fun r => radialA α (v r) • h i r) t y]
    congr 1
    funext r
    rw [Complex.real_smul, Complex.real_smul]
    ring
  · intro t x hx' y
    rw [hxe t x hx' y]
    apply Finset.sum_congr rfl
    intro i _
    exact (matchedTorusPair_shellFlow_from_phase (m i) Ω hε θ (Y i) (g i) t x y).symm

/-- A radial derivative of a complex amplitude gives the corresponding radial
derivative of the real field at a fixed torus phase. -/
theorem HasDerivWithinAt.matchedTorusPair {S : Set ℝ} {u : ℝ → ℂ} {p : ℂ} {r : ℝ}
    (hu : HasDerivWithinAt u p S r) (m : ℤ × ℤ) (θ : OuterTorus) (Y : ℝ) :
    HasDerivWithinAt (fun x => matchedTorusPair m θ Y (u x))
      (matchedTorusPair m θ Y p) S r := by
  exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r
    (hu.const_mul (ballTimeCharacter m θ))).const_mul 2).const_mul Y)

/-- The time-derivative slot along the physical orbit is multiplication by
the actual modal frequency times the imaginary unit. -/
theorem hasDerivAt_matchedTorusPair_physicalFlow (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (θ : OuterTorus) (Y : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ =>
      matchedTorusPair m (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) τ) Y z)
      (matchedTorusPair m (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) Y
        (Complex.I * (matchedBallFrequency m Ω ε : ℂ) * z)) t := by
  let ν := matchedBallFrequency m Ω ε
  simp only [matchedTorusPair, ballTimeCharacter_phase_add,
    ballTimeCharacter_physicalFlow m Ω hε]
  have h := (((hasDerivAt_acousticTimeCharacter ν t).const_mul
    (ballTimeCharacter m θ)).mul_const z)
  apply (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul 2).const_mul Y).congr_deriv
  simp only [Complex.reCLM_apply, ν]
  rw [show ballTimeCharacter m θ * (Complex.I * (matchedBallFrequency m Ω ε : ℂ) *
      acousticTimeCharacter (matchedBallFrequency m Ω ε) t) * z =
    (ballTimeCharacter m θ * acousticTimeCharacter (matchedBallFrequency m Ω ε) t) *
      (Complex.I * (matchedBallFrequency m Ω ε : ℂ) * z) by ring]

/-- The regular part of the logarithmic amplitude has a smooth extension
through the center. Oddness of the slope removes the cotangent singularity. -/
theorem exists_smooth_radialConjugationRemainder {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hden : ∀ x, 1 - v x ^ 2 ≠ 0) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ ∀ x ≠ 0,
      q x = (1 - radialA α (v x)) * Real.coth x + radialA α (v x) - radialConjugationB α := by
  let w := fun x : ℝ => ∫ t in (0 : ℝ)..1, deriv v (t * x)
  have hw : ContDiff ℝ ∞ w :=
    contDiff_spatial_intervalIntegral
      ((ContDiff.deriv' (n := ∞) (by simpa using hv)).comp (contDiff_fst.mul contDiff_snd)) 0 1
  have hw' (x : ℝ) (hx : x ≠ 0) : w x = v x / x := by
    rw [show w x = (∫ t in (0 : ℝ)..1, deriv v (t * x)) by rfl,
      intervalIntegral.integral_comp_mul_right _ hx, zero_mul, one_mul,
      intervalIntegral.integral_deriv_eq_sub (fun y _ => hv.differentiable (by simp) y)
        ((ContDiff.deriv' (n := ∞) (by simpa using hv)).continuous.intervalIntegrable _ _),
      ho.map_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
  let A := fun x => radialA α (v x)
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.sub (contDiff_const.mul (hv.pow 2))).div
      (contDiff_const.sub (hv.pow 2)) hden
  refine ⟨fun x => 2 * α * v x * w x / (1 - v x ^ 2) * radialCoth x +
    A x - radialConjugationB α, ?_, ?_⟩
  · exact (((((contDiff_const.mul hv).mul hw).div (contDiff_const.sub (hv.pow 2)) hden).mul
      contDiff_radialCoth).add hA).sub contDiff_const
  · intro x hx
    simp only [hw' x hx, radialCoth_eq_mul_cosh_div_sinh hx,
      Real.coth_eq_cosh_div_sinh, A, radialA]
    field_simp [hx, hden x, Real.sinh_ne_zero.mpr hx]
    ring

/-- The regular extension of the normalized amplitude is a smooth factor
times hyperbolic sine. In particular its center value vanishes. -/
@[expose] noncomputable def joinedRegularAmplitude (rc : ℝ) (ξ q : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sinh (ξ r) * (Real.exp (ξ rc - ξ r - (∫ u in r..rc, q u)) / Real.sinh (ξ rc))

/-- The extended amplitude is smooth if the clock and the regular remainder are smooth. -/
theorem contDiff_joinedRegularAmplitude {rc : ℝ} {ξ q : ℝ → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (joinedRegularAmplitude rc ξ q) := by
  have hi : ContDiff ℝ ∞ (fun r => ∫ u in rc..r, q u) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun r => (hq.continuous.integral_hasStrictDerivAt rc r).hasDerivAt.differentiableAt, ?_⟩
    have hd : deriv (fun r => ∫ u in rc..r, q u) = q :=
      funext fun r => (hq.continuous.integral_hasStrictDerivAt rc r).hasDerivAt.deriv
    rw [hd]
    exact hq
  have hi' : ContDiff ℝ ∞ (fun r => ∫ u in r..rc, q u) := by
    simpa only [← intervalIntegral.integral_symm rc] using hi.neg
  exact (Real.contDiff_sinh.comp hξ).mul
    ((Real.contDiff_exp.comp ((contDiff_const.sub hξ).sub hi')).div_const _)

/-- The normalized amplitude extends by zero at the physical center. -/
@[simp] theorem joinedRegularAmplitude_zero {rc : ℝ} {ξ q : ℝ → ℝ} (hξ : ξ 0 = 0) :
    joinedRegularAmplitude rc ξ q 0 = 0 := by
  rw [joinedRegularAmplitude, hξ, Real.sinh_zero, zero_mul]

/-- On the punctured ball the regular extension is exactly the exponential
defined by the original logarithmic amplitude. -/
theorem joinedRegularAmplitude_eq_radialConjugationAmplitude
    {α rc r : ℝ} {ξ A q : ℝ → ℝ} (hr : r ≤ rc)
    (hpos : ∀ u ∈ Icc r rc, 0 < ξ u) (hA : ContinuousOn A (Icc r rc))
    (hclock : ∀ u ∈ Icc r rc, HasDerivAt ξ (A u) u)
    (hq : ∀ u ∈ Icc r rc,
      q u = (1 - A u) * Real.coth (ξ u) + A u - radialConjugationB α) :
    joinedRegularAmplitude rc ξ q r = radialConjugationAmplitude α rc ξ r := by
  have hs : Real.sinh (ξ r) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (hpos r ⟨le_rfl, hr⟩)).ne'
  have h := radialConjugationAmplitude_regular_ratio hr hpos hA hclock hq
  have h' := (div_eq_iff hs).mp h
  apply mul_right_cancel₀ (Real.exp_ne_zero (ξ r))
  rw [h', joinedRegularAmplitude, Real.exp_sub, Real.exp_sub, Real.exp_neg]
  have hsc : Real.sinh (ξ rc) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (hpos rc ⟨hr, le_rfl⟩)).ne'
  field_simp [Real.exp_ne_zero (ξ r), hsc]

/-- The real field has the radial derivative given by the shell flux divided
by the principal coefficient, including at either endpoint as a one-sided derivative. -/
theorem PhysicalJoinedDirichletMode.hasDerivWithinAt_shell
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (θ : OuterTorus) (y : Space) (x : ℝ) (hx : x ∈ Icc a c.xc) :
    HasDerivWithinAt (fun r => matchedTorusPair m θ (Y y) (f.shellAmplitude r))
      (matchedTorusPair m θ (Y y) (f.shellFlux x / (c.P x : ℂ))) (Icc a c.xc) x :=
  HasDerivWithinAt.matchedTorusPair (f.matched.shell.hasDerivWithinAt_position x hx) m θ (Y y)

/-- The complex multiplier traces at the interface. The ball slope uses the
clock, so matching the physical derivative in the common coordinate gives
exactly the principal-coefficient factor in the joined estimate. -/
theorem PhysicalJoinedDirichletMode.multiplier_interface_amplitudes
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hε : ε ≠ 0) (hK : K ≠ 0) (hP : c.P c.xc ≠ 0)
    (hPclock : c.P c.xc = K * radialA α (v R)) :
    let ν := matchedBallFrequency m Ω ε
    let F := (R : ℂ) ^ l * f.ballAmplitude R
    let U := (radialA α (v R) : ℂ) *
      ballToShellModeSlope l ν R (radialConjugationLogRate α R / radialA α (v R))
        (radialConjugationShiftRate α (v R) / radialA α (v R)) (f.ballAmplitude R) (f.ballSlope R)
    let V := Complex.I * (ν : ℂ) * F
    F = f.shellAmplitude c.xc ∧
    U = ((-(2 * c.P c.xc / ε) : ℝ) : ℂ) * (f.shellFlux c.xc / (c.P c.xc : ℂ)) ∧
    V = (Complex.I * ((ε * ν : ℝ) : ℂ) * f.shellAmplitude c.xc) / (ε : ℂ) := by
  intro ν F U V
  have hε' := Complex.ofReal_ne_zero.mpr hε
  have hK' := Complex.ofReal_ne_zero.mpr hK
  have hP' := Complex.ofReal_ne_zero.mpr hP
  refine ⟨f.matched.value_match.symm, ?_, ?_⟩
  · dsimp only [U]
    rw [f.matched.flux_match]
    push_cast
    field_simp [hε', hK', hP']
    rw [hPclock]
    push_cast
    ring
  · dsimp only [V, F]
    rw [f.matched.value_match, Complex.ofReal_mul]
    field_simp [hε']

/-- Real scaling of the modal amplitude scales its real Fourier field. -/
theorem matchedTorusPair_real_mul (m : ℤ × ℤ) (θ : OuterTorus) (Y c : ℝ) (w : ℂ) :
    matchedTorusPair m θ Y ((c : ℂ) * w) = c * matchedTorusPair m θ Y w := by
  simp only [matchedTorusPair, mul_left_comm (ballTimeCharacter m θ), Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The ball-side multiplier slope in the preceding interface identity
comes from differentiating the normalized, time-shifted amplitude in the
ball clock. -/
theorem PhysicalJoinedDirichletMode.hasDerivWithinAt_ballClock_interface
    {ε α a R K Rstar rc : ℝ} {v d H ξ : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hR : 0 ≤ R) (hξc : ξ rc = R)
    (hclock : HasDerivAt ξ (radialA α (v R)) rc)
    {S : Set ℝ} (hmap : MapsTo ξ S (Icc (-R) R))
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d (radialConjugationLogRate α R / radialA α (v R)) (Icc (-R) R) R)
    (hH : HasDerivWithinAt H (radialConjugationShiftRate α (v R) / radialA α (v R))
      (Icc (-R) R) R)
    (θ : OuterTorus) (y : Space) :
    let ν := matchedBallFrequency m Ω ε
    HasDerivWithinAt (fun r => matchedTorusPair m θ (Y y)
      (ballToShellModeFactor ν d H (ξ r) * ((ξ r : ℂ) ^ l * f.ballAmplitude (ξ r))))
      (matchedTorusPair m θ (Y y) ((radialA α (v R) : ℂ) *
        ballToShellModeSlope l ν R (radialConjugationLogRate α R / radialA α (v R))
          (radialConjugationShiftRate α (v R) / radialA α (v R))
          (f.ballAmplitude R) (f.ballSlope R))) S rc := by
  intro ν
  have hp := hasDerivWithinAt_ballToShellMode (l := l) (ν := ν) hd₀ hH₀ hd hH
    (f.regular.hasDerivWithinAt_position R ⟨neg_le_self hR, le_rfl⟩)
  have hp' := HasDerivWithinAt.matchedTorusPair hp m θ (Y y)
  have hd' := hp'.comp_of_eq rc hclock.hasDerivWithinAt hmap hξc.symm
  apply hd'.congr_deriv
  rw [matchedTorusPair_real_mul, mul_comm]

/-- The smooth conjugation amplitude has a uniform linear center bound
on every compact ball clock interval. -/
theorem exists_norm_joinedRegularAmplitude_le_mul
    {rc : ℝ} {ξ q : ℝ → ℝ} (hrc : 0 ≤ rc) (hξ : ContDiff ℝ ∞ ξ)
    (hq : ContDiff ℝ ∞ q) (hξ₀ : ξ 0 = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Icc 0 rc, ‖joinedRegularAmplitude rc ξ q r‖ ≤ D * r := by
  let d := joinedRegularAmplitude rc ξ q
  have hd := contDiff_joinedRegularAmplitude (rc := rc) hξ hq
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := rc)).exists_bound_of_continuousOn
    ((ContDiff.deriv' (n := ∞) (by simpa using hd)).continuous.continuousOn)
  have hD₀ := (norm_nonneg (deriv d 0)).trans (hD 0 ⟨le_rfl, hrc⟩)
  refine ⟨D, hD₀, ?_⟩
  exact norm_radial_jet_le_mul_of_hasDerivWithinAt (Ω := Unit)
    (g := fun _ => d) (g' := fun _ => deriv d)
    (fun _ => joinedRegularAmplitude_zero hξ₀)
    (fun _ r _ => ((hd.differentiable (by simp) r).hasDerivAt).hasDerivWithinAt)
    (fun _ r hr => hD r ⟨hr.1, hr.2.le⟩) ()

/-- The regular center bound transfers to the actual scalar, time and angular
slots of a field multiplied by the smooth conjugation amplitude. -/
theorem norm_joinedRegularAmplitude_field_jets_le
    {rc D M r : ℝ} {ξ q : ℝ → ℝ} {g gtime : Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (y : UnitSphere)
    (hd : ‖joinedRegularAmplitude rc ξ q r‖ ≤ D * r)
    (hF : ‖g y‖ ≤ M) (hV : ‖gtime y‖ ≤ M)
    (hG : ‖outerRotationGradient 1 g y‖ ≤ M)
    (hL : ‖sphereLaplacian (fun z => g (z : Space)) y‖ ≤ M) :
    let d := joinedRegularAmplitude rc ξ q r
    ‖d * g y‖ ≤ (D * M) * r ∧ ‖d * gtime y‖ ≤ (D * M) * r ∧
    ‖outerRotationGradient 1 (fun z => d * g z) y‖ ≤ (D * M) * r ∧
    ‖sphereLaplacian (fun z : UnitSphere => d * g z) y‖ ≤ (D * M) * r := by
  intro d
  exact ⟨norm_smul_radial_jet_le_mul hd hF, norm_smul_radial_jet_le_mul hd hV,
    norm_ball_angular_jets_le_mul_of_conjugation hg y hd hG hL⟩

/-- The radial source density of the normalized regular amplitude stays
between positive multiples of the unweighted angular density. This applies
uniformly across the punctured clock interval with a single comparison constant. -/
theorem exists_joinedRegularAmplitude_density_constant
    {ε ℓ α K rc lam B : ℝ} {ξ A q : ℝ → ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α)
    (hK : 0 < K) (hlam : 0 < lam) (hnorm : 1 - α * (ε ^ 2 * ℓ) ≠ 0)
    (hB : radialConjugationB α ∈ Icc 0 2)
    (hκ : radialKappa α (ε ^ 2 * ℓ) (ξ rc) = K)
    (hξ : Monotone ξ) (hξ₀ : ξ 0 = 0) (hξc : 1 / 2 ≤ ξ rc)
    (hpos : ∀ r ∈ Ioc 0 rc, 0 < ξ r)
    (hA : Continuous A) (hclock : ∀ u, HasDerivAt ξ (A u) u)
    (hA₀ : ∀ u ∈ Icc 0 rc, A u ∈ Icc 0 1)
    (hcenter : ∀ u ∈ Icc 0 rc, ξ u ≤ 1 / 2 → 1 / 2 ≤ A u)
    (hq : ∀ u ∈ Ioc 0 rc, q u =
      (1 - A u) * Real.coth (ξ u) + A u - radialConjugationB α)
    (hamp : ∀ r ∈ Ioc 0 rc, |∫ u in r..rc, q u| ≤ B) :
    ∃ Cρ : ℝ, 0 < Cρ ∧ ∀ r ∈ Ioc 0 rc,
      let T := radialOuterRadius ε ℓ α ^ 2 *
        radialWeight (lam * ε ^ 2 / 2) rc (fun _ => 0)
          (joinedClockRate ε (radialConjugationB α) ξ A) r *
        joinedRegularAmplitude rc ξ q r ^ 2 / Real.sinh (ξ r) ^ 2
      1 ≤ Cρ / (lam * K) * T ∧ T ≤ Cρ * (lam * K) := by
  let E := 4 + ε ^ 3 * ξ rc + ε ^ 5 * rc
  let amp := Real.exp (ξ rc) / Real.sinh (ξ rc)
  let P := (1 - α * (ε ^ 2 * ℓ)) ^ 2 / 4 / 2
  let lo := P * (amp * Real.exp (-B)) ^ 2 * Real.exp (-E)
  let hi := P * (amp * Real.exp B) ^ 2 * Real.exp E
  have hP : 0 < P := by dsimp only [P]; positivity
  have hamp' : 0 < amp :=
    div_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr (by linarith only [hξc]))
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hscale : 0 < lam * K := mul_pos hlam hK
  refine ⟨max lo⁻¹ hi, (inv_pos.mpr hlo).trans_le (le_max_left _ _), ?_⟩
  intro r hr T
  have hq' (u : ℝ) (hu : u ∈ Icc r rc) :=
    hq u ⟨hr.1.trans_le hu.1, hu.2⟩
  have hd := joinedRegularAmplitude_eq_radialConjugationAmplitude hr.2
    (fun u hu => hpos u ⟨hr.1.trans_le hu.1, hu.2⟩) hA.continuousOn
    (fun u _ => hclock u) hq'
  have hb := physical_joined_weight_density hε hℓ hα hlam.le hB
    (Ioc_subset_Icc_self hr) (hpos r hr) (z := fun _ => 0) le_rfl hκ hξ hξ₀ hξc hA hclock
    hA₀ hcenter hq' (hamp r hr)
  have hbounds : lo * (lam * K) ≤ T ∧ T ≤ hi * (lam * K) := by
    dsimp only [lo, hi, P, amp, E, T]
    rw [hd]
    simp only [radialWeightRho, add_zero, inv_one, mul_one] at hb
    constructor
    · convert hb.1 using 1
      ring
    · convert hb.2 using 1
      ring
  refine ⟨?_, hbounds.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale.le)⟩
  calc
    1 = (lo⁻¹ / (lam * K)) * (lo * (lam * K)) := by field_simp [hlo.ne', hscale.ne']
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hscale.le)
      hbounds.1 (mul_nonneg hlo.le hscale.le)
      (div_nonneg ((inv_nonneg.mpr hlo.le).trans (le_max_left _ _)) hscale.le)

/-- Extend radial data beyond a closed interval using the endpoint tangent
lines. This preserves the values and realizes the one-sided derivatives as
ordinary derivatives at both endpoints. -/
@[expose] noncomputable def joinedTangentExtension {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (f u : ℝ → E) (x : ℝ) : E :=
  if x < a then f a + (x - a) • u a else if b < x then f b + (x - b) • u b else f x

/-- The tangent extension restricts to the original field on the closed interval. -/
theorem joinedTangentExtension_eqOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (f u : ℝ → E) : EqOn (joinedTangentExtension a b f u) f (Icc a b) := by
  intro x hx
  simp only [joinedTangentExtension, ite_eq_right (not_lt.mpr hx.1), ite_eq_right (not_lt.mpr hx.2)]

/-- One-sided derivative data produce ordinary derivatives for the tangent
extension across the whole closed interval. -/
theorem hasDerivAt_joinedTangentExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f u : ℝ → E}
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt f (u x) (Icc a b) x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivAt (joinedTangentExtension a b f u) (u x) x := by
  let F := joinedTangentExtension a b f u
  have hF : HasDerivWithinAt F (u x) (Icc a b) x :=
    (hu x hx).congr (joinedTangentExtension_eqOn f u) (joinedTangentExtension_eqOn f u hx)
  rcases hx.1.eq_or_lt with hxa | hxa
  · subst x
    have hright : HasDerivWithinAt F (u a) (Ici a) a := by
      apply (hasDerivWithinAt_inter (Iio_mem_nhds hab)).mp
      exact hF.mono fun _ hy => ⟨hy.1, hy.2.le⟩
    have hleft : HasDerivWithinAt F (u a) (Iic a) a := by
      have hd := ((((hasDerivAt_id' a).sub_const a).smul_const (u a)).const_add (f a))
      simp only [one_smul] at hd
      apply hd.hasDerivWithinAt.congr
      · intro y hy
        rcases hy.lt_or_eq with hy | rfl
        · simp only [F, joinedTangentExtension, ite_eq_left hy]
        · simp only [F, joinedTangentExtension, lt_irrefl, not_lt.mpr hab.le, ite_false,
            sub_self, zero_smul, add_zero]
      · simp only [F, joinedTangentExtension, lt_irrefl, not_lt.mpr hab.le, ite_false,
          sub_self, zero_smul, add_zero]
    have h := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · rcases hx.2.eq_or_lt with hxb | hxb
    · subst x
      have hleft : HasDerivWithinAt F (u b) (Iic b) b := by
        apply (hasDerivWithinAt_inter (Ioi_mem_nhds hab)).mp
        exact hF.mono fun _ hy => ⟨hy.2.le, hy.1⟩
      have hright : HasDerivWithinAt F (u b) (Ici b) b := by
        have hd := ((((hasDerivAt_id' b).sub_const b).smul_const (u b)).const_add (f b))
        simp only [one_smul] at hd
        apply hd.hasDerivWithinAt.congr
        · intro y hy
          rcases hy.lt_or_eq with hy | rfl
          · simp only [F, joinedTangentExtension, ite_eq_right (not_lt.mpr (hab.le.trans hy.le)),
              ite_eq_left hy]
          · simp only [F, joinedTangentExtension, not_lt.mpr hab.le, lt_irrefl, ite_false,
              sub_self, zero_smul, add_zero]
        · simp only [F, joinedTangentExtension, not_lt.mpr hab.le, lt_irrefl, ite_false,
            sub_self, zero_smul, add_zero]
      have h := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
    · exact hF.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hxa hxb) Ioo_subset_Icc_self)

/-- Extend the actual shell position and radial-derivative slots from the
closed shell interval so that ordinary radial derivatives at the endpoints
agree with the equation's one-sided derivatives. -/
theorem IsComplexShellMode.exists_shellJetExtension
    {a b : ℝ} {P : ℝ → ℝ} {D : ℂ} {V g F J : ℝ → ℂ}
    (hs : IsComplexShellMode a b P D V g F J) (hab : a < b)
    (hP : ∀ x ∈ Icc a b, DifferentiableAt ℝ P x ∧ P x ≠ 0) :
    ∃ (Fext Uext : ℝ → ℂ),
      EqOn Fext F (Icc a b) ∧ EqOn Uext (fun x => J x / (P x : ℂ)) (Icc a b) ∧
      (∀ x ∈ Icc a b, HasDerivAt Fext (Uext x) x) ∧
      ∀ x ∈ Icc a b, HasDerivAt Uext
        (((g x - D * (J x / (P x : ℂ)) + V x * F x) * (P x : ℂ) -
          J x * ((deriv P x : ℝ) : ℂ)) / (P x : ℂ) ^ 2) x := by
  let U := fun x => J x / (P x : ℂ)
  let U' := fun x => ((g x - D * U x + V x * F x) * (P x : ℂ) -
    J x * ((deriv P x : ℝ) : ℂ)) / (P x : ℂ) ^ 2
  have hU (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt U (U' x) (Icc a b) x :=
    (hs.hasDerivWithinAt_flux x hx).div
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hP x hx).1.hasDerivAt).hasDerivWithinAt)
      (Complex.ofReal_ne_zero.mpr (hP x hx).2)
  refine ⟨joinedTangentExtension a b F U, joinedTangentExtension a b U U',
    joinedTangentExtension_eqOn _ _, joinedTangentExtension_eqOn _ _, ?_, ?_⟩
  · intro x hx
    rw [joinedTangentExtension_eqOn U U' hx]
    exact hasDerivAt_joinedTangentExtension hab hs.hasDerivWithinAt_position hx
  · exact fun x hx => hasDerivAt_joinedTangentExtension hab hU hx

/-- The shell time-derivative slot uses the slow frequency, scaled by ε. -/
theorem hasDerivAt_matchedTorusPair_shellFlow (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (θ : OuterTorus) (Y : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ =>
      matchedTorusPair m (θ + outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) τ) Y z)
      (matchedTorusPair m (θ + outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) t) Y
        (Complex.I * ((ε * matchedBallFrequency m Ω ε : ℝ) : ℂ) * z)) t := by
  have h := (hasDerivAt_matchedTorusPair_physicalFlow m Ω hε θ Y z (ε * t)).comp t
    ((hasDerivAt_id' t).const_mul ε)
  simp only [mul_one, Function.comp_def, outerPhaseShift_ballPhysicalTorusVelocity_slow Ω ε] at h
  apply h.congr_deriv
  rw [show Complex.I * ((ε * matchedBallFrequency m Ω ε : ℝ) : ℂ) * z =
    (ε : ℂ) * (Complex.I * (matchedBallFrequency m Ω ε : ℂ) * z) by push_cast; ring,
    matchedTorusPair_real_mul, mul_comm ε]

/-- The unit-sphere rotation gradient equals the angular-radius-scaled
gradient multiplied by that radius. -/
theorem outerRotationGradient_one_eq_smul_radius {Rstar : ℝ} (hRstar : Rstar ≠ 0)
    (F : Space → ℝ) (y : Space) :
    outerRotationGradient 1 F y = Rstar • outerRotationGradient Rstar F y := by
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    scaledAngularWord, inv_one, one_mul]
  field_simp [hRstar]

/-- The scalar and angular multiplier traces for one actual matched Fourier
mode, at every initial phase and spherical direction. -/
theorem PhysicalJoinedDirichletMode.multiplier_interface_traces
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hε : ε ≠ 0) (hK : K ≠ 0) (hP : c.P c.xc ≠ 0)
    (hPclock : c.P c.xc = K * radialA α (v R)) (hRstar : 0 < Rstar)
    (θ : OuterTorus) (y : UnitSphere) :
    let ν := matchedBallFrequency m Ω ε
    let Fb := fun z : Space => matchedTorusPair m θ (Y z) ((R : ℂ) ^ l * f.ballAmplitude R)
    let Ub := matchedTorusPair m θ (Y y) ((radialA α (v R) : ℂ) *
      ballToShellModeSlope l ν R (radialConjugationLogRate α R / radialA α (v R))
        (radialConjugationShiftRate α (v R) / radialA α (v R)) (f.ballAmplitude R) (f.ballSlope R))
    let Vb := matchedTorusPair m θ (Y y) (Complex.I * (ν : ℂ) * ((R : ℂ) ^ l * f.ballAmplitude R))
    let Fx := fun z : Space => matchedTorusPair m θ (Y z) (f.shellAmplitude c.xc)
    let Ux := matchedTorusPair m θ (Y y) (f.shellFlux c.xc / (c.P c.xc : ℂ))
    let Vx := matchedTorusPair m θ (Y y) (Complex.I * ((ε * ν : ℝ) : ℂ) * f.shellAmplitude c.xc)
    Fb = Fx ∧ Ub = -(2 * c.P c.xc / ε) * Ux ∧ Vb = Vx / ε ∧
    ‖outerRotationGradient 1 Fb y‖ = Rstar * ‖outerRotationGradient Rstar Fx y‖ := by
  intro ν Fb Ub Vb Fx Ux Vx
  obtain ⟨hF, hU, hV⟩ := f.multiplier_interface_amplitudes hε hK hP hPclock
  have hF' : Fb = Fx := funext fun _ => congrArg (matchedTorusPair m θ _) hF
  refine ⟨hF', ?_, ?_, ?_⟩
  · dsimp only [Ub, Ux]
    rw [hU, matchedTorusPair_real_mul]
  · dsimp only [Vb, Vx]
    rw [hV, div_eq_inv_mul, ← Complex.ofReal_inv, matchedTorusPair_real_mul, div_eq_inv_mul]
  · rw [hF', outerRotationGradient_one_eq_smul_radius hRstar.ne', norm_smul,
      Real.norm_of_nonneg hRstar.le]

/-- Differentiating a modal amplitude differentiates its real evaluation at
every angle and phase. -/
theorem HasDerivAt.matchedTorusPair {u : ℝ → ℂ} {p : ℂ} {r : ℝ}
    (hu : HasDerivAt u p r) (m : ℤ × ℤ) (θ : OuterTorus) (Y : ℝ) :
    HasDerivAt (fun x => matchedTorusPair m θ Y (u x)) (matchedTorusPair m θ Y p) r :=
  hasDerivWithinAt_univ.mp (HasDerivWithinAt.matchedTorusPair hu.hasDerivWithinAt m θ Y)

/-- The scaled rotation gradient differentiates just the angular factor in
the real Fourier field of a solid harmonic. -/
theorem outerRotationGradient_matchedTorusPair (Rstar : ℝ) (m : ℤ × ℤ)
    (θ : OuterTorus) {Y : Space → ℝ} (hY : ContDiff ℝ ∞ Y) (w : ℂ) (y : Space) :
    outerRotationGradient Rstar (fun z => matchedTorusPair m θ (Y z) w) y =
      matchedTorusPair m θ 1 w • outerRotationGradient Rstar Y y := by
  apply PiLp.ext
  intro ij
  rw [show (fun z => matchedTorusPair m θ (Y z) w) = fun z => (2 * (ballTimeCharacter m θ * w).re) * Y z by
    funext z
    exact mul_comm _ _]
  simp only [outerRotationGradient, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    scaledAngularWord_const_mul Rstar _ [ij] hY, matchedTorusPair, one_mul]
  ring

/-- The actual shell position, radial and time slots, with their ordinary
derivatives and their differentiated rotation gradients, come from the
matched complex mode. The extension only serves to read derivatives at the
two shell endpoints. -/
theorem PhysicalJoinedDirichletMode.exists_shellMultiplierFields
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hε : ε ≠ 0) (ha : a < c.xc) (hY : ContDiff ℝ ∞ Y)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (hb : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.b x)
    (hq : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.q x) :
    ∃ (Fext Uext : ℝ → ℂ),
      EqOn Fext f.shellAmplitude (Icc a c.xc) ∧
      EqOn Uext (fun x => f.shellFlux x / (c.P x : ℂ)) (Icc a c.xc) ∧
      (∀ x ∈ Icc a c.xc, HasDerivAt (fun r => (c.P r : ℂ) * Uext r)
        (g x - shellFourierDrift ε (matchedBallFrequency m Ω ε) c.k c.B *
          (f.shellFlux x / (c.P x : ℂ)) + shellFourierPotential l Rstar c.b c.q x *
          f.shellAmplitude x) x) ∧
      ∀ x ∈ Icc a c.xc, ∀ θ y t,
        let ν := matchedBallFrequency m Ω ε
        let Φ := fun u r ψ (z : Space) => matchedTorusPair m ψ (Y z) (u r)
        let j := outerOrbitFields Rstar (ε • ballPhysicalTorusVelocity Ω ε)
          (Φ Fext) (Φ Uext) (Φ (fun r => Complex.I * ((ε * ν : ℝ) : ℂ) * Fext r)) θ y
        OuterHasDerivatives c j x t := by
  obtain ⟨Fext, Uext, hF, hU, hFr, hUr⟩ := f.matched.shell.exists_shellJetExtension ha hP
  refine ⟨Fext, Uext, hF, hU, ?_, ?_⟩
  · intro x hx
    have he : EqOn (fun r => (c.P r : ℂ) * Uext r) f.shellFlux (Icc a c.xc) := by
      intro r hr
      change (c.P r : ℂ) * Uext r = f.shellFlux r
      rw [hU hr, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hP r hr).2)]
    have hJ := (f.matched.shell.hasDerivWithinAt_flux x hx).congr he (he hx)
    have hD := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hP x hx).1.hasDerivAt).mul (hUr x hx)
    refine hD.congr_deriv ?_
    exact (hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha x hx)).symm.trans
      (hJ.derivWithin (uniqueDiffOn_Icc ha x hx))
  intro x hx θ y t ν Φ j
  let Θ := fun τ => θ + outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) τ
  let W := Complex.I * ((ε * ν : ℝ) : ℂ)
  have hFtime (s : ℝ) :=
    hasDerivAt_matchedTorusPair_shellFlow m Ω hε θ s (Fext x) t
  have hUtime :=
    hasDerivAt_matchedTorusPair_shellFlow m Ω hε θ (Y y) (Uext x) t
  have hGrad (u : ℝ → ℂ) (r : ℝ) (ψ : OuterTorus) :
      outerRotationGradient Rstar (Φ u r ψ) y =
        matchedTorusPair m ψ 1 (u r) • outerRotationGradient Rstar Y y :=
    outerRotationGradient_matchedTorusPair Rstar m ψ hY (u r) y
  refine ⟨(hP x hx).1, hb x hx, hq x hx,
    HasDerivAt.matchedTorusPair (hFr x hx) m (Θ t) (Y y),
    hFtime (Y y),
    (HasDerivAt.matchedTorusPair (hUr x hx) m (Θ t) (Y y)).differentiableAt,
    hUtime.differentiableAt, ?_, ?_, ?_⟩
  · have he : deriv (j.U x) t = matchedTorusPair m (Θ t) (Y y) (W * Uext x) := hUtime.deriv
    rw [he]
    exact HasDerivAt.matchedTorusPair ((hFr x hx).const_mul W) m (Θ t) (Y y)
  · have he : (fun r => j.G r t) = fun r =>
        matchedTorusPair m (Θ t) 1 (Fext r) • outerRotationGradient Rstar Y y :=
      funext fun r => hGrad Fext r (Θ t)
    rw [he]
    change HasDerivAt _ (outerRotationGradient Rstar (Φ Uext x (Θ t)) y) x
    rw [hGrad]
    exact (HasDerivAt.matchedTorusPair (hFr x hx) m (Θ t) 1).smul_const _
  · have he : j.G x = fun τ =>
        matchedTorusPair m (Θ τ) 1 (Fext x) • outerRotationGradient Rstar Y y :=
      funext fun τ => hGrad Fext x (Θ τ)
    rw [he]
    change HasDerivAt _ (outerRotationGradient Rstar (Φ (fun r => W * Fext r) x (Θ t)) y) t
    rw [hGrad (fun s => W * Fext s) x (Θ t)]
    exact (hFtime 1).smul_const _

/-- The conjugated clock amplitude of the actual regular ball mode, with the
smooth center value and the physical shift in its time character. -/
@[expose] noncomputable def PhysicalJoinedDirichletMode.ballClockAmplitude
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (rc : ℝ) (ξ q H : ℝ → ℝ) (r : ℝ) : ℂ :=
  (joinedRegularAmplitude rc ξ q r : ℂ) *
    Complex.exp (-(Complex.I * (matchedBallFrequency m Ω ε : ℂ)) * (H r : ℂ)) *
    ((ξ r : ℂ) ^ l * f.ballAmplitude (ξ r))

/-- The conjugated ball mode is smooth on the closed clock interval.
Cancellation in the physical amplitude is used before taking derivatives. -/
theorem PhysicalJoinedDirichletMode.contDiffOn_ballClockAmplitude
    {ε α a R K Rstar rc : ℝ} {v ξ q H : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hR : 0 < R) (hv : ContDiff ℝ ∞ v)
    (hden : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    (hA : ∀ r ∈ Icc (-R) R, radialA α (v r) ≠ 0)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R))
    (hξ : ContDiff ℝ ∞ ξ) (hq : ContDiff ℝ ∞ q) (hH : ContDiff ℝ ∞ H)
    (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R)) :
    ContDiffOn ℝ ∞ (f.ballClockAmplitude rc ξ q H) (Icc 0 rc) := by
  obtain ⟨h₁, h₀⟩ := contDiffOn_ballFourierCoefficients (ν := matchedBallFrequency m Ω ε)
    l hv hden hA
  have hquot := (f.regular.contDiffOn hR hh h₁ h₀).1
  have hd := Complex.ofRealCLM.contDiff.comp (contDiff_joinedRegularAmplitude (rc := rc) hξ hq)
  have hshift : ContDiff ℝ ∞
      (fun r => Complex.exp (-(Complex.I * (matchedBallFrequency m Ω ε : ℂ)) * (H r : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hH)).cexp
  have hp := (Complex.ofRealCLM.contDiff.comp hξ).pow l
  exact (hd.mul hshift).contDiffOn.mul (hp.contDiffOn.mul (hquot.comp hξ.contDiffOn hmap))

/-- The ball multiplier has zero scalar and time modes at the regular center. -/
theorem PhysicalJoinedDirichletMode.ballClockAmplitude_zero
    {ε α a R K Rstar rc : ℝ} {v ξ q H : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hξ : ξ 0 = 0) :
    f.ballClockAmplitude rc ξ q H 0 = 0 := by
  rw [PhysicalJoinedDirichletMode.ballClockAmplitude, joinedRegularAmplitude_zero hξ,
    Complex.ofReal_zero, zero_mul, zero_mul]

/-- A smooth mode on the closed ball gives the actual multiplier derivative
slots, including the ordinary radial derivatives at the matching radius. -/
theorem exists_ballMultiplierFields_of_modalAmplitude
    {rc ε : ℝ} {m : ℤ × ℤ} {Ω : ℝ × ℝ} {Y : Space → ℝ} {B : ℝ → ℂ}
    (hrc : 0 < rc) (hε : ε ≠ 0) (hY : ContDiff ℝ ∞ Y)
    (hB : ContDiffOn ℝ ∞ B (Icc 0 rc)) :
    ∃ (Fext Uext : ℝ → ℂ),
      EqOn Fext B (Icc 0 rc) ∧
      EqOn Uext (derivWithin B (Icc 0 rc)) (Icc 0 rc) ∧
      (∀ r ∈ Icc 0 rc,
        HasDerivAt Uext (derivWithin (derivWithin B (Icc 0 rc)) (Icc 0 rc) r) r) ∧
      ∀ r ∈ Icc 0 rc, ∀ θ y t,
        let ν := matchedBallFrequency m Ω ε
        let Φ := fun u s ψ (z : Space) => matchedTorusPair m ψ (Y z) (u s)
        let f := ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
          (Φ Fext) (Φ Uext) (Φ (fun s => Complex.I * (ν : ℂ) * Fext s)) θ y
        BallHasDerivatives f r t := by
  let S := Icc (0 : ℝ) rc
  let U := derivWithin B S
  let U' := derivWithin U S
  have hU := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp hB |>.2
  have hd (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt B (U r) S r :=
    (hB.differentiableOn (by simp) r hr).hasDerivWithinAt
  have hdu (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt U (U' r) S r :=
    (hU.differentiableOn (by simp) r hr).hasDerivWithinAt
  let Fext := joinedTangentExtension 0 rc B U
  let Uext := joinedTangentExtension 0 rc U U'
  refine ⟨Fext, Uext, joinedTangentExtension_eqOn B U, joinedTangentExtension_eqOn U U',
    fun r hr => hasDerivAt_joinedTangentExtension hrc hdu hr, ?_⟩
  intro r hr θ y t ν Φ f
  let Θ := fun τ => θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) τ
  let W := Complex.I * (ν : ℂ)
  have hFr : HasDerivAt Fext (Uext r) r := by
    rw [show Uext r = U r from joinedTangentExtension_eqOn U U' hr]
    exact hasDerivAt_joinedTangentExtension hrc hd hr
  have hUr : HasDerivAt Uext (U' r) r := hasDerivAt_joinedTangentExtension hrc hdu hr
  have hFtime (s : ℝ) :=
    hasDerivAt_matchedTorusPair_physicalFlow m Ω hε θ s (Fext r) t
  have hUtime :=
    hasDerivAt_matchedTorusPair_physicalFlow m Ω hε θ (Y y) (Uext r) t
  have hGrad (u : ℝ → ℂ) (s : ℝ) (ψ : OuterTorus) :
      outerRotationGradient 1 (Φ u s ψ) y =
        matchedTorusPair m ψ 1 (u s) • outerRotationGradient 1 Y y :=
    outerRotationGradient_matchedTorusPair 1 m ψ hY (u s) y
  refine ⟨HasDerivAt.matchedTorusPair hFr m (Θ t) (Y y), hFtime (Y y),
    (HasDerivAt.matchedTorusPair hUr m (Θ t) (Y y)).differentiableAt,
    hUtime.differentiableAt, ?_, ?_, ?_⟩
  · have he : deriv (f.U r) t = matchedTorusPair m (Θ t) (Y y) (W * Uext r) := hUtime.deriv
    rw [he]
    exact HasDerivAt.matchedTorusPair (hFr.const_mul W) m (Θ t) (Y y)
  · have he : (fun s => f.G s t) = fun s =>
        matchedTorusPair m (Θ t) 1 (Fext s) • outerRotationGradient 1 Y y :=
      funext fun s => hGrad Fext s (Θ t)
    rw [he]
    change HasDerivAt _ (outerRotationGradient 1 (Φ Uext r (Θ t)) y) r
    rw [hGrad]
    exact (HasDerivAt.matchedTorusPair hFr m (Θ t) 1).smul_const _
  · have he : f.G r = fun τ =>
        matchedTorusPair m (Θ τ) 1 (Fext r) • outerRotationGradient 1 Y y :=
      funext fun τ => hGrad Fext r (Θ τ)
    rw [he]
    change HasDerivAt _ (outerRotationGradient 1 (Φ (fun s => W * Fext s) r (Θ t)) y) t
    rw [hGrad (fun s => W * Fext s) r (Θ t)]
    exact (hFtime 1).smul_const _

/-- The normalized regular amplitude has unit value at the matching radius. -/
theorem joinedRegularAmplitude_base {rc : ℝ} {ξ q : ℝ → ℝ} (hξc : ξ rc ≠ 0) :
    joinedRegularAmplitude rc ξ q rc = 1 := by
  rw [joinedRegularAmplitude, sub_self, intervalIntegral.integral_same, sub_zero,
    Real.exp_zero, mul_one_div_cancel (Real.sinh_ne_zero.mpr hξc)]

/-- On the punctured ball the regular extension satisfies the physical
logarithmic amplitude equation, including at the matching radius. -/
theorem hasDerivAt_joinedRegularAmplitude
    {α rc r A : ℝ} {ξ q : ℝ → ℝ} (hq : Continuous q) (hξr : ξ r ≠ 0)
    (hξ : HasDerivAt ξ A r)
    (hq' : q r = (1 - A) * Real.coth (ξ r) + A - radialConjugationB α) :
    HasDerivAt (joinedRegularAmplitude rc ξ q)
      (joinedRegularAmplitude rc ξ q r * radialConjugationLogRate α (ξ r)) r := by
  have hi : HasDerivAt (fun s => ∫ u in s..rc, q u) (-q r) r := by
    apply (hq.integral_hasStrictDerivAt rc r).hasDerivAt.neg.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => intervalIntegral.integral_symm (f := q) rc s
  have hE := ((hξ.const_sub (ξ rc)).sub hi).exp.div_const (Real.sinh (ξ rc))
  have h := ((Real.hasDerivAt_sinh (ξ r)).comp r hξ).mul hE
  apply h.congr_deriv
  change Real.cosh (ξ r) * A * (Real.exp (ξ rc - ξ r - (∫ u in r..rc, q u)) /
    Real.sinh (ξ rc)) + Real.sinh (ξ r) *
    (Real.exp (ξ rc - ξ r - (∫ u in r..rc, q u)) * (-A - (-q r)) / Real.sinh (ξ rc)) = _
  rw [hq', joinedRegularAmplitude, radialConjugationLogRate, Real.coth_eq_cosh_div_sinh]
  have hs := Real.sinh_ne_zero.mpr hξr
  by_cases hc : Real.sinh (ξ rc) = 0
  · simp only [hc, div_zero, mul_zero, zero_mul, add_zero]
  · field_simp [hs, hc]
    ring

/-- The actual shift, based at the matching radius, is smooth. -/
theorem contDiff_radialConjugationShift {α rc : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (radialConjugationShift α rc v) := by
  have hq : ContDiff ℝ ∞ (fun r => radialConjugationShiftRate α (v r)) :=
    (contDiff_const.mul hv).sub contDiff_const
  have hd (r : ℝ) :
      HasDerivAt (radialConjugationShift α rc v) (radialConjugationShiftRate α (v r)) r :=
    (hq.continuous.integral_hasStrictDerivAt rc r).hasDerivAt
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (hd r).differentiableAt, ?_⟩
  rw [show deriv (radialConjugationShift α rc v) = fun r => radialConjugationShiftRate α (v r) from
    funext fun r => (hd r).deriv]
  exact hq

/-- The spherical Laplacian of the real modal profile is the degree
eigenvalue times that profile. -/
theorem IsSolidHarmonic.sphereLaplacian_matchedTorusPair {l : ℕ} {Y : Space → ℝ}
    (hY : IsSolidHarmonic l Y) (m : ℤ × ℤ) (θ : OuterTorus) (w : ℂ) (y : UnitSphere) :
    sphereLaplacian (fun z : UnitSphere => matchedTorusPair m θ (Y z) w) y =
      -(l : ℝ) * (l + 1) * matchedTorusPair m θ (Y y) w := by
  let d := 2 * (ballTimeCharacter m θ * w).re
  have he : (fun z : UnitSphere => matchedTorusPair m θ (Y z) w) =
      fun z : UnitSphere => d * Y z := funext fun _ => mul_comm _ _
  rw [he]
  have hd : sphereLaplacian (fun z : UnitSphere => d * Y z) y =
      d * sphereLaplacian (fun z : UnitSphere => Y z) y := by
    simp only [sphereLaplacian, sphereAngularDerivative_const_mul, ← Finset.mul_sum]
    ring
  rw [hd, hY.sphereLaplacian_eq]
  unfold matchedTorusPair d
  ring

/-- Modal evaluation is jointly continuous in radius, phase and angle
whenever its radial and angular factors are continuous. -/
theorem continuousOn_matchedTorusPair_transverse {S : Set ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u S) (m : ℤ × ℤ) {Y : Space → ℝ} (hY : Continuous Y) :
    ContinuousOn (fun z : ℝ × (OuterTorus × UnitSphere) =>
      matchedTorusPair m z.2.1 (Y z.2.2) (u z.1)) (S ×ˢ univ) := by
  have hrad : ContinuousOn (fun z : ℝ × (OuterTorus × UnitSphere) => u z.1) (S ×ˢ univ) :=
    hu.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hphase : Continuous (fun z : ℝ × (OuterTorus × UnitSphere) => ballTimeCharacter m z.2.1) :=
    (ballTimeCharacter m).continuous.comp (continuous_fst.comp continuous_snd)
  have hang : Continuous (fun z : ℝ × (OuterTorus × UnitSphere) => Y z.2.2) :=
    hY.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  exact hang.continuousOn.mul (continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn (hphase.continuousOn.mul hrad)))

/-- The rotation gradients of the actual modal profiles are jointly
continuous on the radial strip. -/
theorem continuousOn_outerRotationGradient_matchedTorusPair_transverse
    {S : Set ℝ} {u : ℝ → ℂ} (hu : ContinuousOn u S) (Rstar : ℝ)
    (m : ℤ × ℤ) {Y : Space → ℝ} (hY : ContDiff ℝ ∞ Y) :
    ContinuousOn (fun z : ℝ × (OuterTorus × UnitSphere) =>
      outerRotationGradient Rstar (fun y => matchedTorusPair m z.2.1 (Y y) (u z.1)) z.2.2)
      (S ×ˢ univ) := by
  have hgrad : Continuous (outerRotationGradient Rstar Y) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro ij
    exact ((contDiff_angular_derivative hY ij.1 ij.2).continuous.const_mul _).const_mul _
  have hcoe : Continuous (fun z : ℝ × (OuterTorus × UnitSphere) => (z.2.2 : Space)) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  refine ((continuousOn_matchedTorusPair_transverse hu m
    (continuous_const (y := (1 : ℝ)))).smul (hgrad.comp hcoe).continuousOn).congr ?_
  intro z _
  exact outerRotationGradient_matchedTorusPair Rstar m z.2.1 hY (u z.1) z.2.2

/-- In the physical clock, the radial derivative of the normalized mode has
the physical radial contribution, the logarithmic-amplitude contribution,
and the derivative of the shift along the physical time flow. -/
theorem PhysicalJoinedDirichletMode.hasDerivWithinAt_ballClockAmplitude
    {ε α a R K Rstar rc r : ℝ} {v ξ q H : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    {S : Set ℝ} (hmap : MapsTo ξ S (Icc (-R) R)) (hr : r ∈ S)
    (hq : Continuous q) (hξr : ξ r ≠ 0)
    (hξ : HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hq' : q r = (1 - radialA α (v (ξ r))) * Real.coth (ξ r) +
      radialA α (v (ξ r)) - radialConjugationB α)
    (hH : HasDerivAt H (radialConjugationShiftRate α (v (ξ r))) r) :
    let ν := matchedBallFrequency m Ω ε
    let d := joinedRegularAmplitude rc ξ q r
    let A := radialA α (v (ξ r))
    let L := radialConjugationLogRate α (ξ r)
    let T := radialConjugationShiftRate α (v (ξ r))
    let F := (ξ r : ℂ) ^ l * f.ballAmplitude (ξ r)
    let U := (l : ℂ) * (ξ r : ℂ) ^ (l - 1) * f.ballAmplitude (ξ r) +
      (ξ r : ℂ) ^ l * f.ballSlope (ξ r)
    HasDerivWithinAt (f.ballClockAmplitude rc ξ q H)
      ((d : ℂ) * Complex.exp (-(Complex.I * (ν : ℂ)) * (H r : ℂ)) *
        ((A : ℂ) * U + ((L : ℂ) - Complex.I * (ν : ℂ) * (T : ℂ)) * F)) S r := by
  intro ν d A L T F U
  have hd := hasDerivAt_joinedRegularAmplitude (rc := rc) hq hξr hξ hq'
  have hdC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd
  have hHC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hH
  have hex := ((hHC.const_mul (-(Complex.I * (ν : ℂ)))).cexp)
  have hξC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hξ
  have hpow := (hξC.pow l).hasDerivWithinAt (s := S)
  have hup := (f.regular.hasDerivWithinAt_position _ (hmap hr)).scomp r hξ.hasDerivWithinAt hmap
  have he := ((hdC.mul hex).hasDerivWithinAt (s := S)).mul (hpow.mul hup)
  apply he.congr_deriv
  simp only [d, A, L, T, F, U, Function.comp_apply, Pi.mul_apply, Pi.pow_apply,
    Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.real_smul]
  ring

/-- Changing the base radius of the normalized Fourier amplitude multiplies
the amplitude by a constant. This allows the interior modal equation to be
used up to a ball whose given regular solution ends exactly at the interface. -/
theorem normalizedBallModeFactor_eq_mul_of_le
    {α ν r r₁ rc T : ℝ} {v ξ : ℝ → ℝ}
    (hr : r ∈ Ioo 0 T) (h₁ : r₁ ∈ Ioo 0 T) (hc : rc ∈ Ioo 0 T)
    (hv : Continuous v) (hξ : Continuous ξ) (hpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) :
    normalizedBallModeFactor α ν rc v ξ r =
      normalizedBallModeFactor α ν rc v ξ r₁ * normalizedBallModeFactor α ν r₁ v ξ r := by
  let L := fun s => radialConjugationLogRate α (ξ s)
  let H := fun s => radialConjugationShiftRate α (v (ξ s))
  have hL : ContinuousOn L (Ioo 0 T) := by
    have hct : ContinuousOn Real.coth (Ioi (0 : ℝ)) := by
      rw [show Real.coth = fun x => Real.cosh x / Real.sinh x from funext Real.coth_eq_cosh_div_sinh]
      exact Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
        (fun _ hx => (Real.sinh_pos_iff.mpr hx).ne')
    exact (hct.comp hξ.continuousOn hpos).sub continuousOn_const
  have hH : Continuous H := (continuous_const.mul (hv.comp hξ)).sub continuous_const
  have hint (a b : ℝ) (ha : a ∈ Ioo 0 T) (hb : b ∈ Ioo 0 T) : IntervalIntegrable L volume a b :=
    (hL.mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable
  have heL : (∫ s in rc..r₁, L s) + (∫ s in r₁..r, L s) = ∫ s in rc..r, L s :=
    intervalIntegral.integral_add_adjacent_intervals (hint rc r₁ hc h₁) (hint r₁ r h₁ hr)
  have heH : (∫ s in rc..r₁, H s) + (∫ s in r₁..r, H s) = ∫ s in rc..r, H s :=
    intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable _ _) (hH.intervalIntegrable _ _)
  change ((Real.exp (∫ s in rc..r, L s) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (ν : ℂ)) * ((∫ s in rc..r, H s : ℝ) : ℂ)) =
    (((Real.exp (∫ s in rc..r₁, L s) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (ν : ℂ)) * ((∫ s in rc..r₁, H s : ℝ) : ℂ))) *
      (((Real.exp (∫ s in r₁..r, L s) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (ν : ℂ)) * ((∫ s in r₁..r, H s : ℝ) : ℂ)))
  rw [← heL, ← heH, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_add,
    mul_add, Complex.exp_add]
  ring

/-- The actual regular clock amplitude satisfies the conjugated radial
Fourier equation at every interior radius. -/
theorem PhysicalJoinedDirichletMode.ballClockAmplitude_modalEquation
    {ε α a R K Rstar rc T : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R))
    (hα : 0 < α) (hR : 0 < R) (hc : rc ∈ Ioo 0 T)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (hmono : StrictMonoOn ξ (Icc 0 rc))
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (hq : ∀ u ∈ Ioc 0 rc,
      q u = (1 - radialA α (v (ξ u))) * Real.coth (ξ u) +
        radialA α (v (ξ u)) - radialConjugationB α)
    {r : ℝ} (hr : r ∈ Ioo 0 rc) :
    let A := fun r => radialA α (v (ξ r))
    let ν := matchedBallFrequency m Ω ε
    let b := localizedBallCoefficients α ξ A
    let H := radialConjugationShift α rc (v ∘ ξ)
    let B := f.ballClockAmplitude rc ξ q H
    deriv (deriv B) r +
      ((2 * b.B : ℝ) + Complex.I * ((-2 * b.s * ν : ℝ) : ℂ)) * deriv B r -
      ((l : ℝ) * (l + 1) * b.C r + b.Q r : ℝ) * B r =
      normalizedBallModeFactor α ν rc v ξ r * ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r)) := by
  intro A ν b H B
  obtain ⟨r₁, hr₁, h₁c⟩ := exists_between hr.2
  have h₁ : r₁ ∈ Ioo 0 T := ⟨hr.1.trans hr₁, h₁c.trans hc.2⟩
  have hξR : MapsTo ξ (Icc 0 r₁) (Ioo (-R) R) := by
    intro s hs
    have hsc : s ∈ Icc 0 rc := ⟨hs.1, hs.2.trans h₁c.le⟩
    have hlow : 0 ≤ ξ s := hξ₀ ▸ hmono.monotoneOn ⟨le_rfl, hc.1.le⟩ hsc hs.1
    exact ⟨(neg_lt_zero.mpr hR).trans_le hlow,
      (hmono hsc ⟨hc.1.le, le_rfl⟩ (hs.2.trans_lt h₁c)).trans_eq hξc⟩
  obtain ⟨w, p, hw, _, he⟩ := f.regular.exists_normalized_ball_mode hh hα h₁ hv ho
    hξ hξ₀ hξpos hξR hden hA hdenClock hclock hode
  let z := normalizedBallModeFactor α ν rc v ξ r₁
  have hB (s : ℝ) (hs : s ∈ Ioo 0 r₁) : B s = z * w s := by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans h₁.2⟩
    have hsc : s ∈ Ioc 0 rc := ⟨hs.1, (hs.2.trans h₁c).le⟩
    have hz : Continuous (v ∘ ξ) := hv.continuous.comp hξ.continuous
    have hAv : ContinuousOn A (Icc s rc) :=
      (Continuous.continuousOn (continuous_const.sub (continuous_const.mul (hz.pow 2)))).div
        ((continuous_const.sub (hz.pow 2)).continuousOn)
        (fun u hu => hdenClock u ⟨hs.1.le.trans hu.1, hu.2.trans hc.2.le⟩)
    have hd := joinedRegularAmplitude_eq_radialConjugationAmplitude hsc.2
      (fun u hu => hξpos ⟨hs.1.trans_le hu.1, hu.2.trans_lt hc.2⟩) hAv
      (fun u hu => hclock u ⟨hs.1.trans_le hu.1, hu.2.trans_lt hc.2⟩)
      (fun u hu => hq u ⟨hs.1.trans_le hu.1, hu.2⟩)
    calc
      B s = normalizedBallModeFactor α ν rc v ξ s * ((ξ s : ℂ) ^ l * f.ballAmplitude (ξ s)) := by
        dsimp only [B, PhysicalJoinedDirichletMode.ballClockAmplitude, H, normalizedBallModeFactor]
        rw [hd]
      _ = z * w s := by
        rw [normalizedBallModeFactor_eq_mul_of_le hsT h₁ hc hv.continuous hξ.continuous hξpos,
          he s (Ioo_subset_Ioc_self hs), mul_assoc]
  have hvel (s : ℝ) (hs : s ∈ Ioo 0 r₁) : HasDerivAt B (z * p s) s := by
    obtain ⟨a', p', ha', hwp, hp', heq⟩ := hw.equation s hs
    exact (hwp.const_mul z).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (fun u hu => hB u hu))
  have hrs : r ∈ Ioo 0 r₁ := ⟨hr.1, hr₁⟩
  obtain ⟨a', p', ha', hwp, hp', heq⟩ := hw.equation r hrs
  have ha₀ : a' = 0 := ha'.deriv.symm.trans (deriv_const r 1)
  have hder : deriv B r = z * p r := (hvel r hrs).deriv
  have hder' : deriv (deriv B) r = z * p' :=
    ((hp'.const_mul z).congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr₁)
      (fun s hs => (hvel s hs).deriv))).deriv
  rw [hder', hder, hB r hrs,
    normalizedBallModeFactor_eq_mul_of_le ⟨hr.1, hr.2.trans hc.2⟩ h₁ hc
      hv.continuous hξ.continuous hξpos]
  rw [ha₀] at heq
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul] at heq
  change _ = z * normalizedBallModeFactor α ν r₁ v ξ r * _
  linear_combination z * heq

/-- Real Fourier evaluation preserves addition of complex amplitudes. -/
theorem matchedTorusPair_add_amplitude (m : ℤ × ℤ) (θ : OuterTorus) (Y : ℝ) (u v : ℂ) :
    matchedTorusPair m θ Y (u + v) =
      matchedTorusPair m θ Y u + matchedTorusPair m θ Y v := by
  simp only [matchedTorusPair, mul_add, Complex.add_re]

/-- Real Fourier evaluation preserves subtraction of complex amplitudes. -/
theorem matchedTorusPair_sub_amplitude (m : ℤ × ℤ) (θ : OuterTorus) (Y : ℝ) (u v : ℂ) :
    matchedTorusPair m θ Y (u - v) =
      matchedTorusPair m θ Y u - matchedTorusPair m θ Y v := by
  simp only [matchedTorusPair, mul_sub, Complex.sub_re]

/-- The ball multiplier operator on a real Fourier pair is the real evaluation
of the normalized complex radial operator. Its mixed derivative follows the
physical time flow through the chosen initial phase. -/
theorem BallCoefficients.operator_ballOrbitFields_modal
    (b : BallCoefficients) {ε r : ℝ} {m : ℤ × ℤ} {Ω : ℝ × ℝ}
    {l : ℕ} {Y : Space → ℝ} {F U : ℝ → ℂ} {U' : ℂ}
    (hε : ε ≠ 0) (hY : IsSolidHarmonic l Y) (hU : HasDerivAt U U' r)
    (θ : OuterTorus) (y : UnitSphere) (t : ℝ) :
    let Ωb := ballPhysicalTorusVelocity Ω ε
    let ν := matchedBallFrequency m Ω ε
    let Φ := fun u x ψ (z : Space) => matchedTorusPair m ψ (Y z) (u x)
    let f := ballOrbitFields Ωb (Φ F) (Φ U)
      (Φ (fun x => Complex.I * (ν : ℂ) * F x)) θ y
    b.operator f r t = matchedTorusPair m (θ + outerPhaseShift Ωb t) (Y y)
      (U' + ((2 * b.B : ℝ) + Complex.I * ((-2 * b.s * ν : ℝ) : ℂ)) * U r -
        ((l : ℝ) * (l + 1) * b.C r + b.Q r : ℝ) * F r) := by
  intro Ωb ν Φ f
  let σ := θ + outerPhaseShift Ωb t
  let E := matchedTorusPair m σ (Y y)
  have hrad : deriv (fun s => f.U s t) r = E U' :=
    (HasDerivAt.matchedTorusPair hU m σ (Y y)).deriv
  have htime : deriv (f.U r) t = E (Complex.I * (ν : ℂ) * U r) :=
    (hasDerivAt_matchedTorusPair_physicalFlow m Ω hε θ (Y y) (U r) t).deriv
  have hlap : f.lap r t = -(l : ℝ) * (l + 1) * E (F r) :=
    hY.sphereLaplacian_matchedTorusPair m σ (F r) y
  rw [BallCoefficients.operator, hrad, htime, hlap]
  change E U' + 2 * b.B * E (U r) - 2 * b.s * E (Complex.I * (ν : ℂ) * U r) +
      b.C r * (-(l : ℝ) * (l + 1) * E (F r)) - b.Q r * E (F r) = _
  have hd : U' + ((2 * b.B : ℝ) + Complex.I * ((-2 * b.s * ν : ℝ) : ℂ)) * U r -
      ((l : ℝ) * (l + 1) * b.C r + b.Q r : ℝ) * F r =
      U' + (((2 * b.B : ℝ) : ℂ) * U r - ((2 * b.s : ℝ) : ℂ) * (Complex.I * (ν : ℂ) * U r)) -
      ((l : ℝ) * (l + 1) * b.C r + b.Q r : ℝ) * F r := by
    push_cast
    ring
  rw [hd]
  simp only [E, matchedTorusPair_add_amplitude, matchedTorusPair_sub_amplitude,
    matchedTorusPair_real_mul]
  ring

/-- The shell multiplier operator is the real evaluation of the complex
flux equation, with the slow-frequency eigenvalue and scaled spherical Laplacian. -/
theorem OuterCoefficients.operator_outerOrbitFields_modal
    (c : OuterCoefficients) {x Rstar : ℝ} {m : ℤ × ℤ} {Ω : ℝ × ℝ}
    {l : ℕ} {Y : Space → ℝ} {F U : ℝ → ℂ} {J' : ℂ}
    (hε : c.eps ≠ 0) (hY : IsSolidHarmonic l Y)
    (hJ : HasDerivAt (fun r => (c.P r : ℂ) * U r) J' x)
    (θ : OuterTorus) (y : UnitSphere) (t : ℝ) :
    let Ωx := c.eps • ballPhysicalTorusVelocity Ω c.eps
    let ν := matchedBallFrequency m Ω c.eps
    let Φ := fun u r ψ (z : Space) => matchedTorusPair m ψ (Y z) (u r)
    let f := outerOrbitFields Rstar Ωx (Φ F) (Φ U)
      (Φ (fun r => Complex.I * ((c.eps * ν : ℝ) : ℂ) * F r)) θ y
    c.operator f x t = matchedTorusPair m (θ + outerPhaseShift Ωx t) (Y y)
      (J' + shellFourierDrift c.eps ν c.k c.B * U x -
        shellFourierPotential l Rstar c.b c.q x * F x) := by
  intro Ωx ν Φ f
  let σ := θ + outerPhaseShift Ωx t
  let E := matchedTorusPair m σ (Y y)
  have hrad : deriv (fun r => c.P r * f.U r t) x = E J' := by
    have hd := HasDerivAt.matchedTorusPair hJ m σ (Y y)
    dsimp only [f, outerOrbitFields, Φ, σ]
    simpa only [matchedTorusPair_real_mul] using hd.deriv
  have htime : deriv (f.U x) t = E (Complex.I * ((c.eps * ν : ℝ) : ℂ) * U x) :=
    (hasDerivAt_matchedTorusPair_shellFlow m Ω hε θ (Y y) (U x) t).deriv
  have hlap : f.lap x t = (Rstar ^ 2)⁻¹ * (-(l : ℝ) * (l + 1) * E (F x)) :=
    congrArg ((Rstar ^ 2)⁻¹ * ·) (hY.sphereLaplacian_matchedTorusPair m σ (F x) y)
  rw [OuterCoefficients.operator, hrad, htime, hlap]
  change E J' + c.k * E (Complex.I * ((c.eps * ν : ℝ) : ℂ) * U x) -
      c.eps * c.B * E (U x) + c.b x / 4 * ((Rstar ^ 2)⁻¹ * (-(l : ℝ) * (l + 1) * E (F x))) -
      c.q x * E (F x) = _
  have hd : J' + shellFourierDrift c.eps ν c.k c.B * U x -
      shellFourierPotential l Rstar c.b c.q x * F x =
      J' + ((c.k : ℂ) * (Complex.I * ((c.eps * ν : ℝ) : ℂ) * U x) -
        ((c.eps * c.B : ℝ) : ℂ) * U x) - shellFourierPotential l Rstar c.b c.q x * F x := by
    unfold shellFourierDrift
    push_cast
    ring
  rw [hd]
  simp only [E, matchedTorusPair_add_amplitude, matchedTorusPair_sub_amplitude,
    matchedTorusPair_real_mul, shellFourierPotential, div_eq_mul_inv, mul_inv]
  ring

/-- Joint radial and angular smoothness of the actual first multiplier.
Using the squared ambient norm keeps the cutoff smooth at the cap center. -/
theorem contDiff_localizedBallWeight_joint
    {ε rc : ℝ} {N : ℕ} {ψ ξ γ : ℝ → ℝ} (ystar : Space)
    (hψ : ContDiff ℝ ∞ ψ) (hξ : ContDiff ℝ ∞ ξ) (hγ : ContDiff ℝ ∞ γ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => localizedBallWeight ε rc N ψ ξ γ ystar z.1 z.2) := by
  let q := fun z : ℝ × Space => ε ^ (2 * N) * ‖z.2 - ystar‖ ^ 2 *
    (ψ (ξ z.1) * Real.exp ((2 - 2 * ε ^ 3) * ξ z.1))
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))).mul
      ((hψ.comp (hξ.comp contDiff_fst)).mul
        (Real.contDiff_exp.comp (contDiff_const.mul (hξ.comp contDiff_fst))))
  have he : ContDiff ℝ ∞ (fun r => ∫ u in rc..r, γ u) := by
    have hd (r : ℝ) := (hγ.continuous.integral_hasStrictDerivAt rc r).hasDerivAt
    refine contDiff_infty_iff_deriv.mpr ⟨fun r => (hd r).differentiableAt, ?_⟩
    rw [show deriv (fun r => ∫ u in rc..r, γ u) = γ from funext fun r => (hd r).deriv]
    exact hγ
  have heps : 0 ≤ ε ^ (2 * N) := by rw [pow_mul]; positivity
  have hpos (z : ℝ × Space) : 0 < 1 + q z :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg heps (sq_nonneg _)) (mul_nonneg (hψ₀ _) (Real.exp_pos _).le))
  have h := ((contDiff_const (c := ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2)).mul
    (((contDiff_const (c := (1 : ℝ))).add hq).inv (fun z => (hpos z).ne'))).mul
    (Real.contDiff_exp.comp (he.comp contDiff_fst))
  convert h using 1
  funext z
  simp only [localizedBallWeight, radialWeight, radialWeightRho, radialWeightCutoff, q,
    Pi.inv_apply, Function.comp_apply]
  rw [intervalIntegral.integral_symm (f := γ) rc z.1, neg_neg]

/-- Joint radial and angular smoothness of the interface multiplier with its
actual squared chord weight. -/
theorem contDiff_localizedBallRadialWeight_joint (ε P rc ξc : ℝ) (N : ℕ)
    (ystar : Space) :
    ContDiff ℝ ∞
      (fun z : ℝ × Space => localizedBallRadialWeight ε P rc ξc N ystar z.1 z.2) := by
  unfold localizedBallRadialWeight ballRadialMultiplier ballRadialEnvelope
  have hρ : ContDiff ℝ ∞ (fun y : Space => ballInterfaceRho ε N ξc y ystar) := by
    unfold ballInterfaceRho
    have hd : ContDiff ℝ ∞ (fun y : Space => ‖y - ystar‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact (contDiff_const.add (contDiff_const.mul hd)).inv (fun _ => by positivity)
  have hrad : ContDiff ℝ ∞ (fun z : ℝ × Space => z.1 - rc) := contDiff_fst.sub contDiff_const
  exact ((contDiff_const.mul (hρ.comp contDiff_snd)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul hrad))).mul
    ((contDiff_ballRadialCutoff ε).comp hrad)

/-- The value and radial derivative of the actual conjugated ball amplitude
at the matching radius. -/
theorem PhysicalJoinedDirichletMode.ballClockAmplitude_interface
    {ε α a R K Rstar rc : ℝ} {v ξ q H : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hrc : 0 < rc) (hξc : ξ rc = R) (hR : R ≠ 0)
    (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R)) (hq : Continuous q)
    (hξ : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (hq' : q rc = (1 - radialA α (v (ξ rc))) * Real.coth (ξ rc) +
      radialA α (v (ξ rc)) - radialConjugationB α)
    (hH : HasDerivAt H (radialConjugationShiftRate α (v (ξ rc))) rc) (hH₀ : H rc = 0)
    (hA : radialA α (v R) ≠ 0) :
    let ν := matchedBallFrequency m Ω ε
    let B := f.ballClockAmplitude rc ξ q H
    B rc = (R : ℂ) ^ l * f.ballAmplitude R ∧
      derivWithin B (Icc 0 rc) rc = (radialA α (v R) : ℂ) *
        ballToShellModeSlope l ν R (radialConjugationLogRate α R / radialA α (v R))
          (radialConjugationShiftRate α (v R) / radialA α (v R)) (f.ballAmplitude R) (f.ballSlope R) := by
  intro ν B
  have hR' : ξ rc ≠ 0 := hξc ▸ hR
  have hd : joinedRegularAmplitude rc ξ q rc = 1 := joinedRegularAmplitude_base hR'
  have hm : rc ∈ Icc (0 : ℝ) rc := ⟨hrc.le, le_rfl⟩
  have hder := (f.hasDerivWithinAt_ballClockAmplitude (rc := rc) hmap hm hq hR' hξ hq' hH).derivWithin
    (uniqueDiffOn_Icc hrc rc hm)
  constructor
  · simp only [B, PhysicalJoinedDirichletMode.ballClockAmplitude, hd, hξc, hH₀,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, one_mul]
  · change derivWithin (f.ballClockAmplitude rc ξ q H) (Icc 0 rc) rc = _
    rw [hder]
    simp only [hd, hH₀, hξc, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul, ballToShellModeSlope, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hA]
    ring

/-- The actual modal shell multiplier fields solve the exact shell operator
with their given radial and time derivative slots, at every initial phase. -/
theorem PhysicalJoinedDirichletMode.exists_shellMultiplierSolution
    {α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode c.eps α a R K Rstar v c m Ω l Y h g)
    (hε : c.eps ≠ 0) (ha : a < c.xc) (hY : IsSolidHarmonic l Y)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (hb : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.b x)
    (hq : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.q x) :
    ∃ (Fext Uext : ℝ → ℂ),
      EqOn Fext f.shellAmplitude (Icc a c.xc) ∧
      EqOn Uext (fun x => f.shellFlux x / (c.P x : ℂ)) (Icc a c.xc) ∧
      (∀ θ y, matchedTorusPair m θ (Y y) (Fext a) = 0) ∧
      ∀ x ∈ Icc a c.xc, ∀ θ y t,
        let Ωx := c.eps • ballPhysicalTorusVelocity Ω c.eps
        let ν := matchedBallFrequency m Ω c.eps
        let Φ := fun u r ψ (z : Space) => matchedTorusPair m ψ (Y z) (u r)
        let j := outerOrbitFields Rstar Ωx
          (Φ Fext) (Φ Uext) (Φ (fun r => Complex.I * ((c.eps * ν : ℝ) : ℂ) * Fext r)) θ y
        OuterHasDerivatives c j x t ∧
        c.operator j x t = matchedTorusPair m (θ + outerPhaseShift Ωx t) (Y y) (g x) := by
  obtain ⟨Fext, Uext, hF, hU, hJ, hj⟩ :=
    f.exists_shellMultiplierFields hε ha hY.contDiff hP hb hq
  refine ⟨Fext, Uext, hF, hU, ?_, ?_⟩
  · intro θ y
    rw [hF (show a ∈ Icc a c.xc from ⟨le_rfl, ha.le⟩), f.dirichlet]
    simp only [matchedTorusPair, mul_zero, Complex.zero_re]
  · intro x hx θ y t Ωx ν Φ j
    refine ⟨hj x hx θ y t, ?_⟩
    have h := c.operator_outerOrbitFields_modal (Rstar := Rstar) (m := m) (Ω := Ω)
      hε hY (F := Fext) (hJ x hx) θ y t
    change c.operator j x t = _ at h
    rw [h, hU hx, hF hx]
    congr 1
    ring

/-- The actual ball multiplier fields solve the exact conjugated equation
with all first-order derivative compatibilities and the regular center value. -/
theorem PhysicalJoinedDirichletMode.exists_ballMultiplierSolution
    {ε α a R K Rstar rc T : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hε : ε ≠ 0) (hY : IsSolidHarmonic l Y) (hh : ContDiffOn ℝ ∞ h (Icc (-R) R))
    (hα : 0 < α) (hR : 0 < R) (hc : rc ∈ Ioo 0 T)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hξ : ContDiff ℝ ∞ ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (hmono : StrictMonoOn ξ (Icc 0 rc))
    (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ u ∈ Ioc 0 rc,
      q u = (1 - radialA α (v (ξ u))) * Real.coth (ξ u) +
        radialA α (v (ξ u)) - radialConjugationB α) :
    let H := radialConjugationShift α rc (v ∘ ξ)
    let B := f.ballClockAmplitude rc ξ q H
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    ∃ (Fext Uext : ℝ → ℂ),
      EqOn Fext B (Icc 0 rc) ∧ EqOn Uext (derivWithin B (Icc 0 rc)) (Icc 0 rc) ∧
      Fext 0 = 0 ∧
      ∀ r ∈ Icc 0 rc, ∀ θ y t,
        let Ωb := ballPhysicalTorusVelocity Ω ε
        let ν := matchedBallFrequency m Ω ε
        let Φ := fun u s ψ (z : Space) => matchedTorusPair m ψ (Y z) (u s)
        let j := ballOrbitFields Ωb (Φ Fext) (Φ Uext)
          (Φ (fun s => Complex.I * (ν : ℂ) * Fext s)) θ y
        BallHasDerivatives j r t ∧ (r ∈ Ioo 0 rc →
          b.operator j r t = matchedTorusPair m (θ + outerPhaseShift Ωb t) (Y y)
            (normalizedBallModeFactor α ν rc v ξ r * ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r)))) := by
  intro H B A b
  have hH : ContDiff ℝ ∞ H := contDiff_radialConjugationShift (hv.comp hξ)
  have hB := f.contDiffOn_ballClockAmplitude hR hv hden hA hh hξ hqs hH hmap
  obtain ⟨Fext, Uext, hF, hU, hUr, hj⟩ :=
    exists_ballMultiplierFields_of_modalAmplitude (m := m) (Ω := Ω) hc.1 hε hY.contDiff hB
  refine ⟨Fext, Uext, hF, hU, ?_, ?_⟩
  · rw [hF (show (0 : ℝ) ∈ Icc 0 rc from ⟨le_rfl, hc.1.le⟩)]
    exact f.ballClockAmplitude_zero hξ₀
  · intro r hr θ y t Ωb ν Φ j
    refine ⟨hj r hr θ y t, ?_⟩
    intro hri
    have hUeq : Uext =ᶠ[nhds r] deriv B := by
      apply Filter.mem_of_superset (Ioo_mem_nhds hri.1 hri.2)
      intro s hs
      change Uext s = deriv B s
      rw [hU (Ioo_subset_Icc_self hs),
        derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self)]
    have hUr' : HasDerivAt Uext (deriv (deriv B) r) r :=
      (hUr r hr).congr_deriv ((hUr r hr).deriv.symm.trans hUeq.deriv_eq)
    have hop := b.operator_ballOrbitFields_modal (m := m) (Ω := Ω) hε hY (F := Fext) hUr' θ y t
    change b.operator j r t = _ at hop
    rw [hop, hF hr, hUeq.eq_of_nhds]
    congr 1
    exact f.ballClockAmplitude_modalEquation hh hα hR hc hv ho (hξ.of_le (by simp)) hξ₀ hξc
      hξpos hmono hden hA hdenClock hclock hode hq hri

/-- A radial field vanishing at the center has a uniform linear bound when
its one-sided radial derivative is continuous jointly with the transverse data. -/
theorem exists_uniform_norm_axisTaylor_le {Z E : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {rc : ℝ} {F U : ℝ → Z → E}
    (h₀ : ∀ z, F 0 z = 0)
    (hF : ∀ r ∈ Icc 0 rc, ∀ z,
      HasDerivWithinAt (fun x => F x z) (U r z) (Icc 0 rc) r)
    (hU : ContinuousOn (fun x : ℝ × Z => U x.1 x.2) (Icc 0 rc ×ˢ univ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc 0 rc, ∀ z, ‖F r z‖ ≤ M * r := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hU
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro r hr z
  exact norm_radial_jet_le_mul_of_hasDerivWithinAt h₀ (fun z r hr => hF r hr z)
    (fun z s hs => (hM (s, z) ⟨⟨hs.1, hs.2.le⟩, mem_univ _⟩).trans (le_max_right _ _)) z r hr

/-- Uniform center bounds for the actual scalar, time, gradient and Laplacian
profiles of a smooth modal amplitude with zero center value. -/
theorem exists_uniform_norm_ballModal_jets_le
    {rc ε : ℝ} {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {F : ℝ → ℂ}
    (hrc : 0 < rc) (hY : IsSolidHarmonic l Y)
    (hF : ContDiffOn ℝ ∞ F (Icc 0 rc)) (h₀ : F 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc 0 rc, ∀ θ : OuterTorus, ∀ y : UnitSphere,
      ‖matchedTorusPair m θ (Y y) (F r)‖ ≤ M * r ∧
      ‖matchedTorusPair m θ (Y y) (Complex.I * (matchedBallFrequency m Ω ε : ℂ) * F r)‖ ≤ M * r ∧
      ‖outerRotationGradient 1 (fun z => matchedTorusPair m θ (Y z) (F r)) y‖ ≤ M * r ∧
      ‖sphereLaplacian (fun z : UnitSphere => matchedTorusPair m θ (Y z) (F r)) y‖ ≤ M * r := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let U := derivWithin F (Icc 0 rc)
  let W := Complex.I * (matchedBallFrequency m Ω ε : ℂ)
  let e := fun (u : ℝ → ℂ) (r : ℝ) (z : OuterTorus × UnitSphere) =>
    matchedTorusPair m z.1 (Y z.2) (u r)
  have hU : ContinuousOn U (Icc 0 rc) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp hF).2.continuousOn
  have hd (r : ℝ) (hr : r ∈ Icc 0 rc) : HasDerivWithinAt F (U r) (Icc 0 rc) r :=
    (hF.differentiableOn (by simp) r hr).hasDerivWithinAt
  have hzero (z : OuterTorus × UnitSphere) : e F 0 z = 0 := by
    simp only [e, h₀, matchedTorusPair, mul_zero, Complex.zero_re]
  obtain ⟨MF, hMF₀, hMF⟩ := exists_uniform_norm_axisTaylor_le (F := e F) (U := e U)
    hzero (fun r hr z => HasDerivWithinAt.matchedTorusPair (hd r hr) m z.1 (Y z.2))
    (continuousOn_matchedTorusPair_transverse hU m hY.contDiff.continuous)
  have hvzero (z : OuterTorus × UnitSphere) : e (fun r => W * F r) 0 z = 0 := by
    simp only [e, h₀, matchedTorusPair, mul_zero, Complex.zero_re]
  obtain ⟨MV, _, hMV⟩ := exists_uniform_norm_axisTaylor_le
    (F := e (fun r => W * F r)) (U := e (fun r => W * U r)) hvzero
    (fun r hr z => HasDerivWithinAt.matchedTorusPair ((hd r hr).const_mul W) m z.1 (Y z.2))
    (continuousOn_matchedTorusPair_transverse (continuousOn_const.mul hU) m hY.contDiff.continuous)
  let G := fun (u : ℝ → ℂ) (r : ℝ) (z : OuterTorus × UnitSphere) =>
    outerRotationGradient 1 (fun y => matchedTorusPair m z.1 (Y y) (u r)) z.2
  have hG (u : ℝ → ℂ) (r : ℝ) (z : OuterTorus × UnitSphere) :
      G u r z = matchedTorusPair m z.1 1 (u r) • outerRotationGradient 1 Y z.2 :=
    outerRotationGradient_matchedTorusPair 1 m z.1 hY.contDiff (u r) z.2
  have hgzero (z : OuterTorus × UnitSphere) : G F 0 z = 0 := by
    simp only [hG, h₀, matchedTorusPair, mul_zero, Complex.zero_re, zero_smul]
  obtain ⟨MG, _, hMG⟩ := exists_uniform_norm_axisTaylor_le (F := G F) (U := G U)
    hgzero (fun r hr z => by
      simp_rw [hG]
      exact (HasDerivWithinAt.matchedTorusPair (hd r hr) m z.1 1).smul_const _)
    (continuousOn_outerRotationGradient_matchedTorusPair_transverse hU 1 m hY.contDiff)
  let L := -(l : ℝ) * (l + 1)
  refine ⟨max MF (max MV (max MG (‖L‖ * MF))), hMF₀.trans (le_max_left _ _), ?_⟩
  intro r hr θ y
  have hL (x : ℝ) : sphereLaplacian (fun z : UnitSphere => matchedTorusPair m θ (Y z) (F x)) y =
      L * e F x (θ, y) := hY.sphereLaplacian_matchedTorusPair m θ (F x) y
  refine ⟨(hMF r hr (θ, y)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1),
    (hMV r hr (θ, y)).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr.1),
    (hMG r hr (θ, y)).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hr.1), ?_⟩
  rw [hL, norm_mul]
  calc
    _ ≤ ‖L‖ * (MF * r) := mul_le_mul_of_nonneg_left (hMF r hr (θ, y)) (norm_nonneg L)
    _ = (‖L‖ * MF) * r := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hr.1

/-- Undoing the normalized ball source multiplies by the inverse amplitude
and clock Jacobian. The remaining source is exactly the physical Fourier
source at the inversely shifted phase. -/
theorem matchedTorusPair_normalizedBallModeSource_div
    {ε α rc r A : ℝ} {v ξ q : ℝ → ℝ} (m : ℤ × ℤ) (Ω : ℝ × ℝ)
    (hε : ε ≠ 0) (hA : A ≠ 0)
    (hd : joinedRegularAmplitude rc ξ q r = radialConjugationAmplitude α rc ξ r)
    (θ : OuterTorus) (Y : ℝ) (s : ℂ) :
    let H := radialConjugationShift α rc (v ∘ ξ)
    let d := joinedRegularAmplitude rc ξ q
    let ν := matchedBallFrequency m Ω ε
    matchedTorusPair m θ Y (normalizedBallModeFactor α ν rc v ξ r * ((A : ℂ) ^ 2 * s)) /
      (d r * A) = matchedTorusPair m
        (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H r)) Y ((A : ℂ) * s) := by
  intro H d ν
  have hd₀ : d r ≠ 0 := by
    change joinedRegularAmplitude rc ξ q r ≠ 0
    rw [hd]
    exact (radialConjugationAmplitude_pos α rc ξ r).ne'
  have he : normalizedBallModeFactor α ν rc v ξ r = ballToShellModeFactor ν d H r := by
    simp only [normalizedBallModeFactor, ballToShellModeFactor, d, H, hd]
  rw [he, matchedTorusPair_ballToShell m Ω hε, pow_two, mul_assoc, matchedTorusPair_real_mul,
    ← mul_assoc]
  exact mul_div_cancel_left₀ _ (mul_ne_zero hd₀ hA)

/-- At a positive radius, division by the actual conjugation amplitude and
subtraction of its logarithmic and time-shift contributions recover the
physical radial derivative amplitude. -/
theorem PhysicalJoinedDirichletMode.ballClockAmplitude_radial_energy_slot
    {ε α a R K Rstar rc r : ℝ} {v ξ q H : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    {S : Set ℝ} (hmap : MapsTo ξ S (Icc (-R) R)) (hr : r ∈ S) (hS : UniqueDiffWithinAt ℝ S r)
    (hq : Continuous q) (hξr : ξ r ≠ 0) (hd : joinedRegularAmplitude rc ξ q r ≠ 0)
    (hA : radialA α (v (ξ r)) ≠ 0)
    (hξ : HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hq' : q r = (1 - radialA α (v (ξ r))) * Real.coth (ξ r) +
      radialA α (v (ξ r)) - radialConjugationB α)
    (hH : HasDerivAt H (radialConjugationShiftRate α (v (ξ r))) r) :
    let ν := matchedBallFrequency m Ω ε
    let d := joinedRegularAmplitude rc ξ q r
    let A := radialA α (v (ξ r))
    let L := radialConjugationLogRate α (ξ r)
    let T := radialConjugationShiftRate α (v (ξ r))
    let B := f.ballClockAmplitude rc ξ q H
    ((derivWithin B S r - ((L : ℂ) - Complex.I * (ν : ℂ) * (T : ℂ)) * B r) /
      (d : ℂ)) / (A : ℂ) =
      Complex.exp (-(Complex.I * (ν : ℂ)) * (H r : ℂ)) *
        ((l : ℂ) * (ξ r : ℂ) ^ (l - 1) * f.ballAmplitude (ξ r) +
          (ξ r : ℂ) ^ l * f.ballSlope (ξ r)) := by
  intro ν d A L T B
  have he := (f.hasDerivWithinAt_ballClockAmplitude (rc := rc) hmap hr hq hξr hξ hq' hH).derivWithin hS
  change ((derivWithin (f.ballClockAmplitude rc ξ q H) S r - _) / _) / _ = _
  rw [he]
  dsimp only [B, PhysicalJoinedDirichletMode.ballClockAmplitude, d, A, L, T, ν]
  field_simp [Complex.ofReal_ne_zero.mpr hd, Complex.ofReal_ne_zero.mpr hA]
  ring

/-- Scaled rotation gradients commute with a finite sum of smooth ambient
angular profiles. -/
theorem outerRotationGradient_finset_sum {ι : Type*} (T : Finset ι) (Rstar : ℝ)
    {F : ι → Space → ℝ} (hF : ∀ i ∈ T, ContDiff ℝ ∞ (F i)) (y : Space) :
    outerRotationGradient Rstar (fun z => ∑ i ∈ T, F i z) y =
      ∑ i ∈ T, outerRotationGradient Rstar (F i) y := by
  apply PiLp.ext
  intro ij
  change (outerRotationGradient Rstar (fun z => ∑ i ∈ T, F i z) y) ij =
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 × Fin 3 => ℝ) ij
      (∑ i ∈ T, outerRotationGradient Rstar (F i) y)
  rw [map_sum]
  simp only [PiLp.proj_apply, outerRotationGradient, PiLp.toLp_apply, scaledAngularWord,
    angularDerivative, fderiv_fun_sum (fun i hi => (hF i hi).differentiable (by simp) y),
    sum_apply, Finset.mul_sum]

/-- The spherical Laplacian commutes with restriction of a finite sum of
smooth ambient angular profiles. -/
theorem sphereLaplacian_restrict_finset_sum {ι : Type*} (T : Finset ι)
    {F : ι → Space → ℝ} (hF : ∀ i ∈ T, ContDiff ℝ ∞ (F i)) (y : UnitSphere) :
    sphereLaplacian (fun z : UnitSphere => ∑ i ∈ T, F i (z : Space)) y =
      ∑ i ∈ T, sphereLaplacian (fun z : UnitSphere => F i (z : Space)) y := by
  rw [sphereLaplacian_restrict (ContDiff.sum hF),
    sphericalLaplaceAt_finset_sum T (fun i hi => (hF i hi).contDiffAt.of_le (by simp))]
  exact Finset.sum_congr rfl fun i hi => (sphereLaplacian_restrict (hF i hi) y).symm

/-- Finite sums of the actual modal ball fields have the summed derivative
slots and solve the ball operator with the summed source at each phase. -/
theorem ballOrbitFields_finset_sum_derivatives_operator {ι : Type*} (T : Finset ι)
    (b : BallCoefficients) (Ω : ℝ × ℝ) (θ : OuterTorus) (y : UnitSphere) (r t : ℝ)
    {F U V : ι → ℝ → OuterTorus → Space → ℝ}
    (hF : ∀ i ∈ T, ∀ s ψ, ContDiff ℝ ∞ (F i s ψ))
    (hU : ∀ i ∈ T, ∀ s ψ, ContDiff ℝ ∞ (U i s ψ))
    (hV : ∀ i ∈ T, ∀ s ψ, ContDiff ℝ ∞ (V i s ψ))
    (hd : ∀ i ∈ T, BallHasDerivatives (ballOrbitFields Ω (F i) (U i) (V i) θ y) r t) :
    let f := ballOrbitFields Ω
      (fun s ψ z => ∑ i ∈ T, F i s ψ z)
      (fun s ψ z => ∑ i ∈ T, U i s ψ z)
      (fun s ψ z => ∑ i ∈ T, V i s ψ z) θ y
    BallHasDerivatives f r t ∧
      b.operator f r t = ∑ i ∈ T, b.operator (ballOrbitFields Ω (F i) (U i) (V i) θ y) r t := by
  intro f
  let g := fun i => ballOrbitFields Ω (F i) (U i) (V i) θ y
  have hUr : HasDerivAt (fun s => f.U s t) (∑ i ∈ T, deriv (fun s => (g i).U s t) r) r :=
    HasDerivAt.fun_sum (fun i hi => (hd i hi).Ur.hasDerivAt)
  have hUt : HasDerivAt (f.U r) (∑ i ∈ T, deriv ((g i).U r) t) t :=
    HasDerivAt.fun_sum (fun i hi => (hd i hi).Ut.hasDerivAt)
  have hG (s τ : ℝ) : f.G s τ = ∑ i ∈ T, (g i).G s τ :=
    outerRotationGradient_finset_sum T 1 (fun i hi => hF i hi s _) y
  have hGU (s τ : ℝ) : f.GU s τ = ∑ i ∈ T, (g i).GU s τ :=
    outerRotationGradient_finset_sum T 1 (fun i hi => hU i hi s _) y
  have hGV (s τ : ℝ) : f.GV s τ = ∑ i ∈ T, (g i).GV s τ :=
    outerRotationGradient_finset_sum T 1 (fun i hi => hV i hi s _) y
  have hLap (s τ : ℝ) : f.lap s τ = ∑ i ∈ T, (g i).lap s τ :=
    sphereLaplacian_restrict_finset_sum T (fun i hi => hF i hi s _) y
  refine ⟨⟨HasDerivAt.fun_sum (fun i hi => (hd i hi).Fr),
    HasDerivAt.fun_sum (fun i hi => (hd i hi).Ft),
    hUr.differentiableAt, hUt.differentiableAt, ?_, ?_, ?_⟩, ?_⟩
  · rw [hUt.deriv]
    exact HasDerivAt.fun_sum (fun i hi => (hd i hi).Vr)
  · rw [show (fun s => f.G s t) = fun s => ∑ i ∈ T, (g i).G s t from funext fun s => hG s t,
      hGU]
    exact HasDerivAt.fun_sum (fun i hi => (hd i hi).Gr)
  · rw [show f.G r = fun τ => ∑ i ∈ T, (g i).G r τ from funext fun τ => hG r τ,
      hGV]
    exact HasDerivAt.fun_sum (fun i hi => (hd i hi).Gt)
  · simp only [BallCoefficients.operator, hUr.deriv, hUt.deriv, hLap]
    change _ + 2 * b.B * (∑ i ∈ T, (g i).U r t) - _ + _ -
      b.Q r * (∑ i ∈ T, (g i).F r t) = _
    simp only [g, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Finite sums of the shell profiles retain the exact derivative slots and
solve the shell operator with the summed source at each phase. -/
theorem outerOrbitFields_finset_sum_derivatives_operator {ι : Type*} (T : Finset ι)
    (c : OuterCoefficients) (Rstar : ℝ) (Ω : ℝ × ℝ) (θ : OuterTorus) (y : UnitSphere)
    (x t : ℝ) {F U V : ι → ℝ → OuterTorus → Space → ℝ}
    (hF : ∀ i ∈ T, ∀ s ψ, ContDiff ℝ ∞ (F i s ψ))
    (hU : ∀ i ∈ T, ∀ s ψ, ContDiff ℝ ∞ (U i s ψ))
    (hV : ∀ i ∈ T, ∀ s ψ, ContDiff ℝ ∞ (V i s ψ))
    (hP : DifferentiableAt ℝ c.P x) (hb : DifferentiableAt ℝ c.b x) (hq : DifferentiableAt ℝ c.q x)
    (hd : ∀ i ∈ T, OuterHasDerivatives c (outerOrbitFields Rstar Ω (F i) (U i) (V i) θ y) x t) :
    let f := outerOrbitFields Rstar Ω
      (fun s ψ z => ∑ i ∈ T, F i s ψ z)
      (fun s ψ z => ∑ i ∈ T, U i s ψ z)
      (fun s ψ z => ∑ i ∈ T, V i s ψ z) θ y
    OuterHasDerivatives c f x t ∧
      c.operator f x t =
        ∑ i ∈ T, c.operator (outerOrbitFields Rstar Ω (F i) (U i) (V i) θ y) x t := by
  intro f
  let g := fun i => outerOrbitFields Rstar Ω (F i) (U i) (V i) θ y
  have hUr : HasDerivAt (fun s => f.U s t) (∑ i ∈ T, deriv (fun s => (g i).U s t) x) x :=
    HasDerivAt.fun_sum (fun i hi => (hd i hi).Ur.hasDerivAt)
  have hUt : HasDerivAt (f.U x) (∑ i ∈ T, deriv ((g i).U x) t) t :=
    HasDerivAt.fun_sum (fun i hi => (hd i hi).Ut.hasDerivAt)
  have hJ : HasDerivAt (fun s => c.P s * f.U s t)
      (∑ i ∈ T, deriv (fun s => c.P s * (g i).U s t) x) x := by
    have hprod (i : ι) (hi : i ∈ T) :
        HasDerivAt (fun s => c.P s * (g i).U s t)
          (deriv (fun s => c.P s * (g i).U s t) x) x :=
      (hP.mul (hd i hi).Ur).hasDerivAt
    simpa only [f, g, outerOrbitFields, Finset.mul_sum] using
      (HasDerivAt.fun_sum (u := T) hprod)
  have hG (s τ : ℝ) : f.G s τ = ∑ i ∈ T, (g i).G s τ :=
    outerRotationGradient_finset_sum T Rstar (fun i hi => hF i hi s _) y
  have hGU (s τ : ℝ) : f.GU s τ = ∑ i ∈ T, (g i).GU s τ :=
    outerRotationGradient_finset_sum T Rstar (fun i hi => hU i hi s _) y
  have hGV (s τ : ℝ) : f.GV s τ = ∑ i ∈ T, (g i).GV s τ :=
    outerRotationGradient_finset_sum T Rstar (fun i hi => hV i hi s _) y
  have hLap (s τ : ℝ) : f.lap s τ = ∑ i ∈ T, (g i).lap s τ := by
    dsimp only [f, g, outerOrbitFields]
    rw [sphereLaplacian_restrict_finset_sum T (fun i hi => hF i hi s _), Finset.mul_sum]
  refine ⟨⟨hP, hb, hq, HasDerivAt.fun_sum (fun i hi => (hd i hi).Fr),
    HasDerivAt.fun_sum (fun i hi => (hd i hi).Ft),
    hUr.differentiableAt, hUt.differentiableAt, ?_, ?_, ?_⟩, ?_⟩
  · rw [hUt.deriv]
    exact HasDerivAt.fun_sum (fun i hi => (hd i hi).Vr)
  · rw [show (fun s => f.G s t) = fun s => ∑ i ∈ T, (g i).G s t from funext fun s => hG s t,
      hGU]
    exact HasDerivAt.fun_sum (fun i hi => (hd i hi).Gr)
  · rw [show f.G x = fun τ => ∑ i ∈ T, (g i).G x τ from funext fun τ => hG x τ,
      hGV]
    exact HasDerivAt.fun_sum (fun i hi => (hd i hi).Gt)
  · simp only [OuterCoefficients.operator, hJ.deriv, hUt.deriv, hLap]
    change _ + _ - c.eps * c.B * (∑ i ∈ T, (g i).U x t) + _ -
      c.q x * (∑ i ∈ T, (g i).F x t) = _
    simp only [g, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The actual finite matched modes give one set of real multiplier fields.
The ball uses the physical clock and the shell uses the slow clock. The
operator images are the finite sums of the actual forcing amplitudes. -/
theorem exists_physicalJoinedMultiplierFields_finset {ι : Type*} (s : Finset ι)
    {α a R K Rstar rc T : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode c.eps α a R K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hε : c.eps ≠ 0) (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (hα : 0 < α) (hR : 0 < R) (hc : rc ∈ Ioo 0 T)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hξ : ContDiff ℝ ∞ ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (hmono : StrictMonoOn ξ (Icc 0 rc))
    (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ u ∈ Ioc 0 rc,
      q u = (1 - radialA α (v (ξ u))) * Real.coth (ξ u) +
        radialA α (v (ξ u)) - radialConjugationB α)
    (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (hb : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.b x)
    (hqc : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.q x)
    (hPclock : c.P c.xc = K * radialA α (v R))
    (hK : K ≠ 0) (hRstar : 0 < Rstar) :
    let ε := c.eps
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    let Ωb := ballPhysicalTorusVelocity Ω ε
    let Ωx := ε • Ωb
    let ν := fun i => matchedBallFrequency (m i) Ω ε
    ∃ (Fb Ub Vb Fx Ux Vx : ℝ → OuterTorus → Space → ℝ),
      (∀ θ y, Fb 0 θ y = 0 ∧ Vb 0 θ y = 0 ∧ Fx a θ y = 0) ∧
      (∀ r ∈ Icc 0 rc, ∀ θ y t,
        let j := ballOrbitFields Ωb Fb Ub Vb θ y
        BallHasDerivatives j r t ∧ (r ∈ Ioo 0 rc →
          b.operator j r t =
            ∑ i ∈ s, matchedTorusPair (m i) (θ + outerPhaseShift Ωb t) (Y i y)
              (normalizedBallModeFactor α (ν i) rc v ξ r *
                ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r))))) ∧
      (∀ x ∈ Icc a c.xc, ∀ θ y t,
        let j := outerOrbitFields Rstar Ωx Fx Ux Vx θ y
        OuterHasDerivatives c j x t ∧ c.operator j x t =
          ∑ i ∈ s, matchedTorusPair (m i) (θ + outerPhaseShift Ωx t) (Y i y) (g i x)) ∧
      ∀ θ y,
        Fb rc θ = Fx c.xc θ ∧
        Ub rc θ y = -(2 * c.P c.xc / ε) * Ux c.xc θ y ∧
        Vb rc θ y = Vx c.xc θ y / ε ∧
        ‖outerRotationGradient 1 (Fb rc θ) y‖ = Rstar * ‖outerRotationGradient Rstar (Fx c.xc θ) y‖ := by
  classical
  intro ε A b Ωb Ωx ν
  choose B U hB hU hB₀ hball using fun i =>
    (f i).exists_ballMultiplierSolution hε (hY i) (hh i) hα hR hc hv ho hξ hξ₀ hξc
      hξpos hmono hmap hden hA hdenClock hclock hode hqs hq
  choose X J hX hJ hX₀ hshell using fun i =>
    (f i).exists_shellMultiplierSolution hε ha (hY i) hP hb hqc
  let Φ := fun i (u : ℝ → ℂ) r θ (z : Space) => matchedTorusPair (m i) θ (Y i z) (u r)
  let vb := fun i r => Complex.I * (ν i : ℂ) * B i r
  let vx := fun i r => Complex.I * ((ε * ν i : ℝ) : ℂ) * X i r
  let total := fun (u : ι → ℝ → ℂ) r θ y => ∑ i ∈ s, Φ i (u i) r θ y
  have hΦ (i : ι) (u : ℝ → ℂ) (r : ℝ) (θ : OuterTorus) :
      ContDiff ℝ ∞ (Φ i u r θ) :=
    (hY i).contDiff.mul contDiff_const
  refine ⟨total B, total U, total vb, total X, total J, total vx, ?_, ?_, ?_, ?_⟩
  · intro θ y
    refine ⟨Finset.sum_eq_zero (fun i _ => ?_), Finset.sum_eq_zero (fun i _ => ?_),
      Finset.sum_eq_zero (fun i _ => hX₀ i θ y)⟩
    · simp only [Φ, hB₀, matchedTorusPair, mul_zero, Complex.zero_re]
    · simp only [Φ, vb, hB₀, matchedTorusPair, mul_zero, Complex.zero_re]
  · intro r hr θ y t j
    obtain ⟨hj, he⟩ := ballOrbitFields_finset_sum_derivatives_operator s b Ωb θ y r t
      (fun i _ r ψ => hΦ i (B i) r ψ) (fun i _ r ψ => hΦ i (U i) r ψ)
      (fun i _ r ψ => hΦ i (vb i) r ψ) (fun i _ => (hball i r hr θ y t).1)
    refine ⟨hj, fun hri => ?_⟩
    refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact (hball i r hr θ y t).2 hri
  · intro x hx θ y t j
    obtain ⟨hj, he⟩ := outerOrbitFields_finset_sum_derivatives_operator s c Rstar Ωx θ y x t
      (fun i _ r ψ => hΦ i (X i) r ψ) (fun i _ r ψ => hΦ i (J i) r ψ)
      (fun i _ r ψ => hΦ i (vx i) r ψ) (hP x hx).1 (hb x hx) (hqc x hx)
      (fun i _ => (hshell i x hx θ y t).1)
    refine ⟨hj, he.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    exact (hshell i x hx θ y t).2
  · intro θ y
    let H := radialConjugationShift α rc (v ∘ ξ)
    have hrc : rc ∈ Icc 0 rc := ⟨hc.1.le, le_rfl⟩
    have hxc : c.xc ∈ Icc a c.xc := ⟨ha.le, le_rfl⟩
    have hHa : HasDerivAt H (radialConjugationShiftRate α (v (ξ rc))) rc :=
      hasDerivAt_radialConjugationShift (hv.continuous.comp hξ.continuous).continuousOn hc hc
    have htrace (i : ι) (z : Space) :
        Φ i (B i) rc θ z = Φ i (X i) c.xc θ z ∧
        Φ i (U i) rc θ z = -(2 * c.P c.xc / ε) * Φ i (J i) c.xc θ z ∧
        Φ i (vb i) rc θ z = Φ i (vx i) c.xc θ z / ε := by
      obtain ⟨hF, hD⟩ := (f i).ballClockAmplitude_interface hc.1 hξc hR.ne' hmap hqs.continuous
        (hclock rc hc) (hq rc ⟨hc.1, le_rfl⟩) hHa (radialConjugationShift_base α rc (v ∘ ξ))
        (hA R ⟨neg_le_self hR.le, le_rfl⟩)
      obtain ⟨hM, hN, hV⟩ := (f i).multiplier_interface_amplitudes hε hK (hP c.xc hxc).2 hPclock
      dsimp only [Φ, vb, vx]
      rw [hB i hrc, hU i hrc, hX i hxc, hJ i hxc, hD, hF, hN]
      refine ⟨congrArg (matchedTorusPair (m i) θ (Y i z)) hM, matchedTorusPair_real_mul _ _ _ _ _, ?_⟩
      rw [hV, div_eq_inv_mul, ← Complex.ofReal_inv, matchedTorusPair_real_mul, div_eq_inv_mul]
    have hmatch : total B rc θ = total X c.xc θ :=
      funext fun z => Finset.sum_congr rfl fun i _ => (htrace i z).1
    refine ⟨hmatch, ?_, ?_, ?_⟩
    · dsimp only [total]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (htrace i y).2.1
    · dsimp only [total]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => (htrace i y).2.2
    · rw [hmatch, outerRotationGradient_one_eq_smul_radius hRstar.ne', norm_smul,
        Real.norm_of_nonneg hRstar.le]

end NLW
