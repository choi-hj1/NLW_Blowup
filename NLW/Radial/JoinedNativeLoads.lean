module

public import NLW.Radial.JoinedErrorReadback
public import NLW.Radial.JoinedFullDomainForm

import all NLW.Radial.JoinedFullDomainForm

/-! # Scalar weak identities and smooth load representatives

Proposition 5.7, (5.40). Connects the full-domain modal residual (`JoinedFullDomainForm.lean`) and
smooth compatible scalar clock data to the scalar weak equation, flux regularity, and load
continuity hypotheses of `joinedActual_load_and_normal_of_weak_clock_equation`
(`JoinedErrorReadback.lean`).

This module establishes the real-part reduction of complex scalar weak
identities, the scalar test lift into `JoinedFullDomainModalTest`, the
forward Green identity from smooth bulk equations and seam conormal matching,
the continuity/regularity of `joinedBallClockLoad`, `joinedShellClockLoad`,
and the shell flux `P * U`, and the resulting wrapper into
`joinedActual_load_and_normal_of_weak_clock_equation`. Extracting the scalar
clock equations directly from an arbitrary completed weak solution of
`joinedFullDomainEnergyForm` without smooth representatives or bulk/conormal
input is not proved here.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace NLW

section ScalarTest

/-- Lift a pair of real-valued `C¹` clock tests with matching seam value and
vanishing center/outer values into a `JoinedFullDomainModalTest`. -/
def joinedScalarClockTest {rc a b : ℝ} (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hφ₀ : φ 0 = 0) (hψa : ψ a = 0) (hseam : φ rc = ψ b) :
    JoinedFullDomainModalTest rc a b where
  ball r := (φ r : ℂ)
  shell x := (ψ x : ℂ)
  ball_smooth := (Complex.ofRealCLM.contDiff (n := 1)).comp hφ
  shell_smooth := (Complex.ofRealCLM.contDiff (n := 1)).comp hψ
  center := by simp only [hφ₀, Complex.ofReal_zero]
  seam := by simp only [hseam]
  outer := by simp only [hψa, Complex.ofReal_zero]

private theorem deriv_ofReal_comp_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (r : ℝ) :
    deriv (fun t => (φ t : ℂ)) r = ((deriv φ r : ℝ) : ℂ) :=
  ((hφ.differentiable_one r).hasDerivAt.ofReal_comp).deriv

private theorem re_intervalIntegral_eq {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm hf).symm

/-- Proposition 5.7, (5.40): the real part of a complex scalar clock weak identity yields the real
scalar clock weak identity required by `joinedActual_load_and_normal_of_weak_clock_equation`. -/
theorem joined_scalar_weak_clock_of_re {rc a b k : ℝ}
    {B J loadB loadJ φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hiB : IntervalIntegrable (fun r => (loadB r : ℂ) * (φ r : ℂ) +
      (B r : ℂ) * deriv (fun r => (φ r : ℂ)) r) volume 0 rc)
    (hiJ : IntervalIntegrable (fun x => (loadJ x : ℂ) * (ψ x : ℂ) +
      (J x : ℂ) * deriv (fun x => (ψ x : ℂ)) x) volume a b)
    (hweak : (∫ r in 0..rc, (loadB r : ℂ) * (φ r : ℂ) +
        (B r : ℂ) * deriv (fun r => (φ r : ℂ)) r) +
      (k : ℂ) * (∫ x in a..b, (loadJ x : ℂ) * (ψ x : ℂ) +
        (J x : ℂ) * deriv (fun x => (ψ x : ℂ)) x) = 0) :
    (∫ r in 0..rc, loadB r * φ r + B r * deriv φ r) +
      k * (∫ x in a..b, loadJ x * ψ x + J x * deriv ψ x) = 0 := by
  have hre := congrArg Complex.re hweak
  rw [Complex.add_re, Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, re_intervalIntegral_eq hiB, re_intervalIntegral_eq hiJ] at hre
  convert hre using 2
  · apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [deriv_ofReal_comp_eq hφ r]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  · congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [deriv_ofReal_comp_eq hψ x]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]

/-- Proposition 5.7: forward Green identity deriving the scalar clock weak equation from `C¹`
conormals, continuous load representatives, the two interior derivative identities, and the signed
seam conormal. -/
theorem joined_scalar_weak_clock_of_hasDerivAt {rc a b k : ℝ}
    (hrc : 0 ≤ rc) (hab : a ≤ b)
    {B J loadB loadJ : ℝ → ℝ}
    (hB : ContinuousOn B (Icc 0 rc)) (hJ : ContinuousOn J (Icc a b))
    (hLB : ContinuousOn loadB (Icc 0 rc)) (hLJ : ContinuousOn loadJ (Icc a b))
    (hDB : ∀ r ∈ Ioo 0 rc, HasDerivAt B (loadB r) r)
    (hDJ : ∀ x ∈ Ioo a b, HasDerivAt J (loadJ x) x)
    (hseam : B rc = -k * J b)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hφ₀ : φ 0 = 0) (hψa : ψ a = 0) (hmatch : φ rc = ψ b) :
    (∫ r in 0..rc, loadB r * φ r + B r * deriv φ r) +
      k * (∫ x in a..b, loadJ x * ψ x + J x * deriv ψ x) = 0 := by
  have ibp {s t : ℝ} (hst : s ≤ t) {p dp χ : ℝ → ℝ}
      (hp : ContinuousOn p (Icc s t)) (hdp : ContinuousOn dp (Icc s t))
      (hχ : ContDiff ℝ 1 χ) (hD : ∀ x ∈ Ioo s t, HasDerivAt p (dp x) x) :
      (∫ x in s..t, dp x * χ x + p x * deriv χ x) = p t * χ t - p s * χ s := by
    have h₁ : IntervalIntegrable (fun x => dp x * χ x) volume s t :=
      (hdp.mul hχ.continuous.continuousOn).intervalIntegrable_of_Icc hst
    have h₂ : IntervalIntegrable (fun x => p x * deriv χ x) volume s t :=
      (hp.mul (hχ.continuous_deriv le_rfl).continuousOn).intervalIntegrable_of_Icc hst
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (hp.mul hχ.continuous.continuousOn)
      (fun x hx => (hD x hx).mul (hχ.differentiable_one x).hasDerivAt) (h₁.add h₂)
  rw [ibp hrc hB hLB hφ hDB, ibp hab hJ hLJ hψ hDJ, hφ₀, hψa, hmatch, hseam]
  ring

end ScalarTest

section FullDomainResidual

variable {ε ℓ α a rc T : ℝ} {v ξ q : ℝ → ℝ}
  {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "K" => radialCut ε
local notation "R" => radialXi α (ε ^ 2 * ℓ) K
local notation "S" => radialOuterRadius ε ℓ α
local notation "A" => (fun r => radialA α (v (ξ r)))
local notation "b" => localizedBallCoefficients α ξ A
local notation "ν" => matchedBallFrequency m Ω ε
local notation "H" => radialConjugationShift α rc (v ∘ ξ)
local notation "G" => (fun r => normalizedBallModeFactor α ν rc v ξ r *
  ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r)))

/-- Proposition 5.7: testing a classical joined Dirichlet mode against a real-valued `C¹` compatible
clock test pair and taking the real part gives the real scalar weak balance between the ball clock
integrand and `(2 / ε)` times the native shell Green integrand. -/
theorem PhysicalJoinedCollarData.joinedFullDomainModalResidual_scalar_re_eq_zero
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (f : PhysicalJoinedDirichletMode ε α a R K S v c m Ω l Y h g)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) (hc : rc ∈ Ioo 0 T)
    (hξ : ContDiff ℝ ∞ ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (hmono : StrictMonoOn ξ (Icc 0 rc))
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A r) r)
    (hq : ContDiff ℝ ∞ q)
    (hq' : ∀ r ∈ Ioc 0 rc,
      q r = (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (hg : ContinuousOn g (Icc a (c).xc))
    (ha : a ≤ (c).xc) (hP : ContinuousOn (c).P (Icc a (c).xc))
    (hP₀ : ∀ x ∈ Icc a (c).xc, (c).P x ≠ 0)
    (hb : ContinuousOn (c).b (Icc a (c).xc)) (hqS : ContinuousOn (c).q (Icc a (c).xc))
    (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hφ₀ : φ 0 = 0) (hψa : ψ a = 0) (hseam : φ rc = ψ (c).xc)
    (hiB : IntervalIntegrable (fun r =>
      joinedClockEquationEnergyTerm b ν l (fun t => (φ t : ℂ))
        (f.ballClockAmplitude rc ξ q H)
        (derivWithin (f.ballClockAmplitude rc ξ q H) (Icc 0 rc)) r +
        G r * (φ r : ℂ)) volume 0 rc)
    (hiJ : IntervalIntegrable (fun x =>
      joinedFullDomainShellTerm c ε ν S l (fun t => (ψ t : ℂ))
        f.shellAmplitude f.shellFlux x + g x * (ψ x : ℂ)) volume a (c).xc) :
    (∫ r in 0..rc,
      (joinedClockEquationEnergyTerm b ν l (fun t => (φ t : ℂ))
        (f.ballClockAmplitude rc ξ q H)
        (derivWithin (f.ballClockAmplitude rc ξ q H) (Icc 0 rc)) r +
        G r * (φ r : ℂ)).re) +
      (2 / ε) * (∫ x in a..(c).xc,
        (joinedFullDomainShellTerm c ε ν S l (fun t => (ψ t : ℂ))
          f.shellAmplitude f.shellFlux x + g x * (ψ x : ℂ)).re) = 0 := by
  have hz := data.joinedFullDomainModalResidual_eq_zero f hε hℓ hα hα₁ hc
    hξ hξ₀ hξc hξpos hmono hclock hq hq' hh hg ha hP hP₀ hb hqS
    (joinedScalarClockTest φ ψ hφ hψ hφ₀ hψa hseam)
  have hre := congrArg Complex.re hz
  rw [joinedFullDomainModalResidual, Complex.zero_re] at hre
  dsimp only [joinedScalarClockTest] at hre
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, re_intervalIntegral_eq hiB, re_intervalIntegral_eq hiJ] at hre
  exact hre

end FullDomainResidual

section SmoothRepresentatives

/-- Continuity of the ball clock load representative from continuous
coefficients and smooth field traces. -/
theorem continuousOn_joinedBallClockLoad {E : Type*} (b : BallCoefficients)
    (g : BallFields E) (sB : ℝ → ℝ) {s : Set ℝ}
    (hC : ContinuousOn b.C s) (hQ : ContinuousOn b.Q s)
    (hsB : ContinuousOn sB s)
    (hU : ContinuousOn (fun r => g.U r 0) s)
    (hdU : ContinuousOn (fun r => deriv (g.U r) 0) s)
    (hlap : ContinuousOn (fun r => g.lap r 0) s)
    (hF : ContinuousOn (fun r => g.F r 0) s) :
    ContinuousOn (joinedBallClockLoad b g sB) s := by
  unfold joinedBallClockLoad
  exact (((hsB.sub (continuousOn_const.mul hU)).add
    (continuousOn_const.mul hdU)).sub (hC.mul hlap)).add (hQ.mul hF)

/-- Continuity of the shell clock load representative from continuous
coefficients and smooth field traces. -/
theorem continuousOn_joinedShellClockLoad {E : Type*} (c : OuterCoefficients)
    (f : OuterFields E) (sJ : ℝ → ℝ) {s : Set ℝ}
    (hb : ContinuousOn c.b s) (hq : ContinuousOn c.q s)
    (hsJ : ContinuousOn sJ s)
    (hU : ContinuousOn (fun x => f.U x 0) s)
    (hdU : ContinuousOn (fun x => deriv (f.U x) 0) s)
    (hlap : ContinuousOn (fun x => f.lap x 0) s)
    (hF : ContinuousOn (fun x => f.F x 0) s) :
    ContinuousOn (joinedShellClockLoad c f sJ) s := by
  unfold joinedShellClockLoad
  exact (((hsJ.sub (continuousOn_const.mul hdU)).add
    (continuousOn_const.mul hU)).sub ((hb.div_const 4).mul hlap)).add (hq.mul hF)

/-- `C¹` regularity of the native shell flux `x ↦ c.P x * f.U x 0`. -/
theorem contDiffOn_shellClockFlux {E : Type*} (c : OuterCoefficients)
    (f : OuterFields E) {s : Set ℝ}
    (hP : ContDiffOn ℝ 1 c.P s) (hU : ContDiffOn ℝ 1 (fun x => f.U x 0) s) :
    ContDiffOn ℝ 1 (fun x => c.P x * f.U x 0) s :=
  hP.mul hU

end SmoothRepresentatives

section ActualClock

variable {ε ℓ α rc a : ℝ} {v ξ : ℝ → ℝ}

local notation "Couter" => (radialOuterCoefficients ε ℓ α v)
local notation "Cball" => (localizedBallCoefficients α ξ (fun r => radialA α (v (ξ r))))

/-- Proposition 5.7, (5.40): for the actual coefficients, smooth bulk solutions satisfying the
signed seam conormal satisfy the scalar clock weak identity needed by
`joinedActual_load_and_normal_of_weak_clock_equation`. -/
theorem joinedActual_weak_clock_of_strong_and_conormal {E : Type*}
    {f : OuterFields E} {g : BallFields E} {sB sJ : ℝ → ℝ}
    (hrc : 0 ≤ rc) (hab : a ≤ (Couter).xc)
    (hB : ContDiffOn ℝ 1 (fun r => g.U r 0) (Icc 0 rc))
    (hJ : ContDiffOn ℝ 1 (fun x => (Couter).P x * f.U x 0) (Icc a (Couter).xc))
    (hLB : ContinuousOn (joinedBallClockLoad Cball g sB) (Icc 0 rc))
    (hLJ : ContinuousOn (joinedShellClockLoad Couter f sJ) (Icc a (Couter).xc))
    (heqB : ∀ r ∈ Ioo 0 rc, (Cball).operator g r 0 = sB r)
    (heqJ : ∀ x ∈ Ioo a (Couter).xc, (Couter).operator f x 0 = sJ x)
    (hseam : g.U rc 0 = -(2 / ε) * ((Couter).P (Couter).xc * f.U (Couter).xc 0)) :
    ∀ (φ ψ : ℝ → ℝ), ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ →
      φ 0 = 0 → ψ a = 0 → φ rc = ψ (Couter).xc →
      (∫ r in 0..rc, joinedBallClockLoad Cball g sB r * φ r + g.U r 0 * deriv φ r) +
        (2 / ε) * (∫ x in a..(Couter).xc,
          joinedShellClockLoad Couter f sJ x * ψ x + ((Couter).P x * f.U x 0) * deriv ψ x) = 0 := by
  intro φ ψ hφ hψ hφ₀ hψa hmatch
  have hasD {s t : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc s t)) {x : ℝ}
      (hx : x ∈ Ioo s t) : HasDerivAt u (deriv u x) x :=
    ((hu.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)).differentiableAt.hasDerivAt
  refine joined_scalar_weak_clock_of_hasDerivAt hrc hab hB.continuousOn hJ.continuousOn hLB hLJ
    (fun r hr => (hasD hB hr).congr_deriv ?_)
    (fun x hx => (hasD hJ hx).congr_deriv ?_) hseam hφ hψ hφ₀ hψa hmatch
  · have h := heqB r hr
    unfold BallCoefficients.operator at h
    unfold joinedBallClockLoad
    linarith only [h]
  · have h := heqJ x hx
    unfold OuterCoefficients.operator at h
    unfold joinedShellClockLoad
    linarith only [h]

/-- Proposition 5.7, (5.40): wrapper for `joinedActual_load_and_normal_of_weak_clock_equation`
taking smooth coefficient and field trace hypotheses together with the real scalar clock weak
equation. -/
theorem joinedActual_load_and_normal_of_smooth_weak_clock {E : Type*}
    {f : OuterFields E} {g : BallFields E} {sB sJ : ℝ → ℝ}
    (he : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hK : 1 ≤ radialCut ε) (hrc : 0 < rc) (hab : a < (Couter).xc)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hξpos : 0 < ξ rc)
    (hv : 0 < v (ξ rc)) (hv₁ : v (ξ rc) < 1 - α)
    (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (hF : HasDerivAt (fun x => f.F x 0) (f.U (Couter).xc 0) (Couter).xc)
    (hB : ContDiffOn ℝ 1 (fun r => g.U r 0) (Icc 0 rc))
    (hP : ContDiffOn ℝ 1 (Couter).P (Icc a (Couter).xc))
    (hU : ContDiffOn ℝ 1 (fun x => f.U x 0) (Icc a (Couter).xc))
    (hCB : ContinuousOn (Cball).C (Icc 0 rc))
    (hQB : ContinuousOn (Cball).Q (Icc 0 rc))
    (hsB : ContinuousOn sB (Icc 0 rc))
    (hdUB : ContinuousOn (fun r => deriv (g.U r) 0) (Icc 0 rc))
    (hlapB : ContinuousOn (fun r => g.lap r 0) (Icc 0 rc))
    (hFB : ContinuousOn (fun r => g.F r 0) (Icc 0 rc))
    (hbJ : ContinuousOn (Couter).b (Icc a (Couter).xc))
    (hqJ : ContinuousOn (Couter).q (Icc a (Couter).xc))
    (hsJ : ContinuousOn sJ (Icc a (Couter).xc))
    (hdUJ : ContinuousOn (fun x => deriv (f.U x) 0) (Icc a (Couter).xc))
    (hlapJ : ContinuousOn (fun x => f.lap x 0) (Icc a (Couter).xc))
    (hFJ : ContinuousOn (fun x => f.F x 0) (Icc a (Couter).xc))
    (hweak : ∀ (φ ψ : ℝ → ℝ), ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ →
      φ 0 = 0 → ψ a = 0 → φ rc = ψ (Couter).xc →
      (∫ r in 0..rc, joinedBallClockLoad Cball g sB r * φ r + g.U r 0 * deriv φ r) +
        (2 / ε) * (∫ x in a..(Couter).xc,
          joinedShellClockLoad Couter f sJ x * ψ x + ((Couter).P x * f.U x 0) * deriv ψ x) = 0) :
    (∀ r ∈ Ioo 0 rc, (Cball).operator g r 0 = sB r) ∧
    (∀ x ∈ Ioo a (Couter).xc, (Couter).operator f x 0 = sJ x) ∧
    HasDerivAt (fun r => f.F (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ r) 0)
      (g.U rc 0) rc :=
  joinedActual_load_and_normal_of_weak_clock_equation he hℓ hα hα₁ hK hrc hab hξ₁ hξc hξpos
    hv hv₁ hclock hF hB (contDiffOn_shellClockFlux Couter f hP hU)
    (continuousOn_joinedBallClockLoad Cball g sB hCB hQB hsB hB.continuousOn hdUB hlapB hFB)
    (continuousOn_joinedShellClockLoad Couter f sJ hbJ hqJ hsJ hU.continuousOn hdUJ hlapJ hFJ)
    hweak

/-- Proposition 5.7, (5.40): wrapper for `joinedActual_load_and_normal_of_weak_clock_equation`
taking the complex scalar clock weak equation and reducing to its real part via
`joined_scalar_weak_clock_of_re`. -/
theorem joinedActual_load_and_normal_of_complex_weak_clock {E : Type*}
    {f : OuterFields E} {g : BallFields E} {sB sJ : ℝ → ℝ}
    (he : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hK : 1 ≤ radialCut ε) (hrc : 0 < rc) (hab : a < (Couter).xc)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hξpos : 0 < ξ rc)
    (hv : 0 < v (ξ rc)) (hv₁ : v (ξ rc) < 1 - α)
    (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (hF : HasDerivAt (fun x => f.F x 0) (f.U (Couter).xc 0) (Couter).xc)
    (hB : ContDiffOn ℝ 1 (fun r => g.U r 0) (Icc 0 rc))
    (hP : ContDiffOn ℝ 1 (Couter).P (Icc a (Couter).xc))
    (hU : ContDiffOn ℝ 1 (fun x => f.U x 0) (Icc a (Couter).xc))
    (hCB : ContinuousOn (Cball).C (Icc 0 rc))
    (hQB : ContinuousOn (Cball).Q (Icc 0 rc))
    (hsB : ContinuousOn sB (Icc 0 rc))
    (hdUB : ContinuousOn (fun r => deriv (g.U r) 0) (Icc 0 rc))
    (hlapB : ContinuousOn (fun r => g.lap r 0) (Icc 0 rc))
    (hFB : ContinuousOn (fun r => g.F r 0) (Icc 0 rc))
    (hbJ : ContinuousOn (Couter).b (Icc a (Couter).xc))
    (hqJ : ContinuousOn (Couter).q (Icc a (Couter).xc))
    (hsJ : ContinuousOn sJ (Icc a (Couter).xc))
    (hdUJ : ContinuousOn (fun x => deriv (f.U x) 0) (Icc a (Couter).xc))
    (hlapJ : ContinuousOn (fun x => f.lap x 0) (Icc a (Couter).xc))
    (hFJ : ContinuousOn (fun x => f.F x 0) (Icc a (Couter).xc))
    (hweak : ∀ (φ ψ : ℝ → ℝ), ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ →
      φ 0 = 0 → ψ a = 0 → φ rc = ψ (Couter).xc →
      (∫ r in 0..rc, (joinedBallClockLoad Cball g sB r : ℂ) * (φ r : ℂ) +
        (g.U r 0 : ℂ) * deriv (fun t => (φ t : ℂ)) r) +
        ((2 / ε : ℝ) : ℂ) * (∫ x in a..(Couter).xc,
          (joinedShellClockLoad Couter f sJ x : ℂ) * (ψ x : ℂ) +
          (((Couter).P x * f.U x 0 : ℝ) : ℂ) * deriv (fun t => (ψ t : ℂ)) x) = 0) :
    (∀ r ∈ Ioo 0 rc, (Cball).operator g r 0 = sB r) ∧
    (∀ x ∈ Ioo a (Couter).xc, (Couter).operator f x 0 = sJ x) ∧
    HasDerivAt (fun r => f.F (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ r) 0)
      (g.U rc 0) rc := by
  have hJ := contDiffOn_shellClockFlux Couter f hP hU
  have hLB := continuousOn_joinedBallClockLoad Cball g sB hCB hQB hsB hB.continuousOn hdUB hlapB hFB
  have hLJ := continuousOn_joinedShellClockLoad Couter f sJ hbJ hqJ hsJ hU.continuousOn hdUJ hlapJ hFJ
  refine joinedActual_load_and_normal_of_weak_clock_equation he hℓ hα hα₁ hK hrc hab hξ₁ hξc hξpos
    hv hv₁ hclock hF hB hJ hLB hLJ (fun φ ψ hφ hψ hφ₀ hψa hmatch => ?_)
  have hφc : ContDiff ℝ 1 (fun t => (φ t : ℂ)) := (Complex.ofRealCLM.contDiff (n := 1)).comp hφ
  have hψc : ContDiff ℝ 1 (fun t => (ψ t : ℂ)) := (Complex.ofRealCLM.contDiff (n := 1)).comp hψ
  have hiB : IntervalIntegrable (fun r =>
      (joinedBallClockLoad Cball g sB r : ℂ) * (φ r : ℂ) +
      (g.U r 0 : ℂ) * deriv (fun t => (φ t : ℂ)) r) volume 0 rc :=
    (((Complex.continuous_ofReal.comp_continuousOn hLB).mul hφc.continuous.continuousOn).add
      ((Complex.continuous_ofReal.comp_continuousOn hB.continuousOn).mul
        (hφc.continuous_deriv le_rfl).continuousOn)).intervalIntegrable_of_Icc hrc.le
  have hiJ : IntervalIntegrable (fun x =>
      (joinedShellClockLoad Couter f sJ x : ℂ) * (ψ x : ℂ) +
      (((Couter).P x * f.U x 0 : ℝ) : ℂ) * deriv (fun t => (ψ t : ℂ)) x) volume a (Couter).xc :=
    (((Complex.continuous_ofReal.comp_continuousOn hLJ).mul hψc.continuous.continuousOn).add
      ((Complex.continuous_ofReal.comp_continuousOn hJ.continuousOn).mul
        (hψc.continuous_deriv le_rfl).continuousOn)).intervalIntegrable_of_Icc hab.le
  exact joined_scalar_weak_clock_of_re hφ hψ hiB hiJ (hweak φ ψ hφ hψ hφ₀ hψa hmatch)

end ActualClock

end NLW
