module

public import NLW.Acoustic.BaseFamilyInverseBallForm

import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedFullDomainLoads
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The full-domain form of an actual shoot

Section 5.6. For a matched physical shoot of the seed, the joined form against a smooth compatible
jet is the negative of its two physical loads. The ball conormal cancels against the shell flux and
the interface correction, the ball bulk is integrated by parts in the radius, and the shell bulk
reads back the shell forcing.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace NLW

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Section 5.6. The full-domain form of an actual matched shoot `u`, tested by a smooth compatible
jet `q`, is minus the physical ball load `A(v) x^l h` and minus the shell forcing `g`, each paired
with the value of `q`. The ball drift is the one fixed by the physical clock `ξ`.
-/
theorem PhysicalJoinedDirichletMode.seedJoinedPhysical_form_eq_neg_loads
    {ε ℓ α a R rc T : ℝ} {v ξ : ℝ → ℝ}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R (radialCut ε) (radialOuterRadius ε ℓ α)
      v (radialOuterCoefficients ε ℓ α v) m Ω l Y h g)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) (hRc : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hY : IsSolidHarmonic l Y) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ x, 0 < x → 0 < v x ∧ v x < 1 - α)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (hc : rc ∈ Ioo 0 T) (hξ : Continuous ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r)) :
    let c := radialOuterCoefficients ε ℓ α v
    let S := radialOuterRadius ε ℓ α
    ∀ (ha : a < c.xc)
      (hcoeff : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧
        ContDiffAt ℝ ∞ c.b x ∧ ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x)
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
    let u := f.toJoinedSmoothJetMode hR hY hv ho hden hA hh he
    joinedFullDomainEnergyForm α v c hv₁ hden₀ hP.continuousOn hb hq
        (u.jet ε Ω S hR ha) (q.jet ε Ω S hR ha) =
      -((Real.sinh R ^ 2)⁻¹ * ∫ x in 0..R, Real.sinh x ^ 2 *
          ⟪u.shellSlice S ((radialA α (v x) : ℂ) * (x : ℂ) ^ l * h x),
            q.shellSlice S (q.ballValue x)⟫) -
        (2 / ε) * ∫ x in a..c.xc, ⟪u.shellSlice S (g x), q.valueSlice S x⟫ := by
  intro c S ha hcoeff q hden hA hv₁ hden₀ hP hb hq u
  have hS : S ≠ 0 := div_ne_zero (Real.sinh_pos_iff.mpr hξ₁).ne' hε.1.ne'
  have hsR : Real.sinh R ≠ 0 := (Real.sinh_pos_iff.mpr hR).ne'
  have hD := joinedBallGreenDrift_eq_of_seedClock hc hξ hξ₀ hξc
    (fun x _ => (physical_clock_coefficient_bounds hα hα₁ ho hvp x).1.ne') hode
  have hEq := f.seedJoinedPhysical_ballEquation hR hY hv ho hden hA hh he
  have hF : ContinuousOn (fun x : ℝ => (radialA α (v x) : ℂ) * (x : ℂ) ^ l * h x)
      (Icc 0 R) := by
    have hAc : ContinuousOn (fun x => radialA α (v x)) (Icc 0 R) :=
      continuousOn_radialA_comp hv.continuous.continuousOn hden₀
    exact ((Complex.continuous_ofReal.comp_continuousOn hAc).mul
      ((Complex.continuous_ofReal.pow l).continuousOn)).mul
      (hh.continuousOn.mono fun x hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)
  have hball := u.seedBallModalBulk_eq_conormal_sub_load q hR ha hS hε.1.ne' hv hden₀ hF
    hEq hD
  have hseam : q.shellSlice S (q.ballValue R) = q.valueSlice S c.xc :=
    congrArg (q.shellSlice S) q.seam
  rw [f.seedJoinedPhysical_form_eq_ball_sub_shellSource hε hℓ hα hα₁ hR hRc hξ₁ hY hv ho hvp
    hh he ha hcoeff q]
  change (S ^ 2 / Real.sinh R ^ 2) * u.joinedBallBulk q ε Ω S α v - _ - _ = _
  rw [show S ^ 2 / Real.sinh R ^ 2 * u.joinedBallBulk q ε Ω S α v =
    (S ^ 2 * u.joinedBallBulk q ε Ω S α v) / Real.sinh R ^ 2 by ring, hball, hseam]
  field_simp
  ring

end NLW
