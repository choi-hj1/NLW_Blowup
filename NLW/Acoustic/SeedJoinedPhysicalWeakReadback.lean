module

public import NLW.Acoustic.SeedRadialWeakCore
public import NLW.Radial.JoinedFullDomainLoads

import all NLW.Radial.ComplexRegularMode
import all NLW.Radial.JoinedCompatibleSpace
import Mathlib.Tactic.Ring

/-! # Physical Green identities for the joined seed

Section 5.6. The physical clock determines the ball drift throughout the open ball. The radial Green
identity uses the vanishing hyperbolic area at the center. In the joined form, the shell boundary
term and the interface correction cancel the normalized ball conormal.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace NLW

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Section 5.6. The slope equation in clock coordinates determines the Green drift at every
interior physical radius. -/
theorem joinedBallGreenDrift_eq_of_seedClock
    {α R rc T : ℝ} {ξ v : ℝ → ℝ}
    (hc : rc ∈ Ioo 0 T) (hξ : Continuous ξ) (hξ₀ : ξ 0 = 0)
    (hξc : ξ rc = R) (hden : ∀ x ∈ Ioo 0 R, 1 - v x ^ 2 ≠ 0)
    (hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r)) :
    ∀ x ∈ Ioo 0 R,
      joinedBallGreenDrift α v x = 2 * (radialA α (v x) - 1) * Real.coth x := by
  intro x hx
  have hx' : x ∈ Icc (ξ 0) (ξ rc) := by
    rw [hξ₀, hξc]
    exact Ioo_subset_Icc_self hx
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hc.1.le hξ.continuousOn hx'
  have hr₀ : 0 < r := lt_of_le_of_ne hr.1 (by
    intro h
    subst r
    exact hx.1.ne (hξ₀.symm.trans he))
  have h := hode r ⟨hr₀, hr.2.trans_lt hc.2⟩
  rw [he] at h
  exact joinedBallGreenDrift_eq (hden x hx) h

/-- Section 5.6. Apply radial Green integration by parts to the physical jet slices and their
spherical area factor. -/
theorem JoinedSmoothJetMode.seedJoinedPhysical_radialGreen
    {R a b S α : ℝ} {v : ℝ → ℝ}
    (u q : JoinedSmoothJetMode R a b) (hR : 0 < R)
    (hv : ContDiff ℝ ∞ v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0) :
    let J := fun x => radialA α (v x) • u.shellSlice S (u.ballRadial x)
    let T := fun x => q.shellSlice S (q.ballValue x)
    let DJ := derivWithin (fun x => Real.sinh x ^ 2 • J x) (Icc 0 R)
    (∫ x in 0..R, ⟪DJ x, T x⟫ +
      Real.sinh x ^ 2 * ⟪J x, q.shellSlice S (q.ballRadial x)⟫) =
      Real.sinh R ^ 2 * ⟪J R, T R⟫ := by
  intro J T DJ
  have huniq := uniqueDiffOn_Icc hR
  have hU : ContDiffOn ℝ ∞ u.ballRadial (Icc 0 R) :=
    ((contDiffOn_infty_iff_derivWithin huniq).mp (u.ballValue_smooth hR)).2
  have hA := contDiffOn_radialA_fourier (α := α) hv.contDiffOn hden
  have hJ : ContDiffOn ℝ ∞ J (Icc 0 R) :=
    hA.smul ((u.shellSlice S).contDiff.comp_contDiffOn hU)
  have hF : ContDiffOn ℝ ∞ (fun x => Real.sinh x ^ 2 • J x) (Icc 0 R) :=
    (Real.contDiff_sinh.pow 2).contDiffOn.smul hJ
  have hDJ : ContDiffOn ℝ ∞ DJ (Icc 0 R) :=
    ((contDiffOn_infty_iff_derivWithin huniq).mp hF).2
  apply integral_joined_ball_radial_green hR.le hJ.continuousOn hDJ.continuousOn
    ((q.shellSlice S).continuous.comp_continuousOn (q.ballValue_smooth hR).continuousOn)
    ((q.shellSlice S).continuous.comp_continuousOn (q.ballRadial_continuousOn hR))
  · intro x hx
    have hd := (hF.differentiableOn (by simp) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    exact hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · intro x hx
    have hd : HasDerivAt q.ballValue (q.ballRadial x) x :=
      ((q.ballValue_smooth hR).differentiableOn (by simp) x
        (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact (q.shellSlice S).hasFDerivAt.comp_hasDerivAt x hd

/-- Section 5.6. The physical ball equation of a regular shoot holds in the radial slot of its
compatible jet. -/
theorem PhysicalJoinedDirichletMode.seedJoinedPhysical_ballEquation
    {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K S v c m Ω l Y h g)
    (hR : 0 < R) (hY : IsSolidHarmonic l Y)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h) :
    let u := f.toJoinedSmoothJetMode hR hY hv ho hden hA hh he
    let ν := matchedBallFrequency m Ω ε
    ∀ x ∈ Ioo 0 R,
      (radialA α (v x) : ℂ) * deriv u.ballRadial x +
        ballFourierDrift α ν v x * u.ballRadial x +
        ballFourierPotential l α ν v x * u.ballValue x =
      (radialA α (v x) : ℂ) * (x : ℂ) ^ l * h x := by
  intro u ν
  obtain ⟨w, hw⟩ := f.regular.physical_ball_mode hv ho hden hA
  have hsub : Icc 0 R ⊆ Icc (-R) R :=
    Icc_subset_Icc_left (neg_nonpos.mpr hR.le)
  have hrad (x : ℝ) (hx : x ∈ Ioo 0 R) : w x = u.ballRadial x := by
    have hxi := Ioo_subset_Icc_self hx
    exact (((hw x (hsub hxi) hx.1.ne').1.mono hsub).derivWithin
      (uniqueDiffOn_Icc hR x hxi)).symm
  intro x hx
  have hnear : w =ᶠ[𝓝 x] u.ballRadial :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (fun y hy => hrad y hy)
  obtain ⟨w'', hd, hEq⟩ := (hw x (hsub (Ioo_subset_Icc_self hx)) hx.1.ne').2
  have hd' := hd.hasDerivAt
    (Icc_mem_nhds ((neg_nonpos.mpr hR.le).trans_lt hx.1) hx.2)
  rw [← hnear.deriv_eq, hd'.deriv, ← hrad x hx]
  exact hEq

/-- Section 5.6. For the physical coefficients and an actual matched shoot, remove the shell
boundary and seam terms from the full-domain form. The ball contribution is its bulk with the
normalized radial boundary term subtracted. -/
theorem PhysicalJoinedDirichletMode.seedJoinedPhysical_form_eq_ball_sub_shellSource
    {ε ℓ α a R : ℝ} {v : ℝ → ℝ}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R (radialCut ε) (radialOuterRadius ε ℓ α)
      v (radialOuterCoefficients ε ℓ α v) m Ω l Y h g)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) (hRc : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hY : IsSolidHarmonic l Y) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ x, 0 < x → 0 < v x ∧ v x < 1 - α)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h) :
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
      (S ^ 2 / Real.sinh R ^ 2) * u.joinedBallBulk q ε Ω S α v -
        ⟪radialA α (v R) • u.shellSlice S (u.ballRadial R), q.valueSlice S c.xc⟫ -
        (2 / ε) * ∫ x in a..c.xc, ⟪u.shellSlice S (g x), q.valueSlice S x⟫ := by
  intro c S ha hcoeff q hden hA hv₁ hden₀ hP hb hq u
  have hK : 1 ≤ radialCut ε :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num)
  have hPc : c.P c.xc = radialCut ε * radialA α (v R) := by
    have h := (radialOuterCoefficients_at_interface (ℓ := ℓ) (α := α) (v := v)
      hε.1.ne' hK).1
    change c.P c.xc = outerPrincipal α (ε ^ 2 * ℓ) v (radialCut ε) at h
    rw [h, outerPrincipal_eq_mul_radialA hα (mul_pos (pow_pos hε.1 2) hℓ)
      (radialCut_pos hε.1) (hRc ▸ (hvp R hR).1)
      (hRc ▸ (hvp R hR).2.trans (sub_lt_self 1 hα)), ← hRc]
  have hS : S ≠ 0 := div_ne_zero (Real.sinh_pos_iff.mpr hξ₁).ne' hε.1.ne'
  have hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0 := fun x hx => (hcoeff x hx).2.2.2.ne'
  have hshell := f.seedRadialWeak_shellBulk_eq_source hR ha hY hv ho hden hA hh he
    hε.1.ne' rfl hS hP hP₀ hb hq q
  have hseam := f.seedRadialWeak_seam_cancel hR ha hY hv ho hden hA hh he
    hε.1.ne' (radialCut_pos hε.1).ne' (hP₀ c.xc ⟨ha.le, le_rfl⟩) hPc q
  rw [joinedFullDomainEnergyForm_jet_eq_core u q hR ha α v c hv₁ hden₀
    hP.continuousOn hb hq hε.1.ne' rfl, hshell]
  calc
    _ = (S ^ 2 / Real.sinh R ^ 2) * u.joinedBallBulk q ε Ω S α v -
        ⟪radialA α (v R) • u.shellSlice S (u.ballRadial R), q.valueSlice S c.xc⟫ -
        (2 / ε) * (∫ x in a..c.xc, ⟪u.shellSlice S (g x), q.valueSlice S x⟫) +
        (⟪radialA α (v R) • u.shellSlice S (u.ballRadial R), q.valueSlice S c.xc⟫ +
          (2 / ε) * (c.P c.xc * ⟪u.radialSlice S c.xc, q.valueSlice S c.xc⟫) +
          u.joinedSeamInterface q ε Ω S α (v R)) := by ring
    _ = _ := by rw [hseam, add_zero]

end NLW
