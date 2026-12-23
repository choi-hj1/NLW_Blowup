module

public import NLW.Acoustic.BaseFamilyInverseTest

import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.JoinedPhysicalCompletion

/-! # The weak equation of finite superpositions of the seed shoots

Section 5.6. Every actual matched shoot satisfies the joined Green identity against all smooth
compatible jets. By density it holds against every compatible test, and by linearity for every
finite superposition of shoots and of their physical sources. The finite shooting estimate remains
the analytic input and is not addressed here.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

private theorem baseFamilyInverseSolve_map_superposition
    {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (u : ι → E) (w : ι →₀ ℝ) :
    L (joinedModalSuperposition u w) = joinedModalSuperposition (fun i => L (u i)) w := by
  change L (∑ i ∈ w.support, w i • u i) = ∑ i ∈ w.support, w i • L (u i)
  simp only [map_sum, LinearMap.map_smul]

section PhysicalSolve

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

variable {ℓ α a : ℝ} {Ω : ℝ × ℝ}

/-- Section 5.6: the weak equation of the base problem for arbitrary finite superpositions of actual
matched shoots of the seed, against all compatible tests. The identity is first read from the joined
Green identity on smooth compatible jets, extended by density to the compatible space, and summed by
linearity. The shoots are given data here; neither their existence nor any bound on them is
asserted. -/
theorem seedModalPhysicalBaseInverse_weakPairing :
    ∀ ε, ∀ hε : ε ∈ Ioo (0 : ℝ) 1,
    ∀ {rc T L : ℝ} {v ξ d H : ℝ → ℝ},
    let c := radialOuterCoefficients ε ℓ α v
    let R := ξ rc
    let K := radialCut ε
    let S := radialOuterRadius ε ℓ α
    let A := fun x => radialA α (v x)
    let χ := fun x => (radialKappa α (ε ^ 2 * ℓ) x - 1) / ε
    ∀ (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
      (hscale : α * (ε ^ 2 * ℓ) * K < 1) (hK : 1 / 2 ≤ K)
      (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
      (hξc : R = radialXi α (ε ^ 2 * ℓ) K)
      (hc : rc ∈ Ioo 0 T) (hL : 0 < L)
      (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
      (hvp : ∀ x, 0 < x → 0 < v x ∧ v x < 1 - α)
      (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0)
      (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
      (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
      (hden : ∀ x ∈ Icc (-L) L, 1 - v x ^ 2 ≠ 0)
      (hA : ∀ x ∈ Icc (-L) L, A x ≠ 0)
      (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
      (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A (ξ r)) r)
      (hode : ∀ r ∈ Ioo 0 T, A (ξ r) * deriv v (ξ r) =
        2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
      (ha : a < c.xc)
      (hcoeff : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧
        ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x)
      (hd₀ : d R = 1) (hH₀ : H R = 0)
      (hd : HasDerivWithinAt d (radialConjugationLogRate α R / A R) (Icc (-R) R) R)
      (hH : HasDerivWithinAt H (radialConjugationShiftRate α (v R) / A R) (Icc (-R) R) R)
      {outer : Set ℝ} (houter : outer ⊆ Ici R) (homap : MapsTo χ outer (Icc a c.xc)),
    let hR : 0 < R := hξpos hc
    let hS : S ≠ 0 := div_ne_zero (Real.sinh_pos_iff.mpr hξ₁).ne' hε.1.ne'
    let hRL : R ≤ L := (hξL ⟨hc.1.le, le_rfl⟩).2.le
    let hsub : Icc (-R) R ⊆ Icc (-L) L := Icc_subset_Icc (neg_le_neg hRL) hRL
    let hdenR := fun x (hx : x ∈ Icc (-R) R) => hden x (hsub hx)
    let hAR := fun x (hx : x ∈ Icc (-R) R) => hA x (hsub hx)
    let hden₀ := fun x (hx : x ∈ Icc 0 R) =>
      hdenR x ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩
    let hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
    let hP : ContinuousOn c.P (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).1.continuousAt.continuousWithinAt
    let hb : ContinuousOn c.b (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.1.continuousAt.continuousWithinAt
    let hq : ContinuousOn c.q (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.2.1.continuousAt.continuousWithinAt
    let Mode := JoinedSeparatedModeIndex R a c.xc
    let U := joinedCompatibleSpace c.eps Ω S hR ha
    let Src := JoinedL2Source R a c.xc S 1 1
    let embed := (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap
    let Φ := ∀ i : Mode, PhysicalJoinedDirichletMode c.eps α a R c.K S v c
      i.frequency Ω i.degree i.harmonic i.ball i.shell
    let base : U →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S)
        hR ha α v c hv₁ hden₀ hP hb hq
    ∀ [inst : DecidableEq Mode],
    let source : Mode → Src := joinedPhysicalModeSource frequency degree harmonic ball shell
      (fun i => i.isSolidHarmonic.contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) hv hdenR).continuousOn
      (fun i => i.ball_smooth_even.1.continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
      (fun i => i.shell_continuous.continuousOn)
    let test : JoinedPhysicalModalL2 R a c.xc S →L[ℝ] WithLp 2 (Lp ℝ 2 (ballForcingMeasure R 1) ×
        Lp ℝ 2 (shellForcingMeasure a c.xc S 1)) := baseFamilyInverseTest c.eps hS
    let rhs : JoinedL2Source R a c.xc S 1 1 →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleInnerRhs (ε := c.eps) (Ω := Ω) (S₀ := S)
        hR ha (test.comp U.subtypeL) embed
    ∀ (f : Φ) (w : Mode →₀ ℝ),
      let u : Mode → U := fun i =>
        ⟨((f i).toJoinedSmoothJetMode hR i.isSolidHarmonic hv ho hdenR hAR
            i.ball_smooth_even.1 i.ball_smooth_even.2).jet c.eps Ω S hR ha,
          JoinedSmoothJetMode.jet_mem_joinedCompatibleSpace _ hR ha⟩
      base (joinedModalSuperposition u w) = rhs (joinedModalSuperposition source w) := by
  intro ε hε rc T L v ξ d H c R K S A χ hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀
    hξpos hξL hden hA hdenClock hclock hode ha hcoeff hd₀ hH₀ hd hH outer houter homap hR hS hRL
    hsub hdenR hAR hden₀ hv₁ hP hb hq Mode U Src embed Φ base inst source test rhs f w u
  have hmode (i : Mode) : base (u i) = rhs (source i) := by
    apply ContinuousLinearMap.ext
    intro z
    let Lz : JoinedPhysicalModalL2 R a c.xc S →L[ℝ] ℝ :=
      joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq (u i : _) -
        (innerSL ℝ (embed (source i))).comp test
    have htest (q : JoinedSmoothJetMode R a c.xc) :
        Lz (q.jet c.eps Ω S hR ha) = 0 :=
      sub_eq_zero.mpr ((f i).seedJoinedPhysical_form_eq_test (m := frequency) (l := degree)
        (Y := harmonic) (h := ball) (g := shell) hε hℓ hα hα₁ hR hξc hξ₁ i.isSolidHarmonic
        (fun j => j.isSolidHarmonic.contDiff.continuous) hv ho hvp i.ball_smooth_even.1
        i.ball_smooth_even.2 hc hξ.continuous hξ₀ rfl hode ha
        (fun x hx => ⟨(hcoeff x hx).1, (hcoeff x hx).2.1, (hcoeff x hx).2.2.1,
          (hcoeff x hx).2.2.2.1⟩)
        (fun j => ((contDiffOn_ballForcing_radialA (α := α) hv hdenR).continuousOn.mul
          (Complex.continuous_ofReal.pow _).continuousOn).mul
          (j.ball_smooth_even.1.continuousOn.mono
            (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)))
        (fun j => j.shell_continuous.continuousOn) q)
    have hz : Lz (z : _) = 0 := joinedCompatibleSpace_le_ker hR ha Lz htest z.property
    exact sub_eq_zero.mp hz
  calc
    _ = joinedModalSuperposition (fun i => base (u i)) w :=
      baseFamilyInverseSolve_map_superposition base.toLinearMap u w
    _ = joinedModalSuperposition (fun i => rhs (source i)) w :=
      congrArg (fun g => joinedModalSuperposition g w) (funext hmode)
    _ = _ := (baseFamilyInverseSolve_map_superposition rhs.toLinearMap source w).symm

end PhysicalSolve

end NLW
