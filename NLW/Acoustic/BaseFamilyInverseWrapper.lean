module

public import NLW.Acoustic.BaseFamilyInverseSolve

import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The frozen base inverse of the actual seed from the basic estimate

Section 5.6. The shoots of the seed solve the weak equation on a dense class of sources. The basic
estimate ((5.40) at order zero, for compatible weak solutions of the base equation) then gives the
uniform shooting bound, the bounded inverse with its polynomial loss, its uniqueness and the
triviality of the kernels in each angular degree.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

private theorem baseFamilyInverse_map_superposition
    {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (u : ι → E) (w : ι →₀ ℝ) :
    L (joinedModalSuperposition u w) = joinedModalSuperposition (fun i => L (u i)) w := by
  change L (∑ i ∈ w.support, w i • u i) = ∑ i ∈ w.support, w i • L (u i)
  simp only [map_sum, LinearMap.map_smul]

section PhysicalSolve

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

variable {ℓ a : ℝ} {Ω : ℝ × ℝ}

/-- Section 5.6. For the actual seed with exponent `p`, assume the basic estimate (5.40) at order
zero with loss `ε ^ m`: every compatible weak solution `u` of the base equation with source `f`
satisfies `ε ^ m * ‖u‖ ≤ M * ‖f‖`. Then the base equation has a bounded inverse on all physical
sources with the same loss, the inverse is the only weak solution, and the base form has trivial
kernel in each angular degree. The shooting bound and the weak readback are proved here. -/
theorem exists_baseFamilyInverse_of_basicEstimate
    (p : ℕ) (_hp : Odd p) (hp5 : 5 ≤ p) :
    ∀ ε, ∀ hε : ε ∈ Ioo (0 : ℝ) 1,
    ∀ {rc T L : ℝ} {v ξ d H : ℝ → ℝ},
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let c := radialOuterCoefficients ε ℓ α v
    let R := ξ rc
    let K := radialCut ε
    let S := radialOuterRadius ε ℓ α
    let A := fun x => radialA α (v x)
    let χ := fun x => (radialKappa α (ε ^ 2 * ℓ) x - 1) / ε
    ∀ (hℓ : 0 < ℓ)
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
    let hden₀ := fun x (hx : x ∈ Icc 0 R) =>
      hdenR x ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩
    let hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
    let hP : ContinuousOn c.P (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).1.continuousAt.continuousWithinAt
    let hb : ContinuousOn c.b (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.1.continuousAt.continuousWithinAt
    let hq : ContinuousOn c.q (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.2.1.continuousAt.continuousWithinAt
    let U := joinedCompatibleSpace c.eps Ω S hR ha
    let embed := (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap
    let test : JoinedPhysicalModalL2 R a c.xc S →L[ℝ] WithLp 2 (Lp ℝ 2 (ballForcingMeasure R 1) ×
        Lp ℝ 2 (shellForcingMeasure a c.xc S 1)) := baseFamilyInverseTest c.eps hS
    let base : U →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S)
        hR ha α v c hv₁ hden₀ hP hb hq
    let rhs : JoinedL2Source R a c.xc S 1 1 →L[ℝ] U →L[ℝ] ℝ :=
      joinedCompatibleInnerRhs (ε := c.eps) (Ω := Ω) (S₀ := S)
        hR ha (test.comp U.subtypeL) embed
    ∀ (m : ℕ) {M : ℝ}, 0 ≤ M →
    (∀ f u, base u = rhs f → ε ^ m * ‖u‖ ≤ M * ‖f‖) →
    ∃ G : JoinedL2Source R a c.xc S 1 1 →L[ℝ] U,
      ε ^ m * ‖G‖ ≤ M ∧ (∀ f, base (G f) = rhs f) ∧ (∀ f u, base u = rhs f → G f = u) ∧
      ∀ l (z : U), z.val ∈ joinedCompatibleDegreeSpace c.eps Ω S hR ha l →
        base z = 0 → z = 0 := by
  intro ε hε rc T L v ξ d H α c R K S A χ hℓ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀
    hξpos hξL hden hA hdenClock hclock hode ha hcoeff hd₀ hH₀ hd hH outer houter homap hR hS
    hRL hsub hdenR hden₀ hv₁ hP hb hq U embed test base rhs m M hM hbasic
  classical
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hα : 0 < α := div_pos two_pos (by linarith only [hp'])
  have hα₁ : α < 1 := (div_lt_one (by linarith only [hp'])).2 (by linarith only [hp'])
  have hAR : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0 := fun x hx => hA x (hsub hx)
  have hpow : 0 < ε ^ m := pow_pos hε.1 _
  obtain ⟨shoot⟩ : Nonempty (∀ i : JoinedSeparatedModeIndex R a c.xc,
      PhysicalJoinedDirichletMode c.eps α a R c.K S v c
        i.frequency Ω i.degree i.harmonic i.ball i.shell) :=
    nonempty_joinedPhysicalSeparatedModeFamily Ω hε.1 hℓ hα hα₁ hscale hK hξ₁ hξc
      hc hL hv ho hvp hξ hξ₀ hξpos hξL hden hA hdenClock hclock hode ha hcoeff
      hd₀ hH₀ hd hH houter homap
  let mode (i : JoinedSeparatedModeIndex R a c.xc) :=
    (shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic
      hv ho hdenR hAR i.ball_smooth_even.1 i.ball_smooth_even.2
  let source : JoinedSeparatedModeIndex R a c.xc → JoinedL2Source R a c.xc S 1 1 :=
    joinedPhysicalModeSource frequency degree harmonic ball shell
      (fun i => i.isSolidHarmonic.contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) hv hdenR).continuousOn
      (fun i => i.ball_smooth_even.1.continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
      (fun i => i.shell_continuous.continuousOn)
  have hread (i : JoinedSeparatedModeIndex R a c.xc) (q : JoinedSmoothJetMode R a c.xc) :
      joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq
          ((mode i).jet c.eps Ω S hR ha) (q.jet c.eps Ω S hR ha) =
        ⟪embed (source i), test (q.jet c.eps Ω S hR ha)⟫_ℝ :=
    (shoot i).seedJoinedPhysical_form_eq_test (m := frequency) (l := degree) (Y := harmonic)
      (h := ball) (g := shell) hε hℓ hα hα₁ hR hξc hξ₁ i.isSolidHarmonic
      (fun j => j.isSolidHarmonic.contDiff.continuous) hv ho hvp i.ball_smooth_even.1
      i.ball_smooth_even.2 hc hξ.continuous hξ₀ rfl hode ha
      (fun x hx => ⟨(hcoeff x hx).1, (hcoeff x hx).2.1, (hcoeff x hx).2.2.1,
        (hcoeff x hx).2.2.2.1⟩)
      (fun j => ((contDiffOn_ballForcing_radialA (α := α) hv hdenR).continuousOn.mul
        (Complex.continuous_ofReal.pow _).continuousOn).mul
        (j.ball_smooth_even.1.continuousOn.mono
          (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)))
      (fun j => j.shell_continuous.continuousOn) q
  have hbound : ∀ w, ‖joinedModalSuperposition (fun i => (mode i).jet c.eps Ω S hR ha) w‖ ≤
      (M / ε ^ m) * ‖joinedModalSuperposition source w‖ := by
    intro w
    let u (i : JoinedSeparatedModeIndex R a c.xc) : U :=
      ⟨(mode i).jet c.eps Ω S hR ha, (mode i).jet_mem_joinedCompatibleSpace hR ha⟩
    have hmode (i : JoinedSeparatedModeIndex R a c.xc) : base (u i) = rhs (source i) := by
      apply ContinuousLinearMap.ext
      intro z
      let Lz : JoinedPhysicalModalL2 R a c.xc S →L[ℝ] ℝ :=
        joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq (u i : _) -
          (innerSL ℝ (embed (source i))).comp test
      have htest (q : JoinedSmoothJetMode R a c.xc) :
          Lz (q.jet c.eps Ω S hR ha) = 0 :=
        sub_eq_zero.mpr (hread i q)
      have hz : Lz (z : _) = 0 := joinedCompatibleSpace_le_ker hR ha Lz htest z.property
      exact sub_eq_zero.mp hz
    have hcore : base (joinedModalSuperposition u w) =
        rhs (joinedModalSuperposition source w) := by
      calc
        _ = joinedModalSuperposition (fun i => base (u i)) w :=
          baseFamilyInverse_map_superposition base.toLinearMap u w
        _ = joinedModalSuperposition (fun i => rhs (source i)) w :=
          congrArg (fun f => joinedModalSuperposition f w) (funext hmode)
        _ = _ := (baseFamilyInverse_map_superposition rhs.toLinearMap source w).symm
    have hcoe : (joinedModalSuperposition u w : JoinedPhysicalModalL2 R a c.xc S) =
        joinedModalSuperposition (fun i => (mode i).jet c.eps Ω S hR ha) w :=
      baseFamilyInverse_map_superposition U.subtype u w
    have h := hbasic _ _ hcore
    change ε ^ m * ‖(joinedModalSuperposition u w : JoinedPhysicalModalL2 R a c.xc S)‖ ≤ _ at h
    rw [hcoe, mul_comm] at h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hpow).2 h
  obtain ⟨G, hG, hweak⟩ := exists_joinedCompatibleBaseInverse_of_radialShoots hR ha hv ho
    hdenR hAR hP hb hq test embed shoot (div_nonneg hM hpow.le) hbound hread
  have huniq (f : JoinedL2Source R a c.xc S 1 1) (u : U) (hu : base u = rhs f) : G f = u := by
    have h₀ : base (u - G f) = rhs 0 := by
      rw [ContinuousLinearMap.map_sub, hu, ContinuousLinearMap.map_zero]
      exact sub_eq_zero.mpr (hweak f).symm
    have h := hbasic 0 (u - G f) h₀
    rw [norm_zero, mul_zero] at h
    have hn : ‖u - G f‖ ≤ 0 := nonpos_of_mul_nonpos_right h hpow
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hn)).symm
  refine ⟨G, ?_, hweak, huniq, fun l z _ hz => ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hpow).1 hG
  · have h := huniq 0 z (by rw [hz, ContinuousLinearMap.map_zero])
    rw [ContinuousLinearMap.map_zero] at h
    exact h.symm

end PhysicalSolve

end NLW
