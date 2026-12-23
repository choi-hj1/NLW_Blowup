module

public import NLW.Acoustic.GraphTrialSeedInverseActual

import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalNormComparison
import all NLW.Radial.JoinedPhysicalCompletion
import Mathlib.Tactic.FinCases

/-! # Physical shooting jets for the joined seed inverse

Section 5.6. The finite shooting estimate uses the same energy slots as the compatible completion.
The two physical source components are realized in a Hilbert product for the source pairing.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

section Source

variable (R a b S : ℝ)

local notation "BallSource" => Lp ℝ 2 (ballForcingMeasure R 1)
local notation "ShellSource" => Lp ℝ 2 (shellForcingMeasure a b S 1)

/-- The Hilbert product realization of the two physical source components. -/
noncomputable def seedModalPhysicalSourceEquiv :
    JoinedL2Source R a b S 1 1 ≃L[ℝ] WithLp 2 (BallSource × ShellSource) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ BallSource ShellSource).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ BallSource ShellSource).symm

/-- The source embedding preserves both physical source components. -/
theorem seedModalPhysicalSourceEmbed_injective :
    Function.Injective (seedModalPhysicalSourceEquiv R a b S).toContinuousLinearMap :=
  (seedModalPhysicalSourceEquiv R a b S).injective

end Source

section Slots

variable {ι : Type*} {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
  {h g : ι → ℝ → ℂ}

/-- Section 5.6. The shooting energy of a singleton is the compatible jet of the same shoot. The
radial representatives agree on the intervals supporting the two measures. -/
theorem joinedPhysicalFiniteEnergy_singleton_eq_jet
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hs : ∀ i, IsSolidHarmonic (l i) (Y i))
    (hR : 0 < R) (ha : a < c.xc)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (he : ∀ i, Function.Even (h i))
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (i : ι) :
    joinedPhysicalFiniteEnergy f (fun j => (hs j).contDiff) {i} hR ha hP =
      ((f i).toJoinedSmoothJetMode hR (hs i) hv ho hden hA (hh i) (he i)).jet ε Ω S hR ha := by
  let q := (f i).toJoinedSmoothJetMode hR (hs i) hv ho hden hA (hh i) (he i)
  let slots := physical_slots_memLp f (fun j => (hs j).contDiff) {i} hR ha hP
  change _ = q.jet ε Ω S hR ha
  have hsub : Icc 0 R ⊆ Icc (-R) R :=
    fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩
  have hball (x : ℝ) (hx : x ∈ Icc 0 R) :
      q.ballRadial x =
        (l i : ℂ) * (x : ℂ) ^ (l i - 1) * (f i).ballAmplitude x +
          (x : ℂ) ^ l i * (f i).ballSlope x := by
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
      Complex.ofRealCLM.hasDerivAt
    have hpos := ((f i).regular.hasDerivWithinAt_position x (hsub hx)).mono hsub
    have hderiv := ((hcast.fun_pow (l i)).hasDerivWithinAt (s := Icc 0 R)).fun_mul hpos
    change derivWithin (fun t : ℝ => (t : ℂ) ^ l i * (f i).ballAmplitude t)
      (Icc 0 R) x = _
    simpa only [mul_one] using hderiv.derivWithin (uniqueDiffOn_Icc hR x hx)
  have hshell (x : ℝ) (hx : x ∈ Icc a c.xc) :
      q.shellRadial x = (f i).shellFlux x / (c.P x : ℂ) :=
    ((f i).matched.shell.hasDerivWithinAt_position x hx).derivWithin
      (uniqueDiffOn_Icc ha x hx)
  have haeShell : ∀ᵐ x ∂shellIntervalMeasure a c.xc, x ∈ Ioc a c.xc :=
    ae_restrict_mem measurableSet_Ioc
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp only [joinedPhysicalFiniteEnergy, JoinedSmoothJetMode.jet, WithLp.ofLp_toLp]
    apply MemLp.toLp_congr
    filter_upwards [joined_strip_ae_mem 0 R (joinedAngularArea S)] with z hz
    simp only [JoinedSmoothJetMode.ballVector, joinedBallModalEnergyVector, joinedModalTrace,
      Finset.sum_singleton, hball z.1 (Ioc_subset_Icc_self hz)]; rfl
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro j
      fin_cases j
      · let hvLp := joined_shell_memLp_of_continuousOn
          ((q.shellSlice S).continuous.comp_continuousOn q.shell_smooth.continuousOn)
        change slots.2.1.toLp _ = hvLp.toLp _
        refine MemLp.toLp_congr slots.2.1 hvLp ?_
        exact Filter.Eventually.of_forall fun x => by
          simp only [Finset.sum_singleton, Function.comp_apply]; rfl
      · let hdLp := joined_shell_memLp_of_continuousOn
          ((q.shellSlice S).continuous.comp_continuousOn (q.shellRadial_continuousOn ha))
        change slots.2.2.1.toLp _ = hdLp.toLp _
        refine MemLp.toLp_congr slots.2.2.1 hdLp ?_
        filter_upwards [haeShell] with x hx
        simp only [Finset.sum_singleton, Function.comp_apply,
          hshell x (Ioc_subset_Icc_self hx)]; rfl
      · let hwLp := joined_shell_memLp_of_continuousOn
          ((q.shellSlice S).continuous.comp_continuousOn
            (q.shell_smooth.continuousOn.const_mul
              (Complex.I * ((ε * matchedBallFrequency q.frequency Ω ε : ℝ) : ℂ))))
        change slots.2.2.2.1.toLp _ = hwLp.toLp _
        refine MemLp.toLp_congr slots.2.2.2.1 hwLp ?_
        exact Filter.Eventually.of_forall fun x => by
          simp only [Finset.sum_singleton, Function.comp_apply]; rfl
    · simp only [joinedPhysicalFiniteEnergy, JoinedSmoothJetMode.jet, WithLp.ofLp_toLp]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall fun x => by
        simp only [Finset.sum_singleton, Function.comp_apply]; rfl

end Slots

section PhysicalSolve

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

variable {ℓ α a : ℝ} {Ω : ℝ × ℝ}

/-- Section 5.6. On the physical shooting interval, select regular joined Dirichlet modes and
complete their superpositions in the compatible norm. The estimate is taken in the physical shooting
slots. The weak pairing is required on smooth compatible tests throughout both domains. -/
theorem exists_seedModalPhysicalBaseInverse
    (p : ℕ) (_hp : Odd p) {pMin : ℕ} (_hpMin : pMin ≤ p) {ε₀ : ℝ} :
    ∀ ε ∈ Ioo (0 : ℝ) ε₀,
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
    let hPdiff : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0 :=
      fun x hx => ⟨(hcoeff x hx).1.differentiableAt (by simp),
        (hcoeff x hx).2.2.2.1.ne'⟩
    let Mode := JoinedSeparatedModeIndex R a c.xc
    let Energy := JoinedPhysicalModalL2 R a c.xc S
    let Src := JoinedL2Source R a c.xc S 1 1
    let U := joinedCompatibleSpace c.eps Ω S hR ha
    let embed := (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap
    let Φ := ∀ i : Mode, PhysicalJoinedDirichletMode c.eps α a R c.K S v c
      i.frequency Ω i.degree i.harmonic i.ball i.shell
    let B : Energy →L[ℝ] Energy →L[ℝ] ℝ :=
      joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq
    ∀ [inst : DecidableEq Mode],
    let source : Mode → Src := joinedPhysicalModeSource frequency degree harmonic ball shell
      (fun i => i.isSolidHarmonic.contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) hv hdenR).continuousOn
      (fun i => i.ball_smooth_even.1.continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
      (fun i => i.shell_continuous.continuousOn)
    ∀ (test : Energy →L[ℝ] WithLp 2 (Lp ℝ 2 (ballForcingMeasure R 1) ×
        Lp ℝ 2 (shellForcingMeasure a c.xc S 1))) {M : ℝ}, 0 ≤ M →
    (∀ (f : Φ) w,
      ‖joinedModalSuperposition
        (fun i => joinedPhysicalFiniteEnergy f
          (fun j => j.isSolidHarmonic.contDiff) {i} hR ha hPdiff) w‖ ≤
        M * ‖joinedModalSuperposition source w‖) →
    (∀ (f : Φ) i (q : JoinedSmoothJetMode R a c.xc),
      B (joinedPhysicalFiniteEnergy f (fun j => j.isSolidHarmonic.contDiff) {i} hR ha hPdiff)
          (q.jet c.eps Ω S hR ha) =
        ⟪embed (source i), test (q.jet c.eps Ω S hR ha)⟫_ℝ) →
    ∃ G : Src →L[ℝ] U, ‖G‖ ≤ M ∧ ∀ f,
      joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S)
        hR ha α v c hv₁ hden₀ hP hb hq (G f) =
        joinedCompatibleInnerRhs (ε := c.eps) (Ω := Ω) (S₀ := S)
          hR ha (test.comp U.subtypeL) embed f := by
  intro ε hε rc T L v ξ d H c R K S A χ
  intro hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀ hξpos
    hξL hden hA hdenClock hclock hode ha hcoeff hd₀ hH₀ hd hH outer houter homap
  intro hR hRL hsub hdenR hAR hden₀ hv₁ hP hb hq hPdiff Mode Energy Src U embed Φ B
  intro inst source test M hM hestimate hread
  obtain ⟨shoot⟩ : Nonempty Φ :=
    nonempty_joinedPhysicalSeparatedModeFamily Ω hε.1 hℓ hα hα₁ hscale hK hξ₁ hξc
      hc hL hv ho hvp hξ hξ₀ hξpos hξL hden hA hdenClock hclock hode ha hcoeff
      hd₀ hH₀ hd hH houter homap
  let jet (i : Mode) : Energy :=
    ((shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic hv ho hdenR hAR
      i.ball_smooth_even.1 i.ball_smooth_even.2).jet c.eps Ω S hR ha
  have hslot (i : Mode) :
      joinedPhysicalFiniteEnergy shoot (fun j => j.isSolidHarmonic.contDiff) {i} hR ha hPdiff =
        jet i :=
    joinedPhysicalFiniteEnergy_singleton_eq_jet shoot
      (fun j => j.isSolidHarmonic) hR ha hv ho hdenR hAR
      (fun j => j.ball_smooth_even.1) (fun j => j.ball_smooth_even.2) hPdiff i
  apply exists_joinedCompatibleBaseInverse_of_radialShoots hR ha hv ho hdenR hAR
    hP hb hq test embed shoot hM
  · intro w
    change ‖joinedModalSuperposition jet w‖ ≤ M * ‖joinedModalSuperposition source w‖
    simpa only [hslot] using hestimate shoot w
  · intro i q
    change B (jet i) (q.jet c.eps Ω S hR ha) =
      ⟪embed (source i), test (q.jet c.eps Ω S hR ha)⟫_ℝ
    simpa only [hslot] using hread shoot i q

end PhysicalSolve

end NLW
