module

public import NLW.Radial.BasicBCloseConnectKernel

import NLW.Radial.OuterCoefficientExtension
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.BasicBCloseConnectBase
import all NLW.Radial.BasicBCloseConnectEnergy
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.SolidHarmonicDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weak solutions with dense sources are finite sums of shoots

Section 5.6. The basic estimate is applied to smooth solutions only. For the actual base operator
there is a dense set of physical sources for which every compatible weak solution is the energy of a
finite sum of matched Dirichlet shoots, whose modal source is the given source. So the basic
estimate for finite sums of shoots applies to the radial solves of these sources.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- Section 5.6: a finite real superposition of shoots is one finite family of shoots indexed by an
initial segment of the natural numbers, for the energy and for the physical source. -/
theorem exists_shoots_of_superposition {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {J : Type*} [DecidableEq J] [Nonempty J] {m : J → ℤ × ℤ} {Ω : ℝ × ℝ} {l : J → ℕ}
    {Y : J → Space → ℝ} {h g : J → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (he : ∀ i, Function.Even (h i)) (hg : ∀ i, ContinuousOn (g i) (Icc a c.xc))
    (hR : 0 < R) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hA₀ : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R))
    (hh₀ : ∀ i, ContinuousOn (h i) (Icc 0 R)) (w : J →₀ ℝ) :
    ∃ (n : ℕ) (e : ℕ → J) (fw : ∀ k, PhysicalJoinedDirichletMode ε α a R K S v c (m (e k)) Ω
        (l (e k)) (Y (e k)) (fun x => (w (e k) : ℂ) * h (e k) x) (fun x => (w (e k) : ℂ) * g (e k) x))
      (hu : ∀ k, ContinuousOn (fun x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l (e k) *
        ((w (e k) : ℂ) * h (e k) x)) (Icc 0 R)),
      joinedPhysicalFiniteEnergy fw (fun k => (hY (e k)).contDiff) (Finset.range n) hR ha hP =
        joinedModalSuperposition (fun i =>
          ((f i).toJoinedSmoothJetMode hR (hY i) hv ho hden hA (hh i) (he i)).jet ε Ω S hR ha) w ∧
      joinedPhysicalModalSource (Finset.range n) S (fun k => m (e k)) (fun k => Y (e k))
        (fun k x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l (e k) * ((w (e k) : ℂ) * h (e k) x))
        (fun k x => (w (e k) : ℂ) * g (e k) x) (fun k _ => (hY (e k)).contDiff.continuous)
        (fun k _ => hu k) (fun k _ => (hg (e k)).const_mul _) =
          joinedModalSuperposition (joinedPhysicalModeSource (S := S) m l Y h g
            (fun i => (hY i).contDiff.continuous) hA₀ hh₀ hg) w := by
  let jet := fun i =>
    ((f i).toJoinedSmoothJetMode hR (hY i) hv ho hden hA (hh i) (he i)).jet ε Ω S hR ha
  let source := joinedPhysicalModeSource (S := S) m l Y h g
    (fun i => (hY i).contDiff.continuous) hA₀ hh₀ hg
  obtain ⟨e, hsum⟩ : ∃ e : ℕ → J, ∀ {E : Type} [AddCommMonoid E] (F : J → E),
      ∑ k ∈ Finset.range w.support.card, F (e k) = ∑ i ∈ w.support, F i := by
    rcases w.support.eq_empty_or_nonempty with hs | hs
    · refine ⟨fun _ => Classical.arbitrary J, fun F => ?_⟩
      rw [hs, Finset.card_empty, Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
    · exact exists_enumeration w.support hs
  let F := fun (i : J) (x : ℝ) => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x
  have hF (i : J) : ContinuousOn (F i) (Icc 0 R) :=
    (hA₀.mul (Complex.continuous_ofReal.pow _).continuousOn).mul (hh₀ i)
  have hfactor : (fun k x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l (e k) *
      ((w (e k) : ℂ) * h (e k) x)) = fun k x => (w (e k) : ℂ) * F (e k) x := by
    funext k x
    dsimp only [F]
    ring
  let fe := fun k => f (e k)
  refine ⟨w.support.card, e, fun k => (fe k).const_mul (w (e k) : ℂ) hR hv ho hden hA (hY (e k))
    (hh (e k)) (he (e k)) ha (fun x hx => (hP x hx).2), fun k => ?_, ?_, ?_⟩
  · rw [show (fun x : ℝ => (radialA α (v x) : ℂ) * (x : ℂ) ^ l (e k) *
      ((w (e k) : ℂ) * h (e k) x)) = fun x => (w (e k) : ℂ) * F (e k) x from congrFun hfactor k]
    exact (hF (e k)).const_mul _
  · have henergy := joinedPhysicalFiniteEnergy_sum_smul fe (fun k => (hY (e k)).contDiff)
      (Finset.range w.support.card) (fun k => w (e k)) hR ha hP hv ho hden hA
      (fun k => hY (e k)) (fun k => hh (e k)) (fun k => he (e k))
    dsimp only at henergy
    have hjet (k : ℕ) : joinedPhysicalFiniteEnergy fe (fun k => (hY (e k)).contDiff) {k} hR ha hP =
        jet (e k) :=
      joinedPhysicalFiniteEnergy_singleton_eq_jet fe (fun k => hY (e k)) hR ha hv ho hden hA
        (fun k => hh (e k)) (fun k => he (e k)) hP k
    simp only [hjet] at henergy
    exact henergy.trans (hsum fun i => w i • jet i)
  · have hsource := source_sum_smul (Finset.range w.support.card) (fun k => w (e k)) (a := a)
      (b := c.xc) S (fun k => m (e k)) (fun k => Y (e k)) (fun k => F (e k)) (fun k => g (e k))
      (fun k => (hY (e k)).contDiff.continuous) (fun k => hF (e k)) (fun k => hg (e k))
    simp only [joinedPhysicalModalSource_singleton_comp e _ S m Y F g
      (fun i => (hY i).contDiff.continuous) hF hg] at hsource
    change _ = ∑ k ∈ Finset.range w.support.card, w (e k) • source (e k) at hsource
    refine Eq.trans ?_ (hsource.trans (hsum fun i => w i • source i))
    unfold joinedPhysicalModalSource
    apply congrArg (WithLp.toLp 1)
    refine Prod.ext (congrArg (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ) ?_) rfl
    ext z
    simp only [ContinuousMap.coe_mk, joinedModalTrace]
    exact Finset.sum_congr rfl fun k _ => congrArg (matchedTorusPair (m (e k)) z.1.2 (Y (e k) z.2))
      (congrFun (congrFun hfactor k) z.1.1)

/-- A linear equation solved by each mode is solved by finite superpositions, and
its solutions are unique if the homogeneous equation has only the zero solution. -/
private theorem eq_superposition_of_kernel {I V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (base : V →L[ℝ] V →L[ℝ] ℝ)
    (rhs : F →L[ℝ] V →L[ℝ] ℝ) (e : I → V) (source : I → F)
    (hmode : ∀ i, base (e i) = rhs (source i)) (hker : ∀ z, base z = 0 → z = 0) (w : I →₀ ℝ)
    {u : V} (hu : base u = rhs (joinedModalSuperposition source w)) :
    u = joinedModalSuperposition e w := by
  have hcore : base (joinedModalSuperposition e w) = rhs (joinedModalSuperposition source w) := by
    calc
      _ = joinedModalSuperposition (fun i => base (e i)) w :=
        basicBConnectBase_map_superposition base.toLinearMap e w
      _ = joinedModalSuperposition (fun i => rhs (source i)) w :=
        congrArg (fun g => joinedModalSuperposition g w) (funext hmode)
      _ = _ := (basicBConnectBase_map_superposition rhs.toLinearMap source w).symm
  exact sub_eq_zero.mp (hker _ (by rw [map_sub, hu, hcore, sub_self]))

/-- Section 5.6: if smooth jets solve the base equation and the kernel is trivial, a compatible weak
solution with a finite sum of the mode sources is the finite sum of the jets. -/
private theorem coe_eq_superposition_of_jets {I : Type*} {R a b S α η : ℝ} {Ω : ℝ × ℝ}
    {v : ℝ → ℝ} {c : OuterCoefficients} (hR : 0 < R) (hab : a < b)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (test : JoinedPhysicalModalL2 R a b S →L[ℝ] H) (embed : JoinedL2Source R a b S 1 1 →L[ℝ] H)
    (mode : I → JoinedSmoothJetMode R a b) (source : I → JoinedL2Source R a b S 1 1)
    (hread : ∀ i (q : JoinedSmoothJetMode R a b),
      joinedFullDomainEnergyForm α v c hv hden hP hb hq
          ((mode i).jet η Ω S hR hab) (q.jet η Ω S hR hab) =
        ⟪embed (source i), test (q.jet η Ω S hR hab)⟫_ℝ)
    (hker : ∀ z, joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq z = 0 → z = 0) (w : I →₀ ℝ)
    (u : joinedCompatibleSpace η Ω S hR hab)
    (hu : joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S) hR hab α v c hv hden hP hb hq u =
      joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S) hR hab
        (test.comp (joinedCompatibleSpace η Ω S hR hab).subtypeL) embed
          (joinedModalSuperposition source w)) :
    (u : JoinedPhysicalModalL2 R a b S) =
      joinedModalSuperposition (fun i => (mode i).jet η Ω S hR hab) w := by
  let V := joinedCompatibleSpace η Ω S hR hab
  let base : V →L[ℝ] V →L[ℝ] ℝ :=
    joinedCompatibleEnergyForm (ε := η) (Ω := Ω) (S := S) hR hab α v c hv hden hP hb hq
  let rhs : JoinedL2Source R a b S 1 1 →L[ℝ] V →L[ℝ] ℝ :=
    joinedCompatibleInnerRhs (ε := η) (Ω := Ω) (S₀ := S) hR hab (test.comp V.subtypeL) embed
  let em (i : I) : V := ⟨(mode i).jet η Ω S hR hab, (mode i).jet_mem_joinedCompatibleSpace hR hab⟩
  have hmode (i : I) : base (em i) = rhs (source i) := by
    apply ContinuousLinearMap.ext
    intro z
    let Lz : JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
      joinedFullDomainEnergyForm α v c hv hden hP hb hq (em i : _) -
        (innerSL ℝ (embed (source i))).comp test
    have htest (q : JoinedSmoothJetMode R a b) : Lz (q.jet η Ω S hR hab) = 0 :=
      sub_eq_zero.mpr (hread i q)
    have hz : Lz (z : _) = 0 := joinedCompatibleSpace_le_ker hR hab Lz htest z.property
    exact sub_eq_zero.mp hz
  have huw : u = joinedModalSuperposition em w :=
    eq_superposition_of_kernel base rhs em source hmode hker w hu
  rw [huw]
  exact basicBConnectBase_map_superposition V.subtype em w

private theorem nonempty_separatedModeIndex (R a b : ℝ) :
    Nonempty (JoinedSeparatedModeIndex R a b) := by
  have h₀ : IsSolidHarmonic 0 (fun _ : Space => (0 : ℝ)) :=
    ⟨contDiff_const, fun t x => (mul_zero _).symm, fun x => by
      simp only [InnerProductSpace.laplacian_const, Pi.zero_apply]⟩
  let j : BallForcingMode R :=
    { frequency := 0
      degree := 0
      harmonic := fun _ => 0
      isSolidHarmonic := h₀
      divided := fun _ => 0
      smooth_divided := contDiffOn_const
      even_divided := fun _ => rfl
      vanishes_near_edge := ⟨1, one_pos, fun _ _ => rfl⟩ }
  classical
  exact ⟨⟨(Finsupp.single j 1, 0), Sum.inl ⟨j, by
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero⟩⟩⟩

section PhysicalSolve

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

/-- Section 5.6: `u` is the energy of a finite sum of matched Dirichlet shoots, and `src` is the
modal source of these shoots. This is the class of solutions in the basic estimate
`exists_eventually_matchedShoots_basicB_source`. -/
def IsJoinedShootSum {ε a R S : ℝ} (α K : ℝ) {Ω : ℝ × ℝ} (v : ℝ → ℝ) (c : OuterCoefficients)
    (hR : 0 < R) (ha : a < c.xc)
    (hP₀ : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (src : JoinedL2Source R a c.xc S 1 1) (u : joinedCompatibleSpace ε Ω S hR ha) : Prop :=
  ∃ (s : Finset ℕ) (mode : ℕ → ℤ × ℤ) (l : ℕ → ℕ) (H : ℕ → Space → ℝ) (h g₀ : ℕ → ℝ → ℂ)
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (mode i) Ω (l i) (H i)
      (h i) (g₀ i)) (hH : ∀ i, IsSolidHarmonic (l i) (H i))
    (_ : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (hg₀ : ∀ i, ContinuousOn (g₀ i) (Icc a c.xc))
    (hu₀ : ∀ i, ContinuousOn (fun x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x)
      (Icc 0 R)),
    (u : JoinedPhysicalModalL2 R a c.xc S) =
      joinedPhysicalFiniteEnergy f (fun i => (hH i).contDiff) s hR ha hP₀ ∧
    src = joinedPhysicalModalSource s S mode H
      (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) g₀
      (fun i _ => (hH i).contDiff.continuous) (fun i _ => hu₀ i) (fun i _ => hg₀ i)

/-- Section 5.6: there is a dense set of sources for which every weak solution of the base equation
is a finite sum of matched Dirichlet shoots. -/
def JoinedShootsDense {a R S : ℝ} (α K ε : ℝ) (Ω : ℝ × ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hR : 0 < R) (ha : a < c.xc)
    (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
    (hq : ContinuousOn c.q (Icc a c.xc))
    (hP₀ : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (test : JoinedPhysicalModalL2 R a c.xc S →L[ℝ] E)
    (embed : JoinedL2Source R a c.xc S 1 1 →L[ℝ] E) : Prop :=
  ∃ Dsrc : Set (JoinedL2Source R a c.xc S 1 1), Dense Dsrc ∧
    ∀ src ∈ Dsrc, ∀ u : joinedCompatibleSpace ε Ω S hR ha,
      joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S) hR ha α v c hv₁ hden₀ hP hb hq u =
        joinedCompatibleInnerRhs (ε := ε) (Ω := Ω) (S₀ := S) hR ha
          (test.comp (joinedCompatibleSpace ε Ω S hR ha).subtypeL) embed src →
      IsJoinedShootSum α K v c hR ha hP₀ src u

/- The dense set is the set of finite sums of the sources of the shoots. -/
private theorem exists_dense_solution_eq_shoots {ε α a R K S : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ}
    {c : OuterCoefficients} (hR : 0 < R) (ha : a < c.xc)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hden : ∀ y, 1 - v y ^ 2 ≠ 0)
    (hA : ∀ y, radialA α (v y) ≠ 0)
    (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
    (hq : ContinuousOn c.q (Icc a c.xc))
    (hP₀ : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (test : JoinedPhysicalModalL2 R a c.xc S →L[ℝ] E)
    (embed : JoinedL2Source R a c.xc S 1 1 →L[ℝ] E)
    (shoot : ∀ i : JoinedSeparatedModeIndex R a c.xc, PhysicalJoinedDirichletMode ε α a R K S v c
      i.frequency Ω i.degree i.harmonic i.ball i.shell)
    (hread : ∀ (hA₀ : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R))
      (hh₀ : ∀ i : JoinedSeparatedModeIndex R a c.xc, ContinuousOn i.ball (Icc 0 R)) [DecidableEq
        (JoinedSeparatedModeIndex R a c.xc)] (i : JoinedSeparatedModeIndex R a c.xc)
      (z : JoinedSmoothJetMode R a c.xc),
      joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq
          (((shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic hv ho (fun y _ => hden y)
            (fun y _ => hA y) i.ball_smooth_even.1 i.ball_smooth_even.2).jet ε Ω S hR ha)
          (z.jet ε Ω S hR ha) =
        ⟪embed (joinedPhysicalModeSource (S := S) (a := a) (b := c.xc) frequency degree harmonic
          ball shell (fun j => j.isSolidHarmonic.contDiff.continuous) hA₀ hh₀
          (fun j => j.shell_continuous.continuousOn) i), test (z.jet ε Ω S hR ha)⟫_ℝ)
    (hker : ∀ z, joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S)
      hR ha α v c hv₁ hden₀ hP hb hq z = 0 → z = 0) :
    JoinedShootsDense α K ε Ω v c hR ha hv₁ hden₀ hP hb hq hP₀ test embed := by
  classical
  have hA₀ : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R) :=
    (contDiffOn_ballForcing_radialA (α := α) hv (R := R) (fun y _ => hden y)).continuousOn
  have hh₀ (i : JoinedSeparatedModeIndex R a c.xc) : ContinuousOn i.ball (Icc 0 R) :=
    i.ball_smooth_even.1.continuousOn.mono
      (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)
  let source := joinedPhysicalModeSource (S := S) (a := a) (b := c.xc) frequency degree harmonic
    ball shell (fun i : JoinedSeparatedModeIndex R a c.xc => i.isSolidHarmonic.contDiff.continuous)
    hA₀ hh₀ (fun i => i.shell_continuous.continuousOn)
  have hdense : DenseRange (joinedModalSuperposition source) :=
    denseRange_joinedPhysicalModeSource (a := a) (b := c.xc) (S := S) hR hv (fun y _ => hden y)
      (fun x _ => hA x)
  refine ⟨range (joinedModalSuperposition source), hdense, ?_⟩
  rintro _ ⟨w, rfl⟩ u hu
  have hcoe := coe_eq_superposition_of_jets hR ha hv₁ hden₀ hP hb hq test embed
    (fun i => (shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic hv ho
      (fun y _ => hden y) (fun y _ => hA y) i.ball_smooth_even.1 i.ball_smooth_even.2)
    source (hread hA₀ hh₀) hker w u hu
  have : Nonempty (JoinedSeparatedModeIndex R a c.xc) := nonempty_separatedModeIndex R a c.xc
  obtain ⟨n, e, fw, huw₀, hen, hsrc⟩ := exists_shoots_of_superposition (ε := ε) (K := K)
    (S := S) shoot
    (fun i => i.isSolidHarmonic) (fun i => i.ball_smooth_even.1) (fun i => i.ball_smooth_even.2)
    (fun i => i.shell_continuous.continuousOn) hR ha hP₀ hv ho (fun y _ => hden y)
    (fun y _ => hA y) hA₀ hh₀ w
  exact ⟨Finset.range n, _, _, _, _, _, fw, fun k => (e k).isSolidHarmonic,
    fun k => contDiffOn_const.mul (e k).ball_smooth_even.1,
    fun k => (e k).shell_continuous.continuousOn.const_mul _, huw₀, hcoe.trans hen.symm, hsrc.symm⟩

/- The pairing identity for the shoots at one actual clock. -/
private theorem actualClock_read {ε ℓ α a₀ Cρ rc R a : ℝ} {v ξ q : ℝ → ℝ} (Ω : ℝ × ℝ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hslope : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hRe : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hR : 0 < R)
    (hden : ∀ y, 1 - v y ^ 2 ≠ 0) (hA : ∀ y, radialA α (v y) ≠ 0) :
    let c := radialOuterCoefficients ε ℓ α v
    let S := radialOuterRadius ε ℓ α
    ∀ (hS : S ≠ 0) (ha : a < c.xc) (_hcoeff : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧
        ContDiffAt ℝ ∞ c.b x ∧ ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x)
      (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
      (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
      (hq : ContinuousOn c.q (Icc a c.xc))
      (shoot : ∀ i : JoinedSeparatedModeIndex R a c.xc, PhysicalJoinedDirichletMode c.eps α a R c.K
        S v c i.frequency Ω i.degree i.harmonic i.ball i.shell)
      (hA₀ : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R))
      (hh₀ : ∀ i : JoinedSeparatedModeIndex R a c.xc, ContinuousOn i.ball (Icc 0 R)) [DecidableEq
        (JoinedSeparatedModeIndex R a c.xc)] (i : JoinedSeparatedModeIndex R a c.xc)
      (z : JoinedSmoothJetMode R a c.xc),
      joinedFullDomainEnergyForm α v c hv₁ hden₀ hP hb hq
          (((shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic hslope.smooth hslope.odd
            (fun y _ => hden y) (fun y _ => hA y) i.ball_smooth_even.1
            i.ball_smooth_even.2).jet c.eps Ω S hR ha) (z.jet c.eps Ω S hR ha) =
        ⟪(seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap
          (joinedPhysicalModeSource (S := S) (a := a) (b := c.xc) frequency degree harmonic
            ball shell (fun j => j.isSolidHarmonic.contDiff.continuous) hA₀ hh₀
            (fun j => j.shell_continuous.continuousOn) i),
          baseFamilyInverseTest c.eps hS (z.jet c.eps Ω S hR ha)⟫_ℝ := by
  intro c S hS ha hcoeff hv₁ hden₀ hP hb hq shoot hA₀ hh₀ _ i z
  exact (shoot i).seedJoinedPhysical_form_eq_test (m := frequency) (l := degree) (Y := harmonic)
    (h := ball) (g := shell) hε hℓ hα hα₁ hR hRe H.unit_radius_pos i.isSolidHarmonic
    (fun j => j.isSolidHarmonic.contDiff.continuous) hslope.smooth hslope.odd hslope.bounds
    i.ball_smooth_even.1 i.ball_smooth_even.2 (rc := rc) (T := rc + 1)
    ⟨H.time_pos, lt_add_one _⟩ H.smooth.continuous H.zero (H.seam.trans hRe.symm)
    (fun r hr => hslope.ode _ (by rw [← H.zero]; exact H.strictMono hr.1)) ha hcoeff
    (fun j => (hA₀.mul (Complex.continuous_ofReal.pow _).continuousOn).mul (hh₀ j))
    (fun j => j.shell_continuous.continuousOn) z

/- The clock, the lower bound for the cut and the coefficient signs at small `ε`. -/
private theorem exists_eventually_actualBase_clock {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ Cρ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      ε ∈ Ioo (0 : ℝ) 1 ∧ α < 1 ∧ 1 ≤ radialCut ε ∧
      (∃ ξ q rc, IsActualRadialClock ε ℓ α (Real.exp (-2) * ℓ) Cρ v ξ q rc) ∧
      ∀ x ∈ Icc (-3 * radialCut ε / ε) c.xc, ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧
        ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x := by
  obtain ⟨Cρ, -, hclock⟩ := exists_eventually_isActualRadialClock
  refine ⟨Cρ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    hclock hℓ, eventually_radialOuterCoefficients hℓ] with ε hε hε₁ hclockε houter
  have hε : 0 < ε := hε
  intro α hα hαs hround v hslope c
  have hαhalf : α < 1 / 2 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁.2.le
    linarith only [hαs, h5]
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  obtain ⟨-, -, -, hK, -, -, -, -, -, -, -, -, hcoeff, -⟩ :=
    houter α hα hαhalf hround (abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL₀ hround)
      v hslope.smooth hslope.equation hslope.compare
  refine ⟨hε₁, by linarith only [hαhalf], hK, hclockε α hα hαs hround v hslope, fun x hx => ?_⟩
  have h := hcoeff x hx
  exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le (by positivity) h.2.2.2.1,
    le_trans (by norm_num) h.2.2.2.2.2.2.1⟩

/- The dense set of sources at one actual clock. -/
private theorem actualClock_solution_eq_shoots {ε ℓ α a₀ Cρ rc R a : ℝ} {v ξ q : ℝ → ℝ}
    (Ω : ℝ × ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hK : 1 ≤ radialCut ε) (hslope : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hRe : R = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hR : 0 < R) :
    let c := radialOuterCoefficients ε ℓ α v
    let S := radialOuterRadius ε ℓ α
    ∀ (hS : S ≠ 0) (ha : a < c.xc) (_hcoeff : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧
        ContDiffAt ℝ ∞ c.b x ∧ ContDiffAt ℝ ∞ c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x)
      (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
      (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
      (hq : ContinuousOn c.q (Icc a c.xc))
      (hP₀ : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
      (_hker : ∀ z, joinedCompatibleEnergyForm (ε := c.eps) (Ω := Ω) (S := S)
        hR ha α v c hv₁ hden₀ hP hb hq z = 0 → z = 0),
      JoinedShootsDense α c.K c.eps Ω v c hR ha hv₁ hden₀ hP hb hq hP₀
        (baseFamilyInverseTest c.eps hS)
        (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap := by
  intro c S hS ha hcoeff hv₁ hden₀ hP hb hq hP₀ hker
  have hden (y : ℝ) : 1 - v y ^ 2 ≠ 0 := (H.coefficient y).1.ne'
  have hA (y : ℝ) : radialA α (v y) ≠ 0 := (H.coefficient y).2.1.ne'
  obtain ⟨shoot⟩ := actualClock_shoots Ω hε.1 hℓ hα hα₁ hK hslope H hRe hR ha hcoeff
  have hread := actualClock_read Ω hε hℓ hα hα₁ hslope H hRe hR hden hA hS ha
    (fun x hx => ⟨(hcoeff x hx).1, (hcoeff x hx).2.1, (hcoeff x hx).2.2.1,
      (hcoeff x hx).2.2.2.1⟩) hv₁ hden₀ hP hb hq shoot
  exact exists_dense_solution_eq_shoots hR ha hslope.smooth hslope.odd hden hA hv₁ hden₀ hP hb hq
    hP₀ _ _ shoot hread hker

private theorem eventually_actualBase_solution_eq_shoots {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let S := radialOuterRadius ε ℓ α
      ∀ {R a : ℝ}, R = radialXi α (ε ^ 2 * ℓ) (radialCut ε) → a = -3 * radialCut ε / ε →
      ∀ {Ω : ℝ × ℝ} (hS : S ≠ 0) (hR : 0 < R) (ha : a < c.xc)
        (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
        (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
        (hq : ContinuousOn c.q (Icc a c.xc))
        (hP₀ : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0),
      JoinedShootsDense α c.K c.eps Ω v c hR ha hv₁ hden₀ hP hb hq hP₀
        (baseFamilyInverseTest c.eps hS)
        (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap := by
  obtain ⟨Cρ, hclock⟩ := exists_eventually_actualBase_clock hℓ
  filter_upwards [hclock, eventually_actualBase_kernel_eq_zero hℓ] with ε hclockε hker
  intro α hα hαs hround v hslope c S R a hRe hae Ω hS hR ha hv₁ hden₀ hP hb hq hP₀
  obtain ⟨hε, hα₁, hK, ⟨ξ, q, rc, Hc⟩, hcoeff⟩ := hclockε α hα hαs hround v hslope
  exact actualClock_solution_eq_shoots Ω hε hℓ hα hα₁ hK hslope Hc hRe hR hS ha
    (fun x hx => hcoeff x (hae ▸ hx)) hv₁ hden₀ hP hb hq hP₀
    (hker α hα hαs hround v hslope hRe hae hR ha hv₁ hden₀ hP hb hq)

/-- Section 5.6 for the actual base operator. For all small `ε` and every odd `p` within one of the
exponent parameter there is a dense set of physical sources, such that every compatible weak
solution with such a source is the energy of a finite sum of matched Dirichlet shoots, and the
source is the modal source of these shoots. -/
theorem eventually_baseFamily_solution_eq_shoots {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ v : ℝ → ℝ,
      let α : ℝ := 2 / ((p : ℝ) - 1)
      IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let S := radialOuterRadius ε ℓ α
      ∀ {R a : ℝ}, R = radialXi α (ε ^ 2 * ℓ) (radialCut ε) → a = -3 * radialCut ε / ε →
      ∀ {Ω : ℝ × ℝ} (hS : S ≠ 0) (hR : 0 < R) (ha : a < c.xc)
        (hv₁ : ContDiff ℝ 1 v) (hden₀ : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
        (hP : ContinuousOn c.P (Icc a c.xc)) (hb : ContinuousOn c.b (Icc a c.xc))
        (hq : ContinuousOn c.q (Icc a c.xc))
        (hP₀ : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0),
      JoinedShootsDense α c.K c.eps Ω v c hR ha hv₁ hden₀ hP hb hq hP₀
        (baseFamilyInverseTest c.eps hS)
        (seedModalPhysicalSourceEquiv R a c.xc S).toContinuousLinearMap := by
  filter_upwards [eventually_actualBase_solution_eq_shoots hℓ,
    eventually_two_div_sub_one_pos hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 5] with ε hsol hrad hsmall p hp hpε v
  exact hsol _ (hrad p hpε) (hsmall p hp hpε) (abs_one_div_sub_scale_le_half hpε) v

end PhysicalSolve

end NLW
