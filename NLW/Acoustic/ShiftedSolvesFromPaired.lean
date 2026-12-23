module

public import NLW.Acoustic.ShiftedPairedSolver
public import NLW.Acoustic.ConditionalFiniteTimeBlowup
public import NLW.Acoustic.ShiftedInteriorDirichlet
public import NLW.Acoustic.ShiftedNormalRegularity

/-! # Shifted periodic solves from the paired energy inequality

The order-zero paired estimate gives a bounded right solver and its translated
family. The finite-order chart assembly is treated separately: a bounded
energy solver by itself does not give the high-order estimates or Cauchy traces.

To obtain the shifted solves of Section 6.5, Theorem 3(i) from the theorems of this file, one has to
take the following steps, in this order. They are not carried out here. The shifted solves of the
base family of the main theorem are proved in `ShiftedSolvesActual` and `FinalAssemblyInputs`.

1. For each required shift, realize the extended coefficients and normalized source of the
   *physical* problem in `ShiftedPairedSolver`: a joined radial right solver, a dense source core,
   uniform (5.40), compact smoothing perturbations with contractive pairing averages, and adjoint
   consistency (`hdiv`, `hAdj`, `hPrest`, `hAdjC`, `hD`, `hconv`). Supply the common test
   approximations `hL`, `hF`, the field readback `hread` and the form/source identities `hA`,
   `hsource`. The radial consistency result only treats the radial average. A fixed collar alone is
   insufficient if it omits sources detected by periodic interior tests
   (`not_periodicSourceIdentification_of_invisible`).
2. On the same weak solution, prove the commuted tangential estimates of Section 5.5 and localize
   the weak form. `ShiftedNormalRegularity` needs identified normal-equation words away from the
   axis, and `ShiftedAxisElliptic` needs the localized gradient equation and the regularity of its
   scalar and flux sources (including the mixed and angular terms). These must give the local
   `H^{m+3}` input of the periodic representative theorem below.
3. Identify the restricted weak form with the compact-test integral for
   that representative, including the weight on the source and the
   coefficient identities and regularity on the open physical chart.
   `ShiftedWeakToClassical` then yields the interior normalized equation.
   The frozen/continued background construction also has to supply the
   interior germ, jet regularity, slope and spacelike margins and punctured
   residual, and the outer radial interval, clock and conjugation data.
4. Obtain the interior potential and gradient Cauchy traces and the matched
   normalized outer systems, extending the source past the trial radius.
   `ShiftedWordLimitAssembly` needs projected paths with converging initial
   traces, coefficient/source words, positive time matrices and uniform
   mixed word bounds on both intervals. Identify their limits as a periodic
   polar potential, recover mixed regularity, verify the scalar outer
   equation (then apply `shiftedOuterCartesian_solves_at`), and prove the
   conjugated overlap identity by uniqueness. The theorem below handles
   polar transfer, gluing and globalization once these chart inputs exist.
-/

public section

open Filter Function MeasureTheory Metric Set TemperedDistribution
open scoped ContDiff InnerProductSpace Topology SchwartzMap

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Outer" => Angles × ℝ × Space

section Paired

variable {R a b S ε : ℝ} {ι : Type*}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- The order-zero paired energy input to (5.40), with the sign of `shiftedJoinedPairing`. It is
tested on radial solves of dense sources and has one strictly positive constant for all
regularization indices. The source in the pairing is the *perturbed* source of the radial field. -/
def ShiftedPeriodicBasicB (ε : ℝ) (G : Src →L[ℝ] E) (B : ι → E →L[ℝ] Src)
    (localPair : Src →L[ℝ] E →L[ℝ] ℝ) (Wf : Src →L[ℝ] Hx)
    (Wu S₀ : Hx →L[ℝ] Hx) (Pi : ι → Hx →L[ℝ] Hx) (Dsrc : Set Src) (c : ℝ) : Prop :=
  0 < c ∧ ∀ i g, g ∈ Dsrc → c * ‖G g‖ ^ 2 ≤
    shiftedJoinedPairing (ε := ε) localPair Wf Wu (Pi i) S₀ (g + B i (G g)) (G g)

variable {I : Type*} [Fintype I] (d : I → Slow) (R₀ : ℝ)

local notation "V" => (periodicDirichletEnergy d R₀ : Type _)
local notation "Core" => periodicDirichletCore R₀
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)

/-- The weak solver and its equivariant translates, from the order-zero paired inequality of Section
5.4, (5.40) and the joined-to-periodic consistency identities, as used in Section 6.5, Theorem 3(i).
The translated right solvers are transported from the very same base solver. -/
theorem exists_equivariant_periodicEnergySolver_of_shiftedPeriodicBasicB
    {l : Filter ι} [l.NeBot] {J Q : Type*} (hab : a < b)
    (test : J → E →L[ℝ] ℝ) (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (hG : ∀ f q, lhs q (G f : E) = rhs q f)
    (L₀ : Core → E →L[ℝ] ℝ) (F₀ : Core → Src →L[ℝ] ℝ)
    (combine : Core → ℕ → Q →₀ ℝ)
    (hL : ∀ v u, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * lhs q u) atTop (𝓝 (L₀ v u)))
    (hF : ∀ v f, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * rhs q f) atTop (𝓝 (F₀ v f)))
    (B : ι → E →L[ℝ] Src) (hcompact : ∀ i, IsCompactOperator (B i))
    (localPair : Src →L[ℝ] E →L[ℝ] ℝ) (Wf : Src →L[ℝ] Hx)
    (Wu S₀ : Hx →L[ℝ] Hx) (Pi : ι → Hx →L[ℝ] Hx) (hPi : ∀ i, ‖Pi i‖ ≤ 1)
    {c : ℝ} {Dsrc : Set Src} (hDsrc : Dense Dsrc)
    (hbasic : ShiftedPeriodicBasicB ε
      ((joinedDirichletEnergy test (joinedPhysicalModalTrace hab)).subtypeL.comp G)
      B localPair Wf Wu S₀ Pi Dsrc c)
    (Pdiv : ι → Core → E →L[ℝ] ℝ) (Pdiv₀ : Core → E →L[ℝ] ℝ)
    (hdiv : ∀ v, Tendsto (fun i ↦ Pdiv i v) l (𝓝 (Pdiv₀ v)))
    (Prest : Core → E →L[ℝ] ℝ) (Adj : ι → E →L[ℝ] E) (w : Core → E)
    (hAdj : ∀ i v, (F₀ v).comp (B i) - Pdiv i v = innerSL ℝ (Adj i (w v)))
    (hPrest : ∀ v, Prest v = innerSL ℝ (w v)) {C : ℝ} (hAdjC : ∀ i, ‖Adj i‖ ≤ C)
    {D : Set E} (hD : Dense D) (hconv : ∀ u ∈ D, Tendsto (fun i ↦ Adj i u) l (𝓝 u))
    (T : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : V →L[ℝ] E) (hread : ∀ u, embed (T u) = u.val)
    (F : S₂ →L[ℝ] Src) (A : PeriodicEnergyCoefficients I R₀)
    (hA : ∀ p v : Core,
      (L₀ v + (Prest v + Pdiv₀ v)) (embed (periodicDirichletCoreInclusion d R₀ p)) =
        periodicEnergyForm d R₀ A (periodicDirichletCoreInclusion d R₀ p)
          (periodicDirichletCoreInclusion d R₀ v))
    (hsource : ∀ f v, F₀ v (F f) =
      periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v)) :
    let K := ‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))
    let M := ‖T‖ * (K / c) * ‖F‖
    ∃ G₀ : S₂ →L[ℝ] V, ‖G₀‖ ≤ M ∧
      (∀ f v, periodicEnergyForm d R₀ A (G₀ f) v = periodicEnergySourceTest d R₀ f v) ∧
      ∃ Gθ : OuterTorus → S₂ →L[ℝ] V, (∀ θ, ‖Gθ θ‖ ≤ M) ∧
        (∀ θ f v, periodicEnergyForm d R₀ (periodicEnergyCoefficientTranslate R₀ θ A) (Gθ θ f) v =
          periodicEnergySourceTest d R₀ f v) ∧
        ∀ θ f, Gθ θ (periodicEnergySourceTranslate R₀ θ f) =
          periodicDirichletTranslate d R₀ θ (G₀ f) := by
  dsimp only
  obtain ⟨G₀, hnorm, heq⟩ := exists_periodicEnergySolver_of_joinedCompactPaired d R₀
    hab test lhs rhs G hG L₀ F₀ combine hL hF B hcompact localPair Wf Wu S₀ Pi hPi
    hbasic.1 hDsrc hbasic.2 Pdiv Pdiv₀ hdiv Prest Adj w hAdj hPrest hAdjC hD hconv
    T embed hread F A hA hsource
  choose Gθ hθ heqθ htrans using exists_periodicEnergyTranslatedSolver d R₀ A G₀ heq
  exact ⟨G₀, hnorm, heq, Gθ, fun θ ↦ (hθ θ).trans hnorm, heqθ, htrans⟩

end Paired

private theorem eqOn_translate_of_periodic_ae {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure]
    {U : Set X} (hU : IsOpen U) {f u : X → ℝ} {v : X}
    (hv : MapsTo (fun x ↦ x + v) U U) (hf : ContinuousOn f U)
    (he : f =ᵐ[(volume : Measure X).restrict U] u) (hu : Periodic u v) :
    EqOn (fun x ↦ f (x + v)) f U := by
  have hq := ((measurePreserving_add_right (volume : Measure X) v).quasiMeasurePreserving.restrict hv)
  have he' := hq.ae_eq_comp he
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hU
    (hf.comp (continuous_id.add continuous_const).continuousOn hv) hf
  filter_upwards [he, he'] with x hx hx'
  exact hx'.trans ((hu x).trans hx.symm)

/-- The Sobolev-to-periodic-chart link of Section 6.5, Theorem 3(i). Local `H^{m+3}` control of the
lifted value slot supplies a real `C^m` representative with both periods. Periodicity follows from
uniqueness of a continuous representative on an open set, not from uniqueness of the PDE. The affine
changes of phase units are part of the lift of the value slot. -/
theorem exists_periodic_contDiffOn_of_shiftedEnergy_localSobolev
    {I : Type*} [Fintype I] (d : I → Slow) {R₀ ρ L₁ L₂ : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (u : periodicDirichletEnergy d R₀) {m : ℕ}
    (h : let e := conditionalBlowupSlowEquiv
      let U := e ⁻¹' (univ ×ˢ ball (0 : Space) ρ)
      let raw : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦
        (u.val none) (periodicEnergyCover (((e x).1.1 / L₁, (e x).1.2 / L₂), (e x).2))
      ∀ x ∈ U, ∃ (V : Set (EuclideanSpace ℝ (Fin 5))) (v : Lp ℂ 2 volume),
        IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ v =ᵐ[volume.restrict V] (fun y ↦ (raw y : ℂ)) ∧
          MemSobolev ((m : ℝ) + 3) 2 (v : 𝓢'(EuclideanSpace ℝ (Fin 5), ℂ))) :
    ∃ f : Slow → ℝ, ContDiffOn ℝ m f (univ ×ˢ ball (0 : Space) ρ) ∧
      Periodic f ((L₁, 0), 0) ∧ Periodic f ((0, L₂), 0) ∧
      let e := conditionalBlowupSlowEquiv
      (f ∘ e) =ᵐ[volume.restrict (e ⁻¹' (univ ×ˢ ball (0 : Space) ρ))]
        fun x ↦ (u.val none)
          (periodicEnergyCover (((e x).1.1 / L₁, (e x).1.2 / L₂), (e x).2)) := by
  let e := conditionalBlowupSlowEquiv
  let W : Set Slow := univ ×ˢ ball (0 : Space) ρ
  let U := e ⁻¹' W
  let raw : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦
    (u.val none) (periodicEnergyCover (((e x).1.1 / L₁, (e x).1.2 / L₂), (e x).2))
  have hU : IsOpen U := (isOpen_univ.prod isOpen_ball).preimage e.continuous
  obtain ⟨g, hg, he⟩ := exists_contDiffOn_ae_eq_of_shiftedInterior_localSobolev
    (m := m) (by simp) raw h
  classical
  let f : Slow → ℝ := fun z ↦ if e.symm z ∈ U then g (e.symm z) else 0
  have hf : ContDiffOn ℝ m f (univ ×ˢ ball (0 : Space) ρ) := by
    refine (hg.comp e.symm.contDiff.contDiffOn (fun z hz ↦ ?_)).congr ?_
    · change e (e.symm z) ∈ W
      rwa [e.apply_symm_apply]
    · intro z hz
      have hm : e.symm z ∈ U := by
        change e (e.symm z) ∈ W
        rwa [e.apply_symm_apply]
      exact ite_eq_left hm
  have per (a : Angles) (ha : Periodic raw (e.symm (a, 0))) : Periodic f (a, 0) := by
    have hu (x : EuclideanSpace ℝ (Fin 5)) : x + e.symm (a, 0) ∈ U ↔ x ∈ U := by
      change e (x + e.symm (a, 0)) ∈ W ↔ e x ∈ W
      rw [map_add, e.apply_symm_apply]
      simp only [W, mem_prod, mem_univ, Prod.snd_add, add_zero, true_and]
    have heq := eqOn_translate_of_periodic_ae hU (fun _ hx ↦ (hu _).2 hx)
      hg.continuousOn he ha
    intro z
    unfold f
    rw [map_add, hu]
    split_ifs with hz
    · exact heq hz
    · rfl
  refine ⟨f, hf, per (L₁, 0) ?_, per (0, L₂) ?_, ?_⟩
  · intro x
    dsimp only [raw]
    rw [map_add e, e.apply_symm_apply]
    simp only [periodicEnergyCover, Prod.fst_add, Prod.snd_add, add_zero, add_div,
      div_self hL₁, AddCircle.coe_add_period]
  · intro x
    dsimp only [raw]
    rw [map_add e, e.apply_symm_apply]
    simp only [periodicEnergyCover, Prod.fst_add, Prod.snd_add, add_zero, add_div,
      div_self hL₂, AddCircle.coe_add_period]
  · change (f ∘ e) =ᵐ[volume.restrict U] raw
    filter_upwards [ae_restrict_mem hU.measurableSet, he] with x hx heq
    simpa only [Function.comp_apply, f, e.symm_apply_apply, ite_eq_left hx] using heq

/-- The auxiliary orders in Section 6.5, Theorem 3(i): the interior estimate at phase order plus
forty leaves twenty wave orders in reserve. There is room for one trace order, two continuation
orders and three Sobolev orders between that auxiliary order and the phase order. This is an
arithmetic budget, not a derivative estimate for the solver. -/
theorem shiftedSolve_order_budget {n : ℕ} (hn : 1 ≤ n) :
    let m := trialPhaseBallOrder (n - 1)
    2 ≤ m ∧ (m + 40) + 20 = trialWaveBallOrder n ∧
      (m + 3) + 2 + 1 ≤ m + 40 := by
  dsimp only
  have h := trialPhaseBallOrder_pred_add_sixty hn
  have hw : 2060 ≤ trialWaveBallOrder n := by unfold trialWaveBallOrder; omega
  omega

private theorem contDiffAt_polarExtension {m : ℕ} {J : Set ℝ} {F : Outer → ℝ}
    (hJ : IsOpen J) (hF : ContDiffOn ℝ m F (univ ×ˢ (J ×ˢ sphere (0 : Space) 1)))
    {q : Outer} (hq : q.2.1 ∈ J) (hx : q.2.2 ≠ 0) :
    ContDiffAt ℝ m (fun z : Outer ↦ F (z.1, z.2.1, (sphereNormalize z.2.2 : Space))) q := by
  let W : Set Outer := univ ×ˢ (J ×ˢ ({0} : Set Space)ᶜ)
  let N : Outer → Outer := fun z ↦ (z.1, z.2.1, (sphereNormalize z.2.2 : Space))
  have hW : IsOpen W := isOpen_univ.prod (hJ.prod isClosed_singleton.isOpen_compl)
  have hqW : q ∈ W := ⟨mem_univ _, hq, hx⟩
  have hn : ContDiffAt ℝ m (fun x : Space ↦ (sphereNormalize x : Space)) q.2.2 :=
    (contDiffAt_sphereNormalize hx).of_le (by simp)
  have hs := hn.fun_comp q (show ContDiffAt ℝ m (fun z : Outer ↦ z.2.2) q from contDiffAt_snd.snd)
  have hN : ContDiffAt ℝ m N q := contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hs)
  have hmaps : MapsTo N W (univ ×ˢ (J ×ˢ sphere (0 : Space) 1)) :=
    fun z hz ↦ ⟨mem_univ _, hz.2.1, mem_sphere_zero_iff_norm.mpr (norm_sphereNormalize _)⟩
  exact ((hF _ (hmaps hqW)).comp q hN.contDiffWithinAt hmaps).contDiffAt (hW.mem_nhds hqW)

/-- The final chart-assembly link for Section 6.5, Theorem 3(i). The interior input is a normalized
hyperboloid equation and the match input is in the continued, conjugated coordinates. Neither is an
equation for a global Cartesian solve. The chart pair needs regularity only through the phase order,
sixty orders below the assumed source order. -/
theorem graphJoinShiftedSolves_of_normalized_matched_charts
    {p : ℕ} {L₁ L₂ R R' δ L ε r₁ r r₂ ρ : ℝ} (rate Ω : Angles)
    (base : Slow → ℝ) (H d : ℝ → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Angles → ST → ℝ) {J : Set ℝ} (hJ : IsOpen J)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hR : 0 < R) (hRR' : R < R')
    (hL : 0 < L) (hp : 1 < p) (hLam : (2 / ((p : ℝ) - 1)) * L < 1)
    (hε : ε ≠ 0) (hr : 0 < r) (hrUnit : r < 1) (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < r) (h₂ : r < r₂) (hρ : r / Real.sqrt (1 - r ^ 2) < ρ)
    (hbase : ∀ η y, ‖y‖ ≤ r →
      graphTrialBallSlowSlice rate η base =ᶠ[𝓝 (0, y)] interiorSimilarityGraph (g η))
    (hg : ∀ η y, ‖y‖ ≤ r → ContDiffAt ℝ 2 (g η) (0, similarityToHyperboloid y))
    (hw : ∀ η y, ‖y‖ ≤ r →
      0 < seedSlope (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
    (hW : ∀ η y, ‖y‖ ≤ r →
      0 < seedSpacelike (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
    (hzero : ∀ η y, ‖y‖ < r → y ≠ 0 →
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
        (fun q : ST × ℝ ↦ interiorSimilarityGraph (g η) q.1) ((0, y), 0) = 0)
    (hcharts : ∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' {(L₁, 0), (0, L₂)})
        (trialWaveBallOrder n) b B →
      let m := trialPhaseBallOrder (n - 1)
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let γ : ℝ := ((n - 1 : ℕ) : ℝ) * δ
      ∃ (f : Slow → ℝ) (F : Outer → ℝ),
        ContDiffOn ℝ m f (univ ×ˢ ball (0 : Space) ρ) ∧
        (∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R' →
          let q := shiftedCartesianNullChart α L z
          q.2.1 ∈ J ∧ ContDiffAt ℝ m H q.2.1 ∧ ContDiffAt ℝ m d q.2.1 ∧ d q.2.1 ≠ 0) ∧
        ContDiffOn ℝ m F (univ ×ˢ (J ×ˢ sphere (0 : Space) 1)) ∧
        Periodic f ((L₁, 0), 0) ∧ Periodic f ((0, L₂), 0) ∧
        Periodic F ((L₁, 0), 0) ∧ Periodic F ((0, L₂), 0) ∧
        (∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ →
          let q := shiftedCartesianNullChart α L z
          let q' : Outer := (q.1 + (H q.2.1 / ε) • Ω, q.2)
          d q.2.1 ≠ 0 ∧ F q' = d q'.2.1 * shiftedInteriorCartesian f
            (acousticTrialOuterPhysicalPoint α L ε Ω H id id q')) ∧
        (∀ η y, ‖y‖ ≤ r →
          let P := acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)
          shiftedInteriorNormalizedOperator α δ γ ε e (g η)
            (graphTrialBallSlowSlice rate η f) y = (seedSpacelike P / seedSlope P) * b (η, y)) ∧
        (∀ η y, y ∈ closedBall (0 : Space) R → r < ‖y‖ →
          graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
            (graphTrialBallSlowSlice rate η (shiftedOuterCartesian α L ε Ω H d F))
            (0, y) = b (η, y))) :
    GraphJoinShiftedSolves p rate L₁ L₂ δ R base := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 < 2 / ((p : ℝ) - 1) := div_pos (by norm_num) (sub_pos.mpr hp')
  have hzero' (η : Angles) : ∀ y, ‖y‖ ≤ r →
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
        (fun q : ST × ℝ ↦ interiorSimilarityGraph (g η) q.1) ((0, y), 0) = 0 := by
    let A : Space → ℝ := fun y ↦ graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : ST × ℝ ↦ interiorSimilarityGraph (g η) q.1) ((0, y), 0)
    let D := ball (0 : Space) r ∩ ({0} : Set Space)ᶜ
    have hD : EqOn A 0 D := fun y hy ↦ hzero η y (mem_ball_zero_iff.mp hy.1) hy.2
    have hcl : closedBall (0 : Space) r ⊆ closure D := by
      rw [← closure_ball _ hr.ne']
      exact closure_minimal ((dense_compl_singleton (0 : Space)).open_subset_closure_inter
        isOpen_ball) isClosed_closure
    have hAc : ContinuousOn A (closedBall (0 : Space) r) := by
      intro y hy
      have hn := mem_closedBall_zero_iff.mp hy
      exact (continuousAt_graphTrialAcoustic_interiorSimilarityGraph e (hn.trans_lt hrUnit)
        (hg η y hn) (hw η y hn) (hW η y hn)).continuousWithinAt
    intro y hy
    exact hD.of_subset_closure hAc continuousOn_const (inter_subset_left.trans ball_subset_closedBall)
      hcl (mem_closedBall_zero_iff.mpr hy)
  apply graph_join_shifted_solves_of_open_ball hL₁ hL₂ hR rate base
  intro n hn hn' b B hB hb
  obtain ⟨f, F, hf, hHd, hF, hf₁, hf₂, hF₁, hF₂, hmatch, hi, ho⟩ := hcharts n hn hn' b B hB hb
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let F' : Outer → ℝ := fun q ↦ F (q.1, q.2.1, (sphereNormalize q.2.2 : Space))
  have hper (a : Angles) (ha : Periodic F (a, 0)) : Periodic F' (a, 0) := by
    rintro ⟨η, k, x⟩
    simpa only [F', Prod.mk_add_mk, add_zero] using ha (η, k, (sphereNormalize x : Space))
  have hread : shiftedOuterCartesian α L ε Ω H d F' = shiftedOuterCartesian α L ε Ω H d F := by
    funext z
    change (d (shiftedCartesianNullChart α L z).2.1)⁻¹ * F' _ = _
    simp only [shiftedOuterCartesian, acousticOuterFieldToBall, id_eq,
      shiftedCartesianNullChart, F', sphereNormalize_coe]
  refine exists_shifted_cartesian_solution_of_hyperboloid_interior (F := F') (H := H) (d := d) rate Ω e g
    (shiftedSolve_order_budget (show 1 ≤ n by omega)).1 hα hL hLam hε
    hRR' hr hrUnit h₁ h₂ hρ hf ?_ hf₁ hf₂ (hper _ hF₁) (hper _ hF₂) ?_
    hbase hg hw hW hzero' hi ?_
  · intro z hz hz'
    obtain ⟨hq, hH, hd, hd₀⟩ := hHd z hz hz'
    have hnorm : (sphereNormalize z.2 : Space) ≠ 0 :=
      norm_ne_zero_iff.mp ((norm_sphereNormalize _).trans_ne one_ne_zero)
    exact ⟨hH, hd, hd₀, contDiffAt_polarExtension hJ hF hq hnorm⟩
  · rw [hread]
    intro z hz
    have hz₀ : z.2 ≠ 0 := norm_pos_iff.mp (hr₁.trans_lt hz.1)
    exact shiftedCartesian_match_of_outer_chart (mul_pos hα hL).ne' hz₀
      (hmatch z hz).1 (hmatch z hz).2
  · rw [hread]
    exact ho

end NLW
