module

public import NLW.Acoustic.ShiftedCloseInterior
public import NLW.Acoustic.ShiftedCartesianAssembly
public import NLW.Acoustic.ShiftedChartGluing
public import NLW.Oscillator.TrialActualLowerJets
import all NLW.Acoustic.InteriorCartesianLinearization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuation of a shifted solution across a graph foliation

Lemma 6.5 and Theorem 3(i). The paper does not evolve on spheres: it starts on a tilted graph `κ =
B(s)` inside the region where the interior solution is known (Section 4.1, (4.8)) and evolves on the
graphs beyond it, on which the time matrix of Section 6.2, (6.6), is positive.

Here the foliation is given by the levels of a function `τ` of the slow
variables. The interior solution `u₀` is cut off between two levels
`a < a'` lying where it solves the equation. The remaining source is of class
`C^k` and vanishes below the level `a`, so the continuation is reduced to a
forward problem with zero data. There is no matching of traces, and no
uniqueness on an overlap is used.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "rateST" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

/-- The shifted operator `L_{δ,γ}(base)` in the slow variables: at `(η, y)` it
is the shifted phase linearization on the orbit through `η`, read at `y`. -/
@[expose] noncomputable def shiftedCloseGraphOperator (α δ γ : ℝ) (rate : Angles)
    (base u : Slow → ℝ) (z : Slow) : ℝ :=
  graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate z.1 base)
    (graphTrialBallSlowSlice rate z.1 u) (0, z.2)

/-- The principal form of the shifted operator on the covector `dτ`. For a
background graph with timelike gradient it is negative exactly on the
covectors on which the time matrix of the first order system is positive. -/
@[expose] noncomputable def shiftedCloseGraphSymbol (α δ : ℝ) (rate : Angles)
    (base τ : Slow → ℝ) (z : Slow) : ℝ :=
  let ξ := fun i : Fin 4 ↦
    acousticFieldDeriv (trialChartDirection i) (graphTrialBallSlowSlice rate z.1 τ) (0, z.2)
  fderiv ℝ (graphTrialAcousticJetMap α δ (0, z.2))
    (trialDegreeJet δ rateST trialChartDirection 0 (graphTrialBallSlowSlice rate z.1 base)
      (0, z.2)) (0, 0, fun i j ↦ ξ i * ξ j)

/-- Above the initial level `a` the levels of `τ` are graphs over the spheres and their time matrix
is uniformly positive, on the shell between the radii `r₀` and `R` (Section 4.1, (4.8); Section 6.2,
(6.6)). The predicate does not require `0 < μ₀`: it expresses a uniform positive margin only when
`μ₀` is positive, which has to be supplied separately
(`GraphJoinBaseInputs.exists_shiftedCloseGraphForwardSolve` does). -/
@[expose] def ShiftedCloseGraphSpacelike (α δ : ℝ) (rate : Angles) (base τ : Slow → ℝ)
    (r₀ a R μ₀ : ℝ) : Prop :=
  ∀ z : Slow, r₀ < ‖z.2‖ → ‖z.2‖ ≤ R → a ≤ τ z → 0 < fderiv ℝ τ z (0, z.2) ∧
    shiftedCloseGraphSymbol α δ rate base τ z ≤ -μ₀

/-- With a positive margin `μ₀`, the time matrix symbol is strictly negative on
the shell above the initial level. -/
theorem ShiftedCloseGraphSpacelike.symbol_neg {α δ : ℝ} {rate : Angles} {base τ : Slow → ℝ}
    {r₀ a R μ₀ : ℝ} (h : ShiftedCloseGraphSpacelike α δ rate base τ r₀ a R μ₀) (hμ₀ : 0 < μ₀)
    {z : Slow} (hr₀ : r₀ < ‖z.2‖) (hR : ‖z.2‖ ≤ R) (ha : a ≤ τ z) :
    shiftedCloseGraphSymbol α δ rate base τ z < 0 :=
  (h z hr₀ hR ha).2.trans_lt (neg_neg_of_pos hμ₀)

section Jets

private noncomputable def shiftedCloseGraphField (γ : ℝ) (rate : Angles) (q : ℕ) (i : Fin 4)
    (u : Slow → ℝ) (z : Slow) : ℝ :=
  fderiv ℝ u z ((spacetimeBasisDirection i).1 • rate, (spacetimeBasisDirection i).2) -
    (q : ℝ) * γ * (spacetimeBasisDirection i).1 * u z

private noncomputable def shiftedCloseGraphJet (γ : ℝ) (rate : Angles) (q : ℕ)
    (u : Slow → ℝ) (z : Slow) : Jet :=
  (u z, fun i ↦ shiftedCloseGraphField γ rate q i u z,
    fun i j ↦ shiftedCloseGraphField γ rate q i (shiftedCloseGraphField γ rate q j u) z)

private theorem shiftedCloseGraph_slice_field (γ : ℝ) (rate η : Angles) (q : ℕ) (i : Fin 4)
    {u : Slow → ℝ} {p : ST} (hu : DifferentiableAt ℝ u (p.1 • rate + η, p.2)) :
    trialDegreeField γ (rateST i) (trialChartDirection i) q (graphTrialBallSlowSlice rate η u) p =
      graphTrialBallSlowSlice rate η (shiftedCloseGraphField γ rate q i u) p := by
  have hT : HasFDerivAt (fun z : ST ↦ (z.1 • rate + η, z.2))
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
        (ContinuousLinearMap.snd ℝ ℝ Space)) p :=
    (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).hasFDerivAt.add_const η).prodMk
      (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt
  have h : HasFDerivAt (graphTrialBallSlowSlice rate η u) _ p :=
    HasFDerivAt.comp p (f := fun z : ST ↦ (z.1 • rate + η, z.2)) hu.hasFDerivAt hT
  simp only [trialDegreeField, acousticFieldDeriv, h.fderiv]
  rfl

private theorem shiftedCloseGraphField_contDiffAt {k : ℕ} {γ : ℝ} {rate : Angles} {q : ℕ}
    (i : Fin 4) {u : Slow → ℝ} {z : Slow} (hu : ContDiffAt ℝ (k + 1 : ℕ) u z) :
    ContDiffAt ℝ k (shiftedCloseGraphField γ rate q i u) z := by
  have hd : ContDiffAt ℝ k (fderiv ℝ u) z := hu.fderiv_right (by norm_cast)
  exact (hd.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (hu.of_le (by exact_mod_cast Nat.le_succ k)))

private theorem shiftedCloseGraphJet_contDiffAt {k : ℕ} {γ : ℝ} {rate : Angles} {q : ℕ}
    {u : Slow → ℝ} {z : Slow} (hu : ContDiffAt ℝ (k + 2 : ℕ) u z) :
    ContDiffAt ℝ k (shiftedCloseGraphJet γ rate q u) z := by
  have h₁ (i : Fin 4) : ContDiffAt ℝ (k + 1 : ℕ) (shiftedCloseGraphField γ rate q i u) z :=
    shiftedCloseGraphField_contDiffAt i hu
  exact (hu.of_le (by exact_mod_cast (show k ≤ k + 2 by omega))).prodMk
    ((contDiffAt_pi.mpr fun i ↦ (h₁ i).of_le (by exact_mod_cast Nat.le_succ k)).prodMk
      (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
        shiftedCloseGraphField_contDiffAt i (h₁ j)))

private theorem shiftedCloseGraph_slice_jet (γ : ℝ) (rate : Angles) (q : ℕ)
    {u : Slow → ℝ} {z : Slow} (hu : ContDiffAt ℝ 2 u z) :
    trialDegreeJet γ rateST trialChartDirection q (graphTrialBallSlowSlice rate z.1 u) (0, z.2) =
      shiftedCloseGraphJet γ rate q u z := by
  have hz : (((0 : ℝ), z.2).1 • rate + z.1, ((0 : ℝ), z.2).2) = z := by simp
  have hT : ContinuousAt (fun p : ST ↦ (p.1 • rate + z.1, p.2)) (0, z.2) := by fun_prop
  have hT' : Tendsto (fun p : ST ↦ (p.1 • rate + z.1, p.2)) (𝓝 (0, z.2)) (𝓝 z) := by
    simpa only [ContinuousAt, hz] using hT
  have h₁ (j : Fin 4) :
      trialDegreeField γ (rateST j) (trialChartDirection j) q (graphTrialBallSlowSlice rate z.1 u)
        =ᶠ[𝓝 (0, z.2)] graphTrialBallSlowSlice rate z.1 (shiftedCloseGraphField γ rate q j u) := by
    filter_upwards [hT'.eventually (hu.eventually (by simp))] with p hp
    exact shiftedCloseGraph_slice_field γ rate z.1 q j (hp.differentiableAt (by simp))
  have hval (w : Slow → ℝ) : graphTrialBallSlowSlice rate z.1 w (0, z.2) = w z := congrArg w hz
  have h₂ (j : Fin 4) : DifferentiableAt ℝ (shiftedCloseGraphField γ rate q j u) z :=
    (shiftedCloseGraphField_contDiffAt (k := 1) j hu).differentiableAt (by simp)
  refine Prod.ext (hval u) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_))
  · exact ((h₁ i).self_of_nhds).trans (hval _)
  · refine ((trialDegreeField_eventuallyEq γ _ _ q (h₁ j)).self_of_nhds).trans ?_
    refine (shiftedCloseGraph_slice_field γ rate z.1 q i ?_).trans (hval _)
    rw [hz]
    exact h₂ j

private theorem shiftedCloseGraphJet_add {γ : ℝ} {rate : Angles} {q : ℕ} {u v : Slow → ℝ}
    {z : Slow} (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    shiftedCloseGraphJet γ rate q (fun x ↦ u x + v x) z =
      shiftedCloseGraphJet γ rate q u z + shiftedCloseGraphJet γ rate q v z := by
  have hadd {f g : Slow → ℝ} {x : Slow} (i : Fin 4) (hf : DifferentiableAt ℝ f x)
      (hg : DifferentiableAt ℝ g x) :
      shiftedCloseGraphField γ rate q i (fun y ↦ f y + g y) x =
        shiftedCloseGraphField γ rate q i f x + shiftedCloseGraphField γ rate q i g x := by
    simp only [shiftedCloseGraphField, fderiv_fun_add hf hg, add_apply]
    ring
  have h₁ (j : Fin 4) : shiftedCloseGraphField γ rate q j (fun x ↦ u x + v x) =ᶠ[𝓝 z]
      fun x ↦ shiftedCloseGraphField γ rate q j u x + shiftedCloseGraphField γ rate q j v x := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with x hx hx'
    exact hadd j (hx.differentiableAt (by simp)) (hx'.differentiableAt (by simp))
  have hd {w : Slow → ℝ} (hw : ContDiffAt ℝ 2 w z) (j : Fin 4) :
      DifferentiableAt ℝ (shiftedCloseGraphField γ rate q j w) z :=
    (shiftedCloseGraphField_contDiffAt (k := 1) j hw).differentiableAt (by simp)
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ (h₁ i).self_of_nhds)
    (funext fun i ↦ funext fun j ↦ ?_))
  change shiftedCloseGraphField γ rate q i _ z = _
  rw [show shiftedCloseGraphField γ rate q i
      (shiftedCloseGraphField γ rate q j (fun x ↦ u x + v x)) z =
      shiftedCloseGraphField γ rate q i (fun x ↦ shiftedCloseGraphField γ rate q j u x +
        shiftedCloseGraphField γ rate q j v x) z from
    congrArg₂ (fun (A : Slow →L[ℝ] ℝ) (c : ℝ) ↦
      A ((spacetimeBasisDirection i).1 • rate, (spacetimeBasisDirection i).2) -
        (q : ℝ) * γ * (spacetimeBasisDirection i).1 * c)
      (h₁ j).fderiv_eq (h₁ j).self_of_nhds]
  exact hadd i (hd hu j) (hd hv j)

end Jets

section Operator

variable {α δ γ : ℝ} {rate : Angles} {base : Slow → ℝ}

/-- The shifted operator is local. -/
theorem shiftedCloseGraphOperator_congr {u v : Slow → ℝ} {z : Slow} (h : u =ᶠ[𝓝 z] v) :
    shiftedCloseGraphOperator α δ γ rate base u z =
      shiftedCloseGraphOperator α δ γ rate base v z :=
  graphTrialShiftedPhaseLinearization_congr_of_eventuallyEq α δ γ _
    (graphTrialBallSlowSlice_eventuallyEq_of_eventuallyEq h)

/-- The shifted operator is additive on twice differentiable variations. -/
theorem shiftedCloseGraphOperator_add {u v : Slow → ℝ} {z : Slow}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    shiftedCloseGraphOperator α δ γ rate base (fun x ↦ u x + v x) z =
      shiftedCloseGraphOperator α δ γ rate base u z +
        shiftedCloseGraphOperator α δ γ rate base v z := by
  unfold shiftedCloseGraphOperator graphTrialShiftedPhaseLinearization
  rw [shiftedCloseGraph_slice_jet γ rate 1 hu, shiftedCloseGraph_slice_jet γ rate 1 hv,
    shiftedCloseGraph_slice_jet γ rate 1 (hu.add hv), shiftedCloseGraphJet_add hu hv, map_add]

/-- The shifted operator annihilates the zero germ. -/
theorem shiftedCloseGraphOperator_eq_zero {u : Slow → ℝ} {z : Slow}
    (hu : u =ᶠ[𝓝 z] fun _ ↦ 0) : shiftedCloseGraphOperator α δ γ rate base u z = 0 := by
  rw [shiftedCloseGraphOperator_congr hu]
  have h := shiftedCloseGraphOperator_add (α := α) (δ := δ) (γ := γ) (rate := rate) (base := base)
    (u := fun _ ↦ 0) (v := fun _ ↦ 0) (z := z) contDiffAt_const contDiffAt_const
  simp only [add_zero] at h
  linarith

/-- The shifted operator commutes with the angle periods of the background. -/
theorem periodic_shiftedCloseGraphOperator {u : Slow → ℝ} {a : Angles}
    (hbase : Periodic base (a, 0)) (hu : Periodic u (a, 0)) :
    Periodic (shiftedCloseGraphOperator α δ γ rate base u) (a, 0) := by
  have h {f : Slow → ℝ} (hf : Periodic f (a, 0)) (η : Angles) :
      graphTrialBallSlowSlice rate (η + a) f = graphTrialBallSlowSlice rate η f := by
    rw [← graphTrialBallSlowSlice_add_period]
    exact congrArg _ (funext hf)
  intro z
  simp only [shiftedCloseGraphOperator, Prod.fst_add, Prod.snd_add, add_zero, h hbase, h hu]

/-- Where the background graph has positive slope and timelike gradient, the
shifted operator maps `C^(k+2)` to `C^k` in all slow variables. -/
theorem contDiffAt_shiftedCloseGraphOperator {k : ℕ} {u : Slow → ℝ} {z : Slow}
    (hbase : ContDiffAt ℝ (k + 3 : ℕ) base z) (hu : ContDiffAt ℝ (k + 2 : ℕ) u z)
    (hslope : 0 < phaseGraphSlope 1 (graphTrialBallSlowSlice rate z.1 base) (0, z.2))
    (hrad : 0 < physicalGraphRadicand (graphTrialBallSlowSlice rate z.1 base) (0, z.2)) :
    ContDiffAt ℝ k (shiftedCloseGraphOperator α δ γ rate base u) z := by
  have h2 : ((2 : ℕ) : ℕ∞ω) ≤ ((k + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
  have hbase2 : ContDiffAt ℝ 2 base z :=
    hbase.of_le (by exact_mod_cast (show 2 ≤ k + 3 by omega))
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le h2
  let ψ := graphTrialBallSlowSlice rate z.1 base
  have hψ : DifferentiableAt ℝ ψ (0, z.2) :=
    (contDiffAt_graphTrialBallSlowSlice (η := z.1) (x := z.2) hbase2).differentiableAt (by simp)
  have hjet := shiftedCloseGraph_slice_jet δ rate 0 hbase2
  have hs : 1 + (shiftedCloseGraphJet δ rate 0 base z).2.1 0 ≠ 0 := by
    rw [← hjet]
    simpa [trialDegreeJet, trialDegreeField, acousticFieldDeriv, trialChartDirection,
      phaseGraphSlope] using hslope.ne'
  have hm : trialAcousticMassSq ((0, z.2), (shiftedCloseGraphJet δ rate 0 base z).1,
      (shiftedCloseGraphJet δ rate 0 base z).2.1) ≠ 0 := by
    rw [← hjet]
    exact trialAcousticMassSq_zero_degree_ne_zero δ hψ hslope hrad
  let f : Slow → Jet → ℝ := fun x J ↦ graphTrialAcousticJetMap α δ (0, x.2) J
  have hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry f) (z, shiftedCloseGraphJet δ rate 0 base z) := by
    have hA := (analyticAt_graphTrialAcousticJetMap_joint α δ
      ((0, z.2), shiftedCloseGraphJet δ rate 0 base z) hs hm).contDiffAt (n := (k + 1 : ℕ))
    exact hA.comp (z, shiftedCloseGraphJet δ rate 0 base z)
      (f := fun y : Slow × Jet ↦ (((0 : ℝ), y.1.2), y.2))
      ((contDiffAt_const.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ (k + 1 : ℕ) (shiftedCloseGraphJet δ rate 0 base) z :=
    shiftedCloseGraphJet_contDiffAt (k := k + 1) hbase
  have hL : ContDiffAt ℝ k (fun x ↦ fderiv ℝ (f x) (shiftedCloseGraphJet δ rate 0 base x)) z :=
    hf.fderiv (hg.of_le (by exact_mod_cast Nat.le_succ k)) (by norm_cast)
  refine (hL.clm_apply (shiftedCloseGraphJet_contDiffAt (γ := γ) (rate := rate) (q := 1)
    hu)).congr_of_eventuallyEq ?_
  filter_upwards [hbase2.eventually (by simp), hu2.eventually (by simp)] with x hx hx'
  simp only [shiftedCloseGraphOperator, graphTrialShiftedPhaseLinearization, f,
    shiftedCloseGraph_slice_jet δ rate 0 hx, shiftedCloseGraph_slice_jet γ rate 1 hx']

/-- An equation known off the axis extends to the axis by continuity. -/
theorem shiftedCloseGraphOperator_eq_on_axis {b u : Slow → ℝ} {η : Angles} {S : ℝ} (hS : 0 < S)
    (hbase : ContDiffAt ℝ (3 : ℕ) base (η, 0)) (hu : ContDiffAt ℝ (2 : ℕ) u (η, 0))
    (hslope : 0 < phaseGraphSlope 1 (graphTrialBallSlowSlice rate η base) (0, 0))
    (hrad : 0 < physicalGraphRadicand (graphTrialBallSlowSlice rate η base) (0, 0))
    (hb : Continuous b)
    (h : ∀ y : Space, 0 < ‖y‖ → ‖y‖ < S → shiftedCloseGraphOperator α δ γ rate base u (η, y) =
      b (η, y)) :
    shiftedCloseGraphOperator α δ γ rate base u (η, 0) = b (η, 0) := by
  have hc : ContinuousAt (shiftedCloseGraphOperator α δ γ rate base u) (η, 0) :=
    (contDiffAt_shiftedCloseGraphOperator (k := 0) hbase hu hslope hrad).continuousAt
  have hi : Tendsto (fun y : Space ↦ (η, y)) (𝓝[≠] 0) (𝓝 (η, 0)) :=
    ((continuous_const.prodMk continuous_id).tendsto' 0 (η, 0) rfl).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp hi)
    ((hb.tendsto (η, 0)).comp hi) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : Space) hS)]
    with y hy hyS
  exact h y (norm_pos_iff.mpr hy) (mem_ball_zero_iff.mp hyS)

end Operator

/-- Theorem 3(i), the forward problem with zero data on the foliation by the levels of `τ`. Every
periodic source of class `C^k` vanishing below the initial level `a` has a periodic solution of
class `C^m` on an annulus of outer radius `R' > R`, vanishing below the level `a`. The equation is
asserted only up to the radius `R`; between `R` and `R'` the field is just a regular extension. The
premises say that the levels are graphs over the spheres, as in Section 4.1, (4.8), and that the
time matrix is bounded by the margin `μ₀` on them (uniformly positive when `0 < μ₀`). No condition
is imposed on the outer sphere. -/
@[expose] def ShiftedCloseGraphForwardSolve (α δ γ : ℝ) (rate : Angles) (base τ : Slow → ℝ)
    (r₀ a R μ₀ : ℝ) (k m : ℕ) : Prop :=
  ShiftedCloseGraphSpacelike α δ rate base τ r₀ a R μ₀ →
  ∀ g : Slow → ℝ, ContDiff ℝ k g → Periodic g ((1, 0), 0) → Periodic g ((0, 1), 0) →
    (∀ z, τ z < a → g z = 0) →
    ∃ R' : ℝ, R < R' ∧ ∃ v : Slow → ℝ,
      ContDiffOn ℝ m v {z : Slow | r₀ < ‖z.2‖ ∧ ‖z.2‖ < R'} ∧
      Periodic v ((1, 0), 0) ∧ Periodic v ((0, 1), 0) ∧ (∀ z, τ z < a → v z = 0) ∧
      ∀ z : Slow, r₀ < ‖z.2‖ → ‖z.2‖ ≤ R →
        shiftedCloseGraphOperator α δ γ rate base v z = g z

/-- Lemma 6.5 and Theorem 3(i). An interior solution on the ball of radius `S` continues through the
target ball of radius `R`. The result is regular on a larger ball of radius `R' > R`, as a regular
extension only: the equation is asserted only for `‖y‖ ≤ R`. The uniform margin of the spacelike
hypothesis requires `0 < μ₀`, which is not assumed here. The initial graph `τ = a` and the graph `τ
= a'` lie between the spheres of radii `r₁` and `S'`, strictly inside the ball where the interior
solution is valid. The continuation agrees with it below the initial graph. -/
theorem exists_shiftedCloseGraph_continuation {α δ γ : ℝ} {rate : Angles}
    {base b u₀ τ : Slow → ℝ} {r₀ r₁ S' S R a a' μ₀ : ℝ} {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k + 2)
    (hr₀₁ : r₀ < r₁) (hS : S' < S) (hSR : S < R) (haa : a < a')
    (hbase : ContDiff ℝ (k + 3 : ℕ) base)
    (hbase₁ : Periodic base ((1, 0), 0)) (hbase₂ : Periodic base ((0, 1), 0))
    (hslope : ∀ z : Slow, ‖z.2‖ < R →
      0 < phaseGraphSlope 1 (graphTrialBallSlowSlice rate z.1 base) (0, z.2))
    (hrad : ∀ z : Slow, ‖z.2‖ < R →
      0 < physicalGraphRadicand (graphTrialBallSlowSlice rate z.1 base) (0, z.2))
    (hb : ContDiff ℝ k b) (hb₁ : Periodic b ((1, 0), 0)) (hb₂ : Periodic b ((0, 1), 0))
    (hτ : ContDiff ℝ ∞ τ) (hτ₁ : Periodic τ ((1, 0), 0)) (hτ₂ : Periodic τ ((0, 1), 0))
    (hτin : ∀ z : Slow, ‖z.2‖ ≤ r₁ → τ z < a) (hτout : ∀ z : Slow, S' ≤ ‖z.2‖ → a' < τ z)
    (hspace : ShiftedCloseGraphSpacelike α δ rate base τ r₀ a R μ₀)
    (hu₀ : ContDiffOn ℝ (k + 2 : ℕ) u₀ (univ ×ˢ ball (0 : Space) S))
    (hu₀₁ : Periodic u₀ ((1, 0), 0)) (hu₀₂ : Periodic u₀ ((0, 1), 0))
    (heq : ∀ z : Slow, ‖z.2‖ < S → shiftedCloseGraphOperator α δ γ rate base u₀ z = b z)
    (hfor : ShiftedCloseGraphForwardSolve α δ γ rate base τ r₀ a R μ₀ k m) :
    ∃ R' : ℝ, R < R' ∧ ∃ u : Slow → ℝ, ContDiffOn ℝ m u (univ ×ˢ ball (0 : Space) R') ∧
      Periodic u ((1, 0), 0) ∧ Periodic u ((0, 1), 0) ∧ (∀ z, τ z < a → u z = u₀ z) ∧
      ∀ z : Slow, ‖z.2‖ ≤ R → shiftedCloseGraphOperator α δ γ rate base u z = b z := by
  have hn : Continuous (fun z : Slow ↦ ‖z.2‖) := continuous_snd.norm
  have haa' : 0 < a' - a := sub_pos.mpr haa
  let χ : Slow → ℝ := fun z ↦ Real.smoothTransition ((a' - τ z) / (a' - a))
  have hχ : ContDiff ℝ (k + 2 : ℕ) χ :=
    (Real.smoothTransition.contDiff (n := ((k + 2 : ℕ) : ℕ∞))).comp
      ((contDiff_const.sub (hτ.of_le (by exact_mod_cast le_top))).div_const _)
  have hχ1 (z : Slow) (hz : τ z < a) : χ z = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div haa').2 (by linarith))
  have hχ0 (z : Slow) (hz : a' < τ z) : χ z = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) haa'.le)
  classical
  let w : Slow → ℝ := fun z ↦ if ‖z.2‖ < S then χ z * u₀ z else 0
  have hwin (z : Slow) (hz : ‖z.2‖ < S) : w =ᶠ[𝓝 z] fun x ↦ χ x * u₀ x := by
    filter_upwards [(isOpen_lt hn continuous_const).mem_nhds hz] with x hx
    exact ite_eq_left hx
  have hwout (z : Slow) (hz : S' < ‖z.2‖) : w =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const hn).mem_nhds hz] with x hx
    simp only [w, hχ0 x (hτout x hx.le), zero_mul, ite_self]
  have hu₀at (z : Slow) (hz : ‖z.2‖ < S) : ContDiffAt ℝ (k + 2 : ℕ) u₀ z :=
    hu₀.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_zero_iff.2 hz⟩)
  have hw : ContDiff ℝ (k + 2 : ℕ) w := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    rcases lt_or_ge ‖z.2‖ S with hz | hz
    · exact (hχ.contDiffAt.mul (hu₀at z hz)).congr_of_eventuallyEq (hwin z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (hwout z (hS.trans_le hz))
  have hinS (z : Slow) (hz : τ z < a) : ‖z.2‖ < S := by
    by_contra h
    exact absurd (hτout z (hS.le.trans (not_lt.mp h))) (not_lt.mpr (hz.trans haa).le)
  have hw1 (z : Slow) (hz : τ z < a) : w z = u₀ z := by
    simp only [w, ite_eq_left (hinS z hz), hχ1 z hz, one_mul]
  have hwp {c : Angles} (hτc : Periodic τ (c, 0)) (huc : Periodic u₀ (c, 0)) :
      Periodic w (c, 0) := by
    intro z
    simp only [w, χ, hτc z, huc z, Prod.snd_add, add_zero]
  let g : Slow → ℝ := fun z ↦ b z - shiftedCloseGraphOperator α δ γ rate base w z
  have hg : ContDiff ℝ k g := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ hb.contDiffAt.sub ?_
    rcases lt_or_ge ‖z.2‖ S with hz | hz
    · exact contDiffAt_shiftedCloseGraphOperator hbase.contDiffAt hw.contDiffAt
        (hslope z (hz.trans hSR)) (hrad z (hz.trans hSR))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hn).mem_nhds (hS.trans_le hz)] with x hx
      exact shiftedCloseGraphOperator_eq_zero (hwout x hx)
  have hgp {c : Angles} (hbc : Periodic b (c, 0)) (hbasec : Periodic base (c, 0))
      (hwc : Periodic w (c, 0)) : Periodic g (c, 0) := by
    intro z
    simp only [g, hbc z, periodic_shiftedCloseGraphOperator hbasec hwc z]
  have hg0 (z : Slow) (hz : τ z < a) : g z = 0 := by
    have h : w =ᶠ[𝓝 z] u₀ := by
      filter_upwards [(isOpen_lt hτ.continuous continuous_const).mem_nhds hz] with x hx
      exact hw1 x hx
    simp only [g, shiftedCloseGraphOperator_congr h, heq z (hinS z hz), sub_self]
  obtain ⟨R', hR', v, hv, hv₁, hv₂, hv0, hveq⟩ := hfor hspace g hg
    (hgp hb₁ hbase₁ (hwp hτ₁ hu₀₁)) (hgp hb₂ hbase₂ (hwp hτ₂ hu₀₂)) hg0
  have hvzero (z : Slow) (hz : ‖z.2‖ < r₁) : v =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt hn continuous_const).mem_nhds hz] with x hx
    exact hv0 x (hτin x (le_of_lt hx))
  have hvat (z : Slow) (hz : ‖z.2‖ < R') : ContDiffAt ℝ m v z := by
    rcases lt_or_ge ‖z.2‖ r₁ with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (hvzero z h)
    · exact hv.contDiffAt (((isOpen_lt continuous_const hn).inter
        (isOpen_lt hn continuous_const)).mem_nhds ⟨hr₀₁.trans_le h, hz⟩)
  have h2m : (2 : ℕ∞ω) ≤ m := by exact_mod_cast hm
  refine ⟨R', hR', fun z ↦ w z + v z, fun z hz ↦ ?_, ?_, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact ((hw.contDiffAt.of_le (by exact_mod_cast hmk)).add
      (hvat z (mem_ball_zero_iff.mp hz.2))).contDiffWithinAt
  · intro z
    simp only [hwp hτ₁ hu₀₁ z, hv₁ z]
  · intro z
    simp only [hwp hτ₂ hu₀₂ z, hv₂ z]
  · simp only [hw1 z hz, hv0 z hz, add_zero]
  · rw [shiftedCloseGraphOperator_add
      (hw.contDiffAt.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega)))
      ((hvat z (hz.trans_lt hR')).of_le h2m)]
    rcases lt_or_ge ‖z.2‖ r₁ with h | h
    · rw [shiftedCloseGraphOperator_eq_zero (hvzero z h), add_zero]
      have := hg0 z (hτin z h.le)
      simp only [g] at this
      linarith
    · rw [hveq z (hr₀₁.trans_le h) hz]
      simp only [g]
      ring

end NLW
