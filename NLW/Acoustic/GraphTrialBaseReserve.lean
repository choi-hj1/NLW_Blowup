module

public import NLW.Acoustic.GraphTrialFromBall
public import NLW.Angular.InwardPhysicalExtension
public import NLW.Oscillator.TrialActualLowerJets

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Base phase regularity for the graph trial recursion -/

public section

namespace NLW

open Set Function MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

local notation "ST" => ℝ × Space
local notation "Profile" => ST → ℝ → ℝ

/-- The base phase order required by the degree-two source. -/
@[expose] def trialBaseBallOrder : ℕ := trialWaveBallOrder 2 + 3

/-- At all recursion degrees the same base order pays for three graph
derivatives. Earlier waves and phase corrections pay for two and three
derivatives, respectively. The shifted solve at each degree after two has
sixty fewer output derivatives than its source. -/
theorem trial_base_ball_order_budget {i : ℕ} (hi : 2 ≤ i) (hN : i ≤ 200) :
    trialWaveBallOrder i + 3 ≤ trialBaseBallOrder ∧
    (∀ j < i, trialWaveBallOrder i + 2 ≤ trialWaveBallOrder j) ∧
    (∀ j < i - 1, trialWaveBallOrder i + 3 ≤ trialPhaseBallOrder j) ∧
    (3 ≤ i → trialPhaseBallOrder (i - 1) + 60 = trialWaveBallOrder i) := by
  obtain ⟨hmin, _, hV, hf⟩ := trial_ball_order_budget hN
  refine ⟨?_, hV, hf, ?_⟩
  · unfold trialBaseBallOrder trialWaveBallOrder
    omega
  · intro _
    rw [trialPhaseBallOrder, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    omega

/-- The first wave source and the first nontrivial shifted solve determine
these four endpoint orders. -/
theorem trial_base_ball_order_values :
    trialBaseBallOrder = 15923 ∧ trialWaveBallOrder 2 = 15920 ∧
    trialWaveBallOrder 3 = 15850 ∧ trialPhaseBallOrder 2 = 15790 := by
  norm_num [trialBaseBallOrder, trialWaveBallOrder, trialPhaseBallOrder]

section Ball

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Reflect the base with its full reserve. Its centered phase restrictions
on the open ball have all the derivatives required at degree two. -/
theorem trial_base_ball_extension_jets (e : G ≃L[ℝ] E × Space)
    (rate : E) {R : ℝ} (hR : 0 < R) {base : E × Space → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ContDiffOn ℝ trialBaseBallOrder base (trialBallDomain E R))
    (hbB : ∀ j ≤ trialBaseBallOrder, ∀ x ∈ trialBallDomain E R,
      ‖iteratedFDerivWithin ℝ j base (trialBallDomain E R) x‖ ≤ B)
    {periods : Set E}
    (hbper : ∀ a ∈ periods, ∀ y ∈ Metric.closedBall (0 : Space) R,
      Periodic (fun b ↦ base (b, y)) a) :
    let F := trialBallCoefficientExtension e trialBaseBallOrder R base
    ContDiff ℝ 15923 F ∧
    (∀ j ≤ 15923, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ C) ∧
    EqOn (F ∘ e.symm) base (trialBallDomain E R) ∧
    (∀ a ∈ periods, Periodic F (e.symm (a, 0))) ∧
    ∀ (a : E) (t : ℝ) (z : ST), z.2 ∈ Metric.ball (0 : Space) R →
      ContDiffAt ℝ 15923 (fun q : ST ↦ base (a + (q.1 - t) • rate, q.2)) z := by
  obtain ⟨hF, hjet, heq, hper, _, _⟩ :=
    trialBallCoefficientExtension_jets e hR hB hb hbB hbper
  rw [trial_base_ball_order_values.1] at hF hjet
  refine ⟨hF, hjet, heq, hper, fun a t z hz ↦ ?_⟩
  let L (q : ST) := (a + (q.1 - t) • rate, q.2)
  have hL : ContDiff ℝ 15923 L := by
    dsimp only [L]
    fun_prop
  have hEq : (trialBallCoefficientExtension e trialBaseBallOrder R base ∘ e.symm) ∘ L
      =ᶠ[nhds z] base ∘ L :=
    Filter.eventuallyEq_of_mem
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ z.1, hz⟩)
      fun q hq ↦ heq ⟨mem_univ _, Metric.ball_subset_closedBall hq.2⟩
  exact ((hF.comp e.symm.contDiff).comp hL).contDiffAt.congr_of_eventuallyEq hEq.symm

end Ball

/-- Finite derivatives of the actual inward phase are the derivatives of
the phase-first profile composed with its physical angular-rate map. -/
theorem InwardSequenceStage.exists_physical_phase_base_reserve
    {N Λ : ℕ} {a J D d aStar : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (r : ℕ) (ε K : ℝ) {Gb : ℝ → ℝ}
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) :
    ∃ V : (ℝ × ℝ) × ℝ × Space → ℝ,
      EqOn V (fun p ↦ S.physicalPotential P A r ε K Gb (p.2.1, J • p.2.2, p.1))
        (univ ×ˢ (Ici a ×ˢ univ)) ∧
      (∀ t x θ₂, Periodic (fun θ₁ ↦ V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
      (∀ t x θ₁, Periodic (fun θ₂ ↦ V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
      ∀ Ω, ContDiff ℝ trialBaseBallOrder (inwardPhaseGraph Ω ε V) ∧
        ∀ j ≤ trialBaseBallOrder, ∀ q,
          iteratedFDeriv ℝ j (inwardPhaseGraph Ω ε V) q =
            (iteratedFDeriv ℝ j V (inwardPhaseMap Ω ε q)).compContinuousLinearMap
              (fun _ ↦ inwardPhaseMap Ω ε) := by
  obtain ⟨V, hV, he, _, hp₁, hp₂, _⟩ :=
    S.exists_contDiff_physicalPotential_phase_extension P A r ε K hGb hF
  refine ⟨V, he, hp₁, hp₂, fun Ω ↦ ?_⟩
  have hEq : inwardPhaseGraph Ω ε V = V ∘ (inwardPhaseMap Ω ε) := by
    funext q
    simp only [inwardPhaseGraph, comp_apply, inwardPhaseMap_apply]
  rw [hEq]
  have hV' : ContDiff ℝ trialBaseBallOrder V := hV.of_le (by simp)
  exact ⟨hV'.comp (inwardPhaseMap Ω ε).contDiff, fun j hj q ↦
    (inwardPhaseMap Ω ε).iteratedFDeriv_comp_right hV' q (Nat.cast_le.mpr hj)⟩

/-- The physical chart hypotheses give the two nonzero denominators
used by the actual lower residual at zero scale. -/
theorem graph_trial_base_denominators {δ : ℝ} {base : ST → ℝ} {z : ST}
    (hb : DifferentiableAt ℝ base z) (hs : 0 < phaseGraphSlope 1 base z)
    (hm : 0 < physicalGraphRadicand base z) :
    (1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (fun w : ST × ℝ ↦ base w.1) (z, 0) ≠ 0) ∧
    graphTrialMassSq δ (fun w : ST × ℝ ↦ base w.1) (z, 0) ≠ 0 := by
  constructor
  · have hD := (hb.hasFDerivAt.comp (z, (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ))))).fderiv
    unfold acousticFieldDeriv
    change 1 + fderiv ℝ (base ∘ Prod.fst) (z, 0) _ ≠ 0
    rw [hD]
    change 1 + fderiv ℝ base z (1, 0) ≠ 0
    simpa only [phaseGraphSlope, one_mul] using hs.ne'
  · have he (q : ST) : graphTrialClockRestriction 0 δ q = (q, 0) := by
      simp [graphTrialClockRestriction]
    have hEq : (fun w : ST × ℝ ↦ base w.1) ∘ graphTrialClockRestriction 0 δ = base :=
      funext fun q ↦ congrArg (fun w : ST × ℝ ↦ base w.1) (he q)
    have hb' : DifferentiableAt ℝ (fun w : ST × ℝ ↦ base w.1)
        (graphTrialClockRestriction 0 δ z) := by
      rw [he]
      exact hb.comp (z, 0) differentiableAt_fst
    have hm' : 0 ≤ physicalGraphRadicand
        ((fun w : ST × ℝ ↦ base w.1) ∘ graphTrialClockRestriction 0 δ) z := by
      rw [hEq]
      exact hm.le
    have hmass := graphTrialMassSq_clockRestriction hb' hm'
    rw [hEq, he] at hmass
    rw [hmass, physicalGraphMass]
    exact pow_ne_zero 2 (mul_ne_zero (Real.exp_ne_zero _) (div_ne_zero (Real.sqrt_pos.2 hm).ne' hs.ne'))

/-- The actual degree-two source has bounded joint derivatives through
order 15920 on a compact slow set and an entire closed angle period. -/
theorem exists_graph_trial_degree_two_jets {p : ℕ} {δ T : ℝ} {base : ST → ℝ}
    {f : ℕ → ST → ℝ} {V : ℕ → Profile} {P v : ℝ → ℝ} {K : Set ST}
    (hK : IsCompact K) (hP : ∀ t, HasDerivAt P (v t) t) (hPm : ContDiff ℝ ∞ P)
    (hV₀ : V 0 = fun _ ↦ P) (hV₁ : V 1 = 0)
    (hb : ∀ z ∈ K, ContDiffAt ℝ 15923 base z)
    (hs : ∀ z ∈ K, 0 < phaseGraphSlope 1 base z)
    (hm : ∀ z ∈ K, 0 < physicalGraphRadicand base z) :
    ∃ B ≥ 0, ∀ z ∈ K, ∀ θ ∈ Icc 0 T, ∀ j ≤ (15920 : ℕ),
      ‖iteratedFDeriv ℝ j (Function.uncurry
        ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
          (fun j ↦ TrialFormalData.liftSlow (f j)) V 2)) (z, θ)‖ ≤ B := by
  have hd (z : ST) (hz : z ∈ K) :=
    graph_trial_base_denominators (δ := δ) ((hb z hz).differentiableAt (by decide))
      (hs z hz) (hm z hz)
  apply exists_graphTrialActual_lowerResidual_two_bound hK hP (hPm.of_le (by simp)) hV₀ hV₁
  · norm_num
    exact fun a b hz ↦ hb (a, b) hz
  · exact fun z hz ↦ (hd z hz).1
  · exact fun z hz ↦ (hd z hz).2

private theorem oscillator_trial_profile_mul_profile
    {p : ℕ} {P v : ℝ → ℝ} {T : ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hPT : Periodic P T) (hT : 0 < T) (c : ℝ) :
    oscillatorTrialProfile p P v (fun t ↦ c * P t) T =
      fun t ↦ c * oscillatorTrialProfile p P v P T t := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt
  let W := oscillatorTrialProfile p P v P T
  have hz : oscillatorTrialCoefficient v P T = 0 := by
    simpa only [one_mul] using oscillator_trial_coefficient_mul_profile_eq_zero hP hvc hPT 1
  obtain ⟨hW, hper, horth, hode⟩ :=
    (oscillator_trial_solution_iff hp ho hP hv (Or.inl h₀) hPT hT hPc hPT 0 W).mpr
      ⟨hz.symm, rfl⟩
  symm
  apply ((oscillator_trial_solution_iff hp ho hP hv (Or.inl h₀) hPT hT
    (hPc.const_mul c) (fun t ↦ congrArg (c * ·) (hPT t)) 0 (fun t ↦ c * W t)).mp ?_).2
  refine ⟨contDiff_const.mul hW, fun t ↦ congrArg (c * ·) (hper t), ?_, fun t ↦ ?_⟩
  · simp only [mul_assoc, intervalIntegral.integral_const_mul, horth, mul_zero]
  · have hd (s : ℝ) : deriv (fun t ↦ c * W t) s = c * deriv W s :=
      (((hW.differentiable (by decide) s).hasDerivAt).const_mul c).deriv
    have hW' : ContDiff ℝ 1 (deriv W) := hW.deriv'
    rw [funext hd]
    simp only [zero_mul, add_zero]
    rw [(((hW'.differentiable (by decide) t).hasDerivAt).const_mul c).deriv]
    have h := hode t
    simp only [zero_mul, add_zero] at h
    linear_combination c * h

/-- The translation projection at degree two vanishes. Its canonical
normalized corrector has 15920 joint derivatives at each regular point
of the reference graph. -/
theorem graph_trial_degree_two_corrector {p : ℕ} {δ T : ℝ} {base : ST → ℝ}
    {f : ℕ → ST → ℝ} {V : ℕ → Profile} {P v : ℝ → ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (hP₀ : P 0 ≠ 0)
    (hPm : ContDiff ℝ ∞ P) (hPT : Periodic P T) (hT : 0 < T)
    (hV₀ : V 0 = fun _ ↦ P) (hV₁ : V 1 = 0) :
    let S := (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
      (fun j ↦ TrialFormalData.liftSlow (f j)) V 2
    (∀ z, oscillatorTrialCoefficient v (S z) T = 0) ∧
    ∀ (z : ST), ContDiffAt ℝ 15923 base z → 0 < phaseGraphSlope 1 base z →
      0 < physicalGraphRadicand base z → ∀ θ,
      ContDiffAt ℝ 15920 (fun q : ST × ℝ ↦ oscillatorTrialProfile p P v (S q.1) T q.2)
        (z, θ) := by
  let α := 2 / ((p : ℝ) - 1)
  let C (z : ST) := (graphTrialSlowWaveCoeffs α δ (fun w : ST × ℝ ↦ base w.1)).zeroth (z, 0)
  let S := (graphTrialAlphaFormalData α δ base).lowerResidualCoeff p
    (fun j ↦ TrialFormalData.liftSlow (f j)) V 2
  have hS (z : ST) : S z = fun θ ↦ C z * P θ :=
    funext (graphTrialActualFormalData_lowerResidualCoeff_two p δ base f V P v hP hV₀ hV₁ z)
  refine ⟨fun z ↦ ?_, fun z hb hs hm θ ↦ ?_⟩
  · change oscillatorTrialCoefficient v (S z) T = 0
    rw [hS z]
    exact oscillator_trial_coefficient_mul_profile_eq_zero hP
      (continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt) hPT (C z)
  · have hd := graph_trial_base_denominators (δ := δ) (hb.differentiableAt (by decide)) hs hm
    have hSreg : ContDiffAt ℝ (15920 : ℕ) (uncurry S) (z, 0) :=
      contDiffAt_graphTrialActual_lowerResidual_two hP
        (hPm.of_le (by simp)).contDiffAt hV₀ hV₁ hb hd.1 hd.2
    have hCeq : C = fun x ↦ S x 0 / P 0 := by
      funext x
      rw [hS x, mul_div_cancel_right₀ _ hP₀]
    have hC : ContDiffAt ℝ 15920 C z := by
      rw [hCeq]
      exact (hSreg.comp z (contDiffAt_id.prodMk contDiffAt_const)).div_const _
    have hWjoint := (contDiff_oscillatorTrialProfile_angle_derivs (E := ST)
      (k := 15920) (S := fun _ ↦ P) hp ho hP hv (Or.inl hP₀) hPT hT
      ((hPm.of_le (by simp)).comp contDiff_snd) (fun _ ↦ hPT)).1
    change ContDiffAt ℝ 15920 (fun q : ST × ℝ ↦
      oscillatorTrialProfile p P v (S q.1) T q.2) (z, θ)
    simp_rw [hS, oscillator_trial_profile_mul_profile hp ho hP hv hP₀ hPT hT]
    exact (hC.comp (z, θ) contDiffAt_fst).mul (hWjoint.contDiffAt (x := (z, θ)))

private theorem cauchyPowCoeff_three_of_odd_coeff_zero {A : Type*} [Semiring A]
    (V : ℕ → A) (h₁ : V 1 = 0) (h₃ : V 3 = 0) (p : ℕ) :
    cauchyPowCoeff V p 1 = 0 ∧ cauchyPowCoeff V p 3 = 0 := by
  induction p with
  | zero => simp [cauchyPowCoeff_zero]
  | succ p ih =>
    constructor <;>
      simp [cauchyPowCoeff_succ, Finset.sum_range_succ, h₁, h₃, ih.1, ih.2]

private theorem trial_acousticCoeff_zero_eq_zero {A J : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]
    (D : TrialFormalData A J) (n : ℕ) : D.acousticCoeff 0 n = 0 := by
  cases n with
  | zero => exact D.acousticCoeff_zero _
  | succ n =>
    simp only [TrialFormalData.acousticCoeff, Pi.zero_apply, map_zero, zero_add]
    unfold TrialFormalData.acousticHigherCoeff
    apply Finset.sum_eq_zero
    intro k hk
    have hk₀ : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    apply Finset.sum_eq_zero
    intro d _
    simp only [Pi.zero_apply, map_zero]
    exact MultilinearMap.map_coord_zero _ ⟨0, hk₀⟩ rfl

/-- At the first shifted solve the actual source uses only the degree-two
profile in the degree-zero drift and the leading profile in the degree-one
slow wave. The phase prefix for the latter is zero. -/
theorem graphTrialActualFormalData_lowerResidualCoeff_three
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (f : ℕ → ST → ℝ) (V : ℕ → Profile)
    {P v : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (v t) t)
    (hf₁ : f 1 = 0) (hV₀ : V 0 = fun _ ↦ P) (hV₁ : V 1 = 0) :
    let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base
    D.lowerResidualCoeff p (fun j ↦ TrialFormalData.liftSlow (f j)) V 3 =
      2 * D.drift 0 2 0 (D.angle (V 2)) + D.slowWave 1 0 0 (fun _ ↦ P) := by
  let α := 2 / ((p : ℝ) - 1)
  let D := graphTrialAlphaFormalData α δ base
  let W : ℕ → Profile := fun j ↦ if j < 3 then V j else 0
  have hF : (fun j ↦ if 0 < j ∧ j < 3 - 1 then TrialFormalData.liftSlow (f j)
      else (0 : Profile)) = 0 := by
    funext j
    split
    next hj =>
      have hj₁ : j = 1 := by omega
      subst j
      rw [hf₁]
      rfl
    next => rfl
  have hW₀ : W 0 = fun _ ↦ P := hV₀
  have hW₁ : W 1 = 0 := hV₁
  have hW₂ : W 2 = V 2 := rfl
  have hW₃ : W 3 = 0 := rfl
  have hangle : D.angle (W 0) = fun _ ↦ v := by
    rw [hW₀]
    funext x t
    exact (trialAngleDerivative_apply (hP t).differentiableAt).trans (hP t).deriv
  have hd₀ : D.drift 2 0 0 (D.angle (W 0)) = 0 := by
    rw [hangle]
    exact graphTrialActualFormalData_drift_zero α δ base 2 0 v
  change D.residualCoeff p _ W 3 = _
  rw [hF, TrialFormalData.residualCoeff, hW₃, map_zero, map_zero,
    (cauchyPowCoeff_three_of_odd_coeff_zero W hW₁ hW₃ p).2, zero_add, zero_add]
  simp only [layerShift, layerCauchyCoeff, trial_acousticCoeff_zero_eq_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  unfold TrialFormalData.trialSlowCoeff
  simp only [show (3 - 1 : ℕ) = 2 by decide, show (2 - 1 : ℕ) = 1 by decide,
    show (2 + 1 : ℕ) = 3 by decide, show (1 + 1 : ℕ) = 2 by decide,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
    hW₂, hW₁, map_zero, add_zero]
  change 2 * (D.drift 0 2 0 (D.angle (V 2)) + D.drift 2 0 0 (D.angle (W 0))) +
    D.slowWave 1 0 0 (W 0) = _
  rw [hd₀, add_zero, hW₀]


private theorem trialGraphPolynomial_singleton (base : ST → ℝ) (N : ℕ) :
    trialGraphPolynomial N (fun j ↦ if j = 0 then base else 0) =
      fun w : ST × ℝ ↦ base w.1 := by
  funext w
  unfold trialGraphPolynomial
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem trialGraphPrefix_zero (base : ST → ℝ) (k : ℕ) :
    trialGraphPrefix base (0 : Fin k → ST → ℝ) =
      fun w : ST × ℝ ↦ base w.1 := by
  funext w
  simp [trialGraphPrefix]

/-- Projecting the actual degree-three source gives the regular slow
forcing for the shift `2 * δ`. The degree-two profile is obtained
from the canonical Hill inverse of the actual degree-two source. -/
theorem contDiffAt_graph_trial_first_shifted_forcing
    {p : ℕ} {δ T : ℝ} {base : ST → ℝ} {P v : ℝ → ℝ} {z : ST}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (hP₀ : P 0 ≠ 0)
    (hPm : ContDiff ℝ ∞ P) (hPT : Periodic P T) (hT : 0 < T)
    (hb : ContDiffAt ℝ 15923 base z) (hs : 0 < phaseGraphSlope 1 base z)
    (hm : 0 < physicalGraphRadicand base z) :
    let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base
    let V₀ : ℕ → Profile := fun j ↦ if j = 0 then fun _ ↦ P else 0
    let S₂ := D.lowerResidualCoeff p 0 V₀ 2
    let V : ℕ → Profile := Function.update V₀ 2 (fun x ↦ oscillatorTrialProfile p P v (S₂ x) T)
    let S₃ := D.lowerResidualCoeff p 0 V 3
    ContDiffAt ℝ 15850 (fun x ↦ oscillatorTrialCoefficient v (S₃ x) T) z := by
  let α := 2 / ((p : ℝ) - 1)
  let D := graphTrialAlphaFormalData α δ base
  let V₀ : ℕ → Profile := fun j ↦ if j = 0 then fun _ ↦ P else 0
  let S₂ := D.lowerResidualCoeff p 0 V₀ 2
  let V : ℕ → Profile := Function.update V₀ 2 (fun x ↦ oscillatorTrialProfile p P v (S₂ x) T)
  let S₃ := D.lowerResidualCoeff p 0 V 3
  let ψ : ST × ℝ → ℝ := fun w ↦ base w.1
  let C (x : ST) := (graphTrialSlowWaveCoeffs α δ ψ).zeroth (x, 0)
  let W := oscillatorTrialProfile p P v P T
  let u : ℕ → ST → ℝ := fun j ↦ if j = 0 then base else 0
  let a (x : ST) (i : Fin 4) := trialTaylorCoeff
    (fun H ↦ graphTrialLiftedDriftCoeff δ ψ i (x, H)) 0
  let L (i : Fin 4) := trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) 2
  let b (x : ST) := 2 * ∑ i : Fin 4, a x i * L i C x
  let c (x : ST) := (trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ ψ) 1).zeroth x
  have hV₀ : V₀ 0 = fun _ ↦ P := rfl
  have hV₁ : V₀ 1 = 0 := rfl
  have hS₂ (x : ST) : S₂ x = fun t ↦ C x * P t :=
    funext (graphTrialActualFormalData_lowerResidualCoeff_two p δ base (fun _ ↦ 0) V₀ P v hP hV₀ hV₁ x)
  have hV₂ : V 2 = fun x t ↦ C x * W t := by
    funext x t
    change Function.update V₀ 2 _ 2 x t = _
    rw [Function.update_self, hS₂]
    exact congrFun (oscillator_trial_profile_mul_profile hp ho hP hv hP₀ hPT hT (C x)) t
  have hPc := hPm.continuous
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt
  have hW :=
    ((oscillator_trial_solution_iff hp ho hP hv (Or.inl hP₀) hPT hT hPc hPT
      (oscillatorTrialCoefficient v P T) W).mpr ⟨rfl, rfl⟩).1
  have hWd : ∀ t, DifferentiableAt ℝ W t := hW.differentiable (by decide)
  have hC : ContDiffAt ℝ 15920 C z := by
    have hbase := hb.comp (z, (0 : ℝ)) (contDiffAt_fst (𝕜 := ℝ))
    have hd := graph_trial_base_denominators (δ := δ) (hb.differentiableAt (by decide)) hs hm
    have hC' : ContDiffAt ℝ (15920 : ℕ) (graphTrialSlowWaveCoeffs α δ ψ).zeroth (z, 0) :=
      contDiffAt_graphTrialSlowWaveCoeffs_zeroth_finite hbase hd.1 hd.2
    exact hC'.comp z (contDiffAt_id.prodMk contDiffAt_const)
  have ha (i : Fin 4) : ContDiffAt ℝ 15850 (fun x ↦ a x i) z := by
    have hd := graph_trial_base_denominators (δ := δ) (hb.differentiableAt (by decide)) hs hm
    have he : trialGraphPolynomial 0 u = ψ := trialGraphPolynomial_singleton base 0
    change ContDiffAt ℝ (15850 : ℕ) (fun x ↦ trialTaylorCoeff
      (fun H ↦ graphTrialLiftedDriftCoeff δ ψ i (x, H)) 0) z
    rw [← he]
    exact contDiffAt_trialTaylorCoeff_graphTrialLiftedDrift (N := 0) δ i
      (fun j hj ↦ by
        have hj₀ : j = 0 := Nat.le_zero.mp hj
        subst j
        exact hb.of_le (by decide)) (he.symm ▸ hd.1) (he.symm ▸ hd.2)
  have hL (i : Fin 4) : ContDiffAt ℝ 15850 (L i C) z := by
    have hC₁ : ContDiffAt ℝ ((15850 : ℕ∞ω) + 1) C z := hC.of_le (by decide)
    exact (hC₁.fderiv_right_succ.clm_apply contDiffAt_const).sub
      (contDiffAt_const.mul (hC.of_le (by decide)))
  have hB : ContDiffAt ℝ 15850 b z :=
    contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ (ha i).mul (hL i))
  have he₃ : S₃ = 2 * D.drift 0 2 0 (D.angle (V 2)) +
      D.slowWave 1 0 0 (fun _ ↦ P) := by
    exact graphTrialActualFormalData_lowerResidualCoeff_three p δ base (fun _ ↦ 0) V
      hP rfl (by simp [V, V₀]) (by simp [V, V₀])
  have wave (x : ST) (t : ℝ) : D.slowWave 1 0 0 (fun _ ↦ P) x t = c x * P t := by
    change graphTrialSlowWaveSTSlot α δ base 1 0 0 (fun _ ↦ P) x t = _
    rw [graphTrialSlowWaveSTSlot_apply α δ (k := 1) (q := 0) base 0
      (u := fun _ ↦ P) (z := x) (θ := t) (contDiffAt_const (c := P t))]
    dsimp only
    have he : trialGraphPrefix base (fun j x ↦ (0 : Fin 1 → Profile) j x t) = ψ :=
      trialGraphPrefix_zero base 1
    rw [he]
    have hz (i : Fin 4) :
        trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) 0
          (fun _ : ST ↦ P t) = 0 := by
      funext q
      simp [trialDegreeField, acousticFieldDeriv]
    simp [hz, c, ψ, trialDegreeField, acousticFieldDeriv]
  have hANGLE : D.angle (V 2) = fun x t ↦ C x * deriv W t := by
    rw [hV₂]
    funext x t
    exact (trialAngleDerivative_apply ((hWd t).const_mul (C x))).trans
      ((hWd t).hasDerivAt.const_mul (C x)).deriv
  change ContDiffAt ℝ 15850 (fun x ↦ oscillatorTrialCoefficient v (S₃ x) T) z
  refine ContDiffAt.congr_of_eventuallyEq
    (hB.mul (contDiffAt_const (c := oscillatorTrialCoefficient v (deriv W) T))) ?_
  filter_upwards [hC.eventually (by decide)] with x hx
  have hdx : DifferentiableAt ℝ C x := hx.differentiableAt (by decide)
  have drift (t : ℝ) :
      D.drift 0 2 0 (D.angle (V 2)) x t = (∑ i, a x i * L i C x) * deriv W t := by
    rw [hANGLE]
    change graphTrialDriftPrefixSlot δ base 0 2 0 (fun x t ↦ C x * deriv W t) x t = _
    have he : (fun x t ↦ C x * deriv W t) = fun x t ↦ deriv W t * C x :=
      funext fun x ↦ funext fun t ↦ mul_comm (C x) (deriv W t)
    rw [he]
    rw [graphTrialDriftPrefixSlot_apply _ _ _ (hdx.const_mul (deriv W t)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hprefix : trialGraphPrefix base (fun j x ↦ (0 : Fin 0 → Profile) j x t) = ψ :=
      trialGraphPrefix_zero base 0
    rw [hprefix]
    simp only [L, a, trialDegreeField, acousticFieldDeriv,
      fderiv_const_mul hdx, IsSMulApply.smul_apply, smul_eq_mul]
    ring
  have heq : S₃ x = fun t ↦ b x * deriv W t + c x * P t := by
    funext t
    rw [he₃]
    change 2 * D.drift 0 2 0 (D.angle (V 2)) x t + D.slowWave 1 0 0 (fun _ ↦ P) x t = _
    rw [drift, wave, mul_assoc]
  rw [heq]
  have hW' : Continuous (deriv W) := (show ContDiff ℝ 1 (deriv W) from hW.deriv').continuous
  have hfirst : IntervalIntegrable (fun t ↦ b x * (deriv W t * v t)) MeasureTheory.volume 0 T :=
    ((hW'.mul hvc).const_mul _).intervalIntegrable _ _
  have hsecond : IntervalIntegrable (fun t ↦ c x * (P t * v t)) MeasureTheory.volume 0 T :=
    ((hPc.mul hvc).const_mul _).intervalIntegrable _ _
  have hzero : (∫ t in 0..T, c x * (P t * v t)) = 0 := by
    have hsq (t : ℝ) : HasDerivAt (fun s ↦ c x * (P s * P s / 2)) (c x * (P t * v t)) t := by
      refine ((((hP t).mul (hP t)).div_const 2).const_mul (c x)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsq t) hsecond,
      show P T = P 0 by simpa only [zero_add] using hPT 0, sub_self]
  simp only [oscillatorTrialCoefficient, add_mul, mul_assoc]
  rw [intervalIntegral.integral_add hfirst hsecond, hzero, add_zero,
    intervalIntegral.integral_const_mul]
  ring



/-- The first shifted solve receives a compactly bounded forcing of order
15850. The associated phase correction has a budget of 15790 derivatives
after the sixty-derivative loss in the acoustic inverse. -/
theorem exists_graph_trial_first_shifted_forcing_bound
    {p : ℕ} {δ T : ℝ} {base : ST → ℝ} {P v : ℝ → ℝ} {K : Set ST}
    (hK : IsCompact K) (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (hP₀ : P 0 ≠ 0)
    (hPm : ContDiff ℝ ∞ P) (hPT : Periodic P T) (hT : 0 < T)
    (hb : ∀ z ∈ K, ContDiffAt ℝ 15923 base z)
    (hs : ∀ z ∈ K, 0 < phaseGraphSlope 1 base z)
    (hm : ∀ z ∈ K, 0 < physicalGraphRadicand base z) :
    let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base
    let V₀ : ℕ → Profile := fun j ↦ if j = 0 then fun _ ↦ P else 0
    let S₂ := D.lowerResidualCoeff p 0 V₀ 2
    let V : ℕ → Profile := Function.update V₀ 2 (fun x ↦ oscillatorTrialProfile p P v (S₂ x) T)
    let S₃ := D.lowerResidualCoeff p 0 V 3
    let F := fun x ↦ oscillatorTrialCoefficient v (S₃ x) T
    ∃ B ≥ 0, ∀ j ≤ (15850 : ℕ), ∀ z ∈ K, ‖iteratedFDeriv ℝ j F z‖ ≤ B := by
  intro D V₀ S₂ V S₃ F
  have hF (z : ST) (hz : z ∈ K) : ContDiffAt ℝ 15850 F z :=
    contDiffAt_graph_trial_first_shifted_forcing hp ho hP hv hP₀ hPm hPT hT
      (hb z hz) (hs z hz) (hm z hz)
  have he (j : Fin (15850 + 1)) :
      ∃ B ≥ 0, ∀ z ∈ K, ‖iteratedFDeriv ℝ j.val F z‖ ≤ B := by
    have hc : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ j.val F z‖) K := by
      intro z hz
      exact ((hF z hz).continuousAt_iteratedFDeriv
        (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).norm.continuousWithinAt
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hc).bddAbove
    exact ⟨max B 0, le_max_right _ _, fun z hz ↦
      (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB hB' using he
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ ↦ hB j), fun j hj z hz ↦ ?_⟩
  exact (hB' ⟨j, by omega⟩ z hz).trans
    (Finset.single_le_sum (fun i _ ↦ hB i) (Finset.mem_univ _))



/-- A doubly periodic smooth phase profile has bounded within-ball jets
through its full finite order, with no dependence on the angle lift. -/
theorem exists_trial_base_torus_ball_jet_bound
    {R : ℝ} (hR : 0 < R) {base : (ℝ × ℝ) × Space → ℝ}
    (hb : ContDiff ℝ trialBaseBallOrder base)
    (hper₁ : Periodic base ((2 * Real.pi, 0), 0))
    (hper₂ : Periodic base ((0, 2 * Real.pi), 0)) :
    ∃ B ≥ 0, ∀ j ≤ trialBaseBallOrder, ∀ x ∈ trialBallDomain (ℝ × ℝ) R,
      ‖iteratedFDerivWithin ℝ j base (trialBallDomain (ℝ × ℝ) R) x‖ ≤ B := by
  let T := 2 * Real.pi
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  let K := (Icc 0 T ×ˢ Icc 0 T) ×ˢ Metric.closedBall (0 : Space) R
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hjet (j : Fin (trialBaseBallOrder + 1)) :
      ∃ B ≥ 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ j.val base x‖ ≤ B := by
    have hc := (hb.continuous_iteratedFDeriv (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))).norm
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hc.continuousOn).bddAbove
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦
      (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  have hreduce (x : ℝ) : x - ⌊x / T⌋ * T ∈ Icc 0 T := by
    have h₁ := (le_div_iff₀ hT).mp (Int.floor_le (x / T))
    have h₂ := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
    constructor <;> linarith only [h₁, h₂]
  have hper (d : (ℝ × ℝ) × Space) (hp : Periodic base d) (j : ℕ) :
      Periodic (iteratedFDeriv ℝ j base) d := by
    intro x
    rw [← iteratedFDeriv_comp_add_right]
    exact congrFun (congrArg (iteratedFDeriv ℝ j) (funext hp)) x
  choose B hB hB' using hjet
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ ↦ hB j), fun j hj x hx ↦ ?_⟩
  let l₁ := ⌊x.1.1 / T⌋
  let l₂ := ⌊x.1.2 / T⌋
  let y : (ℝ × ℝ) × Space := ((x.1.1 - l₁ * T, x.1.2 - l₂ * T), x.2)
  have hy : y ∈ K := ⟨⟨hreduce x.1.1, hreduce x.1.2⟩, hx.2⟩
  have hEq : iteratedFDeriv ℝ j base y = iteratedFDeriv ℝ j base x := by
    have he₁ := ((hper _ hper₁ j).sub_zsmul_eq (x := x) l₁)
    have he₂ := ((hper _ hper₂ j).sub_zsmul_eq (x := x - l₁ • ((T, 0), 0)) l₂)
    have he : y = x - l₁ • ((T, 0), 0) - l₂ • ((0, T), 0) := by
      rcases x with ⟨⟨x₁, x₂⟩, y⟩
      simp [y, Prod.sub_def, zsmul_eq_mul]
    rw [he, he₂, he₁]
  have hu : UniqueDiffOn ℝ (trialBallDomain (ℝ × ℝ) (Y := Space) R) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Space) R)
      ((Metric.nonempty_ball.mpr hR).mono Metric.ball_subset_interior_closedBall))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hb.of_le (Nat.cast_le.mpr hj)).contDiffAt hx,
    ← hEq]
  exact (hB' ⟨j, by omega⟩ y hy).trans
    (Finset.single_le_sum (fun i _ ↦ hB i) (Finset.mem_univ _))



/-- A centered restriction of the ball phase supplies both initial
forcing terms for the normalized oscillator. The compact slow set stays
in the neighborhood where the ball data have their original derivatives. -/
theorem exists_graph_trial_centered_initial_forcing
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : G ≃L[ℝ] E × Space) (rate a : E) (t : ℝ)
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    {δ R : ℝ} (hR : 0 < R) {base : E × Space → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ContDiffOn ℝ trialBaseBallOrder base (trialBallDomain E R))
    (hbB : ∀ j ≤ trialBaseBallOrder, ∀ x ∈ trialBallDomain E R,
      ‖iteratedFDerivWithin ℝ j base (trialBallDomain E R) x‖ ≤ B)
    {periods : Set E}
    (hbper : ∀ η ∈ periods, ∀ y ∈ Metric.closedBall (0 : Space) R,
      Periodic (fun q ↦ base (q, y)) η)
    {K : Set ST} (hK : IsCompact K)
    (hKR : ∀ z ∈ K, z.2 ∈ Metric.ball (0 : Space) R)
    {ε : ℝ} (hε : 0 < ε) :
    let ψ (q : ST) := base (a + (q.1 - t) • rate, q.2)
    (∀ z ∈ K, 0 < phaseGraphSlope 1 ψ z) →
    (∀ z ∈ K, let u := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) →
    ∃ P v : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧
      (∀ θ, HasDerivAt P (v θ) θ) ∧ (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) ∧
      Periodic P (2 * Real.pi) ∧
      let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ ψ
      let V₀ : ℕ → Profile := fun j ↦ if j = 0 then fun _ ↦ P else 0
      let S₂ := D.lowerResidualCoeff p 0 V₀ 2
      let V : ℕ → Profile := update V₀ 2 (fun x ↦ oscillatorTrialProfile p P v (S₂ x) (2 * Real.pi))
      let S₃ := D.lowerResidualCoeff p 0 V 3
      (∀ z, oscillatorTrialCoefficient v (S₂ z) (2 * Real.pi) = 0) ∧
      (∃ C ≥ 0, ∀ z ∈ K, ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ j ≤ (15920 : ℕ),
        ‖iteratedFDeriv ℝ j (uncurry S₂) (z, θ)‖ ≤ C) ∧
      (∀ z ∈ K, ∀ θ, ContDiffAt ℝ 15920 (uncurry (V 2)) (z, θ)) ∧
      ∃ C ≥ 0, ∀ j ≤ (15850 : ℕ), ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j (fun x ↦ oscillatorTrialCoefficient v (S₃ x) (2 * Real.pi)) z‖ ≤ C := by
  intro ψ hs hgap
  have hm (z : ST) (hz : z ∈ K) : 0 < physicalGraphRadicand ψ z :=
    (pow_pos hε 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap hε.le (hgap z hz))
  have hd := (trial_base_ball_extension_jets e rate hR hB hb hbB hbper).2.2.2.2
  have hψ (z : ST) (hz : z ∈ K) : ContDiffAt ℝ 15923 ψ z :=
    hd a t z (hKR z hz)
  obtain ⟨P, v, hP, hv, hP₀, _, hP', hv', _, _, hleast, _⟩ := exists_normalized_oscillator ho hp
  have hPT := hleast.1.2
  have hT : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  let V₀ : ℕ → Profile := fun j ↦ if j = 0 then fun _ ↦ P else 0
  have hV₀ : V₀ 0 = fun _ ↦ P := rfl
  have hV₁ : V₀ 1 = 0 := rfl
  obtain ⟨hproj, hcorr⟩ := graph_trial_degree_two_corrector (δ := δ) (base := ψ)
    (f := fun _ ↦ 0) hp ho hP' hv' hP₀.ne' hP hPT hT hV₀ hV₁
  refine ⟨P, v, hP, hv, hP₀, hP', hv', hPT, hproj, ?_, ?_, ?_⟩
  · exact exists_graph_trial_degree_two_jets (δ := δ) (f := fun _ ↦ 0)
      hK hP' hP hV₀ hV₁ hψ hs hm
  · intro z hz θ
    simp only [update_self]
    exact hcorr z (hψ z hz) (hs z hz) (hm z hz) θ
  · exact exists_graph_trial_first_shifted_forcing_bound hK hp ho hP' hv' hP₀.ne'
      hP hPT hT hψ hs hm



/-- The inward parameter choice gives an actual stage with the full
base derivative reserve after physical phase substitution. The representative
agrees with the selected physical potential throughout its closed slab. -/
theorem exists_inward_selected_physical_phase_base_reserve
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    (M : ℕ) {d εmax : ℝ} (hd : 1 ≤ d) (hεmax : 0 < εmax) :
    ∃ (aStar ε : ℝ) (p : ℕ) (v : ℝ → ℝ),
      0 < ε ∧ ε < εmax ∧ Odd p ∧ 5 < p ∧
      let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      let L := ε ^ 2 * ℓ
      let α := 2 / ((p : ℝ) - 1)
      let a := 1 - ε ^ (1 / 8 : ℝ)
      let J := nullSphereRadius (α * L)
      let A := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
      ∃ (P : InwardPacketData N Λ aStar J (ε ^ (-1 / 256 : ℝ)) d)
        (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (V : (ℝ × ℝ) × ℝ × Space → ℝ),
        let slab : Set ((ℝ × ℝ) × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
        let profile (q : (ℝ × ℝ) × ℝ × Space) :=
          S.physicalPotential P A M ε (radialCut ε)
            (inwardRadialPotential α L v) (q.2.1, J • q.2.2, q.1)
        ContDiff ℝ trialBaseBallOrder V ∧ EqOn V profile slab ∧
        (∀ j ≤ trialBaseBallOrder,
          EqOn (iteratedFDeriv ℝ j V) (iteratedFDerivWithin ℝ j profile slab) slab) ∧
        (∀ t x θ₂, Periodic (fun θ₁ ↦ V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
        (∀ t x θ₁, Periodic (fun θ₂ ↦ V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
        ∀ Ω, ContDiff ℝ trialBaseBallOrder (inwardPhaseGraph Ω ε V) ∧
          ∀ j ≤ trialBaseBallOrder, ∀ q,
            iteratedFDeriv ℝ j (inwardPhaseGraph Ω ε V) q =
              (iteratedFDeriv ℝ j V (inwardPhaseMap Ω ε q)).compContinuousLinearMap
                (fun _ ↦ inwardPhaseMap Ω ε) := by
  obtain ⟨aStar, _, ε₀, hε₀, _, _, _, exponent, P, _, S, v, hscale, _, _, η, hη, hV⟩ :=
    exists_uniform_inward_singleton_histories_physical_extension hN hΛ M hd
  let ε := min ε₀ (min η εmax) / 2
  have hε : 0 < ε := half_pos (lt_min hε₀ (lt_min hη hεmax))
  have hε' : ε < min ε₀ (min η εmax) := half_lt_self (lt_min hε₀ (lt_min hη hεmax))
  let u : Ioo (0 : ℝ) ε₀ := ⟨ε, hε, hε'.trans_le (min_le_left _ _)⟩
  have huη : (u : ℝ) < η := hε'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have humax : (u : ℝ) < εmax := hε'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨V, hVreg, he, hjet, hp₁, hp₂, _, _, _⟩ := hV u huη M le_rfl
  have hVreg' : ContDiff ℝ trialBaseBallOrder V := hVreg.of_le (by simp)
  refine ⟨aStar, u, exponent u, v u, hε, humax, (hscale u).1, (hscale u).2.1,
    P u, S u M, V, hVreg', he, fun j _ ↦ hjet j, hp₁, hp₂, fun Ω ↦ ?_⟩
  have heq : inwardPhaseGraph Ω (u : ℝ) V = V ∘ (inwardPhaseMap Ω (u : ℝ)) := by
    funext q
    simp only [inwardPhaseGraph, comp_apply, inwardPhaseMap_apply]
  rw [heq]
  exact ⟨hVreg'.comp (inwardPhaseMap Ω (u : ℝ)).contDiff, fun j hj q ↦
    (inwardPhaseMap Ω (u : ℝ)).iteratedFDeriv_comp_right hVreg' q (Nat.cast_le.mpr hj)⟩

end NLW
