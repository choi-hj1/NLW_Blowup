module

public import NLW.Acoustic.GraphTrialConstruction
public import NLW.Scalar.TrialBallReflection

import NLW.Acoustic.GraphAxisSeries
import NLW.Oscillator.TrialResidualJetBudget
import Mathlib.Tactic.NormNum

/-! # Regular graph trials from coefficients on a closed ball

Finite radial reflection supplies the ambient coefficients for convolution.
The regularity orders reflect the backward recursion and the phase inverse loss.
-/

public section

namespace NLW

open ContinuousLinearMap Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

/-- Input order of the wave coefficient at degree `i` in the backward recursion. -/
@[expose] def trialWaveBallOrder (i : ℕ) : ℕ := 2060 + 70 * (200 - i)

/-- Output order of the phase correction at degree `i` after the inverse at
wave degree `i + 1` has used sixty derivatives. -/
@[expose] def trialPhaseBallOrder (i : ℕ) : ℕ := trialWaveBallOrder (i + 1) - 60

/-- The terminal order gives 2060 wave derivatives and 2000 phase derivatives.
The backward gaps cover the derivatives used by the earlier terms in a source. -/
theorem trial_ball_order_budget {i : ℕ} (hi : i ≤ 200) :
    2060 ≤ trialWaveBallOrder i ∧ 2000 ≤ trialPhaseBallOrder i ∧
    (∀ j < i, trialWaveBallOrder i + 2 ≤ trialWaveBallOrder j) ∧
    (∀ j < i - 1, trialWaveBallOrder i + 3 ≤ trialPhaseBallOrder j) := by
  obtain ⟨hV, hf⟩ := TrialFormalData.trial_residual_order_gaps 200 2060 i hi
  exact ⟨by unfold trialWaveBallOrder; omega,
    by unfold trialPhaseBallOrder trialWaveBallOrder; omega, hV, hf⟩

section Extension

variable {A Y G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [ProperSpace Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Extend in the spatial variable and express the result in the ambient
linear coordinates used by the convolution. -/
@[expose]
noncomputable def trialBallCoefficientExtension (e : G ≃L[ℝ] A × Y)
    (k : ℕ) (R : ℝ) (f : A × Y → ℝ) : G → ℝ :=
  trialBallReflection k R (R / (2 * ((k : ℝ) + 1))) f ∘ e

omit [ProperSpace Y] in
private theorem trialBallCoefficientExtension_pullback (e : G ≃L[ℝ] A × Y)
    (k : ℕ) (R : ℝ) (f : A × Y → ℝ) :
    trialBallCoefficientExtension e k R f ∘ e.symm =
      trialBallReflection k R (R / (2 * ((k : ℝ) + 1))) f := by
  ext x
  simp only [trialBallCoefficientExtension, comp_apply, e.apply_symm_apply]

/-- Reflection agrees with the ball data, preserves each prescribed parameter
period, and propagates each finite input jet bound to the ambient space.
The pulled-back jets agree with the closed-ball jets up to the sphere and with
the ordinary derivatives of the input on every smaller open ball. -/
theorem trialBallCoefficientExtension_jets (e : G ≃L[ℝ] A × Y)
    {k : ℕ} {R : ℝ} (hR : 0 < R) {f : A × Y → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ k f (trialBallDomain A R))
    (hjet : ∀ j ≤ k, ∀ x ∈ trialBallDomain A R,
      ‖iteratedFDerivWithin ℝ j f (trialBallDomain A R) x‖ ≤ B)
    {periods : Set A}
    (hperiod : ∀ a ∈ periods, ∀ y ∈ closedBall (0 : Y) R, Periodic (fun b ↦ f (b, y)) a) :
    let F := trialBallCoefficientExtension e k R f
    ContDiff ℝ k F ∧
    (∀ j ≤ k, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ C) ∧
    EqOn (F ∘ e.symm) f (trialBallDomain A R) ∧
    (∀ a ∈ periods, Periodic F (e.symm (a, 0))) ∧
    (∀ j ≤ k, ∀ x ∈ trialBallDomain A R,
      iteratedFDeriv ℝ j (F ∘ e.symm) x =
        iteratedFDerivWithin ℝ j f (trialBallDomain A R) x) ∧
    (∀ r ≤ R, ∀ j ≤ k, ∀ x : A × Y, x.2 ∈ ball (0 : Y) r →
      iteratedFDeriv ℝ j (F ∘ e.symm) x = iteratedFDeriv ℝ j f x) := by
  let r := R / (2 * ((k : ℝ) + 1))
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hr : 0 < r := div_pos hR (mul_pos (by norm_num) hk)
  have hcollar : ((k : ℝ) + 1) * r ≤ R / 2 := by
    dsimp only [r]
    rw [← mul_div_assoc, mul_comm (2 : ℝ), mul_div_mul_left _ _ hk.ne']
  have hreg := contDiff_trialBallReflection hR hr hcollar hf
  have heq := eqOn_trialBallReflection k R r f
  have hpull := trialBallCoefficientExtension_pullback e k R f
  dsimp only
  refine ⟨hreg.comp e.contDiff, ?_, hpull ▸ heq, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨C, _, hC⟩ := exists_norm_iteratedFDeriv_trialBallReflection_le
      (P := A) (Y := Y) (F := ℝ) hj hR hr hcollar
    refine ⟨C * B * ‖(e : G →L[ℝ] A × Y)‖ ^ j, fun x ↦ ?_⟩
    change ‖iteratedFDeriv ℝ j (trialBallReflection k R r f ∘ (e : G →L[ℝ] A × Y)) x‖ ≤ _
    rw [(e : G →L[ℝ] A × Y).iteratedFDeriv_comp_right hreg x (Nat.cast_le.mpr hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hC f B hB hf (fun l hl ↦ hjet l (hl.trans hj)) (e x))
      (pow_nonneg (norm_nonneg (e : G →L[ℝ] A × Y)) j)
  · intro a ha x
    change trialBallReflection k R r f (e (x + e.symm (a, 0))) =
      trialBallReflection k R r f (e x)
    rw [map_add, e.apply_symm_apply]
    exact periodic_trialBallReflection_joint hR hcollar (hperiod a ha) (e x)
  · intro j hj x hx
    rw [hpull]
    exact iteratedFDeriv_trialBallReflection_eq hj hR hr hcollar hf hx
  · intro s hs j hj x hx
    rw [hpull]
    have hopen : IsOpen (univ ×ˢ ball (0 : Y) s : Set (A × Y)) :=
      isOpen_univ.prod isOpen_ball
    have hn : trialBallReflection k R r f =ᶠ[𝓝 x] f :=
      eventuallyEq_of_mem (hopen.mem_nhds ⟨mem_univ _, hx⟩) fun z hz ↦
        heq ⟨mem_univ z.1, ball_subset_closedBall ((ball_subset_ball hs) hz.2)⟩
    exact (hn.iteratedFDeriv ℝ j).self_of_nhds

end Extension

section Graph

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureTheory.MeasureSpace W] [BorelSpace W]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure W)]

local notation "ST" => ℝ × Space
local notation "GraphDomain" => E × Space
local notation "WaveDomain" => (E × ℝ) × Space

/-- Normalize the oscillator and build the smoothed regular trial from finite
coefficient data on the larger closed ball. The periodicity and finite jet
bounds for the specified reflected coefficients follow from
`trialBallCoefficientExtension_jets`. The input phase margins use only germs
on the smaller open ball. -/
theorem exists_normalized_regular_graph_trial_from_ball
    {p : ℕ} (hp : Odd p) (hp₁ : 1 < p) (rate : E)
    (eG : G ≃L[ℝ] GraphDomain) (eW : W ≃L[ℝ] WaveDomain)
    {h δ a₀ R R₁ ε w M : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hR : 1 < R) (hRR₁ : R < R₁)
    (hε : 0 < ε) (hw : 0 < w) (periods : Set E)
    (base : GraphDomain → ℝ)
    (hb : ContDiffOn ℝ (2060 : ℕ) base (trialBallDomain E R₁))
    (hbB : ∃ B ≥ 0, ∀ j ≤ 2060, ∀ x ∈ trialBallDomain E R₁,
      ‖iteratedFDerivWithin ℝ j base (trialBallDomain E R₁) x‖ ≤ B)
    (hbper : ∀ η ∈ periods, ∀ y ∈ closedBall (0 : Space) R₁,
      Periodic (fun b ↦ base (b, y)) η)
    (hbase : ∀ (η : E) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) R →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M) :
    ∃ P v : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧ v 0 = 0 ∧
      (∀ θ, HasDerivAt P (v θ) θ) ∧ (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) ∧
      Function.Even P ∧ Antiperiodic P Real.pi ∧
      IsLeast {τ : ℝ | 0 < τ ∧ Periodic P τ} (2 * Real.pi) ∧
      ∀ (corr : ℕ → GraphDomain → ℝ) (wave : ℕ → WaveDomain → ℝ),
        (∀ i ∈ Finset.Icc 2 199,
          ContDiffOn ℝ (trialPhaseBallOrder i) (corr i) (trialBallDomain E R₁)) →
        (∀ i ∈ Finset.Icc 2 199, ∃ B ≥ 0, ∀ j ≤ trialPhaseBallOrder i,
          ∀ x ∈ trialBallDomain E R₁,
            ‖iteratedFDerivWithin ℝ j (corr i) (trialBallDomain E R₁) x‖ ≤ B) →
        (∀ i ∈ Finset.Icc 2 199, ∀ η ∈ periods, ∀ y ∈ closedBall (0 : Space) R₁,
          Periodic (fun b ↦ corr i (b, y)) η) →
        (∀ i ∈ Finset.Icc 2 200,
          ContDiffOn ℝ (trialWaveBallOrder i) (wave i) (trialBallDomain (E × ℝ) R₁)) →
        (∀ i ∈ Finset.Icc 2 200, ∃ B ≥ 0, ∀ j ≤ trialWaveBallOrder i,
          ∀ x ∈ trialBallDomain (E × ℝ) R₁,
            ‖iteratedFDerivWithin ℝ j (wave i) (trialBallDomain (E × ℝ) R₁) x‖ ≤ B) →
        (∀ i ∈ Finset.Icc 2 200,
          ∀ η ∈ insert (0, 2 * Real.pi) ((fun a : E ↦ (a, (0 : ℝ))) '' periods),
            ∀ y ∈ closedBall (0 : Space) R₁, Periodic (fun b ↦ wave i (b, y)) η) →
        let b := trialBallCoefficientExtension eG 2060 R₁ base
        let c := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R₁ (corr i)
        let V := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₁ (wave i)
        EqOn (b ∘ eG.symm) base (trialBallDomain E R₁) ∧
        (∀ i ∈ Finset.Icc 2 199, EqOn (c i ∘ eG.symm) (corr i) (trialBallDomain E R₁)) ∧
        (∀ i ∈ Finset.Icc 2 200, EqOn (V i ∘ eW.symm) (wave i) (trialBallDomain (E × ℝ) R₁)) ∧
        (∀ η ∈ periods, ∀ H > 0, Periodic (trialSmoothedGraph b c H) (eG.symm (η, 0))) ∧
        (∀ η ∈ insert (0, 2 * Real.pi) ((fun a : E ↦ (a, (0 : ℝ))) '' periods),
          ∀ H > 0, Periodic (trialSmoothedWave (P ∘ fun x ↦ (eW x).1.2) V H) (eW.symm (η, 0))) ∧
        ∃ t₀ ≥ a₀, ∃ graph : RegularGraphTrial h δ t₀,
          graph.r = R ∧ graph.ε = ε / 2 ∧ graph.wMin = w / 2 ∧ graph.wMax = max w M + 1 ∧
          graph.P = P ∧ graph.τ = 2 * Real.pi ∧
          graph.ψ = (fun z : ST ↦ trialSmoothedGraph b c (acousticScale h δ z.1)
            (eG.symm (z.1 • rate, z.2))) ∧
          graph.V = (fun z : ST ↦ trialSmoothedWave (P ∘ fun x ↦ (eW x).1.2) V
            (acousticScale h δ z.1)
            (eW.symm ((z.1 • rate, 1 / (δ * acousticScale h δ z.1)), z.2))) := by
  have hR₁ : 0 < R₁ := zero_lt_one.trans (hR.trans hRR₁)
  let L : E × ST →L[ℝ] G :=
    (eG.symm : GraphDomain →L[ℝ] G).comp
      ((fst ℝ E ST).prod ((snd ℝ ℝ Space).comp (snd ℝ E ST)))
  let Q : (E × ℝ) × ST →L[ℝ] W :=
    (eW.symm : WaveDomain →L[ℝ] W).comp
      ((fst ℝ (E × ℝ) ST).prod ((snd ℝ ℝ Space).comp (snd ℝ (E × ℝ) ST)))
  let Qθ : W →L[ℝ] ℝ :=
    (snd ℝ E ℝ).comp ((fst ℝ (E × ℝ) Space).comp (eW : W →L[ℝ] WaveDomain))
  have hangle (q : (E × ℝ) × ST) : Qθ (Q q) = q.1.2 :=
    congrArg (fun x : WaveDomain ↦ x.1.2) (eW.apply_symm_apply (q.1, q.2.2))
  obtain ⟨B, hB, hbjet⟩ := hbB
  obtain ⟨hbreg, hbnd, hbeq, hbperiod, _, _⟩ :=
    trialBallCoefficientExtension_jets eG hR₁ hB hb hbjet hbper
  let b := trialBallCoefficientExtension eG 2060 R₁ base
  have hmargin (η : E) (z : ST) (hz : z ∈ Ioi a₀ ×ˢ ball (0 : Space) R) :
      (let u := gradient (fun y ↦ b (L (η, (z.1, y)))) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ b (L (η + (q.1 - z.1) • rate, q))) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ b (L (η + (q.1 - z.1) • rate, q))) z ≤ M := by
    have hvalue (a : E) {y : Space} (hy : y ∈ ball (0 : Space) R) :
        b (eG.symm (a, y)) = base (a, y) :=
      hbeq ⟨mem_univ _, ball_subset_closedBall ((ball_subset_ball hRR₁.le) hy)⟩
    have hg : (fun y ↦ b (L (η, (z.1, y)))) =ᶠ[𝓝 z.2] fun y ↦ base (η, y) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz.2) fun y hy ↦ hvalue η hy
    have hs : (fun q : ST ↦ b (L (η + (q.1 - z.1) • rate, q))) =ᶠ[𝓝 z]
        fun q ↦ base (η + (q.1 - z.1) • rate, q.2) :=
      eventuallyEq_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ z.1, hz.2⟩)
        fun q hq ↦ hvalue (η + (q.1 - z.1) • rate) hq.2
    simpa only [gradient, phaseGraphSlope, hg.fderiv_eq (𝕜 := ℝ), hs.fderiv_eq (𝕜 := ℝ)] using hbase η z hz
  obtain ⟨P, v, hP, hv, hP₀, hv₀, hP', hv', heven, hanti, hleast, htrial⟩ :=
    exists_normalized_regular_graph_trial_of_smoothed_coefficients hp hp₁ rate L Q Qθ hangle
      hh hδ hR hε hw (base := b) (hbreg.of_le (by norm_num))
      (fun j hj ↦ hbnd j (hj.trans (by decide))) hmargin
  refine ⟨P, v, hP, hv, hP₀, hv₀, hP', hv', heven, hanti, hleast, ?_⟩
  intro corr wave hc hcB hcper hV hVB hVper
  let c := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R₁ (corr i)
  let V := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₁ (wave i)
  choose Bc hBc hcjet using hcB
  choose BV hBV hVjet using hVB
  have hc_ext (i : ℕ) (hi : i ∈ Finset.Icc 2 199) :=
    trialBallCoefficientExtension_jets eG hR₁ (hBc i hi) (hc i hi) (hcjet i hi) (hcper i hi)
  have hV_ext (i : ℕ) (hi : i ∈ Finset.Icc 2 200) :=
    trialBallCoefficientExtension_jets eW hR₁ (hBV i hi) (hV i hi) (hVjet i hi) (hVper i hi)
  have hcord (i : ℕ) (hi : i ∈ Finset.Icc 2 199) : 300 ≤ trialPhaseBallOrder i :=
    (by decide : 300 ≤ 2000).trans (trial_ball_order_budget
      ((Finset.mem_Icc.mp hi).2.trans (by decide))).2.1
  have hVord (i : ℕ) (hi : i ∈ Finset.Icc 2 200) : 200 ≤ trialWaveBallOrder i :=
    (by decide : 200 ≤ 2060).trans (trial_ball_order_budget (Finset.mem_Icc.mp hi).2).1
  obtain ⟨t₀, ht₀, graph, hr, hgap, hmin, hmax, hψ, hprofile, hgraphP, hτ⟩ :=
    htrial c V
      (fun i hi ↦ (hc_ext i hi).1.of_le (Nat.cast_le.mpr (hcord i hi)))
      (fun i hi j hj ↦ (hc_ext i hi).2.1 j (hj.trans (hcord i hi)))
      (fun i hi ↦ (hV_ext i hi).1.of_le (Nat.cast_le.mpr (hVord i hi)))
      (fun i hi j hj ↦ (hV_ext i hi).2.1 j (hj.trans (hVord i hi)))
  refine ⟨hbeq, fun i hi ↦ (hc_ext i hi).2.2.1, fun i hi ↦ (hV_ext i hi).2.2.1,
    ?_, ?_, t₀, ht₀, graph, hr, hgap, hmin, hmax, hgraphP, hτ, hψ, ?_⟩
  · intro η hη H hH
    exact periodic_trialSmoothedGraph b c (hbperiod η hη)
      (fun i hi ↦ (hc_ext i hi).2.2.2.1 η hη) hH
  · intro η hη H hH
    refine periodic_trialSmoothedWave _ V ?_ (fun i hi ↦ (hV_ext i hi).2.2.2.1 η hη) hH
    intro x
    change P (eW (x + eW.symm (η, 0))).1.2 = P (eW x).1.2
    rw [map_add, eW.apply_symm_apply]
    rcases mem_insert_iff.mp hη with rfl | hη
    · exact hleast.1.2 (eW x).1.2
    · obtain ⟨a, _, rfl⟩ := hη
      change P ((eW x).1.2 + 0) = P (eW x).1.2
      rw [add_zero]
  · change graph.V = (fun z : ST ↦ trialSmoothedWave (P ∘ fun x ↦ (eW x).1.2) V
      (acousticScale h δ z.1)
      (eW.symm ((z.1 • rate, 1 / (δ * acousticScale h δ z.1)), z.2)))
    simp_rw [← acoustic_fast_phase_eq_inv_scale hδ.ne']
    exact hprofile

end Graph

end NLW
