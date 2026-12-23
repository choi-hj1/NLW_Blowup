module

public import NLW.Radial.WavePacketActualChart
public import NLW.Radial.WavePacketActualOrbit
public import NLW.Radial.WavePacketActualShell

import all NLW.Radial.JoinedWavePremise
import NLW.Scalar.CurrentDomination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fields along the torus flow and their pullbacks

Lemma 5.5. A field `F` on the phase torus, the radial line and the sphere, with `U = ∂ₓ F` and `V`
the derivative of `U` along the flow of the phase torus. The pullback of `U` to a chart, cut off to
a compact set, is a continuously differentiable orbit in `L²` with derivative the pullback of `V`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- Lemma 5.5: a localized wave test of one chart. The phase family `A` is bounded by `CA`,
symmetric, reads its input on the support of `c`, and has the derivative `D'` along the torus flow.
The pairing with the wave load satisfies the wave test with defect `κ`. -/
structure IsWavePacketTest (N : ℕ) (Λ σ : ℝ) (a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ)
    (R₀ d : ℝ) (c : Space → ℝ) (CA κ : ℝ) (A D' : C(OuterTorus, Op)) : Prop where
  norm_le : ∀ θ, ‖A θ‖ ≤ CA
  flow : ∀ θ, HasDerivAt (fun t => A (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t))
    (D' θ) 0
  symm : ∀ θ u v, ⟪A θ u, v⟫_ℂ = ⟪u, A θ v⟫_ℂ
  reads : ∀ θ (w : L²), (∀ᵐ y, y ∈ tsupport c → w y = 0) → A θ w = 0
  form : ∀ θ (f u : S), CM (fun y => (c y : ℂ)) (wavePacketLaplacian R₀ d
      (wavePacketX f + Complex.I • u)) = 0 →
    |2 * (⟪e (-(1 / 4 : ℂ) • wavePacketLaplacian R₀ d f), A θ (e u)⟫_ℂ).re -
        (⟪e u, D' θ (e u)⟫_ℂ).re +
        2 * σ * ∫ y, (wavePacketWave N Λ a θ y).re * ‖u y‖ ^ 2| ≤ κ * ‖e u‖ ^ 2

/-- A field on the phase torus, the line and the ambient space of the sphere, with
`U = ∂ₓ F` and `V` the derivative of `U` along the flow with velocity `Ω`. -/
structure IsWavePacketField (Ω : ℝ × ℝ) (F U V : OuterTorus → ℝ × Space → ℝ) : Prop where
  smooth : ∀ θ, ContDiff ℝ ∞ (F θ)
  smooth_radial : ∀ θ, ContDiff ℝ ∞ (U θ)
  continuous_radial : Continuous (Function.uncurry U)
  continuous_flow : Continuous (Function.uncurry V)
  radial : ∀ θ x y, HasDerivAt (fun s => F θ (s, y)) (U θ (x, y)) x
  flow : ∀ θ z, HasDerivAt (fun t => U (θ + outerPhaseShift Ω t) z) (V θ z) 0

/-- The amplitudes of one chart have a jointly continuous wave. -/
theorem IsWavePacketAmplitude.continuous_wave {N : ℕ} {Λ D cW η : ℝ}
    {a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ}
    (h : IsWavePacketAmplitude N Λ D cW η a) :
    Continuous fun q : OuterTorus × Space => wavePacketWave N Λ a q.1 q.2 := by
  refine continuous_finsetSum _ fun i _ => ?_
  have hD := h.nonneg i
  refine continuous_tsum (u := fun l : {l : ℤ // l ≠ 0} =>
    |angularRadial N Λ i| * D / (1 + |(l.1 : ℝ)|) ^ 8) (fun l => ?_)
    (summable_wavePacket_harmonic (by norm_num) _) fun l q => ?_
  · have hphase : Continuous (l2ModulationPhase (wavePacketFrequency N Λ i l.1)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((innerSL ℝ (wavePacketFrequency N Λ i l.1)).continuous.const_smul (2 * Real.pi))).mul
          continuous_const)
    exact (continuous_const.mul (((ballTimeCharacter _).continuous.comp continuous_fst).mul
      ((h.smooth i l).continuous.comp continuous_snd))).mul (hphase.comp continuous_snd)
  · have hω : 0 < 1 + |(l.1 : ℝ)| := by positivity
    rw [norm_mul, norm_l2ModulationPhase, mul_one, norm_mul, norm_wavePacketTwist]
    refine (mul_le_mul (norm_waveShiftRadialFactor_le _ l.1) (h.size i l q.2) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp

section Pullback

variable {p : UnitSphere} {R : ℝ} {b : Space → ℝ}

/-- The pullback of a jointly continuous family is jointly continuous. -/
theorem continuous_wavePacketPullback {Θ : Type*} [TopologicalSpace Θ] (hb : Continuous b)
    (hs : ∀ v ∈ tsupport b, ‖wavePacketAngular v‖ < R) {Φ : Θ → ℝ × Space → ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) :
    Continuous fun q : Θ × Space => wavePacketPullback p R b (Φ q.1) q.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : ‖wavePacketAngular q.2‖ < R
  · have h₀ : ContinuousAt (fun q : Θ × Space => q.2) q := continuousAt_snd
    have hx : ContinuousAt (fun q : Θ × Space => q.2 0) q :=
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.continuousAt.comp h₀
    have hd : ContinuousAt (fun q : Θ × Space => wavePacketDirection p R q.2) q :=
      ContinuousAt.comp (f := fun q : Θ × Space => q.2)
        (contDiffAt_wavePacketDirection hq).continuousAt h₀
    have hw : ContinuousAt (fun q : Θ × Space => wavePacketHalfDensity R q.2) q :=
      ContinuousAt.comp (f := fun q : Θ × Space => q.2)
        (contDiffAt_wavePacketHalfDensity hq).continuousAt h₀
    exact (hb.continuousAt.comp h₀).mul (hw.mul (hΦ.continuousAt.comp
      (continuousAt_fst.prodMk (hx.prodMk hd))))
  · have hz : ∀ᶠ q' : Θ × Space in 𝓝 q, wavePacketPullback p R b (Φ q'.1) q'.2 = 0 := by
      have hopen := (isClosed_tsupport b).isOpen_compl.preimage (continuous_snd (X := Θ))
      filter_upwards [hopen.mem_nhds (show q.2 ∉ tsupport b from fun h => hq (hs _ h))] with q' hq'
      rw [wavePacketPullback, image_eq_zero_of_notMem_tsupport hq', zero_mul]
    exact continuousAt_const.congr (hz.mono fun _ h => h.symm)

theorem wavePacketPullback_eq_zero {Φ : ℝ × Space → ℝ} {v : Space} (hv : v ∉ tsupport b) :
    wavePacketPullback p R b Φ v = 0 := by
  rw [wavePacketPullback, image_eq_zero_of_notMem_tsupport hv, zero_mul]

/-- The pullback of a slice of a continuous family as an element of `L²`. -/
theorem exists_wavePacketPullback_lp (hb : Continuous b) (hbc : HasCompactSupport b)
    (hs : ∀ v ∈ tsupport b, ‖wavePacketAngular v‖ < R) {Φ : ℝ × Space → ℝ} (hΦ : Continuous Φ) :
    ∃ u : L², u =ᵐ[volume] fun v => (wavePacketPullback p R b Φ v : ℂ) := by
  have hc : Continuous fun v => (wavePacketPullback p R b Φ v : ℂ) := by
    have h := continuous_wavePacketPullback (p := p) (Θ := Unit) (Φ := fun _ => Φ) hb hs
      (hΦ.comp continuous_snd)
    exact Complex.continuous_ofReal.comp (h.comp (Continuous.prodMk_right ()))
  have hm := hc.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure Space))
    ((hasCompactSupport_wavePacketPullback hbc Φ).comp_left Complex.ofReal_zero)
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

private theorem phaseShift_add (Ω : ℝ × ℝ) (θ : OuterTorus) (s t : ℝ) :
    θ + outerPhaseShift Ω s + outerPhaseShift Ω t = θ + outerPhaseShift Ω (s + t) := by
  simp only [outerPhaseShift, mul_add, AddCircle.coe_add, add_assoc, Prod.mk_add_mk]

private theorem phaseShift_zero (Ω : ℝ × ℝ) (θ : OuterTorus) : θ + outerPhaseShift Ω 0 = θ := by
  simp [outerPhaseShift, Prod.mk_zero_zero]

/-- The derivative along the flow at every time. -/
theorem IsWavePacketField.flow_at {Ω : ℝ × ℝ} {F U V : OuterTorus → ℝ × Space → ℝ}
    (h : IsWavePacketField Ω F U V) (θ : OuterTorus) (z : ℝ × Space) (t : ℝ) :
    HasDerivAt (fun s => U (θ + outerPhaseShift Ω s) z) (V (θ + outerPhaseShift Ω t) z) t := by
  have h₀ := h.flow (θ + outerPhaseShift Ω t) z
  have h₁ := HasDerivAt.comp_sub_const (f := fun s => U (θ + outerPhaseShift Ω t +
    outerPhaseShift Ω s) z) t t (by rwa [sub_self])
  refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change _ = U (θ + outerPhaseShift Ω t + outerPhaseShift Ω (s - t)) z
  rw [phaseShift_add, add_sub_cancel]

private theorem continuous_shift (Ω : ℝ × ℝ) (θ : OuterTorus) :
    Continuous fun t => θ + outerPhaseShift Ω t :=
  continuous_const.add (((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)))

/-- The pullback of `U` is differentiable in `L²` along the flow. -/
theorem IsWavePacketField.hasDerivAt_pullback {Ω : ℝ × ℝ} {F U V : OuterTorus → ℝ × Space → ℝ}
    (h : IsWavePacketField Ω F U V) (hb : Continuous b) (hbc : HasCompactSupport b)
    (hs : ∀ v ∈ tsupport b, ‖wavePacketAngular v‖ < R) {u v : OuterTorus → L²}
    (hu : ∀ θ, u θ =ᵐ[volume] fun y => (wavePacketPullback p R b (U θ) y : ℂ))
    (hv : ∀ θ, v θ =ᵐ[volume] fun y => (wavePacketPullback p R b (V θ) y : ℂ)) (θ : OuterTorus) :
    HasDerivAt (fun t => u (θ + outerPhaseShift Ω t)) (v θ) 0 := by
  refine hasDerivAt_wavePacket_lp (K := tsupport b) hbc
    (F := fun t y => (wavePacketPullback p R b (U (θ + outerPhaseShift Ω t)) y : ℂ))
    (F' := fun t y => (wavePacketPullback p R b (V (θ + outerPhaseShift Ω t)) y : ℂ))
    ?_ (fun t y => ?_) (fun t y hy => ?_) (fun t => hu _) ?_
  · exact Complex.continuous_ofReal.comp ((continuous_wavePacketPullback hb hs h.continuous_flow).comp
      ((continuous_shift Ω θ).prodMap continuous_id))
  · exact (((h.flow_at θ _ t).const_mul _).const_mul _).ofReal_comp
  · rw [wavePacketPullback_eq_zero hy, Complex.ofReal_zero]
  · rw [phaseShift_zero]
    exact hv θ

/-- The pullbacks of a continuous family are continuous in `L²`. -/
theorem continuous_wavePacketPullback_lp (hb : Continuous b) (hbc : HasCompactSupport b)
    (hs : ∀ v ∈ tsupport b, ‖wavePacketAngular v‖ < R) {U : OuterTorus → ℝ × Space → ℝ}
    (hU : Continuous (Function.uncurry U)) {u : OuterTorus → L²}
    (hu : ∀ θ, u θ =ᵐ[volume] fun y => (wavePacketPullback p R b (U θ) y : ℂ)) : Continuous u :=
  continuous_wavePacket_lp (K := tsupport b) hbc
    (F := fun θ y => (wavePacketPullback p R b (U θ) y : ℂ))
    (Complex.continuous_ofReal.comp (continuous_wavePacketPullback hb hs hU))
    (fun θ y hy => by rw [wavePacketPullback_eq_zero hy, Complex.ofReal_zero]) hu

end Pullback

/-- A cutoff which is one near the support of `c`, supported in a given open set. -/
theorem exists_wavePacket_enlarged {c : Space → ℝ} (hc : HasCompactSupport c) {W : Set Space}
    (hW : IsOpen W) (hcW : tsupport c ⊆ W) :
    ∃ b : Space → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ W ∧
      (∀ y, |b y| ≤ 1) ∧ ∀ y ∈ tsupport c, b =ᶠ[𝓝 y] 1 := by
  obtain ⟨V, hV, hcV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hc hW hcW
  obtain ⟨b, hb, hbc, hbs, hb₁, hbo⟩ := exists_contDiff_cutoff_of_isCompact_subset hVc hW hVW
  exact ⟨b, hb, hbc, hbs, fun y => abs_le.2 ⟨by linarith only [(hb₁ y).1], (hb₁ y).2⟩,
    fun y hy => eventually_of_mem (hV.mem_nhds (hcV hy)) fun z hz => hbo (subset_closure hz)⟩

end NLW
