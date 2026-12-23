module

public import NLW.Radial.WavePacketActualShell

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive relation and the load in a chart

Lemma 5.5, step 4 of the proof: the pairing identity needs no condition on the primitive `F` outside
the support of the multipliers. For the pullbacks `f, u` of a field `F` and of `U = ∂ₓ F`, with a
cutoff which is one near the support of `c`, the relation `∂ₓ f = u` and its image under the chart
operator hold on the support of `c`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j

/-- A smooth compactly supported real function as a complex Schwartz function. -/
theorem exists_wavePacket_schwartz {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : ∃ f : S, ∀ y, f y = (φ y : ℂ) :=
  ⟨(hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ),
    fun _ => rfl⟩

private theorem momentum_eventuallyEq_zero (w : Space) {g : S} {y : Space} (hg : g =ᶠ[𝓝 y] 0) :
    (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol w) g : Space → ℂ) =ᶠ[𝓝 y] 0 := by
  filter_upwards [eventually_eventually_nhds.2 hg] with z hz
  rw [wavePacket_momentum_apply, Filter.EventuallyEq.fderiv_eq hz]
  simp

/-- The chart operator is local. -/
theorem wavePacketLaplacian_eq_zero {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R) {g : S} {y : Space}
    (hg : g =ᶠ[𝓝 y] 0) : wavePacketLaplacian R d g y = 0 := by
  have hY (j : Fin 2) {g : S} (hg : g =ᶠ[𝓝 y] 0) : (wavePacketY j g : Space → ℂ) =ᶠ[𝓝 y] 0 :=
    momentum_eventuallyEq_zero _ hg
  have hYY (i j : Fin 2) : wavePacketY i (wavePacketY j g) y = 0 :=
    (hY i (hY j hg)).self_of_nhds
  have hW (t : ChartMetricTerm) : wavePacketWord t g y = 0 := by
    cases t with
    | second i j =>
      change -(wavePacketY i (wavePacketY j g) y) = 0
      rw [hYY, neg_zero]
    | first i =>
      change Complex.I * wavePacketY i g y = 0
      rw [(hY i hg).self_of_nhds, Pi.zero_apply, mul_zero]
    | zeroth => exact hg.self_of_nhds
  have hK : wavePacketK g y = 0 := by
    change wavePacketY 0 (wavePacketY 0 g) y + wavePacketY 1 (wavePacketY 1 g) y = 0
    rw [hYY, hYY, add_zero]
  have hE : wavePacketMetric wavePacketAngular R d g y = 0 := by
    rw [wavePacketMetric, LinearMap.sum_apply, sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    change CM (liftedWaveMetricCoefficient wavePacketAngular R d (wavePacketTerm t))
      (wavePacketWord (wavePacketTerm t) g) y = 0
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_liftedWaveMetricCoefficient
      wavePacketAngular norm_wavePacketAngular_le hd hR _), hW, smul_zero]
  change wavePacketK g y + wavePacketMetric wavePacketAngular R d g y = 0
  rw [hK, hE, add_zero]

variable {p : UnitSphere} {R : ℝ}

/-- The pullback satisfies the primitive relation where the cutoff is one. -/
theorem wavePacketX_pullback {b : Space → ℝ} {F U : ℝ × Space → ℝ}
    (hF : ContDiff ℝ ∞ (wavePacketPullback p R b F))
    (hU : ∀ x y, HasDerivAt (fun s => F (s, y)) (U (x, y)) x) {f u : S}
    (hf : ∀ y, f y = (wavePacketPullback p R b F y : ℂ))
    (hu : ∀ y, u y = (wavePacketPullback p R b U y : ℂ)) {y : Space} (hy : b =ᶠ[𝓝 y] 1) :
    (wavePacketX f + Complex.I • u) y = 0 := by
  let φ := wavePacketPullback p R b F
  have hline : HasDerivAt (fun s : ℝ => y + s • b[0]) (b[0]) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b[0])).const_add y
  have hcoord (s : ℝ) : (y + s • b[0]) 0 = y 0 + s ∧ (y + s • b[0]) 1 = y 1 ∧
      (y + s • b[0]) 2 = y 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, b (y + s • b[0]) = 1 := by
    have h := hline.continuousAt.tendsto
    rw [zero_smul, add_zero] at h
    exact h.eventually hy
  have hφ : (fun s : ℝ => φ (y + s • b[0])) =ᶠ[𝓝 0] fun s =>
      wavePacketHalfDensity R y * F (y 0 + s, wavePacketDirection p R y) := by
    filter_upwards [hnear] with s hs
    obtain ⟨h₀, h₁, h₂⟩ := hcoord s
    have hA : wavePacketAngular (y + s • b[0]) = wavePacketAngular y := by
      rw [wavePacketAngular_eq, wavePacketAngular_eq, h₁, h₂]
    change b _ * (wavePacketHalfDensity R _ * F (_, wavePacketDirection p R _)) = _
    rw [hs, one_mul, wavePacketHalfDensity, hA, wavePacketDirection, h₀, h₁, h₂]
    rfl
  have hd₁ : HasDerivAt (fun s : ℝ => φ (y + s • b[0])) (fderiv ℝ φ y (b[0])) 0 := by
    have h := (hF.differentiable (by simp) (y + (0 : ℝ) • b[0])).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hline
    rwa [zero_smul, add_zero] at h
  have hd₂ : HasDerivAt (fun s : ℝ => wavePacketHalfDensity R y *
      F (y 0 + s, wavePacketDirection p R y))
      (wavePacketHalfDensity R y * U (y 0, wavePacketDirection p R y)) 0 := by
    have h := (hU (y 0 + 0) (wavePacketDirection p R y)).comp_const_add (y 0) 0
    rw [add_zero] at h
    exact h.const_mul _
  have hval : fderiv ℝ φ y (b[0]) = wavePacketPullback p R b U y := by
    rw [hd₁.unique (hd₂.congr_of_eventuallyEq hφ), wavePacketPullback, hy.self_of_nhds,
      Pi.one_apply, one_mul]
  have hfφ : (f : Space → ℂ) = Complex.ofRealCLM ∘ φ := funext hf
  change SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol (b[0])) f y + Complex.I * u y = 0
  rw [wavePacket_momentum_apply, hfφ, (Complex.ofRealCLM.hasFDerivAt.comp y
    (hF.differentiable (by simp) y).hasFDerivAt).fderiv, hu y, ← hval]
  simp
  ring

/-- The chart form of the primitive relation: it holds on the support of `c`. -/
theorem wavePacketLaplacian_cut_eq_zero {d : ℝ} (hd : 1 ≤ d) (hdR : 12 * d ≤ R)
    {c b : Space → ℝ} (hc : (fun y => (c y : ℂ)).HasTemperateGrowth)
    (hb : ∀ y ∈ tsupport c, b =ᶠ[𝓝 y] 1) {F U : ℝ × Space → ℝ}
    (hF : ContDiff ℝ ∞ (wavePacketPullback p R b F))
    (hU : ∀ x y, HasDerivAt (fun s => F (s, y)) (U (x, y)) x) {f u : S}
    (hf : ∀ y, f y = (wavePacketPullback p R b F y : ℂ))
    (hu : ∀ y, u y = (wavePacketPullback p R b U y : ℂ)) :
    CM (fun y => (c y : ℂ)) (wavePacketLaplacian R d (wavePacketX f + Complex.I • u)) = 0 := by
  ext y
  rw [SchwartzMap.smulLeftCLM_apply_apply hc]
  by_cases hy : y ∈ tsupport c
  · rw [wavePacketLaplacian_eq_zero hd hdR, smul_zero]
    · rfl
    · filter_upwards [eventually_eventually_nhds.2 (hb y hy)] with z hz
      exact wavePacketX_pullback hF hU hf hu hz
  · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_smul]
    rfl

end NLW
