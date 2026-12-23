module

public import NLW.Radial.WavePacketActualFamily

import all NLW.Radial.JoinedSphericalCore
import all NLW.Angular.WaveMetricCommutator
import all NLW.Radial.JoinedWavePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounded operator of one localized harmonic

Lemma 5.5, (5.31). The operator `Dₓ (c M c) Dₓ` of one harmonic, where `Dₓ = -i ∂ₓ` (that is, `-∂ₓ
(c M c) ∂ₓ`), extends to a bounded operator on `L²` under the hypotheses of
`exists_wavePacketHarmonicOp`. Its adjoint is the operator of the opposite harmonic under the
hypotheses of `inner_wavePacketHarmonicOp`, and it reads its input only on the support of the cutoff
`c` under the hypotheses of `wavePacketHarmonicOp_eq_zero_of_ae`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "p" => schwartzWaveSeminorm
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j
local notation "m[" v "]" => waveMomentumSymbol v

/-- The Schwartz functions are dense in `L²` of the chart. -/
theorem denseRange_shellWaveEmbedding : DenseRange (e : S → L²) :=
  SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) («p» := 2)
    (μ := (volume : Measure Space)) ENNReal.ofNat_ne_top

/-- The order zero norm is the `L²` norm. -/
theorem wavePacket_seminorm_zero (v : S) : p 0 v = ‖e v‖ := schwartzWaveSeminorm_zero v

/-- The order zero multiplication gains of a chart cutoff. -/
theorem waveGainOn_wavePacketCutoff {c : Space → ℂ} (hc : c.HasTemperateGrowth) {G : ℝ}
    (h : ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j c y‖ ≤ G) :
    WaveGainOn (-3) 3 0 (27 * G) (CM c).toLinearMap := by
  have h := waveGainOn_smulLeftCLM_of_iteratedFDeriv_le 3 hc h
  norm_num at h
  exact h

/-- Lemma 5.5, (5.31): the localized operator `Dₓ (c M c) Dₓ` of one harmonic, with `Dₓ = -i ∂ₓ`
(that is, `-∂ₓ (c M c) ∂ₓ`), is bounded on `L²`, with a constant linear in that of its middle
multiplier. -/
theorem exists_wavePacketHarmonicOp {M : End} {b : ℝ} (hM : WavePacketMiddleGains M b)
    {c : Space → ℂ} (hc : c.HasTemperateGrowth) {G : ℝ}
    (h : ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j c y‖ ≤ G) :
    ∃ T : Op, ‖T‖ ≤ (2 * Real.pi) ^ 2 * 27 ^ 2 * G ^ 2 * b ∧ ∀ z : S,
      T (e z) = e ((wavePacketX * ((CM c).toLinearMap * M * (CM c).toLinearMap) * wavePacketX) z) := by
  have hG : 0 ≤ G := (norm_nonneg _).trans (h 0 (by norm_num) 0)
  have hC := waveGainOn_wavePacketCutoff hc h
  have h₁ : WaveGainAt (-1) 2 (27 * G * b * (27 * G))
      ((CM c).toLinearMap * M * (CM c).toLinearMap) := by
    have h₂ : WaveGainAt (-1) (0 + 2) (27 * G * b) ((CM c).toLinearMap * M) :=
      WaveGainAt.comp (s := -1) (g := 0) (h := 2) (hC _ (by norm_num) (by norm_num))
        (hM.gain _ (by norm_num) (by norm_num)) (by positivity)
    rw [zero_add] at h₂
    exact h₂.comp_zero (hC _ (by norm_num) (by norm_num)) (mul_nonneg (by positivity) hM.nonneg)
  obtain ⟨T, hT, hTe⟩ := exists_waveMomentumSandwich_extension_at (b[0])
    (mul_nonneg (mul_nonneg (by positivity) hM.nonneg) (by positivity)) h₁
  refine ⟨T, hT.trans_eq ?_, hTe⟩
  rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0]
  ring

/-- Lemma 5.5, (5.31): bounded extensions of adjoint middle multipliers are adjoint. -/
theorem inner_wavePacketHarmonicOp {M M' : End} {c : Space → ℂ} (hc : c.HasTemperateGrowth)
    (hcr : ∀ y, conj (c y) = c y) (hM : ∀ u v, ⟪e (M u), e v⟫_ℂ = ⟪e u, e (M' v)⟫_ℂ)
    {T T' : Op}
    (hT : ∀ z : S, T (e z) = e ((wavePacketX * ((CM c).toLinearMap * M * (CM c).toLinearMap) *
      wavePacketX) z))
    (hT' : ∀ z : S, T' (e z) = e ((wavePacketX * ((CM c).toLinearMap * M' * (CM c).toLinearMap) *
      wavePacketX) z)) (u v : L²) : ⟪T u, v⟫_ℂ = ⟪u, T' v⟫_ℂ := by
  have hd := denseRange_shellWaveEmbedding
  refine hd.induction_on u (isClosed_eq (T.continuous.inner continuous_const)
    (continuous_id.inner continuous_const)) (fun x => ?_)
  refine hd.induction_on v (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner T'.continuous)) (fun y => ?_)
  rw [hT, hT']
  change ⟪e (wavePacketX (CM c (M (CM c (wavePacketX x))))), e y⟫_ℂ =
    ⟪e x, e (wavePacketX (CM c (M' (CM c (wavePacketX y)))))⟫_ℂ
  rw [inner_wavePacketX, inner_wavePacket_mul hc hcr, hM, inner_wavePacket_mul hc hcr,
    inner_wavePacketX]

/-- The radial momentum of a function carrying the cutoff vanishes off its support. -/
theorem wavePacketX_cutoff_apply_eq_zero {c : Space → ℂ} (hc : c.HasTemperateGrowth) (z : S)
    {y : Space} (hy : y ∉ tsupport c) : wavePacketX (CM c z) y = 0 := by
  change FM (m[b[0]]) (CM c z) y = 0
  have h : (CM c z : Space → ℂ) =ᶠ[𝓝 y] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
    rw [SchwartzMap.smulLeftCLM_apply_apply hc, hx]
    simp
  rw [wavePacket_momentum_apply, h.fderiv_eq]
  simp

/-- Lemma 5.5: the operator of a harmonic reads its input only on the support of the chart cutoff.
-/
theorem wavePacketHarmonicOp_eq_zero_of_ae {M M' : End} {c : Space → ℂ}
    (hc : c.HasTemperateGrowth) (hcr : ∀ y, conj (c y) = c y)
    (hM : ∀ u v, ⟪e (M u), e v⟫_ℂ = ⟪e u, e (M' v)⟫_ℂ) {T T' : Op}
    (hT : ∀ z : S, T (e z) = e ((wavePacketX * ((CM c).toLinearMap * M * (CM c).toLinearMap) *
      wavePacketX) z))
    (hT' : ∀ z : S, T' (e z) = e ((wavePacketX * ((CM c).toLinearMap * M' * (CM c).toLinearMap) *
      wavePacketX) z)) {w : L²} (hw : ∀ᵐ y, y ∈ tsupport c → w y = 0) : T w = 0 := by
  have h : ∀ v : L², ⟪T w, v⟫_ℂ = 0 := by
    intro v
    refine denseRange_shellWaveEmbedding.induction_on v
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) (fun z => ?_)
    rw [inner_wavePacketHarmonicOp hc hcr hM hT hT', hT', L2.inner_def]
    apply integral_eq_zero_of_ae
    let q : S := M' (CM c (wavePacketX z))
    filter_upwards [hw, (wavePacketX (CM c q)).coeFn_toLp
      (by norm_num : (2 : ENNReal) ≠ 0) volume] with y hy hq
    change ⟪w y, (e (wavePacketX (CM c q)) : L²) y⟫_ℂ = 0
    rw [show (e (wavePacketX (CM c q)) : L²) y = wavePacketX (CM c q) y from hq]
    by_cases hyc : y ∈ tsupport c
    · rw [hy hyc, inner_zero_left]
    · rw [wavePacketX_cutoff_apply_eq_zero hc q hyc, inner_zero_right]
  exact inner_self_eq_zero.mp (h (T w))

end NLW
