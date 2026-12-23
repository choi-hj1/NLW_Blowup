module

public import NLW.Radial.WavePacketActualHarmonic
public import NLW.Radial.JoinedWavePairing

import all NLW.Angular.WaveMetricCommutator
import all NLW.Angular.SlowAmplitudeCancellation
import all NLW.Radial.JoinedWavePairing
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-! # One ordered cone harmonic and its Schwartz realization

Lemma 5.5, step 2 of the proof, (B.5) and (5.34). The middle multiplier of one harmonic is `-4σ((1 +
J) a E L + L a E (1 + J))`, where `L = (1 - J)/|q + ξ k/s|²` and `J` are Fourier multipliers. They
commute with the flat momenta, so the planar commutator acts on the inner multiplication by `a E`
alone. The result is exactly the Schwartz expression whose bounded extension is estimated in the
separated cone theorem.
-/

public section

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ 0
local notation "e₁" => EuclideanSpace.basisFun (Fin 3) ℝ 1
local notation "e₂" => EuclideanSpace.basisFun (Fin 3) ℝ 2
local notation "m[" v "]" => waveMomentumSymbol v

/-- The radial momentum of the chart. -/
@[expose] noncomputable def wavePacketX : End := (FM (m[e₀])).toLinearMap

/-- The flat transverse square of the chart, the sum of the squares of the two
transverse momenta. -/
@[expose] noncomputable def wavePacketK : End :=
  (FM (m[e₁])).toLinearMap * (FM (m[e₁])).toLinearMap +
    (FM (m[e₂])).toLinearMap * (FM (m[e₂])).toLinearMap

/-- Two Fourier multipliers with temperate symbols commute. -/
theorem commute_wavePacket_fourierMultiplier {f g : Space → ℂ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) :
    Commute ((FM f).toLinearMap : End) ((FM g).toLinearMap : End) := by
  ext1 u
  change FM f (FM g u) = FM g (FM f u)
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hf hg,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hg hf, mul_comm]

/-- The radial momentum commutes with every temperate multiplier. -/
theorem commute_wavePacketX {f : Space → ℂ} (hf : f.HasTemperateGrowth) :
    Commute wavePacketX ((FM f).toLinearMap : End) :=
  commute_wavePacket_fourierMultiplier (waveMomentumSymbol_hasTemperateGrowth _) hf

/-- The flat transverse square commutes with every temperate multiplier. -/
theorem commute_wavePacketK {f : Space → ℂ} (hf : f.HasTemperateGrowth) :
    Commute wavePacketK ((FM f).toLinearMap : End) := by
  have h (v : Space) := commute_wavePacket_fourierMultiplier
    (waveMomentumSymbol_hasTemperateGrowth v) hf
  exact ((h e₁).mul_left (h e₁)).add_left ((h e₂).mul_left (h e₂))

/-- The two flat momenta squares commute with the radial momentum. -/
theorem commute_wavePacketX_wavePacketK : Commute wavePacketX wavePacketK :=
  (commute_wavePacketK (waveMomentumSymbol_hasTemperateGrowth e₀)).symm

/-- The middle multiplier of one harmonic with amplitude `a`: the ordered cone
multiplier with factor `-4σ`. -/
@[expose] noncomputable def wavePacketMiddle (l : ℤ) (s k₁ k₂ σ : ℝ) (J : Space → ℝ)
    (a : Space → ℂ) : End :=
  ((-4 * σ : ℝ) : ℂ) • waveConeDirectionMultiplier s k₁ k₂ J
    (CM (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂))).toLinearMap

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem wavePacket_ordered_commutator (X K A B P : Module.End ℂ V) (c t : ℂ)
    (hXA : Commute X A) (hXB : Commute X B) (hKA : Commute K A) (hKB : Commute K B) :
    (Complex.I / 4 : ℂ) • waveSpatialDifference X (c • (B * P * A + A * P * B)) K -
        t • (X * (c • (B * P * A + A * P * B)) * X) =
      c • (B * ((Complex.I / 4 : ℂ) • waveSpatialDifference X P K - t • (X * P * X)) * A +
        A * ((Complex.I / 4 : ℂ) • waveSpatialDifference X P K - t • (X * P * X)) * B) := by
  have h (A B : Module.End ℂ V) (hXA : Commute X A) (hXB : Commute X B) (hKA : Commute K A)
      (hKB : Commute K B) :
      waveSpatialDifference X (B * P * A) K = B * waveSpatialDifference X P K * A ∧
        X * (B * P * A) * X = B * (X * P * X) * A := by
    unfold waveSpatialDifference
    refine ⟨?_, ?_⟩
    · have g₁ : X * (B * P * A) * K = B * (X * P * K) * A := by
        calc _ = (X * B) * P * (A * K) := by noncomm_ring
          _ = _ := by rw [hXB.eq, ← hKA.eq]; noncomm_ring
      have g₂ : K * (B * P * A) * X = B * (K * P * X) * A := by
        calc _ = (K * B) * P * (A * X) := by noncomm_ring
          _ = _ := by rw [hKB.eq, ← hXA.eq]; noncomm_ring
      rw [g₁, g₂]
      noncomm_ring
    · calc _ = (X * B) * P * (A * X) := by noncomm_ring
        _ = _ := by rw [hXB.eq, ← hXA.eq]; noncomm_ring
  have h₁ := h A B hXA hXB hKA hKB
  have h₂ := h B A hXB hXA hKB hKA
  have hl : waveSpatialDifference X (c • (B * P * A + A * P * B)) K =
      c • (waveSpatialDifference X (B * P * A) K + waveSpatialDifference X (A * P * B) K) := by
    unfold waveSpatialDifference
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_sub, smul_add]
    abel
  have hr : X * (c • (B * P * A + A * P * B)) * X =
      c • (X * (B * P * A) * X + X * (A * P * B) * X) := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  rw [hl, hr, h₁.1, h₁.2, h₂.1, h₂.2]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  module

end Algebra

section Realization

private theorem wavePacket_toLp_modulated (w : Space) {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {b : ℝ} (hb : ∀ y, ‖a y‖ ≤ b) (u : S) :
    modulatedCoefficientL2 w a ha.continuous.measurable hb (u.toLp 2) =
      (CM (a * l2ModulationPhase w) u).toLp 2 volume :=
  (toLp_wave_product w (hc.hasTemperateGrowth ha) hb u).symm

/-- Lemma 5.5, step 2 of the proof, (5.34): the planar commutator of the middle multiplier of one
harmonic, minus its temporal term `i l n`, is the Schwartz expression
`waveCancellationHarmonicSchwartz` of the separated cone theorem. Assumed: a smooth compactly
supported amplitude `a` with bound `b`, a cutoff `J` with `1 + J` and `(1 - J)/|·|²` temperate and
bounded. No estimate and no dispersion relation enters. -/
theorem wavePacketMiddle_commutator_toLp {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {b : ℝ} (hb : ∀ y, ‖a y‖ ≤ b) (l : ℤ) (n s k₁ k₂ σ : ℝ)
    {J : Space → ℝ} (hJt : (Complex.ofReal ∘ J).HasTemperateGrowth)
    (hLt : (waveCancellationQuotient s k₁ k₂ J).HasTemperateGrowth) {A B : ℝ}
    (hLm : Measurable (waveCancellationQuotient s k₁ k₂ J))
    (hLb : ∀ ξ, ‖waveCancellationQuotient s k₁ k₂ J ξ‖ ≤ A)
    (hMm : Measurable (fun ξ : Space => 1 + (J ξ : ℂ))) (hMb : ∀ ξ, ‖(1 + (J ξ : ℂ))‖ ≤ B) (u : S) :
    (((Complex.I / 4 : ℂ) • waveSpatialDifference wavePacketX (wavePacketMiddle l s k₁ k₂ σ J a)
        wavePacketK - (Complex.I * (l * n : ℝ)) •
          (wavePacketX * wavePacketMiddle l s k₁ k₂ σ J a * wavePacketX)) u).toLp 2 volume =
      waveCancellationHarmonicSchwartz l n s k₁ k₂ σ e₀ e₁ e₂ J a ha.continuous.measurable hb
        (boundedFourierMultiplierL2 (waveCancellationQuotient s k₁ k₂ J) hLm hLb)
        (boundedFourierMultiplierL2 (fun ξ => 1 + (J ξ : ℂ)) hMm hMb) u := by
  have hBt : (fun ξ : Space => 1 + (J ξ : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℂ)).add hJt
  have hHt := hasTemperateGrowth_waveCancellationPureSymbol l n s k₁ k₂
  let w := waveShiftFrequency l s k₁ k₂
  let P : End := (CM (a * l2ModulationPhase w)).toLinearMap
  let T : End := (Complex.I / 4 : ℂ) • waveSpatialDifference wavePacketX P wavePacketK -
    (Complex.I * (l * n : ℝ)) • (wavePacketX * P * wavePacketX)
  let F := waveAmplitudeErrorSchwartz a w e₀ e₁ e₂ (l * n) (l * k₁) (l * k₂)
  let H := waveCancellationPureSymbol l n s k₁ k₂
  have hT (v : S) : T v = F v + CM (a * l2ModulationPhase w) (FM H v) :=
    waveHarmonic_commutator_eq_amplitudeError ha hc l n s k₁ k₂ v
  let e : S →L[ℂ] L² := SchwartzMap.toLpCLM ℂ ℂ 2 volume
  have hQ (v : S) : e (CM (a * l2ModulationPhase w) v) =
      modulatedCoefficientL2 w a ha.continuous.measurable hb (e v) :=
    (wavePacket_toLp_modulated w ha hc hb v).symm
  have key {g h : Space → ℂ} (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth)
      {G : ℝ} (hgb : ∀ ξ, ‖g ξ‖ ≤ G) (hgm : Measurable g) :
      e (FM g (T (FM h u))) = boundedFourierMultiplierL2 g hgm hgb
        (e (F (FM h u)) + modulatedCoefficientL2 w a ha.continuous.measurable hb
          (e (FM (H * h) u))) := by
    have h₁ : e (FM g (T (FM h u))) = boundedFourierMultiplierL2 g hgm hgb (e (T (FM h u))) :=
      toLp_waveFourierMultiplier hg hgb _
    rw [h₁, hT, map_add e, hQ, SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hHt hh]
  unfold wavePacketMiddle waveConeDirectionMultiplier waveOrderedMultiplier
  rw [wavePacket_ordered_commutator _ _ _ _ _ _ _ (commute_wavePacketX hLt)
    (commute_wavePacketX hBt) (commute_wavePacketK hLt) (commute_wavePacketK hBt)]
  change e (((-4 * σ : ℝ) : ℂ) • (FM _ (T (FM _ u)) + FM _ (T (FM _ u)))) = _
  rw [map_smul, map_add, key hBt hLt hMb hMm, key hLt hBt hLb hLm, add_comm]
  rfl

end Realization

end NLW
