module

public import NLW.Radial.WavePacketActualMetric

import NLW.Radial.WavePacketActualSmooth
import all NLW.Radial.JoinedSphericalCore
import all NLW.Radial.JoinedWavePairing
import all NLW.Angular.WaveMetricCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gains of the middle multiplier of one harmonic

Lemma B.2, (B.5), for the middle multiplier (5.31). The middle multiplier `-4σ((1 + J) P L + L P (1
+ J))` of one harmonic gains two orders, so do its commutators with the three flat momenta, and its
commutators with the metric coefficients of a chart, and with bounded smooth coefficients, gain
three orders. All constants are linear in one bound for the first five jets of the modulated
amplitude, which is what makes the sum over the harmonics converge.
-/

public section

open MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "p" => schwartzWaveSeminorm
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j
local notation "m[" v "]" => waveMomentumSymbol v

/-- The gains of a middle multiplier used by the chart transfer, with one
constant `b`: two orders for the multiplier and for its commutators with the flat
momenta, three orders for its commutators with the metric coefficients and with bounded
smooth coefficients. -/
structure WavePacketMiddleGains (M : Module.End ℂ 𝓢(Space, ℂ)) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  gain : WaveGainOn (-4) 2 2 b M
  radial : WaveGainOn (-4) 2 2 b (wavePacketX * M - M * wavePacketX)
  angular : ∀ j, WaveGainOn (-4) 2 2 b (wavePacketY j * M - M * wavePacketY j)
  metric : ∀ (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)), ‖P‖ ≤ 1 → ∀ {R d : ℝ}, 1 ≤ d →
    12 * d ≤ R → ∀ t, WaveGainOn (-4) 1 3 (b * ((R ^ 2)⁻¹ * (1 + d) ^ 2))
      (M * (SchwartzMap.smulLeftCLM ℂ (liftedWaveMetricCoefficient P R d t)).toLinearMap -
        (SchwartzMap.smulLeftCLM ℂ (liftedWaveMetricCoefficient P R d t)).toLinearMap * M)
  smooth : ∀ {g : Space → ℂ}, g.HasTemperateGrowth → ∀ {Ka δ : ℝ}, (∀ x, ‖g x‖ ≤ Ka) → 0 ≤ δ →
    (∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ δ) →
    WaveGainOn (-4) 1 3 (b * δ) (M * (SchwartzMap.smulLeftCLM ℂ g).toLinearMap -
      (SchwartzMap.smulLeftCLM ℂ g).toLinearMap * M)

private theorem wavePacket_mul_commute {f g : Space → ℂ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) : Commute ((CM f).toLinearMap : End) (CM g).toLinearMap :=
  wave_coefficient_commute hf hg

/-- Lemma B.2, (B.5): the gains of the middle multiplier of one harmonic, linear in a bound `q` for
the jets of order at most five of the modulated amplitude. The cone cutoff `J` and the quotient `(1
- J)/|·|²` enter through their symbol bounds of order at most three. -/
theorem exists_wavePacketMiddle_gains :
    ∃ B ≥ (0 : ℝ), ∀ (l : ℤ) (s k₁ k₂ σ : ℝ) {J : Space → ℝ},
      (∀ ξ, J ξ ∈ Icc (0 : ℝ) 1) → (Complex.ofReal ∘ J).HasTemperateGrowth →
      (waveCancellationQuotient s k₁ k₂ J).HasTemperateGrowth → ∀ {CL CJ : ℝ}, 0 ≤ CL → 0 ≤ CJ →
      (∀ j ≤ 3, ∀ ξ : Space, ‖iteratedFDeriv ℝ j (waveCancellationQuotient s k₁ k₂ J) ξ‖ ≤
        CL * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (-2 - (j : ℝ))) →
      (∀ j ≤ 3, ∀ ξ : Space, ‖iteratedFDeriv ℝ j (fun ξ => 1 + (J ξ : ℂ)) ξ‖ ≤
        CJ * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (0 - (j : ℝ))) →
      ∀ {a : Space → ℂ}, (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂)).HasTemperateGrowth →
      ∀ {q : ℝ}, (∀ j ≤ 5, ∀ y,
        ‖iteratedFDeriv ℝ j (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂)) y‖ ≤ q) →
      WavePacketMiddleGains (wavePacketMiddle l s k₁ k₂ σ J a)
        (B * |σ| * (CL * (1 + CJ)) * q) := by
  obtain ⟨m₂, hm₂, hm₂'⟩ := exists_waveGainOn_liftedWaveMetric_commutator (q := -2) (Or.inl rfl)
  obtain ⟨m₀, hm₀, hm₀'⟩ := exists_waveGainOn_liftedWaveMetric_commutator (q := 0) (Or.inr rfl)
  obtain ⟨n₂, hn₂, hn₂'⟩ := exists_waveGainOn_smooth_commutator (q := -2) (Or.inl rfl)
  obtain ⟨n₀, hn₀, hn₀'⟩ := exists_waveGainOn_smooth_commutator (q := 0) (Or.inr rfl)
  let B₂ := m₂ + n₂
  let B₀ := m₀ + n₀
  have hB₂ : 0 ≤ B₂ := add_nonneg hm₂ hn₂
  have hB₀ : 0 ≤ B₀ := add_nonneg hm₀ hn₀
  refine ⟨4 * (81 * (4 * (1 + B₂ + B₀))), by positivity, ?_⟩
  intro l s k₁ k₂ σ J hJ hJt hLt CL CJ hCL hCJ hLo hJo a hat q hq
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans (hq 0 (by norm_num) 0)
  let P : End := (CM (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂))).toLinearMap
  let A : Space → ℂ := fun ξ => 1 + (J ξ : ℂ)
  let L : Space → ℂ := waveCancellationQuotient s k₁ k₂ J
  have hAt : A.HasTemperateGrowth := (Function.HasTemperateGrowth.const (1 : ℂ)).add hJt
  have hL₀ (ξ : Space) : ‖L ξ‖ ≤ CL * sobolevWeight (-2) ξ := by
    have h := hLo 0 (by norm_num) ξ
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h
    rw [joinedCore_weight_eq]
    exact h.trans_eq (by norm_num [japaneseBracket])
  have gA : WaveGain p 0 2 (FM A).toLinearMap := wave_gain_fourierMultiplier hAt zero_le_two (by
    simpa only [neg_zero, sobolevWeight, zpow_zero, Real.sqrt_one, mul_one] using
      norm_wave_add_cutoff_le hJ)
  have gL : WaveGain p 2 CL (FM L).toLinearMap := wave_gain_fourierMultiplier hLt hCL hL₀
  have gP : WaveGainOn (-4) 4 0 (81 * q) P := by
    have h := waveGainOn_smulLeftCLM_of_iteratedFDeriv_le 4 hat (fun j hj y => hq j (by omega) y)
    norm_num at h
    exact h
  have gXP (v : Space) (hv : ‖v‖ = 1) : WaveGainOn (-4) 4 0 (81 * q)
      ((FM (m[v])).toLinearMap * P - P * (FM (m[v])).toLinearMap) := by
    have h := waveGainOn_momentum_mul_commutator 4 v hat (fun j hj y => hq (j + 1) (by omega) y)
    rw [hv, one_mul] at h
    norm_num at h
    exact h
  have hc : ‖((-4 * σ : ℝ) : ℂ)‖ = 4 * |σ| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num
  let κ : ℝ := 4 * |σ| * (2 * 2 * (81 * q) * CL)
  have hκ₀ : 0 ≤ κ := by positivity
  have hκ : κ ≤ 4 * (81 * (4 * (1 + B₂ + B₀))) * |σ| * (CL * (1 + CJ)) * q := by
    have h₁ : κ = 4 * (81 * 4) * |σ| * CL * q := by dsimp only [κ]; ring
    have h₂ : 4 * (81 * (4 * (1 + B₂ + B₀))) * |σ| * (CL * (1 + CJ)) * q =
        4 * (81 * 4) * |σ| * CL * q * ((1 + B₂ + B₀) * (1 + CJ)) := by ring
    rw [h₁, h₂]
    refine le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le ?_ ?_)
    · linarith only [hB₂, hB₀]
    · linarith only [hCJ]
  have hcone (v : Space) (hv : ‖v‖ = 1) (u : ℤ) (hu : -4 ≤ u) (hu' : u ≤ 2) :=
    wave_gain_at_coneDirectionMultiplier (s := s) (k₁ := k₁) (k₂ := k₂) (J := J) (P := P) v u
      (show 0 ≤ 81 * q by positivity) (show 0 ≤ 81 * q by positivity) hCL hJ hJt hLt hL₀
      (fun t ht ht' => gP t (by omega) (by omega)) (fun t ht ht' => gXP v hv t (by omega) (by omega))
  have hsmul (v : Space) (hv : ‖v‖ = 1) (u : ℤ) (hu : -4 ≤ u) (hu' : u ≤ 2) :
      WaveGainAt u 2 κ ((FM (m[v])).toLinearMap * wavePacketMiddle l s k₁ k₂ σ J a -
        wavePacketMiddle l s k₁ k₂ σ J a * (FM (m[v])).toLinearMap) := by
    have h := ((hcone v hv u hu hu').2).smul ((-4 * σ : ℝ) : ℂ)
    rw [hc] at h
    unfold wavePacketMiddle
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact h
  have hbasis (j : Fin 3) : ‖b[j]‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j
  -- the commutator with a coefficient, from the commutators with the two symbols
  have key {g : Space → ℂ} (hg : g.HasTemperateGrowth) {δ : ℝ} (hδ : 0 ≤ δ)
      (hJB : WaveGainOn (-5) 5 1 (B₀ * CJ * δ)
        ((FM A).toLinearMap * (CM g).toLinearMap - (CM g).toLinearMap * (FM A).toLinearMap))
      (hLB : WaveGainOn (-5) 5 3 (B₂ * CL * δ)
        ((FM L).toLinearMap * (CM g).toLinearMap - (CM g).toLinearMap * (FM L).toLinearMap)) :
      WaveGainOn (-4) 1 3 (4 * (81 * (4 * (1 + B₂ + B₀))) * |σ| * (CL * (1 + CJ)) * q * δ)
        (wavePacketMiddle l s k₁ k₂ σ J a * (CM g).toLinearMap -
          (CM g).toLinearMap * wavePacketMiddle l s k₁ k₂ σ J a) := by
    intro u hu hu'
    let B : End := (CM g).toLinearMap
    have hA (t' : ℤ) (ht' : t' ∈ ({u, u + 1, u + 2, u + 3} : Finset ℤ)) (v : S) :
        p t' (P v) ≤ 81 * q * p t' v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      have h := gP t' (by omega) (by omega) v
      rwa [add_zero] at h
    have h := wave_ordered_multipliers_metric_commutator_at u zero_le_two hCL
      (show 0 ≤ 81 * q by positivity) (show 0 ≤ B₀ * CJ * δ by positivity)
      (show 0 ≤ B₂ * CL * δ by positivity) (wavePacket_mul_commute hat hg) gA gL hA
      (fun v => hJB u (by omega) (by omega) v)
      (fun v => by
        have h := hJB (u + 2) (by omega) (by omega) v
        rwa [show u + 2 + 1 = u + 3 by ring] at h)
      (fun v => hLB u (by omega) (by omega) v)
    have h' : WaveGainAt u 3 (2 * (81 * q) * (2 * (B₂ * CL * δ) + CL * (B₀ * CJ * δ)))
        (waveConeDirectionMultiplier s k₁ k₂ J P * B - B * waveConeDirectionMultiplier s k₁ k₂ J P) :=
      h
    have h'' := h'.smul ((-4 * σ : ℝ) : ℂ)
    rw [hc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm] at h''
    refine WaveGainAt.mono h'' le_rfl ?_
    have hcoef : 2 * B₂ + B₀ * CJ ≤ 2 * ((1 + B₂ + B₀) * (1 + CJ)) := by
      have h₁ : 0 ≤ B₂ * CJ := mul_nonneg hB₂ hCJ
      have h₂ : 0 ≤ B₀ * CJ := mul_nonneg hB₀ hCJ
      have h₃ : 2 * ((1 + B₂ + B₀) * (1 + CJ)) = 2 + 2 * B₂ + 2 * B₀ + 2 * CJ + 2 * (B₂ * CJ) +
        2 * (B₀ * CJ) := by ring
      rw [h₃]
      linarith only [h₁, h₂, hB₀, hCJ]
    calc
      _ = 4 * |σ| * (2 * 81) * CL * q * δ * (2 * B₂ + B₀ * CJ) := by ring
      _ ≤ 4 * |σ| * (2 * 81) * CL * q * δ * (2 * ((1 + B₂ + B₀) * (1 + CJ))) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := by ring
  refine ⟨hκ₀.trans hκ, fun u hu hu' => ?_, fun u hu hu' => (hsmul _ (hbasis 0) u hu hu').mono le_rfl hκ,
    fun j u hu hu' => (hsmul _ (hbasis j.succ) u hu hu').mono le_rfl hκ, ?_, ?_⟩
  · have h := ((hcone _ (hbasis 0) u hu hu').1).smul ((-4 * σ : ℝ) : ℂ)
    rw [hc] at h
    exact WaveGainAt.mono h le_rfl hκ
  · intro Q hQ R d hd hR t
    have hδ : 0 ≤ (R ^ 2)⁻¹ * (1 + d) ^ 2 := by positivity
    refine key (hasTemperateGrowth_liftedWaveMetricCoefficient Q hQ hd hR t) hδ
      (fun u hu hu' => ?_) (fun u hu hu' => ?_)
    · refine (hm₀' Q hQ hd hR t hAt hCJ (fun j hj ξ => by
        simpa only [Int.cast_zero] using hJo j hj ξ) u hu hu').mono (by norm_num) ?_
      calc
        _ = m₀ * CJ * ((R ^ 2)⁻¹ * (1 + d) ^ 2) := by ring
        _ ≤ _ := by
          have : m₀ ≤ B₀ := le_add_of_nonneg_right hn₀
          gcongr
    · refine (hm₂' Q hQ hd hR t hLt hCL (fun j hj ξ => by
        simpa only [Int.cast_neg, Int.cast_ofNat] using hLo j hj ξ) u hu hu').mono (by norm_num) ?_
      calc
        _ = m₂ * CL * ((R ^ 2)⁻¹ * (1 + d) ^ 2) := by ring
        _ ≤ _ := by
          have : m₂ ≤ B₂ := le_add_of_nonneg_right hn₂
          gcongr
  · intro g hg Ka δ hKa hδ hgd
    refine key hg hδ (fun u hu hu' => ?_) (fun u hu hu' => ?_)
    · refine (hn₀' hg hKa hδ hgd hAt hCJ (fun j hj ξ => by
        simpa only [Int.cast_zero] using hJo j hj ξ) u hu hu').mono (by norm_num) ?_
      have : n₀ ≤ B₀ := le_add_of_nonneg_left hm₀
      gcongr
    · refine (hn₂' hg hKa hδ hgd hLt hCL (fun j hj ξ => by
        simpa only [Int.cast_neg, Int.cast_ofNat] using hLo j hj ξ) u hu hu').mono (by norm_num) ?_
      have : n₂ ≤ B₂ := le_add_of_nonneg_left hm₂
      gcongr

end NLW
