module

public import NLW.Radial.WavePacketActualLocal

import all NLW.Radial.JoinedConeRemainder
import all NLW.Radial.JoinedMiddleHarmonics
import all NLW.Radial.JoinedWavePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The amplitudes of the incident harmonics and their adjoints

(5.6), for the incident waves in Lemma 6.2. The tapered amplitude of the harmonic `l` of the
direction `i` at the torus phase `θ` is its value at phase zero times a character. The opposite
harmonic is the complex conjugate, hence its middle multiplier is the adjoint. The first five jets
of the modulated amplitudes are bounded by `C (1 + |l|)⁻⁴`, uniformly in the slow scale.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)

/-- The torus phase enters the tapered amplitude only through a character. -/
theorem joinedConeAmplitude_eq_character_mul (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (L : Space →ᴬ[ℝ] ProfilePoint) (χ : Space → ℝ) (θ : OuterTorus) (i : AngularIndex N)
    (l : Harm) :
    joinedConeAmplitude N Λ lam L χ θ i l =
      ballTimeCharacter (l.1 • angularLabel N i) θ • joinedConeAmplitude N Λ lam L χ 0 i l := by
  have h₀ : ballTimeCharacter (l.1 • angularLabel N i) 0 = 1 := by
    simp [ballTimeCharacter_apply]
  funext y
  simp only [joinedConeAmplitude, Pi.smul_apply, smul_eq_mul, h₀, one_mul]

/-- The opposite harmonic. -/
@[expose] def wavePacketOpposite (l : {l : ℤ // l ≠ 0}) : {l : ℤ // l ≠ 0} :=
  ⟨-l.1, neg_ne_zero.mpr l.2⟩

/-- The amplitude at phase zero of the opposite harmonic is the complex conjugate. -/
theorem joinedConeAmplitude_opposite (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (L : Space →ᴬ[ℝ] ProfilePoint) (χ : Space → ℝ) (i : AngularIndex N) (l : Harm) (y : Space) :
    joinedConeAmplitude N Λ lam L χ 0 i (wavePacketOpposite l) y =
      conj (joinedConeAmplitude N Λ lam L χ 0 i l y) := by
  have h₀ (m : ℤ × ℤ) : ballTimeCharacter m 0 = 1 := by simp [ballTimeCharacter_apply]
  simp only [joinedConeAmplitude, wavePacketOpposite, h₀, one_mul,
    joinedActualWaveIncidentHarmonic_neg, map_mul, map_pow, Complex.conj_ofReal]

/-- The middle multiplier is linear in the amplitude. -/
theorem wavePacketMiddle_smul (l : ℤ) (s k₁ k₂ σ : ℝ) (J : Space → ℝ) (c : ℂ) {a : Space → ℂ}
    (ha : (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂)).HasTemperateGrowth) :
    wavePacketMiddle l s k₁ k₂ σ J (c • a) = c • wavePacketMiddle l s k₁ k₂ σ J a := by
  have h : ((CM ((c • a) * l2ModulationPhase (waveShiftFrequency l s k₁ k₂))).toLinearMap : End) =
      c • (CM (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂))).toLinearMap := by
    have ha' : (c • (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂))).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const c).mul ha
    rw [smul_mul_assoc]
    ext u y
    change CM (c • (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂))) u y =
      c • CM (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂)) u y
    rw [SchwartzMap.smulLeftCLM_apply_apply ha', SchwartzMap.smulLeftCLM_apply_apply ha,
      Pi.smul_apply, smul_assoc]
  unfold wavePacketMiddle waveConeDirectionMultiplier waveOrderedMultiplier
  rw [h, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_add, smul_comm]

/-- Lemma 5.5, (5.31): the adjoint of the middle multiplier of a harmonic is the middle multiplier
of the opposite harmonic with the conjugate amplitude. -/
theorem inner_wavePacketMiddle (l : ℤ) (s k₁ k₂ σ : ℝ) {J : Space → ℝ}
    (hJt : (Complex.ofReal ∘ J).HasTemperateGrowth)
    (hLt : (waveCancellationQuotient s k₁ k₂ J).HasTemperateGrowth) {a a' : Space → ℂ}
    (ha : (a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂)).HasTemperateGrowth)
    (ha' : (a' * l2ModulationPhase (waveShiftFrequency (-l) s k₁ k₂)).HasTemperateGrowth)
    (h : ∀ y, a' y = conj (a y)) (u v : S) :
    ⟪e (wavePacketMiddle l s k₁ k₂ σ J a u), e v⟫_ℂ =
      ⟪e u, e (wavePacketMiddle (-l) s k₁ k₂ σ J a' v)⟫_ℂ := by
  let A := fun ξ : Space => 1 + (J ξ : ℂ)
  let L := waveCancellationQuotient s k₁ k₂ J
  have hA (f g : S) : ⟪e (FM A f), e g⟫_ℂ = ⟪e f, e (FM A g)⟫_ℂ := by
    have hAt : A.HasTemperateGrowth := (Function.HasTemperateGrowth.const (1 : ℂ)).add hJt
    have he : A = Complex.ofReal ∘ (fun ξ => 1 + J ξ) := by
      funext ξ
      simp [A, Complex.ofReal_add]
    rw [he] at hAt ⊢
    exact inner_wave_realFourierMultiplier hAt f g
  have hL (f g : S) : ⟪e (FM L f), e g⟫_ℂ = ⟪e f, e (FM L g)⟫_ℂ :=
    inner_wave_realFourierMultiplier
      (a := fun ξ => (1 - J ξ) / waveShiftDenominator s k₁ k₂ ξ) hLt f g
  have hc (y : Space) : (a' * l2ModulationPhase (waveShiftFrequency (-l) s k₁ k₂)) y =
      conj ((a * l2ModulationPhase (waveShiftFrequency l s k₁ k₂)) y) := by
    simp only [Pi.mul_apply, h, l2ModulationPhase_waveShiftFrequency, map_mul,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, neg_smul,
      inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]
  exact inner_joinedMiddle_ordered (FM A).toLinearMap _ _ (FM L).toLinearMap (-4 * σ) hA hL
    (inner_joinedMiddle_mul ha ha' hc) u v

/-- The modulation frequency grows linearly in the harmonic. -/
theorem one_add_norm_waveShiftFrequency_pow_le (l : ℤ) (s k₁ k₂ : ℝ) (j : ℕ) (hj : j ≤ 5) :
    (1 + 2 * Real.pi * ‖waveShiftFrequency l s k₁ k₂‖) ^ j ≤
      (1 + ‖waveShiftVector s k₁ k₂‖) ^ 5 * ω[l] ^ 5 := by
  have h : 2 * Real.pi * ‖waveShiftFrequency l s k₁ k₂‖ = |(l : ℝ)| * ‖waveShiftVector s k₁ k₂‖ := by
    rw [waveShiftFrequency, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have hl := abs_nonneg (l : ℝ)
  have hv := norm_nonneg (waveShiftVector s k₁ k₂)
  rw [h, ← mul_pow]
  have h₁ : 1 + |(l : ℝ)| * ‖waveShiftVector s k₁ k₂‖ ≤
      (1 + ‖waveShiftVector s k₁ k₂‖) * ω[l] := by
    linarith only [hl, hv, show (1 + ‖waveShiftVector s k₁ k₂‖) * ω[l] =
      1 + |(l : ℝ)| + ‖waveShiftVector s k₁ k₂‖ + |(l : ℝ)| * ‖waveShiftVector s k₁ k₂‖ by ring]
  have h₂ : 1 ≤ (1 + ‖waveShiftVector s k₁ k₂‖) * ω[l] :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hv) (le_add_of_nonneg_right hl)
  exact (pow_le_pow_left₀ (by positivity) h₁ j).trans (pow_le_pow_right₀ h₂ hj)

/-- (5.6), for the incident waves in Lemma 6.2: the modulated tapered amplitudes are smooth and
compactly supported, and their jets of order at most five decay like the fourth power of the
harmonic. The bound is uniform in the slow scale `η ≤ 1`, in the affine chart, the taper and the
torus phase. -/
theorem exists_wavePacketAmplitude_modulated_jets {N : ℕ} {Λ : ℝ} (hN : 56033280 ≤ N)
    (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ A ≥ (0 : ℝ), ∃ q : AngularIndex N → ℝ, (∀ i, 0 ≤ q i) ∧
      ∀ (L : Space →ᴬ[ℝ] ProfilePoint) (χ : Space → ℝ) (θ : OuterTorus),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ y, |χ y| ≤ 1) →
        (∀ y ∈ tsupport χ, 1 - δ < (L y).1) → ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 → ‖L.contLinear‖ ≤ η →
        (∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n (fun y => (χ y : ℂ)) y‖ ≤ A * η ^ n) →
        ∀ (i : AngularIndex N) (l : Harm),
          let a := joinedConeAmplitude N Λ lam L χ θ i l
          ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ ∀ j ≤ 5, ∀ y,
            ‖iteratedFDeriv ℝ j (a * l2ModulationPhase (waveShiftFrequency l.1 (angularRadial N Λ i)
              (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2)) y‖ ≤ q i / ω[l.1] ^ 4 := by
  obtain ⟨δ, hδ, h⟩ := exists_joinedConeAmplitude_jets hN hΛ 12 9
  refine ⟨δ, hδ, fun lam hlam hc hr A hA => ?_⟩
  obtain ⟨B, hB, hjet⟩ := h lam hlam hc hr
  let V (i : AngularIndex N) := ‖waveShiftVector (angularRadial N Λ i)
    (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2‖
  refine ⟨fun i => B i * A * (1 + V i) ^ 5, fun i => mul_nonneg (mul_nonneg (hB i) hA)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _), ?_⟩
  intro L χ θ hχ hχc hχb hs η hη hη₁ hL hχj i l a
  obtain ⟨ha, hac, haj, -⟩ := hjet L χ θ hχ hχc hχb hs hη hL hA hχj
  refine ⟨ha i l, hac i l, fun j hj y => ?_⟩
  have hw : 0 < ω[l.1] := by positivity
  have hG (n : ℕ) (hn : n ≤ j) (y : Space) : ‖iteratedFDeriv ℝ n a y‖ ≤ B i * A / ω[l.1] ^ 9 :=
    (haj i l n (by omega) y).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg (hB i) hA) (pow_le_one₀ hη hη₁)) (by positivity))
  refine (norm_iteratedFDeriv_mul_l2ModulationPhase_le (ha i l) _ hG y).trans ?_
  refine (mul_le_mul_of_nonneg_left (one_add_norm_waveShiftFrequency_pow_le l.1 _ _ _ j hj)
    (div_nonneg (mul_nonneg (hB i) hA) (by positivity))).trans_eq ?_
  change B i * A / ω[l.1] ^ 9 * ((1 + V i) ^ 5 * ω[l.1] ^ 5) =
    B i * A * (1 + V i) ^ 5 / ω[l.1] ^ 4
  field_simp

end NLW
