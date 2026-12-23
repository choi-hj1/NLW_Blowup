module

public import NLW.Radial.WavePacketActualMiddle

import all NLW.Radial.JoinedSphericalCore
import all NLW.Radial.JoinedWavePairing
import all NLW.Angular.WaveMetricCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localizing the commutator of one harmonic in a chart

Lemma 5.5, step 4 of the proof. The commutator of the localized middle multiplier `C M C` with the
angular operator of the chart, minus its temporal term, is the localized flat commutator up to an
operator on `L²` whose norm is the size of the derivatives of the cutoff plus the size of the metric
coefficients, times the constant of the middle multiplier.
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

/-- The localized multiplier of the wave test: the commutator with the angular
operator `K` minus the temporal term with the scalar `t`. -/
@[expose] noncomputable def wavePacketCommutator (M K : Module.End ℂ 𝓢(Space, ℂ)) (t : ℂ) :
    Module.End ℂ 𝓢(Space, ℂ) :=
  (Complex.I / 4 : ℂ) • waveSpatialDifference wavePacketX M K -
    t • (wavePacketX * M * wavePacketX)

/-- Lemma B.2, (B.5), and step 4 of the proof of Lemma 5.5: the localization error of one harmonic.
The cutoff `c` has jets of order at most four bounded by `G`, and those of order at least one by `G
η`; the metric coefficients have size `R⁻²(1 + d)²`. The middle multiplier enters through its gains
with constant `b`. -/
theorem exists_wavePacketCommutator_localized_le :
    ∃ B ≥ (0 : ℝ), ∀ {M : End} {b : ℝ}, WavePacketMiddleGains M b →
      ∀ {c : Space → ℂ}, c.HasTemperateGrowth → ∀ {G η : ℝ}, 0 ≤ η → η ≤ 1 →
      (∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j c y‖ ≤ G) →
      (∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ (j + 1) c y‖ ≤ G * η) →
      ∀ {P : Space →L[ℝ] Plane}, ‖P‖ ≤ 1 → P (b[0]) = 0 → ∀ {R d : ℝ}, 1 ≤ d → 12 * d ≤ R →
      ∀ t : ℂ, WaveGainAt 0 0 (B * (1 + ‖t‖) * b * G ^ 2 * (η + (R ^ 2)⁻¹ * (1 + d) ^ 2))
        (wavePacketCommutator ((CM c).toLinearMap * M * (CM c).toLinearMap)
            (wavePacketK + wavePacketMetric P R d) t -
          (CM c).toLinearMap * wavePacketCommutator M wavePacketK t * (CM c).toLinearMap) := by
  obtain ⟨A, hA, hAjet⟩ := exists_lifted_wave_metric_derivative_le 2
  let π₂ : ℝ := 2 * Real.pi
  have hπ : 0 ≤ π₂ := Real.two_pi_pos.le
  have hπ₁ : 1 ≤ π₂ := by dsimp only [π₂]; linarith only [Real.two_le_pi]
  let E₁ : ℝ := 27 ^ 2 * (2 * π₂ + (4 * π₂ ^ 2 + 8 * π₂ ^ 2) / 4 + 2 * π₂)
  let E₂ : ℝ := 27 ^ 2 * (7 * ((9 * A + 1) * (3 * π₂ ^ 2 + 3 * π₂ ^ 2 * (π₂ ^ 2 + 2))) / 4)
  refine ⟨E₁ + E₂, by positivity, ?_⟩
  intro M b hM c hct G η hη hη₁ hc₀ hc₁ P hP hP₀ R d hd hR t
  have hG : 0 ≤ G := (norm_nonneg _).trans (hc₀ 0 (by norm_num) 0)
  have hb := hM.nonneg
  let C : End := (CM c).toLinearMap
  let δ₀ : ℝ := (R ^ 2)⁻¹ * (1 + d) ^ 2
  have hδ₀ : 0 ≤ δ₀ := by positivity
  let g : ℝ := 27 * G
  have hg : 0 ≤ g := by positivity
  let a : ℝ := g * η
  have ha : 0 ≤ a := by positivity
  have hag : a ≤ g := mul_le_of_le_one_right hg hη₁
  have hC : WaveGainOn (-3) 3 0 g C := by
    have h := waveGainOn_smulLeftCLM_of_iteratedFDeriv_le 3 hct hc₀
    norm_num at h
    exact h
  have hbasis (j : Fin 3) : ‖b[j]‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j
  have hcomm (j : Fin 3) : WaveGainOn (-3) 3 0 a
      ((FM (m[b[j]])).toLinearMap * C - C * (FM (m[b[j]])).toLinearMap) := by
    have h := waveGainOn_momentum_mul_commutator 3 (b[j]) hct hc₁
    rw [hbasis, one_mul] at h
    exact fun s hs hs' => (h s (by omega) (by omega)).mono le_rfl (by
      dsimp only [a, g]
      exact le_of_eq (by ring))
  have hXC : WaveGainOn (-3) 3 0 a (wavePacketX * C - C * wavePacketX) := hcomm 0
  have hYC (j : Fin 2) : WaveGainOn (-3) 3 0 a (wavePacketY j * C - C * wavePacketY j) :=
    hcomm j.succ
  have hKC : WaveGainOn (-2) 2 (-1) (4 * π₂ * a) (wavePacketK * C - C * wavePacketK) := by
    have h := waveGainOn_wavePacketK_commutator (A := C) (l := -2) (u := 2) ha
      (fun j s hs hs' => hYC j s (by omega) (by omega))
    rw [show 8 * Real.pi * a = 4 * π₂ * a by dsimp only [π₂]; ring] at h
    exact h
  -- the metric part
  let D : ℝ := 3 * π₂ * (g ^ 2 * b)
  let δA : ℝ := (9 * A + 1) * δ₀
  have hD : 0 ≤ D := by positivity
  have hδA : 0 ≤ δA := by positivity
  let δ : ℝ := 7 * (δA * ((2 * g * b * a + g ^ 2 * b) * π₂ ^ 2 + D * π₂ * (π₂ ^ 2 + 2)))
  have hE : WaveGainAt 0 0 δ
      (waveSpatialDifference wavePacketX (C * M * C) (wavePacketMetric P R d)) := by
    have h := wave_gain_localized_shell_metric_sum (X := wavePacketX) (M := M) (C := C)
      (Finset.univ : Finset ((Fin 2 × Fin 2) ⊕ (Fin 2 ⊕ Unit)))
      (fun i => (CM (liftedWaveMetricCoefficient P R d (wavePacketTerm i))).toLinearMap)
      (fun i => wavePacketWord (wavePacketTerm i)) (fun i => wavePacketDegree (wavePacketTerm i))
      (c := g) (b := b) (dC := a) (eX := b) (δ := δA) (x := π₂) (w := π₂ ^ 2) (D := D)
      (bA := b * δ₀) (γ := 2 * π₂ * a) (η := 2 * π₂ * b)
      hg hb ha hb hδA (by positivity) hD (by positivity) (by positivity) (by positivity)
      (fun s hs hs' => hC s hs (by omega)) (fun s hs hs' => hM.gain s (by omega) (by omega))
      (waveGain_wavePacketX 0) (fun s hs hs' => hXC s (by omega) (by omega))
      (fun s hs hs' => hM.radial s (by omega) (by omega))
      (fun i _ => wavePacketDegree_mem _)
      (fun i _ => commute_waveMomentum_liftedWaveMetricCoefficient P hP (b[0]) hP₀ hd hR _)
      (fun i _ => commute_wavePacketX_wavePacketWord _)
      (fun i _ s _ _ => waveGain_wavePacketWord _ s)
      (fun i _ => by
        have h := waveGainOn_smulLeftCLM_of_iteratedFDeriv_le 2
          (hasTemperateGrowth_liftedWaveMetricCoefficient P hP hd hR (wavePacketTerm i))
          (fun j hj y => hAjet P hP hd hR (wavePacketTerm i) j hj y)
        norm_num at h
        refine fun s hs hs' => (h s hs hs').mono le_rfl ?_
        dsimp only [δA, δ₀]
        have : 0 ≤ (R ^ 2)⁻¹ * (1 + d) ^ 2 := hδ₀
        linarith only [this])
      (fun i _ => wave_coefficient_commute hct
        (hasTemperateGrowth_liftedWaveMetricCoefficient P hP hd hR _))
      (fun i _ => hM.metric P hP hd hR _ _
        (by have := wavePacketDegree_mem (wavePacketTerm i); omega)
        (by have := wavePacketDegree_mem (wavePacketTerm i); omega))
      (fun i _ s hs hs' => by
        have h := waveGainAt_wavePacketWord_commutator (A := C) (s := s) (g := 0) ha
          (fun j => hYC j s (by omega) (by omega)) (fun j => hYC j (s - 1) (by omega) (by omega))
          (wavePacketTerm i)
        rw [zero_add, show 4 * Real.pi * a = 2 * π₂ * a by dsimp only [π₂]; ring] at h
        exact h)
      (fun i _ => by
        have h := waveGainAt_wavePacketWord_commutator (A := M) (s := -1) (g := 2) hb
          (fun j => hM.angular j (-1) (by omega) (by omega))
          (fun j => hM.angular j (-1 - 1) (by omega) (by omega)) (wavePacketTerm i)
        rw [show (2 : ℤ) + 1 = 3 from rfl,
          show 4 * Real.pi * b = 2 * π₂ * b by dsimp only [π₂]; ring] at h
        exact h)
      (by
        have h₁ : g ^ 2 * b ≤ D := le_mul_of_one_le_left (by positivity) (by linarith only [hπ₁])
        have h₂ : δ₀ ≤ δA := le_mul_of_one_le_left hδ₀ (by linarith only [hA])
        calc g ^ 2 * (b * δ₀) = g ^ 2 * b * δ₀ := by ring
          _ ≤ D * δA := mul_le_mul h₁ h₂ hδ₀ hD)
      (by
        have h₁ : g * b * a ≤ g * b * g := mul_le_mul_of_nonneg_left hag (mul_nonneg hg hb)
        have h₂ := mul_le_mul_of_nonneg_left h₁ hπ
        dsimp only [D]
        linarith only [h₂])
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at h
    exact h
  -- the localized comparison
  have hmain := wave_gain_at_joinedWaveTransfer_corrected_cutoff (b[0]) M wavePacketK (t • M) C
    (wavePacketMetric P R d) (b := b) (b₁ := ‖t‖ * b) (a := a) (β := 4 * π₂ * a) (δ := δ) (c := g)
    (k := 2 * π₂ ^ 2) hb (by positivity) ha (by positivity) hg (by positivity)
    (fun s hs hs' => hC s (by omega) (by omega)) (fun s _ _ => waveGain_wavePacketK s)
    (fun s hs hs' => hM.gain s (by omega) (by omega))
    (fun s hs hs' => (hM.gain s (by omega) (by omega)).smul t) hKC hE
    (fun s hs hs' => hXC s (by omega) (by omega))
  rw [hbasis, mul_one] at hmain
  have hzero (N K' : End) : waveTestCommutator wavePacketX N K' 0 =
      (Complex.I / 4 : ℂ) • waveSpatialDifference wavePacketX N K' := by
    simp [waveTestCommutator]
  have he : wavePacketCommutator (C * M * C) (wavePacketK + wavePacketMetric P R d) t -
      C * wavePacketCommutator M wavePacketK t * C =
      waveTestCommutator wavePacketX (C * M * C) (wavePacketK + wavePacketMetric P R d) 0 -
        wavePacketX * (C * (t • M) * C) * wavePacketX -
        C * (waveTestCommutator wavePacketX M wavePacketK 0 -
          wavePacketX * (t • M) * wavePacketX) * C := by
    rw [hzero, hzero]
    simp only [wavePacketCommutator, mul_smul_comm, smul_mul_assoc]
  rw [he]
  refine WaveGainAt.mono hmain le_rfl ?_
  have hbg : 0 ≤ b * G ^ 2 := by positivity
  have ht : 0 ≤ ‖t‖ := norm_nonneg t
  have hδle : δ ≤ 4 * (E₂ * (b * G ^ 2) * δ₀) := by
    have h₁ : 2 * g * b * a + g ^ 2 * b ≤ 3 * (g ^ 2 * b) := by
      have := mul_le_mul_of_nonneg_left hag (mul_nonneg hg hb)
      linarith only [this]
    calc
      δ ≤ 7 * (δA * (3 * (g ^ 2 * b) * π₂ ^ 2 + D * π₂ * (π₂ ^ 2 + 2))) := by
        dsimp only [δ]
        gcongr
      _ = _ := by dsimp only [δA, D, E₂, g]; ring
  have h₁ : 2 * b * g * a * π₂ + (2 * b * g * (a * (2 * π₂ ^ 2) + π₂ * (4 * π₂ * a)) + δ) / 4 +
      2 * (‖t‖ * b) * g * a * π₂ ≤
      E₁ * (1 + ‖t‖) * (b * G ^ 2) * η + E₂ * (b * G ^ 2) * δ₀ := by
    have h₂ : E₁ * (1 + ‖t‖) * (b * G ^ 2) * η -
        (2 * b * g * a * π₂ + (2 * b * g * (a * (2 * π₂ ^ 2) + π₂ * (4 * π₂ * a))) / 4 +
          2 * (‖t‖ * b) * g * a * π₂) =
        27 ^ 2 * (2 * π₂ + ‖t‖ * (2 * π₂ + 3 * π₂ ^ 2)) * (b * G ^ 2) * η := by
      dsimp only [E₁, a, g]
      ring
    have h₃ : 0 ≤ 27 ^ 2 * (2 * π₂ + ‖t‖ * (2 * π₂ + 3 * π₂ ^ 2)) * (b * G ^ 2) * η := by
      positivity
    linarith only [h₂, h₃, hδle]
  refine h₁.trans ?_
  have hE₁ : 0 ≤ E₁ := by positivity
  have hE₂ : 0 ≤ E₂ := by positivity
  have h₄ : (E₁ + E₂) * (1 + ‖t‖) * b * G ^ 2 * (η + δ₀) =
      E₁ * (1 + ‖t‖) * (b * G ^ 2) * η + E₂ * (b * G ^ 2) * δ₀ +
        (E₁ * (1 + ‖t‖) * (b * G ^ 2) * δ₀ + E₂ * (1 + ‖t‖) * (b * G ^ 2) * η +
          E₂ * ‖t‖ * (b * G ^ 2) * δ₀) := by ring
  change _ ≤ (E₁ + E₂) * (1 + ‖t‖) * b * G ^ 2 * (η + δ₀)
  rw [h₄]
  exact le_add_of_nonneg_right (by positivity)

end NLW
