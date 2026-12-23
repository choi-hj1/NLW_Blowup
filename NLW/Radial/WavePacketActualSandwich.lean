module

public import NLW.Radial.WavePacketActualHarmonicOp

import all NLW.Angular.WaveMetricCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commutators of the localized operator of one harmonic

Lemma 5.5, (5.31), and the bounds of the commutators of `S₀` (`𝒬` in the lemma). The operator `N =
∂ₓ c M c ∂ₓ` of one harmonic of a chart has order zero. Its commutators with the three flat momenta
are bounded in `L²`, and so are the operators `[N, g] D` for a bounded smooth coefficient `g` and a
flat momentum `D`. The last bound is linear in the derivatives of `g` and does not see the size of
`g`.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "p" => schwartzWaveSeminorm
local notation "m[" v "]" => waveMomentumSymbol v
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j

/-- The flat momentum `-i ∂ⱼ` in a coordinate direction of the chart. -/
@[expose] noncomputable def wavePacketMomentum (j : Fin 3) : Module.End ℂ 𝓢(Space, ℂ) :=
  (SchwartzMap.fourierMultiplierCLM ℂ
    (waveMomentumSymbol (EuclideanSpace.basisFun (Fin 3) ℝ j))).toLinearMap

/-- The operator `∂ₓ (c M c) ∂ₓ` of one harmonic, up to the sign. -/
@[expose] noncomputable def wavePacketSandwich (M : Module.End ℂ 𝓢(Space, ℂ)) (c : Space → ℂ) :
    Module.End ℂ 𝓢(Space, ℂ) :=
  wavePacketX * ((SchwartzMap.smulLeftCLM ℂ c).toLinearMap * M *
    (SchwartzMap.smulLeftCLM ℂ c).toLinearMap) * wavePacketX

theorem wavePacketMomentum_zero : wavePacketMomentum 0 = wavePacketX := rfl

theorem wavePacketMomentum_succ (j : Fin 2) : wavePacketMomentum j.succ = wavePacketY j := rfl

theorem waveGain_wavePacketMomentum (j : Fin 3) :
    WaveGain p (-1) (2 * Real.pi) (wavePacketMomentum j) := by
  refine Fin.cases waveGain_wavePacketX (fun i => ?_) j
  exact waveGain_wavePacketY i

theorem commute_wavePacketX_wavePacketMomentum (j : Fin 3) :
    Commute wavePacketX (wavePacketMomentum j) := by
  refine Fin.cases (Commute.refl _) (fun i => ?_) j
  exact commute_wavePacketX_wavePacketY i

/-- The middle multiplier has commutators of the same order with all flat momenta. -/
theorem WavePacketMiddleGains.momentum {M : Module.End ℂ 𝓢(Space, ℂ)} {b : ℝ}
    (h : WavePacketMiddleGains M b) (j : Fin 3) :
    WaveGainOn (-4) 2 2 b (wavePacketMomentum j * M - M * wavePacketMomentum j) := by
  refine Fin.cases h.radial (fun i => ?_) j
  exact h.angular i

private theorem mul_wavePacket_commute {f g : Space → ℂ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) : Commute ((CM f).toLinearMap : End) (CM g).toLinearMap :=
  wave_coefficient_commute hf hg

private theorem momentum_sandwich {A : Type*} [Ring A] {X C M D : A} (h : D * X = X * D) :
    D * (X * (C * M * C) * X) - X * (C * M * C) * X * D =
      X * ((D * C - C * D) * M * C) * X + X * (C * (D * M - M * D) * C) * X +
        X * (C * M * (D * C - C * D)) * X := by
  rw [← sub_eq_zero]
  have h₁ : D * (X * (C * M * C) * X) - X * (C * M * C) * X * D -
      (X * ((D * C - C * D) * M * C) * X + X * (C * (D * M - M * D) * C) * X +
        X * (C * M * (D * C - C * D)) * X) =
      (D * X - X * D) * (C * M * C * X) + X * C * M * C * (D * X - X * D) := by noncomm_ring
  rw [h₁, h, sub_self, zero_mul, mul_zero, add_zero]

private theorem coefficient_sandwich {A : Type*} [Ring A] {X C M D E : A} (h : C * E = E * C) :
    (X * (C * M * C) * X * E - E * (X * (C * M * C) * X)) * D =
      X * (C * (M * (C * ((X * E - E * X) * D)))) + X * (C * ((M * E - E * M) * (C * (X * D)))) +
        (X * E - E * X) * (C * (M * (C * (X * D)))) := by
  rw [← sub_eq_zero]
  have h₁ : (X * (C * M * C) * X * E - E * (X * (C * M * C) * X)) * D -
      (X * (C * (M * (C * ((X * E - E * X) * D)))) + X * (C * ((M * E - E * M) * (C * (X * D)))) +
        (X * E - E * X) * (C * (M * (C * (X * D))))) =
      X * C * M * (C * E - E * C) * (X * D) + X * (C * E - E * C) * (M * C * X * D) := by
    noncomm_ring
  rw [h₁, h, sub_self, mul_zero, zero_mul, mul_zero, zero_mul, add_zero]

private theorem sandwich_gain {X A B Q : Module.End ℂ 𝓢(Space, ℂ)} {x a β q : ℝ} (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hq : 0 ≤ q) (hX : ∀ s, WaveGainAt s (-1) x X)
    (hA : WaveGainAt 1 0 a A) (hB : WaveGainAt (-1) 0 β B) (hQ : WaveGainAt (-1) 2 q Q) :
    WaveGainAt 0 0 (x * (a * (q * (β * x)))) (X * (A * Q * B) * X) := by
  have h₁ := WaveGainAt.comp (s := 0) (g := 0) (h := -1) (by norm_num; exact hB) (hX 0) hβ
  have h₂ := WaveGainAt.comp (s := 0) (g := 2) (h := 0 + -1) (by norm_num; exact hQ) h₁ hq
  have h₃ := WaveGainAt.comp (s := 0) (g := 0) (h := 2 + (0 + -1)) (by norm_num; exact hA) h₂ ha
  have h₄ := WaveGainAt.comp (s := 0) (g := -1) (h := 0 + (2 + (0 + -1))) (hX _) h₃ hx
  have he : X * (A * Q * B) * X = X * (A * (Q * (B * X))) := by simp only [mul_assoc]
  rw [he]
  exact h₄

section Commutator

variable {M : Module.End ℂ 𝓢(Space, ℂ)} {b G : ℝ} {c : Space → ℂ}

private theorem cutoff_commutator (hc : c.HasTemperateGrowth)
    (hG : ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j c y‖ ≤ G) (j : Fin 3) :
    WaveGainOn (-3) 3 0 (27 * G)
      (wavePacketMomentum j * (CM c).toLinearMap - (CM c).toLinearMap * wavePacketMomentum j) := by
  have h := waveGainOn_momentum_mul_commutator 3 (b[j]) hc fun i hi y => hG (i + 1) (by omega) y
  rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j, one_mul] at h
  exact fun s hs hs' => (h s (by omega) (by omega)).mono le_rfl (le_of_eq (by ring))

/-- Lemma 5.5, (5.31): the operator of one harmonic commutes with a flat momentum up to a bounded
operator. -/
theorem waveGainAt_momentum_harmonic_commutator (hM : WavePacketMiddleGains M b)
    (hc : c.HasTemperateGrowth) (hG : ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j c y‖ ≤ G) (j : Fin 3) :
    WaveGainAt 0 0 (3 * 27 ^ 2 * (2 * Real.pi) ^ 2 * G ^ 2 * b)
      (wavePacketMomentum j * wavePacketSandwich M c -
        wavePacketSandwich M c * wavePacketMomentum j) := by
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG 0 (by norm_num) 0)
  have hb := hM.nonneg
  let C : End := (CM c).toLinearMap
  let D : End := wavePacketMomentum j
  have hC : WaveGainOn (-3) 3 0 (27 * G) C :=
    waveGainOn_wavePacketCutoff hc fun j hj => hG j (by omega)
  have hDC : WaveGainOn (-3) 3 0 (27 * G) (D * C - C * D) := cutoff_commutator hc hG j
  have hDM : WaveGainOn (-4) 2 2 b (D * M - M * D) := hM.momentum j
  have hXD : D * wavePacketX = wavePacketX * D := (commute_wavePacketX_wavePacketMomentum j).eq.symm
  have he := momentum_sandwich (X := wavePacketX) (C := C) (M := M) (D := D) hXD
  change WaveGainAt 0 0 _ (D * (wavePacketX * (C * M * C) * wavePacketX) -
    wavePacketX * (C * M * C) * wavePacketX * D)
  rw [he]
  have hG' : 0 ≤ 27 * G := by positivity
  have hX (s : ℤ) : WaveGainAt s (-1) (2 * Real.pi) wavePacketX :=
    fun v => waveGain_wavePacketX s v
  have hπ : 0 ≤ 2 * Real.pi := Real.two_pi_pos.le
  have h := ((sandwich_gain hπ hG' hG' hb hX (hDC 1 (by norm_num) (by norm_num))
    (hC (-1) (by norm_num) (by norm_num)) (hM.gain (-1) (by norm_num) (by norm_num))).add
    (sandwich_gain hπ hG' hG' hb hX (hC 1 (by norm_num) (by norm_num))
      (hC (-1) (by norm_num) (by norm_num)) (hDM (-1) (by norm_num) (by norm_num)))).add
    (sandwich_gain hπ hG' hG' hb hX (hC 1 (by norm_num) (by norm_num))
      (hDC (-1) (by norm_num) (by norm_num)) (hM.gain (-1) (by norm_num) (by norm_num)))
  exact h.mono le_rfl (le_of_eq (by ring))

/-- Lemma 5.5, step 1 of the proof: the commutator of the operator of one harmonic with a bounded
smooth coefficient, composed with a flat momentum, is bounded in `L²` by the derivatives of order
one to ten of the coefficient. -/
theorem waveGainAt_harmonic_coefficient_commutator (hM : WavePacketMiddleGains M b)
    (hc : c.HasTemperateGrowth) (hG : ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j c y‖ ≤ G)
    {g : Space → ℂ} (hg : g.HasTemperateGrowth) {Ka δ : ℝ} (hKa : ∀ x, ‖g x‖ ≤ Ka) (hδ : 0 ≤ δ)
    (hgd : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ δ) (j : Fin 3) :
    WaveGainAt 0 0 (3 * 27 ^ 3 * (2 * Real.pi) ^ 3 * G ^ 2 * b * δ)
      ((wavePacketSandwich M c * (CM g).toLinearMap -
        (CM g).toLinearMap * wavePacketSandwich M c) * wavePacketMomentum j) := by
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG 0 (by norm_num) 0)
  have hb := hM.nonneg
  let C : End := (CM c).toLinearMap
  let E : End := (CM g).toLinearMap
  let D : End := wavePacketMomentum j
  let X : End := wavePacketX
  let π₂ : ℝ := 2 * Real.pi
  have hπ : 0 ≤ π₂ := Real.two_pi_pos.le
  have hπ₁ : 1 ≤ π₂ := by dsimp only [π₂]; linarith only [Real.two_le_pi]
  have hC : WaveGainOn (-3) 3 0 (27 * G) C :=
    waveGainOn_wavePacketCutoff hc fun j hj => hG j (by omega)
  have hXE : WaveGainOn (-3) 3 0 (27 * δ) (X * E - E * X) := by
    have h := waveGainOn_momentum_mul_commutator 3 (b[0]) hg
      fun i hi y => hgd (i + 1) (by omega) (by omega) y
    rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0, one_mul] at h
    exact fun s hs hs' => (h s (by omega) (by omega)).mono le_rfl (le_of_eq (by ring))
  have hME : WaveGainOn (-4) 1 3 (b * δ) (M * E - E * M) := hM.smooth hg hKa hδ hgd
  have hX (s : ℤ) : WaveGainAt s (-1) π₂ X := fun v => waveGain_wavePacketX s v
  have hD (s : ℤ) : WaveGainAt s (-1) π₂ D := fun v => waveGain_wavePacketMomentum j s v
  have hCE : C * E = E * C := (mul_wavePacket_commute hc hg).eq
  have he := coefficient_sandwich (X := X) (C := C) (M := M) (D := D) (E := E) hCE
  have hG' : 0 ≤ 27 * G := by positivity
  have hδ' : 0 ≤ 27 * δ := by positivity
  have hbδ : 0 ≤ b * δ := mul_nonneg hb hδ
  have hM₁ := hM.gain (-1) (by norm_num) (by norm_num)
  have hM₂ := hM.gain (-2) (by norm_num) (by norm_num)
  have h₁ : WaveGainAt 0 0 (π₂ * (27 * G * (b * (27 * G * (27 * δ * π₂)))))
      (X * (C * (M * (C * ((X * E - E * X) * D))))) := by
    have a₁ := WaveGainAt.comp (s := 0) (g := 0) (h := -1)
      (hXE (0 + -1) (by norm_num) (by norm_num)) (hD 0) hδ'
    have a₂ := WaveGainAt.comp (s := 0) (g := 0) (h := 0 + -1)
      (hC _ (by norm_num) (by norm_num)) a₁ hG'
    have a₃ := WaveGainAt.comp (s := 0) (g := 2) (h := 0 + (0 + -1)) (by norm_num; exact hM₁) a₂ hb
    have a₄ := WaveGainAt.comp (s := 0) (g := 0) (h := 2 + (0 + (0 + -1)))
      (hC _ (by norm_num) (by norm_num)) a₃ hG'
    have a₅ := WaveGainAt.comp (s := 0) (g := -1) (h := 0 + (2 + (0 + (0 + -1)))) (hX _) a₄ hπ
    exact a₅
  have b₁ := WaveGainAt.comp (s := 0) (g := -1) (h := -1) (hX _) (hD 0) hπ
  have b₂ := WaveGainAt.comp (s := 0) (g := 0) (h := -1 + -1)
    (hC _ (by norm_num) (by norm_num)) b₁ hG'
  have h₂ : WaveGainAt 0 0 (π₂ * (27 * G * (b * δ * (27 * G * (π₂ * π₂)))))
      (X * (C * ((M * E - E * M) * (C * (X * D))))) := by
    have a₃ := WaveGainAt.comp (s := 0) (g := 3) (h := 0 + (-1 + -1))
      (hME _ (by norm_num) (by norm_num)) b₂ hbδ
    have a₄ := WaveGainAt.comp (s := 0) (g := 0) (h := 3 + (0 + (-1 + -1)))
      (hC _ (by norm_num) (by norm_num)) a₃ hG'
    have a₅ := WaveGainAt.comp (s := 0) (g := -1) (h := 0 + (3 + (0 + (-1 + -1)))) (hX _) a₄ hπ
    exact a₅
  have h₃ : WaveGainAt 0 0 (27 * δ * (27 * G * (b * (27 * G * (π₂ * π₂)))))
      ((X * E - E * X) * (C * (M * (C * (X * D))))) := by
    have a₃ := WaveGainAt.comp (s := 0) (g := 2) (h := 0 + (-1 + -1)) (by norm_num; exact hM₂) b₂ hb
    have a₄ := WaveGainAt.comp (s := 0) (g := 0) (h := 2 + (0 + (-1 + -1)))
      (hC _ (by norm_num) (by norm_num)) a₃ hG'
    have a₅ := WaveGainAt.comp (s := 0) (g := 0) (h := 0 + (2 + (0 + (-1 + -1))))
      (hXE _ (by norm_num) (by norm_num)) a₄ hδ'
    exact a₅
  change WaveGainAt 0 0 _ ((X * (C * M * C) * X * E - E * (X * (C * M * C) * X)) * D)
  rw [he]
  refine ((h₁.add h₂).add h₃).mono le_rfl ?_
  have hq : 0 ≤ G ^ 2 * b * δ := by positivity
  have h₄ : π₂ ^ 2 ≤ π₂ ^ 3 := pow_le_pow_right₀ hπ₁ (by norm_num)
  have h₅ : (27 : ℝ) ^ 2 ≤ 27 ^ 3 := by norm_num
  calc
    _ = (2 * (27 ^ 3 * π₂ ^ 2) + 27 ^ 2 * π₂ ^ 3) * (G ^ 2 * b * δ) := by ring
    _ ≤ (2 * (27 ^ 3 * π₂ ^ 3) + 27 ^ 3 * π₂ ^ 3) * (G ^ 2 * b * δ) := by gcongr
    _ = _ := by dsimp only [π₂]; ring

end Commutator

end NLW
