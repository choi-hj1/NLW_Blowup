module

public import NLW.Radial.WavePacketActualCommute

import all NLW.Angular.WaveMetricCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The angular operator of a chart and its words

Lemma 5.5, step 4 of the proof. In density coordinates the scaled negative spherical Laplacian of a
chart is the flat transverse square plus a finite sum of small coefficients times words in the two
flat transverse momenta. This file fixes these words and proves the gains of their commutators with
an operator whose commutators with the two momenta are known at two neighbouring orders.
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

/-- The two transverse momenta of the chart. -/
@[expose] noncomputable def wavePacketY (j : Fin 2) : End := (FM (m[b[j.succ]])).toLinearMap

/-- The word in the transverse momenta that a coefficient of the chart metric
multiplies: `∂ᵢ∂ⱼ = -YᵢYⱼ`, `∂ᵢ = iYᵢ`, and the identity. -/
@[expose] noncomputable def wavePacketWord : ChartMetricTerm → End
  | .second i j => -(wavePacketY i * wavePacketY j)
  | .first i => Complex.I • wavePacketY i
  | .zeroth => 1

/-- The order of the word of a metric term. -/
@[expose] def wavePacketDegree : ChartMetricTerm → ℤ
  | .second _ _ => 2
  | .first _ => 1
  | .zeroth => 0

/-- The finite list of the metric terms. -/
@[expose] def wavePacketTerm : (Fin 2 × Fin 2) ⊕ (Fin 2 ⊕ Unit) → ChartMetricTerm
  | .inl i => .second i.1 i.2
  | .inr (.inl i) => .first i
  | .inr (.inr _) => .zeroth

/-- The metric discrepancy of a chart: the extended coefficients times their words. -/
@[expose] noncomputable def wavePacketMetric (P : Space →L[ℝ] Plane) (R d : ℝ) : End :=
  ∑ t, (CM (liftedWaveMetricCoefficient P R d (wavePacketTerm t))).toLinearMap *
    wavePacketWord (wavePacketTerm t)

theorem wavePacketDegree_mem (t : ChartMetricTerm) :
    0 ≤ wavePacketDegree t ∧ wavePacketDegree t ≤ 2 := by
  cases t <;> simp [wavePacketDegree]

theorem wavePacketK_eq :
    wavePacketK = wavePacketY 0 * wavePacketY 0 + wavePacketY 1 * wavePacketY 1 := rfl

private theorem norm_wavePacket_basis (j : Fin 3) : ‖b[j]‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j

/-- The radial momentum loses one order, with constant `2π`. -/
theorem waveGain_wavePacketX : WaveGain p (-1) (2 * Real.pi) wavePacketX := by
  have h := wave_gain_momentum (b[0])
  rwa [norm_wavePacket_basis, mul_one] at h

/-- A transverse momentum loses one order, with constant `2π`. -/
theorem waveGain_wavePacketY (j : Fin 2) : WaveGain p (-1) (2 * Real.pi) (wavePacketY j) := by
  have h := wave_gain_momentum (b[j.succ])
  rwa [norm_wavePacket_basis, mul_one] at h

/-- The flat transverse square loses two orders. -/
theorem waveGain_wavePacketK : WaveGain p (-2) (2 * (2 * Real.pi) ^ 2) wavePacketK := by
  have h (j : Fin 2) := (waveGain_wavePacketY j).comp (waveGain_wavePacketY j) (by positivity)
  rw [wavePacketK_eq]
  exact fun s v => ((h 0).add (h 1) s v).trans_eq (by ring)

/-- Every word loses its order, with constant `(2π)²`. -/
theorem waveGain_wavePacketWord (t : ChartMetricTerm) :
    WaveGain p (-wavePacketDegree t) ((2 * Real.pi) ^ 2) (wavePacketWord t) := by
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  intro s v
  cases t with
  | second i j =>
    have h := (waveGain_wavePacketY i).comp (waveGain_wavePacketY j) (by positivity) s v
    change p (s + -2) (-(wavePacketY i * wavePacketY j) v) ≤ _
    rw [map_neg_eq_map]
    exact h.trans_eq (by ring)
  | first i =>
    change p (s + -1) (Complex.I • wavePacketY i v) ≤ _
    rw [map_smul_eq_mul, Complex.norm_I, one_mul]
    exact (waveGain_wavePacketY i s v).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hπ two_ne_zero) (apply_nonneg _ _))
  | zeroth =>
    change p (s + -0) v ≤ _
    rw [neg_zero, add_zero]
    exact le_mul_of_one_le_left (apply_nonneg _ _) (one_le_pow₀ hπ)

theorem commute_wavePacketX_wavePacketY (j : Fin 2) : Commute wavePacketX (wavePacketY j) :=
  commute_wavePacketX (waveMomentumSymbol_hasTemperateGrowth _)

/-- The radial momentum commutes with every word. -/
theorem commute_wavePacketX_wavePacketWord (t : ChartMetricTerm) :
    Commute wavePacketX (wavePacketWord t) := by
  cases t with
  | second i j =>
    exact ((commute_wavePacketX_wavePacketY i).mul_right
      (commute_wavePacketX_wavePacketY j)).neg_right
  | first i => exact (commute_wavePacketX_wavePacketY i).smul_right _
  | zeroth => exact Commute.one_right _

/-- The radial momentum commutes with the metric discrepancy of the chart. -/
theorem commute_wavePacketX_wavePacketMetric {P : Space →L[ℝ] Plane} (hP : ‖P‖ ≤ 1)
    (hP₀ : P (b[0]) = 0) {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R) :
    Commute wavePacketX (wavePacketMetric P R d) :=
  Commute.sum_right _ _ _ fun _ _ =>
    (commute_waveMomentum_liftedWaveMetricCoefficient P hP (b[0]) hP₀ hd hR _).mul_right
      (commute_wavePacketX_wavePacketWord _)

section Commutators

/-- Reversing a commutator does not change its gain. -/
theorem WaveGainAt.wavePacket_neg {s g : ℤ} {B : ℝ} {M N : End}
    (h : WaveGainAt s g B (M - N)) : WaveGainAt s g B (N - M) := by
  intro v
  rw [← neg_sub]
  change p (s + g) (-((M - N) v)) ≤ _
  rw [map_neg_eq_map]
  exact h v

/-- The commutator with a product of two first order operators loses one order. -/
theorem waveGainAt_product_commutator {A Y Z : End} {s g : ℤ} {a₁ a₂ y : ℝ} (ha₁ : 0 ≤ a₁)
    (hy : 0 ≤ y) (hY : WaveGainAt (s + g) (-1) y Y) (hZ : WaveGainAt s (-1) y Z)
    (hAY : WaveGainAt (s - 1) g a₁ (Y * A - A * Y)) (hAZ : WaveGainAt s g a₂ (Z * A - A * Z)) :
    WaveGainAt s (g - 1) (y * a₂ + a₁ * y) (Y * Z * A - A * (Y * Z)) := by
  have he : Y * Z * A - A * (Y * Z) = Y * (Z * A - A * Z) + (Y * A - A * Y) * Z := by
    noncomm_ring
  rw [he]
  have h₁ : WaveGainAt s (-1 + g) (y * a₂) (Y * (Z * A - A * Z)) := hY.comp hAZ hy
  have h₂ : WaveGainAt s (g + -1) (a₁ * y) ((Y * A - A * Y) * Z) :=
    WaveGainAt.comp (s := s) (g := g) (h := -1) (by rwa [← sub_eq_add_neg]) hZ ha₁
  rw [show g - 1 = g + -1 from rfl]
  rw [add_comm] at h₁
  exact h₁.add h₂

/-- The commutator of an operator with a metric word: one order more than the word,
measured by the commutators with the two transverse momenta at the orders `s`
and `s - 1`. -/
theorem waveGainAt_wavePacketWord_commutator {A : End} {s g : ℤ} {a : ℝ} (ha : 0 ≤ a)
    (h₀ : ∀ j, WaveGainAt s g a (wavePacketY j * A - A * wavePacketY j))
    (h₁ : ∀ j, WaveGainAt (s - 1) g a (wavePacketY j * A - A * wavePacketY j))
    (t : ChartMetricTerm) :
    WaveGainAt s (g + 1 - wavePacketDegree t) (4 * Real.pi * a)
      (A * wavePacketWord t - wavePacketWord t * A) := by
  have hπ : (1 : ℝ) ≤ 4 * Real.pi := by linarith only [Real.two_le_pi]
  have hy : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  cases t with
  | second i j =>
    have h := waveGainAt_product_commutator (s := s) (g := g) ha hy (waveGain_wavePacketY i (s + g))
      (waveGain_wavePacketY j s) (h₁ i) (h₀ j)
    have he : A * wavePacketWord (.second i j) - wavePacketWord (.second i j) * A =
        wavePacketY i * wavePacketY j * A - A * (wavePacketY i * wavePacketY j) := by
      change A * -(wavePacketY i * wavePacketY j) - -(wavePacketY i * wavePacketY j) * A = _
      noncomm_ring
    rw [he, show g + 1 - wavePacketDegree (.second i j) = g - 1 by
      change g + 1 - 2 = g - 1
      ring]
    exact h.mono le_rfl (by linarith only)
  | first i =>
    have he : A * wavePacketWord (.first i) - wavePacketWord (.first i) * A =
        Complex.I • (A * wavePacketY i - wavePacketY i * A) := by
      change A * (Complex.I • wavePacketY i) - (Complex.I • wavePacketY i) * A = _
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [he, show g + 1 - wavePacketDegree (.first i) = g by
      change g + 1 - 1 = g
      ring]
    refine ((h₀ i).wavePacket_neg.smul Complex.I).mono le_rfl ?_
    rw [Complex.norm_I, one_mul]
    exact le_mul_of_one_le_left ha hπ
  | zeroth =>
    intro v
    change p _ ((A * 1 - 1 * A) v) ≤ _
    rw [mul_one, one_mul, sub_self]
    change p _ (0 : S) ≤ _
    rw [map_zero]
    exact mul_nonneg (mul_nonneg (by positivity) ha) (apply_nonneg _ _)

/-- The commutator with the flat transverse square loses one order. -/
theorem waveGainOn_wavePacketK_commutator {A : End} {l u : ℤ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, WaveGainOn (l - 1) u 0 a (wavePacketY j * A - A * wavePacketY j)) :
    WaveGainOn l u (-1) (8 * Real.pi * a) (wavePacketK * A - A * wavePacketK) := by
  intro s hs hs'
  have hy : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h₁ (j : Fin 2) := waveGainAt_product_commutator (s := s) (g := 0) ha hy
    (waveGain_wavePacketY j (s + 0)) (waveGain_wavePacketY j s)
    (h j (s - 1) (by omega) (by omega)) (h j s (by omega) hs')
  have he : wavePacketK * A - A * wavePacketK =
      (wavePacketY 0 * wavePacketY 0 * A - A * (wavePacketY 0 * wavePacketY 0)) +
        (wavePacketY 1 * wavePacketY 1 * A - A * (wavePacketY 1 * wavePacketY 1)) := by
    rw [wavePacketK_eq]
    noncomm_ring
  rw [he]
  exact ((h₁ 0).add (h₁ 1)).mono le_rfl (by linarith only)

end Commutators

end NLW
