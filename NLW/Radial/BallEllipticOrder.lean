module

public import NLW.Radial.BallEllipticWord

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reductions of the time derivatives in the ball

Section 5.5 (the elliptic part of (5.44)). This module defines the square integrals on the ball used
by the interior estimate, and proves two reductions for a letter system with constant `A ≥ 1` and a
measurable weight. The integrals of the derivatives of order at most one of `D^n Y^b f`, `n + |b| ≤
m + 1`, `|b| ≤ m`, are bounded by the first-order quantities `Y^b f, ∇ Y^b f, D Y^b f`, `|b| ≤ m`
(`word_base_le`). The integrals of the derivatives `∇^i D^n Y^b (L f)` of the differentiated source
are bounded by the source quantities `∇^i Y^b (L f)`, `i + |b| < m` (`word_source_le`). The spatial
elliptic estimate, which controls the higher spatial derivatives, is a separate step and is not
proved here.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

variable {J : Type*} [Fintype J]

/-- The square integral of `f`, `∇ f` and `D f`, as in (5.20). -/
@[expose] noncomputable def ballEnergyIntegral (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (R : ℝ)
    (D : Derivation ℝ Ball Ball) (u : Ball) : ℝ≥0∞ :=
  ballJetIntegral σ w R 1 u + ballJetIntegral σ w R 0 (D u)

/-- The square integral of all derivatives `∇^i D^n u`, `i + n ≤ M`. -/
@[expose] noncomputable def ballFamilyIntegral (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (R : ℝ)
    (D : Derivation ℝ Ball Ball) (M : ℕ) (u : Ball) : ℝ≥0∞ :=
  ∑ n ∈ range (M + 1), ballJetIntegral σ w R (M - n) (D^[n] u)

/-- The square integral of all derivatives `∇^i D^n Y^b f`, `i + n + |b| ≤ m + 1`, `|b| ≤ m`. -/
@[expose] noncomputable def ballFullIntegral (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (R : ℝ)
    (D : Derivation ℝ Ball Ball) (Y : J → Derivation ℝ Ball Ball) (m : ℕ) (f : Ball) : ℝ≥0∞ :=
  ∑ k ∈ range (m + 1), ballWordSum Y (ballFamilyIntegral σ w R D (m + 1 - k)) k f

/-- The square integral of `Y^b f, ∇ Y^b f, D Y^b f`, `|b| ≤ m`. -/
@[expose] noncomputable def ballTangentialIntegral (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (R : ℝ)
    (D : Derivation ℝ Ball Ball) (Y : J → Derivation ℝ Ball Ball) (m : ℕ) (f : Ball) : ℝ≥0∞ :=
  ∑ k ∈ range (m + 1), ballWordSum Y (ballEnergyIntegral σ w R D) k f

/-- The square integral of the derivatives `∇^i Y^b h`, `i + |b| < m`, of a source. -/
@[expose] noncomputable def ballSourceIntegral (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (R : ℝ)
    (Y : J → Derivation ℝ Ball Ball) (m : ℕ) (h : Ball) : ℝ≥0∞ :=
  ∑ k ∈ range m, ballWordSum Y (ballJetIntegral σ w R (m - 1 - k)) k h

section Algebra

variable {σ : Measure (ℝ × ℝ)} {w : Space → ℝ} {R : ℝ} {L : Ball →ₗ[ℝ] Ball}
  {D : Derivation ℝ Ball Ball} {Y : J → Derivation ℝ Ball Ball} {c : J → ℝ} {A : ℝ}

private theorem jet_sum_le (h : IsBallLetterSystem L D Y c A) (hw : Measurable w) (j : ℕ)
    (u : J → Ball) : ballJetIntegral σ w R j (∑ i, c i • u i) ≤
      ENNReal.ofReal A * ∑ i, ballJetIntegral σ w R j (u i) :=
  (ballJetIntegral_sum_smul_le hw univ c u j).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal h.coeff) _)

private theorem energy_sum_le (h : IsBallLetterSystem L D Y c A) (hw : Measurable w) (u : J → Ball) :
    ballEnergyIntegral σ w R D (∑ i, c i • u i) ≤
      ENNReal.ofReal A * ∑ i, ballEnergyIntegral σ w R D (u i) := by
  have h₁ : D (∑ i, c i • u i) = ∑ i, c i • D (u i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => D.map_smul _ _
  unfold ballEnergyIntegral
  rw [h₁, Finset.sum_add_distrib, mul_add]
  exact add_le_add (jet_sum_le h hw 1 u) (jet_sum_le h hw 0 _)

private theorem pow_le_max_pow {n m : ℕ} (h : n ≤ m) (hA : 1 ≤ A) :
    ENNReal.ofReal A ^ n ≤ ENNReal.ofReal A ^ m :=
  pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr hA) h

private theorem word_iterate_le (h : IsBallLetterSystem L D Y c A) (hA : 1 ≤ A) {Φ : Ball → ℝ≥0∞}
    (hΦ : ∀ u : J → Ball, Φ (∑ j, c j • u j) ≤ ENNReal.ofReal A * ∑ j, Φ (u j)) {n k m : ℕ}
    (hn : n ≤ m) (f : Ball) : ballWordSum Y (fun u => Φ (D^[n] u)) k f ≤
      ENNReal.ofReal A ^ m * ballWordSum Y Φ (n + k) f := by
  refine (ballWordSum_mono Y (fun u => h.iterate_le hΦ n u) k f).trans ?_
  rw [ballWordSum_const_mul, ballWordSum_ballWordSum]
  exact mul_le_mul_left (pow_le_max_pow hn hA) _

private theorem base_le_energy (M : ℕ) (hM : 1 ≤ M) (u : Ball) :
    ∑ n ∈ range (M + 1), ballJetIntegral σ w R (min 1 (M - n)) (D^[n] u) ≤
      2 * ∑ n ∈ range M, ballEnergyIntegral σ w R D (D^[n] u) := by
  rw [Finset.sum_range_succ, two_mul]
  refine add_le_add (Finset.sum_le_sum fun n hn => ?_) ?_
  · exact (ballJetIntegral_mono (min_le_left _ _) le_rfl _).trans le_self_add
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hM)
    rw [Nat.succ_eq_add_one, Nat.sub_self, Nat.min_zero, Function.iterate_succ_apply']
    exact le_add_self.trans (Finset.single_le_sum
      (f := fun n => ballEnergyIntegral σ w R D (D^[n] u)) (fun _ _ => zero_le)
      (Finset.mem_range.mpr N.lt_succ_self))

/-- The powers of `D` in the first-order terms are words: for `|b| = k ≤ m`, the
integrals of the derivatives of order `min 1 (m + 1 - k - n)` of `D^n Y^b f`,
`n ≤ m + 1 - k`, are bounded by `2 (m + 1) A ^ m` times the first-order integrals of the
words of length at most `m`. -/
theorem word_base_le (h : IsBallLetterSystem L D Y c A) (hA : 1 ≤ A) (hw : Measurable w) {m k : ℕ}
    (hk : k ≤ m) (f : Ball) :
    ballWordSum Y (fun u => ∑ n ∈ range (m + 1 - k + 1),
      ballJetIntegral σ w R (min 1 (m + 1 - k - n)) (D^[n] u)) k f ≤
      2 * (ENNReal.ofReal A ^ m * ballTangentialIntegral σ w R D Y m f) * (m + 1) := by
  refine (ballWordSum_mono Y (fun u => base_le_energy (m + 1 - k) (by omega) u) k f).trans ?_
  rw [ballWordSum_const_mul, ballWordSum_sum, mul_assoc]
  refine mul_le_mul_right ?_ _
  have h₁ : ∀ n ∈ range (m + 1 - k), ballWordSum Y (fun u => ballEnergyIntegral σ w R D (D^[n] u)) k f ≤
      ENNReal.ofReal A ^ m * ballTangentialIntegral σ w R D Y m f := by
    intro n hn
    rw [Finset.mem_range] at hn
    refine (word_iterate_le h hA (energy_sum_le h hw) (show n ≤ m by omega) f).trans
      (mul_le_mul_right ?_ _)
    exact Finset.single_le_sum (f := fun k => ballWordSum Y (ballEnergyIntegral σ w R D) k f)
      (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega))
  refine (Finset.sum_le_card_nsmul _ _ _ h₁).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_right ?_ _
  exact_mod_cast Nat.sub_le (m + 1) k

/-- The powers of `D` in the source are words: the integrals of the derivatives of
order `m + 1 - k - 2 - n` of `D^n L Y^b f`, `|b| = k`, `n < m + 1 - k - 1`, are bounded by
`(m + 1) A ^ m` times the source integral of `L f` of order `m`. -/
theorem word_source_le (h : IsBallLetterSystem L D Y c A) (hA : 1 ≤ A) (hw : Measurable w) {m k : ℕ}
    (f : Ball) :
    ballWordSum Y (fun u => ∑ n ∈ range (m + 1 - k - 1),
      ballJetIntegral σ w R (m + 1 - k - 2 - n) (D^[n] (L u))) k f ≤
      ENNReal.ofReal A ^ m * ballSourceIntegral σ w R Y m (L f) * (m + 1) := by
  rw [ballWordSum_sum]
  have h₁ : ∀ n ∈ range (m + 1 - k - 1),
      ballWordSum Y (fun u => ballJetIntegral σ w R (m + 1 - k - 2 - n) (D^[n] (L u))) k f ≤
        ENNReal.ofReal A ^ m * ballSourceIntegral σ w R Y m (L f) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have h₂ : ballWordSum Y (fun u => ballJetIntegral σ w R (m + 1 - k - 2 - n) (D^[n] (L u))) k f =
        ballWordSum Y (fun u => ballJetIntegral σ w R (m - 1 - (n + k)) (D^[n] u)) k (L f) := by
      unfold ballWordSum
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ballFieldWord_comm Y h.comm, show m + 1 - k - 2 - n = m - 1 - (n + k) by omega]
    rw [h₂]
    refine (word_iterate_le h hA (jet_sum_le h hw _) (show n ≤ m by omega) (L f)).trans
      (mul_le_mul_right ?_ _)
    exact Finset.single_le_sum
      (f := fun k => ballWordSum Y (ballJetIntegral σ w R (m - 1 - k)) k (L f))
      (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega))
  refine (Finset.sum_le_card_nsmul _ _ _ h₁).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_right ?_ _
  exact_mod_cast (by omega : m + 1 - k - 1 ≤ m + 1)

end Algebra

end NLW
