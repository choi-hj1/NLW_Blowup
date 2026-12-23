module

public import NLW.Oscillator.InstabilityIntervals
public import Mathlib.LinearAlgebra.Matrix.PosDef

import NLW.Oscillator.AngleExistence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise positivity for simultaneous narrow Hill tests

The disjoint closed gap intervals ensure that at each frequency at most one
cutoff contributes. Multiplying the gap lower bound by the test weight then
gives exactly the square of the scalar localization weight.
-/

public section

open Set WithLp
open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The angle derivative of a Hill test form plus the two generator terms
from differentiating its pairing along the Hill system. -/
@[expose] noncomputable def hillFormCovariantDerivative
    (V : ℝ → ℝ) (S : ℝ → Mat) (k θ : ℝ) : Mat :=
  let A := scaledHillGenerator k (V θ)
  deriv S θ + Aᵀ * S θ + S θ * A

private theorem isSymm_hillFormCovariantDerivative {V : ℝ → ℝ} {S : ℝ → Mat}
    {k θ : ℝ} (hd : DifferentiableAt ℝ S θ) (hs : ∀ t, (S t).IsSymm) :
    (hillFormCovariantDerivative V S k θ).IsSymm := by
  have hd' : HasDerivAt (fun t i j => S t i j) (fun i j => deriv S θ i j) θ := hd.hasDerivAt
  have hdS : (deriv S θ).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have h₁ := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd' j) i
    have h₂ := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd' i) j
    rw [show (fun t => S t j i) = (fun t => S t i j) from
      funext fun t => (hs t).apply i j] at h₁
    exact h₁.unique h₂
  let A := scaledHillGenerator k (V θ)
  change (deriv S θ + Aᵀ * S θ + S θ * A).IsSymm
  rw [add_assoc, ← show (S θ * A)ᵀ = Aᵀ * S θ by rw [Matrix.transpose_mul, (hs θ).eq]]
  exact hdS.add (Matrix.isSymm_transpose_add_self _)

private theorem mem_wide_gap_of_cutoff_ne_zero {χ : ℝ → ℝ} {n w k : ℝ}
    (hw : 0 < w) (hχ : ∀ x, 3 ≤ |x| → χ x = 0) (hne : χ ((k - n) / w) ≠ 0) :
    k ∈ Icc (n - 4 * w) (n + 4 * w) := by
  have hlt := lt_of_not_ge (fun hx => hne (hχ _ hx))
  rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw] at hlt
  obtain ⟨hl, hr⟩ := abs_lt.mp hlt
  exact ⟨by linarith, by linarith⟩

/-- Pointwise positive-semidefinite comparison for a finite active set.
The gap form and its coercivity are used on the closed radius-four intervals.
The cutoff vanishes at and beyond normalized distance three. The coefficient
is exactly the single-gap coercivity constant, also when all cutoffs vanish. -/
theorem narrow_hill_sum_posSemidef {ι : Type*} (s : Finset ι)
    {V : ℝ → ℝ} {S : ι → ℝ → ℝ → Mat} {n w : ι → ℝ} {c k θ : ℝ}
    (χ : ℝ → ℝ) (ψ : ι → ℝ) (hχ : ∀ x, 3 ≤ |x| → χ x = 0)
    (hw : ∀ j ∈ s, 0 < w j)
    (hdisj : (↑s : Set ι).Pairwise fun i j =>
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (hgap : ∀ j ∈ s, k ∈ Icc (n j - 4 * w j) (n j + 4 * w j) →
      DifferentiableAt ℝ (S j k) θ ∧ (∀ t, (S j k t).IsSymm) ∧
      ∀ x : Fin 2 → ℝ, c * w j * ‖toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ (hillFormCovariantDerivative V (S j k) k θ *ᵥ x)) :
    let χj := fun j => χ ((k - n j) / w j)
    let Q := ∑ j ∈ s, ψ j / w j ^ 2 * χj j
    ((∑ j ∈ s, (ψ j ^ 2 / w j ^ 5 * χj j ^ 2) •
      hillFormCovariantDerivative V (S j k) k θ) - (c * Q ^ 2) • (1 : Mat)).PosSemidef := by
  classical
  intro χj Q
  let a := fun j => ψ j ^ 2 / w j ^ 5 * χj j ^ 2
  let q := fun j => ψ j / w j ^ 2 * χj j
  let G := fun j => hillFormCovariantDerivative V (S j k) k θ
  change ((∑ j ∈ s, a j • G j) - (c * (∑ j ∈ s, q j) ^ 2) • (1 : Mat)).PosSemidef
  by_cases hs : ∃ j ∈ s, χj j ≠ 0
  · obtain ⟨j, hj, hjχ⟩ := hs
    have hjk := mem_wide_gap_of_cutoff_ne_zero (hw j hj) hχ hjχ
    have hz (i : ι) (hi : i ∈ s) (hij : i ≠ j) : χj i = 0 := by
      by_contra hne
      exact (Set.disjoint_left.mp (hdisj hi hj hij))
        (mem_wide_gap_of_cutoff_ne_zero (hw i hi) hχ hne) hjk
    rw [Finset.sum_eq_single_of_mem j hj (fun i hi hij => by simp [a, hz i hi hij]),
      Finset.sum_eq_single_of_mem j hj (fun i hi hij => by simp [q, hz i hi hij])]
    obtain ⟨hd, hsymm, hcoer⟩ := hgap j hj hjk
    have hwj := (hw j hj).le
    have ha : 0 ≤ a j := by
      dsimp [a]
      positivity
    have hscale : a j * (c * w j) = c * q j ^ 2 := by
      dsimp [a, q]
      field_simp [(hw j hj).ne']
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.isHermitian_iff_isSymm.mpr
        (((isSymm_hillFormCovariantDerivative hd hsymm).smul (a j)).sub
          (Matrix.isSymm_one.smul (c * q j ^ 2)))
    · intro x
      have hx : x ⬝ᵥ x = ‖toLp 2 x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [dotProduct, pow_two]
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, hx]
      simpa only [smul_eq_mul, sub_nonneg, ← hscale, mul_assoc] using
        mul_le_mul_of_nonneg_left (hcoer x) ha
  · have hz (i : ι) (hi : i ∈ s) : χj i = 0 :=
      not_ne_iff.mp (fun hne => hs ⟨i, hi, hne⟩)
    rw [Finset.sum_eq_zero (fun i hi => by simp [a, hz i hi]),
      Finset.sum_eq_zero (fun i hi => by simp [q, hz i hi])]
    simpa using (Matrix.PosSemidef.zero : (0 : Mat).PosSemidef)

/-- For every sufficiently large odd power, the normalized oscillator's actual centered gap forms
from Theorem 4 yield the simultaneous matrix lower bound for every finite set of gap indices and all
frequencies and angles. The same widths have the inverse-center upper bound used in the transition
estimate. -/
theorem exists_oscillator_narrow_hill_positivity :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        ∀ (hP : ∀ θ, HasDerivAt P (v θ) θ),
        (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        let hV : Continuous V :=
          continuous_const.mul ((continuous_iff_continuousAt.mpr
            fun θ => (hP θ).continuousAt).pow _)
        ∃ (n w σ : ℕ → ℝ) (c₀ c C : ℝ),
          0 < c₀ ∧ 0 < c ∧ 0 < C ∧ (∀ j, σ j ^ 2 = 1) ∧
          (∀ j, 0 < n j ∧ 0 < w j ∧ w j ≤ C / n j) ∧
          (∀ (s : Finset ℕ) (χ : ℝ → ℝ) (ψ : ℕ → ℝ),
            (∀ x, 3 ≤ |x| → χ x = 0) → ∀ k θ,
            let χj := fun j => χ ((k - n j) / w j)
            let Q := ∑ j ∈ s, ψ j / w j ^ 2 * χj j
            ((∑ j ∈ s, (ψ j ^ 2 / w j ^ 5 * χj j ^ 2) •
              hillFormCovariantDerivative V (centeredPeriodicHillForm k (σ j) (w j / c₀) hV)
                k θ) - (c * Q ^ 2) • (1 : Mat)).PosSemidef) := by
  obtain ⟨_, _, c₀, hc₀, p₀, hp₀, hgaps⟩ := exists_oscillator_instability_intervals
  refine ⟨p₀, hp₀, ?_⟩
  intro p P v hp hlarge hP hv hP₀ hv₀ hleast V hV
  let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  have hη : 0 < η := Real.sqrt_pos_of_pos (by positivity)
  have hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) :=
    Real.sq_sqrt (by positivity)
  obtain ⟨_, _, _, n, w, σ, S, c, C, _, hc, hC, _, _, hn, _, hn₀, _, _, _, hdisj, hgap⟩ :=
    hgaps hp hlarge hη hscale hP hv hP₀ hv₀ hleast
  have hform (j : ℕ) :
      S j = fun k => centeredPeriodicHillForm k (σ j) (w j / c₀) hV := by
    obtain ⟨_, hwheight, _, _, _, _, _, _, hS, _, _, _⟩ := hgap j
    rw [hwheight, mul_div_cancel_left₀ _ hc₀.ne']
    exact hS
  refine ⟨n, w, σ, c₀, c, C, hc₀, hc, hC, fun j => (hgap j).2.2.2.2.2.2.1, ?_, ?_⟩
  · intro j
    exact ⟨(by norm_num : (0 : ℝ) < 2 / 3).trans_le
      (hn₀.1.trans (hn.monotone (Nat.zero_le j))), (hgap j).2.2.1, (hgap j).2.2.2.2.1⟩
  · intro s χ ψ hχ k θ
    apply narrow_hill_sum_posSemidef s χ ψ hχ (fun j _ => (hgap j).2.2.1)
      (fun _ _ _ _ hij => hdisj hij)
    intro j _ hk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hinside⟩ := hgap j
    obtain ⟨_, _, _, hsmooth, _, hsymm, hbound⟩ := hinside k hk
    rw [hform j] at hsmooth hsymm hbound
    exact ⟨hsmooth.differentiable (by decide) θ, hsymm, hbound θ⟩

/-- On the high-frequency tail where the width is at most the center, the
transition quotient is bounded by `2 * D * (n * w)`. -/
theorem narrow_transition_quotient_le_mul_center_width {n w k D T : ℝ}
    (hw : 0 < w) (hwn : w ≤ n) (hk : |k - n| ≤ w)
    (hD : 0 ≤ D) (hT : |T| ≤ D * (k / w)) :
    |T / (w ^ 2)⁻¹| ≤ 2 * D * (n * w) := by
  have hk' : k ≤ 2 * n := by linarith only [(abs_le.mp hk).2, hwn]
  rw [div_inv_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg w)]
  calc
    |T| * w ^ 2 ≤ D * (k / w) * w ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg w)
    _ = D * (k * w) := by field_simp [hw.ne']
    _ ≤ D * (2 * n * w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk' hw.le) hD
    _ = 2 * D * (n * w) := by ring

/-- On the transition strip, dividing a term bounded by `D * k / w` by
`w⁻²` gives a bound by `D * (C + 1)`. The inverse-center width estimate
controls `n * w`, and the error from replacing `k` by `n` costs at most
`w² ≤ 1`. The closed transition endpoints are included. -/
theorem narrow_transition_quotient_le {n w k C D T : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hw₁ : w ≤ 1) (hwC : w ≤ C / n)
    (hk : |k - n| ≤ w) (hD : 0 ≤ D) (hT : |T| ≤ D * (k / w)) :
    |T / (w ^ 2)⁻¹| ≤ D * (C + 1) := by
  have hnw : n * w ≤ C := by
    rw [mul_comm]
    exact (le_div_iff₀ hn).mp hwC
  have hkw : k * w ≤ C + 1 := by
    calc
      k * w ≤ (n + w) * w := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hk).2]) hw.le
      _ = n * w + w * w := add_mul _ _ _
      _ ≤ C + 1 := add_le_add hnw (by simpa using mul_le_mul hw₁ hw₁ hw.le zero_le_one)
  rw [div_inv_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg w)]
  calc
    |T| * w ^ 2 ≤ D * (k / w) * w ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg w)
    _ = D * (k * w) := by field_simp [hw.ne']
    _ ≤ D * (C + 1) := mul_le_mul_of_nonneg_left hkw hD

end NLW
