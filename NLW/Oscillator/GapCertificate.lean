module

public import NLW.Oscillator.GapBasis
public import NLW.Oscillator.GapPositivity

import NLW.Oscillator.GapLift
import NLW.Oscillator.GapLipschitz
import NLW.Oscillator.HillPeriod
import NLW.Oscillator.Symmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Gap bounds for the normalized oscillator

At an integer phase center, the imaginary reflected amplitude fixes a signed
swap form for the entire frequency interval. Uniform bounds for the phase and
the transfer entries give a radius proportional to the reflected amplitude.
-/

public section

open scoped Matrix

namespace NLW

/-- For sufficiently large dilation, every positive integer phase center of the
normalized odd-power oscillator with reflected modulus `0 < h ≤ 1/10` has a
closed interval of radius `4 * c * h` on which the real period transfer has
absolute trace greater than two. The signed swap is fixed by the reflected
coefficient at the center. Its increment is bounded below by `h / 2` times the
squared Euclidean length, and the transfer changes squared lengths by factors
between `1 / 4` and `4`. Both the dilation threshold and `c` are numerical. -/
theorem exists_oscillator_gap_certificate :
    ∃ c > (0 : ℝ), ∃ (η₀ : ℝ) (hη₀ : 0 < η₀), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hlarge : η₀ ≤ η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
      let hη : 0 < η := hη₀.trans_le hlarge
      let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
        hP hv hP₀ hv₀ hleast
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
      let hV : Continuous (fun t => (p : ℝ) * P t ^ (p - 1)) :=
        continuous_const.mul (hPc.pow _)
      let A := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
      let F := fun k => k + phaseArgument A (k / η) / Real.pi
      let M := fun k => normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)
      ∀ (n : ℕ) (k₀ : ℝ), 0 < k₀ → F k₀ = n →
        let u := k₀ / η
        let B := transferB u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
        let h := ‖B‖
        0 < h → h ≤ 1 / 10 →
        ∃ σ : ℝ, σ ^ 2 = 1 ∧ (-1 : ℝ) ^ n * σ * h = B.im ∧
          ∀ k, |k - k₀| ≤ 4 * c * h →
            1 / 2 ≤ k ∧ (M k).det = 1 ∧ (gapForm σ (M k)).PosDef ∧ 2 < |(M k).trace| ∧
              ∀ x : Fin 2 → ℝ,
                h / 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (gapForm σ (M k) *ᵥ x) ∧
                  (x 0 ^ 2 + x 1 ^ 2) / 4 ≤ (M k *ᵥ x) 0 ^ 2 + (M k *ᵥ x) 1 ^ 2 ∧
                  (M k *ᵥ x) 0 ^ 2 + (M k *ᵥ x) 1 ^ 2 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2) := by
  obtain ⟨_, _, η₁, _, hLift⟩ := exists_pulse_gap_lift
  obtain ⟨L, hL, hLip⟩ := exists_oscillator_period_transfer_lipschitz
  let r : ℝ := 1 / 6
  let c₀ : ℝ := min (10 * r) ((1 / 8) / (L + 1))
  have hr : 0 < r := by norm_num [r]
  have hc₀ : 0 < c₀ :=
    lt_min (mul_pos (by norm_num) hr) (div_pos (by norm_num) (add_pos hL zero_lt_one))
  refine ⟨c₀ / 4, div_pos hc₀ (by norm_num), max 1 η₁,
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro p P v η hp hp₃ hlarge hscale hP hv hP₀ hv₀ hleast hp₁ hη hends hPc hV A F M
    n k₀ hk₀ hcenter u B h hh hsmall
  have hη₁ : η₁ ≤ η := (le_max_right _ _).trans hlarge
  have hηone : 1 ≤ η := (le_max_left _ _).trans hlarge
  obtain ⟨_, _, _, _, hFzero, _, _, hsecant, _, _⟩ :=
    hLift hp hp₃ hη hη₁ hscale hP hv hP₀ hv₀ hleast
  change F 0 = 1 at hFzero
  have hstep : k₀ / 2 ≤ F k₀ - F 0 ∧ F k₀ - F 0 ≤ (3 / 2) * k₀ := by
    simpa only [sub_zero] using hsecant 0 k₀ le_rfl hk₀.le
  rw [hFzero, hcenter] at hstep
  have hn : 1 < (n : ℝ) := by linarith only [hstep.1, hk₀]
  have hnNat : 2 ≤ n := by exact_mod_cast hn
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hnNat
  have hk₀lower : 2 / 3 ≤ k₀ := by linarith only [hstep.2, hn₂]
  have hk_lower (k : ℝ) (hk : |k - k₀| ≤ r) : 1 / 2 ≤ k := by
    have hleft : -(1 / 6 : ℝ) ≤ k - k₀ := (abs_le.mp hk).1
    linarith only [hleft, hk₀lower]
  let τ : ℝ := (-1) ^ n
  have hτ : τ ^ 2 = 1 := by
    change ((-1 : ℝ) ^ n) ^ 2 = 1
    rw [← pow_mul, mul_comm n, pow_mul]
    norm_num
  have hmat : M k₀ = !![τ * Real.sqrt (1 + h ^ 2), B.im; B.im, τ * Real.sqrt (1 + h ^ 2)] :=
    oscillator_period_transfer_at_phase_center hp hp₁ hη hscale hP hv hP₀ hv₀ hleast hk₀ hcenter
  obtain ⟨b, hb⟩ := transfer_b_mem_imaginary_of_reflection u
    (det_pulse_hill_transfer hp₁ hη hPc hends.1 hends.2)
    (pulse_hill_transfer_reflection hp₁ hη hPc hends.1 hends.2 (oscillator_even hP hv hv₀))
  have hbre : B.re = 0 := by
    change B = Complex.I * (b : ℂ) at hb
    rw [hb]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero]
  have habs : |B.im| = h := Complex.abs_im_eq_norm.mpr hbre
  have himSq : B.im ^ 2 = h ^ 2 := by rw [← sq_abs, habs]
  let σ := τ * (B.im / h)
  have hσ : σ ^ 2 = 1 := by
    change (τ * (B.im / h)) ^ 2 = 1
    rw [mul_pow, hτ, one_mul, div_pow, himSq, div_self (pow_ne_zero _ hh.ne')]
  have hentry : τ * σ * h = B.im := by
    change τ * (τ * (B.im / h)) * h = B.im
    rw [← mul_assoc τ τ, ← sq, hτ, one_mul, div_mul_cancel₀ _ hh.ne']
  have hdet (k : ℝ) (hk : |k - k₀| ≤ r) : (M k).det = 1 :=
    det_normalized_hill_transfer hV ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hk_lower k hk)).ne'
  have hdiag (i : Fin 2) : M k₀ i i = τ * Real.sqrt (1 + h ^ 2) := by
    rw [hmat]
    fin_cases i <;> rfl
  have hoff (i j : Fin 2) (hij : i ≠ j) : M k₀ i j = τ * σ * h := by
    rw [hmat, hentry]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl
  have hlip (k : ℝ) (hk : |k - k₀| ≤ r) (i j : Fin 2) :
      |M k i j - M k₀ i j| ≤ L * |k - k₀| :=
    hLip hp hp₃ hηone hscale hP hv hP₀ hv₀ hleast k k₀
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hk_lower k hk)) hk₀ i j
  obtain ⟨_, hbounds⟩ :=
    gap_matrix_bounds_on_frequency_neighborhood hr hL.le hσ hτ hh hsmall hdet hdiag hoff hlip
  refine ⟨σ, hσ, hentry, fun k hk => ?_⟩
  rw [show 4 * (c₀ / 4) = c₀ by ring] at hk
  have hkr : |k - k₀| ≤ r := calc
    |k - k₀| ≤ c₀ * h := hk
    _ ≤ (10 * r) * h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le
    _ ≤ (10 * r) * (1 / 10) := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (by norm_num) hr.le)
    _ = r := by ring
  exact ⟨hk_lower k hkr, hdet k hkr, hbounds k hk⟩

end NLW
