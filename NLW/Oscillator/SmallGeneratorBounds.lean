module

public import NLW.Oscillator.SmallChange

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for the small-frequency Hill generator

Energy conservation and the quarter-period zero control the displacement
relative to the Hill energy. The velocity average controls the lower left
entry, whose defect from rotation need not be small pointwise.
-/

public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator NNReal

namespace NLW

/-- The oscillator energy in the normalization of the small-frequency Hill change of basis. -/
@[expose] noncomputable def smallHillEnergy (p : ℕ) (P g : ℝ → ℝ) : ℝ :=
  (1 + oscillatorAlpha p) * oscillatorEnergy p (P 0) (g 0)

/-- The polynomial extension of the divided small-frequency generator minus unit rotation.
Its value at frequency zero is obtained by evaluating the same polynomial. -/
@[expose] noncomputable def smallHillGeneratorDefect (P g : ℝ → ℝ) (α E k t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![k * (α * P t) * g t / E, k ^ 2 * (α * P t) ^ 2 / E;
    1 - g t ^ 2 / E, -(k * (α * P t) * g t / E)]

/-- Restoring the unit rotation gives the coefficient of `k` in the changed
Hill system, with the same formula at zero. -/
theorem smallHillGeneratorDefect_add_rotation (P g : ℝ → ℝ) (α E k t : ℝ) :
    smallHillGeneratorDefect P g α E k t + !![0, 1; -1, 0] =
      smallHillReducedGenerator P g α E k t := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two, smallHillGeneratorDefect, smallHillReducedGenerator,
    Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  exact ⟨⟨True.intro, add_comm _ _⟩, ⟨by ring, True.intro⟩⟩

/-- At nonzero frequency the defect is the divided generator minus unit rotation. -/
theorem smallHillGeneratorDefect_eq_inv_smul_sub_rotation (P g : ℝ → ℝ) (α E k t : ℝ)
    (hk : k ≠ 0) :
    smallHillGeneratorDefect P g α E k t =
      k⁻¹ • smallHillGenerator P g α E k t - !![0, 1; -1, 0] := by
  rw [smallHillGenerator, smul_smul, inv_mul_cancel₀ hk, one_smul]
  exact eq_sub_of_add_eq (smallHillGeneratorDefect_add_rotation P g α E k t)

private theorem continuous_matrix₂ {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => (!![a x, b x; c x, d x] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  change Continuous (fun x i j => (!![a x, b x; c x, d x] : Matrix (Fin 2) (Fin 2) ℝ) i j)
  simp only [continuous_pi_iff, Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩

/-- The defect is jointly continuous in frequency and time for continuous oscillator data. -/
theorem continuous_smallHillGeneratorDefect {P g : ℝ → ℝ} (hP : Continuous P)
    (hg : Continuous g) (α E : ℝ) :
    Continuous (fun x : ℝ × ℝ => smallHillGeneratorDefect P g α E x.1 x.2) := by
  unfold smallHillGeneratorDefect
  apply continuous_matrix₂ <;> fun_prop

/-- The frequency derivative of the defect, including at frequency zero. -/
theorem hasDerivAt_smallHillGeneratorDefect (P g : ℝ → ℝ) (α E k t : ℝ) :
    HasDerivAt (fun u => smallHillGeneratorDefect P g α E u t)
      !![(α * P t) * g t / E, 2 * k * (α * P t) ^ 2 / E;
        0, -((α * P t) * g t / E)] k := by
  change HasDerivAt (fun u i j => smallHillGeneratorDefect P g α E u t i j)
    (fun i j => (_ : Matrix (Fin 2) (Fin 2) ℝ) i j) k
  simp only [hasDerivAt_pi, Fin.forall_fin_two, smallHillGeneratorDefect, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h₁ : HasDerivAt (fun u => u * (α * P t) * g t / E) ((α * P t) * g t / E) k := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id k).mul_const (α * P t)).mul_const (g t)).div_const E
  refine ⟨⟨h₁, ?_⟩, ⟨hasDerivAt_const k _, h₁.neg⟩⟩
  simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
    (((hasDerivAt_id k).fun_pow 2).mul_const ((α * P t) ^ 2)).div_const E

variable {p : ℕ} {P g : ℝ → ℝ}

private theorem small_alpha_pos (hp : 1 < p) : 0 < oscillatorAlpha p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp
  exact div_pos zero_lt_two (sub_pos.mpr h)

private theorem small_alpha_le_one (hp : 1 < p) (hodd : Odd p) : oscillatorAlpha p ≤ 1 := by
  have h : 3 ≤ p := by obtain ⟨n, hn⟩ := hodd; omega
  have h' : (3 : ℝ) ≤ p := by exact_mod_cast h
  apply (div_le_iff₀ (show 0 < (p : ℝ) - 1 by linarith only [h'])).2
  linarith only [h']

/-- The conserved Hill energy equals the translation–scaling Wronskian at every phase. -/
theorem smallHillEnergy_eq (hp : 1 < p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (t : ℝ) : smallHillEnergy p P g =
      (1 + oscillatorAlpha p) * g t ^ 2 + oscillatorAlpha p * P t ^ (p + 1) := by
  rw [smallHillEnergy, ← oscillatorEnergy_conserved hP hg 0 t,
    ← oscillator_wronskian_eq_energy hp (hP t) (hg t),
    oscillator_wronskian_eq_hill_energy (hP t) (hg t)]

/-- A nonzero odd-power oscillator has strictly positive Hill energy. -/
theorem smallHillEnergy_pos (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) : 0 < smallHillEnergy p P g := by
  unfold smallHillEnergy
  exact mul_pos (by linarith only [small_alpha_pos hp])
    (oscillatorEnergy_pos hodd hP hg (Or.inl h₀) 0)

private theorem small_pulse_zeros (heven : Function.Even P)
    (hanti : Function.Antiperiodic P Real.pi) :
    P (-(Real.pi / 2)) = 0 ∧ P (Real.pi / 2) = 0 := by
  have h := hanti (-(Real.pi / 2))
  rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring, heven] at h
  have hz : P (Real.pi / 2) = 0 := by linarith only [h]
  exact ⟨(heven _).trans hz, hz⟩

/-- The normalized kinetic integral over a period of the Hill potential.
The period is based at the oscillator symmetry center. -/
theorem integral_sq_velocity_div_smallHillEnergy (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi) :
    (∫ t in (0 : ℝ)..Real.pi, g t ^ 2 / smallHillEnergy p P g) =
      Real.pi / (1 + 2 * oscillatorAlpha p) := by
  obtain ⟨ha, hb⟩ := small_pulse_zeros heven hanti
  have hE := smallHillEnergy_pos hp hodd hP hg h₀
  have hEeq := smallHillEnergy_eq hp hP hg (Real.pi / 2)
  rw [hb, zero_pow (Nat.succ_ne_zero p), mul_zero, add_zero] at hEeq
  have hgb : g (Real.pi / 2) ≠ 0 := by
    intro hz
    simp [hz] at hEeq
    exact hE.ne' hEeq
  have hper : Function.Periodic (fun t => g t ^ 2 / smallHillEnergy p P g) Real.pi := by
    intro t
    dsimp only
    rw [antiperiodic_of_hasDerivAt hP hanti t, neg_sq]
  have hshift := hper.intervalIntegral_add_eq 0 (-(Real.pi / 2))
  rw [zero_add, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at hshift
  have hα : 1 + oscillatorAlpha p ≠ 0 := by linarith only [small_alpha_pos hp]
  rw [hshift, hEeq]
  simp_rw [div_mul_eq_div_div_swap (b := 1 + oscillatorAlpha p), ← div_pow]
  rw [intervalIntegral.integral_div, oscillator_integral_normalized_sq_velocity hp hP hg ha hb hgb]
  field_simp

private theorem small_velocity_sq_le_energy (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (t : ℝ) :
    g t ^ 2 ≤ smallHillEnergy p P g := by
  have hα := (small_alpha_pos hp).le
  rw [smallHillEnergy_eq hp hP hg t, add_mul, one_mul, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (mul_nonneg hα (sq_nonneg _))
    (mul_nonneg hα (hodd.add_one.pow_nonneg _)))

private theorem abs_position_le_sqrt_energy (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (hz : P (Real.pi / 2) = 0) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    |P t| ≤ 2 * Real.sqrt (smallHillEnergy p P g) := by
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hP s).hasDerivWithinAt)
    (fun s _ => by
      rw [Real.norm_eq_abs]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact small_velocity_sq_le_energy hp hodd hP hg s))
    (mem_univ (Real.pi / 2)) (mem_univ t)
  rw [hz, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have ht' : |t - Real.pi / 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [ht.1, Real.pi_le_four],
      by linarith only [ht.2, Real.pi_le_four]⟩
  exact hmv.trans ((mul_le_mul_of_nonneg_left ht' (Real.sqrt_nonneg _)).trans_eq (mul_comm ..))

private theorem small_generator_coefficient_bounds (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (hz : P (Real.pi / 2) = 0) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    let α := oscillatorAlpha p
    let E := smallHillEnergy p P g
    |(α * P t) * g t / E| ≤ 2 * α ∧
      0 ≤ (α * P t) ^ 2 / E ∧ (α * P t) ^ 2 / E ≤ 4 * α ∧ 0 ≤ 1 - g t ^ 2 / E := by
  intro α E
  have hα : 0 ≤ α := (small_alpha_pos hp).le
  have hE : 0 < E := smallHillEnergy_pos hp hodd hP hg h₀
  have hg₂ : g t ^ 2 ≤ E := small_velocity_sq_le_energy hp hodd hP hg t
  have hg' : |g t| ≤ Real.sqrt E := Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  have hP' : |P t| ≤ 2 * Real.sqrt E := abs_position_le_sqrt_energy hp hodd hP hg hz ht
  have hℓ : |α * P t| ≤ 2 * Real.sqrt E * α := by
    rw [abs_mul, abs_of_nonneg hα, mul_comm (2 * Real.sqrt E) α]
    exact mul_le_mul_of_nonneg_left hP' hα
  refine ⟨?_, div_nonneg (sq_nonneg _) hE.le, ?_, sub_nonneg.mpr ?_⟩
  · rw [abs_div, abs_of_pos hE, abs_mul]
    apply (div_le_iff₀ hE).2
    calc
      _ ≤ (2 * Real.sqrt E * α) * Real.sqrt E :=
        mul_le_mul hℓ hg' (abs_nonneg _) ((abs_nonneg _).trans hℓ)
      _ = (2 * α) * E := by
        linear_combination α * 2 * (Real.sq_sqrt hE.le)
  · apply (div_le_iff₀ hE).2
    calc
      (α * P t) ^ 2 = |α * P t| * |α * P t| := by rw [← pow_two, sq_abs]
      _ ≤ (2 * Real.sqrt E * α) * (2 * Real.sqrt E * α) :=
        mul_le_mul hℓ hℓ (abs_nonneg _) ((abs_nonneg _).trans hℓ)
      _ = (4 * E) * (α * α) := by
        linear_combination 4 * α ^ 2 * (Real.sq_sqrt hE.le)
      _ ≤ (4 * E) * (α * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (small_alpha_le_one hp hodd) hα) (by positivity)
      _ = (4 * α) * E := by ring
  · exact (div_le_iff₀ hE).2 (by simpa only [one_mul] using hg₂)

private theorem norm_matrix₂_le {a b c d M : ℝ}
    (hab : |a| + |b| ≤ M) (hcd : |c| + |d| ≤ M) :
    ‖(!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M := by
  have hM : 0 ≤ M := (add_nonneg (abs_nonneg a) (abs_nonneg b)).trans hab
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup _ : ℝ≥0) : ℝ) ≤ (⟨M, hM⟩ : ℝ≥0)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => ?_)
  revert i
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.mem_univ, true_implies]
  constructor <;> apply NNReal.coe_le_coe.mp <;>
    rw [NNReal.coe_add, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
  · exact hab
  · exact hcd

/-- The defect and its frequency derivative have numerical integral bounds on
the full closed small-frequency interval, with constants `10` and `12`,
respectively. The matrix norm is the maximum absolute row sum. -/
theorem integral_norm_smallHillGeneratorDefect_le (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi)
    {k : ℝ} (hk : k ∈ Icc 0 (1 / 8)) :
    let α := oscillatorAlpha p
    let E := smallHillEnergy p P g
    (∫ t in (0 : ℝ)..Real.pi, ‖smallHillGeneratorDefect P g α E k t‖) ≤ 10 * α ∧
      (∫ t in (0 : ℝ)..Real.pi, ‖deriv (fun u => smallHillGeneratorDefect P g α E u t) k‖) ≤
        12 * α := by
  intro α E
  have hα : 0 ≤ α := (small_alpha_pos hp).le
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hz := (small_pulse_zeros heven hanti).2
  have hcoef := fun t ht => small_generator_coefficient_bounds hp hodd hP hg h₀ hz (t := t) ht
  have hDc : Continuous (smallHillGeneratorDefect P g α E k) :=
    (continuous_smallHillGeneratorDefect hPc hgc α E).comp (continuous_const.prodMk continuous_id)
  have hdc : Continuous (fun t => deriv (fun u => smallHillGeneratorDefect P g α E u t) k) := by
    simp only [(hasDerivAt_smallHillGeneratorDefect P g α E k _).deriv]
    apply continuous_matrix₂ <;> fun_prop
  have hgc₂ : Continuous (fun t => g t ^ 2 / E) := (hgc.pow 2).div_const E
  have hπ : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hpiBound := mul_le_mul_of_nonneg_right Real.pi_le_four hα
  have hint := integral_sq_velocity_div_smallHillEnergy hp hodd hP hg h₀ heven hanti
  change (∫ t in (0 : ℝ)..Real.pi, g t ^ 2 / E) = _ at hint
  have havg : Real.pi - Real.pi / (1 + 2 * α) ≤ 2 * (Real.pi * α) := by
    have hd : 0 < 1 + 2 * α := by positivity
    have hnum : 0 ≤ 2 * (Real.pi * α) := by positivity
    calc
      _ = (2 * (Real.pi * α)) / (1 + 2 * α) := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ hd).2 (le_mul_of_one_le_right hnum (by linarith only [hα]))
  have hdiag (a : ℝ) (ha : |a| ≤ 2 * α) : |k * a| ≤ α / 4 := by
    rw [abs_mul, abs_of_nonneg hk.1]
    calc
      _ ≤ (1 / 8 : ℝ) * (2 * α) := mul_le_mul hk.2 ha (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have htop (b : ℝ) (hb₀ : 0 ≤ b) (hb : b ≤ 4 * α) : |k ^ 2 * b| ≤ α / 4 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hb₀)]
    calc
      _ ≤ (1 / 8 : ℝ) ^ 2 * (4 * α) :=
        mul_le_mul (pow_le_pow_left₀ hk.1 hk.2 _) hb hb₀ (sq_nonneg _)
      _ ≤ _ := by linarith only [hα]
  have hderiv (b : ℝ) (hb₀ : 0 ≤ b) (hb : b ≤ 4 * α) : |2 * k * b| ≤ α := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hk.1) hb₀)]
    calc
      _ ≤ (2 * (1 / 8 : ℝ)) * (4 * α) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk.2 zero_le_two) hb hb₀ (by norm_num)
      _ = _ := by ring
  have hmajor : Continuous (fun t => α / 2 + (1 - g t ^ 2 / E)) :=
    continuous_const.add (continuous_const.sub hgc₂)
  constructor
  · calc
      _ ≤ ∫ t in (0 : ℝ)..Real.pi, α / 2 + (1 - g t ^ 2 / E) := by
        apply intervalIntegral.integral_mono_on hπ (hDc.norm.intervalIntegrable _ _)
          (hmajor.intervalIntegrable _ _)
        intro t ht
        obtain ⟨ha, hb₀, hb, hc⟩ := hcoef t ht
        unfold smallHillGeneratorDefect
        simp only [mul_assoc k, mul_div_assoc k, mul_div_assoc (k ^ 2)]
        apply norm_matrix₂_le
        · linarith only [hdiag _ ha, htop _ hb₀ hb, hc]
        · rw [abs_of_nonneg hc, abs_neg]
          linarith only [hdiag _ ha, hα]
      _ ≤ 10 * α := by
        rw [intervalIntegral.integral_add (f := fun _ => α / 2)
            (g := fun t => 1 - g t ^ 2 / E) (continuous_const.intervalIntegrable _ _)
            ((continuous_const.sub hgc₂).intervalIntegrable _ _),
          intervalIntegral.integral_sub (f := fun _ => (1 : ℝ))
            (g := fun t => g t ^ 2 / E) (continuous_const.intervalIntegrable _ _)
            (hgc₂.intervalIntegrable _ _), hint]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        change Real.pi * (α / 2) + (Real.pi - Real.pi / (1 + 2 * α)) ≤ 10 * α
        linarith only [havg, hpiBound]
  · calc
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi, 3 * α := by
        apply intervalIntegral.integral_mono_on hπ (hdc.norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        obtain ⟨ha, hb₀, hb, _⟩ := hcoef t ht
        rw [(hasDerivAt_smallHillGeneratorDefect P g α E k t).deriv, mul_div_assoc (2 * k)]
        apply norm_matrix₂_le
        · linarith only [ha, hderiv _ hb₀ hb]
        · rw [abs_zero, zero_add, abs_neg]
          linarith only [ha, hα]
      _ ≤ 12 * α := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        linarith only [hpiBound, hα]

/-- Averaging the polynomially extended divided generator at zero gives the
unit upper right entry and the lower left entry `-1 / (1 + 2 * α)`. -/
theorem integral_smallHillReducedGenerator_zero (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi) :
    (Real.pi⁻¹ • (∫ t in (0 : ℝ)..Real.pi,
        smallHillReducedGenerator P g (oscillatorAlpha p) (smallHillEnergy p P g) 0 t)) =
      !![0, 1; -(1 / (1 + 2 * oscillatorAlpha p)), 0] := by
  let E := smallHillEnergy p P g
  simp only [smallHillReducedGenerator, zero_mul, zero_div, zero_pow two_ne_zero,
    add_zero, neg_zero]
  change Real.pi⁻¹ • (∫ t in (0 : ℝ)..Real.pi, !![0, 1; -(g t ^ 2 / E), 0]) = _
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hcont : Continuous (fun t => (!![0, 1; -(g t ^ 2 / E), 0] : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_matrix₂ continuous_const continuous_const ((hgc.pow 2).div_const E).neg continuous_const
  have happly (i j : Fin 2) :
      (∫ t in (0 : ℝ)..Real.pi, (!![0, 1; -(g t ^ 2 / E), 0] : Matrix (Fin 2) (Fin 2) ℝ)) i j =
        ∫ t in (0 : ℝ)..Real.pi, (!![0, 1; -(g t ^ 2 / E), 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    let row : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj i
    let entry : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := entry.comp row
    exact (L.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)).symm
  apply Matrix.ext
  simp only [Matrix.smul_apply, smul_eq_mul, happly, Fin.forall_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, intervalIntegral.integral_zero,
    mul_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_neg,
    inv_mul_cancel₀ Real.pi_ne_zero, true_and, and_true]
  change Real.pi⁻¹ * -(∫ t in (0 : ℝ)..Real.pi, g t ^ 2 / smallHillEnergy p P g) = _
  rw [integral_sq_velocity_div_smallHillEnergy hp hodd hP hg h₀ heven hanti,
    mul_neg, ← mul_div_assoc, inv_mul_cancel₀ Real.pi_ne_zero]

end NLW
