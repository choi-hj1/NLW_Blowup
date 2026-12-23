module

public import NLW.Oscillator.HillSmooth
public import NLW.Oscillator.HillEnergy

import NLW.Oscillator.HillPeriod
import NLW.Oscillator.LinearJet
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform frequency derivatives of normalized Hill evolution

In normalized phase coordinates the free rotation cancels from the energy
estimate. The differentiated equations then have uniformly bounded forcing
from lower frequency derivatives. Variation of constants uses the same energy
bound for the resulting inhomogeneous evolution.
-/

public section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private abbrev NormedEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E

private noncomputable def bilinearCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (m : E →ₗ[ℝ] E →ₗ[ℝ] E) : E →L[ℝ] NormedEnd E :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp m)

private noncomputable def mulCLM := bilinearCLM (LinearMap.mul ℝ Mat)

private theorem mulCLM_apply (A B : Mat) : mulCLM A B = A * B := rfl

private theorem norm_mul_matrix_le (A B : Mat) : ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  calc
    _ ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
          (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
          (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

variable {W : ℝ → ℝ} {a b s t κ k u : ℝ}

/-- The normalized transfer has a frequency-independent entrywise maximum norm
bound for both orders of the endpoints. -/
theorem norm_normalizedHillTransfer_le (hW : Continuous W) (hκ : 0 < κ) (hk : κ ≤ k)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖normalizedHillTransfer k hW s t‖ ≤ Real.exp (hillPotentialSup W a b / κ * (b - a)) := by
  have hk₀ := (hκ.trans_le hk).ne'
  have heq : normalizedHillTransfer k hW s t = hillScaledFundamentalMatrix k hW s t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [normalizedHillTransfer, hillScaledFundamentalMatrix, Matrix.mul_apply,
        Fin.sum_univ_two, div_eq_inv_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      simp [mul_comm, mul_left_comm, hk₀]
  rw [heq]
  exact (Matrix.norm_le_iff (Real.exp_pos _).le).mpr fun i j => by
    rw [Real.norm_eq_abs]
    exact abs_hill_scaled_fundamental_matrix_apply_le hW hκ hk hs ht i j

private def linearJet (j : ℕ) (u : ℝ) : ℝ :=
  match j with
  | 0 => u
  | 1 => 1
  | _ + 2 => 0

private theorem continuous_linearJet (j : ℕ) : Continuous (linearJet j) := by
  rcases j with _ | _ | j
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

private theorem hasDerivAt_linearJet (j : ℕ) (u : ℝ) :
    HasDerivAt (linearJet j) (linearJet (j + 1) u) u := by
  rcases j with _ | _ | j
  · exact hasDerivAt_id u
  · exact hasDerivAt_const u 1
  · exact hasDerivAt_const u 0

private noncomputable def inverseJet (j : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ j * (j.factorial : ℝ) * u ^ (-(j : ℤ) - 1)

private theorem hasDerivAt_inverseJet (j : ℕ) (hu : u ≠ 0) :
    HasDerivAt (inverseJet j) (inverseJet (j + 1) u) u := by
  unfold inverseJet
  refine ((hasDerivAt_zpow (-(j : ℤ) - 1) u (Or.inl hu)).const_mul _).congr_deriv ?_
  push_cast
  rw [show -(j : ℤ) - 1 - 1 = -((j : ℤ) + 1) - 1 by omega,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  ring

private theorem norm_inverseJet_le (j : ℕ) (hκ : 0 < κ) (hk : κ ≤ k) :
    ‖inverseJet j k‖ ≤ (j.factorial : ℝ) / κ ^ (j + 1) := by
  have hk₀ := hκ.trans_le hk
  have hcast : -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [inverseJet, hcast, zpow_neg, zpow_natCast, norm_mul, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast, norm_inv, norm_pow,
    Real.norm_eq_abs, abs_of_pos hk₀, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hκ _) (pow_le_pow_left₀ hκ.le hk _)

private noncomputable def rotationGenerator : Mat := !![0, 1; -1, 0]
private noncomputable def potentialGenerator : Mat := !![0, 0; -1, 0]

private noncomputable def generatorJet (j : ℕ) (u w : ℝ) : Mat :=
  linearJet j u • rotationGenerator + (w * inverseJet j u) • potentialGenerator

private theorem generatorJet_zero (u w : ℝ) : generatorJet 0 u w = scaledHillGenerator u w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generatorJet, linearJet, inverseJet, rotationGenerator, potentialGenerator,
      scaledHillGenerator, div_eq_mul_inv, sub_eq_add_neg]

private theorem hasDerivAt_generatorJet (j : ℕ) (w : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun v => generatorJet j v w) (generatorJet (j + 1) u w) u :=
  ((hasDerivAt_linearJet j u).smul_const _).add
    (((hasDerivAt_inverseJet j hu).const_mul w).smul_const _)

private theorem norm_generatorJet_succ_le (j : ℕ) (hκ : 0 < κ) (hk : κ ≤ k)
    {w M : ℝ} (hw : |w| ≤ M) :
    ‖generatorJet (j + 1) k w‖ ≤ 1 + M * ((j + 1).factorial : ℝ) / κ ^ (j + 2) := by
  have hR : ‖rotationGenerator‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rotationGenerator]
  have hP : ‖potentialGenerator‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [potentialGenerator]
  have hlin : ‖linearJet (j + 1) k‖ ≤ 1 := by
    cases j <;> simp [linearJet]
  have hInv := norm_inverseJet_le (j + 1) hκ hk
  have hM := (abs_nonneg w).trans hw
  calc
    _ ≤ ‖linearJet (j + 1) k‖ * ‖rotationGenerator‖ +
        (|w| * ‖inverseJet (j + 1) k‖) * ‖potentialGenerator‖ := by
      simpa only [generatorJet, norm_smul, norm_mul, Real.norm_eq_abs w] using
        norm_add_le (linearJet (j + 1) k • rotationGenerator)
          ((w * inverseJet (j + 1) k) • potentialGenerator)
    _ ≤ 1 * 1 + (M * (((j + 1).factorial : ℝ) / κ ^ (j + 2))) * 1 :=
      add_le_add (mul_le_mul hlin hR (norm_nonneg _) zero_le_one)
        (mul_le_mul (mul_le_mul hw hInv (norm_nonneg _) hM) hP (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem map_hasDerivWithinAt {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {F : ℝ → E} {F' : E}
    {I : Set ℝ} {r : ℝ} (hF : HasDerivWithinAt F F' I r) :
    HasDerivWithinAt (fun x => L (F x)) (L F') I r :=
  L.hasFDerivAt.comp_hasDerivWithinAt r hF

private theorem hasDerivWithinAt_matrix_mul {F G : ℝ → Mat} {F' G' : Mat}
    {I : Set ℝ} {r : ℝ} (hF : HasDerivWithinAt F F' I r)
    (hG : HasDerivWithinAt G G' I r) :
    HasDerivWithinAt (fun x => F x * G x) (F' * G r + F r * G') I r := by
  have hc := map_hasDerivWithinAt (E := Mat) (G := NormedEnd Mat) mulCLM hF
  exact hc.clm_apply hG

private theorem norm_of_forced_matrix_ode {r E C : ℝ} {B A Z F : ℝ → Mat}
    (hr : r ∈ Icc (0 : ℝ) 1) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hB : ∀ q, HasDerivAt B (-(B q * A q)) q)
    (hBr : B r = 1) (hBn : ∀ q ∈ Icc (0 : ℝ) 1, ‖B q‖ ≤ E)
    (hZ : ∀ q ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (A q * Z q + F q) (Icc 0 1) q)
    (hZ₀ : Z 0 = 0) (hFn : ∀ q ∈ Icc (0 : ℝ) 1, ‖F q‖ ≤ C) :
    ‖Z r‖ ≤ 2 * E * C := by
  have hD (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun x => B x * Z x) (B q * F q) (Icc 0 1) q := by
    apply (hasDerivWithinAt_matrix_mul (hB q).hasDerivWithinAt (hZ q hq)).congr_deriv
    rw [neg_mul, Matrix.mul_add, Matrix.mul_assoc, neg_add_cancel_left]
  have hn (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : ‖B q * F q‖ ≤ 2 * E * C :=
    (norm_mul_matrix_le _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hBn q hq) zero_le_two) (hFn q hq)
        (norm_nonneg _) (mul_nonneg zero_le_two hE))
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hn ⟨le_rfl, zero_le_one⟩ hr
  simp only [hBr, hZ₀, mul_zero, one_mul, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by rw [Real.norm_of_nonneg hr.1]; exact hr.2))

/-- Bounds for successive frequency derivatives of the normalized transfer.
Here `E` bounds the homogeneous transfer, `D` is the time interval length, and
`M` bounds the absolute potential. -/
@[expose] noncomputable def hillUniformDerivativeBound (E D M κ : ℝ) : ℕ → ℝ
  | 0 => E
  | n + 1 => 4 * E * D * ∑ i ∈ Finset.range (n + 1),
      ((n + 1).choose (i + 1) : ℝ) *
        (1 + M * ((i + 1).factorial : ℝ) / κ ^ (i + 2)) *
        hillUniformDerivativeBound E D M κ (n + 1 - (i + 1))
termination_by n => n
decreasing_by omega

private theorem hillUniformDerivativeBound_nonneg {E D M κ : ℝ}
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hM : 0 ≤ M) (hκ : 0 ≤ κ) (n : ℕ) :
    0 ≤ hillUniformDerivativeBound E D M κ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [hillUniformDerivativeBound] using hE
    | succ n =>
      rw [hillUniformDerivativeBound]
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro i _
      have h := ih (n + 1 - (i + 1)) (by omega)
      positivity

/-- All fixed-order frequency derivatives of the normalized transfer satisfy
an explicit uniform bound on the positive half-line above `κ`, for any two
endpoints in the interval. The norm is the entrywise maximum norm. -/
theorem norm_iteratedDeriv_normalizedHillTransfer_le (hW : Continuous W)
    (hκ : 0 < κ) (hk : κ ≤ k) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (n : ℕ) :
    ‖iteratedDeriv n (fun v => normalizedHillTransfer v hW s t) k‖ ≤
      hillUniformDerivativeBound (Real.exp (hillPotentialSup W a b / κ * (b - a)))
        (b - a) (hillPotentialSup W a b) κ n := by
  let τ (r : ℝ) := s + (t - s) * r
  let I := Icc (0 : ℝ) 1
  let P := Icc (k / 2) (k + 1)
  let Y (v r : ℝ) := normalizedHillTransfer v hW s (τ r)
  let A (j : ℕ) (v r : ℝ) := (t - s) • generatorJet j v (W (τ r))
  let L (j : ℕ) (v r : ℝ) := mulCLM (A j v r)
  let J (j : ℕ) (v r : ℝ) := iteratedDerivWithin j (fun u => Y u r) P v
  let D := b - a
  let M := hillPotentialSup W a b
  let E := Real.exp (M / κ * D)
  have hkpos : 0 < k := hκ.trans_le hk
  have hkl : k / 2 < k := by linarith
  have hkr : k < k + 1 := lt_add_of_pos_right k zero_lt_one
  have hbox : k / 2 < k + 1 := hkl.trans hkr
  have hkP : k ∈ P := ⟨hkl.le, hkr.le⟩
  have hvpos (v : ℝ) (hv : v ∈ P) : 0 < v :=
    (half_pos hkpos).trans_le hv.1
  have hτ (r : ℝ) : HasDerivAt τ (t - s) r := by
    simpa only [mul_one] using (((hasDerivAt_id' r).const_mul (t - s)).const_add s)
  have hτ₀ : τ 0 = s := by simp [τ]
  have hτ₁ : τ 1 = t := by simp [τ]
  have hτmem (r : ℝ) (hr : r ∈ I) : τ r ∈ Icc a b := by
    have h := (convex_Icc a b).lineMap_mem hs ht hr
    simpa only [τ, AffineMap.lineMap_apply_ring', mul_comm, add_comm] using h
  have hY (v : ℝ) (hv : v ∈ P) (r : ℝ) :
      HasDerivAt (Y v) (A 0 v r * Y v r) r := by
    apply ((hasDerivAt_normalizedHillTransfer (a := s) hW (hvpos v hv).ne'
      (τ r)).scomp r (hτ r)).congr_deriv
    simp only [Y, A, generatorJet_zero, smul_mul_assoc]
  have hL (j : ℕ) : ContinuousOn (fun p : ℝ × ℝ => L j p.1 p.2) (P ×ˢ I) := by
    have hi : ContinuousOn (fun p : ℝ × ℝ => inverseJet j p.1) (P ×ˢ I) := by
      intro p hp
      exact (hasDerivAt_inverseJet j (hvpos _ hp.1).ne').continuousAt.comp
        continuous_fst.continuousAt |>.continuousWithinAt
    have hw : Continuous (fun p : ℝ × ℝ => W (τ p.2)) :=
      hW.comp ((continuous_iff_continuousAt.mpr fun r => (hτ r).continuousAt).comp continuous_snd)
    exact mulCLM.continuous.comp_continuousOn
      (((((continuous_linearJet j).comp continuous_fst).continuousOn.smul continuousOn_const).add
        ((hw.continuousOn.mul hi).smul continuousOn_const)).const_smul (t - s))
  have hL' (j : ℕ) (u : ℝ) (hu : u ∈ Ioo (k / 2) (k + 1)) (r : ℝ) :
      HasDerivAt (fun v => L j v r) (L (j + 1) u r) u := by
    have h : HasDerivAt (fun v => A j v r) (A (j + 1) u r) u :=
      (hasDerivAt_generatorJet j (W (τ r)) (hvpos u (Ioo_subset_Icc_self hu)).ne').const_smul (t - s)
    rw [← hasDerivWithinAt_univ]
    exact map_hasDerivWithinAt (E := Mat) (G := NormedEnd Mat) mulCLM h.hasDerivWithinAt
  obtain ⟨_, _, hinit, hJ⟩ :=
    iteratedDerivWithin_affine_ode zero_le_one hbox n (Y := Y) (L := L)
      (g := fun _ _ _ => 0) (x₀ := (1 : Mat)) (fun j _ => hL j)
      (fun _ _ => continuousOn_const) (fun j _ u hu r _ => hL' j u hu r)
      (fun _ _ u _ _ _ => hasDerivAt_const u 0)
      (fun v hv => (continuous_iff_continuousAt.mpr fun r => (hY v hv r).continuousAt).continuousOn)
      (fun v hv => by simpa only [Y, hτ₀] using normalized_hill_transfer_initial (a := s) hW (hvpos v hv).ne')
      (fun v hv r _ => by
        apply (hY v hv r).congr_deriv
        change A 0 v r * Y v r = A 0 v r * Y v r + 0
        rw [add_zero])
  have hM : 0 ≤ M := (abs_nonneg (W s)).trans (abs_le_hillPotentialSup hW hs)
  have hD : 0 ≤ D := sub_nonneg.mpr (hs.1.trans hs.2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have htime : |t - s| ≤ D := by
    exact abs_le.mpr ⟨by dsimp [D]; linarith [hs.2, ht.1],
      by dsimp [D]; linarith [hs.1, ht.2]⟩
  have hAn (j : ℕ) (q : ℝ) (hq : q ∈ I) :
      ‖A (j + 1) k q‖ ≤ D * (1 + M * ((j + 1).factorial : ℝ) / κ ^ (j + 2)) := by
    rw [show A (j + 1) k q = (t - s) • generatorJet (j + 1) k (W (τ q)) from rfl,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul htime (norm_generatorJet_succ_le j hκ hk (abs_le_hillPotentialSup hW (hτmem q hq)))
      (norm_nonneg _) hD
  have hbound : ∀ j ≤ n, ∀ r ∈ I, ‖J j k r‖ ≤ hillUniformDerivativeBound E D M κ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj r hr
      cases j with
      | zero =>
        simpa only [J, Y, iteratedDerivWithin_zero, hillUniformDerivativeBound] using
          norm_normalizedHillTransfer_le hW hκ hk hs (hτmem r hr)
      | succ j =>
        let B (q : ℝ) := Y k r * (Y k q)⁻¹
        let F (q : ℝ) := linearJetForcing L (fun _ _ _ => 0) J (j + 1) k q
        let C := ∑ i ∈ Finset.range (j + 1), ((j + 1).choose (i + 1) : ℝ) *
          (1 + M * ((i + 1).factorial : ℝ) / κ ^ (i + 2)) *
          hillUniformDerivativeBound E D M κ (j + 1 - (i + 1))
        have hC : 0 ≤ C := by
          apply Finset.sum_nonneg
          intro i _
          have := hillUniformDerivativeBound_nonneg hE hD hM hκ.le (j + 1 - (i + 1))
          positivity
        have hBeq (q : ℝ) : B q = normalizedHillTransfer k hW (τ q) (τ r) := by
          dsimp only [B, Y]
          rw [inv_normalized_hill_transfer hW hkpos.ne', normalized_hill_transfer_mul hW hkpos.ne']
        have hB (q : ℝ) : HasDerivAt B (-(B q * A 0 k q)) q := by
          have h := (hasDerivAt_inv_normalizedHillTransfer (a := s) hW hkpos.ne' (τ q)).scomp q (hτ q)
          apply ((mulCLM (Y k r)).hasFDerivAt.comp_hasDerivAt q h).congr_deriv
          change Y k r * ((t - s) • -((Y k q)⁻¹ * scaledHillGenerator k (W (τ q)))) =
            -(B q * A 0 k q)
          simp only [B, A, generatorJet_zero, smul_neg, Matrix.mul_neg,
            mul_smul_comm, Matrix.mul_assoc]
        have hFn (q : ℝ) (hq : q ∈ I) : ‖F q‖ ≤ 2 * D * C := by
          simp only [F, linearJetForcing, add_zero]
          apply (norm_sum_le _ _).trans
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          rw [norm_smul, Real.norm_natCast]
          have hlow : j + 1 - (i + 1) < j + 1 := by omega
          have hJlow := ih _ hlow (hlow.le.trans hj) q hq
          have hBn := hillUniformDerivativeBound_nonneg hE hD hM hκ.le (j + 1 - (i + 1))
          calc
            _ ≤ ((j + 1).choose (i + 1) : ℝ) *
                (2 * ‖A (i + 1) k q‖ * ‖J (j + 1 - (i + 1)) k q‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_matrix_le _ _) (Nat.cast_nonneg _)
            _ ≤ ((j + 1).choose (i + 1) : ℝ) *
                (2 * (D * (1 + M * ((i + 1).factorial : ℝ) / κ ^ (i + 2))) *
                  hillUniformDerivativeBound E D M κ (j + 1 - (i + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left (hAn i q hq) zero_le_two) hJlow
                  (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
            _ = _ := by ring
        have hZ₀ : J (j + 1) k 0 = 0 := by
          simpa only [J, Nat.add_one_ne_zero, ite_false] using hinit (j + 1) hj k hkP
        have hBn (q : ℝ) (hq : q ∈ I) : ‖B q‖ ≤ E := by
          rw [hBeq]
          exact norm_normalizedHillTransfer_le hW hκ hk (hτmem q hq) (hτmem r hr)
        have hZe (q : ℝ) (hq : q ∈ I) :
            HasDerivWithinAt (J (j + 1) k) (A 0 k q * J (j + 1) k q + F q) I q :=
          hJ (j + 1) hj k hkP q hq
        have h := norm_of_forced_matrix_ode hr hE (show 0 ≤ 2 * D * C by positivity)
          hB (by rw [hBeq, normalized_hill_transfer_initial hW hkpos.ne']) hBn hZe hZ₀ hFn
        rw [hillUniformDerivativeBound]
        convert h using 1
        ring
  have h := hbound n le_rfl 1 ⟨zero_le_one, le_rfl⟩
  have heq : J n k 1 = iteratedDeriv n (fun v => normalizedHillTransfer v hW s t) k := by
    simp only [J, Y, hτ₁]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hbox)
      ((contDiffAt_normalizedHillTransfer hW hkpos.ne').of_le (by simp)) hkP
  rw [heq] at h
  exact h

/-- An explicit first frequency derivative bound in the entrywise maximum norm,
uniform in the frequency above `κ` and in both endpoints. -/
theorem norm_deriv_normalizedHillTransfer_le (hW : Continuous W)
    (hκ : 0 < κ) (hk : κ ≤ k) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖deriv (fun v => normalizedHillTransfer v hW s t) k‖ ≤
      4 * Real.exp (hillPotentialSup W a b / κ * (b - a)) ^ 2 * (b - a) *
        (1 + hillPotentialSup W a b / κ ^ 2) := by
  have h := norm_iteratedDeriv_normalizedHillTransfer_le hW hκ hk hs ht 1
  rw [iteratedDeriv_one] at h
  apply h.trans_eq
  rw [show (1 : ℕ) = 0 + 1 from rfl, hillUniformDerivativeBound]
  norm_num [Finset.sum_range_one, hillUniformDerivativeBound]
  ring

end NLW
