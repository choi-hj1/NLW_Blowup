module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import NLW.Oscillator.JetComparison
import NLW.Oscillator.LinearComparison
import NLW.Oscillator.LinearEvolution

/-!
# Real transfer near a small rotation

The integral sizes of the perturbation and its first frequency derivative control
the errors in a normalized real transfer and its first frequency derivative.
All matrix norms are the maximum absolute row sum.
-/

public section

open Set MeasureTheory
open scoped Matrix.Norms.Operator

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- The free generator in the coordinates consisting of position and scaled velocity. -/
@[expose] def rotationGenerator : Mat₂ := !![0, 1; -1, 0]

/-- The free transfer at angle `θ`, with the sign convention of `rotationGenerator`. -/
@[expose] noncomputable def rotationTransfer (θ : ℝ) : Mat₂ :=
  Real.cos θ • 1 + Real.sin θ • rotationGenerator

/-- The free generator has unit maximum absolute row sum. -/
@[simp] theorem norm_rotationGenerator : ‖rotationGenerator‖ = 1 := by
  have h (i : Fin 2) : (∑ j : Fin 2, ‖rotationGenerator i j‖₊) = 1 := by
    fin_cases i <;> norm_num [rotationGenerator, Fin.sum_univ_two]
  rw [Matrix.linfty_opNorm_def]
  simp_rw [h]
  rw [Finset.sup_const Finset.univ_nonempty]
  rfl

private theorem rotationGenerator_sq : rotationGenerator * rotationGenerator = -(1 : Mat₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotationGenerator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- At zero angle the free transfer is the identity. -/
@[simp] theorem rotationTransfer_zero : rotationTransfer 0 = 1 := by
  simp [rotationTransfer]

/-- The free transfer differentiated along an angle of constant rate. -/
theorem hasDerivAt_rotationTransfer (k t : ℝ) :
    HasDerivAt (fun s => rotationTransfer (k * s))
      ((k • rotationGenerator) * rotationTransfer (k * t)) t := by
  have h := (hasDerivAt_id t).const_mul k
  have hc := h.cos.smul_const (1 : Mat₂)
  have hs := h.sin.smul_const rotationGenerator
  refine (hc.add hs).congr_deriv ?_
  simp only [rotationTransfer, id_eq, mul_one, mul_add, smul_mul_assoc, mul_smul_comm,
    rotationGenerator_sq, smul_neg, smul_smul, neg_mul, neg_smul, mul_comm k, one_mul, add_comm]

/-- At each fixed frequency, the normalized real transfer is unique on the time interval. -/
theorem eqOn_small_rotation_transfer {k : ℝ} {D Y Z : ℝ → Mat₂}
    (hD : ContinuousOn D (Icc 0 Real.pi)) (hinit : Y 0 = Z 0)
    (hY : ∀ t ∈ Icc 0 Real.pi,
      HasDerivWithinAt Y ((k • (rotationGenerator + D t)) * Y t) (Icc 0 Real.pi) t)
    (hZ : ∀ t ∈ Icc 0 Real.pi,
      HasDerivWithinAt Z ((k • (rotationGenerator + D t)) * Z t) (Icc 0 Real.pi) t) :
    EqOn Y Z (Icc 0 Real.pi) := by
  let lm := ContinuousLinearMap.mul ℝ Mat₂
  have hL : ContinuousOn (fun t => lm (k • (rotationGenerator + D t))) (Icc 0 Real.pi) :=
    lm.continuous.comp_continuousOn ((continuousOn_const.add hD).const_smul k)
  apply eqOn_of_hasDerivWithinAt_affine_ode (g := 0) hL ⟨le_rfl, Real.pi_pos.le⟩
  · intro t ht
    simp only [Pi.zero_apply, add_zero, lm, ContinuousLinearMap.mul_apply']
    exact hY t ht
  · intro t ht
    simp only [Pi.zero_apply, add_zero, lm, ContinuousLinearMap.mul_apply']
    exact hZ t ht
  · exact hinit

private theorem continuousOn_time_slice {F : Type*} [TopologicalSpace F]
    {f : ℝ → ℝ → F} {R T : Set ℝ} {k : ℝ} (hk : k ∈ R)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (R ×ˢ T)) :
    ContinuousOn (f k) T :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hk, ht⟩)

/-- For a jointly continuous real perturbation with a jointly continuous first frequency
derivative, the normalized transfer exists on the parameter-time rectangle. If the
two integral norms are at most `δ ≤ 1` for `0 ≤ k ≤ 1/8`, the transfer and its first
ordinary frequency derivative differ from the free ones by at most `C * δ * k`
and `C * δ`, respectively, throughout the period. -/
theorem exists_small_rotation_transfer_comparison :
    ∃ C : ℝ, 0 < C ∧
      ∀ {c d δ : ℝ}, c < 0 → (1 / 8 : ℝ) < d → 0 ≤ δ → δ ≤ 1 →
      ∀ {D D₁ : ℝ → ℝ → Mat₂},
      ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc c d ×ˢ Icc 0 Real.pi) →
      ContinuousOn (fun p : ℝ × ℝ => D₁ p.1 p.2) (Icc c d ×ˢ Icc 0 Real.pi) →
      (∀ k ∈ Ioo c d, ∀ t ∈ Icc 0 Real.pi,
        HasDerivAt (fun v => D v t) (D₁ k t) k) →
      (∀ k ∈ Icc (0 : ℝ) (1 / 8),
        (∫ t in 0..Real.pi, ‖D k t‖) ≤ δ ∧ (∫ t in 0..Real.pi, ‖D₁ k t‖) ≤ δ) →
      ∃ Y : ℝ → ℝ → Mat₂,
        ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) (Icc c d ×ˢ Icc 0 Real.pi) ∧
        (∀ k ∈ Icc c d, Y k 0 = 1) ∧
        (∀ k ∈ Icc c d, ∀ t ∈ Icc 0 Real.pi,
          HasDerivAt (Y k) ((k • (rotationGenerator + D k t)) * Y k t) t) ∧
        (∀ k ∈ Icc (0 : ℝ) (1 / 8), ∀ t ∈ Icc 0 Real.pi,
          DifferentiableAt ℝ (fun v => Y v t) k ∧
          ‖Y k t - rotationTransfer (k * t)‖ ≤ C * δ * k ∧
          ‖deriv (fun v => Y v t) k - deriv (fun v => rotationTransfer (v * t)) k‖ ≤ C * δ) := by
  let M := Real.pi + 2
  let B := linearJetComparisonBound 1 M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B, linearJetComparisonBound, linearJetBound]; positivity
  refine ⟨Real.exp M * Real.exp M + 2 * B, by positivity, ?_⟩
  intro c d δ hc hd hδ₀ hδ₁ D D₁ hD hD₁ hD' hδ
  let T := Icc (0 : ℝ) Real.pi
  let P := Icc (0 : ℝ) (1 / 8)
  let R := Icc c d
  have hRP {k : ℝ} (hk : k ∈ P) : k ∈ Ioo c d :=
    ⟨hc.trans_le hk.1, hk.2.trans_lt hd⟩
  have hsub : P ×ˢ T ⊆ R ×ˢ T := fun _ hp => ⟨Ioo_subset_Icc_self (hRP hp.1), hp.2⟩
  have hab := Real.pi_pos.le
  have hP : (0 : ℝ) < 1 / 8 := by norm_num
  let lm := ContinuousLinearMap.mul ℝ Mat₂
  let L (j : ℕ) (k t : ℝ) :=
    if j = 0 then lm (k • (rotationGenerator + D k t))
    else lm (rotationGenerator + D k t + k • D₁ k t)
  let K (j : ℕ) (k _ : ℝ) :=
    if j = 0 then lm (k • rotationGenerator) else lm rotationGenerator
  let W (k t : ℝ) := rotationTransfer (k * t)
  have hL (j : ℕ) : ContinuousOn (fun p : ℝ × ℝ => L j p.1 p.2) (R ×ˢ T) := by
    by_cases hj : j = 0
    · simp only [L, ite_eq_left hj]
      exact lm.continuous.comp_continuousOn
        (continuous_fst.continuousOn.smul (continuousOn_const.add hD))
    · simp only [L, ite_eq_right hj]
      exact lm.continuous.comp_continuousOn
        ((continuousOn_const.add hD).add (continuous_fst.continuousOn.smul hD₁))
  have hK (j : ℕ) : ContinuousOn (fun p : ℝ × ℝ => K j p.1 p.2) (R ×ˢ T) := by
    by_cases hj : j = 0
    · simp only [K, ite_eq_left hj]
      exact lm.continuous.comp_continuousOn
        (continuous_fst.continuousOn.smul continuousOn_const)
    · simpa only [K, ite_eq_right hj] using continuousOn_const (c := lm rotationGenerator)
  have hL' : ∀ j < 1, ∀ k ∈ Ioo c d, ∀ t ∈ T,
      HasDerivAt (fun v => L j v t) (L (j + 1) k t) k := by
    intro j hj k hk t ht
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    have h := (hasDerivAt_id k).smul ((hD' k hk t ht).const_add rotationGenerator)
    have h' := lm.hasFDerivAt.comp_hasDerivAt k h
    change HasDerivAt (fun v => lm (v • (rotationGenerator + D v t)))
      (lm (k • D₁ k t + 1 • (rotationGenerator + D k t))) k at h'
    simpa only [L, ↓reduceIte, Nat.zero_add, Nat.one_ne_zero, one_smul,
      add_comm (k • D₁ k t)] using h'
  have hK' : ∀ j < 1, ∀ k : ℝ, ∀ t : ℝ,
      HasDerivAt (fun v => K j v t) (K (j + 1) k t) k := by
    intro j hj k t
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simp only [K, ↓reduceIte, Nat.zero_add, Nat.one_ne_zero]
    have h := lm.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id k).smul_const rotationGenerator)
    simp only [one_smul] at h
    exact h
  obtain ⟨Y, hY, hY₀, hYtime⟩ := exists_continuousOn_prod_hasDerivAt_affine_ode hab
    (L := L 0) (g := 0) (hL 0) continuousOn_const 1
  have hYt (k : ℝ) (hk : k ∈ R) (t : ℝ) (ht : t ∈ T) :
      HasDerivAt (Y k) (L 0 k t (Y k t)) t := by
    have h := hYtime k hk t ht
    simp only [Pi.zero_apply, add_zero] at h
    exact h
  have hWt (k t : ℝ) : HasDerivAt (W k) (K 0 k t (W k t)) t :=
    hasDerivAt_rotationTransfer k t
  have hYc (k : ℝ) (hk : k ∈ R) : ContinuousOn (Y k) T :=
    HasDerivAt.continuousOn (hYt k hk)
  have hWc (k : ℝ) : ContinuousOn (W k) T :=
    HasDerivAt.continuousOn (fun t _ => hWt k t)
  have hW₀ (k : ℝ) : W k 0 = 1 := by simp [W]
  obtain ⟨_, hjet, _, _, _, hjparam⟩ := exists_linearParameterJet hab 1
    (g := 0) (fun j _ => hL j) (fun _ _ => continuousOn_const) hL'
    (fun _ _ _ _ _ _ => hasDerivAt_const _ _) hYc hY₀
    (fun k hk t ht => by
      simp only [Pi.zero_apply, add_zero]
      exact hYt k hk t (Ioo_subset_Icc_self ht))
  have hYdiff (k : ℝ) (hk : k ∈ P) (t : ℝ) (ht : t ∈ T) :
      DifferentiableAt ℝ (fun v => Y v t) k := by
    have h := hjparam 0 (by decide) k (Ioo_subset_Icc_self (hRP hk)) t ht
    rw [hjet] at h
    exact (h.hasDerivAt (Icc_mem_nhds (hRP hk).1 (hRP hk).2)).differentiableAt
  have hWdiff (k t : ℝ) : DifferentiableAt ℝ (fun v => W v t) k := by
    simpa only [W, mul_comm _ t] using (hasDerivAt_rotationTransfer t k).differentiableAt
  have hKbound (j : ℕ) (k : ℝ) (hk : k ∈ P) :
      (∫ t in 0..Real.pi, ‖K j k t‖) ≤ Real.pi := by
    by_cases hj : j = 0
    · simp only [K, ite_eq_left hj, lm, ContinuousLinearMap.opNorm_mul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hk.1, norm_rotationGenerator, mul_one,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact mul_le_of_le_one_right hab (hk.2.trans (by norm_num))
    · simp [K, hj, lm, ContinuousLinearMap.opNorm_mul_apply, intervalIntegral.integral_const]
  have hdiff (j : ℕ) (k : ℝ) (hk : k ∈ P) :
      (∫ t in 0..Real.pi, ‖L j k t - K j k t‖) ≤ if j = 0 then k * δ else 2 * δ := by
    have hkR := Ioo_subset_Icc_self (hRP hk)
    by_cases hj : j = 0
    · simp only [L, K, ite_eq_left hj, ← map_sub, smul_add, add_sub_cancel_left, lm,
        ContinuousLinearMap.opNorm_mul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hk.1, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hδ k hk).1 hk.1
    · simp only [L, K, ite_eq_right hj, ← map_sub, add_assoc, add_sub_cancel_left, lm,
        ContinuousLinearMap.opNorm_mul_apply]
      have hDk := continuousOn_time_slice hkR hD
      have hD₁k := continuousOn_time_slice hkR hD₁
      have hs := hD₁k.norm.const_mul k
      calc
        (∫ t in 0..Real.pi, ‖D k t + k • D₁ k t‖) ≤
            ∫ t in 0..Real.pi, (‖D k t‖ + k * ‖D₁ k t‖) := by
          apply intervalIntegral.integral_mono_on hab
            ((hDk.add (hD₁k.const_smul k)).norm.intervalIntegrable_of_Icc hab)
            ((hDk.norm.add hs).intervalIntegrable_of_Icc hab)
          intro t _
          change ‖D k t + k • D₁ k t‖ ≤ ‖D k t‖ + k * ‖D₁ k t‖
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk.1] using
            norm_add_le (D k t) (k • D₁ k t)
        _ ≤ 2 * δ := by
          rw [intervalIntegral.integral_add (hDk.norm.intervalIntegrable_of_Icc hab)
            (hs.intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul]
          have hkδ := mul_le_mul_of_nonneg_left (hδ k hk).2 hk.1
          have hsmall := mul_le_of_le_one_left hδ₀ (hk.2.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))
          linarith only [(hδ k hk).1, hkδ, hsmall]
  have hdiff' (j : ℕ) (k : ℝ) (hk : k ∈ P) :
      (∫ t in 0..Real.pi, ‖L j k t - K j k t‖) ≤ 2 * δ := by
    refine (hdiff j k hk).trans ?_
    split
    · exact mul_le_mul_of_nonneg_right (hk.2.trans (by norm_num)) hδ₀
    · exact le_rfl
  have hLbound (j : ℕ) (k : ℝ) (hk : k ∈ P) :
      (∫ t in 0..Real.pi, ‖L j k t‖) ≤ M := by
    have hkR := Ioo_subset_Icc_self (hRP hk)
    have hl := continuousOn_time_slice hkR (hL j)
    have hkc := continuousOn_time_slice hkR (hK j)
    calc
      (∫ t in 0..Real.pi, ‖L j k t‖) ≤
          ∫ t in 0..Real.pi, (‖L j k t - K j k t‖ + ‖K j k t‖) := by
        apply intervalIntegral.integral_mono_on hab (hl.norm.intervalIntegrable_of_Icc hab)
          (((hl.sub hkc).norm.add hkc.norm).intervalIntegrable_of_Icc hab)
        intro t _
        change ‖L j k t‖ ≤ ‖L j k t - K j k t‖ + ‖K j k t‖
        simpa only [sub_add_cancel] using norm_add_le (L j k t - K j k t) (K j k t)
      _ ≤ M := by
        rw [intervalIntegral.integral_add
          (f := fun t => ‖L j k t - K j k t‖) (g := fun t => ‖K j k t‖)
          ((hl.sub hkc).norm.intervalIntegrable_of_Icc hab) (hkc.norm.intervalIntegrable_of_Icc hab)]
        dsimp only [M]
        linarith only [hdiff' j k hk, hKbound j k hk, hδ₁]
  have hcomp := norm_sub_iteratedDerivWithin_linear_ode_le hab hP hM
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ₀) (n := 1)
    (fun j _ => (hL j).mono hsub) (fun j _ => (hK j).mono hsub)
    (fun j hj k hk t ht => hL' j hj k (hRP (Ioo_subset_Icc_self hk)) t ht)
    (fun j hj k _ t _ => hK' j hj k t)
    (fun k hk => hYc k (Ioo_subset_Icc_self (hRP hk))) (fun k _ => hWc k)
    (fun k hk => hY₀ k (Ioo_subset_Icc_self (hRP hk))) (fun k _ => hW₀ k)
    (fun k hk t ht => hYt k (Ioo_subset_Icc_self (hRP hk)) t (Ioo_subset_Icc_self ht))
    (fun k _ t _ => hWt k t) (fun j _ => hLbound j)
    (fun j _ k hk => (hKbound j k hk).trans (by dsimp [M]; linarith))
    (fun j _ => hdiff' j)
  refine ⟨Y, hY, hY₀, fun k hk t ht => hYt k hk t ht, ?_⟩
  intro k hk t ht
  have hkR := Ioo_subset_Icc_self (hRP hk)
  refine ⟨hYdiff k hk t ht, ?_, ?_⟩
  · have hv := norm_sub_le_mul_exp_integral_of_hasDerivAt_linear
      (hYc k hkR) (hWc k) (continuousOn_time_slice hkR (hL 0)) (continuousOn_time_slice hkR (hK 0))
      (fun s hs => hYt k hkR s (Ioo_subset_Icc_self hs)) (fun s _ => hWt k s) t ht
    have hd0 : (∫ s in 0..Real.pi, ‖L 0 k s - K 0 k s‖) ≤ k * δ := by
      simpa only [↓reduceIte] using hdiff 0 k hk
    have heK : Real.exp (∫ s in 0..Real.pi, ‖K 0 k s‖) ≤ Real.exp M :=
      Real.exp_le_exp.mpr ((hKbound 0 k hk).trans (by dsimp [M]; linarith))
    have heL := Real.exp_le_exp.mpr (hLbound 0 k hk)
    rw [hY₀ k hkR, hW₀, sub_self, norm_zero, norm_one, one_mul, zero_add] at hv
    calc
      ‖Y k t - W k t‖ ≤ (Real.exp M * (k * δ)) * Real.exp M :=
        hv.trans (mul_le_mul (mul_le_mul heK hd0
          (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)) (Real.exp_pos _).le)
          heL (Real.exp_pos _).le (by positivity [hk.1]))
      _ = (Real.exp M * Real.exp M) * (δ * k) := by ring
      _ ≤ (Real.exp M * Real.exp M + 2 * B) * (δ * k) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) hB))
          (mul_nonneg hδ₀ hk.1)
      _ = _ := (mul_assoc _ _ _).symm
  · have hu := uniqueDiffOn_Icc hP k hk
    have hv := hcomp 1 le_rfl k hk t ht
    rw [iteratedDerivWithin_one, iteratedDerivWithin_one, norm_one, mul_one] at hv
    have hyeq : derivWithin (fun v => Y v t) P k = deriv (fun v => Y v t) k :=
      (hYdiff k hk t ht).hasDerivAt.hasDerivWithinAt.derivWithin hu
    have hweq : derivWithin (fun v => W v t) P k = deriv (fun v => W v t) k :=
      (hWdiff k t).hasDerivAt.hasDerivWithinAt.derivWithin hu
    have hv' : ‖derivWithin (fun v => Y v t) P k - derivWithin (fun v => W v t) P k‖ ≤
        B * (2 * δ) := hv
    rw [hyeq, hweq] at hv'
    change ‖deriv (fun v => Y v t) k - deriv (fun v => W v t) k‖ ≤ _
    exact hv'.trans (by
      change B * (2 * δ) ≤ (Real.exp M * Real.exp M + 2 * B) * δ
      rw [← mul_assoc, mul_comm B 2]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hδ₀)

end NLW
