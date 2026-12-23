module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import NLW.Oscillator.SmallChange
public import NLW.Oscillator.SmallRotation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import NLW.Oscillator.LinearEvolution
import NLW.Oscillator.LinearJet

/-!
# Smooth transfer for the small-frequency polynomial generator

The normalized real transfer is defined for all frequencies and times. Polynomial dependence
on frequency and continuity in time suffice for smooth dependence on frequency at each time.
-/

public section

open Set
open scoped BigOperators ContDiff Matrix.Norms.Operator

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- The rotation generator plus a polynomial defect, with the common frequency factor. -/
@[expose] noncomputable def smallPolynomialGenerator (N : ℕ) (D : ℕ → ℝ → Mat₂)
    (k t : ℝ) : Mat₂ :=
  k • (rotationGenerator + ∑ j ∈ Finset.range N, k ^ j • D j t)

private noncomputable def smallPolynomialGeneratorJet (N : ℕ) (D : ℕ → ℝ → Mat₂)
    (n : ℕ) (k t : ℝ) : Mat₂ :=
  iteratedDeriv n (fun x : ℝ => x ^ 1) k • rotationGenerator +
    ∑ j ∈ Finset.range N, iteratedDeriv n (fun x : ℝ => x ^ (j + 1)) k • D j t

private theorem smallPolynomialGeneratorJet_zero (N : ℕ) (D : ℕ → ℝ → Mat₂) (k t : ℝ) :
    smallPolynomialGeneratorJet N D 0 k t = smallPolynomialGenerator N D k t := by
  simp only [smallPolynomialGeneratorJet, smallPolynomialGenerator, iteratedDeriv_zero,
    pow_zero, mul_one, smul_add, Finset.smul_sum, smul_smul, pow_succ']

private theorem contDiff_power (m : ℕ) : ContDiff ℝ ∞ (fun x : ℝ => x ^ m) :=
  contDiff_id.pow m

private theorem continuous_smallPolynomialGeneratorJet {N : ℕ} {D : ℕ → ℝ → Mat₂}
    (hD : ∀ j ∈ Finset.range N, Continuous (D j)) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => smallPolynomialGeneratorJet N D n p.1 p.2) := by
  unfold smallPolynomialGeneratorJet
  refine (((contDiff_power 1).continuous_iteratedDeriv n (by simp)).comp
    continuous_fst |>.smul continuous_const).add ?_
  exact continuous_finsetSum _ fun j hj =>
    (((contDiff_power (j + 1)).continuous_iteratedDeriv n (by simp)).comp
      continuous_fst).smul ((hD j hj).comp continuous_snd)

private theorem hasDerivAt_smallPolynomialGeneratorJet
    (N : ℕ) (D : ℕ → ℝ → Mat₂) (n : ℕ) (k t : ℝ) :
    HasDerivAt (fun u => smallPolynomialGeneratorJet N D n u t)
      (smallPolynomialGeneratorJet N D (n + 1) k t) k := by
  have h (m : ℕ) : HasDerivAt (iteratedDeriv n (fun x : ℝ => x ^ m))
      (iteratedDeriv (n + 1) (fun x : ℝ => x ^ m) k) k := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_power m).differentiable_iteratedDeriv n (by simp) k).hasDerivAt
  exact ((h 1).smul_const rotationGenerator).add
    (HasDerivAt.fun_sum fun j _ => (h (j + 1)).smul_const (D j t))

/-- The polynomial generator is jointly continuous in frequency and time. -/
theorem continuous_smallPolynomialGenerator {N : ℕ} {D : ℕ → ℝ → Mat₂}
    (hD : ∀ j ∈ Finset.range N, Continuous (D j)) :
    Continuous (fun p : ℝ × ℝ => smallPolynomialGenerator N D p.1 p.2) := by
  simpa only [smallPolynomialGeneratorJet_zero] using continuous_smallPolynomialGeneratorJet hD 0

private theorem continuous_smallPolynomialGenerator_time {N : ℕ} {D : ℕ → ℝ → Mat₂}
    (hD : ∀ j ∈ Finset.range N, Continuous (D j)) (k : ℝ) :
    Continuous (smallPolynomialGenerator N D k) :=
  (continuous_smallPolynomialGenerator hD).comp (continuous_const.prodMk continuous_id)

private theorem existsUnique_smallPolynomialTransfer (N : ℕ) (D : ℕ → ℝ → Mat₂)
    (hD : ∀ j ∈ Finset.range N, Continuous (D j)) (k : ℝ) :
    ∃! Y : ℝ → Mat₂, Y 0 = 1 ∧
      ∀ t, HasDerivAt Y (smallPolynomialGenerator N D k t * Y t) t := by
  have h := existsUnique_global_affine_ode
    ((ContinuousLinearMap.mul ℝ Mat₂).continuous.comp
      (continuous_smallPolynomialGenerator_time hD k))
    (continuous_const (y := (0 : Mat₂))) 0 (1 : Mat₂)
  simp only [Function.comp_def, ContinuousLinearMap.mul_apply', add_zero] at h
  exact h

/-- The identity-normalized fundamental matrix for the polynomial generator. -/
noncomputable def smallPolynomialTransfer (N : ℕ) (D : ℕ → ℝ → Mat₂)
    (hD : ∀ j ∈ Finset.range N, Continuous (D j)) (k : ℝ) : ℝ → Mat₂ :=
  (existsUnique_smallPolynomialTransfer N D hD k).exists.choose

variable {N : ℕ} {D : ℕ → ℝ → Mat₂} (hD : ∀ j ∈ Finset.range N, Continuous (D j))

/-- The normalized transfer starts at the identity at every frequency. -/
@[simp] theorem smallPolynomialTransfer_initial (k : ℝ) :
    smallPolynomialTransfer N D hD k 0 = 1 :=
  (existsUnique_smallPolynomialTransfer N D hD k).exists.choose_spec.1

/-- The transfer solves the matrix evolution equation on the full time line. -/
theorem hasDerivAt_smallPolynomialTransfer (k t : ℝ) :
    HasDerivAt (smallPolynomialTransfer N D hD k)
      (smallPolynomialGenerator N D k t * smallPolynomialTransfer N D hD k t) t :=
  (existsUnique_smallPolynomialTransfer N D hD k).exists.choose_spec.2 t

/-- Any global solution with identity initial data is the normalized transfer. -/
theorem eq_smallPolynomialTransfer {k : ℝ} {Y : ℝ → Mat₂} (hY₀ : Y 0 = 1)
    (hY : ∀ t, HasDerivAt Y (smallPolynomialGenerator N D k t * Y t) t) :
    Y = smallPolynomialTransfer N D hD k :=
  (existsUnique_smallPolynomialTransfer N D hD k).unique ⟨hY₀, hY⟩
    (existsUnique_smallPolynomialTransfer N D hD k).exists.choose_spec

/-- A solution initialized to the identity agrees with the transfer on any closed
time interval containing the initial time. -/
theorem eqOn_smallPolynomialTransfer {k a b : ℝ} {Y : ℝ → Mat₂} (h₀ : 0 ∈ Icc a b)
    (hY₀ : Y 0 = 1)
    (hY : ∀ t ∈ Icc a b,
      HasDerivWithinAt Y (smallPolynomialGenerator N D k t * Y t) (Icc a b) t) :
    EqOn Y (smallPolynomialTransfer N D hD k) (Icc a b) := by
  let mul := ContinuousLinearMap.mul ℝ Mat₂
  refine eqOn_of_hasDerivWithinAt_affine_ode (g := 0)
    (mul.continuous.comp (continuous_smallPolynomialGenerator_time hD k)).continuousOn h₀
    (fun t ht => ?_) (fun t _ => ?_) (hY₀.trans (smallPolynomialTransfer_initial hD k).symm)
  · simp only [Function.comp_def, mul, ContinuousLinearMap.mul_apply', Pi.zero_apply, add_zero]
    exact hY t ht
  · simp only [Function.comp_def, mul, ContinuousLinearMap.mul_apply', Pi.zero_apply, add_zero]
    exact (hasDerivAt_smallPolynomialTransfer hD k t).hasDerivWithinAt

/-- Zero frequency has the constant identity transfer. -/
@[simp] theorem smallPolynomialTransfer_zero (t : ℝ) :
    smallPolynomialTransfer N D hD 0 t = 1 := by
  have hconst : (fun _ : ℝ => (1 : Mat₂)) = smallPolynomialTransfer N D hD 0 :=
    eq_smallPolynomialTransfer hD rfl fun s => by
      simp only [smallPolynomialGenerator, zero_smul, zero_mul]
      exact hasDerivAt_const s (1 : Mat₂)
  exact (congrFun hconst t).symm

private theorem contDiff_of_global_linear_ode
    {L : ℕ → ℝ → ℝ → Mat₂ →L[ℝ] Mat₂} {Y : ℝ → ℝ → Mat₂}
    (hL : ∀ n, Continuous (fun p : ℝ × ℝ => L n p.1 p.2))
    (hL' : ∀ n k t, HasDerivAt (fun u => L n u t) (L (n + 1) k t) k)
    (hinit : ∀ k, Y k 0 = 1)
    (hY : ∀ k t, HasDerivAt (Y k) (L 0 k t (Y k t)) t)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun k => Y k t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  have hlo : k - 1 < k := sub_lt_self _ zero_lt_one
  have hhi : k < k + 1 := lt_add_of_pos_right _ zero_lt_one
  have h := contDiffOn_infty_of_hasDerivAt_affine_ode (Y := Y) (L := L) (g := 0)
    ht (hlo.trans hhi) (fun n => (hL n).continuousOn) (fun _ => continuousOn_const)
    (fun n u _ s _ => hL' n u s) (fun _ u _ _ _ => hasDerivAt_const u 0)
    (fun u _ => HasDerivAt.continuousOn (fun s _ => hY u s)) (fun u _ => hinit u)
    (fun u _ s _ => by
      simp only [Pi.zero_apply, add_zero]
      exact hY u s) t ⟨ht, le_rfl⟩
  exact h.contDiffAt (Icc_mem_nhds hlo hhi)

/-- At each time the transfer is smooth on the entire real frequency line. -/
theorem contDiff_smallPolynomialTransfer (t : ℝ) :
    ContDiff ℝ ∞ (fun k => smallPolynomialTransfer N D hD k t) := by
  let mul := ContinuousLinearMap.mul ℝ Mat₂
  let L (n : ℕ) (k s : ℝ) := mul (smallPolynomialGeneratorJet N D n k s)
  have hL (n : ℕ) : Continuous (fun p : ℝ × ℝ => L n p.1 p.2) :=
    mul.continuous.comp (continuous_smallPolynomialGeneratorJet hD n)
  have hL' (n : ℕ) (k s : ℝ) : HasDerivAt (fun u => L n u s) (L (n + 1) k s) k :=
    mul.hasFDerivAt.comp_hasDerivAt k (hasDerivAt_smallPolynomialGeneratorJet N D n k s)
  have hY (k s : ℝ) : HasDerivAt (smallPolynomialTransfer N D hD k)
      (L 0 k s (smallPolynomialTransfer N D hD k s)) s := by
    simpa only [L, mul, smallPolynomialGeneratorJet_zero, ContinuousLinearMap.mul_apply']
      using hasDerivAt_smallPolynomialTransfer hD k s
  by_cases ht : 0 ≤ t
  · exact contDiff_of_global_linear_ode hL hL' (smallPolynomialTransfer_initial hD) hY ht
  · have h := contDiff_of_global_linear_ode
      (L := fun n k s => -L n k (-s)) (Y := fun k s => smallPolynomialTransfer N D hD k (-s))
      (fun n => ((hL n).comp (continuous_fst.prodMk continuous_snd.neg)).neg)
      (fun n k s => (hL' n k (-s)).neg)
      (fun k => by simpa only [neg_zero] using smallPolynomialTransfer_initial hD k)
      (fun k s => by
        change HasDerivAt (fun r => smallPolynomialTransfer N D hD k (-r))
          (-(L 0 k (-s) (smallPolynomialTransfer N D hD k (-s)))) s
        have hrev := (hY k (-s)).scomp s (hasDerivAt_id' (x := s)).neg
        simp only [neg_one_smul] at hrev
        exact hrev)
      (t := -t) (neg_nonneg.mpr (le_of_not_ge ht))
    simpa only [neg_neg] using h

/-- Each entry is globally smooth in frequency, in the form used by the divided factors. -/
theorem contDiff_smallPolynomialTransfer_entry (t : ℝ) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun k => smallPolynomialTransfer N D hD k t i j) := by
  let entry : Mat₂ →L[ℝ] ℝ :=
    (show Mat₂ →ₗ[ℝ] ℝ from
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).mkContinuous 1 fun A => by
      change ‖A i j‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm A i j
  exact entry.contDiff.comp (contDiff_smallPolynomialTransfer hD t)

private noncomputable def smallHillDefectCoeff (P g : ℝ → ℝ) (α E : ℝ) : ℕ → ℝ → Mat₂
  | 0, t => (1 - g t ^ 2 / E) • !![0, 0; 1, 0]
  | 1, t => (α * P t * g t / E) • !![1, 0; 0, -1]
  | 2, t => ((α * P t) ^ 2 / E) • !![0, 1; 0, 0]
  | _ + 3, _ => 0

private theorem continuous_smallHillDefectCoeff {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (α E : ℝ) (j : ℕ) :
    Continuous (smallHillDefectCoeff P g α E j) := by
  rcases j with _ | _ | _ | j
  · exact (continuous_const.sub ((hg.pow 2).div_const E)).smul continuous_const
  · exact (((continuous_const.mul hP).mul hg).div_const E).smul continuous_const
  · exact ((((continuous_const.mul hP).pow 2).div_const E)).smul continuous_const
  · exact continuous_const

private theorem smallPolynomialGenerator_eq_smallHillGenerator (P g : ℝ → ℝ) (α E k t : ℝ) :
    smallPolynomialGenerator 3 (smallHillDefectCoeff P g α E) k t =
      smallHillGenerator P g α E k t := by
  unfold smallPolynomialGenerator smallHillGenerator
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Finset.sum_range_succ, smallHillDefectCoeff, rotationGenerator,
      smallHillReducedGenerator, Matrix.add_apply, Matrix.smul_apply] <;> ring

section Hill

variable {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g) (α E : ℝ)

/-- The normalized real transfer for the small-frequency Hill generator. -/
noncomputable def smallHillTransfer (k : ℝ) : ℝ → Mat₂ :=
  smallPolynomialTransfer 3 (smallHillDefectCoeff P g α E)
    (fun j _ => continuous_smallHillDefectCoeff hP hg α E j) k

/-- The small-frequency Hill transfer starts at the identity. -/
@[simp] theorem smallHillTransfer_initial (k : ℝ) : smallHillTransfer hP hg α E k 0 = 1 :=
  smallPolynomialTransfer_initial _ k

/-- At zero frequency the Hill transfer is the identity at every time. -/
@[simp] theorem smallHillTransfer_zero (t : ℝ) : smallHillTransfer hP hg α E 0 t = 1 :=
  smallPolynomialTransfer_zero _ t

/-- The small-frequency Hill transfer solves the transformed matrix ODE, including at zero. -/
theorem hasDerivAt_smallHillTransfer (k t : ℝ) :
    HasDerivAt (smallHillTransfer hP hg α E k)
      (smallHillGenerator P g α E k t * smallHillTransfer hP hg α E k t) t := by
  rw [← smallPolynomialGenerator_eq_smallHillGenerator]
  exact hasDerivAt_smallPolynomialTransfer _ k t

/-- Every identity-normalized Hill evolution on a closed interval containing zero agrees
with the canonical Hill transfer throughout that interval. -/
theorem eqOn_smallHillTransfer {k a b : ℝ} {Y : ℝ → Mat₂} (h₀ : 0 ∈ Icc a b)
    (hY₀ : Y 0 = 1)
    (hY : ∀ t ∈ Icc a b,
      HasDerivWithinAt Y (smallHillGenerator P g α E k t * Y t) (Icc a b) t) :
    EqOn Y (smallHillTransfer hP hg α E k) (Icc a b) := by
  apply eqOn_smallPolynomialTransfer _ h₀ hY₀
  intro t ht
  rw [smallPolynomialGenerator_eq_smallHillGenerator]
  exact hY t ht

/-- Every Hill transfer entry at a fixed time is smooth on the full frequency line. -/
theorem contDiff_smallHillTransfer_entry (t : ℝ) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun k => smallHillTransfer hP hg α E k t i j) :=
  contDiff_smallPolynomialTransfer_entry _ t i j

end Hill

end NLW
