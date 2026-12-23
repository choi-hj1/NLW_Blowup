module

public import NLW.Acoustic.FiniteTrialEmbedding
public import NLW.Acoustic.FiniteTrialTameSplit
import NLW.Acoustic.FiniteTrialNormalVelocity
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed-norm estimates for the finite acoustic trial right-hand side -/

public section

namespace NLW

local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MatrixField" => C(OuterTorus × UnitSphere, Fin 6 → Fin 6 → ℝ)
local notation "P" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "V" => shiftedAcousticTrial
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "W" => graphTangentialWord
local notation "M" => fun N A => graphGalerkinCompression (V N) (P A)

private theorem trial_word_mul_eq {N m : ℕ} {J : ℝ}
    (A : List Letter → MatrixField)
    (hA : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (A p)) (P (A (i :: p))))
    (x : V N) (w p : List Letter) (hw : w.length + p.length ≤ m) :
    W (D N J) w (M N (A p) x) =
      ((graphWordSplits w).map fun q => M N (A (q.1 ++ p)) (W (D N J) q.2 x)).sum := by
  induction w generalizing p with
  | nil => simp only [graphTangentialWord, ContinuousLinearMap.id_apply, graphWordSplits,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append, add_zero]
  | cons i w ih =>
    have hw' : w.length + p.length ≤ m := by simp only [List.length_cons] at hw; omega
    rw [graphTangentialWord, ContinuousLinearMap.comp_apply, ih p hw', map_list_sum]
    simp only [graphWordSplits, List.map_append, List.map_map, List.sum_append, Function.comp_def]
    have hterm (q : List Letter × List Letter) (hq : q ∈ graphWordSplits w) :
        D N J i (M N (A (q.1 ++ p)) (W (D N J) q.2 x)) =
          M N (A ((i :: q.1) ++ p)) (W (D N J) q.2 x) +
            M N (A (q.1 ++ p)) (W (D N J) (i :: q.2) x) := by
      have hlen := graphWordSplits_length hq
      have hlt : (q.1 ++ p).length < m := by
        simp only [List.length_cons, List.length_append] at hw ⊢
        omega
      exact shifted_trial_deriv_compression (hA _ hlt i) N _
    exact (congrArg List.sum (List.map_congr_left hterm)).trans (List.sum_map_add ..)

private theorem trial_word_splits_card (w : List Letter) :
    (graphWordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [graphWordSplits, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two]

private theorem norm_mapped_trial_sum_le {ι : Type*} {N : ℕ}
    (s : List ι) (f : ι → V N) {K : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ K) :
    ‖(s.map f).sum‖ ≤ (s.length : ℝ) * K := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).trans_eq (by ring))

/-- An ordinary word on a compressed product costs the combined lengths of
the outer word and the fixed word already acting on the state. Low coefficient
words use the uniform matrix norm. High coefficient words use entrywise L²
and leave four orders for embedding the state factor. -/
theorem norm_shifted_projected_product_word_tame_le
    {N m : ℕ} {J L B : ℝ} (hJ : 4 ≤ J) (hm : 10 ≤ m) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (A : List Letter → MatrixField)
    (hA : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (A p)) (P (A (i :: p))))
    (hlo : ∀ p : List Letter, p.length ≤ m / 2 → ‖A p‖ ≤ L)
    (hhi : ∀ p : List Letter, m / 2 < p.length → p.length ≤ m →
      ∀ i j, ‖shiftedCoefficientEntryL2 (A p) i j‖ ≤ B)
    (u : V N) (w v : List Letter) (hw : w.length + v.length ≤ m) :
    let E := 536 * √(4 * Real.pi * J ^ 2)
    ‖W (D N J) w (M N (A []) (W (D N J) v u))‖ ≤
      (2 : ℝ) ^ w.length * ((6 * L + 36 * B * E) * shiftedProjectedWordNorm J m u) := by
  let E := 536 * √(4 * Real.pi * J ^ 2)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  change _ ≤ (2 : ℝ) ^ w.length * ((6 * L + 36 * B * E) * shiftedProjectedWordNorm J m u)
  rw [trial_word_mul_eq A hA _ w [] (by simpa only [List.length_nil, add_zero] using
    (Nat.le_trans (Nat.le_add_right w.length v.length) hw))]
  simp only [List.append_nil]
  have hcount : ((graphWordSplits w).length : ℝ) = (2 : ℝ) ^ w.length := by
    exact_mod_cast trial_word_splits_card w
  rw [← hcount]
  apply norm_mapped_trial_sum_le
  intro q hq
  have hlen := graphWordSplits_length hq
  rw [← graph_tangentialWord_append_apply]
  have hqv : (q.2 ++ v).length ≤ m := by rw [List.length_append]; omega
  have hterm := norm_shifted_trial_tame_product_le (m := m) (d := m) hL hB hE A u q.1 (q.2 ++ v)
    (hlo q.1) (fun hp => hhi q.1 hp (by omega))
    (fun hs => (norm_shiftedAcousticTrialArrayLift_word_le hJ _ u).trans
      (mul_le_mul_of_nonneg_left (shifted_projected_word_norm_mono J hs u) hE))
    hqv (fun hp => by rw [List.length_append]; omega)
  exact hterm.trans_eq (by ring)

/-- Each right-hand side word through order `m - 1` is bounded by the state
word norm through `m` and the projected forcing word norm through `m - 1`.
The five expanded fluxes use their ordinary multiplier derivatives and fixed
tangential directions. The bound is uniform over the trial cutoffs. -/
theorem norm_shifted_projected_rhs_word_tame_le
    {N m : ℕ} {J L B : ℝ} (hJ : 4 ≤ J) (hm : 10 ≤ m) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (Q : List Letter → MatrixField) (S : Letter → List Letter → MatrixField)
    (hQ : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (Q p)) (P (Q (i :: p))))
    (hS : ∀ j p, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (S j p)) (P (S j (i :: p))))
    (hQlo : ∀ p : List Letter, p.length ≤ m / 2 → ‖Q p‖ ≤ L)
    (hSlo : ∀ j p, p.length ≤ m / 2 → ‖S j p‖ ≤ L)
    (hQhi : ∀ p : List Letter, m / 2 < p.length → p.length ≤ m →
      ∀ a b, ‖shiftedCoefficientEntryL2 (Q p) a b‖ ≤ B)
    (hShi : ∀ j p, m / 2 < p.length → p.length ≤ m →
      ∀ a b, ‖shiftedCoefficientEntryL2 (S j p) a b‖ ≤ B)
    (u f : V N) (w : List Letter) (hw : w.length ≤ m - 1) :
    let E := 536 * √(4 * Real.pi * J ^ 2)
    ‖W (D N J) w (M N (Q []) u + f -
        ∑ j, M N (S j []) (D N J j u))‖ ≤
      6 * ((2 : ℝ) ^ (m - 1) * ((6 * L + 36 * B * E) * shiftedProjectedWordNorm J m u)) +
        shiftedProjectedWordNorm J (m - 1) f := by
  let E := 536 * √(4 * Real.pi * J ^ 2)
  let K := (6 * L + 36 * B * E) * shiftedProjectedWordNorm J m u
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hU : 0 ≤ shiftedProjectedWordNorm J m u := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hpow : (2 : ℝ) ^ w.length * K ≤ (2 : ℝ) ^ (m - 1) * K :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) hK
  have hq : ‖W (D N J) w (M N (Q []) u)‖ ≤ (2 : ℝ) ^ (m - 1) * K := by
    have h := norm_shifted_projected_product_word_tame_le hJ hm hL hB Q hQ hQlo hQhi
      u w [] (by simp only [List.length_nil, add_zero]; omega)
    exact (by
      simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using h :
      ‖W (D N J) w (M N (Q []) u)‖ ≤ (2 : ℝ) ^ w.length * K).trans hpow
  have hs (j : Letter) :
      ‖W (D N J) w (M N (S j []) (D N J j u))‖ ≤
        (2 : ℝ) ^ (m - 1) * K := by
    have h := norm_shifted_projected_product_word_tame_le hJ hm hL hB (S j) (hS j)
      (hSlo j) (hShi j) u w [j] (by
        simp only [List.length_singleton]; omega)
    exact (by
      simpa only [graphTangentialWord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        using h :
      ‖W (D N J) w (M N (S j []) (D N J j u))‖ ≤
        (2 : ℝ) ^ w.length * K).trans hpow
  rw [map_sub, map_add, map_sum]
  have hsum : ‖∑ j, W (D N J) w (M N (S j []) (D N J j u))‖ ≤
      5 * ((2 : ℝ) ^ (m - 1) * K) := calc
    _ ≤ ∑ j, ‖W (D N J) w (M N (S j []) (D N J j u))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Letter, (2 : ℝ) ^ (m - 1) * K := Finset.sum_le_sum fun j _ => hs j
    _ = _ := by simp
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hq (norm_shifted_projected_word_le_word_norm hw f))) hsum)).trans_eq
    (by change _ = 6 * ((2 : ℝ) ^ (m - 1) * K) + _; ring)

/-- The compressed normal equation gives cutoff-independent bounds for every
velocity word through order `m - 1`, the corresponding word norm, and the
uniform norm of the velocity lift. -/
theorem norm_shifted_projected_normal_velocity_tame_le
    {N m : ℕ} {J c L B : ℝ} (hJ : 4 ≤ J) (hm : 10 ≤ m)
    (hc : 0 < c) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (A Q : List Letter → MatrixField) (S : Letter → List Letter → MatrixField)
    (hder : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (A p)) (P (A (i :: p))) ∧
      HasShiftedCoefficientDeriv J i (P (Q p)) (P (Q (i :: p))) ∧
      ∀ j, HasShiftedCoefficientDeriv J i (P (S j p)) (P (S j (i :: p))))
    (hlo : ∀ p : List Letter, p.length ≤ m / 2 →
      ‖A p‖ ≤ L ∧ ‖Q p‖ ≤ L ∧ ∀ j, ‖S j p‖ ≤ L)
    (hhi : ∀ p : List Letter, m / 2 < p.length → p.length ≤ m → ∀ a b,
      ‖shiftedCoefficientEntryL2 (A p) a b‖ ≤ B ∧
      ‖shiftedCoefficientEntryL2 (Q p) a b‖ ≤ B ∧
      ∀ j, ‖shiftedCoefficientEntryL2 (S j p) a b‖ ≤ B)
    (u f v : V N)
    (hcoer : ∀ z : V N, c * ‖(z : L2Array (Fin 6) outerTransverseMeasure)‖ ^ 2 ≤
      inner ℝ (z : L2Array (Fin 6) outerTransverseMeasure) (P (A []) z))
    (heq : M N (A []) v + ∑ j, M N (S j []) (D N J j u) =
      M N (Q []) u + f) :
    let E := 536 * √(4 * Real.pi * J ^ 2)
    let C := √(graphWordsThrough Letter (m - 1)).card
    let K := (2 : ℝ) ^ (m - 1) * (6 * L + 36 * B * E)
    let R := 6 * (K * shiftedProjectedWordNorm J m u) + shiftedProjectedWordNorm J (m - 1) f
    let T := shiftedProjectedMassWordConstant c (K * C) (m - 1) * R
    (∀ w : List Letter, w.length ≤ m - 1 → ‖W (D N J) w v‖ ≤ T) ∧
      shiftedProjectedWordNorm J (m - 1) v ≤ C * T ∧
      ‖shiftedAcousticTrialArrayLift N v‖ ≤ E * (C * T) := by
  let F := M N (Q []) u + f - ∑ j, M N (S j []) (D N J j u)
  let E := 536 * √(4 * Real.pi * J ^ 2)
  let K := (2 : ℝ) ^ (m - 1) * (6 * L + 36 * B * E)
  let R := 6 * (K * shiftedProjectedWordNorm J m u) + shiftedProjectedWordNorm J (m - 1) f
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hU : 0 ≤ shiftedProjectedWordNorm J m u := Real.sqrt_nonneg _
  have hF : 0 ≤ shiftedProjectedWordNorm J (m - 1) f := Real.sqrt_nonneg _
  have hR : 0 ≤ R := by dsimp only [R, K]; positivity
  have hwords (w : List Letter) (hw : w.length ≤ m - 1) :
      ‖W (D N J) w F‖ ≤ R := by
    have h := norm_shifted_projected_rhs_word_tame_le hJ hm hL hB Q S
      (fun p hp i => (hder p hp i).2.1) (fun j p hp i => (hder p hp i).2.2 j)
      (fun p hp => (hlo p hp).2.1) (fun j p hp => (hlo p hp).2.2 j)
      (fun p hp hp' a b => (hhi p hp hp' a b).2.1) (fun j p hp hp' a b => (hhi p hp hp' a b).2.2 j)
      u f w hw
    exact h.trans_eq (by dsimp only [R, K, E]; ring)
  exact norm_shifted_projected_mass_solve_tame_le hJ hm hc hL hB hR A
    (fun p hp i => (hder p hp i).1) (fun p hp => (hlo p hp).1)
    (fun p hp hp' a b => (hhi p hp hp' a b).1) v F hcoer (eq_sub_of_add_eq heq) hwords

end NLW
