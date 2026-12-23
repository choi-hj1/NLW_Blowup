module

public import NLW.Acoustic.FiniteTrialEmbedding
public import NLW.Acoustic.FiniteTrialTameSplit
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed-norm estimates for the finite-trial normal velocity -/

public section

namespace NLW

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "V" => shiftedAcousticTrial
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "W" => graphTangentialWord
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "P" => continuousMatrixMultiplier (ν := outerTransverseMeasure)

private theorem graphWordsThrough_subset {a b : ℕ} (hab : a ≤ b) :
    graphWordsThrough Letter a ⊆ graphWordsThrough Letter b :=
  fun _ hw => mem_graphWordsThrough.mpr ((mem_graphWordsThrough.mp hw).trans hab)

/-- The projected word norm is monotone in the maximum word length. -/
theorem shifted_projected_word_norm_mono {N a b : ℕ} (J : ℝ) (hab : a ≤ b) (x : V N) :
    shiftedProjectedWordNorm J a x ≤ shiftedProjectedWordNorm J b x := by
  unfold shiftedProjectedWordNorm
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (graphWordsThrough_subset hab) (fun _ _ _ => sq_nonneg _))

private theorem word_norm_le_of_word_bounds {N k s : ℕ} {J T : ℝ} (hks : k ≤ s)
    (x : V N) (hT : 0 ≤ T) (hw : ∀ w : List Letter, w.length ≤ k → ‖W (D N J) w x‖ ≤ T) :
    shiftedProjectedWordNorm J k x ≤ √(graphWordsThrough Letter s).card * T := by
  have hsum : (∑ w ∈ graphWordsThrough Letter k, ‖W (D N J) w x‖ ^ 2) ≤
      (graphWordsThrough Letter k).card * T ^ 2 := calc
    _ ≤ ∑ _ ∈ graphWordsThrough Letter k, T ^ 2 := Finset.sum_le_sum fun w h =>
      pow_le_pow_left₀ (norm_nonneg _) (hw w (mem_graphWordsThrough.mp h)) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hroot := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hT] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (Nat.cast_le.mpr (Finset.card_le_card (graphWordsThrough_subset hks)))) hT)

private theorem mass_word_constant_nonneg {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (k : ℕ) :
    0 ≤ shiftedProjectedMassWordConstant c K k := by
  induction k with
  | zero => exact inv_nonneg.mpr hc.le
  | succ k ih =>
    change 0 ≤ shiftedProjectedMassWordConstant c K k +
      (1 + K * shiftedProjectedMassWordConstant c K k) / c
    positivity

/-- A coercive compressed mass solve bounds each velocity word through order
m - 1, its word Sobolev norm, and the supremum norm of its array lift.
Coefficient words through order m / 2 are bounded in supremum norm, and
higher words through order m are bounded entrywise in L². The constants
are independent of the trial cutoff. -/
theorem norm_shifted_projected_mass_solve_tame_le
    {N m : ℕ} {J c L B R : ℝ} (hJ : 4 ≤ J) (hm : 10 ≤ m)
    (hc : 0 < c) (hL : 0 ≤ L) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (A : List Letter → C(OuterTorus × UnitSphere, Fin 6 → Fin 6 → ℝ))
    (hA : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (A p)) (P (A (i :: p))))
    (hlo : ∀ p : List Letter, p.length ≤ m / 2 → ‖A p‖ ≤ L)
    (hhi : ∀ p : List Letter, m / 2 < p.length → p.length ≤ m →
      ∀ i j, ‖shiftedCoefficientEntryL2 (A p) i j‖ ≤ B)
    (x f : V N)
    (hcoer : ∀ z : V N, c * ‖(z : H)‖ ^ 2 ≤ inner ℝ (z : H) (P (A []) z))
    (heq : graphGalerkinCompression (V N) (P (A [])) x = f)
    (hf : ∀ w : List Letter, w.length ≤ m - 1 → ‖W (D N J) w f‖ ≤ R) :
    let E := 536 * √(4 * Real.pi * J ^ 2)
    let S := √(graphWordsThrough Letter (m - 1)).card
    let K := (2 : ℝ) ^ (m - 1) * (6 * L + 36 * B * E) * S
    let T := shiftedProjectedMassWordConstant c K (m - 1) * R
    (∀ w : List Letter, w.length ≤ m - 1 → ‖W (D N J) w x‖ ≤ T) ∧
      shiftedProjectedWordNorm J (m - 1) x ≤ S * T ∧
      ‖shiftedAcousticTrialArrayLift N x‖ ≤ E * (S * T) := by
  let E := 536 * √(4 * Real.pi * J ^ 2)
  let S := √(graphWordsThrough Letter (m - 1)).card
  let K := (2 : ℝ) ^ (m - 1) * (6 * L + 36 * B * E) * S
  let F := shiftedProjectedMassWordConstant c K
  let M := graphGalerkinCompression (V N) (P (A []))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hF : ∀ k, 0 ≤ F k := mass_word_constant_nonneg hc hK
  have hsolve (k : ℕ) (hk : k ≤ m - 1) (w : List Letter) (hw : w.length ≤ k) :
      ‖W (D N J) w x‖ ≤ F k * R := by
    induction k generalizing w with
    | zero =>
      have hw₀ : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      have hf₀ : ‖f‖ ≤ R := by
        simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using hf [] (Nat.zero_le _)
      have h₀ := mul_norm_le_graphGalerkinCompression (V N) (P (A [])) hcoer x
      rw [heq] at h₀
      change ‖x‖ ≤ c⁻¹ * R
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (h₀.trans hf₀))
    | succ k ih =>
      have hk' : k ≤ m - 1 := (Nat.le_succ k).trans hk
      have hprev : shiftedProjectedWordNorm J k x ≤ S * (F k * R) :=
        word_norm_le_of_word_bounds hk' x (mul_nonneg (hF k) hR) (ih hk')
      have hmin : shiftedProjectedWordNorm J (min k (m / 2 + 4)) x ≤
          shiftedProjectedWordNorm J k x :=
        shifted_projected_word_norm_mono J (min_le_left _ _) x
      have hSob (q : List Letter) (hq : q.length + 4 ≤ min k (m / 2 + 4)) :
          ‖shiftedAcousticTrialArrayLift N (W (D N J) q x)‖ ≤
            E * shiftedProjectedWordNorm J (min k (m / 2 + 4)) x :=
        (norm_shiftedAcousticTrialArrayLift_word_le hJ q x).trans (mul_le_mul_of_nonneg_left
          (shifted_projected_word_norm_mono J hq x) hE)
      have hcomm := norm_shifted_projected_mass_commutator_tame_le
        hm (k := k + 1) (by omega) hL hB hE A hA hlo hhi x hSob w hw
      change ‖W (D N J) w (M x) - M (W (D N J) w x)‖ ≤
        (2 : ℝ) ^ (k + 1) * (6 * L * shiftedProjectedWordNorm J k x +
          36 * B * E * shiftedProjectedWordNorm J (min k (m / 2 + 4)) x) at hcomm
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num) hk
      have hcomm' : ‖W (D N J) w f - M (W (D N J) w x)‖ ≤ K * (F k * R) := calc
        _ ≤ (2 : ℝ) ^ (k + 1) * (6 * L * shiftedProjectedWordNorm J k x +
            36 * B * E * shiftedProjectedWordNorm J (min k (m / 2 + 4)) x) := by
          rw [← heq]
          exact hcomm
        _ ≤ (2 : ℝ) ^ (m - 1) * (6 * L * (S * (F k * R)) +
            36 * B * E * (S * (F k * R))) :=
          mul_le_mul hpow
            (add_le_add (mul_le_mul_of_nonneg_left hprev (by positivity))
              (mul_le_mul_of_nonneg_left (hmin.trans hprev) (by positivity)))
            (by unfold shiftedProjectedWordNorm; positivity) (by positivity)
        _ = _ := by dsimp only [K]; ring
      have hnorm : c * ‖W (D N J) w x‖ ≤ R + K * (F k * R) := calc
        _ ≤ ‖M (W (D N J) w x)‖ :=
          mul_norm_le_graphGalerkinCompression (V N) (P (A [])) hcoer _
        _ = ‖W (D N J) w f - (W (D N J) w f - M (W (D N J) w x))‖ := by
          rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hf w (hw.trans hk)) hcomm')
      calc
        _ ≤ (R + K * (F k * R)) / c := (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans hnorm)
        _ = ((1 + K * F k) / c) * R := by ring
        _ ≤ F (k + 1) * R := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hF k)) hR
  have hwords := hsolve (m - 1) le_rfl
  have hnorm : shiftedProjectedWordNorm J (m - 1) x ≤ S * (F (m - 1) * R) :=
    word_norm_le_of_word_bounds le_rfl x (mul_nonneg (hF _) hR) hwords
  exact ⟨hwords, hnorm, (norm_shiftedAcousticTrialArrayLift_le hJ x).trans
    (mul_le_mul_of_nonneg_left
      ((shifted_projected_word_norm_mono J (show 4 ≤ m - 1 by omega) x).trans hnorm) hE)⟩

end NLW
