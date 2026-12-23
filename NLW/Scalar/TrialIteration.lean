module

public import NLW.Scalar.TrialCoefficients
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

import Mathlib.Tactic.Ring

/-! # Successive corrections to the scalar trial profile (Lemma 6.6)

Phase coefficients lie in the subalgebra of angle-independent data. An angle
mean extracts the acoustic source and removes the translation component before
the Hill inverse is applied.
-/

public section

namespace NLW.TrialFormalData

variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]
variable (T : TrialFormalData A J) {B : Subalgebra ℚ A}

/-- The translation mode is orthogonal to the leading profile because
twice their product is the angle derivative of the square of the profile. -/
theorem mean_angle_mul_self_eq_zero (avg : A →ₗ[ℚ] B) (P : A)
    (hMeanAngle : ∀ x, avg (T.angle x) = 0)
    (hLeibniz : ∀ x y, T.angle (x * y) = T.angle x * y + x * T.angle y) :
    avg (T.angle P * P) = 0 := by
  have h := hMeanAngle (P * P)
  rw [hLeibniz, mul_comm P (T.angle P), map_add, ← two_smul ℚ] at h
  have htwo : (2 : ℚ) ≠ 0 := by decide
  rw [← inv_smul_smul₀ htwo (avg (T.angle P * P)), h, smul_zero]

/-- A slow acoustic correction with the prescribed mean makes the remaining
Hill forcing orthogonal to the translation mode. -/
theorem mean_neg_add_mode_eq_zero (avg : A →ₗ[ℚ] B) (v S : A) (b : B)
    (hSlow : ∀ (x : A) (c : B), avg (x * (c : A)) = avg x * c)
    (hb : avg (v * v) * b = -avg (v * S)) :
    avg (v * -(v * (b : A) + S)) = 0 := by
  rw [mul_neg, mul_add, ← mul_assoc, map_neg, map_add, hSlow, hb, neg_add_cancel, neg_zero]

omit [Algebra ℚ A] in
private theorem cauchyPowCoeff_zero_degree (V : ℕ → A) (p : ℕ) :
    cauchyPowCoeff V p 0 = V 0 ^ p := by
  induction p with
  | zero => simp only [cauchyPowCoeff_zero, ite_true, pow_zero]
  | succ p ih =>
    rw [cauchyPowCoeff_succ, Finset.sum_range_one, Nat.sub_zero, ih, pow_succ']

/-- The degree-zero scalar residual is the oscillator equation. -/
theorem residualCoeff_zero_degree (p : ℕ) (f V : ℕ → A) :
    T.residualCoeff p f V 0 = T.angle (T.angle (V 0)) + V 0 ^ p := by
  simp only [residualCoeff, layerShift, cauchyPowCoeff_zero_degree, add_zero]

/-- Construct a trial phase and profile through any prescribed degree `N`.
The two inverse inputs are separate. The shifted acoustic equation is solved
in the slow subalgebra, and the Hill equation is solved on the orthogonal
complement of the translation mode. The first profile correction is the zero
solution of its homogeneous equation. The first phase correction is zero
because the frozen slow forcing is a slow multiple of the leading profile.
The sequences are extended by zero beyond the degrees used in the residual. -/
theorem exists_trial_coefficients (p N : ℕ) (P : A) (avg : A →ₗ[ℚ] B)
    (hOscillator : T.angle (T.angle P) + P ^ p = 0)
    (hMeanAngle : ∀ x, avg (T.angle x) = 0)
    (hLeibniz : ∀ x y, T.angle (x * y) = T.angle x * y + x * T.angle y)
    (hSlow : ∀ (x : A) (b : B), avg (x * (b : A)) = avg x * b)
    (hMode : IsUnit (avg (T.angle P * T.angle P)))
    (hDrift : ∀ k (b : Fin k → A), T.drift k 0 b (T.angle P) = 0)
    (hSlowWave : ∀ b : Fin 0 → A, T.slowWave 0 0 b P = P * T.slowWave 0 0 b 1)
    (hSlowWaveOne : ∀ b : Fin 0 → A, T.slowWave 0 0 b 1 ∈ B)
    (hAcoustic : ∀ m, 2 ≤ m → m < N → ∀ b : B,
      ∃ u : B, T.shiftedAcoustic m (u : A) = (b : A))
    (hHill : ∀ F, avg (T.angle P * F) = 0 →
      ∃ W, T.angleLinearization p P W = F ∧ avg (T.angle P * W) = 0) :
    ∃ (f : ℕ → B) (V : ℕ → A),
      f 0 = 0 ∧ f 1 = 0 ∧ V 0 = P ∧ V 1 = 0 ∧
      (∀ i, N ≤ i → f i = 0) ∧ (∀ i, N < i → V i = 0) ∧
      (∀ i, 0 < i → avg (T.angle P * V i) = 0) ∧
      ∀ i, i ≤ N → T.residualCoeff p (fun j ↦ (f j : A)) V i = 0 := by
  induction N with
  | zero =>
    refine ⟨fun _ ↦ 0, fun i ↦ if i = 0 then P else 0, rfl, rfl, rfl, rfl,
      fun _ _ ↦ rfl, ?_, ?_, ?_⟩
    · intro i hi
      exact ite_eq_right hi.ne'
    · intro i hi
      simp only [ite_eq_right hi.ne', mul_zero, map_zero]
    · intro i hi
      have hi' : i = 0 := Nat.eq_zero_of_le_zero hi
      rw [hi', T.residualCoeff_zero_degree]
      exact hOscillator
  | succ n ih =>
    obtain ⟨f, V, hf₀, hf₁, hV₀, hV₁, hfTail, hVTail, hOrth, hRes⟩ :=
      ih (fun m hm hmn ↦ hAcoustic m hm (Nat.lt_succ_of_lt hmn))
    by_cases hn : n = 0
    · subst n
      refine ⟨f, V, hf₀, hf₁, hV₀, hV₁, fun i _ ↦ hfTail i (Nat.zero_le i),
        fun i hi ↦ hVTail i (Nat.zero_lt_of_lt hi), hOrth, ?_⟩
      intro i hi
      by_cases hi₀ : i = 0
      · exact hRes i (Nat.le_of_eq hi₀)
      · have hi₁ : i = 1 := by omega
        rw [hi₁]
        apply T.residualCoeff_one_of_one_eq_zero p _ _ hV₁
        rw [hV₀]
        exact hDrift _ _
    · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
      let S := T.lowerResidualCoeff p (fun j ↦ (f j : A)) V (n + 1)
      have hOld (i : ℕ) (hi : 2 ≤ i) :
          T.residualCoeff p (fun j ↦ (f j : A)) V i =
            T.angleLinearization p P (V i) +
              T.angle P * T.shiftedAcoustic (i - 1) (f (i - 1) : A) +
              T.lowerResidualCoeff p (fun j ↦ (f j : A)) V i := by
        rw [T.residualCoeff_eq_linear_add_lower p _ _ hi
          (fun k b ↦ by rw [hV₀]; exact hDrift k b), hV₀]
      have hS : T.residualCoeff p (fun j ↦ (f j : A)) V (n + 1) = S := by
        rw [hOld _ (by omega), hVTail _ (Nat.lt_succ_self n), Nat.add_sub_cancel,
          hfTail _ le_rfl]
        simp only [angleLinearization, Subalgebra.coe_zero, map_zero, mul_zero, zero_add]
        rfl
      have hSolve : ∃ (u b : B), (n = 1 → u = 0) ∧
          T.shiftedAcoustic n (u : A) = (b : A) ∧
          avg (T.angle P * T.angle P) * b = -avg (T.angle P * S) := by
        by_cases hn₁ : n = 1
        · subst n
          let slow : B := ⟨T.slowWave 0 0 (fun j ↦ f (j.val + 1)) 1, hSlowWaveOne _⟩
          have hS₂ : S = P * (slow : A) := by
            rw [← hS, T.residualCoeff_two_of_first_corrections_eq_zero p _ _
              hV₁ (congrArg Subtype.val hf₁) (by rw [hV₀]; exact hDrift _ _)
              (by rw [hV₀]; exact hSlowWave _), hVTail 2 (by decide), hV₀]
            simp only [angleLinearization, map_zero, mul_zero, zero_add]
            rfl
          refine ⟨0, 0, fun _ ↦ rfl, by simp only [Subalgebra.coe_zero, map_zero], ?_⟩
          rw [hS₂, ← mul_assoc, hSlow, T.mean_angle_mul_self_eq_zero avg P hMeanAngle hLeibniz,
            zero_mul, mul_zero, neg_zero]
        · obtain ⟨c, hc⟩ := hMode
          let b : B := (↑c⁻¹ : B) * -avg (T.angle P * S)
          obtain ⟨u, hu⟩ := hAcoustic n (by omega) (Nat.lt_succ_self n) b
          refine ⟨u, b, fun h ↦ (hn₁ h).elim, hu, ?_⟩
          change avg (T.angle P * T.angle P) * ((↑c⁻¹ : B) * _) = _
          rw [← hc, ← mul_assoc, Units.mul_inv, one_mul]
      obtain ⟨u, b, hu₁, hub, hb⟩ := hSolve
      obtain ⟨W, hW, hWOrth⟩ := hHill _
        (mean_neg_add_mode_eq_zero avg (T.angle P) S b hSlow hb)
      let g := Function.update f n u
      let U := Function.update V (n + 1) W
      have hg (i : ℕ) (hi : i ≠ n) : g i = f i := Function.update_of_ne hi u f
      have hU (i : ℕ) (hi : i ≠ n + 1) : U i = V i := Function.update_of_ne hi W V
      have hU₀ : U 0 = P := (hU 0 (by omega)).trans hV₀
      refine ⟨g, U, (hg 0 (Ne.symm hn)).trans hf₀, ?_, hU₀, (hU 1 (by omega)).trans hV₁,
        ?_, ?_, ?_, ?_⟩
      · by_cases h : n = 1
        · subst n
          exact (Function.update_self _ _ _).trans (hu₁ rfl)
        · exact (hg 1 (Ne.symm h)).trans hf₁
      · intro i hi
        rw [hg i (by omega)]
        exact hfTail i (by omega)
      · intro i hi
        rw [hU i (by omega)]
        exact hVTail i (by omega)
      · intro i hi
        by_cases h : i = n + 1
        · rw [h, show U (n + 1) = W from Function.update_self _ _ _]
          exact hWOrth
        · rw [hU i h]
          exact hOrth i hi
      · intro i hi
        by_cases h : i = n + 1
        · subst i
          rw [T.residualCoeff_eq_linear_add_lower p _ _ (by omega)
                (fun k c ↦ by rw [hU₀]; exact hDrift k c),
            hU₀, show U (n + 1) = W from Function.update_self _ _ _,
            Nat.add_sub_cancel, show g n = u from Function.update_self _ _ _, hub, hW,
            T.lowerResidualCoeff_congr p (fun i hi ↦ hU i hi.ne)
              (fun i _ hi ↦ congrArg Subtype.val (hg i (by omega)))]
          change -(T.angle P * (b : A) + S) + T.angle P * (b : A) + S = 0
          ring
        · have hin : i ≤ n := by omega
          by_cases hi₂ : 2 ≤ i
          · have hEq := T.residualCoeff_sub_of_agree_lt p
              (f := fun j ↦ (g j : A)) (g := fun j ↦ (f j : A)) (V := U) (W := V) hi₂
              (fun j hj ↦ hU j (by omega))
              (fun j _ hj ↦ congrArg Subtype.val (hg j (by omega)))
              (fun k c ↦ by rw [hU₀]; exact hDrift k c)
            rw [hU i (by omega), hg (i - 1) (by omega)] at hEq
            simpa only [hRes i hin, sub_zero, sub_self, angleLinearization, map_zero,
              mul_zero, add_zero] using hEq
          · have hi' : i = 0 ∨ i = 1 := by omega
            rcases hi' with rfl | rfl
            · rw [T.residualCoeff_zero_degree, hU₀]
              exact hOscillator
            · apply T.residualCoeff_one_of_one_eq_zero p _ _ ((hU 1 (by omega)).trans hV₁)
              rw [hU₀]
              exact hDrift _ _

end NLW.TrialFormalData
