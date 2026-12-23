module

public import NLW.Radial.BallEllipticStep

import all NLW.Radial.PhysicalBallSobolevBootstrap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One second-derivative step in a ball chart

Section 5.5 (the elliptic part of (5.44)). This module proves one local estimate on nested balls of
small polynomial radius: for a word `w` of derivatives of `u`, the second derivatives of `w u` on
the inner ball are bounded by `C P ^ 5 A`, where `A` bounds on the outer ball the derivatives of `u`
through order `|w| + 1` and the word `w` applied to the principal part, and `P ≥ max(Λ, ρ⁻¹)` with
`Λ` the coefficient bound and `ρ` the chart radius. The principal part is an input. The iteration
for a family of time derivatives is in `BallEllipticFamily`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

private theorem norm_fderiv_le_of_coeffLe {S : Set Space} {a : Space → ℝ} (ha : ContDiff ℝ ∞ a)
    {Λ : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : BallCoeffLe S n a Λ) {x : Space} (hx : x ∈ S) :
    ‖fderiv ℝ a x‖ ≤ 3 * Λ := by
  have h₁ (k : Fin 3) : |fderiv ℝ a x (ballFrame k)| ≤ Λ := by
    have h₂ := h [k] hn x hx
    have h₃ : ballChartJet ([k].map ballFrame) (fun y => (a y : ℂ)) x =
        ((fderiv ℝ a x (ballFrame k) : ℝ) : ℂ) := by
      change fderiv ℝ (Complex.ofRealCLM ∘ a) x (ballFrame k) = _
      rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (ha.differentiable (by simp) x)]
      simp
    rwa [h₃, Complex.norm_real, Real.norm_eq_abs] at h₂
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (h₁ 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ k, v k • ballFrame k := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simpa [ballFrame] using this.symm
  have h₂ : fderiv ℝ a x v = ∑ k, v k * fderiv ℝ a x (ballFrame k) := by
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [h₂, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (Λ * ‖v‖) fun k _ => ?_).trans_eq ?_)
  · rw [abs_mul, mul_comm]
    refine mul_le_mul (h₁ k) ?_ (abs_nonneg _) hΛ
    exact PiLp.norm_apply_le v k
  · simp
    ring

private theorem second_step_arith {M Λ A P s c : ℝ} (hM₁ : 1 ≤ M) (hΛ₁ : 1 ≤ Λ) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hP : P ≤ A + 9 * (c * (Λ * A)))
    (hs : s ≤ 9 * (3 * (M * Λ ^ 2 * (M * Λ ^ 2) * A))) :
    2 * 9 / Λ⁻¹ * (M * Λ ^ 2 * P + s) ≤ 18 * (M ^ 2 * (28 + 9 * c)) * Λ ^ 5 * A := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le hΛ₁
  have hB : 0 ≤ M * Λ ^ 2 := by positivity
  have h₀ : M * Λ ^ 3 ≤ M ^ 2 * Λ ^ 4 := mul_le_mul (le_self_pow₀ hM₁ two_ne_zero)
    (pow_le_pow_right₀ hΛ₁ (by norm_num)) (by positivity) (by positivity)
  have h₁ : M * Λ ^ 2 * P ≤ M ^ 2 * Λ ^ 4 * ((1 + 9 * c) * A) := by
    calc
      _ ≤ M * Λ ^ 2 * (Λ * ((1 + 9 * c) * A)) := by
        refine mul_le_mul_of_nonneg_left (hP.trans ?_) hB
        have : A ≤ Λ * A := le_mul_of_one_le_left hA hΛ₁
        linarith only [this]
      _ = M * Λ ^ 3 * ((1 + 9 * c) * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₀ (by positivity)
  rw [div_inv_eq_mul]
  calc
    _ ≤ 2 * 9 * Λ * (M ^ 2 * Λ ^ 4 * ((1 + 9 * c) * A) +
        9 * (3 * (M * Λ ^ 2 * (M * Λ ^ 2) * A))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ hs) (by positivity)
    _ = _ := by ring

private theorem ball_radius_le {Λ ρ b : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) (hb₂ : b ≤ 2)
    (hsmall : 120 * Λ ^ 2 * ρ ≤ 1) :
    b * ρ ≤ min (2 * ρ) (Λ⁻¹ / (2 * ((Fintype.card (Fin 3 × Fin 3) : ℝ) + 1) * (3 * Λ))) := by
  refine le_min (mul_le_mul_of_nonneg_right hb₂ hρ.le) ?_
  have hcard : (Fintype.card (Fin 3 × Fin 3) : ℝ) = 9 := by simp
  rw [hcard, le_div_iff₀ (by positivity), inv_eq_one_div, le_div_iff₀ hΛ]
  calc
    _ = b * (60 * Λ ^ 2 * ρ) := by ring
    _ ≤ 2 * (60 * Λ ^ 2 * ρ) := mul_le_mul_of_nonneg_right hb₂ (by positivity)
    _ = 120 * Λ ^ 2 * ρ := by ring
    _ ≤ 1 := hsmall

private theorem second_step_sum_le {S : Set Space} {v : Space → ℂ} {B A : ℝ} (hB : 0 ≤ B)
    (h₀ : ballChartL2Norm S v ≤ A)
    (h₁ : ∀ i, ballChartL2Norm S (ballChartDerivative (ballFrame i) v) ≤ A) :
    ∑ i : Fin 3 × Fin 3, (B * ballChartL2Norm S (ballChartDerivative (ballFrame i.2) v) +
      B * ballChartL2Norm S (ballChartDerivative (ballFrame i.1) v) + B * ballChartL2Norm S v) ≤
      9 * (3 * (B * A)) := by
  refine (Finset.sum_le_card_nsmul Finset.univ _ (3 * (B * A)) fun i _ => ?_).trans_eq ?_
  · have h₂ := mul_le_mul_of_nonneg_left (h₁ i.2) hB
    have h₃ := mul_le_mul_of_nonneg_left (h₁ i.1) hB
    have h₄ := mul_le_mul_of_nonneg_left h₀ hB
    linarith only [h₂, h₃, h₄]
  · rw [nsmul_eq_mul]
    simp

private theorem le_sum_pair {g : Fin 3 × Fin 3 → ℝ} (h : ∀ i, 0 ≤ g i) (k l : Fin 3) :
    g (k, l) ≤ ∑ i, g i := Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ (k, l))

/-- One step of the local elliptic estimate: the second derivatives of a word
on an inner ball are bounded by the word applied to the principal part and by
the derivatives of lower order on an outer ball. The radius is small with respect to
the coefficient bound `Λ`, and the constant is an explicit power of a common bound
`P` of `Λ` and `ρ⁻¹`. -/
theorem exists_ballElliptic_second_step {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb₂ : b ≤ 2)
    (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ ρ Λ P : ℝ, 0 < ρ → ρ ≤ 1 → 1 ≤ Λ → Λ ≤ P → ρ⁻¹ ≤ P →
      120 * Λ ^ 2 * ρ ≤ 1 →
      ∀ c : Fin 3 × Fin 3 → Space → ℝ, (∀ i, ContDiff ℝ ∞ (c i)) →
      (∀ i, BallCoeffLe (closedBall 0 (2 * ρ)) (m + 1) (c i) Λ) →
      (∀ ξ : Space, Λ⁻¹ * ‖ξ‖ ^ 2 ≤
        ∑ i, c i 0 * ⟪ξ, ballFrame i.1⟫_ℝ * ⟪ξ, ballFrame i.2⟫_ℝ) →
      ∀ u : Space → ℂ, ContDiff ℝ ∞ u → ∀ A : ℝ, 0 ≤ A → ∀ w : List (Fin 3), w.length ≤ m →
      BallJetLe (closedBall 0 (b * ρ)) (w.length + 1) u A →
      ballChartL2Norm (closedBall 0 (b * ρ)) (ballChartJet (w.map ballFrame)
        (ballChartPrincipal c (fun i => ballFrame i.1) (fun i => ballFrame i.2) u)) ≤ A →
      ∀ k l : Fin 3, ballChartL2Norm (closedBall 0 (a * ρ))
        (ballChartJet ((k :: l :: w).map ballFrame) u) ≤ C * P ^ 5 * A := by
  have ha' : a < (a + b) / 2 := by linarith
  have hb' : (a + b) / 2 < b := by linarith
  obtain ⟨M, hM₁, hM⟩ := exists_ballElliptic_cutoff (ha.trans ha') hb'
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  refine ⟨18 * (M ^ 2 * (28 + 9 * 2 ^ m)), ?_, ?_⟩
  · have h₁ : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM₁
    have h₂ : (0 : ℝ) ≤ 2 ^ m := by positivity
    nlinarith
  intro ρ Λ P hρ hρ₁ hΛ₁ hΛP hρP hsmall c hc hcΛ hell u hu A hA w hw huA hP k l
  have hΛ : 0 < Λ := zero_lt_one.trans_le hΛ₁
  have hP₁ : 1 ≤ P := hΛ₁.trans hΛP
  have hP₀ : 0 < P := zero_lt_one.trans_le hP₁
  obtain ⟨χ, hχ, hχs, hχ₁, hχb⟩ := hM ρ hρ hρ₁
  have hsub : closedBall (0 : Space) (b * ρ) ⊆ closedBall 0 (2 * ρ) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hb₂ hρ.le)
  have hS : IsCompact (closedBall (0 : Space) (b * ρ)) := isCompact_closedBall _ _
  have hMΛ : M * ρ⁻¹ ^ 2 ≤ M * P ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) hρP 2) hM₀
  have hχ' (ps : List Space) (h : ps.length ≤ 2) (hp : ∀ p ∈ ps, ‖p‖ ≤ 1) (x : Space) :
      ‖ballChartJet ps χ x‖ ≤ M * P ^ 2 := (hχb ps h hp x).trans hMΛ
  have hΛM : Λ ≤ M * P ^ 2 := hΛP.trans ((le_self_pow₀ hP₁ two_ne_zero).trans
    (le_mul_of_one_le_left (sq_nonneg P) hM₁))
  have hf (i : Fin 3) : ‖ballFrame i‖ ≤ 1 := (norm_ballFrame i).le
  have hwu := contDiff_ballChartJet (w.map ballFrame) hu
  have hcM (i : Fin 3 × Fin 3) (x : Space) (hx : x ∈ closedBall (0 : Space) (b * ρ)) :
      |c i x| ≤ M * P ^ 2 := by
    have h := hcΛ i [] (Nat.zero_le _) x (hsub hx)
    change ‖(c i x : ℂ)‖ ≤ Λ at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans hΛM
  have hstep := sum_ballChartL2Norm_second_le c (fun i => ballFrame i.1) (fun i => ballFrame i.2)
    (0 : Space) (R := 2 * ρ) (B := 3 * Λ) (ell := Λ⁻¹) (by positivity) (by positivity)
    (inv_pos.mpr hΛ) hell (fun i => hf i.1) (fun i => hf i.2) hc
    (fun i x hx => norm_fderiv_le_of_coeffLe (hc i) (Nat.succ_le_succ (Nat.zero_le m)) (hcΛ i) hx)
    hS (isOpen_ball (x := (0 : Space)) (ε := (a + b) / 2 * ρ)) hχ hwu hχs
    (closedBall_subset_closedBall (ball_radius_le hΛ hρ hb₂ hsmall))
    (fun x hx => hχ₁ x (ball_subset_closedBall hx)) (M := M * P ^ 2) (by positivity)
    (fun x _ => hχ' [] (by simp) (by simp) x) hcM
    (fun i x _ => hχ' [ballFrame i.1] (by simp) (by simp [hf]) x)
    (fun i x _ => hχ' [ballFrame i.2] (by simp) (by simp [hf]) x)
    (fun i x _ => hχ' [ballFrame i.1, ballFrame i.2] (by simp) (by simp [hf]) x)
  have hcard : (Fintype.card (Fin 3 × Fin 3) : ℝ) = 9 := by simp
  rw [hcard] at hstep
  have hP' : ballChartL2Norm (closedBall 0 (b * ρ))
      (ballChartPrincipal c (fun i => ballFrame i.1) (fun i => ballFrame i.2)
        (ballChartJet (w.map ballFrame) u)) ≤ A + 9 * (2 ^ m * (P * A)) := by
    refine (ballChartL2Norm_principal_jet_le hS Prod.fst Prod.snd hc hu hΛ.le hA
      (fun i v hv x hx => hcΛ i v (hv.trans (hw.trans (Nat.le_succ m))) x (hsub hx)) huA).trans
        (add_le_add hP ?_)
    rw [hcard]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ one_le_two hw)
      (mul_le_mul_of_nonneg_right hΛP hA) (by positivity) (by positivity)) (by norm_num)
  have hin : ballChartL2Norm (closedBall 0 (a * ρ))
      (ballChartJet ((k :: l :: w).map ballFrame) u) ≤ ballChartL2Norm (ball 0 ((a + b) / 2 * ρ))
        (ballChartJet ((k :: l :: w).map ballFrame) u) :=
    ballChartL2Norm_mono hS (closedBall_subset_ball (mul_lt_mul_of_pos_right ha' hρ))
      (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hb'.le hρ.le))) (contDiff_ballChartJet _ hu).continuous
  have hin₂ := le_sum_pair (g := fun i => ballChartL2Norm (ball 0 ((a + b) / 2 * ρ))
    (ballChartDerivative (ballFrame i.1) (ballChartDerivative (ballFrame i.2)
      (ballChartJet (w.map ballFrame) u)))) (fun _ => ENNReal.toReal_nonneg) k l
  have hsum := second_step_sum_le (B := M * P ^ 2 * (M * P ^ 2)) (by positivity)
    (huA w (Nat.le_succ _)) fun i => huA (i :: w) le_rfl
  refine (hin.trans hin₂).trans (hstep.trans (le_trans ?_
    (second_step_arith hM₁ hP₁ hA (by positivity) hP' hsum)))
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg (by positivity)
    ENNReal.toReal_nonneg) (Finset.sum_nonneg fun i _ => ?_))
  · rw [div_inv_eq_mul, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left hΛP (by norm_num)
  · have h₁ : 0 ≤ M * P ^ 2 * (M * P ^ 2) := by positivity
    exact add_nonneg (add_nonneg (mul_nonneg h₁ ENNReal.toReal_nonneg)
      (mul_nonneg h₁ ENNReal.toReal_nonneg)) (mul_nonneg h₁ ENNReal.toReal_nonneg)

end NLW
