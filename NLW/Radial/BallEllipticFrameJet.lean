module

public import NLW.Radial.BallEllipticFrameField
public import NLW.Radial.BallEllipticCalculus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives along the frame and derivatives in the centered charts

Section 5.1. At every point the derivatives of order at most `n + 1` in the chart centered at the
point control the derivatives of order at most `n` of the frame derivatives `E_i g`, and conversely
the value of `g` and the derivatives of order at most `n` of all `E_i g` control the derivatives of
order at most `n + 1` of `g`. The constants depend only on `n`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The derivatives of `z ↦ D G(z) V(z)`. -/
private theorem jets_apply_field {n : ℕ} {G : Space → ℝ} {V : Space → Space} {x : Space} {Λ M : ℝ}
    (hG : ContDiff ℝ ∞ G) (hV : ContDiff ℝ ∞ V) (h : BallPointJetLe (n + 1) G x Λ)
    (h' : BallPointJetLe n V x M) :
    BallPointJetLe n (fun z => fderiv ℝ G z (V z)) x (2 ^ n * (Λ * M)) := fun i hi => by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply hd hV x (n := i) (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Λ * M) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [mul_assoc, norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h (j + 1) (by omega)) (h' (i - j) (by omega))
        (norm_nonneg _) h.nonneg) (Nat.cast_nonneg _)
    _ = 2 ^ i * (Λ * M) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi)
      (mul_nonneg h.nonneg h'.nonneg)

/-- If the field `V` vanishes at `x`, the derivatives of order at most `n` of `D G V` at `x`
contain only derivatives of order at most `n` of `G`. -/
private theorem jets_apply_field_zero {n : ℕ} {G : Space → ℝ} {V : Space → Space} {x : Space}
    {Λ M : ℝ} (hG : ContDiff ℝ ∞ G) (hV : ContDiff ℝ ∞ V) (h₀ : V x = 0)
    (h : BallPointJetLe n G x Λ) (h' : BallPointJetLe n V x M) :
    BallPointJetLe n (fun z => fderiv ℝ G z (V z)) x (2 ^ n * (Λ * M)) := fun i hi => by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply hd hV x (n := i) (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Λ * M) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [mul_assoc, norm_iteratedFDeriv_fderiv]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rcases Nat.lt_or_ge j i with hji | hji
      · exact mul_le_mul (h (j + 1) (by omega)) (h' (i - j) (by omega)) (norm_nonneg _) h.nonneg
      · rw [Nat.sub_eq_zero_of_le hji, norm_iteratedFDeriv_zero, h₀, norm_zero, mul_zero]
        exact mul_nonneg h.nonneg h'.nonneg
    _ = 2 ^ i * (Λ * M) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi)
      (mul_nonneg h.nonneg h'.nonneg)

/-- The derivatives of the frame derivatives of `g` at a point are bounded by the derivatives
of `g` of one more order. -/
theorem exists_ballFrameDerivative_jets_le (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ g : Space → ℝ, ContDiff ℝ ∞ g →
    ∀ (x : Space) (Λ : ℝ), BallPointJetLe (n + 1) (ballBoost x g) 0 Λ →
      ∀ i, BallPointJetLe n (ballBoost x (ballFrameDerivative i g)) 0 (C * Λ) := by
  obtain ⟨M, hM, h⟩ := exists_ballFrameCoefficient_jets n
  refine ⟨2 ^ n * M, one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hM,
    fun g hg x Λ hΛ i => ?_⟩
  rw [ballBoost_frameDerivative i x hg]
  have h₁ := jets_apply_field (contDiff_ballBoost x hg) (contDiff_ballFrameCoefficient i x) hΛ
    (h i x 0 (by rw [norm_zero]; exact zero_le_one))
  exact h₁.mono le_rfl (by linarith only [show 2 ^ n * (Λ * M) = 2 ^ n * M * Λ by ring])

/-- The Cartesian derivative in the centered chart. -/
private theorem fderiv_chart_eq (i : Fin 3) (x : Space) (G : Space → ℝ) (w : Space) :
    fderiv ℝ G w (ballFrame i) = ballFrameChart i x G w -
      fderiv ℝ G w (ballFrameCoefficient i (ballFrameParameter x) w - ballFrame i) := by
  rw [ballFrameChart, map_sub, sub_sub_cancel]

private theorem contDiff_ballFrameChart (i : Fin 3) (x : Space) {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (ballFrameChart i x G) :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_ballFrameCoefficient i x)

/-- The derivatives of a differential from those of its three components. -/
private theorem jets_fderiv {n : ℕ} {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) {x : Space} {Λ : ℝ}
    (h : ∀ i, BallPointJetLe n (fun w => fderiv ℝ G w (ballFrame i)) x Λ) :
    BallPointJetLe n (fderiv ℝ G) x (3 * Λ) := by
  let P (i : Fin 3) : ℝ →L[ℝ] (Space →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (ballFrame i))
  have hP (i : Fin 3) : ‖P i‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton, innerSL_apply_norm]
    exact (norm_ballFrame i).le
  have hd (i : Fin 3) : ContDiff ℝ ∞ fun w => fderiv ℝ G w (ballFrame i) :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hs : fderiv ℝ G = fun w => P 0 (fderiv ℝ G w (ballFrame 0)) +
      P 1 (fderiv ℝ G w (ballFrame 1)) + P 2 (fderiv ℝ G w (ballFrame 2)) := by
    funext w
    have h₁ : fderiv ℝ G w = ∑ i, P i (fderiv ℝ G w (ballFrame i)) := by
      refine ContinuousLinearMap.ext fun q => ?_
      have hq : q = ∑ i, ⟪ballFrame i, q⟫_ℝ • ballFrame i :=
        ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' q).symm
      conv_lhs => rw [hq, map_sum]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [map_smul, smul_eq_mul]
      change _ = fderiv ℝ G w (ballFrame 0) * ⟪ballFrame 0, q⟫_ℝ +
        fderiv ℝ G w (ballFrame 1) * ⟪ballFrame 1, q⟫_ℝ +
        fderiv ℝ G w (ballFrame 2) * ⟪ballFrame 2, q⟫_ℝ
      ring
    exact h₁.trans (Fin.sum_univ_three _)
  have hj (i : Fin 3) : BallPointJetLe n (fun w => P i (fderiv ℝ G w (ballFrame i))) x Λ :=
    ((h i).clm (hd i) (P i)).mono le_rfl (mul_le_of_le_one_left (h i).nonneg (hP i))
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun w => P i (fderiv ℝ G w (ballFrame i)) :=
    (P i).contDiff.comp (hd i)
  rw [hs]
  exact (((hj 0).add (hc 0) (hc 1) (hj 1)).add ((hc 0).add (hc 1)) (hc 2) (hj 2)).mono le_rfl
    (by linarith only)

/-- One step: the derivatives of order at most `n` of `G` and of its frame derivatives give
the derivatives of order at most `n + 1` of `G`. -/
private theorem jets_step {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (h : ∀ (i : Fin 3) (c w : Space), ‖w‖ ≤ 1 →
      BallPointJetLe n (ballFrameCoefficient i (ballFrameParameter c)) w M)
    {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) {x : Space} {Λ : ℝ} (h₀ : BallPointJetLe n G 0 Λ)
    (h₁ : ∀ i, BallPointJetLe n (ballFrameChart i x G) 0 Λ) :
    BallPointJetLe (n + 1) G 0 (3 * (Λ + 2 ^ n * (Λ * (M + 1)))) := by
  have hΛ := h₀.nonneg
  have hd : BallPointJetLe n (fderiv ℝ G) 0 (3 * (Λ + 2 ^ n * (Λ * (M + 1)))) := by
    refine jets_fderiv hG fun i => ?_
    have hV : ContDiff ℝ ∞ fun w => ballFrameCoefficient i (ballFrameParameter x) w - ballFrame i :=
      (contDiff_ballFrameCoefficient i x).sub contDiff_const
    have hVj : BallPointJetLe n
        (fun w => ballFrameCoefficient i (ballFrameParameter x) w - ballFrame i) 0 (M + 1) :=
      (h i x 0 (by rw [norm_zero]; exact zero_le_one)).sub (contDiff_ballFrameCoefficient i x)
        contDiff_const ((BallPointJetLe.const n 0 (ballFrame i)).mono le_rfl (norm_ballFrame i).le)
    have h₂ := jets_apply_field_zero hG hV
      (by rw [ballFrameCoefficient_zero, sub_self]) h₀ hVj
    have h₃ := (h₁ i).sub (contDiff_ballFrameChart i x hG)
      ((hG.fderiv_right (m := ∞) (by simp)).clm_apply hV) h₂
    simpa only [← fderiv_chart_eq] using h₃
  intro k hk
  rcases k with _ | k
  · refine (h₀ 0 (Nat.zero_le _)).trans ?_
    have : 0 ≤ 2 ^ n * (Λ * (M + 1)) := by positivity
    linarith only [this, hΛ]
  · rw [← norm_iteratedFDeriv_fderiv]
    exact hd k (Nat.le_of_succ_le_succ hk)

/-- The value of `g` and the derivatives of order at most `n` of all frame derivatives of `g`
at a point bound the derivatives of order at most `n + 1` of `g`. -/
theorem exists_jets_le_of_ballFrameDerivative (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ g : Space → ℝ,
    ContDiff ℝ ∞ g → ∀ (x : Space) (Λ : ℝ), BallPointJetLe 0 (ballBoost x g) 0 Λ →
      (∀ i, BallPointJetLe n (ballBoost x (ballFrameDerivative i g)) 0 Λ) →
      BallPointJetLe (n + 1) (ballBoost x g) 0 (C * Λ) := by
  obtain ⟨M, hM, hV⟩ := exists_ballFrameCoefficient_jets n
  have key : ∀ k ≤ n, ∃ C ≥ (1 : ℝ), ∀ g : Space → ℝ,
      ContDiff ℝ ∞ g → ∀ (x : Space) (Λ : ℝ), BallPointJetLe 0 (ballBoost x g) 0 Λ →
        (∀ i, BallPointJetLe n (ballBoost x (ballFrameDerivative i g)) 0 Λ) →
        BallPointJetLe (k + 1) (ballBoost x g) 0 (C * Λ) := by
    have hstep (k : ℕ) (hk : k ≤ n) (D : ℝ) (hD : 1 ≤ D) (g : Space → ℝ) (hg : ContDiff ℝ ∞ g)
        (x : Space) (Λ : ℝ) (h₀ : BallPointJetLe k (ballBoost x g) 0 (D * Λ))
        (h₁ : ∀ i, BallPointJetLe n (ballBoost x (ballFrameDerivative i g)) 0 Λ) :
        BallPointJetLe (k + 1) (ballBoost x g) 0 (3 * (D + 2 ^ k * (D * (M + 1))) * Λ) := by
      have hΛ := (h₁ 0).nonneg
      refine (jets_step hM (fun i c w hw => (hV i c w hw).mono hk le_rfl) (contDiff_ballBoost x hg)
        (x := x) h₀ fun i => ?_).mono le_rfl (le_of_eq (by ring))
      rw [← ballBoost_frameDerivative i x hg]
      exact (h₁ i).mono hk (le_mul_of_one_le_left hΛ hD)
    have hC (k : ℕ) (D : ℝ) (hD : 1 ≤ D) : 1 ≤ 3 * (D + 2 ^ k * (D * (M + 1))) := by
      have : 0 ≤ 2 ^ k * (D * (M + 1)) := by positivity
      linarith only [this, hD]
    intro k
    induction k with
    | zero =>
      refine fun hk => ⟨_, hC 0 1 le_rfl, fun g hg x Λ h₀ h₁ => hstep 0 hk 1 le_rfl g hg x Λ ?_ h₁⟩
      rwa [one_mul]
    | succ k ih =>
      intro hk
      obtain ⟨D, hD, h⟩ := ih (Nat.le_of_succ_le hk)
      exact ⟨_, hC (k + 1) D hD, fun g hg x Λ h₀ h₁ =>
        hstep (k + 1) hk D hD g hg x Λ (h g hg x Λ h₀ h₁) h₁⟩
  exact key n le_rfl

end NLW
