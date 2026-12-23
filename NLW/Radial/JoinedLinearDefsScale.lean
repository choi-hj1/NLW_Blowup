module

public import NLW.Radial.JoinedLinearDefsWave
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # The coefficients of the small operator form a vector space

Proposition 5.3, step 2 of the proof (the coefficients are multiplied by a number in `[0, 1]`). The
small operators can be added and multiplied by numbers. The unperturbed operator is the regularized
operator with coefficients zero, for every width. The difference of the regularized operator and the
unperturbed one, at a fixed width and a fixed `j₀`, is linear in the pair `(P₁, E)`. The hypotheses
on the small operator are preserved by the multiplication by numbers of absolute value at most one.
-/

public section

open Finset MeasureTheory
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedSmallOperator

/-- The small operator with zero coefficients. -/
noncomputable instance _root_.NLW.JoinedLinearDefsScale.zero : Zero JoinedSmallOperator :=
  ⟨⟨fun _ _ => 0, fun _ => 0, 0, fun _ _ => 0, fun _ => 0, 0⟩⟩

/-- The sum of the coefficients. -/
noncomputable instance _root_.NLW.JoinedLinearDefsScale.add : Add JoinedSmallOperator :=
  ⟨fun E E' => ⟨fun k n => E.outer₂ k n + E'.outer₂ k n, fun k => E.outer₁ k + E'.outer₁ k,
    E.outer₀ + E'.outer₀, fun k n => E.ball₂ k n + E'.ball₂ k n, fun k => E.ball₁ k + E'.ball₁ k,
      E.ball₀ + E'.ball₀⟩⟩

/-- The coefficients multiplied by a number. -/
noncomputable instance _root_.NLW.JoinedLinearDefsScale.smul : SMul ℝ JoinedSmallOperator :=
  ⟨fun s E => ⟨fun k n => s • E.outer₂ k n, fun k => s • E.outer₁ k, s • E.outer₀,
    fun k n => s • E.ball₂ k n, fun k => s • E.ball₁ k, s • E.ball₀⟩⟩

end JoinedSmallOperator

namespace JoinedParams

variable (q : JoinedParams)

section Linear

private theorem smallOuter_smul (s : ℝ) (E : JoinedSmallOperator) :
    q.smallOuter (s • E) = s • q.smallOuter E := by
  refine LinearMap.ext fun F => ?_
  change (∑ k, ∑ n, LinearMap.mulLeft ℝ (s • E.outer₂ k n) ∘ₗ (q.outerField k).toLinearMap ∘ₗ
      (q.outerField n).toLinearMap + ∑ k, LinearMap.mulLeft ℝ (s • E.outer₁ k) ∘ₗ
        (q.outerField k).toLinearMap + LinearMap.mulLeft ℝ (s • E.outer₀) : Smooth →ₗ[ℝ] Smooth) F = _
  simp [smallOuter, Finset.smul_sum]

private theorem smallBall_smul (s : ℝ) (E : JoinedSmallOperator) :
    q.smallBall (s • E) = s • q.smallBall E := by
  refine LinearMap.ext fun F => ?_
  change (∑ k, ∑ n, LinearMap.mulLeft ℝ (s • E.ball₂ k n) ∘ₗ (q.ballField k).toLinearMap ∘ₗ
      (q.ballField n).toLinearMap + ∑ k, LinearMap.mulLeft ℝ (s • E.ball₁ k) ∘ₗ
        (q.ballField k).toLinearMap + LinearMap.mulLeft ℝ (s • E.ball₀) : Ball →ₗ[ℝ] Ball) F = _
  simp [smallBall, Finset.smul_sum]

private theorem smallOuter_add (E E' : JoinedSmallOperator) :
    q.smallOuter (E + E') = q.smallOuter E + q.smallOuter E' := by
  refine LinearMap.ext fun F => ?_
  change (∑ k, ∑ n, LinearMap.mulLeft ℝ (E.outer₂ k n + E'.outer₂ k n) ∘ₗ
      (q.outerField k).toLinearMap ∘ₗ (q.outerField n).toLinearMap +
        ∑ k, LinearMap.mulLeft ℝ (E.outer₁ k + E'.outer₁ k) ∘ₗ (q.outerField k).toLinearMap +
          LinearMap.mulLeft ℝ (E.outer₀ + E'.outer₀) : Smooth →ₗ[ℝ] Smooth) F = _
  simp only [smallOuter, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, add_mul, sum_add_distrib]
  abel

private theorem smallBall_add (E E' : JoinedSmallOperator) :
    q.smallBall (E + E') = q.smallBall E + q.smallBall E' := by
  refine LinearMap.ext fun F => ?_
  change (∑ k, ∑ n, LinearMap.mulLeft ℝ (E.ball₂ k n + E'.ball₂ k n) ∘ₗ
      (q.ballField k).toLinearMap ∘ₗ (q.ballField n).toLinearMap +
        ∑ k, LinearMap.mulLeft ℝ (E.ball₁ k + E'.ball₁ k) ∘ₗ (q.ballField k).toLinearMap +
          LinearMap.mulLeft ℝ (E.ball₀ + E'.ball₀) : Ball →ₗ[ℝ] Ball) F = _
  simp only [smallBall, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, add_mul, sum_add_distrib]
  abel

/-- The large part of the regularized operator, as a linear map. -/
@[expose] noncomputable def largeOperator (P₁ : Smooth) (τ : ℝ) (j₀ : ℕ) : Smooth →ₗ[ℝ] Smooth :=
  joinedSmoothRadial.toLinearMap ∘ₗ joinedLinearOuterAverage q.S τ ∘ₗ LinearMap.mulLeft ℝ P₁ ∘ₗ
      joinedLinearOuterAverage q.S τ ∘ₗ joinedSmoothRadial.toLinearMap +
    j₀ • (joinedLinearOuterAverage q.S τ ∘ₗ LinearMap.mulLeft ℝ (joinedSmoothRadial P₁) ∘ₗ
      joinedLinearOuterAverage q.S τ ∘ₗ joinedSmoothRadial.toLinearMap)

theorem largeOperator_apply (P₁ : Smooth) (τ : ℝ) (j₀ : ℕ) (F : Smooth) :
    q.largeOperator P₁ τ j₀ F = (q.calculus P₁ τ).T j₀ F := rfl

/-- The difference of the regularized operator with the coefficients `(P₁, E)` and the unperturbed
operator `(L_b, L_x)`. -/
@[expose] noncomputable def coefficientPart (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ) :
    Ball × Smooth →ₗ[ℝ] Ball × Smooth :=
  LinearMap.prod
    (q.averagedBall E τ ∘ₗ LinearMap.fst ℝ Ball Smooth +
      q.sourceToBall ∘ₗ q.averagedOuter E τ ∘ₗ LinearMap.snd ℝ Ball Smooth)
    ((q.largeOperator P₁ τ j₀ + q.averagedOuter E τ) ∘ₗ LinearMap.snd ℝ Ball Smooth +
      q.sourceTransition ∘ₗ q.averagedBall E τ ∘ₗ LinearMap.fst ℝ Ball Smooth)

theorem coefficientPart_fst (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : (q.coefficientPart P₁ E τ j₀ z).1 =
      q.averagedBall E τ z.1 + q.sourceToBall (q.averagedOuter E τ z.2) := rfl

theorem coefficientPart_snd (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : (q.coefficientPart P₁ E τ j₀ z).2 =
      q.largeOperator P₁ τ j₀ z.2 + q.averagedOuter E τ z.2 +
        q.sourceTransition (q.averagedBall E τ z.1) := rfl

private theorem averagedOuter_smul (s : ℝ) (E : JoinedSmallOperator) (τ : ℝ) :
    q.averagedOuter (s • E) τ = s • q.averagedOuter E τ := by
  refine LinearMap.ext fun F => ?_
  change joinedLinearOuterAverage q.S τ (q.innerCutoff * q.smallOuter (s • E) _) = s • _
  rw [smallOuter_smul, LinearMap.smul_apply, mul_smul_comm, map_smul]
  rfl

private theorem averagedBall_smul (s : ℝ) (E : JoinedSmallOperator) (τ : ℝ) :
    q.averagedBall (s • E) τ = s • q.averagedBall E τ := by
  refine LinearMap.ext fun F => ?_
  change joinedLinearBallAverage τ (q.ballOuterCutoff * q.smallBall (s • E) _) = s • _
  rw [smallBall_smul, LinearMap.smul_apply, mul_smul_comm, map_smul]
  rfl

private theorem averagedOuter_add (E E' : JoinedSmallOperator) (τ : ℝ) :
    q.averagedOuter (E + E') τ = q.averagedOuter E τ + q.averagedOuter E' τ := by
  refine LinearMap.ext fun F => ?_
  change joinedLinearOuterAverage q.S τ (q.innerCutoff * q.smallOuter (E + E') _) = _
  rw [smallOuter_add, LinearMap.add_apply, mul_add, map_add]
  rfl

private theorem averagedBall_add (E E' : JoinedSmallOperator) (τ : ℝ) :
    q.averagedBall (E + E') τ = q.averagedBall E τ + q.averagedBall E' τ := by
  refine LinearMap.ext fun F => ?_
  change joinedLinearBallAverage τ (q.ballOuterCutoff * q.smallBall (E + E') _) = _
  rw [smallBall_add, LinearMap.add_apply, mul_add, map_add]
  rfl

private theorem largeOperator_smul (s : ℝ) (P₁ : Smooth) (τ : ℝ) (j₀ : ℕ) :
    q.largeOperator (s • P₁) τ j₀ = s • q.largeOperator P₁ τ j₀ := by
  refine LinearMap.ext fun F => ?_
  let av := joinedLinearOuterAverage q.S τ
  change joinedSmoothRadial (av (s • P₁ * av (joinedSmoothRadial F))) +
    j₀ • av (joinedSmoothRadial (s • P₁) * av (joinedSmoothRadial F)) =
      s • (joinedSmoothRadial (av (P₁ * av (joinedSmoothRadial F))) +
        j₀ • av (joinedSmoothRadial P₁ * av (joinedSmoothRadial F)))
  rw [Derivation.map_smul, smul_mul_assoc, smul_mul_assoc, av.map_smul, av.map_smul,
    Derivation.map_smul, smul_add, smul_comm s j₀]

private theorem largeOperator_add (P₁ P₁' : Smooth) (τ : ℝ) (j₀ : ℕ) :
    q.largeOperator (P₁ + P₁') τ j₀ = q.largeOperator P₁ τ j₀ + q.largeOperator P₁' τ j₀ := by
  refine LinearMap.ext fun F => ?_
  let av := joinedLinearOuterAverage q.S τ
  change joinedSmoothRadial (av ((P₁ + P₁') * av (joinedSmoothRadial F))) +
    j₀ • av (joinedSmoothRadial (P₁ + P₁') * av (joinedSmoothRadial F)) =
      joinedSmoothRadial (av (P₁ * av (joinedSmoothRadial F))) +
        j₀ • av (joinedSmoothRadial P₁ * av (joinedSmoothRadial F)) +
      (joinedSmoothRadial (av (P₁' * av (joinedSmoothRadial F))) +
        j₀ • av (joinedSmoothRadial P₁' * av (joinedSmoothRadial F)))
  rw [map_add, add_mul, add_mul, av.map_add, av.map_add, map_add, smul_add]
  abel

/-- The perturbation is homogeneous in the pair of coefficients. -/
theorem coefficientPart_smul (s : ℝ) (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) :
    q.coefficientPart (s • P₁) (s • E) τ j₀ z = s • q.coefficientPart P₁ E τ j₀ z := by
  refine Prod.ext ?_ ?_
  · rw [coefficientPart_fst, averagedBall_smul, averagedOuter_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, ← smul_add]
    rfl
  · rw [coefficientPart_snd, averagedBall_smul, averagedOuter_smul, largeOperator_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_add,
      ← smul_add]
    rfl

/-- The perturbation is additive in the pair of coefficients. -/
theorem coefficientPart_add (P₁ P₁' : Smooth) (E E' : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : q.coefficientPart (P₁ + P₁') (E + E') τ j₀ z =
      q.coefficientPart P₁ E τ j₀ z + q.coefficientPart P₁' E' τ j₀ z := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, coefficientPart_fst, coefficientPart_fst, coefficientPart_fst,
      averagedBall_add, averagedOuter_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
    exact add_add_add_comm _ _ _ _
  · rw [Prod.snd_add, coefficientPart_snd, coefficientPart_snd, coefficientPart_snd,
      averagedBall_add, averagedOuter_add, largeOperator_add, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.add_apply, map_add, add_add_add_comm (q.largeOperator P₁ τ j₀ z.2)]
    exact add_add_add_comm _ _ _ _

private theorem zero_eq_smul : (0 : JoinedSmallOperator) = (0 : ℝ) • (0 : JoinedSmallOperator) := by
  change (⟨fun _ _ => 0, fun _ => 0, 0, fun _ _ => 0, fun _ => 0, 0⟩ : JoinedSmallOperator) =
    ⟨fun _ _ => (0 : ℝ) • 0, fun _ => (0 : ℝ) • 0, (0 : ℝ) • 0, fun _ _ => (0 : ℝ) • 0,
      fun _ => (0 : ℝ) • 0, (0 : ℝ) • 0⟩
  simp only [smul_zero]

theorem coefficientPart_zero (τ : ℝ) (j₀ : ℕ) (z : Ball × Smooth) :
    q.coefficientPart 0 0 τ j₀ z = 0 := by
  have h := q.coefficientPart_smul 0 0 0 τ j₀ z
  rwa [smul_zero, zero_smul, ← zero_eq_smul] at h

private theorem calculus_dx (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).dx = joinedSmoothRadial := rfl

private theorem calculus_Y (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).Y = joinedSmoothLetter q.S := rfl

private theorem calculus_time (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) : (q.calculus P₁ τ).time =
    Sum.elim (fun i => if i = 0 then q.Ω.1 else q.Ω.2) fun _ => 0 := rfl

private theorem calculus_rot (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).rot = Sum.elim (fun _ => 0) fun _ => 1 := rfl

private theorem calculus_k (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).k = Real.sqrt (1 + 2 * q.α) := rfl

private theorem calculus_e (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).e = q.ε * radialConjugationB q.α := rfl

private theorem calculus_P (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).P = joinedSmoothRadialFunction _ q.contDiff_outerP := rfl

private theorem calculus_b (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).b = joinedSmoothRadialFunction _ q.contDiff_outerB := rfl

private theorem calculus_q (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).q = joinedSmoothRadialFunction _ q.contDiff_outerQ := rfl

/-- The unperturbed outer operator does not depend on the large coefficient and the width. -/
private theorem calculus_L (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) (P₁' : Smooth) (τ' : ℝ)
    (F : Smooth) : (q.calculus P₁ τ).L F = (q.calculus P₁' τ').L F := by
  rw [JoinedOuterCalculus.L, JoinedOuterCalculus.L, JoinedOuterCalculus.D₀, JoinedOuterCalculus.D₀,
    JoinedOuterCalculus.lap, JoinedOuterCalculus.lap, calculus_dx q P₁ τ, calculus_dx q P₁' τ',
    calculus_Y q P₁ τ, calculus_Y q P₁' τ', calculus_time q P₁ τ, calculus_time q P₁' τ',
    calculus_rot q P₁ τ, calculus_rot q P₁' τ', calculus_k q P₁ τ, calculus_k q P₁' τ',
    calculus_e q P₁ τ, calculus_e q P₁' τ', calculus_P q P₁ τ, calculus_P q P₁' τ',
    calculus_b q P₁ τ, calculus_b q P₁' τ', calculus_q q P₁ τ, calculus_q q P₁' τ']

private theorem smoothOperator_eq (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : q.smoothOperator P₁ E τ j₀ z =
      ((q.ballOperator z.1, (q.calculus 0 0).L z.2) : Ball × Smooth) +
        q.coefficientPart P₁ E τ j₀ z := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, smoothOperator_fst, add_assoc]
    rfl
  · have hL : (q.calculus P₁ τ).L z.2 = (q.calculus 0 0).L z.2 :=
      calculus_L q P₁ τ 0 0 z.2
    rw [Prod.snd_add, smoothOperator_snd, hL, add_assoc, add_assoc, coefficientPart_snd,
      largeOperator_apply, add_assoc ((q.calculus P₁ τ).T j₀ z.2)]

/-- The unperturbed operator, for every width. -/
theorem smoothOperator_zero (τ : ℝ) (j₀ : ℕ) (z : Ball × Smooth) :
    q.smoothOperator 0 0 τ j₀ z = (q.ballOperator z.1, (q.calculus 0 0).L z.2) := by
  rw [smoothOperator_eq, coefficientPart_zero]
  exact add_zero _

/-- The regularized operator is the unperturbed operator plus a part which is linear in the pair
of coefficients, by `coefficientPart_smul` and `coefficientPart_add`. -/
theorem smoothOperator_eq_add (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : q.smoothOperator P₁ E τ j₀ z =
      q.smoothOperator 0 0 0 0 z + q.coefficientPart P₁ E τ j₀ z := by
  rw [smoothOperator_zero, smoothOperator_eq]

/-- The regularized operator with both coefficients multiplied by `s`. -/
theorem smoothOperator_smul (s : ℝ) (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : q.smoothOperator (s • P₁) (s • E) τ j₀ z =
      q.smoothOperator 0 0 0 0 z + s • q.coefficientPart P₁ E τ j₀ z := by
  rw [smoothOperator_eq_add, coefficientPart_smul]

end Linear

end JoinedParams

section Small

variable {s : ℝ}

/-- The hypotheses on the small operator are preserved by the multiplication by numbers of absolute
value at most one. -/
theorem JoinedSmallOperator.Small.smul (hs : |s| ≤ 1) {E : JoinedSmallOperator} {q : JoinedParams}
    {m : ℕ} {η : ℝ} (h : E.Small q m η) : (s • E).Small q m η := by
  have hx {x : ℝ} : ‖s * x‖ₑ ≤ ‖x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) hs)
  have hlocal {e : Smooth} (he : SmallLocalBound q.S m η e) : SmallLocalBound q.S m η (s • e) :=
    fun i b hb a y hy => by
      refine (lintegral_mono fun z => ?_).trans (he i b hb a y hy)
      rw [map_smul, map_smul]
      exact ENNReal.rpow_le_rpow hx (by norm_num)
  have hball {e : Ball} (he : JoinedLinearBallLocalBound m η e) :
      JoinedLinearBallLocalBound m η (s • e) := fun c => by
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans (he c)
    rw [map_smul, smallJet_smul]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg s) (smallJet_nonneg _ _ _ _))
      (mul_le_of_le_one_left (smallJet_nonneg _ _ _ _) hs) 2
  have hzero {e : Smooth} (he : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
      (z : Outer) (hz : 1 + q.ε * z.1 < 1 / 4) : ((s • e : Smooth) : Outer → ℝ) z = 0 := by
    change s * (e : Outer → ℝ) z = 0
    rw [he z hz, mul_zero]
  refine ⟨fun k n => congrArg (s • ·) (h.outer_symm k n), fun k n => congrArg (s • ·) (h.ball_symm k n),
    ⟨fun k n => Subalgebra.smul_mem _ (h.outer_periodic.1 k n) s,
      fun k => Subalgebra.smul_mem _ (h.outer_periodic.2.1 k) s,
        Subalgebra.smul_mem _ h.outer_periodic.2.2 s⟩,
    ⟨fun k n => Subalgebra.smul_mem _ (h.ball_periodic.1 k n) s,
      fun k => Subalgebra.smul_mem _ (h.ball_periodic.2.1 k) s,
        Subalgebra.smul_mem _ h.ball_periodic.2.2 s⟩,
    ⟨fun k n => hzero (h.support.1 k n), fun k => hzero (h.support.2.1 k), hzero h.support.2.2⟩,
    fun f z hz hy => ?_,
    ⟨fun k n => hlocal (h.outer_bound.1 k n), fun k => hlocal (h.outer_bound.2.1 k),
      hlocal h.outer_bound.2.2⟩,
    ⟨fun k n => hball (h.ball_bound.1 k n), fun k => hball (h.ball_bound.2.1 k),
      hball h.ball_bound.2.2⟩⟩
  rw [q.smallOuter_smul, q.smallBall_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  exact congrArg (s * ·) (h.transition f z hz hy)

end Small

end NLW
