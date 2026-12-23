module

public import NLW.Acoustic.VanishCloseFixedRowsSecond

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rows against the field on a fixed time slice

Lemmas 8.8 and 8.9. For the positive field `U = (Op(λ_b) w, Π₁ D w)` and its rate `v`, the localized
weight `Q = φ diag (s, 1) M diag (s, 1)` and the generator `A` of the positive system, the field
`Op(Q) v - Op(Q A) U` has a small real pairing with `U`. The two rows give `Op(Q) v = Op(Q A) U - H
Op(Q) K U` up to small errors, where `K` is the drift. Because `K` is skew and the weight is
symmetric, only the commutator of `Op(Q)` with `K` remains in the real part; it contributes a term
of size `H`.

* `FixedRowsWeight`: the amplitudes of the weight and of its products with the generator, with
  the exact relations between them.
* `fixedRowsField`, `fixedRowsRate`: the positive field and its rate.
* `fixedRowsRemainder`: the field `Op(Q) v - Op(Q A) U`.
* `exists_fixedRows_pairing`: its real pairing with `U` is small.
-/

public section

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))
local notation "R[" H "]" => fun x : Space ↦ carrierR H (adjointAngularFrequency x)
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The amplitudes of the localized weight at one time. For `a` the power of the metric ratio `s`,
`e a` is the amplitude of `φ s ^ a`, and `fk a`, `fs a`, `fi a` are the amplitudes of
`φ s ^ a k`, `φ s ^ (a + 1) k` and `φ s ^ (a + 1) / k`, where `k` is the frequency of the
symbol. The amplitudes are related to those of the operators up to errors of size `H`. -/
structure FixedRowsWeight (C C₀ C₁ H c₁ c₂ : ℝ) (e fk fs fi : ℕ → Space → Space → ℂ)
    (p' : Fin 3 → Fin 3 → Space → ℂ) (m : ℕ → Fin 3 → Fin 3 → Space → Space → ℂ) : Prop where
  metric : ∀ a ≤ 1, FixedRowsMetric C C₁ H c₁ c₂ (e a) (fs a) p' (m a)
  sym : ∀ a ≤ 2, FixedRowsSym C H c₁ c₂ (e a)
  herm : ∀ a ≤ 2, ∀ z ξ, conj (e a (-z) ξ) = e a z ξ
  uniform : ∀ a ≤ 1, FixedRowsAmp C₀ (e a)
  freq : ∀ a ≤ 1, FixedRowsAmp C (fk a)
  inverse : ∀ a ≤ 1, FixedRowsAmp C (fi a)
  freq_sub : ∀ a ≤ 1, ∀ z ξ,
    ‖e (a + 1) z ξ * ((H * Λ ξ : ℝ) : ℂ) - fk a z ξ‖ ≤ C₁ * H * (J z ^ (8 : ℕ))⁻¹
  inverse_sub : ∀ a ≤ 1, ∀ z ξ,
    ‖e a z ξ * (((H * Λ ξ)⁻¹ : ℝ) : ℂ) - fi a z ξ‖ ≤ C₁ * H * (J z ^ (8 : ℕ))⁻¹

/-- The positive field `(Λ_y w, P₁ D w)` on the Fourier side. -/
@[expose] def fixedRowsField (H η : ℝ) (u Y : Space → ℂ) (i : Fin 2) (x : Space) : ℂ :=
  if i = 0 then (Λ x : ℂ) * u x else (carrierP σ₁ (H / η) x : ℂ) * Y x

/-- The rate of the positive field, multiplied by the scale `H`: `H Λ (Y - K u)` and
`H P₁ (∇ · g ∇ w - K D w) - H⁻¹ V₀ P₁ w`. -/
@[expose] def fixedRowsRate (H η V₀ : ℝ) (k : Space → Space → ℂ) (p : Fin 3 → Fin 3 → Space → ℂ)
    (u Y : Space → ℂ) (i : Fin 2) (y : Space) : ℂ :=
  if i = 0 then ((H * Λ y : ℝ) : ℂ) * (Y y - weylFourierOp volume k u y) else
    ((H * carrierP σ₁ (H / η) y : ℝ) : ℂ) *
        (-(∑ i, ((2 * Real.pi * y i : ℝ) : ℂ) * fixedRowsFlux p u i y) -
          weylFourierOp volume k Y y) -
      ((H⁻¹ * V₀ * carrierP σ₁ (H / η) y : ℝ) : ℂ) * u y

/-- The power of the metric ratio on the row `i`. -/
@[expose] def fixedRowsPower (i : Fin 2) : ℕ := if i = 0 then 1 else 0

theorem fixedRowsPower_le (i : Fin 2) : fixedRowsPower i ≤ 1 := by
  unfold fixedRowsPower
  split <;> norm_num

/-- The field `Op(Q) v - Op(Q A) U` for the weight `φ diag (s, 1) M diag (s, 1)`. -/
@[expose] def fixedRowsRemainder (V₀ : ℝ) (M : CMat) (e fk fs fi : ℕ → Space → Space → ℂ)
    (U v : Fin 2 → Space → ℂ) (i : Fin 2) (x : Space) : ℂ :=
  M i 0 * weylFourierOp volume (e (fixedRowsPower i + 1)) (v 0) x +
      M i 1 * weylFourierOp volume (e (fixedRowsPower i)) (v 1) x -
    (M i 0 * weylFourierOp volume (fk (fixedRowsPower i)) (U 1) x -
      M i 1 * (weylFourierOp volume (fs (fixedRowsPower i)) (U 0) x +
        (V₀ : ℂ) * weylFourierOp volume (fi (fixedRowsPower i)) (U 0) x))

/-- The drift in the real pairing with a Hermitian combination of localized real symbols. -/
theorem fixedRows_drift_real_le {C H c₁ c₂ D M₀ : ℝ} {k : Space → Space → ℂ}
    {q : Fin 2 → Fin 2 → Space → Space → ℂ} (hq : ∀ i j, FixedRowsSym C H c₁ c₂ (q i j))
    (hqs : ∀ i j z ξ, conj (q i j (-z) ξ) = q i j z ξ) (hsymm : ∀ i j, q i j = q j i)
    (hk : FixedRowsDrift D k) (hks : ∀ z ξ, conj (k (-z) ξ) = -k z ξ) (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (hc₂ : 0 ≤ c₂) {M : CMat} (hM : M.IsHermitian) (hM₀ : ∀ i j, ‖M i j‖ ≤ M₀)
    {U : Fin 2 → Space → ℂ} (hU : ∀ i, Measurable (U i)) {B b : ℝ}
    (hB : ∀ i x, J x ^ 4 * ‖U i x‖ ≤ B) (hb : ∀ i, FixedRowsLe (U i) b) :
    |(∑ i, ∑ j, M i j * ∫ x, weylFourierOp volume (q i j) (weylFourierOp volume k (U j)) x *
      conj (U i x)).re| ≤ 2 * (M₀ * (fixedRowsMass * (C * D * (c₂ + 3)) * fixedRowsMass)) * b ^ 2 := by
  let I (i j : Fin 2) : ℂ :=
    ∫ x, weylFourierOp volume (q i j) (weylFourierOp volume k (U j)) x * conj (U i x)
  let S : ℂ := ∑ i, ∑ j, M i j * I i j
  have hS : conj S = ∑ i, ∑ j, M i j * conj (I j i) := by
    simp only [S, map_sum, map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (· * _) (hM.apply i j)
  have h₂ : ((2 * S.re : ℝ) : ℂ) = ∑ i, ∑ j, M i j * (I i j + conj (I j i)) := by
    rw [← Complex.add_conj, hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_add _ _ _).symm
  let A := M₀ * (fixedRowsMass * (C * D * (c₂ + 3)) * fixedRowsMass) * b ^ 2
  have hM₀' : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 0)
  have hterm (i j : Fin 2) : ‖M i j * (I i j + conj (I j i))‖ ≤ A := by
    have h := (hq i j).pairing_le hk hH hH₁ hc₂ (hqs i j) hks (hU j) (hU i) (hB j) (hB i) (hb j)
      (hb i)
    have e : I j i = ∫ x, weylFourierOp volume (q i j) (weylFourierOp volume k (U i)) x *
        conj (U j x) := by
      simp only [I, hsymm j i]
    rw [norm_mul, e]
    exact (mul_le_mul (hM₀ i j) h (norm_nonneg _) hM₀').trans_eq (by simp only [A]; ring)
  have h₃ : ‖((2 * S.re : ℝ) : ℂ)‖ ≤ 4 * A := by
    rw [h₂]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hterm i j)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h₃
  change |S.re| ≤ _
  have e : 2 * (M₀ * (fixedRowsMass * (C * D * (c₂ + 3)) * fixedRowsMass)) * b ^ 2 = 2 * A := by
    simp only [A]
    ring
  rw [e]
  linarith

/-- The constant in front of the distance of the metrics. -/
@[expose] def fixedRowsDefect (c₂ : ℝ) : ℝ :=
  9 * (fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass)

/-- Lemmas 8.8 and 8.9: at one time the field `Op(Q) v - Op(Q A) U` has a small real pairing with
`U`. The error is of the size of the scale, plus the distance `ε` of the actual metric from the
smooth one, whose constant depends only on the bounds `C₀` and `M₀` of the localized weight and on
the localization radius `c₂`. -/
theorem exists_fixedRows_pairing {η C C₁ D V₁ c₁ c₂ M₀ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hc₁ : 4 * η ≤ c₁) (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hV₁ : 0 ≤ V₁)
    (hM₀ : 0 ≤ M₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ {C₀ : ℝ} {e fk fs fi : ℕ → Space → Space → ℂ}
      {p p' : Fin 3 → Fin 3 → Space → ℂ} {m : ℕ → Fin 3 → Fin 3 → Space → Space → ℂ}
      {k : Space → Space → ℂ}, FixedRowsWeight C C₀ C₁ H c₁ c₂ e fk fs fi p' m →
      FixedRowsDrift D k → (∀ z ξ, conj (k (-z) ξ) = -k z ξ) → ∀ {ε V₀ : ℝ}, ε ≤ 1 → |V₀| ≤ V₁ →
      (∀ i j, FixedRowsAmp ε fun z _ ↦ p i j z - p' i j z) →
      ∀ {M : CMat}, M.IsHermitian → (∀ i j, ‖M i j‖ ≤ M₀) →
      ∀ {u Y : Space → ℂ}, Measurable u → Measurable Y → ∀ {B a₁ a₂ b : ℝ},
        (∀ x, J x ^ 4 * ‖(Λ x : ℂ) * u x‖ ≤ B) → (∀ x, J x ^ 4 * ‖Y x‖ ≤ B) →
        FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a₁ → FixedRowsLe (fun x ↦ (R[H] x : ℂ) * Y x) a₂ →
        (∀ i, FixedRowsLe (fixedRowsField H η u Y i) b) →
        |(∑ i, ∫ x, fixedRowsRemainder V₀ M e fk fs fi (fixedRowsField H η u Y)
          (fixedRowsRate H η V₀ k p u Y) i x * conj (fixedRowsField H η u Y i x)).re| ≤
          ((K * H + 4 * M₀ * (fixedRowsDefect c₂ * (C₀ * ε))) * (a₁ + a₂) + K * H * b) * b := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_fixedRows_first_line c₂ hη hη₁ hc₁ hC hC₁ hD
  obtain ⟨K₂, hK₂, h₂⟩ := exists_fixedRows_second_line hη hη₁ hc₁ hc₂ hC hC₁ hD hV₁
  have hM := fixedRowsMass_nonneg
  let K₃ := 2 * (M₀ * (fixedRowsMass * (C * D * (c₂ + 3)) * fixedRowsMass))
  have hK₃ : 0 ≤ K₃ := by positivity
  let K := 2 * M₀ * (K₁ + K₂) + K₃
  refine ⟨K, by positivity, ?_⟩
  intro H hH hH₁ C₀ e fk fs fi p p' m k hw hk hks ε V₀ hε hV₀ hp M hMh hMb u Y hu hY B a₁ a₂ b hBu hBY
    ha₁ ha₂ hb
  let U := fixedRowsField H η u Y
  let v := fixedRowsRate H η V₀ k p u Y
  have hPm : Measurable fun x : Space ↦ (carrierP σ₁ (H / η) x : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_fixedRows_cutoff H η)
  have hU₀ : U 0 = fun x ↦ (Λ x : ℂ) * u x := rfl
  have hU₁ : U 1 = fun x ↦ (carrierP σ₁ (H / η) x : ℂ) * Y x := rfl
  have hUm (i : Fin 2) : Measurable (U i) := by
    fin_cases i
    · exact (Complex.measurable_ofReal.comp measurable_fixedRows_bracket).mul hu
    · exact hPm.mul hY
  have hUB (i : Fin 2) (x : Space) : J x ^ 4 * ‖U i x‖ ≤ B := by
    fin_cases i
    · exact hBu x
    · refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (japaneseBracket_pos x).le _)).trans (hBY x)
      change ‖(carrierP σ₁ (H / η) x : ℂ) * Y x‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fixedRows_cutoff_mem H η x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (fixedRows_cutoff_mem H η x).2
  have hb₀ : 0 ≤ b := (hb 0).nonneg
  -- the localized symbols on the pair of rows
  let q (i j : Fin 2) : Space → Space → ℂ := e (fixedRowsPower i + fixedRowsPower j)
  have hpw (i j : Fin 2) : fixedRowsPower i + fixedRowsPower j ≤ 2 :=
    add_le_add (fixedRowsPower_le i) (fixedRowsPower_le j)
  have hdrift := fixedRows_drift_real_le (q := q) (fun i j ↦ hw.sym _ (hpw i j))
    (fun i j ↦ hw.herm _ (hpw i j)) (fun i j ↦ congrArg e (add_comm _ _)) hk hks hH.le hH₁ hc₂ hMh
    hMb hUm hUB hb
  -- the errors of the rows
  let E₁ (i : Fin 2) (x : Space) : ℂ :=
    weylFourierOp volume (e (fixedRowsPower i + 1)) (v 0) x -
      weylFourierOp volume (fk (fixedRowsPower i)) (U 1) x +
      (H : ℂ) * weylFourierOp volume (e (fixedRowsPower i + 1)) (weylFourierOp volume k (U 0)) x
  let E₂ (i : Fin 2) (x : Space) : ℂ :=
    weylFourierOp volume (e (fixedRowsPower i)) (v 1) x +
      weylFourierOp volume (fs (fixedRowsPower i)) (U 0) x +
      (V₀ : ℂ) * weylFourierOp volume (fi (fixedRowsPower i)) (U 0) x +
      (H : ℂ) * weylFourierOp volume (e (fixedRowsPower i)) (weylFourierOp volume k (U 1)) x
  have hE₁ (i : Fin 2) : FixedRowsLe (E₁ i) (K₁ * H * (a₁ + a₂)) :=
    h₁ hH hH₁ (hw.sym _ (Nat.succ_le_succ (fixedRowsPower_le i))) (hw.freq _ (fixedRowsPower_le i)) hk
      (hw.freq_sub _ (fixedRowsPower_le i)) hu hY hBu hBY ha₁ ha₂
  have hE₂ (i : Fin 2) : FixedRowsLe (E₂ i)
      ((K₂ * H + fixedRowsDefect c₂ * (C₀ * ε)) * (a₁ + a₂)) :=
    h₂ hH hH₁ (hw.metric _ (fixedRowsPower_le i)) (hw.inverse _ (fixedRowsPower_le i)) hk
      (hw.inverse_sub _ (fixedRowsPower_le i)) (hw.uniform _ (fixedRowsPower_le i)) hε hV₀ hp hu hY
      hBu hBY ha₁ ha₂
  let E (i : Fin 2) (x : Space) : ℂ := M i 0 * E₁ i x + M i 1 * E₂ i x
  let A := (K₁ * H + (K₂ * H + fixedRowsDefect c₂ * (C₀ * ε))) * (a₁ + a₂)
  have ha : 0 ≤ a₁ + a₂ := add_nonneg ha₁.nonneg ha₂.nonneg
  have hE (i : Fin 2) : FixedRowsLe (E i) (M₀ * A) := by
    refine (((hE₁ i).const_mul (M i 0)).add ((hE₂ i).const_mul (M i 1))).mono ?_
    calc
      _ ≤ M₀ * (K₁ * H * (a₁ + a₂)) + M₀ * ((K₂ * H + fixedRowsDefect c₂ * (C₀ * ε)) * (a₁ + a₂)) :=
        add_le_add (mul_le_mul_of_nonneg_right (hMb i 0) (hE₁ i).nonneg)
          (mul_le_mul_of_nonneg_right (hMb i 1) (hE₂ i).nonneg)
      _ = _ := by
        simp only [A]
        ring
  -- the drift terms are square integrable
  choose β hβ using fun j ↦ exists_fixedRowsLe_bracket (hUm j) (hUB j)
  have hT (i j : Fin 2) := ((hw.sym _ (hpw i j)).toFixedRowsAmp.op_le
    (measurable_fixedRows_op hk.measurable (hUm j)) (hk.op_le (hUm j) (hβ j))).2
  have hint (i : Fin 2) : (∫ x, fixedRowsRemainder V₀ M e fk fs fi U v i x * conj (U i x)) =
      (∫ x, E i x * conj (U i x)) - (H : ℂ) * ∑ j, M i j *
        ∫ x, weylFourierOp volume (q i j) (weylFourierOp volume k (U j)) x * conj (U i x) := by
    have hi₁ := fixedRows_integrable_mul_conj (hE i) (hb i)
    have hi₂ (j : Fin 2) := fixedRows_integrable_mul_conj (hT i j) (hb i)
    rw [Finset.mul_sum]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ ((hi₂ j).const_mul _).const_mul _,
      ← integral_sub hi₁ (integrable_finsetSum Finset.univ fun j _ ↦
        ((hi₂ j).const_mul _).const_mul _)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have e₀ : fixedRowsPower i + fixedRowsPower 0 = fixedRowsPower i + 1 := rfl
    have e₁ : fixedRowsPower i + fixedRowsPower 1 = fixedRowsPower i := rfl
    simp only [Fin.sum_univ_two, fixedRowsRemainder, E, E₁, E₂, e₀, e₁]
    change _ = _ * conj (U i x) - _
    ring
  have hsum : (∑ i, ∫ x, fixedRowsRemainder V₀ M e fk fs fi U v i x * conj (U i x)).re =
      (∑ i, ∫ x, E i x * conj (U i x)).re - H * (∑ i, ∑ j, M i j *
        ∫ x, weylFourierOp volume (q i j) (weylFourierOp volume k (U j)) x * conj (U i x)).re := by
    rw [Finset.sum_congr rfl fun i _ ↦ hint i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Complex.sub_re, Complex.re_ofReal_mul]
  have hEsum : |(∑ i, ∫ x, E i x * conj (U i x)).re| ≤ 2 * (M₀ * A * b) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      fixedRows_norm_integral_mul_conj_le (hE i) (hb i)).trans_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hC₀ := (hw.uniform 0 zero_le_one).nonneg
  have hε₀ := (hp 0 0).nonneg
  have hdef : 0 ≤ fixedRowsDefect c₂ := by
    unfold fixedRowsDefect
    positivity
  change |(∑ i, ∫ x, fixedRowsRemainder V₀ M e fk fs fi U v i x * conj (U i x)).re| ≤ _
  rw [hsum]
  calc
    _ ≤ 2 * (M₀ * A * b) + H * (K₃ * b ^ 2) := by
      refine (abs_sub _ _).trans (add_le_add hEsum ?_)
      rw [abs_mul, abs_of_pos hH]
      exact mul_le_mul_of_nonneg_left hdrift hH.le
    _ = ((2 * M₀ * (K₁ + K₂) * H + 2 * M₀ * (fixedRowsDefect c₂ * (C₀ * ε))) * (a₁ + a₂) +
        K₃ * H * b) * b := by
      simp only [A]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) ha)
        (mul_le_mul_of_nonneg_right ?_ hb₀)) hb₀
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₃) hH.le
      · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hdef (mul_nonneg hC₀ hε₀))
        linarith
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hH.le

end NLW
