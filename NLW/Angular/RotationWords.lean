module

public import NLW.Statement
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Ambient estimates for scaled rotation words

The linear fields of the form `x ↦ J⁻¹ • A x` have uniformly bounded value and
first derivative on the radius-`J` ball when `J ≥ 1` and `‖A‖ ≤ 1`.
Their higher derivatives vanish. Iterating the resulting product estimate
controls a word of scaled rotation derivatives by ambient derivatives.
-/

public section

namespace NLW

open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The directional derivative along the scaled linear field `x ↦ J⁻¹ • A x`. -/
@[expose] noncomputable def scaledRotationDeriv (J : ℝ) (A : Space →L[ℝ] Space)
    (f : Space → F) : Space → F :=
  fun x => fderiv ℝ f x (J⁻¹ • A x)

/-- A list of scaled rotation derivatives, with the head acting on the result
of the tail and the empty word acting as the identity. -/
@[expose] noncomputable def rotationWord (J : ℝ) :
    List (Space →L[ℝ] Space) → (Space → F) → Space → F
  | [], f => f
  | A :: As, f => scaledRotationDeriv J A (rotationWord J As f)

/-- The empty rotation word leaves the function unchanged. -/
@[simp] theorem rotationWord_nil (J : ℝ) (f : Space → F) :
    rotationWord J [] f = f := rfl

/-- A cons applies the head derivative after the tail word. -/
@[simp] theorem rotationWord_cons (J : ℝ) (A : Space →L[ℝ] Space)
    (As : List (Space →L[ℝ] Space)) (f : Space → F) :
    rotationWord J (A :: As) f = scaledRotationDeriv J A (rotationWord J As f) := rfl

/-- A scaled rotation derivative of a smooth function is smooth. -/
theorem contDiff_scaledRotationDeriv (J : ℝ) (A : Space →L[ℝ] Space)
    {f : Space → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scaledRotationDeriv J A f) := by
  exact (hf.fderiv_right (by simp)).clm_apply (J⁻¹ • A).contDiff

/-- All finite words in scaled rotation derivatives preserve smoothness. -/
theorem contDiff_rotationWord (J : ℝ) (As : List (Space →L[ℝ] Space))
    {f : Space → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rotationWord J As f) := by
  induction As with
  | nil => exact hf
  | cons A As ih => exact contDiff_scaledRotationDeriv J A ih

/-- Derivatives of order at least two of a continuous linear map vanish in norm. -/
private theorem norm_iteratedFDeriv_linear_eq_zero
    (L : Space →L[ℝ] Space) (x : Space) {k : ℕ} (hk : 2 ≤ k) :
    ‖iteratedFDeriv ℝ k (fun y => L y) x‖ = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hderiv : fderiv ℝ (fun y => L y) = fun _ => L :=
    funext fun _ => L.hasFDerivAt.fderiv
  rw [hderiv, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

/-- The ambient derivative of a scaled rotation derivative is controlled by the
two highest derivative orders of the input. The order-`m` term arises from
the `m` possible placements of the derivative on the linear field. -/
theorem norm_iteratedFDeriv_scaledRotationDeriv_le {J : ℝ} (hJ : 1 ≤ J)
    {A : Space →L[ℝ] Space} (hA : ‖A‖ ≤ 1)
    {f : Space → F} (hf : ContDiff ℝ ∞ f) {x : Space} (hx : ‖x‖ ≤ J) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (scaledRotationDeriv J A f) x‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) f x‖ + (m : ℝ) * ‖iteratedFDeriv ℝ m f x‖ := by
  let L : Space →L[ℝ] Space := J⁻¹ • A
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  have hLx : ‖L x‖ ≤ 1 := calc
    ‖L x‖ = J⁻¹ * ‖A x‖ := by
      change ‖J⁻¹ • A x‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hJpos.le)]
    _ ≤ J⁻¹ * J := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hJpos.le)
      exact (A.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg x)).trans
        ((one_mul _).trans_le hx))
    _ = 1 := inv_mul_cancel₀ hJpos.ne'
  have hL : ‖L‖ ≤ 1 := calc
    ‖L‖ ≤ ‖J⁻¹‖ * ‖A‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hJpos.le)]
      calc
        J⁻¹ * ‖A‖ ≤ J⁻¹ * 1 := mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hJpos.le)
        _ ≤ 1 := (mul_one _).trans_le (inv_le_one_of_one_le₀ hJ)
  have hLfirst : ‖iteratedFDeriv ℝ 1 (fun y => L y) x‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_one, L.hasFDerivAt.fderiv]
    exact hL
  have hsum := norm_iteratedFDeriv_clm_apply
    (n := m) (f := fderiv ℝ f) (g := fun y => L y)
    (hf.fderiv_right (by simp)) L.contDiff x (by simp : (m : ℕ∞ω) ≤ ∞)
  change ‖iteratedFDeriv ℝ m (scaledRotationDeriv J A f) x‖ ≤ _ at hsum
  simp only [norm_iteratedFDeriv_fderiv] at hsum
  apply hsum.trans
  have hnorm0 : ‖iteratedFDeriv ℝ 0 (fun y => L y) x‖ ≤ 1 :=
    norm_iteratedFDeriv_zero.trans_le hLx
  cases m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) hnorm0
  | succ m =>
    have hsumzero :
        (∑ i ∈ Finset.range m, ((m + 1).choose i : ℝ) *
          ‖iteratedFDeriv ℝ (i + 1) f x‖ *
          ‖iteratedFDeriv ℝ (m + 1 - i) (fun y => L y) x‖) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_iteratedFDeriv_linear_eq_zero L x (by omega), mul_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsumzero, zero_add,
      Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
    have hsub : m + 1 - m = 1 := by omega
    rw [hsub]
    calc
      _ ≤ (m + 1 : ℕ) * ‖iteratedFDeriv ℝ (m + 1) f x‖ +
          ‖iteratedFDeriv ℝ (m + 1 + 1) f x‖ :=
        add_le_add
          (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hLfirst)
          (mul_le_of_le_one_right (norm_nonneg _) hnorm0)
      _ = _ := add_comm _ _

/-- With ambient derivative bounds through order `N`, a word of length `As.length`
costs at most `((N : ℝ) + 1) ^ As.length` at a point of the radius-`J` ball. -/
theorem norm_iteratedFDeriv_rotationWord_le_of_add_le {J : ℝ} (hJ : 1 ≤ J)
    (As : List (Space →L[ℝ] Space)) (hAs : ∀ A ∈ As, ‖A‖ ≤ 1)
    {f : Space → F} (hf : ContDiff ℝ ∞ f) {x : Space} (hx : ‖x‖ ≤ J)
    {N : ℕ} {B : ℝ} (hB : ∀ k ≤ N, ‖iteratedFDeriv ℝ k f x‖ ≤ B)
    (m : ℕ) (hm : m + As.length ≤ N) :
    ‖iteratedFDeriv ℝ m (rotationWord J As f) x‖ ≤ ((N : ℝ) + 1) ^ As.length * B := by
  induction As generalizing m with
  | nil =>
    simpa only [rotationWord_nil, List.length_nil, pow_zero, one_mul] using
      hB m (by simpa only [List.length_nil, Nat.add_zero] using hm)
  | cons A As ih =>
    have hA : ‖A‖ ≤ 1 := hAs A List.mem_cons_self
    have htail : ∀ L ∈ As, ‖L‖ ≤ 1 := fun L hL => hAs L (List.mem_cons_of_mem _ hL)
    rw [List.length_cons] at hm
    have hmN : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    have hBnonneg : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
    have hC : 0 ≤ ((N : ℝ) + 1) ^ As.length * B :=
      mul_nonneg (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _) hBnonneg
    rw [rotationWord_cons, List.length_cons, pow_succ', mul_assoc]
    calc
      _ ≤ ‖iteratedFDeriv ℝ (m + 1) (rotationWord J As f) x‖ +
          (m : ℝ) * ‖iteratedFDeriv ℝ m (rotationWord J As f) x‖ :=
        norm_iteratedFDeriv_scaledRotationDeriv_le hJ hA
          (contDiff_rotationWord J As hf) hx m
      _ ≤ ((N : ℝ) + 1) ^ As.length * B + (N : ℝ) * (((N : ℝ) + 1) ^ As.length * B) :=
        add_le_add (ih htail (m + 1) (by omega))
          ((mul_le_mul_of_nonneg_left (ih htail m (by omega)) (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hmN hC))
      _ = _ := by rw [add_mul, one_mul, add_comm]

/-- A uniform constant for words of length `n` and ambient derivative order
`m` can be chosen using only `m` and `n`. The input derivative bounds are
required only at the point of evaluation, through order `m + n`. -/
theorem exists_norm_iteratedFDeriv_rotationWord_le (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {J : ℝ}, 1 ≤ J →
      ∀ (As : List (Space →L[ℝ] Space)), As.length = n → (∀ A ∈ As, ‖A‖ ≤ 1) →
      ∀ {f : Space → F}, ContDiff ℝ ∞ f →
      ∀ {x : Space}, ‖x‖ ≤ J →
      ∀ {B : ℝ}, (∀ k ≤ m + n, ‖iteratedFDeriv ℝ k f x‖ ≤ B) →
        ‖iteratedFDeriv ℝ m (rotationWord J As f) x‖ ≤ C * B := by
  refine ⟨(((m + n : ℕ) : ℝ) + 1) ^ n, pow_pos (add_pos_of_nonneg_of_pos
    (Nat.cast_nonneg _) zero_lt_one) _, ?_⟩
  intro J hJ As hn hAs f hf x hx B hB
  have h := norm_iteratedFDeriv_rotationWord_le_of_add_le hJ As hAs hf hx hB m
    (by rw [hn])
  simpa only [hn] using h

end NLW
