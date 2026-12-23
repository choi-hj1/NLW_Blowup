module

public import NLW.Radial.PrincipalSmallAverage

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two tests paired with an averaged small operator

Lemma 5.6, (5.38). For an operator `E` of second order with symmetric principal part whose
coefficients have size `δ` and whose principal coefficients have Lipschitz constant `δ`, and an
average `Q`, the pairing of `Q E Q F` with `S (Y_k F)` is at most `C δ P N ^ 2`. Here `N` bounds the
field and its first derivatives and `P` bounds the test operator `S` and its commutators with the
flows. The constant `C` depends on the number of derivatives, on the logarithmic derivatives of the
density, on the commutators of the fields, on the constant of the average and, for the first-order
test, on the constant `G` of the assumed bound `G P δ` for `[S, e i j] Y_k`. It does not depend on
the width.

* `abs_inner_averaged_first_le`: the test `S (Y_k F)`, given a bound for
  `[S, e i j] Y_k`.
* `abs_inner_averaged_zeroth_le`: the test `S F`.
* `SmallAverage.gain_test`: for the additional test `S = A S₀ A` with a further
  average `A`, the bound for `[S, e i j] Y_k` follows from the one for
  `[S₀, e i j] Y_k`.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y : SmallFrame ι H} {D : Set ι} {M : ℝ} {Q : H →L[ℝ] H} {e : ι → ι → H →L[ℝ] H}
  {b : ι → H →L[ℝ] H} {c : H →L[ℝ] H} {S : H →L[ℝ] H} {δ P Λ : ℝ}

omit [CompleteSpace H] in
private theorem SmallCoefficients.nonneg (he : SmallCoefficients Y e b c δ) : 0 ≤ δ :=
  (norm_nonneg _).trans he.norm_zeroth

omit [CompleteSpace H] in
/-- The coefficients `Q e i j Q` of the averaged operator. -/
theorem SmallCoefficients.averaged (he : SmallCoefficients Y e b c δ)
    (hQ : SmallAverage Y D M Q) :
    SmallCoefficients Y (fun i j => Q.comp ((e i j).comp Q)) (fun i => Q.comp ((b i).comp Q))
      (Q.comp (c.comp Q)) δ where
  array_symm i j := by rw [he.array_symm i j]
  symm i j := hQ.symm_conj (he.symm i j)
  norm_principal i j := hQ.norm_conj_le (he.norm_principal i j)
  lip k i j := hQ.lip he.nonneg (he.lip k i j)
  comm_weight k i j u := by
    change Q (e i j (Q (Y.weight k u))) = Y.weight k (Q (e i j (Q u)))
    rw [hQ.comm_weight, he.comm_weight, hQ.comm_weight]
  norm_first i := hQ.norm_conj_le (he.norm_first i)
  norm_zeroth := hQ.norm_conj_le he.norm_zeroth

theorem SmallCoefficients.smallArray (he : SmallCoefficients Y e b c δ) :
    SmallArray Y.deriv e b c δ where
  array_symm := he.array_symm
  symm := he.symm
  norm_principal := he.norm_principal
  comm k i j := by
    have h := (he.lip k i j).smallComm (L := Y.weight k) (d := 0)
      (fun u => by rw [he.comm_weight, sub_self, norm_zero, zero_mul])
    rwa [add_zero] at h
  norm_first := he.norm_first
  norm_zeroth := he.norm_zeroth

omit [CompleteSpace H] in
private theorem norm_comm_weight_le {A L : H →L[ℝ] H} (hA : ‖A‖ ≤ P) (hL : ‖L‖ ≤ Λ) (u : H) :
    ‖A (L u) - L (A u)‖ ≤ 2 * Λ * P * ‖u‖ := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hA
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hL
  have h₁ : ‖A (L u)‖ ≤ P * (Λ * ‖u‖) := (A.le_of_opNorm_le hA _).trans
    (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le hL u) hP)
  have h₂ : ‖L (A u)‖ ≤ Λ * (P * ‖u‖) := (L.le_of_opNorm_le hL _).trans
    (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA u) hΛ)
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem SmallMultiplier.smallTest (hS : SmallMultiplier Y S P) (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ)
    {P' : ℝ} (hP' : P + 2 * Λ * P ≤ P') (hPP : P ≤ P') : SmallTest Y.deriv S P' where
  norm_le := hS.norm_le.trans hPP
  symm := hS.symm
  comm i u u' hu := by
    obtain ⟨v, hv, hvn⟩ := (hS.lip i).smallComm (norm_comm_weight_le hS.norm_le (hΛ i)) hu
    exact ⟨v, hv, hvn.trans (mul_le_mul_of_nonneg_right hP' (norm_nonneg _))⟩

variable [Fintype ι]

omit [CompleteSpace H] in
/-- The averaged operator is the operator with the averaged coefficients. -/
theorem average_smallOperator (Q : H →L[ℝ] H) (e : ι → ι → H →L[ℝ] H) (b : ι → H →L[ℝ] H)
    (c : H →L[ℝ] H) (F : H) (u : ι → H) (w : ι → ι → H) :
    Q (smallOperator e b c (Q F) (fun i => Q (u i)) fun i j => Q (w i j)) =
      smallOperator (fun i j => Q.comp ((e i j).comp Q)) (fun i => Q.comp ((b i).comp Q))
        (Q.comp (c.comp Q)) F u w := by
  simp only [smallOperator, map_add, map_sum, ContinuousLinearMap.comp_apply]

/-- The constant of the pairing for `n` derivatives, a density with logarithmic
derivatives at most `Λ`, commutators of the fields of size `γ`, an average with
constant `M`, and a test operator with constant `G`. -/
@[expose] def smallPairingConstant (n : ℕ) (Λ γ M G : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 * (4 + 4 * Λ + γ) + n + 1) * (1 + 2 * Λ + G + 2 * M + 2)

theorem smallPairingConstant_nonneg (n : ℕ) {Λ γ M G : ℝ} (hΛ : 0 ≤ Λ) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hG : 0 ≤ G) : 0 ≤ smallPairingConstant n Λ γ M G := by
  unfold smallPairingConstant
  positivity

/-- Lemma 5.6, (5.38), with the averages: the pairing of `Q E Q F` with the first-order test `S (Y_k
F)`. The averaged field enters the operator through `Q F`, `Q (Y_i F)` and `Q (Y_i Y_j F)`. The
hypothesis `hgain` bounds the operator `[S, e i j] Y_k`; this commutator is zero when `S` and the
principal coefficients `e i j` are scalar multiplication operators. No size of the second
derivatives `w` enters, and the constant does not depend on the width of `Q`. -/
theorem abs_inner_averaged_first_le (hD : ∀ k ∈ D, Y.weight k = 0)
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (hQ : SmallAverage Y D M Q) (hM : 0 ≤ M)
    (he : SmallCoefficients Y e b c δ) (hS : SmallMultiplier Y S P) {k : ι} (hk : k ∈ D)
    {G : ℝ} (hG : 0 ≤ G) (hgain : ∀ i j, SmallGain (Y.deriv k) S (e i j) (G * (P * δ)))
    {F : H} {u : ι → H} {w : ι → ι → H} (hj : SmallJet Y.deriv F u w) {N γ : ℝ}
    (hw : ∀ i, ‖w i k - w k i‖ ≤ γ * N) (hF : ‖F‖ ≤ N) (hu : ∀ i, ‖u i‖ ≤ N) :
    |⟪Q (smallOperator e b c (Q F) (fun i => Q (u i)) fun i j => Q (w i j)), S (u k)⟫_ℝ| ≤
      smallPairingConstant (Fintype.card ι) Λ γ M G * (δ * P * N ^ 2) := by
  have hδ := he.nonneg
  have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
  let R := 1 + 2 * Λ + G + 2 * M + 2
  have hR₁ : 1 ≤ R := by dsimp only [R]; linarith
  have hP' : P + 2 * Λ * P ≤ R * P := by
    rw [show P + 2 * Λ * P = (1 + 2 * Λ) * P by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp only [R]; linarith) hP
  have hg (i j : ι) : SmallGain (Y.deriv k) S (Q.comp ((e i j).comp Q)) (δ * (R * P)) :=
    (hQ.gain_conj hS.norm_le (he.norm_principal i j) hS.lip (fun l => he.lip l i j) hk (hD k hk)
      hM (by positivity) (hgain i j)).mono <| by
        have h : (G + (2 * M + 2)) * (P * δ) ≤ R * (P * δ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [R]; linarith) (by positivity)
        calc
          _ = (G + (2 * M + 2)) * (P * δ) := by ring
          _ ≤ _ := h
          _ = _ := by ring
  have hskew (i : ι) : SmallSkew (Y.deriv i) (2 * Λ) := fun u u' v v' hu hv =>
    (smallSkew_flowDeriv (Y.flow i) (Y.weight i) hu hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ i) two_pos.le) (by positivity))
  rw [average_smallOperator]
  refine (abs_inner_smallOperator_first_le hskew (by positivity) (he.averaged hQ).smallArray
    (hS.smallTest hΛ hP' (le_mul_of_one_le_left hP hR₁)) hj hg hw hF hu).trans_eq ?_
  simp only [smallPairingConstant, R]
  ring

/-- Lemma 5.6, (5.38), with the averages: the pairing of `Q E Q F` with the test `S F` without a
derivative. -/
theorem abs_inner_averaged_zeroth_le (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ)
    (hQ : SmallAverage Y D M Q) (hM : 0 ≤ M) (he : SmallCoefficients Y e b c δ)
    (hS : SmallMultiplier Y S P) {F : H} {u : ι → H} {w : ι → ι → H}
    (hj : SmallJet Y.deriv F u w) {N γ G : ℝ} (hγ : 0 ≤ γ) (hG : 0 ≤ G) (hF : ‖F‖ ≤ N)
    (hu : ∀ i, ‖u i‖ ≤ N) :
    |⟪Q (smallOperator e b c (Q F) (fun i => Q (u i)) fun i j => Q (w i j)), S F⟫_ℝ| ≤
      smallPairingConstant (Fintype.card ι) Λ γ M G * (δ * P * N ^ 2) := by
  have hδ := he.nonneg
  have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
  have hP' : P + 2 * Λ * P ≤ (1 + 2 * Λ) * P := by linarith
  have hskew (i : ι) : SmallSkew (Y.deriv i) (2 * Λ) := fun u u' v v' hu hv =>
    (smallSkew_flowDeriv (Y.flow i) (Y.weight i) hu hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ i) two_pos.le) (by positivity))
  rw [average_smallOperator]
  refine (abs_inner_smallOperator_zeroth_le hskew (by positivity) (he.averaged hQ).smallArray
    (hS.smallTest hΛ hP' (le_mul_of_one_le_left hP (by linarith))) hj hF hu).trans ?_
  have h₁ : (Fintype.card ι : ℝ) ^ 2 * (3 + 2 * Λ) + Fintype.card ι + 1 ≤
      (Fintype.card ι : ℝ) ^ 2 * (4 + 4 * Λ + γ) + Fintype.card ι + 1 := by
    have h₀ : 3 + 2 * Λ ≤ 4 + 4 * Λ + γ := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (Fintype.card ι : ℝ))]
  have h₂ : 1 + 2 * Λ ≤ 1 + 2 * Λ + G + 2 * M + 2 := by linarith
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  calc
    _ = (((Fintype.card ι : ℝ) ^ 2 * (3 + 2 * Λ) + Fintype.card ι + 1) * (1 + 2 * Λ)) *
        (δ * P * N ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)

omit [Fintype ι] [CompleteSpace H] in
/-- The additional test `A S₀ A` with a further average `A` is a test operator of
the same size. -/
theorem SmallMultiplier.averaged {D₁ : Set ι} {M₁ : ℝ} {A : H →L[ℝ] H}
    (hS : SmallMultiplier Y S P) (hA : SmallAverage Y D₁ M₁ A) :
    SmallMultiplier Y (A.comp (S.comp A)) P where
  norm_le := hA.norm_conj_le hS.norm_le
  symm := hA.symm_conj hS.symm
  lip i := hA.lip ((norm_nonneg _).trans hS.norm_le) (hS.lip i)

omit [Fintype ι] in
/-- Lemma 5.5 and Section 5.4, (5.36): the gain of one derivative in `[S₀, e i j]` passes to the
additional test `A S₀ A` with a further average `A`. -/
theorem SmallAverage.gain_test {D₁ : Set ι} {M₁ : ℝ} {A : H →L[ℝ] H}
    (hA : SmallAverage Y D₁ M₁ A) (hM₁ : 0 ≤ M₁) (he : SmallCoefficients Y e b c δ)
    (hS : SmallMultiplier Y S P) {k : ι} (hk : k ∈ D₁) (hD : Y.weight k = 0) {G : ℝ} (hG : 0 ≤ G)
    {i j : ι} (hgain : SmallGain (Y.deriv k) S (e i j) (G * (P * δ))) :
    SmallGain (Y.deriv k) (A.comp (S.comp A)) (e i j) ((G + 2 * M₁ + 2) * (P * δ)) :=
  ((hA.gain_conj (he.norm_principal i j) hS.norm_le (fun l => he.lip l i j) hS.lip hk hD hM₁
    (mul_nonneg hG (mul_nonneg ((norm_nonneg _).trans hS.norm_le) he.nonneg)) hgain.symm).symm).mono
      (le_of_eq (by ring))

end NLW
