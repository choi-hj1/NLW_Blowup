module

public import NLW.Angular.LayerUniform
public import NLW.Angular.LayerRecursion

import NLW.Angular.JetProducts

/-! # Uniform bounds for departure-layer coefficients

Finite coefficient operations preserve the polynomial envelopes of Section 4.2. A Cauchy product
with a polynomially bounded factor also preserves the weight of the other factor, in particular the
inward exponential weight.
-/

public section

open scoped BigOperators

namespace NLW.SlowProfile.LayerUniformBound

variable {ι : Type} {a : ι → ℝ} {w : ι → ProfilePoint → ℝ}

/-- The zero profile has a uniform bound with any weight. -/
theorem zero : LayerUniformBound a w (fun _ ↦ 0) := by
  intro n k
  refine ⟨0, le_rfl, 0, fun i x _ ↦ ?_⟩
  simp only [jetSeminorm_zero, zero_mul, le_refl]

/-- The convolution unit has a uniform polynomial bound. -/
theorem one : LayerUniformBound a (fun _ _ ↦ 1) (fun _ ↦ 1) := by
  intro n k
  refine ⟨1, zero_le_one, 0, fun i x _ ↦ ?_⟩
  simp only [pow_zero, mul_one]
  cases n with
  | zero => rw [jetSeminorm_one_zero]
  | succ n =>
    rw [jetSeminorm_one_of_ne _ _ _ (Nat.succ_ne_zero n)]
    exact zero_le_one

/-- A finite sum of families with a common nonnegative weight retains that weight. -/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → ∀ i, SlowProfile (a i)}
    (hF : ∀ j ∈ s, LayerUniformBound a w (F j))
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound a w (fun i ↦ ∑ j ∈ s, F j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (a := a) (w := w))
  | insert j s hj ih =>
    rw [show (fun i ↦ ∑ k ∈ insert j s, F k i) =
      (fun i ↦ F j i + ∑ k ∈ s, F k i) from funext fun _ ↦ Finset.sum_insert hj]
    exact (hF j (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)) hw

/-- Shifting a sequence up one degree preserves the weight at the requested
degree, using only the input coefficients through that degree. -/
theorem layerShift {U : ℕ → ∀ i, SlowProfile (a i)} (n : ℕ)
    (hU : ∀ j ≤ n, LayerUniformBound a w (U j)) :
    LayerUniformBound a w (fun i ↦ NLW.layerShift (fun j ↦ U j i) n) := by
  cases n with
  | zero => simpa only [NLW.layerShift] using (zero (a := a) (w := w))
  | succ n => simpa only [NLW.layerShift] using hU n (Nat.le_succ n)

/-- A Cauchy coefficient with polynomially bounded left factors retains the
common right weight. Both sequences are needed only through degree `n`. -/
theorem layerCauchyCoeff {U V : ℕ → ∀ i, SlowProfile (a i)} (n : ℕ)
    (hU : ∀ j ≤ n, LayerUniformBound a (fun _ _ ↦ 1) (U j))
    (hV : ∀ j ≤ n, LayerUniformBound a w (V j))
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound a w (fun i ↦ NLW.layerCauchyCoeff (fun j ↦ U j i) (fun j ↦ V j i) n) := by
  simp only [NLW.layerCauchyCoeff]
  refine sum (Finset.range (n + 1)) (F := fun j i ↦ U j i * V (n - j) i) ?_ hw
  intro j hj
  exact (hU j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul_of_polynomial
    (hV (n - j) (Nat.sub_le n j)) hw

/-- The degree-`n` coefficient of a polynomially bounded sequence times an
inward exponentially weighted sequence retains the exponential weight. -/
theorem layerCauchyCoeff_inwardWeight {Γ : ι → ℝ × ℝ → ℝ}
    {U V : ℕ → ∀ i, SlowProfile (a i)} (n : ℕ)
    (hU : ∀ j ≤ n, LayerUniformBound a (fun _ _ ↦ 1) (U j))
    (hV : ∀ j ≤ n, LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) (V j)) :
    LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2))
      (fun i ↦ NLW.layerCauchyCoeff (fun j ↦ U j i) (fun j ↦ V j i) n) :=
  layerCauchyCoeff n hU hV (fun _ _ _ ↦ (Real.exp_pos _).le)

/-- Every Cauchy power has a polynomial bound in degree `n` from the bounds on
input coefficients through degree `n`. -/
theorem cauchyPowCoeff {U : ℕ → ∀ i, SlowProfile (a i)} (p n : ℕ)
    (hU : ∀ j ≤ n, LayerUniformBound a (fun _ _ ↦ 1) (U j)) :
    LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ NLW.cauchyPowCoeff (fun j ↦ U j i) p n) := by
  induction p generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simpa only [NLW.cauchyPowCoeff_zero, hn, ite_true] using (one (a := a))
    · simpa only [NLW.cauchyPowCoeff_zero, hn, ite_false] using (zero (a := a) (w := fun _ _ ↦ 1))
  | succ p ih =>
    simpa only [NLW.cauchyPowCoeff_succ, NLW.layerCauchyCoeff] using
      (layerCauchyCoeff (U := U) (V := fun j i ↦ NLW.cauchyPowCoeff (fun k ↦ U k i) p j)
        n hU (fun j hj ↦ ih j fun k hk ↦ hU k (hk.trans hj)) (fun _ _ _ ↦ zero_le_one))

/-- A Taylor coefficient has a polynomial bound using only Taylor factors and
input profile coefficients through the requested degree. -/
theorem layerTaylorCoeff {T U : ℕ → ∀ i, SlowProfile (a i)} (n : ℕ)
    (hT : ∀ j ≤ n, LayerUniformBound a (fun _ _ ↦ 1) (T j))
    (hU : ∀ j ≤ n, LayerUniformBound a (fun _ _ ↦ 1) (U j)) :
    LayerUniformBound a (fun _ _ ↦ 1)
      (fun i ↦ NLW.layerTaylorCoeff (fun j ↦ T j i) (fun j ↦ U j i) n) := by
  have hpert : ∀ j ≤ n, LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ if j = 0 then 0 else U j i) := by
    intro j hj
    by_cases hj0 : j = 0
    · simpa only [hj0, ite_true] using (zero (a := a) (w := fun _ _ ↦ 1))
    · simpa only [hj0, ite_false] using hU j hj
  simp only [NLW.layerTaylorCoeff]
  refine sum (Finset.range (n + 1))
    (F := fun p i ↦ T p i * NLW.cauchyPowCoeff (fun j ↦ if j = 0 then 0 else U j i) p n)
    ?_ (fun _ _ _ ↦ zero_le_one)
  intro p hp
  exact (hT p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))).mul_of_polynomial
    (cauchyPowCoeff (U := fun j i ↦ if j = 0 then 0 else U j i) p n hpert)
    (fun _ _ _ ↦ zero_le_one)

end NLW.SlowProfile.LayerUniformBound
