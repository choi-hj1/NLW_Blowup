module

public import NLW.Acoustic.OuterChartBootSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reaction matrix on differentiated outgoing fields

Section 4.4, after (4.29): the matrix `𝓜_l = 2 c₁⁰ I + Y_l + Y_lᵗ - (div T₁) I` is a linear function
of `c₁⁰` and of the first spatial derivatives of `T₁`. Hence torus primitives of `c₁⁰` and `T₁` give
the correction `K_l` for every length `l`.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

variable {l : ℕ}

/-- The multiset of letters of a spatial word of length `l`. -/
@[expose] def chartIndex (I : Fin l → BootLetter) : Multiset BootLetter :=
  (Finset.univ : Finset (Fin l)).val.map I

@[simp] theorem card_chartIndex (I : Fin l → BootLetter) : card (chartIndex I) = l := by
  simp [chartIndex]

/-- Every word of length `l` occurs. -/
theorem exists_chartIndex_eq (σ : Multiset BootLetter) (h : card σ = l) :
    ∃ I : Fin l → BootLetter, chartIndex I = σ := by
  subst h
  refine ⟨fun k ↦ σ.toList.get (Fin.cast (length_toList σ).symm k), ?_⟩
  unfold chartIndex
  have e : ((Finset.univ : Finset (Fin (card σ))).val.map fun k ↦
      σ.toList.get (Fin.cast (length_toList σ).symm k)) =
      (List.ofFn fun k : Fin (card σ) ↦ σ.toList.get (Fin.cast (length_toList σ).symm k)) := by
    rw [Fin.univ_val_map]
  rw [e]
  have h' : (List.ofFn fun k : Fin (card σ) ↦ σ.toList.get (Fin.cast (length_toList σ).symm k)) =
      σ.toList := by
    refine List.ext_get (by simp) fun n h₁ h₂ ↦ ?_
    simp
  rw [h', coe_toList]

theorem chartIndex_update (I : Fin l → BootLetter) (k : Fin l) (j : BootLetter) :
    chartIndex (Function.update I k j) = j ::ₘ (chartIndex I).erase (I k) := by
  unfold chartIndex
  have h : (Finset.univ : Finset (Fin l)).val = k ::ₘ ((Finset.univ : Finset (Fin l)).erase k).val := by
    rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val k)]
  rw [h, Multiset.map_cons, Multiset.map_cons, erase_cons_head, Function.update_self]
  congr 1
  refine map_congr rfl fun i hi ↦ ?_
  exact Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_val.mp hi)) _ _

/-- The matrix `Y_l` of (4.29), as a function of the first derivatives `σ i j = ∂_i T₁ʲ`.
-/
@[expose] noncomputable def chartSlope (σ : BootLetter → BootLetter → ℝ)
    (I J : Fin l → BootLetter) : ℝ :=
  ∑ k, ∑ j, if J = Function.update I k j then σ (I k) j else 0

/-- The matrix `Y_l` applied to the fields. -/
theorem sum_chartSlope_mul (σ : BootLetter → BootLetter → ℝ) (I : Fin l → BootLetter)
    (W : (Fin l → BootLetter) → ℝ) :
    ∑ J, chartSlope σ I J * W J = ∑ k, ∑ j, σ (I k) j * W (Function.update I k j) := by
  simp only [chartSlope, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- The matrix `2 e I + Y_l + Y_lᵗ - (div) I`. -/
@[expose] noncomputable def chartMatrix (e : ℝ) (σ : BootLetter → BootLetter → ℝ)
    (I J : Fin l → BootLetter) : ℝ :=
  2 * e * bootUnit I J + chartSlope σ I J + chartSlope σ J I - (∑ j, σ j j) * bootUnit I J

theorem chartMatrix_symm (e : ℝ) (σ : BootLetter → BootLetter → ℝ) (I J : Fin l → BootLetter) :
    chartMatrix e σ I J = chartMatrix e σ J I := by
  have h : (bootUnit I J : ℝ) = bootUnit J I := by
    unfold bootUnit
    exact if_congr eq_comm rfl rfl
  unfold chartMatrix
  rw [h]
  ring

private theorem abs_bootUnit_le {ι : Type*} [DecidableEq ι] (i k : ι) : |(bootUnit i k : ℝ)| ≤ 1 := by
  unfold bootUnit
  split_ifs <;> norm_num

theorem abs_chartSlope_le {σ : BootLetter → BootLetter → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hσ : ∀ i j, |σ i j| ≤ c) (I J : Fin l → BootLetter) : |chartSlope σ I J| ≤ 4 * l * c := by
  unfold chartSlope
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦ c) fun j _ ↦ ?_)).trans_eq
      ?_)
  · split_ifs
    · exact hσ _ _
    · rwa [abs_zero]
  · rw [Finset.sum_const, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- The size of the matrix. -/
theorem abs_chartMatrix_le {e c : ℝ} {σ : BootLetter → BootLetter → ℝ} (hc : 0 ≤ c) (he : |e| ≤ c)
    (hσ : ∀ i j, |σ i j| ≤ c) (I J : Fin l → BootLetter) :
    |chartMatrix e σ I J| ≤ (6 + 8 * l) * c := by
  have h₁ : |2 * e * bootUnit I J| ≤ 2 * c := by
    rw [abs_mul, abs_mul, abs_two]
    exact (mul_le_of_le_one_right (by positivity) (abs_bootUnit_le I J)).trans
      (mul_le_mul_of_nonneg_left he zero_le_two)
  have h₂ := abs_chartSlope_le hc hσ I J
  have h₃ := abs_chartSlope_le hc hσ J I
  have h₄ : |(∑ j, σ j j) * bootUnit I J| ≤ 4 * c := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_bootUnit_le I J)).trans
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hσ j j).trans_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  unfold chartMatrix
  have k₁ := abs_sub (2 * e * bootUnit I J + chartSlope σ I J + chartSlope σ J I)
    ((∑ j, σ j j) * bootUnit I J)
  have k₂ := abs_add_le (2 * e * bootUnit I J + chartSlope σ I J) (chartSlope σ J I)
  have k₃ := abs_add_le (2 * e * bootUnit I J) (chartSlope σ I J)
  linarith only [h₁, h₂, h₃, h₄, k₁, k₂, k₃]

/-- The matrix depends linearly on its arguments. -/
theorem sum_mul_chartMatrix {κ : Type*} [Fintype κ] (r : κ → ℝ) (e : κ → ℝ)
    (σ : κ → BootLetter → BootLetter → ℝ) (I J : Fin l → BootLetter) :
    ∑ n, r n * chartMatrix (e n) (σ n) I J =
      chartMatrix (∑ n, r n * e n) (fun i j ↦ ∑ n, r n * σ n i j) I J := by
  have hslope (I J : Fin l → BootLetter) : ∑ n, r n * chartSlope (σ n) I J =
      chartSlope (fun i j ↦ ∑ n, r n * σ n i j) I J := by
    simp only [chartSlope, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rfl
    · simp
  have hdiv : ∑ n, r n * ∑ j, σ n j j = ∑ j, ∑ n, r n * σ n j j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  unfold chartMatrix
  rw [← hslope I J, ← hslope J I, ← hdiv]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring

/-- The matrix of a difference. -/
theorem chartMatrix_sub_smul (e e' r : ℝ) (σ σ' : BootLetter → BootLetter → ℝ)
    (I J : Fin l → BootLetter) : chartMatrix (e - r * e') (fun i j ↦ σ i j - r * σ' i j) I J =
      chartMatrix e σ I J - r * chartMatrix e' σ' I J := by
  have h := sum_mul_chartMatrix (κ := Fin 2) ![1, -r] ![e, e'] ![σ, σ'] I J
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e₁ : (1 : ℝ) * e + -r * e' = e - r * e' := by ring
  have e₂ : (fun i j ↦ 1 * σ i j + -r * σ' i j) = fun i j ↦ σ i j - r * σ' i j := by
    funext i j
    ring
  rw [e₁, e₂] at h
  rw [← h]
  ring

/-- Derivatives act on the arguments of the matrix. -/
theorem hasDerivAt_chartMatrix {e : ℝ → ℝ} {σ : ℝ → BootLetter → BootLetter → ℝ} {e' : ℝ}
    {σ' : BootLetter → BootLetter → ℝ} {t : ℝ} (he : HasDerivAt e e' t)
    (hσ : ∀ i j, HasDerivAt (fun t ↦ σ t i j) (σ' i j) t) (I J : Fin l → BootLetter) :
    HasDerivAt (fun t ↦ chartMatrix (e t) (σ t) I J) (chartMatrix e' σ' I J) t := by
  have hslope (I J : Fin l → BootLetter) :
      HasDerivAt (fun t ↦ chartSlope (σ t) I J) (chartSlope σ' I J) t := by
    unfold chartSlope
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    split_ifs
    · exact hσ _ _
    · exact hasDerivAt_const t 0
  unfold chartMatrix
  exact ((((he.const_mul 2).mul_const _).fun_add (hslope I J)).fun_add (hslope J I)).fun_sub
    ((HasDerivAt.fun_sum fun j _ ↦ hσ j j).mul_const _)

theorem continuousOn_chartMatrix {X : Type*} [TopologicalSpace X] {s : Set X} {e : X → ℝ}
    {σ : X → BootLetter → BootLetter → ℝ} (he : ContinuousOn e s)
    (hσ : ∀ i j, ContinuousOn (fun z ↦ σ z i j) s) (I J : Fin l → BootLetter) :
    ContinuousOn (fun z ↦ chartMatrix (e z) (σ z) I J) s := by
  have hslope (I J : Fin l → BootLetter) : ContinuousOn (fun z ↦ chartSlope (σ z) I J) s := by
    unfold chartSlope
    refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    split_ifs
    · exact hσ _ _
    · exact continuousOn_const
  unfold chartMatrix
  exact ((((continuousOn_const.mul he).mul continuousOn_const).add (hslope I J)).add
    (hslope J I)).sub ((continuousOn_finsetSum _ fun j _ ↦ hσ j j).mul continuousOn_const)

end NLW
