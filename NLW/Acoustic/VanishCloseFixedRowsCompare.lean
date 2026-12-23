module

public import NLW.Acoustic.VanishCloseFixedRowsOperators
public import NLW.Acoustic.VanishCloseFixedRowsWeight
public import NLW.Acoustic.VanishCloseSlotCovLimit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of two quadratic forms

Lemma 8.9. Two pairs of curves in `L²` are related by self-adjoint operators: for each symbol the
operator with `m + pⱼ` powers of the metric ratio removed, applied to the second pair, is close to
the operator with `m` powers removed, applied to the first one. Then the quadratic forms with all
powers removed on the second pair and with no power removed on the first are close.

* `fixedRows_integral_inner`: the Cauchy–Schwarz inequality for curves.
* `fixedRows_pairing_compare`: the comparison.
-/

public section

noncomputable section

open Function MeasureTheory Set

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => L² →L[ℂ] L²

/-- The Cauchy–Schwarz inequality for square integrable curves in a Hilbert space. -/
theorem fixedRows_integral_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure ℝ} {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t ↦ inner ℂ (f t) (g t)) μ ∧
      ‖∫ t, inner ℂ (f t) (g t) ∂μ‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have he : (fun t ↦ inner ℂ (hf.toLp f t) (hg.toLp g t)) =ᵐ[μ] fun t ↦ inner ℂ (f t) (g t) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h₁ h₂
    rw [h₁, h₂]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm]

/-- One term of the comparison. -/
private theorem compare_term {μ : Measure ℝ} {A A' M : ℝ → Op} {s : Set ℝ} (hs : MeasurableSet s)
    (hμ : μ = volume.restrict s) (hA : ∀ t ∈ s, ∀ u v, inner ℂ (A t u) v = inner ℂ u (A t v))
    (hM : ∀ t ∈ s, ∀ u v, inner ℂ (M t u) v = inner ℂ u (M t v)) {u₁ u₂ v₁ v₂ : ℝ → L²}
    (hu₁ : MemLp u₁ 2 μ) (hu₂ : MemLp u₂ 2 μ) (hv₁ : MemLp v₁ 2 μ) (hv₂ : MemLp v₂ 2 μ)
    (hAu₂ : MemLp (fun t ↦ A t (u₂ t)) 2 μ) (hA'v₂ : MemLp (fun t ↦ A' t (v₂ t)) 2 μ)
    (hAu₁ : MemLp (fun t ↦ A t (u₁ t)) 2 μ) (hMv₁ : MemLp (fun t ↦ M t (v₁ t)) 2 μ)
    (hMu₂ : MemLp (fun t ↦ M t (u₂ t)) 2 μ) {c : ℝ → ℂ} (hc : Measurable c) {c₀ : ℝ}
    (hcb : ∀ t, ‖c t‖ ≤ c₀) {K e : ℝ} (hu₂K : lpNorm u₂ 2 μ ≤ K) (hv₁K : lpNorm v₁ 2 μ ≤ K)
    (h₁ : lpNorm (fun t ↦ A' t (v₂ t) - M t (u₂ t)) 2 μ ≤ e)
    (h₂ : lpNorm (fun t ↦ M t (v₁ t) - A t (u₁ t)) 2 μ ≤ e) :
    Integrable (fun t ↦ inner ℂ (v₁ t) (c t • A' t (v₂ t))) μ ∧
      Integrable (fun t ↦ inner ℂ (u₁ t) (c t • A t (u₂ t))) μ ∧
      ‖∫ t, inner ℂ (v₁ t) (c t • A' t (v₂ t)) ∂μ - ∫ t, inner ℂ (u₁ t) (c t • A t (u₂ t)) ∂μ‖ ≤
        2 * c₀ * K * e := by
  have hc₀ : 0 ≤ c₀ := (norm_nonneg _).trans (hcb 0)
  have hK : 0 ≤ K := lpNorm_nonneg.trans hu₂K
  have he : 0 ≤ e := lpNorm_nonneg.trans h₁
  have hsm {f : ℝ → L²} (hf : MemLp f 2 μ) {a : ℝ} (ha : lpNorm f 2 μ ≤ a) :
      MemLp (fun t ↦ c t • f t) 2 μ ∧ lpNorm (fun t ↦ c t • f t) 2 μ ≤ c₀ * a := by
    have h := memLp_fixedRows_smul hc hcb hf
    refine ⟨h, ?_⟩
    refine (lpNorm_mono_real (hf.norm.const_mul c₀) fun t ↦ ?_).trans ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hcb t) (norm_nonneg _)
    · change lpNorm (c₀ • fun t ↦ ‖f t‖) 2 μ ≤ _
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc₀, lpNorm_norm hf.aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left ha hc₀
  obtain ⟨hD₁, hD₁n⟩ := hsm (hA'v₂.sub hMu₂) h₁
  obtain ⟨hcu, hcun⟩ := hsm hu₂ hu₂K
  have i₁ := fixedRows_integral_inner hv₁ (hsm hA'v₂ le_rfl).1
  have i₂ := fixedRows_integral_inner hu₁ (hsm hAu₂ le_rfl).1
  have i₃ := fixedRows_integral_inner hv₁ hD₁
  have i₄ := fixedRows_integral_inner (hMv₁.sub hAu₁) hcu
  refine ⟨i₁.1, i₂.1, ?_⟩
  have h₃ : ∫ t, inner ℂ (v₁ t) (c t • A' t (v₂ t)) ∂μ - ∫ t, inner ℂ (u₁ t) (c t • A t (u₂ t)) ∂μ =
      ∫ t, inner ℂ (v₁ t) (c t • (A' t (v₂ t) - M t (u₂ t))) ∂μ +
        ∫ t, inner ℂ (M t (v₁ t) - A t (u₁ t)) (c t • u₂ t) ∂μ := by
    rw [← integral_sub i₁.1 i₂.1]
    refine Eq.trans ?_ (integral_add i₃.1 i₄.1)
    subst hμ
    refine integral_congr_ae ((ae_restrict_mem hs).mono fun t ht ↦ ?_)
    change _ - _ = inner ℂ (v₁ t) (c t • (A' t (v₂ t) - M t (u₂ t))) +
      inner ℂ (M t (v₁ t) - A t (u₁ t)) (c t • u₂ t)
    rw [smul_sub, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, hM t ht, hA t ht]
    ring
  rw [h₃]
  refine (norm_add_le _ _).trans ((add_le_add i₃.2 i₄.2).trans ?_)
  calc
    _ ≤ K * (c₀ * e) + e * (c₀ * K) := add_le_add
      (mul_le_mul hv₁K hD₁n lpNorm_nonneg hK) (mul_le_mul h₂ hcun lpNorm_nonneg he)
    _ = _ := by ring

/-- Lemma 8.9: the comparison of the two quadratic forms. The operator `𝒜 l n m` belongs to the
symbol number `l` of total degree `n`, with `m` powers of the metric ratio removed. -/
theorem fixedRows_pairing_compare {s : Set ℝ} (hs : MeasurableSet s) {U U' : ℝ → Pair}
    {A : Fin 3 → ℕ → ℕ → ℝ → Op} {c : Fin 3 → Fin 2 → Fin 2 → ℝ → ℂ} {c₀ K e : ℝ}
    (hc : ∀ l i j, Measurable (c l i j)) (hcb : ∀ l i j t, ‖c l i j t‖ ≤ c₀)
    (hA : ∀ l n m, ∀ t ∈ s, ∀ u v, inner ℂ (A l n m t u) v = inner ℂ u (A l n m t v))
    (hU : ∀ j, MemLp (fun t ↦ U t j) 2 (volume.restrict s) ∧
      lpNorm (fun t ↦ U t j) 2 (volume.restrict s) ≤ K)
    (hU' : ∀ j, MemLp (fun t ↦ U' t j) 2 (volume.restrict s) ∧
      lpNorm (fun t ↦ U' t j) 2 (volume.restrict s) ≤ K)
    (hAU : ∀ l n m j, n ≤ 2 → m ≤ 2 → MemLp (fun t ↦ A l n m t (U t j)) 2 (volume.restrict s) ∧
      MemLp (fun t ↦ A l n m t (U' t j)) 2 (volume.restrict s))
    (hd : ∀ l n m j, n ≤ 2 → m ≤ 1 → lpNorm (fun t ↦ A l n (m + fixedRowsPower j) t (U' t j) -
      A l n m t (U t j)) 2 (volume.restrict s) ≤ e) :
    ‖(∫ t in s, inner ℂ (U' t) (slotCovMatrixOp (fun i j ↦ ∑ l, c l i j t •
        A l (fixedRowsPower i + fixedRowsPower j) (fixedRowsPower i + fixedRowsPower j) t) (U' t))) -
      ∫ t in s, inner ℂ (U t) (slotCovMatrixOp (fun i j ↦ ∑ l, c l i j t •
        A l (fixedRowsPower i + fixedRowsPower j) 0 t) (U t))‖ ≤ 24 * c₀ * K * e := by
  have hp (i : Fin 2) : fixedRowsPower i ≤ 1 := fixedRowsPower_le i
  have hp₂ (i j : Fin 2) : fixedRowsPower i + fixedRowsPower j ≤ 2 := by have := hp i; have := hp j; omega
  have hterm (l : Fin 3) (i j : Fin 2) := compare_term
    (A := A l (fixedRowsPower i + fixedRowsPower j) 0)
    (A' := A l (fixedRowsPower i + fixedRowsPower j) (fixedRowsPower i + fixedRowsPower j))
    (M := A l (fixedRowsPower i + fixedRowsPower j) (fixedRowsPower i)) hs rfl (hA _ _ _) (hA _ _ _)
    (hU i).1 (hU j).1 (hU' i).1 (hU' j).1 (hAU l _ _ j (hp₂ i j) (by norm_num)).1
    (hAU l _ _ j (hp₂ i j) (hp₂ i j)).2 (hAU l _ _ i (hp₂ i j) (by norm_num)).1
    (hAU l _ _ i (hp₂ i j) ((hp i).trans one_le_two)).2
    (hAU l _ _ j (hp₂ i j) ((hp i).trans one_le_two)).1 (hc l i j) (hcb l i j) (hU j).2 (hU' i).2
    (hd l _ (fixedRowsPower i) j (hp₂ i j) (hp i))
    (by simpa only [Nat.zero_add] using
      hd l (fixedRowsPower i + fixedRowsPower j) 0 i (hp₂ i j) (Nat.zero_le _))
  have hexp (W : ℝ → Pair) (q : Fin 2 → Fin 2 → ℕ)
      (hi : ∀ l i j, Integrable (fun t ↦ inner ℂ (W t i) (c l i j t •
        A l (fixedRowsPower i + fixedRowsPower j) (q i j) t (W t j))) (volume.restrict s)) :
      ∫ t in s, inner ℂ (W t) (slotCovMatrixOp (fun i j ↦ ∑ l, c l i j t •
        A l (fixedRowsPower i + fixedRowsPower j) (q i j) t) (W t)) =
      ∑ i, ∑ j, ∑ l, ∫ t in s, inner ℂ (W t i) (c l i j t •
        A l (fixedRowsPower i + fixedRowsPower j) (q i j) t (W t j)) := by
    simp only [PiLp.inner_apply, slotCovMatrixOp_apply, inner_sum, sum_apply, smul_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _
      fun l _ ↦ hi l i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hi l i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun l _ ↦ hi l i j
  rw [hexp U' (fun i j ↦ fixedRowsPower i + fixedRowsPower j) fun l i j ↦ (hterm l i j).1,
    hexp U (fun _ _ ↦ 0) fun l i j ↦ (hterm l i j).2.1]
  simp only [← Finset.sum_sub_distrib]
  have hN : ∑ _i : Fin 2, ∑ _j : Fin 2, ∑ _l : Fin 3, 2 * c₀ * K * e = 24 * c₀ * K * e := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [← hN]
  exact norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦ norm_sum_le_of_le _ fun l _ ↦
    (hterm l i j).2.2

end NLW
