module

public import NLW.Acoustic.OuterFlatCauchyHigher
public import NLW.Acoustic.OuterFlatCauchyDifference
public import NLW.Acoustic.OuterFlatCauchyKernel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of two Galerkin solutions

Appendix B.2: the `L²` norm of the difference of two solutions tested with nested spaces is bounded
by the difference of the data and by the defect of the solution in the smaller space, which is small
by approximation.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- A small `L²` norm and a bound for many derivatives give a small supremum of
the first derivatives. -/
theorem FlatL2.sup_of_small {f : FlatPoint → ℝ} (hf : IsFlat f) {k : ℕ} {B ϱ : ℝ}
    (h : FlatL2 (2 * k + 8) f B) (hϱ : flatNorm f ≤ ϱ) : FlatSup k f (16 * √(ϱ * B)) := by
  refine fun w hw x ↦ (hf.word w).abs_le (fun v hv ↦ ?_) x
  rw [← flatWord_append]
  refine Real.le_sqrt_of_sq_le ((sq_flatNorm_word_le hf _).trans ?_)
  exact mul_le_mul hϱ (h _ (by simp only [List.length_append]; omega)) (flatNorm_nonneg _)
    ((flatNorm_nonneg _).trans hϱ)

/-- A linear differential inequality with an inhomogeneous term. -/
theorem le_of_abs_deriv_le_add {g g' : ℝ → ℝ} {t₀ δ C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hg : ∀ t, |t - t₀| ≤ δ → HasDerivAt g (g' t) t)
    (hb : ∀ t, |t - t₀| ≤ δ → |g' t| ≤ C * (κ + g t)) (h₀ : 0 ≤ g t₀) {t : ℝ} (ht : |t - t₀| ≤ δ) :
    g t ≤ (κ + g t₀) * Real.exp (C * δ) := by
  have h := le_of_abs_deriv_le (g := fun t ↦ g t / κ) (g' := fun t ↦ g' t / κ) hC
    (fun t ht ↦ (hg t ht).div_const κ) (fun t ht ↦ by
      rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
      refine (hb t ht).trans_eq ?_
      field_simp) (div_nonneg h₀ hκ.le) ht
  have h₁ := mul_le_mul_of_nonneg_right h hκ.le
  have e₁ : g t / κ * κ = g t := div_mul_cancel₀ _ hκ.ne'
  have e₂ : (1 + g t₀ / κ) * Real.exp (C * δ) * κ = (κ + g t₀) * Real.exp (C * δ) := by
    field_simp
  rwa [e₁, e₂] at h₁

variable {A : Type*} [Fintype A] [DecidableEq A] {S : FlatSystem A} {c t₀ δ : ℝ}
  {V W : Submodule ℝ (FlatPoint → ℝ)} {u q v p : ℝ → A → FlatPoint → ℝ}

omit [DecidableEq A] in
private theorem cont_subst {I : Set ℝ} {u : ℝ → A → FlatPoint → ℝ}
    (hu : ∀ a, ContinuousOn (fun p : ℝ × FlatPoint ↦ u p.1 a p.2) (I ×ˢ univ))
    {Φ : ℝ × FlatPoint × (A → ℝ) → ℝ} (hΦ : IsFlatCoefficient Φ) :
    ContinuousOn (fun p : ℝ × FlatPoint ↦ flatSubst Φ p.1 (u p.1) p.2) (I ×ˢ univ) :=
  hΦ.smooth.continuous.comp_continuousOn (continuousOn_fst.prodMk
    (continuousOn_snd.prodMk (continuousOn_pi.mpr hu)))

/-- The derivative of the energy of the difference. -/
theorem IsTrialSolution.hasDerivAt_difference (hS : S.IsRegular c) (hV : IsFlatTrial V)
    (hW : IsFlatTrial W) (hu : IsTrialSolution S V t₀ δ u q) (hv : IsTrialSolution S W t₀ δ v p)
    {t : ℝ} (ht : |t - t₀| < δ) :
    HasDerivAt (fun s ↦ S.differenceEnergy s (u s) (v s))
      (S.differenceRate t (u t) (q t) (v t) (p t)) t := by
  have hI : {t | |t - t₀| < δ} ⊆ {t | |t - t₀| ≤ δ} := fun t (h : |t - t₀| < δ) ↦ h.le
  have hI' : {t | |t - t₀| < δ} ×ˢ (univ : Set FlatPoint) ⊆ {t | |t - t₀| ≤ δ} ×ˢ univ :=
    prod_mono hI Subset.rfl
  have hnhds : {t | |t - t₀| < δ} ∈ 𝓝 t :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds ht
  have cu (a : A) := (hu.cont_u [] a).mono hI'
  have cq (a : A) := (hu.cont_q [] a).mono hI'
  have cv (a : A) := (hv.cont_u [] a).mono hI'
  have cp (a : A) := (hv.cont_q [] a).mono hI'
  have fu (s : ℝ) (a : A) : IsFlat (u s a) := hV.flat _ (hu.mem_u s a)
  have fv (s : ℝ) (a : A) : IsFlat (v s a) := hW.flat _ (hv.mem_u s a)
  refine HasDerivAt.fun_sum fun a _ ↦ ?_
  refine hasDerivAt_flat_integral (s := {t | |t - t₀| < δ})
    (g := fun s x ↦ flatSubst (S.mass a) s (v s) x * (v s a x - u s a x) ^ 2)
    (g' := fun s x ↦ S.massRate s (v s) (p s) a x * (v s a x - u s a x) ^ 2 +
      2 * (flatSubst (S.mass a) s (v s) x * (p s a x - q s a x) * (v s a x - u s a x)))
    hnhds (fun s _ ↦ ((hS.mass a).isFlat_subst (fv s) s).continuous.mul
      (((fv s a).sub (fu s a)).continuous.pow 2)) (fun s hs x ↦ ?_) ?_
  · have hs' : |s - t₀| ≤ δ := le_of_lt (show |s - t₀| < δ from hs)
    have k₁ := (hS.mass a).hasDerivAt_subst (t := s) (z := fun s b ↦ v s b x)
      (z' := fun b ↦ p s b x) x fun b ↦ hv.deriv s hs' [] b x
    have k₂ := (hv.deriv s hs' [] a x).sub (hu.deriv s hs' [] a x)
    refine (k₁.mul (k₂.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, Pi.sub_apply,
      flatWord_nil]
    unfold FlatSystem.massRate flatSubst
    ring
  · refine ContinuousOn.add (ContinuousOn.mul ?_ ((cv a).sub (cu a) |>.pow 2))
      (continuousOn_const.mul (((cont_subst cv (hS.mass a)).mul ((cp a).sub (cq a))).mul
        ((cv a).sub (cu a))))
    exact (cont_subst cv ((hS.mass a).directional _)).add (continuousOn_finsetSum _ fun b _ ↦
      (cont_subst cv ((hS.mass a).directional _)).mul (cp b))

namespace FlatSystem

/-- Solutions tested with nested spaces. The constant is uniform in the spaces. -/
theorem IsRegular.exists_compare (hS : S.IsRegular c) (α β M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t₀ ∈ Icc α β, ∀ {V W : Submodule ℝ (FlatPoint → ℝ)}, IsFlatTrial V →
      IsFlatTrial W → V ≤ W → ∀ {δ : ℝ} {u q v p : ℝ → A → FlatPoint → ℝ}, 0 < δ → δ ≤ 1 →
      IsTrialSolution S V t₀ δ u q → IsTrialSolution S W t₀ δ v p →
      (∀ t, |t - t₀| ≤ δ → ∀ a x, |u t a x| ≤ M ∧ |q t a x| ≤ M ∧ |v t a x| ≤ M ∧ |p t a x| ≤ M) →
      ∀ ϱ, 0 < ϱ → (∀ t, |t - t₀| ≤ δ → ∀ a, flatNorm (S.defect t (u t) (q t) a) ≤ ϱ) →
      (∀ a x, |v t₀ a x - u t₀ a x| ≤ ϱ) →
        ∀ t, |t - t₀| < δ → ∀ a, flatNorm (fun x ↦ v t a x - u t a x) ≤ C * ϱ := by
  have hc := hS.pos
  obtain ⟨C, hC, h⟩ := hS.exists_difference_rate_le (α - 1) (β + 1) M
  obtain ⟨L, hL, hmass⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup 0 (u a) M) → FlatSup 0 (flatSubst (S.mass a) t u) C)
    (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun a ↦ ((hS.mass a).exists_sup α β 0 M).imp fun _ h ↦ h.2
  set NA : ℝ := ((Finset.univ : Finset A).card : ℝ)
  have hNA : 0 ≤ NA := Nat.cast_nonneg _
  refine ⟨√((1 + NA * L) * Real.exp C / c), Real.sqrt_nonneg _, ?_⟩
  intro t₀ ht₀ V W hV hW hVW δ u q v p hδ hδ₁ hu hv hM ϱ hϱ hdef hdata t ht a
  have hself : |t₀ - t₀| ≤ δ := by rw [sub_self, abs_zero]; exact hδ.le
  have fu (s : ℝ) (a : A) : IsFlat (u s a) := hV.flat _ (hu.mem_u s a)
  have fq (s : ℝ) (a : A) : IsFlat (q s a) := hV.flat _ (hu.mem_q s a)
  have fv (s : ℝ) (a : A) : IsFlat (v s a) := hW.flat _ (hv.mem_u s a)
  have fp (s : ℝ) (a : A) : IsFlat (p s a) := hW.flat _ (hv.mem_q s a)
  have hstart : S.differenceEnergy t₀ (u t₀) (v t₀) ≤ NA * (L * ϱ ^ 2) := by
    refine (Finset.sum_le_sum fun b _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hv₀ (b : A) : FlatSup 0 (v t₀ b) M := fun w hw x ↦ by
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
      exact (hM t₀ hself b x).2.2.1
    have hle : ∀ x, flatSubst (S.mass b) t₀ (v t₀) x * (v t₀ b x - u t₀ b x) ^ 2 ≤ L * ϱ ^ 2 := by
      intro x
      have k₁ := (le_abs_self _).trans (hmass b t₀ ht₀ _ (fv t₀) hv₀ [] le_rfl x)
      have k₂ : (v t₀ b x - u t₀ b x) ^ 2 ≤ ϱ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdata b x) 2
      exact mul_le_mul k₁ k₂ (sq_nonneg _) hL
    refine (integral_mono (integrable_flat (((hS.mass b).isFlat_subst (fv t₀) t₀).continuous.mul
      (((fv t₀ b).sub (fu t₀ b)).continuous.pow 2))) (integrable_const (L * ϱ ^ 2)) hle).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  -- A smaller closed interval.
  set δ' := (|t - t₀| + δ) / 2
  have hδ' : |t - t₀| ≤ δ' := by dsimp only [δ']; linarith only [ht]
  have hδδ : δ' < δ := by dsimp only [δ']; linarith only [ht]
  have hmain := le_of_abs_deriv_le_add (δ := δ') (t₀ := t₀) (t := t) hC (pow_pos hϱ 2)
    (fun s hs ↦ hu.hasDerivAt_difference hS hV hW hv (hs.trans_lt hδδ)) (fun s hs ↦ by
      have hs' : |s - t₀| ≤ δ := hs.trans hδδ.le
      have h₁ := abs_le.mp (hs'.trans hδ₁)
      refine h s ⟨by linarith only [h₁.1, ht₀.1], by linarith only [h₁.2, ht₀.2]⟩ (fu s) (fq s)
        (fv s) (fp s) (fun a x ↦ (hM s hs' a x).1) (fun a x ↦ (hM s hs' a x).2.1)
        (fun a x ↦ (hM s hs' a x).2.2.1) (fun a x ↦ (hM s hs' a x).2.2.2) (fun a ↦ ?_) ϱ hϱ.le
        (hdef s hs')
      exact hv.weak s hs' a _ (W.sub_mem (hv.mem_u s a) (hVW (hu.mem_u s a))))
    (differenceEnergy_nonneg hS) hδ'
  have h₂ : S.differenceEnergy t (u t) (v t) ≤ (1 + NA * L) * Real.exp C * ϱ ^ 2 := by
    have h₃ : Real.exp (C * δ') ≤ Real.exp C :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hC (hδδ.le.trans hδ₁))
    have h₄ : ϱ ^ 2 + S.differenceEnergy t₀ (u t₀) (v t₀) ≤ (1 + NA * L) * ϱ ^ 2 := by
      linarith only [hstart]
    refine hmain.trans ((mul_le_mul h₄ h₃ (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
  have h₅ := sq_difference_le (t := t) hS (fu t) (fv t) a
  have h₆ : flatNorm (fun x ↦ v t a x - u t a x) ^ 2 ≤ (1 + NA * L) * Real.exp C / c * ϱ ^ 2 := by
    refine h₅.trans ((div_le_div_of_nonneg_right h₂ hc.le).trans_eq (by ring))
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) hϱ.le) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h₆

omit [DecidableEq A] in
/-- The defect of a solution tested with trigonometric polynomials. -/
theorem flatNorm_defect_le {N : ℕ} {t : ℝ} {u q : A → FlatPoint → ℝ} {M : ℝ}
    (hr : ∀ a, IsFlat (S.defect t u q a)) (hw : S.IsWeak (flatTrig (4 * (N + 1))) t u q)
    (hM : ∀ a, FlatSup 1 (S.defect t u q a) M) (hM₁ : 1 ≤ M) (a : A) :
    flatNorm (S.defect t u q a) ≤ 2 * M / √(N + 2) := by
  set r := S.defect t u q a
  have hra : IsFlat r := hr a
  have hav := isFlat_average hra (N + 1)
  have h₀ : ∫ x, r x * flatAverage (N + 1) r x ∂flatMeasure = 0 :=
    hw a _ (flatAverage_mem hra (N + 1))
  have h₁ : flatNorm r ^ 2 = -∫ x, r x * (flatAverage (N + 1) r x - r x) ∂flatMeasure := by
    have h₂ : ∫ x, (r x * flatAverage (N + 1) r x - r x * r x) ∂flatMeasure = _ :=
      integral_sub (integrable_flat (hra.mul hav).continuous) (integrable_flat (hra.mul hra).continuous)
    simp only [mul_sub]
    rw [h₂, h₀, sq_flatNorm]
    simp only [pow_two]
    ring
  have h₃ := abs_integral_mul_le_flatNorm hra.continuous (hav.sub hra).continuous
  have h₄ := flatNorm_le_of_abs_le (hav.sub hra).continuous
    (abs_flatAverage_sub_le hra (hM a) hM₁ N)
  have hB : 0 ≤ 2 * M / √((N : ℝ) + 2) := (flatNorm_nonneg _).trans h₄
  rcases (flatNorm_nonneg r).eq_or_lt with h | h
  · rw [← h]
    exact hB
  · refine le_of_mul_le_mul_left ?_ h
    calc
      flatNorm r * flatNorm r = flatNorm r ^ 2 := (pow_two _).symm
      _ ≤ |∫ x, r x * (flatAverage (N + 1) r x - r x) ∂flatMeasure| := by
        rw [h₁]
        exact neg_le_abs _
      _ ≤ _ := h₃.trans (mul_le_mul_of_nonneg_left h₄ h.le)

end FlatSystem

end NLW
