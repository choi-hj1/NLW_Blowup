module

public import NLW.Acoustic.OuterChartDataBounded

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words of chart derivatives and Fréchet jets

Section 4.4, after (4.20): bounds for all words in `ε ∂_s` and the coordinate derivatives are the
same as bounds for the Fréchet derivatives in the rescaled evolution variable `s / ε`.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}

/-- The Fréchet derivative evaluated on a tuple is the word of directional derivatives. -/
theorem iteratedFDeriv_eq_inwardTraceWord (hg : ContDiff ℝ ∞ g) {n : ℕ} (m : Fin n → E) (x : E) :
    iteratedFDeriv ℝ n g x m = inwardTraceWord (List.ofFn m) g x := by
  induction n generalizing x with
  | zero => simp [inwardTraceWord]
  | succ n ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) x :=
      (hg.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n)) x
    have h : (fun y ↦ iteratedFDeriv ℝ n g y (Fin.tail m)) =
        inwardTraceWord (List.ofFn (Fin.tail m)) g := funext fun y ↦ ih (Fin.tail m) y
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ]
    change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n g y (Fin.tail m)) x (m 0) = _
    rw [h]
    rfl

/-- A word is bounded by the Fréchet derivative and the lengths of the directions. -/
theorem abs_outerChartWord_le_iteratedFDeriv {α : Type*} {δ : α → E} (hg : ContDiff ℝ ∞ g)
    (w : List α) {r : ℝ} (hr : ∀ a, ‖δ a‖ ≤ r) (x : E) :
    |outerChartWord δ w g x| ≤ ‖iteratedFDeriv ℝ w.length g x‖ * r ^ w.length := by
  have h := iteratedFDeriv_eq_inwardTraceWord hg (fun i : Fin w.length ↦ δ (w.get i)) x
  have hw : List.ofFn (fun i : Fin w.length ↦ δ (w.get i)) = w.map δ :=
    (List.map_ofFn (f := w.get) (g := δ)).symm.trans (congrArg (List.map δ) (List.ofFn_get w))
  rw [hw] at h
  unfold outerChartWord
  rw [← h, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ w.length g x).le_opNorm _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hr _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {κ : Type*} [Fintype κ]

private theorem expand_words (hg : ContDiff ℝ ∞ g) {b : κ → E} {c : E → κ → ℝ}
    (hb : ∀ v, ∑ k, c v k • b k = v) (hc : ∀ v k, |c v k| ≤ ‖v‖) {x : E} {n : ℕ} {B : ℝ}
    (hB : ∀ w : List κ, w.length = n → |outerChartWord b w g x| ≤ B) :
    ∀ (v : List E) (w : List κ), v.length + w.length = n →
      |inwardTraceWord (v ++ w.map b) g x| ≤
        (Fintype.card κ : ℝ) ^ v.length * (v.map fun e ↦ ‖e‖).prod * B := by
  intro v
  induction v with
  | nil =>
    intro w hw
    simpa [outerChartWord] using hB w (by simpa using hw)
  | cons e v ih =>
    intro w hw
    have hs := contDiff_inwardTraceWord hg (v ++ w.map b)
    have he : inwardTraceWord ((e :: v) ++ w.map b) g x =
        ∑ k, c e k * inwardTraceWord (v ++ (k :: w).map b) g x := by
      change fderiv ℝ (inwardTraceWord (v ++ w.map b) g) x e = _
      conv_lhs => rw [← hb e, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      refine congrArg _ ?_
      have hp := outerChartWord_perm (δ := id) hg
        (List.perm_middle (a := b k) (l₁ := v) (l₂ := w.map b))
      simp only [outerChartWord, List.map_id_fun, id_eq] at hp
      exact (congrFun hp x).symm
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (k : κ) : |c e k * inwardTraceWord (v ++ (k :: w).map b) g x| ≤
        ‖e‖ * ((Fintype.card κ : ℝ) ^ v.length * (v.map fun e ↦ ‖e‖).prod * B) := by
      rw [abs_mul]
      exact mul_le_mul (hc e k) (ih (k :: w) (by simp only [List.length_cons] at hw ⊢; omega))
        (abs_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    exact le_of_eq (by ring)

/-- Bounds for the words in a coordinate system bound the Fréchet derivative. -/
theorem norm_iteratedFDeriv_le_of_words (hg : ContDiff ℝ ∞ g) {b : κ → E} {c : E → κ → ℝ}
    (hb : ∀ v, ∑ k, c v k • b k = v) (hc : ∀ v k, |c v k| ≤ ‖v‖) {x : E} {n : ℕ} {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ w : List κ, w.length = n → |outerChartWord b w g x| ≤ B) :
    ‖iteratedFDeriv ℝ n g x‖ ≤ (Fintype.card κ : ℝ) ^ n * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  have h := expand_words hg hb hc hB (List.ofFn m) [] (by simp)
  rw [iteratedFDeriv_eq_inwardTraceWord hg, Real.norm_eq_abs]
  simp only [List.map_nil, List.append_nil, List.length_ofFn, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply] at h
  refine h.trans (le_of_eq (by ring))

end General

/-- The chart in the variables `s / ε`, slow position and angles. -/
@[expose] def outerRescale (ε : ℝ) (q : ProfilePoint × (ℝ × ℝ)) : OuterChartPoint :=
  (ε * q.1.1, (q.1.2, q.2))

/-- The coordinate vectors in the variables `s / ε`, slow position and angles. -/
@[expose] noncomputable def outerRescaledLetter : Option BootLetter → ProfilePoint × (ℝ × ℝ)
  | none => ((1, 0), 0)
  | some j => ((0, (outerChartDirection j).1), (outerChartDirection j).2)

private noncomputable def rescaleMap (ε : ℝ) : ProfilePoint × (ℝ × ℝ) →L[ℝ] OuterChartPoint :=
  (ε • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))).prod
    (((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))).prod
        (ContinuousLinearMap.snd ℝ ProfilePoint (ℝ × ℝ)))

theorem contDiff_outerRescale (ε : ℝ) : ContDiff ℝ ∞ (outerRescale ε) := (rescaleMap ε).contDiff

/-- Words in the rescaled coordinates are the words in `ε ∂_s` and `∂`. -/
theorem outerChartWord_rescale (ε : ℝ) {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : List (Option BootLetter)) (q : ProfilePoint × (ℝ × ℝ)) :
    outerChartWord outerRescaledLetter w (f ∘ outerRescale ε) q =
      outerChartWord (outerScaledLetter ε) w f (outerRescale ε q) := by
  have h := inwardTraceWord_comp (w.map outerRescaledLetter) (g := outerRescale ε)
    (L := rescaleMap ε) (fun p ↦ (rescaleMap ε).hasFDerivAt) hf
  have hl : (fun a ↦ rescaleMap ε (outerRescaledLetter a)) = outerScaledLetter ε := by
    funext a
    rcases a with _ | j
    · change (ε * 1, ((0 : ℝ × ℝ), (0 : ℝ × ℝ))) = (ε, (0 : InwardTraceParameters))
      rw [mul_one]
      rfl
    · change (ε * 0, ((outerChartDirection j).1, (outerChartDirection j).2)) =
        ((0 : ℝ), outerChartDirection j)
      rw [mul_zero]
  unfold outerChartWord
  rw [h, List.map_map, Function.comp_apply]
  exact congrArg (fun δ ↦ inwardTraceWord (w.map δ) f (outerRescale ε q)) hl

private noncomputable def rescaledCoeff (v : ProfilePoint × (ℝ × ℝ)) : Option BootLetter → ℝ
  | none => v.1.1
  | some (Sum.inl i) => (if i = 0 then v.2.1 else v.2.2) / (2 * Real.pi)
  | some (Sum.inr i) => if i = 0 then v.1.2.1 else v.1.2.2

private theorem rescaledCoeff_sum (v : ProfilePoint × (ℝ × ℝ)) :
    ∑ k, rescaledCoeff v k • outerRescaledLetter k = v := by
  have h : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rcases v with ⟨⟨s, a, b⟩, c, d⟩
  simp [Fintype.sum_option, Fintype.sum_sum_type, rescaledCoeff, outerRescaledLetter,
    outerChartDirection, div_mul_cancel₀ _ h]

private theorem abs_rescaledCoeff_le (v : ProfilePoint × (ℝ × ℝ)) (k : Option BootLetter) :
    |rescaledCoeff v k| ≤ ‖v‖ := by
  have h₁ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h₂ : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have h₃ : ‖v.1.2‖ ≤ ‖v‖ := (norm_snd_le v.1).trans h₁
  have hpi : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hdiv (a : ℝ) (ha : |a| ≤ ‖v‖) : |a / (2 * Real.pi)| ≤ ‖v‖ := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hpi)]
    exact (div_le_self (abs_nonneg a) hpi).trans ha
  rcases k with _ | i | i
  · exact (norm_fst_le v.1).trans h₁
  · fin_cases i
    · exact hdiv _ ((norm_fst_le v.2).trans h₂)
    · exact hdiv _ ((norm_snd_le v.2).trans h₂)
  · fin_cases i
    · exact (norm_fst_le v.1.2).trans h₃
    · exact (norm_snd_le v.1.2).trans h₃

/-- Bounds for the words in `ε ∂_s` and `∂` bound the rescaled Fréchet derivatives. -/
theorem norm_iteratedFDeriv_rescale_le {ε : ℝ} {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    {q : ProfilePoint × (ℝ × ℝ)} {n : ℕ} {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ w : List (Option BootLetter), w.length = n →
      |outerChartWord (outerScaledLetter ε) w f (outerRescale ε q)| ≤ B) :
    ‖iteratedFDeriv ℝ n (f ∘ outerRescale ε) q‖ ≤ 5 ^ n * B := by
  have h := norm_iteratedFDeriv_le_of_words (hf.comp (contDiff_outerRescale ε)) rescaledCoeff_sum
    abs_rescaledCoeff_le hB₀ fun w hw ↦ by
      rw [outerChartWord_rescale ε hf]
      exact hB w hw
  have hcard : (Fintype.card (Option BootLetter) : ℝ) = 5 := by
    simp [Fintype.card_option, Fintype.card_sum]
  rwa [hcard] at h

theorem norm_outerRescaledLetter_le (a : Option BootLetter) : ‖outerRescaledLetter a‖ ≤ 8 := by
  have hpi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_le_four]
  have hpos : 0 ≤ 2 * Real.pi := by positivity
  have h₀ : ‖2 * Real.pi‖ ≤ 8 := by rwa [Real.norm_eq_abs, abs_of_nonneg hpos]
  have h₁ : ‖(1 : ℝ)‖ ≤ 8 := by norm_num
  have h₂ : ‖(0 : ℝ)‖ ≤ 8 := by norm_num
  rcases a with _ | i | i
  · exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h₁, norm_prod_le_iff.mpr ⟨h₂, h₂⟩⟩,
      norm_prod_le_iff.mpr ⟨h₂, h₂⟩⟩
  · fin_cases i
    · exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h₂, norm_prod_le_iff.mpr ⟨h₂, h₂⟩⟩,
        norm_prod_le_iff.mpr ⟨h₀, h₂⟩⟩
    · exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h₂, norm_prod_le_iff.mpr ⟨h₂, h₂⟩⟩,
        norm_prod_le_iff.mpr ⟨h₂, h₀⟩⟩
  · fin_cases i
    · exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h₂, norm_prod_le_iff.mpr ⟨h₁, h₂⟩⟩,
        norm_prod_le_iff.mpr ⟨h₂, h₂⟩⟩
    · exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h₂, norm_prod_le_iff.mpr ⟨h₂, h₁⟩⟩,
        norm_prod_le_iff.mpr ⟨h₂, h₂⟩⟩

end NLW
