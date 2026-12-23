module

public import NLW.Acoustic.OutwardFoliationPeriodic
import all NLW.Acoustic.TimeLineOutwardContJetMul
import all NLW.Acoustic.OutwardFoliationHigher
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of functions of the folded time

Lemma 6.5 and Theorem 3(ii), continuation across the light cone. Derivatives of a function composed
with the folding `t ↦ N sin (t / N)` are bounded, uniformly in `N ≥ 1`, by the derivatives of the
function of at most the same order at the folded point. The folding tends to the identity on bounded
time intervals.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv
local notation "Term" => ℝ × (ℕ × ℕ × ℕ) × List (Fin 4)

/-- A trigonometric monomial in the folded time. -/
private def outwardFoliationTrig (N : ℝ) (e : ℕ × ℕ × ℕ) (t : ℝ) : ℝ :=
  N⁻¹ ^ e.1 * Real.sin (t / N) ^ e.2.1 * Real.cos (t / N) ^ e.2.2

private def outwardFoliationFoldTerm (N : ℝ) (g : ST → ℝ) (x : Term) (z : ST) : ℝ :=
  x.1 * outwardFoliationTrig N x.2.1 z.1 * D x.2.2 g (outwardFoliationFold N z)

private def outwardFoliationFoldStep (i : Fin 4) (x : Term) : List Term :=
  if i = 0 then
    [(x.1 * x.2.1.2.1, (x.2.1.1 + 1, x.2.1.2.1 - 1, x.2.1.2.2 + 1), x.2.2),
      (-(x.1 * x.2.1.2.2), (x.2.1.1 + 1, x.2.1.2.1 + 1, x.2.1.2.2 - 1), x.2.2),
      (x.1, (x.2.1.1, x.2.1.2.1, x.2.1.2.2 + 1), 0 :: x.2.2)]
  else [(x.1, x.2.1, i :: x.2.2)]

private theorem outwardFoliation_hasDerivAt_trig {N : ℝ} (e : ℕ × ℕ × ℕ) (t : ℝ) :
    HasDerivAt (outwardFoliationTrig N e)
      (e.2.1 * outwardFoliationTrig N (e.1 + 1, e.2.1 - 1, e.2.2 + 1) t -
        e.2.2 * outwardFoliationTrig N (e.1 + 1, e.2.1 + 1, e.2.2 - 1) t) t := by
  have h₀ : HasDerivAt (fun t : ℝ ↦ t / N) (1 / N) t := (hasDerivAt_id t).div_const N
  have h₁ : HasDerivAt (fun t : ℝ ↦ Real.sin (t / N) ^ e.2.1) _ t := (h₀.sin).pow e.2.1
  have h₂ : HasDerivAt (fun t : ℝ ↦ Real.cos (t / N) ^ e.2.2) _ t := (h₀.cos).pow e.2.2
  have h : HasDerivAt (fun t : ℝ ↦ N⁻¹ ^ e.1 * Real.sin (t / N) ^ e.2.1 *
    Real.cos (t / N) ^ e.2.2) _ t := (h₁.const_mul (N⁻¹ ^ e.1)).mul h₂
  refine h.congr_deriv ?_
  simp only [outwardFoliationTrig, one_div, pow_succ]
  ring

private theorem outwardFoliation_hasFDerivAt_fold {N : ℝ} (hN : N ≠ 0) (z : ST) :
    HasFDerivAt (outwardFoliationFold N)
      ((Real.cos (z.1 / N) • ContinuousLinearMap.fst ℝ ℝ Space).prod
        (ContinuousLinearMap.snd ℝ ℝ Space)) z := by
  have h₀ : HasDerivAt (fun t : ℝ ↦ N * Real.sin (t / N)) (Real.cos (z.1 / N)) z.1 := by
    have h : HasDerivAt (fun t : ℝ ↦ t / N) (1 / N) z.1 := (hasDerivAt_id _).div_const N
    refine (h.sin.const_mul N).congr_deriv ?_
    field_simp
  exact (h₀.comp_hasFDerivAt z hasFDerivAt_fst).prodMk hasFDerivAt_snd

private theorem outwardFoliation_partial_term {N : ℝ} (hN : N ≠ 0) {g : ST → ℝ}
    (hg : ContDiff ℝ ∞ g) (i : Fin 4) (x : Term) (z : ST) :
    DifferentiableAt ℝ (outwardFoliationFoldTerm N g x) z ∧
    ∂ i (outwardFoliationFoldTerm N g x) z =
      ((outwardFoliationFoldStep i x).map fun y ↦ outwardFoliationFoldTerm N g y z).sum := by
  have hword : ContDiff ℝ (1 : ℕ) (D x.2.2 g) := contDiff_outwardFoliation_word x.2.2
    (hg.of_le (by exact_mod_cast le_top))
  have hfst : HasFDerivAt (Prod.fst : ST → ℝ) (ContinuousLinearMap.fst ℝ ℝ Space) z :=
    hasFDerivAt_fst
  have h₁ : HasFDerivAt (fun z : ST ↦ x.1 * outwardFoliationTrig N x.2.1 z.1) _ z :=
    ((outwardFoliation_hasDerivAt_trig (N := N) x.2.1 z.1).const_mul x.1).comp_hasFDerivAt z hfst
  have h₂ : HasFDerivAt (fun z : ST ↦ D x.2.2 g (outwardFoliationFold N z)) _ z :=
    ((hword.differentiable (by simp) (outwardFoliationFold N z)).hasFDerivAt).comp z
      (outwardFoliation_hasFDerivAt_fold hN z)
  have h : HasFDerivAt (outwardFoliationFoldTerm N g x) _ z := h₁.mul h₂
  refine ⟨h.differentiableAt, ?_⟩
  rw [spacetimeBasisPartial, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hv : ((Real.cos (z.1 / N) * (spacetimeBasisDirection 0).1,
        (spacetimeBasisDirection 0).2) : ST) =
        Real.cos (z.1 / N) • spacetimeBasisDirection 0 := by
      simp [spacetimeBasisDirection_zero]
    rw [hv, map_smul, smul_eq_mul, outwardFoliationFoldStep, ite_eq_left rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, outwardFoliationFoldTerm,
      outwardFoliation_word_cons, spacetimeBasisDirection_zero, spacetimeBasisPartial]
    simp only [outwardFoliationTrig, pow_succ]
    ring
  · have hv : ((Real.cos (z.1 / N) * (spacetimeBasisDirection j.succ).1,
        (spacetimeBasisDirection j.succ).2) : ST) = spacetimeBasisDirection j.succ := by
      simp [spacetimeBasisDirection_succ]
    have hf : (spacetimeBasisDirection j.succ).1 = 0 := by simp [spacetimeBasisDirection_succ]
    rw [hv, hf, outwardFoliationFoldStep, ite_eq_right (Fin.succ_ne_zero j)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, outwardFoliationFoldTerm,
      outwardFoliation_word_cons, spacetimeBasisPartial]
    ring

private theorem exists_outwardFoliation_fold_terms (v : List (Fin 4)) :
    ∃ T : List Term, (∀ x ∈ T, x.2.2.length ≤ v.length) ∧
      ∀ N : ℝ, N ≠ 0 → ∀ g : ST → ℝ, ContDiff ℝ ∞ g →
        D v (fun z ↦ g (outwardFoliationFold N z)) =
          fun z ↦ (T.map fun x ↦ outwardFoliationFoldTerm N g x z).sum := by
  induction v with
  | nil =>
    refine ⟨[(1, (0, 0, 0), [])], by simp, fun N _ g _ ↦ ?_⟩
    funext z
    simp [outwardFoliationFoldTerm, outwardFoliationTrig, outwardFoliation_word_nil]
  | cons i v ih =>
    obtain ⟨T, hT, h⟩ := ih
    refine ⟨T.flatMap (outwardFoliationFoldStep i), fun x hx ↦ ?_, fun N hN g hg ↦ ?_⟩
    · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      have hlen := hT y hy
      unfold outwardFoliationFoldStep at hxy
      split at hxy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
        rcases hxy with rfl | rfl | rfl <;> simp only [List.length_cons] <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
        subst hxy
        simp only [List.length_cons]
        omega
    · rw [outwardFoliation_word_cons, h N hN g hg]
      funext z
      rw [(outwardFoliation_partial_listSum i T
        (F := fun x z ↦ outwardFoliationFoldTerm N g x z) (z := z)
          fun x _ ↦ (outwardFoliation_partial_term hN hg i x z).1).2]
      clear hT h
      induction T with
      | nil => rfl
      | cons x T ih =>
        rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
          ih, (outwardFoliation_partial_term hN hg i x z).2]

/-- Uniform bound of the derivatives of a function of the folded time. -/
theorem exists_outwardFoliation_fold_bound (v : List (Fin 4)) :
    ∃ K ≥ (0 : ℝ), ∀ N : ℝ, 1 ≤ N → ∀ g : ST → ℝ, ContDiff ℝ ∞ g → ∀ z : ST,
      |D v (fun z ↦ g (outwardFoliationFold N z)) z| ≤
        K * ∑ w ∈ outwardFoliationWords v.length, |D w g (outwardFoliationFold N z)| := by
  obtain ⟨T, hT, h⟩ := exists_outwardFoliation_fold_terms v
  refine ⟨(T.map fun x ↦ |x.1|).sum, List.sum_nonneg fun x hx ↦ ?_, fun N hN g hg z ↦ ?_⟩
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  rw [h N hN0.ne' g hg]
  set S := ∑ w ∈ outwardFoliationWords v.length, |D w g (outwardFoliationFold N z)| with hS
  have hterm (x) (hx : x ∈ T) : |outwardFoliationFoldTerm N g x z| ≤ |x.1| * S := by
    have h₁ : |outwardFoliationTrig N x.2.1 z.1| ≤ 1 := by
      rw [outwardFoliationTrig, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
      have e₁ : |N⁻¹| ^ x.2.1.1 ≤ 1 := pow_le_one₀ (abs_nonneg _)
        (by rw [abs_of_pos (inv_pos.mpr hN0)]; exact inv_le_one_of_one_le₀ hN)
      have e₂ : |Real.sin (z.1 / N)| ^ x.2.1.2.1 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have e₃ : |Real.cos (z.1 / N)| ^ x.2.1.2.2 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (mul_le_of_le_one_left (by positivity)
        ((mul_le_of_le_one_left (by positivity) e₁).trans e₂)).trans e₃
    have h₂ : |D x.2.2 g (outwardFoliationFold N z)| ≤ S :=
      Finset.single_le_sum (f := fun w ↦ |D w g (outwardFoliationFold N z)|)
        (fun _ _ ↦ abs_nonneg _) (mem_outwardFoliationWords.mpr (hT x hx))
    rw [outwardFoliationFoldTerm, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) h₁) h₂ (abs_nonneg _) (abs_nonneg _)
  clear hT h
  induction T with
  | nil => simp
  | cons x T ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hterm x List.mem_cons_self)
      (ih fun y hy ↦ hterm y (List.mem_cons_of_mem _ hy)))

/-- The folding is close to the identity on bounded time intervals. -/
theorem abs_outwardFoliationFold_sub_le {N t : ℝ} (hN : 0 < N) (ht : |t| ≤ N) :
    |N * Real.sin (t / N) - t| ≤ t ^ 2 / N := by
  have key (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |Real.sin x - x| ≤ x ^ 2 := by
    rcases hx0.eq_or_lt with rfl | hx
    · simp
    have h₁ := Real.sin_lt hx
    have h₂ := Real.sin_gt_sub_cube hx
    have h₃ : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx1 (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0]
  have key' (x : ℝ) (hx : |x| ≤ 1) : |Real.sin x - x| ≤ x ^ 2 := by
    rcases le_total 0 x with h | h
    · exact key x h ((le_abs_self x).trans hx)
    · have := key (-x) (by linarith) ((neg_le_abs x).trans hx)
      rw [Real.sin_neg, neg_sub_neg, abs_sub_comm, neg_sq] at this
      exact this
  have hx : |t / N| ≤ 1 := by
    rw [abs_div, abs_of_pos hN]
    exact (div_le_one hN).mpr ht
  have h := key' (t / N) hx
  have he : N * Real.sin (t / N) - t = N * (Real.sin (t / N) - t / N) := by
    field_simp
  rw [he, abs_mul, abs_of_pos hN]
  calc N * |Real.sin (t / N) - t / N| ≤ N * (t / N) ^ 2 := mul_le_mul_of_nonneg_left h hN.le
    _ = t ^ 2 / N := by field_simp

/-- A function with bounded time derivative changes little under folding. -/
theorem abs_comp_outwardFoliationFold_sub_le {N B : ℝ} (hN : 0 < N) {g : ST → ℝ}
    (hg : ContDiff ℝ 1 g) {z : ST} (hB : ∀ t : ℝ, |∂ 0 g (t, z.2)| ≤ B) (hz : |z.1| ≤ N) :
    |g (outwardFoliationFold N z) - g z| ≤ B * (z.1 ^ 2 / N) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ g (t, z.2)) (∂ 0 g (t, z.2)) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ ((t, z.2) : ST)) ((1, 0) : ST) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z.2)
    have h := (hg.differentiable (by simp) (t, z.2)).hasFDerivAt.comp_hasDerivAt t h₁
    rw [spacetimeBasisPartial, spacetimeBasisDirection_zero]
    exact h
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ g (t, z.2)) (C := B) (fun t _ ↦ (hd t).hasDerivWithinAt)
    (fun t _ ↦ hB t) (mem_univ z.1) (mem_univ (N * Real.sin (z.1 / N)))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hB 0)))
  exact abs_outwardFoliationFold_sub_le hN hz

theorem tendsto_outwardFoliationFold (z : ST) :
    Tendsto (fun N ↦ outwardFoliationFold N z) atTop (𝓝 z) := by
  have h : Tendsto (fun N : ℝ ↦ N * Real.sin (z.1 / N)) atTop (𝓝 z.1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun N : ℝ ↦ z.1 ^ 2 / N) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop |z.1|] with N hN hz
    exact abs_outwardFoliationFold_sub_le hN hz
  exact h.prodMk_nhds tendsto_const_nhds

end NLW
