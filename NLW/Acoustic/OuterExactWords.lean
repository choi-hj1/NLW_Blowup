module

public import NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalMixedTame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed words of functions on the lifted section: locality and products

Section 6.2. The derivatives are taken in the evolution parameter, the two angles and the three
rotations divided by the radius `J`. A word of derivatives at a point depends only on the function
near the point. For smooth functions the words are linear and obey the product rule. All bounds are
at one point, and no constant depends on `J`.

The results summarized here hold under the hypotheses of `outerExactWord_bilin`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {J : ℝ}

/-- Two functions which agree near a point have the same words there. -/
theorem outerExactWord_congr {F G : ℝ × E → W} {q : ℝ × E} (h : F =ᶠ[𝓝 q] G)
    (w : List MixedLetter) : dampingAmbientWord J F w =ᶠ[𝓝 q] dampingAmbientWord J G w := by
  induction w with
  | nil => exact h
  | cons j w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with z hz
    simp only [dampingAmbientWord, hz]

theorem contDiff_outerExactWord {F : ℝ × E → W} (hF : ContDiff ℝ ∞ F) (w : List MixedLetter) :
    ContDiff ℝ ∞ (dampingAmbientWord J F w) :=
  contDiff_infty.mpr fun n ↦ contDiff_dampingAmbientWord J (k := w.length + n)
    (hF.of_le (by exact_mod_cast le_top)) w le_rfl

/-- Words commute with continuous linear maps. -/
theorem outerExactWord_clm (T : W →L[ℝ] W') {F : ℝ × E → W} (hF : ContDiff ℝ ∞ F)
    (w : List MixedLetter) :
    dampingAmbientWord J (fun q ↦ T (F q)) w = fun q ↦ T (dampingAmbientWord J F w q) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext q
    have hd := ((contDiff_outerExactWord (J := J) hF w).differentiable (by simp) q).hasFDerivAt
    have h := (T.hasFDerivAt.comp q hd).fderiv
    simp only [dampingAmbientWord]
    rw [ih]
    exact congrArg (fun A : ℝ × E →L[ℝ] W' ↦ A (dampingVelocity J j q)) h

theorem outerExactWord_add {F G : ℝ × E → W} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (w : List MixedLetter) : dampingAmbientWord J (fun q ↦ F q + G q) w =
      fun q ↦ dampingAmbientWord J F w q + dampingAmbientWord J G w q := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext q
    simp only [dampingAmbientWord]
    rw [ih, fderiv_fun_add ((contDiff_outerExactWord hF w).differentiable (by simp) q)
      ((contDiff_outerExactWord hG w).differentiable (by simp) q)]
    rfl

theorem outerExactWord_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × E → W}
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (w : List MixedLetter) :
    dampingAmbientWord J (fun q ↦ ∑ i ∈ s, F i q) w =
      fun q ↦ ∑ i ∈ s, dampingAmbientWord J (F i) w q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction w with
    | nil => rfl
    | cons j w ih =>
      funext q
      simp only [dampingAmbientWord, ih, fderiv_fun_const, zero_apply]
  | insert i s hi ih =>
    have hs : ContDiff ℝ ∞ (fun q ↦ ∑ i ∈ s, F i q) :=
      ContDiff.sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hi]
    rw [outerExactWord_add (hF i (Finset.mem_insert_self i s)) hs,
      ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

section Product

variable {W₁ W₂ W₃ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂]
  [NormedSpace ℝ W₂] [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]

private theorem hasFDerivAt_list_sum {ι : Type*} (l : List ι) {f : ι → ℝ × E → W₃}
    {f' : ι → ℝ × E →L[ℝ] W₃} {q : ℝ × E} (h : ∀ i ∈ l, HasFDerivAt (f i) (f' i) q) :
    HasFDerivAt (fun z ↦ (l.map fun i ↦ f i z).sum) (l.map f').sum q := by
  induction l with
  | nil => simpa using hasFDerivAt_const (0 : W₃) q
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun k hk ↦ h k (List.mem_cons_of_mem i hk))

private theorem list_sum_apply {ι : Type*} (l : List ι) (f' : ι → ℝ × E →L[ℝ] W₃) (v : ℝ × E) :
    (l.map f').sum v = (l.map fun i ↦ f' i v).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, add_apply, ih]

/-- The product rule for a word of derivatives of a bilinear expression. -/
theorem outerExactWord_bilin (T : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {u : ℝ × E → W₁} {v : ℝ × E → W₂}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (w : List MixedLetter) :
    dampingAmbientWord J (fun q ↦ T (u q) (v q)) w = fun q ↦ ((graphWordSplits w).map fun p ↦
      T (dampingAmbientWord J u p.1 q) (dampingAmbientWord J v p.2 q)).sum := by
  induction w with
  | nil =>
    funext q
    simp [graphWordSplits, dampingAmbientWord]
  | cons j w ih =>
    funext q
    simp only [dampingAmbientWord]
    rw [ih]
    have hd (p : List MixedLetter × List MixedLetter) := T.hasFDerivAt_of_bilinear
      ((contDiff_outerExactWord (J := J) hu p.1).differentiable (by simp) q).hasFDerivAt
      ((contDiff_outerExactWord (J := J) hv p.2).differentiable (by simp) q).hasFDerivAt
    rw [(hasFDerivAt_list_sum (graphWordSplits w) fun p _ ↦ hd p).fderiv, list_sum_apply]
    simp only [graphWordSplits, List.map_append, List.sum_append, List.map_map]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    simp only [add_apply, Function.comp_apply, dampingAmbientWord]
    exact add_comm _ _

private theorem outerExact_splits_card (w : List MixedLetter) :
    (graphWordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [graphWordSplits, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two]

omit [NormedSpace ℝ W₃] in
private theorem outerExact_norm_sum_le {ι : Type*} (s : List ι) (f : ι → W₃) {K : ℝ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ K) : ‖(s.map f).sum‖ ≤ (s.length : ℝ) * K := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add (h i List.mem_cons_self)
      (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))).trans_eq (by ring))

/-- The words of a bilinear expression at a point are bounded by the words of the two factors
there. -/
theorem norm_outerExactWord_bilin_le (T : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {u : ℝ × E → W₁} {v : ℝ × E → W₂}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) {q : ℝ × E} {M : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (hua : ∀ p : List MixedLetter, p.length ≤ M → ‖dampingAmbientWord J u p q‖ ≤ a)
    (hvb : ∀ p : List MixedLetter, p.length ≤ M → ‖dampingAmbientWord J v p q‖ ≤ b)
    (w : List MixedLetter) (hw : w.length ≤ M) :
    ‖dampingAmbientWord J (fun q ↦ T (u q) (v q)) w q‖ ≤ 2 ^ M * (‖T‖ * (a * b)) := by
  rw [outerExactWord_bilin T hu hv w]
  have hb : 0 ≤ b := (norm_nonneg _).trans (hvb [] (Nat.zero_le _))
  have hlen : ((graphWordSplits w).length : ℝ) ≤ 2 ^ M := by
    rw [outerExact_splits_card w]
    push_cast
    exact pow_le_pow_right₀ one_le_two hw
  refine (outerExact_norm_sum_le (graphWordSplits w) _ (K := ‖T‖ * (a * b)) fun p hp ↦ ?_).trans
    (mul_le_mul_of_nonneg_right hlen (by positivity))
  have h := graphWordSplits_length hp
  have hT : 0 ≤ ‖T‖ := norm_nonneg T
  calc _ ≤ ‖T‖ * ‖dampingAmbientWord J u p.1 q‖ * ‖dampingAmbientWord J v p.2 q‖ := T.le_opNorm₂ _ _
    _ ≤ ‖T‖ * a * b := mul_le_mul (mul_le_mul_of_nonneg_left (hua _ (by omega)) hT)
        (hvb _ (by omega)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Product

end NLW
