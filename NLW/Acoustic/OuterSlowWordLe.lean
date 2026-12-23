module

public import NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds of all words through a finite order at one point

Section 6.3, for the proof of (6.9). The property that a smooth function has all words of
derivatives through the order `M` at most `a` at a point, and its behavior under sums, products,
linear maps and coordinates.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter

/-- The function `u` is smooth and its words through order `M` are at most `a` at the point `e`. -/
structure OuterSlowWordLe {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (J : ℝ) (M : ℕ)
    (e : ℝ × E) (a : ℝ) (u : ℝ × E → W) : Prop where
  smooth : ContDiff ℝ ∞ u
  word_le : ∀ w : List MixedLetter, w.length ≤ M → ‖dampingAmbientWord J u w e‖ ≤ a

namespace OuterSlowWordLe

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {J a b : ℝ} {M : ℕ} {e : ℝ × E}

theorem nonneg {u : ℝ × E → W} (h : OuterSlowWordLe J M e a u) : 0 ≤ a :=
  (norm_nonneg _).trans (h.word_le [] (Nat.zero_le _))

theorem mono {u : ℝ × E → W} (h : OuterSlowWordLe J M e a u) (hab : a ≤ b) :
    OuterSlowWordLe J M e b u :=
  ⟨h.smooth, fun w hw ↦ (h.word_le w hw).trans hab⟩

theorem congr {u v : ℝ × E → W} (h : OuterSlowWordLe J M e a u) (huv : ∀ z, v z = u z) :
    OuterSlowWordLe J M e a v := by
  rwa [funext huv]

theorem const (c : W) (hc : ‖c‖ ≤ a) : OuterSlowWordLe J M e a (fun _ ↦ c) := by
  refine ⟨contDiff_const, fun w _ ↦ ?_⟩
  have h (w : List MixedLetter) : dampingAmbientWord J (fun _ : ℝ × E ↦ c) w = (fun _ ↦ c) ∨
      dampingAmbientWord J (fun _ : ℝ × E ↦ c) w = fun _ ↦ 0 := by
    induction w with
    | nil => exact Or.inl rfl
    | cons j w ih =>
      refine Or.inr (funext fun z ↦ ?_)
      rcases ih with ih | ih <;> simp only [dampingAmbientWord, ih] <;> simp
  rcases h w with h | h
  · rwa [h]
  · rw [h, norm_zero]
    exact (norm_nonneg c).trans hc

theorem zero (ha : 0 ≤ a) : OuterSlowWordLe J M e a (fun _ ↦ (0 : W)) :=
  const 0 (norm_zero.le.trans ha)

theorem clm (T : W →L[ℝ] W') {u : ℝ × E → W} (h : OuterSlowWordLe J M e a u) :
    OuterSlowWordLe J M e (‖T‖ * a) (fun z ↦ T (u z)) := by
  refine ⟨T.contDiff.comp h.smooth, fun w hw ↦ ?_⟩
  rw [congrFun (outerExactWord_clm T h.smooth w) e]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.word_le w hw) (norm_nonneg _))

theorem add {u v : ℝ × E → W} (hu : OuterSlowWordLe J M e a u) (hv : OuterSlowWordLe J M e b v) :
    OuterSlowWordLe J M e (a + b) (fun z ↦ u z + v z) := by
  refine ⟨hu.smooth.add hv.smooth, fun w hw ↦ ?_⟩
  rw [congrFun (outerExactWord_add hu.smooth hv.smooth w) e]
  exact (norm_add_le _ _).trans (add_le_add (hu.word_le w hw) (hv.word_le w hw))

theorem const_mul (c : ℝ) {u : ℝ × E → ℝ} (h : OuterSlowWordLe J M e a u) :
    OuterSlowWordLe J M e (|c| * a) (fun z ↦ c * u z) := by
  refine ⟨contDiff_const.mul h.smooth, fun w hw ↦ ?_⟩
  have h₁ := congrFun (outerExactWord_clm (J := J) (c • ContinuousLinearMap.id ℝ ℝ) h.smooth w) e
  have h₂ : dampingAmbientWord J (fun z ↦ c * u z) w e = c * dampingAmbientWord J u w e := h₁
  rw [h₂, norm_mul, Real.norm_eq_abs c]
  exact mul_le_mul_of_nonneg_left (h.word_le w hw) (abs_nonneg c)

theorem neg {u : ℝ × E → ℝ} (h : OuterSlowWordLe J M e a u) :
    OuterSlowWordLe J M e a (fun z ↦ -u z) :=
  ((h.const_mul (-1)).mono (by rw [abs_neg, abs_one, one_mul])).congr fun z ↦ (neg_one_mul _).symm

theorem sub {u v : ℝ × E → ℝ} (hu : OuterSlowWordLe J M e a u) (hv : OuterSlowWordLe J M e b v) :
    OuterSlowWordLe J M e (a + b) (fun z ↦ u z - v z) :=
  (hu.add hv.neg).congr fun _ ↦ sub_eq_add_neg _ _

theorem sum {ι : Type} [Fintype ι] {u : ι → ℝ × E → W}
    (h : ∀ i, OuterSlowWordLe J M e a (u i)) :
    OuterSlowWordLe J M e (Fintype.card ι * a) (fun z ↦ ∑ i, u i z) := by
  refine ⟨ContDiff.sum fun i _ ↦ (h i).smooth, fun w hw ↦ ?_⟩
  rw [outerExactWord_sum _ (fun i _ ↦ (h i).smooth) w]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (h i).word_le w hw).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem mul {u v : ℝ × E → ℝ} (hu : OuterSlowWordLe J M e a u) (hv : OuterSlowWordLe J M e b v) :
    OuterSlowWordLe J M e (2 ^ M * (a * b)) (fun z ↦ u z * v z) := by
  refine ⟨hu.smooth.mul hv.smooth, fun w hw ↦ ?_⟩
  refine (norm_outerExactWord_bilin_le (ContinuousLinearMap.mul ℝ ℝ) hu.smooth hv.smooth hu.nonneg
    hu.word_le hv.word_le w hw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_of_le_one_left (mul_nonneg hu.nonneg hv.nonneg)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

theorem prodMk {u : ℝ × E → W} {v : ℝ × E → W'} (hu : OuterSlowWordLe J M e a u)
    (hv : OuterSlowWordLe J M e a v) : OuterSlowWordLe J M e a (fun z ↦ (u z, v z)) := by
  refine ⟨hu.smooth.prodMk hv.smooth, fun w hw ↦ ?_⟩
  have h₁ := congrFun (outerExactWord_clm (J := J) (ContinuousLinearMap.fst ℝ W W')
    (hu.smooth.prodMk hv.smooth) w) e
  have h₂ := congrFun (outerExactWord_clm (J := J) (ContinuousLinearMap.snd ℝ W W')
    (hu.smooth.prodMk hv.smooth) w) e
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · exact (congrArg norm h₁).symm.le.trans (hu.word_le w hw)
  · exact (congrArg norm h₂).symm.le.trans (hv.word_le w hw)

theorem pi {ι : Type} [Fintype ι] {u : ℝ × E → ι → W}
    (h : ∀ i, OuterSlowWordLe J M e a (fun z ↦ u z i)) (ha : 0 ≤ a) : OuterSlowWordLe J M e a u := by
  have hu : ContDiff ℝ ∞ u := contDiff_pi.mpr fun i ↦ (h i).smooth
  refine ⟨hu, fun w hw ↦ (pi_norm_le_iff_of_nonneg ha).mpr fun i ↦ ?_⟩
  have h₁ := congrFun (outerExactWord_clm (J := J)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ W) i) hu w) e
  exact (congrArg norm h₁).symm.le.trans ((h i).word_le w hw)

/-- The words of a derivative are words. -/
theorem word {u : ℝ × E → W} (hu : ContDiff ℝ ∞ u) (v : List MixedLetter)
    (h : ∀ w : List MixedLetter, w.length ≤ M → ‖dampingAmbientWord J u (w ++ v) e‖ ≤ a) :
    OuterSlowWordLe J M e a (dampingAmbientWord J u v) := by
  have happ (w : List MixedLetter) :
      dampingAmbientWord J u (w ++ v) = dampingAmbientWord J (dampingAmbientWord J u v) w := by
    induction w with
    | nil => rfl
    | cons j w ih => simp only [List.cons_append, dampingAmbientWord, ih]
  exact ⟨contDiff_outerExactWord hu v, fun w hw ↦ by rw [← happ]; exact h w hw⟩

end OuterSlowWordLe

end NLW
