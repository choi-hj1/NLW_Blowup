module

public import NLW.Acoustic.OuterChartDataProfile
public import NLW.Acoustic.OuterChartDataBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted derivatives on an angular chart at one point

Section 6.3, (6.9), on the angular charts. A smooth function on the chart is bounded at a point if
its derivatives in `∂ₛ` and in the four coordinate directions, through a fixed order and with the
weights `tau` and `lam`, are at most `B` there.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The weight of a word in the chart letters. -/
@[expose] noncomputable def outerChartRefWeight (lam tau : ℝ) : List (Option BootLetter) → ℝ
  | [] => 1
  | none :: w => tau * outerChartRefWeight lam tau w
  | some _ :: w => lam * outerChartRefWeight lam tau w

theorem outerChartRefWeight_pos {lam tau : ℝ} (hl : 0 < lam) (ht : 0 < tau) (w : List (Option BootLetter)) :
    0 < outerChartRefWeight lam tau w := by
  induction w with
  | nil => exact one_pos
  | cons j w ih => cases j <;> simp only [outerChartRefWeight] <;> positivity

theorem outerChartRefWeight_append (lam tau : ℝ) (v w : List (Option BootLetter)) :
    outerChartRefWeight lam tau (v ++ w) = outerChartRefWeight lam tau v * outerChartRefWeight lam tau w := by
  induction v with
  | nil => simp [outerChartRefWeight]
  | cons j v ih => cases j <;> simp only [List.cons_append, outerChartRefWeight, ih, mul_assoc]

/-- The derivatives of `f` through order `M` at `ζ`, with weights, are at most `B`. -/
structure OuterChartRefBounded (lam tau : ℝ) (M : ℕ) (B : ℝ) (f : OuterChartPoint → ℝ)
    (ζ : OuterChartPoint) : Prop where
  smooth : ContDiff ℝ ∞ f
  word : ∀ u : List (Option BootLetter), u.length ≤ M →
    outerChartRefWeight lam tau u * |outerChartWord (outerScaledLetter 1) u f ζ| ≤ B

namespace OuterChartRefBounded

variable {lam tau B B' : ℝ} {M : ℕ} {f g : OuterChartPoint → ℝ} {ζ : OuterChartPoint}

theorem value (h : OuterChartRefBounded lam tau M B f ζ) : |f ζ| ≤ B := by
  have h₁ := h.word [] (Nat.zero_le _)
  change 1 * |f ζ| ≤ B at h₁
  rwa [one_mul] at h₁

theorem nonneg (h : OuterChartRefBounded lam tau M B f ζ) : 0 ≤ B := (abs_nonneg _).trans h.value

theorem mono (h : OuterChartRefBounded lam tau M B f ζ) (hB : B ≤ B') :
    OuterChartRefBounded lam tau M B' f ζ := ⟨h.smooth, fun u hu ↦ (h.word u hu).trans hB⟩

theorem lower (h : OuterChartRefBounded lam tau M B f ζ) {M' : ℕ} (hM : M' ≤ M) :
    OuterChartRefBounded lam tau M' B f ζ := ⟨h.smooth, fun u hu ↦ h.word u (hu.trans hM)⟩

theorem add (hl : 0 < lam) (ht : 0 < tau) (h : OuterChartRefBounded lam tau M B f ζ)
    (h' : OuterChartRefBounded lam tau M B' g ζ) :
    OuterChartRefBounded lam tau M (B + B') (fun z ↦ f z + g z) ζ := by
  refine ⟨h.smooth.add h'.smooth, fun u hu ↦ ?_⟩
  rw [outerChartWord_add h.smooth h'.smooth]
  have h₁ := mul_le_mul_of_nonneg_left (abs_add_le (outerChartWord (outerScaledLetter 1) u f ζ)
    (outerChartWord (outerScaledLetter 1) u g ζ)) (outerChartRefWeight_pos hl ht u).le
  linarith only [h₁, h.word u hu, h'.word u hu]

theorem const_mul (h : OuterChartRefBounded lam tau M B f ζ) (c : ℝ) :
    OuterChartRefBounded lam tau M (|c| * B) (fun z ↦ c * f z) ζ := by
  refine ⟨contDiff_const.mul h.smooth, fun u hu ↦ ?_⟩
  rw [outerChartWord_const_mul c h.smooth, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.word u hu) (abs_nonneg c)

theorem sum {κ : Type*} (s : Finset κ) {F : κ → OuterChartPoint → ℝ} (hl : 0 < lam) (ht : 0 < tau)
    (h : ∀ k, OuterChartRefBounded lam tau M B (F k) ζ) :
    OuterChartRefBounded lam tau M (s.card * B) (fun z ↦ ∑ k ∈ s, F k z) ζ := by
  refine ⟨ContDiff.sum fun k _ ↦ (h k).smooth, fun u hu ↦ ?_⟩
  rw [outerChartWord_sum s fun k ↦ (h k).smooth]
  have hw := (outerChartRefWeight_pos hl ht u).le
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_card_nsmul s _ B fun k _ ↦ (h k).word u hu).trans_eq (nsmul_eq_mul _ _)

/-- One derivative in a chart letter. -/
theorem letter (h : OuterChartRefBounded lam tau (M + 1) B f ζ) (hl : 0 < lam) (ht : 0 < tau)
    (l : Option BootLetter) : OuterChartRefBounded lam tau M B (fun z ↦
      outerChartRefWeight lam tau [l] * inwardTraceDirectional (outerScaledLetter 1 l) f z) ζ := by
  have hd : ContDiff ℝ ∞ (inwardTraceDirectional (outerScaledLetter 1 l) f) :=
    contDiff_inwardTraceDirectional h.smooth _
  refine ⟨contDiff_const.mul hd, fun u hu ↦ ?_⟩
  have h₁ := h.word (u ++ [l]) (by simpa using hu)
  rw [outerChartRefWeight_append, outerChartWord_append] at h₁
  rw [outerChartWord_const_mul _ hd, abs_mul, abs_of_pos (outerChartRefWeight_pos hl ht [l]), ← mul_assoc]
  exact h₁

theorem time (h : OuterChartRefBounded lam tau (M + 1) B f ζ) (hl : 0 < lam) (ht : 0 < tau) :
    OuterChartRefBounded lam tau M B (fun z ↦ tau * outerChartTime f z) ζ := by
  have h₁ := h.letter hl ht none
  rw [show outerChartRefWeight lam tau [none] = tau from mul_one tau] at h₁
  exact h₁

theorem space (h : OuterChartRefBounded lam tau (M + 1) B f ζ) (hl : 0 < lam) (ht : 0 < tau)
    (j : BootLetter) : OuterChartRefBounded lam tau M B (fun z ↦ lam * outerChartSpace j f z) ζ := by
  have h₁ := h.letter hl ht (some j)
  rw [show outerChartRefWeight lam tau [some j] = lam from mul_one lam] at h₁
  exact h₁

/-- One derivative in a chart direction. -/
theorem dir (h : OuterChartRefBounded lam tau (M + 1) B f ζ) (hl : 0 < lam) (ht : 0 < tau)
    {V : InwardTraceParameters} {C : ℝ} (hV : ∀ j, |outerCoeff V j| ≤ C) :
    OuterChartRefBounded lam tau M (4 * (C * B)) (fun z ↦ lam * outerDir V f z) ζ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hV (Sum.inl 0))
  have h₁ := sum Finset.univ hl ht fun j ↦ ((h.space hl ht j).const_mul (outerCoeff V j)).mono
    (mul_le_mul_of_nonneg_right (hV j) h.nonneg)
  have h₂ : ((Finset.univ : Finset BootLetter).card : ℝ) = 4 := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    norm_num
  rw [h₂] at h₁
  have e : (fun z ↦ lam * outerDir V f z) = fun z ↦ ∑ j, outerCoeff V j * (lam * outerChartSpace j f z) := by
    funext z
    rw [outerDir_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [e]
  exact h₁

end OuterChartRefBounded

end NLW
