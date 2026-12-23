module

public import NLW.Acoustic.OuterSlowShift
public import NLW.Acoustic.OuterSlowMixedWord
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the slow velocity along an almost affine graph

(6.9) (Section 6.3) on the slow disks, which follow from Lemma 4.7 and `s ≥ ε² R₀`. The mixed
derivatives `C₀ ε² / s ^ j` of the slow velocity, with the rotations divided by `J = ε J'`, give the
weighted bounds of its words at times `s ≥ ε²`. This file proves these bounds for a function of the
time and the sphere. The transfer to an almost affine graph is in `OuterSlowEntryWords`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "Word" => List (Fin 3 × Fin 3)
local notation "ω" => mixedWordWeight

/-- The mixed derivatives of a function `v` of the time and the sphere at `(s, y)`, with
rotations divided by `J`: every derivative of order between `1` and `n` with `j` time
derivatives is at most `C₀ ε² / s ^ j`, as in `OuterSlowBounds.mixed_le`. -/
@[expose] def OuterSlowMixedAt (ε C₀ J : ℝ) (n : ℕ) (v : ℝ × Space → ℝ) (s : ℝ) (y : UnitSphere) :
    Prop :=
  ∀ j (w : Word), 0 < j + w.length → j + w.length ≤ n →
    |iteratedDeriv j (fun t ↦ scaledSphereWord J w (fun z ↦ v (t, (z : Space))) y) s| ≤
      C₀ * ε ^ 2 / s ^ j

/-- Weighted words of a function `v` of the time and the sphere at `(s, y)`, in the letters (6.8):
all words of order between `1` and `n` are at most `C₀ ε ^ (9 / 4)`, with the weights `ε ^ (1 / 2)`
and `ε ^ (9 / 4)`. -/
@[expose] noncomputable def OuterSlowWordsAt (ε C₀ J : ℝ) (n : ℕ) (v : ℝ × Space → ℝ) (s : ℝ)
    (y : UnitSphere) : Prop :=
  ∀ (θ : ℝ × ℝ) (w : List MixedLetter), 0 < w.length → w.length ≤ n →
    ω (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) w *
      |dampingAmbientWord J (fun z : ℝ × E ↦ v (z.1, z.2.2)) w (s, (θ, (y : Space)))| ≤
        C₀ * ε ^ (9 / 4 : ℝ)

private theorem word_scale {ε : ℝ} (hε : ε ≠ 0) (J : ℝ) (w : Word) (u : UnitSphere → ℝ)
    (y : UnitSphere) :
    scaledSphereWord J w u y = ε ^ w.length * scaledSphereWord (ε * J) w u y := by
  induction w generalizing y with
  | nil => simp [scaledSphereWord]
  | cons ij w ih =>
    have hc (c : ℝ) (f : UnitSphere → ℝ) :
        sphereAngularDerivative ij.1 ij.2 (fun y ↦ c * f y) y =
          c * sphereAngularDerivative ij.1 ij.2 f y := by
      unfold sphereAngularDerivative
      split_ifs
      · exact deriv_const_mul_field c
      · rw [mul_zero]
    simp only [scaledSphereWord, List.length_cons]
    rw [funext ih, hc, mul_inv, pow_succ]
    field_simp

variable {ε C₀ J s : ℝ} {n : ℕ} {v : ℝ × Space → ℝ} {y : UnitSphere}

/-- The mixed bounds of Lemma 4.7, with rotations divided by `ε J`, give the weighted word bounds at
every time `s ≥ ε ^ 2`, for `0 < ε ≤ 1`. -/
theorem OuterSlowMixedAt.wordsAt (h : OuterSlowMixedAt ε C₀ (ε * J) n v s y)
    (hv : ContDiff ℝ ∞ v) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC₀ : 0 ≤ C₀) (hs : ε ^ 2 ≤ s) :
    OuterSlowWordsAt ε C₀ J n v s y := by
  intro θ w hw₀ hw
  have hτ : 0 < ε ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  rcases outerSlowWord_eq (J := J) hv w with h₀ | ⟨m, r, h₁, h₂, h₃⟩
  · rw [h₀, abs_zero, mul_zero]
    positivity
  have hlen : (outerSlowRotationPlanes r).length = r.length := List.length_map _
  rw [h₂, h₃]
  have hsc : (fun t ↦ scaledSphereWord J (outerSlowRotationPlanes r)
      (fun x ↦ v (t, (x : Space))) y) = fun t ↦ ε ^ r.length *
        scaledSphereWord (ε * J) (outerSlowRotationPlanes r) (fun x ↦ v (t, (x : Space))) y := by
    funext t
    rw [word_scale hε.ne' J, hlen]
  rw [hsc, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity)]
  have hb := h m (outerSlowRotationPlanes r) (by rw [hlen]; omega) (by rw [hlen]; omega)
  have hsm : C₀ * ε ^ 2 / s ^ m ≤ C₀ * ε ^ 2 / (ε ^ 2) ^ m :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (sq_nonneg ε) hs m)
  have hcast : (1 : ℝ) ≤ m + r.length := by exact_mod_cast (by omega : 1 ≤ m + r.length)
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr₀ : (0 : ℝ) ≤ r.length := Nat.cast_nonneg _
  have hpow : (ε ^ (9 / 4 : ℝ)) ^ m * (ε ^ (1 / 2 : ℝ)) ^ r.length *
      (ε ^ r.length * (ε ^ 2 / (ε ^ 2) ^ m)) =
        ε ^ (9 / 4 * m + 1 / 2 * r.length + (r.length + (2 - 2 * m)) : ℝ) := by
    rw [Real.rpow_add hε, Real.rpow_add hε, Real.rpow_add hε, Real.rpow_sub hε, Real.rpow_mul hε.le,
      Real.rpow_mul hε.le, Real.rpow_mul hε.le]
    simp only [Real.rpow_natCast, Real.rpow_two]
  calc _ ≤ (ε ^ (9 / 4 : ℝ)) ^ m * (ε ^ (1 / 2 : ℝ)) ^ r.length *
        (ε ^ r.length * (C₀ * ε ^ 2 / (ε ^ 2) ^ m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (hb.trans hsm) (by positivity)
    _ = C₀ * ((ε ^ (9 / 4 : ℝ)) ^ m * (ε ^ (1 / 2 : ℝ)) ^ r.length *
        (ε ^ r.length * (ε ^ 2 / (ε ^ 2) ^ m))) := by ring
    _ ≤ _ := by
        rw [hpow]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε₁ ?_) hC₀
        linarith only [hcast, hm₀, hr₀]

/-- Unweighted words of positive order. -/
theorem OuterSlowWordsAt.word_le (h : OuterSlowWordsAt ε C₀ J n v s y)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC₀ : 0 ≤ C₀) (θ : ℝ × ℝ)
    {w : List MixedLetter} (hw₀ : 0 < w.length) (hw : w.length ≤ n) :
    |dampingAmbientWord J (fun z : ℝ × E ↦ v (z.1, z.2.2)) w (s, (θ, (y : Space)))| ≤
      C₀ * (ε ^ (3 * n))⁻¹ := by
  have h₁ := h θ w hw₀ hw
  have h₂ : ε ^ (3 * n) ≤ ω (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) w := by
    have h₃ := pow_le_mixedWordWeight (lam := ε ^ (1 / 2 : ℝ)) (tau := ε ^ (9 / 4 : ℝ))
      (s := ε ^ 3) (by positivity) (pow_le_one₀ hε.le hε₁) ?_ ?_ w hw
    · rwa [← pow_mul] at h₃
    all_goals
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have h₄ : ε ^ (9 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hε _), mul_comm]
  exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans
    (h₁.trans (mul_le_of_le_one_right hC₀ h₄))

end NLW
