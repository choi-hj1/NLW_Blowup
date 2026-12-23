module

public import NLW.Acoustic.OuterSlowWeight
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words along a graph which is close to a shift of the time

Section 6.3, (6.9) on the slow disks, where the change in the derivative rule on the graph is
negligible to every order. If the time is replaced by `t + δ` and `δ` is small with its words, the
words of a function change by at most a multiple of this size and of the bound of its words, with
one more time derivative.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter

variable {J : ℝ}

/-- The shift of the time by `δ`. -/
@[expose] def outerSlowShift (δ : ℝ × E → ℝ) (z : ℝ × E) : ℝ × E := (z.1 + δ z, z.2)

theorem contDiff_outerSlowShift {δ : ℝ × E → ℝ} (hδ : ContDiff ℝ ∞ δ) :
    ContDiff ℝ ∞ (outerSlowShift δ) := (contDiff_fst.add hδ).prodMk contDiff_snd

/-- One letter of a function along the shifted graph. -/
private theorem letter_shift {G δ : ℝ × E → ℝ} (hG : ContDiff ℝ ∞ G) (hδ : ContDiff ℝ ∞ δ)
    (j : MixedLetter) : dampingAmbientWord J (fun z ↦ G (outerSlowShift δ z)) [j] =
      fun z ↦ dampingAmbientWord J G [j] (outerSlowShift δ z) +
        dampingAmbientWord J δ [j] z * dampingAmbientWord J G [none] (outerSlowShift δ z) := by
  funext z
  have h₁ : HasFDerivAt (outerSlowShift δ) ((ContinuousLinearMap.fst ℝ ℝ E + fderiv ℝ δ z).prod
      (ContinuousLinearMap.snd ℝ ℝ E)) z :=
    (hasFDerivAt_fst.add ((hδ.differentiable (by simp) z).hasFDerivAt)).prodMk hasFDerivAt_snd
  have h₂ := ((hG.differentiable (by simp) (outerSlowShift δ z)).hasFDerivAt.comp z h₁).fderiv
  refine (congrFun (congrArg DFunLike.coe h₂) (dampingVelocity J j z)).trans ?_
  have hv : dampingVelocity J j (outerSlowShift δ z) = dampingVelocity J j z := by
    cases j <;> rfl
  change fderiv ℝ G (outerSlowShift δ z) ((dampingVelocity J j z).1 +
    fderiv ℝ δ z (dampingVelocity J j z), (dampingVelocity J j z).2) =
      fderiv ℝ G (outerSlowShift δ z) (dampingVelocity J j (outerSlowShift δ z)) +
        fderiv ℝ δ z (dampingVelocity J j z) * fderiv ℝ G (outerSlowShift δ z) (1, 0)
  rw [hv, ← smul_eq_mul, ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp
  · simp

private theorem weight_one (w : List MixedLetter) : mixedWordWeight 1 1 w = 1 := by
  induction w with
  | nil => rfl
  | cons j w ih => cases j <;> simp only [mixedWordWeight, ih, one_mul]

private theorem word_append (F : ℝ × E → ℝ) (v w : List MixedLetter) :
    dampingAmbientWord J F (v ++ w) = dampingAmbientWord J (dampingAmbientWord J F w) v := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    funext z
    simp only [List.cons_append, dampingAmbientWord, ih]

/-- Words along the shifted graph. Let the words of `G` through order `n + 1` at the shifted point
be at most `B`, and those of `δ` through order `n` at `q` at most `η ≤ 1`. Then the words of `G` along
the shifted graph differ from those of `G` at the shifted point by at most `C B η`, with `C`
depending only on `n`. -/
theorem exists_outerSlowWord_shift_sub (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {J : ℝ} {G δ : ℝ × E → ℝ}
    {q : ℝ × E} {B η : ℝ}, ContDiff ℝ ∞ G → ContDiff ℝ ∞ δ → η ≤ 1 →
    (∀ w, w.length ≤ n + 1 → |dampingAmbientWord J G w (outerSlowShift δ q)| ≤ B) →
    (∀ w, w.length ≤ n → |dampingAmbientWord J δ w q| ≤ η) → ∀ w, w.length ≤ n →
    |dampingAmbientWord J (fun z ↦ G (outerSlowShift δ z)) w q -
      dampingAmbientWord J G w (outerSlowShift δ q)| ≤ C * (B * η) := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun {J G δ q B η} _ _ _ hG hδ w hw ↦ ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    have hB : 0 ≤ B := (abs_nonneg _).trans (hG [] (Nat.zero_le _))
    have hη : 0 ≤ η := (abs_nonneg _).trans (hδ [] (Nat.zero_le _))
    simp only [dampingAmbientWord, sub_self, abs_zero]
    positivity
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    have hC₀ := zero_le_one.trans hC
    refine ⟨C + 2 ^ n * (1 + C), by linarith only [hC, show 0 ≤ 2 ^ n * (1 + C) by positivity], ?_⟩
    intro J G δ q B η hG hδ hη₁ hGw hδw w hw
    have hB : 0 ≤ B := (abs_nonneg _).trans (hGw [] (Nat.zero_le _))
    have hη : 0 ≤ η := (abs_nonneg _).trans (hδw [] (Nat.zero_le _))
    have hBη : 0 ≤ B * η := mul_nonneg hB hη
    rcases List.eq_nil_or_concat w with rfl | ⟨v, j, rfl⟩
    · simp only [dampingAmbientWord, sub_self, abs_zero]
      positivity
    have hv : v.length ≤ n := by
      simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hw
      omega
    have hS := contDiff_outerSlowShift hδ
    -- One letter of `G` is again a function with bounded words.
    have hstep (i : MixedLetter) (u : List MixedLetter) (hu : u.length ≤ n) :
        |dampingAmbientWord J (fun z ↦ dampingAmbientWord J G [i] (outerSlowShift δ z)) u q -
          dampingAmbientWord J G (u ++ [i]) (outerSlowShift δ q)| ≤ C * (B * η) := by
      rw [word_append]
      refine ih (contDiff_outerExactWord hG [i]) hδ hη₁ (fun p hp ↦ ?_)
        (fun p hp ↦ hδw p (hp.trans (Nat.le_succ n))) u hu
      rw [← word_append]
      exact hGw _ (by simp only [List.length_append, List.length_singleton]; omega)
    have hd₁ : ContDiff ℝ ∞ (fun z ↦ dampingAmbientWord J G [j] (outerSlowShift δ z)) :=
      (contDiff_outerExactWord hG [j]).comp hS
    have hd₂ : ContDiff ℝ ∞ (dampingAmbientWord J δ [j]) := contDiff_outerExactWord hδ [j]
    have hd₃ : ContDiff ℝ ∞ (fun z ↦ dampingAmbientWord J G [none] (outerSlowShift δ z)) :=
      (contDiff_outerExactWord hG [none]).comp hS
    rw [List.concat_eq_append, word_append (fun z ↦ G (outerSlowShift δ z)), letter_shift hG hδ,
      congrFun (outerExactWord_add hd₁ (hd₂.mul hd₃) v) q]
    have h₁ := hstep j v hv
    have h₂ : |dampingAmbientWord J (fun z ↦ dampingAmbientWord J δ [j] z *
        dampingAmbientWord J G [none] (outerSlowShift δ z)) v q| ≤ 2 ^ n * (η * ((1 + C) * B)) := by
      have h := outerSlowWord_mul_le (J := J) (u := dampingAmbientWord J δ [j])
        (v := fun z ↦ dampingAmbientWord J G [none] (outerSlowShift δ z)) (q := q)
        (Eventually.of_forall fun z ↦ ⟨hd₂.contDiffAt, hd₃.contDiffAt⟩) one_pos one_pos (M := n)
        (a := η) (b := (1 + C) * B) (fun u hu ↦ ?_) (fun u hu ↦ ?_) v hv
      · rwa [weight_one, one_mul] at h
      · rw [weight_one, one_mul, ← word_append]
        exact hδw _ (by simp only [List.length_append, List.length_singleton]; omega)
      · rw [weight_one, one_mul]
        have h₃ := hstep none u hu
        have h₄ := hGw (u ++ [none])
          (by simp only [List.length_append, List.length_singleton]; omega)
        have h₅ : C * (B * η) ≤ C * B := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hη₁) hC₀
        have h₆ := abs_sub_abs_le_abs_sub (dampingAmbientWord J
          (fun z ↦ dampingAmbientWord J G [none] (outerSlowShift δ z)) u q)
            (dampingAmbientWord J G (u ++ [none]) (outerSlowShift δ q))
        linarith only [h₃, h₄, h₅, h₆]
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring

end NLW
