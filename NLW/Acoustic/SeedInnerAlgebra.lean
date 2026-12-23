module

public import NLW.Acoustic.SeedInnerSlow
public import NLW.Acoustic.BaseFamilyOuterPrefixSource
import NLW.Acoustic.SeedTaperGraphMean
import NLW.Angular.TiltStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words of sums, products and means

Section 4.2. Rules for the words of derivatives in the algebra of the layer: sums, multiples,
products with weights, and angular means. The bound of a product through order `n` has the factor `2
^ n`. -/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ}

/-- The first letter to act is the last one of the word. -/
theorem seedInnerWord_append (F : K → Lift → ℝ) (w v : List MixedLetter) :
    A.seedInnerWord F (w ++ v) = A.seedInnerWord (A.seedInnerWord F v) w := by
  induction w with
  | nil => rfl
  | cons l w ih => exact congrArg (A.seedInnerLetter l) ih

/-- A letter is a multiple of a derivative in a direction which depends on the point. -/
private theorem letter_eq (A : SeedTaperAtlas ι K) (l : MixedLetter) (k : K) (q : Lift) :
    ∃ (c : ℝ) (d : Lift), ∀ F : K → Lift → ℝ, A.seedInnerLetter l F k q = c * seedTaperDir d F k q := by
  rcases l with _ | i | i
  · exact ⟨1, _, fun F ↦ (one_mul _).symm⟩
  · exact ⟨2 * Real.pi, _, fun F ↦ rfl⟩
  · exact ⟨1, A.rotDir (i, i + 1) k q, fun F ↦ (one_mul _).symm⟩

theorem seedInnerLetter_add (hF : A.Good F) (hG : A.Good G) (l : MixedLetter) (k : K) :
    EqOn (A.seedInnerLetter l (fun k q ↦ F k q + G k q) k)
      (fun q ↦ A.seedInnerLetter l F k q + A.seedInnerLetter l G k q) (A.dom k) := fun q hq ↦ by
  obtain ⟨c, d, h⟩ := letter_eq A l k q
  beta_reduce
  rw [h, h, h, seedTaperDir_add hF.reg hG.reg d hq, mul_add]

theorem seedInnerLetter_mul (hF : A.Good F) (hG : A.Good G) (l : MixedLetter) (k : K) :
    EqOn (A.seedInnerLetter l (fun k q ↦ F k q * G k q) k)
      (fun q ↦ A.seedInnerLetter l F k q * G k q + F k q * A.seedInnerLetter l G k q) (A.dom k) := fun q hq ↦ by
  obtain ⟨c, d, h⟩ := letter_eq A l k q
  beta_reduce
  rw [h, h, h, seedTaperDir_mul hF.reg hG.reg d hq]
  ring

theorem seedInnerWord_add (hF : A.Good F) (hG : A.Good G) (w : List MixedLetter) :
    ∀ k, EqOn (A.seedInnerWord (fun k q ↦ F k q + G k q) w k)
      (fun q ↦ A.seedInnerWord F w k q + A.seedInnerWord G w k q) (A.dom k) := by
  induction w with
  | nil => exact fun k q _ ↦ rfl
  | cons l w ih =>
    exact fun k q hq ↦ (seedInnerLetter_congr ih l k hq).trans
      (seedInnerLetter_add (hF.seedInner_word w) (hG.seedInner_word w) l k hq)

/-- A constant depending on the parameters passes through the words. -/
theorem seedInnerWord_const_mul (hF : A.Good F) (c : ι → ℝ) (w : List MixedLetter) :
    ∀ k, EqOn (A.seedInnerWord (fun k q ↦ c (A.base k) * F k q) w k)
      (fun q ↦ c (A.base k) * A.seedInnerWord F w k q) (A.dom k) := by
  induction w with
  | nil => exact fun k q _ ↦ rfl
  | cons l w ih =>
    exact fun k q hq ↦ (seedInnerLetter_congr ih l k hq).trans
      (seedInnerLetter_const_mul (hF.seedInner_word w).reg c l k hq)

/-- The words of a constant are zero, except for the empty word. -/
theorem seedInnerWord_const (c : ℝ) {w : List MixedLetter} (hw : w ≠ []) (k : K) (q : Lift) :
    A.seedInnerWord (fun _ _ ↦ c) w k q = 0 := by
  have h₀ (c : ℝ) (l : MixedLetter) : A.seedInnerLetter l (fun _ _ ↦ c) = fun _ _ ↦ 0 := funext fun k ↦ funext fun q ↦ by
    obtain ⟨a, d, h⟩ := letter_eq A l k q
    rw [h, seedTaperDir_const (fun _ ↦ c), mul_zero]
  have h₁ : ∀ w : List MixedLetter, w ≠ [] → A.seedInnerWord (fun _ _ ↦ c) w = fun _ _ ↦ 0 := by
    intro w
    induction w with
    | nil => exact fun h ↦ (h rfl).elim
    | cons l w ih =>
      intro _
      rcases eq_or_ne w [] with rfl | hw
      · exact h₀ c l
      · exact (congrArg (A.seedInnerLetter l) (ih hw)).trans (h₀ 0 l)
  rw [h₁ w hw]

/-- The product rule for weighted words at one point. -/
theorem seedInnerWord_mul_le {e : ℝ} (he : 0 < e) {k : K} {q : Lift} (hq : q ∈ A.dom k) (n : ℕ) :
    ∀ {F G : K → Lift → ℝ} {a b : ℝ}, A.Good F → A.Good G →
      (∀ w : List MixedLetter, w.length ≤ n → ω 1 e w * |A.seedInnerWord F w k q| ≤ a) →
      (∀ w : List MixedLetter, w.length ≤ n → ω 1 e w * |A.seedInnerWord G w k q| ≤ b) →
      ∀ w : List MixedLetter, w.length ≤ n →
        ω 1 e w * |A.seedInnerWord (fun k q ↦ F k q * G k q) w k q| ≤ 2 ^ n * (a * b) := by
  have hnil {n : ℕ} {F G : K → Lift → ℝ} {a b : ℝ}
      (ha : ∀ w : List MixedLetter, w.length ≤ n → ω 1 e w * |A.seedInnerWord F w k q| ≤ a)
      (hb : ∀ w : List MixedLetter, w.length ≤ n → ω 1 e w * |A.seedInnerWord G w k q| ≤ b) :
      ω 1 e [] * |A.seedInnerWord (fun k q ↦ F k q * G k q) [] k q| ≤ a * b := by
    have h₁ : 1 * |F k q| ≤ a := ha [] (Nat.zero_le _)
    have h₂ : 1 * |G k q| ≤ b := hb [] (Nat.zero_le _)
    change 1 * |F k q * G k q| ≤ _
    rw [one_mul] at h₁ h₂ ⊢
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  induction n with
  | zero =>
    intro F G a b _ _ ha hb w hw
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    rw [pow_zero, one_mul]
    exact hnil ha hb
  | succ n ih =>
    intro F G a b hF hG ha hb w hw
    have ha₀ : 0 ≤ a := (mul_nonneg (mixedWordWeight_pos one_pos he []).le (abs_nonneg _)).trans (ha [] (Nat.zero_le _))
    have hb₀ : 0 ≤ b := (mul_nonneg (mixedWordWeight_pos one_pos he []).le (abs_nonneg _)).trans (hb [] (Nat.zero_le _))
    have hab : 0 ≤ a * b := mul_nonneg ha₀ hb₀
    rcases List.eq_nil_or_concat w with rfl | ⟨v, l, rfl⟩
    · exact (hnil ha hb).trans (le_mul_of_one_le_left hab (one_le_pow₀ one_le_two))
    rw [List.concat_eq_append] at hw ⊢
    rw [List.length_append, List.length_singleton] at hw
    have hv : v.length ≤ n := by omega
    have hl := mixedWordWeight_pos (lam := 1) (tau := e) one_pos he [l]
    have hlF := hF.seedInner_letter l
    have hlG := hG.seedInner_letter l
    -- The bounds after one letter.
    have h₁ {H : K → Lift → ℝ} {c : ℝ} (h : ∀ w : List MixedLetter, w.length ≤ n + 1 →
        ω 1 e w * |A.seedInnerWord H w k q| ≤ c) (v : List MixedLetter) (hv : v.length ≤ n) :
        ω 1 e v * |A.seedInnerWord (A.seedInnerLetter l H) v k q| ≤ c / ω 1 e [l] := by
      have h₂ := h (v ++ [l]) (by rw [List.length_append, List.length_singleton]; omega)
      rw [seedInnerWord_append, mixedWordWeight_append] at h₂
      rw [le_div_iff₀ hl]
      refine le_trans (le_of_eq ?_) h₂
      change _ = ω 1 e v * ω 1 e [l] * |A.seedInnerWord (A.seedInnerLetter l H) v k q|
      ring
    have h₂ := ih hlF hG (h₁ ha) (fun w hw ↦ hb w (by omega)) v hv
    have h₃ := ih hF hlG (fun w hw ↦ ha w (by omega)) (h₁ hb) v hv
    have h₄ : A.seedInnerWord (fun k q ↦ F k q * G k q) (v ++ [l]) k q =
        A.seedInnerWord (fun k q ↦ A.seedInnerLetter l F k q * G k q) v k q +
          A.seedInnerWord (fun k q ↦ F k q * A.seedInnerLetter l G k q) v k q := by
      rw [seedInnerWord_append]
      exact (seedInnerWord_congr (fun k ↦ seedInnerLetter_mul hF hG l k) v k hq).trans
        (seedInnerWord_add (hlF.mul hG) (hF.mul hlG) v k hq)
    rw [h₄, mixedWordWeight_append]
    have hωv := (mixedWordWeight_pos (lam := 1) (tau := e) one_pos he v).le
    calc _ ≤ ω 1 e v * ω 1 e [l] * (|A.seedInnerWord (fun k q ↦ A.seedInnerLetter l F k q * G k q) v k q| +
          |A.seedInnerWord (fun k q ↦ F k q * A.seedInnerLetter l G k q) v k q|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hωv hl.le)
      _ = ω 1 e [l] * (ω 1 e v * |A.seedInnerWord (fun k q ↦ A.seedInnerLetter l F k q * G k q) v k q| +
          ω 1 e v * |A.seedInnerWord (fun k q ↦ F k q * A.seedInnerLetter l G k q) v k q|) := by ring
      _ ≤ ω 1 e [l] * (2 ^ n * (a / ω 1 e [l] * b) + 2 ^ n * (a * (b / ω 1 e [l]))) :=
          mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hl.le
      _ = 2 ^ (n + 1) * (a * b) := by
          rw [pow_succ]
          field_simp
          ring

/-- The angular mean commutes with the words. -/
theorem seedInnerWord_mean (hF : A.Good F) (w : List MixedLetter) :
    ∀ k, EqOn (A.seedInnerWord (seedTaperMean F) w k) (seedTaperMean (A.seedInnerWord F w) k) (A.dom k) := by
  induction w with
  | nil => exact fun k q _ ↦ rfl
  | cons l w ih =>
    intro k q hq
    have hH := hF.seedInner_word w
    have hs := seedTaperMean_slow (W := A.toSeedTaperWindow) (A.seedInnerWord F w)
    refine (seedInnerLetter_congr ih l k hq).trans ?_
    rcases l with _ | i | i
    · exact (seedTaperMean_dir_slow (W := A.toSeedTaperWindow) hH.reg (1, 0) hq).symm
    · have h₁ : seedTaperMean (A.seedInnerLetter (some (.inl i)) (A.seedInnerWord F w)) k q = 0 := by
        refine (seedTaperMean_const_mul (fun _ ↦ 2 * Real.pi) _ k q).trans ?_
        rw [seedTaperMean_dir_fast (W := A.toSeedTaperWindow) hH.reg _ hq, mul_zero]
      refine Eq.trans ?_ h₁.symm
      change 2 * Real.pi * seedTaperDir (0, _) _ k q = 0
      rw [hs.dir_fast hH.mean.reg _ hq, mul_zero]
    · refine (rot_eq_of_slow hs hH.mean.reg _ hq).trans ?_
      exact (mean_rot hH.reg _ hq).symm

/-- A bound on the fibre over a point is a bound of the mean. -/
theorem abs_seedInner_mean_le (hF : A.Good F) {k : K} {q : Lift} (hq : q ∈ A.dom k) {C : ℝ}
    (h : ∀ α : Angles, |F k (q.1, α)| ≤ C) : |seedTaperMean F k q| ≤ C := by
  have hc : Continuous fun α : Angles ↦ F k (q.1, α) := by
    refine continuous_iff_continuousAt.mpr fun α ↦ ?_
    exact (hF.reg.contDiffAt (k := k) (q := (q.1, α)) ⟨hq.1, mem_univ _⟩).continuousAt.comp
      (f := fun α : Angles ↦ ((q.1, α) : Lift)) (by fun_prop)
  refine (abs_angularMean_le hc).trans ((angularMean_mono hc.abs continuous_const h).trans ?_)
  exact (angularMean_const C).le

end SeedTaperAtlas

end NLW
