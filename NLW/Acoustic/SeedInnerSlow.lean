module

public import NLW.Acoustic.SeedInnerRead
public import NLW.Acoustic.SeedTaperEval
public import NLW.Acoustic.BaseFamilyOuterPrefixSource
import NLW.Acoustic.SeedTaperRotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words of slow families and of traces

Section 4.2. With the weight `ε` of the evolution parameter, every letter on a family of the algebra
without angular dependence gains a factor `ε`. The words of a trace at `κ = 1` are traces of the
words, or zero if the word contains the evolution parameter. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ}

/-- The families of the letters depend on the germs only. -/
theorem seedInnerLetter_congr (h : ∀ k, EqOn (G k) (F k) (A.dom k)) (l : MixedLetter) (k : K) :
    EqOn (A.seedInnerLetter l G k) (A.seedInnerLetter l F k) (A.dom k) := fun q hq ↦ by
  have h₁ : fderiv ℝ (G k) q = fderiv ℝ (F k) q :=
    ((h k).eventuallyEq_of_mem ((A.isOpen_dom k).mem_nhds hq)).fderiv_eq
  rcases l with _ | i | i
  · exact DFunLike.congr_fun h₁ _
  · exact congrArg (2 * Real.pi * ·) (DFunLike.congr_fun h₁ _)
  · exact DFunLike.congr_fun h₁ _

theorem seedInnerWord_congr (h : ∀ k, EqOn (G k) (F k) (A.dom k)) (w : List MixedLetter) :
    ∀ k, EqOn (A.seedInnerWord G w k) (A.seedInnerWord F w k) (A.dom k) := by
  induction w with
  | nil => exact h
  | cons l w ih => exact seedInnerLetter_congr ih l

/-- A constant depending on the parameters passes through the letters. -/
theorem seedInnerLetter_const_mul (hF : SeedTaperReg A.toSeedTaperWindow F) (c : ι → ℝ) (l : MixedLetter) (k : K) :
    EqOn (A.seedInnerLetter l (fun k q ↦ c (A.base k) * F k q) k)
      (fun q ↦ c (A.base k) * A.seedInnerLetter l F k q) (A.dom k) := fun q hq ↦ by
  have h₁ (d : Lift) : fderiv ℝ (fun q ↦ c (A.base k) * F k q) q d = c (A.base k) * fderiv ℝ (F k) q d :=
    DFunLike.congr_fun ((hF.differentiableAt hq).hasFDerivAt.const_mul (c (A.base k))).fderiv d
  rcases l with _ | i | i
  · exact h₁ _
  · change 2 * Real.pi * fderiv ℝ (fun q ↦ c (A.base k) * F k q) q _ = c (A.base k) * (2 * Real.pi * _)
    rw [h₁, mul_left_comm]
    rfl
  · exact h₁ _

/-- The radial derivative of a family without angular dependence has none. -/
theorem seedInner_dirR_slow (hs : SeedTaperSlow A.toSeedTaperWindow F) :
    SeedTaperSlow A.toSeedTaperWindow (seedTaperDir ((1, 0), 0) F) := by
  intro k z hz α β
  have h2 : (fun p : Lift ↦ F k (p + (0, β - α))) =ᶠ[𝓝 (z, α)] F k := by
    filter_upwards [(A.isOpen_dom k).mem_nhds (show ((z, α) : Lift) ∈ A.dom k from ⟨hz, mem_univ _⟩)] with p hp
    have h3 : p + (0, β - α) = (p.1, p.2 + (β - α)) := Prod.ext (add_zero _) rfl
    rw [h3]
    exact hs k p.1 hp.1 _ _
  have h3 := h2.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h3
  have h4 : ((z, α) : Lift) + (0, β - α) = (z, β) := by
    refine Prod.ext (add_zero _) ?_
    change α + (β - α) = β
    rw [add_sub_cancel]
  rw [h4] at h3
  exact (DFunLike.congr_fun h3 _).symm

/-- The family of one letter on a family without angular dependence, divided by `ε`, where the
letter of the evolution parameter has the weight `ε`. -/
@[expose] def seedInnerSlowLetter (A : SeedTaperAtlas ι K) (l : MixedLetter) (F : K → Lift → ℝ) : K → Lift → ℝ :=
  match l with
  | none => seedTaperDir ((1, 0), 0) F
  | some (.inl _) => fun _ _ ↦ 0
  | some (.inr i) => A.slowRot (i, i + 1) F

/-- The family of a word on a family without angular dependence, divided by the power of `ε` with
the length of the word. -/
@[expose] def seedInnerSlowWord (A : SeedTaperAtlas ι K) (F : K → Lift → ℝ) : List MixedLetter → K → Lift → ℝ
  | [] => F
  | l :: w => A.seedInnerSlowLetter l (seedInnerSlowWord A F w)

theorem seedInnerSlowWord_good (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) (w : List MixedLetter) :
    A.Good (A.seedInnerSlowWord F w) ∧ SeedTaperSlow A.toSeedTaperWindow (A.seedInnerSlowWord F w) := by
  induction w with
  | nil => exact ⟨hF, hs⟩
  | cons l w ih =>
    rcases l with _ | i | i
    · exact ⟨ih.1.dirR, seedInner_dirR_slow ih.2⟩
    · exact ⟨Good.const A 0, fun _ _ _ _ _ ↦ rfl⟩
    · exact ⟨ih.1.slowRot ih.2 _, slowRot_slow ih.2 _⟩

/-- On a family of the algebra without angular dependence every letter gains a factor `ε`, where the
letter of the evolution parameter has the weight `ε`. -/
theorem seedInner_word_slow (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) (w : List MixedLetter) :
    ∀ k, ∀ q ∈ A.dom k, ω 1 (A.eps (A.base k)) w * A.seedInnerWord F w k q =
      A.eps (A.base k) ^ w.length * A.seedInnerSlowWord F w k q := by
  induction w with
  | nil => exact fun k q _ ↦ rfl
  | cons l w ih =>
    intro k q hq
    obtain ⟨hG, hGs⟩ := seedInnerSlowWord_good hF hs w
    have hε (k) : A.eps (A.base k) ≠ 0 := (A.eps_pos _).ne'
    have hω (k) : ω 1 (A.eps (A.base k)) w ≠ 0 := (mixedWordWeight_pos one_pos (A.eps_pos _) w).ne'
    -- The word is a multiple of the slow word.
    have h₁ : ∀ k, EqOn (A.seedInnerWord F w k) (fun q ↦ ((ω 1 (A.eps (A.base k)) w)⁻¹ *
        A.eps (A.base k) ^ w.length) * A.seedInnerSlowWord F w k q) (A.dom k) := fun k q hq ↦ by
      change _ = _ * _
      rw [mul_assoc, ← ih k q hq, inv_mul_cancel_left₀ (hω k)]
    have h₂ := (seedInnerLetter_congr h₁ l k hq).trans
      (seedInnerLetter_const_mul hG.reg (fun i ↦ (ω 1 (A.eps i) w)⁻¹ * A.eps i ^ w.length) l k hq)
    have h₃ : A.seedInnerWord F (l :: w) k q = (ω 1 (A.eps (A.base k)) w)⁻¹ * A.eps (A.base k) ^ w.length *
        A.seedInnerLetter l (A.seedInnerSlowWord F w) k q := h₂
    rw [h₃, List.length_cons, pow_succ]
    rcases l with _ | i | i
    · change A.eps (A.base k) * ω 1 _ w * (_ * seedTaperDir ((1, 0), 0) (A.seedInnerSlowWord F w) k q) =
        _ * seedTaperDir ((1, 0), 0) (A.seedInnerSlowWord F w) k q
      have := hω k
      field_simp
    · have h₄ : A.seedInnerLetter (some (.inl i)) (A.seedInnerSlowWord F w) k q = 0 := by
        change 2 * Real.pi * seedTaperDir (0, _) (A.seedInnerSlowWord F w) k q = 0
        rw [hGs.dir_fast hG.reg _ hq, mul_zero]
      rw [h₄, mul_zero, mul_zero]
      exact (mul_zero _).symm
    · have h₄ : A.seedInnerLetter (some (.inr i)) (A.seedInnerSlowWord F w) k q =
          A.eps (A.base k) * A.slowRot (i, i + 1) (A.seedInnerSlowWord F w) k q :=
        rot_eq_of_slow hGs hG.reg _ hq
      rw [h₄]
      change 1 * ω 1 _ w * (_ * (_ * A.slowRot (i, i + 1) (A.seedInnerSlowWord F w) k q)) =
        _ * A.slowRot (i, i + 1) (A.seedInnerSlowWord F w) k q
      have := hω k
      field_simp

section Trace

variable {S : SeedTaperAtlas ι K} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

/-- The words of a trace at `κ = 1` are the traces of the words, or zero if the word contains the
letter of the evolution parameter. -/
theorem seedInnerWord_traceAt (hlo : ∀ k, S.lo k = -2) (hG : S.Good G) (w : List MixedLetter) :
    ∀ k, EqOn ((S.layer M hi ε₀ hM hhi hε₀).seedInnerWord (S.traceAt ε₀ G) w k)
      (if none ∈ w then fun _ ↦ 0 else S.traceAt ε₀ (S.seedInnerWord G w) k)
        ((S.layer M hi ε₀ hM hhi hε₀).dom k) := by
  induction w with
  | nil => exact fun k q _ ↦ rfl
  | cons l w ih =>
    intro k q hq
    by_cases hw : none ∈ w
    · have h₁ : ∀ k, EqOn ((S.layer M hi ε₀ hM hhi hε₀).seedInnerWord (S.traceAt ε₀ G) w k)
          ((fun _ _ ↦ 0 : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ) k) ((S.layer M hi ε₀ hM hhi hε₀).dom k) :=
        fun k q hq ↦ (ih k hq).trans (by rw [ite_eq_left hw])
      have h₂ := seedInnerLetter_congr h₁ l k hq
      rw [ite_eq_left (List.mem_cons_of_mem _ hw)]
      refine h₂.trans ?_
      have h₀ (d : Lift) : fderiv ℝ (fun _ : Lift ↦ (0 : ℝ)) q d = 0 := by simp
      rcases l with _ | i | i
      · exact h₀ _
      · change 2 * Real.pi * fderiv ℝ (fun _ : Lift ↦ (0 : ℝ)) q _ = 0
        rw [h₀, mul_zero]
      · exact h₀ _
    · have hH := hG.seedInner_word w
      have h₁ : ∀ k, EqOn ((S.layer M hi ε₀ hM hhi hε₀).seedInnerWord (S.traceAt ε₀ G) w k)
          (S.traceAt ε₀ (S.seedInnerWord G w) k) ((S.layer M hi ε₀ hM hhi hε₀).dom k) :=
        fun k q hq ↦ (ih k hq).trans (by rw [ite_eq_right hw])
      have h₂ := seedInnerLetter_congr h₁ l k hq
      rcases l with _ | i | i
      · rw [ite_eq_left (List.mem_cons_self)]
        exact h₂.trans (dir_null_traceAt hlo hH hq)
      · rw [ite_eq_right (by
          rw [List.mem_cons, not_or]
          exact ⟨fun h ↦ (Option.some_ne_none _ h.symm).elim, hw⟩)]
        refine h₂.trans ?_
        exact congrArg (2 * Real.pi * ·) (dir_traceAt hlo hH hq _)
      · rw [ite_eq_right (by
          rw [List.mem_cons, not_or]
          exact ⟨fun h ↦ (Option.some_ne_none _ h.symm).elim, hw⟩)]
        exact h₂.trans (rot_traceAt hlo hH hq _)

end Trace

end SeedTaperAtlas

end NLW
