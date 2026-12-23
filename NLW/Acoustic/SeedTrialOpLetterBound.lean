module

public import NLW.Acoustic.SeedTrialOpLetter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds of the coefficients of the outer operator

Proof of Lemma 6.2 on the outer interval. The coefficients of the operator of a trial field in the
rotations of the sphere have polynomial bounds and depend on the first derivatives of the trial
field with a polynomial Lipschitz constant. At `α = 0` the second-order coefficients of two bases
differ only in the coefficient of `∂_κ ∂_κ` (`seedTrialOpC₂_zero_sub`), and for the trial field zero
only the first-order coefficient of `∂_κ` is nonzero (`seedTrialOpC₁_zero`).
-/

public section

set_option linter.concreteInstances false

open Filter Finset Set MeasureTheory
open scoped Topology Interval

namespace NLW

local notation "Frame" => Option (Option (Fin 3))

theorem abs_seedTrialOpUnit_le (k n a b : Frame) : |seedTrialOpUnit k n a b| ≤ 1 := by
  by_cases h : a = k
  · subst h
    by_cases h' : b = n
    · subst h'
      simp [seedTrialOpUnit]
    · simp [seedTrialOpUnit, Pi.single_eq_of_ne h']
  · simp [seedTrialOpUnit, Pi.single_eq_of_ne h]

private theorem abs_single_le (k n : Frame) : |(Pi.single k (1 : ℝ) : Frame → ℝ) n| ≤ 1 := by
  by_cases h : n = k
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

section Bounds

variable {m j k : ℕ} {Λ η α α' L : ℝ}

private theorem const_pair [SeedTrialOpWeight] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : SeedTrialOpOuterScale m Λ η α α' L) {c : ℝ} (hc : |c| ≤ 1) (x : D) :
    SeedTrialOpPair m Λ η k (fun _ : D => c) (fun _ => c) x :=
  SeedTrialOpPair.const (hc.trans (one_le_pow₀ (one_le_two.trans s.two_le))) s.nonneg s.eta

/-- The denominators do not depend on the second derivatives of the base. -/
theorem SeedTrialOpInvGap.congr_second {κ : ℝ} {p : Frame → ℝ} {H : Frame → Frame → ℝ}
    (h : SeedTrialOpInvGap j Λ α L κ (seedTrialOpInvOf p H)) (H' : Frame → Frame → ℝ) :
    SeedTrialOpInvGap j Λ α L κ (seedTrialOpInvOf p H') := ⟨h.chart, h.numerator, h.slope⟩

/-- The coefficients of second order: polynomial bounds and the Lipschitz bound. -/
theorem exists_seedTrialOpC₂_pair {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (m j k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {u u' : D → Frame → ℝ} {x : D},
    SeedTrialOpLetterData m j k Λ η α α' L κ u u' 0 0 x → ∀ a b : Frame,
      SeedTrialOpPair m Λ η N (fun y => seedTrialOpC₂ α L (κ y) (u y) a b)
        (fun y => seedTrialOpC₂ α' L (κ y) (u' y) a b) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOpPrincipal_pair (D := D) m j (42 * k + 41)
  apply Exists.intro
  intro _ Λ η α α' L κ u u' x h a b
  have s := h.scale
  have hz : ∀ n : Frame, SeedTrialOpPair m Λ η k (fun _ : D => (0 : Frame → ℝ) n)
      (fun _ => (0 : Frame → ℝ) n) x := fun n => const_pair s (by simp) x
  have t (a b : Frame) := hN h.inv (h.arg (q := fun _ => 0) (q' := fun _ => 0)
    (K := fun _ => seedTrialOpUnit a b) (K' := fun _ => seedTrialOpUnit a b) hz
    fun n l => const_pair s (abs_seedTrialOpUnit_le a b n l) x)
  have half : SeedTrialOpPair m Λ η 0 (fun _ : D => (1 / 2 : ℝ)) (fun _ => 1 / 2) x :=
    s.test_pair (by norm_num [abs_of_pos]) x
  refine (s.mul half (s.add (t a b) (t b a))).congr (Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  all_goals
    simp only [seedTrialOpC₂, Pi.zero_apply]
    ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficients of first order: polynomial bounds and the Lipschitz bound. -/
theorem exists_seedTrialOpC₁_pair (m j k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : E → ℝ}
    {p p' w w' : E → Frame → ℝ} {H H' : E → Frame → Frame → ℝ} {x : E},
    SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpJet m κ x (Λ ^ k) →
    (∀ n, SeedTrialOpPair m Λ η k (fun y => p y n) (fun y => p' y n) x) →
    (∀ n, SeedTrialOpPair m Λ η k (fun y => w y n) (fun y => w' y n) x) →
    (∀ n l, SeedTrialOpPair m Λ η k (fun y => H y n l) (fun y => H' y n l) x) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpInvGap j Λ α L (κ x) (seedTrialOpInvOf (p x + t • w x) (H x))) →
    (∀ t ∈ Icc (0 : ℝ) 1,
      SeedTrialOpInvGap j Λ α' L (κ x) (seedTrialOpInvOf (p' x + t • w' x) (H' x))) →
    ∀ a : Frame, SeedTrialOpPair m Λ η N (fun y => seedTrialOpC₁ α L (κ y) (p y) (w y) (H y) a)
      (fun y => seedTrialOpC₁ α' L (κ y) (p' y) (w' y) (H' y) a) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOpVariation_pair (D := E × ℝ) m j (42 * (2 * k + 2) + 41)
  refine ⟨N, fun [SeedTrialOpWeight] {Λ η α α' L κ p p' w w' H H' x} s hκ hp hw hH hg hg' a => ?_⟩
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans s.two_le
  refine SeedTrialOpPair.average (F := fun z : E × ℝ => seedTrialOpVariation α L (κ z.1)
    (seedTrialOpInvOf (p z.1 + z.2 • w z.1) (H z.1))
    (seedTrialOpArgOf (p z.1 + z.2 • w z.1) (H z.1) (Pi.single a 1) 0))
    (G := fun z : E × ℝ => seedTrialOpVariation α' L (κ z.1)
    (seedTrialOpInvOf (p' z.1 + z.2 • w' z.1) (H' z.1))
    (seedTrialOpArgOf (p' z.1 + z.2 • w' z.1) (H' z.1) (Pi.single a 1) 0)) fun t ht => ?_
  have hT : SeedTrialOpPair m Λ η 0 (fun z : E × ℝ => z.2) (fun z => z.2) (x, t) :=
    SeedTrialOpPair.same (by
      rw [pow_zero]
      exact SeedTrialOpJet.snd (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) s.nonneg s.eta
  have hle : k ≤ 2 * k + 2 := by omega
  have data : SeedTrialOpLetterData m j (2 * k + 2) Λ η α α' L (fun z : E × ℝ => κ z.1)
      (fun z => p z.1 + z.2 • w z.1) (fun z => p' z.1 + z.2 • w' z.1) (fun z => H z.1)
      (fun z => H' z.1) (x, t) :=
    ⟨s, (hκ.fst t).mono (pow_le_pow_right₀ h1 hle), fun n =>
      (s.add ((hp n).fst t) (s.mul hT ((hw n).fst t))).mono h1 s.eta (by omega),
      fun n l => ((hH n l).fst t).mono h1 s.eta hle, hg t ht, hg' t ht⟩
  exact hN data.inv (data.arg (q := fun _ => Pi.single a 1) (q' := fun _ => Pi.single a 1)
    (K := fun _ => 0) (K' := fun _ => 0) (fun n => const_pair s (abs_single_le a n) _)
    fun n l => const_pair s (by simp) _)

end Bounds

section Zero

/-- At `α = 0` the coefficients of second order depend on the base only through `1 / R`. -/
theorem seedTrialOpC₂_zero_sub (L κ : ℝ) (u u' : Frame → ℝ) (a b : Frame) :
    seedTrialOpC₂ 0 L κ u a b - seedTrialOpC₂ 0 L κ u' a b =
      if a = none ∧ b = none then 2 * ((2 * u' none)⁻¹ - (2 * u none)⁻¹) else 0 := by
  have h : seedTrialOpC₂ 0 L κ u a b - seedTrialOpC₂ 0 L κ u' a b =
      ((2 * u' none)⁻¹ - (2 * u none)⁻¹) *
        (seedTrialOpUnit a b none none + seedTrialOpUnit b a none none) := by
    simp only [seedTrialOpC₂, seedTrialOpPrincipal_zero, seedTrialOpInvOf, seedTrialOpArgOf]
    ring
  rw [h]
  rcases a with _ | a <;> rcases b with _ | b <;> simp [seedTrialOpUnit]
  ring

/-- At `α = 0` and for the trial field zero only the coefficient of `∂_κ` is nonzero. -/
theorem seedTrialOpC₁_zero (L κ : ℝ) (p : Frame → ℝ) (H : Frame → Frame → ℝ) (a : Frame) :
    seedTrialOpC₁ 0 L κ p 0 H a =
      if a = none then 2 * (2 * H none none * ((2 * p none)⁻¹ * (2 * p none)⁻¹)) else 0 := by
  simp only [seedTrialOpC₁, smul_zero, add_zero, seedTrialOpVariation_zero,
    intervalIntegral.integral_const, sub_zero, one_smul, seedTrialOpInvOf, seedTrialOpArgOf]
  rcases a with _ | a <;> simp
  ring

end Zero

end NLW
