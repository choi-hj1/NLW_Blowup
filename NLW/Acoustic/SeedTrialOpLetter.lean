module

public import NLW.Acoustic.SeedTrialOpInvariant
public import NLW.Acoustic.SeedTrialOpAverage
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the outer operator in the rotations of the sphere

Proof of Lemma 6.2 on the outer interval. The first and second derivatives of the base and of the
trial field are taken along `∂_κ`, `∂_τ` and the three rotations of the sphere. This module defines
the coefficients of the operator which evaluates the principal part at the trial endpoint and
averages the first variation on the trial segment, and proves the polynomial and Lipschitz bounds of
the contractions which enter them. The bounds of the coefficients are in `SeedTrialOpLetterBound`.
-/

public section

set_option linter.concreteInstances false

open Filter Finset Set MeasureTheory
open scoped Topology Interval

namespace NLW

local notation "Frame" => Option (Option (Fin 3))

/-- The contractions of the base jet from the derivatives along `∂_κ, ∂_τ` and the rotations. -/
@[expose] noncomputable def seedTrialOpInvOf (p : Frame → ℝ) (H : Frame → Frame → ℝ) :
    SeedTrialOpInv where
  R := 2 * p none
  a := p (some none)
  s := ∑ i, p (some (some i)) * p (some (some i))
  H₀ := 2 * H none none
  H₁ := 2 * H (some none) none
  H₂ := H (some none) (some none)
  gκ := ∑ i, p (some (some i)) * H none (some (some i))
  ga := ∑ i, p (some (some i)) * H (some none) (some (some i))
  gg := ∑ i, ∑ j, p (some (some i)) * (H (some (some i)) (some (some j)) * p (some (some j)))

/-- The contractions of the jet `q, K` of the argument with the base jet. -/
@[expose] noncomputable def seedTrialOpArgOf (p : Frame → ℝ) (H : Frame → Frame → ℝ)
    (q : Frame → ℝ) (K : Frame → Frame → ℝ) : SeedTrialOpInvArg where
  q₀ := 2 * q none
  q₁ := q (some none)
  gq := ∑ i, p (some (some i)) * q (some (some i))
  qκ := ∑ i, q (some (some i)) * H none (some (some i))
  qa := ∑ i, q (some (some i)) * H (some none) (some (some i))
  gh := ∑ i, ∑ j, (q (some (some i)) * (H (some (some i)) (some (some j)) * p (some (some j))) +
    p (some (some i)) * (H (some (some i)) (some (some j)) * q (some (some j))))
  K₀ := 2 * K none none
  K₁ := 2 * K (some none) none
  K₂ := K (some none) (some none)
  lap := ∑ i, K (some (some i)) (some (some i))
  gκ := ∑ i, p (some (some i)) * K none (some (some i))
  ga := ∑ i, p (some (some i)) * K (some none) (some (some i))
  gg := ∑ i, ∑ j, p (some (some i)) * (K (some (some i)) (some (some j)) * p (some (some j)))

/-- The matrix with one entry equal to one. -/
@[expose] noncomputable def seedTrialOpUnit (k n : Frame) : Frame → Frame → ℝ :=
  Pi.single k (Pi.single n 1)

/-- The coefficients of second order at the first jet `u`. -/
@[expose] noncomputable def seedTrialOpC₂ (α L κ : ℝ) (u : Frame → ℝ) (k n : Frame) : ℝ :=
  (seedTrialOpPrincipal α L κ (seedTrialOpInvOf u 0)
      (seedTrialOpArgOf u 0 0 (seedTrialOpUnit k n)) +
    seedTrialOpPrincipal α L κ (seedTrialOpInvOf u 0)
      (seedTrialOpArgOf u 0 0 (seedTrialOpUnit n k))) / 2

/-- The coefficients of first order averaged on the segment from `p` to `p + w`. -/
@[expose] noncomputable def seedTrialOpC₁ (α L κ : ℝ) (p w : Frame → ℝ) (H : Frame → Frame → ℝ)
    (k : Frame) : ℝ :=
  ∫ t in (0 : ℝ)..1, seedTrialOpVariation α L κ (seedTrialOpInvOf (p + t • w) H)
    (seedTrialOpArgOf (p + t • w) H (Pi.single k 1) 0)

theorem seedTrialOpC₂_comm (α L κ : ℝ) (u : Frame → ℝ) (k n : Frame) :
    seedTrialOpC₂ α L κ u k n = seedTrialOpC₂ α L κ u n k := by
  rw [seedTrialOpC₂, seedTrialOpC₂, add_comm]

section Bounds

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Two systems of base jets in the rotations at a point. -/
structure SeedTrialOpLetterData [SeedTrialOpWeight] (m j k : ℕ) (Λ η α α' L : ℝ) (κ : D → ℝ)
    (p p' : D → Frame → ℝ) (H H' : D → Frame → Frame → ℝ) (x : D) : Prop where
  scale : SeedTrialOpOuterScale m Λ η α α' L
  height : SeedTrialOpJet m κ x (Λ ^ k)
  first : ∀ n, SeedTrialOpPair m Λ η k (fun y => p y n) (fun y => p' y n) x
  second : ∀ n l, SeedTrialOpPair m Λ η k (fun y => H y n l) (fun y => H' y n l) x
  gap : SeedTrialOpInvGap j Λ α L (κ x) (seedTrialOpInvOf (p x) (H x))
  gap' : SeedTrialOpInvGap j Λ α' L (κ x) (seedTrialOpInvOf (p' x) (H' x))

variable {m j k : ℕ} {Λ η α α' L : ℝ} {κ : D → ℝ} {p p' : D → Frame → ℝ}
  {H H' : D → Frame → Frame → ℝ} {x : D}

/-- A contraction over the three rotations. -/
private theorem dot [SeedTrialOpWeight] (s : SeedTrialOpOuterScale m Λ η α α' L) {k l : ℕ} {f g f' g' : Fin 3 → D → ℝ}
    (hf : ∀ i, SeedTrialOpPair m Λ η k (f i) (f' i) x)
    (hg : ∀ i, SeedTrialOpPair m Λ η l (g i) (g' i) x) :
    SeedTrialOpPair m Λ η (3 * k + 3 * l + 5) (fun y => ∑ i, f i y * g i y)
      (fun y => ∑ i, f' i y * g' i y) x := by
  simp only [Fin.sum_univ_three]
  exact (s.add (s.add (s.mul (hf 0) (hg 0)) (s.mul (hf 1) (hg 1))) (s.mul (hf 2) (hg 2))).mono
    (one_le_two.trans s.two_le) s.eta (by omega)

/-- The contraction of a matrix with two vectors. -/
private theorem dot₂ [SeedTrialOpWeight] (s : SeedTrialOpOuterScale m Λ η α α' L) {k : ℕ} {f g f' g' : Fin 3 → D → ℝ}
    {M M' : Fin 3 → Fin 3 → D → ℝ} (hf : ∀ i, SeedTrialOpPair m Λ η k (f i) (f' i) x)
    (hM : ∀ i l, SeedTrialOpPair m Λ η k (M i l) (M' i l) x)
    (hg : ∀ i, SeedTrialOpPair m Λ η k (g i) (g' i) x) :
    SeedTrialOpPair m Λ η (21 * k + 20) (fun y => ∑ i, ∑ l, f i y * (M i l y * g l y))
      (fun y => ∑ i, ∑ l, f' i y * (M' i l y * g' l y)) x := by
  simp only [← Finset.mul_sum]
  exact (dot s hf fun i => dot s (hM i) hg).mono (one_le_two.trans s.two_le) s.eta (by omega)

/-- The contractions of the base are polynomials in the jet. -/
theorem SeedTrialOpLetterData.inv [SeedTrialOpWeight] (h : SeedTrialOpLetterData m j k Λ η α α' L κ p p' H H' x) :
    SeedTrialOpInvData m j (42 * k + 41) Λ η α α' L κ (fun y => seedTrialOpInvOf (p y) (H y))
      (fun y => seedTrialOpInvOf (p' y) (H' y)) x := by
  have s := h.scale
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans s.two_le
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have e {l : ℕ} {f g : D → ℝ} (hf : SeedTrialOpPair m Λ η l f g x) (hl : l ≤ 42 * k + 41) :
      SeedTrialOpPair m Λ η (42 * k + 41) f g x := hf.mono h1 s.eta hl
  have hg (i : Fin 3) := h.first (some (some i))
  exact ⟨s, h.height.mono (pow_le_pow_right₀ h1 (by omega)), e (s.mul two (h.first none)) (by omega),
    e (h.first (some none)) (by omega), e (dot s hg hg) (by omega),
    e (s.mul two (h.second none none)) (by omega),
    e (s.mul two (h.second (some none) none)) (by omega),
    e (h.second (some none) (some none)) (by omega),
    e (dot s hg fun i => h.second none (some (some i))) (by omega),
    e (dot s hg fun i => h.second (some none) (some (some i))) (by omega),
    e (dot₂ s hg (fun i l => h.second (some (some i)) (some (some l))) hg) (by omega),
    h.gap, h.gap'⟩

/-- The contractions of the argument are polynomials in the jets. -/
theorem SeedTrialOpLetterData.arg [SeedTrialOpWeight] (h : SeedTrialOpLetterData m j k Λ η α α' L κ p p' H H' x)
    {q q' : D → Frame → ℝ} {K K' : D → Frame → Frame → ℝ}
    (hq : ∀ n, SeedTrialOpPair m Λ η k (fun y => q y n) (fun y => q' y n) x)
    (hK : ∀ n l, SeedTrialOpPair m Λ η k (fun y => K y n l) (fun y => K' y n l) x) :
    SeedTrialOpInvArgData m (42 * k + 41) Λ η (fun y => seedTrialOpArgOf (p y) (H y) (q y) (K y))
      (fun y => seedTrialOpArgOf (p' y) (H' y) (q' y) (K' y)) x := by
  have s := h.scale
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans s.two_le
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have e {l : ℕ} {f g : D → ℝ} (hf : SeedTrialOpPair m Λ η l f g x) (hl : l ≤ 42 * k + 41) :
      SeedTrialOpPair m Λ η (42 * k + 41) f g x := hf.mono h1 s.eta hl
  have hg (i : Fin 3) := h.first (some (some i))
  have hr (i : Fin 3) := hq (some (some i))
  have hH := fun i l : Fin 3 => h.second (some (some i)) (some (some l))
  refine ⟨e (s.mul two (hq none)) (by omega), e (hq (some none)) (by omega),
    e (dot s hg hr) (by omega), e (dot s hr fun i => h.second none (some (some i))) (by omega),
    e (dot s hr fun i => h.second (some none) (some (some i))) (by omega), ?_,
    e (s.mul two (hK none none)) (by omega), e (s.mul two (hK (some none) none)) (by omega),
    e (hK (some none) (some none)) (by omega), ?_,
    e (dot s hg fun i => hK none (some (some i))) (by omega),
    e (dot s hg fun i => hK (some none) (some (some i))) (by omega),
    e (dot₂ s hg (fun i l => hK (some (some i)) (some (some l))) hg) (by omega)⟩
  · refine (e (s.add (dot₂ s hr hH hg) (dot₂ s hg hH hr)) (by omega)).congr
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    all_goals simp only [seedTrialOpArgOf, Finset.sum_add_distrib]
  · simp only [seedTrialOpArgOf, Fin.sum_univ_three]
    exact e (s.add (s.add (hK (some (some 0)) (some (some 0))) (hK (some (some 1)) (some (some 1))))
      (hK (some (some 2)) (some (some 2)))) (by omega)

end Bounds

end NLW
