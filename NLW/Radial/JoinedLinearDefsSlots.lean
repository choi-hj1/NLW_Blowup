module

public import NLW.Acoustic.SeedJoinedTrialIteration
public import NLW.Radial.JoinedConcreteJets
public import NLW.Radial.JoinedHighOrderCloseWeighted
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Square integrable slots of pairs of smooth functions

Section 5.1. A joined field has two representations, one on the ball and one on the outer interval.
Its derivatives are recorded in a finite family of `L²` slots, some over the ball and some over the
outer interval. The file defines these slots for arbitrary finite families of linear maps on smooth
functions, the restriction to a subfamily, and the words of bounded length in a finite set of
derivations.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The additive group of the smooth functions, as a shortcut for the instance search. -/
noncomputable instance (priority := high) JoinedLinearDefsSlots.smoothAddCommGroup (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : AddCommGroup (joinedSmoothAlgebra E) :=
  inferInstance

section Words

variable {J A : Type*} [CommRing A] [Algebra ℝ A]

/-- The words of length at most `j` in the letters `J`. -/
abbrev JoinedLinearWord (J : Type*) (j : ℕ) : Type _ := Σ n : Fin (j + 1), Fin n → J

/-- A word of length at most `j` as a word of length at most `j'`, for `j ≤ j'`. -/
@[expose] def JoinedLinearWord.lift {j j' : ℕ} (h : j ≤ j') (w : JoinedLinearWord J j) :
    JoinedLinearWord J j' := ⟨Fin.castLE (Nat.succ_le_succ h) w.1, w.2⟩

/-- The composition of the derivations of a word. -/
@[expose] noncomputable def JoinedLinearWord.map {j : ℕ} (D : J → Derivation ℝ A A)
    (w : JoinedLinearWord J j) : A →ₗ[ℝ] A := derivationWord D (List.ofFn w.2)

theorem JoinedLinearWord.map_lift {j j' : ℕ} (h : j ≤ j') (D : J → Derivation ℝ A A)
    (w : JoinedLinearWord J j) : (w.lift h).map D = w.map D := rfl

end Words

section Slots

variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

/-- The domain of a slot: the ball for the indices in `A` and the outer interval for the
indices in `B`. -/
@[expose] def JoinedLinearDomain : A ⊕ B → Type
  | Sum.inl _ => Cell
  | Sum.inr _ => Outer

/-- The measurable space of the domain of a slot. -/
@[expose, reducible] noncomputable def joinedLinearDomainMeasurableSpace :
    (j : A ⊕ B) → MeasurableSpace (JoinedLinearDomain j)
  | Sum.inl _ => inferInstanceAs (MeasurableSpace Cell)
  | Sum.inr _ => inferInstanceAs (MeasurableSpace Outer)

noncomputable instance JoinedLinearDefsSlots.measurableSpace (j : A ⊕ B) :
    MeasurableSpace (JoinedLinearDomain j) := joinedLinearDomainMeasurableSpace j

/-- The measure of a slot: `μ` on the ball and `ν` on the outer interval. -/
@[expose] noncomputable def joinedLinearMeasure (μ : Measure Cell) (ν : Measure Outer) :
    (j : A ⊕ B) → Measure (JoinedLinearDomain j)
  | Sum.inl _ => μ
  | Sum.inr _ => ν

/-- The `L²` slots with index `A` on the ball and `B` on the outer interval. -/
abbrev JoinedLinearSlots (A B : Type*) [Fintype A] [Fintype B] (μ : Measure Cell)
    (ν : Measure Outer) : Type _ :=
  SeedJoinedSlots (S := A ⊕ B) (X := JoinedLinearDomain) (fun _ => ℝ) (joinedLinearMeasure μ ν)

/-- The norm of the slots, as a shortcut for the instance search. -/
noncomputable instance (priority := high) JoinedLinearDefsSlots.normedAddCommGroup
    (μ : Measure Cell) (ν : Measure Outer) : NormedAddCommGroup (JoinedLinearSlots A B μ ν) :=
  inferInstance

/-- The normed space of the slots, as a shortcut for the instance search. -/
noncomputable instance (priority := high) JoinedLinearDefsSlots.normedSpace (μ : Measure Cell)
    (ν : Measure Outer) : NormedSpace ℝ (JoinedLinearSlots A B μ ν) := inferInstance

instance (priority := high) JoinedLinearDefsSlots.completeSpace (μ : Measure Cell)
    (ν : Measure Outer) : CompleteSpace (JoinedLinearSlots A B μ ν) := inferInstance

/-- The additive group of the slots is the one of the normed space. This shortcut keeps the
unification of linear maps on slots cheap. -/
noncomputable instance (priority := high) JoinedLinearDefsSlots.addCommGroup (μ : Measure Cell)
    (ν : Measure Outer) : AddCommGroup (JoinedLinearSlots A B μ ν) :=
  NormedAddCommGroup.toAddCommGroup

/-- The additive monoid of the slots is the one of the normed space. -/
noncomputable instance (priority := high) JoinedLinearDefsSlots.addCommMonoid (μ : Measure Cell)
    (ν : Measure Outer) : AddCommMonoid (JoinedLinearSlots A B μ ν) :=
  NormedAddCommGroup.toAddCommGroup.toAddCommMonoid

/-- The module of the slots is the one of the normed space. -/
noncomputable instance (priority := high) JoinedLinearDefsSlots.module (μ : Measure Cell)
    (ν : Measure Outer) : Module ℝ (JoinedLinearSlots A B μ ν) :=
  NormedSpace.toModule

variable {μ : Measure Cell} {ν : Measure Outer}

/-- One slot of a pair of smooth functions. -/
@[expose] noncomputable def joinedLinearJetAt (hμ : ∀ f : Ball, MemLp (f : Cell → ℝ) 2 μ)
    (hν : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 ν) (D : A → Ball →ₗ[ℝ] Ball)
    (D' : B → Smooth →ₗ[ℝ] Smooth) :
    (j : A ⊕ B) → Ball × Smooth →ₗ[ℝ] Lp ℝ 2 (joinedLinearMeasure μ ν j)
  | Sum.inl a => (joinedSmoothToLp hμ ∘ₗ D a ∘ₗ LinearMap.fst ℝ Ball Smooth :
      Ball × Smooth →ₗ[ℝ] Lp ℝ 2 μ)
  | Sum.inr b => (joinedSmoothToLp hν ∘ₗ D' b ∘ₗ LinearMap.snd ℝ Ball Smooth :
      Ball × Smooth →ₗ[ℝ] Lp ℝ 2 ν)

/-- The slots of a pair of smooth functions: the classes of `D a f` on the ball and of
`D' b F` on the outer interval. -/
@[expose] noncomputable def joinedLinearJet (hμ : ∀ f : Ball, MemLp (f : Cell → ℝ) 2 μ)
    (hν : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 ν) (D : A → Ball →ₗ[ℝ] Ball)
    (D' : B → Smooth →ₗ[ℝ] Smooth) : Ball × Smooth →ₗ[ℝ] JoinedLinearSlots A B μ ν :=
  (WithLp.linearEquiv 2 ℝ ((j : A ⊕ B) → Lp ℝ 2 (joinedLinearMeasure μ ν j))).symm.toLinearMap ∘ₗ
    LinearMap.pi (joinedLinearJetAt hμ hν D D')

theorem joinedLinearJet_inl (hμ : ∀ f : Ball, MemLp (f : Cell → ℝ) 2 μ)
    (hν : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 ν) (D : A → Ball →ₗ[ℝ] Ball)
    (D' : B → Smooth →ₗ[ℝ] Smooth) (z : Ball × Smooth) (a : A) :
    joinedLinearJet hμ hν D D' z (Sum.inl a) = joinedSmoothToLp hμ (D a z.1) := rfl

theorem joinedLinearJet_inr (hμ : ∀ f : Ball, MemLp (f : Cell → ℝ) 2 μ)
    (hν : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 ν) (D : A → Ball →ₗ[ℝ] Ball)
    (D' : B → Smooth →ₗ[ℝ] Smooth) (z : Ball × Smooth) (b : B) :
    joinedLinearJet hμ hν D D' z (Sum.inr b) = joinedSmoothToLp hν (D' b z.2) := rfl

variable (μ ν) in
/-- One slot of the restriction along maps of the indices. -/
@[expose] noncomputable def joinedLinearRestrictAt (e : A' → A) (e' : B' → B) :
    (j : A' ⊕ B') → JoinedLinearSlots A B μ ν →L[ℝ] Lp ℝ 2 (joinedLinearMeasure μ ν j)
  | Sum.inl a => PiLp.proj 2 (fun j : A ⊕ B => Lp ℝ 2 (joinedLinearMeasure μ ν j)) (Sum.inl (e a))
  | Sum.inr b => PiLp.proj 2 (fun j : A ⊕ B => Lp ℝ 2 (joinedLinearMeasure μ ν j)) (Sum.inr (e' b))

/-- The restriction of the slots along maps of the indices. -/
@[expose] noncomputable def joinedLinearRestrict (e : A' → A) (e' : B' → B) :
    JoinedLinearSlots A B μ ν →L[ℝ] JoinedLinearSlots A' B' μ ν :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun j : A' ⊕ B' =>
      Lp ℝ 2 (joinedLinearMeasure μ ν j)).symm : _ →L[ℝ] _) ∘L
    ContinuousLinearMap.pi (joinedLinearRestrictAt μ ν e e')

theorem joinedLinearRestrict_inl (e : A' → A) (e' : B' → B) (u : JoinedLinearSlots A B μ ν)
    (a : A') : joinedLinearRestrict e e' u (Sum.inl a) = u (Sum.inl (e a)) := rfl

theorem joinedLinearRestrict_inr (e : A' → A) (e' : B' → B) (u : JoinedLinearSlots A B μ ν)
    (b : B') : joinedLinearRestrict e e' u (Sum.inr b) = u (Sum.inr (e' b)) := rfl

/-- The restriction of the slots of a smooth pair are the slots of the subfamily. -/
theorem joinedLinearRestrict_jet (hμ : ∀ f : Ball, MemLp (f : Cell → ℝ) 2 μ)
    (hν : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 ν) (D : A → Ball →ₗ[ℝ] Ball)
    (D' : B → Smooth →ₗ[ℝ] Smooth) (e : A' → A) (e' : B' → B) (z : Ball × Smooth) :
    joinedLinearRestrict e e' (joinedLinearJet hμ hν D D' z) =
      joinedLinearJet hμ hν (D ∘ e) (D' ∘ e') z :=
  PiLp.ext fun j => match j with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

end Slots

section Closure

variable {V W V' W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- A bounded map which sends the smooth jets into the closure of the smooth jets maps the
closures into each other. -/
theorem map_mem_joinedHigherSource {jet : V →ₗ[ℝ] W} {jet' : V' →ₗ[ℝ] W'} {T : W →L[ℝ] W'}
    (h : ∀ v, T (jet v) ∈ joinedHigherSource jet') {u : W} (hu : u ∈ joinedHigherSource jet) :
    T u ∈ joinedHigherSource jet' := by
  have h₁ : (joinedHigherSource jet : Set W) ⊆ T ⁻¹' (joinedHigherSource jet' : Set W') := by
    refine closure_minimal ?_ ((LinearMap.range jet').isClosed_topologicalClosure.preimage
      T.continuous)
    rintro _ ⟨v, rfl⟩
    exact h v
  exact h₁ hu

/-- The restriction of a bounded map to subspaces. -/
@[expose] noncomputable def joinedLinearSubspaceMap (P : Submodule ℝ W) (P' : Submodule ℝ W')
    (T : W →L[ℝ] W') (h : ∀ u ∈ P, T u ∈ P') : P →L[ℝ] P' :=
  (T ∘L P.subtypeL).codRestrict P' fun u => h u u.2

theorem coe_joinedLinearSubspaceMap (P : Submodule ℝ W) (P' : Submodule ℝ W') (T : W →L[ℝ] W')
    (h : ∀ u ∈ P, T u ∈ P') (u : P) : (joinedLinearSubspaceMap P P' T h u : W') = T u := rfl

section Extension

variable [CompleteSpace W']

/-- The bounded extension to the closure of the smooth jets of a map given on smooth jets. It
is determined by the map when the map is bounded in the norm of the jets. -/
@[expose] noncomputable def joinedLinearExtend (jet : V →ₗ[ℝ] W) (f : V →ₗ[ℝ] W') :
    joinedHigherSource jet →L[ℝ] W' := f.extendOfNorm (joinedHigherSourceOf jet)

theorem joinedLinearExtend_jet {jet : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] W'} {C : ℝ}
    (h : ∀ v, ‖f v‖ ≤ C * ‖jet v‖) (v : V) :
    joinedLinearExtend jet f (joinedHigherSourceOf jet v) = f v :=
  LinearMap.extendOfNorm_eq (denseRange_joinedHigherSourceOf jet) ⟨C, h⟩ v

theorem norm_joinedLinearExtend_le {jet : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] W'} {C : ℝ}
    (h : ∀ v, ‖f v‖ ≤ C * ‖jet v‖) (u : joinedHigherSource jet) :
    ‖joinedLinearExtend jet f u‖ ≤ C * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_joinedHigherSourceOf jet) C h u

end Extension

end Closure

end NLW
