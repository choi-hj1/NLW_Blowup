module

public import NLW.Radial.JoinedLinearDefsMeasure
import all NLW.Radial.JoinedHighOrderActualFields

/-! # Definitions of the spaces of joined fields and sources

Section 5.1. A joined field is a pair of a smooth function on the ball and a smooth function of the
outer variables, periodic in the torus variables, which represent the same field near the interface;
the outer function vanishes at `x_- = -3 K / ε`. A joined source is a pair with the corresponding
relation for sources on the unit sphere and no boundary condition. The slots of order `j` of a field
are the derivatives of order at most `j` of the field and of its first derivatives, in local frames
of bounded geometry; those of a source are its derivatives of order at most `j`. The Hilbert spaces
`Field j` and `Source j` are the closures of the smooth jets, and the norms `𝒳_j` and `ℋ_j` (`𝒴_j`
in the paper) are read in the measure of each center.

This is a definitions module: it defines these spaces, jets, restrictions to lower order and norms.
Its theorems are elementary identities (membership, restriction of jets, coercions). It proves no
estimate.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

/-- The smooth joined fields. -/
@[expose] noncomputable def fieldSpace : Submodule ℝ (Ball × Smooth) where
  carrier := {z | z.1 ∈ joinedLinearBallPeriodic ∧ z.2 ∈ smallPeriodic ∧
    z ∈ joinedAdmissible q.left q.overlap q.transition}
  add_mem' {z w} hz hw := by
    refine ⟨add_mem hz.1 hw.1, add_mem hz.2.1 hw.2.1, fun y => ?_, fun y hy => ?_⟩
    · change (z.2 : Outer → ℝ) _ + (w.2 : Outer → ℝ) _ = 0
      rw [hz.2.2.1 y, hw.2.2.1 y, add_zero]
    · have h₁ : (z.2 - q.transition z.1 : Outer → ℝ) y = 0 := hz.2.2.2 y hy
      have h₂ : (w.2 - q.transition w.1 : Outer → ℝ) y = 0 := hw.2.2.2 y hy
      have h : z.2 + w.2 - q.transition (z.1 + w.1) =
          (z.2 - q.transition z.1) + (w.2 - q.transition w.1) := by
        rw [map_add, add_sub_add_comm]
      change ((z.2 + w.2 - q.transition (z.1 + w.1) : Smooth) : Outer → ℝ) y = 0
      rw [h]
      change (z.2 - q.transition z.1 : Outer → ℝ) y + (w.2 - q.transition w.1 : Outer → ℝ) y = 0
      rw [h₁, h₂, add_zero]
  zero_mem' := by
    refine ⟨zero_mem _, zero_mem _, fun y => rfl, fun y hy => ?_⟩
    change ((0 - q.transition 0 : Smooth) : Outer → ℝ) y = 0
    rw [map_zero, sub_zero]
    rfl
  smul_mem' c z hz := by
    refine ⟨joinedLinearBallPeriodic.smul_mem hz.1 c, smallPeriodic.smul_mem hz.2.1 c,
      fun y => ?_, fun y hy => ?_⟩
    · change c * (z.2 : Outer → ℝ) _ = 0
      rw [hz.2.2.1 y, mul_zero]
    · have h₁ : (z.2 - q.transition z.1 : Outer → ℝ) y = 0 := hz.2.2.2 y hy
      change ((c • z.2 - q.transition (c • z.1) : Smooth) : Outer → ℝ) y = 0
      rw [map_smul, ← smul_sub]
      change c * (z.2 - q.transition z.1 : Outer → ℝ) y = 0
      rw [h₁, mul_zero]

theorem mem_fieldSpace {z : Ball × Smooth} : z ∈ q.fieldSpace ↔ z.1 ∈ joinedLinearBallPeriodic ∧
    z.2 ∈ smallPeriodic ∧ z ∈ joinedAdmissible q.left q.overlap q.transition := Iff.rfl

/-- The additive group of the joined fields, as a shortcut for the instance search. -/
noncomputable instance (priority := high) _root_.NLW.JoinedLinearDefsSpace.fieldAddCommGroup :
    AddCommGroup q.fieldSpace := Submodule.addCommGroup _

/-- The smooth joined sources. -/
@[expose] noncomputable def sourceSpace : Submodule ℝ (Ball × Smooth) where
  carrier := {h | h.1 ∈ joinedLinearBallPeriodic ∧ h.2 ∈ smallPeriodic ∧
    ∀ z : Outer, z.1 ∈ q.overlap → ‖z.2.2‖ = 1 →
      (h.2 : Outer → ℝ) z = (q.sourceTransition h.1 : Outer → ℝ) z}
  add_mem' {g h} hg hh := by
    refine ⟨add_mem hg.1 hh.1, add_mem hg.2.1 hh.2.1, fun z hz hy => ?_⟩
    change (g.2 : Outer → ℝ) z + (h.2 : Outer → ℝ) z = (q.sourceTransition (g.1 + h.1) : Outer → ℝ) z
    rw [hg.2.2 z hz hy, hh.2.2 z hz hy, map_add]
    rfl
  zero_mem' := by
    refine ⟨zero_mem _, zero_mem _, fun z _ _ => ?_⟩
    change (0 : ℝ) = (q.sourceTransition 0 : Outer → ℝ) z
    rw [map_zero]
    rfl
  smul_mem' c h hh := by
    refine ⟨joinedLinearBallPeriodic.smul_mem hh.1 c, smallPeriodic.smul_mem hh.2.1 c,
      fun z hz hy => ?_⟩
    change c * (h.2 : Outer → ℝ) z = (q.sourceTransition (c • h.1) : Outer → ℝ) z
    rw [hh.2.2 z hz hy, map_smul]
    rfl

theorem mem_sourceSpace {h : Ball × Smooth} : h ∈ q.sourceSpace ↔
    h.1 ∈ joinedLinearBallPeriodic ∧ h.2 ∈ smallPeriodic ∧
      ∀ z : Outer, z.1 ∈ q.overlap → ‖z.2.2‖ = 1 →
        (h.2 : Outer → ℝ) z = (q.sourceTransition h.1 : Outer → ℝ) z := Iff.rfl

/-- The additive group of the joined sources, as a shortcut for the instance search. -/
noncomputable instance (priority := high) _root_.NLW.JoinedLinearDefsSpace.sourceAddCommGroup :
    AddCommGroup q.sourceSpace := Submodule.addCommGroup _

/-- The fields `∂_x`, `∂_Ω = Ω · ∂_Θ` and the rotations divided by `J / ε`. -/
@[expose] noncomputable def outerField : Option (Option (Fin 3)) → Derivation ℝ Smooth Smooth
  | none => joinedSmoothRadial
  | some none => q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) +
      q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1)
  | some (some i) => joinedSmoothLetter q.S (Sum.inr i)

/-- The components of a field on the ball: `f`, `∂_τ f` and `E_i f`. -/
@[expose] noncomputable def ballComponent : Option (Option (Fin 3)) → Ball →ₗ[ℝ] Ball
  | none => LinearMap.id
  | some b => (q.ballField b).toLinearMap

/-- The components of a field on the outer interval: `F`, `F_x`, `∂_Ω F` and the scaled rotations of
`F`. -/
@[expose] noncomputable def outerComponent : Option (Option (Option (Fin 3))) → Smooth →ₗ[ℝ] Smooth
  | none => LinearMap.id
  | some k => (q.outerField k).toLinearMap

/-- The indices on the ball of the slots of order `j` of a field. -/
abbrev _root_.NLW.JoinedLinearBallIndex (j : ℕ) : Type :=
  JoinedLinearWord Letters j × Option (Option (Fin 3))

/-- The indices on the outer interval of the slots of order `j` of a field. -/
abbrev _root_.NLW.JoinedLinearOuterIndex (j : ℕ) : Type :=
  JoinedLinearWord (Option Letters) j × Option (Option (Option (Fin 3)))

/-- The slots of order `j` of a field, in the measure of the center `i₀`. -/
abbrev FieldSlots (j : ℕ) (i₀ : Option UnitSphere) : Type :=
  JoinedLinearSlots (JoinedLinearBallIndex j) (JoinedLinearOuterIndex j)
    (q.ballMeasure i₀) (q.outerMeasure i₀)

/-- The slots of order `j` of a source, in the measure of the center `i₀`. -/
abbrev SourceSlots (j : ℕ) (i₀ : Option UnitSphere) : Type :=
  JoinedLinearSlots (JoinedLinearWord Letters j) (JoinedLinearWord (Option Letters) j)
    (q.ballMeasure i₀) (q.outerMeasure i₀)

/-- The derivatives of order at most `j` of the components of a pair of smooth functions. -/
@[expose] noncomputable def pairFieldJet (j : ℕ) (i₀ : Option UnitSphere) :
    Ball × Smooth →ₗ[ℝ] q.FieldSlots j i₀ :=
  joinedLinearJet (q.ballMeasure_memLp i₀) (q.outerMeasure_memLp i₀)
    (fun a => a.1.map joinedLinearBallLetter ∘ₗ q.ballComponent a.2)
    (fun b => b.1.map q.outerLetter ∘ₗ q.outerComponent b.2)

/-- The jet of order `j` of a smooth joined field. -/
@[expose] noncomputable def fieldJet (j : ℕ) (i₀ : Option UnitSphere) :
    q.fieldSpace →ₗ[ℝ] q.FieldSlots j i₀ := q.pairFieldJet j i₀ ∘ₗ q.fieldSpace.subtype

/-- The derivatives of order at most `j` of a pair of smooth functions. -/
@[expose] noncomputable def sourceJet (j : ℕ) (i₀ : Option UnitSphere) :
    Ball × Smooth →ₗ[ℝ] q.SourceSlots j i₀ :=
  joinedLinearJet (q.ballMeasure_memLp i₀) (q.outerMeasure_memLp i₀)
    (fun a => a.map joinedLinearBallLetter) (fun b => b.map q.outerLetter)

/-- The jet of order `j` of a smooth joined source. -/
@[expose] noncomputable def smoothSourceJet (j : ℕ) (i₀ : Option UnitSphere) :
    q.sourceSpace →ₗ[ℝ] q.SourceSlots j i₀ := q.sourceJet j i₀ ∘ₗ q.sourceSpace.subtype

/-- The Hilbert space of joined fields of order `j`. -/
noncomputable abbrev Field (j : ℕ) (i₀ : Option UnitSphere) : Submodule ℝ (q.FieldSlots j i₀) :=
  joinedHigherSource (V := q.fieldSpace) (q.fieldJet j i₀)

/-- The Hilbert space of joined sources of order `j`. -/
noncomputable abbrev Source (j : ℕ) (i₀ : Option UnitSphere) : Submodule ℝ (q.SourceSlots j i₀) :=
  joinedHigherSource (V := q.sourceSpace) (q.smoothSourceJet j i₀)

section Lower

variable {j j' : ℕ} (h : j' ≤ j) (i₀ : Option UnitSphere)

/-- The slots of order `j'` among those of order `j` of a field. -/
@[expose] noncomputable def lowerFieldSlots : q.FieldSlots j i₀ →L[ℝ] q.FieldSlots j' i₀ :=
  joinedLinearRestrict (fun a => (a.1.lift h, a.2)) (fun b => (b.1.lift h, b.2))

/-- The slots of order `j'` among those of order `j` of a source. -/
@[expose] noncomputable def lowerSourceSlots : q.SourceSlots j i₀ →L[ℝ] q.SourceSlots j' i₀ :=
  joinedLinearRestrict (fun a => a.lift h) (fun b => b.lift h)

theorem lowerFieldSlots_jet (z : q.fieldSpace) :
    q.lowerFieldSlots h i₀ (q.fieldJet j i₀ z) = q.fieldJet j' i₀ z :=
  joinedLinearRestrict_jet _ _ _ _ _ _ _

theorem lowerSourceSlots_jet (z : Ball × Smooth) :
    q.lowerSourceSlots h i₀ (q.sourceJet j i₀ z) = q.sourceJet j' i₀ z :=
  joinedLinearRestrict_jet _ _ _ _ _ _ _

theorem lowerSourceSlots_smoothJet (z : q.sourceSpace) :
    q.lowerSourceSlots h i₀ (q.smoothSourceJet j i₀ z) = q.smoothSourceJet j' i₀ z :=
  q.lowerSourceSlots_jet h i₀ z

/-- A field of order `j` as a field of the lower order `j'`. -/
@[expose] noncomputable def lowerField : q.Field j i₀ →L[ℝ] q.Field j' i₀ :=
  joinedLinearSubspaceMap (q.Field j i₀) (q.Field j' i₀) (q.lowerFieldSlots h i₀) fun _ hu =>
    map_mem_joinedHigherSource (V := q.fieldSpace) (V' := q.fieldSpace) (fun z => by
      rw [q.lowerFieldSlots_jet h i₀ z]
      exact (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j' i₀) z).2) hu

/-- A source of order `j` as a source of the lower order `j'`. -/
@[expose] noncomputable def lowerSource : q.Source j i₀ →L[ℝ] q.Source j' i₀ :=
  joinedLinearSubspaceMap (q.Source j i₀) (q.Source j' i₀) (q.lowerSourceSlots h i₀) fun _ hu =>
    map_mem_joinedHigherSource (V := q.sourceSpace) (V' := q.sourceSpace) (fun z => by
      rw [q.lowerSourceSlots_smoothJet h i₀ z]
      exact (joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet j' i₀) z).2) hu

theorem coe_lowerField (u : q.Field j i₀) :
    (q.lowerField h i₀ u : q.FieldSlots j' i₀) = q.lowerFieldSlots h i₀ u := rfl

theorem coe_lowerSource (u : q.Source j i₀) :
    (q.lowerSource h i₀ u : q.SourceSlots j' i₀) = q.lowerSourceSlots h i₀ u := rfl

end Lower

section Norms

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A slot in the measure of the center `i₀`, read in the measure of the center `i`. -/
@[expose] noncomputable def reweight (i₀ i : Option UnitSphere) : (s : A ⊕ B) →
    Lp ℝ 2 (joinedLinearMeasure (q.ballMeasure i₀) (q.outerMeasure i₀) s) →L[ℝ]
      Lp ℝ 2 (joinedLinearMeasure (q.ballMeasure i) (q.outerMeasure i) s)
  | Sum.inl _ => (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (q.ballMeasure_le i i₀) :
      Lp ℝ 2 (q.ballMeasure i₀) →L[ℝ] Lp ℝ 2 (q.ballMeasure i))
  | Sum.inr _ => (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (q.outerMeasure_le i i₀) :
      Lp ℝ 2 (q.outerMeasure i₀) →L[ℝ] Lp ℝ 2 (q.outerMeasure i))

/-- The norm with the weight of the center `i` of a family of slots: the sum of the `L²` norms
of the slots. It is `seedJoinedCenterNorm` for the maps `reweight i₀`. -/
@[expose] noncomputable def slotNorm {i₀ : Option UnitSphere} (i : Option UnitSphere)
    (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) : ℝ :=
  seedJoinedCenterNorm (q.reweight i₀) i u

/-- The norm `𝒳_j` with the weight of the center `i`. -/
@[expose] noncomputable def fieldNorm {j : ℕ} {i₀ : Option UnitSphere} (i : Option UnitSphere)
    (u : q.FieldSlots j i₀) : ℝ := q.slotNorm i u

/-- The norm `ℋ_j` with the weight of the center `i`. -/
@[expose] noncomputable def sourceNorm {j : ℕ} {i₀ : Option UnitSphere} (i : Option UnitSphere)
    (h : q.SourceSlots j i₀) : ℝ := q.slotNorm i h

end Norms

end JoinedParams

end NLW
