module

public import NLW.Acoustic.BaseFamilySeedCoreSolver
public import NLW.Acoustic.JoinedLinearSeedSpaces
public import NLW.Radial.JoinedLinearMainAt

import NLW.Radial.JoinedLinearMainLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The solver of the seed from the joined linear theory

The contraction in the proof of Proposition 6.1. The linear inverse of Proposition 5.3 for the
operator of each trial field gives the solver of the contraction. The file constructs it under the
hypotheses `SeedTheory`. The core is the closed space of joined fields of order `m`, stored in the
measure of a center `y₀`. The trial ball and the source norms use the localized weights of all
centers of the sphere, and not the weight one. The estimate at the intermediate order is the inverse
at that order and the uniqueness from the estimate of order zero. -/

public section

noncomputable section

open MeasureTheory Set

namespace NLW

local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))

namespace JoinedParams

/-- The measure of a slot for the localized weight of a center. -/
@[expose] def centerMeasure (q : JoinedParams) (A B : Type) (y : UnitSphere) (s : A ⊕ B) :
    Measure (JoinedLinearDomain s) :=
  joinedLinearMeasure (q.ballMeasure (some y)) (q.outerMeasure (some y)) s

/-- The trial ball: joined fields of order `m` with all localized norms at most `r`. -/
@[expose] def seedBall (q : JoinedParams) (m : ℕ) (y₀ : UnitSphere) (r : ℝ) :
    Set (q.FieldSlots m (some y₀)) :=
  seedCoreBall (fun _ => ℝ) (joinedLinearMeasure (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀)))
    (ν := q.centerMeasure (JoinedLinearBallIndex m) (JoinedLinearOuterIndex m)) (q.Field m (some y₀))
      (fun y => q.reweight (some y₀) (some y)) r

theorem mem_seedBall {q : JoinedParams} {m : ℕ} {y₀ : UnitSphere} {r : ℝ}
    {u : q.FieldSlots m (some y₀)} : u ∈ q.seedBall m y₀ r ↔
      u ∈ q.Field m (some y₀) ∧ ∀ y : UnitSphere, q.fieldNorm (some y) u ≤ r := Iff.rfl

/-- The number of slots of a source of order `j`. -/
@[expose] def sourceCard (j : ℕ) : ℝ :=
  Fintype.card (JoinedLinearWord Letters j ⊕ JoinedLinearWord (Option Letters) j)

/-- The contraction in the proof of Proposition 6.1: the hypotheses for the solver at fixed
parameters. `Ev v` is the small part of the operator of the trial field `v` and `Ed v` its change
with the damping, both as operators from fields of order `32` to the slots of order zero. The first
four fields fix the orders, the radius and the damping bound. The field `linear` is the conclusion
of Proposition 5.3 for each of these operators, with the loss `ε ^ (-c)` and the damping at most
`cap`. The next three are the smallness conditions of the contraction. The last four are the
Lipschitz bounds of the coefficients in the low norm and in the intermediate norm, and the bound of
the damping term. All norms with a supremum use the localized weights only. The intermediate source
norm is the one of the center `y₀`. -/
structure SeedTheory (q : JoinedParams) (P₁ : Smooth) (m mid c : ℕ) (y₀ : UnitSphere)
    (Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀))
    (src chirp : q.SupSource m y₀) (r cap t t' d b : ℝ) : Prop where
  le_mid : 32 ≤ mid
  mid_le : mid ≤ m
  radius_pos : 0 < r
  cap_pos : 0 < cap
  linear : ∀ δ ∈ Icc 0 cap, ∀ v ∈ q.seedBall m y₀ r,
    Nonempty (JoinedLinearAt q P₁ m c (some y₀) (Ev v + δ • Ed v))
  source_small : q.ε⁻¹ ^ c * ‖src‖ ≤ r / 2
  trial_small : q.ε⁻¹ ^ c * t ≤ 1 / 4
  mid_small : q.ε⁻¹ ^ c * sourceCard mid * t' ≤ 1 / 2
  bound_nonneg : 0 ≤ b
  trial_lipschitz : ∀ v ∈ q.seedBall m y₀ r, ∀ w ∈ q.seedBall m y₀ r,
    ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
      ∀ y : UnitSphere, q.sourceNorm (some y)
        ((Ev w - Ev v) (q.lowerField (le_mid.trans mid_le) (some y₀) u)) ≤
          t * q.supNorm (q.lowerFieldSlots (Nat.zero_le m) (some y₀) (v - w))
  damping_lipschitz : ∀ v ∈ q.seedBall m y₀ r, ∀ w ∈ q.seedBall m y₀ r,
    ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
      ∀ y : UnitSphere, q.sourceNorm (some y)
        ((Ed w - Ed v) (q.lowerField (le_mid.trans mid_le) (some y₀) u)) ≤
          d * q.supNorm (q.lowerFieldSlots (Nat.zero_le m) (some y₀) (v - w))
  trial_mid : ∀ v ∈ q.seedBall m y₀ r, ∀ w ∈ q.seedBall m y₀ r,
    ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
      ∃ g : q.Source mid (some y₀),
        (Ev w - Ev v) (q.lowerField (le_mid.trans mid_le) (some y₀) u) =
            q.lowerSourceSlots (Nat.zero_le mid) (some y₀) g ∧
          ‖g‖ ≤ t' * ‖q.lowerFieldSlots mid_le (some y₀) (v - w)‖
  chirp_mid : ∀ v ∈ q.seedBall m y₀ r,
    ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
      ∃ g : q.Source mid (some y₀),
        q.lowerSourceSlots (Nat.zero_le m) (some y₀) (q.ofSupSource m y₀ chirp) -
            Ed v (q.lowerField (le_mid.trans mid_le) (some y₀) u) =
          q.lowerSourceSlots (Nat.zero_le mid) (some y₀) g ∧ ‖g‖ ≤ b

section Solver

variable {q : JoinedParams} {P₁ : Smooth} {m mid c : ℕ} {y₀ : UnitSphere}
  {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
  {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}

theorem fieldOperator_apply (P₁ : Smooth) (i₀ : Option UnitSphere)
    (A : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀) (u : q.Field 32 i₀) :
    q.fieldOperator P₁ i₀ A u = q.fieldOperator P₁ i₀ 0 u + A u := by
  change _ + A u = (_ + (0 : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀) u) + A u
  rw [show (0 : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀) u = 0 from rfl, add_zero]

/-- The operator of the solver on the core. -/
theorem slotOperator_sum (hm : 32 ≤ m) (P₁ : Smooth)
    (A D : q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)) (δ : ℝ) (u : q.Field m (some y₀)) :
    (q.slotOperator y₀ hm (q.fieldOperator P₁ (some y₀) 0) + q.slotOperator y₀ hm A +
        δ • q.slotOperator y₀ hm D) (u : q.FieldSlots m (some y₀)) =
      q.toSup _ _ y₀ (q.fieldOperator P₁ (some y₀) (A + δ • D) (q.lowerField hm (some y₀) u)) := by
  change q.slotOperator y₀ hm _ _ + q.slotOperator y₀ hm A _ + δ • q.slotOperator y₀ hm D _ = _
  rw [slotOperator_coe, slotOperator_coe, slotOperator_coe, fieldOperator_apply P₁ (some y₀) (A + δ • D),
    ← map_smul, ← map_add, ← map_add, add_assoc]
  rfl

theorem slotOperator_sub (hm : 32 ≤ m) (A D : q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀))
    (u : q.Field m (some y₀)) :
    (q.slotOperator y₀ hm A - q.slotOperator y₀ hm D) (u : q.FieldSlots m (some y₀)) =
      q.toSup _ _ y₀ ((A - D) (q.lowerField hm (some y₀) u)) := by
  change q.slotOperator y₀ hm A _ - q.slotOperator y₀ hm D _ = _
  rw [slotOperator_coe, slotOperator_coe, ← map_sub]
  rfl

/-- The intermediate slots of a joined field are those of the inverse of order `mid`, if the
operator maps the field to a source of this order. This is the uniqueness from the estimate of order
zero. -/
theorem _root_.NLW.JoinedLinearAt.lowerField_eq_solve {i₀ : Option UnitSphere}
    {A : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀} (T : JoinedLinearAt q P₁ m c i₀ A) (hmid : 32 ≤ mid)
    (hm : mid ≤ m) {u : q.Field m i₀} {g : q.Source mid i₀}
    (h : q.fieldOperator P₁ i₀ A (q.lowerField (hmid.trans hm) i₀ u) =
      q.lowerSourceSlots (Nat.zero_le mid) i₀ g) : q.lowerField hm i₀ u = T.solve mid g := by
  refine q.lowerField_injective hmid i₀ (q.lowerField_injective (Nat.zero_le 32) i₀ ?_)
  rw [lowerField_lowerField hm hmid u, ← sub_eq_zero, ← map_sub]
  have h₁ : q.fieldOperator P₁ i₀ A (q.lowerField (hmid.trans hm) i₀ u -
      q.lowerField hmid i₀ (T.solve mid g)) = 0 := by
    rw [map_sub, h, T.solve_eq mid hmid hm g]
    exact sub_self _
  have h₂ := T.apriori (q.lowerField (hmid.trans hm) i₀ u - q.lowerField hmid i₀ (T.solve mid g)) i₀
  rw [h₁, show q.sourceNorm i₀ (0 : q.SourceSlots 0 i₀) = 0 from q.slotNorm_zero i₀, mul_zero] at h₂
  exact Subtype.ext (norm_eq_zero.1 (le_antisymm ((q.norm_le_slotNorm _).trans h₂) (norm_nonneg _)))

open Classical in
/-- The inverse of the operator of the trial field `v` with damping `δ` on the sources of order `m`.
-/
@[expose] def SeedTheory.solve (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b) (δ : ℝ)
    (v : q.FieldSlots m (some y₀)) (g : q.SupSource m y₀) : q.Field m (some y₀) :=
  if hv : δ ∈ Icc 0 cap ∧ v ∈ q.seedBall m y₀ r then
    (Classical.choice (h.linear δ hv.1 v hv.2)).solve m (q.ofSupSource m y₀ g) else 0

theorem SeedTheory.solve_spec (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b) {δ : ℝ}
    (hδ : δ ∈ Icc 0 cap) {v : q.FieldSlots m (some y₀)} (hv : v ∈ q.seedBall m y₀ r)
    (g : q.SupSource m y₀) :
    q.fieldOperator P₁ (some y₀) (Ev v + δ • Ed v) (q.lowerField (h.le_mid.trans h.mid_le) (some y₀)
        (h.solve δ v g)) =
      q.lowerSourceSlots (Nat.zero_le m) (some y₀) (q.ofSupSource m y₀ g) ∧
    ∀ y : UnitSphere, q.fieldNorm (some y) (h.solve δ v g : q.FieldSlots m (some y₀)) ≤
      q.ε⁻¹ ^ c * ‖g‖ := by
  have hm := h.le_mid.trans h.mid_le
  have e : h.solve δ v g = (Classical.choice (h.linear δ hδ v hv)).solve m (q.ofSupSource m y₀ g) :=
    dite_eq_left ⟨hδ, hv⟩
  rw [e]
  exact ⟨(Classical.choice (h.linear δ hδ v hv)).solve_eq m hm le_rfl _, fun y =>
    ((Classical.choice (h.linear δ hδ v hv)).solve_le m (Or.inr hm) le_rfl (some y) _).trans
      (mul_le_mul_of_nonneg_left (sourceNorm_ofSupSource_le y g)
        (pow_nonneg (inv_nonneg.2 q.eps_pos.le) c))⟩

/-- The contraction in the proof of Proposition 6.1: the solver of the seed from the joined linear
theory at fixed parameters. -/
@[expose] def SeedTheory.solver (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b) :
    SeedCoreSolver (fun _ => ℝ)
      (joinedLinearMeasure (A := JoinedLinearBallIndex m) (B := JoinedLinearOuterIndex m)
        (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀)))
      (q.centerMeasure (JoinedLinearBallIndex m) (JoinedLinearOuterIndex m)) (q.Field m (some y₀))
      (q.FieldSlots 0 (some y₀)) (q.FieldSlots mid (some y₀)) (q.SupSource m y₀)
      (q.Source mid (some y₀)) (q.SupSourceSlots 0 y₀) where
  core_closed := q.isClosed_field m (some y₀)
  weight y := q.reweight (some y₀) (some y)
  ref := y₀
  ref_norm s v := q.norm_reweight_self s v
  radius := r
  radius_pos := h.radius_pos
  forget := q.lowerFieldSlots (Nat.zero_le m) (some y₀)
  lowNorm := q.supNorm
  comparison := (q.exists_supNorm_le _ _ (some y₀)).choose
  norm_le_lowNorm := norm_le_supNorm
  lowNorm_le_norm := (q.exists_supNorm_le _ _ (some y₀)).choose_spec.2
  forget_injective u hu h₀ := congrArg Subtype.val ((injective_iff_map_eq_zero _).1
    (q.lowerField_injective (Nat.zero_le m) (some y₀)) ⟨u, hu⟩ (Subtype.ext h₀))
  frozen := q.slotOperator y₀ (h.le_mid.trans h.mid_le) (q.fieldOperator P₁ (some y₀) 0)
  trial v := q.slotOperator y₀ (h.le_mid.trans h.mid_le) (Ev v)
  damping v := q.slotOperator y₀ (h.le_mid.trans h.mid_le) (Ed v)
  inject := (q.lowSource m y₀).comp (q.ofSupSource m y₀)
  source := src
  chirp := chirp
  solve δ v g := h.solve δ v g
  cap := cap
  high := q.ε⁻¹ ^ c
  low := q.ε⁻¹ ^ c
  trialLip := t
  dampingLip := d
  cap_pos := h.cap_pos
  high_nonneg := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
  low_nonneg := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
  source_small := h.source_small
  trial_small := h.trial_small
  solve_eq δ hδ v hv g := by
    rw [slotOperator_sum, (h.solve_spec hδ hv g).1]
    rfl
  solve_mem δ _ v _ g := (h.solve δ v g).2
  solve_high δ hδ v hv g y := (h.solve_spec hδ hv g).2 y
  low_estimate δ hδ v hv u hu := by
    obtain ⟨T⟩ := h.linear δ hδ v hv
    have e := slotOperator_sum (h.le_mid.trans h.mid_le) P₁ (Ev v) (Ed v) δ (⟨u, hu⟩ : q.Field m (some y₀))
    rw [e, norm_toSup]
    refine supNorm_le (mul_nonneg (pow_nonneg (inv_nonneg.2 q.eps_pos.le) c) (supNorm_nonneg _))
      fun y => ?_
    have h₁ := T.apriori (q.lowerField (h.le_mid.trans h.mid_le) (some y₀) ⟨u, hu⟩) (some y)
    rw [lowerField_lowerField] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (slotNorm_le_supNorm y _)
      (pow_nonneg (inv_nonneg.2 q.eps_pos.le) c))
  trial_lipschitz v hv w hw u hu := by
    have : Nonempty UnitSphere := ⟨y₀⟩
    have e := slotOperator_sub (h.le_mid.trans h.mid_le) (Ev w) (Ev v) (⟨u, hu.1⟩ : q.Field m (some y₀))
    rw [e, norm_toSup]
    exact ciSup_le fun y => h.trial_lipschitz v hv w hw ⟨u, hu.1⟩ hu y
  damping_lipschitz v hv w hw u hu := by
    have : Nonempty UnitSphere := ⟨y₀⟩
    have e := slotOperator_sub (h.le_mid.trans h.mid_le) (Ed w) (Ed v) (⟨u, hu.1⟩ : q.Field m (some y₀))
    rw [e, norm_toSup]
    exact ciSup_le fun y => h.damping_lipschitz v hv w hw ⟨u, hu.1⟩ hu y
  mid := q.lowerFieldSlots h.mid_le (some y₀)
  injectMid := q.lowSource mid y₀
  midGain := q.ε⁻¹ ^ c * sourceCard mid
  midLip := t'
  midBound := b
  midGain_nonneg := mul_nonneg (pow_nonneg (inv_nonneg.2 q.eps_pos.le) c) (Nat.cast_nonneg _)
  midBound_nonneg := h.bound_nonneg
  mid_small := h.mid_small
  mid_estimate δ hδ v hv u hu g hg := by
    obtain ⟨T⟩ := h.linear δ hδ v hv
    have e := slotOperator_sum (h.le_mid.trans h.mid_le) P₁ (Ev v) (Ed v) δ (⟨u, hu⟩ : q.Field m (some y₀))
    have h₁ := toSup_injective (e.symm.trans hg)
    have h₂ := T.lowerField_eq_solve h.le_mid h.mid_le h₁
    have h₃ := T.solve_le mid (Or.inr h.le_mid) h.mid_le (some y₀) g
    rw [← h₂] at h₃
    refine (q.norm_le_slotNorm _).trans (h₃.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (q.slotNorm_self_le _) (pow_nonneg (inv_nonneg.2 q.eps_pos.le) c)
  trial_mid v hv w hw u hu := by
    obtain ⟨g, hg, hb⟩ := h.trial_mid v hv w hw ⟨u, hu.1⟩ hu
    exact ⟨g, (slotOperator_sub (h.le_mid.trans h.mid_le) (Ev w) (Ev v)
      (⟨u, hu.1⟩ : q.Field m (some y₀))).trans (congrArg _ hg), hb⟩
  chirp_mid v hv u hu := by
    obtain ⟨g, hg, hb⟩ := h.chirp_mid v hv ⟨u, hu.1⟩ hu
    refine ⟨g, Eq.trans ?_ (congrArg (q.toSup _ _ y₀) hg), hb⟩
    rw [map_sub]
    exact congrArg₂ (· - ·) rfl (q.slotOperator_coe y₀ (h.le_mid.trans h.mid_le) (Ed v) ⟨u, hu.1⟩)

end Solver

end JoinedParams

end NLW
