module

public import NLW.Acoustic.JoinedLinearSeedSolver
public import NLW.Acoustic.SeedTrialOpLimit
public import NLW.Acoustic.SeedSourceActualNorm
import NLW.Acoustic.JoinedLinearSeedOperator
import NLW.Radial.JoinedLinearMainOperator
import NLW.Radial.JoinedLinearDefsLanding
import Mathlib.Tactic.Linarith

/-! # The operator and the source of the solver on smooth fields

The contraction in the proof of Proposition 6.1, with the damping `δ`. Assume that the trial
operators are the limits of joined operators with smooth coefficients (`SeedTrialOpIsLimit`), and
let `v` be a trial field in the trial ball. On a smooth joined field the operators of the sequence
have values which are smooth joined sources, and these converge to the value of the operator of `v`
in the low source space. The source of the solver, if it is given by smooth joined sources, is the
class of their combination.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Slow" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow

namespace JoinedParams

variable {q : JoinedParams} {P₁ : Smooth} {m mid c : ℕ} {y₀ : UnitSphere}

/-- The operator with a small part with smooth coefficients, applied to the jet of a smooth joined
field. -/
theorem seedResidual_fieldOperator_base (E : JoinedSmallOperator) (w : q.fieldSpace) :
    q.fieldOperator P₁ (some y₀) (q.smallField E (some y₀)) (q.baseField 32 (some y₀) w) =
      q.sourceJet 0 (some y₀) (q.smoothOperator P₁ E 0 0 w) := by
  rw [fieldOperator_smallField, ← closedOperator_baseField
    (q.isJetBounded_smoothOperator P₁ E (j := 32) (by norm_num) (some y₀)) w]
  exact (closedOperator_smoothOperator q P₁ E (by norm_num : 1 ≤ 32) (some y₀) _).symm

/-- The value of the joined operator with periodic coefficients on a smooth joined field is a smooth
joined source. The large coefficient is assumed periodic and zero for `κ > K / 2`. -/
theorem seedResidual_operator_mem {E D : JoinedSmallOperator} {k k' : ℕ} {η η' : ℝ}
    (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    (hE : E.Small q k η) (hD : D.Small q k' η') (δ : ℝ) (w : q.fieldSpace) :
    q.smoothOperator P₁ (E + δ • D) 0 0 w ∈ q.sourceSpace := by
  refine q.smoothOperator_mem_sourceSpace hP hP' (E := E + δ • D) ?_ ?_ (τ := 0) ?_ 0 w
  · exact ⟨fun k n => add_mem (hE.outer_periodic.1 k n)
      (Subalgebra.smul_mem _ (hD.outer_periodic.1 k n) δ),
      fun k => add_mem (hE.outer_periodic.2.1 k)
          (Subalgebra.smul_mem _ (hD.outer_periodic.2.1 k) δ),
      add_mem hE.outer_periodic.2.2 (Subalgebra.smul_mem _ hD.outer_periodic.2.2 δ)⟩
  · exact ⟨fun k n => add_mem (hE.ball_periodic.1 k n)
      (Subalgebra.smul_mem _ (hD.ball_periodic.1 k n) δ),
      fun k => add_mem (hE.ball_periodic.2.1 k) (Subalgebra.smul_mem _ (hD.ball_periodic.2.1 k) δ),
      add_mem hE.ball_periodic.2.2 (Subalgebra.smul_mem _ hD.ball_periodic.2.2 δ)⟩
  · rw [abs_zero, mul_zero]
    linarith [q.K_pos]

variable {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
  {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}
  (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b)

/-- The contraction in the proof of Proposition 6.1: along smooth fields which approximate the trial
field `v`, the values of the operators on a smooth joined field `w` converge in the low source space
to the value of the operator of the solver at `v` with the damping `δ`. -/
theorem SeedTheory.seedResidual_tendsto_operator {S D : q.fieldSpace → JoinedSmallOperator}
    (hS : SeedTrialOpIsLimit q m y₀ r S Ev) (hD : SeedTrialOpIsLimit q m y₀ r D Ed) (δ : ℝ)
    {v : q.FieldSlots m (some y₀)} {z : ℕ → q.fieldSpace} (hz : SeedTrialOpApprox q m y₀ r v z)
    (w : q.fieldSpace) :
    Tendsto (fun n => q.toSup _ _ y₀ (q.sourceJet 0 (some y₀)
      (q.smoothOperator P₁ (S (z n) + δ • D (z n)) 0 0 w))) atTop
        (𝓝 (h.solver.operator δ v (q.fieldJet m (some y₀) w))) := by
  have hm : 32 ≤ m := h.le_mid.trans h.mid_le
  have hlow : q.lowerField hm (some y₀) (q.baseField m (some y₀) w) = q.baseField 32 (some y₀) w :=
    Subtype.ext (q.lowerFieldSlots_jet hm (some y₀) w)
  have hval : h.solver.operator δ v (q.fieldJet m (some y₀) w) = q.toSup _ _ y₀
      (q.fieldOperator P₁ (some y₀) (Ev v + δ • Ed v) (q.baseField 32 (some y₀) w)) := by
    have e := slotOperator_sum hm P₁ (Ev v) (Ed v) δ (q.baseField m (some y₀) w)
    rw [hlow] at e
    exact e
  have hlim : Tendsto (fun n => q.smallField (S (z n) + δ • D (z n)) (some y₀)) atTop
      (𝓝 (Ev v + δ • Ed v)) := by
    simp only [smallField_add_smul]
    exact (hS v z hz).add ((hD v z hz).const_smul δ)
  have hop : Tendsto (fun n =>
      q.fieldOperator P₁ (some y₀) (q.smallField (S (z n) + δ • D (z n)) (some y₀))
      (q.baseField 32 (some y₀) w)) atTop
        (𝓝 (q.fieldOperator P₁ (some y₀) (Ev v + δ • Ed v) (q.baseField 32 (some y₀) w))) := by
    have h₁ := ((ContinuousLinearMap.apply ℝ (q.SourceSlots 0 (some y₀))
      (q.baseField 32 (some y₀) w)).continuous.tendsto _).comp hlim
    have h₂ := h₁.const_add (q.fieldOperator P₁ (some y₀) 0 (q.baseField 32 (some y₀) w))
    rw [q.fieldOperator_apply P₁ (some y₀) (Ev v + δ • Ed v)]
    exact h₂.congr fun n => (q.fieldOperator_apply P₁ (some y₀) _ _).symm
  rw [hval]
  exact (((q.toSup _ _ y₀).continuous.tendsto _).comp hop).congr fun n =>
    congrArg (q.toSup _ _ y₀) (seedResidual_fieldOperator_base _ w)

/-- The source of the solver with the damping `δ`, if the two sources are smooth joined sources. -/
theorem SeedTheory.seedResidual_source {s₀ s₁ : q.sourceSpace} (hs₀ : src = q.seedSourceOf m y₀ s₀)
    (hs₁ : chirp = q.seedSourceOf m y₀ s₁) (δ : ℝ) :
    h.solver.inject (h.solver.source + δ • h.solver.chirp) =
      q.toSup _ _ y₀ (q.sourceJet 0 (some y₀) ((s₀ : Ball × Smooth) +
          δ • (s₁ : Ball × Smooth))) := by
  subst hs₀ hs₁
  have h₁ : (q.ofSupSource m y₀ (q.seedSourceOf m y₀ s₀ + δ • q.seedSourceOf m y₀ s₁) :
      q.SourceSlots m (some y₀)) =
        q.sourceJet m (some y₀) ((s₀ : Ball × Smooth) + δ • (s₁ : Ball × Smooth)) := by
    rw [map_add, map_smul, map_add, map_smul]
    rfl
  change q.lowSource m y₀ (q.ofSupSource m y₀ _) = _
  rw [lowSource_apply]
  exact congrArg (q.toSup _ _ y₀)
      ((congrArg (q.lowerSourceSlots (Nat.zero_le m) (some y₀)) h₁).trans
    (q.lowerSourceSlots_jet (Nat.zero_le m) (some y₀) _))

end JoinedParams

end NLW
