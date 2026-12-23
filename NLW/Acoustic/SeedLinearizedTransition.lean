module

public import NLW.Acoustic.SeedLinearizedBallPart
public import NLW.Acoustic.SeedLinearizedCorrection
public import NLW.Acoustic.SeedTrialOpWaveShift
public import NLW.Acoustic.JoinedLinearLineOperator
import NLW.Acoustic.SeedTrialOpFarSmall
import NLW.Acoustic.SeedTrialOpOuterSmall
import all NLW.Acoustic.SeedTrialOpWaveShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The small part of the true linearization and the change of representation

Sections 5.1 and 6.5. The small part of the shifted linearization is the sum of the operator of the
trial field, of its correction on the outer interval, of the change of the large coefficient and of
the part on the ball with its outer representation. The outer formula and the ball formula of this
operator agree in the overlap for every smooth field: the first three operators vanish there, and
the last one is defined by the change of representation. This is the condition
`JoinedSmallOperator.LineTransition`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

section Definition

/-- Section 6.5: the small part of the linearization at the seed with the correction `A` and the
trial field `u`, with the damping `δ` and the shift `γ`, for the large coefficient `P₁`. -/
@[expose] noncomputable def seedLinearizedOperator (q : JoinedParams) (g : ℝ → ℝ) (A P₁ : Smooth) (δ γ : ℝ)
    (u : Ball × Smooth) : JoinedSmallOperator :=
  (seedTrialOpFarE q A u.2 + seedLinearizedFarCorr q A u.2 δ γ) +
    (seedTrialOpWaveShift q A P₁ + seedLinearizedBallPart q g (u.1 : Cell → ℝ) δ γ)

end Definition

section Sum

variable (q : JoinedParams) (E E' : JoinedSmallOperator)

theorem seedLinearized_smallOuter_add (F : Smooth) :
    q.smallOuter (E + E') F = q.smallOuter E F + q.smallOuter E' F := by
  simp only [smallOuter_eq_seedTrialOpApply]
  exact seedTrialOpApply_add q.outerField _ _ _ _ _ _ F

theorem seedLinearized_smallBall_add (f : Ball) :
    q.smallBall (E + E') f = q.smallBall E f + q.smallBall E' f := by
  simp only [smallBall_eq_seedTrialOpApply]
  exact seedTrialOpApply_add q.ballField _ _ _ _ _ _ f

variable {q E E'}

theorem seedLinearized_transition_add (h : E.LineTransition q) (h' : E'.LineTransition q) :
    (E + E').LineTransition q := fun f z hz hy => by
  rw [seedLinearized_smallOuter_add, seedLinearized_smallBall_add, map_add]
  exact congrArg₂ (· + ·) (h f z hz hy) (h' f z hz hy)

/-- An operator without part on the ball, whose outer coefficients vanish for `κ > 0.94 K`. -/
theorem seedLinearized_transition_of_outer (hball : E.BallForall (· = 0))
    (hzero : ∀ w : Outer, 94 / 100 * q.K < 1 + q.ε * w.1 → E.OuterForall fun e => (e : Outer → ℝ) w = 0) :
    E.LineTransition q := fun f w hw _ => by
  have h₁ : 94 / 100 * q.K < 1 + q.ε * w.1 := by
    have h₂ := (div_lt_iff₀ q.eps_pos).1 hw.1
    rw [mul_comm] at h₂
    linarith only [h₂, q.K_pos]
  have h₂ : q.smallBall E f = 0 := by
    rw [q.smallBall_apply]
    simp only [hball.1 _ _, hball.2.1 _, hball.2.2, zero_mul, sum_const_zero, add_zero]
  rw [smallOuter_eq_zero_of_coefficients q (hzero w h₁), h₂, map_zero]
  rfl

end Sum

/-- The regularity of the coefficients of the operator on the outer interval. -/
structure SeedLinearizedSpread (q : JoinedParams) (A V : Smooth) (δ γ : ℝ) : Prop where
  second : ∀ k n, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
    (seedTrialOpFarD₂ q A V k n)
  first : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
    (seedTrialOpFarD₁ q A V k)
  gap : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A)
  rate : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGapRate q A)
  corr₁ : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
    (seedLinearizedCorr₁ q A V δ γ k)
  corr₀ : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
    (seedLinearizedCorr₀ q A V δ γ)

/-- The coefficients of the correction vanish where the cutoff vanishes. -/
theorem seedLinearizedFarCorr_eq_zero {q : JoinedParams} {A V : Smooth} {δ γ : ℝ}
    (h : SeedLinearizedSpread q A V δ γ) {z : Outer} (hz : seedTrialOpFarWeight q z.1 = 0) :
    (seedLinearizedFarCorr q A V δ γ).OuterForall fun e => (e : Outer → ℝ) z = 0 := by
  let ev : Smooth →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) z).comp (joinedSmoothAlgebra Outer).val
  have e₁ (k : Frame) : ev (seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k)) = 0 :=
    (h.corr₁ k).eq_zero hz
  have e₀ : ev (seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₀ q A V δ γ)) = 0 :=
    h.corr₀.eq_zero hz
  refine ⟨fun _ _ => rfl, fun p => ?_, ?_⟩
  · change ev ((seedLinearizedFarCorr q A V δ γ).outer₁ p) = 0
    rw [seedLinearizedFarCorr_outer₁]
    simp only [map_sum, map_mul, e₁, zero_mul, sum_const_zero]
  · change ev (seedLinearizedFarCorr q A V δ γ).outer₀ = 0
    rw [seedLinearizedFarCorr_outer₀]
    simp only [map_add, map_sum, map_mul, e₁, e₀, zero_mul, sum_const_zero, add_zero]

/-- The coefficients of the change of the large coefficient vanish near the interface. -/
private theorem waveShift_eq_zero {q : JoinedParams} {A P₁ : Smooth} {m a : ℕ}
    (hP : SeedTrialOpWaveBase m a q A P₁)
    (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A))
    {w : Outer} (hw : 94 / 100 * q.K < 1 + q.ε * w.1) :
    (seedTrialOpWaveShift q A P₁).OuterForall fun e => (e : Outer → ℝ) w = 0 := by
  have hc : Continuous fun v : Outer => 1 + q.ε * v.1 := by fun_prop
  have h₁ : (seedTrialOpWaveGap q A P₁ : Outer → ℝ) =ᶠ[𝓝 w] ((0 : Smooth) : Outer → ℝ) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hw)] with v hv
    have h₂ : (seedTrialOpWave q A : Outer → ℝ) v = 0 := by
      rw [seedTrialOpWave, hW.coe_eq, seedTrialOpFarWeight_eq_zero (.inr hv.le), zero_mul]
    rw [gap_apply, h₂, hP.upper v hv, sub_zero, mul_zero]
    rfl
  have h₂ : (joinedSmoothRadial (seedTrialOpWaveGap q A P₁) : Outer → ℝ) w = 0 := by
    have h₃ := (joinedLinearDerivation_congr joinedSmoothRadial h₁).self_of_nhds
    rw [h₃, map_zero]
    rfl
  refine ⟨fun k n => ?_, fun k => ?_, rfl⟩
  · change ((if k = none ∧ n = none then seedTrialOpWaveGap q A P₁ else 0 : Smooth) : Outer → ℝ) w = 0
    split_ifs
    · exact h₁.self_of_nhds
    · rfl
  · change ((if k = none then joinedSmoothRadial (seedTrialOpWaveGap q A P₁) else 0 : Smooth) :
      Outer → ℝ) w = 0
    split_ifs
    · exact h₂
    · rfl

/-- Sections 5.1 and 6.5: the outer formula and the ball formula of the small part of the shifted
linearization agree in the overlap for every smooth field. -/
theorem seedLinearizedOperator_transition {q : JoinedParams} {g : ℝ → ℝ} {A P₁ : Smooth} {δ γ : ℝ}
    {u : Ball × Smooth} {m a : ℕ} (h : SeedLinearizedSpread q A u.2 δ γ)
    (hP : SeedTrialOpWaveBase m a q A P₁) : (seedLinearizedOperator q g A P₁ δ γ u).LineTransition q := by
  have hc : Continuous fun x : ℝ => 1 + q.ε * x := by fun_prop
  have hnear {w : Outer} (hw : 94 / 100 * q.K < 1 + q.ε * w.1) : seedTrialOpFarWeight q =ᶠ[𝓝 w.1] 0 := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hw)] with x hx
    exact seedTrialOpFarWeight_eq_zero (.inr (le_of_lt hx))
  refine seedLinearized_transition_add (seedLinearized_transition_add
    (seedLinearized_transition_of_outer ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩ fun w hw =>
      seedTrialOpFarE_eq_zero h.second h.first h.gap h.rate (hnear hw))
    (seedLinearized_transition_of_outer ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩ fun w hw =>
      seedLinearizedFarCorr_eq_zero h (hnear hw).self_of_nhds))
    (seedLinearized_transition_add
      (seedLinearized_transition_of_outer ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩ fun w hw =>
        waveShift_eq_zero hP h.gap hw)
      fun f z hz hy => seedTrialOpJoined_transition f hz hy)

end NLW
