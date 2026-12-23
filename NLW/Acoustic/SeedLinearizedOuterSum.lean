module

public import NLW.Acoustic.SeedLinearizedLetter
public import NLW.Acoustic.SeedTrialOpLetter
import NLW.Acoustic.SeedTrialOpOuter
import NLW.Acoustic.SeedTrialOpOuterVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scaled equation through the contractions over the rotations

Section 3.1, (3.5), and Sections 6.1 and 6.5. The numerator, the principal part and the first
variation of the undamped scaled equation at a graph are written through the contractions over the
scaled rotations of the sphere, in the form of the trial operator. The resulting formula for the
variation of the damped equation as a second-order operator is `seedLinearizedOuter_eq_sum` in
`SeedLinearizedOuterOperator`.
-/

public section

open Finset MeasureTheory
open scoped BigOperators ContDiff Interval

namespace NLW

open ScaledAcousticJet

local notation "Chart" => ℝ × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

section Contract

variable {J a κ : ℝ} {y : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space} {G V : Chart → ℝ}

/-- The contractions of the jet of the graph. -/
private theorem inv_eq (he : e 0 = (y : Space)) (hG : ContDiffAt ℝ 2 G (a, κ, (y : Space))) :
    let j := scaledAcousticGraphJet J G a κ y e
    let b := seedTrialOpInvOf (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y)
    b.R = j.R ∧ b.a = j.Ga ∧ b.s = j.G₁ * j.G₁ + j.G₂ * j.G₂ ∧ b.H₀ = j.Rκ ∧ b.H₁ = j.Ra ∧
      b.H₂ = j.Gaa ∧ b.gκ = j.G₁ * j.Gκ₁ + j.G₂ * j.Gκ₂ ∧ b.ga = j.G₁ * j.Ga₁ + j.G₂ * j.Ga₂ ∧
        b.gg = j.G₁ * (j.G₁₁ * j.G₁ + j.G₁₂ * j.G₂) + j.G₂ * (j.G₁₂ * j.G₁ + j.G₂₂ * j.G₂) := by
  intro j b
  obtain ⟨h₁, h₂, h₃, -⟩ := seedLinearized_contractions (J := J) (G := G) (V := G) he
  exact ⟨rfl, rfl, h₁, congrArg (2 * ·) (add_zero _), congrArg (2 * ·) (add_zero _), add_zero _, h₂, h₃,
    seedLinearized_contraction_hessian he hG⟩

/-- The contractions of the jet of the argument. -/
private theorem arg_eq (he : e 0 = (y : Space)) (hG : ContDiffAt ℝ 2 G (a, κ, (y : Space)))
    (hV : ContDiffAt ℝ 2 V (a, κ, (y : Space))) :
    let j := scaledAcousticGraphJet J G a κ y e
    let i := scaledAcousticGraphJet J V a κ y e
    let t := seedTrialOpArgOf (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y)
      (seedLinearizedFirst J V a κ y) (seedLinearizedIterated J V a κ y)
    (t.q₀ = i.R ∧ t.q₁ = i.Ga ∧ t.gq = j.G₁ * i.G₁ + j.G₂ * i.G₂ ∧
      t.qκ = i.G₁ * j.Gκ₁ + i.G₂ * j.Gκ₂ ∧ t.qa = i.G₁ * j.Ga₁ + i.G₂ * j.Ga₂ ∧
      t.gh = (i.G₁ * (j.G₁₁ * j.G₁ + j.G₁₂ * j.G₂) + i.G₂ * (j.G₁₂ * j.G₁ + j.G₂₂ * j.G₂)) +
        (j.G₁ * (j.G₁₁ * i.G₁ + j.G₁₂ * i.G₂) + j.G₂ * (j.G₁₂ * i.G₁ + j.G₂₂ * i.G₂))) ∧
    t.K₀ = i.Rκ ∧ t.K₁ = i.Ra ∧ t.K₂ = i.Gaa ∧ t.lap = i.G₁₁ + i.G₂₂ ∧
      t.gκ = j.G₁ * i.Gκ₁ + j.G₂ * i.Gκ₂ ∧ t.ga = j.G₁ * i.Ga₁ + j.G₂ * i.Ga₂ ∧
        t.gg = j.G₁ * (i.G₁₁ * j.G₁ + i.G₁₂ * j.G₂) + j.G₂ * (i.G₁₂ * j.G₁ + i.G₂₂ * j.G₂) := by
  intro j i t
  obtain ⟨h₁, -, -, -⟩ := seedLinearized_contractions (J := J) (G := G) (V := V) he
  obtain ⟨-, h₂, h₃, -⟩ := seedLinearized_contractions (J := J) (G := G) (V := V) he
  obtain ⟨-, h₄, h₅, h₆⟩ := seedLinearized_contractions (J := J) (G := V) (V := G) he
  refine ⟨⟨rfl, rfl, h₁, h₂, h₃, ?_⟩, congrArg (2 * ·) (add_zero _), congrArg (2 * ·) (add_zero _),
    add_zero _, h₆, h₄, h₅, seedLinearized_contraction_hessian he hV⟩
  simp only [t, seedTrialOpArgOf, sum_add_distrib]
  exact congrArg₂ (· + ·) (seedLinearized_contraction_hessian he hG)
    (seedLinearized_contraction_hessian he hG)

/-- The numerator of the scaled equation in the rotations. -/
theorem seedLinearized_numerator_eq (α L : ℝ) (he : e 0 = (y : Space))
    (hG : ContDiffAt ℝ 2 G (a, κ, (y : Space))) :
    (seedTrialOpInvOf (seedLinearizedFirst J G a κ y)
        (seedLinearizedIterated J G a κ y)).numerator α L κ =
      acousticOuterNumerator α L κ (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e)) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := inv_eq (J := J) he hG
  rw [SeedTrialOpInv.numerator, h₁, h₃]
  simp only [acousticOuterNumerator, numerator, gradSq, acousticOuterJet, acousticOuterFirst]
  ring

/-- The principal part of the scaled equation in the rotations. -/
theorem acousticOuterPrincipal_eq_seedTrialOpPrincipal (α L : ℝ) (he : e 0 = (y : Space))
    (hG : ContDiffAt ℝ 2 G (a, κ, (y : Space))) (hV : ContDiffAt ℝ 2 V (a, κ, (y : Space))) :
    acousticOuterPrincipal α L κ (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e))
        (acousticOuterSecond (scaledAcousticGraphJet J V a κ y e)) =
      seedTrialOpPrincipal α L κ
        (seedTrialOpInvOf (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y))
        (seedTrialOpArgOf (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y)
          (seedLinearizedFirst J V a κ y) (seedLinearizedIterated J V a κ y)) := by
  obtain ⟨b₁, b₂, -⟩ := inv_eq (J := J) he hG
  obtain ⟨-, t₁, t₂, t₃, t₄, t₅, t₆, t₇⟩ := arg_eq (J := J) he hG hV
  have hs : (seedTrialOpInvOf (seedLinearizedFirst J G a κ y)
      (seedLinearizedIterated J G a κ y)).slope α =
        acousticOuterSlope α (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e)) := rfl
  rw [acousticOuterPrincipal_eq, seedTrialOpPrincipal, seedLinearized_numerator_eq α L he hG, hs, b₁, t₁, t₂, t₃,
    t₄, t₅, t₆, t₇]
  simp only [numeratorκ_acousticOuterJet, gradGNumerator_acousticOuterJet,
    numeratorA_acousticOuterJet]
  simp only [acousticOuterFirst, acousticOuterSecond, Pi.zero_apply, Matrix.cons_val, mul_zero,
    add_zero]
  ring

/-- The first variation of the undamped scaled equation in the rotations. -/
theorem seedTrialOpOuterVar_eq_seedTrialOpVariation (α L : ℝ) (he : e 0 = (y : Space))
    (hG : ContDiffAt ℝ 2 G (a, κ, (y : Space))) (hV : ContDiffAt ℝ 2 V (a, κ, (y : Space))) :
    seedTrialOpOuterVar α L κ 0 (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e))
        (acousticOuterFirst (scaledAcousticGraphJet J V a κ y e))
          (acousticOuterSecond (scaledAcousticGraphJet J G a κ y e)) =
      seedTrialOpVariation α L κ
        (seedTrialOpInvOf (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y))
        (seedTrialOpArgOf (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y)
          (seedLinearizedFirst J V a κ y) (seedLinearizedIterated J V a κ y)) := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := inv_eq (J := J) he hG
  obtain ⟨⟨t₁, t₂, t₃, t₄, t₅, t₆⟩, -⟩ := arg_eq (J := J) he hG hV
  have hs : (seedTrialOpInvOf (seedLinearizedFirst J G a κ y)
      (seedLinearizedIterated J G a κ y)).slope α =
        acousticOuterSlope α (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e)) := rfl
  rw [seedTrialOpOuterVar_eq, seedTrialOpVariation]
  simp only [seedTrialOpVarN, seedTrialOpVarK, seedTrialOpVarA, seedTrialOpVarG,
    SeedTrialOpInv.radial, SeedTrialOpInv.time, SeedTrialOpInv.grad]
  rw [seedLinearized_numerator_eq α L he hG, hs]
  simp only [b₁, b₃, b₄, b₅, b₆, b₇, b₈, b₉, t₁, t₂, t₃, t₄, t₅, t₆]
  simp only [numeratorκ_acousticOuterJet, gradGNumerator_acousticOuterJet,
    numeratorA_acousticOuterJet, seedTrialOpNumeratorVar, seedTrialOpNumeratorRadialVar,
    seedTrialOpGradNumeratorVar, seedTrialOpNumeratorTimeVar]
  simp only [acousticOuterFirst, acousticOuterSecond, Matrix.cons_val]
  ring

end Contract

end NLW
