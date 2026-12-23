module

public import NLW.Acoustic.SeedTrialOpFarSmall
import NLW.Radial.JoinedLinearDefsPeriodic

/-! # Periodicity and symmetry of the outer operator of a trial field

Proof of Lemma 6.2 on the outer interval. If the correction `A` and the trial field `V` have period
one in the angles, then so do the coefficients of the small operator on the outer interval and `P₁`.
The coefficients of second order are symmetric.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

variable (q : JoinedParams) {A V : Smooth}

theorem seedTrialOpHat_mem_smallPeriodic (k : Frame) {u : Smooth} (hu : u ∈ smallPeriodic) :
    seedTrialOpHat q k u ∈ smallPeriodic := by
  match k with
  | none =>
    rw [seedTrialOpHat_none]
    exact sub_mem (q.outerField_periodic _ hu)
      (mul_mem (seedTrialOpTurnField_mem_smallPeriodic q) (q.outerField_periodic _ hu))
  | some n => exact q.outerField_periodic _ hu

theorem seedTrialOpShellFirst_mem_smallPeriodic (hA : A ∈ smallPeriodic) (k : Frame) :
    seedTrialOpShellFirst q A k ∈ smallPeriodic := by
  refine add_mem ?_ (Subalgebra.smul_mem _ (seedTrialOpHat_mem_smallPeriodic q k hA) _)
  split_ifs
  · exact Subalgebra.smul_mem _ (seedTrialOpRadialOf_mem_smallPeriodic _) _
  · exact zero_mem _

theorem seedTrialOpShellSecond_mem_smallPeriodic (hA : A ∈ smallPeriodic) (k n : Frame) :
    seedTrialOpShellSecond q A k n ∈ smallPeriodic :=
  Subalgebra.smul_mem _ (seedTrialOpHat_mem_smallPeriodic q k
    (seedTrialOpShellFirst_mem_smallPeriodic q hA n)) _

theorem seedTrialOpShellTrial_mem_smallPeriodic (hV : V ∈ smallPeriodic) (k : Frame) :
    seedTrialOpShellTrial q V k ∈ smallPeriodic :=
  Subalgebra.smul_mem _ (seedTrialOpHat_mem_smallPeriodic q k
    (mul_mem (seedTrialOpRadialOf_mem_smallPeriodic _) hV)) _

/-- The coefficients of second order have period one in the angles. -/
theorem seedTrialOpFarC₂_periodic (hA : A ∈ smallPeriodic) (hV : V ∈ smallPeriodic) (α : ℝ) (k n : Frame)
    (i : Fin 2) (z : Outer) :
    seedTrialOpFarC₂ q α A V k n (z + smallTorusUnit i) = seedTrialOpFarC₂ q α A V k n z := by
  have h₁ : seedTrialOpFirstAt q A (z + smallTorusUnit i) = seedTrialOpFirstAt q A z :=
    funext fun k => seedTrialOpShellFirst_mem_smallPeriodic q hA k i z
  have h₂ : seedTrialOpTrialAt q V (z + smallTorusUnit i) = seedTrialOpTrialAt q V z :=
    funext fun k => seedTrialOpShellTrial_mem_smallPeriodic q hV k i z
  have h₃ : (z + smallTorusUnit i).1 = z.1 := add_zero z.1
  rw [seedTrialOpFarC₂, seedTrialOpFarC₂, h₁, h₂, h₃]

/-- The coefficients of first order have period one in the angles. -/
theorem seedTrialOpFarC₁_periodic (hA : A ∈ smallPeriodic) (hV : V ∈ smallPeriodic) (α : ℝ) (k : Frame)
    (i : Fin 2) (z : Outer) :
    seedTrialOpFarC₁ q α A V k (z + smallTorusUnit i) = seedTrialOpFarC₁ q α A V k z := by
  have h₁ : seedTrialOpFirstAt q A (z + smallTorusUnit i) = seedTrialOpFirstAt q A z :=
    funext fun k => seedTrialOpShellFirst_mem_smallPeriodic q hA k i z
  have h₂ : seedTrialOpTrialAt q V (z + smallTorusUnit i) = seedTrialOpTrialAt q V z :=
    funext fun k => seedTrialOpShellTrial_mem_smallPeriodic q hV k i z
  have h₃ : (z + smallTorusUnit i).1 = z.1 := add_zero z.1
  have h₄ : seedTrialOpSecondAt q A (z + smallTorusUnit i) = seedTrialOpSecondAt q A z :=
    funext fun k => funext fun n => seedTrialOpShellSecond_mem_smallPeriodic q hA k n i z
  rw [seedTrialOpFarC₁, seedTrialOpFarC₁, h₁, h₂, h₃, h₄]

/-- The small operator of the outer prescription has periodic coefficients. -/
theorem seedTrialOpFarE_mem_smallPeriodic
    (h₂ : ∀ k n, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₂ q A V k n))
    (h₁ : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₁ q A V k))
    (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGap q A))
    (hR : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGapRate q A)) (hA : A ∈ smallPeriodic) (hV : V ∈ smallPeriodic) :
    (seedTrialOpFarE q A V).OuterForall (· ∈ smallPeriodic) := by
  have h0 : (0 : Smooth) ∈ smallPeriodic := zero_mem _
  refine seedTrialOpFarE_periodic (fun k n => (h₂ k n).periodic fun i z => ?_)
    (fun k => (h₁ k).periodic fun i z => ?_) (hW.periodic fun i z => ?_) (hR.periodic fun i z => ?_)
  · simp only [seedTrialOpFarD₂, seedTrialOpFarC₂_periodic q hA hV, seedTrialOpFarC₂_periodic q hA h0,
      seedTrialOpFarC₂_periodic q h0 h0]
  · simp only [seedTrialOpFarD₁, seedTrialOpFarC₁_periodic q hA hV, seedTrialOpFarC₁_periodic q hA h0,
      seedTrialOpFarC₁_periodic q h0 h0]
  · simp only [seedTrialOpFarGap, seedTrialOpFarC₂_periodic q hA h0, seedTrialOpFarC₂_periodic q h0 h0]
  · simp only [seedTrialOpFarGapRate, seedTrialOpFarC₁_periodic q hA h0,
      seedTrialOpFarC₁_periodic q h0 h0]

/-- The coefficient `P₁` has period one in the angles. -/
theorem seedTrialOpWave_mem_smallPeriodic
    (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGap q A)) (hA : A ∈ smallPeriodic) : seedTrialOpWave q A ∈ smallPeriodic := by
  have h0 : (0 : Smooth) ∈ smallPeriodic := zero_mem _
  refine hW.periodic fun i z => ?_
  simp only [seedTrialOpFarGap, seedTrialOpFarC₂_periodic q hA h0, seedTrialOpFarC₂_periodic q h0 h0]

/-- The coefficients of second order of the small operator are symmetric. -/
theorem seedTrialOpFarE_comm (A V : Smooth) (n p : Frame) :
    (seedTrialOpFarE q A V).outer₂ n p = (seedTrialOpFarE q A V).outer₂ p n := by
  refine seedTrialOpFarE_symm (fun k n => congrArg (seedTrialOpSpread _) (funext fun z => ?_)) n p
  simp only [seedTrialOpFarD₂, seedTrialOpFarC₂]
  rw [seedTrialOpC₂_comm q.α q.L _ (_ + seedTrialOpTrialAt q V z) k n,
    seedTrialOpC₂_comm 0 q.L _ _ k n, seedTrialOpC₂_comm q.α q.L _ (_ + seedTrialOpTrialAt q 0 z) k n,
    seedTrialOpC₂_comm 0 q.L _ (seedTrialOpFirstAt q 0 z + seedTrialOpTrialAt q 0 z) k n]

end NLW
