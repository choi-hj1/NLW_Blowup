module

public import NLW.Acoustic.JoinedLinearShiftedCell
public import NLW.Acoustic.ShiftedCloseTransfer
public import NLW.Radial.JoinedLinearDefsMaps
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth periodic functions on the cover and on the cell

Section 6.5, Theorem 3(i). The smooth functions on the ball coordinates which have period one in
both angles and vanish near and beyond the sphere `|Y| = R` are the same as the elements of the
smooth core of the periodic energy space. The file states this as a linear equivalence and defines a
cutoff in the space variable. -/

public section

open Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The smooth functions of period one in both angles which vanish near and beyond `|Y| = R`. -/
@[expose] noncomputable def cellCore (R : ℝ) : Submodule ℝ Ball where
  carrier := {u | u ∈ joinedLinearBallPeriodic ∧
    ∃ r < R, ∀ y : Cell, r ≤ ‖y.2‖ → (u : Cell → ℝ) y = 0}
  zero_mem' := ⟨zero_mem _, R - 1, by linarith, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, r, hr, h⟩ ⟨hg, s, hs, h'⟩
    refine ⟨add_mem hf hg, max r s, max_lt hr hs, fun y hy => ?_⟩
    change (f : Cell → ℝ) y + (g : Cell → ℝ) y = 0
    rw [h y ((le_max_left _ _).trans hy), h' y ((le_max_right _ _).trans hy), add_zero]
  smul_mem' := by
    rintro c f ⟨hf, r, hr, h⟩
    refine ⟨joinedLinearBallPeriodic.smul_mem hf c, r, hr, fun y hy => ?_⟩
    change c * (f : Cell → ℝ) y = 0
    rw [h y hy, mul_zero]

theorem periodic_of_mem_ballPeriodic {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) :
    Periodic (u : Cell → ℝ) ((1, 0), 0) ∧ Periodic (u : Cell → ℝ) ((0, 1), 0) :=
  ⟨hu 0, hu 1⟩

theorem mem_ballPeriodic_of_periodic {u : Ball} (h₀ : Periodic (u : Cell → ℝ) ((1, 0), 0))
    (h₁ : Periodic (u : Cell → ℝ) ((0, 1), 0)) : u ∈ joinedLinearBallPeriodic := fun i y => by
  fin_cases i
  · exact h₀ y
  · exact h₁ y

private theorem descent_cover {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) (y : Cell) :
    shiftedClosePeriodicDescent (u : Cell → ℝ) (periodicEnergyCover y) = (u : Cell → ℝ) y :=
  shiftedClosePeriodicDescent_cover (periodic_of_mem_ballPeriodic hu).1
    (periodic_of_mem_ballPeriodic hu).2 y

private theorem cover_add_unit (y : Cell) (i : Fin 2) :
    periodicEnergyCover (y + joinedLinearTorusUnit i) = periodicEnergyCover y := by
  fin_cases i <;> simp [periodicEnergyCover, joinedLinearTorusUnit]

/-- The smooth functions on the cover with period one which vanish near and beyond `|Y| = R` are the
elements of the smooth core of the periodic energy space. -/
noncomputable def cellCoreEquiv (R : ℝ) : cellCore R ≃ₗ[ℝ] periodicDirichletCore R where
  toFun u := ⟨shiftedClosePeriodicDescent (u.1 : Cell → ℝ), by
    have h : shiftedClosePeriodicDescent (u.1 : Cell → ℝ) ∘ periodicEnergyCover =
        (u.1 : Cell → ℝ) := funext fun y => descent_cover u.2.1 y
    refine ⟨h.symm ▸ (joinedSmoothAlgebra_contDiff u.1 : ContDiff ℝ ∞ (u.1 : Cell → ℝ)), ?_⟩
    obtain ⟨r, hr, hu⟩ := u.2.2
    exact ⟨r, hr, fun z hz => hu _ hz⟩⟩
  invFun f := ⟨⟨f.val ∘ periodicEnergyCover, mem_joinedSmoothAlgebra f.2.1⟩, fun i y =>
    congrArg f.val (cover_add_unit y i), by
      obtain ⟨r, hr, hf⟩ := f.2.2
      exact ⟨r, hr, fun y hy => hf _ hy⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := Subtype.ext <| Subtype.ext <| funext fun y => descent_cover u.2.1 y
  right_inv f := Subtype.ext <| funext fun z => by
    obtain ⟨y, rfl⟩ := isOpenQuotientMap_periodicEnergyCover.surjective z
    exact descent_cover (u := ⟨f.val ∘ periodicEnergyCover, mem_joinedSmoothAlgebra f.2.1⟩)
      (fun i y => congrArg f.val (cover_add_unit y i)) y

theorem cellCoreEquiv_cover {R : ℝ} (u : cellCore R) (y : Cell) :
    (cellCoreEquiv R u).val (periodicEnergyCover y) = ((u : Ball) : Cell → ℝ) y :=
  descent_cover u.2.1 y

theorem cellCoreEquiv_symm_apply {R : ℝ} (f : periodicDirichletCore R) (y : Cell) :
    (((cellCoreEquiv R).symm f : Ball) : Cell → ℝ) y = f.val (periodicEnergyCover y) := by
  rfl

/-- The derivative slots of an element of the smooth core on the cover. -/
theorem periodicEnergyJet_cellCore {I : Type*} (d : I → Cell) {R : ℝ} (u : cellCore R) (y : Cell)
    (i : I) : periodicEnergyJet d (cellCoreEquiv R u).val (periodicEnergyCover y) (some i) =
      fderiv ℝ ((u : Ball) : Cell → ℝ) y (d i) := by
  have h : (cellCoreEquiv R u).val ∘ periodicEnergyCover = ((u : Ball) : Cell → ℝ) :=
    funext fun y => cellCoreEquiv_cover u y
  rw [periodicEnergyJet_some_cover d ((cellCoreEquiv R u).2.1.differentiable (by simp)), h]

section Cutoff

variable {ρ R : ℝ}

/-- A smooth function of the space variable. When `0 ≤ ρ < R` it is one for `|Y| ≤ ρ` and zero
for `|Y| ≥ (ρ + R) / 2`. -/
noncomputable def cellCutoff (ρ R : ℝ) : Ball :=
  ⟨fun y => 1 - Real.smoothTransition ((‖y.2‖ ^ 2 - ρ ^ 2) / (((ρ + R) / 2) ^ 2 - ρ ^ 2)),
    mem_joinedSmoothAlgebra (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_snd.norm_sq ℝ).sub contDiff_const).div_const _)))⟩

private theorem cellCutoff_den (hρ : 0 ≤ ρ) (hR : ρ < R) : 0 < ((ρ + R) / 2) ^ 2 - ρ ^ 2 :=
  sub_pos.2 (pow_lt_pow_left₀ (by linarith) hρ two_ne_zero)

theorem cellCutoff_eq_one (hρ : 0 ≤ ρ) (hR : ρ < R) {y : Cell} (hy : ‖y.2‖ ≤ ρ) :
    (cellCutoff ρ R : Cell → ℝ) y = 1 := by
  change 1 - Real.smoothTransition _ = 1
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) hy 2)) (cellCutoff_den hρ hR).le

theorem cellCutoff_eq_zero (hρ : 0 ≤ ρ) (hR : ρ < R) {y : Cell} (hy : (ρ + R) / 2 ≤ ‖y.2‖) :
    (cellCutoff ρ R : Cell → ℝ) y = 0 := by
  change 1 - Real.smoothTransition _ = 0
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  exact (one_le_div (cellCutoff_den hρ hR)).2
    (sub_le_sub_right (pow_le_pow_left₀ (by linarith) hy 2) _)

theorem cellCutoff_congr (ρ R : ℝ) {y y' : Cell} (h : y.2 = y'.2) :
    (cellCutoff ρ R : Cell → ℝ) y = (cellCutoff ρ R : Cell → ℝ) y' := by
  change 1 - Real.smoothTransition _ = 1 - Real.smoothTransition _
  rw [h]

theorem cellCutoff_abs_le (ρ R : ℝ) (y : Cell) : |(cellCutoff ρ R : Cell → ℝ) y| ≤ 1 := by
  have h := Real.smoothTransition.nonneg
    ((‖y.2‖ ^ 2 - ρ ^ 2) / (((ρ + R) / 2) ^ 2 - ρ ^ 2))
  have h' := Real.smoothTransition.le_one
    ((‖y.2‖ ^ 2 - ρ ^ 2) / (((ρ + R) / 2) ^ 2 - ρ ^ 2))
  change |1 - Real.smoothTransition _| ≤ 1
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem cellCutoff_mul_mem (hρ : 0 ≤ ρ) (hR : ρ < R) {u : Ball}
    (hu : u ∈ joinedLinearBallPeriodic) : cellCutoff ρ R * u ∈ cellCore R := by
  refine ⟨mul_mem (fun i y => ?_) hu, (ρ + R) / 2, by linarith, fun y hy => ?_⟩
  · have h : (y + joinedLinearTorusUnit i).2 = y.2 := add_zero _
    change 1 - Real.smoothTransition _ = 1 - Real.smoothTransition _
    rw [h]
  · change (cellCutoff ρ R : Cell → ℝ) y * _ = 0
    rw [cellCutoff_eq_zero hρ hR hy, zero_mul]

end Cutoff

end NLW
