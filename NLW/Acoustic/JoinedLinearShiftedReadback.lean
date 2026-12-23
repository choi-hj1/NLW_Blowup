module

public import NLW.Acoustic.JoinedLinearShiftedCore
public import NLW.Acoustic.JoinedLinearShiftedFirst
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The readback of a joined field in the periodic energy space

Sections 5.1 and 6.5. Let `0 ≤ ρ < R`. The function of the ball coordinates of a joined field,
multiplied by a cutoff which is one on the ball of radius `ρ` and vanishes near the sphere of radius
`R`, is an element of the periodic Dirichlet energy space with the directions `∂_τ` and `e_i`. This
defines a bounded map from the joined fields of order zero. Its norm depends on `ε`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The norm of an element of the smooth core is at most the sum of the norms of its slots. -/
theorem norm_coreInclusion_le {I : Type*} [Fintype I] (d : I → Cell) {R M : ℝ} (hM : 0 ≤ M)
    (f : periodicDirichletCore R)
    (h : ∀ i, ‖(memLp_periodicEnergyJet d f i).toLp _‖ ≤ M) :
    ‖periodicDirichletCoreInclusion d R f‖ ≤ Fintype.card (Option I) * M := by
  change ‖periodicDirichletJet d R f‖ ≤ _
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h₁ (i : Option I) : ‖periodicDirichletJet d R f i‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  refine (sum_le_sum fun i _ => h₁ i).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
  exact_mod_cast Nat.le_self_pow two_ne_zero _

namespace JoinedParams

variable (q : JoinedParams)

/-- The directions of the energy space: `∂_τ = ε⁻¹ Ω · ∂_Θ` and the vectors `e_i`. -/
@[expose] noncomputable def energyDirection (e : OrthonormalBasis (Fin 3) ℝ Space) :
    Option (Fin 3) → Cell := shiftedPeriodicEnergyDirection (q.ε⁻¹ • q.Ω) e

/-- The derivative in a direction of the energy space is bounded by the size of the first
derivatives. -/
theorem abs_fderiv_energyDirection_le (e : OrthonormalBasis (Fin 3) ℝ Space) (u : Ball) (y : Cell)
    (i : Option (Fin 3)) :
    |fderiv ℝ (u : Cell → ℝ) y (q.energyDirection e i)| ≤ q.firstSize u y := by
  have hsum : 0 ≤ ∑ j, |(ballConstantField (ballFrame j) u : Cell → ℝ) y| :=
    sum_nonneg fun _ _ => abs_nonneg _
  match i with
  | none =>
    have h : fderiv ℝ (u : Cell → ℝ) y (q.energyDirection e none) =
        (ballTimeField q.ε q.Ω u : Cell → ℝ) y := by
      change _ = fderiv ℝ (u : Cell → ℝ) y ((q.ε⁻¹ • q.Ω, 0) + 0)
      rw [add_zero]
      rfl
    rw [h, firstSize]
    linarith [abs_nonneg ((u : Cell → ℝ) y)]
  | some i =>
    have h₁ : ∑ j, e i j • ballFrame j = e i := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (e i)
    have h₂ : fderiv ℝ (u : Cell → ℝ) y (q.energyDirection e (some i)) =
        ∑ j, e i j * (ballConstantField (ballFrame j) u : Cell → ℝ) y := by
      have h₃ (j : Fin 3) : (ballConstantField (ballFrame j) u : Cell → ℝ) y =
          fderiv ℝ (u : Cell → ℝ) y (0, ballFrame j) := by
        change fderiv ℝ (u : Cell → ℝ) y ((0, ballFrame j) + 0) = _
        rw [add_zero]
      have h₄ : q.energyDirection e (some i) = ∑ j, e i j • ((0, ballFrame j) : Cell) := by
        refine Prod.ext ?_ ?_
        · simp [energyDirection, shiftedPeriodicEnergyDirection, Prod.fst_sum]
        · change e i = _
          rw [Prod.snd_sum]
          exact h₁.symm
      rw [h₄, map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, h₃]
    rw [h₂, firstSize]
    have h₅ : |∑ j, e i j * (ballConstantField (ballFrame j) u : Cell → ℝ) y| ≤
        ∑ j, |(ballConstantField (ballFrame j) u : Cell → ℝ) y| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      exact (PiLp.norm_apply_le (e i) j).trans_eq (e.norm_eq_one i)
    linarith [abs_nonneg ((u : Cell → ℝ) y), abs_nonneg ((ballTimeField q.ε q.Ω u : Cell → ℝ) y)]

variable {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : ρ < R)

/-- The function of a smooth joined field with the cutoff, as an element of the smooth core. -/
noncomputable def readCore : q.fieldSpace →ₗ[ℝ] cellCore R where
  toFun z := ⟨cellCutoff ρ R * q.readBall z.1,
    cellCutoff_mul_mem hρ hR (q.readBall_mem_periodic z.2)⟩
  map_add' z w := Subtype.ext <| (congrArg (cellCutoff ρ R * ·)
    (map_add q.readBall z.1 w.1)).trans (mul_add _ _ _)
  map_smul' c z := Subtype.ext <| (congrArg (cellCutoff ρ R * ·)
    (map_smul q.readBall c z.1)).trans (mul_smul_comm _ _ _)

theorem coe_readCore (z : q.fieldSpace) :
    (q.readCore hρ hR z : Ball) = cellCutoff ρ R * q.readBall z.1 := by
  rfl

variable (e : OrthonormalBasis (Fin 3) ℝ Space)

/-- The readback of a smooth joined field. -/
noncomputable def readbackSmooth :
    q.fieldSpace →ₗ[ℝ] periodicDirichletEnergy (q.energyDirection e) R :=
  periodicDirichletCoreInclusion (q.energyDirection e) R ∘ₗ
    (cellCoreEquiv R).toLinearMap ∘ₗ q.readCore hρ hR

theorem readbackSmooth_apply (z : q.fieldSpace) : q.readbackSmooth hρ hR e z =
    periodicDirichletCoreInclusion (q.energyDirection e) R
      (cellCoreEquiv R (q.readCore hρ hR z)) := by
  rfl

/-- The readback is bounded in the norm of order zero with weight one. -/
theorem exists_norm_readbackSmooth_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace,
    ‖q.readbackSmooth hρ hR e z‖ ≤ C * ‖q.fieldJet 0 none z‖ := by
  obtain ⟨C, hC, h⟩ := q.exists_lintegral_firstSize_le (cellCutoff ρ R) R
  refine ⟨Fintype.card (Option (Option (Fin 3))) * Real.sqrt C, by positivity, fun z => ?_⟩
  rw [q.readbackSmooth_apply hρ hR e z, mul_assoc]
  refine norm_coreInclusion_le _ (by positivity) _ fun i => ?_
  let u := q.readCore hρ hR z
  have hle (y : Cell) :
      |periodicEnergyJet (q.energyDirection e) (cellCoreEquiv R u).val (periodicEnergyCover y) i| ≤
        q.firstSize (cellCutoff ρ R * q.readBall z.1) y := by
    match i with
    | none =>
      change |(cellCoreEquiv R u).val (periodicEnergyCover y)| ≤ _
      rw [cellCoreEquiv_cover, q.coe_readCore hρ hR z, firstSize, add_assoc]
      exact le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))
    | some i =>
      rw [periodicEnergyJet_cellCore]
      exact q.abs_fderiv_energyDirection_le e _ y i
  refine norm_toLp_le_of_cover _ (f := fun y => periodicEnergyJet (q.energyDirection e)
    (cellCoreEquiv R u).val (periodicEnergyCover y) i) (fun _ => rfl) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hC]
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans (h z)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hle y) 2

/-- The readback of the joined fields of order zero in the periodic energy space. -/
noncomputable def readback :
    q.Field 0 none →L[ℝ] periodicDirichletEnergy (q.energyDirection e) R :=
  joinedLinearExtend (V := q.fieldSpace) (q.fieldJet 0 none) (q.readbackSmooth hρ hR e)

/-- On a smooth joined field the readback is the function of the field times the cutoff. -/
theorem readback_jet (z : q.fieldSpace) : q.readback hρ hR e
    (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 0 none) z) =
      q.readbackSmooth hρ hR e z := by
  obtain ⟨C, -, h⟩ := q.exists_norm_readbackSmooth_le hρ hR e
  exact joinedLinearExtend_jet (V := q.fieldSpace) h z

end JoinedParams

end NLW
