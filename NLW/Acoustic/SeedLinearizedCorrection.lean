module

public import NLW.Acoustic.SeedLinearizedOuterJet
public import NLW.Acoustic.SeedLinearizedOuterPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The true linearization and the operator of the trial field

Section 6.5. In the outer variables the shifted linearization at the seed `G^app + (ε / 2) d_b⁻¹ V`
has the same coefficients of second order as the operator (6.1) of the trial field `V`. The
coefficients of first order differ because the second derivatives of the seed contain those of the
trial field and the first variation is taken at the seed and not averaged. The damping and the shift
give further terms of first order and of order zero.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

section Definitions

variable (q : JoinedParams) (A V : Smooth) (δ γ : ℝ)

/-- The seed `A + (ε / 2) d_b⁻¹ V` without the radial background. -/
@[expose] noncomputable def seedLinearizedBase : Smooth :=
  A + (q.ε / 2) • (seedTrialOpDampField q * V)

/-- The first jet of the base is the endpoint of the segment of the trial field. -/
theorem seedLinearizedBase_first (k : Frame) : seedTrialOpShellFirst q (seedLinearizedBase q A V) k =
    seedTrialOpShellFirst q A k + seedTrialOpShellTrial q V k := by
  have hε : q.ε⁻¹ * (q.ε / 2) = 1 / 2 := by
    rw [mul_div_assoc', inv_mul_cancel₀ q.eps_pos.ne']
  rw [seedTrialOpShellFirst, seedTrialOpShellFirst, seedTrialOpShellTrial, seedLinearizedBase, map_add,
    Derivation.map_smul, smul_add, smul_smul, hε, add_assoc]

theorem seedLinearizedBase_firstAt (z : Outer) : seedTrialOpFirstAt q (seedLinearizedBase q A V) z =
    seedTrialOpFirstAt q A z + seedTrialOpTrialAt q V z := by
  funext k
  change (seedTrialOpShellFirst q (seedLinearizedBase q A V) k : Outer → ℝ) z = _
  rw [seedLinearizedBase_first]
  rfl

private theorem trialAt_zero (z : Outer) : seedTrialOpTrialAt q 0 z = 0 := by
  funext n
  rw [seedTrialOpTrialAt, seedTrialOpShellTrial_zero]
  rfl

/-- The coefficients of second order are those of the trial operator. -/
theorem seedLinearizedBase_C₂ (α : ℝ) (k n : Frame) (z : Outer) :
    seedTrialOpFarC₂ q α (seedLinearizedBase q A V) 0 k n z = seedTrialOpFarC₂ q α A V k n z := by
  rw [seedTrialOpFarC₂, seedTrialOpFarC₂, seedLinearizedBase_firstAt, trialAt_zero, add_zero]

/-- The coefficients of the damping term at the seed. -/
@[expose] noncomputable def seedLinearizedDampAt (k : Frame) (z : Outer) : ℝ :=
  seedLinearizedFarDamp q.α q.L (1 + q.ε * z.1)
    (seedTrialOpFirstAt q (seedLinearizedBase q A V) z) k

/-- The correction of the coefficients of first order. -/
@[expose] noncomputable def seedLinearizedCorr₁ (k : Frame) (z : Outer) : ℝ :=
  q.ε / 2 * ((seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V) 0 k z - seedTrialOpFarC₁ q q.α A V k z) +
    δ * seedLinearizedDampAt q A V k z) - q.ε * γ * seedTrialOpFarC₂ q q.α A V (some none) k z

/-- The coefficient of order zero, which comes from the shift. -/
@[expose] noncomputable def seedLinearizedCorr₀ (z : Outer) : ℝ :=
  1 / 2 * (q.ε * γ) ^ 2 * seedTrialOpFarC₂ q q.α A V (some none) (some none) z -
    q.ε / 2 * (q.ε * γ) * (seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V) 0 (some none) z +
      δ * seedLinearizedDampAt q A V (some none) z)

/-- The correction as an operator on the outer interval, with the cutoff. -/
@[expose] noncomputable def seedLinearizedFarCorr : JoinedSmallOperator where
  outer₂ _ _ := 0
  outer₁ p := ∑ k, seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k) *
    seedTrialOpHatFrame q k p
  outer₀ := ∑ k, seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k) *
      seedTrialOpHatRate q k + seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₀ q A V δ γ)
  ball₂ _ _ := 0
  ball₁ _ := 0
  ball₀ := 0

end Definitions

section Identity

variable (q : JoinedParams) (A V : Smooth) (δ γ : ℝ)

theorem seedLinearizedFarCorr_outer₁ (p : Frame) : (seedLinearizedFarCorr q A V δ γ).outer₁ p =
    ∑ k, seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k) *
      seedTrialOpHatFrame q k p := rfl

theorem seedLinearizedFarCorr_outer₀ : (seedLinearizedFarCorr q A V δ γ).outer₀ =
    ∑ k, seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k) * seedTrialOpHatRate q k +
      seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₀ q A V δ γ) := rfl

/-- The correction applied to a function. -/
theorem smallOuter_seedLinearizedFarCorr (F : Smooth) :
    q.smallOuter (seedLinearizedFarCorr q A V δ γ) F =
      ∑ k, seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k) *
        seedTrialOpHatApply q k F +
          seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₀ q A V δ γ) * F := by
  rw [smallOuter_eq_seedTrialOpApply]
  change (∑ k : Frame, ∑ n : Frame, (0 : Smooth) * q.outerField k (q.outerField n F) +
    ∑ p, (∑ k, seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k) *
      seedTrialOpHatFrame q k p) * q.outerField p F) +
    (∑ k, seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k) *
      seedTrialOpHatRate q k + _) * F = _
  simp only [zero_mul, sum_const_zero, zero_add, seedTrialOpHatApply, mul_add, add_mul, sum_mul, mul_sum,
    sum_add_distrib, mul_assoc]
  rw [sum_comm, add_assoc]

/-- The iterated derivatives with the shift. -/
private theorem hatApply_shift (F : Smooth) (k l : Frame) :
    seedLinearizedHatApply q γ k (seedLinearizedHatApply q γ l F) =
      seedTrialOpHatApply q k (seedTrialOpHatApply q l F) -
        (if l = some none then (q.ε * γ) • seedTrialOpHatApply q k F else 0) -
          (if k = some none then (q.ε * γ) • seedTrialOpHatApply q l F else 0) +
            if k = some none then (if l = some none then (q.ε * γ) ^ 2 • F else 0) else 0 := by
  have h₁ (G G' : Smooth) : seedTrialOpHatApply q k (G - G') =
      seedTrialOpHatApply q k G - seedTrialOpHatApply q k G' := by
    simp only [seedTrialOpHatApply, map_sub, mul_sub, sum_sub_distrib]
    abel
  have h₂ (c : ℝ) (G : Smooth) : seedTrialOpHatApply q k (c • G) = c • seedTrialOpHatApply q k G := by
    simp only [seedTrialOpHatApply, Derivation.map_smul, mul_smul_comm, smul_add, smul_sum]
  have h₃ : seedTrialOpHatApply q k (0 : Smooth) = 0 := by
    simp only [seedTrialOpHatApply, map_zero, mul_zero, sum_const_zero, add_zero]
  rw [seedLinearizedHatApply, seedLinearizedHatApply, h₁, smul_sub]
  split_ifs <;> simp only [h₂, h₃, smul_zero, smul_smul, pow_two, sub_zero, add_zero]
  abel

/-- Section 6.5: the shifted linearization at the seed is the operator of the trial field plus the
correction, at every point. -/
theorem seedLinearizedFarShift_eq (F : Smooth) (z : Outer) :
    seedLinearizedFarShift q δ γ (seedLinearizedBase q A V) F z = seedLinearizedFar q A V F z +
      (∑ k, seedLinearizedCorr₁ q A V δ γ k z * (seedTrialOpHatApply q k F : Outer → ℝ) z +
        seedLinearizedCorr₀ q A V δ γ z * (F : Outer → ℝ) z) := by
  let ev : Smooth →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) z).comp (joinedSmoothAlgebra Outer).val
  have hev (G : Smooth) : (G : Outer → ℝ) z = ev G := rfl
  let K : Frame → Frame → ℝ := fun k n => ev (seedTrialOpHatApply q k (seedTrialOpHatApply q n F))
  let s : Frame → ℝ := fun k => ev (seedTrialOpHatApply q k F)
  let f : ℝ := ev F
  let C : Frame → Frame → ℝ := fun k l => seedTrialOpFarC₂ q q.α A V k l z
  let D : Frame → ℝ := fun k => seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V) 0 k z +
    δ * seedLinearizedDampAt q A V k z
  have hC (k l : Frame) : C k l = C l k := seedTrialOpC₂_comm _ _ _ _ _ _
  have hK (k l : Frame) : (seedLinearizedHatApply q γ k (seedLinearizedHatApply q γ l F) : Outer → ℝ) z =
      K k l - (if l = some none then q.ε * γ * s k else 0) - (if k = some none then q.ε * γ * s l else 0) +
        if k = some none then (if l = some none then (q.ε * γ) ^ 2 * f else 0) else 0 := by
    refine (hev _).trans ?_
    rw [hatApply_shift, map_add, map_sub, map_sub]
    simp only [apply_ite ev, map_smul, map_zero, smul_eq_mul]
    rfl
  have hs (k : Frame) : (seedLinearizedHatApply q γ k F : Outer → ℝ) z =
      s k - if k = some none then q.ε * γ * f else 0 := by
    refine (hev _).trans ?_
    rw [seedLinearizedHatApply, map_sub]
    simp only [apply_ite ev, map_smul, map_zero, smul_eq_mul]
    rfl
  have e₂ : ∑ k, ∑ l, C k l * (K k l - (if l = some none then q.ε * γ * s k else 0) -
      (if k = some none then q.ε * γ * s l else 0) +
        if k = some none then (if l = some none then (q.ε * γ) ^ 2 * f else 0) else 0) =
      ∑ k, ∑ l, C k l * K k l - 2 * (q.ε * γ) * ∑ k, C (some none) k * s k +
        (q.ε * γ) ^ 2 * C (some none) (some none) * f := by
    have h₁ : ∑ k, ∑ l, C k l * (if l = some none then q.ε * γ * s k else 0) =
        q.ε * γ * ∑ k, C (some none) k * s k := by
      simp only [mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true, mul_sum]
      exact sum_congr rfl fun k _ => by rw [hC k]; ring
    have h₂ : ∑ k, ∑ l, C k l * (if k = some none then q.ε * γ * s l else 0) =
        q.ε * γ * ∑ k, C (some none) k * s k := by
      simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', Finset.mem_univ, ite_true,
        mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have h₃ : ∑ k, ∑ l, C k l * (if k = some none then (if l = some none then (q.ε * γ) ^ 2 * f else 0)
        else 0) = (q.ε * γ) ^ 2 * C (some none) (some none) * f := by
      simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, h₁, h₂, h₃]
    ring
  have e₁ : ∑ k, D k * (s k - if k = some none then q.ε * γ * f else 0) =
      ∑ k, D k * s k - q.ε * γ * D (some none) * f := by
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hleft : seedLinearizedFarShift q δ γ (seedLinearizedBase q A V) F z =
      1 / 2 * ∑ k, ∑ l, C k l * (seedLinearizedHatApply q γ k (seedLinearizedHatApply q γ l F) :
        Outer → ℝ) z + q.ε / 2 * ∑ k, D k * (seedLinearizedHatApply q γ k F : Outer → ℝ) z := by
    simp only [seedLinearizedFarShift, seedLinearizedBase_C₂]
    rfl
  have hright : seedLinearizedFar q A V F z = 1 / 2 * ∑ k, ∑ l, C k l * K k l +
      q.ε / 2 * ∑ k, seedTrialOpFarC₁ q q.α A V k z * s k := rfl
  have hcorr : ∑ k, seedLinearizedCorr₁ q A V δ γ k z * s k = q.ε / 2 * (∑ k, D k * s k -
      ∑ k, seedTrialOpFarC₁ q q.α A V k z * s k) - q.ε * γ * ∑ k, C (some none) k * s k := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    change (q.ε / 2 * ((_ - _) + _) - q.ε * γ * C (some none) k) * s k = _
    simp only [D]
    ring
  rw [hleft, hright]
  simp only [hK, hs]
  rw [e₂, e₁]
  change _ = _ + (∑ k, seedLinearizedCorr₁ q A V δ γ k z * s k + _ * f)
  rw [hcorr]
  change _ = _ + (_ + (1 / 2 * (q.ε * γ) ^ 2 * C (some none) (some none) -
    q.ε / 2 * (q.ε * γ) * D (some none)) * f)
  ring

end Identity

end NLW
