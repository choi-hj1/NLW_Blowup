module

public import NLW.Acoustic.OuterDampingBudget
public import NLW.Acoustic.OuterPhaseBounds
public import NLW.Acoustic.OuterPhaseExpandClose
public import NLW.Acoustic.OuterPhaseExpandConst
import NLW.Acoustic.SeedInnerFinalPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The budget of the first derivatives from the description of the phase

Theorem 2 (Section 6.4). The description `OuterPhaseNear` of a phase whose angles have period one is
stated along the orbit of the clock in angles of period `2 π`. At a point with `κ ≤ 2` it gives the
bounds `DampingBudget` of the first derivatives, at every angle of period one, with constants which
are numbers and with a gap.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × Angles × Space

/-- The upper bound of the velocity, a number. -/
@[expose] noncomputable def outerChartBudgetConst : ℝ := outerPhaseConstant outerPhaseExpandConst

theorem one_le_outerChartBudgetConst : 1 ≤ outerChartBudgetConst := by
  have h := one_le_pow₀ (n := 3) one_le_outerPhaseExpandConst
  change 1 ≤ 40 * outerPhaseExpandConst ^ 3
  linarith only [h]

/-- Theorem 2, the first derivatives at one point with `κ ≤ 2`. Let the function `U` of the height,
the angles of period one and the direction have the description `OuterPhaseNear`, with the constant
`outerPhaseExpandConst`, on the orbit of the clock through the angle `2 π θ` of period `2 π`, on the
sphere of radius `nullSphereRadius (α L)`. Then `U` has the budget `DampingBudget` at `θ` with the
constants `1 / (2 C)` and `4 C`, `C = outerChartBudgetConst`, for every gap `ς ≥ 0` with `4 C ς ≤ 1`
and every `A ≥ C ε + ς`, if `α C ε + ς ≤ 1 / 2`. -/
theorem outerChartBudget_of_near {ι : Type*} {N : ℕ} {ε α L Λ M ς A κ : ℝ} {U : Phys → ℝ} {θ : Angles}
    {y : UnitSphere}
    (h : OuterPhaseNear ι (nullSphereRadius (α * L)) ε outerPhaseExpandConst Λ M
      (rayGeomSlice (ε⁻¹ • seedTaperRates N) ((2 * Real.pi) • θ) (outerPhaseExpandSeed U)) κ y)
    (hΛ : 1 ≤ Λ) (hM : 0 < M) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hς : 0 ≤ ς) (hκ : κ ≤ 2)
    (hαε : α * (outerChartBudgetConst * ε) + ς ≤ 1 / 2) (hA : outerChartBudgetConst * ε + ς ≤ A)
    (hgap : 4 * outerChartBudgetConst * ς ≤ 1) :
    DampingBudget ε α L (1 / (2 * outerChartBudgetConst)) (4 * outerChartBudgetConst) A ς
      ((2 * Real.pi)⁻¹ • seedTaperRates N) U θ κ y := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [rayGeomSlice_outerPhaseExpandSeed, smul_smul, inv_mul_cancel₀ hπ, one_smul] at h
  exact h.seedInnerFinal_budget one_le_outerPhaseExpandConst hΛ hM hε hα hς hκ hαε hA hgap

/-- The conditions on `ε` in `outerChartBudget_of_near` hold for all small `ε`, for every gap
`ς ≤ 1 / (8 C)` and `A ≥ 1`, if `0 ≤ α ≤ 1`. -/
theorem eventually_outerChartBudget_of_near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ι : Type*} {N : ℕ}
    {α L Λ M ς A κ : ℝ} {U : Phys → ℝ} {θ : Angles} {y : UnitSphere},
    OuterPhaseNear ι (nullSphereRadius (α * L)) ε outerPhaseExpandConst Λ M
      (rayGeomSlice (ε⁻¹ • seedTaperRates N) ((2 * Real.pi) • θ) (outerPhaseExpandSeed U)) κ y →
    1 ≤ Λ → 0 < M → 0 ≤ α → α ≤ 1 → 0 ≤ ς → 8 * outerChartBudgetConst * ς ≤ 1 → κ ≤ 2 → 1 ≤ A →
      DampingBudget ε α L (1 / (2 * outerChartBudgetConst)) (4 * outerChartBudgetConst) A ς
        ((2 * Real.pi)⁻¹ • seedTaperRates N) U θ κ y := by
  have hC := one_le_outerChartBudgetConst
  have hC₀ : 0 < outerChartBudgetConst := one_pos.trans_le hC
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (4 * outerChartBudgetConst) by positivity)]
    with ε hε ι N α L Λ M ς A κ U θ y h hΛ hM hα hα₁ hς hgap hκ hA
  have h₁ : outerChartBudgetConst * ε ≤ 1 / 4 := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < 4 * outerChartBudgetConst by positivity)).1 hε.2
    linarith only [h]
  have h₂ : 0 ≤ outerChartBudgetConst * ε := mul_nonneg hC₀.le hε.1.le
  have h₃ : ς ≤ 1 / 8 := by
    have h : 8 * 1 * ς ≤ 8 * outerChartBudgetConst * ς := by gcongr
    linarith only [h, hgap]
  have h₄ : α * (outerChartBudgetConst * ε) ≤ 1 / 4 := (mul_le_of_le_one_left h₂ hα₁).trans h₁
  refine outerChartBudget_of_near h hΛ hM hε.1.le hα hς hκ (by linarith only [h₃, h₄])
    (by linarith only [h₁, h₃, hA]) ?_
  have h₅ : 0 ≤ outerChartBudgetConst * ς := mul_nonneg hC₀.le hς
  linarith only [hgap, h₅]

end NLW
