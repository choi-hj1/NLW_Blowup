module

public import NLW.Acoustic.OuterPhaseBounds
public import NLW.Acoustic.OuterDampingBudget
import NLW.Acoustic.OuterPhasePoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first-order budget at one point

Theorem 2 and Sections 6.3 and 6.4. The descriptions `OuterPhaseNear` and `OuterPhaseFar` of a
profile at one point of an orbit of the clock give the signs and sizes `DampingBudget` at this
point, with a gap. The structure `RayPhaseBounds`, which needs the description at all points, is not
used: the comparison functions of the transition have the description near their graphs only. -/

public section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {ε α L c Λ M ς A κ : ℝ} {U : Phys → ℝ} {Ω θ : Angles} {y : UnitSphere}

private theorem one_le_const (hc : 1 ≤ c) : 1 ≤ outerPhaseConstant c := by
  have h := one_le_pow₀ (n := 3) hc
  change 1 ≤ 40 * c ^ 3
  linarith only [h]

/-- The budget with half of the lower bound and twice the upper bounds, if the gap is small. -/
private theorem budget_of_bounds {C : ℝ} (hC : 1 ≤ C) (hα : 0 ≤ α) (hαε : α * (C * ε) + ς ≤ 1 / 2)
    (hA : C * ε + ς ≤ A) (hgap : 2 * C * max 1 κ * ς ≤ 1)
    (h₁ : 1 / C / max 1 κ ≤ phaseGraphRadial (fun q ↦ U (dampingOrbit ε Ω θ q)) (0, κ, (y : Space)))
    (h₂ : phaseGraphRadial (fun q ↦ U (dampingOrbit ε Ω θ q)) (0, κ, (y : Space)) ≤ 2 * C / max 1 κ)
    (h₃ : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) (fun q ↦ U (dampingOrbit ε Ω θ q)) 0 κ y‖ ≤
      C * ε)
    (h₄ : |fderiv ℝ (fun q ↦ U (dampingOrbit ε Ω θ q)) (0, κ, (y : Space)) (1, 0, 0)| ≤ C * ε) :
    DampingBudget ε α L (1 / (2 * C)) (4 * C) A ς Ω U θ κ y := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  set x := max 1 κ
  have hx₀ : 0 < x := one_pos.trans_le (le_max_left _ _)
  have hgap' : ς ≤ 1 / (2 * C) / x := by
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith only [hgap]
  have hhalf : 1 / C / x = 1 / (2 * C) / x + 1 / (2 * C) / x := by
    field_simp
    ring
  have hle : 1 / (2 * C) / x ≤ 2 * C / x := by
    refine div_le_div_of_nonneg_right ?_ hx₀.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hC]
  refine ⟨?_, ?_, (add_le_add_left h₃ ς).trans hA,
    (add_le_add_left (mul_le_mul_of_nonneg_left h₄ hα) ς).trans hαε⟩
  · refine le_trans ?_ h₁
    rw [hhalf]
    linarith only [hgap']
  · refine (add_le_add h₂ (hgap'.trans hle)).trans_eq ?_
    ring

/-- The slow derivatives of a profile with waves with a factor `δ ≤ 1` and errors at most one. -/
private theorem slow_bound {J η g₁ g₂ δ : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave} {G : Profile → ℝ}
    (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ y) (hw : OuterPhaseWaveSize c Λ M δ s w) (hc : 1 ≤ c)
    (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    ‖phaseGraphAngularGradient J G 0 κ y‖ ≤ outerPhaseConstant c * ε ∧
      |fderiv ℝ G (0, κ, (y : Space)) (1, 0, 0)| ≤ outerPhaseConstant c * ε := by
  have hc₀ : 0 < c := one_pos.trans_le hc
  obtain ⟨h₁, h₂⟩ := h.slow_le hw hc₀.le hΛ hM hδ hε hη
  have key {P : ℝ} (hP : 1 ≤ P) : ε * (4 * (c ^ 2 * δ / P) + η) ≤ outerPhaseConstant c * ε := by
    have h₃ : c ^ 2 * δ / P ≤ c ^ 2 := (div_le_self (by positivity) hP).trans
      (mul_le_of_le_one_right (by positivity) hδ₁)
    have h₄ : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ hc (by norm_num)
    have h₅ : 1 ≤ c ^ 3 := one_le_pow₀ hc
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hε
    change _ ≤ 40 * c ^ 3
    linarith only [h₃, h₄, h₅, hη₁]
  exact ⟨h₂.trans (key (Real.one_le_rpow hΛ (by norm_num))), h₁.trans (key (Real.one_le_rpow hΛ (by norm_num)))⟩

/-- Theorem 2, (2.7) and (2.9), at one point with `κ ≤ 2`. If the profile has the description
`OuterPhaseNear` on the orbit of the clock through `θ`, on the sphere of radius `nullSphereRadius (α
L)`, then the budget holds with the constants `1 / (2 C)`, `4 C` with `C = 40 c³`, with every gap `ς
≥ 0` with `4 C ς ≤ 1` and every `A ≥ C ε + ς`, if `α C ε + ς ≤ 1 / 2`. Here `c ≥ 1`, `Λ ≥ 1`, `M >
0`, and `ε` and `α` are nonnegative. -/
theorem OuterPhaseNear.seedInnerFinal_budget
    (h : OuterPhaseNear ι (nullSphereRadius (α * L)) ε c Λ M (fun q ↦ U (dampingOrbit ε Ω θ q)) κ y)
    (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hς : 0 ≤ ς) (hκ : κ ≤ 2)
    (hαε : α * (outerPhaseConstant c * ε) + ς ≤ 1 / 2) (hA : outerPhaseConstant c * ε + ς ≤ A)
    (hgap : 4 * outerPhaseConstant c * ς ≤ 1) :
    DampingBudget ε α L (1 / (2 * outerPhaseConstant c)) (4 * outerPhaseConstant c) A ς Ω U θ κ y := by
  have hC := one_le_const hc
  have hC₀ := one_pos.trans_le hC
  have hc₀ : 0 < c := one_pos.trans_le hc
  obtain ⟨r₁, r₂, -⟩ := (h.velocity hc hΛ hM).1
  have hm : 1 ≤ max 1 κ := le_max_left _ _
  have hm₂ : max 1 κ ≤ 2 := max_le one_le_two hκ
  obtain ⟨s, w, g₁, g₂, η, hl, hw, -, -, -, hη, hη₁⟩ := h
  have hp : 1 ≤ Λ ^ (7 / 2 : ℝ) := Real.one_le_rpow hΛ (by norm_num)
  obtain ⟨h₃, h₄⟩ := slow_bound hl hw hc hΛ hM zero_le_one le_rfl hε hη (hη₁.trans (by
    rw [div_le_one (by positivity)]
    calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr))
  refine budget_of_bounds hC hα hαε hA ?_ ((div_le_self (by positivity) hm).trans r₁) (r₂.trans ?_) h₃ h₄
  · calc 2 * outerPhaseConstant c * max 1 κ * ς ≤ 2 * outerPhaseConstant c * 2 * ς := by gcongr
      _ ≤ 1 := by linarith only [hgap]
  · rw [le_div_iff₀ (one_pos.trans_le hm), mul_comm 2]
    exact mul_le_mul_of_nonneg_left hm₂ hC₀.le

/-- Theorem 2, (2.8) and (2.9), at one point with `κ ≥ 2`. If the profile has the description
`OuterPhaseFar` on the orbit of the clock through `θ`, on the sphere of radius `nullSphereRadius (α
L)`, then the budget holds with the constants `1 / (2 C)`, `4 C` with `C = 40 c³`, with every gap
`ς` with `2 C κ ς ≤ 1` and every `A ≥ C ε + ς`, if `α C ε + ς ≤ 1 / 2`. Here `c ≥ 1`, `Λ ≥ 1`, `M >
0`, and `ε` and `α` are nonnegative. -/
theorem OuterPhaseFar.seedInnerFinal_budget
    (h : OuterPhaseFar ι (nullSphereRadius (α * L)) ε c Λ M (fun q ↦ U (dampingOrbit ε Ω θ q)) κ y)
    (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hκ : 2 ≤ κ)
    (hαε : α * (outerPhaseConstant c * ε) + ς ≤ 1 / 2) (hA : outerPhaseConstant c * ε + ς ≤ A)
    (hgap : 2 * outerPhaseConstant c * κ * ς ≤ 1) :
    DampingBudget ε α L (1 / (2 * outerPhaseConstant c)) (4 * outerPhaseConstant c) A ς Ω U θ κ y := by
  have hC := one_le_const hc
  have hC₀ := one_pos.trans_le hC
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hκ₀ : 0 < κ := two_pos.trans_le hκ
  obtain ⟨r₁, r₂, -⟩ := (h.velocity hκ hc hΛ hM).1
  have hm : max 1 κ = κ := max_eq_right (one_le_two.trans hκ)
  obtain ⟨s, w, g₁, g₂, η, δ, hl, hw, hδ, hδ₁, -, -, hη, hη₁⟩ := h
  have hp : 1 ≤ Λ ^ (7 / 2 : ℝ) := Real.one_le_rpow hΛ (by norm_num)
  have hκ₁ : 1 ≤ κ ^ 2 := one_le_pow₀ (one_le_two.trans hκ)
  have hc₁ : 1 ≤ c ^ 2 := one_le_pow₀ hc
  obtain ⟨h₃, h₄⟩ := slow_bound hl hw hc hΛ hM hδ (hδ₁.trans (by
    rw [div_le_one (by positivity)]
    calc (1 : ℝ) ≤ 64 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr)) hε hη (hη₁.trans (by
    rw [div_le_one (by positivity)]
    calc (1 : ℝ) ≤ 32 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr))
  refine budget_of_bounds hC hα hαε hA (by rwa [hm]) ?_ ?_ h₃ h₄
  · rw [hm, div_div]
    exact r₁
  · rw [hm]
    exact r₂.trans (div_le_div_of_nonneg_right (by linarith only [hC₀]) hκ₀.le)

end NLW
