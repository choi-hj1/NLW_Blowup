module

public import NLW.Acoustic.FinalAssemblyBase
public import NLW.Acoustic.OuterExactComparisonData
public import NLW.Acoustic.FinalPhaseBoundsMain
import NLW.Acoustic.OuterExactMono
import Mathlib.Tactic.Linarith

/-! # Two small steps of the final composition

Section 6.3. The inner data of the comparison hold with a larger constant, which may be taken
positive. Comparison data which are stated with the parameters of an index of the history give the
hypothesis `FinalAssemblyComparison` for the parameters of the joined problem, once the two sets of
parameters are equal.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => ℝ × Angles × Space

/-- The inner data with a larger constant `C₁'` of the coefficient bounds. -/
theorem OuterExactInnerData.finalCompose_mono {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}
    {m q N₁ N₃ : ℕ} {C₁ C₁' μ₁ M₁ R₀ R₁ H ε α L K cb Cb A J : ℝ} {Ω : Angles} {S : Cover → ℝ} {height ref₁ : Phys → ℝ}
    {a low₁ gap margin₁ time₁ speed₁ : ℝ}
    (h : OuterExactInnerData pole ρ m q N₁ N₃ C₁ μ₁ M₁ R₀ R₁ H ε α L K cb Cb A J Ω S height ref₁ a low₁ gap margin₁ time₁
      speed₁) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : C₁ ≤ C₁') :
    OuterExactInnerData pole ρ m q N₁ N₃ C₁' μ₁ M₁ R₀ R₁ H ε α L K cb Cb A J Ω S height ref₁ a low₁ gap margin₁ time₁
      speed₁ :=
  { h with
    transition := h.transition.outerExact_mono hε hε₁ le_rfl hC le_rfl le_rfl le_rfl zero_le_one hε.le }

/-- `FinalAssemblyComparison` from comparison data for the parameters `ε'`, `α'`, `L'`, `K'`, `Ω'` and the seed `S'`, if these are
equal to the given ones. Every graph with two derivatives which is close to the data has a property `Q`, and every exact undamped
solution which continues the seed and whose graph has the property `Q` has the property `Φ`. -/
theorem finalAssemblyComparison_of_data {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}
    {n₁ q N₁ N₂ N₃ : ℕ} {C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ Hg ε α L K ε' α' L' K' low c₀ C₀ A : ℝ} {Ω Ω' : Angles}
    {Φ : (Phys → ℝ) → Prop} {S S' : Cover → ℝ} (hn : 2 ≤ n₁) (hε : ε = ε') (hα : α = α') (hL : L = L') (hK : K = K')
    (hΩ : Ω = Ω') (hS : S = S')
    (T : DampingLaterComparisonData pole ρ n₁ q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ Hg ε' α' L' K' low c₀ C₀ A Ω' S')
    {Q : (Phys → ℝ) → Prop} (hQ : ∀ U : Phys → ℝ, ContDiff ℝ 2 U → T.toDampingComparisonData.Close U → Q U)
    (hΦ : ∀ (J D ς : ℝ) (v : OuterDampingUndamped (2 * (n₁ - 1)) ε α L J 1 D Ω),
      OuterDampingContinues v K T.low₁ c₀ C₀ A ς S → Q v.graph → Φ v.graph) :
    FinalAssemblyComparison pole ρ n₁ q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ Hg ε α L K low c₀ C₀ A Ω Φ S := by
  subst hε hα hL hK hΩ hS
  exact ⟨T, fun D ς v hv hclose ↦ hΦ _ D ς v hv (hQ _ (v.graph_smooth.of_le (by exact_mod_cast (by omega :
    2 ≤ 2 * (n₁ - 1)))) hclose)⟩

end NLW
