module

public import NLW.Acoustic.OuterChartDataSeedControl

/-! # The coefficient `Γ` of the transition layer on a subfamily of charts

Sections 4.2 and 4.3, for the transition layer constructed from its traces at `κ = 1`: the positive
coefficient `Γ` has bounds on smaller disks of the charts of a subfamily
(`exists_outerChartSeedDensity_inner`).
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S}

/-- The positive coefficient `Γ` on the smaller disks of a subfamily. -/
theorem exists_outerChartSeedDensity_inner (T : SeedTaperTraces S) (j : P → K)
    {Y₁ : P → Set (ℝ × ℝ)} (hY : ∀ i, Y₁ i ⊆ S.disk (j i)) : ∃ γ₀ Γmax : ℝ, γ₀ ≤ Γmax ∧
      OuterChartDensity Y₁ (fun i ↦ outerChartSeedDensity T (j i)) γ₀ Γmax := by
  obtain ⟨γ₀, Γmax, hγ, hΓ⟩ := exists_outerChartSeedDensity T
  exact ⟨γ₀, Γmax, hγ, hΓ.pos, fun n ↦ ((hΓ.bounded n).reindex j).mono_set hY hY,
    fun i y hy ↦ hΓ.mem (j i) y (hY i hy)⟩

end NLW
