module

public import NLW.Acoustic.OuterChartRefLocal
public import NLW.Acoustic.OuterChartRefFlatHeight
public import NLW.Acoustic.OuterChartRefChart
import all NLW.Acoustic.OuterChartRefHeight
import NLW.Acoustic.OuterChartRefTransfer
import NLW.Acoustic.OuterExactWords
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The words of the graph height

Section 6.3. The derivatives of the height of the graphs have polynomial size on the outgoing
interval. Over a chart this follows from the bounds of the profile of the chart solution, up to both
ends of the interval by continuity. Over the slow set the graph is almost simple, and the nonempty
words are at most two.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open private word_height from NLW.Acoustic.OuterChartRefHeight

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter

/-- Over a chart: if the height is on `(a, b)` the one of the profile `O` near the direction `y`, and `OuterChartRefSolution`
holds at the points of the chart for `a ≤ t ≤ b`, then the words of the height through order `M + 2` are at most `K ε ^ (-q)`
for `a ≤ t ≤ b`. The constant `K` depends on `M` and on the constant `C` of the chart bounds. -/
theorem exists_outerFinal_height_word_chart (M : ℕ) (C : ℝ) : ∃ K ≥ (1 : ℝ), ∀ {ε J a b : ℝ} {q : ℕ} {e : Fin 2 → Space}
    {F : OuterFrame} {O : OuterProfile} {g w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} {s : ℝ → ℝ}
    {height : Phys → ℝ} {θ : Angles} {y : UnitSphere}, ε ≠ 0 → 1 ≤ J → (∀ v, ‖e v‖ ≤ 1) → a < b →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
      (∀ t ∈ Ioo a b, OuterChartRefGraph ε J e F O height t y) →
      (∀ t ∈ Icc a b, OuterChartRefSolution ε C (s t) M q O F g w p
        (outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space))))) →
      ∀ t ∈ Icc a b, ∀ v : List MixedLetter, v.length ≤ M + 2 →
        |dampingAmbientWord J height v (t, (θ, (y : Space)))| ≤ K * (ε ^ q)⁻¹ := by
  obtain ⟨K, hK, hmap⟩ := exists_outerChartRefTame_map (M + 2) C
  refine ⟨K, hK, fun {ε J a b q e F O g w p s height θ y} hε hJ he hab hh hhp hgraph hsol t ht v hv ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ |dampingAmbientWord J height v (t, (θ, (y : Space)))|
  have hf : Continuous f := ((contDiff_outerExactWord hh v).continuous.comp
    (continuous_id.prodMk continuous_const)).abs
  have hIoo : Ioo a b ⊆ {t | f t ≤ K * (ε ^ q)⁻¹} := by
    intro t ht
    have hS := hsol t (Ioo_subset_Icc_self ht)
    have h₁ := (hmap (F := F) (z := (t, (θ, (y : Space)))) hε hJ zero_lt_one le_rfl zero_lt_one le_rfl he
      hS.bounds.fast (mem_sphere_zero_iff_norm.mp y.2).le).1 hS.height_word
    have h₂ := h₁.all le_rfl v hv
    rw [mixedWordWeight_one_one, one_mul] at h₂
    have h₃ := ((hgraph t ht).words hh hhp hS.profile_smooth hS.profile_periodic (M + 2)).self_of_nhds v hv θ
    change |dampingAmbientWord J height v (t, (θ, (y : Space)))| ≤ _
    rw [h₃]
    exact h₂
  have hcl := closure_minimal hIoo (isClosed_le hf continuous_const)
  rw [closure_Ioo hab.ne] at hcl
  exact hcl ht

/-- Over the slow set: the nonempty words of a height which is almost simple are at most two. -/
theorem outerFinal_height_word_flat {ε c₀ J t : ℝ} {n A : ℕ} {height : Phys → ℝ} {θ : Angles} {y : UnitSphere}
    (h : OuterChartRefFlatHeight ε c₀ J n A height t θ y) (hh : ContDiff ℝ ∞ height) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {v : List MixedLetter} (hv₀ : 0 < v.length) (hv : v.length ≤ n) :
    |dampingAmbientWord J height v (t, (θ, (y : Space)))| ≤ 2 := by
  have h₁ := h v hv
  have he : (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀)) = fun z ↦ height z - ((1 + ε ^ 2 * c₀) - z.1) :=
    funext fun z ↦ by ring
  rw [he] at h₁
  rw [word_height (J := J) (a := 1 + ε ^ 2 * c₀) hh (List.length_pos_iff.mp hv₀)]
  have h₂ : |(if v = [none] then (-1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have h₃ := pow_le_one₀ (n := A) hε hε₁
  exact (abs_add_le _ _).trans (by linarith only [h₁, h₂, h₃])

end NLW
