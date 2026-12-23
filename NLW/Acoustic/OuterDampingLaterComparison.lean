module

public import NLW.Acoustic.OuterDampingComparison
public import NLW.Acoustic.OuterDampingLater
public import NLW.Acoustic.OuterExactGraphGlobal
public import NLW.Radial.CutScale
import NLW.Acoustic.TiltedTimeActual
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparisons with a later start of the damped evolution

Section 4.1, (4.8), Section 6.2 and Corollary 6.4. The seed is exact from the graph `s = s₀` through
the graph `s = ε² a₂`. Two graphs between them are chosen, such that a constant height separates
them. The damped evolution starts at the later one, and the tilted time function contains the
earlier one.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

/-- Section 6.2 and Corollary 6.4: the comparison functions of `DampingComparisonData` and two
graphs `s = later < start` between the first graph `s₀` of the slab and the last graph `ε² a₂`
through which the seed is exact. The graph `start` lies above the height `low₁`, and the constant
height `level` separates it from the graph `later`. -/
structure DampingLaterComparisonData {n : ℕ} (pole : Fin n → UnitSphere)
    (ρ : Fin n → Space → UnitSphere) (m q N₁ N₂ N₃ : ℕ)
    (C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low c₀ C₀ A : ℝ) (Ω : Angles) (S : Cover → ℝ) extends
    DampingComparisonData pole ρ m q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low c₀ C₀ A Ω S where
  later : ℝ
  start : ℝ
  level : ℝ
  lt_later : s₀ < later
  later_lt : later < start
  start_lt : start < ε ^ 2 * a₂
  height_start : ∀ (θ : Angles) (y : UnitSphere), low₁ < height (start, θ, (y : Space))
  height_start_le : ∀ (θ : Angles) (y : UnitSphere), height (start, θ, (y : Space)) ≤ level
  height_later : ∀ (θ : Angles) (y : UnitSphere), level < height (later, θ, (y : Space))

/-- Section 6.2 and Corollary 6.4: the undamped outer solution with a later graph for the start of
the damped evolution, for given comparison data `T`. The parameters and the other hypotheses are
those of `eventually_exists_continues_of_data`. The graph of the solution is close to the comparison
functions of `T`. -/
theorem eventually_exists_laterStart_of_data {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ ℓ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hℓ : 0 < ℓ)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ < R₁) {q : ℕ} (hq : 1 ≤ q) {H ω₀ : ℝ}
    (hH : 0 ≤ H) (hω : 0 ≤ ω₀) :
    ∃ N₁ N₂ N₃ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      0 < α → α ≤ 1 → ∀ {K low c₀ C₀ A : ℝ} {Ω : Angles} {S : Cover → ℝ},
        |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ → DampingSeedExact ε α L K low Ω (4 * m + 20) S →
        ∀ T : DampingLaterComparisonData pole ρ m q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low
          c₀ C₀ A Ω S,
        ∃ (D ς a₁ s₂ : ℝ) (v : OuterDampingUndamped (2 * (m - 1)) ε α L T.J 1 D Ω),
          low < T.low₁ ∧ T.low₁ < K / 2 ∧ OuterDampingContinues v K T.low₁ c₀ C₀ A ς S ∧
            OuterDampingLaterStart v T.low₁ a₁ s₂ T.level ∧
              T.toDampingComparisonData.Close v.graph := by
  obtain ⟨N₁, N₂, N₃, h⟩ := eventually_exists_continues_of_data hnet hm hC₁ hC₂ hμ₁ hμ₂ hℓ M₁ hR₀
    hR hq hH hω
  refine ⟨N₁, N₂, N₃, h.mono fun ε h ↦ ?_⟩
  intro p hp hround α L hα hα₁ K low c₀ C₀ A Ω S hΩ₁ hΩ₂ hS T
  obtain ⟨D, ς, v, hvh, hD, hv, hclose⟩ := h p hp hround hα hα₁ hΩ₁ hΩ₂ hS T.toDampingComparisonData
  let y₀ : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hvt (t : ℝ) (θ : Angles) (y : UnitSphere) :
      v.height (t - T.s₀ + 1, θ, (y : Space)) = T.height (t, θ, (y : Space)) := by
    rw [hvh]
    change T.height (t - T.s₀ + 1 + (T.s₀ - 1), θ, (y : Space)) = _
    rw [show t - T.s₀ + 1 + (T.s₀ - 1) = t by ring]
  refine ⟨D, ς, T.start - T.s₀ + 1, T.later - T.s₀ + 1, v,
    (T.height_exact (0, 0) y₀).trans_le (T.height_level _ _),
    (T.height_slab (0, 0) y₀).trans (T.height_slab_lt _ _), hv,
    { later := by linarith only [T.lt_later]
      start := by linarith only [T.later_lt]
      stop := by linarith only [T.start_lt, hD]
      start_low := fun θ y ↦ (T.height_start θ y).trans_eq (hvt _ θ y).symm
      start_le := fun θ y ↦ (hvt _ θ y).trans_le (T.height_start_le θ y)
      level_lt := fun θ y ↦ (T.height_later θ y).trans_eq (hvt _ θ y).symm }, hclose⟩

/-- Section 6.2 and Corollary 6.4: the undamped outer solution with a later graph for the start of
the damped evolution, from the comparisons. The parameters and the hypotheses are those of
`eventually_exists_continues_of_comparison`, with `DampingLaterComparisonData` in place of
`DampingComparisonData`. -/
theorem eventually_exists_laterStart_of_comparison {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ ℓ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hℓ : 0 < ℓ)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ < R₁) {q : ℕ} (hq : 1 ≤ q) {H ω₀ : ℝ}
    (hH : 0 ≤ H) (hω : 0 ≤ ω₀) :
    ∃ N₁ N₂ N₃ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      0 < α → α ≤ 1 → ∀ {K low c₀ C₀ A : ℝ} {Ω : Angles} {S : Cover → ℝ},
        |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ → DampingSeedExact ε α L K low Ω (4 * m + 20) S →
        Nonempty (DampingLaterComparisonData pole ρ m q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low
          c₀ C₀ A Ω S) →
        ∃ (low₁ J D ς a₁ s₂ level : ℝ) (v : OuterDampingUndamped (2 * (m - 1)) ε α L J 1 D Ω),
          low < low₁ ∧ low₁ < K / 2 ∧ OuterDampingContinues v K low₁ c₀ C₀ A ς S ∧
            OuterDampingLaterStart v low₁ a₁ s₂ level := by
  obtain ⟨N₁, N₂, N₃, h⟩ := eventually_exists_laterStart_of_data hnet hm hC₁ hC₂ hμ₁ hμ₂ hℓ M₁ hR₀
    hR hq hH hω
  refine ⟨N₁, N₂, N₃, h.mono fun ε h ↦ ?_⟩
  intro p hp hround α L hα hα₁ K low c₀ C₀ A Ω S hΩ₁ hΩ₂ hS ⟨T⟩
  obtain ⟨D, ς, a₁, s₂, v, h₁, h₂, hv, hl, -⟩ := h p hp hround hα hα₁ hΩ₁ hΩ₂ hS T
  exact ⟨T.low₁, T.J, D, ς, a₁, s₂, T.level, v, h₁, h₂, hv, hl⟩

private theorem tendsto_dampingLater_height (M₁ C : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * (M₁ * Real.log (1 / ε) + C)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ ↦ ε * (M₁ * -(ε * Real.log ε)) + ε ^ 2 * C) (𝓝 0)
      (𝓝 (0 * (M₁ * -(0 * Real.log 0)) + 0 ^ 2 * C)) :=
    ((continuous_id.mul (continuous_const.mul Real.continuous_mul_log.neg)).add
      ((continuous_pow 2).mul continuous_const)).tendsto 0
  rw [zero_mul, zero_pow two_ne_zero, zero_mul, add_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr fun ε ↦ ?_
  rw [one_div, Real.log_inv]
  ring

/-- Section 4.1, (4.8), and Sections 6.2 and 6.3: the graphs of `DampingLaterComparisonData`. Let
the graph data satisfy their bounds with a constant `M`, let `ε B ≤ 1`, `sₗ ≤ 0`, `3 / 2 ≤ sᵤ` and
`sₗ ≤ ε² a`, and let the first parameter `a` satisfy `-M₁ log (1 / ε) ≤ a ≤ R₀`. Put `m = 2 M + 1`
and `a₂ = a + 4 m + 4`. For small `ε` there is one smooth periodic height, equal to the corrected
height for `sₗ ≤ s ≤ sᵤ` and decreasing in `s`. The graphs `r = a < a + 1 < a + 2 < a + 2 m + 3 <
a₂` have the positions which are required for the first graph, the first graph of the slab, the
graphs `later` and `start`, and the last graph on which the seed is exact. Here `low₁ = 1 + ε² (c₀ -
a₂ + m)` and `level = 1 + ε² (c₀ - a - 3 - m)`, and `low` is any number below `1 + ε² (c₀ - a₂ -
m)`. -/
theorem eventually_exists_dampingLaterGraph {M : ℝ} (hM : 0 ≤ M) (M₁ R₀ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {B c₀ sₗ sᵤ a : ℝ} {Q : P → ℝ} {H : Angles × Space → ℝ} {e : P → ℝ},
      let m := 2 * M + 1
      let a₂ := a + 4 * m + 4
      let low₁ := 1 + ε ^ 2 * (c₀ - a₂ + m)
      let level := 1 + ε ^ 2 * (c₀ - a - 3 - m)
      ε * B ≤ 1 → sₗ ≤ 0 → 3 / 2 ≤ sᵤ → sₗ ≤ ε ^ 2 * a →
      -(M₁ * Real.log (1 / ε)) ≤ a → a ≤ R₀ →
      OuterExactGraphData M B ε c₀ (sₗ - ε ^ 2) (sᵤ + ε ^ 2) Q H e →
      ∃ height : P → ℝ, ContDiff ℝ ∞ height ∧ AcousticPhysicalPeriodic height ∧
        (∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) ∧
        (∀ t ∈ Icc sₗ sᵤ, ∀ (θ : Angles) (y : UnitSphere),
          height (t, θ, (y : Space)) = outerExactGraphHeight ε c₀ Q H e (t, θ, (y : Space))) ∧
        ε ^ 2 * a < ε ^ 2 * (a + 1) ∧ ε ^ 2 * (a + 1) < ε ^ 2 * (a + 2) ∧
        ε ^ 2 * (a + 2) < ε ^ 2 * (a + 2 * m + 3) ∧ ε ^ 2 * (a + 2 * m + 3) < ε ^ 2 * a₂ ∧
        ∀ (θ : Angles) (y : UnitSphere),
          height (ε ^ 2 * a, θ, (y : Space)) < radialCut ε ∧
          (∀ low < 1 + ε ^ 2 * (c₀ - a₂ - m), low < height (ε ^ 2 * a₂, θ, (y : Space))) ∧
          height (ε ^ 2 * a₂, θ, (y : Space)) ≤ low₁ ∧
          low₁ < height (ε ^ 2 * (a + 1), θ, (y : Space)) ∧
          height (ε ^ 2 * (a + 1), θ, (y : Space)) < radialCut ε / 2 ∧
          low₁ < height (ε ^ 2 * (a + 2 * m + 3), θ, (y : Space)) ∧
          height (ε ^ 2 * (a + 2 * m + 3), θ, (y : Space)) ≤ level ∧
          level < height (ε ^ 2 * (a + 2), θ, (y : Space)) ∧
          height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ) := by
  obtain ⟨ε₀, hε₀, hgraph⟩ := exists_outerExactGraph_height M hM
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hε₀),
    (tendsto_dampingLater_height M₁ (3 * M + 1)).eventually (Iio_mem_nhds one_pos),
    (tendsto_dampingLater_height 0 (R₀ + 4 * (2 * M + 1) + 4)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)),
    tendsto_radialCut_atTop.eventually (eventually_gt_atTop 4)] with ε hε hle hfirst hlast hcut
  intro B c₀ sₗ sᵤ a Q H e m a₂ low₁ level hB hsₗ hsᵤ hsa hlog haR hdata
  have hε : 0 < ε := hε
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hfirst : ε ^ 2 * (M₁ * Real.log (1 / ε) + (3 * M + 1)) < 1 := hfirst
  have hlast : ε ^ 2 * (0 * Real.log (1 / ε) + (R₀ + 4 * (2 * M + 1) + 4)) < 3 / 2 := hlast
  have hm : m = 2 * M + 1 := rfl
  have ha₂ : a₂ = a + 4 * m + 4 := rfl
  obtain ⟨height, hh, hhp, hrate, heq, hbound, hstop⟩ := hgraph hε hle hB hsₗ hsᵤ hdata
  have hmono {u v : ℝ} (h : u ≤ v) : ε ^ 2 * u ≤ ε ^ 2 * v :=
    mul_le_mul_of_nonneg_left h hε₂.le
  have hstrict {u v : ℝ} (h : u < v) : ε ^ 2 * u < ε ^ 2 * v := mul_lt_mul_of_pos_left h hε₂
  -- The parameters lie in the interval of the graph data.
  have ha₂u : ε ^ 2 * a₂ ≤ sᵤ := by
    have h := hmono (by linarith only [haR, hm, ha₂] :
      a₂ ≤ 0 * Real.log (1 / ε) + (R₀ + 4 * (2 * M + 1) + 4))
    linarith only [h, hlast, hsᵤ]
  have hb {r : ℝ} (h₁ : a ≤ r) (h₂ : r ≤ a₂) : TiltedGraphBound height ε c₀ (2 * M + 1) (ε ^ 2 * r) :=
    hbound _ ⟨hsa.trans (hmono h₁), (hmono h₂).trans ha₂u⟩
  have hb₀ := hb le_rfl (by linarith only [hm, ha₂, hM])
  have hb₁ := hb (r := a + 1) (by linarith only) (by linarith only [hm, ha₂, hM])
  have hb₂ := hb (r := a + 2) (by linarith only) (by linarith only [hm, ha₂, hM])
  have hb₃ := hb (r := a + 2 * m + 3) (by linarith only [hm, hM]) (by linarith only [hm, ha₂, hM])
  have hb₄ := hb (r := a₂) (by linarith only [hm, ha₂, hM]) le_rfl
  -- All heights on the first graphs are below two.
  have htop : ε ^ 2 * (c₀ - a + m) < 1 := by
    have h := hmono (by linarith only [hlog, (abs_le.mp hdata.c₀_bound).2, hm] :
      c₀ - a + m ≤ M₁ * Real.log (1 / ε) + (3 * M + 1))
    linarith only [h, hfirst]
  refine ⟨height, hh, hhp, fun x ↦ lt_of_le_of_lt (hrate x).2 (by norm_num), heq,
    hstrict (by linarith only), hstrict (by linarith only), hstrict (by linarith only [hm, hM]),
    hstrict (by linarith only [hm, ha₂, hM]), fun θ y ↦ ?_⟩
  have h₀ := abs_le.mp (hb₀ θ y)
  have h₁ := abs_le.mp (hb₁ θ y)
  have h₂ := abs_le.mp (hb₂ θ y)
  have h₃ := abs_le.mp (hb₃ θ y)
  have h₄ := abs_le.mp (hb₄ θ y)
  rw [← hm] at h₀ h₁ h₂ h₃ h₄
  have hm₀ : 0 ≤ ε ^ 2 * m := mul_nonneg hε₂.le (by linarith only [hm, hM])
  have hexp : ε ^ 2 * a₂ = ε ^ 2 * a + 4 * (ε ^ 2 * m) + 4 * ε ^ 2 := by
    rw [ha₂]
    ring
  have hlow₁ : low₁ = 1 + ε ^ 2 * c₀ - ε ^ 2 * a₂ + ε ^ 2 * m := by
    simp only [low₁]
    ring
  have hlevel : level = 1 + ε ^ 2 * c₀ - ε ^ 2 * a - 3 * ε ^ 2 - ε ^ 2 * m := by
    simp only [level]
    ring
  refine ⟨?_, fun low hlow ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstop θ y⟩
  · linarith only [h₀.2, htop, hcut]
  · linarith only [h₄.1, hlow]
  · rw [hlow₁]
    linarith only [h₄.2]
  · rw [hlow₁]
    linarith only [h₁.1, hexp, hm₀, hε₂]
  · linarith only [h₁.2, htop, hcut, hε₂]
  · rw [hlow₁]
    linarith only [h₃.1, hexp, hm₀, hε₂]
  · rw [hlevel]
    linarith only [h₃.2, hm₀]
  · rw [hlevel]
    linarith only [h₂.1, hε₂]

end NLW
