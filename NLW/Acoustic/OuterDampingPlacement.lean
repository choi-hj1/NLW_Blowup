module

public import NLW.Acoustic.OuterExactGraphGlobal
public import NLW.Radial.CutScale
import NLW.Acoustic.TiltedTimeActual
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The position of the first graphs

Section 4.1, (4.8), and Sections 6.2 and 6.3. One family of tilted graphs is used from the first
graph `r = a`, the intended initial graph, through `s = 3 / 2`. This file establishes the geometric
placement of the graphs only; no seed equation or exactness is used. The two normalizations are
joined by `s = ε² r`. The graphs with parameters `r = a + 1` and `r = a + 2 m + 2` are separated by
a constant height, where `ε² m` is the distance of a graph from its constant height. All heights on
the first graphs are close to one, hence below half of the cutoff.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "P" => AcousticPhysicalSectionPoint

private theorem tendsto_damping_first_height (M₁ C : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * (M₁ * Real.log (1 / ε) + C)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ ↦ ε * (M₁ * -(ε * Real.log ε)) + ε ^ 2 * C) (𝓝 0)
      (𝓝 (0 * (M₁ * -(0 * Real.log 0)) + 0 ^ 2 * C)) :=
    ((continuous_id.mul (continuous_const.mul Real.continuous_mul_log.neg)).add
      ((continuous_pow 2).mul continuous_const)).tendsto 0
  rw [zero_mul, zero_pow two_ne_zero, zero_mul, add_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr fun ε ↦ ?_
  rw [one_div, Real.log_inv]
  ring

/-- Section 4.1, (4.8), and Sections 6.2 and 6.3: the graphs of the comparison. Let the graph data
satisfy their bounds with a constant `M`, let `ε B ≤ 1`, `sₗ ≤ 0`, `3 / 2 ≤ sᵤ` and `sₗ ≤ ε² a`, and
let the first parameter `a` satisfy `-M₁ log (1 / ε) ≤ a ≤ R₀`. Put `m = 2 M + 1` and `a₂ = a + 2 m
+ 2`. For small `ε` there is one smooth periodic height, equal to the corrected height for `sₗ ≤ s ≤
sᵤ` and decreasing in `s`, such that the graph `r = a` lies below `K = radialCut ε`, the constant
height `low₁ = 1 + ε² (c₀ - a₂ + m)` separates the graphs `r = a₂` and `r = a + 1`, the graph `r = a
+ 1` lies below `K / 2`, the graph `r = a₂` lies above every `low < 1 + ε² (c₀ - a₂ - m)`, and the
graph `s = 3 / 2` lies below `-1 / 4`. -/
theorem eventually_exists_dampingGraph {M : ℝ} (hM : 0 ≤ M) (M₁ R₀ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {B c₀ sₗ sᵤ a : ℝ} {Q : P → ℝ} {H : Angles × Space → ℝ} {e : P → ℝ},
      let m := 2 * M + 1
      let a₂ := a + 2 * m + 2
      let low₁ := 1 + ε ^ 2 * (c₀ - a₂ + m)
      ε * B ≤ 1 → sₗ ≤ 0 → 3 / 2 ≤ sᵤ → sₗ ≤ ε ^ 2 * a →
      -(M₁ * Real.log (1 / ε)) ≤ a → a ≤ R₀ →
      OuterExactGraphData M B ε c₀ (sₗ - ε ^ 2) (sᵤ + ε ^ 2) Q H e →
      ∃ height : P → ℝ, ContDiff ℝ ∞ height ∧ AcousticPhysicalPeriodic height ∧
        (∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) ∧
        (∀ t ∈ Icc sₗ sᵤ, ∀ (θ : Angles) (y : UnitSphere),
          height (t, θ, (y : Space)) = outerExactGraphHeight ε c₀ Q H e (t, θ, (y : Space))) ∧
        ε ^ 2 * (a + 1) ∈ Ioo (ε ^ 2 * a) (ε ^ 2 * a₂) ∧
        ∀ (θ : Angles) (y : UnitSphere),
          height (ε ^ 2 * a, θ, (y : Space)) < radialCut ε ∧
          (∀ low < 1 + ε ^ 2 * (c₀ - a₂ - m), low < height (ε ^ 2 * a₂, θ, (y : Space))) ∧
          height (ε ^ 2 * a₂, θ, (y : Space)) ≤ low₁ ∧
          low₁ < height (ε ^ 2 * (a + 1), θ, (y : Space)) ∧
          height (ε ^ 2 * (a + 1), θ, (y : Space)) < radialCut ε / 2 ∧
          height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ) := by
  obtain ⟨ε₀, hε₀, hgraph⟩ := exists_outerExactGraph_height M hM
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hε₀),
    (tendsto_damping_first_height M₁ (3 * M + 1)).eventually (Iio_mem_nhds one_pos),
    (tendsto_damping_first_height 0 (R₀ + 2 * (2 * M + 1) + 2)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)),
    tendsto_radialCut_atTop.eventually (eventually_gt_atTop 4)] with ε hε hle hfirst hlast hcut
  intro B c₀ sₗ sᵤ a Q H e m a₂ low₁ hB hsₗ hsᵤ hsa hlog haR hdata
  have hε : 0 < ε := hε
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hfirst : ε ^ 2 * (M₁ * Real.log (1 / ε) + (3 * M + 1)) < 1 := hfirst
  have hlast : ε ^ 2 * (0 * Real.log (1 / ε) + (R₀ + 2 * (2 * M + 1) + 2)) < 3 / 2 := hlast
  have hm : m = 2 * M + 1 := rfl
  have ha₂ : a₂ = a + 2 * m + 2 := rfl
  obtain ⟨height, hh, hhp, hrate, heq, hbound, hstop⟩ := hgraph hε hle hB hsₗ hsᵤ hdata
  have hmono {u v : ℝ} (h : u ≤ v) : ε ^ 2 * u ≤ ε ^ 2 * v :=
    mul_le_mul_of_nonneg_left h hε₂.le
  -- The three parameters lie in the interval of the graph data.
  have ha₂u : ε ^ 2 * a₂ ≤ sᵤ := by
    have h := hmono (by linarith only [haR, hm, ha₂] :
      a₂ ≤ 0 * Real.log (1 / ε) + (R₀ + 2 * (2 * M + 1) + 2))
    linarith only [h, hlast, hsᵤ]
  have hle₁ : ε ^ 2 * a ≤ ε ^ 2 * (a + 1) := hmono (by linarith only)
  have hle₂ : ε ^ 2 * (a + 1) ≤ ε ^ 2 * a₂ := hmono (by linarith only [hm, ha₂, hM])
  have hb₀ := hbound _ ⟨hsa, (hle₁.trans hle₂).trans ha₂u⟩
  have hb₁ := hbound _ ⟨hsa.trans hle₁, hle₂.trans ha₂u⟩
  have hb₂ := hbound _ ⟨(hsa.trans hle₁).trans hle₂, ha₂u⟩
  -- All heights on the first graphs are below two.
  have htop : ε ^ 2 * (c₀ - a + m) < 1 := by
    have h := hmono (by linarith only [hlog, (abs_le.mp hdata.c₀_bound).2, hm] :
      c₀ - a + m ≤ M₁ * Real.log (1 / ε) + (3 * M + 1))
    linarith only [h, hfirst]
  refine ⟨height, hh, hhp, fun x ↦ lt_of_le_of_lt (hrate x).2 (by norm_num), heq,
    ⟨mul_lt_mul_of_pos_left (by linarith only) hε₂,
      mul_lt_mul_of_pos_left (by linarith only [hm, ha₂, hM]) hε₂⟩, fun θ y ↦ ?_⟩
  have h₀ := abs_le.mp (hb₀ θ y)
  have h₁ := abs_le.mp (hb₁ θ y)
  have h₂ := abs_le.mp (hb₂ θ y)
  have hgap : 0 < ε ^ 2 * (a₂ - (a + 1) - 2 * m) :=
    mul_pos hε₂ (by linarith only [ha₂])
  refine ⟨?_, fun low hlow ↦ ?_, ?_, ?_, ?_, hstop θ y⟩
  · linarith only [h₀.2, htop, hcut]
  · linarith only [h₂.1, hlow]
  · change _ ≤ 1 + ε ^ 2 * (c₀ - a₂ + m)
    linarith only [h₂.2]
  · change 1 + ε ^ 2 * (c₀ - a₂ + m) < _
    linarith only [h₁.1, hgap]
  · linarith only [h₁.2, htop, hcut, hle₁]

end NLW
