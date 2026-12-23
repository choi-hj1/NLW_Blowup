module

public import NLW.Acoustic.OuterPhaseExpandMean
public import NLW.Acoustic.OuterPhaseExpandTwo
import NLW.Acoustic.OuterPhaseAdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean of the outgoing data with its correction

Section 4.3, (4.15) and the proof of Theorem 2. The mean of the outgoing data is the mean of the
inward potential at `κ = 1` plus a correction of size `ε³` with bounded derivatives. Its first two
physical derivatives are small.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- A function of the chart position with two derivatives at most `b`, multiplied by `ε³`, has as a function on the
sphere of radius `R` the description without waves with the error `2 b ε²`. Here `R ≥ 1` and `0 ≤ ε ≤ 1`. -/
private theorem correction_leading {ι : Type*} {R ε κ b : ℝ} {c₀ n : UnitSphere} {w : ι → OuterPhaseWave}
    {μ : ℝ × ℝ → ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (h : OuterPhaseExpandTwo b μ (frameProjection c₀ (R • (n : Space)))) :
    OuterPhaseLeading R ε (2 * b * ε ^ 2) 0 0 ∅ w
      (fun q ↦ ε ^ 3 * μ (frameProjection c₀ (R • q.2.2))) κ n := by
  have hb := h.nonneg
  have hR₀ : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  let L : Profile →L[ℝ] ℝ × ℝ := (frameProjectionCLM c₀).comp
    (R • (ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))
  have hL (q : Profile) : L q + 0 = frameProjection c₀ (R • q.2.2) := add_zero _
  have h₁ : OuterPhaseExpandTwo (|ε ^ 3| * b) (fun y ↦ ε ^ 3 * μ y) (L (0, κ, (n : Space)) + 0) := by
    rw [hL]
    exact h.const_mul (ε ^ 3)
  have hjet := OuterPhaseExpandTwo.jet (J := R) (s := 1) L 0 zero_le_one h₁ fun t r v ↦ by
    have h₂ : L (t, r, R⁻¹ • v) = frameProjectionCLM c₀ v := by
      change frameProjectionCLM c₀ (R • (R⁻¹ • v)) = _
      rw [smul_smul, mul_inv_cancel₀ hR₀, one_smul]
    have h₃ : ‖frameProjectionCLM c₀ v‖ ≤ ‖v‖ := ((frameProjectionCLM c₀).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (norm_frameProjectionCLM_le_one c₀))
    rw [h₂, one_mul]
    unfold outerPhaseExpandSize
    linarith only [h₃, abs_nonneg t, abs_nonneg r]
  simp only [hL] at hjet
  have hε₃ : ε ^ 3 = ε * ε ^ 2 := by ring
  have hbε : 0 ≤ b * ε ^ 2 := by positivity
  refine (hjet.mono (c₁ := ε * (2 * b * ε ^ 2 / 2)) (c₂ := 2 * b * ε ^ 2 / 2) (le_of_eq ?_) ?_).leading hR hε hε₁
    (by positivity)
  · rw [abs_of_nonneg (pow_nonneg hε 3), hε₃]
    ring
  · rw [abs_of_nonneg (pow_nonneg hε 3), hε₃]
    calc _ = ε * (b * ε ^ 2) := by ring
      _ ≤ 1 * (b * ε ^ 2) := mul_le_mul_of_nonneg_right hε₁ hbε
      _ = _ := by ring

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- Let the index `i` stand for the chart about the packet `g i`, and let `μ i` be smooth functions of the chart position
with bounds for the derivatives of the orders one and two which are uniform in `i`. A function `ν` of the chart position
which is twice differentiable at the position of `n`, and which near it is the mean of the history plus `ε³ μ i`, has a
description without waves with an error `B ε^(1/2)`, for all small `ε`. The point `J n` is in the open hemisphere of the
chart. The constant and the bound for `ε` depend on the history and on the family. -/
theorem exists_finalPhaseBounds_mean_leading {ι P : Type*} (g : P → H.OuterChartPackets) {μ : P → ℝ × ℝ → ℝ}
    (hμ : ∀ i, ContDiff ℝ ∞ (μ i)) (hb : ∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) :
    ∃ B ≥ (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ i, (g i).1.eps < δ₀ → ∀ (n : UnitSphere) (ν : ℝ × ℝ → ℝ),
      let u := (g i).1
      let y₀ := frameProjection ((H.packet u).centers (g i).2) (u.radius • (n : Space))
      u.radius • (n : Space) ∈ frameChartHemisphere ((H.packet u).centers (g i).2) u.radius →
      ContDiffAt ℝ 2 ν y₀ →
      (ν =ᶠ[𝓝 y₀] fun y ↦ H.outerChartMean (H.outerChartIndex (g i)) y + u.eps ^ 3 * μ i y) →
      ∀ (κ : ℝ) (w : ι → OuterPhaseWave), OuterPhaseLeading u.radius u.eps (B * u.eps ^ (1 / 2 : ℝ)) 0 0 ∅ w
        (fun q ↦ ν (frameProjection ((H.packet u).centers (g i).2) (u.radius • q.2.2))) κ n := by
  obtain ⟨B, hB, δ₀, hδ₀, hmean⟩ := H.exists_outerPhaseExpand_mean_leading (ι := ι)
  obtain ⟨C₁, h₁⟩ := hb 1
  obtain ⟨C₂, h₂⟩ := hb 2
  let b := |C₁| + |C₂|
  have hb₀ : 0 ≤ b := by positivity
  refine ⟨B + 2 * b, by positivity, δ₀, hδ₀, ?_⟩
  intro i hi n ν u y₀ hn hν he κ w
  have hε : 0 < u.eps := u.eps_pos
  have hε₁ : u.eps ≤ 1 := (H.scales u).eps_le_one
  have hR : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hμ₂ : ContDiffAt ℝ 2 (μ i) y₀ := (hμ i).contDiffAt.of_le (by simp)
  have htwo : OuterPhaseExpandTwo b (μ i) y₀ := OuterPhaseExpandTwo.of_iterated hb₀ hμ₂
    ((h₁ i y₀).trans ((le_abs_self C₁).trans (le_add_of_nonneg_right (abs_nonneg _))))
    ((h₂ i y₀).trans ((le_abs_self C₂).trans (le_add_of_nonneg_left (abs_nonneg _))))
  -- The mean of the history itself.
  have hlead := hmean (g i) hi n (fun y ↦ ν y - u.eps ^ 3 * μ i y) hn (hν.sub (contDiffAt_const.mul hμ₂))
    (he.mono fun y hy ↦ sub_eq_of_eq_add hy) κ w
  have hsum := hlead.add (correction_leading (κ := κ) (w := w) hR hε.le hε₁ htwo)
  rw [add_zero] at hsum
  have hpow : u.eps ^ 2 ≤ u.eps ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hη : B * u.eps ^ (1 / 2 : ℝ) + 2 * b * u.eps ^ 2 ≤ (B + 2 * b) * u.eps ^ (1 / 2 : ℝ) := by
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (by positivity))
  refine (hsum.mono hε.le hη).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  exact (sub_add_cancel _ _).symm

end SeedTaperHistory

end NLW
