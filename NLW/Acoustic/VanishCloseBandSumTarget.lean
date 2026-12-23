module

public import NLW.Acoustic.VanishCloseBandSumRatio
public import NLW.Acoustic.VanishCloseBandSumStep

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumFrozen
import all NLW.Acoustic.VanishCloseHighFaceConverge
import all NLW.Acoustic.VanishCloseSymbolsCompare
import all NLW.Scalar.LogBandFixedExtraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limit of the band sums on the carrier

Section 8.9, (8.34): on the carrier of the limit measures the band sum becomes the function `F_J (k)
φ (l)` (`χ_J⁺ (k) χ₀ (k̂)` in the paper) times the value of the symbol in the frozen coefficients at
relative magnitude one (the convergence is proved in `VanishCloseBandSumUniform`). Here `k` and `l`
are the magnitudes in the frozen metric, which are obtained from the slots of the carrier with the
ratio of the two lengths. The library slots are normalized without `2 π`.

* `vanishCloseBandSumProfile`: the function `F_J (k) φ (l)` on the carrier.
* `vanishCloseBandSumValue`: the value of a chart function.
* `continuousOn_vanishCloseBandSumProfile`, `continuousOn_vanishCloseBandSumValue`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "F₀" => graphJoinBandStep
local notation "φb" => graphJoinBandTopCutoff

/-- The step `F_J` in the compact coordinate of the magnitude `k = 2 π q`, equal to one at infinity. -/
@[expose] def vanishCloseStepProfile (n w : ℕ → ℝ) (J : ℕ) : ℝ → ℝ :=
  compactifyProfile (fun q ↦ F₀ ((2 * Real.pi * q - n J) / w J)) 1

/-- The cutoff `φ (l)` in the compact coordinate, with `l = τ q`, equal to zero at infinity. -/
@[expose] def vanishCloseTopProfile (τ : ℝ) : ℝ → ℝ := compactifyProfile (fun q ↦ φb (τ * q)) 0

theorem contDiff_vanishCloseStepProfile (n : ℕ → ℝ) {w : ℕ → ℝ} {J : ℕ} (hw : 0 < w J) :
    ContDiff ℝ ∞ (vanishCloseStepProfile n w J) := by
  obtain ⟨hs, -, -, hr, -⟩ := graph_join_band_step_spec
  refine contDiff_compactifyProfile (b := max 0 ((n J + w J) / (2 * Real.pi))) (hs.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)) (le_max_left _ _) fun q hq ↦ ?_
  have h := (div_le_iff₀ Real.two_pi_pos).mp ((le_max_right _ _).trans hq)
  exact hr _ ((le_div_iff₀ hw).mpr (by linarith only [h]))

theorem contDiff_vanishCloseTopProfile {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ ∞ (vanishCloseTopProfile τ) := by
  obtain ⟨hs, -, -, -, -, h₀, -, -⟩ := graph_join_log_band_cutoff_spec
  have hb : 0 ≤ narrowWindowB / 5 / τ := div_nonneg (by norm_num [narrowWindowB]) hτ.le
  refine contDiff_compactifyProfile (hs.comp (contDiff_const.mul contDiff_id)) hb fun q hq ↦ h₀ _ ?_
  rw [ge_iff_le, ← div_le_iff₀' hτ]
  exact hq

theorem vanishCloseStepProfile_mem (n w : ℕ → ℝ) (J : ℕ) (u : ℝ) :
    vanishCloseStepProfile n w J u ∈ Icc (0 : ℝ) 1 := by
  unfold vanishCloseStepProfile compactifyProfile
  split
  · exact graph_join_band_step_spec.2.1 _
  · exact ⟨zero_le_one, le_rfl⟩

theorem vanishCloseTopProfile_mem (τ u : ℝ) : vanishCloseTopProfile τ u ∈ Icc (0 : ℝ) 1 := by
  unfold vanishCloseTopProfile compactifyProfile
  split
  · exact graph_join_log_band_cutoff_spec.2.2.1 _
  · exact ⟨le_rfl, zero_le_one⟩

/-- A profile at the compact coordinate of a magnitude. -/
theorem compactifyProfile_ratio (f : ℝ → ℝ) (a : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    compactifyProfile f a (q / (1 + q)) = f q := by
  have h : 0 < 1 + q := by linarith only [hq]
  have h₁ : q / (1 + q) < 1 := (div_lt_one h).mpr (by linarith only)
  rw [compactifyProfile, ite_eq_left h₁]
  congr 1
  have h₂ : 1 - q / (1 + q) = 1 / (1 + q) := by
    rw [eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne']
    ring
  rw [h₂, div_div_div_cancel_right₀ h.ne', div_one]

/-- Compact coordinates of magnitudes with ratio close to one are close. -/
theorem abs_ratio_sub_le {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (h : |p / q - 1| ≤ ε) :
    |p / (1 + p) - q / (1 + q)| ≤ ε := by
  have h₁ : p / (1 + p) - q / (1 + q) = (p / q - 1) * (q / ((1 + p) * (1 + q))) := by
    field_simp
    ring
  have h₂ : q / ((1 + p) * (1 + q)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [hp, hq, mul_nonneg hp hq.le]
  rw [h₁, abs_mul, abs_of_nonneg (by positivity : 0 ≤ q / ((1 + p) * (1 + q)))]
  exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h

variable {outer : ℝ}

/-- (8.34): the function `F_J (k) φ (l)` on the carrier, in the magnitudes of the frozen metric,
with `l = τ r / (1 - r)` at the rescaled slot `r`. -/
@[expose] def vanishCloseBandSumProfile (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (n w : ℕ → ℝ) (τ : ℝ) (J : ℕ)
    (x : WeylTestAmbient) : ℝ :=
  vanishCloseStepProfile n w J (compactScaleMul x.2.2.2.1 (vanishCloseFactor L B x)) *
    vanishCloseTopProfile τ (compactScaleMul x.2.2.2.2 (vanishCloseFactor L B x))

/-- The value of a chart function in the frozen coefficients at relative magnitude one. -/
@[expose] def vanishCloseBandSumValue (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ : ℝ)
    (Ψ : HighChart → ℝ) (x : WeylTestAmbient) : ℝ :=
  Ψ (vanishCloseBandSumRadial (vanishCloseBandSumFrozen L δ (graphJoinChartPhase x.1) x.2.1 x.2.2.1))

section Continuity

variable (L : GraphJoinPlateauLimitSymbols (outer + 1)) (hp₀ : L.p₀ = 0) (δ : ℝ)
  {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous B) {c : ℝ} (hc : 0 < c)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)

private theorem continuous_frozen_carrier : Continuous fun x : WeylTestAmbient ↦
    vanishCloseBandSumFrozen L δ (graphJoinChartPhase x.1) x.2.1 x.2.2.1 := by
  have hθ : Continuous fun w : WeylTestAmbient ↦ graphJoinChartPhase w.1 :=
    graphJoinChartPhaseCLM.continuous.comp continuous_fst
  exact ((continuous_highSymbolJet L δ).comp (continuous_const.prodMk
    (hθ.prodMk continuous_snd.fst))).prodMk ((hθ.prodMk (continuous_snd.fst.prodMk
      continuous_const)).prodMk (continuous_snd.snd.fst.prodMk continuous_const))

include hp₀

/-- The value is continuous on the unit carrier. -/
theorem continuousOn_vanishCloseBandSumValue {Ψ : HighChart → ℝ}
    (hΨ : ∀ x ∈ highChartRegular 1, ContinuousAt Ψ x) :
    ContinuousOn (vanishCloseBandSumValue L δ Ψ) (highUnitCarrier (outer + 1)) := by
  obtain ⟨M, -, κ, hκ, hfr⟩ := exists_vanishCloseBandSumFrozen_mem L hp₀ δ
  have h : ContinuousOn (Ψ ∘ vanishCloseBandSumRadial) (highParameters (outer + 1) M κ) :=
    ContinuousOn.comp (t := highParameters (outer + 1) M κ) (fun x hx ↦
      (hΨ x (highParameters_subset hκ one_pos hx)).continuousWithinAt)
        (continuousOn_vanishCloseBandSumRadial hκ) fun x hx ↦ vanishCloseBandSumRadial_mem hκ hx
  exact h.comp (continuous_frozen_carrier L δ).continuousOn fun x hx ↦
    hfr _ (chartPhase_mem_torus hx.1) _ hx.2.1 _ (mem_sphere_zero_iff_norm.mp hx.2.2.1)

include hB hc hEll

/-- The factor of the rescaling is continuous on the unit carrier. -/
theorem continuousOn_vanishCloseFactor :
    ContinuousOn (vanishCloseFactor L B) (highUnitCarrier (outer + 1)) := by
  have hlen : ∀ x ∈ highUnitCarrier (outer + 1), 0 < highCompareLength B x := fun x hx ↦
    (mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.sqrt_pos.mpr hc)).trans_le
      (highCompareLength_ge hc hEll hx)
  have hlc : Continuous (highCompareLength B) := by
    unfold highCompareLength
    have hx : Continuous fun w : WeylTestAmbient ↦ (2 * Real.pi)⁻¹ • w.2.2.1 :=
      continuous_snd.snd.fst.fun_const_smul _
    exact (hx.inner ((hB.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply hx)).sqrt
  have hnum : Continuous fun x : WeylTestAmbient ↦
      (vanishCloseBandSumFrozen L 0 (graphJoinChartPhase x.1) x.2.1 x.2.2.1).length :=
    continuous_highChart_length.comp (continuous_frozen_carrier L 0)
  refine (hnum.continuousOn.div (continuous_const.mul hlc).continuousOn fun x hx ↦
    (mul_pos Real.two_pi_pos (hlen x hx)).ne').congr fun x hx ↦ ?_
  have hd : ‖x.2.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hx.2.2.1
  let d := x.2.2.1
  let a := ⟪L.b (L.p₀, (graphJoinChartPhase x.1, x.2.1)) d, d⟫_ℝ
  let b := ⟪B (x.1, x.2.1) d, d⟫_ℝ
  have ha : 0 < a := L.metric_pos _ (chartPhase_mem_torus hx.1) _ hx.2.1 _ hx.2.2.1
  have hb : 0 < b := by
    have h := hEll x.1 hx.1 x.2.1 d
    rw [hd, one_pow, mul_one, real_inner_comm] at h
    exact hc.trans_le h
  have hF : vanishCloseFactor L B x = √(a / b) :=
    vanishCloseFactor_eq L B hc hEll ⟨x, GraphJoinFailureSequence.highUnitCarrier_subset hx⟩ hd
  have hl : (vanishCloseBandSumFrozen L 0 (graphJoinChartPhase x.1) x.2.1 d).length = √a := by
    change √((0 : ℝ) ^ 2 + HighChart.quad (fun i j ↦ highEntry i j
      (L.b (0, (graphJoinChartPhase x.1, x.2.1)))) d) = _
    rw [quad_highEntry, zero_pow two_ne_zero, zero_add, real_inner_comm, ← hp₀]
  have hπ : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have hk : highCompareLength B x = (2 * Real.pi)⁻¹ * √b := by
    unfold highCompareLength
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hπ.le, real_inner_comm]
  change _ = (vanishCloseBandSumFrozen L 0 (graphJoinChartPhase x.1) x.2.1 d).length /
    (2 * Real.pi * highCompareLength B x)
  rw [hF, hl, hk, Real.sqrt_div ha.le, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- The function `F_J (k) φ (l)` is continuous on the unit carrier. -/
theorem continuousOn_vanishCloseBandSumProfile (n : ℕ → ℝ) {w : ℕ → ℝ} {J : ℕ} (hw : 0 < w J) {τ : ℝ}
    (hτ : 0 < τ) : ContinuousOn (vanishCloseBandSumProfile L B n w τ J)
      (highUnitCarrier (outer + 1)) := by
  have hf := continuousOn_vanishCloseFactor L hp₀ hB hc hEll
  have hs {s : WeylTestAmbient → ℝ} (hs : Continuous s) (hs₁ : ∀ x ∈ highUnitCarrier (outer + 1),
      s x ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun x ↦ compactScaleMul (s x) (vanishCloseFactor L B x))
        (highUnitCarrier (outer + 1)) := by
    have hm := hs.continuousOn.mul hf
    exact hm.div ((continuous_const.sub hs).continuousOn.add hm) fun x hx ↦
      (compactScaleMul_pos_denominator (hs₁ x hx) (vanishCloseFactor_pos L B x)).ne'
  exact ((contDiff_vanishCloseStepProfile n hw).continuous.comp_continuousOn
    (hs continuous_snd.snd.snd.fst fun x hx ↦ hx.2.2.2.1)).mul
      ((contDiff_vanishCloseTopProfile hτ).continuous.comp_continuousOn
        (hs continuous_snd.snd.snd.snd fun x hx ↦ hx.2.2.2.2))

end Continuity

end NLW
