module

public import NLW.Scalar.BackwardKernel
public import NLW.Scalar.SmoothLevels
public import NLW.Scalar.SourceSchedule

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Logarithmic slopes for the backward wave weights

The four weights of Section 9.3 share a time half-line on which the backward energy estimate has a
unit-rate exponential majorant.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- Once the first `n` transitions have ended, the slope of the limit is at
least the baseline plus those `n` increments. -/
theorem le_deriv_smoothLevelLimit_of_transitions_complete {γ ν : ℝ} {A t : ℕ → ℝ}
    (hν : 0 ≤ ν) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    {n : ℕ} {a : ℝ} (ha : ∀ i ∈ Finset.range n, A i + t i ≤ a) :
    γ + (n : ℝ) * ν ≤ deriv (smoothLevelLimit γ ν A t) a := by
  obtain ⟨k, hk⟩ := smoothLevel_locally_stabilizes γ ν ht hA (a + 1)
  let m := max k n
  have heq : smoothLevelLimit γ ν A t =ᶠ[𝓝 a] smoothLevel γ ν A t m :=
    (gt_mem_nhds (lt_add_one a)).mono fun _ hx ↦ (hk m (le_max_left k n) hx.le).symm
  have hd := ((contDiff_smoothLevel γ ν A t m).differentiable (by simp) a).hasDerivAt
  rw [(hd.congr_of_eventuallyEq heq).deriv, deriv_smoothLevel]
  have hsum : (n : ℝ) ≤ ∑ i ∈ Finset.range m, deriv (levelActivation (t i)) (a - A i) := by
    calc
      (n : ℝ) = ∑ i ∈ Finset.range n, deriv (levelActivation (t i)) (a - A i) := by
        symm
        calc
          _ = ∑ _i ∈ Finset.range n, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact deriv_levelActivation_eq_one (ht i) (by linarith only [ha i hi])
          _ = _ := by simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_right k n))
        (fun i _ _ ↦ (deriv_levelActivation_mem_Icc (t i) (a - A i)).1)
  rw [mul_comm (n : ℝ) ν]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hsum hν) γ

/-- The derivative of the locally stabilized level tends to positive infinity
because any fixed finite set of increments eventually has full slope. -/
theorem tendsto_deriv_smoothLevelLimit_atTop {γ ν : ℝ} {A t : ℕ → ℝ}
    (hν : 0 < ν) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) :
    Tendsto (deriv (smoothLevelLimit γ ν A t)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - γ) / ν)
  have hb : b ≤ γ + (n : ℝ) * ν := by
    have h := (div_lt_iff₀ hν).1 hn
    linarith only [h]
  have hactive : ∀ᶠ a : ℝ in atTop, ∀ i ∈ Finset.range n, A i + t i ≤ a :=
    (Finset.eventually_all _).2 fun i _ ↦ eventually_ge_atTop (A i + t i)
  exact hactive.mono fun _ ha ↦ hb.trans
    (le_deriv_smoothLevelLimit_of_transitions_complete hν.le ht hA ha)

/-- The spatial Sobolev orders and powers of `H` used in the backward estimate. -/
def backwardWavePairs : Finset (ℤ × ℤ) := {(0, 0), (4, 20), (-1, -4), (3, 16)}

/-- The weight `L^(1/4) * exp(f) * H^l` with `f` the smooth level limit. -/
@[expose] noncomputable def backwardWaveWeight (h δ γ : ℝ) (A t : ℕ → ℝ)
    (l : ℤ) (a : ℝ) : ℝ :=
  sourceTimeWeight (sourceScheduleScale h δ) a *
    Real.exp (smoothLevelLimit γ (δ / 32) A t a) * sourceScheduleScale h δ a ^ l

/-- The backward wave weight is positive as soon as `L` is positive. -/
theorem backwardWaveWeight_pos {h δ γ a : ℝ} {A t : ℕ → ℝ} {l : ℤ}
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a) :
    0 < backwardWaveWeight h δ γ A t l a :=
  mul_pos (mul_pos (sourceTimeWeight_pos_of_log_div_lt hh hδ ha) (Real.exp_pos _))
    (zpow_pos (mul_pos hh (Real.exp_pos _)) l)

private theorem hasDerivAt_backwardLogScale {h δ a : ℝ} (hh : 0 < h) :
    HasDerivAt (fun b ↦ Real.log (sourceScheduleScale h δ b)⁻¹) δ a := by
  simp_rw [log_inv_sourceScheduleScale hh]
  simpa only [mul_one, id_eq] using (((hasDerivAt_id a).const_mul δ).add_const (Real.log h⁻¹))

private theorem backwardLogScale_pos {h δ a : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ha : Real.log h / δ < a) :
    0 < Real.log (sourceScheduleScale h δ a)⁻¹ := by
  rw [log_inv_sourceScheduleScale hh, Real.log_inv]
  have h := (div_lt_iff₀ hδ).1 ha
  linarith only [h]

/-- On the positive logarithmic scale, the logarithmic derivative of the wave
weight is `f' + δ / (4 * L) - l * δ`. -/
theorem hasDerivAt_log_backwardWaveWeight {h δ γ a : ℝ} {A t : ℕ → ℝ} {l : ℤ}
    (hh : 0 < h) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hL : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) :
    HasDerivAt (fun b ↦ Real.log (backwardWaveWeight h δ γ A t l b))
      (deriv (smoothLevelLimit γ (δ / 32) A t) a +
        δ / (4 * Real.log (sourceScheduleScale h δ a)⁻¹) - (l : ℝ) * δ) a := by
  let L := fun b ↦ Real.log (sourceScheduleScale h δ b)⁻¹
  have hdL : HasDerivAt L δ a := hasDerivAt_backwardLogScale hh
  have hf := ((contDiff_smoothLevelLimit γ (ν := δ / 32) ht hA).differentiable
    (by simp) a).hasDerivAt
  have hlog := ((hdL.log hL.ne').const_mul (1 / 4 : ℝ)).add hf
  have hderiv := hlog.sub (hdL.const_mul (l : ℝ))
  have heq : (fun b ↦ Real.log (backwardWaveWeight h δ γ A t l b))
      =ᶠ[𝓝 a] (fun b ↦ (1 / 4 : ℝ) * Real.log (L b) +
        smoothLevelLimit γ (δ / 32) A t b - (l : ℝ) * L b) := by
    filter_upwards [hdL.continuousAt.eventually (lt_mem_nhds hL)] with b hb
    have hb : 0 < L b := hb
    have hH : 0 < sourceScheduleScale h δ b := mul_pos hh (Real.exp_pos _)
    have hquarter : 0 < L b ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hb _
    change Real.log (L b ^ (1 / 4 : ℝ) * Real.exp (smoothLevelLimit γ (δ / 32) A t b) *
      sourceScheduleScale h δ b ^ l) = _
    rw [Real.log_mul (mul_pos hquarter (Real.exp_pos _)).ne' (zpow_pos hH l).ne',
      Real.log_mul hquarter.ne' (Real.exp_pos _).ne', Real.log_rpow hb, Real.log_exp,
      Real.log_zpow]
    simp only [L, Real.log_inv]
    ring
  convert hderiv.congr_of_eventuallyEq heq using 1
  rw [div_mul_eq_div_div]
  ring

/-- There is one half-line, beyond any prescribed start, on which each of the
four weights is positive and its logarithm is differentiable with slope
strictly above the corresponding `C j + 1`. -/
theorem exists_backward_wave_weight_tail {h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (C : ℤ → ℝ) (a₀ : ℝ) :
    ∃ a ≥ a₀, ∀ p ∈ backwardWavePairs,
      (∀ b ∈ Ioi a, 0 < backwardWaveWeight h δ γ A t p.2 b) ∧
      DifferentiableOn ℝ (fun b ↦ Real.log (backwardWaveWeight h δ γ A t p.2 b)) (Ioi a) ∧
      ∀ b ∈ Ioi a, C p.1 + 1 < deriv (fun b ↦ Real.log (backwardWaveWeight h δ γ A t p.2 b)) b := by
  have hν : 0 < δ / 32 := div_pos hδ (by norm_num)
  have hlim := tendsto_deriv_smoothLevelLimit_atTop (γ := γ) hν ht hA
  have hall : ∀ᶠ b : ℝ in atTop, ∀ p ∈ backwardWavePairs,
      C p.1 + 1 + (p.2 : ℝ) * δ ≤ deriv (smoothLevelLimit γ (δ / 32) A t) b :=
    (Finset.eventually_all _).2 fun p _ ↦ hlim.eventually_ge_atTop _
  obtain ⟨B, hB⟩ := eventually_atTop.1 hall
  let a := max a₀ (max (Real.log h / δ) B)
  refine ⟨a, le_max_left _ _, ?_⟩
  intro p hp
  have hlate (b : ℝ) (hb : b ∈ Ioi a) : Real.log h / δ < b :=
    ((le_max_left _ B).trans (le_max_right a₀ _)).trans_lt hb
  have hd (b : ℝ) (hb : b ∈ Ioi a) :=
    hasDerivAt_log_backwardWaveWeight (γ := γ) (l := p.2) hh ht hA
      (backwardLogScale_pos hh hδ (hlate b hb))
  refine ⟨fun b hb ↦ backwardWaveWeight_pos hh hδ (hlate b hb),
    fun b hb ↦ (hd b hb).differentiableAt.differentiableWithinAt, ?_⟩
  intro b hb
  rw [(hd b hb).deriv]
  have hBp := hB b (((le_max_right (Real.log h / δ) B).trans (le_max_right a₀ _)).trans
    (le_of_lt hb)) p hp
  have hpositive := div_pos hδ (mul_pos (by norm_num : (0 : ℝ) < 4)
    (backwardLogScale_pos hh hδ (hlate b hb)))
  linarith only [hBp, hpositive]

variable {E F G : ℤ → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, NormedAddCommGroup (G j)] [∀ j, NormedSpace ℝ (G j)]

/-- On a common tail the four weights turn the backward energy inequalities
into weighted time `L²` bounds. The spaces can depend on the Sobolev order. -/
theorem exists_weighted_backward_wave_memLp_tail {h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (C : ℤ → ℝ) (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1) (a₀ : ℝ) :
    ∃ a ≥ a₀, ∀ p ∈ backwardWavePairs,
      ∀ {z : ℝ → E p.1} {v : ℝ → F p.1} {g : ℝ → G p.1},
      let U := backwardWaveWeight h δ γ A t p.2
      let μ := volume.restrict (Ioi a)
      AEStronglyMeasurable z μ → AEStronglyMeasurable v μ → AEStronglyMeasurable g μ →
      MemLp (fun b ↦ U b • g b) 2 μ →
      (∀ᵐ b ∂μ, ‖z b‖ + ‖v b‖ ≤
        C p.1 * (∫ s in Ioi b, Real.exp (C p.1 * (s - b)) * ‖g s‖)) →
      MemLp (fun b ↦ U b • z b) 2 μ ∧
        MemLp (fun b ↦ U b • v b) 2 μ ∧
        lpNorm (fun b ↦ U b • z b) 2 μ + lpNorm (fun b ↦ U b • v b) 2 μ ≤
          (2 * C p.1) * lpNorm (fun b ↦ U b • g b) 2 μ := by
  obtain ⟨a, ha, htail⟩ := exists_backward_wave_weight_tail (γ := γ) hh hδ ht hA C a₀
  refine ⟨a, ha, ?_⟩
  intro p hp z v g U μ hz hv hgm hg hback
  obtain ⟨hU, hd, hslope⟩ := htail p hp
  exact weighted_backward_wave_memLp (hC p hp) hU hd (fun b hb ↦ (hslope b hb).le)
    hz hv hgm hg hback

end NLW
