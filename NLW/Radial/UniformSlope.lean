module

public import NLW.Radial.UniformAxis

import NLW.Radial.AxisUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Uniform bounds for the global radial slope near the origin -/

public section

open Set
open scoped ContDiff Topology

namespace NLW

private theorem radial_slope_le_two_mul {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hv0 : v 0 = 0)
    (hvderiv : ∀ x > 0, deriv v x ≤ 2) {x : ℝ} (hx : 0 ≤ x) : v x ≤ 2 * x := by
  have hdiff (y : ℝ) : HasDerivAt (fun t => 2 * t - v t) (2 - deriv v y) y := by
    simpa only [mul_one] using
      ((hasDerivAt_id' y).const_mul 2).fun_sub (hv.differentiable (by simp) y).hasDerivAt
  have hm : MonotoneOn (fun t => 2 * t - v t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => 2 - deriv v y) (convex_Ici _) (fun y _ =>
      (hdiff y).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun y _ => (hdiff y).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact sub_nonneg.mpr (hvderiv y hy)
  have hh := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simpa only [mul_zero, hv0, sub_zero, sub_nonneg] using hh

/-- The jointly smooth local branch agrees near the origin with every smooth odd
solution of the radial equation obeying the stated positive-side bounds. -/
theorem exists_uniform_regular_radial_slope :
    ∃ ρ > 0, ∃ W : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ W (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ {α : ℝ} {v : ℝ → ℝ}, 0 < α → α < 1 → α < ρ →
        ContDiff ℝ ∞ v → Function.Odd v → v 0 = 0 →
        (∀ x > 0, 0 ≤ v x) → (∀ x > 0, deriv v x ≤ 2) →
        (∀ x > 0, (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x =
          2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x)) →
        EqOn v (fun x => W (α, x)) (Icc (-ρ) ρ)) ∧
      ∀ n : ℕ, ∃ C ≥ 0, ∀ α x : ℝ, |α| ≤ ρ / 2 → |x| ≤ ρ / 2 →
        |iteratedDeriv n (fun t => W (α, t)) x| ≤ C := by
  obtain ⟨r, hr, V, _, hW, _, hparity, hode, hbounds⟩ := exists_uniform_radial_axis
  let W : ℝ × ℝ → ℝ := fun q => q.2 * V q
  have hzero_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hW0 : ContinuousAt W ((0 : ℝ), (0 : ℝ)) :=
    (hW.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hzero_mem, hzero_mem⟩)).continuousAt
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), |W q| < 1 / 2 :=
    hW0.abs.eventually_lt continuousAt_const (by
      change |0 * V (0, 0)| < 1 / 2
      simp)
  obtain ⟨e, he, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  let ρ := min (r / 2) (min (e / 2) (1 / 4))
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hρr : ρ ≤ r / 2 := min_le_left _ _
  have hρe : ρ ≤ e / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρquarter : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρ_lt_r : ρ < r := by linarith
  have hρ_lt_e : ρ < e := by linarith
  refine ⟨ρ, hρ, W, hW.mono ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨abs_lt.mp ((abs_lt.mpr hq.1).trans hρ_lt_r),
      abs_lt.mp ((abs_lt.mpr hq.2).trans hρ_lt_r)⟩
  · intro α v hα hα1 hαρ hv hodd hv0 hvpos hvderiv hvode
    have hαabs : |α| < ρ := (abs_of_pos hα).symm ▸ hαρ
    have hαr : |α| < r := hαabs.trans hρ_lt_r
    have hslice : ContDiffOn ℝ ∞ (fun x => W (α, x)) (Ioo (-r) r) :=
      hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => ⟨abs_lt.mp hαr, hx⟩)
    have hxlarge {x : ℝ} (hx : x ∈ Icc 0 ρ) : x ∈ Ioo (-r) r :=
      ⟨(neg_lt_zero.mpr hr).trans_le hx.1, hx.2.trans_lt hρ_lt_r⟩
    have hdiff {x : ℝ} (hx : x ∈ Icc 0 ρ) : DifferentiableAt ℝ (fun t => W (α, t)) x :=
      ((hslice.contDiffAt (isOpen_Ioo.mem_nhds (hxlarge hx))).differentiableAt (by simp))
    have hvb (x : ℝ) (hx : x ∈ Icc 0 ρ) : |v x| ≤ 1 / 2 := by
      have hnonneg : 0 ≤ v x := hx.1.eq_or_lt.elim (fun h => by rw [← h, hv0])
        (hvpos x)
      have hle := radial_slope_le_two_mul hv hv0 hvderiv hx.1
      rw [abs_of_nonneg hnonneg]
      linarith [hx.2]
    have hWb (x : ℝ) (hx : x ∈ Icc 0 ρ) : |W (α, x)| ≤ 1 / 2 := by
      apply le_of_lt (hsmall (y := (α, x)) ?_)
      change dist (α, x) (0 : ℝ × ℝ) < e
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
      exact ⟨hαabs.trans hρ_lt_e, (abs_of_nonneg hx.1).symm ▸ hx.2.trans_lt hρ_lt_e⟩
    have heq : EqOn v (fun x => W (α, x)) (Icc 0 ρ) :=
      eqOn_of_regular_radial_ode ⟨hα, hα1⟩ hρ.le hv.continuous.continuousOn
        (hslice.continuousOn.mono (fun _ => hxlarge)) hv0 (by simp [W]) hvb hWb
        (fun x _ => hv.differentiable (by simp) x)
        (fun _ hx => hdiff (Ioo_subset_Icc_self hx)) (fun x hx => hvode x hx.1)
        (fun x hx => hode α x hαr (abs_lt.mpr (hxlarge (Ioo_subset_Icc_self hx))) hx.1.ne')
    intro x hx
    rcases le_or_gt 0 x with hnonneg | hneg
    · exact heq ⟨hnonneg, hx.2⟩
    · have hnegmem : -x ∈ Icc 0 ρ := ⟨by linarith, by linarith [hx.1]⟩
      have hoddW : W (α, -(-x)) = -W (α, -x) :=
        (hparity α (-x) hαr (abs_lt.mpr (hxlarge hnegmem))).2.1
      have hoddv := hodd (-x)
      simp only [neg_neg] at hoddW hoddv
      change v x = W (α, x)
      rw [hoddv, hoddW]
      exact congrArg Neg.neg (heq hnegmem)
  · intro n
    obtain ⟨C, hC, hbound⟩ := hbounds n
    have hhalf : ρ / 2 ≤ r / 2 := by linarith
    exact ⟨C, hC, fun α x hα hx => (hbound α x (hα.trans hhalf) (hx.trans hhalf)).2⟩

/-- Uniform bounds in a fixed closed interval for each radial derivative order
of the smooth odd slope, valid for every sufficiently small positive parameter. -/
theorem exists_uniform_iteratedDeriv_regular_radial_slope :
    ∃ ρ > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ {α : ℝ} {v : ℝ → ℝ}, 0 < α → α < 1 → α ≤ ρ →
      ContDiff ℝ ∞ v → Function.Odd v → v 0 = 0 →
      (∀ x > 0, 0 ≤ v x) → (∀ x > 0, deriv v x ≤ 2) →
      (∀ x > 0, (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x =
        2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x)) →
      ∀ x : ℝ, |x| ≤ ρ → |iteratedDeriv n v x| ≤ C := by
  obtain ⟨r, hr, W, _, hagree, hbound⟩ := exists_uniform_regular_radial_slope
  refine ⟨r / 2, by linarith, fun n => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hbound n
  refine ⟨C, hC, ?_⟩
  intro α v hα hα1 hαr hv hodd hv0 hvpos hvderiv hvode x hx
  have hhalf : r / 2 < r := by linarith
  have heq := hagree hα hα1 (hαr.trans_lt hhalf) hv hodd hv0 hvpos hvderiv hvode
  have hev : v =ᶠ[𝓝 x] fun t => W (α, t) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp (hx.trans_lt hhalf))] with y hy
    exact heq (Ioo_subset_Icc_self hy)
  rw [hev.iteratedDeriv_eq n]
  exact hCbound α x (by simpa only [abs_of_pos hα] using hαr) hx

end NLW
