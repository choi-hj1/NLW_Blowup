module

public import NLW.Angular.HeatMajorant
public import NLW.Angular.HeatShellBound
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dyadic heat shell sum as a high-pass spectral multiplier -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NLW

/-- An integral against a finite zonal kernel is the finite sum of
the integrals against its Legendre modes. -/
theorem zonalApply_eq_sum_legendre_integrals (L : ℕ) (a : ℕ → ℝ) {f : UnitSphere → ℝ}
    (hf : Continuous f) (y : UnitSphere) :
    zonalApply L a f y = ∑ l ∈ Finset.range L, (2 * (l : ℝ) + 1) * a l *
      (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hproj : Continuous (fun z : UnitSphere => inner ℝ (y : Space) (z : Space)) :=
    (innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal
  have hi (l : ℕ) : Integrable
      (fun z : UnitSphere => legendre l (inner ℝ (y : Space) (z : Space)) * f z) sphereProb :=
    (((contDiff_legendre l).continuous.comp hproj).mul hf)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold zonalApply zonalSum
  simp_rw [Finset.sum_mul, mul_assoc ((2 * (_ : ℝ) + 1) * a _)]
  rw [integral_finsetSum _ (fun l _ => (hi l).const_mul _)]
  simp only [integral_const_mul]

private theorem spectralCutoff_zonalEigen_dyadic_eq_zero {L n l : ℕ} {h : ℝ}
    (hh : 0 < h) (hL : 2 ≤ (L : ℝ) * h) (hl : L * 2 ^ n ≤ l) :
    spectralCutoff (zonalEigen (h / (2 : ℝ) ^ n) l) = 0 := by
  let r := h / (2 : ℝ) ^ n
  have hr : 0 < r := div_pos hh (by positivity)
  have hprod : 2 ≤ (l : ℝ) * r :=
    (hL.trans_eq (dyadic_degree_scale_product L h n).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hr.le)
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hprod 2
  apply spectralCutoff_eq_zero
  change 2 ≤ |zonalEigen r l|
  unfold zonalEigen
  rw [abs_of_nonneg (by positivity)]
  nlinarith only [hsq, mul_nonneg (sq_nonneg r) (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

private theorem zonalEigen_dyadic_step (h : ℝ) (j l : ℕ) :
    zonalEigen (h / (2 : ℝ) ^ j) l = 4 * zonalEigen (h / (2 : ℝ) ^ (j + 1)) l := by
  have hscale : (h / (2 : ℝ) ^ j) / 2 = h / (2 : ℝ) ^ (j + 1) := by rw [div_div, pow_succ]
  simpa only [pow_one, hscale] using zonalEigen_eq_four_pow_mul (h / (2 : ℝ) ^ j) 1 l

/-- The finite heat-shell sum acts by the difference of the final and initial
low-pass cutoffs, with all terms sampled at the original heat scale. -/
theorem sum_heatShell_range_eq_sum_legendre_integrals {L : ℕ} {h : ℝ}
    (hh : 0 < h) (hL : 2 ≤ (L : ℝ) * h) (t : ℝ) {f : UnitSphere → ℝ} (hf : Continuous f)
    (n : ℕ) (y : UnitSphere) :
    (∑ j ∈ Finset.range n, heatShell L h t j f y) =
      ∑ l ∈ Finset.range (L * 2 ^ n),
        (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) *
          (spectralCutoff (zonalEigen (h / (2 : ℝ) ^ n) l) - spectralCutoff (zonalEigen h l)) *
          (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb) := by
  let cutoff (j l : ℕ) := spectralCutoff (zonalEigen (h / (2 : ℝ) ^ j) l)
  let c (l : ℕ) := (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) *
    (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb)
  have hshell (j : ℕ) (hj : j < n) :
      heatShell L h t j f y =
        ∑ l ∈ Finset.range (L * 2 ^ n), c l * (cutoff (j + 1) l - cutoff j l) := by
    have hS : L * 2 ^ (j + 1) ≤ L * 2 ^ n :=
      Nat.mul_le_mul_left L (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (Nat.succ_le_of_lt hj))
    calc
      _ = ∑ l ∈ Finset.range (L * 2 ^ (j + 1)), c l * (cutoff (j + 1) l - cutoff j l) := by
        rw [heatShell, zonalApply_eq_sum_legendre_integrals _ _ hf y]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [c, cutoff, spectralBand, ← zonalEigen_dyadic_step h j l, neg_mul,
          mul_comm t (zonalEigen h l)]
        ring
      _ = _ := by
        refine Finset.sum_subset (Finset.range_mono hS) fun l _ hl => ?_
        have hge : L * 2 ^ (j + 1) ≤ l := le_of_not_gt fun h => hl (Finset.mem_range.mpr h)
        have hcoarse : L * 2 ^ j ≤ l :=
          (Nat.mul_le_mul_left L (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
            (Nat.le_succ j))).trans hge
        rw [show cutoff (j + 1) l = 0 from spectralCutoff_zonalEigen_dyadic_eq_zero hh hL hge,
          show cutoff j l = 0 from spectralCutoff_zonalEigen_dyadic_eq_zero hh hL hcoarse,
          sub_self, mul_zero]
  calc
    _ = ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range (L * 2 ^ n),
        c l * (cutoff (j + 1) l - cutoff j l) :=
      Finset.sum_congr rfl fun j hj => hshell j (Finset.mem_range.mp hj)
    _ = ∑ l ∈ Finset.range (L * 2 ^ n), c l * (cutoff n l - cutoff 0 l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => cutoff j l)]
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [c, cutoff, pow_zero, div_one]
      ring

/-- At positive time the full dyadic heat-shell sum equals the heat operator
with the initial low-pass multiplier removed. -/
theorem tsum_heatShell_eq_tsum_high_pass {L : ℕ} {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2)
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3)
    {t : ℝ} (ht : 0 < t) {f : UnitSphere → ℝ} (hf : Continuous f) (y : UnitSphere) :
    (∑' j, heatShell L h t j f y) =
      ∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) *
        (1 - spectralCutoff (zonalEigen h l)) *
        (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hF (z : UnitSphere) : |f z| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM z (Set.mem_univ z)
  let I (l : ℕ) :=
    ∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb
  have hI (l : ℕ) : |I l| ≤ M := by
    have hpoint (z : UnitSphere) : ‖legendre l (inner ℝ (y : Space) (z : Space)) * f z‖ ≤ M := by
      have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
      have hz : ‖(z : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
      have hi := abs_real_inner_le_norm (y : Space) (z : Space)
      rw [hy, hz, one_mul] at hi
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_legendre_le_one l hi)).trans (hF z)
    simpa only [I, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := sphereProb) (Eventually.of_forall hpoint)
  let w (l : ℕ) := (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t)
  let F (n l : ℕ) := w l *
    (spectralCutoff (zonalEigen (h / (2 : ℝ) ^ n) l) - spectralCutoff (zonalEigen h l)) * I l
  let G (l : ℕ) := w l * (1 - spectralCutoff (zonalEigen h l)) * I l
  have hw (l : ℕ) : 0 ≤ w l := by dsimp only [w]; positivity
  have hwSum : Summable (fun l => w l * M) := by
    have hd := (summable_zonalHeat_weighted hh ht 0 0).mul_right M
    simpa only [w, pow_zero, mul_one] using hd
  have hbound (n l : ℕ) : ‖F n l‖ ≤ w l * M := by
    have hcut₁ := spectralCutoff_mem_Icc (zonalEigen (h / (2 : ℝ) ^ n) l)
    have hcut₂ := spectralCutoff_mem_Icc (zonalEigen h l)
    have hcut : |spectralCutoff (zonalEigen (h / (2 : ℝ) ^ n) l) -
        spectralCutoff (zonalEigen h l)| ≤ 1 := by
      exact abs_le.mpr
        ⟨by linarith only [hcut₁.1, hcut₂.2], by linarith only [hcut₁.2, hcut₂.1]⟩
    dsimp only [F]
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hw l), abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) hcut).trans (hI l)) (hw l)
  have hlim (l : ℕ) : Tendsto (fun n => F n l) atTop (𝓝 (G l)) := by
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpow.eventually_ge_atTop (zonalEigen h l)] with n hn
    have hx₀ : 0 ≤ zonalEigen (h / (2 : ℝ) ^ n) l := by unfold zonalEigen; positivity
    have hx₁ : zonalEigen (h / (2 : ℝ) ^ n) l ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_left (show 0 < (4 : ℝ) ^ n by positivity)).mp
      rwa [← zonalEigen_eq_four_pow_mul h n l, mul_one]
    dsimp only [F, G]
    rw [spectralCutoff_eq_one (x := zonalEigen (h / (2 : ℝ) ^ n) l)
      (by rwa [abs_of_nonneg hx₀])]
  have hlimit := tendsto_tsum_of_dominated_convergence hwSum hlim (Eventually.of_forall hbound)
  have hfinite (n : ℕ) : (∑ j ∈ Finset.range n, heatShell L h t j f y) = ∑' l, F n l := by
    rw [sum_heatShell_range_eq_sum_legendre_integrals hh hLlo t hf n y]
    rw [tsum_eq_sum (s := Finset.range (L * 2 ^ n))]
    intro l hl
    have hl' : L * 2 ^ n ≤ l := le_of_not_gt fun h => hl (Finset.mem_range.mpr h)
    have hbase : L ≤ l := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ n)).trans hl'
    simp only [F, spectralCutoff_zonalEigen_dyadic_eq_zero hh hLlo hl',
      show spectralCutoff (zonalEigen h l) = 0 by
        simpa only [pow_zero, mul_one, div_one] using
          spectralCutoff_zonalEigen_dyadic_eq_zero (n := 0) hh hLlo (by simpa using hbase),
      sub_self, mul_zero, zero_mul]
  have hs := summable_heatShell hh hh₂ hLlo hLhi hf hF ht y
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (hlimit.congr' (Eventually.of_forall fun n => (hfinite n).symm))

end NLW
