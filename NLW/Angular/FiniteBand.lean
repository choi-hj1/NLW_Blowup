module

public import NLW.Angular.ZonalApproximation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic finite zonal operators and their shell decomposition -/

public section

open Filter MeasureTheory
open scoped BigOperators ContDiff NNReal Topology

namespace NLW

/-- The low-pass operator at step `j` samples the symbol at spectral scale
`h / 2^j` and has degree cutoff `L * 2^j`. -/
@[expose] noncomputable def zonalLowPass (L : ℕ) (h : ℝ) (m : ℝ → ℝ)
    (j : ℕ) (f : UnitSphere → ℝ) (y : UnitSphere) : ℝ :=
  zonalApply (L * 2 ^ j) (fun l => m (zonalEigen (h / (2 : ℝ) ^ j) l)) f y

/-- The shell between consecutive levels uses the finer scale and the
difference of the symbol and its dilation by four. -/
@[expose] noncomputable def zonalShell (L : ℕ) (h : ℝ) (m : ℝ → ℝ)
    (j : ℕ) (f : UnitSphere → ℝ) (y : UnitSphere) : ℝ :=
  zonalApply (L * 2 ^ (j + 1))
    (fun l =>
      let x := zonalEigen (h / (2 : ℝ) ^ (j + 1)) l
      m x - m (4 * x)) f y

/-- The zeroth low-pass approximation uses the original scale and degree cutoff. -/
theorem zonalLowPass_zero (L : ℕ) (h : ℝ) (m : ℝ → ℝ) (f : UnitSphere → ℝ)
    (y : UnitSphere) :
    zonalLowPass L h m 0 f y = zonalApply L (fun l => m (zonalEigen h l)) f y := by
  simp only [zonalLowPass, pow_zero, mul_one, div_one]

private theorem dyadic_scale_product (L : ℕ) (h : ℝ) (j : ℕ) :
    ((L * 2 ^ j : ℕ) : ℝ) * (h / (2 : ℝ) ^ j) = (L : ℝ) * h := by
  push_cast
  field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]

private theorem zonalEigen_dyadic_succ (h : ℝ) (j l : ℕ) :
    zonalEigen (h / (2 : ℝ) ^ j) l = 4 * zonalEigen (h / (2 : ℝ) ^ (j + 1)) l := by
  rw [pow_succ (2 : ℝ)]
  unfold zonalEigen
  field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
  ring

private theorem degree_pos_of_scale {L : ℕ} {h : ℝ} (hL : 2 ≤ (L : ℝ) * h) :
    0 < L := by
  by_contra! hn
  norm_num [Nat.eq_zero_of_le_zero hn] at hL

private theorem zonalSum_eq_of_le_of_support {L N : ℕ} (hLN : L ≤ N)
    {a : ℕ → ℝ} (ha : ∀ l ≥ L, a l = 0) (x : ℝ) :
    zonalSum L a x = zonalSum N a x := by
  unfold zonalSum
  refine Finset.sum_subset (Finset.range_mono hLN) fun l _ hl => ?_
  rw [ha l (le_of_not_gt (fun h => hl (Finset.mem_range.mpr h))), mul_zero, zero_mul]

private theorem integrable_zonalSum_mul (L : ℕ) (a : ℕ → ℝ) {f : UnitSphere → ℝ}
    (hf : Continuous f) (y : UnitSphere) :
    Integrable (fun z : UnitSphere => zonalSum L a (inner ℝ (y : Space) (z : Space)) * f z)
      sphereProb := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hpoly : ContDiff ℝ ∞ (zonalSum L a) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_legendre j)
  have hk : Continuous (fun z : UnitSphere => zonalSum L a (inner ℝ (y : Space) (z : Space))) :=
    hpoly.continuous.comp ((innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal)
  exact (hk.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The shell equals the difference of the consecutive low-pass operators.
The previous coefficient sum is extended by zero to the finer degree cutoff. -/
theorem zonalShell_eq_lowPass_sub {L : ℕ} {h : ℝ} (hh : 0 < h) (hL : 2 ≤ (L : ℝ) * h)
    {m : ℝ → ℝ} (hzero : ∀ x ≥ 2, m x = 0) {f : UnitSphere → ℝ} (hf : Continuous f)
    (j : ℕ) (y : UnitSphere) :
    zonalShell L h m j f y = zonalLowPass L h m (j + 1) f y - zonalLowPass L h m j f y := by
  let P := L * 2 ^ j
  let Q := L * 2 ^ (j + 1)
  let a := fun l => m (zonalEigen (h / (2 : ℝ) ^ j) l)
  let b := fun l => m (zonalEigen (h / (2 : ℝ) ^ (j + 1)) l)
  have hPQ : P ≤ Q := by
    dsimp only [P, Q]
    rw [pow_succ (2 : ℕ), ← mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by decide)
  have hscale : 0 < h / (2 : ℝ) ^ j := div_pos hh (by positivity)
  have hsupport (l : ℕ) (hl : P ≤ l) : a l = 0 := by
    have hprod : 2 ≤ (l : ℝ) * (h / (2 : ℝ) ^ j) :=
      (hL.trans_eq (dyadic_scale_product L h j).symm).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hscale.le)
    have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hprod 2
    apply hzero
    unfold zonalEigen
    nlinarith only [hsq, mul_nonneg (sq_nonneg (h / (2 : ℝ) ^ j))
      (show (0 : ℝ) ≤ l from Nat.cast_nonneg l)]
  have hcoef : (fun l => m (zonalEigen (h / (2 : ℝ) ^ (j + 1)) l) -
      m (4 * zonalEigen (h / (2 : ℝ) ^ (j + 1)) l)) = fun l => b l - a l := by
    funext l
    rw [← zonalEigen_dyadic_succ h j l]
  have hsum (x : ℝ) : zonalSum Q (fun l => b l - a l) x = zonalSum Q b x - zonalSum P a x := by
    rw [zonalSum_eq_of_le_of_support hPQ hsupport]
    unfold zonalSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  change zonalApply Q _ f y = zonalApply Q b f y - zonalApply P a f y
  rw [hcoef]
  unfold zonalApply
  simp_rw [hsum, sub_mul]
  exact integral_sub (integrable_zonalSum_mul Q b hf y) (integrable_zonalSum_mul P a hf y)

/-- The finite shell sum telescopes to the change in low-pass approximation. -/
theorem sum_zonalShell_range {L : ℕ} {h : ℝ} (hh : 0 < h) (hL : 2 ≤ (L : ℝ) * h)
    {m : ℝ → ℝ} (hzero : ∀ x ≥ 2, m x = 0) {f : UnitSphere → ℝ} (hf : Continuous f)
    (n : ℕ) (y : UnitSphere) :
    (∑ j ∈ Finset.range n, zonalShell L h m j f y) =
      zonalLowPass L h m n f y - zonalLowPass L h m 0 f y := by
  simp_rw [zonalShell_eq_lowPass_sub hh hL hzero hf]
  exact Finset.sum_range_sub (fun j => zonalLowPass L h m j f y) n

/-- Consecutive low-pass approximations improve at least geometrically on
Lipschitz functions, with a bound uniform on the sphere. -/
theorem abs_zonalLowPass_sub_le {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    (hzero : ∀ x ≥ 2, m x = 0) (hm₀ : m 0 = 1) {B : ℝ}
    (hB : ∀ x ≥ 0, |m x| ≤ B ∧ |deriv (deriv m) x| ≤ B ∧
      |deriv (deriv (deriv m)) x| ≤ B ∧ |deriv (deriv (deriv (deriv m))) x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) {L : ℕ}
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3)
    {f : UnitSphere → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (j : ℕ) (y : UnitSphere) :
    |zonalLowPass L h m j f y - f y| ≤
      (504 * (243000000 * B) * (K : ℝ) / (L : ℝ)) * (1 / 2 : ℝ) ^ j := by
  let R := L * 2 ^ j
  let s := h / (2 : ℝ) ^ j
  have hR : 1 ≤ R := Nat.mul_pos (degree_pos_of_scale hLlo) (by positivity)
  have hs : 0 < s := div_pos hh (by positivity)
  have hs₂ : s ≤ 1 / 2 := (div_le_self hh.le (one_le_pow₀ (by norm_num))).trans hh₂
  have hRs : (R : ℝ) * s = (L : ℝ) * h := dyadic_scale_product L h j
  obtain ⟨hsupport, hvalue, hdiff⟩ :=
    compact_zonal_symbol_bounds hm hzero hB hs hs₂ (hRs.symm ▸ hLlo) (hRs.symm ▸ hLhi)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  have ha₀ : m (zonalEigen s 0) = 1 := by simp [zonalEigen, hm₀]
  have hbnd := abs_zonalApply_sub_le_of_lipschitz hR ha₀
    (fun l => (hvalue l).trans (le_mul_of_one_le_left hB₀ (by norm_num))) hsupport hdiff hf y
  refine hbnd.trans_eq ?_
  dsimp only [R]
  push_cast
  rw [div_pow, one_pow, mul_one_div, div_div]

/-- The dyadic low-pass operators converge pointwise to the input Lipschitz function. -/
theorem tendsto_zonalLowPass_of_lipschitz {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    (hzero : ∀ x ≥ 2, m x = 0) (hm₀ : m 0 = 1) {B : ℝ}
    (hB : ∀ x ≥ 0, |m x| ≤ B ∧ |deriv (deriv m) x| ≤ B ∧
      |deriv (deriv (deriv m)) x| ≤ B ∧ |deriv (deriv (deriv (deriv m))) x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) {L : ℕ}
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3)
    {f : UnitSphere → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (y : UnitSphere) :
    Tendsto (fun j => zonalLowPass L h m j f y) atTop (𝓝 (f y)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun j => by
      simpa only [Real.norm_eq_abs] using
        abs_zonalLowPass_sub_le hm hzero hm₀ hB hh hh₂ hLlo hLhi hf j y)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  simpa only [mul_zero] using ht.const_mul (504 * (243000000 * B) * (K : ℝ) / (L : ℝ))

/-- The shells sum absolutely at each point, and their sum recovers the
input minus its initial low-pass approximation. -/
theorem hasSum_zonalShell_of_lipschitz {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    (hzero : ∀ x ≥ 2, m x = 0) (hm₀ : m 0 = 1) {B : ℝ}
    (hB : ∀ x ≥ 0, |m x| ≤ B ∧ |deriv (deriv m) x| ≤ B ∧
      |deriv (deriv (deriv m)) x| ≤ B ∧ |deriv (deriv (deriv (deriv m))) x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) {L : ℕ}
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3)
    {f : UnitSphere → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (y : UnitSphere) :
    HasSum (fun j => zonalShell L h m j f y) (f y - zonalLowPass L h m 0 f y) := by
  let E := 504 * (243000000 * B) * (K : ℝ) / (L : ℝ)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have herr (j : ℕ) : |zonalLowPass L h m j f y - f y| ≤ E * (1 / 2 : ℝ) ^ j :=
    abs_zonalLowPass_sub_le hm hzero hm₀ hB hh hh₂ hLlo hLhi hf j y
  have hgeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hs : Summable (fun j => ‖zonalShell L h m j f y‖) := by
    apply (hgeom.mul_left (2 * E)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    rw [Real.norm_eq_abs, zonalShell_eq_lowPass_sub hh hLlo hzero hf.continuous]
    calc
      _ ≤ |zonalLowPass L h m (j + 1) f y - f y| + |f y - zonalLowPass L h m j f y| :=
        abs_sub_le _ _ _
      _ ≤ E * (1 / 2 : ℝ) ^ (j + 1) + E * (1 / 2 : ℝ) ^ j := by
        rw [abs_sub_comm (f y)]
        exact add_le_add (herr _) (herr _)
      _ ≤ E * (1 / 2 : ℝ) ^ j + E * (1 / 2 : ℝ) ^ j := by
        rw [pow_succ (1 / 2 : ℝ) j]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (by positivity) (by norm_num)) hE) le_rfl
      _ = _ := by ring
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  simp_rw [sum_zonalShell_range hh hLlo hzero hf.continuous]
  exact (tendsto_zonalLowPass_of_lipschitz hm hzero hm₀ hB hh hh₂ hLlo hLhi hf y).sub_const _

end NLW
