module

public import NLW.Angular.SpectralDecay
public import NLW.Angular.ZonalApproximation

import NLW.Angular.LipschitzData
import NLW.Angular.SpectralCutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Spectral reconstruction of smooth functions on the sphere -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace NLW

/-- The Legendre reconstruction series is absolutely summable at each unit center. -/
theorem summable_norm_legendre_reconstruction {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    Summable (fun l : ℕ => ‖(2 * (l : ℝ) + 1) * zonalIntegral (legendre l) f (x : Space)‖) := by
  obtain ⟨C, _, hdecay⟩ := exists_bound_zonalIntegral_legendre_mul_pow hf 3
  have hs : Summable (fun l : ℕ => 2 * C / (1 + (l : ℝ)) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
    have hshift := h.comp_injective (show Function.Injective (fun l : ℕ => l + 1) from
      fun i j hij => by dsimp only at hij; omega)
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ), mul_one_div]
      using hshift.mul_left (2 * C)
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro l
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  have hlpos : 0 < 1 + (l : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one hl
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (l : ℝ) + 1)]
  apply (le_div_iff₀ (pow_pos hlpos 2)).mpr
  have hfac : (2 * (l : ℝ) + 1) * (1 + (l : ℝ)) ^ 2 ≤ 2 * (1 + (l : ℝ)) ^ 3 := by
    calc
      _ ≤ (2 * (1 + (l : ℝ))) * (1 + (l : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ = ((2 * (l : ℝ) + 1) * (1 + (l : ℝ)) ^ 2) *
        |zonalIntegral (legendre l) f (x : Space)| := by ring
    _ ≤ (2 * (1 + (l : ℝ)) ^ 3) * |zonalIntegral (legendre l) f (x : Space)| :=
      mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    _ = 2 * (|zonalIntegral (legendre l) f (x : Space)| * (1 + (l : ℝ)) ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdecay l x) zero_le_two

private theorem zonalApply_eq_sum_zonalIntegral_legendre {f : Space → ℝ} (hf : Continuous f)
    (L : ℕ) (a : ℕ → ℝ) (x : UnitSphere) :
    zonalApply L a (fun w => f (w : Space)) x =
      ∑ l ∈ Finset.range L, a l * ((2 * (l : ℝ) + 1) * zonalIntegral (legendre l) f (x : Space)) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hπ : Continuous (fun w : UnitSphere => inner ℝ (x : Space) (w : Space)) :=
    (innerSL ℝ (x : Space)).continuous.comp continuous_subtypeVal
  have hi (l : ℕ) : Integrable (fun w : UnitSphere =>
      ((2 * (l : ℝ) + 1) * a l * legendre l (inner ℝ (x : Space) (w : Space))) * f (w : Space))
      sphereProb :=
    ((((contDiff_legendre l).continuous.comp hπ).const_mul _).mul (hf.comp continuous_subtypeVal))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold zonalApply zonalSum
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun l _ => hi l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_assoc, integral_const_mul, zonalIntegral]
  ring

/-- Summing the Legendre coefficients reconstructs the smooth function at
every unit center. -/
theorem hasSum_legendre_reconstruction {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    HasSum (fun l : ℕ => (2 * (l : ℝ) + 1) * zonalIntegral (legendre l) f (x : Space))
      (f (x : Space)) := by
  let c := fun l : ℕ => (2 * (l : ℝ) + 1) * zonalIntegral (legendre l) f (x : Space)
  let fS := fun w : UnitSphere => f (w : Space)
  let L := fun n : ℕ => n + 4
  let h := fun n => 2 / (L n : ℝ)
  let a := fun n l => spectralCutoff (zonalEigen (h n) l)
  let F := fun n l => a n l * c l
  have hL (n : ℕ) : 1 ≤ L n := by dsimp only [L]; omega
  have hL₄ (n : ℕ) : 4 ≤ (L n : ℝ) := by
    exact_mod_cast (Nat.le_add_left 4 n)
  have hLpos (n : ℕ) : 0 < (L n : ℝ) := Nat.cast_pos.mpr (hL n)
  have hh (n : ℕ) : 0 < h n := div_pos zero_lt_two (hLpos n)
  have hh₂ (n : ℕ) : h n ≤ 1 / 2 := by
    apply (div_le_iff₀ (hLpos n)).mpr
    linarith only [hL₄ n]
  have heq (n : ℕ) : (L n : ℝ) * h n = 2 := mul_div_cancel₀ _ (hLpos n).ne'
  obtain ⟨B, hB, hbounds⟩ := exists_spectralCutoff_derivative_bounds
  have hsym (n : ℕ) := compact_zonal_symbol_bounds (contDiff_spectralCutoff.of_le (by simp))
    (fun t ht => spectralCutoff_eq_zero (ht.trans (le_abs_self t)))
    (B := B) (fun t _ => ⟨(hbounds t).1, (hbounds t).2.2.1, (hbounds t).2.2.2⟩)
    (hh n) (hh₂ n) (L := L n) (heq n).symm.le ((heq n).trans_le (by norm_num))
  have hmass (n : ℕ) : a n 0 = 1 := by
    apply spectralCutoff_eq_one
    simp [zonalEigen]
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_unitSphere (hf.of_le (by simp))
  have happ (n : ℕ) : |zonalApply (L n) (a n) fS x - fS x| ≤
      504 * (243000000 * B) * (K : ℝ) / (L n : ℝ) := by
    obtain ⟨hsupp, hval, hDiff⟩ := hsym n
    exact abs_zonalApply_sub_le_of_lipschitz (hL n) (hmass n)
      (fun l => (hval l).trans (le_mul_of_one_le_left (zero_le_one.trans hB) (by norm_num)))
      hsupp hDiff hLip x
  have hT (A : ℝ) : Tendsto (fun n : ℕ => A / (L n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat A).comp (tendsto_add_atTop_nat 4)
  have hApprox : Tendsto (fun n => zonalApply (L n) (a n) fS x) atTop (𝓝 (fS x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (hT (504 * (243000000 * B) * (K : ℝ)))
    rw [Real.dist_eq]
    exact happ n
  have hNorm := summable_norm_legendre_reconstruction hf x
  have hterm (l : ℕ) : Tendsto (fun n => F n l) atTop (𝓝 (c l)) := by
    have harg : Tendsto (fun n => zonalEigen (h n) l) atTop (𝓝 0) := by
      simpa only [zonalEigen, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
        (((hT 2).pow 2).mul_const (l : ℝ)).mul_const ((l : ℝ) + 1)
    have hCut : Tendsto (fun n => a n l) atTop (𝓝 1) := by
      change Tendsto (spectralCutoff ∘ fun n => zonalEigen (h n) l) atTop (𝓝 1)
      rw [← spectralCutoff_eq_one (show |(0 : ℝ)| ≤ 1 by norm_num)]
      exact contDiff_spectralCutoff.continuous.continuousAt.tendsto.comp harg
    simpa only [one_mul] using hCut.mul_const (c l)
  have hTsum := tendsto_tsum_of_dominated_convergence hNorm hterm
    (Eventually.of_forall fun n l => by
      change ‖a n l * c l‖ ≤ ‖c l‖
      have ha : a n l ∈ Icc (0 : ℝ) 1 := spectralCutoff_mem_Icc _
      rw [norm_mul, Real.norm_eq_abs (a n l), abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ha.2)
  have hEq (n : ℕ) : (∑' l, F n l) = zonalApply (L n) (a n) fS x := by
    rw [tsum_eq_sum (s := Finset.range (L n))]
    · exact (zonalApply_eq_sum_zonalIntegral_legendre hf.continuous (L n) (a n) x).symm
    · intro l hl
      change a n l * c l = 0
      have ha : a n l = 0 := (hsym n).1 l (le_of_not_gt fun h => hl (Finset.mem_range.mpr h))
      rw [ha, zero_mul]
  have hLim : (∑' l, c l) = fS x :=
    tendsto_nhds_unique (hTsum.congr hEq) hApprox
  change HasSum c (fS x)
  rw [← hLim]
  exact hNorm.of_norm.hasSum

end NLW
