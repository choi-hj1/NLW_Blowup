module

public import NLW.Angular.SphereExtension
public import NLW.Angular.LowWords

import NLW.Angular.AngularLimit
import NLW.Angular.PacketBump
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth ambient extensions of angular series -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem isOpen_sphereSeries_annulus :
    IsOpen {x : Space | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem ne_zero_of_mem_sphereSeries_annulus {x : Space}
    (hx : x ∈ {x : Space | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}) : x ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans hx.1))

/-- Summable bounds for every angular word imply smoothness of the series
after radial normalization on an open annulus about the sphere. -/
theorem contDiffOn_tsum_comp_sphereNormalize
    {g : ℕ → Space → ℝ} (hg : ∀ n, ContDiff ℝ ∞ (g n))
    {B : List (Fin 3 × Fin 3) → ℕ → ℝ} (hB : ∀ w, Summable (B w))
    (hbound : ∀ w n (y : UnitSphere), |scaledAngularWord 1 w (g n) (y : Space)| ≤ B w n) :
    ContDiffOn ℝ ∞ (fun x : Space => ∑' n, g n (sphereNormalize x : Space))
      {x : Space | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} := by
  let U := {x : Space | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}
  let f (w : List (Fin 3 × Fin 3)) (n : ℕ) (x : Space) :=
    scaledAngularWord 1 w (g n) (sphereNormalize x : Space)
  let e (j : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  let c (ij : Fin 3 × Fin 3) (x : Space) : Space →L[ℝ] ℝ :=
    (‖x‖⁻¹ * (sphereNormalize x : Space) ij.1) • e ij.2
  have he (j : Fin 3) : ‖e j‖ ≤ 1 := by
    refine (e j).opNorm_le_bound zero_le_one (fun x => ?_)
    simpa only [e, PiLp.proj_apply, one_mul] using PiLp.norm_apply_le x j
  have hf (w : List (Fin 3 × Fin 3)) (n : ℕ) : ContDiffOn ℝ ∞ (f w n) U := by
    intro x hx
    exact (contDiffAt_comp_sphereNormalize (contDiff_scaledAngularWord 1 w (hg n))
      (ne_zero_of_mem_sphereSeries_annulus hx)).contDiffWithinAt
  have hc (ij : Fin 3 × Fin 3) : ContDiffOn ℝ ∞ (c ij) U := by
    intro x hx
    have hne := ne_zero_of_mem_sphereSeries_annulus hx
    have hn : ContDiffAt ℝ ∞ (fun z : Space => ‖z‖⁻¹) x :=
      (contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)
    have hcoord := (e ij.1).contDiff.contDiffAt.comp x (contDiffAt_sphereNormalize hne)
    exact ((hn.mul hcoord).smul contDiffAt_const).contDiffWithinAt
  have hC (ij : Fin 3 × Fin 3) (x : Space) (hx : x ∈ U) : ‖c ij x‖ ≤ 2 := by
    have hhalf : (1 : ℝ) / 2 < ‖x‖ := hx.1
    have hinv : ‖x‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf.le
      convert h using 1
      norm_num
    have hcoord : |(sphereNormalize x : Space) ij.1| ≤ 1 := by
      simpa only [Real.norm_eq_abs, norm_sphereNormalize] using
        PiLp.norm_apply_le (sphereNormalize x : Space) ij.1
    change ‖(‖x‖⁻¹ * (sphereNormalize x : Space) ij.1) • e ij.2‖ ≤ 2
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    calc
      _ ≤ 2 * 1 * 1 := mul_le_mul
        (mul_le_mul hinv hcoord (abs_nonneg _) (by norm_num)) (he _) (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hderiv (w : List (Fin 3 × Fin 3)) (n : ℕ) (x : Space) (hx : x ∈ U) :
      fderiv ℝ (f w n) x = ∑ ij : Fin 3 × Fin 3, f (ij :: w) n x • c ij x := by
    have hd := (contDiff_scaledAngularWord 1 w (hg n)).differentiable (by simp)
    change fderiv ℝ (fun y : Space => scaledAngularWord 1 w (g n) (sphereNormalize y : Space)) x = _
    rw [fderiv_comp_sphereNormalize_eq_sum (ne_zero_of_mem_sphereSeries_annulus hx) (hd _),
      Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, e, f, scaledAngularWord, inv_one, one_mul, smul_smul]
    congr 1
    ring
  exact contDiffOn_tsum_of_fderiv_eq_sum_smul (next := fun w ij => ij :: w)
    isOpen_sphereSeries_annulus hf hB
    (fun w n x _ => by simpa only [Real.norm_eq_abs, f] using hbound w n (sphereNormalize x))
    hc hC hderiv []

/-- A smooth normalized series on the annulus admits a smooth ambient
extension that agrees with the original series at every unit vector. -/
theorem exists_contDiff_sphereSeries_extension
    {g : ℕ → Space → ℝ} (hg : ∀ n, ContDiff ℝ ∞ (g n))
    {B : List (Fin 3 × Fin 3) → ℕ → ℝ} (hB : ∀ w, Summable (B w))
    (hbound : ∀ w n (y : UnitSphere), |scaledAngularWord 1 w (g n) (y : Space)| ≤ B w n) :
    ∃ G : Space → ℝ, ContDiff ℝ ∞ G ∧ ∀ y : UnitSphere, G (y : Space) = ∑' n, g n (y : Space) := by
  let u := fun x : Space => ∑' n, g n (sphereNormalize x : Space)
  have hu := contDiffOn_tsum_comp_sphereNormalize hg hB hbound
  have hi₀ : (0 : ℝ) < 3 / 4 := by norm_num
  have hi₁ : (3 : ℝ) / 4 < 7 / 8 := by norm_num
  have ho₀ : (0 : ℝ) < 9 / 8 := by norm_num
  have ho₁ : (9 : ℝ) / 8 < 3 / 2 := by norm_num
  let χ := fun x : Space => (1 - radialCutoff hi₀ hi₁ x) * radialCutoff ho₀ ho₁ x
  have hχ : ContDiff ℝ ∞ χ :=
    (contDiff_const.sub (contDiff_radialCutoff hi₀ hi₁)).mul (contDiff_radialCutoff ho₀ ho₁)
  refine ⟨fun x => χ x * u x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hl : ‖x‖ ≤ 1 / 2
    · have hm : {z : Space | ‖z‖ < 3 / 4} ∈ 𝓝 x :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (hl.trans_lt (by norm_num))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hm] with z hz
      simp [χ, radialCutoff_eq_one hi₀ hi₁ (show ‖z‖ ≤ 3 / 4 from hz.le)]
    by_cases hr : 2 ≤ ‖x‖
    · have hm : {z : Space | 3 / 2 < ‖z‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_lt_of_le (by norm_num) hr)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hm] with z hz
      simp [χ, radialCutoff_eq_zero ho₀ ho₁ (show 3 / 2 ≤ ‖z‖ from hz.le)]
    · exact hχ.contDiffAt.mul (hu.contDiffAt
        (isOpen_sphereSeries_annulus.mem_nhds ⟨lt_of_not_ge hl, lt_of_not_ge hr⟩))
  · intro y
    have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    simp [u, χ, radialCutoff_eq_zero hi₀ hi₁ (show 7 / 8 ≤ ‖(y : Space)‖ by rw [hy]; norm_num),
      radialCutoff_eq_one ho₀ ho₁ (show ‖(y : Space)‖ ≤ 9 / 8 by rw [hy]; norm_num)]

end NLW
