module

public import NLW.Angular.Cells
public import NLW.Angular.KernelMass
public import NLW.Angular.KernelVariation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cell cancellation for a localized zonal kernel -/

public section

open Filter MeasureTheory
open scoped BigOperators

namespace NLW

/-- The weighted derivative bound localizes the variation of the zonal
profile inside each cell. Summing the integrated majorant yields a factor
of the cell radius times the spectral scale. -/
theorem abs_integral_zonal_mul_le_of_cell_mean_zero
    {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {p : ι → UnitSphere} {L R B M : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) (hLR : L * R ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hbound : ∀ x : ℝ, |x| ≤ 1 →
      Real.sqrt (1 - x ^ 2) * |deriv f x| ≤ B * L ^ 3 / (1 + L ^ 2 * (1 - x)) ^ 2)
    {g : UnitSphere → ℝ} (hg : Continuous g) (hM : ∀ z, |g z| ≤ M)
    (hcell : ∀ i z, z ∈ angularCell p i → dist z (p i) ≤ R)
    (hzero : ∀ i, (∫ z in angularCell p i, g z ∂sphereProb) = 0)
    (y : UnitSphere) :
    |∫ z : UnitSphere, f (inner ℝ (y : Space) (z : Space)) * g z ∂sphereProb| ≤
      4 * L * R * B * M := by
  let k := fun z : UnitSphere => f (inner ℝ (y : Space) (z : Space))
  let K := kernelMajorant L y
  let A := 8 * L * R * B * M
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM y)
  have hB : 0 ≤ B := by
    have h := (mul_nonneg (Real.sqrt_nonneg (1 - (0 : ℝ) ^ 2)) (abs_nonneg (deriv f 0))).trans
      (hbound 0 (by norm_num))
    have hden : 0 < (1 + L ^ 2 * (1 - (0 : ℝ))) ^ 2 := by
      simpa only [sub_zero, mul_one] using
        pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg L)) 2
    have hz : 0 ≤ B * L ^ 3 := by simpa only [zero_mul] using (le_div_iff₀ hden).mp h
    exact (mul_nonneg_iff_of_pos_right (pow_pos hLpos 3)).mp hz
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLpos.le) hR) hB) hM₀
  have hkc : Continuous k := hf.continuous.comp
    ((innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal)
  have hi : Integrable (fun z => k z * g z) sphereProb :=
    (hkc.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable g sphereProb :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK := integrable_kernelMajorant L y
  have hlocal (i : ι) :
      |∫ z in angularCell p i, k z * g z ∂sphereProb| ≤
        A * ∫ z in angularCell p i, K z ∂sphereProb := by
    have hvar (z : UnitSphere) (hz : z ∈ angularCell p i) :
        |(k z - k (p i)) * g z| ≤ A * K z := by
      let d := (1 + L ^ 2 * (1 - inner ℝ (y : Space) (z : Space))) ^ 2
      have hd : 0 ≤ d := sq_nonneg _
      have hzR := hcell i z hz
      have hzL : L * dist z (p i) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hzR hLpos.le).trans hLR
      have hv : |k z - k (p i)| ≤ 8 * (B * L ^ 3) * dist z (p i) / d :=
        abs_zonal_profile_sub_le hL hf hbound y z (p i) hzL
      rw [abs_mul]
      calc
        _ ≤ (8 * (B * L ^ 3) * dist z (p i) / d) * M :=
          mul_le_mul hv (hM z) (abs_nonneg _) ((abs_nonneg _).trans hv)
        _ ≤ (8 * (B * L ^ 3) * R / d) * M :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hzR (mul_nonneg (by norm_num)
              (mul_nonneg hB (pow_nonneg hLpos.le _)))) hd) hM₀
        _ = A * K z := by
          change (8 * (B * L ^ 3) * R / d) * M = A * (L ^ 2 / d)
          dsimp only [A]
          ring
    have hcancel : (∫ z in angularCell p i, (k z - k (p i)) * g z ∂sphereProb) =
        ∫ z in angularCell p i, k z * g z ∂sphereProb := by
      simp_rw [sub_mul]
      rw [integral_sub hi.integrableOn (hgi.const_mul (k (p i))).integrableOn,
        integral_const_mul, hzero i, mul_zero, sub_zero]
    have hlocI : Integrable (fun z => (k z - k (p i)) * g z) sphereProb :=
      ((hkc.sub continuous_const).mul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← hcancel, ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hlocI.integrableOn.norm (hK.const_mul A).integrableOn ?_)
    exact (ae_restrict_mem (measurableSet_angularCell p i)).mono fun z hz => by
      change ‖(k z - k (p i)) * g z‖ ≤ A * K z
      rw [Real.norm_eq_abs]
      exact hvar z hz
  have hpartition := integral_iUnion_fintype (measurableSet_angularCell p)
    (pairwise_disjoint_angularCell p) (fun _ => hi.integrableOn)
  have hpartitionK := integral_iUnion_fintype (measurableSet_angularCell p)
    (pairwise_disjoint_angularCell p) (fun _ => hK.integrableOn)
  rw [iUnion_angularCell p, setIntegral_univ] at hpartition hpartitionK
  change |∫ z, k z * g z ∂sphereProb| ≤ _
  rw [hpartition]
  calc
    _ ≤ ∑ i, |∫ z in angularCell p i, k z * g z ∂sphereProb| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, A * ∫ z in angularCell p i, K z ∂sphereProb := Finset.sum_le_sum fun i _ => hlocal i
    _ = A * ∫ z, K z ∂sphereProb := by rw [← Finset.mul_sum, hpartitionK]
    _ ≤ A * (1 / 2) := by
      apply mul_le_mul_of_nonneg_left _ hA
      change (∫ z, kernelMajorant L y z ∂sphereProb) ≤ 1 / 2
      rw [integral_kernelMajorant]
      apply (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_two (sq_nonneg L)))).mpr
      linarith
    _ = _ := by dsimp only [A]; ring

end NLW
