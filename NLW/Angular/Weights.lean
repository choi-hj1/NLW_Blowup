module

public import NLW.Angular.Vectors
public import NLW.Angular.FrequencyBounds
public import NLW.Angular.DefectBounds
public import NLW.Angular.Triples

import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Angular weights and bounds for the cubic contribution -/

public section

namespace NLW

/-- The angular wave vector in the planar coordinates. -/
@[expose] noncomputable def angularWaveVector (N : ℕ) (Λ : ℝ) (i : AngularIndex N) : ℝ × ℝ :=
  Λ • angularVector N i

/-- The temporal frequency of the normalized angular label. -/
@[expose] noncomputable def angularTemporal (N : ℕ) (i : AngularIndex N) : ℝ :=
  let z := angularVector N i
  z.1 + Real.sqrt 2 * z.2

/-- The radial frequency chosen to satisfy the principal wave relation. -/
@[expose] noncomputable def angularRadial (N : ℕ) (Λ : ℝ) (i : AngularIndex N) : ℝ :=
  radialFrequency (angularWaveVector N Λ i) (angularTemporal N i)

/-- The radial frequency divided by the temporal frequency. -/
@[expose] noncomputable def angularDamping (N : ℕ) (Λ : ℝ) (i : AngularIndex N) : ℝ :=
  angularRadial N Λ i / angularTemporal N i

/-- Projection of the wave vector recovers the temporal frequency. -/
theorem projected_frequency_angular_wave_vector (N : ℕ) {Λ : ℝ}
    (hΛ : Λ ≠ 0) (i : AngularIndex N) :
    projectedFrequency Λ (angularWaveVector N Λ i) = angularTemporal N i :=
  projected_frequency_smul Λ (angularVector N i) hΛ

/-- Normalized vectors satisfy the same sum relation as the integer labels. -/
theorem angular_vector_inl_add_inr_inl {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    angularVector N (.inl i) + angularVector N (.inr (.inl j)) =
      angularVector N (.inr (.inr (angularSumIndex i j))) := by
  rw [angular_vector_inl hN, angular_vector_inr_inl hN, angular_vector_inr_inr hN]
  apply Prod.ext
  · change 1 + (i.val : ℝ) / (10 * (N : ℝ)) + (j.val : ℝ) / (10 * (N : ℝ)) =
      1 + ((angularSumIndex i j).val : ℝ) / (10 * (N : ℝ))
    rw [angular_sum_index_val, Nat.cast_add, add_div, add_assoc]
  · norm_num

/-- The scaled wave vectors are additive on a sum triple. -/
theorem angular_wave_vector_inl_add_inr_inl {N : ℕ} (hN : 1 ≤ N) (Λ : ℝ)
    (i j : Fin N) :
    angularWaveVector N Λ (.inl i) + angularWaveVector N Λ (.inr (.inl j)) =
      angularWaveVector N Λ (.inr (.inr (angularSumIndex i j))) := by
  rw [angularWaveVector, angularWaveVector, angularWaveVector, ← smul_add,
    angular_vector_inl_add_inr_inl hN]

/-- Temporal frequencies add on the same sum triple. -/
theorem angular_temporal_inl_add_inr_inl {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    angularTemporal N (.inl i) + angularTemporal N (.inr (.inl j)) =
      angularTemporal N (.inr (.inr (angularSumIndex i j))) := by
  unfold angularTemporal
  rw [← angular_vector_inl_add_inr_inl hN i j]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- Every temporal frequency lies between one and eight. -/
theorem angular_temporal_bounds {N : ℕ} (hN : 1 ≤ N) (i : AngularIndex N) :
    1 ≤ angularTemporal N i ∧ angularTemporal N i ≤ 8 :=
  (angular_vector_bounds hN i).1

/-- The radial frequencies have uniform two-sided quadratic bounds in `Λ`. -/
theorem angular_radial_bounds {N : ℕ} (hN : 1 ≤ N) (Λ : ℝ) (i : AngularIndex N) :
    Λ ^ 2 / 32 ≤ angularRadial N Λ i ∧ angularRadial N Λ i ≤ 5 * Λ ^ 2 := by
  obtain ⟨⟨hn₁, hn₈⟩, hz₁, hz₂₀⟩ := angular_vector_bounds hN i
  exact radial_frequency_smul_bounds Λ (angularVector N i) (angularTemporal N i)
    hn₁ hn₈ hz₁ hz₂₀

/-- Dividing by the temporal frequency preserves the quadratic scale. -/
theorem angular_damping_bounds {N : ℕ} (hN : 1 ≤ N) (Λ : ℝ) (i : AngularIndex N) :
    Λ ^ 2 / 256 ≤ angularDamping N Λ i ∧ angularDamping N Λ i ≤ 5 * Λ ^ 2 := by
  obtain ⟨⟨hn₁, hn₈⟩, hz₁, hz₂₀⟩ := angular_vector_bounds hN i
  exact radial_frequency_smul_div_bounds Λ (angularVector N i) (angularTemporal N i)
    hn₁ hn₈ hz₁ hz₂₀

/-- The defect of a sum triple equals the difference of the three radial frequencies. -/
theorem angular_frequency_defect_eq {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ}
    (hΛ : Λ ≠ 0) (i j : Fin N) :
    radialFrequencyDefect Λ (angularWaveVector N Λ (.inl i))
      (angularWaveVector N Λ (.inr (.inl j))) =
        angularRadial N Λ (.inl i) + angularRadial N Λ (.inr (.inl j)) -
          angularRadial N Λ (.inr (.inr (angularSumIndex i j))) := by
  simp only [radialFrequencyDefect, angularRadial, angular_wave_vector_inl_add_inr_inl hN,
    projected_frequency_angular_wave_vector N hΛ]

/-- A sum triple has a positive radial frequency defect of quadratic scale
when the wave-vector scale is positive. -/
theorem angular_frequency_defect_bounds {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ}
    (hΛ : 0 < Λ) (i j : Fin N) :
    let u := angularWaveVector N Λ (.inl i)
    let v := angularWaveVector N Λ (.inr (.inl j))
    Λ ^ 2 / 512 ≤ radialFrequencyDefect Λ u v ∧ radialFrequencyDefect Λ u v ≤ 6 * Λ ^ 2 := by
  intro u v
  have hu : projectedFrequency Λ u = angularTemporal N (.inl i) :=
    projected_frequency_angular_wave_vector N hΛ.ne' (.inl i)
  have hv : projectedFrequency Λ v = angularTemporal N (.inr (.inl j)) :=
    projected_frequency_angular_wave_vector N hΛ.ne' (.inr (.inl j))
  obtain ⟨hu₁, hu₈⟩ := angular_temporal_bounds hN (.inl i)
  obtain ⟨hv₁, hv₈⟩ := angular_temporal_bounds hN (.inr (.inl j))
  obtain ⟨hdetLo, hdetHi⟩ := angular_vector_det_bounds hN i j
  have hdet : planarDet u v = Λ ^ 2 *
      planarDet (angularVector N (.inl i)) (angularVector N (.inr (.inl j))) :=
    planar_det_smul_smul _ _ _
  have hdet₂ : 2 * Λ ^ 2 ≤ planarDet u v := by
    rw [hdet, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hdetLo (sq_nonneg Λ)
  have hdet₄ : planarDet u v ≤ 4 * Λ ^ 2 := by
    rw [hdet, mul_comm 4]
    exact mul_le_mul_of_nonneg_left hdetHi (sq_nonneg Λ)
  have hbounds := radial_frequency_defect_bounds hΛ (hu ▸ hu₁) (hu ▸ hu₈)
    (hv ▸ hv₁) (hv ▸ hv₈) hdet₂ hdet₄
  simpa only [radialFrequencyDefect, projected_frequency_add] using hbounds

/-- Each cubic contribution has two-sided negative bounds of scale
`a³ * Λ⁴` for `Λ ≥ 4` and nonnegative amplitude. -/
theorem angular_three_wave_coefficient_bounds {N : ℕ} (hN : 1 ≤ N) {a Λ : ℝ}
    (ha : 0 ≤ a) (hΛ : 4 ≤ Λ) (i j : Fin N) :
    let u := angularWaveVector N Λ (.inl i)
    let v := angularWaveVector N Λ (.inr (.inl j))
    (-(a ^ 3 * Λ ^ 4 / 2) ≤ threeWaveCoefficient a Λ u v ∧
      threeWaveCoefficient a Λ u v ≤ -(a ^ 3 * Λ ^ 4 / 12288)) := by
  intro u v
  have hΛpos : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hu : 0 < projectedFrequency Λ u := by
    change 0 < projectedFrequency Λ (angularWaveVector N Λ (.inl i))
    rw [projected_frequency_angular_wave_vector N hΛpos.ne']
    exact zero_lt_one.trans_le (angular_temporal_bounds hN (.inl i)).1
  have hv : 0 < projectedFrequency Λ v := by
    change 0 < projectedFrequency Λ (angularWaveVector N Λ (.inr (.inl j)))
    rw [projected_frequency_angular_wave_vector N hΛpos.ne']
    exact zero_lt_one.trans_le (angular_temporal_bounds hN (.inr (.inl j))).1
  have huv : projectedFrequency Λ (u + v) ≠ 0 := by
    rw [projected_frequency_add]
    exact (add_pos hu hv).ne'
  obtain ⟨hdefLo, hdefHi⟩ := angular_frequency_defect_bounds hN hΛpos i j
  let d := radialFrequencyDefect Λ u v
  change Λ ^ 2 / 512 ≤ d at hdefLo
  change d ≤ 6 * Λ ^ 2 at hdefHi
  have hΛsq : 16 ≤ Λ ^ 2 := by
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hΛ 2
  have hfacLo : Λ ^ 2 / 12 ≤ Λ ^ 2 / 6 - 1 := by linarith only [hΛsq]
  have hfacHi : Λ ^ 2 / 6 - 1 ≤ Λ ^ 2 / 6 := sub_le_self _ zero_le_one
  have hd : 0 ≤ d := (div_nonneg (sq_nonneg Λ) (by norm_num)).trans hdefLo
  have hmul : 0 ≤ a ^ 3 / 2 := div_nonneg (pow_nonneg ha _) zero_le_two
  have hCoeff : -(threeWaveCoefficient a Λ u v) = a ^ 3 / 2 * ((Λ ^ 2 / 6 - 1) * d) := by
    rw [three_wave_coefficient_eq_factor a Λ u v hΛpos.ne' hu.ne' hv.ne' huv]
    change -(a ^ 3 / 2 * (1 - Λ ^ 2 / 6) * d) = _
    ring
  have hlo : a ^ 3 * Λ ^ 4 / 12288 ≤ -(threeWaveCoefficient a Λ u v) := by
    rw [hCoeff]
    calc
      _ = (a ^ 3 / 2) * ((Λ ^ 2 / 12) * (Λ ^ 2 / 512)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hfacLo hdefLo (div_nonneg (sq_nonneg Λ) (by norm_num))
          ((div_nonneg (sq_nonneg Λ) (by norm_num)).trans hfacLo)) hmul
  have hhi : -(threeWaveCoefficient a Λ u v) ≤ a ^ 3 * Λ ^ 4 / 2 := by
    rw [hCoeff]
    calc
      _ ≤ (a ^ 3 / 2) * ((Λ ^ 2 / 6) * (6 * Λ ^ 2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hfacHi hdefHi hd (div_nonneg (sq_nonneg Λ) (by norm_num))) hmul
      _ = _ := by ring
  exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

end NLW
