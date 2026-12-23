module

public import NLW.Angular.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cubic weights of individual angular sum triples -/

public section

namespace NLW

/-- The coefficient of the sine of the first wave times the cosines of the other
two waves in the cubic expression, including the outer factor of one quarter. -/
@[expose] noncomputable def angularCubicWeight (a : ℝ) (u v w : ℝ × ℝ)
    (n m l : ℝ) : ℝ :=
  -a ^ 3 * radialFrequency u n * (1 - planarDot v w / (4 * m * l))

/-- The two cosine factors are interchangeable. -/
theorem angular_cubic_weight_swap_last (a : ℝ) (u v w : ℝ × ℝ) (n m l : ℝ) :
    angularCubicWeight a u v w n m l = angularCubicWeight a u w v n l m := by
  have hdot : planarDot v w = planarDot w v := by
    unfold planarDot
    ring
  rw [angularCubicWeight, angularCubicWeight, hdot, mul_right_comm (4 : ℝ) m l]

/-- The sign of the sine in the sum wave is positive, and the signs of the other
two sine choices are negative. Their weighted sum is the three-wave coefficient. -/
theorem angular_cubic_sum_eq_three_wave_coefficient (a Λ : ℝ) (u v : ℝ × ℝ)
    (hu : projectedFrequency Λ u ≠ 0) (hv : projectedFrequency Λ v ≠ 0)
    (hw : projectedFrequency Λ (u + v) ≠ 0) :
    let w := u + v
    let n := projectedFrequency Λ u
    let m := projectedFrequency Λ v
    let l := projectedFrequency Λ w
    (angularCubicWeight a w u v l n m - angularCubicWeight a u v w n m l -
      angularCubicWeight a v u w m n l) / 2 = threeWaveCoefficient a Λ u v := by
  dsimp only
  unfold angularCubicWeight threeWaveCoefficient radialFrequencyDefect
    planarTripleNumerator radialFrequency
  field_simp [hu, hv, hw]
  ring

/-- The cubic weight identity for one triple indexed by the first two angular bands. -/
theorem angular_indexed_cubic_sum_eq_three_wave_coefficient {N : ℕ} (hN : 1 ≤ N)
    (a : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (i j : Fin N) :
    let u := angularWaveVector N Λ (.inl i)
    let v := angularWaveVector N Λ (.inr (.inl j))
    let w := angularWaveVector N Λ (.inr (.inr (angularSumIndex i j)))
    let n := angularTemporal N (.inl i)
    let m := angularTemporal N (.inr (.inl j))
    let l := angularTemporal N (.inr (.inr (angularSumIndex i j)))
    (angularCubicWeight a w u v l n m - angularCubicWeight a u v w n m l -
      angularCubicWeight a v u w m n l) / 2 = threeWaveCoefficient a Λ u v := by
  have hne (r : AngularIndex N) : projectedFrequency Λ (angularWaveVector N Λ r) ≠ 0 := by
    rw [projected_frequency_angular_wave_vector N hΛ.ne']
    exact (zero_lt_one.trans_le (angular_temporal_bounds hN r).1).ne'
  have hw := hne (.inr (.inr (angularSumIndex i j)))
  rw [← angular_wave_vector_inl_add_inr_inl hN Λ i j] at hw
  simpa only [angular_wave_vector_inl_add_inr_inl hN Λ i j,
    projected_frequency_angular_wave_vector N hΛ.ne'] using
    angular_cubic_sum_eq_three_wave_coefficient a Λ
      (angularWaveVector N Λ (.inl i)) (angularWaveVector N Λ (.inr (.inl j)))
      (hne (.inl i)) (hne (.inr (.inl j))) hw

end NLW
