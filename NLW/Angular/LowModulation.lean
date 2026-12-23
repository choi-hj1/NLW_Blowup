module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Low-frequency modulation and cutoff commutators

Insert a cutoff that is the identity next to the low projection on the left.
After commuting the cutoff past the amplitude, the shifted low input is killed.
-/

public section

namespace NLW

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A cutoff preserved by the left projection and vanishing on the shifted low space
expresses the compressed modulation exactly through its commutator with the amplitude. -/
theorem low_modulation_eq_compressed_commutator {P χ a E : H →L[𝕜] H}
    (hχ : P * χ = P) (hshift : χ * E * P = 0) :
    P * a * E * P = P * (χ * a - a * χ) * E * P := by
  symm
  calc
    P * (χ * a - a * χ) * E * P =
        (P * χ) * a * E * P - (P * a) * (χ * E * P) := by
      simp only [mul_sub, sub_mul, mul_assoc]
    _ = P * a * E * P := by rw [hχ, hshift, mul_zero, sub_zero]

/-- Contractive compression and a contractive shift cost no factor in the cutoff
commutator bound. -/
theorem norm_low_modulation_le {P χ a E : H →L[𝕜] H}
    (hP : ‖P‖ ≤ 1) (hE : ‖E‖ ≤ 1) (hχ : P * χ = P) (hshift : χ * E * P = 0) :
    ‖P * a * E * P‖ ≤ ‖χ * a - a * χ‖ := by
  rw [low_modulation_eq_compressed_commutator hχ hshift]
  calc
    ‖P * (χ * a - a * χ) * E * P‖ ≤ ‖P * (χ * a - a * χ) * E‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
    _ ≤ ‖P * (χ * a - a * χ)‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hE)
    _ ≤ ‖χ * a - a * χ‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)

/-- For a vector fixed by the orthogonal projection, the uncompressed modulation
pairing is bounded by the cutoff commutator norm times the squared vector norm. -/
theorem norm_inner_low_modulation_le (K : Submodule 𝕜 H) [K.HasOrthogonalProjection]
    {χ a E : H →L[𝕜] H} (hE : ‖E‖ ≤ 1) (hχ : K.starProjection * χ = K.starProjection)
    (hshift : χ * E * K.starProjection = 0) {V : H} (hV : K.starProjection V = V) :
    ‖inner 𝕜 ((a * E) V) V‖ ≤ ‖χ * a - a * χ‖ * ‖V‖ ^ 2 := by
  have hpair :
      inner 𝕜 ((K.starProjection * a * E * K.starProjection) V) V =
        inner 𝕜 ((a * E) V) V := by
    change inner 𝕜 (K.starProjection (a (E (K.starProjection V)))) V = _
    rw [hV, K.inner_starProjection_left_eq_right, hV]
    rfl
  rw [← hpair]
  calc
    _ ≤ ‖(K.starProjection * a * E * K.starProjection) V‖ * ‖V‖ :=
      norm_inner_le_norm _ _
    _ ≤ (‖K.starProjection * a * E * K.starProjection‖ * ‖V‖) * ‖V‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖χ * a - a * χ‖ * ‖V‖ ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (norm_low_modulation_le K.starProjection_norm_le hE hχ hshift) (norm_nonneg _))
        (norm_nonneg _)

/-- A summable family of cutoff commutator norms gives an absolutely convergent
sum of low-frequency pairings with the sum of those norms as its coefficient. -/
theorem norm_tsum_inner_low_modulation_le {ι : Type*}
    (K : Submodule 𝕜 H) [K.HasOrthogonalProjection]
    {χ : H →L[𝕜] H} {a E : ι → H →L[𝕜] H}
    (hE : ∀ i, ‖E i‖ ≤ 1) (hχ : K.starProjection * χ = K.starProjection)
    (hshift : ∀ i, χ * E i * K.starProjection = 0)
    (hcomm : Summable fun i => ‖χ * a i - a i * χ‖)
    {V : H} (hV : K.starProjection V = V) :
    (Summable fun i => ‖inner 𝕜 ((a i * E i) V) V‖) ∧
      ‖∑' i, inner 𝕜 ((a i * E i) V) V‖ ≤ (∑' i, ‖χ * a i - a i * χ‖) * ‖V‖ ^ 2 := by
  have hterm (i : ι) := norm_inner_low_modulation_le K (a := a i) (hE i) hχ (hshift i) hV
  have hbound := hcomm.mul_right (‖V‖ ^ 2)
  refine ⟨hbound.of_nonneg_of_le (fun _ => norm_nonneg _) hterm, ?_⟩
  exact tsum_of_norm_bounded (by simpa only [tsum_mul_right] using hbound.hasSum) hterm

/-- For absolutely summable amplitudes, the quadratic bound holds for the actual
operator-norm sum of the shifted amplitudes. -/
theorem norm_inner_tsum_low_modulation_le {ι : Type*} [CompleteSpace H]
    (K : Submodule 𝕜 H) [K.HasOrthogonalProjection]
    {χ : H →L[𝕜] H} {a E : ι → H →L[𝕜] H}
    (hE : ∀ i, ‖E i‖ ≤ 1) (hχ : K.starProjection * χ = K.starProjection)
    (hshift : ∀ i, χ * E i * K.starProjection = 0) (ha : Summable fun i => ‖a i‖)
    {V : H} (hV : K.starProjection V = V) :
    ‖inner 𝕜 ((∑' i, a i * E i) V) V‖ ≤ (∑' i, ‖χ * a i - a i * χ‖) * ‖V‖ ^ 2 := by
  have hprod : Summable fun i => a i * E i :=
    ha.of_norm_bounded fun i =>
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hE i))
  have hcomm : Summable fun i => ‖χ * a i - a i * χ‖ := by
    refine ((ha.mul_left ‖χ‖).add (ha.mul_right ‖χ‖)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun i => ?_
    exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  let pair := (innerSLFlip 𝕜 V).comp (ContinuousLinearMap.apply 𝕜 H V)
  have hp := pair.map_tsum hprod
  change inner 𝕜 ((∑' i, a i * E i) V) V = ∑' i, inner 𝕜 ((a i * E i) V) V at hp
  rw [hp]
  exact (norm_tsum_inner_low_modulation_le K hE hχ hshift hcomm hV).2

end NLW
