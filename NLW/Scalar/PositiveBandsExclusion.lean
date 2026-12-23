module

public import NLW.Scalar.TorusBandExclusion
public import NLW.Scalar.TorusBandGrowth
import NLW.Scalar.FiniteBands

/-! # Exclusion of positive finite-frequency bands

A fixed sequence of null gaps localizes the two-measure equation. Covector
dilation puts each positive band in the range where the regional geometry
gives oriented control growth. The bands exhaust the finite-frequency tail.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A single increasing sequence of positive thresholds with bounded consecutive
ratios gives nullity of every positive band and of the entire finite-magnitude
tail from the first threshold. The regional geometry is evaluated on each
compact concentration region after covector dilation by the inverse lower
threshold. Nullity of the initial region then gives zero mass on the whole
real-valued phase space. The functions `k` and `m` need only be `C¹` on the
positive region. -/
theorem measure_torus_ray_positive_bands_eq_zero_of_two_measures
    {μ νPlus νMinus : Measure (TorusRayPhase E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure νPlus] [IsFiniteMeasure νMinus]
    {k m : TorusRayPhase E → ℝ} {K : ℕ → Set (TorusRayPhase E)}
    {n w : ℕ → ℝ} {M C c δ : ℝ} (freq : ℝ × ℝ)
    (hn₀ : 0 < n 0) (hn : Monotone n) (hnTop : Tendsto n atTop atTop)
    (hw : ∀ j, 0 < w j) (hRatio : ∀ j, n (j + 1) / n j ≤ M)
    (hk : Continuous k)
    (hks : ContDiffOn ℝ 1 k (k ⁻¹' Ioi 0)) (hm : ContDiffOn ℝ 1 m (k ⁻¹' Ioi 0))
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (ha : 0 < 2 * c - δ) (hC : 0 ≤ C)
    (hgap : ∀ j, μ {x | |k x - n j| < w j} = 0 ∧
      νPlus {x | |k x - n j| < w j} = 0 ∧ νMinus {x | |k x - n j| < w j} = 0)
    (hK : ∀ j, IsCompact (K j))
    (hμK : ∀ j, ∀ᵐ x ∂μ.restrict (k ⁻¹' Icc (n j) (n (j + 1))), x ∈ K j)
    (hPlusK : ∀ j, ∀ᵐ x ∂νPlus.restrict (k ⁻¹' Icc (n j) (n (j + 1))), x ∈ K j)
    (hMinusK : ∀ j, ∀ᵐ x ∂νMinus.restrict (k ⁻¹' Icc (n j) (n (j + 1))), x ∈ K j)
    (hdom : ∀ A, MeasurableSet A → A ⊆ k ⁻¹' Ici (n 0) →
      |νPlus.real A - νMinus.real A| ≤ C * μ.real A)
    (hIdentity : ∀ Q : TorusRayPhase E → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ k ⁻¹' Ioi 0 →
      (∫ x, torusRayBracket k Q x ∂μ) =
        (∫ x, (torusRaySlowDeriv m Q freq δ x -
          (2 * c + torusRayError k m freq x) * Q x) ∂νPlus) -
        (∫ x, (torusRaySlowDeriv m Q freq δ x -
          (2 * c + torusRayError k m freq x) * Q x) ∂νMinus))
    (geometry : ∀ j, TorusBandGeometry
      (torusRayFiberScale (n j)⁻¹ '' (K j ∩ k ⁻¹' Icc (n j) (n (j + 1))))
      (torusRayVelocity k m freq δ) C) :
    (∀ j, μ.restrict (k ⁻¹' Icc (n j) (n (j + 1))) = 0) ∧
      μ.restrict (k ⁻¹' Ici (n 0)) = 0 ∧
      (μ.restrict (k ⁻¹' Iic (n 0)) = 0 → μ = 0) := by
  have hband (j : ℕ) : μ.restrict (k ⁻¹' Icc (n j) (n (j + 1))) = 0 := by
    have hj : 0 < n j := hn₀.trans_le (hn (Nat.zero_le j))
    apply Measure.restrict_eq_zero.mpr
    refine measure_torus_ray_band_eq_zero_of_two_measures freq hj (hw j) (hw (j + 1))
      (hRatio j) hk (isOpen_Ioi.preimage hk) (fun _ hx ↦ hx.1)
      (hks.mono inter_subset_left) hm hkh hmh ha hC (hgap j) (hgap (j + 1))
      (hK j) (hμK j) (hPlusK j) (hMinusK j) ?_ hIdentity ?_
    · intro A hA hAB
      exact hdom A hA (fun x hx ↦ (hn (Nat.zero_le j)).trans (hAB hx).1)
    · intro x v hpath
      exact (geometry j).positive_oriented_control_liminf hpath
  refine ⟨hband, ?_, fun hFirst ↦ measure_eq_zero_of_null_real_bands hnTop hFirst hband⟩
  apply measure_eq_zero_of_null_real_bands (k := k) hnTop
  · change (μ.restrict (k ⁻¹' Ici (n 0))).restrict (k ⁻¹' Iic (n 0)) = 0
    rw [Measure.restrict_restrict (measurableSet_Iic.preimage hk.measurable)]
    apply Measure.restrict_eq_zero.mpr
    refine measure_mono_null ?_ (hgap 0).1
    intro x hx
    have hEq : k x = n 0 := le_antisymm hx.1 hx.2
    change |k x - n 0| < w 0
    simpa only [hEq, sub_self, abs_zero] using hw 0
  · intro j
    change (μ.restrict (k ⁻¹' Ici (n 0))).restrict (k ⁻¹' Icc (n j) (n (j + 1))) = 0
    rw [Measure.restrict_restrict_of_subset (t := k ⁻¹' Ici (n 0))
      (show k ⁻¹' Icc (n j) (n (j + 1)) ⊆ k ⁻¹' Ici (n 0) from
        fun x hx ↦ (hn (Nat.zero_le j)).trans hx.1)]
    exact hband j

end NLW
