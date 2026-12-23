module

public import NLW.Scalar.NormalizedVelocity
import Mathlib.Tactic.Linarith

/-! # Local projections of normalized mixed controls

The compact control graph bounds the original pair almost everywhere. A kernel
supported in a ball transfers a local linear bound to the normalized pair, with
the complementary share providing the error used in the trajectory limit.
-/

public section

namespace NLW

open Function MeasureTheory Metric Set

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {η b : (Fin n → ℝ) → ℝ}
  {τ r : ℝ} {K : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → Set ((Fin n → ℝ) × ℝ)}
  {Z : (Fin n → ℝ) → (Fin n → ℝ)} {q : (Fin n → ℝ) → ℝ}

/-- The original share of the mixture takes values in the unit interval, including
at zero mixture density. -/
theorem normalizedMollifiedWeighted_one_mem_Icc (hη₀ : ∀ z, 0 ≤ η z)
    (hb₀ : ∀ z, 0 ≤ b z) (hτ : 0 ≤ τ) (x : Fin n → ℝ) :
    normalizedMollifiedWeighted μ η b τ (fun _ => (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 := by
  rw [normalizedMollifiedWeighted_one_apply]
  have hρ := mollifiedDensity_nonneg (μ := μ) hη₀ x
  have hle : mollifiedDensity μ η x ≤ mollifiedDensity μ η x + τ * b x :=
    le_add_of_nonneg_right (mul_nonneg hτ (hb₀ x))
  refine ⟨div_nonneg hρ (hρ.trans hle), ?_⟩
  rcases (hρ.trans hle).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one₀ hpos).mpr hle

/-- The original share vanishes outside the open kernel tube. -/
theorem normalizedMollifiedWeighted_one_eq_zero_of_le_infDist
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hηr : support η ⊆ ball 0 r)
    (x : Fin n → ℝ) (hx : r ≤ infDist x K) :
    normalizedMollifiedWeighted μ η b τ (fun _ => (1 : ℝ)) x = 0 := by
  have hout : x ∉ thickening r K := by
    intro h
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp h
    exact (not_lt_of_ge (hx.trans (infDist_le_dist_of_mem hy))) hxy
  rw [normalizedMollifiedWeighted_one_apply,
    mollifiedDensity_eq_zero_of_notMem_thickening hμ hηr hout, zero_div]

/-- A local upper bound on a linear projection of the graph bounds the normalized
pair by that upper bound times the original share of the mixture. -/
theorem normalizedMollifiedWeighted_pair_projection_le_share [IsFiniteMeasure μ]
    (hgraph : IsCompact {p : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) |
      p.1 ∈ K ∧ p.2 ∈ F p.1})
    (hμ : ∀ᵐ y ∂μ, y ∈ K ∧ (Z y, q y) ∈ F y)
    (hZ : AEStronglyMeasurable Z μ) (hq : AEStronglyMeasurable q μ)
    (hη : Continuous η) (hη₀ : ∀ z, 0 ≤ η z) (hηr : support η ⊆ ball 0 r)
    (hb₀ : ∀ z, 0 ≤ b z) (hτ : 0 ≤ τ)
    (x : Fin n → ℝ) (ℓ : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) (c : ℝ)
    (hlocal : ∀ y ∈ K, dist y x ≤ r → ∀ w ∈ F y, ℓ w ≤ c) :
    ℓ (normalizedMollifiedWeighted μ η b τ Z x, normalizedMollifiedWeighted μ η b τ q x) ≤
      normalizedMollifiedWeighted μ η b τ (fun _ => (1 : ℝ)) x * c := by
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall (0 : Fin n → ℝ) r).of_isClosed_subset (isClosed_tsupport η)
      (closure_minimal (hηr.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨M, hM⟩ :=
    (hgraph.image (continuous_norm.comp continuous_snd)).bddAbove
  have hpair : Integrable (fun y => (Z y, q y)) μ := by
    apply (integrable_const M).mono' (hZ.prodMk hq)
    filter_upwards [hμ] with y hy
    exact hM ⟨(y, (Z y, q y)), hy, rfl⟩
  have hweight := integrable_mollifiedWeighted hη hηc hpair x
  have hkernel : Integrable (fun y => η (x - y)) μ := by
    simpa only [smul_eq_mul, mul_one] using
      integrable_mollifiedWeighted hη hηc (integrable_const (1 : ℝ) (μ := μ)) x
  have hbound : ℓ (mollifiedWeighted μ η (fun y => (Z y, q y)) x) ≤
      c * mollifiedDensity μ η x := by
    rw [mollifiedWeighted, ← ℓ.integral_comp_comm hweight, mollifiedDensity, ← integral_const_mul]
    apply integral_mono_ae (ℓ.integrable_comp hweight) (hkernel.const_mul c)
    filter_upwards [hμ] with y hy
    change ℓ (η (x - y) • (Z y, q y)) ≤ c * η (x - y)
    rw [ℓ.map_smul, smul_eq_mul, mul_comm c]
    by_cases hz : η (x - y) = 0
    · rw [hz, zero_mul, zero_mul]
    · have hdist : dist y x < r := by
        have hs := hηr hz
        rwa [mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hs
      exact mul_le_mul_of_nonneg_left (hlocal y hy.1 hdist.le _ hy.2) (hη₀ _)
  have hsplit : mollifiedWeighted μ η (fun y => (Z y, q y)) x =
      (mollifiedWeighted μ η Z x, mollifiedWeighted μ η q x) := by
    simp only [mollifiedWeighted, Prod.smul_mk]
    exact integral_pair (integrable_mollifiedWeighted hη hηc hpair.fst x)
      (integrable_mollifiedWeighted hη hηc hpair.snd x)
  have hd : 0 ≤ mollifiedDensity μ η x + τ * b x :=
    add_nonneg (mollifiedDensity_nonneg hη₀ x) (mul_nonneg hτ (hb₀ x))
  rw [normalizedMollifiedWeighted, normalizedMollifiedWeighted, ← Prod.smul_mk, ← hsplit,
    ℓ.map_smul, smul_eq_mul, normalizedMollifiedWeighted_one_apply, div_eq_inv_mul]
  calc
    _ ≤ (mollifiedDensity μ η x + τ * b x)⁻¹ * (c * mollifiedDensity μ η x) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hd)
    _ = _ := by rw [mul_comm c, mul_assoc]

/-- The normalized pair satisfies the projection bound used by
`exists_trajectory_limit_of_weighted_marginals`, with penalty coefficient `|c|`.
The estimate holds at every evaluation point, including at zero density. -/
theorem normalizedMollifiedWeighted_pair_projection_le [IsFiniteMeasure μ]
    (hgraph : IsCompact {p : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) |
      p.1 ∈ K ∧ p.2 ∈ F p.1})
    (hμ : ∀ᵐ y ∂μ, y ∈ K ∧ (Z y, q y) ∈ F y)
    (hZ : AEStronglyMeasurable Z μ) (hq : AEStronglyMeasurable q μ)
    (hη : Continuous η) (hη₀ : ∀ z, 0 ≤ η z) (hηr : support η ⊆ ball 0 r)
    (hb₀ : ∀ z, 0 ≤ b z) (hτ : 0 ≤ τ)
    (x : Fin n → ℝ) (ℓ : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) (c : ℝ)
    (hlocal : ∀ y ∈ K, dist y x ≤ r → ∀ w ∈ F y, ℓ w ≤ c) :
    ℓ (normalizedMollifiedWeighted μ η b τ Z x, normalizedMollifiedWeighted μ η b τ q x) ≤
      c + |c| * (1 - normalizedMollifiedWeighted μ η b τ (fun _ => (1 : ℝ)) x) := by
  apply (normalizedMollifiedWeighted_pair_projection_le_share
    hgraph hμ hZ hq hη hη₀ hηr hb₀ hτ x ℓ c hlocal).trans
  have hshare := (normalizedMollifiedWeighted_one_mem_Icc
    (μ := μ) hη₀ hb₀ hτ x).2
  have hpenalty := mul_le_mul_of_nonneg_right (neg_le_abs c) (sub_nonneg.mpr hshare)
  linarith only [hpenalty]

end NLW
