module

public import NLW.Cauchy.Sphere
public import NLW.Cauchy.CompactIntegral
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Bounded free wave data on a time slab -/

public section

noncomputable section

namespace NLW

open MeasureTheory
open scoped BoundedContinuousFunction ContDiff

private def freeDataValue (u₀ u₁ : Space → ℝ) (b : ℝ) (z : ℝ × Space) : ℝ :=
  let T := max 0 (min b z.1)
  ∫ dir : UnitSphere, u₀ (z.2 + T • (dir : Space)) +
    T * (fderiv ℝ u₀ (z.2 + T • (dir : Space))) (dir : Space) +
    T * u₁ (z.2 + T • (dir : Space)) ∂sphereProb

private theorem continuous_freeDataValue {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : Continuous u₁) (b : ℝ) :
    Continuous (freeDataValue u₀ u₁ b) := by
  let T : (ℝ × Space) × UnitSphere → ℝ := fun z => max 0 (min b z.1.1)
  let dir : (ℝ × Space) × UnitSphere → Space := fun z => z.2
  let y : (ℝ × Space) × UnitSphere → Space := fun z => z.1.2 + T z • dir z
  have hT : Continuous T :=
    continuous_const.max (continuous_const.min (continuous_fst.comp continuous_fst))
  have hdir : Continuous dir := continuous_subtypeVal.comp continuous_snd
  have hy : Continuous y := (continuous_snd.comp continuous_fst).add (hT.smul hdir)
  apply continuous_compact_integral (μ := sphereProb)
  exact ((hu₀.continuous.comp hy).add (hT.mul
    (((hu₀.continuous_fderiv (by simp)).comp hy).clm_apply hdir))).add
      (hT.mul (hu₁.comp hy))

private theorem norm_freeDataValue_le {u₀ u₁ : Space → ℝ} {C₀ C' C₁ R b : ℝ}
    (h₀ : ∀ x, ‖u₀ x‖ ≤ C₀) (h' : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ C')
    (h₁ : ∀ x, ‖u₁ x‖ ≤ C₁) (hR : 0 ≤ R) (hb : b ≤ R) (z : ℝ × Space) :
    ‖freeDataValue u₀ u₁ b z‖ ≤ C₀ + R * C' + R * C₁ := by
  let T := max 0 (min b z.1)
  have hT₀ : 0 ≤ T := le_max_left _ _
  have hTR : T ≤ R := max_le hR ((min_le_left _ _).trans hb)
  unfold freeDataValue
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun dir => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  let y := z.2 + T • (dir : Space)
  have hdir : ‖(dir : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp dir.property
  have hD : ‖(fderiv ℝ u₀ y) (dir : Space)‖ ≤ C' := by
    simpa only [hdir, mul_one] using
      ((fderiv ℝ u₀ y).le_opNorm (dir : Space)).trans
        (mul_le_mul_of_nonneg_right (h' y) (norm_nonneg _))
  have hmul {v C : ℝ} (hv : ‖v‖ ≤ C) : ‖T * v‖ ≤ R * C := by
    rw [norm_mul, Real.norm_of_nonneg hT₀]
    exact mul_le_mul hTR hv (norm_nonneg _) hR
  have hsum : ‖u₀ y + T * (fderiv ℝ u₀ y) (dir : Space)‖ ≤ C₀ + R * C' :=
    (norm_add_le _ _).trans (add_le_add (h₀ y) (hmul hD))
  exact (norm_add_le _ _).trans (add_le_add hsum (hmul (h₁ y)))

private theorem exists_norm_freeDataValue_le {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : Continuous u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b ≤ R, ∀ z, ‖freeDataValue u₀ u₁ b z‖ ≤ M := by
  obtain ⟨C₀, h₀⟩ := hs₀.exists_bound_of_continuous hu₀.continuous
  obtain ⟨C', h'⟩ := (hs₀.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hu₀.continuous_fderiv (by simp))
  obtain ⟨C₁, h₁⟩ := hs₁.exists_bound_of_continuous hu₁
  have hC₀ := (norm_nonneg _).trans (h₀ 0)
  have hC' := (norm_nonneg _).trans (h' 0)
  have hC₁ := (norm_nonneg _).trans (h₁ 0)
  exact ⟨C₀ + R * C' + R * C₁,
    add_nonneg (add_nonneg hC₀ (mul_nonneg hR hC')) (mul_nonneg hR hC₁),
    fun b hb => norm_freeDataValue_le h₀ h' h₁ hR hb⟩

/-- The free Kirchhoff data term as a bounded continuous spacetime function.
It uses the time `max 0 (min b t)` at every spacetime point `(t, x)`. -/
def freeData (u₀ u₁ : Space → ℝ) (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) (b : ℝ) :
    (ℝ × Space) →ᵇ ℝ := by
  have hbound := exists_norm_freeDataValue_le hu₀ hu₁.continuous hs₀ hs₁ (le_max_left 0 b)
  exact BoundedContinuousFunction.ofNormedAddCommGroup
    (freeDataValue u₀ u₁ b) (continuous_freeDataValue hu₀ hu₁.continuous b)
    hbound.choose (hbound.choose_spec.2 b (le_max_right 0 b))

variable {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
  (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁)

/-- Evaluation of the free data term at an arbitrary time uses the clamped radius. -/
theorem freeData_apply (b t : ℝ) (x : Space) :
    freeData u₀ u₁ hu₀ hu₁ hs₀ hs₁ b (t, x) =
      let T := max 0 (min b t)
      ∫ dir : UnitSphere, u₀ (x + T • (dir : Space)) +
        T * (fderiv ℝ u₀ (x + T • (dir : Space))) (dir : Space) +
        T * u₁ (x + T • (dir : Space)) ∂sphereProb := by
  rw [freeData, BoundedContinuousFunction.coe_ofNormedAddCommGroup, freeDataValue]

/-- On the time slab the free data term is the spherical Kirchhoff integral at time `t`. -/
theorem freeData_apply_of_mem_Icc {b t : ℝ} (ht : t ∈ Set.Icc 0 b) (x : Space) :
    freeData u₀ u₁ hu₀ hu₁ hs₀ hs₁ b (t, x) =
      ∫ dir : UnitSphere, u₀ (x + t • (dir : Space)) +
        t * (fderiv ℝ u₀ (x + t • (dir : Space))) (dir : Space) +
        t * u₁ (x + t • (dir : Space)) ∂sphereProb := by
  rw [freeData_apply]
  dsimp only
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- The supremum norm of the free data term is bounded independently of the slab
endpoint in `[0, 1]`, with the bound determined by the initial data. -/
theorem exists_norm_freeData_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b ∈ Set.Icc (0 : ℝ) 1, ‖freeData u₀ u₁ hu₀ hu₁ hs₀ hs₁ b‖ ≤ M := by
  obtain ⟨M, hM, hbound⟩ :=
    exists_norm_freeDataValue_le hu₀ hu₁.continuous hs₀ hs₁ zero_le_one
  refine ⟨M, hM, fun b hb => (BoundedContinuousFunction.norm_le hM).2 fun z => ?_⟩
  rw [freeData, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  exact hbound b hb.2 z

end NLW

end
