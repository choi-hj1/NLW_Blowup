module

public import NLW.Cauchy.Sphere
public import NLW.Cauchy.Retarded
import NLW.Cauchy.Mild
import NLW.Cauchy.FreeData

/-! # Short-time bounded continuous solutions of the scalar mild wave equation -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace NLW

/-- Uniformly bounded free terms on small time slabs give a bounded continuous
solution of the retarded integral equation on a sufficiently short slab. -/
theorem exists_mild_wave_of_uniform_free_bound (p : ℕ)
    (g : ℝ → ((ℝ × Space) →ᵇ ℝ)) {M : ℝ}
    (hg : ∀ b ∈ Icc (0 : ℝ) 1, ‖g b‖ ≤ M) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ u : (ℝ × Space) →ᵇ ℝ,
      ∀ t ∈ Icc 0 b, ∀ x : Space,
        u (t, x) = g b (t, x) -
          t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
            ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
  let W : UnitSphere → Space := Subtype.val
  let D : ℝ → (((ℝ × Space) →ᵇ ℝ) →L[ℝ] ((ℝ × Space) →ᵇ ℝ)) :=
    fun b ↦ retardedDuhamel sphereProb W continuous_subtypeVal (le_max_left 0 b)
  have hD (b : ℝ) (hb : 0 < b) (_ : b < 1) : ‖D b‖ ≤ b ^ 2 := by
    have hop := norm_retardedDuhamel_le sphereProb W continuous_subtypeVal (le_max_left 0 b)
    simpa only [D, max_eq_right hb.le] using hop
  obtain ⟨δ, hδ, hfix⟩ := existsUnique_mild_fixedPoint_of_small_parameter p D g
    (M := M) (b₀ := 1) zero_lt_one hD (fun b hb hb' ↦ hg b ⟨hb.le, hb'.le⟩)
  let b := min δ 1 / 2
  have hb : 0 < b := half_pos (lt_min hδ zero_lt_one)
  have hbmin : b < min δ 1 := half_lt_self (lt_min hδ zero_lt_one)
  have hbδ : b < δ := hbmin.trans_le (min_le_left δ 1)
  have hb₁ : b ≤ 1 := hbmin.le.trans (min_le_right δ 1)
  obtain ⟨u, ⟨_, hEq⟩, _⟩ := hfix b hb hbδ
  refine ⟨b, hb, hb₁, u, ?_⟩
  intro t ht x
  have hval := congrArg (fun v : (ℝ × Space) →ᵇ ℝ ↦ v (t, x)) hEq
  change u (t, x) = (g b - D b (u ^ p)) (t, x) at hval
  have ht' : t ∈ Icc 0 (max 0 b) := ⟨ht.1, ht.2.trans (le_max_right 0 b)⟩
  simpa only [sub_apply, D, retardedDuhamel_apply_of_mem_Icc _ _ _ _ _ ht', W, pow_apply]
    using hval

/-- Smooth compactly supported real Cauchy data give a bounded continuous mild
wave on a short time slab. The field has the prescribed displacement at time
zero and satisfies the scalar Kirchhoff integral equation on the slab. -/
theorem exists_bounded_continuous_mild_wave (p : ℕ) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    ∃ b : ℝ, 0 < b ∧ ∃ u : (ℝ × Space) →ᵇ ℝ,
      (∀ x : Space, u (0, x) = u₀ x) ∧
      ∀ t ∈ Icc 0 b, ∀ x : Space,
        u (t, x) =
          (∫ η : UnitSphere, u₀ (x + t • (η : Space)) +
            t * fderiv ℝ u₀ (x + t • (η : Space)) (η : Space) +
            t * u₁ (x + t • (η : Space)) ∂sphereProb) -
          t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
            ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
  let g := freeData u₀ u₁ hu₀ hu₁ hs₀ hs₁
  obtain ⟨M, _, hg⟩ := exists_norm_freeData_le hu₀ hu₁ hs₀ hs₁
  obtain ⟨b, hb, _, u, heq⟩ := exists_mild_wave_of_uniform_free_bound p g (M := M) hg
  have hwave (t : ℝ) (ht : t ∈ Icc 0 b) (x : Space) :
      u (t, x) =
        (∫ η : UnitSphere, u₀ (x + t • (η : Space)) +
          t * fderiv ℝ u₀ (x + t • (η : Space)) (η : Space) +
          t * u₁ (x + t • (η : Space)) ∂sphereProb) -
        t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
          ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
    rw [heq t ht x]
    change freeData u₀ u₁ hu₀ hu₁ hs₀ hs₁ b (t, x) - _ = _
    rw [freeData_apply_of_mem_Icc hu₀ hu₁ hs₀ hs₁ ht x]
  refine ⟨b, hb, u, ?_, hwave⟩
  intro x
  simpa using hwave 0 ⟨le_rfl, hb.le⟩ x

end NLW
