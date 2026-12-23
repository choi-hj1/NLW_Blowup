module

public import NLW.Acoustic.TiltedShiftedChain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signs of the straightened operator

Section 6.2, (6.6), and Lemma 6.5. Round spheres are spacelike for the straightened operator where
the levels of `τ` are spacelike for the original one, and the energy form of the radial conormal is
positive where the one of `dτ` is. The last lemma says that a continuous source vanishing below the
initial level vanishes on it.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

section Pointwise

variable {τ : Slow → ℝ} {rate : Angles} {a : Fin 4 → Fin 4 → Slow → ℝ} {z : Slow}

private theorem tiltedShiftedPrincipal_normal (hτ : ContDiff ℝ ∞ τ) (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (w : Fin 4 → ℝ) :
    ∑ l, ∑ k, tiltedShiftedPrincipal rate τ a l k z *
        outwardFoliationNormal (tiltedShiftedMap τ z).2 l * w k =
      (2 * √(τ z))⁻¹ * ∑ i, ∑ j, a i j z * outwardFoliationGradient rate τ z i *
        ∑ k, tiltedShiftedMatrix rate τ k j z * w k := by
  rw [tiltedShiftedPrincipal_quadratic]
  simp only [tiltedShiftedMatrix_normal hτ hz hpos, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

private theorem tiltedShiftedPrincipal_normal_normal (hτ : ContDiff ℝ ∞ τ) (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) :
    ∑ l, ∑ k, tiltedShiftedPrincipal rate τ a l k z *
        outwardFoliationNormal (tiltedShiftedMap τ z).2 l *
          outwardFoliationNormal (tiltedShiftedMap τ z).2 k =
      (2 * √(τ z))⁻¹ ^ 2 * ∑ i, ∑ j, a i j z * outwardFoliationGradient rate τ z i *
        outwardFoliationGradient rate τ z j := by
  rw [tiltedShiftedPrincipal_normal hτ hz hpos]
  simp only [tiltedShiftedMatrix_normal hτ hz hpos, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Round spheres are spacelike for the straightened operator where the levels
of `τ` are spacelike for the original one. -/
theorem tiltedShiftedPrincipal_normal_neg (hτ : ContDiff ℝ ∞ τ) (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (hn : ∑ i, ∑ j, a i j z * outwardFoliationGradient rate τ z i *
      outwardFoliationGradient rate τ z j < 0) :
    ∑ l, ∑ k, tiltedShiftedPrincipal rate τ a l k z *
      outwardFoliationNormal (tiltedShiftedMap τ z).2 l *
        outwardFoliationNormal (tiltedShiftedMap τ z).2 k < 0 := by
  rw [tiltedShiftedPrincipal_normal_normal hτ hz hpos]
  have := Real.sqrt_pos.mpr hpos
  exact mul_neg_of_pos_of_neg (by positivity) hn

/-- The energy form of the radial conormal is positive for the straightened
operator where the energy form of `dτ` is positive for the original one. -/
theorem tiltedShiftedPrincipal_energy_pos (hτ : ContDiff ℝ ∞ τ) (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (hrad : 0 < fderiv ℝ τ z (0, z.2))
    (he : ∀ w : Fin 4 → ℝ, w ≠ 0 →
      0 < 2 * (∑ i, ∑ j, a i j z * outwardFoliationGradient rate τ z i * w j) ^ 2 -
        (∑ i, ∑ j, a i j z * outwardFoliationGradient rate τ z i *
          outwardFoliationGradient rate τ z j) * ∑ i, ∑ j, a i j z * w i * w j)
    {w : Fin 4 → ℝ} (hw : w ≠ 0) :
    0 < 2 * (∑ l, ∑ k, tiltedShiftedPrincipal rate τ a l k z *
        outwardFoliationNormal (tiltedShiftedMap τ z).2 l * w k) ^ 2 -
      (∑ l, ∑ k, tiltedShiftedPrincipal rate τ a l k z *
        outwardFoliationNormal (tiltedShiftedMap τ z).2 l *
          outwardFoliationNormal (tiltedShiftedMap τ z).2 k) *
        ∑ l, ∑ k, tiltedShiftedPrincipal rate τ a l k z * w l * w k := by
  have hw' : (fun i ↦ ∑ l, tiltedShiftedMatrix rate τ l i z * w l) ≠ 0 := fun h ↦
    hw (tiltedShiftedMatrix_transpose_injective hτ hz hpos hrad fun i ↦ congrFun h i)
  have h := he _ hw'
  have hs := Real.sqrt_pos.mpr hpos
  have hl : 0 < (2 * √(τ z))⁻¹ ^ 2 := by positivity
  rw [tiltedShiftedPrincipal_normal hτ hz hpos, tiltedShiftedPrincipal_normal_normal hτ hz hpos,
    tiltedShiftedPrincipal_quadratic]
  refine lt_of_lt_of_eq (mul_pos hl h) ?_
  ring

end Pointwise

/-- A continuous source vanishing below the initial level vanishes on it. -/
theorem TiltedRadii.source_eq_zero {τ g : Slow → ℝ} {r₀ ρ₀ S' S σ a₀ a' : ℝ}
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a₀ a') (hg : Continuous g)
    (hsource : ∀ z, τ z < a₀ → g z = 0) {z : Slow} (hz : τ z ≤ a₀) : g z = 0 := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  rcases hz.lt_or_eq with h | h
  · exact hsource z h
  have hzρ : ρ₀ < ‖z.2‖ := lt_of_not_ge fun hle ↦ (H.inside z hle).ne h
  have hz0 : 0 < ‖z.2‖ := hρ₀.trans hzρ
  have hu : ‖‖z.2‖⁻¹ • z.2‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
  have hray (s : ℝ) : (s * ‖z.2‖) • ‖z.2‖⁻¹ • z.2 = s • z.2 := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hz0.ne', mul_one]
  have hc : Continuous fun s : ℝ ↦ g (z.1, s • z.2) := hg.comp (by fun_prop)
  have h₁ : Tendsto (fun s : ℝ ↦ g (z.1, s • z.2)) (𝓝[<] 1) (𝓝 (g z)) := by
    have h := hc.tendsto 1
    simp only [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq h₁ (tendsto_const_nhds (x := (0 : ℝ))) ?_
  have hlt : ρ₀ / ‖z.2‖ < 1 := (div_lt_one hz0).mpr hzρ
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with s hs1 hs0
  have hs1' : s * ‖z.2‖ < 1 * ‖z.2‖ := mul_lt_mul_of_pos_right hs1 hz0
  have hs0' : ρ₀ ≤ s * ‖z.2‖ := ((div_lt_iff₀ hz0).mp hs0).le
  have hm := H.strictMonoOn_ray z.1 hu hs0' (hs0'.trans hs1'.le) hs1'
  simp only [hray, one_smul] at hm
  exact hsource _ (hm.trans_eq h)

end NLW
