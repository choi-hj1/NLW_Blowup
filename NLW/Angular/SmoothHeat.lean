module

public import NLW.Angular.HeatMajorant
public import NLW.Angular.SpectralDecay

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Zonal heat evolution for smooth data on the sphere -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The Legendre heat series of ambient data restricted to the unit sphere. -/
@[expose] noncomputable def smoothHeat (r t : ℝ) (f : Space → ℝ) (x : UnitSphere) : ℝ :=
  ∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
    zonalIntegral (legendre l) f (x : Space)

private theorem exists_smoothHeat_majorant (r : ℝ) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (l : ℕ) (t : ℝ) (x : UnitSphere), 0 ≤ t →
      ‖(2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
        zonalIntegral (legendre l) f (x : Space)‖ ≤ M l := by
  obtain ⟨C, _, hC⟩ := exists_bound_zonalIntegral_legendre_mul_pow hf 3
  have hsum : Summable (fun l : ℕ => ((1 + (l : ℝ)) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have hshift := h.comp_injective Nat.succ_injective
    change Summable (fun l : ℕ => ((l.succ : ℝ) ^ 2)⁻¹) at hshift
    simpa only [Nat.cast_succ, add_comm (1 : ℝ)] using hshift
  refine ⟨fun l => 2 * C * ((1 + (l : ℝ)) ^ 2)⁻¹, hsum.mul_left _, ?_⟩
  intro l t x ht
  have hw : |(2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t)| ≤ 2 * (1 + (l : ℝ)) := by
    have h := abs_zonalHeat_weighted_le_at_start (r := r) ht 0 0 l
    simp only [pow_zero, mul_one, mul_zero, Real.exp_zero] at h
    exact h.trans (by linarith)
  rw [Real.norm_eq_abs, abs_mul]
  apply (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
  dsimp only
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = 2 * (|zonalIntegral (legendre l) f (x : Space)| * (1 + (l : ℝ)) ^ 3) := by ring
    _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hC l x) zero_le_two

/-- For smooth data the defining heat series is summable at every nonnegative time. -/
theorem summable_smoothHeat (r : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) *
      zonalIntegral (legendre l) f (x : Space)) := by
  obtain ⟨M, hM, hbound⟩ := exists_smoothHeat_majorant r hf
  exact hM.of_norm_bounded (fun l => hbound l t x ht)

/-- On the closed nonnegative time half-line, the heat derivative is the
heat series of the spherical Laplacian of the initial data, scaled by `r ^ 2`. -/
theorem hasDerivWithinAt_smoothHeat (r : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    HasDerivWithinAt (fun y => smoothHeat r y f x)
      (r ^ 2 * smoothHeat r t (sphericalLaplaceAt f) x) (Ici 0) t := by
  let F (l : ℕ) (y : ℝ) :=
    (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * y) *
      zonalIntegral (legendre l) f (x : Space)
  let D (l : ℕ) (y : ℝ) :=
    r ^ 2 * ((2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * y) *
      zonalIntegral (legendre l) (sphericalLaplaceAt f) (x : Space))
  have hx : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hD (l : ℕ) (y : ℝ) : HasDerivAt (F l) (D l y) y := by
    have h := (((hasDerivAt_id' y).const_mul (-(zonalEigen r l))).exp.const_mul
      (2 * (l : ℝ) + 1)).mul_const (zonalIntegral (legendre l) f (x : Space))
    refine h.congr_deriv ?_
    dsimp only [D]
    rw [← sphericalLaplaceAt_zonalIntegral (contDiff_legendre l) hf hx,
      sphericalLaplaceAt_zonalIntegral_legendre l hf]
    simp only [zonalEigen]
    ring
  obtain ⟨M, hM, hbound⟩ := exists_smoothHeat_majorant r (contDiff_sphericalLaplaceAt hf)
  have hDbound (l : ℕ) (y : ℝ) (hy : y ∈ Ici (0 : ℝ)) : ‖D l y‖ ≤ r ^ 2 * M l := by
    dsimp only [D]
    rw [norm_mul, Real.norm_eq_abs (r ^ 2), abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (hbound l y x hy) (sq_nonneg r)
  have hsum (y : ℝ) (hy : y ∈ Ici (0 : ℝ)) : Summable (fun l => F l y) :=
    summable_smoothHeat r hy hf x
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim : Tendsto (fun y => ∑' l, slope (F l) t y) (𝓝[Ici 0 \ {t}] t)
      (𝓝 (∑' l, D l t)) :=
    tendsto_tsum_of_dominated_convergence (hM.mul_left (r ^ 2))
      (fun l => hasDerivWithinAt_iff_tendsto_slope.mp (hD l t).hasDerivWithinAt)
      (eventually_mem_nhdsWithin.mono fun y hy l => by
        have hne : y ≠ t := fun he => hy.2 (mem_singleton_iff.mpr he)
        have hpos : 0 < ‖y - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        rw [slope_def_field, norm_div, div_le_iff₀ hpos]
        exact (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ => (hD l z).hasDerivWithinAt) (hDbound l) ht hy.1)
  have hseries : (∑' l, D l t) = r ^ 2 * smoothHeat r t (sphericalLaplaceAt f) x := by
    unfold smoothHeat
    exact tsum_mul_left
  rw [← hseries]
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun y hy => ?_)
  simp only [slope_def_field, div_eq_mul_inv, tsum_mul_right]
  rw [(hsum y hy.1).tsum_sub (hsum t ht)]
  rfl

end NLW
