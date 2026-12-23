module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.Gronwall

/-! # Vertical transport in the scaled oscillator coordinates

The two coordinates are `X` and `X' / u`. The product norm on `ℂ × ℂ` is the maximum of
their complex norms. Grönwall's inequality bounds transport in each direction along the segment.
-/

public section

open Set

namespace NLW

/-- The vertical vector field in the coordinates `(X, X' / u)` at potential value `v`. -/
@[expose] noncomputable def verticalOscillatorRhs (u : ℝ) (v : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * (u : ℂ) * z.2, -Complex.I * ((u : ℂ) + v / (u : ℂ)) * z.1)

/-- The vertical vector field commutes with taking differences of states. -/
theorem verticalOscillatorRhs_sub (u : ℝ) (v : ℂ) (z w : ℂ × ℂ) :
    verticalOscillatorRhs u v (z - w) =
      verticalOscillatorRhs u v z - verticalOscillatorRhs u v w := by
  exact Prod.ext (mul_sub _ _ _) (mul_sub _ _ _)

/-- In the product maximum norm the vertical vector field grows at rate at most
`u + ‖v‖ / u`. -/
theorem norm_verticalOscillatorRhs_le {u : ℝ} (hu : 0 < u) (v : ℂ) (z : ℂ × ℂ) :
    ‖verticalOscillatorRhs u v z‖ ≤ (u + ‖v‖ / u) * ‖z‖ := by
  have hcoef : ‖(u : ℂ) + v / (u : ℂ)‖ ≤ u + ‖v‖ / u := by
    simpa only [norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le] using
      (norm_add_le (u : ℂ) (v / (u : ℂ)))
  rw [verticalOscillatorRhs, Prod.norm_def]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hu.le]
  refine max_le ?_ (mul_le_mul hcoef (le_max_left _ _) (norm_nonneg _) ?_)
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.le).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (div_nonneg (norm_nonneg v) hu.le)) (norm_nonneg z))
  · exact add_nonneg hu.le (div_nonneg (norm_nonneg v) hu.le)

private theorem norm_le_exp_mul_of_deriv_bound {h K : ℝ} {y y' : ℝ → ℂ × ℂ}
    (hh : 0 ≤ h) (hy : ∀ t ∈ Icc 0 h, HasDerivWithinAt y (y' t) (Icc 0 h) t)
    (hbound : ∀ t ∈ Icc 0 h, ‖y' t‖ ≤ K * ‖y t‖) :
    ‖y h‖ ≤ Real.exp (K * h) * ‖y 0‖ := by
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (K := K) (ε := 0)
    (fun t ht => (hy t ht).continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (le_refl ‖y 0‖)
    (fun t ht => by simpa only [add_zero] using hbound t (Ico_subset_Icc_self ht))
    h (right_mem_Icc.mpr hh)
  simpa only [gronwallBound_ε0, sub_zero, mul_comm ‖y 0‖] using hG

/-- The two endpoint norms obey Grönwall bounds with exponent `(u + C / u) * h`
for a vertical segment of any nonnegative length. -/
theorem vertical_oscillator_endpoint_bounds_of_pos {u h C : ℝ} {V : ℝ → ℂ}
    {y : ℝ → ℂ × ℂ} (hu : 0 < u) (hh : 0 ≤ h) (hV : ∀ t ∈ Icc 0 h, ‖V t‖ ≤ C)
    (hy : ∀ t ∈ Icc 0 h,
      HasDerivWithinAt y (verticalOscillatorRhs u (V t) (y t)) (Icc 0 h) t) :
    ‖y h‖ ≤ Real.exp ((u + C / u) * h) * ‖y 0‖ ∧
      ‖y 0‖ ≤ Real.exp ((u + C / u) * h) * ‖y h‖ := by
  have hbound (t : ℝ) (ht : t ∈ Icc 0 h) :
      ‖verticalOscillatorRhs u (V t) (y t)‖ ≤ (u + C / u) * ‖y t‖ :=
    (norm_verticalOscillatorRhs_le hu (V t) (y t)).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add_right (div_le_div_of_nonneg_right (hV t ht) hu.le) u) (norm_nonneg _))
  refine ⟨norm_le_exp_mul_of_deriv_bound hh hy hbound, ?_⟩
  have hflip : MapsTo (fun t : ℝ => h - t) (Icc 0 h) (Icc 0 h) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hreverse (t : ℝ) (ht : t ∈ Icc 0 h) :
      HasDerivWithinAt (fun s => y (h - s))
        (-verticalOscillatorRhs u (V (h - t)) (y (h - t))) (Icc 0 h) t := by
    simpa only [neg_smul, one_smul, Function.comp_def] using
      (hy (h - t) (hflip ht)).scomp t
        ((hasDerivWithinAt_id (s := Icc 0 h) (x := t)).const_sub h) hflip
  have hG := norm_le_exp_mul_of_deriv_bound hh hreverse
    (fun t ht => by simpa only [norm_neg] using hbound (h - t) (hflip ht))
  simpa only [sub_self, sub_zero] using hG

/-- At frequency `u ≥ 1` and height `0 ≤ h ≤ 2`, each endpoint norm is bounded
by the other endpoint norm times `exp (u * h + 2 * C)`. -/
theorem vertical_oscillator_endpoint_bounds {u h C : ℝ} {V : ℝ → ℂ} {y : ℝ → ℂ × ℂ}
    (hu : 1 ≤ u) (hh : 0 ≤ h) (hh₂ : h ≤ 2) (hV : ∀ t ∈ Icc 0 h, ‖V t‖ ≤ C)
    (hy : ∀ t ∈ Icc 0 h,
      HasDerivWithinAt y (verticalOscillatorRhs u (V t) (y t)) (Icc 0 h) t) :
    ‖y h‖ ≤ Real.exp (u * h + 2 * C) * ‖y 0‖ ∧
      ‖y 0‖ ≤ Real.exp (u * h + 2 * C) * ‖y h‖ := by
  have hu₀ := zero_lt_one.trans_le hu
  have hC := (norm_nonneg (V 0)).trans (hV 0 (left_mem_Icc.mpr hh))
  have hexp : Real.exp ((u + C / u) * h) ≤ Real.exp (u * h + 2 * C) := by
    apply Real.exp_le_exp.mpr
    rw [add_mul]
    exact add_le_add_right
      ((mul_le_mul_of_nonneg_right (div_le_self hC hu) hh).trans
        (by simpa only [mul_comm C] using mul_le_mul_of_nonneg_left hh₂ hC)) _
  obtain ⟨hf, hr⟩ := vertical_oscillator_endpoint_bounds_of_pos hu₀ hh hV hy
  exact ⟨hf.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)),
    hr.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))⟩

/-- The same two endpoint estimates hold for the difference of trajectories
at the same frequency and with the same potential. -/
theorem vertical_oscillator_difference_endpoint_bounds {u h C : ℝ} {V : ℝ → ℂ}
    {y z : ℝ → ℂ × ℂ} (hu : 1 ≤ u) (hh : 0 ≤ h) (hh₂ : h ≤ 2)
    (hV : ∀ t ∈ Icc 0 h, ‖V t‖ ≤ C)
    (hy : ∀ t ∈ Icc 0 h,
      HasDerivWithinAt y (verticalOscillatorRhs u (V t) (y t)) (Icc 0 h) t)
    (hz : ∀ t ∈ Icc 0 h,
      HasDerivWithinAt z (verticalOscillatorRhs u (V t) (z t)) (Icc 0 h) t) :
    ‖y h - z h‖ ≤ Real.exp (u * h + 2 * C) * ‖y 0 - z 0‖ ∧
      ‖y 0 - z 0‖ ≤ Real.exp (u * h + 2 * C) * ‖y h - z h‖ :=
  vertical_oscillator_endpoint_bounds (y := y - z) hu hh hh₂ hV <| fun t ht => by
    simpa only [Pi.sub_apply, verticalOscillatorRhs_sub] using (hy t ht).sub (hz t ht)

end NLW
