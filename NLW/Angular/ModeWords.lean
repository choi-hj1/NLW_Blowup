module

public import NLW.Angular.InverseWords
import NLW.Angular.DuhamelDecay
import Mathlib.Tactic.Positivity

/-! # Uniform angular word bounds on the individual heat modes -/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- For any fixed ambient source with sufficient spherical and time decay,
one summable sequence bounds the mode inverses uniformly in the unit center. -/
theorem exists_summable_heatModeInverse_source_majorant {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (r : ℝ) {A a b x : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x) (hdec : HasHeatSourceDecay A a b f) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ l, 0 ≤ M l) ∧
      ∀ (l : ℕ) (y : UnitSphere),
        |heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x| ≤ M l := by
  have hslice (t : ℝ) : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨c, hc, hcs, _, hcoeff⟩ := exists_heatSourceMode_majorant hslice hA
    (fun t ht y => (hdec t ht y).1) (fun t ht y => (hdec t ht y).2) r
  obtain ⟨C, hC, hbound⟩ := exists_abs_heat_mode_inverse_le_of_scaled_time_decay 0
  refine ⟨fun l => (C * b) * c l, hcs.mul_left _, fun l => ?_, fun l y => ?_⟩
  · exact mul_nonneg (mul_nonneg hC (zero_le_one.trans hb)) (hc l)
  · have heig : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
    simpa only [mul_right_comm C, pow_zero, inv_one, mul_one] using
      (hbound heig hb ha hx (continuous_heatSourceMode hf.continuous y l) (hc l) (hcoeff y l)).2

/-- Each angular word of a smooth ambient mode extension agrees on the sphere
with the corresponding mode inverse of the differentiated source. -/
theorem scaledAngularWord_heatModeInverse_eq_on_unitSphere {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (r : ℝ) {a b x : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord 1 w (f t)))
    {g : ℕ → Space → ℝ} (hg : ∀ l, ContDiff ℝ ∞ (g l))
    (heq : ∀ (l : ℕ) (y : UnitSphere),
      g l (y : Space) = heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x)
    (w : List (Fin 3 × Fin 3)) (l : ℕ) (y : UnitSphere) :
    scaledAngularWord 1 w (g l) (y : Space) =
      heatModeInverse (zonalEigen r l) b a
        (heatSourceMode (fun t => scaledAngularWord 1 w (f t)) y l) x := by
  induction w generalizing y with
  | nil => exact heq l y
  | cons ij w ih =>
    let F (t : ℝ) := scaledAngularWord 1 w (f t)
    change 1⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord 1 w (g l)) (y : Space) =
      heatModeInverse (zonalEigen r l) b a
        (heatSourceMode (fun t z => 1⁻¹ * angularDerivative ij.1 ij.2 (F t) z) y l) x
    simp only [inv_one, one_mul]
    by_cases hij : ij.1 = ij.2
    · simp only [hij, angularDerivative, sub_self, map_zero, heatSourceMode, zonalIntegral,
        mul_zero, integral_zero, heatModeInverse, intervalIntegral.integral_zero]
    have hF : ContDiff ℝ ∞ (uncurry F) := contDiff_uncurry_scaledAngularWord 1 w hf
    have hA : ContDiff ℝ ∞ (uncurry (fun t => angularDerivative ij.1 ij.2 (F t))) :=
      contDiff_uncurry_angularDerivative hF ij.1 ij.2
    have hslice {D : ℝ → Space → ℝ} (hD : ContDiff ℝ ∞ (uncurry D)) (t : ℝ) :
        ContDiff ℝ ∞ (D t) := hD.comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨A, hA₀, hAw⟩ := hdec w
    obtain ⟨B, hB₀, hBw⟩ := hdec (ij :: w)
    have hBw' : HasHeatSourceDecay B a b (fun t => angularDerivative ij.1 ij.2 (F t)) := by
      simpa only [scaledAngularWord, inv_one, one_mul, F] using hBw
    obtain ⟨c, _, _, _, hcw⟩ := exists_heatSourceMode_majorant (hslice hF) hA₀
      (fun t ht y => (hAw t ht y).1) (fun t ht y => (hAw t ht y).2) r
    obtain ⟨d, _, _, _, hdw⟩ := exists_heatSourceMode_majorant (hslice hA) hB₀
      (fun t ht y => (hBw' t ht y).1) (fun t ht y => (hBw' t ht y).2) r
    have hweight := integrableOn_inverse_square_time_weight ha (zero_lt_one.trans_le hb)
    have hrot := hasDerivAt_heatModeInverse_heatSourceMode_rotPlane hF ij.1 ij.2 hij r b hx l y 0
      (hweight.const_mul (c l)) (hweight.const_mul (d l)) (fun z t => hcw z l t) (fun z t => hdw z l t)
    have hgrot := hasDerivAt_restrict_rotPlane (contDiff_scaledAngularWord 1 w (hg l)) ij.1 ij.2 hij y 0
    have hcurve : (fun s => scaledAngularWord 1 w (g l) (sphereMap (rotPlane ij.1 ij.2 hij s) y : Space)) =
        fun s => heatModeInverse (zonalEigen r l) b a
          (heatSourceMode F (sphereMap (rotPlane ij.1 ij.2 hij s) y) l) x :=
      funext fun s => ih (sphereMap (rotPlane ij.1 ij.2 hij s) y)
    rw [hcurve] at hgrot
    have hz : sphereMap (rotPlane ij.1 ij.2 hij 0) y = y :=
      Subtype.ext (rot_plane_zero_apply ij.1 ij.2 hij (y : Space))
    simpa only [hz] using hgrot.unique hrot

/-- Each ambient extension word is bounded on the sphere by a summable
degree-wise sequence once the forcing has decay for every scaled word. -/
theorem exists_summable_scaledAngularWord_heatModeInverse_majorant {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (r : ℝ) {a b x : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord 1 w (f t)))
    {g : ℕ → Space → ℝ} (hg : ∀ l, ContDiff ℝ ∞ (g l))
    (heq : ∀ (l : ℕ) (y : UnitSphere),
      g l (y : Space) = heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x)
    (w : List (Fin 3 × Fin 3)) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ l, 0 ≤ M l) ∧
      ∀ (l : ℕ) (y : UnitSphere), |scaledAngularWord 1 w (g l) (y : Space)| ≤ M l := by
  obtain ⟨A, hA, hAw⟩ := hdec w
  obtain ⟨M, hM, hM₀, hbound⟩ := exists_summable_heatModeInverse_source_majorant
    (contDiff_uncurry_scaledAngularWord 1 w hf) r hA ha hb hx hAw
  refine ⟨M, hM, hM₀, fun l y => ?_⟩
  rw [scaledAngularWord_heatModeInverse_eq_on_unitSphere hf r ha hb hx hdec hg heq w l y]
  exact hbound l y

end NLW
