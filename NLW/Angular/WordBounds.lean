module

public import NLW.Angular.InverseWords
public import NLW.Angular.TraceEquation
public import NLW.Angular.TraceDecay
public import NLW.Angular.InverseBounds
import Mathlib.Tactic.Ring

/-! # Uniform estimates for angular words of spherical heat solutions -/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- Multiplying the trace datum by a constant multiplies its homogeneous heat
adjustment by the same constant. -/
theorem angularHeatTraceAdjustment_const_mul (r b a c : ℝ) (F : Space → ℝ)
    (x : ℝ) (y : UnitSphere) :
    angularHeatTraceAdjustment r b a (fun z => c * F z) x y =
      c * angularHeatTraceAdjustment r b a F x y := by
  unfold angularHeatTraceAdjustment
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hsource : heatSourceMode (fun _ z => c * F z) y l a =
      c * heatSourceMode (fun _ => F) y l a := by
    simp only [heatSourceMode, zonalIntegral, mul_left_comm _ c, integral_const_mul]
  rw [hsource]
  unfold heatTraceMode
  ring

/-- Scaled intrinsic angular words transfer to scaled ambient words of the
datum for the homogeneous heat adjustment. -/
theorem scaledSphereWord_angularHeatTraceAdjustment {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (J : ℝ) {r b a x : ℝ} (hb : 0 < b) (hx : a ≤ x)
    (w : List (Fin 3 × Fin 3)) :
    scaledSphereWord J w (angularHeatTraceAdjustment r b a F x) =
      angularHeatTraceAdjustment r b a (scaledAngularWord J w F) x := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    funext y
    simp only [scaledSphereWord, ih, sphereAngularDerivative_angularHeatTraceAdjustment
      (contDiff_scaledAngularWord J w hF) hb hx ij.1 ij.2 y]
    rw [← angularHeatTraceAdjustment_const_mul]
    rfl

/-- The rotation-curve derivative of a word of the homogeneous adjustment
equals the next scaled word times the radius. -/
theorem hasDerivAt_scaledSphereWord_angularHeatTraceAdjustment_rotPlane {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) {J r b a x : ℝ} (hJ : 0 < J) (hb : 0 < b) (hx : a ≤ x)
    (w : List (Fin 3 × Fin 3)) (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere) (s : ℝ) :
    HasDerivAt (fun z => scaledSphereWord J w (angularHeatTraceAdjustment r b a F x)
        (sphereMap (rotPlane i j hij z) y))
      (J * scaledSphereWord J ((i, j) :: w) (angularHeatTraceAdjustment r b a F x)
        (sphereMap (rotPlane i j hij s) y)) s := by
  rw [scaledSphereWord_angularHeatTraceAdjustment hF J hb hx w,
    scaledSphereWord_angularHeatTraceAdjustment hF J hb hx ((i, j) :: w),
    ← angularHeatTraceAdjustment_const_mul]
  have heq : (fun z => J * scaledAngularWord J ((i, j) :: w) F z) =
      angularDerivative i j (scaledAngularWord J w F) := by
    funext z
    simp only [scaledAngularWord, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
  rw [heq]
  exact hasDerivAt_angularHeatTraceAdjustment_rotPlane (contDiff_scaledAngularWord J w hF)
    hb hx i j hij y s

/-- A homogeneous adjustment word has the heat-equation time derivative
given by the adjustment of the spherical Laplacian of the datum word. -/
theorem hasDerivWithinAt_scaledSphereWord_angularHeatTraceAdjustment {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (J : ℝ) {r b a x : ℝ} (hb : 0 < b) (hx : a ≤ x)
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    HasDerivWithinAt (fun t => scaledSphereWord J w (angularHeatTraceAdjustment r b a F t) y)
      (r ^ 2 * angularHeatTraceAdjustment r b a (sphericalLaplaceAt (scaledAngularWord J w F)) x y)
      (Ici a) x := by
  have h := angularHeatTraceAdjustment_solves_on_Ici (r := r) (contDiff_scaledAngularWord J w hF) hb hx y
  exact h.congr (fun t ht => congrFun (scaledSphereWord_angularHeatTraceAdjustment hF J hb ht w) y)
    (congrFun (scaledSphereWord_angularHeatTraceAdjustment hF J hb hx w) y)

/-- The homogeneous adjustment of any scaled angular word has uniform
polynomial time decay with the same prefactor as the datum of that word. -/
theorem exists_abs_scaledSphereWord_angularHeatTraceAdjustment_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r b a x A J : ℝ} {F : Space → ℝ},
      0 < r → 0 ≤ a → a ≤ 1 → 1 ≤ b → a ≤ x → 0 ≤ A → ContDiff ℝ ∞ F →
      ∀ w : List (Fin 3 × Fin 3), (∀ z : UnitSphere, |scaledAngularWord J w F (z : Space)| ≤ A) →
      ∀ y : UnitSphere, |scaledSphereWord J w (angularHeatTraceAdjustment r b a F x) y| ≤
        C * b * A * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_angularHeatTraceAdjustment_le j
  refine ⟨C, hC, ?_⟩
  intro r b a x A J F hr ha ha₁ hb hx hA hF w hsize y
  rw [scaledSphereWord_angularHeatTraceAdjustment hF J (zero_lt_one.trans_le hb) hx w]
  exact hbound hr ha ha₁ hb hx hA (contDiff_scaledAngularWord J w hF) hsize y

/-- An angular word of the inhomogeneous inverse has the same uniform decay
estimate as the inverse applied to its source word. -/
theorem exists_abs_scaledSphereWord_angularHeatInverse_le_of_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {r b c a x M J : ℝ},
      0 < J → 0 < r → 1 ≤ b → 0 < c → c ≤ b → 0 ≤ a → a ≤ x →
      ContDiff ℝ ∞ (uncurry f) →
      (∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord J w (f t))) →
      ∀ w : List (Fin 3 × Fin 3),
        (∀ t ≥ a, ∀ z : UnitSphere, |scaledAngularWord J w (f t) (z : Space)| ≤
          M * ((1 + t / c) ^ (j + 2))⁻¹) →
        ∀ y : UnitSphere, |scaledSphereWord J w (angularHeatInverse r b a f x) y| ≤
          C * M * c * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_angularHeatInverse_le_of_time_decay j
  refine ⟨C, hC, ?_⟩
  intro f r b c a x M J hJ hr hb hc hcb ha hx hf hdec w hsize y
  obtain ⟨A, hA, hword⟩ := hdec w
  rw [scaledSphereWord_angularHeatInverse hf hJ ha hb hx hdec w]
  have hs := contDiff_uncurry_scaledAngularWord J w hf
  exact hbound y hr hb hc hcb ha hx hs.continuous
    (fun t => hs.comp (contDiff_const.prodMk contDiff_id)) hA hword hsize

/-- Forcing an angular word on unit time scale gives a uniform inverse
estimate with no time-scale factor. -/
theorem exists_abs_scaledSphereWord_angularHeatInverse_le_of_unit_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {r b a x M J : ℝ},
      0 < J → 0 < r → 1 ≤ b → 0 ≤ a → a ≤ x → ContDiff ℝ ∞ (uncurry f) →
      (∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord J w (f t))) →
      ∀ w : List (Fin 3 × Fin 3),
        (∀ t ≥ a, ∀ z : UnitSphere, |scaledAngularWord J w (f t) (z : Space)| ≤
          M * ((1 + t) ^ (j + 2))⁻¹) →
        ∀ y : UnitSphere, |scaledSphereWord J w (angularHeatInverse r b a f x) y| ≤
          C * M * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_scaledSphereWord_angularHeatInverse_le_of_time_decay j
  refine ⟨C, hC, ?_⟩
  intro f r b a x M J hJ hr hb ha hx hf hdec w hsize y
  simpa only [mul_one] using hbound hJ hr hb zero_lt_one hb ha hx hf hdec w
    (by simpa only [div_one] using hsize) y

end NLW
