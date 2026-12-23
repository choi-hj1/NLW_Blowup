module

public import NLW.Oscillator.Energy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import NLW.Oscillator.Symmetry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Zero-frequency transfer across an oscillator pulse

In the affine free basis, the endpoint coordinates are the intercept and slope.
The translation and scaling modes determine both rows of their transfer matrix.
-/

public section

open Set
open scoped Matrix

namespace NLW

/-- The potential of the linearized oscillator in the dilated time coordinate. -/
@[expose] noncomputable def oscillatorZeroPotential (p : ℕ) (P : ℝ → ℝ)
    (η T : ℝ) : ℝ :=
  (p : ℝ) * P (T / η) ^ (p - 1) / η ^ 2

private theorem oscillator_one_add_alpha_ne_zero {p : ℕ} (hp : 1 < p) :
    1 + oscillatorAlpha p ≠ 0 := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hα : 0 < oscillatorAlpha p := div_pos zero_lt_two (sub_pos.mpr hp')
  exact (add_pos zero_lt_one hα).ne'

private theorem oscillator_dilated_solution {p : ℕ} {P Y Z : ℝ → ℝ} {η : ℝ}
    (hη : η ≠ 0) (hY : ∀ t, HasDerivAt Y (Z t) t)
    (hZ : ∀ t, HasDerivAt Z (-((p : ℝ) * P t ^ (p - 1) * Y t)) t) (T : ℝ) :
    HasDerivAt (fun s => Y (s / η)) (Z (T / η) / η) T ∧
    HasDerivAt (fun s => Z (s / η) / η)
      (-(oscillatorZeroPotential p P η T * Y (T / η))) T := by
  have hinner : HasDerivAt (fun s : ℝ => s / η) (1 / η) T :=
    (hasDerivAt_id' T).div_const η
  constructor
  · have h := (hY (T / η)).comp T hinner
    change HasDerivAt (fun s => Y (s / η)) _ T at h
    rw [mul_one_div] at h
    exact h
  · have h := ((hZ (T / η)).comp T hinner).div_const η
    change HasDerivAt (fun s => Z (s / η) / η) _ T at h
    convert h using 1
    unfold oscillatorZeroPotential
    field_simp [hη]

/-- The Wronskian of two solutions of the same scalar Hill equation agrees at the
ends of a closed interval. -/
theorem wronskian_eq_of_hasDerivAt_on_Icc {q X V Y Z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hV : ∀ t ∈ Icc a b, HasDerivAt V (-(q t * X t)) t)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Z t) t)
    (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (-(q t * Y t)) t) :
    X b * Z b - V b * Y b = X a * Z a - V a * Y a := by
  let W := fun t => X t * Z t - V t * Y t
  have hW (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt W 0 t := by
    convert ((hX t ht).mul (hZ t ht)).sub ((hV t ht).mul (hY t ht)) using 1
    ring
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope W hab
    (fun t ht => (hW t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hW t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(hW t (Ioo_subset_Icc_self ht)).deriv] at hslope
  have hdiff := (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hslope.symm
  exact sub_eq_zero.mp (hdiff.trans (zero_mul _))

variable {p : ℕ} {P v X V : ℝ → ℝ} {η : ℝ}

/-- At the two zeros of the normalized profile, the transfer in affine
coordinates negates the slope and adds a shear to the negated intercept. -/
theorem oscillator_zero_transfer_coordinates (hp : 1 < p) (hη : 0 < η)
    (hP : ∀ θ, HasDerivAt P (v θ) θ) (hv : ∀ θ, HasDerivAt v (-(P θ ^ p)) θ)
    (hPleft : P (-(Real.pi / 2)) = 0) (hPright : P (Real.pi / 2) = 0)
    (hvleft : v (-(Real.pi / 2)) = -v (Real.pi / 2)) (hvright : v (Real.pi / 2) ≠ 0)
    (hX : ∀ T ∈ Icc (-(Real.pi * η / 2)) (Real.pi * η / 2), HasDerivAt X (V T) T)
    (hV : ∀ T ∈ Icc (-(Real.pi * η / 2)) (Real.pi * η / 2),
      HasDerivAt V (-(oscillatorZeroPotential p P η T * X T)) T) :
    let L := Real.pi * η / 2
    X L - L * V L =
      -(X (-L) - (-L) * V (-L)) +
        Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p) * V (-L) ∧
    V L = -V (-L) := by
  let L := Real.pi * η / 2
  change X L - L * V L = _ ∧ V L = -V (-L)
  have hL : 0 < L := div_pos (mul_pos Real.pi_pos hη) zero_lt_two
  have hinterval : -L < L := (neg_lt_zero.mpr hL).trans hL
  have hright : L / η = Real.pi / 2 := by dsimp [L]; field_simp [hη.ne']
  have hleft : -L / η = -(Real.pi / 2) := by rw [neg_div, hright]
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hU := oscillator_dilated_solution (p := p) (P := P) hη.ne' hv
    (fun θ => hasDerivAt_oscillator_translation_velocity (p := p) (hP θ))
  have hS := oscillator_dilated_solution (p := p) (P := P) hη.ne'
    (fun θ => hasDerivAt_oscillatorScalingMode (hP θ) (hv θ))
    (fun θ => hasDerivAt_oscillator_scaling_velocity hp (hP θ) (hv θ))
  have hWU := wronskian_eq_of_hasDerivAt_on_Icc hinterval hX hV
    (fun T _ => (hU T).1) (fun T _ => (hU T).2)
  have hWS := wronskian_eq_of_hasDerivAt_on_Icc hinterval hX hV
    (fun T _ => (hS T).1) (fun T _ => (hS T).2)
  simp only [hleft, hright, hPleft, hPright, hvleft, zero_pow hp₀, neg_zero, zero_div,
    mul_zero, zero_sub] at hWU
  have hslope : V L = -V (-L) := by
    apply mul_right_cancel₀ hvright
    linear_combination -hWU
  simp only [hleft, hright, oscillatorScalingMode, hPleft, hPright, hvleft, zero_pow hp₀,
    mul_zero, zero_add, sub_zero, neg_mul, mul_neg, neg_neg, hslope] at hWS
  have hsum : (1 + oscillatorAlpha p) * (X L + X (-L)) =
      -(Real.pi * η) * V (-L) := by
    apply mul_right_cancel₀ hvright
    linear_combination (norm := skip) η * hWS
    field_simp [hη.ne']
    ring
  refine ⟨?_, hslope⟩
  rw [hslope]
  have hα := oscillator_one_add_alpha_ne_zero hp
  apply mul_right_cancel₀ hα
  rw [add_mul, mul_right_comm (_ / _) (V (-L)), div_mul_cancel₀ _ hα]
  dsimp only [L] at hsum ⊢
  linear_combination hsum

/-- The zero-frequency transfer has diagonal entries −1, lower left entry zero,
and upper right entry πηα/(1 + α). -/
theorem oscillator_zero_transfer (hp : 1 < p) (hη : 0 < η)
    (hP : ∀ θ, HasDerivAt P (v θ) θ) (hv : ∀ θ, HasDerivAt v (-(P θ ^ p)) θ)
    (hPleft : P (-(Real.pi / 2)) = 0) (hPright : P (Real.pi / 2) = 0)
    (hvleft : v (-(Real.pi / 2)) = -v (Real.pi / 2)) (hvright : v (Real.pi / 2) ≠ 0)
    (hX : ∀ T ∈ Icc (-(Real.pi * η / 2)) (Real.pi * η / 2), HasDerivAt X (V T) T)
    (hV : ∀ T ∈ Icc (-(Real.pi * η / 2)) (Real.pi * η / 2),
      HasDerivAt V (-(oscillatorZeroPotential p P η T * X T)) T) :
    let L := Real.pi * η / 2
    ![X L - L * V L, V L] =
      !![-1, Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p); 0, -1] *ᵥ
        ![X (-L) - (-L) * V (-L), V (-L)] := by
  obtain ⟨hintercept, hslope⟩ :=
    oscillator_zero_transfer_coordinates hp hη hP hv hPleft hPright hvleft hvright hX hV
  dsimp only
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hintercept
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hslope

/-- Every incoming intercept and slope is realized by a linear combination of
the translation and scaling modes of the dilated oscillator. -/
theorem exists_oscillator_zero_solution (hp : 1 < p) (hη : 0 < η)
    (hP : ∀ θ, HasDerivAt P (v θ) θ) (hv : ∀ θ, HasDerivAt v (-(P θ ^ p)) θ)
    (hPleft : P (-(Real.pi / 2)) = 0) (hvleft : v (-(Real.pi / 2)) ≠ 0)
    (a b : ℝ) :
    let L := Real.pi * η / 2
    ∃ X V : ℝ → ℝ,
      (∀ T, HasDerivAt X (V T) T) ∧
      (∀ T, HasDerivAt V (-(oscillatorZeroPotential p P η T * X T)) T) ∧
      X (-L) - (-L) * V (-L) = a ∧ V (-L) = b := by
  let L := Real.pi * η / 2
  let U := fun T => v (T / η)
  let U' := fun T => -(P (T / η) ^ p) / η
  let S := fun T => oscillatorScalingMode p P v (T / η)
  let S' := fun T => ((1 + oscillatorAlpha p) * v (T / η) - (T / η) * P (T / η) ^ p) / η
  have hU := oscillator_dilated_solution (p := p) (P := P) hη.ne' hv
    (fun θ => hasDerivAt_oscillator_translation_velocity (p := p) (hP θ))
  have hS := oscillator_dilated_solution (p := p) (P := P) hη.ne'
    (fun θ => hasDerivAt_oscillatorScalingMode (hP θ) (hv θ))
    (fun θ => hasDerivAt_oscillator_scaling_velocity hp (hP θ) (hv θ))
  have hleft : -L / η = -(Real.pi / 2) := by dsimp only [L]; field_simp [hη.ne']
  have hU₀ : U (-L) ≠ 0 := by simpa only [U, hleft] using hvleft
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hU'₀ : U' (-L) = 0 := by simp only [U', hleft, hPleft, zero_pow hp₀, neg_zero, zero_div]
  have hS'₀ : S' (-L) ≠ 0 := by
    simp only [S', hleft, hPleft, zero_pow hp₀, mul_zero, sub_zero]
    exact div_ne_zero (mul_ne_zero (oscillator_one_add_alpha_ne_zero hp) hvleft) hη.ne'
  let d := b / S' (-L)
  let c := (a + (-L) * b - d * S (-L)) / U (-L)
  have hV₀ : c * U' (-L) + d * S' (-L) = b := by
    rw [hU'₀, mul_zero, zero_add]
    exact div_mul_cancel₀ _ hS'₀
  refine ⟨fun T => c * U T + d * S T, fun T => c * U' T + d * S' T, ?_, ?_, ?_, hV₀⟩
  · intro T
    exact ((hU T).1.const_mul c).add ((hS T).1.const_mul d)
  · intro T
    convert ((hU T).2.const_mul c).add ((hS T).2.const_mul d) using 1
    change -(oscillatorZeroPotential p P η T * (c * U T + d * S T)) =
      c * -(oscillatorZeroPotential p P η T * U T) + d * -(oscillatorZeroPotential p P η T * S T)
    ring
  · change c * U (-L) + d * S (-L) - (-L) * (c * U' (-L) + d * S' (-L)) = a
    rw [hV₀, show c * U (-L) = a + (-L) * b - d * S (-L) from div_mul_cancel₀ _ hU₀]
    ring

/-- For a profile with zero velocity at its center, reflection gives the left
endpoint zero and reversal of velocity from the right endpoint zero. -/
theorem oscillator_zero_transfer_endpoints_of_centered (hodd : Odd p)
    (hP : ∀ θ, HasDerivAt P (v θ) θ) (hv : ∀ θ, HasDerivAt v (-(P θ ^ p)) θ)
    (hv₀ : v 0 = 0) (hPright : P (Real.pi / 2) = 0) :
    P (-(Real.pi / 2)) = 0 ∧ v (-(Real.pi / 2)) = -v (Real.pi / 2) := by
  refine ⟨((oscillator_even hP hv hv₀) (Real.pi / 2)).trans hPright, ?_⟩
  have hanti := antiperiodic_of_hasDerivAt hP (oscillator_antiperiodic hP hv hodd hv₀ hPright)
    (-(Real.pi / 2))
  rw [show -(Real.pi / 2) + 2 * (Real.pi / 2) = Real.pi / 2 by ring] at hanti
  rw [hanti, neg_neg]

end NLW
