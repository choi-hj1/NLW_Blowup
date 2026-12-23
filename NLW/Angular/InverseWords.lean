module

public import NLW.Angular.InverseEquation
public import NLW.Angular.LowWords
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaled angular words for intrinsic spherical functions -/

public section

open Function MeasureTheory
open scoped ContDiff

namespace NLW

/-- A word in the intrinsic rotation derivatives, each divided by the
sphere radius. The head of the list acts last. -/
@[expose] noncomputable def scaledSphereWord (J : ℝ) :
    List (Fin 3 × Fin 3) → (UnitSphere → ℝ) → UnitSphere → ℝ
  | [], u => u
  | ij :: w, u => fun y => J⁻¹ * sphereAngularDerivative ij.1 ij.2 (scaledSphereWord J w u) y

/-- A scaled intrinsic word agrees with the corresponding ambient word on
the restriction of a smooth function. -/
theorem scaledSphereWord_restrict (J : ℝ) (w : List (Fin 3 × Fin 3)) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    scaledSphereWord J w (fun y => f (y : Space)) =
      fun y : UnitSphere => scaledAngularWord J w f (y : Space) := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    funext y
    simp only [scaledSphereWord, scaledAngularWord, ih,
      sphereAngularDerivative_restrict (contDiff_scaledAngularWord J w hf)]

/-- Intrinsic rotation differentiation commutes with constant scalar multiplication. -/
theorem sphereAngularDerivative_const_mul (i j : Fin 3) (c : ℝ) (u : UnitSphere → ℝ) :
    sphereAngularDerivative i j (fun y => c * u y) =
      fun y => c * sphereAngularDerivative i j u y := by
  funext y
  by_cases hij : i ≠ j
  · simp only [sphereAngularDerivative, dite_eq_left hij, deriv_const_mul_field]
  · simp only [sphereAngularDerivative, dite_eq_right hij, mul_zero]

/-- An intrinsic angular word commutes with constant scalar multiplication. -/
theorem scaledSphereWord_const_mul (J : ℝ) (w : List (Fin 3 × Fin 3)) (c : ℝ)
    (u : UnitSphere → ℝ) :
    scaledSphereWord J w (fun y => c * u y) = fun y => c * scaledSphereWord J w u y := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    funext y
    simp only [scaledSphereWord, ih, sphereAngularDerivative_const_mul]
    ring

/-- Applying a scaled ambient word to the spatial slices preserves joint smoothness. -/
theorem contDiff_uncurry_scaledAngularWord (J : ℝ) (w : List (Fin 3 × Fin 3))
    {f : ℝ → Space → ℝ} (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (uncurry (fun t => scaledAngularWord J w (f t))) := by
  induction w with
  | nil => exact hf
  | cons ij w ih =>
    exact contDiff_const.mul (contDiff_uncurry_angularDerivative ih ij.1 ij.2)

private theorem heatSourceMode_const_mul {f : ℝ → Space → ℝ} (c : ℝ)
    (y : UnitSphere) (l : ℕ) (t : ℝ) :
    heatSourceMode (fun s z => c * f s z) y l t = c * heatSourceMode f y l t := by
  simp only [heatSourceMode, zonalIntegral, mul_left_comm _ c, integral_const_mul]

/-- Constant multiplication of the forcing factors out of the spherical heat inverse. -/
theorem angularHeatInverse_const_mul (r b a c : ℝ) (f : ℝ → Space → ℝ) (x : ℝ)
    (y : UnitSphere) :
    angularHeatInverse r b a (fun t z => c * f t z) x y = c * angularHeatInverse r b a f x y := by
  simp only [angularHeatInverse, funext (heatSourceMode_const_mul c y _),
    heatModeInverse_const_mul, tsum_mul_left]

private theorem iterate_sphericalLaplaceAt_const_mul (n : ℕ) (c : ℝ) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    (sphericalLaplaceAt^[n]) (fun x => c * f x) = fun x => c * (sphericalLaplaceAt^[n]) f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact funext fun _ => sphericalLaplaceAt_const_mul c
      (((contDiff_iterate_sphericalLaplaceAt hf n).of_le (by simp)).contDiffAt)

/-- Scaling the forcing scales its decay bound by the absolute scalar value. -/
theorem HasHeatSourceDecay.const_mul {f : ℝ → Space → ℝ} {A a b : ℝ}
    (h : HasHeatSourceDecay A a b f) (hf : ∀ t, ContDiff ℝ ∞ (f t)) (c : ℝ) :
    HasHeatSourceDecay (|c| * A) a b (fun t x => c * f t x) := by
  unfold HasHeatSourceDecay at h ⊢
  intro t ht y
  have hmul {u : ℝ} (hu : |u| ≤ A * ((1 + t / b) ^ 2)⁻¹) :
      |c * u| ≤ (|c| * A) * ((1 + t / b) ^ 2)⁻¹ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [iterate_sphericalLaplaceAt_const_mul 6 c (hf t)]
  exact ⟨hmul (h t ht y).1, hmul (h t ht y).2⟩

private theorem HasHeatSourceDecay.mono_bound {f : ℝ → Space → ℝ} {A B a b : ℝ}
    (h : HasHeatSourceDecay A a b f) (hAB : A ≤ B) : HasHeatSourceDecay B a b f := by
  unfold HasHeatSourceDecay at h ⊢
  intro t ht y
  have h' := mul_le_mul_of_nonneg_right hAB (by positivity : 0 ≤ ((1 + t / b) ^ 2)⁻¹)
  exact ⟨(h t ht y).1.trans h', (h t ht y).2.trans h'⟩

private theorem scaledAngularWord_cons_unscale {J : ℝ} (hJ : 0 < J) (f : ℝ → Space → ℝ)
    (w : List (Fin 3 × Fin 3)) (i j : Fin 3) :
    (fun t z => J * scaledAngularWord J ((i, j) :: w) (f t) z) =
      fun t => angularDerivative i j (scaledAngularWord J w (f t)) := by
  funext t z
  simp only [scaledAngularWord, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]

private theorem exists_decay_ordinary_angularDerivative {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) {J a b : ℝ} (hJ : 0 < J)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord J w (f t)))
    (w : List (Fin 3 × Fin 3)) (i j : Fin 3) :
    ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord J w (f t)) ∧
      HasHeatSourceDecay A a b (fun t => angularDerivative i j (scaledAngularWord J w (f t))) := by
  obtain ⟨A, hA, hw⟩ := hdec w
  obtain ⟨B, _, hc⟩ := hdec ((i, j) :: w)
  have hsmooth (t : ℝ) : ContDiff ℝ ∞ (scaledAngularWord J ((i, j) :: w) (f t)) :=
    (contDiff_uncurry_scaledAngularWord J ((i, j) :: w) hf).comp (contDiff_const.prodMk contDiff_id)
  have hc' := hc.const_mul hsmooth J
  rw [scaledAngularWord_cons_unscale hJ f w i j] at hc'
  exact ⟨max A (|J| * B), hA.trans (le_max_left _ _),
    hw.mono_bound (le_max_left _ _), hc'.mono_bound (le_max_right _ _)⟩

/-- Every scaled intrinsic derivative of the spherical heat inverse equals
the heat inverse of the corresponding scaled ambient derivative of the source. -/
theorem scaledSphereWord_angularHeatInverse {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) {J r b a x : ℝ}
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord J w (f t)))
    (w : List (Fin 3 × Fin 3)) :
    scaledSphereWord J w (angularHeatInverse r b a f x) =
      angularHeatInverse r b a (fun t => scaledAngularWord J w (f t)) x := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    obtain ⟨A, hA, hw, hd⟩ := exists_decay_ordinary_angularDerivative hf hJ hdec w ij.1 ij.2
    funext y
    simp only [scaledSphereWord, ih, sphereAngularDerivative_angularHeatInverse
      (contDiff_uncurry_scaledAngularWord J w hf) ij.1 ij.2 r hA ha hb hx hw hd y]
    rw [← angularHeatInverse_const_mul]
    rfl

/-- Along each nontrivial rotation curve, a word of the inverse has a genuine
derivative given by the next scaled word times the radius. -/
theorem hasDerivAt_scaledSphereWord_angularHeatInverse_rotPlane {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) {J r b a x : ℝ}
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord J w (f t)))
    (w : List (Fin 3 × Fin 3)) (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere) (s : ℝ) :
    HasDerivAt (fun z => scaledSphereWord J w (angularHeatInverse r b a f x)
        (sphereMap (rotPlane i j hij z) y))
      (J * scaledSphereWord J ((i, j) :: w) (angularHeatInverse r b a f x)
        (sphereMap (rotPlane i j hij s) y)) s := by
  rw [scaledSphereWord_angularHeatInverse hf hJ ha hb hx hdec w,
    scaledSphereWord_angularHeatInverse hf hJ ha hb hx hdec ((i, j) :: w)]
  rw [← angularHeatInverse_const_mul, scaledAngularWord_cons_unscale hJ f w i j]
  obtain ⟨A, hA, hw, hd⟩ := exists_decay_ordinary_angularDerivative hf hJ hdec w i j
  unfold HasHeatSourceDecay at hw hd
  exact hasDerivAt_angularHeatInverse_rotPlane (contDiff_uncurry_scaledAngularWord J w hf)
    i j hij r ha hb hx hA (fun t ht y => (hw t ht y).1) (fun t ht y => (hw t ht y).2)
    (fun t ht y => (hd t ht y).1) (fun t ht y => (hd t ht y).2) y s

end NLW
