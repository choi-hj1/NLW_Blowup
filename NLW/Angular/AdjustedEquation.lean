module

public import NLW.Angular.AdjustedTrace
public import NLW.Angular.WordBounds

import Mathlib.Tactic.Ring

/-! # The forced intrinsic heat equation for the corrected inverse -/

public section

open Function Set
open scoped ContDiff

namespace NLW

/-- Differentiability at zero on each nontrivial plane-rotation curve. -/
@[expose] def SphereRotationDifferentiable (u : UnitSphere → ℝ) : Prop :=
  ∀ (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere),
    DifferentiableAt ℝ (fun s => u (sphereMap (rotPlane i j hij s) y)) 0

private theorem sphereAngularDerivative_add_of_differentiable {u v : UnitSphere → ℝ}
    (i j : Fin 3) (y : UnitSphere)
    (hu : ∀ hij : i ≠ j, DifferentiableAt ℝ (fun s => u (sphereMap (rotPlane i j hij s) y)) 0)
    (hv : ∀ hij : i ≠ j, DifferentiableAt ℝ (fun s => v (sphereMap (rotPlane i j hij s) y)) 0) :
    sphereAngularDerivative i j (fun z => u z + v z) y =
      sphereAngularDerivative i j u y + sphereAngularDerivative i j v y := by
  by_cases hij : i ≠ j
  · simp only [sphereAngularDerivative, dite_eq_left hij]
    exact deriv_add (hu hij) (hv hij)
  · simp only [sphereAngularDerivative, dite_eq_right hij, add_zero]

/-- Genuine derivatives along the rotation curves give additivity of the
intrinsic rotation derivative. -/
theorem sphereAngularDerivative_add {u v : UnitSphere → ℝ}
    (hu : SphereRotationDifferentiable u) (hv : SphereRotationDifferentiable v)
    (i j : Fin 3) :
    sphereAngularDerivative i j (fun y => u y + v y) =
      fun y => sphereAngularDerivative i j u y + sphereAngularDerivative i j v y :=
  funext fun y => sphereAngularDerivative_add_of_differentiable i j y
    (fun hij => hu i j hij y) (fun hij => hv i j hij y)

/-- The intrinsic Laplacian is additive for functions with two successive
derivatives along each rotation curve. -/
theorem sphereLaplacian_add {u v : UnitSphere → ℝ}
    (hu : SphereRotationDifferentiable u) (hv : SphereRotationDifferentiable v)
    (hdu : ∀ (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere), DifferentiableAt ℝ
      (fun s => sphereAngularDerivative i j u (sphereMap (rotPlane i j hij s) y)) 0)
    (hdv : ∀ (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere), DifferentiableAt ℝ
      (fun s => sphereAngularDerivative i j v (sphereMap (rotPlane i j hij s) y)) 0)
    (y : UnitSphere) :
    sphereLaplacian (fun z => u z + v z) y = sphereLaplacian u y + sphereLaplacian v y := by
  have hsecond (i j : Fin 3) :
      sphereAngularDerivative i j (sphereAngularDerivative i j (fun z => u z + v z)) y =
        sphereAngularDerivative i j (sphereAngularDerivative i j u) y +
        sphereAngularDerivative i j (sphereAngularDerivative i j v) y := by
    rw [sphereAngularDerivative_add hu hv i j]
    exact sphereAngularDerivative_add_of_differentiable i j y
      (fun hij => hdu i j hij y) (fun hij => hdv i j hij y)
  simp only [sphereLaplacian, hsecond, Finset.sum_add_distrib, mul_add]

/-- A scaled angular word distributes over a sum when each proper suffix
applied to each summand has genuine rotation derivatives. -/
theorem scaledSphereWord_add (J : ℝ) (w : List (Fin 3 × Fin 3)) {u v : UnitSphere → ℝ}
    (hu : ∀ s, s <:+ w → s.length < w.length → SphereRotationDifferentiable (scaledSphereWord J s u))
    (hv : ∀ s, s <:+ w → s.length < w.length → SphereRotationDifferentiable (scaledSphereWord J s v)) :
    scaledSphereWord J w (fun z => u z + v z) =
      fun y => scaledSphereWord J w u y + scaledSphereWord J w v y := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    have hu₀ := hu w (List.suffix_cons ij w) (Nat.lt_succ_self _)
    have hv₀ := hv w (List.suffix_cons ij w) (Nat.lt_succ_self _)
    have he := ih
      (fun s hs hlen => hu s (hs.trans (List.suffix_cons ij w)) (Nat.lt_succ_of_lt hlen))
      (fun s hs hlen => hv s (hs.trans (List.suffix_cons ij w)) (Nat.lt_succ_of_lt hlen))
    funext y
    simp only [scaledSphereWord, he, sphereAngularDerivative_add hu₀ hv₀ ij.1 ij.2, mul_add]

/-- The forced heat inverse plus the homogeneous correction for the
initial trace discrepancy. -/
@[expose] noncomputable def angularHeatAdjusted (J D₁ a : ℝ) (f : ℝ → Space → ℝ)
    (F Uₐ : Space → ℝ) (x : ℝ) (y : UnitSphere) : ℝ :=
  angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f x y +
    angularHeatTraceAdjustment (1 / (2 * J)) (D₁ ^ 2) a
      (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z) x y

@[simp] theorem angularHeatAdjusted_at_base (J D₁ a : ℝ) (f : ℝ → Space → ℝ)
    (F Uₐ : Space → ℝ) :
    angularHeatAdjusted J D₁ a f F Uₐ a = angularHeatAdjustedTrace J D₁ a f F Uₐ :=
  rfl

private theorem differentiableAt_angularHeatInverse_rotPlane {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (r : ℝ) {A a b x : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (i j : Fin 3) (hij : i ≠ j) (hdec : HasHeatSourceDecay A a b f)
    (hd : HasHeatSourceDecay A a b (fun t => angularDerivative i j (f t))) (y : UnitSphere) :
    DifferentiableAt ℝ (fun s => angularHeatInverse r b a f x (sphereMap (rotPlane i j hij s) y)) 0 :=
  (hasDerivAt_angularHeatInverse_rotPlane hf i j hij r ha hb hx hA
    (fun t ht z => (hdec t ht z).1) (fun t ht z => (hdec t ht z).2)
    (fun t ht z => (hd t ht z).1) (fun t ht z => (hd t ht z).2) y 0).differentiableAt

/-- The corrected inverse solves the forced heat equation with the intrinsic
Laplacian of its output, including the right derivative at the base time. -/
theorem hasDerivWithinAt_angularHeatAdjusted_eq_sphereLaplacian
    {J D₁ a x A : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hx : a ≤ x)
    (hdec : HasHeatSourceDecay A a (D₁ ^ 2) f)
    (hd : ∀ i j, HasHeatSourceDecay A a (D₁ ^ 2) (fun t => angularDerivative i j (f t)))
    (hdd : ∀ i j, HasHeatSourceDecay A a (D₁ ^ 2)
      (fun t => angularDerivative i j (angularDerivative i j (f t)))) (y : UnitSphere) :
    HasDerivWithinAt (fun t => angularHeatAdjusted J D₁ a f F Uₐ t y)
      (f x (y : Space) + (1 / (2 * J)) ^ 2 * sphereLaplacian
        (angularHeatAdjusted J D₁ a f F Uₐ x) y) (Ici a) x := by
  let G (z : Space) := F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  let r : ℝ := 1 / (2 * J)
  let U := angularHeatInverse r (D₁ ^ 2) a f x
  let V := angularHeatTraceAdjustment r (D₁ ^ 2) a G x
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hbpos := zero_lt_one.trans_le hb
  have hU : SphereRotationDifferentiable U := fun i j hij z =>
    differentiableAt_angularHeatInverse_rotPlane hf r hA ha hb hx i j hij hdec (hd i j) z
  have hV : SphereRotationDifferentiable V := fun i j hij z =>
    (hasDerivAt_angularHeatTraceAdjustment_rotPlane (r := r) hG hbpos hx i j hij z 0).differentiableAt
  have hdu (i j : Fin 3) (hij : i ≠ j) (z : UnitSphere) : DifferentiableAt ℝ
      (fun s => sphereAngularDerivative i j U (sphereMap (rotPlane i j hij s) z)) 0 := by
    dsimp only [U]
    rw [funext (sphereAngularDerivative_angularHeatInverse hf i j r hA ha hb hx hdec (hd i j))]
    exact differentiableAt_angularHeatInverse_rotPlane
      (contDiff_uncurry_angularDerivative hf i j) r hA ha hb hx i j hij (hd i j) (hdd i j) z
  have hdv (i j : Fin 3) (hij : i ≠ j) (z : UnitSphere) : DifferentiableAt ℝ
      (fun s => sphereAngularDerivative i j V (sphereMap (rotPlane i j hij s) z)) 0 := by
    dsimp only [V]
    rw [funext (sphereAngularDerivative_angularHeatTraceAdjustment hG hbpos hx i j)]
    exact (hasDerivAt_angularHeatTraceAdjustment_rotPlane
      (contDiff_angular_derivative hG i j) hbpos hx i j hij z 0).differentiableAt
  have h := (hasDerivWithinAt_angularHeatInverse_eq_sphereLaplacian
    hf r hA ha hb hx hdec hd hdd y).add
      (hasDerivWithinAt_angularHeatTraceAdjustment_eq_sphereLaplacian (r := r) hG hbpos hx y)
  change HasDerivWithinAt (fun t =>
    angularHeatInverse r (D₁ ^ 2) a f t y + angularHeatTraceAdjustment r (D₁ ^ 2) a G t y)
      (f x (y : Space) + r ^ 2 * sphereLaplacian (fun z => U z + V z) y) (Ici a) x
  rw [sphereLaplacian_add hU hV hdu hdv]
  convert h using 1
  ring

/-- Each word of the corrected inverse is the sum of the inverse and the
homogeneous correction applied to the respective datum words. -/
theorem scaledSphereWord_angularHeatAdjusted {J D₁ a x : ℝ}
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a (D₁ ^ 2)
      (fun t => scaledAngularWord J w (f t))) (w : List (Fin 3 × Fin 3)) :
    let r := 1 / (2 * J)
    let b := D₁ ^ 2
    let G := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
    scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ x) = fun y =>
      angularHeatInverse r b a (fun t => scaledAngularWord J w (f t)) x y +
        angularHeatTraceAdjustment r b a (scaledAngularWord J w G) x y := by
  intro r b G
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hbpos := zero_lt_one.trans_le hb
  change scaledSphereWord J w (fun y =>
    angularHeatInverse r b a f x y + angularHeatTraceAdjustment r b a G x y) = _
  rw [scaledSphereWord_add J w]
  · rw [scaledSphereWord_angularHeatInverse hf hJ ha hb hx hdec,
      scaledSphereWord_angularHeatTraceAdjustment hG J hbpos hx]
  · intro s _ _ i j hij y
    exact (hasDerivAt_scaledSphereWord_angularHeatInverse_rotPlane
      hf hJ ha hb hx hdec s i j hij y 0).differentiableAt
  · intro s _ _ i j hij y
    exact (hasDerivAt_scaledSphereWord_angularHeatTraceAdjustment_rotPlane
      hG hJ hbpos hx s i j hij y 0).differentiableAt

/-- On an actual rotation curve the derivative of each adjusted word is
the next scaled word times the radius. -/
theorem hasDerivAt_scaledSphereWord_angularHeatAdjusted_rotPlane {J D₁ a x : ℝ}
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a (D₁ ^ 2)
      (fun t => scaledAngularWord J w (f t)))
    (w : List (Fin 3 × Fin 3)) (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere) (s : ℝ) :
    HasDerivAt (fun z => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ x)
        (sphereMap (rotPlane i j hij z) y))
      (J * scaledSphereWord J ((i, j) :: w) (angularHeatAdjusted J D₁ a f F Uₐ x)
        (sphereMap (rotPlane i j hij s) y)) s := by
  let r := 1 / (2 * J)
  let G := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hbpos := zero_lt_one.trans_le hb
  have h := (hasDerivAt_scaledSphereWord_angularHeatInverse_rotPlane (r := r)
    hf hJ ha hb hx hdec w i j hij y s).add
    (hasDerivAt_scaledSphereWord_angularHeatTraceAdjustment_rotPlane (r := r)
      hG hJ hbpos hx w i j hij y s)
  simp only [Pi.add_def, scaledSphereWord_angularHeatInverse hf hJ ha hb hx hdec,
    scaledSphereWord_angularHeatTraceAdjustment hG J hbpos hx] at h
  simp only [scaledSphereWord_angularHeatAdjusted hf hF hUₐ hJ ha hb hx hdec, mul_add]
  exact h

/-- Each adjusted word has a time derivative on the closed forward half-line,
given by the source word and the two Laplacians applied to the word data. -/
theorem hasDerivWithinAt_scaledSphereWord_angularHeatAdjusted {J D₁ a x : ℝ}
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a (D₁ ^ 2)
      (fun t => scaledAngularWord J w (f t)))
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    let r := 1 / (2 * J)
    let b := D₁ ^ 2
    let G := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
    HasDerivWithinAt (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
      (scaledAngularWord J w (f x) (y : Space) + r ^ 2 *
        (angularHeatInverse r b a (fun t => sphericalLaplaceAt (scaledAngularWord J w (f t))) x y +
          angularHeatTraceAdjustment r b a (sphericalLaplaceAt (scaledAngularWord J w G)) x y))
      (Ici a) x := by
  intro r b G
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hword := contDiff_uncurry_scaledAngularWord J w hf
  have hslice (t : ℝ) : ContDiff ℝ ∞ (scaledAngularWord J w (f t)) :=
    hword.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨A, hA, hw⟩ := hdec w
  have hU := ((angularHeatInverse_solves_on_Ici (r := r)
    hword.continuous hslice hA ha hb (fun t ht z => (hw t ht z).1)
    (fun t ht z => (hw t ht z).2) y).2 x hx).2.2.2
  have hV := angularHeatTraceAdjustment_solves_on_Ici (r := r)
    (contDiff_scaledAngularWord J w hG) (zero_lt_one.trans_le hb) hx y
  rw [mul_add, ← add_assoc]
  have h := hU.add hV
  exact h.congr
    (fun t ht => (congrFun (scaledSphereWord_angularHeatAdjusted hf hF hUₐ hJ ha hb ht hdec w) y))
    (congrFun (scaledSphereWord_angularHeatAdjusted hf hF hUₐ hJ ha hb hx hdec w) y)

end NLW
