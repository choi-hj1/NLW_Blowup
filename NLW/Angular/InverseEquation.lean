module

public import NLW.Angular.InverseRotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The intrinsic spherical Laplacian of the heat inverse -/

public section

open Function MeasureTheory Set
open scoped BigOperators ContDiff

namespace NLW

/-- The rotation derivative of a function defined intrinsically on the sphere.
The generator for a repeated coordinate is zero. -/
@[expose] noncomputable def sphereAngularDerivative (i j : Fin 3) (u : UnitSphere → ℝ)
    (y : UnitSphere) : ℝ :=
  if hij : i ≠ j then deriv (fun s => u (sphereMap (rotPlane i j hij s) y)) 0 else 0

/-- The spherical Laplacian defined by the ordered squares of the plane rotations. -/
@[expose] noncomputable def sphereLaplacian (u : UnitSphere → ℝ) (y : UnitSphere) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
    sphereAngularDerivative i j (sphereAngularDerivative i j u) y

private theorem sphereMap_rotPlane_zero (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere) :
    sphereMap (rotPlane i j hij 0) y = y :=
  Subtype.ext (rot_plane_zero_apply i j hij (y : Space))

/-- Along a rotation, the restriction of a smooth ambient function has the
derivative given by the ambient infinitesimal generator. -/
theorem hasDerivAt_restrict_rotPlane {u : Space → ℝ} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere) (s : ℝ) :
    HasDerivAt (fun t => u (sphereMap (rotPlane i j hij t) y : Space))
      (angularDerivative i j u (sphereMap (rotPlane i j hij s) y : Space)) s :=
  ((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
    (hasDerivAt_rot_plane i j hij s (y : Space))

/-- The intrinsic rotation derivative agrees with the ambient rotation
derivative for restrictions of smooth functions. -/
theorem sphereAngularDerivative_restrict {u : Space → ℝ} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) (y : UnitSphere) :
    sphereAngularDerivative i j (fun z => u (z : Space)) y = angularDerivative i j u (y : Space) := by
  by_cases hij : i = j
  · subst j
    simp only [sphereAngularDerivative, ne_eq, not_true_eq_false, dite_false,
      angularDerivative, sub_self, map_zero]
  · rw [sphereAngularDerivative, dite_eq_left hij]
    simpa only [sphereMap_rotPlane_zero] using (hasDerivAt_restrict_rotPlane hu i j hij y 0).deriv

/-- For a smooth ambient extension, the intrinsic Laplacian is the restriction
of the ambient formula for the spherical Laplacian. -/
theorem sphereLaplacian_restrict {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) (y : UnitSphere) :
    sphereLaplacian (fun z => u (z : Space)) y = sphericalLaplaceAt u (y : Space) := by
  have hpair (i j : Fin 3) :
      sphereAngularDerivative i j (sphereAngularDerivative i j (fun z => u (z : Space))) y =
        angularDerivative i j (angularDerivative i j u) (y : Space) := by
    rw [funext (sphereAngularDerivative_restrict hu i j)]
    exact sphereAngularDerivative_restrict (contDiff_angular_derivative hu i j) i j y
  simp only [sphereLaplacian, hpair, ← two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hu
    (mem_sphere_zero_iff_norm.mp y.property)]
  ring

/-- The time decay needed for differentiating the heat inverse. It controls
both the source values and their sixth spherical Laplacian power. -/
@[expose] def HasHeatSourceDecay (A a b : ℝ) (f : ℝ → Space → ℝ) : Prop :=
  ∀ t, a ≤ t → ∀ y : UnitSphere,
    |f t (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹ ∧
      |(sphericalLaplaceAt^[6]) (f t) (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹

/-- The intrinsic first rotation derivative of the heat inverse is
the heat inverse of the ambient rotation derivative of its source. -/
theorem sphereAngularDerivative_angularHeatInverse {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i j : Fin 3) (r : ℝ) {A a b x : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : HasHeatSourceDecay A a b f)
    (hd : HasHeatSourceDecay A a b (fun t => angularDerivative i j (f t))) (y : UnitSphere) :
    sphereAngularDerivative i j (angularHeatInverse r b a f x) y =
      angularHeatInverse r b a (fun t => angularDerivative i j (f t)) x y := by
  by_cases hij : i = j
  · subst j
    simp only [sphereAngularDerivative, ne_eq, not_true_eq_false, dite_false, angularDerivative,
      sub_self, map_zero, angularHeatInverse, heatSourceMode, zonalIntegral, mul_zero,
      integral_zero, heatModeInverse, intervalIntegral.integral_zero, tsum_zero]
  · rw [sphereAngularDerivative, dite_eq_left hij]
    have h := hasDerivAt_angularHeatInverse_rotPlane hf i j hij r ha hb hx hA
      (fun t ht y => (hdec t ht y).1) (fun t ht y => (hdec t ht y).2)
      (fun t ht y => (hd t ht y).1) (fun t ht y => (hd t ht y).2) y 0
    simpa only [sphereMap_rotPlane_zero] using h.deriv

private theorem heatModeInverse_fintype_sum {ι : Type*} [Fintype ι] {μ b a x : ℝ}
    {g : ι → ℝ → ℝ} (hg : ∀ i, Continuous (g i)) (hgi : ∀ i, IntegrableOn (g i) (Ioi a)) :
    heatModeInverse μ b a (fun t => ∑ i, g i t) x = ∑ i, heatModeInverse μ b a (g i) x := by
  simp only [heatModeInverse, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => intervalIntegrable_heat_mode_source (hg i)),
    integral_finsetSum _ (fun i _ => integrableOn_heat_mode_cutoff_source (hg i) (hgi i)),
    ← Finset.sum_sub_distrib, Finset.mul_sum]

private theorem sum_heatSourceMode_second_rotation {f : ℝ → Space → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ (f t)) (y : UnitSphere) (l : ℕ) :
    (∑ p : Fin 3 × Fin 3, heatSourceMode
      (fun s => angularDerivative p.1 p.2 (angularDerivative p.1 p.2 (f s))) y l t) =
      2 * heatSourceMode (fun s => sphericalLaplaceAt (f s)) y l t := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let k (w : UnitSphere) := legendre l (inner ℝ (y : Space) (w : Space))
  let g (p : Fin 3 × Fin 3) (w : UnitSphere) :=
    angularDerivative p.1 p.2 (angularDerivative p.1 p.2 (f t)) (w : Space)
  have hk : Continuous k := (contDiff_legendre l).continuous.comp
    ((innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal)
  have hg (p : Fin 3 × Fin 3) : Continuous (g p) :=
    (contDiff_angular_derivative (contDiff_angular_derivative hf p.1 p.2) p.1 p.2).continuous.comp
      continuous_subtypeVal
  have hint (p : Fin 3 × Fin 3) : Integrable (fun w => k w * g p w) sphereProb :=
    (hk.mul (hg p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∑ p : Fin 3 × Fin 3, (2 * (l : ℝ) + 1) * ∫ w, k w * g p w ∂sphereProb) =
    2 * ((2 * (l : ℝ) + 1) * ∫ w : UnitSphere, k w * sphericalLaplaceAt (f t) (w : Space) ∂sphereProb)
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun p _ => hint p),
    mul_left_comm (2 : ℝ), ← integral_const_mul (2 : ℝ)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  change (∑ p, k w * g p w) = 2 * (k w * sphericalLaplaceAt (f t) (w : Space))
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  change k w * (∑ i : Fin 3, ∑ j : Fin 3, angularDerivative i j (angularDerivative i j (f t))
    (w : Space)) = _
  rw [← two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hf hw]
  ring

/-- The intrinsic second derivative has the actual rotation-curve derivative
of the first intrinsic derivative as its value. -/
theorem hasDerivAt_sphereAngularDerivative_angularHeatInverse_rotPlane {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i j : Fin 3) (hij : i ≠ j) (r : ℝ) {A a b x : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : HasHeatSourceDecay A a b f)
    (hd : HasHeatSourceDecay A a b (fun t => angularDerivative i j (f t)))
    (hdd : HasHeatSourceDecay A a b (fun t => angularDerivative i j (angularDerivative i j (f t))))
    (y : UnitSphere) (s : ℝ) :
    HasDerivAt
      (fun z => sphereAngularDerivative i j (angularHeatInverse r b a f x)
        (sphereMap (rotPlane i j hij z) y))
      (angularHeatInverse r b a (fun t => angularDerivative i j (angularDerivative i j (f t))) x
        (sphereMap (rotPlane i j hij s) y)) s := by
  rw [funext (sphereAngularDerivative_angularHeatInverse hf i j r hA ha hb hx hdec hd)]
  exact hasDerivAt_angularHeatInverse_rotPlane
    (contDiff_uncurry_angularDerivative hf i j) i j hij r ha hb hx hA
    (fun t ht y => (hd t ht y).1) (fun t ht y => (hd t ht y).2)
    (fun t ht y => (hdd t ht y).1) (fun t ht y => (hdd t ht y).2) y s

/-- The intrinsic Laplacian of the heat inverse is the heat inverse of the
spherical Laplacian of the forcing. -/
theorem sphereLaplacian_angularHeatInverse {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (r : ℝ) {A a b x : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : HasHeatSourceDecay A a b f)
    (hd : ∀ i j, HasHeatSourceDecay A a b (fun t => angularDerivative i j (f t)))
    (hdd : ∀ i j, HasHeatSourceDecay A a b
      (fun t => angularDerivative i j (angularDerivative i j (f t)))) (y : UnitSphere) :
    sphereLaplacian (angularHeatInverse r b a f x) y =
      angularHeatInverse r b a (fun t => sphericalLaplaceAt (f t)) x y := by
  let g (p : Fin 3 × Fin 3) (t : ℝ) := angularDerivative p.1 p.2 (angularDerivative p.1 p.2 (f t))
  let v (p : Fin 3 × Fin 3) (l : ℕ) := heatModeInverse (zonalEigen r l) b a (heatSourceMode (g p) y l) x
  have hsecond (i j : Fin 3) :
      sphereAngularDerivative i j (sphereAngularDerivative i j (angularHeatInverse r b a f x)) y =
        angularHeatInverse r b a (g (i, j)) x y := by
    rw [funext (sphereAngularDerivative_angularHeatInverse hf i j r hA ha hb hx hdec (hd i j))]
    exact sphereAngularDerivative_angularHeatInverse (contDiff_uncurry_angularDerivative hf i j)
      i j r hA ha hb hx (hd i j) (hdd i j) y
  have hg (p : Fin 3 × Fin 3) : ContDiff ℝ ∞ (uncurry (g p)) :=
    contDiff_uncurry_angularDerivative (contDiff_uncurry_angularDerivative hf p.1 p.2) p.1 p.2
  have hslice {u : ℝ → Space → ℝ} (hu : ContDiff ℝ ∞ (uncurry u)) (t : ℝ) :
      ContDiff ℝ ∞ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hmode (p : Fin 3 × Fin 3) :=
    angularHeatInverse_solves_on_Ici (r := r) (hg p).continuous (hslice (hg p)) hA ha hb
      (fun t ht y => (hdd p.1 p.2 t ht y).1) (fun t ht y => (hdd p.1 p.2 t ht y).2) y
  have hsum (p : Fin 3 × Fin 3) : Summable (v p) := ((hmode p).2 x hx).2.1
  have hpoint (l : ℕ) : (∑ p, v p l) = 2 *
      heatModeInverse (zonalEigen r l) b a (heatSourceMode (fun t => sphericalLaplaceAt (f t)) y l) x := by
    have hsumg : (fun t => ∑ p, heatSourceMode (g p) y l t) =
        fun t => 2 * heatSourceMode (fun t => sphericalLaplaceAt (f t)) y l t :=
      funext (fun t => sum_heatSourceMode_second_rotation (hslice hf t) y l)
    change (∑ p, heatModeInverse (zonalEigen r l) b a (heatSourceMode (g p) y l) x) = _
    rw [← heatModeInverse_fintype_sum (fun p => continuous_heatSourceMode (hg p).continuous y l)
      (fun p => (hmode p).1 l), hsumg, heatModeInverse_const_mul]
  have htotal : (∑ p, ∑' l, v p l) =
      2 * angularHeatInverse r b a (fun t => sphericalLaplaceAt (f t)) x y := by
    rw [← Summable.tsum_finsetSum (fun p _ => hsum p)]
    change (∑' l, ∑ p, v p l) = _
    simp only [hpoint, tsum_mul_left, angularHeatInverse]
  calc
    _ = (1 / 2 : ℝ) * (∑ p, ∑' l, v p l) := by
      simp only [sphereLaplacian, hsecond, Fintype.sum_prod_type, angularHeatInverse, v]
    _ = _ := by rw [htotal]; ring

/-- The heat inverse solves the forced equation with its actual intrinsic
spherical Laplacian, including the right derivative at the base time. -/
theorem hasDerivWithinAt_angularHeatInverse_eq_sphereLaplacian {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (r : ℝ) {A a b x : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : HasHeatSourceDecay A a b f)
    (hd : ∀ i j, HasHeatSourceDecay A a b (fun t => angularDerivative i j (f t)))
    (hdd : ∀ i j, HasHeatSourceDecay A a b
      (fun t => angularDerivative i j (angularDerivative i j (f t)))) (y : UnitSphere) :
    HasDerivWithinAt (fun t => angularHeatInverse r b a f t y)
      (f x (y : Space) + r ^ 2 * sphereLaplacian (angularHeatInverse r b a f x) y) (Ici a) x := by
  have hslice (t : ℝ) : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  rw [sphereLaplacian_angularHeatInverse hf r hA ha hb hx hdec hd hdd y]
  exact ((angularHeatInverse_solves_on_Ici hf.continuous hslice hA ha hb
    (fun t ht y => (hdec t ht y).1) (fun t ht y => (hdec t ht y).2) y).2 x hx).2.2.2

end NLW
