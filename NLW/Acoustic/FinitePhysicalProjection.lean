module

public import NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Analysis.InnerProductSpace.Calculus

public section

namespace NLW

noncomputable section

open scoped BigOperators InnerProductSpace

/-- The clock and spatial slots do not depend on the signed height column,
even away from the unit sphere. -/
theorem acousticPhysicalSectionVelocity_snd
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ)
    (speed : ℝ) (shear : Fin 4 → ℝ) (y : Space)
    (d : AcousticPhysicalDirection) :
    (acousticPhysicalSectionVelocity mode ε J Ω speed shear y d).2 =
      ((ε⁻¹ * d.1.2) • Ω,
        (ε⁻¹ * J⁻¹) • (‖y‖ ^ 2 • d.2 - inner ℝ y d.2 • y)) := by
  let L := ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × Space)
  let B : Space →L[ℝ] ((ℝ × ℝ) × Space) :=
    (0 : Space →L[ℝ] (ℝ × ℝ)).prod (ContinuousLinearMap.id ℝ Space)
  let C := acousticPhysicalSignedColumns mode ε speed shear y
  let G := acousticPhysicalSectionGenerators J Ω y
  have hzero : L (C 0 d • G 0) = 0 := by
    change C 0 d • (0 : (ℝ × ℝ) × Space) = 0
    exact smul_zero _
  have hclock : L (C 1 d • G 1) = ((ε⁻¹ * d.1.2) • Ω, 0) := by
    change (ε⁻¹ * d.1.2) • (Ω, (0 : Space)) = _
    exact Prod.ext rfl (smul_zero _)
  have hrot (j : Fin 3) :
      L (C j.succ.succ d • G j.succ.succ) =
        B ((ε⁻¹ * J⁻¹) •
          (inner ℝ (acousticOuterRotationVector y j) d.2 •
            acousticOuterRotationVector y j)) := by
    apply Prod.ext
    · change (ε⁻¹ * inner ℝ (acousticOuterRotationVector y j) d.2) •
          (0 : ℝ × ℝ) = 0
      exact smul_zero _
    · change (ε⁻¹ * inner ℝ (acousticOuterRotationVector y j) d.2) •
          (J⁻¹ • acousticOuterRotationVector y j) =
        (ε⁻¹ * J⁻¹) •
          (inner ℝ (acousticOuterRotationVector y j) d.2 •
            acousticOuterRotationVector y j)
      rw [smul_smul, smul_smul]
      exact congrArg (fun a : ℝ => a • acousticOuterRotationVector y j)
        (mul_right_comm _ _ _)
  change L (acousticPhysicalSectionVelocity mode ε J Ω speed shear y d) = _
  simp only [acousticPhysicalSectionVelocity, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  change L (∑ b, C b d • G b) = _
  rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, hzero,
    show (0 : Fin 4).succ = (1 : Fin 5) from rfl, hclock, zero_add]
  simp only [hrot]
  rw [← map_sum B, ← Finset.smul_sum, acoustic_outer_rotation_resolution]
  exact Prod.ext (add_zero _) (zero_add _)

theorem acousticCapPhysicalDirections_tangent
    (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (i : Fin 4) :
    inner ℝ (y : Space) (acousticCapPhysicalDirections pole (y : Space) i).2 = 0 := by
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) i
  · change inner ℝ (y : Space) (0 : Space) = 0
    exact inner_zero_right (y : Space)
  · change inner ℝ (y : Space) (0 : Space) = 0
    exact inner_zero_right (y : Space)
  · change inner ℝ (y : Space) (acousticCapFrame pole (y : Space) j) = 0
    exact (acousticCapFrame_orthonormal pole y hy).2
      (show (0 : Fin 3) ≠ j.succ from (Fin.succ_ne_zero j).symm)

/-- Differentiate the unnormalized spatial projection with its input vector fixed. -/
theorem fderiv_acousticPhysicalSpatialProjection
    (a : ℝ) (u : Space) (x z : AcousticPhysicalSectionPoint) :
    fderiv ℝ (fun v : AcousticPhysicalSectionPoint =>
      a • (‖v.2.2‖ ^ 2 • u - inner ℝ v.2.2 u • v.2.2)) x z =
      a • ((2 * inner ℝ x.2.2 z.2.2) • u -
        inner ℝ z.2.2 u • x.2.2 - inner ℝ x.2.2 u • z.2.2) := by
  let S : AcousticPhysicalSectionPoint →L[ℝ] Space :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp
      (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × Space))
  let T : AcousticPhysicalSectionPoint →L[ℝ] (Space →L[ℝ] ℝ) :=
    (innerSL ℝ).comp S
  let U : AcousticPhysicalSectionPoint →L[ℝ] ℝ := (innerSL ℝ u).comp S
  have hS := S.hasFDerivAt (x := x)
  have hT := T.hasFDerivAt (x := x)
  have hU := U.hasFDerivAt (x := x)
  have hh : HasFDerivAt
      (fun v : AcousticPhysicalSectionPoint =>
        a • (T v (S v) • u - U v • S v))
      (a • ((((T x).comp S) + T.flip (S x)).smulRight u -
        (U x • S + U.smulRight (S x)))) x :=
    (((hT.clm_apply hS).smul_const u).sub (hU.smul hS)).const_smul a
  have hfun :
      (fun v : AcousticPhysicalSectionPoint =>
        a • (‖v.2.2‖ ^ 2 • u - inner ℝ v.2.2 u • v.2.2)) =
      (fun v : AcousticPhysicalSectionPoint =>
        a • (T v (S v) • u - U v • S v)) := by
    funext v
    change a • (‖v.2.2‖ ^ 2 • u - inner ℝ v.2.2 u • v.2.2) =
      a • (inner ℝ v.2.2 v.2.2 • u - inner ℝ u v.2.2 • v.2.2)
    rw [real_inner_self_eq_norm_sq, real_inner_comm u v.2.2]
  rw [hfun, hh.fderiv]
  change a • ((inner ℝ x.2.2 z.2.2 + inner ℝ z.2.2 x.2.2) • u -
      (inner ℝ u x.2.2 • z.2.2 + inner ℝ u z.2.2 • x.2.2)) = _
  rw [real_inner_comm z.2.2 x.2.2, ← two_mul,
    real_inner_comm u x.2.2, real_inner_comm u z.2.2,
    add_comm (inner ℝ u x.2.2 • z.2.2) (inner ℝ u z.2.2 • x.2.2),
    sub_add_eq_sub_sub]

/-- On the unit sphere, the clock and spatial slots of the two directional
derivatives agree, even for arbitrary height data. -/
theorem acousticPhysicalSectionVelocity_fderiv_snd_symm
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ)
    (speed : AcousticPhysicalSectionPoint → ℝ)
    (shear : AcousticPhysicalSectionPoint → Fin 4 → ℝ)
    (x : AcousticPhysicalSectionPoint) (d e : AcousticPhysicalDirection)
    (hy : ‖x.2.2‖ = 1) (hd : inner ℝ x.2.2 d.2 = 0)
    (he : inner ℝ x.2.2 e.2 = 0) :
    let V (q : AcousticPhysicalDirection) (v : AcousticPhysicalSectionPoint) :=
      acousticPhysicalSectionVelocity mode ε J Ω (speed v) (shear v) v.2.2 q
    fderiv ℝ (fun v => (V e v).2) x (V d x) =
      fderiv ℝ (fun v => (V d v).2) x (V e x) := by
  intro V
  let a : ℝ := ε⁻¹ * J⁻¹
  have hV (q : AcousticPhysicalDirection) (v : AcousticPhysicalSectionPoint) :
      (V q v).2 = ((ε⁻¹ * q.1.2) • Ω,
        a • (‖v.2.2‖ ^ 2 • q.2 - inner ℝ v.2.2 q.2 • v.2.2)) :=
    acousticPhysicalSectionVelocity_snd mode ε J Ω (speed v) (shear v) v.2.2 q
  have htan (q : AcousticPhysicalDirection) (hq : inner ℝ x.2.2 q.2 = 0) :
      (V q x).2.2 = a • q.2 := by
    calc
      (V q x).2.2 = a • (‖x.2.2‖ ^ 2 • q.2 - inner ℝ x.2.2 q.2 • x.2.2) :=
        congrArg Prod.snd (hV q x)
      _ = a • q.2 := by simp [hy, hq]
  have hderiv (q : AcousticPhysicalDirection) (z : AcousticPhysicalSectionPoint) :
      fderiv ℝ (fun v => (V q v).2) x z =
        (0, a • ((2 * inner ℝ x.2.2 z.2.2) • q.2 -
          inner ℝ z.2.2 q.2 • x.2.2 - inner ℝ x.2.2 q.2 • z.2.2)) := by
    let f : AcousticPhysicalSectionPoint → Space := fun v =>
      a • (‖v.2.2‖ ^ 2 • q.2 - inner ℝ v.2.2 q.2 • v.2.2)
    have hf : DifferentiableAt ℝ f x := by
      let S : AcousticPhysicalSectionPoint →L[ℝ] Space :=
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp
          (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × Space))
      let T : AcousticPhysicalSectionPoint →L[ℝ] (Space →L[ℝ] ℝ) :=
        (innerSL ℝ).comp S
      let U : AcousticPhysicalSectionPoint →L[ℝ] ℝ := (innerSL ℝ q.2).comp S
      have hS := S.hasFDerivAt (x := x)
      have hT := T.hasFDerivAt (x := x)
      have hU := U.hasFDerivAt (x := x)
      have hh : HasFDerivAt
          (fun v : AcousticPhysicalSectionPoint =>
            a • (T v (S v) • q.2 - U v • S v))
          (a • ((((T x).comp S) + T.flip (S x)).smulRight q.2 -
            (U x • S + U.smulRight (S x)))) x :=
        (((hT.clm_apply hS).smul_const q.2).sub (hU.smul hS)).const_smul a
      have hfun : f = fun v => a • (T v (S v) • q.2 - U v • S v) := by
        funext v
        change a • (‖v.2.2‖ ^ 2 • q.2 - inner ℝ v.2.2 q.2 • v.2.2) =
          a • (inner ℝ v.2.2 v.2.2 • q.2 - inner ℝ q.2 v.2.2 • v.2.2)
        rw [real_inner_self_eq_norm_sq, real_inner_comm q.2 v.2.2]
      rw [hfun]
      exact hh.differentiableAt
    have hconst : HasFDerivAt
        (fun _ : AcousticPhysicalSectionPoint => (ε⁻¹ * q.1.2) • Ω)
        (0 : AcousticPhysicalSectionPoint →L[ℝ] (ℝ × ℝ)) x :=
      hasFDerivAt_const _ _
    have hh : HasFDerivAt
        (fun v : AcousticPhysicalSectionPoint => ((ε⁻¹ * q.1.2) • Ω, f v))
        ((0 : AcousticPhysicalSectionPoint →L[ℝ] (ℝ × ℝ)).prod
          (fderiv ℝ f x)) x :=
      hconst.prodMk hf.hasFDerivAt
    have hfun : (fun v => (V q v).2) =
        fun v => ((ε⁻¹ * q.1.2) • Ω, f v) := funext (hV q)
    rw [hfun, hh.fderiv]
    exact Prod.ext rfl (fderiv_acousticPhysicalSpatialProjection a q.2 x z)
  simp only [hderiv, htan d hd, htan e he, real_inner_smul_right,
    real_inner_smul_left, hd, he, mul_zero, zero_smul, sub_zero]
  rw [real_inner_comm d.2 e.2]

end

end NLW
