module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Ring

/-!
# Inversion of the cosine characteristic map

The lift `θ ↦ θ + t cos θ` of the angular characteristic map is invertible for
`|t| < 1`. Its inverse is jointly smooth in the coefficient and the target angle.
-/

public section

open scoped ContDiff Topology

namespace NLW

private theorem abs_mul_le_abs_of_abs_le_one {a b : ℝ} (hb : |b| ≤ 1) :
    |a * b| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a) hb

private theorem characteristic_surjective (t : ℝ) :
    Function.Surjective (fun θ : ℝ => θ + t * Real.cos θ) := by
  intro z
  have hcont : Continuous (fun θ : ℝ => θ + t * Real.cos θ) :=
    continuous_id.add (continuous_const.mul Real.continuous_cos)
  have hab : z - |t| ≤ z + |t| := by linarith [abs_nonneg t]
  have hz : z ∈ Set.Icc (z - |t| + t * Real.cos (z - |t|))
      (z + |t| + t * Real.cos (z + |t|)) := by
    constructor
    · have h := le_trans (le_abs_self _) (abs_mul_le_abs_of_abs_le_one
        (a := t) (Real.abs_cos_le_one (z - |t|)))
      linarith
    · have h := (abs_le.mp (abs_mul_le_abs_of_abs_le_one
        (a := t) (Real.abs_cos_le_one (z + |t|)))).1
      linarith
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hab hcont.continuousOn hz
  exact ⟨θ, hθ⟩

/-- The unique inverse angle for `|t| < 1`, extended to all real pairs by
choosing a solution of the same characteristic equation. -/
noncomputable def burgInverse (p : ℝ × ℝ) : ℝ :=
  Function.surjInv (characteristic_surjective p.1) p.2

/-- The angular Jacobian is strictly positive on the strip of invertibility. -/
theorem burg_jacobian_pos {t : ℝ} (ht : |t| < 1) (θ : ℝ) :
    0 < 1 - t * Real.sin θ := by
  exact sub_pos.mpr (lt_of_le_of_lt
    (le_trans (le_abs_self _) (abs_mul_le_abs_of_abs_le_one (Real.abs_sin_le_one θ))) ht)

private theorem characteristic_strictMono {t : ℝ} (ht : |t| < 1) :
    StrictMono (fun θ : ℝ => θ + t * Real.cos θ) := by
  apply strictMono_of_hasDerivAt_pos (f' := fun θ => 1 - t * Real.sin θ)
  · intro θ
    simpa only [mul_neg, sub_eq_add_neg, Pi.add_def, id_eq] using
      (hasDerivAt_id θ).add ((Real.hasDerivAt_cos θ).const_mul t)
  · exact burg_jacobian_pos ht

/-- Substituting the inverse angle into the characteristic map recovers the target. -/
theorem burg_inverse_spec (t z : ℝ) :
    burgInverse (t, z) + t * Real.cos (burgInverse (t, z)) = z :=
  Function.surjInv_eq (characteristic_surjective t) z

/-- Applying the inverse to a characteristic recovers its initial angle. -/
theorem burg_inverse_left {t : ℝ} (ht : |t| < 1) (θ : ℝ) :
    burgInverse (t, θ + t * Real.cos θ) = θ :=
  (characteristic_strictMono ht).injective (burg_inverse_spec t _)

/-- A full turn of the target angle adds a full turn to the inverse angle. -/
theorem burg_inverse_add_two_pi {t : ℝ} (ht : |t| < 1) (z : ℝ) :
    burgInverse (t, z + 2 * Real.pi) = burgInverse (t, z) + 2 * Real.pi := by
  apply (characteristic_strictMono ht).injective
  change burgInverse (t, z + 2 * Real.pi) + t * Real.cos (burgInverse (t, z + 2 * Real.pi)) =
    (burgInverse (t, z) + 2 * Real.pi) + t * Real.cos (burgInverse (t, z) + 2 * Real.pi)
  rw [burg_inverse_spec, Real.cos_add_two_pi, add_right_comm, burg_inverse_spec]

/-- The joint derivative in the coefficient and target angle coordinates. -/
@[expose] noncomputable def burgInverseFDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (1 - p.1 * Real.sin (burgInverse p))⁻¹ •
    (ContinuousLinearMap.snd ℝ ℝ ℝ - Real.cos (burgInverse p) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The derivative sends an increment `(dt, dz)` to
`(dz - cos (burgInverse p) * dt) / (1 - p.1 * sin (burgInverse p))`. -/
theorem burg_inverse_fderiv_apply (p v : ℝ × ℝ) :
    burgInverseFDeriv p v =
      (v.2 - Real.cos (burgInverse p) * v.1) / (1 - p.1 * Real.sin (burgInverse p)) := by
  change (1 - p.1 * Real.sin (burgInverse p))⁻¹ * (v.2 - Real.cos (burgInverse p) * v.1) = _
  exact (div_eq_inv_mul _ _).symm

private noncomputable def residual (q : (ℝ × ℝ) × ℝ) : ℝ :=
  q.2 + q.1.1 * Real.cos q.2 - q.1.2

private theorem burg_inverse_local {p : ℝ × ℝ} (hp : |p.1| < 1) :
    ContDiffAt ℝ ∞ burgInverse p ∧ HasStrictFDerivAt burgInverse (burgInverseFDeriv p) p := by
  let a := burgInverse p
  let c := 1 - p.1 * Real.sin a
  let P := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let Q := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let T := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp P
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp P
  have hT : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1.1) T (p, a) :=
    hasFDerivAt_fst.comp (p, a) hasFDerivAt_fst
  have hZ : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1.2) Z (p, a) :=
    hasFDerivAt_snd.comp (p, a) hasFDerivAt_fst
  have hQ : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.2) Q (p, a) := hasFDerivAt_snd
  have hcos : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => Real.cos q.2)
      (-Real.sin a • Q) (p, a) := by
    have h := (Real.hasDerivAt_cos a).comp_hasFDerivAt (p, a) hQ
    simpa only [Function.comp_def] using h
  have hd : HasFDerivAt residual (Q + (p.1 • (-Real.sin a • Q) + Real.cos a • T) - Z)
      (p, a) := (hQ.add (hT.mul hcos)).sub hZ
  have hsmooth : ContDiffAt ℝ ∞ residual (p, a) := by
    unfold residual
    fun_prop
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c (burg_jacobian_pos hp a).ne')
  have he : fderiv ℝ residual (p, a) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      (e : ℝ →L[ℝ] ℝ) := by
    rw [hd.fderiv]
    apply ContinuousLinearMap.ext
    intro x
    simp [e, c, T, Z, P, Q, ContinuousLinearEquiv.unitsEquivAut_apply]
    ring
  have hi : (fderiv ℝ residual (p, a) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    he ▸ ContinuousLinearMap.isInvertible_equiv
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hzero : residual (p, a) = 0 :=
    sub_eq_zero.mpr (burg_inverse_spec p.1 p.2)
  have hstrip : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1| < 1 :=
    (continuous_fst.abs.continuousAt).eventually_lt continuousAt_const hp
  have heq : burgInverse =ᶠ[𝓝 p] hsmooth.implicitFunction hn hi := by
    filter_upwards [hstrip, hsmooth.eventually_apply_implicitFunction hn hi] with q hq hres
    apply (characteristic_strictMono hq).injective
    change burgInverse q + q.1 * Real.cos (burgInverse q) =
      hsmooth.implicitFunction hn hi q + q.1 * Real.cos (hsmooth.implicitFunction hn hi q)
    rw [show burgInverse q + q.1 * Real.cos (burgInverse q) = q.2 from
      burg_inverse_spec q.1 q.2]
    rw [hzero] at hres
    exact (sub_eq_zero.mp hres).symm
  refine ⟨(hsmooth.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq heq, ?_⟩
  have hderiv := (hsmooth.hasStrictFDerivAt_implicitFunction hn hi).congr_of_eventuallyEq heq.symm
  convert hderiv using 1
  apply ContinuousLinearMap.ext
  intro v
  rw [burg_inverse_fderiv_apply, he, ContinuousLinearMap.inverse_equiv, hd.fderiv]
  simp [e, c, a, T, Z, P, Q, ContinuousLinearEquiv.unitsEquivAut_apply_symm, div_eq_mul_inv]
  ring

/-- The characteristic inverse is jointly smooth at every point with `|t| < 1`. -/
theorem cont_diff_at_burg_inverse {p : ℝ × ℝ} (hp : |p.1| < 1) :
    ContDiffAt ℝ ∞ burgInverse p :=
  (burg_inverse_local hp).1

/-- The characteristic inverse has the stated joint Fréchet derivative on the strip. -/
theorem has_fderiv_at_burg_inverse {p : ℝ × ℝ} (hp : |p.1| < 1) :
    HasFDerivAt burgInverse (burgInverseFDeriv p) p :=
  (burg_inverse_local hp).2.hasFDerivAt

/-- Evaluation of the joint Fréchet derivative in an arbitrary direction. -/
theorem fderiv_burg_inverse_apply {p : ℝ × ℝ} (hp : |p.1| < 1) (v : ℝ × ℝ) :
    fderiv ℝ burgInverse p v =
      (v.2 - Real.cos (burgInverse p) * v.1) / (1 - p.1 * Real.sin (burgInverse p)) := by
  rw [(has_fderiv_at_burg_inverse hp).fderiv, burg_inverse_fderiv_apply]

end NLW
