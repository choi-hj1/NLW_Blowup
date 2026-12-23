module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Fiber derivatives of the ray Hamiltonian

In the parallel angular frame of Section 7.3, the round metric identifies angular covectors with
vectors in a real inner product space. The pair `(τ, η)` represents physical momentum `(τ, √α • η)`.
All base coefficients and the control are fixed during fiber differentiation.
-/

public section

namespace NLW

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial linear form `ρ` in the scaled momentum coordinates. -/
noncomputable def rayFiberRho (α b : ℝ) (U : E) : (ℝ × E) →L[ℝ] ℝ :=
  (2 - b) • ContinuousLinearMap.fst ℝ ℝ E -
    Real.sqrt α • (innerSL ℝ U).comp (ContinuousLinearMap.snd ℝ ℝ E)

/-- The drift symbol `𝔪` in the scaled momentum coordinates. -/
noncomputable def rayFiberDrift (α b : ℝ) (U : E) : (ℝ × E) →L[ℝ] ℝ :=
  b • ContinuousLinearMap.fst ℝ ℝ E +
    Real.sqrt α • (innerSL ℝ U).comp (ContinuousLinearMap.snd ℝ ℝ E)

/-- Evaluation of the radial linear form. -/
theorem rayFiberRho_apply (α b : ℝ) (U : E) (p : ℝ × E) :
    rayFiberRho α b U p = (2 - b) * p.1 - Real.sqrt α * ⟪U, p.2⟫ := by
  simp only [rayFiberRho, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, innerSL_apply_apply]

/-- Evaluation of the drift symbol. -/
theorem rayFiberDrift_apply (α b : ℝ) (U : E) (p : ℝ × E) :
    rayFiberDrift α b U p = b * p.1 + Real.sqrt α * ⟪U, p.2⟫ := by
  simp only [rayFiberDrift, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, innerSL_apply_apply]

/-- The nonnegative norm symbol `k` of the ray. -/
@[expose] noncomputable def rayFiberK (α b C : ℝ) (U : E) (p : ℝ × E) : ℝ :=
  Real.sqrt (rayFiberRho α b U p ^ 2 + C * ‖p.2‖ ^ 2)

/-- The fiber Hamiltonian `k - v𝔪` with the control held fixed. -/
@[expose] noncomputable def rayFiberHamiltonian (α b C v : ℝ) (U : E) (p : ℝ × E) : ℝ :=
  rayFiberK α b C U p - v * rayFiberDrift α b U p

/-- For a positive angular weight, the positive branch is exactly where the
radial linear form and the angular momentum do not vanish together. -/
theorem rayFiberK_pos_iff {α b C : ℝ} {U : E} {p : ℝ × E} (hC : 0 < C) :
    0 < rayFiberK α b C U p ↔ rayFiberRho α b U p ≠ 0 ∨ p.2 ≠ 0 := by
  rw [rayFiberK, Real.sqrt_pos]
  constructor
  · intro h
    by_contra! hzero
    rw [hzero.1, hzero.2, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
    exact (lt_irrefl 0) h
  · rintro (hρ | hη)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hρ) (mul_nonneg hC.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hC (pow_pos (norm_pos_iff.2 hη) 2))

/-- The Hamiltonian has this Fréchet derivative in the scaled fiber coordinates
on the positive branch of `k`. -/
theorem hasFDerivAt_rayFiberHamiltonian {α b C v : ℝ} {U : E} {p : ℝ × E}
    (hk : 0 < rayFiberK α b C U p) :
    HasFDerivAt (rayFiberHamiltonian α b C v U)
      ((rayFiberRho α b U p / rayFiberK α b C U p) • rayFiberRho α b U +
        (C / rayFiberK α b C U p) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E) -
        v • rayFiberDrift α b U) p := by
  have hne : rayFiberRho α b U p ^ 2 + C * ‖p.2‖ ^ 2 ≠ 0 := by
    intro hzero
    unfold rayFiberK at hk
    rw [hzero, Real.sqrt_zero] at hk
    exact (lt_irrefl 0) hk
  have hrad := (rayFiberRho α b U).hasFDerivAt (x := p)
  have hang := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x := p)
  have hd := (((hrad.pow 2).add (hang.norm_sq.const_mul C)).sqrt hne).sub
    ((rayFiberDrift α b U).hasFDerivAt (x := p).const_mul v)
  unfold rayFiberHamiltonian rayFiberK
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp only [sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, innerSL_apply_apply, Pi.add_apply, Nat.reduceSub, pow_one, two_nsmul]
  unfold rayFiberK at hk
  field_simp [hk.ne']
  ring

/-- Pairing of the fiber derivative with a physical momentum variation `(q.1, q.2)`. Its radial
coefficient and its angular Riesz vector are the two velocities of (7.12). -/
theorem fderiv_rayFiberHamiltonian_physical_apply
    {α b C v : ℝ} {U : E} {p : ℝ × E}
    (hα : 0 < α) (hk : 0 < rayFiberK α b C U p) (q : ℝ × E) :
    let k := rayFiberK α b C U p
    let n := rayFiberRho α b U p / k
    fderiv ℝ (rayFiberHamiltonian α b C v U) p (q.1, (Real.sqrt α)⁻¹ • q.2) =
      ((2 - b) * n - v * b) * q.1 +
        ⟪(C / (Real.sqrt α * k)) • p.2 - (n + v) • U, q.2⟫ := by
  dsimp only
  rw [(hasFDerivAt_rayFiberHamiltonian (v := v) hk).fderiv]
  simp only [sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, innerSL_apply_apply, rayFiberRho_apply, rayFiberDrift_apply,
    inner_sub_left, real_inner_smul_left, real_inner_smul_right]
  field_simp [(Real.sqrt_pos.2 hα).ne', hk.ne']
  ring

/-- Radial and angular components of Hamilton's base velocity in a parallel frame.
The angular equality holds against every physical angular test covector. -/
theorem ray_motion {α b C v : ℝ} {U : E} {p : ℝ × E}
    (hα : 0 < α) (hk : 0 < rayFiberK α b C U p) :
    let k := rayFiberK α b C U p
    let n := rayFiberRho α b U p / k
    fderiv ℝ (rayFiberHamiltonian α b C v U) p (1, 0) = (2 - b) * n - v * b ∧
      ∀ w : E, fderiv ℝ (rayFiberHamiltonian α b C v U) p (0, (Real.sqrt α)⁻¹ • w) =
        ⟪(C / (Real.sqrt α * k)) • p.2 - (n + v) • U, w⟫ := by
  dsimp only
  constructor
  · simpa only [smul_zero, mul_one, inner_zero_right, add_zero] using
      fderiv_rayFiberHamiltonian_physical_apply (v := v) hα hk (1, 0)
  · intro w
    simpa only [mul_zero, zero_add] using
      fderiv_rayFiberHamiltonian_physical_apply (v := v) hα hk (0, w)

end NLW
