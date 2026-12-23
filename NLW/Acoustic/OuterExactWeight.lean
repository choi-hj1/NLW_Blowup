module

public import NLW.Acoustic.FiniteNonlinearCauchy
public import NLW.Angular.KernelMass
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.TorusSphereProjectionSobolev
import NLW.Angular.InverseEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The localizing weight of the exact comparison

Section 6.2. The energies are integrated against a weight centered at an arbitrary point of the
sphere of radius `J`. The paper takes `exp (-dist)` on `S_J`, which is `exp (-ε dist)` on the sphere
of radius `J` here. Only three of its properties are used: the scaled rotations cost a factor `ε`,
the integral over the sphere of radius `J` is at most a constant times `ε⁻²`, and the weight is
bounded below near its center. The rational weight below has them with numerical constants, and it
is smooth. It contains the factor `J ^ 2` of the area, since the sphere measure is normalized to
mass one.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow
local notation "μ" => outerTransverseMeasure

local instance instCompactSpaceUnitSphereOuterExactWeight : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The adjoint of the infinitesimal rotation in the plane `(i, i + 1)`. -/
@[expose] noncomputable def outerExactRotation (i : Fin 3) (v : Space) : Space :=
  v (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i - v i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1)

/-- One tangential letter acts on the linear function `⟪y, v⟫` by this map on
`v`. The torus letters annihilate it. -/
@[expose] noncomputable def outerExactStep (J : ℝ) : L → Space → Space
  | .inl _, _ => 0
  | .inr i, v => J⁻¹ • outerExactRotation i v

theorem inner_outerExactRotation_self (i : Fin 3) (v : Space) :
    ⟪v, outerExactRotation i v⟫_ℝ = 0 := by
  simp only [outerExactRotation, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
    conj_trivial]
  ring

theorem norm_outerExactRotation_le (i : Fin 3) (v : Space) :
    ‖outerExactRotation i v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  fin_cases i <;> simp [outerExactRotation, EuclideanSpace.basisFun_apply] <;>
    nlinarith only [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem norm_outerExactStep_le {J : ℝ} (hJ : 0 ≤ J) (j : L) (v : Space) :
    ‖outerExactStep J j v‖ ≤ J⁻¹ * ‖v‖ := by
  rcases j with j | i
  · simpa only [outerExactStep, norm_zero] using
      mul_nonneg (inv_nonneg.mpr hJ) (norm_nonneg v)
  · rw [outerExactStep, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hJ)]
    exact mul_le_mul_of_nonneg_left (norm_outerExactRotation_le i v) (inv_nonneg.mpr hJ)

/-- A scaled rotation of the linear function centered at `p` is controlled by
the distance to `p`. -/
theorem abs_inner_outerExactStep_le {J : ℝ} (hJ : 0 ≤ J) (j : L) (p y : UnitSphere) :
    |⟪(y : Space), outerExactStep J j p⟫_ℝ| ≤ J⁻¹ * ‖(y : Space) - p‖ := by
  have hz : ⟪(p : Space), outerExactStep J j p⟫_ℝ = 0 := by
    rcases j with j | i
    · exact inner_zero_right _
    · rw [outerExactStep, real_inner_smul_right, inner_outerExactRotation_self, mul_zero]
  have he : ⟪(y : Space), outerExactStep J j p⟫_ℝ =
      ⟪(y : Space) - p, outerExactStep J j p⟫_ℝ := by rw [inner_sub_left, hz, sub_zero]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := norm_outerExactStep_le hJ j (p : Space)
  rw [mem_sphere_zero_iff_norm.mp p.property, mul_one] at h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private theorem angularDerivative_inner (i : Fin 3) (v z : Space) :
    angularDerivative i (i + 1) (fun y ↦ ⟪y, v⟫_ℝ) z = ⟪z, outerExactRotation i v⟫_ℝ := by
  have hd : fderiv ℝ (fun y : Space ↦ ⟪y, v⟫_ℝ) z = (innerSL ℝ v) := by
    have : (fun y : Space ↦ ⟪y, v⟫_ℝ) = fun y ↦ innerSL ℝ v y := by
      funext y
      exact (real_inner_comm _ _)
    rw [this]
    exact (innerSL ℝ v).fderiv
  rw [angularDerivative, hd]
  simp only [innerSL_apply_apply, outerExactRotation, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
    conj_trivial]
  ring

/-- The linear functions are differentiated along the tangential flows by
`outerExactStep`. -/
theorem hasDerivAt_inner_outerExactStep (J : ℝ) (j : L) (v : Space) (s : ℝ) (x : X) :
    HasDerivAt (fun r ↦ ⟪((flow J j r x).2 : Space), v⟫_ℝ)
      ⟪((flow J j s x).2 : Space), outerExactStep J j v⟫_ℝ s := by
  rcases j with j | i
  · have hc (r : ℝ) : (flow J (.inl j) r x).2 = x.2 := by
      apply Subtype.ext
      rfl
    simp only [hc, outerExactStep, inner_zero_right]
    exact hasDerivAt_const _ _
  · have hu : ContDiff ℝ ∞ (fun y : Space ↦ ⟪y, v⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
    have hs : HasDerivAt (fun r : ℝ ↦ J⁻¹ * r) J⁻¹ s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul J⁻¹
    have hd := (hasDerivAt_restrict_rotPlane hu i (i + 1) (ne_fin_three_succ i) x.2
      (J⁻¹ * s)).comp s hs
    rw [angularDerivative_inner] at hd
    refine hd.congr_deriv ?_
    rw [outerExactStep, real_inner_smul_right, mul_comm]
    rfl

/-- Half the squared chord distance to `p` on the sphere of radius `J`. -/
@[expose] noncomputable def outerExactHeight (J : ℝ) (p : UnitSphere) (x : X) : ℝ :=
  J ^ 2 * (1 - ⟪(x.2 : Space), (p : Space)⟫_ℝ)

theorem outerExactHeight_eq (J : ℝ) (p : UnitSphere) (x : X) :
    outerExactHeight J p x = (J * ‖(x.2 : Space) - p‖) ^ 2 / 2 := by
  have h := norm_sub_sq_real (x.2 : Space) (p : Space)
  rw [mem_sphere_zero_iff_norm.mp x.2.property, mem_sphere_zero_iff_norm.mp p.property] at h
  rw [outerExactHeight, mul_pow, h]
  ring

theorem outerExactHeight_nonneg (J : ℝ) (p : UnitSphere) (x : X) :
    0 ≤ outerExactHeight J p x := by
  rw [outerExactHeight_eq]
  positivity

theorem continuous_outerExactHeight (J : ℝ) (p : UnitSphere) :
    Continuous (outerExactHeight J p) := by
  unfold outerExactHeight
  fun_prop

theorem hasDerivAt_outerExactHeight (J : ℝ) (p : UnitSphere) (j : L) (s : ℝ) (x : X) :
    HasDerivAt (fun r ↦ outerExactHeight J p (flow J j r x))
      (-(J ^ 2 * ⟪((flow J j s x).2 : Space), outerExactStep J j p⟫_ℝ)) s := by
  have h := ((hasDerivAt_inner_outerExactStep J j (p : Space) s x).const_sub 1).const_mul (J ^ 2)
  simpa only [outerExactHeight, mul_neg] using h

private theorem outerExactDenominator_pos (ε J : ℝ) (p : UnitSphere) (x : X) :
    0 < 1 + ε ^ 2 * outerExactHeight J p x := by
  have := mul_nonneg (sq_nonneg ε) (outerExactHeight_nonneg J p x)
  linarith only [this]

/-- Section 6.2: the localizing weight centered at `p`, including the area factor `J ^ 2`.
-/
@[expose] noncomputable def outerExactWeight (ε J : ℝ) (p : UnitSphere) : C(X, ℝ) where
  toFun x := J ^ 2 / (1 + ε ^ 2 * outerExactHeight J p x) ^ 2
  continuous_toFun := by
    refine continuous_const.div ((continuous_const.add
      (continuous_const.mul (continuous_outerExactHeight J p))).pow 2) fun x ↦ ?_
    exact pow_ne_zero _ (outerExactDenominator_pos ε J p x).ne'

theorem outerExactWeight_apply (ε J : ℝ) (p : UnitSphere) (x : X) :
    outerExactWeight ε J p x = J ^ 2 / (1 + ε ^ 2 * outerExactHeight J p x) ^ 2 := rfl

theorem outerExactWeight_nonneg (ε J : ℝ) (p : UnitSphere) (x : X) :
    0 ≤ outerExactWeight ε J p x := by
  rw [outerExactWeight_apply]
  positivity

/-- Where the height is at most `2` the weight is at least `J ^ 2 / 9`. -/
theorem le_outerExactWeight {ε J : ℝ} (hε : |ε| ≤ 1) (p : UnitSphere) (x : X)
    (hx : outerExactHeight J p x ≤ 2) : J ^ 2 / 9 ≤ outerExactWeight ε J p x := by
  have h₀ := outerExactHeight_nonneg J p x
  have h₁ : ε ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hε
  have h₂ := mul_le_mul h₁ hx h₀ zero_le_one
  have h₃ := outerExactDenominator_pos ε J p x
  rw [outerExactWeight_apply]
  refine div_le_div_of_nonneg_left (sq_nonneg J) (by positivity) ?_
  calc
    _ ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ h₃.le (by linarith only [h₂]) 2
    _ = 9 := by norm_num

/-- The logarithmic derivatives of the weight along the tangential letters. -/
@[expose] noncomputable def outerExactSlope (ε J : ℝ) (p : UnitSphere) (j : L) : C(X, ℝ) where
  toFun x := 2 * ε ^ 2 * (J ^ 2 * ⟪(x.2 : Space), outerExactStep J j p⟫_ℝ) /
    (1 + ε ^ 2 * outerExactHeight J p x)
  continuous_toFun := by
    refine Continuous.div (by fun_prop) (continuous_const.add
      (continuous_const.mul (continuous_outerExactHeight J p))) fun x ↦ ?_
    exact (outerExactDenominator_pos ε J p x).ne'

theorem outerExactSlope_apply (ε J : ℝ) (p : UnitSphere) (j : L) (x : X) :
    outerExactSlope ε J p j x = 2 * ε ^ 2 * (J ^ 2 * ⟪(x.2 : Space), outerExactStep J j p⟫_ℝ) /
      (1 + ε ^ 2 * outerExactHeight J p x) := rfl

theorem hasDerivAt_outerExactWeight (ε J : ℝ) (p : UnitSphere) (j : L) (s : ℝ) (x : X) :
    HasDerivAt (fun r ↦ outerExactWeight ε J p (flow J j r x))
      (outerExactWeight ε J p (flow J j s x) * outerExactSlope ε J p j (flow J j s x)) s := by
  have hp := outerExactDenominator_pos ε J p (flow J j s x)
  have h := (hasDerivAt_const s (J ^ 2)).fun_div
    ((((hasDerivAt_outerExactHeight J p j s x).const_mul (ε ^ 2)).const_add 1).fun_pow 2)
    (pow_ne_zero 2 hp.ne')
  refine h.congr_deriv ?_
  rw [outerExactWeight_apply, outerExactSlope_apply]
  field_simp
  ring

/-- Section 6.2: the torus letters annihilate the weight. -/
theorem outerExactSlope_inl (ε J : ℝ) (p : UnitSphere) (j : Fin 2) (x : X) :
    outerExactSlope ε J p (.inl j) x = 0 := by
  rw [outerExactSlope_apply, outerExactStep, inner_zero_right]
  simp

/-- Section 6.2: a scaled rotation of the weight costs a factor `ε`. -/
theorem abs_outerExactSlope_le {ε J : ℝ} (hε : 0 ≤ ε) (hJ : 0 < J) (p : UnitSphere) (j : L)
    (x : X) : |outerExactSlope ε J p j x| ≤ 2 * ε := by
  have hp := outerExactDenominator_pos ε J p x
  rw [outerExactSlope_apply, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h := abs_inner_outerExactStep_le hJ.le j p x.2
  set d := ‖(x.2 : Space) - p‖ with hd
  have hd₀ : 0 ≤ d := norm_nonneg _
  rw [outerExactHeight_eq, abs_mul (2 * ε ^ 2), abs_mul (J ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ 2 * ε ^ 2), abs_of_nonneg (sq_nonneg J)]
  calc
    _ ≤ 2 * ε ^ 2 * (J ^ 2 * (J⁻¹ * d)) := by gcongr
    _ = 2 * ε * (ε * (J * d)) := by field_simp
    _ ≤ 2 * ε * (1 + ε ^ 2 * ((J * d) ^ 2 / 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith only [sq_nonneg (ε * (J * d) - 1)]

/-- Section 6.2: the integral of the weight, which includes the area factor, is at most `ε⁻² / 2`,
uniformly in the center and in the radius `J`. -/
theorem integral_outerExactWeight_le {ε : ℝ} (hε : 0 < ε) (J : ℝ) (p : UnitSphere) :
    (∫ x, outerExactWeight ε J p x ∂μ) ≤ (ε ^ 2)⁻¹ / 2 := by
  have he (x : X) : outerExactWeight ε J p x = (ε ^ 2)⁻¹ * kernelMajorant (ε * J) p x.2 := by
    have hp := outerExactDenominator_pos ε J p x
    rw [outerExactWeight_apply, kernelMajorant, real_inner_comm,
      show 1 + (ε * J) ^ 2 * (1 - ⟪(x.2 : Space), (p : Space)⟫_ℝ) =
        1 + ε ^ 2 * outerExactHeight J p x by rw [outerExactHeight]; ring]
    field_simp
  simp_rw [he]
  rw [integral_const_mul, outerTransverseMeasure,
    integral_fun_snd (f := fun y : UnitSphere ↦ kernelMajorant (ε * J) p y),
    integral_kernelMajorant]
  rw [probReal_univ, one_smul]
  have hden : 0 < 1 + 2 * (ε * J) ^ 2 := by positivity
  have h : (ε * J) ^ 2 / (1 + 2 * (ε * J) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    linarith only
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end NLW
