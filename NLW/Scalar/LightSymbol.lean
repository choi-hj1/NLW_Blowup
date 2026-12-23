module

public import NLW.Scalar.LightLift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Square completion for the Minkowski symbol in a spacelike chart

The inverse transpose sends the chart time covector to the physical phase normal.
The spatial co-metric comes from projection to its Minkowski orthogonal complement.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace NLW

local notation "E" => ℝ × Space
local notation "D" => StrongDual ℝ E

private noncomputable def lightChartPhysicalMap (Φ : E → E) (x : E) : E →L[ℝ] D :=
  ((compL ℝ E E ℝ).flip (Ring.inverse (fderiv ℝ Φ x))).comp lightChartCovector

/-- The physical differential of chart time, obtained by applying the inverse transpose
to the unit chart time covector. -/
@[expose] noncomputable def lightChartNormal (Φ : E → E) (x : E) : D :=
  lightPhysicalCovector Φ x (lightChartCovector (1, 0))

/-- The physical representative of a purely spatial chart covector. -/
@[expose] noncomputable def lightChartSpatialCovector (Φ : E → E) (x : E) (u : Space) : D :=
  lightPhysicalCovector Φ x (lightChartCovector (0, u))

/-- The coefficient of the squared time covector in the pulled-back symbol. -/
@[expose] noncomputable def lightChartC (Φ : E → E) (x : E) : ℝ :=
  lightMinkowskiForm (lightChartNormal Φ x) (lightChartNormal Φ x)

/-- The drift coefficient obtained by dividing the mixed term by the time coefficient. -/
@[expose] noncomputable def lightChartM (Φ : E → E) (p : RayPhase Space) : ℝ :=
  let x : E := (p.1, p.2.1)
  lightMinkowskiForm (lightChartSpatialCovector Φ x p.2.2) (lightChartNormal Φ x) /
    lightChartC Φ x

/-- The spatial quadratic form left after completing the time square and dividing
by the time coefficient. -/
@[expose] noncomputable def lightChartKSq (Φ : E → E) (p : RayPhase Space) : ℝ :=
  let x : E := (p.1, p.2.1)
  let w := lightChartSpatialCovector Φ x p.2.2
  lightChartM Φ p ^ 2 - lightMinkowskiForm w w / lightChartC Φ x

/-- The characteristic spatial magnitude of the chart. -/
@[expose] noncomputable def lightChartK (Φ : E → E) (p : RayPhase Space) : ℝ :=
  Real.sqrt (lightChartKSq Φ p)

private theorem minkowski_comm (ξ ζ : D) :
    lightMinkowskiForm ξ ζ = lightMinkowskiForm ζ ξ := by
  rw [light_minkowski_form_apply, light_minkowski_form_apply, real_inner_comm, mul_comm]

private theorem chart_covector_reconstruct (ξ : D) :
    lightChartCovector (lightCovectorComponents ξ) = ξ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [light_chart_covector_apply, light_covector_apply_eq ξ w]

private theorem chart_physical_covector_split (Φ : E → E) (x : E) (τ : ℝ) (u : Space) :
    lightPhysicalCovector Φ x (lightChartCovector (τ, u)) =
      τ • lightChartNormal Φ x + lightChartSpatialCovector Φ x u := by
  have h : (τ, u) = τ • ((1, 0) : E) + (0, u) := by
    apply Prod.ext <;> simp
  change lightChartPhysicalMap Φ x (τ, u) =
    τ • lightChartPhysicalMap Φ x (1, 0) + lightChartPhysicalMap Φ x (0, u)
  conv_lhs => rw [h]
  rw [map_add, map_smul]

/-- The phase normal pulls back to chart time, so its value on a physical chart
tangent is the time component of the original chart tangent. -/
theorem light_chart_normal_apply_fderiv {Φ : E → E} {x : E}
    (hunit : IsUnit (fderiv ℝ Φ x)) (w : E) :
    lightChartNormal Φ x (fderiv ℝ Φ x w) = w.1 := by
  rw [lightChartNormal, light_physical_covector_apply_fderiv hunit,
    light_chart_covector_apply, one_mul, inner_zero_left, add_zero]

/-- The normal is the derivative of chart time as a function of physical spacetime. -/
theorem hasFDerivAt_light_chart_time
    (Φ : OpenPartialHomeomorph E E) {x : E} (hx : x ∈ Φ.source)
    (hΦ : DifferentiableAt ℝ Φ x) (hunit : IsUnit (fderiv ℝ Φ x))
    (hInv : DifferentiableAt ℝ Φ.symm (Φ x)) :
    HasFDerivAt (fun z ↦ (Φ.symm z).1) (lightChartNormal Φ x) (Φ x) := by
  let B := fderiv ℝ Φ.symm (Φ x)
  have hleft : (fun z ↦ Φ.symm (Φ z)) =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono (show ∀ᶠ z in 𝓝 x, z ∈ Φ.source from Φ.open_source.mem_nhds hx)
      fun _ hz ↦ Φ.left_inv hz
  have hcomp : B * fderiv ℝ Φ x = 1 :=
    ((hInv.hasFDerivAt.comp x hΦ.hasFDerivAt).congr_of_eventuallyEq hleft.symm).unique
      (hasFDerivAt_id x)
  have hinv : B = Ring.inverse (fderiv ℝ Φ x) := by
    calc
      B = B * (fderiv ℝ Φ x * Ring.inverse (fderiv ℝ Φ x)) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]
      _ = _ := by rw [← mul_assoc, hcomp, one_mul]
  have htime := (fst ℝ ℝ Space).hasFDerivAt.comp (Φ x) hInv.hasFDerivAt
  have hnormal : lightChartNormal Φ x = (fst ℝ ℝ Space).comp B := by
    rw [hinv]
    apply ContinuousLinearMap.ext
    intro z
    change lightChartCovector (1, 0) (Ring.inverse (fderiv ℝ Φ x) z) =
      (Ring.inverse (fderiv ℝ Φ x) z).1
    rw [light_chart_covector_apply, one_mul, inner_zero_left, add_zero]
  rw [hnormal]
  exact htime

/-- The time coefficient is the Minkowski square of the physical chart time differential. -/
theorem light_chart_c_eq (Φ : E → E) (x : E) :
    lightChartC Φ x = (lightCovectorComponents (lightChartNormal Φ x)).1 ^ 2 -
      ‖(lightCovectorComponents (lightChartNormal Φ x)).2‖ ^ 2 :=
  light_minkowski_form_self _

private theorem light_chart_spatial_covector_smul (Φ : E → E) (x : E)
    (r : ℝ) (u : Space) :
    lightChartSpatialCovector Φ x (r • u) = r • lightChartSpatialCovector Φ x u := by
  change lightChartPhysicalMap Φ x (0, r • u) = r • lightChartPhysicalMap Φ x (0, u)
  rw [← map_smul, Prod.smul_mk, smul_zero]

/-- The drift is positively homogeneous of degree one in the spatial covector. -/
theorem light_chart_m_pos_homogeneous (Φ : E → E) : ray_pos_homogeneous (lightChartM Φ) := by
  intro r _ p
  rw [rayFiberScale_apply]
  simp only [lightChartM, light_chart_spatial_covector_smul, map_smul, smul_apply,
    smul_eq_mul, mul_div_assoc]

/-- The characteristic magnitude is positively homogeneous of degree one in the
spatial covector. -/
theorem light_chart_k_pos_homogeneous (Φ : E → E) : ray_pos_homogeneous (lightChartK Φ) := by
  intro r hr p
  have hs : lightChartKSq Φ (rayFiberScale r p) = r ^ 2 * lightChartKSq Φ p := by
    unfold lightChartKSq
    rw [light_chart_m_pos_homogeneous Φ r hr p, rayFiberScale_apply]
    simp only [light_chart_spatial_covector_smul, map_smul, smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [lightChartK, hs, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rfl

private theorem minkowski_self_neg_of_orthogonal {a w : D}
    (ha : 0 < lightMinkowskiForm a a) (hw : w ≠ 0)
    (h : lightMinkowskiForm w a = 0) : lightMinkowskiForm w w < 0 := by
  let A := lightCovectorComponents a
  let W := lightCovectorComponents w
  rw [light_minkowski_form_self] at ha ⊢
  change 0 < A.1 ^ 2 - ‖A.2‖ ^ 2 at ha
  change W.1 ^ 2 - ‖W.2‖ ^ 2 < 0
  have ha' : ‖A.2‖ < |A.1| := by
    by_contra! hle
    have hs := mul_self_le_mul_self (abs_nonneg A.1) hle
    rw [← sq, sq_abs] at hs
    nlinarith only [ha, hs]
  rw [light_minkowski_form_apply, sub_eq_zero] at h
  change W.1 * A.1 = ⟪W.2, A.2⟫_ℝ at h
  have hw' : 0 < ‖W.2‖ := by
    by_contra! hn
    have hz : W.2 = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have ht : W.1 = 0 := by
      rw [hz, inner_zero_left] at h
      exact (mul_eq_zero.mp h).resolve_right (abs_pos.mp ((norm_nonneg _).trans_lt ha'))
    apply hw
    apply ContinuousLinearMap.ext
    intro z
    rw [light_covector_apply_eq w z]
    change W.1 * z.1 + ⟪W.2, z.2⟫_ℝ = 0
    rw [ht, hz, zero_mul, inner_zero_left, add_zero]
  have hb := abs_real_inner_le_norm W.2 A.2
  rw [← h, abs_mul] at hb
  have ht : |W.1| < ‖W.2‖ :=
    lt_of_mul_lt_mul_right (hb.trans_lt (mul_lt_mul_of_pos_left ha' hw')) (abs_nonneg _)
  have hs := mul_self_lt_mul_self (abs_nonneg _) ht
  rw [← sq, sq_abs] at hs
  nlinarith only [hs]

private theorem minkowski_sub_smul_self (a w : D) (m : ℝ) :
    lightMinkowskiForm (w - m • a) (w - m • a) =
      lightMinkowskiForm w w - 2 * m * lightMinkowskiForm w a + m ^ 2 * lightMinkowskiForm a a := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  rw [minkowski_comm a w]
  ring

/-- Timelikeness and invertibility give a positive spatial quadratic form on every
nonzero spatial chart covector. -/
theorem light_chart_kSq_pos {Φ : E → E} (p : RayPhase Space)
    (hunit : IsUnit (fderiv ℝ Φ (p.1, p.2.1)))
    (htime : 0 < lightChartC Φ (p.1, p.2.1)) (hu : p.2.2 ≠ 0) :
    0 < lightChartKSq Φ p := by
  let x : E := (p.1, p.2.1)
  let a := lightChartNormal Φ x
  let w := lightChartSpatialCovector Φ x p.2.2
  let m := lightChartM Φ p
  have hc : 0 < lightMinkowskiForm a a := htime
  have hm : lightMinkowskiForm w a = m * lightMinkowskiForm a a :=
    (div_mul_cancel₀ _ hc.ne').symm
  have ho : lightMinkowskiForm (w - m • a) a = 0 := by
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ← hm, sub_self]
  have hn : w - m • a ≠ 0 := by
    rw [show w - m • a = lightPhysicalCovector Φ x (lightChartCovector (-m, p.2.2)) by
      rw [chart_physical_covector_split]
      change w - m • a = (-m) • a + w
      apply ContinuousLinearMap.ext
      intro z
      simp only [sub_apply, smul_apply, add_apply, smul_eq_mul]
      ring]
    intro hz
    have hz' := light_physical_covector_apply_fderiv hunit (lightChartCovector (-m, p.2.2)) (0, p.2.2)
    rw [hz, zero_apply, light_chart_covector_apply, mul_zero, zero_add,
      real_inner_self_eq_norm_sq] at hz'
    exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp hz'.symm))
  have hs := minkowski_self_neg_of_orthogonal hc hn ho
  rw [minkowski_sub_smul_self, hm] at hs
  change 0 < m ^ 2 - lightMinkowskiForm w w / lightMinkowskiForm a a
  rw [sub_pos, div_lt_iff₀ hc]
  nlinarith only [hs]

/-- The spatial quadratic form is nonnegative also at the zero spatial covector. -/
theorem light_chart_kSq_nonneg {Φ : E → E} (p : RayPhase Space)
    (hunit : IsUnit (fderiv ℝ Φ (p.1, p.2.1)))
    (htime : 0 < lightChartC Φ (p.1, p.2.1)) : 0 ≤ lightChartKSq Φ p := by
  by_cases hu : p.2.2 = 0
  · have hz : lightChartCovector ((0, 0) : E) = 0 := lightChartCovector.map_zero
    simp [lightChartKSq, lightChartM, lightChartSpatialCovector, hu, lightPhysicalCovector, hz]
  · exact (light_chart_kSq_pos p hunit htime hu).le

/-- The characteristic magnitude is strictly positive for nonzero spatial covectors. -/
theorem light_chart_k_pos {Φ : E → E} (p : RayPhase Space)
    (hunit : IsUnit (fderiv ℝ Φ (p.1, p.2.1)))
    (htime : 0 < lightChartC Φ (p.1, p.2.1)) (hu : p.2.2 ≠ 0) :
    0 < lightChartK Φ p :=
  Real.sqrt_pos_of_pos (light_chart_kSq_pos p hunit htime hu)

/-- The inverse-transpose Minkowski symbol has the exact wave form on every covector
over a point where the chart derivative is invertible and the time differential is timelike. -/
theorem light_pullback_symbol_eq_chart_wave {Φ : E → E} {x : E}
    (hunit : IsUnit (fderiv ℝ Φ x)) (htime : 0 < lightChartC Φ x) (ξ : D) :
    lightPullbackSymbol Φ lightMinkowskiForm x ξ =
      lightWaveSymbol (lightChartC Φ) (lightChartM Φ) (lightChartK Φ) (lightChartPhase x ξ) := by
  let τ := (lightCovectorComponents ξ).1
  let u := (lightCovectorComponents ξ).2
  let p : RayPhase Space := (x.1, x.2, u)
  let a := lightChartNormal Φ x
  let w := lightChartSpatialCovector Φ x u
  have hc : lightMinkowskiForm a a ≠ 0 := htime.ne'
  have hs : lightPhysicalCovector Φ x ξ = τ • a + w := by
    exact (congrArg (lightPhysicalCovector Φ x) (chart_covector_reconstruct ξ).symm).trans
      (chart_physical_covector_split Φ x τ u)
  rw [light_chart_phase_apply, lightWaveSymbol, lightPullbackSymbol, hs]
  change _ = lightMinkowskiForm a a * ((τ + lightChartM Φ p) ^ 2 - (lightChartK Φ p) ^ 2)
  rw [lightChartK, Real.sq_sqrt (light_chart_kSq_nonneg p hunit htime)]
  change _ = lightMinkowskiForm a a *
    ((τ + lightMinkowskiForm w a / lightMinkowskiForm a a) ^ 2 -
      ((lightMinkowskiForm w a / lightMinkowskiForm a a) ^ 2 -
        lightMinkowskiForm w w / lightMinkowskiForm a a))
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [minkowski_comm a w]
  field_simp [hc]; ring

/-- The symbol identity on a set supplies the factorization used by the cotangent lift. -/
theorem light_chart_hsymbol {Φ : E → E} {U : Set E}
    (hunit : ∀ x ∈ U, IsUnit (fderiv ℝ Φ x))
    (htime : ∀ x ∈ U, 0 < lightChartC Φ x) :
    ∀ x ∈ U, ∀ ξ : D,
      lightPullbackSymbol Φ lightMinkowskiForm x ξ =
        lightWaveSymbol (lightChartC Φ) (lightChartM Φ) (lightChartK Φ) (lightChartPhase x ξ) :=
  fun x hx ξ ↦ light_pullback_symbol_eq_chart_wave (hunit x hx) (htime x hx) ξ

/-- Every null covector lies on one of the two characteristic sheets of the chart. -/
theorem light_chart_null_sheet {Φ : E → E} {x : E} {ξ : D}
    (hunit : IsUnit (fderiv ℝ Φ x)) (htime : 0 < lightChartC Φ x)
    (hnull : lightPullbackSymbol Φ lightMinkowskiForm x ξ = 0) :
    let p : RayPhase Space := (x.1, x.2, (lightCovectorComponents ξ).2)
    (lightCovectorComponents ξ).1 + lightChartM Φ p = lightChartK Φ p ∨
      (lightCovectorComponents ξ).1 + lightChartM Φ p = -lightChartK Φ p := by
  intro p
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have hs := light_pullback_symbol_eq_chart_wave hunit htime ξ
  rw [hnull, light_chart_phase_apply, lightWaveSymbol] at hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left htime.ne')

/-- Pairing the physical covector with the phase normal gives the shifted time
covector multiplied by the time coefficient. This identity holds off the null cone as well. -/
theorem light_minkowski_normal_pairing {Φ : E → E} {x : E} (ξ : D)
    (hc : lightChartC Φ x ≠ 0) :
    lightMinkowskiForm (lightPhysicalCovector Φ x ξ) (lightChartNormal Φ x) =
      ((lightCovectorComponents ξ).1 +
        lightChartM Φ (x.1, x.2, (lightCovectorComponents ξ).2)) * lightChartC Φ x := by
  have hc' : lightMinkowskiForm (lightChartNormal Φ x) (lightChartNormal Φ x) ≠ 0 := hc
  rw [← chart_covector_reconstruct ξ, chart_physical_covector_split]
  rw [light_covector_components_chart_covector]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, lightChartM, add_mul,
    Prod.eta, lightChartC, div_mul_cancel₀ _ hc']

/-- On the null cone the characteristic magnitude is the absolute Minkowski pairing
with the physical chart time differential, divided by its Minkowski square. -/
theorem light_chart_k_eq_null_pairing {Φ : E → E} {x : E} {ξ : D}
    (hunit : IsUnit (fderiv ℝ Φ x)) (htime : 0 < lightChartC Φ x)
    (hnull : lightPullbackSymbol Φ lightMinkowskiForm x ξ = 0) :
    lightChartK Φ (x.1, x.2, (lightCovectorComponents ξ).2) =
      |lightMinkowskiForm (lightPhysicalCovector Φ x ξ) (lightChartNormal Φ x)| /
        lightChartC Φ x := by
  let τ := (lightCovectorComponents ξ).1
  let u := (lightCovectorComponents ξ).2
  let p : RayPhase Space := (x.1, x.2, u)
  have hk : 0 ≤ lightChartK Φ p := Real.sqrt_nonneg _
  have habs : |τ + lightChartM Φ p| = lightChartK Φ p := by
    have hs : τ + lightChartM Φ p = lightChartK Φ p ∨
        τ + lightChartM Φ p = -lightChartK Φ p := light_chart_null_sheet hunit htime hnull
    rcases hs with hs | hs
    · rw [hs, abs_of_nonneg hk]
    · rw [hs, abs_neg, abs_of_nonneg hk]
  rw [light_minkowski_normal_pairing ξ htime.ne', abs_mul, abs_of_pos htime,
    mul_div_cancel_right₀ _ htime.ne']
  exact habs.symm

/-- The null-pairing formula after undoing the momentum scaling has the magnitude
used for a constant physical null covector in `LightConstant`. -/
theorem light_chart_scaled_k_eq_highLightMagnitude {Φ : E → E} {x : E} {ξ : D} {e : Space}
    (δ : ℝ) (hunit : IsUnit (fderiv ℝ Φ x)) (htime : 0 < lightChartC Φ x)
    (hnull : lightPullbackSymbol Φ lightMinkowskiForm x ξ = 0)
    (he : (lightCovectorComponents (lightPhysicalCovector Φ x ξ)).2 =
      (lightCovectorComponents (lightPhysicalCovector Φ x ξ)).1 • e) :
    Real.exp (-δ * x.1) * lightChartK Φ (x.1, x.2, (lightCovectorComponents ξ).2) =
      highLightMagnitude δ x.1 |(lightCovectorComponents (lightPhysicalCovector Φ x ξ)).1|
        (lightCovectorComponents (lightChartNormal Φ x)).1 e
        (lightCovectorComponents (lightChartNormal Φ x)).2 := by
  rw [light_chart_k_eq_null_pairing hunit htime hnull, light_minkowski_form_apply, light_chart_c_eq]
  exact highLightMagnitude_eq_of_covector he

end NLW
