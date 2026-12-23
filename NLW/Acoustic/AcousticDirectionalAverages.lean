module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional regularization on the full radial line and angular torus

The kernel is integrated in fixed rescaled coordinates. Periodization is
implemented by pushing the angular translations through the circle quotient.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace NLW

/-- The full radial line times the two angular circles of period `p`. -/
abbrev AcousticCylinder (p : ℝ) := ℝ × (AddCircle p × AddCircle p)

/-- Lebesgue measure in the radial coordinate and normalized Haar measure in the angles. -/
noncomputable abbrev acousticCylinderMeasure (p : ℝ) [Fact (0 < p)] :
    Measure (AcousticCylinder p) :=
  volume.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)

/-- A one-dimensional profile for the rescaled averaging kernels. -/
structure AcousticAverageProfile where
  /-- The density in rescaled coordinates. -/
  toFun : ℝ → ℝ
  /-- Regularity needed for radial integration by parts. -/
  contDiff : ContDiff ℝ 1 toFun
  /-- The kernel is zero outside the open unit interval. -/
  support_subset : Function.support toFun ⊆ Ioo (-1) 1
  /-- Reflection leaves the density unchanged. -/
  even : Function.Even toFun
  /-- The density is nonnegative. -/
  nonneg : ∀ t, 0 ≤ toFun t
  /-- The kernel has mass one. -/
  integral_eq_one : ∫ t, toFun t = 1

/-- The three real parameters for radial, longitudinal and transverse translation. -/
abbrev AcousticAverageCoordinates := ℝ × (ℝ × ℝ)

/-- Lebesgue measure on the fixed parameter cube. -/
noncomputable abbrev acousticAverageBox : Measure AcousticAverageCoordinates :=
  let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
  m.prod (m.prod m)

/-- The angular translation with velocity given in Cartesian coordinates before quotienting. -/
@[expose] noncomputable def acousticAngleStep (p : ℝ) (v : ℝ × ℝ) (t : ℝ) :
    AddCircle p × AddCircle p :=
  (↑(t * v.1), ↑(t * v.2))

private theorem continuous_acousticAngleStep (p : ℝ) (v : ℝ × ℝ) :
    Continuous (acousticAngleStep p v) := by
  exact ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
    ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))

/-- The radial and angular displacement at widths `τ`, `τ`, and `τ * η`. -/
@[expose] noncomputable def acousticAverageStep (p : ℝ) (v w : ℝ × ℝ) (τ η : ℝ)
    (q : AcousticAverageCoordinates) : AcousticCylinder p :=
  (τ * q.1, acousticAngleStep p v (τ * q.2.1) + acousticAngleStep p w (τ * η * q.2.2))

private theorem continuous_acousticAverageStep (p : ℝ) (v w : ℝ × ℝ) (τ η : ℝ) :
    Continuous (acousticAverageStep p v w τ η) := by
  unfold acousticAverageStep
  have hv := continuous_acousticAngleStep p v
  have hw := continuous_acousticAngleStep p w
  fun_prop

/-- Composition of the radial average with the periodized angular product average.
The vectors `v` and `w` can be the parallel and perpendicular unit vectors of any angular flow. -/
@[expose] noncomputable def acousticDirectionalAverage {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (f : AcousticCylinder p → ℝ) (z : AcousticCylinder p) : ℝ :=
  ∫ q, (k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2)) *
    f (z + acousticAverageStep p v w τ η q) ∂acousticAverageBox

/-- Multiplication commutator of the directional average, evaluated on an input field. -/
@[expose] noncomputable def acousticAverageCommutator {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (b f : AcousticCylinder p → ℝ) (z : AcousticCylinder p) : ℝ :=
  acousticDirectionalAverage k v w τ η (fun y ↦ b y * f y) z -
    b z * acousticDirectionalAverage k v w τ η f z

/-- Lipschitz bounds along radial lines and the two angular translation flows. -/
structure AcousticDirectionalLipschitz {p : ℝ} (v w : ℝ × ℝ)
    (Lx Ll Lt : ℝ≥0) (b : AcousticCylinder p → ℝ) : Prop where
  /-- Bound on the radial slices. -/
  radial : ∀ θ, LipschitzWith Lx (fun x ↦ b (x, θ))
  /-- Bound along the longitudinal flow. -/
  longitudinal : ∀ z t, |b (z + (0, acousticAngleStep p v t)) - b z| ≤ Ll * |t|
  /-- Bound along the transverse flow. -/
  transverse : ∀ z t, |b (z + (0, acousticAngleStep p w t)) - b z| ≤ Lt * |t|

/-- A continuous radial derivative can be specified by its ordinary derivatives on slices. -/
@[expose] def IsAcousticRadialDerivative {p : ℝ} (f fx : AcousticCylinder p → ℝ) : Prop :=
  ∀ z, HasDerivAt (fun x ↦ f (x, z.2)) (fx z) z.1

private theorem acousticAverageBox_univ : acousticAverageBox univ = 8 := by
  simp only [acousticAverageBox, Measure.prod_prod, ← univ_prod_univ]
  simp [Measure.restrict_apply, Real.volume_Icc]
  norm_num

private theorem acousticAverageBox_ae :
    ∀ᵐ q ∂acousticAverageBox, q ∈ Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  simp only [acousticAverageBox, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))

private theorem integrable_acousticAverageBox {g : AcousticAverageCoordinates → ℝ}
    (hg : Continuous g) : Integrable g acousticAverageBox := by
  simp only [acousticAverageBox, Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

private theorem sq_integral_acousticAverageBox_le {g : AcousticAverageCoordinates → ℝ}
    (hg : Continuous g) :
    (∫ q, g q ∂acousticAverageBox) ^ 2 ≤ 8 * ∫ q, (g q) ^ 2 ∂acousticAverageBox := by
  let a := (∫ q, g q ∂acousticAverageBox) / 8
  have hi := integrable_acousticAverageBox hg
  have hi2 : Integrable (fun q ↦ g q ^ 2) acousticAverageBox :=
    integrable_acousticAverageBox (hg.pow 2)
  have hc : Integrable (fun _ : AcousticAverageCoordinates ↦ a ^ 2) acousticAverageBox :=
    integrable_acousticAverageBox continuous_const
  have h := integral_nonneg (μ := acousticAverageBox) (fun q ↦ sq_nonneg (g q - a))
  have hEq : (∫ q, (g q - a) ^ 2 ∂acousticAverageBox) =
      (∫ q, g q ^ 2 ∂acousticAverageBox) - (2 * a) * (∫ q, g q ∂acousticAverageBox) +
        8 * a ^ 2 := by
    calc
      _ = ∫ q, (g q ^ 2 - (2 * a) * g q) + a ^ 2 ∂acousticAverageBox := by
        congr 1
        funext q
        ring
      _ = _ := by
        have hi3 := hi.const_mul (2 * a)
        have ha := integral_add (hi2.sub hi3) hc
        have hs := integral_sub hi2 hi3
        simp only [Pi.sub_apply] at ha hs
        rw [ha, hs, integral_const_mul, integral_const, measureReal_def, acousticAverageBox_univ]
        norm_num
  rw [hEq] at h
  dsimp [a] at h
  linarith only [h]

private theorem eLpNorm_boxIntegral_le {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    {G : X × AcousticAverageCoordinates → ℝ} {f : X → ℝ}
    {T : X × AcousticAverageCoordinates → X} {A : ℝ}
    (hG : Continuous G) (hf : Continuous f) (hT : Continuous T)
    (hpres : ∀ q, MeasurePreserving (fun z ↦ T (z, q)) μ μ) (hA : 0 ≤ A)
    (hbound : ∀ z, ∀ᵐ q ∂acousticAverageBox, |G (z, q)| ≤ A * |f (T (z, q))|) :
    eLpNorm (fun z ↦ ∫ q, G (z, q) ∂acousticAverageBox) 2 μ ≤
      ENNReal.ofReal (8 * A) * eLpNorm f 2 μ := by
  let F : X × AcousticAverageCoordinates → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (f (T z) ^ 2)
  have hF : Measurable F := ((hf.comp hT).pow 2).measurable.ennreal_ofReal
  have hM : StronglyMeasurable (fun z ↦ ∫ q, G (z, q) ∂acousticAverageBox) :=
    hG.stronglyMeasurable.integral_prod_right'
  have hpoint (z : X) :
      ENNReal.ofReal ((∫ q, G (z, q) ∂acousticAverageBox) ^ 2) ≤
        ENNReal.ofReal (8 * A ^ 2) * ∫⁻ q, F (z, q) ∂acousticAverageBox := by
    have hGz : Continuous (fun q ↦ G (z, q)) := hG.comp (continuous_const.prodMk continuous_id)
    have hFz : Continuous (fun q ↦ f (T (z, q))) :=
      (hf.comp hT).comp (continuous_const.prodMk continuous_id)
    have hiG := integrable_acousticAverageBox (hGz.pow 2)
    have hiF : Integrable (fun q ↦ f (T (z, q)) ^ 2) acousticAverageBox :=
      integrable_acousticAverageBox (hFz.pow 2)
    have hle : (∫ q, G (z, q) ^ 2 ∂acousticAverageBox) ≤
        ∫ q, A ^ 2 * f (T (z, q)) ^ 2 ∂acousticAverageBox := by
      refine integral_mono_ae hiG (hiF.const_mul _) ((hbound z).mono fun q hq ↦ ?_)
      have hh := pow_le_pow_left₀ (abs_nonneg _) hq 2
      rwa [mul_pow, sq_abs, sq_abs] at hh
    rw [integral_const_mul] at hle
    have hh := (sq_integral_acousticAverageBox_le hGz).trans
      (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 8))
    rw [← mul_assoc] at hh
    have hh' := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * A ^ 2),
      ofReal_integral_eq_lintegral_ofReal hiF (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hh'
    exact hh'
  have htotal :
      (∫⁻ z, ENNReal.ofReal ((∫ q, G (z, q) ∂acousticAverageBox) ^ 2) ∂μ) ≤
        ENNReal.ofReal ((8 * A) ^ 2) * ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (8 * A ^ 2) * ∫⁻ q, F (z, q) ∂acousticAverageBox ∂μ :=
        lintegral_mono hpoint
      _ = _ := by
        rw [lintegral_const_mul _ hF.lintegral_prod_right', ← lintegral_prod F hF.aemeasurable,
          lintegral_prod_symm F hF.aemeasurable]
        have he (q : AcousticAverageCoordinates) :
            (∫⁻ z, F (z, q) ∂μ) = ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ :=
          (hpres q).lintegral_comp ((hf.pow 2).measurable.ennreal_ofReal)
        simp_rw [he, lintegral_const, acousticAverageBox_univ]
        rw [mul_left_comm, mul_comm (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ)]
        have hc : ENNReal.ofReal (8 * A ^ 2) * 8 = ENNReal.ofReal ((8 * A) ^ 2) := by
          rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [hc]
  have hsq (u : ℝ) : ‖u‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (u ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hM.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
      hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, hsq]
  calc
    _ ≤ (ENNReal.ofReal ((8 * A) ^ 2) * ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ) ^
        (1 / 2 : ℝ) := ENNReal.rpow_le_rpow htotal (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_pow (by positivity : 0 ≤ 8 * A), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num

private theorem acousticAverageCommutator_eq_integral {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {b f : AcousticCylinder p → ℝ} (hb : Continuous b) (hf : Continuous f)
    (z : AcousticCylinder p) :
    acousticAverageCommutator k v w τ η b f z =
      ∫ q, (k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2)) *
        ((b (z + acousticAverageStep p v w τ η q) - b z) *
          f (z + acousticAverageStep p v w τ η q)) ∂acousticAverageBox := by
  have hk := k.contDiff.continuous
  have hs := continuous_acousticAverageStep p v w τ η
  unfold acousticAverageCommutator acousticDirectionalAverage
  rw [← integral_const_mul, ← integral_sub]
  · congr 1
    funext q
    ring
  · exact integrable_acousticAverageBox (by fun_prop)
  · exact integrable_acousticAverageBox (by fun_prop)

private theorem acoustic_radial_ibp (k : AcousticAverageProfile)
    {B B' U U' : ℝ → ℝ} (hB : ∀ r, HasDerivAt B (B' r) r)
    (hU : ∀ r, HasDerivAt U (U' r) r)
    (hB' : Continuous B') (hU' : Continuous U') :
    (∫ r in Icc (-1) 1, k.toFun r * B r * U' r) =
      - ∫ r in Icc (-1) 1, (deriv k.toFun r * B r + k.toFun r * B' r) * U r := by
  have hD := k.contDiff.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hkc := k.contDiff.continuous
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun r ↦ (hB r).continuousAt
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun r ↦ (hU r).continuousAt
  have hk0 (r : ℝ) (hr : r ∉ Ioo (-1 : ℝ) 1) : k.toFun r = 0 :=
    by
      by_contra h
      exact hr (k.support_subset h)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-1 : ℝ)) (b := 1)
    (u := fun r ↦ k.toFun r * B r) (u' := fun r ↦ deriv k.toFun r * B r + k.toFun r * B' r)
    (v := U) (v' := U') (hkc.mul hBc).continuousOn hUc.continuousOn
    (fun r _ ↦ ((k.contDiff.differentiable (by norm_num) r).hasDerivAt.mul (hB r)))
    (fun r _ ↦ hU r)
    (((hD.mul hBc).add (hkc.mul hB')).intervalIntegrable _ _) (hU'.intervalIntegrable _ _)
  rw [hk0 1 (by simp), hk0 (-1) (by simp), zero_mul, zero_mul, zero_mul, zero_mul,
    sub_self, zero_sub] at hi
  simpa only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc] using hi

private theorem acoustic_radial_slice_ibp {p : ℝ} (k : AcousticAverageProfile)
    {τ : ℝ} (hτ : 0 < τ) {b bx f fx : AcousticCylinder p → ℝ}
    (hbx : Continuous bx) (hfx : Continuous fx)
    (hbD : IsAcousticRadialDerivative b bx) (hfD : IsAcousticRadialDerivative f fx)
    (x : ℝ) (θ : AddCircle p × AddCircle p) (c a : ℝ) :
    (∫ r in Icc (-1) 1, (k.toFun r * a) *
      ((b (x + τ * r, θ) - c) * fx (x + τ * r, θ))) =
    ∫ r in Icc (-1) 1, - (a *
      (deriv k.toFun r / τ * (b (x + τ * r, θ) - c) +
        k.toFun r * bx (x + τ * r, θ))) * f (x + τ * r, θ) := by
  have hl (r : ℝ) : HasDerivAt (fun s : ℝ ↦ x + τ * s) τ r := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id r).const_mul τ).const_add x
  have hb (r : ℝ) : HasDerivAt (fun s ↦ b (x + τ * s, θ) - c)
      (bx (x + τ * r, θ) * τ) r := by
    have hh := hbD (x + τ * r, θ)
    change HasDerivAt (fun t ↦ b (t, θ)) _ (x + τ * r) at hh
    simpa only [Function.comp_apply] using (hh.comp r (hl r)).sub_const c
  have hf (r : ℝ) : HasDerivAt (fun s ↦ f (x + τ * s, θ))
      (fx (x + τ * r, θ) * τ) r := by
    have hh := hfD (x + τ * r, θ)
    change HasDerivAt (fun t ↦ f (t, θ)) _ (x + τ * r) at hh
    simpa only [Function.comp_apply, sub_zero] using (hh.comp r (hl r)).sub_const (0 : ℝ)
  have hi := acoustic_radial_ibp k hb hf (by fun_prop) (by fun_prop)
  calc
    _ = (a / τ) * ∫ r in Icc (-1) 1, k.toFun r * (b (x + τ * r, θ) - c) *
        (fx (x + τ * r, θ) * τ) := by
      rw [← integral_const_mul]
      congr 1
      funext r
      field_simp
    _ = _ := by
      rw [hi, mul_neg, ← neg_mul, ← integral_const_mul]
      congr 1
      funext r
      field_simp

/-- Radial integration by parts puts the commutator on the undifferentiated input.
The width loss is confined to the derivative of the radial profile. -/
theorem acoustic_average_commutator_radial_eq_integral {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) {τ η : ℝ} (hτ : 0 < τ)
    {b bx f fx : AcousticCylinder p → ℝ} (hb : Continuous b) (hbx : Continuous bx)
    (hf : Continuous f) (hfx : Continuous fx)
    (hbD : IsAcousticRadialDerivative b bx) (hfD : IsAcousticRadialDerivative f fx)
    (z : AcousticCylinder p) :
    acousticAverageCommutator k v w τ η b fx z =
      ∫ q, - ((k.toFun q.2.1 * k.toFun q.2.2) *
        (deriv k.toFun q.1 / τ * (b (z + acousticAverageStep p v w τ η q) - b z) +
          k.toFun q.1 * bx (z + acousticAverageStep p v w τ η q))) *
        f (z + acousticAverageStep p v w τ η q) ∂acousticAverageBox := by
  have hs := continuous_acousticAverageStep p v w τ η
  have hk := k.contDiff.continuous
  have hD := k.contDiff.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  rw [acousticAverageCommutator_eq_integral k v w τ η hb hfx]
  unfold acousticAverageBox
  rw [integral_prod_symm _ (integrable_acousticAverageBox (by fun_prop)),
    integral_prod_symm _ (integrable_acousticAverageBox (by fun_prop))]
  congr 1
  funext q
  exact acoustic_radial_slice_ibp k hτ hbx hfx hbD hfD z.1
    (z.2 + (acousticAngleStep p v (τ * q.1) + acousticAngleStep p w (τ * η * q.2)))
    (b z) (k.toFun q.1 * k.toFun q.2)

private theorem AcousticDirectionalLipschitz.sub_le {p : ℝ} {v w : ℝ × ℝ}
    {Lx Ll Lt : ℝ≥0} {b : AcousticCylinder p → ℝ}
    (hb : AcousticDirectionalLipschitz v w Lx Ll Lt b)
    (z : AcousticCylinder p) (r s t : ℝ) :
    |b (z + (r, acousticAngleStep p v s + acousticAngleStep p w t)) - b z| ≤
      Lx * |r| + Ll * |s| + Lt * |t| := by
  let zv := z + (0, acousticAngleStep p v s)
  let zw := zv + (0, acousticAngleStep p w t)
  let y : AcousticCylinder p := zw + (r, 0)
  have hy : y = z + (r, acousticAngleStep p v s + acousticAngleStep p w t) := by
    simp [y, zw, zv, Prod.add_def, add_assoc]
  have hx : |b y - b zw| ≤ Lx * |r| := by
    have h := (hb.radial zw.2).dist_le_mul (zw.1 + r) zw.1
    simpa [y, Prod.add_def, Real.dist_eq] using h
  have hv : |b zv - b z| ≤ Ll * |s| := hb.longitudinal z s
  have hw : |b zw - b zv| ≤ Lt * |t| := hb.transverse zv t
  rw [← hy, show b y - b z = (b y - b zw) + ((b zv - b z) + (b zw - b zv)) by ring]
  calc
    _ ≤ |b y - b zw| + |(b zv - b z) + (b zw - b zv)| := abs_add_le _ _
    _ ≤ |b y - b zw| + (|b zv - b z| + |b zw - b zv|) :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := by linarith only [hx, hv, hw]

private theorem AcousticDirectionalLipschitz.radialDerivative_le {p : ℝ}
    {v w : ℝ × ℝ} {Lx Ll Lt : ℝ≥0} {b bx : AcousticCylinder p → ℝ}
    (hb : AcousticDirectionalLipschitz v w Lx Ll Lt b)
    (hbD : IsAcousticRadialDerivative b bx) (z : AcousticCylinder p) :
    |bx z| ≤ Lx := by
  have h := norm_deriv_le_of_lipschitz (x₀ := z.1) (hb.radial z.2)
  rwa [(hbD z).deriv, Real.norm_eq_abs] at h

private theorem AcousticAverageProfile.exists_bound (k : AcousticAverageProfile) :
    ∃ K ≥ (1 : ℝ), ∀ r ∈ Icc (-1 : ℝ) 1, |k.toFun r| ≤ K ∧ |deriv k.toFun r| ≤ K := by
  have hk := k.contDiff.continuous
  have hd := k.contDiff.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hk.abs.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hd.abs.continuousOn
  exact ⟨max 1 (max A B), le_max_left _ _, fun r hr ↦
    ⟨(hA (mem_image_of_mem _ hr)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB (mem_image_of_mem _ hr)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

private theorem acoustic_radial_kernel_bound {p : ℝ}
    (k : AcousticAverageProfile) {v w : ℝ × ℝ} {τ η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η)
    {Lx Ll Lt : ℝ≥0} {b bx : AcousticCylinder p → ℝ}
    (hL : AcousticDirectionalLipschitz v w Lx Ll Lt b) (hbD : IsAcousticRadialDerivative b bx)
    {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ r ∈ Icc (-1 : ℝ) 1, |k.toFun r| ≤ K ∧ |deriv k.toFun r| ≤ K)
    (z : AcousticCylinder p) {q : AcousticAverageCoordinates}
    (hq : q ∈ Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)) :
    |(k.toFun q.2.1 * k.toFun q.2.2) *
      (deriv k.toFun q.1 / τ * (b (z + acousticAverageStep p v w τ η q) - b z) +
        k.toFun q.1 * bx (z + acousticAverageStep p v w τ η q))| ≤
      2 * K ^ 3 * ((Lx : ℝ) + Ll + η * Lt) := by
  let y := z + acousticAverageStep p v w τ η q
  let L : ℝ := Lx + Ll + η * Lt
  have hLn : 0 ≤ L := by dsimp [L]; positivity
  have hLx : (Lx : ℝ) ≤ L := le_add_of_nonneg_right (by positivity) |>.trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ η * (Lt : ℝ)))
  have hr : |q.1| ≤ 1 := abs_le.mpr hq.1
  have hs : |q.2.1| ≤ 1 := abs_le.mpr hq.2.1
  have ht : |q.2.2| ≤ 1 := abs_le.mpr hq.2.2
  have hd : |b y - b z| ≤ τ * L := by
    have h := hL.sub_le z (τ * q.1) (τ * q.2.1) (τ * η * q.2.2)
    simp only [abs_mul, abs_of_pos hτ, abs_of_nonneg hη] at h
    calc
      _ ≤ (Lx : ℝ) * (τ * |q.1|) + Ll * (τ * |q.2.1|) +
          Lt * (τ * η * |q.2.2|) := h
      _ ≤ (Lx : ℝ) * (τ * 1) + Ll * (τ * 1) + Lt * (τ * η * 1) := by
        gcongr
      _ = τ * L := by dsimp [L]; ring
  have hDx := hL.radialDerivative_le hbD y
  change |(k.toFun q.2.1 * k.toFun q.2.2) *
    (deriv k.toFun q.1 / τ * (b y - b z) + k.toFun q.1 * bx y)| ≤ 2 * K ^ 3 * L
  rw [abs_mul, abs_mul]
  have hins :
      |deriv k.toFun q.1 / τ * (b y - b z) + k.toFun q.1 * bx y| ≤ K * L + K * L := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hτ]
    calc
      _ ≤ (K / τ) * (τ * L) + K * L := by
        gcongr
        · exact (hk _ hq.1).2
        · exact (hk _ hq.1).1
        · exact hDx.trans hLx
      _ = _ := by field_simp
  calc
    _ ≤ (K * K) * (K * L + K * L) := by
      gcongr
      · exact (hk _ hq.2.1).1
      · exact (hk _ hq.2.2).1
    _ = _ := by ring

/-- The radial commutator is bounded on smooth inputs in the (L^2) norm of the
undifferentiated field. The same profile constant works for both widths and all coefficient
fields, and the transverse Lipschitz bound is multiplied by the width ratio. -/
theorem exists_eLpNorm_acoustic_average_commutator_radial_le
    (k : AcousticAverageProfile) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ} [Fact (0 < p)] (v w : ℝ × ℝ) {τ η : ℝ},
      0 < τ → 0 < η → ∀ {Lx Ll Lt : ℝ≥0} {b bx f fx : AcousticCylinder p → ℝ},
      Continuous b → Continuous bx → Continuous f → Continuous fx →
      IsAcousticRadialDerivative b bx → IsAcousticRadialDerivative f fx →
      AcousticDirectionalLipschitz v w Lx Ll Lt b →
      eLpNorm (acousticAverageCommutator k v w τ η b fx) 2 (acousticCylinderMeasure p) ≤
        ENNReal.ofReal (C * ((Lx : ℝ) + Ll + η * Lt)) *
          eLpNorm f 2 (acousticCylinderMeasure p) := by
  obtain ⟨K, hK, hk⟩ := k.exists_bound
  refine ⟨16 * K ^ 3, by positivity, ?_⟩
  intro p hp v w τ η hτ hη Lx Ll Lt b bx f fx hb hbx hf hfx hbD hfD hL
  let T : AcousticCylinder p × AcousticAverageCoordinates → AcousticCylinder p :=
    fun zq ↦ zq.1 + acousticAverageStep p v w τ η zq.2
  let G : AcousticCylinder p × AcousticAverageCoordinates → ℝ := fun zq ↦
    - ((k.toFun zq.2.2.1 * k.toFun zq.2.2.2) *
        (deriv k.toFun zq.2.1 / τ * (b (T zq) - b zq.1) + k.toFun zq.2.1 * bx (T zq))) *
      f (T zq)
  have hs := continuous_acousticAverageStep p v w τ η
  have hT : Continuous T := continuous_fst.add (hs.comp continuous_snd)
  have hkc := k.contDiff.continuous
  have hkd := k.contDiff.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hG : Continuous G := by unfold G; fun_prop
  have heq : acousticAverageCommutator k v w τ η b fx =
      fun z ↦ ∫ q, G (z, q) ∂acousticAverageBox := by
    funext z
    exact acoustic_average_commutator_radial_eq_integral k v w hτ hb hbx hf hfx hbD hfD z
  have hpres (q : AcousticAverageCoordinates) :
      MeasurePreserving (fun z ↦ T (z, q)) (acousticCylinderMeasure p) (acousticCylinderMeasure p) :=
    by
      change MeasurePreserving (fun z : AcousticCylinder p ↦ z + acousticAverageStep p v w τ η q)
        (acousticCylinderMeasure p) (acousticCylinderMeasure p)
      let d := acousticAverageStep p v w τ η q
      exact (measurePreserving_add_right (volume : Measure ℝ) d.1).prod
        ((measurePreserving_add_right AddCircle.haarAddCircle d.2.1).prod
          (measurePreserving_add_right AddCircle.haarAddCircle d.2.2))
  let A : ℝ := 2 * K ^ 3 * ((Lx : ℝ) + Ll + η * Lt)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound (z : AcousticCylinder p) :
      ∀ᵐ q ∂acousticAverageBox, |G (z, q)| ≤ A * |f (T (z, q))| := by
    filter_upwards [acousticAverageBox_ae] with q hq
    dsimp [G, T]
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right
      (acoustic_radial_kernel_bound k hτ hη.le hL hbD (by positivity) hk z hq) (abs_nonneg _)
  rw [heq]
  have hCA : 8 * A = (16 * K ^ 3) * ((Lx : ℝ) + Ll + η * Lt) := by
    dsimp [A]
    ring
  simpa only [hCA] using eLpNorm_boxIntegral_le hG hf hT hpres hA hbound

/-- Derivative along a translation flow, specified on each translated line. For the radial
flow take `a t = (t, 0)` and for the longitudinal flow take
`a t = (0, acousticAngleStep p v t)`. -/
@[expose] def IsAcousticFlowDerivative {p : ℝ} (a : ℝ → AcousticCylinder p)
    (f df : AcousticCylinder p → ℝ) : Prop :=
  ∀ z t, HasDerivAt (fun s ↦ f (z + a s)) (df (z + a t)) t

private theorem hasDerivAt_acoustic_boxIntegral
    {F F' : ℝ × AcousticAverageCoordinates → ℝ}
    (hF : Continuous F) (hF' : Continuous F')
    (hD : ∀ t q, HasDerivAt (fun s ↦ F (s, q)) (F' (t, q)) t) :
    HasDerivAt (fun t ↦ ∫ q, F (t, q) ∂acousticAverageBox)
      (∫ q, F' (0, q) ∂acousticAverageBox) 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).bddAbove_image
      hF'.norm.continuousOn
  have hFslice (t : ℝ) : Continuous (fun q ↦ F (t, q)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hF'slice : Continuous (fun q ↦ F' (0, q)) :=
    hF'.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t ↦ (hFslice t).aestronglyMeasurable)
    (integrable_acousticAverageBox (hFslice 0)) hF'slice.aestronglyMeasurable
    (bound := fun _ ↦ M) ?_ (integrable_acousticAverageBox continuous_const)
    (Eventually.of_forall fun q t _ ↦ hD t q)).2
  exact acousticAverageBox_ae.mono fun q hq t ht ↦
    hM (mem_image_of_mem _ ⟨Ioo_subset_Icc_self ht, hq⟩)

/-- A derivative along the radial or longitudinal translation differentiates either the
coefficient or the input of the commutator. -/
theorem hasDerivAt_acoustic_average_commutator {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {a : ℝ → AcousticCylinder p} (ha : Continuous a) (ha0 : a 0 = 0)
    {b db g dg : AcousticCylinder p → ℝ}
    (hb : Continuous b) (hdb : Continuous db) (hg : Continuous g) (hdg : Continuous dg)
    (hbD : IsAcousticFlowDerivative a b db) (hgD : IsAcousticFlowDerivative a g dg)
    (z : AcousticCylinder p) :
    HasDerivAt (fun t ↦ acousticAverageCommutator k v w τ η b g (z + a t))
      (acousticAverageCommutator k v w τ η b dg z +
        acousticAverageCommutator k v w τ η db g z) 0 := by
  let W (q : AcousticAverageCoordinates) := k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2)
  let Z (t : ℝ) := z + a t
  let S := acousticAverageStep p v w τ η
  let F : ℝ × AcousticAverageCoordinates → ℝ := fun tq ↦
    W tq.2 * ((b (Z tq.1 + S tq.2) - b (Z tq.1)) * g (Z tq.1 + S tq.2))
  let F' : ℝ × AcousticAverageCoordinates → ℝ := fun tq ↦
    W tq.2 * ((b (Z tq.1 + S tq.2) - b (Z tq.1)) * dg (Z tq.1 + S tq.2) +
      (db (Z tq.1 + S tq.2) - db (Z tq.1)) * g (Z tq.1 + S tq.2))
  have hk := k.contDiff.continuous
  have hW : Continuous W := by unfold W; fun_prop
  have hZ : Continuous Z := continuous_const.add ha
  have hS : Continuous S := continuous_acousticAverageStep p v w τ η
  have hF : Continuous F := by unfold F; fun_prop
  have hF' : Continuous F' := by unfold F'; fun_prop
  have hD (t : ℝ) (q : AcousticAverageCoordinates) :
      HasDerivAt (fun s ↦ F (s, q)) (F' (t, q)) t := by
    have hz (s : ℝ) : z + S q + a s = Z s + S q := by
      dsimp only [Z]
      abel
    have hyb := hbD (z + S q) t
    have hyg := hgD (z + S q) t
    simp_rw [hz] at hyb hyg
    have h := HasDerivAt.const_mul (W q) ((hyb.sub (hbD z t)).mul hyg)
    convert h using 1
    simp only [F', Z, Pi.sub_apply]
    ring
  have h := hasDerivAt_acoustic_boxIntegral hF hF' hD
  have hEq : (fun t ↦ acousticAverageCommutator k v w τ η b g (z + a t)) =
      fun t ↦ ∫ q, F (t, q) ∂acousticAverageBox := by
    funext t
    exact acousticAverageCommutator_eq_integral k v w τ η hb hg _
  have hEq' : acousticAverageCommutator k v w τ η b dg z +
      acousticAverageCommutator k v w τ η db g z = ∫ q, F' (0, q) ∂acousticAverageBox := by
    rw [acousticAverageCommutator_eq_integral k v w τ η hb hdg,
      acousticAverageCommutator_eq_integral k v w τ η hdb hg, ← integral_add]
    · congr 1
      funext q
      simp only [F', Z, ha0, add_zero, W, S]
      ring
    · exact integrable_acousticAverageBox (by
        have hstep := continuous_acousticAverageStep p v w τ η
        fun_prop)
    · exact integrable_acousticAverageBox (by
        have hstep := continuous_acousticAverageStep p v w τ η
        fun_prop)
  rw [hEq, hEq']
  exact h

/-- The periodized product kernel as a measure on the cylinder. Its radial marginal has width
`τ`, and its angular part is pushed through the two circle quotients after directional scaling. -/
@[expose] noncomputable def acousticPeriodicKernel (p : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ) : Measure (AcousticCylinder p) :=
  (acousticAverageBox.withDensity
    (fun q ↦ ENNReal.ofReal (k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2)))).map
      (acousticAverageStep p v w τ η)

/-- The lifted formula for the average equals integration against the periodized product
kernel. -/
theorem acoustic_directional_average_eq_integral_periodicKernel {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {f : AcousticCylinder p → ℝ} (hf : Continuous f) (z : AcousticCylinder p) :
    acousticDirectionalAverage k v w τ η f z =
      ∫ d, f (z + d) ∂acousticPeriodicKernel p k v w τ η := by
  have hk := k.contDiff.continuous
  have hw : Continuous (fun q : AcousticAverageCoordinates ↦
      k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2)) := by fun_prop
  have ht : Continuous (fun d : AcousticCylinder p ↦ f (z + d)) := by fun_prop
  rw [acousticPeriodicKernel, integral_map (continuous_acousticAverageStep p v w τ η).measurable.aemeasurable
    ht.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
      hw.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [acousticDirectionalAverage, smul_eq_mul,
    ENNReal.toReal_ofReal (mul_nonneg (k.nonneg _) (mul_nonneg (k.nonneg _) (k.nonneg _)))]

private noncomputable def acousticRadialSteklov {p : ℝ} (b : AcousticCylinder p → ℝ)
    (h : ℝ) (z : AcousticCylinder p) : ℝ :=
  ∫ s in (0 : ℝ)..1, b (z.1 + h * s, z.2)

private theorem continuous_acousticRadialSteklov {p : ℝ} {b : AcousticCylinder p → ℝ}
    (hb : Continuous b) {M : ℝ} (hM : ∀ z, |b z| ≤ M) :
    Continuous (fun hz : ℝ × AcousticCylinder p ↦ acousticRadialSteklov b hz.1 hz.2) := by
  unfold acousticRadialSteklov
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
    (continuous_const.intervalIntegrable _ _) ?_
  · intro hz
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact fun hz ↦ Eventually.of_forall fun s _ ↦ by rw [Real.norm_eq_abs]; exact hM _
  · exact Eventually.of_forall fun s ↦ by fun_prop

private theorem acousticRadialSteklov_zero {p : ℝ} (b : AcousticCylinder p → ℝ)
    (z : AcousticCylinder p) : acousticRadialSteklov b 0 z = b z := by
  simp [acousticRadialSteklov]

private theorem acousticRadialSteklov_radialDerivative {p : ℝ}
    {b : AcousticCylinder p → ℝ} (hb : Continuous b) {h : ℝ} (hh : h ≠ 0) :
    IsAcousticRadialDerivative (acousticRadialSteklov b h)
      (fun z ↦ h⁻¹ * (b (z.1 + h, z.2) - b z)) := by
  intro z
  let g : ℝ → ℝ := fun x ↦ b (x, z.2)
  have hg : Continuous g := by unfold g; fun_prop
  let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  have hG (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hEq (x : ℝ) : acousticRadialSteklov b h (x, z.2) = h⁻¹ * (G (x + h) - G x) := by
    unfold acousticRadialSteklov G
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    simpa only [g, Prod.fst, Prod.snd, mul_zero, zero_add, add_zero, mul_one, add_comm, smul_eq_mul]
      using intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) g hh x
  simp_rw [hEq]
  have hShift : HasDerivAt (fun x ↦ x + h) 1 z.1 := by
    simpa only [id_eq] using (hasDerivAt_id z.1).add_const h
  have hComp := (hG (z.1 + h)).comp z.1 hShift
  simpa only [Function.comp_apply, Pi.sub_apply, mul_one, g] using ((hComp.sub (hG z.1)).const_mul h⁻¹)

private theorem acousticRadialSteklov_sub_le {p : ℝ} {b : AcousticCylinder p → ℝ}
    (hb : Continuous b) (h : ℝ) (y z : AcousticCylinder p) (A : ℝ)
    (hA : ∀ s, |b (y.1 + h * s, y.2) - b (z.1 + h * s, z.2)| ≤ A) :
    |acousticRadialSteklov b h y - acousticRadialSteklov b h z| ≤ A := by
  have hy : Continuous (fun s : ℝ ↦ b (y.1 + h * s, y.2)) := by fun_prop
  have hz : Continuous (fun s : ℝ ↦ b (z.1 + h * s, z.2)) := by fun_prop
  simp only [acousticRadialSteklov, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← integral_sub (hy.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    (hz.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self), ← Real.norm_eq_abs]
  simpa [measureReal_def, Measure.restrict_apply, Real.volume_Ioc] using
    (norm_integral_le_of_norm_le_const (μ := (volume : Measure ℝ).restrict (Ioc 0 1))
      (f := fun s ↦ b (y.1 + h * s, y.2) - b (z.1 + h * s, z.2)) (C := A)
      (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hA s))

private theorem AcousticDirectionalLipschitz.steklov {p : ℝ} {v w : ℝ × ℝ}
    {Lx Ll Lt : ℝ≥0} {b : AcousticCylinder p → ℝ}
    (hL : AcousticDirectionalLipschitz v w Lx Ll Lt b) (hb : Continuous b) (h : ℝ) :
    AcousticDirectionalLipschitz v w Lx Ll Lt (acousticRadialSteklov b h) := by
  constructor
  · intro θ
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Real.dist_eq]
    refine acousticRadialSteklov_sub_le hb h (x, θ) (y, θ) _ fun s ↦ ?_
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using
      (hL.radial θ).dist_le_mul (x + h * s) (y + h * s)
  · intro z t
    refine acousticRadialSteklov_sub_le hb h _ z _ fun s ↦ ?_
    simpa only [Prod.add_def, add_zero] using hL.longitudinal (z.1 + h * s, z.2) t
  · intro z t
    refine acousticRadialSteklov_sub_le hb h _ z _ fun s ↦ ?_
    simpa only [Prod.add_def, add_zero] using hL.transverse (z.1 + h * s, z.2) t

/-- The width-independent estimate extends to bounded directional Lipschitz coefficients by
radial Steklov approximation, without a classical differentiability assumption on the
coefficient. The estimate acts on continuously radially differentiable inputs. -/
theorem exists_eLpNorm_acoustic_average_commutator_radial_le_of_lipschitz
    (k : AcousticAverageProfile) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ} [Fact (0 < p)] (v w : ℝ × ℝ) {τ η : ℝ},
      0 < τ → 0 < η → ∀ {Lx Ll Lt : ℝ≥0} {b f fx : AcousticCylinder p → ℝ},
      Continuous b → (∃ M : ℝ, ∀ z, |b z| ≤ M) → Continuous f → Continuous fx →
      IsAcousticRadialDerivative f fx → AcousticDirectionalLipschitz v w Lx Ll Lt b →
      eLpNorm (acousticAverageCommutator k v w τ η b fx) 2 (acousticCylinderMeasure p) ≤
        ENNReal.ofReal (C * ((Lx : ℝ) + Ll + η * Lt)) *
          eLpNorm f 2 (acousticCylinderMeasure p) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_acoustic_average_commutator_radial_le k
  refine ⟨C, hC, ?_⟩
  intro p hp v w τ η hτ hη Lx Ll Lt b f fx hb hbounded hf hfx hfD hL
  obtain ⟨M, hM⟩ := hbounded
  let bs := acousticRadialSteklov b
  have hbs : Continuous (fun hz : ℝ × AcousticCylinder p ↦ bs hz.1 hz.2) :=
    continuous_acousticRadialSteklov hb hM
  have hb0 (z : AcousticCylinder p) : bs 0 z = b z := acousticRadialSteklov_zero b z
  let W (q : AcousticAverageCoordinates) := k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2)
  let S := acousticAverageStep p v w τ η
  let H (r : ℝ) (z : AcousticCylinder p) (q : AcousticAverageCoordinates) :=
    W q * ((bs r (z + S q) - bs r z) * fx (z + S q))
  have hk := k.contDiff.continuous
  have hW : Continuous W := by unfold W; fun_prop
  have hS : Continuous S := continuous_acousticAverageStep p v w τ η
  have hcs (r : ℝ) : Continuous (bs r) := hbs.comp (continuous_const.prodMk continuous_id)
  have hH (r : ℝ) : Continuous (fun zq : AcousticCylinder p × AcousticAverageCoordinates ↦
      H r zq.1 zq.2) := by unfold H; fun_prop
  have hE (r : ℝ) : acousticAverageCommutator k v w τ η (bs r) fx =
      fun z ↦ ∫ q, H r z q ∂acousticAverageBox := by
    funext z
    exact acousticAverageCommutator_eq_integral k v w τ η (hcs r) hfx z
  have hE0 : acousticAverageCommutator k v w τ η b fx =
      fun z ↦ ∫ q, H 0 z q ∂acousticAverageBox := by
    have he : bs 0 = b := funext hb0
    simpa only [he] using hE 0
  have hBound (r : ℝ) (z : AcousticCylinder p) : |bs r z| ≤ M := by
    rw [← Real.norm_eq_abs]
    unfold bs acousticRadialSteklov
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa [measureReal_def, Measure.restrict_apply, Real.volume_Ioc] using
      (norm_integral_le_of_norm_le_const (μ := (volume : Measure ℝ).restrict (Ioc 0 1))
        (f := fun s ↦ b (z.1 + r * s, z.2)) (C := M)
        (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hM (z.1 + r * s, z.2)))
  rw [hE0]
  refine Lp.eLpNorm_le_of_ae_tendsto (f := fun r z ↦ ∫ q, H r z q ∂acousticAverageBox)
    (u := 𝓝[>] (0 : ℝ)) ?_ (fun r ↦ (hH r).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    ((hH 0).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have hbr : Continuous (fun z ↦ r⁻¹ * (b (z.1 + r, z.2) - b z)) := by fun_prop
    rw [← hE]
    exact h v w hτ hη (hcs r) hbr hf hfx (acousticRadialSteklov_radialDerivative hb hr'.ne')
      hfD (hL.steklov hb r)
  · refine Eventually.of_forall fun z ↦ ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q ↦ |W q| * ((M + M) * |fx (z + S q)|)) ?_ ?_
      (integrable_acousticAverageBox (by fun_prop)) ?_
    · exact Eventually.of_forall fun r ↦ ((hH r).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun r ↦ Eventually.of_forall fun q ↦ ?_
      simp only [H, Real.norm_eq_abs, abs_mul]
      gcongr
      exact (abs_sub _ _).trans (add_le_add (hBound _ _) (hBound _ _))
    · refine Eventually.of_forall fun q ↦ ContinuousAt.continuousWithinAt ?_
      have h (y : AcousticCylinder p) : Continuous (fun r ↦ bs r y) :=
        hbs.comp (continuous_id.prodMk continuous_const)
      exact (show Continuous (fun r ↦ H r z q) by unfold H; fun_prop).continuousAt

/-- One extra derivative of the radial commutator obeys the same width-independent estimate,
with the original Lipschitz bounds on the differentiated input term and the differentiated
coefficient bounds on the undifferentiated input term. This applies to both translation flows
in `IsAcousticFlowDerivative`. -/
theorem exists_eLpNorm_deriv_acoustic_average_commutator_radial_le
    (k : AcousticAverageProfile) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ} [Fact (0 < p)] (v w : ℝ × ℝ) {τ η : ℝ},
      0 < τ → 0 < η →
      ∀ {a : ℝ → AcousticCylinder p}, Continuous a → a 0 = 0 →
      ∀ {Lx Ll Lt Mx Ml Mt : ℝ≥0}
        {b db f fx df dfx : AcousticCylinder p → ℝ},
      Continuous b → Continuous db →
      (∃ M : ℝ, ∀ z, |b z| ≤ M) → (∃ M : ℝ, ∀ z, |db z| ≤ M) →
      Continuous f → Continuous fx → Continuous df → Continuous dfx →
      IsAcousticRadialDerivative f fx → IsAcousticRadialDerivative df dfx →
      IsAcousticFlowDerivative a b db → IsAcousticFlowDerivative a fx dfx →
      AcousticDirectionalLipschitz v w Lx Ll Lt b →
      AcousticDirectionalLipschitz v w Mx Ml Mt db →
      eLpNorm (fun z ↦ deriv (fun t ↦ acousticAverageCommutator k v w τ η b fx (z + a t)) 0)
          2 (acousticCylinderMeasure p) ≤
        ENNReal.ofReal (C * ((Lx : ℝ) + Ll + η * Lt)) * eLpNorm df 2 (acousticCylinderMeasure p) +
          ENNReal.ofReal (C * ((Mx : ℝ) + Ml + η * Mt)) * eLpNorm f 2 (acousticCylinderMeasure p) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_acoustic_average_commutator_radial_le_of_lipschitz k
  refine ⟨C, hC, ?_⟩
  intro p hp v w τ η hτ hη a ha ha0 Lx Ll Lt Mx Ml Mt b db f fx df dfx
    hb hdb hbB hdbB hf hfx hdf hdfx hfD hdfD hbY hfxY hL hM
  have he : (fun z ↦ deriv (fun t ↦ acousticAverageCommutator k v w τ η b fx (z + a t)) 0) =
      acousticAverageCommutator k v w τ η b dfx + acousticAverageCommutator k v w τ η db fx := by
    funext z
    exact (hasDerivAt_acoustic_average_commutator k v w τ η ha ha0 hb hdb hfx hdfx hbY hfxY z).deriv
  rw [he]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  exact
    (add_le_add (h v w hτ hη hb hbB hdf hdfx hdfD hL)
      (h v w hτ hη hdb hdbB hf hfx hfD hM))

/-- The product average preserves constants by the one-dimensional mass normalization. -/
theorem acoustic_directional_average_const {p : ℝ} (k : AcousticAverageProfile)
    (v w : ℝ × ℝ) (τ η c : ℝ) (z : AcousticCylinder p) :
    acousticDirectionalAverage k v w τ η (fun _ ↦ c) z = c := by
  have hmass : (∫ r in Icc (-1) 1, k.toFun r) = 1 := by
    have he : (∫ r in (univ : Set ℝ), k.toFun r) = ∫ r in Icc (-1) 1, k.toFun r := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) ?_
      intro x hx
      by_contra h
      exact hx.2 (Ioo_subset_Icc_self (k.support_subset h))
    rw [setIntegral_univ, k.integral_eq_one] at he
    exact he.symm
  unfold acousticDirectionalAverage
  rw [integral_mul_const]
  unfold acousticAverageBox
  rw [integral_prod_mul k.toFun (fun st : ℝ × ℝ ↦ k.toFun st.1 * k.toFun st.2),
    integral_prod_mul k.toFun k.toFun]
  simp only [hmass, one_mul]

/-- In rescaled coordinates the radial average is applied to the periodized angular average. -/
theorem acoustic_directional_average_eq_radial_angular {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {f : AcousticCylinder p → ℝ} (hf : Continuous f) (z : AcousticCylinder p) :
    acousticDirectionalAverage k v w τ η f z =
      ∫ r in Icc (-1) 1, k.toFun r *
        ∫ st : ℝ × ℝ, (k.toFun st.1 * k.toFun st.2) *
          f (z.1 + τ * r, z.2 + (acousticAngleStep p v (τ * st.1) +
            acousticAngleStep p w (τ * η * st.2)))
          ∂((volume : Measure ℝ).restrict (Icc (-1) 1)).prod
            ((volume : Measure ℝ).restrict (Icc (-1) 1)) := by
  have hk := k.contDiff.continuous
  have hs := continuous_acousticAverageStep p v w τ η
  unfold acousticDirectionalAverage acousticAverageBox
  rw [integral_prod _ (integrable_acousticAverageBox (by fun_prop))]
  congr 1
  funext r
  rw [← integral_const_mul]
  congr 1
  funext st
  simp only [acousticAverageStep, Prod.add_def, mul_assoc]

/-- A slice derivative is the derivative along radial translations. -/
theorem IsAcousticRadialDerivative.isAcousticFlowDerivative {p : ℝ}
    {f fx : AcousticCylinder p → ℝ} (h : IsAcousticRadialDerivative f fx) :
    IsAcousticFlowDerivative (fun t ↦ (t, 0)) f fx := by
  intro z t
  have hd := h (t + z.1, z.2)
  change HasDerivAt (fun x ↦ f (x, z.2)) (fx (t + z.1, z.2)) (t + z.1) at hd
  simpa only [Prod.add_def, add_zero, add_comm z.1] using hd.comp_add_const t z.1

/-- It suffices to check the longitudinal derivative at zero on each translated line. -/
theorem isAcousticFlowDerivative_longitudinal {p : ℝ} (v : ℝ × ℝ)
    {f df : AcousticCylinder p → ℝ}
    (h : ∀ z, HasDerivAt (fun s ↦ f (z + (0, acousticAngleStep p v s))) (df z) 0) :
    IsAcousticFlowDerivative (fun t ↦ (0, acousticAngleStep p v t)) f df := by
  intro z t
  let a (s : ℝ) : AcousticCylinder p := (0, acousticAngleStep p v s)
  have hadd (s u : ℝ) : a (s + u) = a s + a u := by
    simp [a, acousticAngleStep, add_mul, Prod.add_def]
  have heq (s : ℝ) : z + a t + a (s + -t) = z + a s := by
    rw [add_assoc, ← hadd]
    congr 2
    ring
  have hd : HasDerivAt (fun s ↦ f (z + a t + a s)) (df (z + a t)) (t + -t) := by
    rw [add_neg_cancel]
    exact h (z + a t)
  simpa only [heq] using hd.comp_add_const t (-t)

end NLW
