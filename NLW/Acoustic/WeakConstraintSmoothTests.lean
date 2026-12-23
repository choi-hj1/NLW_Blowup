module

public import NLW.Acoustic.WeakConstraintUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth tests for weak finite constraints

Smoothness is expressed by restriction from the time, lifted angles, and ambient
transverse coordinates. Time and angle averages are taken along translations.
-/

public section

open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal

namespace NLW

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {P a T : ℝ} {S : Set V} {v : ℝ × ℝ}

local notation "X" => ((AddCircle P × AddCircle P) × S)
local notation "Q" => (Icc a T × X)
local notation "E" => (ℝ × ((ℝ × ℝ) × V))

/-- A slab function has a smooth lift if it is the restriction of a smooth ambient
function in time, the two real angular coordinates, and the transverse variable. -/
@[expose] def HasSmoothFiniteConstraintLift (f : C(Q, ℝ)) : Prop :=
  ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ (t : Icc a T) (x : ℝ × ℝ) (s : S),
    F (t, x, s) = f (t, finiteConstraintTorusQuotient P x, s)

private def smoothLiftAlgebra : Subalgebra ℝ C(Q, ℝ) where
  carrier := {f | HasSmoothFiniteConstraintLift f}
  add_mem' := by
    rintro f g ⟨F, hF, eF⟩ ⟨G, hG, eG⟩
    exact ⟨F + G, hF.add hG, fun t x s => by
      simp only [Pi.add_apply, add_apply, eF, eG]⟩
  zero_mem' := ⟨0, contDiff_const, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨F, hF, eF⟩ ⟨G, hG, eG⟩
    exact ⟨F * G, hF.mul hG, fun t x s => by
      simp only [Pi.mul_apply, mul_apply, eF, eG]⟩
  one_mem' := ⟨1, contDiff_const, fun _ _ _ => rfl⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun _ _ _ => rfl⟩

private theorem circle_smooth_separation [Fact (0 < P)] {x y : AddCircle P} (hxy : x ≠ y) :
    ∃ (f : C(AddCircle P, ℝ)) (F : ℝ → ℝ),
      ContDiff ℝ ∞ F ∧ (∀ s : ℝ, F s = f (s : AddCircle P)) ∧ f x ≠ f y := by
  let c : C(AddCircle P, ℂ) := AddCircle.fourier 1
  have hc : c x ≠ c y := by
    change AddCircle.fourier 1 x ≠ AddCircle.fourier 1 y
    rw [AddCircle.fourier_one, AddCircle.fourier_one]
    intro h
    exact hxy (AddCircle.injective_toCircle (Fact.out : 0 < P).ne' (Circle.coe_inj.mp h))
  let G (s : ℝ) := Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * s / P)
  have hG : ContDiff ℝ ∞ G := by
    have hc : ContDiff ℝ ∞ (fun s : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ)) *
        Complex.ofRealCLM s / (P : ℂ)) :=
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff :
        ContDiff ℝ ∞ (fun s : ℝ => Complex.ofRealCLM s)))).div_const _
    exact (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).comp hc
  have hEq (s : ℝ) : G s = c (s : AddCircle P) := (AddCircle.fourier_coe_apply (n := 1)).symm
  by_cases hr : (c x).re = (c y).re
  · have hi : (c x).im ≠ (c y).im := fun h => hc (Complex.ext hr h)
    exact ⟨⟨_, Complex.continuous_im.comp c.continuous⟩, fun s => (G s).im,
      Complex.imCLM.contDiff.comp hG, fun s => congrArg Complex.im (hEq s), hi⟩
  · exact ⟨⟨_, Complex.continuous_re.comp c.continuous⟩, fun s => (G s).re,
      Complex.reCLM.contDiff.comp hG, fun s => congrArg Complex.re (hEq s), hr⟩

private theorem smoothLiftAlgebra_separatesPoints [Fact (0 < P)] :
    (smoothLiftAlgebra : Subalgebra ℝ C(Q, ℝ)).SeparatesPoints := by
  intro x y hxy
  by_cases ht : (x.1 : ℝ) = y.1
  · by_cases h₁ : x.2.1.1 = y.2.1.1
    · by_cases h₂ : x.2.1.2 = y.2.1.2
      · have hs : (x.2.2 : V) ≠ y.2.2 := by
          intro he
          exact hxy (Prod.ext (Subtype.ext ht)
            (Prod.ext (Prod.ext h₁ h₂) (Subtype.ext he)))
        obtain ⟨l, _, hl⟩ := exists_dual_vector ℝ ((x.2.2 : V) - y.2.2)
          (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs))
        let g : C(Q, ℝ) := ⟨_, l.continuous.comp (continuous_subtypeVal.comp continuous_snd.snd)⟩
        refine ⟨g, ⟨g, ⟨fun q : E => l q.2.2, l.contDiff.comp contDiff_snd.snd,
          fun _ _ _ => rfl⟩, rfl⟩, ?_⟩
        intro he
        have hz : l (↑x.2.2 - ↑y.2.2) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr he
        exact (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)) (hl.symm.trans hz)
      · obtain ⟨f, F, hF, he, hne⟩ := circle_smooth_separation h₂
        let g : C(Q, ℝ) := ⟨_, f.continuous.comp continuous_snd.fst.snd⟩
        exact ⟨g, ⟨g, ⟨fun q : E => F q.2.1.2, hF.comp contDiff_snd.fst.snd,
          fun _ x _ => he x.2⟩, rfl⟩, hne⟩
    · obtain ⟨f, F, hF, he, hne⟩ := circle_smooth_separation h₁
      let g : C(Q, ℝ) := ⟨_, f.continuous.comp continuous_snd.fst.fst⟩
      exact ⟨g, ⟨g, ⟨fun q : E => F q.2.1.1, hF.comp contDiff_snd.fst.fst,
        fun _ x _ => he x.1⟩, rfl⟩, hne⟩
  · let g : C(Q, ℝ) := ⟨_, continuous_subtypeVal.comp continuous_fst⟩
    exact ⟨g, ⟨g, ⟨Prod.fst, contDiff_fst, fun _ _ _ => rfl⟩, rfl⟩, ht⟩

/-- Smooth lifted functions are uniformly dense on a compact time, angle and transverse slab. -/
theorem exists_smooth_finiteConstraintLift_dist_lt [Fact (0 < P)] [CompactSpace S]
    (f : C(Q, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Q, ℝ), HasSmoothFiniteConstraintLift g ∧ dist g f < ε := by
  have h := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    smoothLiftAlgebra smoothLiftAlgebra_separatesPoints f
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp h ε hε
  exact ⟨g, hg, by rwa [dist_comm]⟩


private theorem quotient_add (x y : ℝ × ℝ) :
    finiteConstraintTorusQuotient P (x + y) =
      finiteConstraintTorusQuotient P x + finiteConstraintTorusQuotient P y :=
  Prod.ext (AddCircle.coe_add P x.1 y.1) (AddCircle.coe_add P x.2 y.2)

private theorem quotient_continuous : Continuous (finiteConstraintTorusQuotient P) :=
  ((AddCircle.continuous_mk' P).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' P).comp continuous_snd)

omit [NormedSpace ℝ V] in
private theorem shift_continuous :
    Continuous (Function.uncurry (finiteConstraintTorusShift (S := S) (P := P) v)) :=
  ((continuous_fst.comp continuous_snd).add
    (quotient_continuous.comp (continuous_fst.smul continuous_const))).prodMk
      (continuous_snd.comp continuous_snd)

omit [NormedSpace ℝ V] [NormedAddCommGroup V] in
private theorem shift_zero (x : X) : finiteConstraintTorusShift v 0 x = x := by
  simp only [finiteConstraintTorusShift, zero_smul,
    show finiteConstraintTorusQuotient P 0 = 0 from
      Prod.ext (AddCircle.coe_zero P) (AddCircle.coe_zero P), add_zero]

omit [NormedSpace ℝ V] [NormedAddCommGroup V] in
private theorem shift_add (r s : ℝ) (x : X) :
    finiteConstraintTorusShift v r (finiteConstraintTorusShift v s x) =
      finiteConstraintTorusShift v (s + r) x := by
  simp only [finiteConstraintTorusShift, add_smul, quotient_add, add_assoc]

private theorem unit_average_congr {f g : ℝ → ℝ}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, f r = g r) :
    (∫ r in (0 : ℝ)..1, f r) = ∫ r in (0 : ℝ)..1, g r :=
  intervalIntegral.integral_congr (by rwa [uIcc_of_le zero_le_one])

private theorem smooth_unit_average {F : E → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x => ∫ r in (0 : ℝ)..1, F x r) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hF.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    (lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self)
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne

private noncomputable def timeBase (e t : ℝ) : ℝ := (1 - e) * t + e * a

private noncomputable def timeSample (ha : a ≤ T) (e : ℝ) (t : Icc a T) (r : ℝ) : Icc a T :=
  projIcc a T ha (timeBase (a := a) e t + (e * (T - a)) * r)

private theorem timeSample_coe (ha : a ≤ T) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (t : Icc a T) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ((timeSample ha e t r : Icc a T) : ℝ) = timeBase (a := a) e t + (e * (T - a)) * r := by
  apply congrArg Subtype.val (projIcc_of_mem ha ?_)
  rcases t.2 with ⟨ht₁, ht₂⟩
  rcases hr with ⟨hr₁, hr₂⟩
  constructor <;> dsimp only [timeBase]
  · have h₁ : 0 ≤ (1 - e) * ((t : ℝ) - a) := mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr ht₁)
    have h₂ : 0 ≤ e * (T - a) * r := mul_nonneg (mul_nonneg he (sub_nonneg.mpr ha)) hr₁
    linarith only [h₁, h₂]
  · have h₁ : 0 ≤ (1 - e) * (T - (t : ℝ)) := mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr ht₂)
    have h₂ : 0 ≤ e * (T - a) * (1 - r) :=
      mul_nonneg (mul_nonneg he (sub_nonneg.mpr ha)) (sub_nonneg.mpr hr₂)
    linarith only [h₁, h₂]

private theorem continuous_timeSample (ha : a ≤ T) :
    Continuous (fun p : (ℝ × Icc a T) × ℝ => timeSample ha p.1.1 p.1.2 p.2) := by
  unfold timeSample timeBase
  apply continuous_projIcc.comp
  fun_prop

private noncomputable def timeAverage (ha : a ≤ T) (e : ℝ) (f : C(Q, ℝ)) : C(Q, ℝ) :=
  ⟨fun p => ∫ r in (0 : ℝ)..1, f (timeSample ha e p.1 r, p.2), by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact f.continuous.comp
      ((continuous_timeSample ha |>.comp
        (((continuous_const.prodMk continuous_fst).comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))⟩

private noncomputable def angleAverage (e : ℝ) (f : C(Q, ℝ)) : C(Q, ℝ) :=
  ⟨fun p => ∫ r in (0 : ℝ)..1, f (p.1, finiteConstraintTorusShift v (e * r) p.2), by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact f.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (shift_continuous.comp
        ((continuous_const.mul continuous_snd).prodMk (continuous_snd.comp continuous_fst))))⟩

private theorem timeAverage_smooth (ha : a ≤ T) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    {f : C(Q, ℝ)} (hf : HasSmoothFiniteConstraintLift f) :
    HasSmoothFiniteConstraintLift (timeAverage ha e f) := by
  obtain ⟨F, hF, h⟩ := hf
  let G (q : E) (r : ℝ) := F (timeBase (a := a) e q.1 + (e * (T - a)) * r, q.2)
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := by
    unfold G Function.uncurry timeBase
    apply hF.comp
    fun_prop
  refine ⟨fun q => ∫ r in (0 : ℝ)..1, G q r, smooth_unit_average hG, fun t x s => ?_⟩
  apply unit_average_congr
  intro r hr
  rw [← h (timeSample ha e t r) x s, timeSample_coe ha he he' t hr]

private theorem angleAverage_smooth (e : ℝ) {f : C(Q, ℝ)} (hf : HasSmoothFiniteConstraintLift f) :
    HasSmoothFiniteConstraintLift (angleAverage (v := v) e f) := by
  obtain ⟨F, hF, h⟩ := hf
  let G (q : E) (r : ℝ) := F (q.1, q.2.1 + (e * r) • v, q.2.2)
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := by
    unfold G Function.uncurry
    apply hF.comp
    fun_prop
  refine ⟨fun q => ∫ r in (0 : ℝ)..1, G q r, smooth_unit_average hG, fun t x s => ?_⟩
  apply unit_average_congr
  intro r _
  exact (h t (x + (e * r) • v) s).trans (by rw [finiteConstraintTorusShift, quotient_add])


private theorem integral_affine (f : ℝ → ℝ) {w : ℝ} (hw : w ≠ 0) (x : ℝ) :
    (∫ r in (0 : ℝ)..1, f (x + w * r)) = w⁻¹ * ∫ r in x..(x + w), f r := by
  simp_rw [add_comm x]
  rw [intervalIntegral.integral_comp_mul_left (fun r => f (r + x)) hw,
    intervalIntegral.integral_comp_add_right]
  simp only [mul_zero, mul_one, zero_add, smul_eq_mul]

private theorem hasDerivAt_unit_average_translate {f : ℝ → ℝ} (hf : Continuous f)
    {w : ℝ} (hw : w ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => ∫ r in (0 : ℝ)..1, f (y + w * r))
      (w⁻¹ * (f (x + w) - f x)) x := by
  let F (y : ℝ) := ∫ r in (0 : ℝ)..y, f r
  have hF (y : ℝ) : HasDerivAt F (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he (y : ℝ) : (∫ r in (0 : ℝ)..1, f (y + w * r)) =
      w⁻¹ * (F (y + w) - F y) := by
    rw [integral_affine f hw, intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable 0 (y + w)) (hf.intervalIntegrable 0 y)]
  simp_rw [he]
  exact (((hF (x + w)).comp_add_const x w).sub (hF x)).const_mul _

private noncomputable def timeDifference (ha : a ≤ T) (e : ℝ) (f : C(Q, ℝ)) : C(Q, ℝ) :=
  ⟨fun p => ((1 - e) / (e * (T - a))) *
    (f (timeSample ha e p.1 1, p.2) - f (timeSample ha e p.1 0, p.2)), by
      have hc (r : ℝ) : Continuous (fun p : Q => f (timeSample ha e p.1 r, p.2)) :=
        f.continuous.comp (((continuous_timeSample ha).comp
          ((continuous_const.prodMk continuous_fst).prodMk continuous_const)).prodMk continuous_snd)
      exact continuous_const.mul ((hc 1).sub (hc 0))⟩

private noncomputable def angleDifference (e : ℝ) (f : C(Q, ℝ)) : C(Q, ℝ) :=
  ⟨fun p => e⁻¹ * (f (p.1, finiteConstraintTorusShift v e p.2) - f p), by
    exact continuous_const.mul ((f.continuous.comp (continuous_fst.prodMk
      (shift_continuous.comp (continuous_const.prodMk continuous_snd)))).sub f.continuous)⟩

omit [NormedSpace ℝ V] in
private theorem hasDerivWithinAt_timeAverage {e : ℝ} (h : a < T) (he : e ≠ 0)
    (f : C(Q, ℝ)) (p : Q) (ha : a ≤ T) :
    HasDerivWithinAt (fun t => timeAverage ha e f (projIcc a T ha t, p.2))
      (timeDifference ha e f p) (Icc a T) p.1 := by
  let k (t : ℝ) := f (projIcc a T ha t, p.2)
  have hk : Continuous k := f.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hb : HasDerivAt (timeBase (a := a) e) (1 - e) (p.1 : ℝ) := by
    unfold timeBase
    simpa only [mul_one] using (((hasDerivAt_id' (p.1 : ℝ)).const_mul (1 - e)).add_const (e * a))
  have hd := (hasDerivAt_unit_average_translate hk (mul_ne_zero he (sub_ne_zero.mpr h.ne'))
    (timeBase (a := a) e p.1)).comp (p.1 : ℝ) hb
  have hv : timeDifference ha e f p =
      ((e * (T - a))⁻¹ *
        (k (timeBase (a := a) e p.1 + e * (T - a)) - k (timeBase (a := a) e p.1))) *
        (1 - e) := by
    change ((1 - e) / (e * (T - a))) * (_ - _) = _
    simp only [timeSample, k, mul_one, mul_zero, add_zero, div_eq_mul_inv]
    ring
  rw [hv]
  apply hd.hasDerivWithinAt.congr
  · intro t ht
    simp only [Function.comp_def, timeAverage, ContinuousMap.coe_mk, timeSample, k,
      projIcc_of_mem _ ht]
  · simp only [Function.comp_def, timeAverage, ContinuousMap.coe_mk, timeSample, k,
      projIcc_of_mem _ p.1.2]

omit [NormedSpace ℝ V] in
private theorem hasDerivAt_angleAverage {e : ℝ} (he : e ≠ 0)
    (f : C(Q, ℝ)) (p : Q) :
    HasDerivAt (fun u => angleAverage (v := v) e f (p.1, finiteConstraintTorusShift v u p.2))
      (angleDifference (v := v) e f p) 0 := by
  let k (u : ℝ) := f (p.1, finiteConstraintTorusShift v u p.2)
  have hk : Continuous k := f.continuous.comp
    (continuous_const.prodMk (shift_continuous.comp (continuous_id.prodMk continuous_const)))
  have hh := hasDerivAt_unit_average_translate hk he 0
  simpa only [angleAverage, angleDifference, ContinuousMap.coe_mk, shift_add, zero_add, k, shift_zero, Prod.eta] using hh

omit [NormedSpace ℝ V] in
private theorem timeDifference_eq_average {e : ℝ} {f D : C(Q, ℝ)}
    (h : a < T) (he : 0 < e) (he' : e ≤ 1) (ha : a ≤ T)
    (hd : ∀ p : Q, HasDerivWithinAt (fun q => f (projIcc a T ha q, p.2)) (D p) (Icc a T) p.1) :
    timeDifference ha e f = (1 - e) • timeAverage ha e D := by
  ext p
  let x := timeBase (a := a) e p.1
  let w := e * (T - a)
  have hw : 0 < w := mul_pos he (sub_pos.mpr h)
  have hx : x ∈ Icc a T := by
    have hh := (timeSample ha e p.1 0).2
    rwa [timeSample_coe ha he.le he' p.1 (left_mem_Icc.mpr zero_le_one), mul_zero, add_zero] at hh
  have hxw : x + w ∈ Icc a T := by
    have hh := (timeSample ha e p.1 1).2
    rwa [timeSample_coe ha he.le he' p.1 (right_mem_Icc.mpr zero_le_one), mul_one] at hh
  have hsub : Icc x (x + w) ⊆ Icc a T := Icc_subset_Icc hx.1 hxw.2
  let k (q : ℝ) := D (projIcc a T ha q, p.2)
  have hk : Continuous k := D.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hft : (∫ r in x..(x + w), k r) =
      f (projIcc a T ha (x + w), p.2) - f (projIcc a T ha x, p.2) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (le_add_of_nonneg_right hw.le)
    (f.continuous.comp (continuous_projIcc.prodMk continuous_const)).continuousOn
    (fun q hq => by
      have hq' := hsub (Ioo_subset_Icc_self hq)
      have hq'' : q ∈ Ico a T := ⟨hx.1.trans hq.1.le, hq.2.trans_le hxw.2⟩
      simpa only [k, projIcc_of_mem ha hq', Function.comp_def] using
        (hd (⟨q, hq'⟩, p.2)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hq'')) (hk.intervalIntegrable x (x + w))
  have hft' : (∫ r in x..(x + w), k r) =
      f (timeSample ha e p.1 1, p.2) - f (timeSample ha e p.1 0, p.2) := by
    simpa only [k, timeSample, mul_zero, mul_one, add_zero, x, w] using hft
  change ((1 - e) / w) * _ = (1 - e) * ∫ r in (0 : ℝ)..1, k (x + w * r)
  rw [integral_affine k hw.ne', hft', div_eq_mul_inv, mul_assoc]

omit [NormedSpace ℝ V] in
private theorem angleDifference_eq_average {e : ℝ} {f D : C(Q, ℝ)}
    (he : e ≠ 0)
    (hd : ∀ p : Q, HasDerivAt (fun u => f (p.1, finiteConstraintTorusShift v u p.2)) (D p) 0) :
    angleDifference (v := v) e f = angleAverage (v := v) e D := by
  ext p
  let k (q : ℝ) := D (p.1, finiteConstraintTorusShift v q p.2)
  have hk : Continuous k := D.continuous.comp
    (continuous_const.prodMk (shift_continuous.comp (continuous_id.prodMk continuous_const)))
  have hD (q : ℝ) : HasDerivAt (fun u => f (p.1, finiteConstraintTorusShift v u p.2)) (k q) q := by
    have hh := hd (p.1, finiteConstraintTorusShift v q p.2)
    have hz : q + -q = 0 := add_neg_cancel q
    rw [← hz] at hh
    have hEq (u : ℝ) : q + (u + -q) = u := by ring
    simpa only [shift_add, hEq, k] using hh.comp_add_const q (-q)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hD q)
    (hk.intervalIntegrable 0 e)
  change e⁻¹ * _ = ∫ r in (0 : ℝ)..1, k (e * r)
  have hh := integral_affine k he 0
  simp only [zero_add] at hh
  rw [hh, hft, shift_zero]

omit [NormedSpace ℝ V] in
private theorem angleAverage_timeAverage_comm (ha : a ≤ T) (e : ℝ) (f : C(Q, ℝ)) :
    angleAverage (v := v) e (timeAverage ha e f) =
      timeAverage ha e (angleAverage (v := v) e f) := by
  ext p
  have hc : Continuous (fun q : ℝ × ℝ =>
      f (timeSample ha e p.1 q.2, finiteConstraintTorusShift v (e * q.1) p.2)) :=
    f.continuous.comp (((continuous_timeSample ha).comp
      ((continuous_const : Continuous (fun _ : ℝ × ℝ => (e, p.1))).prodMk continuous_snd)).prodMk
      (shift_continuous.comp (((continuous_const : Continuous (fun _ : ℝ × ℝ => e)).mul
        continuous_fst).prodMk (continuous_const : Continuous (fun _ : ℝ × ℝ => p.2)))))
  simp only [angleAverage, timeAverage, ContinuousMap.coe_mk,
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)


omit [NormedSpace ℝ V] in
private theorem timeDifference_angleAverage_comm (ha : a ≤ T) (e : ℝ) (f : C(Q, ℝ)) :
    timeDifference ha e (angleAverage (v := v) e f) =
      angleAverage (v := v) e (timeDifference ha e f) := by
  have hc (t : Icc a T) (x : X) : Continuous
      (fun r : ℝ => f (t, finiteConstraintTorusShift v (e * r) x)) :=
    f.continuous.comp (continuous_const.prodMk
      (shift_continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)))
  ext p
  simp only [timeDifference, angleAverage, ContinuousMap.coe_mk,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hc _ _).intervalIntegrable 0 1) ((hc _ _).intervalIntegrable 0 1)]

omit [NormedSpace ℝ V] in
private theorem angleDifference_timeAverage_comm (ha : a ≤ T) (e : ℝ) (f : C(Q, ℝ)) :
    angleDifference (v := v) e (timeAverage ha e f) =
      timeAverage ha e (angleDifference (v := v) e f) := by
  have hc (t : Icc a T) (x : X) : Continuous (fun r : ℝ => f (timeSample ha e t r, x)) :=
    f.continuous.comp (((continuous_timeSample ha).comp
      ((continuous_const : Continuous (fun _ : ℝ => (e, t))).prodMk continuous_id)).prodMk
        (continuous_const : Continuous (fun _ : ℝ => x)))
  ext p
  simp only [timeAverage, angleDifference, ContinuousMap.coe_mk,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hc _ _).intervalIntegrable 0 1) ((hc _ _).intervalIntegrable 0 1)]

section Compact

variable [Fact (0 < P)] [CompactSpace S]
variable (ha : a ≤ T)

omit [NormedSpace ℝ V] [Fact (0 < P)] in
private theorem continuous_timeAverage :
    Continuous (fun p : ℝ × C(Q, ℝ) => timeAverage ha p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let Y := ((ℝ × C(Q, ℝ)) × Q) × ℝ
  have h₁ : Continuous (fun p : Y => p.1.1.1) := continuous_fst.comp continuous_fst.fst
  have h₂ : Continuous (fun p : Y => p.1.1.2) := continuous_snd.comp continuous_fst.fst
  have h₃ : Continuous (fun p : Y => p.1.2.1) := continuous_fst.comp continuous_fst.snd
  have h₄ : Continuous (fun p : Y => p.1.2.2) := continuous_snd.comp continuous_fst.snd
  exact continuous_eval.comp (h₂.prodMk
    (((continuous_timeSample ha).comp ((h₁.prodMk h₃).prodMk continuous_snd)).prodMk h₄))

omit [NormedSpace ℝ V] [Fact (0 < P)] in
private theorem continuous_angleAverage :
    Continuous (fun p : ℝ × C(Q, ℝ) => angleAverage (v := v) p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let Y := ((ℝ × C(Q, ℝ)) × Q) × ℝ
  have h₁ : Continuous (fun p : Y => p.1.1.1) := continuous_fst.comp continuous_fst.fst
  have h₂ : Continuous (fun p : Y => p.1.1.2) := continuous_snd.comp continuous_fst.fst
  have h₃ : Continuous (fun p : Y => p.1.2.1) := continuous_fst.comp continuous_fst.snd
  have h₄ : Continuous (fun p : Y => p.1.2.2) := continuous_snd.comp continuous_fst.snd
  exact continuous_eval.comp (h₂.prodMk (h₃.prodMk
    (shift_continuous.comp ((h₁.mul continuous_snd).prodMk h₄))))

omit [NormedSpace ℝ V] [Fact (0 < P)] [CompactSpace S] in
private theorem timeAverage_zero (f : C(Q, ℝ)) : timeAverage ha 0 f = f := by
  ext p
  simp only [timeAverage, ContinuousMap.coe_mk, timeSample, timeBase, sub_zero, one_mul,
    zero_mul, add_zero, projIcc_of_mem _ p.1.2, intervalIntegral.integral_const, one_smul]

omit [NormedSpace ℝ V] [Fact (0 < P)] [CompactSpace S] in
private theorem angleAverage_zero (f : C(Q, ℝ)) : angleAverage (v := v) 0 f = f := by
  ext p
  simp only [angleAverage, ContinuousMap.coe_mk, zero_mul, shift_zero,
    intervalIntegral.integral_const, sub_zero, one_smul]

omit [NormedSpace ℝ V] [Fact (0 < P)] in
private theorem continuous_timeDifference (e : ℝ) :
    Continuous (fun f : C(Q, ℝ) => timeDifference ha e f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc (r : ℝ) : Continuous (fun p : C(Q, ℝ) × Q =>
      p.1 (timeSample ha e p.2.1 r, p.2.2)) :=
    continuous_eval.comp (continuous_fst.prodMk
      (((continuous_timeSample ha).comp
        ((continuous_const.prodMk continuous_snd.fst).prodMk continuous_const)).prodMk
          continuous_snd.snd))
  exact continuous_const.mul ((hc 1).sub (hc 0))

omit [NormedSpace ℝ V] [Fact (0 < P)] in
private theorem continuous_angleDifference (e : ℝ) :
    Continuous (fun f : C(Q, ℝ) => angleDifference (v := v) e f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_const.mul ((continuous_eval.comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (shift_continuous.comp (continuous_const.prodMk continuous_snd.snd))))).sub continuous_eval)

private def terminalValue (f : C(Q, ℝ)) : C(Q, ℝ) :=
  ⟨fun p => f (⟨T, ha, le_rfl⟩, p.2), f.continuous.comp
    (continuous_const.prodMk continuous_snd)⟩

omit [NormedSpace ℝ V] [Fact (0 < P)] in
private theorem continuous_terminalValue : Continuous (terminalValue (P := P) (S := S) ha) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd))

omit [Fact (0 < P)] [CompactSpace S] in
private theorem terminalValue_smooth {f : C(Q, ℝ)} (hf : HasSmoothFiniteConstraintLift f) :
    HasSmoothFiniteConstraintLift (terminalValue ha f) := by
  obtain ⟨F, hF, he⟩ := hf
  exact ⟨fun q => F (T, q.2), hF.comp (contDiff_const.prodMk contDiff_snd),
    fun _ x s => he ⟨T, ha, le_rfl⟩ x s⟩

private def subtractTerminal (f : C(Q, ℝ)) : C(Q, ℝ) := f - terminalValue ha f

omit [NormedSpace ℝ V] [Fact (0 < P)] in
private theorem continuous_subtractTerminal :
    Continuous (subtractTerminal (P := P) (S := S) ha) :=
  continuous_id.sub (continuous_terminalValue ha)

omit [NormedSpace ℝ V] [Fact (0 < P)] [CompactSpace S] in
private theorem subtractTerminal_eq {f : C(Q, ℝ)}
    (hf : ∀ x, f (⟨T, ha, le_rfl⟩, x) = 0) : subtractTerminal ha f = f := by
  ext p
  change f p - f (⟨T, ha, le_rfl⟩, p.2) = f p
  rw [hf, sub_zero]

omit [Fact (0 < P)] [CompactSpace S] in
private theorem subtractTerminal_smooth {f : C(Q, ℝ)} (hf : HasSmoothFiniteConstraintLift f) :
    HasSmoothFiniteConstraintLift (subtractTerminal ha f) := by
  obtain ⟨G, hG, heG⟩ := terminalValue_smooth ha hf
  obtain ⟨F, hF, heF⟩ := hf
  exact ⟨F - G, hF.sub hG, fun t x s => by
    simp only [subtractTerminal, Pi.sub_apply, sub_apply, heF, heG]⟩

private noncomputable def averagedTest (h : a < T) {e : ℝ} (he : 0 < e) (f : C(Q, ℝ)) :
    FiniteConstraintWeakTest ha (finiteConstraintTorusShift (P := P) (S := S) v) where
  value := subtractTerminal ha (angleAverage (v := v) e (timeAverage ha e f))
  time := timeDifference ha e (angleAverage (v := v) e f)
  angle := subtractTerminal ha (angleDifference (v := v) e (timeAverage ha e f))
  time_deriv p := by
    let A := timeAverage ha e (angleAverage (v := v) e f)
    rw [show angleAverage (v := v) e (timeAverage ha e f) = A from
      angleAverage_timeAverage_comm ha e f]
    exact (hasDerivWithinAt_timeAverage h he.ne' (angleAverage (v := v) e f) p ha).sub_const
      (A (⟨T, ha, le_rfl⟩, p.2))
  angle_deriv p := by
    let A := angleAverage (v := v) e (timeAverage ha e f)
    let D := angleDifference (v := v) e (timeAverage ha e f)
    let xT : Icc a T := ⟨T, ha, le_rfl⟩
    have hh := (hasDerivAt_angleAverage (v := v) he.ne' (timeAverage ha e f) p).sub
      (hasDerivAt_angleAverage (v := v) he.ne' (timeAverage ha e f) (xT, p.2))
    change HasDerivAt
      (fun u => A (p.1, finiteConstraintTorusShift v u p.2) -
        A (xT, finiteConstraintTorusShift v u p.2)) (D p - D (xT, p.2)) 0 at hh
    exact hh
  terminal x := sub_self _

local notation "Test" => FiniteConstraintWeakTest ha (finiteConstraintTorusShift (P := P) (S := S) v)

private def testComponents (φ : Test) : C(Q, ℝ) × (C(Q, ℝ) × C(Q, ℝ)) :=
  (φ.value, φ.time, φ.angle)

omit [NormedSpace ℝ V] [Fact (0 < P)] in
private theorem continuous_averagedTest_components (h : a < T) {e : ℝ} (he : 0 < e) :
    Continuous (fun f : C(Q, ℝ) => testComponents ha (averagedTest (v := v) ha h he f)) := by
  have ht : Continuous (fun f : C(Q, ℝ) => timeAverage ha e f) :=
    (continuous_timeAverage ha).comp (continuous_const.prodMk continuous_id)
  have hx : Continuous (fun f : C(Q, ℝ) => angleAverage (v := v) e f) :=
    continuous_angleAverage.comp (continuous_const.prodMk continuous_id)
  exact ((continuous_subtractTerminal ha).comp (hx.comp ht)).prodMk
    (((continuous_timeDifference ha e).comp hx).prodMk
      ((continuous_subtractTerminal ha).comp ((continuous_angleDifference (v := v) e).comp ht)))

/-- Smooth tests with zero terminal value approximate any directional test simultaneously in the
uniform norms of its value, time derivative, and angular derivative. -/
theorem exists_smooth_finiteConstraintWeakTest_dist_lt (h : a < T) (φ : Test) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Test, HasSmoothFiniteConstraintLift ψ.value ∧
      dist ψ.value φ.value < ε ∧ dist ψ.time φ.time < ε ∧ dist ψ.angle φ.angle < ε := by
  let W (e : ℝ) : C(Q, ℝ) × (C(Q, ℝ) × C(Q, ℝ)) :=
    (subtractTerminal ha (angleAverage (v := v) e (timeAverage ha e φ.value)),
      (1 - e) • angleAverage (v := v) e (timeAverage ha e φ.time),
      subtractTerminal ha (timeAverage ha e (angleAverage (v := v) e φ.angle)))
  have hW : Continuous W := by
    have ht := continuous_timeAverage (P := P) (S := S) ha
    have hx := continuous_angleAverage (P := P) (S := S) (a := a) (T := T) (v := v)
    have hs := continuous_subtractTerminal (P := P) (S := S) ha
    have hxt (f : C(Q, ℝ)) := hx.comp
      (continuous_id.prodMk (ht.comp (continuous_id.prodMk continuous_const) :
        Continuous (fun e => timeAverage ha e f)))
    have htx := ht.comp (continuous_id.prodMk (hx.comp (continuous_id.prodMk
      (continuous_const : Continuous (fun _ : ℝ => φ.angle)))))
    exact (hs.comp (hxt φ.value)).prodMk
      ((continuous_const.sub continuous_id |>.smul (hxt φ.time)).prodMk (hs.comp htx))
  have hφ : ∀ x, φ.angle (⟨T, ha, le_rfl⟩, x) = 0 := by
    intro x
    have hd := φ.angle_deriv (⟨T, ha, le_rfl⟩, x)
    simp only [φ.terminal] at hd
    exact hd.unique (hasDerivAt_const 0 0)
  have hW0 : W 0 = testComponents ha φ := by
    simp only [W, testComponents, timeAverage_zero, angleAverage_zero, sub_zero, one_smul,
      subtractTerminal_eq ha φ.terminal, subtractTerminal_eq ha hφ]
  have hnear : ∀ᶠ e : ℝ in 𝓝 0, dist (W e) (testComponents ha φ) < ε / 2 :=
    hW.continuousAt.eventually (by
      rw [hW0]
      exact Metric.ball_mem_nhds _ (half_pos hε))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo (0 : ℝ) 1 := by
    have h₁ : ∀ᶠ e : ℝ in 𝓝 0, e < 1 := Iio_mem_nhds zero_lt_one
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      h₁.filter_mono nhdsWithin_le_nhds] with e he he'
    exact ⟨he, he'⟩
  obtain ⟨e, he, hdist⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have heW : testComponents ha (averagedTest (v := v) ha h he.1 φ.value) = W e := by
    simp only [testComponents, averagedTest, W, timeDifference_angleAverage_comm,
      angleDifference_timeAverage_comm, timeDifference_eq_average h he.1 he.2.le ha φ.time_deriv,
      angleDifference_eq_average (v := v) he.1.ne' φ.angle_deriv]
    congr 2
    ext p
    simp only [angleAverage, ContinuousMap.coe_mk, smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]
  let A := fun f : C(Q, ℝ) => testComponents ha (averagedTest (v := v) ha h he.1 f)
  have hA : Continuous A := continuous_averagedTest_components ha h he.1
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hA.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨g, hg, hgf⟩ := exists_smooth_finiteConstraintLift_dist_lt φ.value hδ
  let ψ := averagedTest (v := v) ha h he.1 g
  have hdist' : dist (testComponents ha ψ) (testComponents ha φ) < ε := by
    have ht := dist_triangle (A g) (A φ.value) (testComponents ha φ)
    have hgA := hclose (x := g) hgf
    have hfA : dist (A φ.value) (testComponents ha φ) < ε / 2 := by simpa only [A, heW] using hdist
    change dist (A g) _ < ε
    linarith only [ht, hgA, hfA]
  change dist (ψ.value, ψ.time, ψ.angle) (φ.value, φ.time, φ.angle) < ε at hdist'
  simp only [Prod.dist_eq, max_lt_iff] at hdist'
  exact ⟨ψ, subtractTerminal_smooth ha (angleAverage_smooth e (timeAverage_smooth ha he.1.le
    he.2.le hg)), hdist'.1, hdist'.2.1, hdist'.2.2⟩

end Compact

/-- The divergence-form identity with initial trace on a prescribed class of tests. -/
@[expose] def IsWeakFiniteConstraintSolutionOn {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] (ha : a ≤ T) (shift : ℝ → Y → Y)
    (ν : Measure (Icc a T × Y)) (σ : Measure Y) (c z : Icc a T × Y → ℝ) (g : Y → ℝ)
    (testClass : FiniteConstraintWeakTest ha shift → Prop) : Prop :=
  ∀ φ, testClass φ →
    (∫ p, z p * (φ.time p + c p * φ.angle p) ∂ν) =
      -(∫ x, g x * φ.value (⟨a, le_rfl, ha⟩, x) ∂σ)

section Identity

variable [Fact (0 < P)] [CompactSpace S]
variable [MeasurableSpace (AddCircle P)] [BorelSpace (AddCircle P)]
variable [MeasurableSpace V] [BorelSpace V]
variable (ha : a ≤ T)

private theorem integrable_pairing {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} {u : Y → ℝ}
    (hu : Integrable u μ) (f : C(Y, ℝ)) : Integrable (fun x => u x * f x) μ := by
  simpa only [mul_comm] using
    hu.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)

private theorem continuous_pairing {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} {u : Y → ℝ} (hu : Integrable u μ) :
    Continuous (fun f : C(Y, ℝ) => ∫ x, u x * f x ∂μ) := by
  let C := ∫ x, ‖u x‖ ∂μ
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  apply (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun f g => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC,
    ← integral_sub (integrable_pairing hu f) (integrable_pairing hu g)]
  calc
    _ ≤ ∫ x, ‖u x * f x - u x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖u x‖ * ‖f - g‖ ∂μ := by
      apply integral_mono ((integrable_pairing hu f).sub (integrable_pairing hu g)).norm
        (hu.norm.mul_const _)
      intro x
      change ‖u x * f x - u x * g x‖ ≤ ‖u x‖ * ‖f - g‖
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left ((f - g).norm_coe_le_norm x) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

/-- The weak identity for smooth tests vanishing at the final time extends to every
continuous directional test with continuous derivatives. -/
theorem isWeakFiniteConstraintSolution_of_smooth_tests
    {ν : Measure Q} {σ : Measure X} {z : Q → ℝ} {g : X → ℝ} {c : Q → ℝ}
    (h : a < T) (hz : Integrable z ν) (hg : Integrable g σ) (hc : Continuous c)
    (hw : IsWeakFiniteConstraintSolutionOn (Y := X) ha (finiteConstraintTorusShift (P := P) (S := S) v)
      ν σ c z g (fun φ => HasSmoothFiniteConstraintLift φ.value)) :
    IsWeakFiniteConstraintSolution ha (finiteConstraintTorusShift (P := P) (S := S) v) ν σ c z g := by
  let R : C(Q, ℝ) × (C(Q, ℝ) × C(Q, ℝ)) → C(X, ℝ) := fun f =>
    f.1.comp ⟨fun x => (⟨a, le_rfl, ha⟩, x), continuous_const.prodMk continuous_id⟩
  have hR : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.fst.prodMk
      (continuous_const.prodMk continuous_snd))
  let b : C(Q, ℝ) := ⟨c, hc⟩
  let D : C(Q, ℝ) × (C(Q, ℝ) × C(Q, ℝ)) → C(Q, ℝ) := fun f =>
    f.2.1 + b * f.2.2
  have hD : Continuous D := continuous_snd.fst.add (continuous_const.mul continuous_snd.snd)
  let Z : Set (C(Q, ℝ) × (C(Q, ℝ) × C(Q, ℝ))) := {f | (∫ p : Q, z p * D f p ∂ν) = -(∫ x : X, g x * R f x ∂σ)}
  have hZ : IsClosed Z := isClosed_eq ((continuous_pairing hz).comp hD)
    (((continuous_pairing hg).comp hR).neg)
  intro φ
  change testComponents ha φ ∈ Z
  apply hZ.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨ψ, hψ, h₁, h₂, h₃⟩ := exists_smooth_finiteConstraintWeakTest_dist_lt ha h φ hε
  refine ⟨testComponents ha ψ, hw ψ hψ, ?_⟩
  rw [dist_comm]
  simpa only [testComponents, Prod.dist_eq, max_lt_iff] using And.intro h₁ (And.intro h₂ h₃)

/-- Integrable solutions with the same initial trace agree if their weak identities hold
for smooth tests vanishing at the final time. The coefficient may vary in every coordinate. -/
theorem finite_constraint_torus_weak_unique_of_smooth_tests
    {η : ℝ} {B L K : ℝ≥0} (β : ℝ × ((AddCircle P × AddCircle P) × V) → ℝ)
    (hb₀ : FiniteConstraintCoefficient a T ((v, 0) : (ℝ × ℝ) × V)
      (finiteConstraintTorusLiftCoefficient β) B L)
    (h : a < T)
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x : (ℝ × ℝ) × V =>
      finiteConstraintTorusLiftCoefficient β (q, x)))
    (hc : ContinuousOn (fun q => fderiv ℝ (finiteConstraintTorusLiftCoefficient β) q
      (0, ((v, 0) : (ℝ × ℝ) × V))) (Icc a T ×ˢ univ))
    (hβ : Continuous (fun p : Q => β (p.1, p.2.1, p.2.2)))
    {ν : Measure Q} {σ : Measure X} {g : X → ℝ} {z₁ z₂ : Q → ℝ} (hz₁ : Integrable z₁ ν) (hz₂ : Integrable z₂ ν) (hg : Integrable g σ)
    (h₁ : IsWeakFiniteConstraintSolutionOn (Y := X) ha (finiteConstraintTorusShift (P := P) (S := S) v)
      ν σ (fun p => η * β (p.1, p.2.1, p.2.2)) z₁ g
      (fun φ => HasSmoothFiniteConstraintLift φ.value))
    (h₂ : IsWeakFiniteConstraintSolutionOn (Y := X) ha (finiteConstraintTorusShift (P := P) (S := S) v)
      ν σ (fun p => η * β (p.1, p.2.1, p.2.2)) z₂ g
      (fun φ => HasSmoothFiniteConstraintLift φ.value)) :
    z₁ =ᵐ[ν] z₂ :=
  finite_constraint_torus_weak_unique (η := η) β hb₀ ha hb hc hβ hz₁ hz₂
    (isWeakFiniteConstraintSolution_of_smooth_tests ha h hz₁ hg (continuous_const.mul hβ) h₁)
    (isWeakFiniteConstraintSolution_of_smooth_tests ha h hz₂ hg (continuous_const.mul hβ) h₂)

end Identity

section FinalCutoff

variable [Fact (0 < P)] [CompactSpace S]
variable (ha : a ≤ T)

private noncomputable def cutArg (d t : ℝ) := (T - t) / d - 1

private noncomputable def finalCutoff (d t : ℝ) := Real.smoothTransition (cutArg (T := T) d t)

private theorem finalCutoff_smooth (d : ℝ) : ContDiff ℝ ∞ (finalCutoff (T := T) d) := by
  unfold finalCutoff cutArg
  exact Real.smoothTransition.contDiff.comp (((contDiff_const.sub contDiff_id).div_const _).sub
    contDiff_const)

private theorem hasDerivAt_finalCutoff (d t : ℝ) :
    HasDerivAt (finalCutoff (T := T) d)
      (deriv Real.smoothTransition (cutArg (T := T) d t) * (-1 / d)) t := by
  have harg : HasDerivAt (cutArg (T := T) d) (-1 / d) t := by
    unfold cutArg
    simpa only [zero_sub] using
      ((((hasDerivAt_id' t).const_sub T).div_const d).sub_const 1)
  exact ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable
    one_ne_zero _).hasDerivAt.comp t harg

private noncomputable def cutoffTest (d : ℝ)
    (φ : FiniteConstraintWeakTest ha (finiteConstraintTorusShift (P := P) (S := S) v)) :
    FiniteConstraintWeakTest ha (finiteConstraintTorusShift (P := P) (S := S) v) where
  value := ⟨fun p => finalCutoff (T := T) d p.1 * φ.value p,
    ((finalCutoff_smooth d).continuous.comp (continuous_subtypeVal.comp continuous_fst)).mul
      φ.value.continuous⟩
  time := ⟨fun p => deriv (finalCutoff (T := T) d) p.1 * φ.value p + finalCutoff (T := T) d p.1 * φ.time p,
    ((((finalCutoff_smooth d).continuous_deriv (by simp)).comp
      (continuous_subtypeVal.comp continuous_fst)).mul φ.value.continuous).add
      (((finalCutoff_smooth d).continuous.comp (continuous_subtypeVal.comp continuous_fst)).mul
        φ.time.continuous)⟩
  angle := ⟨fun p => finalCutoff (T := T) d p.1 * φ.angle p,
    ((finalCutoff_smooth d).continuous.comp (continuous_subtypeVal.comp continuous_fst)).mul
      φ.angle.continuous⟩
  time_deriv p := by
    have hd : HasDerivAt (finalCutoff (T := T) d)
        (deriv (finalCutoff (T := T) d) p.1) p.1 :=
      ((finalCutoff_smooth (T := T) d).differentiable (by simp) _).hasDerivAt
    have hh := hd.hasDerivWithinAt.mul (φ.time_deriv p)
    rw [projIcc_of_mem ha p.1.2] at hh
    apply hh.congr
    · intro t ht
      simp only [Pi.mul_apply, ContinuousMap.coe_mk, projIcc_of_mem _ ht]
    · simp only [Pi.mul_apply, ContinuousMap.coe_mk, projIcc_of_mem _ p.1.2]
  angle_deriv p := by
    simpa only [ContinuousMap.coe_mk] using
      (φ.angle_deriv p).const_mul (finalCutoff (T := T) d p.1)
  terminal x := by
    change finalCutoff (T := T) d T * _ = 0
    rw [φ.terminal, mul_zero]

omit [Fact (0 < P)] [CompactSpace S] in
private theorem cutoffTest_smooth {d : ℝ}
    {φ : FiniteConstraintWeakTest ha (finiteConstraintTorusShift (P := P) (S := S) v)}
    (hφ : HasSmoothFiniteConstraintLift φ.value) :
    HasSmoothFiniteConstraintLift (cutoffTest ha d φ).value := by
  obtain ⟨F, hF, he⟩ := hφ
  exact ⟨fun q => finalCutoff (T := T) d q.1 * F q, ((finalCutoff_smooth d).comp contDiff_fst).mul hF,
    fun t x s => by simp only [he, cutoffTest, ContinuousMap.coe_mk]⟩

omit [NormedSpace ℝ V] [Fact (0 < P)] [CompactSpace S] in
private theorem cutoffTest_zero {d : ℝ} (hd : 0 < d)
    (φ : FiniteConstraintWeakTest ha (finiteConstraintTorusShift (P := P) (S := S) v))
    (p : Q) (hp : T - d ≤ p.1) : (cutoffTest ha d φ).value p = 0 := by
  change finalCutoff (T := T) d p.1 * _ = 0
  rw [finalCutoff, Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact sub_nonpos.mpr ((div_le_iff₀ hd).mpr (by linarith only [hp]))

private theorem deriv_transition_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  rcases (not_and_or.mp hx) with h | h
  · have hn : ∀ᶠ y in 𝓝 x, y < 0 := Iio_mem_nhds (lt_of_not_ge h)
    have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      hn.mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq, deriv_const]
  · have hn : ∀ᶠ y in 𝓝 x, 1 < y := Ioi_mem_nhds (lt_of_not_ge h)
    have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      hn.mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq, deriv_const]

private theorem exists_deriv_transition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖deriv Real.smoothTransition x‖ ≤ C := by
  have hc := (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc.norm.continuousOn).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [deriv_transition_zero hx, norm_zero]
    exact le_max_right _ _

omit [NormedSpace ℝ V] in
private theorem norm_test_le_timeToTerminal
    (φ : FiniteConstraintWeakTest ha (finiteConstraintTorusShift (P := P) (S := S) v))
    (p : Q) : ‖φ.value p‖ ≤ ‖φ.time‖ * (T - p.1) := by
  have hh := (convex_Icc a T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => φ.value (projIcc a T ha t, p.2))
    (f' := fun t => φ.time (projIcc a T ha t, p.2)) (C := ‖φ.time‖)
    (fun t ht => by simpa only [projIcc_of_mem ha ht] using φ.time_deriv (⟨t, ht⟩, p.2))
    (fun t _ => φ.time.norm_coe_le_norm (projIcc a T ha t, p.2))
    (show T ∈ Icc a T from ⟨ha, le_rfl⟩) p.1.2
  simpa only [projIcc_of_mem _ p.1.2, projIcc_of_mem _ (show T ∈ Icc a T from ⟨ha, le_rfl⟩),
    φ.terminal, sub_zero, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr p.1.2.2), neg_sub] using hh

omit [NormedSpace ℝ V] in
private theorem norm_cutoff_deriv_mul {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hB : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ C)
    (φ : FiniteConstraintWeakTest ha (finiteConstraintTorusShift (P := P) (S := S) v))
    (p : Q) : ‖deriv (finalCutoff (T := T) d) (p.1 : ℝ) * φ.value p‖ ≤ (2 * C) * ‖φ.time‖ := by
  rw [(hasDerivAt_finalCutoff (T := T) d (p.1 : ℝ)).deriv]
  by_cases hp : cutArg (T := T) d p.1 ∈ Icc (0 : ℝ) 1
  · have hh : (T - (p.1 : ℝ)) / d ≤ 2 := by
      have h₁ := hp.2
      unfold cutArg at h₁
      linarith only [h₁]
    rw [norm_mul, norm_mul, Real.norm_eq_abs (-1 / d), abs_div, abs_neg, abs_one,
      abs_of_pos hd]
    calc
      _ ≤ (C * (1 / d)) * (‖φ.time‖ * (T - p.1)) := by
        gcongr
        · exact hB _
        · exact norm_test_le_timeToTerminal ha φ p
      _ = C * ((T - (p.1 : ℝ)) / d) * ‖φ.time‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hh hC).trans_eq (mul_comm C 2)) (norm_nonneg _)
  · rw [deriv_transition_zero hp, zero_mul, zero_mul, norm_zero]
    positivity

private theorem cutoff_eventually_one {t : ℝ} (ht : t < T) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, finalCutoff (T := T) d t = 1 ∧ deriv (finalCutoff (T := T) d) t = 0 := by
  have hn : ∀ᶠ d : ℝ in 𝓝 0, d < (T - t) / 2 := Iio_mem_nhds (half_pos (sub_pos.mpr ht))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    hn.filter_mono nhdsWithin_le_nhds] with d hd hsmall
  have harg : 1 < cutArg (T := T) d t := by
    unfold cutArg
    have hh := (lt_div_iff₀ hd).mpr (show 2 * d < T - t by linarith only [hsmall])
    linarith only [hh]
  refine ⟨Real.smoothTransition.one_of_one_le harg.le, ?_⟩
  rw [(hasDerivAt_finalCutoff (T := T) d t).deriv, deriv_transition_zero (fun hm => harg.not_ge hm.2), zero_mul]

variable [MeasurableSpace (AddCircle P)] [BorelSpace (AddCircle P)]
variable [MeasurableSpace V] [BorelSpace V]

/-- Smooth tests vanishing on a neighborhood of the final time suffice for the directional
weak identity. The slab measure has zero mass on the final time slice. -/
theorem isWeakFiniteConstraintSolution_of_compact_smooth_tests
    {ν : Measure Q} {σ : Measure X} {z : Q → ℝ} {g : X → ℝ} {c : Q → ℝ}
    (h : a < T) (hν : ∀ᵐ p ∂ν, (p.1 : ℝ) < T)
    (hz : Integrable z ν) (hg : Integrable g σ) (hc : Continuous c)
    (hw : IsWeakFiniteConstraintSolutionOn (Y := X) ha (finiteConstraintTorusShift (P := P) (S := S) v)
      ν σ c z g (fun φ => HasSmoothFiniteConstraintLift φ.value ∧
        ∃ t < T, ∀ p : Q, t ≤ p.1 → φ.value p = 0)) :
    IsWeakFiniteConstraintSolution ha (finiteConstraintTorusShift (P := P) (S := S) v) ν σ c z g := by
  apply isWeakFiniteConstraintSolution_of_smooth_tests ha h hz hg hc
  intro φ hφ
  let χ d := finalCutoff (T := T) d
  let F (d : ℝ) (p : Q) := z p * (deriv (χ d) p.1 * φ.value p +
    χ d p.1 * φ.time p + c p * (χ d p.1 * φ.angle p))
  let b : C(Q, ℝ) := ⟨c, hc⟩
  obtain ⟨C, hC, hB⟩ := exists_deriv_transition_bound
  let K := (2 * C) * ‖φ.time‖ + ‖φ.time‖ + ‖b‖ * ‖φ.angle‖
  have hlim : Tendsto (fun d => ∫ p, F d p ∂ν) (𝓝[>] 0)
      (𝓝 (∫ p : Q, z p * (φ.time p + c p * φ.angle p) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖z p‖ * K)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with d _
      let ψ := cutoffTest ha d φ
      exact (integrable_pairing hz (ψ.time + b * ψ.angle)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with d hd
      exact ae_of_all _ fun p => by
        unfold F
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hk : ‖χ d p.1‖ ≤ 1 := by
          unfold χ finalCutoff
          rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        calc
          _ ≤ ‖deriv (χ d) p.1 * φ.value p‖ + ‖χ d p.1 * φ.time p‖ +
              ‖c p * (χ d p.1 * φ.angle p)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ K := by
            simp only [K, norm_mul]
            have hD := norm_cutoff_deriv_mul ha hd hC hB φ p
            rw [norm_mul] at hD
            have hT := (mul_le_mul hk (φ.time.norm_coe_le_norm p) (norm_nonneg _) zero_le_one)
            have hX := (mul_le_mul hk (φ.angle.norm_coe_le_norm p) (norm_nonneg _) zero_le_one)
            simp only [one_mul] at hT hX
            exact add_le_add (add_le_add hD hT)
              (mul_le_mul (b.norm_coe_le_norm p) hX (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (norm_nonneg _))
    · exact hz.norm.mul_const K
    · filter_upwards [hν] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_eventually_one hp] with d hd
      simp only [F, χ, hd.1, hd.2, zero_mul, zero_add, one_mul]
  have hconst : (fun d => ∫ p, F d p ∂ν) =ᶠ[𝓝[>] 0]
      (fun _ => -(∫ x : X, g x * φ.value (⟨a, le_rfl, ha⟩, x) ∂σ)) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), cutoff_eventually_one h] with d hd hi
    have hw' := hw (cutoffTest ha d φ) ⟨cutoffTest_smooth ha hφ,
      ⟨T - d, sub_lt_self _ hd, fun p hp => cutoffTest_zero ha hd φ p hp⟩⟩
    simpa only [F, χ, cutoffTest, ContinuousMap.coe_mk,
      hi.1, one_mul] using hw'
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hconst.symm)


/-- Compactly supported smooth tests up to the initial time determine integrable
weak solutions of the variable-coefficient finite constraint. -/
theorem finite_constraint_torus_weak_unique_of_compact_smooth_tests
    {η : ℝ} {B L K : ℝ≥0} (β : ℝ × ((AddCircle P × AddCircle P) × V) → ℝ)
    (hb₀ : FiniteConstraintCoefficient a T ((v, 0) : (ℝ × ℝ) × V)
      (finiteConstraintTorusLiftCoefficient β) B L)
    (h : a < T) {ν : Measure Q} (hν : ∀ᵐ p ∂ν, (p.1 : ℝ) < T)
    (hb : ∀ q ∈ Icc a T, LipschitzWith K (fun x : (ℝ × ℝ) × V =>
      finiteConstraintTorusLiftCoefficient β (q, x)))
    (hc : ContinuousOn (fun q => fderiv ℝ (finiteConstraintTorusLiftCoefficient β) q
      (0, ((v, 0) : (ℝ × ℝ) × V))) (Icc a T ×ˢ univ))
    (hβ : Continuous (fun p : Q => β (p.1, p.2.1, p.2.2)))
    {σ : Measure X} {g : X → ℝ} {z₁ z₂ : Q → ℝ} (hz₁ : Integrable z₁ ν) (hz₂ : Integrable z₂ ν) (hg : Integrable g σ)
    (h₁ : IsWeakFiniteConstraintSolutionOn (Y := X) ha (finiteConstraintTorusShift (P := P) (S := S) v)
      ν σ (fun p => η * β (p.1, p.2.1, p.2.2)) z₁ g
      (fun φ => HasSmoothFiniteConstraintLift φ.value ∧
        ∃ t < T, ∀ p : Q, t ≤ p.1 → φ.value p = 0))
    (h₂ : IsWeakFiniteConstraintSolutionOn (Y := X) ha (finiteConstraintTorusShift (P := P) (S := S) v)
      ν σ (fun p => η * β (p.1, p.2.1, p.2.2)) z₂ g
      (fun φ => HasSmoothFiniteConstraintLift φ.value ∧
        ∃ t < T, ∀ p : Q, t ≤ p.1 → φ.value p = 0)) :
    z₁ =ᵐ[ν] z₂ :=
  finite_constraint_torus_weak_unique (η := η) β hb₀ ha hb hc hβ hz₁ hz₂
    (isWeakFiniteConstraintSolution_of_compact_smooth_tests ha h hν hz₁ hg
      (continuous_const.mul hβ) h₁)
    (isWeakFiniteConstraintSolution_of_compact_smooth_tests ha h hν hz₂ hg
      (continuous_const.mul hβ) h₂)

end FinalCutoff

end NLW
