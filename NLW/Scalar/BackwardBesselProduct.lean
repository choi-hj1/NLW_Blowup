module

public import NLW.Scalar.BackwardCommutators
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-! # Coefficient multiplication in weighted Fourier coordinates

The Bessel weight is conjugated through the coefficient convolution. Peetre's
shift estimate and weighted Young's inequality give a bound on the resulting
operator at every integer order.
-/

public section

namespace NLW

open MeasureTheory

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The absolute Fourier moment required for coefficient multiplication at order `s`. -/
@[expose] noncomputable def backwardBesselMoment (s : ℤ) (a : Space → ℂ) : ℝ :=
  ∫ η, japaneseBracket η ^ s.natAbs * ‖a η‖

/-- The integrand of coefficient multiplication after conjugation by the Bessel weight. -/
@[expose] noncomputable def backwardBesselProductIntegrand (s : ℤ) (a u : Space → ℂ)
    (ξ η : Space) : ℂ :=
  a η * ((japaneseBracket ξ ^ s / japaneseBracket (ξ - η) ^ s : ℝ) : ℂ) * u (ξ - η)

/-- Coefficient multiplication on representatives in weighted Fourier coordinates. -/
@[expose] noncomputable def backwardBesselProductFourier (s : ℤ) (a u : Space → ℂ)
    (ξ : Space) : ℂ :=
  ∫ η, backwardBesselProductIntegrand s a u ξ η

private theorem backward_bessel_ratio_le (s : ℤ) (ξ η : Space) :
    japaneseBracket ξ ^ s / japaneseBracket (ξ - η) ^ s ≤
      (2 * japaneseBracket η) ^ s.natAbs := by
  have h := japaneseBracket_add_smul_rpow_le (ξ - η) η (s := 1) (by simp) (s : ℝ)
  rw [one_smul, sub_add_cancel, ← Int.cast_abs, ← Nat.cast_natAbs, Real.rpow_natCast,
    Real.rpow_intCast, Real.rpow_intCast] at h
  exact (div_le_iff₀ (zpow_pos (japaneseBracket_pos _) _)).2 h

/-- Weighted Young's inequality for the conjugated convolution, including almost-everywhere
integrability of the defining kernel. -/
theorem memLp_backwardBesselProductFourier (s : ℤ) {a u : Space → ℂ}
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖))
    (hu : MemLp u 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space), Integrable (backwardBesselProductIntegrand s a u ξ)) ∧
      MemLp (backwardBesselProductFourier s a u) 2 volume ∧
      lpNorm (backwardBesselProductFourier s a u) 2 volume ≤
        ((2 : ℝ) ^ s.natAbs * backwardBesselMoment s a) * lpNorm u 2 volume := by
  have hpow : Continuous (fun x : Space ↦ japaneseBracket x ^ s) := by
    simpa only [Real.rpow_intCast] using continuous_japaneseBracket_rpow (s : ℝ)
  have hsub : QuasiMeasurePreserving (fun p : Space × Space ↦ p.1 - p.2) ((volume : Measure Space).prod volume) volume :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure Space) volume).quasiMeasurePreserving
  have hratio : Continuous (fun p : Space × Space ↦
      ((japaneseBracket p.1 ^ s / japaneseBracket (p.1 - p.2) ^ s : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hpow.comp continuous_fst).div
      (hpow.comp (continuous_fst.sub continuous_snd))
      (fun _ ↦ (zpow_pos (japaneseBracket_pos _) _).ne'))
  have hK : AEStronglyMeasurable (Function.uncurry (backwardBesselProductIntegrand s a u))
      ((volume : Measure Space).prod volume) :=
    ((ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      hratio.aestronglyMeasurable).mul (hu.aestronglyMeasurable.comp_quasiMeasurePreserving hsub)
  have hB := hm.const_mul ((2 : ℝ) ^ s.natAbs)
  have hB₀ (η : Space) : 0 ≤ (2 : ℝ) ^ s.natAbs * (japaneseBracket η ^ s.natAbs * ‖a η‖) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (japaneseBracket_pos _).le _) (norm_nonneg _))
  have hdom (ξ η : Space) : ‖backwardBesselProductIntegrand s a u ξ η‖ ≤
      ((2 : ℝ) ^ s.natAbs * (japaneseBracket η ^ s.natAbs * ‖a η‖)) * ‖u (ξ - η)‖ := by
    rw [backwardBesselProductIntegrand, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (zpow_pos (japaneseBracket_pos _) _).le
        (zpow_pos (japaneseBracket_pos _) _).le)]
    calc
      _ ≤ ‖a η‖ * (2 * japaneseBracket η) ^ s.natAbs * ‖u (ξ - η)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (backward_bessel_ratio_le s ξ η) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  unfold backwardBesselProductFourier
  simpa only [backwardBesselMoment, integral_const_mul] using
    memLp_integral_of_norm_le_shift hK hB (.of_forall hB₀) hu
      (.of_forall fun ξ ↦ .of_forall (hdom ξ))

/-- Changing the input on a null set leaves the convolution integral unchanged. -/
theorem backwardBesselProductFourier_congr (s : ℤ) (a : Space → ℂ) {u v : Space → ℂ}
    (h : u =ᵐ[volume] v) :
    backwardBesselProductFourier s a u = backwardBesselProductFourier s a v := by
  funext ξ
  apply integral_congr_ae
  filter_upwards [((volume : Measure Space).measurePreserving_sub_left ξ).quasiMeasurePreserving.ae_eq_comp h]
    with η hη
  exact congrArg (fun z ↦ a η * ((japaneseBracket ξ ^ s /
    japaneseBracket (ξ - η) ^ s : ℝ) : ℂ) * z) hη

/-- Applying the conjugated convolution to a weighted input gives the weighted
coefficient convolution of the original input. -/
theorem backwardBesselProductFourier_weighted (s : ℤ) (a v : Space → ℂ) (ξ : Space) :
    backwardBesselProductFourier s a (fun x ↦ ((japaneseBracket x ^ s : ℝ) : ℂ) * v x) ξ =
      ((japaneseBracket ξ ^ s : ℝ) : ℂ) * backwardCoefficientFourier volume a v ξ := by
  rw [backwardBesselProductFourier, backwardCoefficientFourier, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun η ↦ ?_
  rw [backwardBesselProductIntegrand]
  calc
    _ = (((japaneseBracket ξ ^ s / japaneseBracket (ξ - η) ^ s) *
        japaneseBracket (ξ - η) ^ s : ℝ) : ℂ) * (a η * v (ξ - η)) := by
      rw [Complex.ofReal_mul]
      ring
    _ = _ := by rw [div_mul_cancel₀ _ (zpow_pos (japaneseBracket_pos _) _).ne']

private theorem backwardBesselProductFourier_add (s : ℤ) {a u v : Space → ℂ}
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖))
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    backwardBesselProductFourier s a (u + v) =ᵐ[volume]
      backwardBesselProductFourier s a u + backwardBesselProductFourier s a v := by
  filter_upwards [(memLp_backwardBesselProductFourier s ha hm hu).1,
    (memLp_backwardBesselProductFourier s ha hm hv).1] with ξ hξu hξv
  change (∫ η, backwardBesselProductIntegrand s a (u + v) ξ η) =
    (∫ η, backwardBesselProductIntegrand s a u ξ η) +
      (∫ η, backwardBesselProductIntegrand s a v ξ η)
  rw [← integral_add hξu hξv]
  simp only [backwardBesselProductIntegrand, Pi.add_apply, mul_add]

private theorem backwardBesselProductFourier_smul (s : ℤ) (a u : Space → ℂ) (c : ℂ) :
    backwardBesselProductFourier s a (c • u) = c • backwardBesselProductFourier s a u := by
  funext ξ
  simp only [backwardBesselProductFourier, backwardBesselProductIntegrand, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun _ ↦ by ring

private noncomputable def backwardBesselProductLinear (s : ℤ) (a : Space → ℂ)
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖)) : L² →ₗ[ℂ] L² where
  toFun u := (memLp_backwardBesselProductFourier s ha hm (Lp.memLp u)).2.1.toLp
    (backwardBesselProductFourier s a u)
  map_add' u v := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    rw [backwardBesselProductFourier_congr s a (Lp.coeFn_add u v)]
    refine (backwardBesselProductFourier_add s ha hm (Lp.memLp u) (Lp.memLp v)).trans ?_
    exact ((Lp.coeFn_add _ _).trans
      ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm
  map_smul' c u := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    rw [backwardBesselProductFourier_congr s a (Lp.coeFn_smul c u),
      backwardBesselProductFourier_smul]
    exact ((Lp.coeFn_smul _ _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm

private theorem norm_backwardBesselProductLinear_apply_le (s : ℤ) (a : Space → ℂ)
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖)) (u : L²) :
    ‖backwardBesselProductLinear s a ha hm u‖ ≤
      ((2 : ℝ) ^ s.natAbs * backwardBesselMoment s a) * ‖u‖ := by
  have h := memLp_backwardBesselProductFourier s ha hm (Lp.memLp u)
  change ‖h.2.1.toLp (backwardBesselProductFourier s a u)‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def u, toReal_eLpNorm, toReal_eLpNorm]
  exact h.2.2

/-- The continuous complex-linear operator for coefficient multiplication in
order-`s` weighted Fourier coordinates. The Fourier coefficient includes the
normalization of the convolution. -/
noncomputable def backwardBesselProduct (s : ℤ) (a : Space → ℂ)
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖)) : L² →L[ℂ] L² :=
  (backwardBesselProductLinear s a ha hm).mkContinuous
    ((2 : ℝ) ^ s.natAbs * backwardBesselMoment s a)
    (norm_backwardBesselProductLinear_apply_le s a ha hm)

/-- The operator is represented almost everywhere by the conjugated convolution. -/
theorem coeFn_backwardBesselProduct_apply (s : ℤ) (a : Space → ℂ)
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖)) (u : L²) :
    ⇑(backwardBesselProduct s a ha hm u) =ᵐ[volume] backwardBesselProductFourier s a u :=
  MemLp.coeFn_toLp (memLp_backwardBesselProductFourier s ha hm (Lp.memLp u)).2.1

/-- For a profile with a square-integrable weighted representative, the operator gives
the weighted coefficient convolution almost everywhere. -/
theorem coeFn_backwardBesselProduct_weighted (s : ℤ) (a v : Space → ℂ)
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖))
    (hv : MemLp (fun x ↦ ((japaneseBracket x ^ s : ℝ) : ℂ) * v x) 2 volume) :
    ⇑(backwardBesselProduct s a ha hm (hv.toLp _)) =ᵐ[volume]
      fun ξ ↦ ((japaneseBracket ξ ^ s : ℝ) : ℂ) * backwardCoefficientFourier volume a v ξ := by
  refine (coeFn_backwardBesselProduct_apply s a ha hm (hv.toLp _)).trans ?_
  rw [backwardBesselProductFourier_congr s a (MemLp.coeFn_toLp hv)]
  exact .of_forall (backwardBesselProductFourier_weighted s a v)

private theorem backward_bessel_moment_nonneg (s : ℤ) (a : Space → ℂ) :
    0 ≤ backwardBesselMoment s a :=
  integral_nonneg fun η ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos η).le _) (norm_nonneg _)

/-- The operator norm is controlled by the weighted absolute Fourier moment. -/
theorem norm_backwardBesselProduct_le (s : ℤ) (a : Space → ℂ)
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖)) :
    ‖backwardBesselProduct s a ha hm‖ ≤ (2 : ℝ) ^ s.natAbs * backwardBesselMoment s a :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (by positivity) (backward_bessel_moment_nonneg s a)) _

private theorem integrable_backward_bessel_moment_sub (s : ℤ) {a b : Space → ℂ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hma : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖))
    (hmb : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖b η‖)) :
    Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η - b η‖) := by
  have hw : AEStronglyMeasurable (fun η : Space ↦ japaneseBracket η ^ s.natAbs) volume :=
    (lipschitzWith_japaneseBracket.continuous.pow s.natAbs).aestronglyMeasurable
  refine (hma.add hmb).mono' (hw.mul (ha.sub hb).norm) (.of_forall fun η ↦ ?_)
  have hη := pow_nonneg (japaneseBracket_pos η).le s.natAbs
  rw [Real.norm_of_nonneg (mul_nonneg hη (norm_nonneg _))]
  change japaneseBracket η ^ s.natAbs * ‖a η - b η‖ ≤
    japaneseBracket η ^ s.natAbs * ‖a η‖ + japaneseBracket η ^ s.natAbs * ‖b η‖
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hη

/-- The operator is Lipschitz in the coefficient with respect to the weighted absolute
Fourier moment of the difference. -/
theorem norm_backwardBesselProduct_sub_le (s : ℤ) {a b : Space → ℂ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hma : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖a η‖))
    (hmb : Integrable (fun η ↦ japaneseBracket η ^ s.natAbs * ‖b η‖)) :
    ‖backwardBesselProduct s a ha hma - backwardBesselProduct s b hb hmb‖ ≤
      (2 : ℝ) ^ s.natAbs * backwardBesselMoment s (a - b) := by
  have hm := integrable_backward_bessel_moment_sub s ha hb hma hmb
  have heq : backwardBesselProduct s a ha hma - backwardBesselProduct s b hb hmb =
      backwardBesselProduct s (a - b) (ha.sub hb) hm := by
    ext1 u
    rw [sub_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (backwardBesselProduct s a ha hma u)
        (backwardBesselProduct s b hb hmb u),
      coeFn_backwardBesselProduct_apply s a ha hma u,
      coeFn_backwardBesselProduct_apply s b hb hmb u,
      coeFn_backwardBesselProduct_apply s (a - b) (ha.sub hb) hm u,
      (memLp_backwardBesselProductFourier s ha hma (Lp.memLp u)).1,
      (memLp_backwardBesselProductFourier s hb hmb (Lp.memLp u)).1]
      with ξ hsub hξa hξb hξab hia hib
    rw [hsub, Pi.sub_apply, hξa, hξb, hξab]
    unfold backwardBesselProductFourier
    rw [← integral_sub hia hib]
    apply integral_congr_ae
    exact .of_forall fun _ ↦ by simp only [backwardBesselProductIntegrand, Pi.sub_apply, sub_mul]
  rw [heq]
  exact norm_backwardBesselProduct_le s (a - b) (ha.sub hb) hm

end NLW
