module

public import NLW.Scalar.AdjointCarrierCycles
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.CarrierCutoff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted pairings for the scalar adjoint -/

public section

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform

namespace NLW

variable {n : ℕ}

local notation "CT" => ScalarCoordinates n

/-- Multiply a physical test by a scalar function of time. -/
@[expose] noncomputable def scalarTimeWeight (H : ℝ → ℝ) (w : CT → ℂ) : CT → ℂ :=
  fun x ↦ H x.1 • w x

private theorem fderiv_scalarTimeWeight {H : ℝ → ℝ} {w : CT → ℂ}
    {x d : CT} {H' : ℝ} (hH : HasDerivAt H H' x.1) (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (scalarTimeWeight H w) x d =
      H x.1 • fderiv ℝ w x d + (d.1 * H') • w x := by
  have hf := (hH.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasFDerivAt)
  rw [show scalarTimeWeight H w = ((H ∘ Prod.fst) : CT → ℝ) • w from rfl,
    (hf.smul hw.hasFDerivAt).fderiv]
  rfl

/-- The carrier weight commutes with each physical spatial derivative. -/
theorem scalarSpatialDeriv_timeWeight {H : ℝ → ℝ} {w : CT → ℂ}
    (hH : Differentiable ℝ H) (hw : Differentiable ℝ w) (i : Fin n) :
    scalarSpatialDeriv i (scalarTimeWeight H w) = scalarTimeWeight H (scalarSpatialDeriv i w) := by
  funext x
  simp only [scalarSpatialDeriv, fderiv_scalarTimeWeight (hH _).hasDerivAt (hw x),
    scalarSpatialDirection, zero_mul, zero_smul, add_zero, scalarTimeWeight]

/-- The transport differentiates a time weight through its time derivative only.
In particular the half-divergence term stays in the weighted transport. -/
theorem scalarTransport_timeWeight {H : ℝ → ℝ} {w : CT → ℂ}
    {B : Fin n → CT → ℝ} (hB : ∀ i, Differentiable ℝ (B i))
    (hH : Differentiable ℝ H) (hw : Differentiable ℝ w) :
    scalarTransport B (scalarTimeWeight H w) =
      scalarTimeWeight H (scalarTransport B w) + scalarTimeWeight (deriv H) w := by
  have hHw : Differentiable ℝ (scalarTimeWeight H w) :=
    (hH.comp differentiable_fst).smul hw
  funext x
  rw [scalarTransport_apply (fun i ↦ hB i x) (hHw x)]
  simp only [fderiv_scalarTimeWeight (hH x.1).hasDerivAt (hw x), one_mul,
    scalarSpatialDirection, zero_mul, zero_smul, add_zero,
    Pi.add_apply, scalarTimeWeight, scalarTransport_apply (fun i ↦ hB i x) (hw x),
    smul_add, Finset.smul_sum, smul_smul, mul_comm (H x.1)]
  abel

/-- Multiplication by a time weight commutes with the spatial divergence form. -/
theorem scalarDivergenceOperator_timeWeight {H : ℝ → ℝ} {w : CT → ℂ}
    {b : Fin n → Fin n → CT → ℝ} (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hH : Differentiable ℝ H) (hw : ContDiff ℝ ∞ w) :
    scalarDivergenceOperator b (scalarTimeWeight H w) =
      scalarTimeWeight H (scalarDivergenceOperator b w) := by
  let flux (i : Fin n) : CT → ℂ := ∑ j, b i j • scalarSpatialDeriv j w
  have hf (i : Fin n) : Differentiable ℝ (flux i) :=
    Differentiable.sum fun j _ ↦ by
      have hj : ContDiff ℝ ∞ (scalarSpatialDeriv j w) :=
        (hw.fderiv_right (by simp)).clm_apply contDiff_const
      exact ((hb i j).smul hj).differentiable (by simp)
  have hf' (i : Fin n) :
      (∑ j, b i j • scalarSpatialDeriv j (scalarTimeWeight H w)) =
        scalarTimeWeight H (flux i) := by
    funext x
    simp only [scalarSpatialDeriv_timeWeight hH (hw.differentiable (by simp)),
      flux, Finset.sum_apply, Pi.smul_apply', scalarTimeWeight, Finset.smul_sum, smul_smul,
      mul_comm (H x.1)]
  change -(∑ i, scalarSpatialDeriv i (∑ j, b i j • scalarSpatialDeriv j (scalarTimeWeight H w))) =
    scalarTimeWeight H (-(∑ i, scalarSpatialDeriv i (flux i)))
  simp only [hf', scalarSpatialDeriv_timeWeight hH (hf _)]
  funext x
  simp only [Pi.neg_apply, Finset.sum_apply, scalarTimeWeight, smul_neg, Finset.smul_sum]

/-- The logarithmic derivative of the exponential carrier scale. -/
theorem hasDerivAt_carrierScale (h δ a : ℝ) :
    HasDerivAt (carrierScale h δ) (-δ * carrierScale h δ a) a := by
  unfold carrierScale
  convert ((hasDerivAt_id' a).const_mul (-δ)).exp.const_mul h using 1; ring

private theorem contDiff_carrierScale (h δ : ℝ) : ContDiff ℝ ∞ (carrierScale h δ) := by
  unfold carrierScale
  fun_prop

private theorem scalarShiftedOperator_carrierScale {B : Fin n → CT → ℝ}
    {b : Fin n → Fin n → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (V : CT → ℝ) (h δ c : ℝ) :
    scalarShiftedOperator B b V (c + δ) (scalarTimeWeight (carrierScale h δ) w) =
      scalarTimeWeight (carrierScale h δ) (scalarShiftedOperator B b V c w) := by
  let H := carrierScale h δ
  have hd : ∀ a, deriv (carrierScale h δ) a = -δ * H a := fun a ↦ (hasDerivAt_carrierScale h δ a).deriv
  have hA (u : CT → ℂ) (hu : Differentiable ℝ u) :
      scalarTransport B (scalarTimeWeight H u) + (c + δ) • scalarTimeWeight H u =
        scalarTimeWeight H (scalarTransport B u + c • u) := by
    rw [scalarTransport_timeWeight (fun i ↦ (hB i).differentiable (by simp))
      ((contDiff_carrierScale h δ).differentiable (by simp)) hu]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, scalarTimeWeight, hd, smul_add, mul_smul,
      neg_smul, add_smul, smul_comm (H x.1) c]
    abel
  have htw : IsTest w := ⟨hw, hc⟩
  have hAt : IsTest (scalarTransport B w + c • w) :=
    (isTest_transport hB htw).add (htw.const_smul c)
  change scalarShiftedOperator B b V (c + δ) (scalarTimeWeight H w) = _
  simp only [scalarShiftedOperator, hA w (hw.differentiable (by simp)),
    hA _ (hAt.1.differentiable (by simp))]
  rw [scalarDivergenceOperator_timeWeight hb ((contDiff_carrierScale h δ).differentiable (by simp)) hw]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply', scalarTimeWeight, smul_add, smul_comm (V x), H]

private theorem scalarTimeWeight_isTest {H : ℝ → ℝ} {w : CT → ℂ}
    (hH : ContDiff ℝ ∞ H) (hw : IsTest w) : IsTest (scalarTimeWeight H w) :=
  hw.smul (hH.comp contDiff_fst)

private theorem scalarRealPairing_self {w : CT → ℂ} (hw : IsTest w) :
    scalarRealPairing w w = scalarL2Norm w ^ 2 := by
  rw [scalarRealPairing_eq_testPairing hw.1.continuous hw.1.continuous hw.2, scalarL2Norm_sq]
  exact integral_congr_ae (.of_forall fun x ↦ realPair_self (w x))

private theorem scalarL2Norm_add_const_smul_sq {u v : CT → ℂ} (hu : IsTest u) (hv : IsTest v)
    (t : ℝ) :
    scalarL2Norm (u + t • v) ^ 2 = scalarL2Norm u ^ 2 +
      2 * t * scalarRealPairing u v + t ^ 2 * scalarL2Norm v ^ 2 := by
  have ht := hv.const_smul t
  have hs := hu.add ht
  have he (f g : CT → ℂ) (hf : IsTest f) (hg : IsTest g) :=
    scalarRealPairing_eq_testPairing hf.1.continuous hg.1.continuous hf.2
  have hsym : testPairing realPair v u = testPairing realPair u v :=
    integral_congr_ae (.of_forall fun x ↦ realPair_comm (v x) (u x))
  rw [← scalarRealPairing_self hs, he _ _ hs hs,
    pair_add_left realPair hu ht hs, pair_add_right realPair hu hu ht,
    pair_add_right realPair ht hu ht, pair_const_smul_right realPair t u v,
    pair_const_smul_left realPair t v u, pair_const_smul_left realPair t v (t • v),
    pair_const_smul_right realPair t v v, hsym,
    ← he _ _ hu hv, ← he _ _ hu hu, ← he _ _ hv hv,
    scalarRealPairing_self hu, scalarRealPairing_self hv]
  simp only [smul_eq_mul]
  ring

private theorem scalarRealPairing_timeWeight_both {H : ℝ → ℝ} {u v : CT → ℂ}
    (hH : Continuous H) (hu : Continuous u) (hv : Continuous v) (hc : HasCompactSupport u) :
    scalarRealPairing (scalarTimeWeight H u) (scalarTimeWeight H v) =
      scalarRealPairing u (scalarTimeWeight (fun a ↦ H a ^ 2) v) := by
  have hK := hH.comp (continuous_fst : Continuous (Prod.fst : CT → ℝ))
  have huu : Continuous (scalarTimeWeight H u) := hK.smul hu
  have hvv : Continuous (scalarTimeWeight H v) := hK.smul hv
  have hv₂ : Continuous (scalarTimeWeight (fun a ↦ H a ^ 2) v) := (hK.pow 2).smul hv
  have hsu : HasCompactSupport (scalarTimeWeight H u) := hc.smul_left (f := H ∘ Prod.fst)
  rw [scalarRealPairing_eq_testPairing huu hvv hsu, scalarRealPairing_eq_testPairing hu hv₂ hc]
  simp only [scalarTimeWeight, testPairing]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by simp only [map_smul, smul_apply, smul_smul, pow_two]

/-- The exact first carrier pairing on physical compact tests. The mixed
transport term has positive coefficient `2 * (δ + c)`. The rapid potential
loses its inverse square time weight, and the divergence form contributes
with the positive spatial sign. -/
theorem scalarShiftedOperator_carrier_weighted_pairing
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} (hV₀ : Continuous V₀) (hW₀ : Continuous W₀)
    {h : ℝ} (hh : 0 < h) (δ c : ℝ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    let H := carrierScale h δ
    let V : CT → ℝ := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
    let U := scalarTimeWeight H w
    let T := scalarTimeWeight H (scalarTransport B w)
    scalarRealPairing (scalarShiftedOperator B b V c w)
        (scalarTimeWeight (fun a ↦ H a ^ 2) w) =
      -scalarL2Norm T ^ 2 + 2 * (δ + c) * scalarRealPairing T U +
      (∫ x, ∑ i, ∑ j, b i j x *
        (scalarSpatialDeriv j U x * star (scalarSpatialDeriv i U x)).re) +
      ∫ x, ((c ^ 2 + W₀ x) * ‖U x‖ ^ 2 + V₀ x.1 * ‖w x‖ ^ 2) := by
  intro H V U T
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hV : Continuous V :=
    ((((hH.continuous.comp continuous_fst).inv₀ (fun x : CT ↦ (hHp x.1).ne')).pow 2).mul
      (hV₀.comp continuous_fst)).add hW₀
  have tw : IsTest w := ⟨hw, hwc⟩
  have tU : IsTest U := scalarTimeWeight_isTest hH tw
  have tD := isTest_transport hB tw
  have tT : IsTest T := scalarTimeWeight_isTest hH tD
  let P := scalarShiftedOperator B b V c w
  have hA {v : CT → ℂ} (tv : IsTest v) :
      IsTest (scalarTransport B v + c • v) :=
    (isTest_transport hB tv).add (tv.const_smul c)
  have hP := (hA (hA tw)).add (isTest_divergence hb tw)
  have hPc : Continuous P := hP.1.continuous.add (hV.smul hw.continuous)
  have hPs : HasCompactSupport P := hP.2.add hwc.smul_left
  have hconj : scalarShiftedOperator B b V (c + δ) U = scalarTimeWeight H P :=
    scalarShiftedOperator_carrierScale hB hb hw hwc V h δ c
  have he := scalarShiftedOperator_real_energy hB hb hH.continuous hHp hV₀ hW₀
    tU.1 tU.2 (c + δ)
  change scalarRealPairing (scalarShiftedOperator B b V (c + δ) U) U = _ at he
  rw [hconj, scalarRealPairing_timeWeight_both hH.continuous hPc hw.continuous hPs] at he
  have hDT : scalarTransport B U = T + (-δ) • U := by
    change scalarTransport B (scalarTimeWeight (carrierScale h δ) w) = _
    rw [scalarTransport_timeWeight (fun i ↦ (hB i).differentiable (by simp))
      (hH.differentiable (by simp)) (hw.differentiable (by simp))]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, T, U, H, scalarTimeWeight,
      (hasDerivAt_carrierScale h δ x.1).deriv, mul_smul]
  rw [hDT, scalarL2Norm_add_const_smul_sq tT tU] at he
  let F : CT → ℝ := fun x ↦ (c ^ 2 + W₀ x) * ‖U x‖ ^ 2 + V₀ x.1 * ‖w x‖ ^ 2
  have hFi : Integrable F :=
    ((continuous_const.add hW₀).mul (tU.1.continuous.norm.pow 2) |>.add
      ((hV₀.comp continuous_fst).mul (hw.continuous.norm.pow 2))).integrable_of_hasCompactSupport
      (hwc.mono fun x hx hz ↦ hx (by simp [U, scalarTimeWeight, hz]))
  have hsplit :
      (∫ x : CT, ((c + δ) ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖U x‖ ^ 2) =
        (2 * c * δ + δ ^ 2) * scalarL2Norm U ^ 2 + ∫ x, F x := by
    rw [scalarL2Norm_sq, ← integral_const_mul,
      ← integral_add ((integrable_sq_of_continuous_compact tU.1.continuous tU.2).const_mul _) hFi]
    apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    simp only [F, U, scalarTimeWeight, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [(hHp x.1).ne']; ring
  rw [hsplit] at he
  have hcross : scalarRealPairing T U = δ * scalarL2Norm U ^ 2 := by
    have hskew := pair_transport realPair hB tU tU
    have hsym : testPairing realPair U (scalarTransport B U) =
        testPairing realPair (scalarTransport B U) U :=
      integral_congr_ae (.of_forall fun x ↦ realPair_comm _ _)
    rw [hsym, hDT, pair_add_left realPair tT (tU.const_smul (-δ)) tU,
      pair_const_smul_left, ← scalarRealPairing_eq_testPairing tT.1.continuous tU.1.continuous tT.2,
      ← scalarRealPairing_eq_testPairing tU.1.continuous tU.1.continuous tU.2,
      scalarRealPairing_self tU, smul_eq_mul] at hskew
    linarith only [hskew]
  change scalarRealPairing P (scalarTimeWeight (fun a ↦ H a ^ 2) w) = _
  rw [he]
  linear_combination - (2 * c) * hcross

private theorem abs_scalarRealPairing_le {u v : CT → ℂ}
    (hu : Continuous u) (hv : Continuous v) (huc : HasCompactSupport u)
    (hvc : HasCompactSupport v) :
    |scalarRealPairing u v| ≤ scalarL2Norm u * scalarL2Norm v := by
  rw [scalarRealPairing_eq_testPairing hu hv huc, testPairing]
  have hi := integrable_pairing realPair hu hv huc
  have hp : Integrable (fun x : CT ↦ ‖u x‖ * ‖v x‖) :=
    (hu.norm.mul hv.norm).integrable_of_hasCompactSupport
    (huc.mono fun x hx hz ↦ hx (by simp [hz]))
  calc
    _ ≤ ∫ x, |realPair (u x) (v x)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ realPair (u x) (v x))
    _ ≤ ∫ x, ‖u x‖ * ‖v x‖ := integral_mono hi.abs hp fun x ↦ by
      rw [realPair_apply]
      exact abs_re_mul_star_le _ _
    _ ≤ _ := by
      have ht : ENNReal.ofReal 2 = 2 := by norm_num
      have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (ht.symm ▸ memLp_of_continuous_compact hu huc)
        (ht.symm ▸ memLp_of_continuous_compact hv hvc)
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, scalarL2Norm] using hh

private theorem scalarL2Norm_weight_le {H : ℝ → ℝ} {u : CT → ℂ}
    (hH : Continuous H) (hu : Continuous u) (huc : HasCompactSupport u)
    (hbound : ∀ x, u x ≠ 0 → |H x.1| ≤ 1) :
    scalarL2Norm (scalarTimeWeight H u) ≤ scalarL2Norm u := by
  apply (sq_le_sq₀ (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _)).mp
  simp only [scalarL2Norm_sq]
  apply integral_mono (integrable_sq_of_continuous_compact
    ((hH.comp continuous_fst).smul hu) huc.smul_left)
    (integrable_sq_of_continuous_compact hu huc)
  intro x
  by_cases hx : u x = 0
  · change ‖H x.1 • u x‖ ^ 2 ≤ ‖u x‖ ^ 2
    simp [hx]
  · change ‖H x.1 • u x‖ ^ 2 ≤ ‖u x‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs]
    apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg (u x))

/-- The first carrier bound, uniform in the location and length of the compact
time support. The mixed transport pairing is absorbed by Cauchy–Schwarz.
The Fourier bracket uses angular frequency `2 * π • ξ` in Mathlib coordinates. -/
theorem scalarShiftedOperator_carrier_transport_sq_le
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} (hV₀ : Continuous V₀) (hW₀ : Continuous W₀)
    {K h δ : ℝ} (hK : 0 ≤ K) (hbK : ∀ i j x, |b i j x| ≤ K)
    (hVK : ∀ a, |V₀ a| ≤ K) (hWK : ∀ x, |W₀ x| ≤ K)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (c : ℝ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hfwd : ∀ x ∈ tsupport w, 0 ≤ x.1) :
    let H := carrierScale h δ
    let P := scalarShiftedOperator B b (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c w
    scalarL2Norm (scalarTimeWeight H (scalarTransport B w)) ^ 2 ≤
      2 * ((n : ℝ) * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) *
        scalarL2Norm (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
          scalarBracketFrequency z.2 • scalarSpatialFourier w z) ^ 2 +
      2 * (scalarL2Norm P * scalarL2Norm w) := by
  intro H P
  let U := scalarTimeWeight H w
  let T := scalarTimeWeight H (scalarTransport B w)
  let U₂ := scalarTimeWeight (fun a ↦ H a ^ 2) w
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hscale (x : CT) (hx : x ∈ tsupport w) : |H x.1| ≤ 1 := by
    rw [abs_of_pos (hHp _)]
    exact (carrierScale_mem_Icc hh.le hδ (hfwd x hx)).2.trans hh₁
  have tw : IsTest w := ⟨hw, hwc⟩
  have tU : IsTest U := scalarTimeWeight_isTest hH tw
  have tU₂ : IsTest U₂ := scalarTimeWeight_isTest (hH.pow 2) tw
  have tT : IsTest T := scalarTimeWeight_isTest hH (isTest_transport hB tw)
  have hU := scalarL2Norm_weight_le hH.continuous hw.continuous hwc
    (fun x hx ↦ hscale x (subset_tsupport w hx))
  have hU₂ := scalarL2Norm_weight_le (H := fun a ↦ H a ^ 2) (hH.continuous.pow 2) hw.continuous hwc
    (fun x hx ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [one_pow] using pow_le_pow_left₀ (hHp x.1).le
        ((le_abs_self _).trans (hscale x (subset_tsupport w hx))) 2)
  have hDi (i : Fin n) : scalarL2Norm (scalarSpatialDeriv i U) ≤
      scalarL2Norm (scalarSpatialDeriv i w) := by
    rw [show scalarSpatialDeriv i U =
      scalarTimeWeight H (scalarSpatialDeriv i w) from
        scalarSpatialDeriv_timeWeight (hH.differentiable (by simp)) (hw.differentiable (by simp)) i]
    exact scalarL2Norm_weight_le hH.continuous (tw.direction _).1.continuous (tw.direction _).2
      (fun x hx ↦ hscale x (tsupport_fderiv_apply_subset ℝ _
        (subset_tsupport (scalarSpatialDeriv i w) hx)))
  let V : CT → ℝ := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
  have hV : Continuous V :=
    ((((hH.continuous.comp continuous_fst).inv₀ (fun x : CT ↦ (hHp x.1).ne')).pow 2).mul
      (hV₀.comp continuous_fst)).add hW₀
  have hA {v : CT → ℂ} (tv : IsTest v) :
      IsTest (scalarTransport B v + c • v) :=
    (isTest_transport hB tv).add (tv.const_smul c)
  have hP := (hA (hA tw)).add (isTest_divergence hb tw)
  have hp := (neg_le_abs (scalarRealPairing P U₂)).trans
    ((abs_scalarRealPairing_le (hP.1.continuous.add (hV.smul hw.continuous))
      tU₂.1.continuous (hP.2.add hwc.smul_left) tU₂.2).trans
        (mul_le_mul_of_nonneg_left hU₂ (scalarL2Norm_nonneg P)))
  change -scalarRealPairing P U₂ ≤ scalarL2Norm P * scalarL2Norm w at hp
  have hcross := (abs_scalarRealPairing_le tT.1.continuous tU.1.continuous tT.2 tU.2).trans
    (mul_le_mul_of_nonneg_left hU (scalarL2Norm_nonneg T))
  have habsorb : 2 * (δ + c) * scalarRealPairing T U ≤
      (1 / 2) * scalarL2Norm T ^ 2 + 2 * (δ + c) ^ 2 * scalarL2Norm w ^ 2 := by
    calc
      _ ≤ |2 * (δ + c) * scalarRealPairing T U| := le_abs_self _
      _ ≤ 2 * |δ + c| * (scalarL2Norm T * scalarL2Norm w) := by
        rw [abs_mul, abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left hcross (by positivity)
      _ ≤ _ := by
        have hs := sq_nonneg (scalarL2Norm T - 2 * (|δ + c| * scalarL2Norm w))
        rw [sub_sq, mul_pow, mul_pow, sq_abs] at hs
        nlinarith only [hs]
  have hspace := (integral_scalar_spatial_energy_le hK (fun i j ↦ (hb i j).continuous) hbK tU).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (scalarL2Norm_nonneg _) (hDi i) 2) (by positivity))
  have hpot :
      (∫ x : CT, (c ^ 2 + W₀ x) * ‖U x‖ ^ 2 + V₀ x.1 * ‖w x‖ ^ 2) ≤
        (c ^ 2 + 2 * K) * scalarL2Norm w ^ 2 := by
    have hI := integrable_sq_of_continuous_compact hw.continuous hwc
    have hIU := integrable_sq_of_continuous_compact tU.1.continuous tU.2
    have hWV : Integrable (fun x : CT ↦ (c ^ 2 + W₀ x) * ‖U x‖ ^ 2) :=
      ((continuous_const.add hW₀).mul (tU.1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (tU.2.mono fun x hx hz ↦ hx (by simp [hz]))
    have hVV : Integrable (fun x : CT ↦ V₀ x.1 * ‖w x‖ ^ 2) :=
      ((hV₀.comp continuous_fst).mul (hw.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hwc.mono fun x hx hz ↦ hx (by simp [hz]))
    rw [integral_add hWV hVV]
    have hWbd := integral_mono hWV (hIU.const_mul (c^2 + K)) (fun x ↦
      mul_le_mul_of_nonneg_right (add_le_add_right ((le_abs_self _).trans (hWK x)) _) (sq_nonneg _))
    have hVbd := integral_mono hVV (hI.const_mul K) (fun x ↦
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hVK x.1)) (sq_nonneg _))
    rw [integral_const_mul, ← scalarL2Norm_sq] at hWbd hVbd
    have hUbd := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (scalarL2Norm_nonneg _) hU 2) (show 0 ≤ c^2 + K by positivity)
    linarith only [hWbd, hVbd, hUbd]
  have he := scalarShiftedOperator_carrier_weighted_pairing hB hb hV₀ hW₀ hh δ c hw hwc
  change scalarRealPairing P U₂ =
    -scalarL2Norm T ^ 2 + 2 * (δ + c) * scalarRealPairing T U +
      (∫ x, ∑ i, ∑ j, b i j x *
        (scalarSpatialDeriv j U x * star (scalarSpatialDeriv i U x)).re) +
      ∫ x, (c ^ 2 + W₀ x) * ‖U x‖ ^ 2 + V₀ x.1 * ‖w x‖ ^ 2 at he
  have hG := (scalarBracketFrequency_plancherel hw hwc).2
  rw [hG]
  change scalarL2Norm T ^ 2 ≤ _
  have hG₀ : 0 ≤ ∑ i : Fin n, scalarL2Norm (scalarSpatialDeriv i w) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hcoef : 0 ≤ c ^ 2 + 2 * K + 2 * (δ+c)^2 := by positivity
  nlinarith only [he, hp, habsorb, hspace, hpot, mul_nonneg hcoef hG₀,
    mul_nonneg (show 0 ≤ (n : ℝ) * K by positivity) (sq_nonneg (scalarL2Norm w))]

local notation "Y₃" => EuclideanSpace ℝ (Fin 3)
local notation "FT₃" => ℝ × Y₃

/-- In angular frequency, the first transport commutator multiplied by `H`
is the sum of the cubic saturation term and the midpoint spatial commutator.
The integrability conditions allow the two Weyl integrals to be subtracted. -/
theorem carrierScale_smul_transport_commutator_fourier {σ : Measure Y₃}
    (q : ℝ → Y₃ → Y₃ → ℂ) (v : FT₃ → ℂ) (h δ a : ℝ) (ξ : Y₃)
    (hv : DifferentiableAt ℝ (fun t ↦ v (t, ξ)) a)
    (hq : Integrable (fun z ↦ q a z (ξ - (1 / 2 : ℝ) • z) * v (a, ξ - z)) σ)
    (hqQ : Integrable (fun z ↦ q a z (ξ - (1 / 2 : ℝ) • z) *
      ((carrierQ (carrierScale h δ a) (ξ - z) : ℂ) * v (a, ξ - z))) σ) :
    let H := carrierScale h δ
    let Q (t : ℝ) := carrierQ (H t)
    let R := carrierR (H a)
    H a •
      ((deriv (fun t ↦ Q t ξ • v (t, ξ)) a +
          weylFourierOp σ (q a) (fun x ↦ Q a x • v (a, x)) ξ) -
        Q a ξ • (deriv (fun t ↦ v (t, ξ)) a +
          weylFourierOp σ (q a) (fun x ↦ v (a, x)) ξ)) =
      (δ * R ξ ^ 3) • v (a, ξ) +
        weylFourierOp σ (adjointMultiplierCommutatorAmplitude (q a) R)
          (fun x ↦ v (a, x)) ξ := by
  intro H Q R
  have ht : deriv (fun t ↦ Q t ξ • v (t, ξ)) a =
      Q a ξ • deriv (fun t ↦ v (t, ξ)) a + (δ * Q a ξ * R ξ ^ 2) • v (a, ξ) :=
    ((hasDerivAt_carrierQ h δ a ξ).smul hv.hasDerivAt).deriv
  have hs :
      weylFourierOp σ (q a) (fun x ↦ Q a x • v (a, x)) ξ -
        Q a ξ • weylFourierOp σ (q a) (fun x ↦ v (a, x)) ξ =
      weylFourierOp σ (adjointMultiplierCommutatorAmplitude (q a) (Q a))
        (fun x ↦ v (a, x)) ξ :=
    weyl_fourier_commutator_multiplier (q a) (Q a) (fun x ↦ v (a, x)) ξ hq hqQ
  have hR :
      H a • weylFourierOp σ (adjointMultiplierCommutatorAmplitude (q a) (Q a))
          (fun x ↦ v (a, x)) ξ =
        weylFourierOp σ (adjointMultiplierCommutatorAmplitude (q a) R)
          (fun x ↦ v (a, x)) ξ := by
    simp only [weylFourierOp, ← integral_smul]
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    simp only [adjointMultiplierCommutatorAmplitude, R, carrierR,
      show Q a = carrierQ (H a) from rfl, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [ht, smul_add, show
    Q a ξ • deriv (fun t ↦ v (t, ξ)) a + (δ * Q a ξ * R ξ ^ 2) • v (a, ξ) +
        weylFourierOp σ (q a) (fun x ↦ Q a x • v (a, x)) ξ -
      (Q a ξ • deriv (fun t ↦ v (t, ξ)) a +
        Q a ξ • weylFourierOp σ (q a) (fun x ↦ v (a, x)) ξ) =
    (δ * Q a ξ * R ξ ^ 2) • v (a, ξ) +
      (weylFourierOp σ (q a) (fun x ↦ Q a x • v (a, x)) ξ -
        Q a ξ • weylFourierOp σ (q a) (fun x ↦ v (a, x)) ξ) by abel,
    hs, smul_add, hR, smul_smul]
  rw [show H a * (δ * Q a ξ * R ξ ^ 2) = δ * R ξ ^ 3 by
    change H a * (δ * Q a ξ * (H a * Q a ξ) ^ 2) = δ * (H a * Q a ξ) ^ 3
    ring]

private theorem abs_scalarRealPairing_le_lpNorm {X : Type*} [MeasureSpace X] {f g : X → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) :
    |(∫ x, (f x * star (g x)).re)| ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  have hi : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) := hf.norm.integrable_mul hg.norm
  have hi' : Integrable (fun x ↦ (f x * star (g x)).re) :=
    hi.mono' (Complex.continuous_re.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.mul (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)))
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_re_mul_star_le _ _)
  calc
    _ ≤ ∫ x, |(f x * star (g x)).re| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : X ↦ (f x * star (g x)).re)
    _ ≤ ∫ x, ‖f x‖ * ‖g x‖ := integral_mono hi'.abs hi fun x ↦ abs_re_mul_star_le _ _
    _ ≤ _ := by
      rw [← scalarL2Norm_eq_lpNorm hf.aestronglyMeasurable,
        ← scalarL2Norm_eq_lpNorm hg.aestronglyMeasurable]
      have ht : ENNReal.ofReal 2 = 2 := by norm_num
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, scalarL2Norm] using
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (ht.symm ▸ hf) (ht.symm ▸ hg)

private theorem memLp_scalarSpatialFourier {w : CT → ℂ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) :
    MemLp (scalarSpatialFourier w) 2 volume ∧ lpNorm (scalarSpatialFourier w) 2 volume = scalarL2Norm w := by
  have hm : AEStronglyMeasurable (scalarSpatialFourier w) volume :=
    (measurable_scalarSpatialFourier hw.continuous).aestronglyMeasurable
  obtain ⟨hi, he⟩ := integral_spatialFourier_sq hw hc
  exact ⟨(memLp_two_iff_integrable_sq_norm hm).2 hi, by
    simp only [← scalarL2Norm_eq_lpNorm hm, scalarL2Norm, he]⟩

/-- The explicit first weighted transport commutator in the spatial Fourier
transform. The Weyl data are in angular coordinates. -/
@[expose] noncomputable def adjointFirstWeightedCommutator (σ : Measure Y₃)
    (q : ℝ → Y₃ → Y₃ → ℂ) (h δ : ℝ) (F : FT₃ → ℂ) (p : FT₃) : ℂ :=
  let H := carrierScale h δ p.1
  let ξ := adjointAngularFrequency p.2
  (δ * carrierR H ξ ^ 3) • F p +
    weylFourierOp σ (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR H))
      (fun x ↦ adjointAngularProfile F (p.1, x)) ξ

private theorem memLp_adjoint_cubic_saturation {h : ℝ} (hh : 0 ≤ h) (δ : ℝ)
    {F : FT₃ → ℂ} (hFm : Measurable F) (hF₂ : MemLp F 2 volume) :
    let L := fun p : FT₃ ↦ (δ * carrierR (carrierScale h δ p.1) (adjointAngularFrequency p.2) ^ 3) • F p
    MemLp L 2 volume ∧ lpNorm L 2 volume ≤ |δ| * lpNorm F 2 volume := by
  intro L
  let R := fun p : FT₃ ↦ carrierR (carrierScale h δ p.1) (adjointAngularFrequency p.2)
  have hRm₀ : Measurable (fun p : FT₃ ↦ carrierR (carrierScale h δ p.1) p.2) :=
    measurable_carrierR (E := Y₃) (contDiff_carrierScale h δ).continuous.measurable
  have hRm : Measurable R := hRm₀.comp (adjointAngularCoordinates (n := 3)).measurable
  have hR (p : FT₃) : 0 ≤ R p ∧ R p ≤ 1 :=
    let hH₀ : 0 ≤ carrierScale h δ p.1 := mul_nonneg hh (Real.exp_pos _).le
    ⟨mul_nonneg hH₀ (carrierQ_pos_le_bracket _ _).1.le,
      (carrierR_compare hH₀ _).2.trans (min_le_left ..)⟩
  have h₁ : MemLp (fun p : FT₃ ↦ (1 : ℝ) • F p) 2 volume := by simpa only [one_smul] using hF₂
  simpa only [one_smul, L, R] using carrier_memLp_of_abs_le
    (m := fun p : FT₃ ↦ δ * R p ^ 3)
    (measurable_const.mul (hRm.pow_const 3)) hFm.aestronglyMeasurable (abs_nonneg δ)
    h₁ (Filter.Eventually.of_forall fun p ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hR p).1 _), abs_one]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_pow] using pow_le_pow_left₀ (hR p).1 (hR p).2 3) (abs_nonneg δ))

/-- The first weighted drift commutator costs the third coefficient moment and
the absolute slow rate, with no derivative on the Fourier input. -/
theorem memLp_adjointFirstWeightedCommutator {σ : Measure Y₃} [SFinite σ]
    {q : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ}
    (hq : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    {h : ℝ} (hh : 0 ≤ h) (δ : ℝ) {F : FT₃ → ℂ} (hFm : Measurable F) (hF₂ : MemLp F 2 volume) :
    MemLp (adjointFirstWeightedCommutator σ q h δ F) 2 volume ∧
      lpNorm (adjointFirstWeightedCommutator σ q h δ F) 2 volume ≤
        (|δ| + ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ) * lpNorm F 2 volume := by
  let H := carrierScale h δ
  let J (p : FT₃) := weylFourierOp σ
    (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR (H p.1)))
    (fun x ↦ adjointAngularProfile F (p.1, x)) (adjointAngularFrequency p.2)
  let L (p : FT₃) := (δ * carrierR (H p.1) (adjointAngularFrequency p.2) ^ 3) • F p
  obtain ⟨hL, hLn⟩ := memLp_adjoint_cubic_saturation hh δ hFm hF₂
  have hH : Measurable H := (contDiff_carrierScale h δ).continuous.measurable
  have hH₀ (a : ℝ) : 0 ≤ H a := mul_nonneg hh (Real.exp_pos _).le
  have hJq (a : ℝ) (z x : Y₃) : ‖q a z x‖ ≤ A z * japaneseBracket x ^ (0 + 1 : ℕ) := by
    simpa only [zero_add, pow_one] using hqA a z x
  have hF₂' : MemLp (fun p : FT₃ ↦ scalarBracketFrequency p.2 ^ (0 : ℕ) • F p) 2 volume := by
    simpa only [pow_zero, one_smul] using hF₂
  obtain ⟨hJ, hJn⟩ := memLp_adjoint_carrierR_commutator_physical
    (q := q) (A := A) (v := F) 0 hH (.of_forall hH₀) hq hA hJq hI hFm hF₂'
  change MemLp J 2 volume at hJ
  change MemLp L 2 volume at hL
  change lpNorm L 2 volume ≤ _ at hLn
  have hJbound : lpNorm J 2 volume ≤
      (∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ) * lpNorm F 2 volume := by
    simpa only [Nat.zero_add, pow_zero, one_smul] using hJn
  change MemLp (L + J) 2 volume ∧ lpNorm (L + J) 2 volume ≤ _
  refine ⟨hL.add hJ, (lpNorm_add_le hL (by norm_num)).trans ?_⟩
  rw [add_mul]
  exact add_le_add hLn hJbound

/-- The saturated cutoff test is square integrable, with its norm bounded by
the first-order physical Fourier norm of the original compact test. -/
theorem memLp_adjoint_carrierQ_of_test (H : ℝ → ℝ) (hH : Measurable H)
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    let G := scalarSpatialFourier w
    let QG := fun p : FT₃ ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) • G p
    MemLp QG 2 volume ∧
      lpNorm QG 2 volume ≤ scalarL2Norm (fun p : FT₃ ↦ scalarBracketFrequency p.2 • G p) := by
  intro G QG
  have hG := (scalarBracketFrequency_plancherel hw hwc).1
  have hGA : MemLp (fun p : FT₃ ↦ japaneseBracket p.2 • adjointAngularProfile G p) 2
      (adjointAngularMeasure 3) :=
    (memLp_adjointAngularProfile_iff G (fun _ y ↦ japaneseBracket y) 2).2
      (by simpa only [japaneseBracket_adjointAngularFrequency] using hG)
  have hGm : Measurable (adjointAngularProfile G) :=
    (measurable_scalarSpatialFourier hw.continuous).comp adjointAngularCoordinates.symm.measurable
  obtain ⟨hQA, hQAn⟩ := memLp_carrierQ_of_bracket hH hGm.aestronglyMeasurable hGA
  refine ⟨(memLp_adjointAngularProfile_iff G (fun a y ↦ carrierQ (H a) y) 2).1 hQA, ?_⟩
  rw [lpNorm_adjointAngularProfile G (fun a y ↦ carrierQ (H a) y),
    lpNorm_adjointAngularProfile G (fun _ y ↦ japaneseBracket y)] at hQAn
  rw [scalarL2Norm_eq_lpNorm hG.aestronglyMeasurable]
  simpa only [japaneseBracket_adjointAngularFrequency] using hQAn

/-- Cauchy–Schwarz bounds the explicit Fourier commutator paired with the
cutoff test. For the mixed derivative term the first input is the physical
test `HDw`. -/
theorem abs_adjoint_first_commutator_pairing_le {σ : Measure Y₃} [SFinite σ]
    {q : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ}
    (hq : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    {h : ℝ} (hh : 0 ≤ h) (δ : ℝ) {u w : ScalarCoordinates 3 → ℂ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    let F := adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier u)
    let G := fun p : FT₃ ↦ carrierQ (carrierScale h δ p.1) (adjointAngularFrequency p.2) •
      scalarSpatialFourier w p
    |(∫ p : FT₃, (F p * star (G p)).re)| ≤
      (|δ| + ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ) * scalarL2Norm u *
        scalarL2Norm (fun p : FT₃ ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p) := by
  intro F G
  obtain ⟨hU, hUn⟩ := memLp_scalarSpatialFourier hu huc
  obtain ⟨hF, hFn⟩ := memLp_adjointFirstWeightedCommutator hq hA hqA hI hh δ
    (measurable_scalarSpatialFourier hu.continuous) hU
  obtain ⟨hG, hGn⟩ := memLp_adjoint_carrierQ_of_test (carrierScale h δ)
    (contDiff_carrierScale h δ).continuous.measurable hw hwc
  rw [hUn] at hFn
  exact (abs_scalarRealPairing_le_lpNorm hF hG).trans
    (mul_le_mul hFn hGn lpNorm_nonneg (le_trans lpNorm_nonneg hFn))

/-- Young's inequality absorbs the mixed first-commutator term on the
once-weighted physical drift. The coefficient enters through the same
third moment as in the first commutator bound. -/
theorem two_abs_adjoint_first_commutator_drift_pairing_le {σ : Measure Y₃} [SFinite σ]
    {q : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ}
    (hq : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {h : ℝ} (hh : 0 ≤ h) (δ : ℝ) {w : ScalarCoordinates 3 → ℂ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    let H := carrierScale h δ
    let U := scalarTimeWeight H (scalarTransport B w)
    let F := adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier U)
    let G := fun p : FT₃ ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) • scalarSpatialFourier w p
    2 * |(∫ p : FT₃, (F p * star (G p)).re)| ≤
      scalarL2Norm U ^ 2 +
        ((|δ| + ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ) *
          scalarL2Norm (fun p : FT₃ ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p)) ^ 2 := by
  intro H U F G
  have hU : IsTest U :=
    scalarTimeWeight_isTest (contDiff_carrierScale h δ) (isTest_transport hB ⟨hw, hwc⟩)
  have hb := abs_adjoint_first_commutator_pairing_le hq hA hqA hI hh δ hU.1 hU.2 hw hwc
  let C := |δ| + ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ
  let S := scalarL2Norm (fun p : FT₃ ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p)
  change |(∫ p : FT₃, (F p * star (G p)).re)| ≤ C * scalarL2Norm U * S at hb
  change _ ≤ scalarL2Norm U ^ 2 + (C * S) ^ 2
  nlinarith only [hb, sq_nonneg (scalarL2Norm U - C * S)]

/-- The exact remainder for the second carrier pairing in terms of the
bounded multiplier `R = HQ`. The term differentiated on the input uses
`HDx`, while the time-only rapid potential cancels. This identity applies
on a common invariant operator domain. -/
theorem carrier_weighted_operator_cutoff_saturated
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D H M V W Q : E →ₗ[ℝ] E} {δ c : ℝ} (x : E)
    (hDH : ∀ u, D (H u) = H (D u) - δ • H u)
    (hQH : ∀ u, Q (H u) = H (Q u))
    (hVQ : ∀ u, V (Q u) = Q (V u))
    (hMH : ∀ u, M (H u) = H (M u))
    (hWH : ∀ u, W (H u) = H (W u)) :
    let R := H.comp Q
    let F := carrierCommutator D R + δ • R
    let G := carrierCommutator D (carrierCommutator D R) +
      (2 * δ) • carrierCommutator D R + δ ^ 2 • R
    carrierWeightedOperator D H M V W c (Q x) =
      Q (carrierWeightedOperator D H M V W c x) + H (G x) +
        (2 : ℝ) • F (H (D x)) + (2 * c) • H (F x) +
        H (carrierCommutator (M + W) R x) := by
  intro R F G
  have hF (u : E) : H (carrierCommutator D Q u) = F u :=
    (adjoint_carrier_commutators_mul_weight u hDH).1
  have hG : H (carrierCommutator D (carrierCommutator D Q) x) = G x :=
    (adjoint_carrier_commutators_mul_weight x hDH).2
  have hm (u : E) : (M + W) (H u) = H ((M + W) u) := by
    simp only [LinearMap.add_apply, hMH, hWH, map_add]
  have hs : H (carrierCommutator (M + W) Q x) = carrierCommutator (M + W) R x :=
    adjoint_carrier_spatial_commutator_mul_weight hm x
  have hder : H (H (carrierCommutator D Q (D x))) = F (H (D x)) := by
    rw [← hF, carrier_commutator_weight (D x) hDH hQH]
  rw [carrier_weighted_operator_cutoff x hQH hVQ, hG, hF x, hder, ← hs]
  simp only [carrierCommutator_apply, LinearMap.add_apply, map_add, map_sub]
  abel

private theorem memLp_adjoint_carrierR_physical {H : ℝ → ℝ}
    (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a) {F : FT₃ → ℂ} (hF : MemLp F 2 volume) :
    let RF := fun p : FT₃ ↦ carrierR (H p.1) (adjointAngularFrequency p.2) • F p
    MemLp RF 2 volume ∧ lpNorm RF 2 volume ≤ lpNorm F 2 volume := by
  intro RF
  have hFA : MemLp (adjointAngularProfile F) 2 (adjointAngularMeasure 3) := by
    have h := (memLp_adjointAngularProfile_iff F (fun _ _ ↦ 1) 2).2
      (by simpa only [one_smul] using hF)
    simpa only [one_smul] using h
  obtain ⟨hR, hRn⟩ := memLp_carrierR_of_memLp hH (.of_forall fun p ↦ hH₀ p.1) hFA
  refine ⟨(memLp_adjointAngularProfile_iff F (fun a x ↦ carrierR (H a) x) 2).1 hR, ?_⟩
  have hnorm := lpNorm_adjointAngularProfile F (fun _ _ ↦ 1) 2
  simp only [one_smul] at hnorm
  rw [lpNorm_adjointAngularProfile F (fun a x ↦ carrierR (H a) x), hnorm] at hRn
  exact hRn

/-- The spatial and bounded-potential remainder can be paired after moving its
outer factor `H` onto the cutoff test. For an order-two Weyl coefficient
the bound uses the fourth coefficient moment. -/
theorem abs_adjoint_spatial_commutator_pairing_le {σ : Measure Y₃} [SFinite σ]
    {q : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ}
    (hq : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x ^ 2)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 4) σ)
    {H : ℝ → ℝ} (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a)
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    let F := scalarSpatialFourier w
    let J (p : FT₃) := weylFourierOp σ
      (adjointMultiplierCommutatorAmplitude (q p.1) (carrierR (H p.1)))
      (fun x ↦ adjointAngularProfile F (p.1, x)) (adjointAngularFrequency p.2)
    let RF := fun p : FT₃ ↦ carrierR (H p.1) (adjointAngularFrequency p.2) • F p
    |(∫ p : FT₃, (J p * star (RF p)).re)| ≤
      (∫ z, A z * (2 * japaneseBracket z) ^ 4 ∂σ) *
        scalarL2Norm (fun p : FT₃ ↦ scalarBracketFrequency p.2 • F p) * scalarL2Norm w := by
  intro F J RF
  obtain ⟨hF, hFn⟩ := memLp_scalarSpatialFourier hw hwc
  obtain ⟨hRF, hRFn⟩ := memLp_adjoint_carrierR_physical hH hH₀ hF
  have hB := (scalarBracketFrequency_plancherel hw hwc).1
  have hB₁ : MemLp (fun p : FT₃ ↦ scalarBracketFrequency p.2 ^ (1 : ℕ) • F p) 2 volume := by
    simpa only [pow_one] using hB
  obtain ⟨hJ, hJn⟩ := memLp_adjoint_carrierR_commutator_physical
    (q := q) (A := A) (v := F) 1 hH (.of_forall hH₀) hq hA hqA hI
    (measurable_scalarSpatialFourier hw.continuous) hB₁
  have hJbound : lpNorm J 2 volume ≤
      (∫ z, A z * (2 * japaneseBracket z) ^ 4 ∂σ) *
        scalarL2Norm (fun p : FT₃ ↦ scalarBracketFrequency p.2 • F p) := by
    rw [scalarL2Norm_eq_lpNorm hB.aestronglyMeasurable]
    simpa only [Nat.reduceAdd, pow_one] using hJn
  rw [hFn] at hRFn
  exact (abs_scalarRealPairing_le_lpNorm hJ hRF).trans
    (mul_le_mul hJbound hRFn lpNorm_nonneg (le_trans lpNorm_nonneg hJbound))

/-- For forward compact tests the sum of the cutoff norm and its weighted
first-order spatial norm is bounded uniformly over the time support. -/
theorem adjoint_cutoff_pairing_sizes_of_test
    {h δ : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hfwd : ∀ x ∈ tsupport w, 0 ≤ x.1) :
    let H := carrierScale h δ
    let F := scalarSpatialFourier w
    lpNorm (fun p : FT₃ ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) • F p) 2 volume +
      lpNorm (fun p : FT₃ ↦ scalarBracketFrequency p.2 •
        (carrierR (H p.1) (adjointAngularFrequency p.2) • F p)) 2 volume ≤
      2 * lpNorm (fun p : FT₃ ↦ scalarBracketFrequency p.2 • F p) 2 volume := by
  intro H F
  have hH : Measurable H := (contDiff_carrierScale h δ).continuous.measurable
  have hH₀ (a : ℝ) : 0 ≤ H a := mul_nonneg hh (Real.exp_pos _).le
  have hH₁ (p : FT₃) (hp : F p ≠ 0) : H p.1 ≤ 1 := by
    have ha : 0 ≤ p.1 := by
      by_contra! hneg
      have hz : w ∘ scalarSliceMap p.1 = 0 := by
        funext y
        change w (p.1, WithLp.ofLp y) = 0
        by_contra hy
        exact (not_le_of_gt hneg) (hfwd _ (subset_tsupport w hy))
      apply hp
      change 𝓕 (w ∘ scalarSliceMap p.1) p.2 = 0
      rw [hz, Real.fourier_eq']
      simp only [Pi.zero_apply, smul_zero, integral_zero]
    exact (carrierScale_mem_Icc hh hδ ha).2.trans hh₁
  exact (adjoint_carrier_pairing_sizes_physical_of_support hH hH₀ hH₁
    (measurable_scalarSpatialFourier hw.continuous).aestronglyMeasurable
      (scalarBracketFrequency_plancherel hw hwc).1).2

end NLW
