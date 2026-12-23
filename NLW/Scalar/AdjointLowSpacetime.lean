module

public import NLW.Scalar.AdjointLowPair
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacetime estimates for the low carrier amplitudes -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

noncomputable section

local notation "Y" => EuclideanSpace ℝ (Fin 3)
local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Y
local notation "N" f:arg => lpNorm f 2 (volume : Measure FT)

private theorem measurable_bracket : Measurable (fun p : FT ↦ scalarBracketFrequency p.2) := by
  unfold scalarBracketFrequency
  fun_prop

private theorem one_le_bracket (p : FT) : 1 ≤ scalarBracketFrequency p.2 := by
  rw [← japaneseBracket_adjointAngularFrequency]
  exact one_le_japaneseBracket _

private theorem frequency_bracket_pos (p : FT) : 0 < scalarBracketFrequency p.2 :=
  zero_lt_one.trans_le (one_le_bracket p)

private theorem mul_bound {f g : FT → ℂ} {C : ℝ} (hg : MemLp g 2)
    (hf : AEStronglyMeasurable f volume) (hC : 0 ≤ C)
    (h : ∀ p, ‖f p‖ ≤ C * ‖g p‖) : MemLp f 2 ∧ N f ≤ C * N g := by
  have hm := hg.norm.const_mul C
  refine ⟨hm.mono' hf (.of_forall h), (lpNorm_mono_real hm h).trans_eq ?_⟩
  change lpNorm (C • fun x ↦ ‖g x‖) 2 volume = _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC,
    lpNorm_norm hg.aestronglyMeasurable]

private theorem bounded_smul {m : FT → ℝ} {g : FT → ℂ} {C : ℝ}
    (hm : Measurable m) (hg : MemLp g 2) (hC : 0 ≤ C) (hb : ∀ p, |m p| ≤ C) :
    MemLp (fun p ↦ m p • g p) 2 ∧ N (fun p ↦ m p • g p) ≤ C * N g := by
  apply mul_bound (f := fun p ↦ m p • g p) hg
    (hm.aestronglyMeasurable.smul hg.aestronglyMeasurable) hC
  intro p
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

private def pair (f g : FT → ℂ) : ℝ :=
  (∫ p, f p * star (g p)).re

private theorem pair_integrable {f g : FT → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun p ↦ f p * star (g p)) := by
  exact hf.integrable_mul (hg.congr_norm
    (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (.of_forall fun _ ↦ (norm_star _).symm))

private theorem pair_add_left {f g k : FT → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
    (hk : MemLp k 2) : pair (f + g) k = pair f k + pair g k := by
  simp only [pair, Pi.add_apply, add_mul,
    integral_add (pair_integrable hf hk) (pair_integrable hg hk), Complex.add_re]

private theorem pair_add_right {f g k : FT → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
    (hk : MemLp k 2) : pair f (g + k) = pair f g + pair f k := by
  simp only [pair, Pi.add_apply, star_add, mul_add,
    integral_add (pair_integrable hf hg) (pair_integrable hf hk), Complex.add_re]

private theorem pair_smul_left (r : ℝ) (f g : FT → ℂ) :
    pair (r • f) g = r * pair f g := by
  unfold pair
  simp_rw [Pi.smul_apply, smul_mul_assoc]
  rw [integral_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem pair_smul_right (r : ℝ) (f g : FT → ℂ) :
    pair f (r • g) = r * pair f g := by
  unfold pair
  simp_rw [Pi.smul_apply, star_smul, star_trivial, mul_smul_comm]
  rw [integral_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem abs_pair_le {f g : FT → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    |pair f g| ≤ N f * N g := by
  unfold pair
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [norm_mul, norm_star]
  rw [← scalarL2Norm_eq_lpNorm hf.aestronglyMeasurable,
    ← scalarL2Norm_eq_lpNorm hg.aestronglyMeasurable]
  have ht : ENNReal.ofReal 2 = 2 := by norm_num
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, scalarL2Norm] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (ht.symm ▸ hf) (ht.symm ▸ hg)

private theorem pair_self {f : FT → ℂ} (hf : MemLp f 2) : pair f f = N f ^ 2 := by
  change RCLike.re (K := ℂ) (∫ p, f p * star (f p)) = lpNorm f 2 volume ^ 2
  rw [← integral_re (pair_integrable hf hf), ← scalarL2Norm_eq_lpNorm hf.aestronglyMeasurable,
    scalarL2Norm, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    change (f p * (starRingEnd ℂ) (f p)).re = ‖f p‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- The spatial part of the physical carrier transport in the Fourier shift convention
with midpoint `ξ - z / 2`. -/
@[expose] def adjointCarrierSpatialDrift (σ : Measure Y) (q : ℝ → Y → Y → ℂ)
    (F : FT → ℂ) (p : FT) : ℂ :=
  weylFourierOp σ (q p.1) (fun ξ ↦ F (p.1, ξ)) p.2

private theorem bracket_comparison (p : FT) :
    japaneseBracket p.2 ≤ (1 + (2 * Real.pi)⁻¹) * scalarBracketFrequency p.2 := by
  have hh : (2 * Real.pi) * ‖p.2‖ ≤ scalarBracketFrequency p.2 := by
    rw [← japaneseBracket_adjointAngularFrequency]
    simpa only [adjointAngularFrequency_apply, norm_smul,
      Real.norm_of_nonneg Real.two_pi_pos.le] using
      norm_le_japaneseBracket (adjointAngularFrequency p.2)
  have hj := japaneseBracket_add_le (0 : Y) p.2
  have hzero : japaneseBracket (0 : Y) = 1 := by simp [japaneseBracket]
  rw [zero_add, hzero] at hj
  have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at hh'
  rw [add_mul, one_mul]
  exact hj.trans (add_le_add (one_le_bracket p) hh')

private theorem memLp_carrier_spatial_drift {σ : Measure Y} [SFinite σ]
    {q : ℝ → Y → Y → ℂ} {A : Y → ℝ} {F : FT → ℂ}
    (hq : Measurable (fun p : ℝ × Y × Y ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) σ)
    (hF : Measurable F) (hF₁ : MemLp (fun p ↦ scalarBracketFrequency p.2 • F p) 2) :
    MemLp (adjointCarrierSpatialDrift σ q F) 2 ∧
      N (adjointCarrierSpatialDrift σ q F) ≤
        ((∫ z, A z * (2 * japaneseBracket z) ∂σ) * (1 + (2 * Real.pi)⁻¹)) *
          N (fun p ↦ scalarBracketFrequency p.2 • F p) := by
  have hj : Measurable (fun p : FT ↦ japaneseBracket p.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hb := mul_bound (f := fun p ↦ japaneseBracket p.2 • F p) hF₁
    (hj.smul hF).aestronglyMeasurable (by positivity : 0 ≤ 1 + (2 * Real.pi)⁻¹)
    (fun p ↦ by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le,
        Real.norm_of_nonneg (frequency_bracket_pos _).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bracket_comparison p) (norm_nonneg _))
  have hs := memLp_adjoint_spatial_drift_spacetime (μ := volume) hq hA hqA hI hF
    (by rw [← Measure.volume_eq_prod]; exact hb.1)
  rw [← Measure.volume_eq_prod] at hs
  refine ⟨hs.1, hs.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb.2
    (integral_nonneg fun z ↦ mul_nonneg (hA z) (mul_nonneg zero_le_two (japaneseBracket_pos z).le))

private theorem physical_cutoff_fderiv {χ : ℝ → ℝ} {L H : ℝ}
    (hχ : Differentiable ℝ χ) (hL : 0 ≤ L) (hlog : ∀ x, |deriv χ x * x| ≤ L) :
    Differentiable ℝ (fun ξ : Y ↦ χ (H * scalarBracketFrequency ξ)) ∧
    ∀ ξ : Y, ‖fderiv ℝ (fun x : Y ↦ χ (H * scalarBracketFrequency x)) ξ‖ ≤
      (L * (2 * Real.pi + 1)) * (japaneseBracket ξ)⁻¹ := by
  let D : Y →L[ℝ] Y := (2 * Real.pi) • ContinuousLinearMap.id ℝ Y
  have hj : Differentiable ℝ (japaneseBracket : Y → ℝ) := by
    intro x
    unfold japaneseBracket
    exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).differentiableAt.sqrt
      (by positivity)
  have hm : Differentiable ℝ (carrierP χ H : Y → ℝ) := hχ.comp (hj.const_smul H)
  have he : (fun ξ : Y ↦ χ (H * scalarBracketFrequency ξ)) = carrierP χ H ∘ D := by
    funext ξ
    change χ (H * scalarBracketFrequency ξ) = χ (H * japaneseBracket (adjointAngularFrequency ξ))
    rw [japaneseBracket_adjointAngularFrequency]
  rw [he]
  refine ⟨hm.comp D.differentiable, fun ξ ↦ ?_⟩
  rw [((hm (D ξ)).hasFDerivAt.comp ξ D.hasFDerivAt).fderiv]
  have hD : ‖D‖ ≤ 2 * Real.pi := by
    rw [show D = (2 * Real.pi) • ContinuousLinearMap.id ℝ Y from rfl, norm_smul,
      Real.norm_of_nonneg Real.two_pi_pos.le]
    exact mul_le_of_le_one_right Real.two_pi_pos.le ContinuousLinearMap.norm_id_le
  have hratio : (japaneseBracket (D ξ))⁻¹ ≤
      (1 + (2 * Real.pi)⁻¹) * (japaneseBracket ξ)⁻¹ := by
    rw [show D ξ = adjointAngularFrequency ξ from rfl, japaneseBracket_adjointAngularFrequency,
      ← div_eq_mul_inv, ← one_div, div_le_div_iff₀
        (frequency_bracket_pos (0, ξ)) (japaneseBracket_pos ξ), one_mul]
    exact bracket_comparison (0, ξ)
  calc
    _ ≤ ‖fderiv ℝ (carrierP χ H) (D ξ)‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (L * (japaneseBracket (D ξ))⁻¹) * (2 * Real.pi) :=
      mul_le_mul (norm_fderiv_carrierP_le hχ hlog H (D ξ)) hD (norm_nonneg _) (mul_nonneg hL (inv_nonneg.mpr (japaneseBracket_pos _).le))
    _ ≤ (L * ((1 + (2 * Real.pi)⁻¹) * (japaneseBracket ξ)⁻¹)) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hL) Real.two_pi_pos.le
    _ = _ := by field_simp [Real.pi_ne_zero]


private theorem integrable_drift_kernel {σ : Measure Y} {q : ℝ → Y → Y → ℂ}
    {C : ℝ} {a : ℝ} {F : Y → ℂ} (hC : 0 ≤ C)
    (hq : Measurable (Function.uncurry (q a)))
    (hgrowth : ∀ z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1)
    (hmoment : Integrable (fun z : Y ↦ (1 + ‖z‖) ^ 1) σ)
    (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ x, ‖F x‖ ≤ B) (ξ : Y) :
    Integrable (fun z ↦ q a z (ξ - (1 / 2 : ℝ) • z) * F (ξ - z)) σ := by
  have hm : Measurable (fun z : Y ↦ q a z (ξ - (1 / 2 : ℝ) • z)) :=
    hq.comp (measurable_id.prodMk
      (measurable_const.sub (measurable_id.const_smul (1 / 2 : ℝ))))
  refine (hmoment.bdd_mul (c := C * B * (2 + ‖ξ‖))
    (aestronglyMeasurable_const (b := C * B * (2 + ‖ξ‖))) ?_).mono'
    (hm.mul (hF.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  · exact .of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ C * B * (2 + ‖ξ‖))]
  · refine .of_forall fun z ↦ ?_
    have hb : ‖ξ - (1 / 2 : ℝ) • z‖ ≤ ‖ξ‖ + (1 / 2 : ℝ) * ‖z‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        using norm_sub_le ξ ((1 / 2 : ℝ) • z)
    have ht : 1 + ‖z‖ + ‖ξ - (1 / 2 : ℝ) • z‖ ≤ (2 + ‖ξ‖) * (1 + ‖z‖) := by
      nlinarith only [hb, norm_nonneg ξ, norm_nonneg z, mul_nonneg (norm_nonneg ξ) (norm_nonneg z)]
    rw [norm_mul, pow_one]
    calc
      _ ≤ (C * (1 + ‖z‖ + ‖ξ - (1 / 2 : ℝ) • z‖)) * B :=
        mul_le_mul (by simpa only [pow_one] using hgrowth _ _) (hFb _) (norm_nonneg _) (by positivity)
      _ ≤ (C * ((2 + ‖ξ‖) * (1 + ‖z‖))) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC) hB
      _ = _ := by ring

private theorem localized_first_carrier {σ : Measure Y} [IsFiniteMeasure σ]
    {q : ℝ → Y → Y → ℂ} {A : Y → ℝ} {χ : ℝ → ℝ}
    {h δ c C L Ct : ℝ} {u : CT → ℂ} {V S : FT → ℂ}
    (hχ : ContDiff ℝ 2 χ) (hχb : ∀ x, |χ x| ≤ 1)
    (hL : 0 ≤ L) (hlog : ∀ x, |deriv χ x * x| ≤ L)
    (hq : Measurable (fun p : ℝ × Y × Y ↦ q p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C) (hgrowth : ∀ a z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1)
    (hmoment : Integrable (fun z : Y ↦ (1 + ‖z‖) ^ 1) σ)
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (htime : MemLp (fun p : FT ↦
      deriv (fun a ↦ χ (carrierScale h δ a * scalarBracketFrequency p.2)) p.1 •
        scalarSpatialFourier u p) 2 ∧
      N (fun p : FT ↦ deriv (fun a ↦ χ (carrierScale h δ a * scalarBracketFrequency p.2)) p.1 •
        scalarSpatialFourier u p) ≤ Ct * |δ| * N (scalarSpatialFourier u))
    (heq : scalarSpatialFourier (scalarTimeDeriv u) +
        adjointCarrierSpatialDrift σ q (scalarSpatialFourier u) +
        (c + δ / 2) • scalarSpatialFourier u = V + S) :
    let H := carrierScale h δ
    let P := fun (F : FT → ℂ) (p : FT) ↦ χ (H p.1 * scalarBracketFrequency p.2) • F p
    ∃ E : FT → ℂ, MemLp E 2 ∧
      N E ≤ (Ct * |δ| + (L * (2 * Real.pi + 1)) * ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ) *
        N (scalarSpatialFourier u) ∧
      adjointLowFourierTime χ h δ u + adjointCarrierSpatialDrift σ q (P (scalarSpatialFourier u)) =
        P V + P S + E - (c + δ / 2) • P (scalarSpatialFourier u) := by
  intro H P
  let U := scalarSpatialFourier u
  let Etime : FT → ℂ := fun p ↦
    deriv (fun a ↦ χ (H a * scalarBracketFrequency p.2)) p.1 • U p
  let Espace : FT → ℂ := fun p ↦ weylFourierOp σ
    (adjointMultiplierCommutatorAmplitude (q p.1)
      (fun ξ ↦ χ (H p.1 * scalarBracketFrequency ξ)))
    (fun x ↦ U (p.1, x)) p.2
  have hH : Continuous H := by unfold H carrierScale; fun_prop
  have hU := measurable_scalarSpatialFourier hu.continuous
  have hm : Measurable (fun p : FT ↦ χ (H p.1 * scalarBracketFrequency p.2)) :=
    hχ.continuous.measurable.comp ((hH.measurable.comp measurable_fst).mul measurable_bracket)
  have hs := memLp_adjoint_multiplier_commutator_spacetime
    (μ := volume) (v := U) (m := fun a ξ ↦ χ (H a * scalarBracketFrequency ξ)) 0
    (show 0 ≤ L * (2 * Real.pi + 1) by positivity) hm hq hA
    (by simpa only [Nat.zero_add, pow_one] using hqA)
    hI hU (by simpa only [pow_zero, one_smul, ← Measure.volume_eq_prod] using
      memLp_scalarSpatialFourier_test hu huc)
    (.of_forall fun a ↦ physical_cutoff_fderiv (hχ.differentiable (by norm_num)) hL hlog)
  rw [← Measure.volume_eq_prod] at hs
  simp only [Nat.zero_add, pow_zero, one_smul] at hs
  refine ⟨Etime + Espace, htime.1.add hs.1, ?_, ?_⟩
  · exact (lpNorm_add_le htime.1 (by norm_num)).trans
      ((add_le_add htime.2 hs.2).trans_eq (by ring))
  · funext p
    let B := ∫ y, ‖u (scalarSliceMap p.1 y)‖
    have hB : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
    have hF (ξ : Y) : ‖U (p.1, ξ)‖ ≤ B := Real.norm_fourier_le_integral_norm _ ξ
    have hP (ξ : Y) : ‖P U (p.1, ξ)‖ ≤ B := by
      dsimp only [P]
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχb _)).trans (hF ξ)
    have hqa : Measurable (Function.uncurry (q p.1)) :=
      hq.comp (measurable_const.prodMk measurable_id)
    have hFmeas := (continuous_scalarSpatialFourier_slice hu huc p.1).measurable
    have hPmeas : Measurable (fun ξ : Y ↦ P U (p.1, ξ)) :=
      (hχ.continuous.measurable.comp ((measurable_bracket.comp
        (measurable_const.prodMk measurable_id)).const_mul (H p.1))).smul hFmeas
    have hi := integrable_drift_kernel hC hqa (hgrowth p.1) hmoment hFmeas hB hF p.2
    have hip := integrable_drift_kernel hC hqa (hgrowth p.1) hmoment hPmeas hB hP p.2
    have hc := adjointLowFourier_transport_commutator u p.2 hi hip
    dsimp only at hc
    have hf := congrArg (fun F : FT → ℂ ↦ P F p) heq
    dsimp only [P, U, H, adjointCarrierSpatialDrift, Pi.add_apply, Pi.smul_apply] at hf
    simp only [smul_add, smul_comm (χ _)] at hf
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, U, H, P, Etime, adjointCarrierSpatialDrift]
    simp only [adjointLowFourier, smul_add] at hc
    obtain ⟨a, ξ⟩ := p
    linear_combination hc + hf


private theorem low_scaled_residual {χ H α : ℝ → ℝ} {K M : ℝ} {R : FT → ℂ}
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hχ : Measurable χ) (hH : Measurable H)
    (hH₀ : ∀ a, 0 ≤ H a) (hχb : ∀ x, |χ x| ≤ 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hα : Measurable α) (hαb : ∀ a, |α a| ≤ M)
    (hR : MemLp (fun p ↦ (scalarBracketFrequency p.2)⁻¹ • R p) 2) :
    let S : FT → ℂ := fun p ↦ χ (H p.1 * scalarBracketFrequency p.2) •
      ((H p.1 * α p.1) • R p)
    MemLp S 2 ∧ N S ≤ 2 * K * M * N (fun p ↦ (scalarBracketFrequency p.2)⁻¹ • R p) := by
  intro S
  let m : FT → ℝ := fun p ↦ H p.1 * scalarBracketFrequency p.2
  have hm := (hH.comp measurable_fst).mul measurable_bracket
  have ha : Measurable (fun p : FT ↦ α p.1 * (m p * χ (m p))) :=
    (hα.comp measurable_fst).mul (hm.mul (hχ.comp hm))
  have he : S = fun p ↦ (α p.1 * (m p * χ (m p))) •
      ((scalarBracketFrequency p.2)⁻¹ • R p) := by
    funext p
    simp only [S, m, smul_smul]
    congr 1
    field_simp [(frequency_bracket_pos p).ne']
  rw [he]
  apply bounded_smul ha hR (by linarith only [mul_nonneg (show 0 ≤ 2 * K by linarith) hM])
  intro p
  have hx : 0 ≤ m p := mul_nonneg (hH₀ _) (frequency_bracket_pos p).le
  have hb : |m p * χ (m p)| ≤ 2 * K := by
    by_cases h : 2 * K ≤ m p
    · rw [hzero _ h, mul_zero, abs_zero]
      linarith
    · rw [abs_mul, abs_of_nonneg hx]
      exact (mul_le_of_le_one_right hx (hχb _)).trans (le_of_not_ge h)
  rw [abs_mul, mul_comm (2 * K)]
  exact mul_le_mul (hαb _) hb (abs_nonneg _) hM

private theorem pair_low_square (m : FT → ℝ) (f g : FT → ℂ) :
    pair f (fun p ↦ m p ^ 2 • g p) =
      pair (fun p ↦ m p • f p) (fun p ↦ m p • g p) := by
  unfold pair
  congr 1
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    simp only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

private theorem pair_reweight (m : FT → ℝ) (hm : ∀ p, m p ≠ 0) (f g : FT → ℂ) :
    pair f g = pair (fun p ↦ (m p)⁻¹ • f p) (fun p ↦ m p • g p) := by
  unfold pair
  congr 1
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    simp only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (hm p), one_smul]

private theorem absorb_velocity {x y z v : ℝ}
    (hz : 0 ≤ z)
    (hv : v ≤ x + y) (h : x ^ 2 ≤ z ^ 2 + z * v) (hyz : y ≤ z) :
    v ≤ 3 * z := by
  have ht : x ^ 2 ≤ z ^ 2 + z * (x + z) :=
    h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hv.trans (add_le_add_right hyz _)) hz) _)
  have hxx : x ≤ 2 * z := by
    by_contra! hc
    have hp := mul_pos (sub_pos.mpr hc) (show 0 < x + z by linarith)
    nlinarith only [hp, ht]
  linarith only [hv, hyz, hxx]

private theorem localized_pair_energy
    {V Vt Vdrift U₂ Ut₂ Udrift V₂ S₂ E T : FT → ℂ} {c δ : ℝ}
    (hV : MemLp V 2) (hVt : MemLp Vt 2) (hVd : MemLp Vdrift 2)
    (hU : MemLp U₂ 2) (hUd : MemLp Udrift 2)
    (hV₂ : MemLp V₂ 2) (hS₂ : MemLp S₂ 2) (hE : MemLp E 2)
    (hsk : pair Vt U₂ + pair Vdrift U₂ = -(pair V Ut₂ + pair V Udrift))
    (he₁ : Ut₂ + Udrift = V₂ + S₂ + E - (c + δ / 2) • U₂)
    (he₂ : Vt + Vdrift + (c - δ / 2) • V = T) :
    pair V V₂ = -pair T U₂ - pair V S₂ - pair V E + 2 * c * pair V U₂ := by
  have hUt : MemLp Ut₂ 2 := by
    rw [eq_sub_of_add_eq he₁]
    exact (((hV₂.add hS₂).add hE).sub (hU.const_smul _)).sub hUd
  have hp₂ : pair (Vt + Vdrift + (c - δ / 2) • V) U₂ = pair T U₂ :=
    congrArg (fun F : FT → ℂ ↦ pair F U₂) he₂
  rw [pair_add_left (hVt.add hVd) (hV.const_smul (c - δ / 2)) hU,
    pair_add_left hVt hVd hU, pair_smul_left, hsk] at hp₂
  have hp₁ : pair V (Ut₂ + Udrift) = pair V (V₂ + S₂ + E - (c + δ / 2) • U₂) :=
    congrArg (pair V) he₁
  rw [pair_add_right hV hUt hUd, sub_eq_add_neg, ← neg_smul,
    pair_add_right hV ((hV₂.add hS₂).add hE) (hU.const_smul (-(c + δ / 2))),
    pair_add_right hV (hV₂.add hS₂) hE, pair_add_right hV hV₂ hS₂, pair_smul_right] at hp₁
  linear_combination -hp₂ - hp₁

private theorem velocity_energy_bound {B M S F E c x v Z : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hS : 0 ≤ S) (hF : 0 ≤ F) (hE : 0 ≤ E) (hv : 0 ≤ v)
    (hZ : Z = Real.sqrt 2 + M * S + F + E + |2 * c|)
    (hx : x ^ 2 ≤ (M * S) * B ^ 2 + (F + E + |2 * c|) * B * v) :
    x ^ 2 ≤ (Z * B) ^ 2 + (Z * B) * v := by
  have ha : M * S ≤ Z := by linarith only [hZ, Real.sqrt_nonneg (2 : ℝ), abs_nonneg (2*c), hF, hE]
  have hb : 1 ≤ Z := by
    have htwo : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith only [hZ, htwo, mul_nonneg hM hS, hF, hE, abs_nonneg (2*c)]
  have hc : F + E + |2 * c| ≤ Z := by
    linarith only [hZ, Real.sqrt_nonneg (2 : ℝ), mul_nonneg hM hS]
  refine hx.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hB) hv))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (ha.trans (le_self_pow₀ hb (by norm_num : (2 : ℕ) ≠ 0))) (sq_nonneg _)

private theorem localized_time_norm {Ut PV PS E Ulo Drift : FT → ℂ} {s : ℝ}
    (hPV : MemLp PV 2) (hPS : MemLp PS 2) (hE : MemLp E 2)
    (hUlo : MemLp Ulo 2) (hDrift : MemLp Drift 2)
    (he : Ut + Drift = PV + PS + E - s • Ulo) :
    MemLp Ut 2 ∧ N Ut ≤ N PV + N PS + N E + |s| * N Ulo + N Drift := by
  rw [eq_sub_of_add_eq he]
  have hA := hPV.add hPS
  have hB := hA.add hE
  have hs := hUlo.const_smul s
  refine ⟨(hB.sub hs).sub hDrift, (lpNorm_sub_le (g := Drift) (hB.sub hs) (by norm_num)).trans ?_⟩
  have hsum := (lpNorm_add_le hA (g := E) (by norm_num)).trans
    (add_le_add_left (lpNorm_add_le hPV (g := PS) (by norm_num)) _)
  have hsub := (lpNorm_sub_le hB (g := s • Ulo) (by norm_num)).trans (add_le_add_left hsum _)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs] at hsub
  exact add_le_add_left hsub _

/-- The low projection of the first physical carrier amplitude has a uniform spacetime
first-order bound. The equations are written in spatial Fourier coordinates with the
unweighted shifts `c + δ / 2` and `c - δ / 2`. The residual is measured in spatial
negative order, and the second amplitude is controlled initially only after saturation
by `H q₀`. The estimate also bounds the full second amplitude. -/
theorem adjoint_low_spacetime_bound
    {σ : Measure Y} [IsFiniteMeasure σ] {q : ℝ → Y → Y → ℂ} {A : Y → ℝ}
    {χ : ℝ → ℝ} {K δ c C L M : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hL : 0 ≤ L) (hlog : ∀ x, |deriv χ x * x| ≤ L)
    (hC : 0 ≤ C) (hσ : σ.map (fun z ↦ -z) = σ)
    (hskew : ∀ a z ξ, star (q a (-z) ξ) = -q a z ξ)
    (hq : Measurable (fun p : ℝ × Y × Y ↦ q p.1 p.2.1 p.2.2))
    (hgrowth : ∀ a z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1)
    (hmoment : Integrable (fun z : Y ↦ (1 + ‖z‖) ^ 1) σ)
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI₁ : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) σ)
    (hI₃ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hM : 0 ≤ M) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {h B : ℝ} {u v : CT → ℂ} {R : FT → ℂ} {α β : ℝ → ℝ},
      let H := carrierScale h δ
      let U := scalarSpatialFourier u
      let V := scalarSpatialFourier v
      let Uq : FT → ℂ := fun p ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) • U p
      let Vr : FT → ℂ := fun p ↦ carrierR (H p.1) (adjointAngularFrequency p.2) • V p
      let Rneg : FT → ℂ := fun p ↦ (scalarBracketFrequency p.2)⁻¹ • R p
      let Ulo := adjointLowFourier χ H u
      let Usp : FT → ℂ := fun p ↦ scalarBracketFrequency p.2 • Ulo p
      let Ut := adjointLowFourierTime χ h δ u
      0 < h → 0 ≤ B → ContDiff ℝ ∞ u → HasCompactSupport u →
      ContDiff ℝ ∞ v → HasCompactSupport v → Measurable α → Measurable β →
      (∀ a, |α a| ≤ M) → (∀ a, |β a| ≤ M) →
      MemLp Uq 2 → MemLp Vr 2 → MemLp Rneg 2 →
      N U ≤ B → N Uq ≤ B → N Vr ≤ B → N Rneg ≤ B →
      scalarSpatialFourier (scalarTimeDeriv u) + adjointCarrierSpatialDrift σ q U +
        (c + δ / 2) • U = V + (fun p ↦ (H p.1 * α p.1) • R p) →
      scalarSpatialFourier (scalarTimeDeriv v) + adjointCarrierSpatialDrift σ q V +
        (c - δ / 2) • V = (fun p ↦ (-β p.1) • R p) →
      MemLp Usp 2 ∧ MemLp Ut 2 ∧ N V + N Usp + N Ut ≤ C' * B := by
  let χ₂ : ℝ → ℝ := fun x ↦ χ x ^ 2
  have hχ₂ : ContDiff ℝ 2 χ₂ := hχ.pow 2
  have hχbAbs (x : ℝ) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (hχb x).1]
    exact (hχb x).2
  have hχ₂b (x : ℝ) : |χ₂ x| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hχb x).1 (hχb x).2
  have hone₂ (x : ℝ) (hx : x ≤ K) : χ₂ x = 1 := by simp only [χ₂, hone x hx, one_pow]
  have hzero₂ (x : ℝ) (hx : 2 * K ≤ x) : χ₂ x = 0 := by simp [χ₂, hzero x hx]
  have hlog₂ (x : ℝ) : |deriv χ₂ x * x| ≤ 2 * L := by
    have hx := (hχ.differentiable (by norm_num) x).hasDerivAt
    change |deriv (χ ^ 2) x * x| ≤ 2 * L
    rw [(hx.pow 2).deriv]
    change |(2 : ℝ) * χ x ^ (2 - 1) * deriv χ x * x| ≤ 2 * L
    have he : (2 : ℝ) * χ x ^ (2 - 1) * deriv χ x * x =
        (2 * χ x) * (deriv χ x * x) := by norm_num; ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hχbAbs _) (hlog _) (abs_nonneg _) zero_le_one).trans_eq (one_mul L)) zero_le_two
  obtain ⟨Ct, hCt, ht⟩ := exists_lpNorm_adjointLow_time_commutator_le (n := 3) hχ hone hzero
  obtain ⟨Ct₂, hCt₂, ht₂⟩ := exists_lpNorm_adjointLow_time_commutator_le (n := 3) hχ₂ hone₂ hzero₂
  let S₀ := Real.sqrt (1 + (2 * K) ^ 2)
  let F₀ := 2 * K * M
  let J₁ := (∫ z, A z * (2 * japaneseBracket z) ∂σ) * (1 + (2 * Real.pi)⁻¹)
  let J₃ := ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ
  let E₁ := Ct * |δ| + L * (2 * Real.pi + 1) * J₃
  let E₂ := Ct₂ * |δ| + (2 * L) * (2 * Real.pi + 1) * J₃
  let Z₀ := Real.sqrt 2 + M * S₀ + F₀ + E₂ + |2 * c|
  have hJ₁ : 0 ≤ J₁ := mul_nonneg
    (integral_nonneg fun z ↦ mul_nonneg (hA z) (mul_nonneg zero_le_two (japaneseBracket_pos z).le))
    (by positivity)
  have hJ₃ : 0 ≤ J₃ := integral_nonneg fun z ↦
    mul_nonneg (hA z) (pow_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos z).le) _)
  have hE₁ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hE₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hF₀ : 0 ≤ F₀ := mul_nonneg (by linarith) hM
  have hS₀ : 0 ≤ S₀ := Real.sqrt_nonneg _
  have hZ₀ : 0 ≤ Z₀ := by dsimp only [Z₀]; positivity
  refine ⟨6 * Z₀ + S₀ + F₀ + E₁ + |c + δ / 2| + J₁ * S₀, by positivity, ?_⟩
  intro h B u v R α β H U V Uq Vr Rneg Ulo Usp Ut hh hB hu huc hv hvc hα hβ hαb hβb
    hUq hVr hRneg hUn hUqn hVrn hRn hfirst hsecond
  let P := fun (F : FT → ℂ) (p : FT) ↦ χ (H p.1 * scalarBracketFrequency p.2) • F p
  let P₂ := fun (F : FT → ℂ) (p : FT) ↦ χ₂ (H p.1 * scalarBracketFrequency p.2) • F p
  let S : FT → ℂ := fun p ↦ (H p.1 * α p.1) • R p
  let T : FT → ℂ := fun p ↦ (-β p.1) • R p
  let W := adjointCarrierSpatialDrift σ q
  have hH : Continuous H := by unfold H carrierScale; fun_prop
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hm : Measurable (fun p : FT ↦ H p.1 * scalarBracketFrequency p.2) :=
    (hH.measurable.comp measurable_fst).mul measurable_bracket
  have hPm : Measurable (fun p : FT ↦ χ (H p.1 * scalarBracketFrequency p.2)) :=
    hχ.continuous.measurable.comp hm
  have hP₂m : Measurable (fun p : FT ↦ χ₂ (H p.1 * scalarBracketFrequency p.2)) :=
    hχ₂.continuous.measurable.comp hm
  have hU := memLp_scalarSpatialFourier_test hu huc
  have hV := memLp_scalarSpatialFourier_test hv hvc
  have hUm := measurable_scalarSpatialFourier hu.continuous
  have hVm := measurable_scalarSpatialFourier hv.continuous
  have hPbound (F : FT → ℂ) (hF : MemLp F 2) : MemLp (P F) 2 ∧ N (P F) ≤ N F := by
    simpa only [one_mul] using bounded_smul hPm hF zero_le_one (fun p : FT ↦ hχbAbs _)
  have hP₂bound (F : FT → ℂ) (hF : MemLp F 2) : MemLp (P₂ F) 2 ∧ N (P₂ F) ≤ N F := by
    simpa only [one_mul] using bounded_smul hP₂m hF zero_le_one (fun p : FT ↦ hχ₂b _)
  have hPU := hPbound U hU
  have hPV := hPbound V hV
  have hP₂U := hP₂bound U hU
  have hP₂V := hP₂bound V hV
  have hsp := memLp_adjointLowFourier_bracket hK hχ.continuous.measurable hχbAbs hzero
    hH.measurable (fun a ↦ (hHp a).le) hUm.aestronglyMeasurable hUq
  have hsp₂ := memLp_adjointLowFourier_bracket hK hχ₂.continuous.measurable hχ₂b hzero₂
    hH.measurable (fun a ↦ (hHp a).le) hUm.aestronglyMeasurable hUq
  have hPS := low_scaled_residual hK hM hχ.continuous.measurable hH.measurable
    (fun a ↦ (hHp a).le) hχbAbs hzero hα hαb hRneg
  have hP₂S := low_scaled_residual hK hM hχ₂.continuous.measurable hH.measurable
    (fun a ↦ (hHp a).le) hχ₂b hzero₂ hα hαb hRneg
  have hWD := memLp_carrier_spatial_drift hq hA hqA hI₁ (hPm.smul hUm) hsp.1
  have hWD₂ := memLp_carrier_spatial_drift hq hA hqA hI₁ (hP₂m.smul hUm) hsp₂.1
  have hWV := memLp_carrier_spatial_drift hq hA hqA hI₁ hVm
    (scalarBracketFrequency_plancherel hv hvc).1
  have hVt := memLp_scalarSpatialFourier_test
    ((hv.fderiv_right (by simp)).clm_apply (contDiff_const (c := ((1, 0) : CT))))
    (hvc.fderiv_apply ℝ (1, 0))
  have hVt : MemLp (scalarSpatialFourier (scalarTimeDeriv v)) 2 := hVt
  obtain ⟨E, hE, hEn, he⟩ := localized_first_carrier hχ hχbAbs hL hlog
    hq hC hgrowth hmoment hA hqA hI₃ hu huc (ht h δ U hU) hfirst
  obtain ⟨E', hE', hE'n, he'⟩ := localized_first_carrier hχ₂ hχ₂b
    (mul_nonneg zero_le_two hL) hlog₂
    hq hC hgrowth hmoment hA hqA hI₃ hu huc (ht₂ h δ U hU) hfirst
  let U₂ := adjointLowFourier χ₂ H u
  let Ut₂ := adjointLowFourierTime χ₂ h δ u
  have he₂ : Ut₂ + W U₂ = P₂ V + P₂ S + E' - (c + δ / 2) • U₂ := he'
  have hsk := integral_adjointLowFourier_transport_pair hh hχ₂ hχ₂b hone₂ hzero₂ hu huc hv hvc
    hC hσ hskew (fun a ↦ hq.comp (measurable_const.prodMk measurable_id)) hgrowth hmoment
    (pair_integrable hWV.1 hP₂U.1) (pair_integrable hV hWD₂.1)
  have hsk' : pair (scalarSpatialFourier (scalarTimeDeriv v)) U₂ + pair (W V) U₂ =
      -(pair V Ut₂ + pair V (W U₂)) := by
    have hi := congrArg Complex.re hsk
    simpa only [pair, W, adjointCarrierSpatialDrift, U₂, Ut₂, V, H, Complex.add_re,
      Complex.neg_re] using hi
  have hident := localized_pair_energy hV hVt hWV.1 hP₂U.1 hWD₂.1 hP₂V.1 hP₂S.1
    hE' hsk' he₂ hsecond
  have hpv : pair V (P₂ V) = N (P V) ^ 2 := by
    change pair V (fun p ↦ χ (H p.1 * scalarBracketFrequency p.2) ^ 2 • V p) = _
    rw [pair_low_square (fun p ↦ χ (H p.1 * scalarBracketFrequency p.2))]
    exact pair_self hPV.1
  change pair V (P₂ V) = -pair T U₂ - pair V (P₂ S) - pair V E' + 2 * c * pair V U₂ at hident
  rw [hpv] at hident
  have hnegT : MemLp (fun p : FT ↦ (scalarBracketFrequency p.2)⁻¹ • T p) 2 ∧
      N (fun p : FT ↦ (scalarBracketFrequency p.2)⁻¹ • T p) ≤ M * N Rneg := by
    have hx : (fun p : FT ↦ (scalarBracketFrequency p.2)⁻¹ • T p) =
        fun p : FT ↦ (-β p.1) • Rneg p := by
      funext p
      exact smul_comm _ _ (R p)
    rw [hx]
    exact bounded_smul (hβ.neg.comp measurable_fst) hRneg hM
      (fun p ↦ by rw [abs_neg]; exact hβb _)
  have hpairT : |pair T U₂| ≤ (M * S₀) * B ^ 2 := by
    rw [pair_reweight (fun p ↦ scalarBracketFrequency p.2)
      (fun p ↦ (frequency_bracket_pos p).ne')]
    refine (abs_pair_le hnegT.1 hsp₂.1).trans ?_
    have ht := hnegT.2.trans (mul_le_mul_of_nonneg_left hRn hM)
    have hu₂ := hsp₂.2.trans (mul_le_mul_of_nonneg_left hUqn hS₀)
    exact (mul_le_mul ht hu₂ lpNorm_nonneg (mul_nonneg hM hB)).trans_eq (by ring)
  have hP₂Sn : N (P₂ S) ≤ F₀ * B := hP₂S.2.trans (mul_le_mul_of_nonneg_left hRn hF₀)
  have hE₂n : N E' ≤ E₂ * B := hE'n.trans (mul_le_mul_of_nonneg_left hUn hE₂)
  have hpairS := (abs_pair_le hV hP₂S.1).trans (mul_le_mul_of_nonneg_left hP₂Sn lpNorm_nonneg)
  have hpairE := (abs_pair_le hV hE').trans (mul_le_mul_of_nonneg_left hE₂n lpNorm_nonneg)
  have hpairU := (abs_pair_le hV hP₂U.1).trans
    (mul_le_mul_of_nonneg_left (hP₂U.2.trans hUn) lpNorm_nonneg)
  have hpairc := (abs_mul (2 * c) (pair V U₂)).le.trans
    (mul_le_mul_of_nonneg_left hpairU (abs_nonneg _))
  have henergy : N (P V) ^ 2 ≤ (Z₀ * B) ^ 2 + (Z₀ * B) * N V := by
    apply velocity_energy_bound hB hM hS₀ hF₀ hE₂ lpNorm_nonneg (show Z₀ = _ from rfl)
    have h1 := (neg_le_abs (pair T U₂)).trans hpairT
    have h2 := (neg_le_abs (pair V (P₂ S))).trans hpairS
    have h3 := (neg_le_abs (pair V E')).trans hpairE
    have h4 := (le_abs_self (2 * c * pair V U₂)).trans hpairc
    rw [hident]
    convert add_le_add (add_le_add (add_le_add h1 h2) h3) h4 using 1
    ring
  have hVang : AEStronglyMeasurable (adjointAngularProfile V) (adjointAngularMeasure 3) :=
    (hVm.comp adjointAngularCoordinates.symm.measurable).aestronglyMeasurable
  have hVr' := (memLp_adjointAngularProfile_iff V (fun a ξ ↦ carrierR (H a) ξ) 2).2 hVr
  obtain ⟨_, hhighn⟩ := memLp_one_sub_carrierP_of_carrierR hK hχ.continuous.measurable
    hχb hone hH.measurable (.of_forall fun p ↦ (hHp p.1).le) hVang hVr'
  let Vhi : FT → ℂ := fun p ↦ (1 - χ (H p.1 * scalarBracketFrequency p.2)) • V p
  have hhighn' : N Vhi ≤ Real.sqrt 2 * N Vr := by
    change N (fun p ↦ (1 - χ (H p.1 * scalarBracketFrequency p.2)) • V p) ≤ _
    change lpNorm (fun p ↦ (1 - carrierP χ (H p.1) p.2) • adjointAngularProfile V p)
      2 (adjointAngularMeasure 3) ≤ Real.sqrt 2 *
      lpNorm (fun p ↦ carrierR (H p.1) p.2 • adjointAngularProfile V p)
        2 (adjointAngularMeasure 3) at hhighn
    rw [lpNorm_adjointAngularProfile V (fun a ξ ↦ 1 - carrierP χ (H a) ξ),
      lpNorm_adjointAngularProfile V (fun a ξ ↦ carrierR (H a) ξ)] at hhighn
    simpa only [carrierP, japaneseBracket_adjointAngularFrequency] using hhighn
  have hsplit : V = P V + Vhi := by
    funext p
    simp only [P, Vhi, Pi.add_apply, ← add_smul, add_sub_cancel, one_smul]
  have hhighZ : N Vhi ≤ Z₀ * B := by
    refine (hhighn'.trans (mul_le_mul_of_nonneg_left hVrn (Real.sqrt_nonneg _))).trans ?_
    apply mul_le_mul_of_nonneg_right _ hB
    dsimp only [Z₀]
    linarith [mul_nonneg hM hS₀, abs_nonneg (2*c)]
  have htri : N V ≤ N (P V) + N Vhi :=
    calc
      N V = N (P V + Vhi) := congrArg (fun f ↦ N f) hsplit
      _ ≤ _ := lpNorm_add_le hPV.1 (g := Vhi) (by norm_num)
  have hNv : N V ≤ 3 * (Z₀ * B) := absorb_velocity (mul_nonneg hZ₀ hB) htri henergy hhighZ
  have hloc : Ut + W Ulo = P V + P S + E - (c + δ / 2) • Ulo := he
  have hUlo : MemLp Ulo 2 := hPU.1
  have hSp : MemLp (P S) 2 := hPS.1
  have hWlo : MemLp (W Ulo) 2 := hWD.1
  have hUt := localized_time_norm hPV.1 hSp hE hUlo hWlo hloc
  have hUtN : N Ut ≤ N V + (F₀ + E₁ + |c + δ / 2| + J₁ * S₀) * B := by
    have hPa := hPS.2.trans (mul_le_mul_of_nonneg_left hRn hF₀)
    have hEb := hEn.trans (mul_le_mul_of_nonneg_left hUn hE₁)
    have hcN := mul_le_mul_of_nonneg_left (hPU.2.trans hUn) (abs_nonneg (c + δ / 2))
    have hWn : N (W Ulo) ≤ J₁ * (S₀ * B) :=
      hWD.2.trans (mul_le_mul_of_nonneg_left (hsp.2.trans (mul_le_mul_of_nonneg_left hUqn hS₀)) hJ₁)
    exact hUt.2.trans ((add_le_add (add_le_add (add_le_add (add_le_add hPV.2 hPa) hEb) hcN)
      hWn).trans_eq (by ring))
  refine ⟨hsp.1, hUt.1, ?_⟩
  calc
    _ ≤ 3 * (Z₀ * B) + S₀ * B +
        (3 * (Z₀ * B) + (F₀ + E₁ + |c + δ / 2| + J₁ * S₀) * B) :=
      add_le_add (add_le_add hNv (hsp.2.trans (mul_le_mul_of_nonneg_left hUqn hS₀)))
        (hUtN.trans (add_le_add_left hNv _))
    _ = _ := by ring

/-- On the forward half-line, for initial scale at most one, the saturated first
carrier norm supplies the unweighted input norm in the spacetime estimate. -/
theorem memLp_adjointFourier_of_carrierQ_forward
    {h δ : ℝ} {F : FT → ℂ} (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hF : AEStronglyMeasurable F volume) (hfwd : ∀ p : FT, F p ≠ 0 → 0 ≤ p.1)
    (hQ : MemLp (fun p : FT ↦ carrierQ (carrierScale h δ p.1)
      (adjointAngularFrequency p.2) • F p) 2) :
    MemLp F 2 ∧ N F ≤ Real.sqrt 2 *
      N (fun p : FT ↦ carrierQ (carrierScale h δ p.1) (adjointAngularFrequency p.2) • F p) := by
  apply mul_bound hQ hF (Real.sqrt_nonneg _)
  intro p
  by_cases hf : F p = 0
  · simp only [hf, smul_zero, norm_zero, mul_zero, le_refl]
  let x := japaneseBracket (adjointAngularFrequency p.2)
  let H := carrierScale h δ p.1
  have hx : 1 ≤ x := one_le_japaneseBracket _
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hH := carrierScale_mem_Icc hh hδ (hfwd p hf)
  have hs : (H * x) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hH.1 hx₀) (mul_le_of_le_one_left hx₀ (hH.2.trans hh₁)) 2
  have hs' : (1 : ℝ) ≤ x ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hx 2
  have hd : Real.sqrt (1 + (H * x) ^ 2) ≤ Real.sqrt 2 * x := by
    rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hx₀)]
    calc
      _ ≤ 2 * x ^ 2 := by linarith only [hs, hs']
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hq : 1 ≤ Real.sqrt 2 * carrierQ H (adjointAngularFrequency p.2) := by
    change 1 ≤ Real.sqrt 2 * (x / Real.sqrt (1 + (H * x) ^ 2))
    rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), one_mul]
    exact hd
  rw [norm_smul, Real.norm_of_nonneg (carrierQ_pos_le_bracket _ _).1.le, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) hq

/-- The time component of the low carrier norm is the derivative of the projected
profile at fixed spatial frequency. -/
theorem hasDerivAt_adjointLowFourierTime
    {χ : ℝ → ℝ} {h δ : ℝ} {u : CT → ℂ} (hχ : Differentiable ℝ χ)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (a : ℝ) (ξ : Y) :
    HasDerivAt (fun t ↦ adjointLowFourier χ (carrierScale h δ) u (t, ξ))
      (adjointLowFourierTime χ h δ u (a, ξ)) a := by
  have hH : Differentiable ℝ (carrierScale h δ) := by unfold carrierScale; fun_prop
  have hm := ((hχ (carrierScale h δ a * scalarBracketFrequency ξ)).hasDerivAt).comp a
    ((hH a).hasDerivAt.mul_const (scalarBracketFrequency ξ))
  change HasDerivAt (fun t ↦ χ (carrierScale h δ t * scalarBracketFrequency ξ)) _ a at hm
  rw [adjointLowFourierTime, hm.deriv]
  exact hasDerivAt_adjointLowFourier hχ hH hu huc a ξ

private theorem integrable_spatial_fourier_kernel {f : CT → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (p : FT) :
    Integrable (fun y : Y ↦ Complex.exp ((↑(-2 * Real.pi * inner ℝ y p.2) : ℂ) * Complex.I) •
      f (scalarSliceMap p.1 y)) := by
  have hs : Integrable (f ∘ scalarSliceMap p.1) (volume : Measure Y) :=
    (hf.comp (contDiff_scalarSliceMap p.1).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_scalarSlice f hfc p.1)
  exact hs.bdd_smul 1 (by fun_prop)
    (.of_forall fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le)

private theorem spatial_fourier_add {f g : CT → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    scalarSpatialFourier (f + g) = scalarSpatialFourier f + scalarSpatialFourier g := by
  funext p
  simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, Pi.add_apply, smul_add]
  exact integral_add (integrable_spatial_fourier_kernel hf hfc p)
    (integrable_spatial_fourier_kernel hg hgc p)

private theorem spatial_fourier_time_smul (k : ℝ → ℝ) (f : CT → ℂ) :
    scalarSpatialFourier (fun x ↦ k x.1 • f x) =
      fun p ↦ k p.1 • scalarSpatialFourier f p := by
  funext p
  simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, scalarSliceMap,
    smul_comm _ (k p.1), integral_smul]

/-- Passing the physical carrier equations to spatial Fourier variables preserves the
time-dependent residual coefficients and both transport shifts. The two drift identities
specify the Weyl representation of the physical transport on the input amplitudes. -/
theorem adjoint_carrier_equations_fourier
    {σ : Measure Y} {q : ℝ → Y → Y → ℂ} {b : Fin 3 → CT → ℝ}
    {c h δ : ℝ} {α β : ℝ → ℝ} {u v r : CT → ℂ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hr : Continuous r) (hrc : HasCompactSupport r) (hα : Continuous α)
    (hDu : scalarSpatialFourier (scalarTransport b u) =
      scalarSpatialFourier (scalarTimeDeriv u) + adjointCarrierSpatialDrift σ q (scalarSpatialFourier u))
    (hDv : scalarSpatialFourier (scalarTransport b v) =
      scalarSpatialFourier (scalarTimeDeriv v) + adjointCarrierSpatialDrift σ q (scalarSpatialFourier v))
    (he₁ : scalarTransport b u + (c + δ / 2) • u =
      v + (fun x ↦ (carrierScale h δ x.1 * α x.1) • r x))
    (he₂ : scalarTransport b v + (c - δ / 2) • v =
      (fun x ↦ (-β x.1) • r x)) :
    (scalarSpatialFourier (scalarTimeDeriv u) + adjointCarrierSpatialDrift σ q (scalarSpatialFourier u)
        + (c + δ / 2) • scalarSpatialFourier u =
      scalarSpatialFourier v + (fun p ↦ (carrierScale h δ p.1 * α p.1) • scalarSpatialFourier r p)) ∧
    (scalarSpatialFourier (scalarTimeDeriv v) + adjointCarrierSpatialDrift σ q (scalarSpatialFourier v)
        + (c - δ / 2) • scalarSpatialFourier v =
      (fun p ↦ (-β p.1) • scalarSpatialFourier r p)) := by
  have hdu := isTest_transport hb (show IsTest u from ⟨hu, huc⟩)
  have hdv := isTest_transport hb (show IsTest v from ⟨hv, hvc⟩)
  let k : ℝ → ℝ := fun a ↦ carrierScale h δ a * α a
  have hk : Continuous k := by unfold k carrierScale; fun_prop
  have hkr : Continuous (fun x : CT ↦ k x.1 • r x) := (hk.comp continuous_fst).smul hr
  have hkrc : HasCompactSupport (fun x : CT ↦ k x.1 • r x) :=
    hrc.mono fun x hx hrx ↦ hx (show k x.1 • r x = 0 by rw [hrx, smul_zero])
  have hcu := (show IsTest u from ⟨hu, huc⟩).const_smul (c + δ / 2)
  have hcv := (show IsTest v from ⟨hv, hvc⟩).const_smul (c - δ / 2)
  have h₁ := congrArg scalarSpatialFourier he₁
  have h₂ := congrArg scalarSpatialFourier he₂
  rw [spatial_fourier_add hdu.1.continuous hdu.2 hcu.1.continuous hcu.2,
    spatial_fourier_add hv.continuous hvc hkr hkrc, hDu] at h₁
  rw [spatial_fourier_add hdv.1.continuous hdv.2 hcv.1.continuous hcv.2, hDv] at h₂
  change _ + scalarSpatialFourier (fun x ↦ (fun _ : ℝ ↦ c + δ / 2) x.1 • u x) =
    _ + scalarSpatialFourier (fun x ↦ k x.1 • r x) at h₁
  change _ + scalarSpatialFourier (fun x ↦ (fun _ : ℝ ↦ c - δ / 2) x.1 • v x) =
    scalarSpatialFourier (fun x ↦ (fun a : ℝ ↦ -β a) x.1 • r x) at h₂
  rw [spatial_fourier_time_smul (fun _ ↦ c + δ / 2) u, spatial_fourier_time_smul k r] at h₁
  rw [spatial_fourier_time_smul (fun _ ↦ c - δ / 2) v,
    spatial_fourier_time_smul (fun a ↦ -β a) r] at h₂
  exact ⟨h₁, h₂⟩

/-- A zeroth-order source and a spatial divergence have the negative-order
residual bound used in the localized carrier pairing. The fluxes are indexed by
Cartesian spatial directions. -/
theorem memLp_adjoint_carrier_residual_of_flux
    {f : CT → ℂ} {G : Fin 3 → CT → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hGc : ∀ i, HasCompactSupport (G i)) :
    let R := scalarSpatialFourier (f - ∑ i, scalarSpatialDeriv i (G i))
    let Rneg : FT → ℂ := fun p ↦ (scalarBracketFrequency p.2)⁻¹ • R p
    MemLp Rneg 2 ∧ N Rneg ≤ N (scalarSpatialFourier f) + ∑ i, N (scalarSpatialFourier (G i)) := by
  intro R Rneg
  let F : FT → ℂ := fun p ↦ (scalarBracketFrequency p.2)⁻¹ • scalarSpatialFourier f p
  let D : Fin 3 → FT → ℂ := fun i p ↦ (scalarBracketFrequency p.2)⁻¹ •
    scalarSpatialFourier (scalarSpatialDeriv i (G i)) p
  have hF : MemLp F 2 ∧ N F ≤ N (scalarSpatialFourier f) := by
    have hb : Measurable (fun p : FT ↦ (scalarBracketFrequency p.2)⁻¹) := measurable_bracket.inv
    simpa only [F, one_mul] using bounded_smul hb
      (memLp_scalarSpatialFourier_test hf hfc) zero_le_one
      (fun p ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (frequency_bracket_pos p).le)]
        exact inv_le_one_of_one_le₀ (one_le_bracket p))
  have hD (i : Fin 3) : MemLp (D i) 2 ∧ N (D i) ≤ N (scalarSpatialFourier (G i)) :=
    memLp_inv_scalarBracketFrequency_scalarSpatialDeriv (hG i) (hGc i) i
  have hG' (i : Fin 3) : Continuous (scalarSpatialDeriv i (G i)) :=
    (((hG i).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := scalarSpatialDirection i))).continuous
  have hFou : R = scalarSpatialFourier f - ∑ i, scalarSpatialFourier (scalarSpatialDeriv i (G i)) := by
    funext p
    have hd i := integrable_spatial_fourier_kernel (hG' i)
      ((hGc i).fderiv_apply ℝ (scalarSpatialDirection i)) p
    simp only [R, scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, Pi.sub_apply,
      Finset.sum_apply, smul_sub, Finset.smul_sum]
    rw [integral_sub (integrable_spatial_fourier_kernel hf.continuous hfc p) (integrable_finsetSum _ fun i _ ↦ hd i),
      integral_finsetSum _ (fun i _ ↦ hd i)]
  have he : Rneg = F - ∑ i, D i := by
    funext p
    simp only [Rneg, hFou, F, D, Pi.sub_apply, Finset.sum_apply, smul_sub, Finset.smul_sum]
  rw [he]
  refine ⟨hF.1.sub (memLp_finsetSum' _ fun i _ ↦ (hD i).1), ?_⟩
  exact (lpNorm_sub_le hF.1 (by norm_num)).trans (add_le_add hF.2
    ((lpNorm_sum_le (fun i _ ↦ (hD i).1) (by norm_num)).trans
      (Finset.sum_le_sum fun i _ ↦ (hD i).2)))

end

end NLW
