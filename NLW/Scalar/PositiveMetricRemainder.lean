module

public import NLW.Scalar.PositiveMetricDrift
public import NLW.Angular.MultiplierCommutator

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Factoring the spatial metric drift commutator

The zeroth midpoint product of the logarithmic transport rate and the dispersion
differs from their composed Weyl action by an operator bounded on unweighted
spatial Fourier L².
-/

public section

namespace NLW

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

local notation "W" => weylPairMoment 0 0
local notation "J" => japaneseBracket
local notation "norm₂" => fun v : Space → ℂ ↦ lpNorm v 2 volume

/-- Error in the zeroth midpoint product for a rate amplitude and a dispersion amplitude. -/
@[expose] noncomputable def metricFactorErrorAmplitude (r q : Space → Space → ℂ)
    (p : Space × Space) (η : Space) : ℂ :=
  weylComposeAmplitude r q p.1 p.2 η - r p.1 η * q p.2 η

/-- The first derivative estimates for orders zero and one control the midpoint
product error without a weight in the covector. -/
theorem norm_metricFactorErrorAmplitude_le
    {r q : Space → Space → ℂ} (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds q 1) (p : Space × Space) (η : Space) :
    ‖metricFactorErrorAmplitude r q p η‖ ≤
      (hr.C₁ * hq.C₀ + hr.C₀ * hq.C₁) * (W p.1 * W p.2) := by
  let U (z : Space) := 2 * J z
  have hU (z : Space) : 1 ≤ U z := by
    dsimp [U]
    linarith only [one_le_japaneseBracket z]
  have hnm (z : Space) : ‖z‖ ≤ U z :=
    (norm_le_japaneseBracket z).trans (by dsimp [U]; linarith only [japaneseBracket_pos z])
  have hq₀ (z ξ : Space) : ‖q z ξ‖ ≤ hq.C₀ * J ξ := by
    simpa only [Real.rpow_one] using hq.norm_le z ξ
  have hr₀ (z ξ : Space) : ‖r z ξ‖ ≤ hr.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using hr.norm_le z ξ
  have hCq₀ : 0 ≤ hq.C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hq₀ 0 0)) (japaneseBracket_pos 0)
  have hCr₀ : 0 ≤ hr.C₀ := (norm_nonneg _).trans (hr₀ 0 0)
  have hCr₁ : 0 ≤ hr.C₁ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hr.norm_fderiv_le 0 0))
    (Real.rpow_pos_of_pos (japaneseBracket_pos 0) _)
  have hq₁ (z ξ : Space) : ‖fderiv ℝ (q z) ξ‖ ≤ hq.C₁ := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using hq.norm_fderiv_le z ξ
  have hCq₁ := (norm_nonneg _).trans (hq₁ 0 0)
  have hrinc : ‖r p.1 (η + (1 / 2 : ℝ) • p.2) - r p.1 η‖ ≤
      (hr.C₁ * U p.2 * (J η)⁻¹) * U p.2 := by
    refine (norm_sub_le_of_segment_fderiv_bound
      ((hr.contDiff p.1).differentiable (by norm_num)) η ((1 / 2 : ℝ) • p.2)
      (M := hr.C₁ * U p.2 * (J η)⁻¹) ?_).trans ?_
    · intro t ht
      have ht' : |t * (1 / 2 : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg ht.1 (by norm_num))]
        linarith only [ht.2]
      rw [smul_smul]
      have hb := japaneseBracket_add_smul_rpow_le η p.2 ht' (-1)
      norm_num only [abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one] at hb
      apply (hr.norm_fderiv_le _ _).trans
      rw [zero_sub, Real.rpow_neg_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hCr₁
    · apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (mul_nonneg hCr₁ (zero_le_one.trans (hU _))) (inv_nonneg.mpr (japaneseBracket_pos _).le))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hnm _)
  have hqinc : ‖q p.2 (η - (1 / 2 : ℝ) • p.1) - q p.2 η‖ ≤ hq.C₁ * U p.1 := by
    rw [show η - (1 / 2 : ℝ) • p.1 = η + -((1 / 2 : ℝ) • p.1) by exact sub_eq_add_neg _ _]
    refine (norm_sub_le_of_segment_fderiv_bound
      ((hq.contDiff p.2).differentiable (by norm_num)) η _ (fun t _ ↦ hq₁ p.2 (η + t • _))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCq₁
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hnm _)
  have hqs : ‖q p.2 (η - (1 / 2 : ℝ) • p.1)‖ ≤ hq.C₀ * (U p.1 * J η) := by
    apply (hq₀ _ _).trans
    apply mul_le_mul_of_nonneg_left _ hCq₀
    rw [sub_eq_add_neg, ← neg_smul]
    simpa only [abs_one, Real.rpow_one] using
      japaneseBracket_add_smul_rpow_le η p.1 (s := -(1 / 2)) (by norm_num) 1
  have hw (z : Space) : W z = (U z) ^ (6 : ℕ) := by
    simp only [weylPairMoment, sub_zero, abs_zero, add_zero, ← Real.rpow_natCast]
    norm_num [U]
  have hw₁ (z : Space) : U z ≤ W z := by
    rw [hw]
    simpa only [pow_one] using pow_le_pow_right₀ (hU z) (by decide : 1 ≤ 6)
  have hw₂ (z : Space) : U z * U z ≤ W z := by
    rw [hw, ← pow_two]
    exact pow_le_pow_right₀ (hU z) (by decide : 2 ≤ 6)
  simp only [metricFactorErrorAmplitude, weylComposeAmplitude]
  rw [show r p.1 (η + (1 / 2 : ℝ) • p.2) * q p.2 (η - (1 / 2 : ℝ) • p.1) -
      r p.1 η * q p.2 η =
      (r p.1 (η + (1 / 2 : ℝ) • p.2) - r p.1 η) * q p.2 (η - (1 / 2 : ℝ) • p.1) +
        r p.1 η * (q p.2 (η - (1 / 2 : ℝ) • p.1) - q p.2 η) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  refine (add_le_add
    (mul_le_mul hrinc hqs (norm_nonneg _) ((norm_nonneg _).trans hrinc))
    (mul_le_mul (hr₀ _ _) hqinc (norm_nonneg _) hCr₀)).trans ?_
  have h₁ : U p.1 * (U p.2 * U p.2) ≤ W p.1 * W p.2 :=
    mul_le_mul (hw₁ _) (hw₂ _)
      (mul_nonneg (zero_le_one.trans (hU _)) (zero_le_one.trans (hU _)))
      (zero_le_one.trans ((hU _).trans (hw₁ _)))
  have h₂ : U p.1 ≤ W p.1 * W p.2 :=
    (hw₁ _).trans (le_mul_of_one_le_right (zero_le_one.trans ((hU _).trans (hw₁ _)))
      ((hU _).trans (hw₁ _)))
  calc
    _ = (hr.C₁ * hq.C₀) * (U p.1 * (U p.2 * U p.2)) +
        (hr.C₀ * hq.C₁) * U p.1 := by
      have hJ := inv_mul_cancel₀ (japaneseBracket_pos η).ne'
      linear_combination
        (hr.C₁ * U p.2 * U p.2 * hq.C₀ * U p.1) * hJ
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hCr₁ hCq₀))
        (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hCr₀ hCq₁))

/-- The difference between the exact product and its zeroth midpoint term is
bounded on spatial Fourier L². -/
theorem memLp_metric_factor_error {ρ ν : Measure Space} [SFinite ρ] [SFinite ν]
    {r q : Space → Space → ℂ} {v : Space → ℂ}
    (hr : WeylAmplitudeBounds r 0) (hq : WeylAmplitudeBounds q 1)
    (hρ : Integrable W ρ) (hν : Integrable W ν) (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    MemLp (weylPairIntegral ρ ν (metricFactorErrorAmplitude r q) v) 2 volume ∧
      norm₂ (weylPairIntegral ρ ν (metricFactorErrorAmplitude r q) v) ≤
        ((hr.C₁ * hq.C₀ + hr.C₀ * hq.C₁) *
          ((∫ z, W z ∂ρ) * (∫ z, W z ∂ν))) * norm₂ v := by
  let a := metricFactorErrorAmplitude r q
  let C := hr.C₁ * hq.C₀ + hr.C₀ * hq.C₁
  have hW : Continuous W := (continuous_const.mul
    lipschitzWith_japaneseBracket.continuous).rpow_const (fun z ↦ Or.inl
      (mul_pos (by norm_num) (japaneseBracket_pos z)).ne')
  have hWpos (z : Space) : 0 < W z :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) (japaneseBracket_pos z)) _
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (norm_metricFactorErrorAmplitude_le hr hq (0, 0) 0))
    (mul_pos (hWpos _) (hWpos _))
  have hK : Measurable (fun p : Space × (Space × Space) ↦
      a p.2 (p.1 - (1 / 2 : ℝ) • (p.2.1 + p.2.2)) * v (p.1 - (p.2.1 + p.2.2))) := by
    have hr' := hr.measurable
    have hq' := hq.measurable
    dsimp only [a, metricFactorErrorAmplitude, weylComposeAmplitude]
    fun_prop
  obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := ρ.prod ν) (s := fun p : Space × Space ↦ p.1 + p.2)
    (B := fun p ↦ C * (W p.1 * W p.2)) (g := v)
    (K := fun x p ↦ a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)))
    (measurable_fst.add measurable_snd) hK
    (measurable_const.mul ((hW.measurable.comp measurable_fst).mul
      (hW.measurable.comp measurable_snd))) ((hρ.mul_prod hν).const_mul _)
    (fun p ↦ mul_nonneg hC (mul_nonneg (hWpos _).le (hWpos _).le))
    hv hv₂ (fun x p ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_metricFactorErrorAmplitude_le hr hq p _) (norm_nonneg _))
  change norm₂ (weylPairIntegral ρ ν a v) ≤
    (∫ p : Space × Space, C * (W p.1 * W p.2) ∂(ρ.prod ν)) * norm₂ v at hn
  rw [integral_const_mul, integral_prod_mul (f := W) (g := W)] at hn
  exact ⟨hm, hn⟩

/-- The exact product of the rate and dispersion Weyl operators splits into
the zeroth midpoint product and its unweighted remainder. -/
theorem weyl_fourier_metric_factor_eq
    {ρ ν : Measure Space} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {r q : Space → Space → ℂ} {v : Space → ℂ}
    (hr : WeylAmplitudeBounds r 0) (hq : WeylAmplitudeBounds q 1)
    (hρ : Integrable W ρ) (hν : Integrable W ν) (hv : Measurable v)
    {B : ℝ} (hB : ∀ η, ‖v η‖ ≤ B) (x : Space) :
    weylFourierOp ρ r (weylFourierOp ν q v) x =
      weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q p.2 η) v x +
        weylPairIntegral ρ ν (metricFactorErrorAmplitude r q) v x := by
  have hR (z η : Space) : ‖r z η‖ ≤ hr.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using hr.norm_le z η
  have hQ (z η : Space) : ‖q z η‖ ≤ hq.C₀ * J η := by
    simpa only [Real.rpow_one] using hq.norm_le z η
  have hC := (norm_nonneg _).trans (hR 0 0)
  have hD : 0 ≤ hq.C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hQ 0 0)) (japaneseBracket_pos 0)
  have hgR (z η : Space) : ‖r z η‖ ≤ hr.C₀ * (1 + ‖z‖ + ‖η‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hR z η
  have hgQ (z η : Space) : ‖q z η‖ ≤ hq.C₀ * (1 + ‖z‖ + ‖η‖) ^ (1 : ℕ) := by
    rw [pow_one]
    refine (hQ _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have he : J η ≤ 1 + ‖η‖ := by
      simpa [japaneseBracket] using japaneseBracket_add_le (0 : Space) η
    exact he.trans (add_le_add_left (le_add_of_nonneg_right (norm_nonneg z) (a := (1 : ℝ))) _)
  have hm {σ : Measure Space} (hi : Integrable W σ) :
      Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (1 : ℕ)) σ := by
    refine hi.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [pow_one, Real.norm_of_nonneg (by positivity)]
    have hz : 1 + ‖z‖ ≤ 2 * J z := by
      simpa only [two_mul] using add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
    refine hz.trans ?_
    simp only [weylPairMoment, sub_zero, abs_zero, add_zero]
    have hbase : 1 ≤ 2 * J z := by linarith only [one_le_japaneseBracket z]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1 : ℝ) ≤ 6)
  have hex := weyl_fourier_op_comp hr.measurable hq.measurable hv hC hD hgR hgQ hB
    (by simpa only [zero_add] using hm hρ) (hm hν) x
  have hi := integrable_weyl_compose_integrand hr.measurable hq.measurable hv hC hD hgR hgQ hB
    (by simpa only [zero_add] using hm hρ) (hm hν) x
  let m (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
  let u (p : Space × Space) := v (x - (p.1 + p.2))
  let E (p : Space × Space) := metricFactorErrorAmplitude r q p (m p) * u p
  have hE : Integrable E (ρ.prod ν) := by
    refine (((hρ.mul_prod hν).const_mul (hr.C₁ * hq.C₀ + hr.C₀ * hq.C₁)).mul_const B).mono'
      ?_ (.of_forall fun p ↦ ?_)
    · have hr' := hr.measurable
      have hq' := hq.measurable
      apply Measurable.aestronglyMeasurable
      dsimp only [E, m, u, metricFactorErrorAmplitude, weylComposeAmplitude]
      fun_prop
    · dsimp only [E, u]
      rw [norm_mul]
      have hh := norm_metricFactorErrorAmplitude_le hr hq p (m p)
      exact mul_le_mul hh (hB _) (norm_nonneg _) ((norm_nonneg _).trans hh)
  have hp : Integrable (fun p ↦ (r p.1 (m p) * q p.2 (m p)) * u p) (ρ.prod ν) :=
    (hi.sub hE).congr (.of_forall fun p ↦ by dsimp [m, u, E, metricFactorErrorAmplitude]; ring)
  rw [hex, weylPairIntegral, weylPairIntegral, ← integral_add hp hE]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by dsimp [m, u, E, metricFactorErrorAmplitude]; ring

open scoped BigOperators ComplexConjugate FourierTransform

local notation "S" => 𝓢(Space, ℂ)
local notation "c" => (((2 * Real.pi) ^ (3 : ℕ) : ℝ)⁻¹ : ℝ)

/-- Angular-frequency inversion has the physical Weyl factor `(2π)⁻³`. The
positive phase uses the same radians as the midpoint shift. -/
theorem normalized_radianSynthesis_angularFourier (f : S) (z : Space) :
    (c : ℂ) * radianSynthesis (angularFourier f) z = f z := by
  have hp (ξ : Space) : radianPhase z ξ = fourierPlaneWave ξ z := by
    rw [radianPhase, fourierPlaneWave, real_inner_comm z ξ, mul_comm Complex.I]
  simpa only [angularFourierInv, Complex.real_smul, radianSynthesis, hp] using
    angularFourierInv_angularFourier f z

private theorem measurable_radianPhase_comp {Z : Type*} [MeasurableSpace Z]
    {s : Z → Space} (hs : Measurable s) :
    Measurable (fun p : Z × Space ↦ radianPhase p.2 (s p.1)) := by
  unfold radianPhase
  fun_prop

private theorem integral_angularFourier_test {Z : Type*} [MeasurableSpace Z]
    {σ : Measure Z} [SFinite σ] {s : Z → Space} (hs : Measurable s)
    {a : Z → ℂ} (ha : Integrable a σ) (k : S) :
    (∫ z, a z * k (s z) ∂σ) =
      (c : ℂ) * ∫ y, (∫ z, radianPhase y (s z) * a z ∂σ) * angularFourier k y := by
  let F (p : Z × Space) := a p.1 * (radianPhase p.2 (s p.1) * angularFourier k p.2)
  have hk : Integrable (angularFourier k) := by
    -- Dilation of the ordinary Schwartz Fourier transform.
    change Integrable (fun y : Space ↦ 𝓕 (k : Space → ℂ) ((2 * Real.pi)⁻¹ • y))
    simp_rw [← SchwartzMap.fourier_coe]
    exact ((𝓕 k : S).integrable.comp_smul (inv_ne_zero Real.two_pi_pos.ne'))
  have hF : Integrable F (σ.prod volume) := by
    refine (ha.norm.mul_prod hk.norm).mono'
      (ha.aestronglyMeasurable.comp_fst.mul
        ((measurable_radianPhase_comp hs).aestronglyMeasurable.mul hk.aestronglyMeasurable.comp_snd))
      (.of_forall fun p ↦ ?_)
    simp only [F, norm_mul, norm_radianPhase, one_mul, le_refl]
  calc
    _ = (c : ℂ) * ∫ z, ∫ y, F (z, y) ∂volume ∂σ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        dsimp only
        rw [← normalized_radianSynthesis_angularFourier k (s z)]
        dsimp only [F, radianSynthesis]
        rw [integral_const_mul, mul_left_comm]
        congr 2
        apply integral_congr_ae
        exact .of_forall fun y ↦ by
          dsimp only
          rw [radianPhase, radianPhase, real_inner_comm (s z) y]
    _ = _ := by
      rw [integral_integral_swap hF]
      congr 1
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        dsimp only
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact .of_forall fun z ↦ by dsimp only [F]; ring

private theorem exists_metric_midpoint_test (f g : S) (η : Space) :
    ∃ k : S, ∀ z, k z = f (η - (1 / 2 : ℝ) • z) * conj (g (η + (1 / 2 : ℝ) • z)) := by
  have hanti (d : ℝ) (hd : |d| = 1 / 2) :
      AntilipschitzWith 2 (fun z : Space ↦ η + d • z) := by
    intro x y
    simp only [edist_dist, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, hd]
    rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    change _ ≤ (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ * _
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have ht (d : ℝ) : (fun z : Space ↦ η + d • z).HasTemperateGrowth := by fun_prop
  let F := SchwartzMap.compCLMOfAntilipschitz ℝ (ht (-(1 / 2))) (hanti (-(1 / 2)) (by norm_num)) f
  let G := (SchwartzMap.compCLMOfAntilipschitz ℝ (ht (1 / 2)) (hanti (1 / 2) (by norm_num)) g
    ).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  refine ⟨SchwartzMap.smulLeftCLM ℂ (G : Space → ℂ) F, fun z ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply G.hasTemperateGrowth]
  simp only [F, G, SchwartzMap.compCLMOfAntilipschitz_apply, Function.comp_apply,
    SchwartzMap.postcompCLM_apply, smul_eq_mul, neg_smul, ← sub_eq_add_neg]
  exact mul_comm _ _

private theorem midpoint_pairing {Z : Type*} [MeasurableSpace Z]
    {σ : Measure Z} [SFinite σ] (s : Z → Space) (hs : Measurable s)
    (a : Z → Space → ℂ) (f g : Space → ℂ)
    (hK : Integrable (fun p : Z × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (f (p.2 - s p.1) * conj (g p.2))) (σ.prod volume)) :
    (∫ ξ, (∫ z, a z (ξ - (1 / 2 : ℝ) • s z) * f (ξ - s z) ∂σ) * conj (g ξ)) =
      ∫ η, ∫ z, a z η * (f (η - (1 / 2 : ℝ) • s z) * conj (g (η + (1 / 2 : ℝ) • s z))) ∂σ := by
  let M (p : Z × Space) := (p.1, p.2 + (1 / 2 : ℝ) • s p.1)
  have hMP : MeasurePreserving M (σ.prod (volume : Measure Space)) (σ.prod volume) :=
    MeasurePreserving.skew_product (g := fun z ξ ↦ ξ + (1 / 2 : ℝ) • s z)
      (MeasurePreserving.id σ)
      (measurable_snd.add ((hs.comp measurable_fst).const_smul (1 / 2 : ℝ)))
      (.of_forall fun z ↦ map_add_right_eq_self volume _)
  have he (η : Space) (z : Z) :
      η + (1 / 2 : ℝ) • s z - s z = η - (1 / 2 : ℝ) • s z := by module
  have hM : Integrable (fun p : Z × Space ↦ a p.1 p.2 *
      (f (p.2 - (1 / 2 : ℝ) • s p.1) * conj (g (p.2 + (1 / 2 : ℝ) • s p.1)))) (σ.prod volume) :=
    (hMP.integrable_comp_of_integrable hK).congr
    (.of_forall fun p ↦ by simp only [M, Function.comp_apply, add_sub_cancel_right, he])
  calc
    _ = ∫ z, ∫ ξ, a z (ξ - (1 / 2 : ℝ) • s z) *
        (f (ξ - s z) * conj (g ξ)) ∂volume ∂σ := by
      simp_rw [← integral_mul_const, mul_assoc]
      exact (integral_integral_swap hK).symm
    _ = ∫ z, ∫ η, a z η *
        (f (η - (1 / 2 : ℝ) • s z) * conj (g (η + (1 / 2 : ℝ) • s z))) ∂volume ∂σ := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        dsimp only
        let K (ξ : Space) := a z (ξ - (1 / 2 : ℝ) • s z) * (f (ξ - s z) * conj (g ξ))
        change (∫ ξ, K ξ) = _
        rw [← integral_add_right_eq_self K ((1 / 2 : ℝ) • s z)]
        simp only [K, add_sub_cancel_right, he]
    _ = _ := integral_integral_swap hM

/-- Each shift realization has the physical Weyl pairing, with the midpoint
and the `(2π)⁻³` angular-frequency normalization. -/
theorem integral_radian_weyl_pairing {Z : Type*} [MeasurableSpace Z]
    {σ : Measure Z} [SFinite σ] (s : Z → Space) (hs : Measurable s)
    (a : Z → Space → ℂ) (f g : S) (ha : ∀ η, Integrable (fun z ↦ a z η) σ)
    (hK : Integrable (fun p : Z × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (f (p.2 - s p.1) * conj (g p.2))) (σ.prod volume)) :
    (∫ ξ, (∫ z, a z (ξ - (1 / 2 : ℝ) • s z) * f (ξ - s z) ∂σ) * conj (g ξ)) =
      ∫ η, (c : ℂ) * ∫ y, (∫ z, radianPhase y (s z) * a z η ∂σ) *
        angularFourier (fun z ↦ f (η - (1 / 2 : ℝ) • z) *
          conj (g (η + (1 / 2 : ℝ) • z))) y := by
  rw [midpoint_pairing s hs a f g hK]
  apply integral_congr_ae
  exact .of_forall fun η ↦ by
    obtain ⟨k, hk⟩ := exists_metric_midpoint_test f g η
    dsimp only
    have he : (k : Space → ℂ) = fun z ↦ f (η - (1 / 2 : ℝ) • z) *
        conj (g (η + (1 / 2 : ℝ) • z)) := funext hk
    simpa only [he] using integral_angularFourier_test hs (ha η) k

/-- The logarithmic transport rate in shift coordinates. Dividing the
transport derivative by the dispersion implements the logarithmic derivative. -/
@[expose] noncomputable def metricLogRateSymbol (μ ν : Measure Space)
    (d q qt : Space → Space → ℂ) (y ξ : Space) : ℂ :=
  (weylShiftSymbol ν qt y ξ +
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude d q) y ξ) / weylShiftSymbol ν q y ξ

/-- The logarithmic derivative along a transport characteristic is the
transport derivative divided by the dispersion, evaluated at fixed physical
coordinates at the base of the characteristic. -/
theorem metric_log_rate_eq_deriv_log
    {μ ν : Measure Space} {d q qt : Space → Space → ℂ}
    {y ξ : Space} {l : ℝ → ℝ} {t L : ℝ} (hl : HasDerivAt l L t) (hpos : 0 < l t)
    (hdisp : weylShiftSymbol ν q y ξ = (l t : ℂ))
    (htransport : weylShiftSymbol ν qt y ξ +
      weylPairShiftSymbol μ ν (weylPairPoissonAmplitude d q) y ξ = (L : ℂ)) :
    metricLogRateSymbol μ ν d q qt y ξ = ((deriv (fun u ↦ Real.log (l u)) t : ℝ) : ℂ) := by
  rw [metricLogRateSymbol, hdisp, htransport, (hl.log hpos.ne').deriv, Complex.ofReal_div]

/-- For the regularized metric dispersion, the logarithmic rate uses the
time derivative at fixed physical covector and the Hamilton field of the
Cartesian drift. Its time contribution is the metric derivative divided by
twice the squared dispersion. -/
theorem metric_log_rate_symbol_of_metric {ι : Type*} {μ ν : Measure Space}
    [SFinite μ] [IsFiniteMeasure ν]
    (s : Finset ι) (e : ι → Space) (β : ι → Space → ℂ)
    (b : ℝ → Space → Space →L[ℝ] Space) (a : ℝ) (y ξ : Space)
    {q qt : ℝ → Space → Space → ℂ} (hq : WeylAmplitudeBounds (q a) 1)
    (hrec : ∀ t y ξ, weylShiftSymbol ν (q t) y ξ = (metricDispersion b t y ξ : ℂ))
    (ht : HasDerivAt (fun t ↦ weylShiftSymbol ν (q t) y ξ)
      (weylShiftSymbol ν (qt a) y ξ) a)
    {b' : Space →L[ℝ] Space} (hb : HasDerivAt (fun t ↦ b t y) b' a)
    (hsym : ∀ u : Space, inner ℝ ξ (b a y u) = inner ℝ (b a y ξ) u)
    (hpos : 0 < 1 + inner ℝ ξ (b a y ξ))
    (hβ : ∀ i ∈ s, Integrable (β i) μ)
    (hβm : ∀ i ∈ s, Integrable (fun z ↦ ‖z‖ * ‖β i z‖) μ)
    (hqm : Integrable (fun z ↦ ‖z‖ * ‖q a z ξ‖) ν)
    (hfmeas : ∀ u, AEStronglyMeasurable (fun z ↦ fderiv ℝ (q a z) ξ u) ν)
    (hpair : ∀ i ∈ s, Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ (e i) ξ : ℂ) * β i p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q a p.2) ξ p.1)) (μ.prod ν))
    (hP : ∀ i ∈ s, Integrable (fun p : Space × Space ↦ radianPhase y (p.1 + p.2) *
      weylPairPoissonAmplitude (linearDriftAmplitude (β i) (e i)) (q a) p ξ) (μ.prod ν)) :
    metricLogRateSymbol μ ν (fun z x ↦ ∑ i ∈ s, linearDriftAmplitude (β i) (e i) z x)
      (q a) (qt a) y ξ =
    ((↑(inner ℝ ξ (b' ξ) / (2 * metricDispersion b a y ξ)) : ℂ) +
      ∑ i ∈ s, (weylShiftSymbol μ (fun z _ ↦ β i z) y 0 *
        (↑(deriv (fun t : ℝ ↦ metricDispersion b a (y + t • e i) ξ) 0) : ℂ) -
        (inner ℝ (e i) ξ : ℂ) *
          deriv (fun t : ℝ ↦ weylShiftSymbol μ (fun z _ ↦ β i z)
            (y + t • ((metricDispersion b a y ξ)⁻¹ • b a y ξ)) 0) 0)) /
      (metricDispersion b a y ξ : ℂ) := by
  unfold metricLogRateSymbol
  exact congrArg₂ (· / ·)
    (weyl_metricDrift_principal_symbol s e β b a y ξ hq hrec ht hb hsym hpos
      hβ hβm hqm hfmeas hpair hP) (hrec a y ξ)

private theorem pair_principal_symbol {ρ ν : Measure Space} [SFinite ρ] [SFinite ν]
    (r q : Space → Space → ℂ) (y η : Space) :
    weylPairShiftSymbol ρ ν (fun p x ↦ r p.1 x * q p.2 x) y η =
      weylShiftSymbol ρ r y η * weylShiftSymbol ν q y η := by
  simp only [weylPairShiftSymbol, weylShiftSymbol, radianPhase_add, mul_mul_mul_comm]
  exact integral_prod_mul (f := fun z ↦ radianPhase y z * r z η)
    (g := fun z ↦ radianPhase y z * q z η)

private theorem integrable_midpoint_test {Z : Type*} [MeasurableSpace Z]
    {σ : Measure Z} [SFinite σ] {s : Z → Space} (hs : Measurable s)
    {a : Z → Space → ℂ} {f g : S}
    (hK : Integrable (fun p : Z × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (f (p.2 - s p.1) * conj (g p.2))) (σ.prod volume)) :
    Integrable (fun η ↦ ∫ z, a z η * (f (η - (1 / 2 : ℝ) • s z) *
      conj (g (η + (1 / 2 : ℝ) • s z))) ∂σ) := by
  have hMP : MeasurePreserving (fun p : Z × Space ↦ (p.1, p.2 + (1 / 2 : ℝ) • s p.1))
      (σ.prod (volume : Measure Space)) (σ.prod volume) :=
    MeasurePreserving.skew_product (g := fun z ξ ↦ ξ + (1 / 2 : ℝ) • s z)
      (MeasurePreserving.id σ)
      (measurable_snd.add ((hs.comp measurable_fst).const_smul (1 / 2 : ℝ)))
      (.of_forall fun z ↦ map_add_right_eq_self volume _)
  have he (η : Space) (z : Z) : η + (1 / 2 : ℝ) • s z - s z =
      η - (1 / 2 : ℝ) • s z := by module
  have hM : Integrable (fun p : Z × Space ↦ a p.1 p.2 *
      (f (p.2 - (1 / 2 : ℝ) • s p.1) * conj (g (p.2 + (1 / 2 : ℝ) • s p.1)))) (σ.prod volume) :=
    (hMP.integrable_comp_of_integrable hK).congr
      (.of_forall fun p ↦ by simp only [Function.comp_apply, add_sub_cancel_right, he])
  exact hM.integral_prod_right

private theorem integrable_symbol_test {Z : Type*} [MeasurableSpace Z]
    {σ : Measure Z} [SFinite σ] {s : Z → Space}
    (hs : Measurable s) {a : Z → ℂ} (ha : Integrable a σ) (k : S) :
    Integrable (fun y ↦ (∫ z, radianPhase y (s z) * a z ∂σ) * angularFourier k y) := by
  have hk : Integrable (angularFourier k) := by
    change Integrable (fun y : Space ↦ 𝓕 (k : Space → ℂ) ((2 * Real.pi)⁻¹ • y))
    simp_rw [← SchwartzMap.fourier_coe]
    exact ((𝓕 k : S).integrable.comp_smul (inv_ne_zero Real.two_pi_pos.ne'))
  have hh : Integrable (fun p : Z × Space ↦
      (radianPhase p.2 (s p.1) * a p.1) * angularFourier k p.2) (σ.prod volume) :=
    (ha.norm.mul_prod hk.norm).mono'
      (((measurable_radianPhase_comp hs).aestronglyMeasurable.mul
        ha.aestronglyMeasurable.comp_fst).mul hk.aestronglyMeasurable.comp_snd)
      (.of_forall fun p ↦ by simp only [norm_mul, norm_radianPhase, one_mul, le_refl])
  refine hh.integral_prod_right.congr (.of_forall fun y ↦ ?_)
  dsimp only
  exact integral_mul_const (angularFourier k y) (fun z ↦ radianPhase y (s z) * a z)

/-- The zeroth midpoint product represents the entire commutator principal
symbol when the rate amplitude reconstructs the actual logarithmic transport
rate. The equality is a spatial Weyl pairing on Schwartz profiles. -/
theorem integral_weyl_metric_factor_principal
    {μ ρ ν : Measure Space} [SFinite μ] [SFinite ρ] [SFinite ν]
    {d r q qt : Space → Space → ℂ} (f g : S)
    (hr : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν d q qt y η)
    (hq : ∀ η y, weylShiftSymbol ν q y η ≠ 0)
    (ht : ∀ η, Integrable (fun z ↦ qt z η) ν)
    (hb : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude d q p η) (μ.prod ν))
    (hT : Integrable (fun p : Space × Space ↦ qt p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (f (p.2 - p.1) * conj (g p.2))) (ν.prod volume))
    (hB : Integrable (fun p : (Space × Space) × Space ↦
      weylPairPoissonAmplitude d q p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (f (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((μ.prod ν).prod volume))
    (hP : Integrable (fun p : (Space × Space) × Space ↦
      (r p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
       q p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
        (f (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((ρ.prod ν).prod volume))
    (hrI : ∀ η, Integrable (fun z ↦ r z η) ρ)
    (hqI : ∀ η, Integrable (fun z ↦ q z η) ν) :
    (∫ ξ, weylFourierOp ν qt f ξ * conj (g ξ)) +
      (∫ ξ, weylPairIntegral μ ν (weylPairPoissonAmplitude d q) f ξ * conj (g ξ)) =
      ∫ ξ, weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q p.2 η) f ξ * conj (g ξ) := by
  let s (p : Space × Space) := p.1 + p.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hsym (η y : Space) :
      weylShiftSymbol ν qt y η + weylPairShiftSymbol μ ν (weylPairPoissonAmplitude d q) y η =
        weylPairShiftSymbol ρ ν (fun p η ↦ r p.1 η * q p.2 η) y η := by
    rw [pair_principal_symbol, hr η y, metricLogRateSymbol, div_mul_cancel₀ _ (hq η y)]
  simp only [weylFourierOp, weylPairIntegral]
  have h₁ := midpoint_pairing id measurable_id qt f g hT
  have h₂ := midpoint_pairing s hs (weylPairPoissonAmplitude d q) f g hB
  have h₃ := midpoint_pairing s hs (fun p η ↦ r p.1 η * q p.2 η) f g hP
  simp only [id_eq] at h₁
  dsimp only [s] at h₂ h₃
  rw [h₁, h₂, h₃]
  have hi₁ := integrable_midpoint_test measurable_id hT
  have hi₂ := integrable_midpoint_test hs hB
  simp only [id_eq] at hi₁
  dsimp only [s] at hi₂
  rw [← integral_add hi₁ hi₂]
  apply integral_congr_ae
  exact .of_forall fun η ↦ by
    dsimp only [Pi.add_apply, id_eq]
    obtain ⟨k, hk⟩ := exists_metric_midpoint_test f g η
    simp_rw [← hk]
    have ht' := integral_angularFourier_test measurable_id (ht η) k
    have hb' := integral_angularFourier_test hs (hb η) k
    have hp' := integral_angularFourier_test hs ((hrI η).mul_prod (hqI η)) k
    simp only [id_eq] at ht'
    dsimp only [s] at hb' hp'
    rw [ht', hb', hp', ← mul_add]
    have htI := integrable_symbol_test measurable_id (ht η) k
    have hbI := integrable_symbol_test hs (hb η) k
    simp only [id_eq] at htI
    dsimp only [s] at hbI
    rw [← integral_add htI hbI]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      dsimp only [Pi.add_apply]
      rw [← add_mul]
      exact congrArg (· * angularFourier k y) (hsym η y)


/-- The principal commutator and the zeroth midpoint product agree almost
everywhere on a Schwartz input. Local integrability and the absolute
pairing integrability justify identification through compact tests. -/
theorem ae_weyl_metric_factor_principal
    {μ ρ ν : Measure Space} [SFinite μ] [SFinite ρ] [SFinite ν]
    {d r q qt : Space → Space → ℂ} (f : S)
    (hr : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν d q qt y η)
    (hq : ∀ η y, weylShiftSymbol ν q y η ≠ 0)
    (ht : ∀ η, Integrable (fun z ↦ qt z η) ν)
    (hb : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude d q p η) (μ.prod ν))
    (hrI : ∀ η, Integrable (fun z ↦ r z η) ρ)
    (hqI : ∀ η, Integrable (fun z ↦ q z η) ν)
    (hT : ∀ g : S, Integrable (fun p : Space × Space ↦ qt p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (f (p.2 - p.1) * conj (g p.2))) (ν.prod volume))
    (hB : ∀ g : S, Integrable (fun p : (Space × Space) × Space ↦
      weylPairPoissonAmplitude d q p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (f (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((μ.prod ν).prod volume))
    (hP : ∀ g : S, Integrable (fun p : (Space × Space) × Space ↦
      (r p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
       q p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
        (f (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((ρ.prod ν).prod volume))
    (hTl : LocallyIntegrable (weylFourierOp ν qt f) volume)
    (hBl : LocallyIntegrable (weylPairIntegral μ ν (weylPairPoissonAmplitude d q) f) volume)
    (hPl : LocallyIntegrable (weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q p.2 η) f) volume) :
    (weylFourierOp ν qt f + weylPairIntegral μ ν (weylPairPoissonAmplitude d q) f)
      =ᵐ[volume] weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q p.2 η) f := by
  apply ae_eq_of_integral_contDiff_smul_eq (hTl.add hBl) hPl
  intro g hg hgSupp
  let gℂ := (hgSupp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hgℂ (ξ : Space) : conj (gℂ ξ) = g ξ := Complex.conj_ofReal _
  let T := weylFourierOp ν qt f
  let P := weylPairIntegral μ ν (weylPairPoissonAmplitude d q) f
  have hiT : Integrable (fun ξ ↦ T ξ * conj (gℂ ξ)) := by
    refine (hT gℂ).integral_prod_right.congr (.of_forall fun ξ ↦ ?_)
    simp only [T, weylFourierOp, ← integral_mul_const, mul_assoc]
  have hiP : Integrable (fun ξ ↦ P ξ * conj (gℂ ξ)) := by
    refine (hB gℂ).integral_prod_right.congr (.of_forall fun ξ ↦ ?_)
    simp only [P, weylPairIntegral, ← integral_mul_const, mul_assoc]
  have h := integral_weyl_metric_factor_principal f gℂ hr hq ht hb (hT _) (hB _) (hP _) hrI hqI
  change (∫ ξ, T ξ * conj (gℂ ξ)) + (∫ ξ, P ξ * conj (gℂ ξ)) = _ at h
  rw [← integral_add hiT hiP] at h
  simpa only [hgℂ, Complex.real_smul, Pi.add_apply, add_mul, mul_comm (↑(g _) : ℂ)] using h

/-- The explicit Fourier remainder in the factored commutator. The drift
commutator contributes its quadratic Taylor error and factoring contributes
the negative of the zeroth-product error. -/
@[expose] noncomputable def metricDriftFactorRemainder (μ ρ ν : Measure Space)
    (d r q : Space → Space → ℂ) (v : Space → ℂ) (ξ : Space) : ℂ :=
  Complex.I * weylCommutatorRemainder μ ν d q v ξ -
    weylPairIntegral ρ ν (metricFactorErrorAmplitude r q) v ξ

/-- The explicit factored commutator remainder is bounded in spatial Fourier
L² uniformly under the two sets of symbol derivative bounds and shift moments. -/
theorem memLp_metricDriftFactorRemainder {μ ρ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {d r q : Space → Space → ℂ} {v : Space → ℂ}
    (hd : WeylAmplitudeBounds d 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds q 1) (hμ : Integrable W μ) (hρ : Integrable W ρ)
    (hν : Integrable W ν) (hv : Continuous v) (hvs : HasCompactSupport v) :
    MemLp (metricDriftFactorRemainder μ ρ ν d r q v) 2 volume ∧
      norm₂ (metricDriftFactorRemainder μ ρ ν d r q v) ≤
        (2 * (((hd.C₂ * hq.C₀ + hd.C₀ * hq.C₂) / 8 + hd.C₁ * hq.C₁ / 4) *
          ((∫ z, W z ∂μ) * (∫ z, W z ∂ν))) +
         (hr.C₁ * hq.C₀ + hr.C₀ * hq.C₁) * ((∫ z, W z ∂ρ) * (∫ z, W z ∂ν))) * norm₂ v := by
  obtain ⟨hCm, hCn⟩ := memLp_weyl_orderOne_commutator_remainder hd hq hμ hν hv hvs
  obtain ⟨hFm, hFn⟩ := memLp_metric_factor_error hr hq hρ hν hv.measurable
    (hv.memLp_of_hasCompactSupport hvs)
  let C := weylCommutatorRemainder μ ν d q v
  let F := weylPairIntegral ρ ν (metricFactorErrorAmplitude r q) v
  have hnorm : lpNorm (Complex.I • C) 2 volume = lpNorm C 2 volume := by
    rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul]
  change MemLp (Complex.I • C - F) 2 volume ∧ norm₂ (Complex.I • C - F) ≤ _
  refine ⟨(hCm.const_smul _).sub hFm, (lpNorm_sub_le (hCm.const_smul Complex.I) (by norm_num)).trans ?_⟩
  rw [hnorm, add_mul]
  exact add_le_add hCn hFn

/-- Once the principal Weyl symbols have been identified, the exact
commutator is the composed rate and dispersion plus the explicit remainder.
The time derivative is the one in the existing differentiated Weyl formula. -/
private theorem ae_weylFourierDrift_sub_eq_of_principal
    {μ ρ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a : ℝ} {d q : ℝ → Space → Space → ℂ} {r qt : Space → Space → ℂ}
    {v : ℝ → Space → ℂ}
    (hd : WeylAmplitudeBounds (d a) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable W μ) (hρ : Integrable W ρ) (hν : Integrable W ν)
    (hv : Continuous (v a)) (hvs : HasCompactSupport (v a))
    (ht : ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hvt : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      deriv (fun t ↦ v t (x - z)) a) ν)
    (hvd : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)) ν)
    (hprincipal : (weylFourierOp ν qt (v a) +
      weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) (v a))
      =ᵐ[volume] weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q a p.2 η) (v a)) :
    (fun x ↦ weylFourierDrift μ d (fun t ↦ weylFourierOp ν (q t) (v t)) a x -
      weylFourierOp ν (q a) (weylFourierDrift μ d v a) x) =ᵐ[volume]
      weylFourierOp ρ r (weylFourierOp ν (q a) (v a)) +
        metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a) := by
  obtain ⟨B, hB⟩ := hv.bounded_above_of_compact_support hvs
  filter_upwards [hprincipal] with x hx
  rw [Pi.add_apply] at hx ⊢
  rw [weyl_fourier_drift_commutator hd hq hμ hν hv hvs ht hvt hvd x, hx,
    weyl_fourier_metric_factor_eq hr hq hρ hν hv.measurable hB x, metricDriftFactorRemainder]
  ring

/-- Exact commutator factorization in Fourier coordinates for the physical
Weyl rate. The only reconstruction assumptions specify the dispersion and rate
symbols, and the absolute integrability needed for their Fourier pairings. -/
theorem ae_weylFourierDrift_sub_eq_metric_factor
    {μ ρ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a : ℝ} {d q : ℝ → Space → Space → ℂ} {r qt : Space → Space → ℂ}
    {v : ℝ → Space → ℂ}
    (hd : WeylAmplitudeBounds (d a) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable W μ) (hρ : Integrable W ρ) (hν : Integrable W ν)
    (hv : Continuous (v a)) (hvs : HasCompactSupport (v a))
    (ht : ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hvt : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      deriv (fun t ↦ v t (x - z)) a) ν)
    (hvd : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)) ν)
    (f : S) (hf : v a = (f : Space → ℂ))
    (hrRec : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν (d a) (q a) qt y η)
    (hqNonzero : ∀ η y, weylShiftSymbol ν (q a) y η ≠ 0)
    (hqtI : ∀ η, Integrable (fun z ↦ qt z η) ν)
    (hBracketI : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude (d a) (q a) p η) (μ.prod ν))
    (hrI : ∀ η, Integrable (fun z ↦ r z η) ρ)
    (hqI : ∀ η, Integrable (fun z ↦ q a z η) ν)
    (hT : ∀ g : S, Integrable (fun p : Space × Space ↦ qt p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (f (p.2 - p.1) * conj (g p.2))) (ν.prod volume))
    (hB : ∀ g : S, Integrable (fun p : (Space × Space) × Space ↦
      weylPairPoissonAmplitude (d a) (q a) p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (f (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((μ.prod ν).prod volume))
    (hP : ∀ g : S, Integrable (fun p : (Space × Space) × Space ↦
      (r p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
       q a p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
        (f (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((ρ.prod ν).prod volume))
    (hTl : LocallyIntegrable (weylFourierOp ν qt f) volume)
    (hBl : LocallyIntegrable (weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) f) volume)
    (hPl : LocallyIntegrable (weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q a p.2 η) f) volume) :
    (fun x ↦ weylFourierDrift μ d (fun t ↦ weylFourierOp ν (q t) (v t)) a x -
      weylFourierOp ν (q a) (weylFourierDrift μ d v a) x) =ᵐ[volume]
      weylFourierOp ρ r (weylFourierOp ν (q a) (v a)) +
        metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a) := by
  have hp := ae_weyl_metric_factor_principal f hrRec hqNonzero hqtI hBracketI
    hrI hqI hT hB hP hTl hBl hPl
  exact ae_weylFourierDrift_sub_eq_of_principal hd hr hq hμ hρ hν hv hvs ht hvt hvd
    (hf.symm ▸ hp)

private theorem metric_lpNorm_two_eq_sqrt_integral {X : Type*} [MeasurableSpace X] {σ : Measure X} {u : X → ℂ}
      (hm : AEStronglyMeasurable u σ) :
      lpNorm u 2 σ = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂σ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

/-- The physical unweighted L² norm is the angular-frequency L² norm
with the unitary normalization used in the remainder estimate. -/
theorem lpNorm_two_unitaryAngularFourier (f : S) :
    norm₂ (unitaryAngularFourier f) = norm₂ f := by
  change lpNorm (unitaryAngularFourier f : Space → ℂ) 2 volume =
    lpNorm (f : Space → ℂ) 2 volume
  rw [metric_lpNorm_two_eq_sqrt_integral (unitaryAngularFourier f).continuous.aestronglyMeasurable,
    metric_lpNorm_two_eq_sqrt_integral f.continuous.aestronglyMeasurable,
    integral_norm_sq_unitaryAngularFourier]

/-- Uniform unweighted spatial bounds give the same bound in joint spacetime
L². The output needs only joint measurability and the almost-everywhere slice estimates. -/
theorem memLp_metric_remainder_of_slice_bound
    {τ : Measure ℝ} [SFinite τ] {v E : ℝ × Space → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hv : MemLp v 2 (τ.prod volume)) (hE : Measurable E)
    (hbound : ∀ᵐ a ∂τ, MemLp (fun x ↦ E (a, x)) 2 volume ∧
      norm₂ (fun x ↦ E (a, x)) ≤ C * norm₂ (fun x ↦ v (a, x))) :
    MemLp E 2 (τ.prod volume) ∧ lpNorm E 2 (τ.prod volume) ≤ C * lpNorm v 2 (τ.prod volume) := by
  have hvI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hmV := hv.aestronglyMeasurable.prodMk_left
  let g (a : ℝ) := ∫ x : Space, ‖E (a, x)‖ ^ 2
  let j (a : ℝ) := ∫ x : Space, ‖v (a, x)‖ ^ 2
  have hj : Integrable j τ := hvI.integral_prod_left
  have hg₀ (a : ℝ) : 0 ≤ g a := integral_nonneg fun _ ↦ sq_nonneg _
  have hj₀ (a : ℝ) : 0 ≤ j a := integral_nonneg fun _ ↦ sq_nonneg _
  have hg : g ≤ᵐ[τ] fun a ↦ C ^ 2 * j a := by
    filter_upwards [hbound, hmV] with a ha hva
    have hh := ha.2
    rw [metric_lpNorm_two_eq_sqrt_integral ha.1.aestronglyMeasurable, metric_lpNorm_two_eq_sqrt_integral hva] at hh
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
    change (Real.sqrt (g a)) ^ 2 ≤ (C * Real.sqrt (j a)) ^ 2 at hs
    simpa only [mul_pow, Real.sq_sqrt (hg₀ a), Real.sq_sqrt (hj₀ a)] using hs
  have hm : AEStronglyMeasurable (fun z ↦ ‖E z‖ ^ 2) (τ.prod volume) :=
    hE.aestronglyMeasurable.norm.pow _
  have hgi : Integrable g τ := (hj.const_mul (C ^ 2)).mono'
    ((hE.norm.pow_const 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (hg.mono fun a ha ↦ by rwa [Real.norm_of_nonneg (hg₀ a)])
  have hEI : Integrable (fun z ↦ ‖E z‖ ^ 2) (τ.prod volume) :=
    (integrable_prod_iff hm).mpr ⟨hbound.mono (fun _ ha ↦
      (memLp_two_iff_integrable_sq_norm ha.1.aestronglyMeasurable).mp ha.1),
      hgi.congr (.of_forall fun _ ↦ by simp only [g, Real.norm_of_nonneg (sq_nonneg _)])⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hE.aestronglyMeasurable).mpr hEI, ?_⟩
  rw [metric_lpNorm_two_eq_sqrt_integral hE.aestronglyMeasurable, metric_lpNorm_two_eq_sqrt_integral hv.aestronglyMeasurable, integral_prod _ hEI,
    integral_prod _ hvI, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt (by
    rw [← integral_const_mul]
    exact integral_mono_ae hgi (hj.const_mul _) hg)

/-- The uniform order-zero remainders vanish with the unweighted input norm.
The measure can be a spatial measure or the full spacetime measure. -/
theorem tendsto_lpNorm_metric_remainder_zero {ι X : Type*} [MeasurableSpace X]
    {l : Filter ι} {σ : Measure X} {v E : ι → X → ℂ} {C : ℝ}
    (hE : ∀ᶠ i in l, lpNorm (E i) 2 σ ≤ C * lpNorm (v i) 2 σ)
    (hv : Tendsto (fun i ↦ lpNorm (v i) 2 σ) l (𝓝 0)) :
    Tendsto (fun i ↦ lpNorm (E i) 2 σ) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i ↦ C * lpNorm (v i) 2 σ) l (𝓝 0) by
      simpa only [mul_zero] using tendsto_const_nhds.mul hv)
  · exact .of_forall fun _ ↦ lpNorm_nonneg
  · exact hE


/-- A bounded spatial Fourier cutoff preserves the vanishing field norm.
Consequently a jointly measurable remainder with uniform order-zero slice
bounds tends to zero in spacetime L². -/
theorem tendsto_lpNorm_metric_remainder_of_cutoff
    {ι : Type*} {l : Filter ι} {τ : Measure ℝ} [SFinite τ]
    {w χ E : ι → ℝ × Space → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i, MemLp (w i) 2 (τ.prod volume))
    (hχm : ∀ i, Measurable (χ i)) (hχ : ∀ i z, ‖χ i z‖ ≤ 1)
    (hEm : ∀ i, Measurable (E i))
    (hbound : ∀ i, ∀ᵐ a ∂τ, MemLp (fun x ↦ E i (a, x)) 2 volume ∧
      norm₂ (fun x ↦ E i (a, x)) ≤ C * norm₂ (fun x ↦ χ i (a, x) * w i (a, x)))
    (hzero : Tendsto (fun i ↦ lpNorm (w i) 2 (τ.prod volume)) l (𝓝 0)) :
    Tendsto (fun i ↦ lpNorm (E i) 2 (τ.prod volume)) l (𝓝 0) := by
  let v (i : ι) (z : ℝ × Space) := χ i z * w i z
  have hdom (i : ι) (z : ℝ × Space) : ‖v i z‖ ≤ ‖w i z‖ := by
    dsimp only [v]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ i z)
  have hv (i : ι) : MemLp (v i) 2 (τ.prod volume) :=
    (hw i).mono ((hχm i).aestronglyMeasurable.mul (hw i).aestronglyMeasurable)
      (.of_forall (hdom i))
  have hn (i : ι) : lpNorm (v i) 2 (τ.prod volume) ≤ lpNorm (w i) 2 (τ.prod volume) := by
    simpa only [lpNorm_norm (hw i).aestronglyMeasurable] using
      lpNorm_mono_real (hw i).norm (hdom i)
  apply tendsto_lpNorm_metric_remainder_zero
    (.of_forall fun i ↦ (memLp_metric_remainder_of_slice_bound hC (hv i) (hEm i) (hbound i)).2)
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hn hzero

end NLW
