module

public import NLW.Scalar.FiniteAnnulusIntegratedCurrent
public import NLW.Scalar.FastAngleWeylExtraction
public import NLW.Scalar.LogBandPhysicalDrift
public import NLW.Scalar.LowSignedTimeDomain

import NLW.Scalar.HighCrossSchwartzKernels
import NLW.Scalar.LevelGapStrongDerivative
import NLW.Scalar.FourierField
import NLW.Scalar.LogBandTransport
import NLW.Scalar.WeylOrder
import NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.LevelTimeCutoff
import all NLW.Scalar.LowCrossTime
import all NLW.Scalar.NarrowActualWeyl
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LowCarrierPhysicalEvolution
import all NLW.Scalar.PositiveSchwartzDisplacement
import Mathlib.Tactic.Positivity

/-! # Current transport on finite positive annuli

The physical Fourier rows give a strong time product rule with the moving
cutoff and the original scalar residual. The tested generator products
give the slow current symbol, whose spacetime pairing uses the same
Fourier representatives as the fast-angle extraction.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix SchwartzMap Topology

local notation "J" => japaneseBracket
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem hasDerivAt_weighted_highCutoff_jointSchwartz
    (U : 𝓢(ℝ × Space, ℂ)) {χ H : ℝ → ℝ} {C : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hH : ContDiff ℝ 1 H)
    (hχb : ∀ s, ‖χ s‖ ≤ 1) (hχd : ∀ s, ‖deriv χ s‖ ≤ C) (k : ℕ) :
    let V := fun t x ↦ J x ^ k • (carrierP χ (H t) x • U (t, x))
    let Vt := fun t x ↦ J x ^ k •
      (carrierP χ (H t) x • highCrossSchwartzTimeDerivative U (t, x) +
        (deriv χ (H t * J x) * (deriv H t * J x)) • U (t, x))
    ∃ (hV : ∀ t, MemLp (V t) 2 volume) (hVt : ∀ t, MemLp (Vt t) 2 volume),
      ∀ t, HasDerivAt (fun s ↦ (hV s).toLp (V s)) ((hVt t).toLp (Vt t)) t := by
  intro V Vt
  let Ut := highCrossSchwartzTimeDerivative U
  obtain ⟨A, hA, hU⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le U (k + 3)
  obtain ⟨B, hB, hUt⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le Ut (k + 2)
  have hC := (norm_nonneg _).trans (hχd 0)
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  have ha (t : ℝ) : Continuous (fun x : Space ↦ H t * J x) := hJ.const_mul _
  have hv (t : ℝ) : Continuous (V t) := (hJ.pow k).smul
    ((hχ.continuous.comp (ha t)).smul (U.continuous.comp (continuous_const.prodMk continuous_id)))
  have hvt (t : ℝ) : Continuous (Vt t) := (hJ.pow k).smul
    (((hχ.continuous.comp (ha t)).smul (Ut.continuous.comp
      (continuous_const.prodMk continuous_id))).add
      (((hχ.continuous_deriv le_rfl).comp (ha t)).mul (hJ.const_mul _)
        |>.smul (U.continuous.comp (continuous_const.prodMk continuous_id))))
  have hh (t x) : HasDerivAt (fun s ↦ V s x) (Vt t x) t := by
    have hp := ((hχ.differentiable (by decide) (H t * J x)).hasDerivAt).comp t
      ((hH.differentiable (by decide) t).hasDerivAt.mul_const (J x))
    simpa only [V, Vt, carrierP, Function.comp_def, add_comm] using
      (hp.fun_smul (hasDerivAt_high_cross_schwartz_slice U t x)).fun_const_smul (J x ^ k)
  have hbound (t : ℝ) (x : Space) {D : ℝ} (hD : ‖deriv H t‖ ≤ D) :
      ‖Vt t x‖ ≤ (B + C * D * A) * (J x ^ 2)⁻¹ := by
    have hD₀ := (norm_nonneg _).trans hD
    have hx := (japaneseBracket_pos x).le
    have h₁ : ‖carrierP χ (H t) x • Ut (t, x)‖ ≤ ‖Ut (t, x)‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb _)
    have h₂ : ‖(deriv χ (H t * J x) * (deriv H t * J x)) • U (t, x)‖ ≤
        C * (D * J x) * ‖U (t, x)‖ := by
      rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hχd _) (mul_le_mul_of_nonneg_right hD hx)
          (mul_nonneg (norm_nonneg _) hx) hC) (norm_nonneg _)
    calc
      _ ≤ J x ^ k * (‖Ut (t, x)‖ + C * (D * J x) * ‖U (t, x)‖) := by
        rw [show ‖Vt t x‖ = J x ^ k * ‖carrierP χ (H t) x • Ut (t, x) +
            (deriv χ (H t * J x) * (deriv H t * J x)) • U (t, x)‖ by
          rw [show Vt t x = J x ^ k • _ from rfl, norm_smul,
            Real.norm_of_nonneg (pow_nonneg hx _)]]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
          (pow_nonneg hx _)
      _ ≤ _ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (japaneseBracket_pos x) _)]
        calc
          _ = J x ^ (k + 2) * ‖Ut (t, x)‖ +
                C * D * (J x ^ (k + 3) * ‖U (t, x)‖) := by
                  rw [pow_add, pow_add]
                  ring
          _ ≤ _ := add_le_add (hUt t x)
            (mul_le_mul_of_nonneg_left (hU t x) (mul_nonneg hC hD₀))
  have hV (t : ℝ) : MemLp (V t) 2 volume := by
    obtain ⟨A', hA', hA'U⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le U (k + 2)
    refine (memLp_inv_japaneseBracket_sq.const_smul A').mono
      (hv t).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (japaneseBracket_pos x) _)]
    change ‖J x ^ k • (carrierP χ (H t) x • U (t, x))‖ * J x ^ 2 ≤ _
    have hk₀ := pow_nonneg (japaneseBracket_pos x).le k
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hk₀]
    calc
      _ ≤ J x ^ k * (1 * ‖U (t, x)‖) * J x ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hχb _) (norm_nonneg _)) hk₀) (sq_nonneg _)
      _ = J x ^ (k + 2) * ‖U (t, x)‖ := by rw [pow_add]; ring
      _ ≤ _ := hA'U t x
  have hVt (t : ℝ) : MemLp (Vt t) 2 volume := by
    refine (memLp_inv_japaneseBracket_sq.const_smul (B + C * ‖deriv H t‖ * A)).mono
      (hvt t).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (B + C * ‖deriv H t‖ * A) * (J x ^ 2)⁻¹)]
    exact hbound t x le_rfl
  refine ⟨hV, hVt, fun t ↦ ?_⟩
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (t - 1) (t + 1)).Nonempty from ⟨t, by constructor <;> linarith⟩)
    (hH.continuous_deriv le_rfl).norm.continuousOn
  refine hasDerivAt_toLp_of_pointwise hV zero_lt_one (hVt t)
    (fun x a _ ↦ hh a x) (memLp_inv_japaneseBracket_sq.const_smul (B + C * ‖deriv H s‖ * A))
    (fun x a ha ↦ ?_)
  exact hbound a x (hmax ha)

/-- For a high cutoff of a joint Schwartz input, an integrable first
shift moment justifies time differentiation of the order-one midpoint
integral at each fixed Fourier covector. -/
theorem hasDerivAt_highCutoff_weylFourierOp
    {ν : Measure Space} (U : 𝓢(ℝ × Space, ℂ)) {χ H : ℝ → ℝ} {C : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hH : ContDiff ℝ 1 H)
    (hχb : ∀ s, ‖χ s‖ ≤ 1) (hχd : ∀ s, ‖deriv χ s‖ ≤ C)
    {q qt : ℝ → Space → Space → ℂ} {a : ℝ} {r : ℝ} {A : Space → ℝ}
    (hr : 0 < r) (hA : Integrable (fun z ↦ A z * (2 * J z)) ν)
    (hqm : ∀ t, Measurable (Function.uncurry (q t)))
    (hqtm : Measurable (Function.uncurry (qt a)))
    (hj : ∀ᵐ z ∂ν, ∀ t ∈ Icc (a - r) (a + r), ∀ ξ,
      ‖q t z ξ‖ ≤ A z * J ξ ∧ ‖qt t z ξ‖ ≤ A z * J ξ ∧
      HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t)
    (x : Space) :
    let v := fun t ξ ↦ carrierP χ (H t) ξ • U (t, ξ)
    HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν (qt a) (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a := by
  intro v
  let Ut := highCrossSchwartzTimeDerivative U
  let vt := fun t ξ ↦ carrierP χ (H t) ξ • Ut (t, ξ) +
    (deriv χ (H t * J ξ) * (deriv H t * J ξ)) • U (t, ξ)
  have hd (t ξ) : HasDerivAt (fun s ↦ v s ξ) (vt t ξ) t := by
    have hp := ((hχ.differentiable (by decide) (H t * J ξ)).hasDerivAt).comp t
      ((hH.differentiable (by decide) t).hasDerivAt.mul_const (J ξ))
    simpa only [v, vt, carrierP, Function.comp_def, add_comm] using
      hp.fun_smul (hasDerivAt_high_cross_schwartz_slice U t ξ)
  simp_rw [(hd a _).deriv]
  obtain ⟨B, hB, hU⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le U 1
  obtain ⟨D, hD, hUt⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le Ut 0
  let I := Icc (a - r) (a + r)
  have ha : a ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩
    (hH.continuous_deriv le_rfl).norm.continuousOn
  let M := D + C * ‖deriv H b‖ * B
  have hC := (norm_nonneg _).trans (hχd 0)
  have hUb (t ξ) : ‖U (t, ξ)‖ ≤ B :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ)).trans
      (by simpa only [pow_one] using hU t ξ)
  have hV (t ξ) : ‖v t ξ‖ ≤ B := by
    rw [show v t ξ = carrierP χ (H t) ξ • U (t, ξ) from rfl, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχb _)).trans (hUb t ξ)
  have hVt (t) (ht : t ∈ I) (ξ) : ‖vt t ξ‖ ≤ M := by
    have h₁ : ‖carrierP χ (H t) ξ • Ut (t, ξ)‖ ≤ D := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχb _)).trans
        (by simpa only [pow_zero, one_mul] using hUt t ξ)
    have h₂ : ‖(deriv χ (H t * J ξ) * (deriv H t * J ξ)) • U (t, ξ)‖ ≤ C * ‖deriv H b‖ * B := by
      rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
      calc
        _ = (‖deriv χ (H t * J ξ)‖ * ‖deriv H t‖) * (J ξ * ‖U (t, ξ)‖) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (hχd _) (hmax ht) (norm_nonneg _) hC)
          (by simpa only [pow_one] using hU t ξ) (mul_nonneg (japaneseBracket_pos ξ).le
            (norm_nonneg _)) (mul_nonneg hC (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  have hvm (t : ℝ) : Measurable (v t) := ((hχ.continuous.comp (hJ.const_mul (H t))).smul
    (U.continuous.comp (continuous_const.prodMk continuous_id))).measurable
  have hvtm (t : ℝ) : Measurable (vt t) :=
    (((hχ.continuous.comp (hJ.const_mul (H t))).smul
      (Ut.continuous.comp (continuous_const.prodMk continuous_id))).add
      ((((hχ.continuous_deriv le_rfl).comp (hJ.const_mul (H t))).mul
        (hJ.const_mul (deriv H t))).smul
          (U.continuous.comp (continuous_const.prodMk continuous_id)))).measurable
  let mid := fun z : Space ↦ x - (1 / 2 : ℝ) • z
  have hmid : Measurable (fun z ↦ (z, mid z)) := by dsimp only [mid]; fun_prop
  have hin : Measurable (fun z : Space ↦ x - z) := measurable_const.sub measurable_id
  have hMx (z : Space) : J (mid z) ≤ (2 * J z) * J x := by
    simpa only [mid, sub_eq_add_neg, neg_smul, abs_one, Real.rpow_one] using
      japaneseBracket_add_smul_rpow_le x z (s := -(1 / 2)) (by norm_num) 1
  have hbq {z : Space} {f g : ℂ} {Y : ℝ}
      (hf : ‖f‖ ≤ A z * J (mid z)) (hg : ‖g‖ ≤ Y) :
      ‖f * g‖ ≤ (J x * Y) * (A z * (2 * J z)) := by
    have hAz := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hf) (japaneseBracket_pos _)
    rw [norm_mul]
    exact (mul_le_mul (hf.trans (mul_le_mul_of_nonneg_left (hMx z) hAz)) hg
      (norm_nonneg _) (mul_nonneg hAz (mul_nonneg (mul_nonneg (by norm_num)
        (japaneseBracket_pos z).le) (japaneseBracket_pos x).le))).trans_eq (by ring)
  have hi {f : Space → Space → ℂ} {g : Space → ℂ} {Y : ℝ}
      (hf : Measurable (Function.uncurry f)) (hg : Measurable g)
      (hfb : ∀ᵐ z ∂ν, ‖f z (mid z)‖ ≤ A z * J (mid z)) (hgb : ∀ ξ, ‖g ξ‖ ≤ Y) :
      Integrable (fun z ↦ f z (mid z) * g (x - z)) ν :=
    (hA.const_mul (J x * Y)).mono' ((hf.comp hmid).mul (hg.comp hin)).aestronglyMeasurable
      (hfb.mono fun z hz ↦ hbq hz (hgb (x - z)))
  have hjq (t) (ht : t ∈ I) : ∀ᵐ z ∂ν, ‖q t z (mid z)‖ ≤ A z * J (mid z) :=
    hj.mono fun z hz ↦ (hz t ht (mid z)).1
  refine hasDerivAt_weylFourierOp (s := I) (Icc_mem_nhds (by linarith) (by linarith)) x
    (hj.mono fun z hz t ht ↦ (hz t ht (mid z)).2.2) (.of_forall fun z t _ ↦ hd t (x - z))
    (.of_forall fun t ↦ ((hqm t).comp hmid |>.mul ((hvm t).comp hin)).aestronglyMeasurable)
    (hi (hqm a) (hvm a) (hjq a ha) (hV a))
    (((hqtm.comp hmid).mul ((hvm a).comp hin)).add
      (((hqm a).comp hmid).mul ((hvtm a).comp hin))).aestronglyMeasurable
    ?_ ((hA.const_mul (J x * B)).add (hA.const_mul (J x * M)))
    (hi (hqm a) (hvtm a) (hjq a ha) (hVt a ha))
  filter_upwards [hj] with z hz t ht
  exact (norm_add_le _ _).trans (add_le_add (hbq (hz t ht (mid z)).2.1 (hV t _))
    (hbq (hz t ht (mid z)).1 (hVt t ht _)))

private theorem exists_jointSchwartz_physicalAngularProfile
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ U : 𝓢(ℝ × Space, ℂ), ∀ t x, U (t, x) = physicalCarrierAngularProfile u (t, x) := by
  let e : (ℝ × Space) ≃L[ℝ] ScalarCoordinates 3 := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
  have hs := hu.comp e.contDiff
  have hsc : HasCompactSupport (u ∘ e) := hc.comp_homeomorph e.toHomeomorph
  refine ⟨(Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) : ℂ) •
    highCrossRadianFourierTest hsc hs, fun t x ↦ ?_⟩
  rw [smul_apply, high_cross_radian_fourier_test_apply]
  rw [physicalCarrierAngularProfile, adjointAngularProfile, Pi.smul_apply, Function.comp_apply,
    Complex.real_smul]
  rfl

private theorem compactPhysicalAngularFourierSlice_eq_positiveProfile
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (t : ℝ) (x : Space) :
    compactPhysicalAngularFourierSlice hu hc t x = physicalCarrierAngularProfile u (t, x) := by
  rw [compactPhysicalAngularFourierSlice_apply, physicalCarrierAngularProfile,
    adjointAngularProfile, Pi.smul_apply, Function.comp_apply, Complex.real_smul]
  rfl

private theorem hasDerivAt_weighted_positiveAngularProfile
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {χ H : ℝ → ℝ} {C : ℝ} (hχ : ContDiff ℝ 1 χ) (hH : ContDiff ℝ 1 H)
    (hχb : ∀ s, ‖χ s‖ ≤ 1) (hχd : ∀ s, ‖deriv χ s‖ ≤ C) (k : ℕ) :
    let V := fun t x ↦ J x ^ k • (carrierP χ (H t) x • physicalCarrierAngularProfile u (t, x))
    let Vt := fun t x ↦ J x ^ k •
      (carrierP χ (H t) x • physicalCarrierAngularProfile (scalarTimeDeriv u) (t, x) +
        (deriv χ (H t * J x) * (deriv H t * J x)) • physicalCarrierAngularProfile u (t, x))
    ∃ V₂ Vt₂ : ℝ → L²,
      (∀ t, V₂ t =ᵐ[volume] V t) ∧ (∀ t, Vt₂ t =ᵐ[volume] Vt t) ∧
      ∀ t, HasDerivAt V₂ (Vt₂ t) t := by
  obtain ⟨U, hU⟩ := exists_jointSchwartz_physicalAngularProfile hu hc
  have hUt (t x) : highCrossSchwartzTimeDerivative U (t, x) =
      physicalCarrierAngularProfile (scalarTimeDeriv u) (t, x) := by
    have h := hasDerivAt_high_cross_schwartz_slice U t x
    simp only [hU] at h
    have hp := hasDerivAt_compactPhysicalAngularFourierSlice hu hc t x
    simp only [compactPhysicalAngularFourierSlice_eq_positiveProfile] at hp
    exact h.unique hp
  obtain ⟨hV, hVt, hd⟩ := hasDerivAt_weighted_highCutoff_jointSchwartz U hχ hH hχb hχd k
  exact ⟨fun t ↦ (hV t).toLp _, fun t ↦ (hVt t).toLp _,
    fun t ↦ by simpa only [hU] using (hV t).coeFn_toLp,
    fun t ↦ by simpa only [hU, hUt] using (hVt t).coeFn_toLp, hd⟩

/-- The positive-frequency displacement and physical velocity have strong
time derivatives and their derivatives lie in the same weighted Fourier
domain. The velocity is the symmetrized physical transport of the displacement. -/
theorem hasDerivAt_positiveFrequencyState_of_shift_jets
    {ν : Measure Space} [SFinite ν] {χ H : ℝ → ℝ} {C : ℝ}
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} {w : ScalarCoordinates 3 → ℂ}
    {q qt qtt : ℝ → Space → Space → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hH : ContDiff ℝ 1 H)
    (hχb : ∀ s, ‖χ s‖ ≤ 1) (hχd : ∀ s, ‖deriv χ s‖ ≤ C)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hqm : ∀ t, Measurable (Function.uncurry (q t)))
    (hqtm : ∀ t, Measurable (Function.uncurry (qt t)))
    (hjet : ∀ a, ∃ r > 0, ∃ A : Space → ℝ,
      Integrable (fun z ↦ A z * (2 * J z) ^ (2 : ℕ)) ν ∧
      ∀ᵐ z ∂ν, ∀ t ∈ Metric.ball a r, ∀ ξ,
        ‖q t z ξ‖ ≤ A z * J ξ ∧ ‖qt t z ξ‖ ≤ A z * J ξ ∧
        ‖qtt t z ξ‖ ≤ A z * J ξ ∧
        HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t ∧
        HasDerivAt (fun s ↦ qt s z ξ) (qtt t z ξ) t) :
    let v := scalarTransport B w
    let U := fun (u : ScalarCoordinates 3 → ℂ) t x ↦
      carrierP χ (H t) x • physicalCarrierAngularProfile u (t, x)
    let Ut := fun (u : ScalarCoordinates 3 → ℂ) t x ↦
      U (scalarTimeDeriv u) t x +
        (deriv χ (H t * J x) * (deriv H t * J x)) • physicalCarrierAngularProfile u (t, x)
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (H t)
      (fun x ↦ physicalCarrierAngularProfile w (t, x))
      (fun x ↦ physicalCarrierAngularProfile v (t, x))
    ∃ (Z₁ Z₂ Z₁t Z₂t : ℝ → L²),
      (∀ t, Z₁ t =ᵐ[volume] (Z t).1) ∧ (∀ t, Z₂ t =ᵐ[volume] (Z t).2) ∧
      (∀ t, Z₁t t =ᵐ[volume] fun x ↦
        weylFourierOp ν (qt t) (U w t) x + weylFourierOp ν (q t) (Ut w t) x) ∧
      (∀ t, Z₂t t =ᵐ[volume] Ut v t) ∧
      (∀ t, Z₁ t ∈ lowWeylFourierDomain ∧ Z₂ t ∈ lowWeylFourierDomain ∧
        Z₁t t ∈ lowWeylFourierDomain ∧ Z₂t t ∈ lowWeylFourierDomain) ∧
      (∀ t, HasDerivAt Z₁ (Z₁t t) t ∧ HasDerivAt Z₂ (Z₂t t) t) := by
  intro v U Ut Z
  have hv := isTest_transport hB ⟨hw, hc⟩
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  obtain ⟨S, hS⟩ := exists_jointSchwartz_physicalAngularProfile hw hc
  obtain ⟨St, hSt⟩ := exists_jointSchwartz_physicalAngularProfile (u := scalarTimeDeriv w)
    ((hw.fderiv_right (by simp)).clm_apply contDiff_const) (hc.fderiv_apply ℝ (1, 0))
  have hm (t : ℝ) : Measurable (U w t) ∧ Measurable (Ut w t) := by
    have harg : Continuous (fun x : Space ↦ H t * J x) := hJ.const_mul _
    have hs : Continuous (fun x ↦ physicalCarrierAngularProfile w (t, x)) := by
      simpa only [Function.comp_def, id_eq, hS] using
        S.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
    have hst : Continuous (fun x ↦ physicalCarrierAngularProfile (scalarTimeDeriv w) (t, x)) := by
      simpa only [Function.comp_def, id_eq, hSt] using
        St.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
    exact ⟨((hχ.continuous.comp harg).smul hs).measurable,
      (((hχ.continuous.comp harg).smul hst).add
        ((((hχ.continuous_deriv le_rfl).comp harg).mul (hJ.const_mul _)).smul hs)).measurable⟩
  have hfirst (k : ℕ) (hk : k ≤ 1) :
      ∃ L Lt : ℝ → L²,
        (∀ t, L t =ᵐ[volume] fun x ↦ J x ^ k • (Z t).1 x) ∧
        (∀ t, Lt t =ᵐ[volume] fun x ↦ J x ^ k •
          (weylFourierOp ν (qt t) (U w t) x + weylFourierOp ν (q t) (Ut w t) x)) ∧
        ∀ t, HasDerivAt L (Lt t) t := by
    obtain ⟨V, Vt, hV, hVt, hd⟩ :=
      hasDerivAt_weighted_positiveAngularProfile hw hc hχ hH hχb hχd (k + 1)
    refine hasDerivAt_weighted_weylFourierOp (qtt := qtt) k 1 hqm hqtm
      (fun t ↦ (hm t).1) (fun t ↦ (hm t).2) ?_ hV hVt hd
    intro a
    obtain ⟨r, hr, A, hA, hj⟩ := hjet a
    refine ⟨r, hr, A, ?_, by simpa only [pow_one] using hj⟩
    have hweight := (hJ.const_mul (2 : ℝ)).pow 2
    have hAm : AEStronglyMeasurable A ν := by
      have he (z : Space) : (2 * J z) ^ (2 : ℕ) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (by norm_num) (japaneseBracket_pos z).ne')
      have h := hA.aestronglyMeasurable.mul (hweight.measurable.inv).aestronglyMeasurable
      have heq : (fun z ↦ A z * (2 * J z) ^ (2 : ℕ)) * (((fun z ↦ 2 * J z) ^ (2 : ℕ))⁻¹) =
          A := by
        funext z
        change A z * (2 * J z) ^ (2 : ℕ) * ((2 * J z) ^ (2 : ℕ))⁻¹ = A z
        rw [mul_assoc, mul_inv_cancel₀ (he z), mul_one]
      exact heq ▸ h
    apply hA.mono' (hAm.mul ((hJ.const_mul (2 : ℝ)).pow (k + 1)).aestronglyMeasurable)
    filter_upwards [hj] with z hz
    have hz₀ := (hz a (Metric.mem_ball_self hr) 0).1
    have hAz := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz₀) (japaneseBracket_pos _)
    have hj₀ : 0 ≤ 2 * J z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
    change ‖A z * (2 * J z) ^ (k + 1)‖ ≤ A z * (2 * J z) ^ (2 : ℕ)
    rw [Real.norm_of_nonneg (mul_nonneg hAz (pow_nonneg hj₀ _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [one_le_japaneseBracket z]) (by omega)) hAz
  obtain ⟨L, Lt, hL, hLt, hdL⟩ := hfirst 0 (by decide)
  obtain ⟨Lw, Ltw, hLw, hLtw, _⟩ := hfirst 1 (by decide)
  obtain ⟨V, Vt, hV, hVt, hdV⟩ :=
    hasDerivAt_weighted_positiveAngularProfile hv.1 hv.2 hχ hH hχb hχd 0
  obtain ⟨Vw, Vtw, hVw, hVtw, _⟩ :=
    hasDerivAt_weighted_positiveAngularProfile hv.1 hv.2 hχ hH hχb hχd 1
  simp only [pow_zero, one_smul] at hL hLt hV hVt
  simp only [pow_one] at hLw hLtw hVw hVtw
  exact ⟨L, V, Lt, Vt, hL, hV, hLt, hVt, fun t ↦
    ⟨mem_lowWeylFourierDomain_of_weighted_rep (hL t) (hLw t),
      mem_lowWeylFourierDomain_of_weighted_rep (hV t) (hVw t),
      mem_lowWeylFourierDomain_of_weighted_rep (hLt t) (hLtw t),
      mem_lowWeylFourierDomain_of_weighted_rep (hVt t) (hVtw t)⟩,
    fun t ↦ ⟨hdL t, hdV t⟩⟩


/-- In a frozen phase, the retained physical drift on a current test is the
torus Hamilton bracket of the drift Hamiltonian and the scalar test. -/
theorem logBandDriftHamilton_current_eq_torusRayBracket
    {m Q : TorusRayPhase Space → ℝ} {phase : TorusPhase} {y z : Space}
    (B : Fin 3 → Space → ℝ)
    (hm : DifferentiableAt ℝ m (phase, y, z)) (hQ : DifferentiableAt ℝ Q (phase, y, z))
    (hB : ∀ x ζ, m (phase, x, ζ) = ∑ j, B j x * ζ j) :
    logBandDriftHamilton B (fun x ζ ↦ Q (phase, x, ζ) • hillCurrentMatrix) y z =
      torusRayBracket m Q (phase, y, z) • hillCurrentMatrix := by
  let f := fun x : Space × Space ↦ m (phase, x)
  let q := fun x : Space × Space ↦ Q (phase, x)
  have hfreeze := hasFDerivAt_prodMk_right (𝕜 := ℝ) phase (y, z)
  have hf : DifferentiableAt ℝ f (y, z) := (hm.hasFDerivAt.comp (y, z) hfreeze).differentiableAt
  have hq : DifferentiableAt ℝ q (y, z) := (hQ.hasFDerivAt.comp (y, z) hfreeze).differentiableAt
  have hc (g : Space × Space → ℝ) (hg : DifferentiableAt ℝ g (y, z)) (v : Space × Space) :
      fderiv ℝ (fun p ↦ (g p : ℂ)) (y, z) v = (fderiv ℝ g (y, z) v : ℂ) := by
    exact congrArg (fun L : Space × Space →L[ℝ] ℂ ↦ L v)
      (Complex.ofRealCLM.hasFDerivAt.comp (y, z) hg.hasFDerivAt).fderiv
  have hf' : Function.uncurry (logBandDriftHamiltonian B) = fun p ↦ (f p : ℂ) := by
    funext p
    exact congrArg Complex.ofReal (hB p.1 p.2).symm
  ext i j
  let c := hillCurrentMatrix i j
  have hq' : Function.uncurry (fun x ζ ↦ (Q (phase, x, ζ) • hillCurrentMatrix) i j) =
      fun p ↦ c * (q p : ℂ) := by
    funext p
    simp only [Function.uncurry, Matrix.smul_apply, Complex.real_smul, q, c, mul_comm]
  have hd (v : Space × Space) :
      fderiv ℝ (fun p ↦ c * (q p : ℂ)) (y, z) v = c * (fderiv ℝ q (y, z) v : ℂ) := by
    have hqc : DifferentiableAt ℝ (fun p ↦ (q p : ℂ)) (y, z) :=
      Complex.ofRealCLM.differentiableAt.comp (y, z) hq
    rw [fderiv_const_mul hqc]
    simp only [smul_apply, smul_eq_mul, hc q hq]
  change narrowWindowScalarOrderedBracket (logBandDriftHamiltonian B)
    (fun x ζ ↦ (Q (phase, x, ζ) • hillCurrentMatrix) i j) y z =
      (torusRayBracket m Q (phase, y, z) • hillCurrentMatrix) i j
  simp only [narrowWindowScalarOrderedBracket, narrowWindowCovectorJet,
    narrowWindowSpatialJet, hf', hq', hd, hc f hf]
  rw [Matrix.smul_apply, Complex.real_smul]
  rw [← torus_ray_bracket_eq_frozen_basis_sum hm hQ]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [c, f, q]
  ring

/-- The retained symbol combines the differentiated test, the physical
drift bracket, the lower Hill rate and the first divided Hill bracket. -/
theorem finite_annulus_retained_symbol_eq
    {m k Q : TorusRayPhase Space → ℝ} {phase : ℝ → TorusPhase} {speed : ℝ × ℝ}
    {c h δ a V : ℝ} {y ξ : Space} (B : Fin 3 → Space → ℝ)
    (hphase : HasDerivAt phase (torusAngularVelocity speed (phase a)) a)
    (hm : DifferentiableAt ℝ m (phase a, y, carrierScale h δ a • ξ))
    (hQ : DifferentiableAt ℝ Q (phase a, y, carrierScale h δ a • ξ))
    (hB : ∀ x ζ, m (phase a, x, ζ) = ∑ j, B j x * ζ j) :
    let z := carrierScale h δ a • ξ
    let p := (phase a, y, z)
    let r := (torusRayTimeDeriv k speed p + torusRayBracket m k p) / k p
    (deriv (fun t ↦ Q (phase t, y, carrierScale h δ t • ξ)) a) • hillCurrentMatrix +
        logBandDriftHamilton B (fun x ζ ↦ Q (phase a, x, ζ) • hillCurrentMatrix) y z +
        ((r - 2 * c) * Q p) • hillCurrentMatrix -
        torusRayBracket k Q p • hillCurrentFrequencySymbol (k p) V =
      (torusRaySlowDeriv m Q speed δ p + (r - 2 * c) * Q p) • hillCurrentMatrix -
        torusRayBracket k Q p • hillCurrentFrequencySymbol (k p) V := by
  intro z p r
  rw [logBandDriftHamilton_current_eq_torusRayBracket B hm hQ hB, ← add_smul,
    deriv_finite_annulus_test_add_bracket hphase hQ, ← add_smul]


/-- Angular Fourier transport of a compact physical slice, with the actual
coefficient amplitude including its constant exterior component. -/
theorem weylFourierDrift_positiveAngularProfile_eq
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → ScalarCoordinates 3 → ℝ}
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hb₁ : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hbc : ∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a))
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (a : ℝ) (x : Space) :
    let B := fun i y ↦ b₀ i y.1 + b₁ i y
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁)
    let d := fun t z ξ ↦ -Complex.I * q t (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm ξ)
    weylFourierDrift (Measure.map adjointAngularFrequency adjointTransportShiftMeasure)
      d (fun t ξ ↦ physicalCarrierAngularProfile u (t, ξ)) a x =
        physicalCarrierAngularProfile (scalarTransport B u) (a, x) := by
  intro B q d
  obtain ⟨ξ, rfl⟩ := adjointAngularFrequency.surjective x
  have he := weylFourierDrift_physicalCarrierAngularProfile_low
    (χ := fun _ ↦ 1) (h := 1) (δ := 0) (differentiable_const 1) hu huc
    adjointTransportShiftMeasure q a ξ
  have hD := congrFun (scalarSpatialFourier_scalarTransport_eq_weyl hb₀ hb₁ hbc hu huc) (a, ξ)
  simp only [carrierP, one_smul] at he
  rw [he]
  rw [physicalCarrierAngularProfile, Pi.smul_apply, adjointAngularProfile, Function.comp_apply]
  change _ = Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) •
    scalarSpatialFourier (scalarTransport B u) (adjointAngularCoordinates.symm
      (adjointAngularCoordinates (a, ξ)))
  rw [MeasurableEquiv.symm_apply_apply]
  have hconst : adjointLowFourier (fun _ ↦ 1) (carrierScale 1 0) u = scalarSpatialFourier u := by
    funext z
    simp only [adjointLowFourier, one_smul]
  have ht : adjointLowFourierTime (fun _ ↦ 1) 1 0 u (a, ξ) =
      scalarSpatialFourier (scalarTimeDeriv u) (a, ξ) := by
    simp [adjointLowFourierTime, adjointLowFourier]
  rw [hconst, ht, hD]
  rfl

/-- Expansion of the actual scalar residual before any Fourier projection.
The shifted velocity produces both the damping term and the scalar
`c^2` term. -/
theorem scalarShiftedOperator_eq_unshifted_velocity
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} {g : Fin 3 → Fin 3 → ScalarCoordinates 3 → ℝ}
    {V : ScalarCoordinates 3 → ℝ} {c : ℝ} {w : ScalarCoordinates 3 → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    let v := scalarTransport B w
    scalarShiftedOperator B g V c w =
      scalarTransport B v + (2 * c) • v + scalarDivergenceOperator g w +
        (fun x ↦ (V x + c ^ 2) • w x) := by
  intro v
  have hv := (isTest_transport hB ⟨hw, hc⟩).1
  funext x
  have ha := scalarTransport_add_at (B := B) (u := v) (v := c • w) (x := x)
    (fun i ↦ (hB i).differentiable (by simp) x) (hv.differentiable (by simp) x)
    ((hw.const_smul c).differentiable (by simp) x)
  change scalarTransport B (v + c • w) x = _ at ha
  change (scalarTransport B (v + c • w) + c • (v + c • w) +
    scalarDivergenceOperator g w + V • w) x = _
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, ha, scalarTransport_smul_const]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', smul_add, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  dsimp only [v]
  ring


/-- The projected velocity has the actual scalar residual as forcing, with
the moving cutoff commutator kept in its exact midpoint form. -/
theorem weylFourierDrift_positive_velocity_eq_projected_residual
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → ScalarCoordinates 3 → ℝ}
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hb₁ : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hbc : ∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a))
    {g : Fin 3 → Fin 3 → ScalarCoordinates 3 → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    {V : ScalarCoordinates 3 → ℝ} (hV : Continuous V)
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (c h δ a : ℝ) (x : Space) :
    let B := fun i y ↦ b₀ i y.1 + b₁ i y
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁)
    let d := fun t z ξ ↦ -Complex.I * q t (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm ξ)
    let μ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    let H := carrierScale h δ
    let v := scalarTransport B w
    let p := fun t ξ ↦ physicalCarrierAngularProfile v (t, ξ)
    let Z₂ := fun t ξ ↦ carrierP χ (H t) ξ • p t ξ
    let f := scalarShiftedOperator B g V c w
    let L := scalarDivergenceOperator g w + (fun y ↦ (V y + c ^ 2) • w y)
    Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * p a (x - z)) μ →
    Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * Z₂ a (x - z)) μ →
    weylFourierDrift μ d Z₂ a x =
      carrierP χ (H a) x • physicalCarrierAngularProfile f (a, x) -
        (2 * c) • Z₂ a x - carrierP χ (H a) x • physicalCarrierAngularProfile L (a, x) +
        (deriv (fun t ↦ carrierP χ (H t) x) a • p a x +
          Complex.I * lowCarrierCommutator μ (H a) χ (d a) (p a) x) := by
  intro B q d μ H v p Z₂ f L h₀ h₁
  have hb i : ContDiff ℝ ∞ (B i) := ((hb₀ i).comp contDiff_fst).add (hb₁ i)
  have hv : IsTest v := isTest_transport hb ⟨hw, hc⟩
  have hdv : IsTest (scalarTransport B v) := isTest_transport hb hv
  have hm := isTest_divergence hg (show IsTest w from ⟨hw, hc⟩)
  have hpot : Continuous (fun y ↦ (V y + c ^ 2) • w y) :=
    (hV.add continuous_const).smul hw.continuous
  have hpotc : HasCompactSupport (fun y ↦ (V y + c ^ 2) • w y) :=
    hc.smul_left (f := fun y ↦ V y + c ^ 2)
  have hL : Continuous L ∧ HasCompactSupport L :=
    ⟨hm.1.continuous.add hpot, hm.2.add hpotc⟩
  have hf : f = scalarTransport B v + (2 * c) • v + L := by
    change scalarShiftedOperator B g V c w = _
    rw [scalarShiftedOperator_eq_unshifted_velocity hb hw hc]
    exact add_assoc _ _ _
  have hF : scalarSpatialFourier f =
      scalarSpatialFourier (scalarTransport B v) + (2 * c) • scalarSpatialFourier v +
        scalarSpatialFourier L := by
    have hs := spatial_fourier_time_smul (fun _ ↦ 2 * c) v
    change scalarSpatialFourier ((2 * c) • v) = (2 * c) • scalarSpatialFourier v at hs
    rw [hf, spatial_fourier_add
      (hdv.1.continuous.add (hv.1.continuous.const_smul _)) (hdv.2.add hv.2.smul_left) hL.1 hL.2,
      spatial_fourier_add hdv.1.continuous hdv.2
        (hv.1.continuous.const_smul _) hv.2.smul_left, hs]
  have hfp : physicalCarrierAngularProfile f (a, x) =
      physicalCarrierAngularProfile (scalarTransport B v) (a, x) +
        (2 * c) • p a x + physicalCarrierAngularProfile L (a, x) := by
    simp only [physicalCarrierAngularProfile, p, adjointAngularProfile, Pi.smul_apply,
      Function.comp_apply, hF, Pi.add_apply, smul_add, smul_comm _ (2 * c)]
  have hcut := weylFourierDrift_physical_carrier_cutoff_commutator
    (σ := μ) (d := d) (h := h) (δ := δ) (a := a) (x := x) hχ hv.1 hv.2 h₀ h₁
  change weylFourierDrift μ d Z₂ a x - carrierP χ (H a) x • weylFourierDrift μ d p a x =
    _ at hcut
  rw [show weylFourierDrift μ d p a x = physicalCarrierAngularProfile (scalarTransport B v) (a, x)
    from weylFourierDrift_positiveAngularProfile_eq hb₀ hb₁ hbc hv.1 hv.2 a x] at hcut
  rw [sub_eq_iff_eq_add] at hcut
  rw [hcut, hfp]
  simp only [Z₂, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring


/-- The upper physical row obeys the dispersion equation with the exact
metric-logarithmic term and the cutoff and ordered-product remainders.
The midpoint time derivative is justified by the local amplitude jets. -/
theorem ae_positiveFrequencyState_physical_displacement_drift
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → ScalarCoordinates 3 → ℝ}
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hb₁ : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hbc : ∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a))
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {χ : ℝ → ℝ} {h δ l b a C R : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hz : ∀ t, t ≤ l → χ t = 0) (ho : ∀ t, b ≤ t → χ t = 1)
    (hχd : ∀ s, ‖deriv χ s‖ ≤ C)
    {ρ ν : Measure Space} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {q qt : ℝ → Space → Space → ℂ} {r : Space → Space → ℂ}
    {A : Space → ℝ} (hR : 0 < R)
    (hA : Integrable (fun z ↦ A z * (2 * J z)) ν)
    (hqm : ∀ t, Measurable (Function.uncurry (q t)))
    (hqtm : Measurable (Function.uncurry (qt a)))
    (hjet : ∀ᵐ z ∂ν, ∀ t ∈ Icc (a - R) (a + R), ∀ ξ,
      ‖q t z ξ‖ ≤ A z * J ξ ∧ ‖qt t z ξ‖ ≤ A z * J ξ ∧
      HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t)
    (hρ : Integrable (weylPairMoment 0 0) ρ) (hν : Integrable (weylPairMoment 0 0) ν)
    (hr : WeylAmplitudeBounds r 0) (hq : WeylAmplitudeBounds (q a) 1)
    {Ct : ℝ} (hqt : ∀ z x, ‖qt a z x‖ ≤ Ct * J x) :
    let B := fun i y ↦ b₀ i y.1 + b₁ i y
    let d₀ := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁)
    let d := fun t z ξ ↦ -Complex.I * d₀ t (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm ξ)
    let μ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    let H := carrierScale h δ
    let u := fun t ξ ↦ physicalCarrierAngularProfile w (t, ξ)
    let v := fun t ξ ↦ physicalCarrierAngularProfile (scalarTransport B w) (t, ξ)
    let u₁ := fun t ξ ↦ carrierP χ (H t) ξ • u t ξ
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (H t) (u t) (v t)
    IsFiniteMeasure μ → Integrable (weylPairMoment 0 0) μ →
    WeylAmplitudeBounds (d a) 1 →
    (∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν (d a) (q a) (qt a) y η) →
    (∀ η y, weylShiftSymbol ν (q a) y η ≠ 0) →
    weylFourierDrift μ d (fun t ↦ (Z t).1) a =ᵐ[volume]
      weylFourierOp ν (q a) (Z a).2 + weylFourierOp ρ r (Z a).1 +
        (weylFourierOp ν (q a) (positiveCutoffDrift μ (H a) δ χ (d a) (u a)) +
          metricDriftFactorRemainder μ ρ ν (d a) r (q a) (u₁ a)) := by
  intro B d₀ d μ H u v u₁ Z hμfin hμ hd hrRec hq₀
  let : IsFiniteMeasure μ := hμfin
  obtain ⟨U, hU⟩ := exists_jointSchwartz_physicalAngularProfile hw hc
  have hH : ContDiff ℝ 1 H := contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hχnorm (s : ℝ) : ‖χ s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχb s).1]
    exact (hχb s).2
  have ht (x : Space) : HasDerivAt (fun t ↦ weylFourierOp ν (q t) (u₁ t) x)
      (weylFourierOp ν (qt a) (u₁ a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ u₁ t ξ) a) x) a := by
    simpa only [hU, u₁, u] using hasDerivAt_highCutoff_weylFourierOp U hχ₁ hH hχnorm hχd
      hR hA hqm hqtm hjet x
  have hv (t : ℝ) : weylFourierDrift μ d u t = v t := by
    funext ξ
    exact weylFourierDrift_positiveAngularProfile_eq hb₀ hb₁ hbc hw hc t ξ
  dsimp only [u] at hv
  have he := ae_positiveFrequencyState_displacement_drift_of_compact_test
    (h := h) (δ := δ) (a := a) hχ hχb hz ho hw hc hd hr hq hμ hρ hν ?_
    hrRec hq₀ hqtm hqt
  · simpa only [compactPhysicalAngularFourierSlice_eq_positiveProfile, hv, Z, H, u, u₁,
      Complex.real_smul] using he
  · simpa only [compactPhysicalAngularFourierSlice_eq_positiveProfile, u₁, u, H,
      Complex.real_smul] using ht


section PhysicalTimeDomain

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)

/-- Density of the pushforward of three-dimensional volume under the
angular Fourier dilation. -/
@[expose] noncomputable def angularFourierJacobian : ℝ := ((2 * Real.pi) ^ (3 : ℕ))⁻¹

private theorem map_angularFrequency_volume :
    Measure.map (adjointAngularFrequency (n := 3)) (volume : Measure Space) =
      ENNReal.ofReal angularFourierJacobian • volume := by
  change Measure.map ((2 * Real.pi : ℝ) • ·) (volume : Measure Space) = _
  rw [Measure.map_addHaar_smul volume Real.two_pi_pos.ne', finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos Real.two_pi_pos _))]
  rfl

/-- Undo the unitary angular dilation on Fourier data before applying the
ordinary inverse Fourier transform. This map transports strong time derivatives
to the physical space on which the annular Weyl tests act. -/
noncomputable def physicalOfAngularFourier : L² →L[ℝ] L² := by
  let s := ENNReal.ofReal angularFourierJacobian
  let S₁ : L² →L[ℝ] Lp ℂ 2 (s • (volume : Measure Space)) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top le_rfl
  let hm : MeasurePreserving (adjointAngularFrequency (n := 3))
      (volume : Measure Space) (s • volume) :=
    ⟨adjointAngularFrequency.measurable, map_angularFrequency_volume⟩
  let S₂ := (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℂ) (p := 2)
    adjointAngularFrequency hm).toContinuousLinearMap
  let F : L² ≃ₗᵢ[ℂ] L² := Lp.fourierTransformₗᵢ Space ℂ
  exact (F.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    ((Real.sqrt angularFourierJacobian)⁻¹ • S₂.comp S₁)

/-- The ordinary Fourier representative is the angular representative
evaluated at the dilated covector, divided by the unitary normalization. -/
theorem fourier_physicalOfAngularFourier_ae (z : L²) :
    (𝓕 (physicalOfAngularFourier z) : L²) =ᵐ[volume] fun ξ ↦
      (Real.sqrt angularFourierJacobian)⁻¹ • z (adjointAngularFrequency ξ) := by
  let s := ENNReal.ofReal angularFourierJacobian
  let S₁ : L² →L[ℝ] Lp ℂ 2 (s • (volume : Measure Space)) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top le_rfl
  let hm : MeasurePreserving (adjointAngularFrequency (n := 3))
      (volume : Measure Space) (s • volume) :=
    ⟨adjointAngularFrequency.measurable, map_angularFrequency_volume⟩
  let S₂ := Lp.compMeasurePreserving adjointAngularFrequency hm (S₁ z)
  let F : L² ≃ₗᵢ[ℂ] L² := Lp.fourierTransformₗᵢ Space ℂ
  change F (F.symm ((Real.sqrt angularFourierJacobian)⁻¹ • S₂)) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  filter_upwards [Lp.coeFn_smul (Real.sqrt angularFourierJacobian)⁻¹ S₂,
    Lp.coeFn_compMeasurePreserving (S₁ z) hm,
    hm.quasiMeasurePreserving.ae (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top le_rfl z)]
    with ξ h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Function.comp_apply, h₃]

/-- Polynomial Fourier-domain membership is preserved by undoing the fixed
angular dilation. -/
theorem fourier_physicalOfAngularFourier_mem_domain {z : L²} (hz : z ∈ lowWeylFourierDomain) :
    (𝓕 (physicalOfAngularFourier z) : L²) ∈ lowWeylFourierDomain := by
  have hm : MeasurePreserving (adjointAngularFrequency (n := 3))
      (volume : Measure Space) (ENNReal.ofReal angularFourierJacobian • volume) :=
    ⟨adjointAngularFrequency.measurable, map_angularFrequency_volume⟩
  have hw := ((mem_lowWeylFourierDomain_iff.mp hz).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hm
  have ha := hw.const_smul (Real.sqrt angularFourierJacobian)⁻¹
  apply mem_lowWeylFourierDomain_iff.mpr
  refine ha.mono (lipschitzWith_japaneseBracket.continuous.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [fourier_physicalOfAngularFourier_ae z] with ξ hξ
  change ‖J ξ • (𝓕 (physicalOfAngularFourier z) : L²) ξ‖ ≤
    ‖(Real.sqrt angularFourierJacobian)⁻¹ •
      (J (adjointAngularFrequency ξ) • z (adjointAngularFrequency ξ))‖
  rw [hξ, smul_comm (J ξ)]
  simp only [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_of_nonneg (japaneseBracket_pos _).le,
    Real.norm_of_nonneg (japaneseBracket_pos _).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [japaneseBracket_adjointAngularFrequency, japaneseBracket, scalarBracketFrequency]
  apply Real.sqrt_le_sqrt
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hπ₂ : 1 ≤ (2 * Real.pi) ^ (2 : ℕ) := one_le_pow₀ hπ
  exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hπ₂)

/-- Transfer two angular Fourier row curves and their strong time derivatives
to one physical Hilbert-space curve on the common annular Fourier domain. -/
theorem hasDerivAt_physical_pair_of_angularFourier
    {U Ut : Fin 2 → ℝ → L²}
    (hU : ∀ i t, U i t ∈ lowWeylFourierDomain)
    (hUt : ∀ i t, Ut i t ∈ lowWeylFourierDomain)
    (hd : ∀ i t, HasDerivAt (U i) (Ut i t) t) :
    let Z := fun t ↦ (WithLp.toLp 2 (fun i ↦ physicalOfAngularFourier (U i t)) : PairL²)
    let Zt := fun t ↦ (WithLp.toLp 2 (fun i ↦ physicalOfAngularFourier (Ut i t)) : PairL²)
    (∀ t, Z t ∈ logBandFourierDomain ∧ Zt t ∈ logBandFourierDomain) ∧
    (∀ t, HasDerivAt Z (Zt t) t) ∧
    ∀ t i, (𝓕 (Z t i) : L²) =ᵐ[volume] fun ξ ↦
      (Real.sqrt angularFourierJacobian)⁻¹ • U i t (adjointAngularFrequency ξ) := by
  intro Z Zt
  refine ⟨fun t ↦ ⟨fun i ↦ fourier_physicalOfAngularFourier_mem_domain (hU i t),
    fun i ↦ fourier_physicalOfAngularFourier_mem_domain (hUt i t)⟩, ?_,
    fun t i ↦ fourier_physicalOfAngularFourier_ae (U i t)⟩
  intro t
  have hpi := hasDerivAt_pi.mpr (fun i ↦
    physicalOfAngularFourier.hasFDerivAt.comp_hasDerivAt t (hd i t))
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

/-- Assemble the matrix of order-one midpoint operators on the physical
Fourier domain. Each scalar entry is applied on its weighted domain
before the two output rows are transformed back to physical space. -/
theorem exists_annular_physical_weyl_generator
    {ν : Measure Space} [SFinite ν]
    {q : Fin 2 → Fin 2 → Space → Space → ℂ} {A : Fin 2 → Fin 2 → Space → ℝ}
    (hq : ∀ i j, Measurable (Function.uncurry (q i j)))
    (hA : ∀ i j, ∀ᵐ z ∂ν, ∀ ξ, ‖q i j z ξ‖ ≤ A i j z * J ξ)
    (hM : ∀ i j, Integrable (fun z ↦ A i j z * (2 * J z)) ν) :
    ∃ G : logBandFourierDomain →ₗ[ℂ] PairL², ∀ u i,
      (𝓕 ((G u) i) : L²) =ᵐ[volume] fun x ↦
        ∑ j, weylFourierOp ν (q i j) (𝓕 ((u : PairL²) j) : L²) x := by
  let F : L² ≃ₗᵢ[ℂ] L² := Lp.fourierTransformₗᵢ Space ℂ
  let P₀ (j : Fin 2) : logBandFourierDomain →ₗ[ℂ] L² :=
    F.toLinearEquiv.toLinearMap.comp ((PiLp.proj 2 _ j).toLinearMap.comp
      logBandFourierDomain.subtype)
  have hP₀ (j : Fin 2) (u : logBandFourierDomain) : P₀ j u ∈ lowWeylFourierDomain := by
    change (𝓕 ((u : PairL²) j) : L²) ∈ lowWeylFourierDomain
    exact u.property j
  let P (j : Fin 2) : logBandFourierDomain →ₗ[ℂ] lowWeylFourierDomain :=
    (P₀ j).codRestrict lowWeylFourierDomain (hP₀ j)
  let R (i j : Fin 2) : logBandFourierDomain →ₗ[ℂ] L² :=
    (lowWeylFourierGenerator (hq i j) (hA i j) (hM i j)).toFun.comp (P j)
  let G := (PiLp.continuousLinearEquiv 2 ℂ _).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.pi fun i ↦ F.symm.toLinearEquiv.toLinearMap.comp (R i 0 + R i 1))
  refine ⟨G, fun u i ↦ ?_⟩
  change F (F.symm (R i 0 u + R i 1 u)) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  filter_upwards [Lp.coeFn_add (R i 0 u) (R i 1 u),
    lowWeylFourierGenerator_apply_ae (hq i 0) (hA i 0) (hM i 0) (P 0 u),
    lowWeylFourierGenerator_apply_ae (hq i 1) (hA i 1) (hM i 1) (P 1 u)] with x hx h₀ h₁
  rw [hx, Pi.add_apply, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) h₀ h₁

/-- The four retained operators quantize the torus current symbol on the
fixed annulus. The Hill contribution here is the symmetrized first ordered
product obtained after exact zeroth-order cancellation. -/
theorem represents_finite_annulus_retained_current
    {K : Set Space} (hK : IsCompact K) {y₀ : Space}
    {m k Q : TorusRayPhase Space → ℝ} {phase : ℝ → TorusPhase} {speed : ℝ × ℝ}
    {h δ a V c gap : ℝ} {χ : Space → ℝ} {S : Set Space}
    (hH : 0 < carrierScale h δ a) (hgap : 0 < gap)
    (hphase : HasDerivAt phase (torusAngularVelocity speed (phase a)) a)
    (hm : ∀ y z, DifferentiableAt ℝ m (phase a, y, z))
    (hk : ∀ y z, DifferentiableAt ℝ k (phase a, y, z))
    (hk₀ : ∀ y z, k (phase a, y, z) ≠ 0)
    (hQ : ∀ y z, DifferentiableAt ℝ Q (phase a, y, z))
    (hS : ∀ y z, Q (phase a, y, z) ≠ 0 → z ∈ S)
    (hsep : ∀ z ∈ S, ∀ w, χ w ≠ 1 → gap ≤ ‖z - w‖)
    (B : Fin 3 → Space → ℝ)
    (hB : ∀ y z, m (phase a, y, z) = ∑ j, B j y * z j)
    {D P₁ P₂ P₃ : PairL² →L[ℂ] PairL²} {J₀ J₁ J₂ J₃ : ℝ} :
    let H := carrierScale h δ a
    let s := fun y z ↦ Q (phase a, y, z) • hillCurrentMatrix
    let g := fun y z ↦ χ z • complexScaledHillGenerator (k (phase a, y, z)) V
    let f := fun y z ↦ (1 / (2 * Complex.I)) • narrowWindowOrderedBracket s g y z
    let r := fun x ↦ (torusRayTimeDeriv k speed x + torusRayBracket m k x) / k x
    let q₀ := fun y z ↦ deriv (fun t ↦ Q (phase t, y, carrierScale h δ t • (H⁻¹ • z))) a •
      hillCurrentMatrix
    let q₁ := fun y z ↦ (f y z)ᴴ + f y z
    let q₂ := logBandDriftHamilton B s
    let q₃ := fun y z ↦ ((r (phase a, y, z) - 2 * c) * Q (phase a, y, z)) • hillCurrentMatrix
    NarrowWindowSymbolJets K y₀ J₀ q₀ → NarrowWindowSymbolJets K y₀ J₁ q₁ →
    NarrowWindowSymbolJets K y₀ J₂ q₂ → NarrowWindowSymbolJets K y₀ J₃ q₃ →
    RepresentsNarrowWindowWeyl y₀ H q₀ D → RepresentsNarrowWindowWeyl y₀ H q₁ P₁ →
    RepresentsNarrowWindowWeyl y₀ H q₂ P₂ → RepresentsNarrowWindowWeyl y₀ H q₃ P₃ →
    RepresentsNarrowWindowWeyl y₀ H (fun y z ↦
      (torusRaySlowDeriv m Q speed δ (phase a, y, z) +
        (r (phase a, y, z) - 2 * c) * Q (phase a, y, z)) • hillCurrentMatrix -
      torusRayBracket k Q (phase a, y, z) • hillCurrentFrequencySymbol (k (phase a, y, z)) V)
      (D + P₁ + P₂ + P₃) := by
  intro H s g f r q₀ q₁ q₂ q₃ h₀ h₁ h₂ h₃ hD hP₁ hP₂ hP₃
  have h01 := hD.add hK h₀ h₁ hP₁
  have h012 := h01.add hK (h₀.add h₁) h₂ hP₂
  have hrep := h012.add hK ((h₀.add h₁).add h₂) h₃ hP₃
  convert hrep using 1
  funext y z
  have hz : H • (H⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
  have hr := finite_annulus_retained_symbol_eq (V := V) (k := k) (c := c)
    (h := h) (δ := δ) (ξ := H⁻¹ • z) B hphase (hm y _) (hQ y _) hB
  change _ = q₀ y z + q₁ y z + q₂ y z + q₃ y z
  have hhill : q₁ y z = -(torusRayBracket k Q (phase a, y, z) •
      hillCurrentFrequencySymbol (k (phase a, y, z)) V) :=
    finite_annulus_hill_ordered_bracket hgap (hk y z) (hQ y z) (hk₀ y z) hS hsep
  rw [hhill]
  dsimp only at hr
  change q₀ y z + logBandDriftHamilton B s y (H • (H⁻¹ • z)) +
        ((r (phase a, y, H • (H⁻¹ • z)) - 2 * c) * Q (phase a, y, H • (H⁻¹ • z))) •
          hillCurrentMatrix -
        torusRayBracket k Q (phase a, y, H • (H⁻¹ • z)) •
          hillCurrentFrequencySymbol (k (phase a, y, H • (H⁻¹ • z))) V = _ at hr
  rw [hz] at hr
  rw [← hr]
  change q₀ y z + q₂ y z + q₃ y z - _ = _
  abel


end PhysicalTimeDomain


section IntegratedBalance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "Op" => E →L[ℂ] E
local notation "τ[" a "," b "]" => volume.restrict (Ioc a b)

/-- The tested Hill, spatial drift and lower products can be assembled on
their common time-dependent domain. The Hill product is divided only after
testing, and the original forcing enters the time derivative unchanged. -/
theorem norm_integral_annular_current_of_split_generator
    {a b M N ε eHill eDrift eLower : ℝ} (hab : a ≤ b)
    (hε : 0 ≤ ε) (hh : 0 ≤ eHill) (hd : 0 ≤ eDrift) (hl : 0 ≤ eLower)
    {Z F : ℝ → E} {G : ℝ → E →ₗ.[ℂ] E}
    {W D L A T C P₁ P₂ P₃ : ℝ → Op}
    (hdom : ∀ t, Z t ∈ (G t).domain)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z (G t ⟨Z t, hdom t⟩ + F t) t)
    (hW : ∀ t ∈ uIcc a b, HasDerivAt W (D t) t)
    (hself : ∀ t, (W t).adjoint = W t)
    (hprod : ∀ t ∈ uIcc a b, W t (G t ⟨Z t, hdom t⟩) = A t (Z t) - T t (Z t) + C t (Z t))
    (ha : W a = 0) (hb : W b = 0)
    (hZ₂ : MemLp Z 2 τ[a,b]) (hF₂ : MemLp F 2 τ[a,b])
    (hE : (∫ t, ‖Z t‖ ^ 2 ∂τ[a,b]) ≤ M) (hF : (∫ t, ‖F t‖ ^ 2 ∂τ[a,b]) ≤ N)
    (hO : MemLp (fun t ↦ (D t + (A t - T t + C t) + (A t - T t + C t).adjoint) (Z t))
      2 τ[a,b])
    (hP : MemLp (fun t ↦ (D t + P₁ t + P₂ t + P₃ t) (Z t)) 2 τ[a,b])
    (hWF : MemLp (fun t ↦ W t (F t)) 2 τ[a,b])
    (hWLF : MemLp (fun t ↦ W t (L t (F t))) 2 τ[a,b])
    (hHill : ∀ᵐ t ∂τ[a,b], ‖A t + (A t).adjoint - P₁ t‖ ≤ eHill)
    (hDrift : ∀ᵐ t ∂τ[a,b], ‖-(T t + (T t).adjoint) - P₂ t‖ ≤ eDrift)
    (hLower : ∀ᵐ t ∂τ[a,b], ‖C t + (C t).adjoint - P₃ t‖ ≤ eLower)
    (htail : ∀ᵐ t ∂τ[a,b], ‖W t - (W t).comp (L t)‖ ≤ ε) :
    ‖(∫ t in a..b, ⟪Z t, (D t + P₁ t + P₂ t + P₃ t) (Z t)⟫_ℂ) +
        2 * ((∫ t in a..b, ⟪Z t, W t (L t (F t))⟫_ℂ).re : ℂ)‖ ≤
      (eHill + eDrift + eLower) * M + ε * (M + N) := by
  let B := fun t ↦ A t - T t + C t
  let P := fun t ↦ D t + P₁ t + P₂ t + P₃ t
  have hB (t) (ht : t ∈ uIcc a b) : W t (G t ⟨Z t, hdom t⟩) = B t (Z t) := by
    simpa only [B, add_apply, sub_apply] using hprod t ht
  have hdef : ∀ᵐ t ∂τ[a,b], ‖D t + B t + (B t).adjoint - P t‖ ≤
      (eHill + eDrift + eLower) * 1 := by
    filter_upwards [hHill, hDrift, hLower] with t h₁ h₂ h₃
    rw [show D t + B t + (B t).adjoint - P t =
      ((A t + (A t).adjoint - P₁ t) + (-(T t + (T t).adjoint) - P₂ t)) +
        (C t + (C t).adjoint - P₃ t) by
      simp only [B, P, map_add, map_sub]
      abel, mul_one]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  have h := norm_integral_annular_current_with_localized_forcing_le hab
    (add_nonneg (add_nonneg hh hd) hl) zero_le_one hε hdom hZ hW hself hB ha hb
    hZ₂ hF₂ hE hO hP hWF hWLF hdef htail
  rw [mul_one] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hF) hε))

end IntegratedBalance


section JointPairing

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The time integral of a compactly supported physical Weyl pairing equals
the joint midpoint pairing used by fast-angle extraction. The almost-everywhere
Fourier representatives may vary with time. -/
theorem integral_compact_annular_current_eq_joint_fourier
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {y₀ : Space} {H : T → ℝ} {q : T → Space → Space → Mat₂} {Z : T → PairL²}
    {W : T → PairL² →L[ℂ] PairL²} {U : Fin 2 → T × Space → ℂ}
    (hW : ∀ᵐ t ∂τ, RepresentsNarrowWindowWeyl y₀ (H t) (q t) (W t))
    (hext : ∀ t z, q t y₀ z = 0)
    (hU : ∀ i, Measurable (U i))
    (hrep : ∀ᵐ t ∂τ, ∀ i, (𝓕 (Z t i) : L²) =ᵐ[volume] fun x ↦ U i (t, x)) :
    let F := fun (t : T) l ξ i j ↦ windowMatrixSpatialFourier (q t)
      ((2 * Real.pi * H t) • ξ) i j l
    let K := fun (i : Fin 2) (p : T × Space) ↦
      frozenWeylMatrixAction volume (F p.1) (fun j x ↦ U j (p.1, x)) i p.2 *
        star (U i p)
    (∀ i, Integrable (K i) (τ.prod volume)) →
    (∫ t, ⟪Z t, W t (Z t)⟫_ℂ ∂τ) = ∫ p, ∑ i, K i p ∂(τ.prod volume) := by
  intro F K hK
  rw [integral_prod _ (integrable_finsetSum _ fun i _ ↦ hK i)]
  apply integral_congr_ae
  filter_upwards [hW, hrep, eventually_all.mpr fun i ↦ (hK i).prod_right_ae] with t ht hr hi
  rw [ht, narrowWindowWeylPairing, windowMatrixWeylPairing,
    integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  have hep (j : Fin 2) : ∀ᵐ x ∂(volume : Measure Space),
      weylFourierOp volume (fun l ξ ↦ F t l ξ i j) (𝓕 (Z t j) : L²) x =
      weylFourierOp volume (fun l ξ ↦ F t l ξ i j) (fun z ↦ U j (t, z)) x :=
    weylFourierOp_congr_ae (Lp.stronglyMeasurable _).measurable
      ((hU j).comp (measurable_const.prodMk measurable_id)) (hr j)
  filter_upwards [hr i, eventually_all.mpr hep] with x hx hw
  simp only [K, windowMatrixWeylFourierRow, frozenWeylMatrixAction, hext, sub_zero,
    Finset.sum_apply, Pi.add_apply, weylFourierOp_scaled_dirac_zero, Matrix.zero_apply,
    zero_mul, add_zero, hx]
  rw [mul_comm _ (star (U i (t, x)))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact hw j

/-- If the evaluated fast test has the compact physical symbol of the
retained current, its extracted pairing is the real part of the
time-integrated physical Weyl pairing on the same two rows. -/
theorem integral_compact_annular_current_re_eq_fastWeylPairing
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ] {r c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {Q : FastWeylTestAmbient → Mat₂}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hQ : ∀ x, (Q x).IsHermitian)
    (hqm : ∀ k, Measurable (weylMatrixTraceProbe Q k))
    (hs : ∀ k z, ContDiff ℝ ∞ (fun x ↦ weylMatrixTraceProbe Q k (z, x)))
    (hsj : ∀ k j, j ≤ 8 → ContinuousOn (fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ j (fun x ↦ weylMatrixTraceProbe Q k (w.1, x)) w.2)
      (univ ×ˢ weylPolynomialTestSet r (Metric.closedBall 0 1)))
    {θ : T → Circle} (hθ : Measurable θ)
    {p : T → WeylPhaseAmbient} {H N : T → ℝ} (hp : Measurable p)
    (hpA : ∀ s, p s ∈ weylPhaseTorus) (hHm : Measurable H) (hH : ∀ s, 0 ≤ H s)
    (hNm : Measurable N) (hN : ∀ s, 0 < N s)
    {u v : T × Space → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume))
    {Z : T → PairL²} {W : T → PairL² →L[ℂ] PairL²}
    {y₀ : Space} {q : T → Space → Space → Mat₂}
    (hW : ∀ᵐ t ∂τ, RepresentsNarrowWindowWeyl y₀ (H t) (q t) (W t))
    (hext : ∀ t z, q t y₀ z = 0)
    (hamp : ∀ t l ξ i j, windowMatrixSpatialFourier (q t) ((2 * Real.pi * H t) • ξ) i j l =
      evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (t, l, ξ) i j) :
    let U : Fin 2 → T × Space → ℂ := ![u, v]
    (∀ᵐ t ∂τ, ∀ i, (𝓕 (Z t i) : L²) =ᵐ[volume] fun x ↦ U i (t, x)) →
    (∀ i, Integrable (fun w : T × Space ↦
      frozenWeylMatrixAction volume
        (fun l ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (w.1, l, ξ))
        (fun j x ↦ U j (w.1, x)) i w.2 * star (U i w)) (τ.prod volume)) →
    (∫ t, ⟪Z t, W t (Z t)⟫_ℂ ∂τ).re = evaluatedFastWeylMatrixPairing τ B χ ρ Q θ p H N u v := by
  intro U hrep hI
  have hUm (i : Fin 2) : Measurable (U i) := by
    fin_cases i
    · exact hu
    · exact hv
  rw [evaluatedFastWeylMatrixPairing_eq_frozenWeylMatrixAction
    hc hEll hB hχ hχK hρ hρb hQ hqm hs hsj hθ hp hpA hHm hH hNm hN hu hv hu₂ hv₂]
  apply congrArg Complex.re
  have h := integral_compact_annular_current_eq_joint_fourier hW hext hUm hrep
  simp only [hamp] at h
  exact h hI


end JointPairing


section MeasureBalance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] [MeasurableSpace S]

local notation "Op" => E →L[ℂ] E
local notation "τ[" a "," b "]" => volume.restrict (Ioc a b)

/-- On a subsequence with convergence of the retained matrix pairing, the
tested annular evolution gives the two-measure identity. The three tested
generator products and the localized forcing are controlled before taking
the covariance limit. -/
theorem integral_torus_two_measures_of_annular_evolution
    {Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ}
    {slow : C(X, S)} {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {V : C(ℝ, ℝ)}
    (p : C(S, TorusRayPhase Space)) (k m Q : TorusRayPhase Space → ℝ)
    (speed : ℝ × ℝ) (δ c : ℝ)
    (hkCont : Continuous (k ∘ p)) (hk : ∀ s, 0 < k (p s))
    (hweak : IsContinuousFrozenCovariance Λ.toLinearMap slow θ ⟨k ∘ p, hkCont⟩ V hk)
    {μ νPos νNeg : Measure S}
    (hμ : ∀ f : C(S, ℝ), (∫ s, f s ∂μ) =
      Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f))
    (hν : ∀ f : C(S, ℝ), (∫ s, f s ∂νPos) - (∫ s, f s ∂νNeg) =
      Λ (slowCovarianceTest slow hillCurrentMatrix f))
    (hRate : Continuous (fun s ↦ (torusRayTimeDeriv k speed (p s) +
      torusRayBracket m k (p s)) / k (p s)))
    (hQ : Continuous (Q ∘ p)) (hTQ : Continuous (torusRaySlowDeriv m Q speed δ ∘ p))
    (hHQ : Continuous (torusRayBracket k Q ∘ p))
    {a b M N : ℝ} (hab : a ≤ b)
    {ε eHill eDrift eLower : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hh : ∀ n, 0 ≤ eHill n)
    (hd : ∀ n, 0 ≤ eDrift n) (hl : ∀ n, 0 ≤ eLower n)
    (hsmall : Tendsto (fun n ↦ (eHill n + eDrift n + eLower n) * M + ε n * (M + N))
      atTop (𝓝 0))
    {Z F : ℕ → ℝ → E} {G : ℕ → ℝ → E →ₗ.[ℂ] E}
    {W D L A T C P₁ P₂ P₃ : ℕ → ℝ → Op}
    (hdom : ∀ n t, Z n t ∈ (G n t).domain)
    (hZ : ∀ n t, t ∈ uIcc a b → HasDerivAt (Z n)
      (G n t ⟨Z n t, hdom n t⟩ + F n t) t)
    (hW : ∀ n t, t ∈ uIcc a b → HasDerivAt (W n) (D n t) t)
    (hself : ∀ n t, (W n t).adjoint = W n t)
    (hprod : ∀ n t, t ∈ uIcc a b →
      W n t (G n t ⟨Z n t, hdom n t⟩) = A n t (Z n t) - T n t (Z n t) + C n t (Z n t))
    (ha : ∀ n, W n a = 0) (hb : ∀ n, W n b = 0)
    (hZ₂ : ∀ n, MemLp (Z n) 2 τ[a,b]) (hF₂ : ∀ n, MemLp (F n) 2 τ[a,b])
    (hE : ∀ n, (∫ t, ‖Z n t‖ ^ 2 ∂τ[a,b]) ≤ M)
    (hF : ∀ n, (∫ t, ‖F n t‖ ^ 2 ∂τ[a,b]) ≤ N)
    (hO : ∀ n, MemLp (fun t ↦ (D n t + (A n t - T n t + C n t) +
      (A n t - T n t + C n t).adjoint) (Z n t)) 2 τ[a,b])
    (hP : ∀ n, MemLp (fun t ↦ (D n t + P₁ n t + P₂ n t + P₃ n t) (Z n t)) 2 τ[a,b])
    (hWF : ∀ n, MemLp (fun t ↦ W n t (F n t)) 2 τ[a,b])
    (hWLF : ∀ n, MemLp (fun t ↦ W n t (L n t (F n t))) 2 τ[a,b])
    (hHill : ∀ n, ∀ᵐ t ∂τ[a,b], ‖A n t + (A n t).adjoint - P₁ n t‖ ≤ eHill n)
    (hDrift : ∀ n, ∀ᵐ t ∂τ[a,b], ‖-(T n t + (T n t).adjoint) - P₂ n t‖ ≤ eDrift n)
    (hLower : ∀ n, ∀ᵐ t ∂τ[a,b], ‖C n t + (C n t).adjoint - P₃ n t‖ ≤ eLower n)
    (htail : ∀ n, ∀ᵐ t ∂τ[a,b], ‖W n t - (W n t).comp (L n t)‖ ≤ ε n)
    (hforce : Tendsto (fun n ↦ ∫ t, ‖W n t (L n t (F n t))‖ ^ 2 ∂τ[a,b])
      atTop (𝓝 0))
    (hlim : Tendsto (fun n ↦
      (∫ t in a..b, ⟪Z n t, (D n t + P₁ n t + P₂ n t + P₃ n t) (Z n t)⟫_ℂ).re)
      atTop (𝓝 (Λ (hillCurrentTransportTest slow ⟨k ∘ p, hkCont⟩
        (V.comp (covarianceAngle θ)) hk ⟨_, hRate⟩ ⟨_, hQ⟩ ⟨_, hTQ⟩ ⟨_, hHQ⟩ c)))) :
    (∫ s, torusRayBracket k Q (p s) ∂μ) =
      (∫ s, (torusRaySlowDeriv m Q speed δ (p s) -
        (2 * c + torusRayError k m speed (p s)) * Q (p s)) ∂νPos) -
      (∫ s, (torusRaySlowDeriv m Q speed δ (p s) -
        (2 * c + torusRayError k m speed (p s)) * Q (p s)) ∂νNeg) := by
  have hvanish := squeeze_zero_norm (fun n ↦
    norm_integral_annular_current_of_split_generator hab (hε n) (hh n) (hd n) (hl n)
      (hdom n) (hZ n) (hW n) (hself n) (hprod n) (ha n) (hb n)
      (hZ₂ n) (hF₂ n) (hE n) (hF n) (hO n) (hP n) (hWF n) (hWLF n)
      (hHill n) (hDrift n) (hLower n) (htail n)) hsmall
  have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp hvanish
  simp only [Function.comp_def, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero,
    Complex.zero_re] at hre
  have hf := tendsto_logBand_pairing_of_sq_decay (a := fun _ ↦ a) (b := fun _ ↦ b)
    (fun _ ↦ hab) hZ₂ hWLF hE hforce
  have hfre := (Complex.continuous_re.tendsto (0 : ℂ)).comp hf
  simp only [Function.comp_def, Complex.zero_re] at hfre
  have hzero := hre.sub (hfre.const_mul 2)
  simp only [mul_zero, sub_zero, add_sub_cancel_right] at hzero
  exact integral_torus_two_measures_of_hillCurrentTransportTest p k m Q speed δ c hkCont hk
    hweak hμ hν hRate hQ hTQ hHQ (tendsto_nhds_unique hlim hzero)

end MeasureBalance

end NLW
