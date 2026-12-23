module

public import NLW.Scalar.LowSignedQuantizedRows
public import NLW.Scalar.FiniteAnnulusBalance

import all NLW.Scalar.AdjointPair
import Mathlib.Tactic.Ring

/-! # Physical low signed evolution

The projected adjoint rows use the same radian Weyl drift as the two signed
generators. The physical metric and moving cutoff give explicit terms in
these rows. We identify the principal cancellation on the frame plateau,
differentiate the actual signed field, and control localized Weyl
compositions and the integrated carrier forcing.
-/

public section

open Filter MeasureTheory Set LineDeriv
open scoped ContDiff ComplexConjugate ENNReal FourierTransform SchwartzMap Topology

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "J" => japaneseBracket

/-- The real Weyl amplitude of the spatial drift in the low projected
adjoint equations, in radian coordinates. -/
@[expose] def lowAdjointDriftAmplitude (b₀ : Fin 3 → ℝ → ℝ) (b₁ : Fin 3 → CT → ℝ)
    (a : ℝ) (z ξ : Space) : ℂ :=
  -Complex.I * adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁) a
    (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm ξ)

private theorem lowAdjointDriftAmplitude_apply (b₀ : Fin 3 → ℝ → ℝ)
    (b₁ : Fin 3 → CT → ℝ) (a : ℝ) (z ξ : Space) :
    lowAdjointDriftAmplitude b₀ b₁ a (adjointAngularFrequency z) ξ =
      ∑ i, adjointTransportShiftDensity b₀ b₁ i a z * (ξ.ofLp i : ℂ) := by
  obtain ⟨ξ, rfl⟩ := adjointAngularFrequency.surjective ξ
  simp only [lowAdjointDriftAmplitude, MeasurableEquiv.symm_apply_apply,
    adjointTransportWeylAmplitude, Finset.mul_sum, adjointSpatialDerivativeSymbol]
  rw [adjointAngularFrequency_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  calc
    _ = (-(Complex.I ^ 2)) *
        (adjointTransportShiftDensity b₀ b₁ i a z * (2 * (Real.pi : ℂ) * (ξ.ofLp i : ℂ))) := by ring
    _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]

/-- Fourier inversion of the weighted drift coefficient includes the
exterior drift at the atom of the shift measure. -/
theorem integral_radianPhase_adjointTransportShiftDensity
    (b₀ : Fin 3 → ℝ → ℝ) (b₁ : Fin 3 → CT → ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hc : ∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a))
    (i : Fin 3) (a : ℝ) (y : Space) :
    let f := fun z ↦ radianPhase y (adjointAngularFrequency z) *
      adjointTransportShiftDensity b₀ b₁ i a z
    Integrable f adjointTransportShiftMeasure ∧
      (∫ z, f z ∂adjointTransportShiftMeasure) = (b₀ i a : ℂ) + b₁ i (scalarSliceMap a y) := by
  intro f
  let F : Space → ℂ := fun y ↦ (b₁ i (scalarSliceMap a y) : ℂ)
  have hFc : HasCompactSupport F := (hc i a).comp_left Complex.ofReal_zero
  have hFs : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp ((hb i).comp
    (contDiff_const.prodMk (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff))
  let S := hFc.toSchwartzMap hFs
  let W := adjointTransportShiftWeight
  have hWp (z : Space) : 0 < W z := zpow_pos (japaneseBracket_pos z) _
  have hW : Measurable (fun z ↦ ENNReal.ofReal (W z)) :=
    by
      dsimp only [W, adjointTransportShiftWeight]
      simp only [zpow_neg]
      exact ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const 8).inv.ennreal_ofReal
  have ht : ∀ᵐ z ∂(volume : Measure Space), ENNReal.ofReal (W z) < ⊤ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have he : (fun z ↦ (ENNReal.ofReal (W z)).toReal • f z) =ᵐ[volume]
      fun z ↦ radianPhase y (adjointAngularFrequency z) * 𝓕 (S : Space → ℂ) z := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Space)) 0)]
      with z hz
    dsimp only [f, W]
    rw [ENNReal.toReal_ofReal (hWp z).le, ← mul_smul_comm,
      adjointTransportShiftDensity, ite_eq_right (show z ≠ 0 from hz),
      smul_inv_smul₀ (hWp z).ne']
    rfl
  have hF : Integrable (𝓕 (S : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 S).integrable
  have hphase : Continuous (fun z : Space ↦ radianPhase y (adjointAngularFrequency z)) := by
    simp only [radianPhase, adjointAngularFrequency_apply]
    fun_prop
  have hi := hF.bdd_mul hphase.aestronglyMeasurable (.of_forall fun z ↦ (norm_radianPhase y _).le)
  have hfv : Integrable f adjointTransportShiftVolume :=
    (integrable_withDensity_iff_integrable_smul' hW ht).2 (hi.congr he.symm)
  have hfd : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  refine ⟨hfd.add_measure hfv, ?_⟩
  rw [adjointTransportShiftMeasure, integral_add_measure hfd hfv, integral_dirac,
    adjointTransportShiftVolume, integral_withDensity_eq_integral_toReal_smul hW ht,
    integral_congr_ae he]
  have hinv : (∫ z, radianPhase y (adjointAngularFrequency z) * 𝓕 (S : Space → ℂ) z) = S y := by
    calc
      _ = 𝓕⁻ (𝓕 (S : Space → ℂ)) y := by
        rw [Real.fourierInv_eq']
        apply integral_congr_ae
        exact .of_forall fun z ↦ by
          simp only [radianPhase, adjointAngularFrequency_apply, real_inner_smul_right,
            real_inner_comm y z, smul_eq_mul]
      _ = _ := by rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
  rw [hinv]
  change f 0 + F y = _
  simp [f, F, radianPhase, adjointTransportShiftDensity]

/-- The common drift in the signed generator is the synthesis of the exact
amplitude used in the projected adjoint equations. -/
theorem weylShiftSymbol_lowAdjointDriftAmplitude
    (b₀ : Fin 3 → ℝ → ℝ) (b₁ : Fin 3 → CT → ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hc : ∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a))
    (a : ℝ) (y ξ : Space) :
    weylShiftSymbol (Measure.map adjointAngularFrequency adjointTransportShiftMeasure)
      (lowAdjointDriftAmplitude b₀ b₁ a) y ξ =
        ((∑ i, (b₀ i a + b₁ i (scalarSliceMap a y)) * ξ.ofLp i : ℝ) : ℂ) := by
  let f (i : Fin 3) (z : Space) := radianPhase y (adjointAngularFrequency z) *
    adjointTransportShiftDensity b₀ b₁ i a z
  have hf (i : Fin 3) := integral_radianPhase_adjointTransportShiftDensity b₀ b₁ hb hc i a y
  rw [weylShiftSymbol, integral_map_equiv adjointAngularFrequency]
  calc
    _ = ∫ z, ∑ i, f i z * (ξ.ofLp i : ℂ) ∂adjointTransportShiftMeasure := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        simp only [lowAdjointDriftAmplitude_apply, Finset.mul_sum, f, mul_assoc]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ (hf i).1.mul_const _)]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_mul_const]
      exact congrArg (· * (ξ.ofLp i : ℂ)) (hf i).2

/-- A localized error converging in joint square norm has vanishing integrated
pairing with each bounded signed row, also with a measurable unit phase. -/
theorem tendsto_integral_low_signed_localized_residual
    {τ : Measure ℝ} [SFinite τ] {κ : Measure Space} [IsFiniteMeasure κ]
    {L : ℕ → ℝ × Space × Space → ℂ} {F Y : ℕ → FT → ℂ} {W : ℕ → ℝ → ℂ} {M : ℝ}
    (hL : ∀ n, Measurable (L n)) (hL₀ : ∀ n a z x, ‖L n (a, z, x)‖ ≤ 1)
    (hF : ∀ n, Measurable (F n)) (hF₂ : ∀ n, MemLp (F n) 2 (τ.prod volume))
    (hY : ∀ n, MemLp (Y n) 2 (τ.prod volume))
    (hYB : ∀ n, lpNorm (Y n) 2 (τ.prod volume) ≤ M)
    (hW₀ : ∀ n a, ‖W n a‖ = 1)
    (hlim : Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral κ (L n) (F n)) 2
      (τ.prod volume)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, W n x.1 *
      (timeWeylShiftIntegral κ (L n) (F n) x * star (Y n x)) ∂(τ.prod volume)) atTop (𝓝 0) := by
  have hloc := lpNorm_low_weyl_localized_forcing (ν := κ) (B := fun _ ↦ 1)
    (C := ∫ _ : Space, (1 : ℝ) ∂κ) hF hF₂ hL
    (fun n ↦ .of_forall fun a ↦ .of_forall (hL₀ n a)) (integrable_const _)
    (integral_nonneg fun _ ↦ zero_le_one) le_rfl
  exact tendsto_integral_low_weyl_remainder_of_lpNorm
    (fun n ↦ (hloc n).1) hY hYB hW₀ hlim

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)

/-- Strong differentiation of the two signed rows on the physical
Fourier domain, with the moving carrier projection differentiated before
undoing the angular-frequency change. -/
theorem hasDerivAt_low_signed_physical_pair
    {p : ℕ} {P g χ χ₀ θ H : ℝ → ℝ} {b : Fin 3 → ScalarCoordinates 3 → ℝ}
    {c δ R : ℝ} {w : ScalarCoordinates 3 → ℂ}
    {lam : ℝ → Space → Space → ℝ} {ext : ℝ → Space → ℝ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (hH : ContDiff ℝ ∞ H) (hpos : ∀ t, 0 < H t) (hθ : ContDiff ℝ ∞ θ)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hχ₀ : ContDiff ℝ 2 χ₀) (hR : ∀ s, R < s → χ₀ s = 0)
    :
    let hPc := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
    let μ := highSignedShiftMeasure
    let L := fun t ↦ highSignedShiftAmplitude (fun x ↦ (ext t x : ℂ))
      (fun y x ↦ ((lam t y x - ext t x : ℝ) : ℂ))
    let Q := fun (i j : Fin 2) t ↦ lowSignedWeylFrameAmplitude p hPc hgc χ
      (θ t) (H t) (lam t) (ext t) i j
    let dt := fun (f : ℝ → Space → Space → ℂ) t z x ↦ deriv (fun s ↦ f s z x) t
    (∀ (f : ℝ → Space → Space → ℂ) (m : ℕ),
      (f = L ∧ m = 1) ∨ ((∃ i j, Q i j = f) ∧ m = 0) →
      (∀ t, Measurable (Function.uncurry (f t)) ∧ Measurable (Function.uncurry (dt f t))) ∧
      (∀ k ≤ 1, ∀ a, ∃ r > 0, ∃ A : Space → ℝ,
        Integrable (fun z ↦ A z * (2 * J z) ^ (k + m)) μ ∧
        ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball a r, ∀ ξ,
          ‖f t z ξ‖ ≤ A z * J ξ ^ m ∧ ‖dt f t z ξ‖ ≤ A z * J ξ ^ m ∧
          ‖dt (dt f) t z ξ‖ ≤ A z * J ξ ^ m ∧
          DifferentiableAt ℝ (fun s ↦ f s z ξ) t ∧
          DifferentiableAt ℝ (fun s ↦ dt f s z ξ) t)) →
    let uv := physicalCarrierAmplitudes p P g H θ b c δ w
    let U := fun s t x ↦ carrierP χ₀ (H t) x • physicalCarrierAngularProfile s (t, x)
    let Ut := fun s t x ↦ U (scalarTimeDeriv s) t x +
      (deriv χ₀ (H t * J x) * (deriv H t * J x)) • physicalCarrierAngularProfile s (t, x)
    let u := fun y ↦ (uv y).1
    let v := fun y ↦ (uv y).2
    let Z : Fin 2 → ℝ → Space → ℂ := ![fun t ↦ weylFourierOp μ (L t) (U u t), U v]
    let Zt : Fin 2 → ℝ → Space → ℂ := ![fun t x ↦
      weylFourierOp μ (dt L t) (U u t) x + weylFourierOp μ (L t) (Ut u t) x, Ut v]
    ∃ Y Yt : ℝ → PairL²,
      (∀ t, Y t ∈ logBandFourierDomain ∧ Yt t ∈ logBandFourierDomain) ∧
      (∀ t, HasDerivAt Y (Yt t) t) ∧
      (∀ t i, (𝓕 (Y t i) : L²) =ᵐ[volume] fun ξ ↦
        (Real.sqrt angularFourierJacobian)⁻¹ •
          lowSignedWeylPhysicalField p hPc hgc χ χ₀ θ H b c δ w lam ext i t
            (adjointAngularFrequency ξ)) ∧
      ∀ t i, (𝓕 (Yt t i) : L²) =ᵐ[volume] fun ξ ↦
        (Real.sqrt angularFourierJacobian)⁻¹ • (∑ j,
          (weylFourierOp μ (dt (Q i j) t) (Z j t) (adjointAngularFrequency ξ) +
            weylFourierOp μ (Q i j t) (Zt j t) (adjointAngularFrequency ξ))) := by
  intro hPc hgc μ L Q dt hj uv U Ut u v Z Zt
  obtain ⟨Y, Yt, _, hdom, hrep, htRep, hd⟩ :=
    hasDerivAt_low_signed_physical_rows (c := c) (δ := δ) (χ := χ)
      (lam := lam) (ext := ext) hP hg hH hpos hθ hb hw hwc hχ₀ hR hj
  obtain ⟨hdom', hd', hrep'⟩ := hasDerivAt_physical_pair_of_angularFourier
    (U := fun i t ↦ Y t i) (Ut := fun i t ↦ Yt t i)
    (fun i t ↦ (hdom t i).1) (fun i t ↦ (hdom t i).2)
    (fun i t ↦ hasDerivAt_pi.mp (hd t) i)
  refine ⟨_, _, hdom', hd', fun t i ↦ (hrep' t i).trans ?_, fun t i ↦
    (fourier_physicalOfAngularFourier_ae (Yt t i)).trans ?_⟩
  all_goals
    have hm : MeasurePreserving (adjointAngularFrequency (n := 3))
        (volume : Measure Space) (ENNReal.ofReal angularFourierJacobian • volume) := by
      refine ⟨adjointAngularFrequency.measurable, ?_⟩
      change Measure.map ((2 * Real.pi : ℝ) • ·) (volume : Measure Space) = _
      rw [Measure.map_addHaar_smul volume Real.two_pi_pos.ne', finrank_euclideanSpace_fin,
        abs_of_pos (inv_pos.mpr (pow_pos Real.two_pi_pos _))]
      rfl
  · filter_upwards [hm.quasiMeasurePreserving.ae (Measure.ae_smul_measure (hrep t i) _)] with ξ hξ
    rw [hξ]
  · filter_upwards [hm.quasiMeasurePreserving.ae (Measure.ae_smul_measure (htRep t i) _)] with ξ hξ
    rw [hξ]

/-- The common drift of an inverse-frame product contributes its Weyl
bracket and the two quadratic Taylor defects. The carrier row derivative
is kept inside the inverse-frame action. -/
theorem low_signed_frame_row_add_adjoint_drift
    {σ μ : Measure Space} [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    {d : Space → Space → ℂ} {q qt : Fin 2 → Space → Space → ℂ}
    {Z Zt : Fin 2 → Space → ℂ}
    (hd : WeylAmplitudeBounds d 1) (hq : ∀ j, WeylAmplitudeBounds (q j) 0)
    (hσ : Integrable (weylPairMoment (-1) (-1)) σ)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hZ : ∀ j, Measurable (Z j)) {B : ℝ} (hB : ∀ j x, ‖Z j x‖ ≤ B)
    (x : Space)
    (hY : ∀ j, Integrable (fun z ↦ d z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (q j) (Z j) (x - z)) σ)
    (hZt : ∀ j, Integrable (fun z ↦ q j z (x - (1 / 2 : ℝ) • z) * Zt j (x - z)) μ)
    (hDZ : ∀ j, Integrable (fun z ↦ q j z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp σ d (Z j) (x - z)) μ) :
    let Y := fun ξ ↦ ∑ j, weylFourierOp μ (q j) (Z j) ξ
    let Yt := ∑ j, (weylFourierOp μ (qt j) (Z j) x + weylFourierOp μ (q j) (Zt j) x)
    Yt + Complex.I * weylFourierOp σ d Y x =
      ∑ j, (weylFourierOp μ (qt j) (Z j) x +
        weylPairIntegral σ μ (weylPairPoissonAmplitude d (q j)) (Z j) x +
        weylFourierOp μ (q j) (fun ξ ↦ Zt j ξ + Complex.I * weylFourierOp σ d (Z j) ξ) x +
        Complex.I * weylCommutatorRemainder σ μ d (q j) (Z j) x) := by
  intro Y Yt
  have hsum : weylFourierOp σ d Y x =
      ∑ j, weylFourierOp σ d (weylFourierOp μ (q j) (Z j)) x := by
    simp only [Y, weylFourierOp, Finset.mul_sum]
    exact integral_finsetSum _ (fun j _ ↦ hY j)
  rw [hsum, Finset.mul_sum]
  dsimp only [Yt]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hDrift :
      weylFourierOp μ (q j) (fun ξ ↦ Zt j ξ + Complex.I * weylFourierOp σ d (Z j) ξ) x =
        weylFourierOp μ (q j) (Zt j) x +
          Complex.I * weylFourierOp μ (q j) (weylFourierOp σ d (Z j)) x := by
    let F := fun z ↦ q j z (x - (1 / 2 : ℝ) • z) * Zt j (x - z)
    let G := fun z ↦ q j z (x - (1 / 2 : ℝ) • z) * weylFourierOp σ d (Z j) (x - z)
    calc
      _ = ∫ z, F z + Complex.I * G z ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun z ↦ by dsimp only [F, G]; ring
      _ = _ := by rw [integral_add (hZt j) ((hDZ j).const_mul Complex.I), integral_const_mul]; rfl
  have hBracket :
      Complex.I * weylPairIntegral σ μ
          (fun p ξ ↦ weylPairPoissonAmplitude d (q j) p ξ / Complex.I) (Z j) x =
        weylPairIntegral σ μ (weylPairPoissonAmplitude d (q j)) (Z j) x := by
    simp only [weylPairIntegral, ← integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ Complex.I_ne_zero]
  have hcomm := low_signed_weyl_commutator_expansion_of_bounded hd (hq j) hσ hμ
    (hZ j) (hB j) x
  have he := congrArg (Complex.I * ·) hcomm
  rw [mul_sub, mul_add, hBracket] at he
  rw [hDrift]
  linear_combination he

/-- The two projected rows of the original adjoint operator with the
common radian drift and the moving-cutoff errors in the form used by the
physical forcing estimates. -/
theorem low_adjoint_carrier_rows_with_cutoff_error {p : ℕ} {P g θ χ₀ : ℝ → ℝ}
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → CT → ℝ}
    {m : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ}
    {h c δ : ℝ} {w : CT → ℂ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) (hh : 0 < h)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ a, HasDerivAt θ (carrierScale h δ a)⁻¹ a)
    (hχ : Differentiable ℝ χ₀)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hb₁ : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hb₁c : ∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a))
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) (hW : ContDiff ℝ ∞ W)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a : ℝ) (x : Space) :
    let H := carrierScale h δ
    let b : Fin 3 → CT → ℝ := fun i y ↦ b₀ i y.1 + b₁ i y
    let u := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).1
    let v := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).2
    let f := scalarShiftedOperator b m
      (fun y ↦ (H y.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ y.1) ^ (p - 1)) + W y) c w
    let r := scalarDivergenceOperator m w + (fun y ↦ (W y + δ ^ 2 / 4) • w y) - f
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁)
    let σ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    let d := lowAdjointDriftAmplitude b₀ b₁
    let U := fun s t ξ ↦ carrierP χ₀ (H t) ξ • physicalCarrierAngularProfile s (t, ξ)
    let D := fun s ↦ weylFourierDrift σ d (U s) a x
    let T := fun s ↦ lowVelocityCutoffError σ χ₀ h δ d
      (fun t ξ ↦ physicalCarrierAngularProfile s (t, ξ)) (a, x)
    (∀ s ∈ ({u, v} : Set (CT → ℂ)), ∀ F ∈
      ({scalarSpatialFourier s, adjointLowFourier χ₀ H s} : Set (FT → ℂ)),
      Integrable (fun z ↦ q a z (adjointAngularFrequency.symm x - (1 / 2 : ℝ) • z) *
        F (a, adjointAngularFrequency.symm x - z)) adjointTransportShiftMeasure) →
    (D u + (c + δ / 2) • U u a x =
      U v a x + (H a * (oscillatorAlpha p * P (θ a) / smallHillEnergy p P g)) •
        U r a x + T u) ∧
    (D v + (c - δ / 2) • U v a x =
      (-(g (θ a) / smallHillEnergy p P g)) • U r a x + T v) := by
  obtain ⟨ξ, rfl⟩ := adjointAngularFrequency.surjective x
  intro H b u v f r q σ d U D T hi
  have he := low_signed_weyl_projected_carrier_rows hp ho hP hg h₀ hh hθ hθ' hχ
    hb₀ hb₁ hb₁c hm hW hw hwc a ξ (by simpa only [MeasurableEquiv.symm_apply_apply] using hi)
  have hcut (s : CT → ℂ) := low_physical_cutoff_error_eq_projected
    adjointTransportShiftMeasure q χ₀ h δ s a ξ
  dsimp only at hcut
  have hTu : T u = Real.sqrt angularFourierJacobian •
      physicalLowDriftCommutator adjointTransportShiftMeasure q χ₀ h δ u (a, ξ) := hcut u
  have hTv : T v = Real.sqrt angularFourierJacobian •
      physicalLowDriftCommutator adjointTransportShiftMeasure q χ₀ h δ v (a, ξ) := hcut v
  rw [hTu, hTv]
  exact he

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The common-midpoint principal terms of the physical rows satisfy the
signed cancellation on the inverse-frame plateau. The lower diagonal
uses the synthesized physical metric rate and the signed generators
include the drift from the projected adjoint equations. -/
theorem exists_low_adjoint_signed_plateau_identity :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let R := oscillatorRegularHillFrame p hPc hgc
      let E := smallHillEnergy p P g
      ∀ {ν ρ : Measure Space} [IsFiniteMeasure ν] {q qt r : Space → Space → ℂ}
        {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → CT → ℝ}
        {a H θ δ c f' : ℝ} {y ξ : Space} {f χ η : ℝ → ℝ}
        {lam : Space → Space → ℝ},
      (∀ i, ContDiff ℝ ∞ (b₁ i)) →
      (∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a)) →
      HasDerivAt f f' a → 0 < f a → f a = lam y ξ →
      H ≠ 0 → H * lam y ξ ∈ Icc 0 (1 / 8) →
      χ =ᶠ[𝓝 (H * lam y ξ)] (fun _ ↦ 1) → η (H * lam y ξ) = 1 →
      let σ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
      let d := lowAdjointDriftAmplitude b₀ b₁ a
      weylShiftSymbol ν q y ξ = (f a : ℂ) →
      weylShiftSymbol ν qt y ξ + weylPairShiftSymbol σ ν (weylPairPoissonAmplitude d q) y ξ =
        (f' : ℂ) →
      weylShiftSymbol ρ r y ξ = metricLogRateSymbol σ ν d q qt y ξ →
      let k := H * lam y ξ
      let T := fun (s x : ℝ) ↦ (R (s, x))⁻¹
      let Q := oscillatorLowWeylFrameSymbol p hPc hgc χ θ H lam y ξ
      let ell := oscillatorAlpha p * P θ
      let sq := weylPairShiftSymbol ν ν (fun z x ↦ q z.1 x * q z.2 x) y ξ
      let cb := ∫ z : Fin 3 → Space, radianPhase y (∑ i, z i) *
        weylCubeMidpointProduct q ξ (z 0) (z 1) (z 2) 0 ∂(Measure.pi fun _ ↦ ν)
      let A : Mat := !![((H * ell * g θ / E : ℝ) : ℂ) * sq,
        weylShiftSymbol ν q y ξ + ((H ^ 2 * ell ^ 2 / E : ℝ) : ℂ) * cb;
        ((-(g θ ^ 2 / E) : ℝ) : ℂ) * weylShiftSymbol ν q y ξ,
        ((-(H * ell * g θ / E) : ℝ) : ℂ) * sq]
      let C : Mat := Matrix.diagonal ![weylShiftSymbol ρ r y ξ - ((c + δ / 2 : ℝ) : ℂ),
        ((-c + δ / 2 : ℝ) : ℂ)]
      let D : Mat := Matrix.diagonal (fun i ↦
        (lowSignedPhysicalGeneratorSymbol p hPc hgc η H (fun j z ↦ b₀ j a + b₁ j (scalarSliceMap a z))
          lam i y ξ : ℂ) * Complex.I)
      let r₁ := deriv (fun s ↦ Real.log (f s)) a
      H⁻¹ • (χ k • deriv (fun s ↦ T s k) θ) + Q * A +
        χ k • (((r₁ - δ) * k) • deriv (T θ) k) + Q * C -
        (weylShiftSymbol σ d y ξ * Complex.I) • Q + D * Q =
          lowSignedWeylCorrection R θ k r₁ δ c * Q := by
  obtain ⟨p₀, h⟩ := exists_low_physical_signed_plateau_cancellation
  refine ⟨p₀, ?_⟩
  intro p P g hp ho hP hg hP₀ he ha hPc hgc R E ν ρ inst q qt r b₀ b₁
    a H θ δ c f' y ξ f χ η lam hb hbc hf hf₀ hfreq hH hk hχ hη σ d hq ht hr
    k T Q ell sq cb A C D r₁
  have hC := congrArg Prod.fst (low_physical_diagonal_rate hf hf₀ hq ht hr c δ)
  dsimp only at hC
  have hD := weylShiftSymbol_lowAdjointDriftAmplitude b₀ b₁ hb hbc a y ξ
  change weylShiftSymbol σ d y ξ = _ at hD
  have hD' : D = Matrix.diagonal ![
      (lowWeylGenerator (∑ j, (b₀ j a + b₁ j (scalarSliceMap a y)) * ξ.ofLp j) (lam y ξ)
        (smallBlochPhaseDivided (smallHillPeriodMatrix p hPc hgc) k) 1 : ℂ) * Complex.I,
      (lowWeylGenerator (∑ j, (b₀ j a + b₁ j (scalarSliceMap a y)) * ξ.ofLp j) (lam y ξ)
        (smallBlochPhaseDivided (smallHillPeriodMatrix p hPc hgc) k) (-1) : ℂ) * Complex.I] := by
    unfold D
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> simp only [lowSignedPhysicalGeneratorSymbol, hη, one_mul] <;> rfl
  rw [hD, hD', show C = Matrix.diagonal ![↑(r₁ - c - δ / 2), ↑(-c + δ / 2)] by
    change Matrix.diagonal ![_, _] = _
    rw [hC]]
  exact h hp ho hP hg hP₀ he ha (hq.trans (congrArg Complex.ofReal hfreq)) hk hH hχ

/-- Carrier forcing decaying inside a wider Fourier plateau has a vanishing
integrated contribution against the actual signed physical field after
any uniformly bounded left Weyl localization. -/
theorem tendsto_integral_low_signed_carrier_forcing
    {τ : Measure ℝ} [SFinite τ] {p : ℕ} {P g χ : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g)
    {θ H : ℕ → ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ}
    {ext : ℕ → ℝ → Space → ℝ} {h : ℕ → ℝ} {M K b C B : ℝ}
    {m : ℕ → FT → ℂ} {F : ℕ → Fin 2 → FT → ℂ}
    (hM : 0 < M) (hgap : M * K < b) (hC : 0 ≤ C)
    (hχ : ∀ s, K < s → χ s = 0)
    (hmetric : ∀ n t y ξ, J ξ ≤ M * lam n t y ξ)
    (hext : ∀ n t ξ, J ξ ≤ M * ext n t ξ)
    (hh₀ : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0))
    (hH₀ : ∀ n t, 0 ≤ H n t) (hH : ∀ n, ∀ᵐ t ∂τ, 0 < H n t ∧ H n t ≤ h n)
    (hm : ∀ n, Measurable (m n))
    (hmb : ∀ n x, ‖m n x‖ ≤ 1) (hmb' : ∀ n x, ‖1 - m n x‖ ≤ 1)
    (hms : ∀ n t ξ, H n t * J ξ < b → m n (t, ξ) = 1)
    (hF : ∀ n j, Measurable (F n j)) (hF₂ : ∀ n j, MemLp (F n j) 2 (τ.prod volume))
    (hFB : ∀ n j, lpNorm (F n j) 2 (τ.prod volume) ≤ B)
    (hFsmall : ∀ j, Tendsto (fun n ↦ lpNorm (m n * F n j) 2 (τ.prod volume)) atTop (𝓝 0))
    {κ : Measure Space} [IsFiniteMeasure κ] {L : ℕ → ℝ × Space × Space → ℂ}
    (hL : ∀ n, Measurable (L n)) (hL₀ : ∀ n a z ξ, ‖L n (a, z, ξ)‖ ≤ 1)
    {χ₀ : ℝ → ℝ} {bfield : ℕ → Fin 3 → CT → ℝ} {c δ : ℝ} {w : ℕ → CT → ℂ}
    {W : ℕ → ℝ → ℂ} (hW₀ : ∀ n a, ‖W n a‖ = 1) (i j : Fin 2) {M₀ : ℝ} :
    let Q := fun n i j t ↦ lowSignedWeylFrameAmplitude p hP hg χ
      (θ n t) (H n t) (lam n t) (ext n t) i j
    (∀ n i j, Measurable (fun ax : ℝ × Space × Space ↦ Q n i j ax.1 ax.2.1 ax.2.2)) →
    (∀ n i j t z ξ, ‖Q n i j t z ξ‖ ≤ C) →
    let Y := fun n (ax : FT) ↦
      lowSignedWeylPhysicalField p hP hg χ χ₀ (θ n) (H n) (bfield n) c δ (w n)
        (lam n) (ext n) j ax.1 ax.2
    (∀ n, MemLp (Y n) 2 (τ.prod volume)) →
    (∀ n, lpNorm (Y n) 2 (τ.prod volume) ≤ M₀) →
    let R := fun n (ax : FT) ↦ lowWeylTransform highSignedShiftMeasure (Q n)
      (fun j t x ↦ F n j (t, x)) i ax.1 ax.2
    Tendsto (fun n ↦ ∫ ax, W n ax.1 *
      (timeWeylShiftIntegral κ (L n) (R n) ax * star (Y n ax)) ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro Q hQm hQ Y hY hYB R
  obtain ⟨hR₂, hlim⟩ := tendsto_low_signed_transformed_forcing_rows hP hg hM hgap hC hχ
    hmetric hext hh₀ hh hH₀ hH hm hmb hmb' hms hF hF₂ hFB hFsmall hQm hQ
  have hR (n : ℕ) : Measurable (R n) := by
    apply Finset.measurable_sum
    intro j _
    exact measurable_timeWeylShiftIntegral (hQm n i j) (hF n j)
  have hL' := lpNorm_low_weyl_localized_forcing (ν := κ) (B := fun _ ↦ 1)
    (C := ∫ _ : Space, (1 : ℝ) ∂κ) hR (fun n ↦ hR₂ n i) hL
    (fun n ↦ .of_forall fun a ↦ .of_forall (hL₀ n a)) (integrable_const _)
    (integral_nonneg fun _ ↦ zero_le_one) le_rfl
  have hl : Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral κ (L n) (R n)) 2
      (τ.prod volume)) atTop (𝓝 0) :=
    tendsto_lpNorm_metric_remainder_zero (.of_forall fun n ↦ (hL' n).2) (hlim i)
  exact tendsto_integral_low_signed_localized_residual hL hL₀ hR (fun n ↦ hR₂ n i) hY hYB hW₀ hl

/-- An order-zero left Weyl action on an order-one row differs from the
quantization of its first Taylor symbol by the explicit quadratic
remainder. The synthesized symbol may use a different shift measure. -/
theorem ae_low_signed_order_one_product_sub_quantized
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} [SFinite ρ] {s : X → Space}
    {q f : Space → Space → ℂ} {g : X → Space → ℂ}
    {A : Space × Space → ℝ} {B : X → ℝ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hs : Measurable s) (hg : Measurable (Function.uncurry g))
    (ht : Measurable (Function.uncurry (weylPairTaylorAmplitude q f)))
    (hA : Measurable A) (hAi : Integrable A (μ.prod ν)) (hA₀ : ∀ z, 0 ≤ A z)
    (hAs : Integrable (fun z ↦ A z * (2 * J (z.1 + z.2))) (μ.prod ν))
    (hAb : ∀ z ξ, ‖weylPairTaylorAmplitude q f z ξ‖ ≤ A z * J ξ)
    (hB : Measurable B) (hBi : Integrable B ρ) (hB₀ : ∀ z, 0 ≤ B z)
    (hBs : Integrable (fun z ↦ B z * (2 * J (s z))) ρ)
    (hBb : ∀ z ξ, ‖g z ξ‖ ≤ B z * J ξ)
    (hsym : ∀ y ξ, weylPairShiftSymbol μ ν (weylPairTaylorAmplitude q f) y ξ =
      ∫ z, radianPhase y (s z) * g z ξ ∂ρ)
    {v : Space → ℂ} (hv : Measurable v)
    (hv₂ : MemLp v 2 volume) (hvJ : MemLp (fun x ↦ J x • v x) 2 volume)
    {D : ℝ} (hvD : ∀ x, ‖v x‖ ≤ D) :
    (fun x ↦ weylFourierOp μ q (weylFourierOp ν f v) x - lowMeasuredWeylOp ρ s g v x)
      =ᵐ[volume] weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v := by
  have he := ae_lowMeasuredWeylOp_eq_of_order_one_symbol_eq
    (μ := μ.prod ν) (q := weylPairTaylorAmplitude q f)
    (measurable_fst.add measurable_snd) hs ht hg hA hAi hA₀ hAs hAb hB hBi hB₀ hBs hBb
    (fun ξ y ↦ hsym y ξ) hv hv₂ hvJ
  have hm : (0 : ℝ) + 1 - 2 = -1 := by norm_num
  have hbr (x : Space) : 1 + ‖x‖ ≤ 2 * J x := by
    simpa only [two_mul] using add_le_add (one_le_japaneseBracket x) (norm_le_japaneseBracket x)
  have hmoment {κ : Measure Space} (hκ : Integrable (weylPairMoment (-1) (-1)) κ) :
      Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (1 : ℕ)) κ := by
    refine hκ.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [pow_one, Real.norm_of_nonneg (by positivity)]
    refine (hbr z).trans ?_
    have hz : 1 ≤ 2 * J z := by linarith only [one_le_japaneseBracket z]
    simpa only [weylPairMoment, sub_self, abs_zero, abs_neg, abs_one, add_zero, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (1 : ℝ) ≤ 6 + 1)
  have hq₀ (z x : Space) : ‖q z x‖ ≤ hq.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using hq.norm_le z x
  have hf₀ (z x : Space) : ‖f z x‖ ≤ hf.C₀ * J x := by
    simpa only [Real.rpow_one] using hf.norm_le z x
  have hfC := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf₀ 0 0)) (japaneseBracket_pos 0)
  have hfG (z x : Space) : ‖f z x‖ ≤ hf.C₀ * (1 + ‖z‖ + ‖x‖) ^ (1 : ℕ) := by
    refine (hf₀ z x).trans (mul_le_mul_of_nonneg_left ?_ hfC)
    have hx := japaneseBracket_add_le (0 : Space) x
    simp only [zero_add, japaneseBracket, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, Real.sqrt_one] at hx
    rw [pow_one]
    exact hx.trans (by linarith only [norm_nonneg z])
  have hqG (z x : Space) : ‖q z x‖ ≤ hq.C₀ * (1 + ‖z‖ + ‖x‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hq₀ z x
  have hqC := (norm_nonneg _).trans (hq₀ 0 0)
  have hrem := (memLp_weyl_pair_remainder (μ := μ) (ν := ν) (-1) hq hf (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by rwa [hm]) (by rwa [hm]) hv (v := v)
    ((hv₂.const_smul (1 : ℝ)).mono
      ((continuous_japaneseBracket_rpow (-1)).measurable.smul hv).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _), one_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
          (one_le_japaneseBracket x) (by norm_num))))).1
  filter_upwards [he, hrem] with x hx hxi
  change weylPairIntegral μ ν (weylPairTaylorAmplitude q f) v x =
    lowMeasuredWeylOp ρ s g v x at hx
  have hi := integrable_weyl_compose_integrand hq.measurable hf.measurable hv hqC hfC hqG hfG hvD
    (by simpa only [zero_add] using hmoment hμ) (hmoment hν) x
  let m (z : Space × Space) := x - (1 / 2 : ℝ) • (z.1 + z.2)
  let u (z : Space × Space) := v (x - (z.1 + z.2))
  have htI : Integrable (fun z ↦ weylPairTaylorAmplitude q f z (m z) * u z) (μ.prod ν) :=
    (hi.sub hxi).congr (.of_forall fun z ↦ by dsimp only [Pi.sub_apply, m, u, weylPairRemainderAmplitude]; ring)
  have hsum : weylFourierOp μ q (weylFourierOp ν f v) x =
      weylPairIntegral μ ν (weylPairTaylorAmplitude q f) v x +
        weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v x := by
    rw [weyl_fourier_op_comp hq.measurable hf.measurable hv hqC hfC hqG hfG hvD
      (by simpa only [zero_add] using hmoment hμ) (hmoment hν),
      weylPairIntegral, weylPairIntegral, ← integral_add htI hxi]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by dsimp only [m, u, weylPairRemainderAmplitude]; ring
  rw [hsum, hx]
  abel

/-- Apply the adjoint drift to the actual signed field and combine it with
its strong angular Fourier derivative. The terms on the right use the
projected physical carrier rows and the actual bracket and Taylor defects. -/
theorem hasDerivAt_low_signed_physical_rows_add_adjoint_drift
    {p : ℕ} {P g χ χ₀ θ H : ℝ → ℝ} {b : Fin 3 → ScalarCoordinates 3 → ℝ}
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → CT → ℝ}
    {c δ R : ℝ} {w : ScalarCoordinates 3 → ℂ}
    {lam : ℝ → Space → Space → ℝ} {ext : ℝ → Space → ℝ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (hH : ContDiff ℝ ∞ H) (hpos : ∀ t, 0 < H t) (hθ : ContDiff ℝ ∞ θ)
    (hbdef : b = fun i y ↦ b₀ i y.1 + b₁ i y) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hχ₀ : ContDiff ℝ 2 χ₀) (hR : ∀ s, R < s → χ₀ s = 0)
    :
    let hPc := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
    let μ := highSignedShiftMeasure
    let L := fun t ↦ highSignedShiftAmplitude (fun x ↦ (ext t x : ℂ))
      (fun y x ↦ ((lam t y x - ext t x : ℝ) : ℂ))
    let Q := fun (i j : Fin 2) t ↦ lowSignedWeylFrameAmplitude p hPc hgc χ
      (θ t) (H t) (lam t) (ext t) i j
    let dt := fun (f : ℝ → Space → Space → ℂ) t z x ↦ deriv (fun s ↦ f s z x) t
    (∀ (f : ℝ → Space → Space → ℂ) (m : ℕ),
      (f = L ∧ m = 1) ∨ ((∃ i j, Q i j = f) ∧ m = 0) →
      (∀ t, Measurable (Function.uncurry (f t)) ∧ Measurable (Function.uncurry (dt f t))) ∧
      (∀ k ≤ 1, ∀ a, ∃ r > 0, ∃ A : Space → ℝ,
        Integrable (fun z ↦ A z * (2 * J z) ^ (k + m)) μ ∧
        ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball a r, ∀ ξ,
          ‖f t z ξ‖ ≤ A z * J ξ ^ m ∧ ‖dt f t z ξ‖ ≤ A z * J ξ ^ m ∧
          ‖dt (dt f) t z ξ‖ ≤ A z * J ξ ^ m ∧
          DifferentiableAt ℝ (fun s ↦ f s z ξ) t ∧
          DifferentiableAt ℝ (fun s ↦ dt f s z ξ) t)) →
    let uv := physicalCarrierAmplitudes p P g H θ b c δ w
    let U := fun s t x ↦ carrierP χ₀ (H t) x • physicalCarrierAngularProfile s (t, x)
    let Ut := fun s t x ↦ U (scalarTimeDeriv s) t x +
      (deriv χ₀ (H t * J x) * (deriv H t * J x)) • physicalCarrierAngularProfile s (t, x)
    let u := fun y ↦ (uv y).1
    let v := fun y ↦ (uv y).2
    let Z : Fin 2 → ℝ → Space → ℂ := ![fun t ↦ weylFourierOp μ (L t) (U u t), U v]
    let Zt : Fin 2 → ℝ → Space → ℂ := ![fun t x ↦
      weylFourierOp μ (dt L t) (U u t) x + weylFourierOp μ (L t) (Ut u t) x, Ut v]
    let σ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    let d := lowAdjointDriftAmplitude b₀ b₁
    let D := fun t j x ↦ Zt j t x + Complex.I * weylFourierOp σ (d t) (Z j t) x
    Integrable (weylPairMoment (-1) (-1)) σ →
    Integrable (weylPairMoment (-1) (-1)) μ →
    (∀ t, WeylAmplitudeBounds (d t) 1) →
    (∀ t i j, WeylAmplitudeBounds (Q i j t) 0) →
    (∀ t j, Measurable (Z j t)) →
    (∀ t, ∃ B : ℝ, ∀ j x, ‖Z j t x‖ ≤ B) →
    (∀ t i j x, Integrable (fun z ↦ d t z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (Q i j t) (Z j t) (x - z)) σ) →
    (∀ t i j x, Integrable (fun z ↦ Q i j t z (x - (1 / 2 : ℝ) • z) * Zt j t (x - z)) μ) →
    (∀ t i j x, Integrable (fun z ↦ Q i j t z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp σ (d t) (Z j t) (x - z)) μ) →
    ∃ Y Yt : ℝ → Fin 2 → L²,
      (∀ t i, Y t i ∈ lowWeylFourierDomain ∧ Yt t i ∈ lowWeylFourierDomain) ∧
      (∀ t, HasDerivAt Y (Yt t) t) ∧
      (∀ t i, Y t i =ᵐ[volume] lowSignedWeylPhysicalField p hPc hgc χ χ₀ θ H b c δ w lam ext i t) ∧
      ∀ t i, (fun x ↦ Yt t i x + Complex.I * weylFourierOp σ (d t)
          (lowSignedWeylPhysicalField p hPc hgc χ χ₀ θ H b c δ w lam ext i t) x)
        =ᵐ[volume] fun x ↦ ∑ j,
          (weylFourierOp μ (dt (Q i j) t) (Z j t) x +
            weylPairIntegral σ μ (weylPairPoissonAmplitude (d t) (Q i j t)) (Z j t) x +
            weylFourierOp μ (Q i j t) (D t j) x +
            Complex.I * weylCommutatorRemainder σ μ (d t) (Q i j t) (Z j t) x) := by
  subst b
  intro hPc hgc μ L Q dt hj uv U Ut u v Z Zt σ d D hσ hμ hd hq hZ hB hY hZt hDZ
  obtain ⟨Y, Yt, _, hdom, hrep, htRep, ht⟩ :=
    hasDerivAt_low_signed_physical_rows (c := c) (δ := δ) (χ := χ)
      (lam := lam) (ext := ext) hP hg hH hpos hθ hb hw hwc hχ₀ hR hj
  refine ⟨Y, Yt, hdom, ht, hrep, fun t i ↦ ?_⟩
  obtain ⟨B, hBt⟩ := hB t
  filter_upwards [htRep t i] with x hx
  rw [hx]
  exact low_signed_frame_row_add_adjoint_drift (hd t) (hq t i) hσ hμ (hZ t) hBt x
    (fun j ↦ hY t i j x) (fun j ↦ hZt t i j x) (fun j ↦ hDZ t i j x)

/-- If an order-zero localization kills the constant and first terms of a
composed order-one row, the actual ordered action tends to zero on escaping
inputs. This controls the order-one cutoff discrepancies once their
constant and first symbols have been identified. -/
theorem tendsto_low_signed_order_one_comp_of_taylor_symbol_zero
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → FT → ℂ}
    {A : Space × Space → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ n, Measurable (fun ax : ℝ × Space × Space ↦ q n ax.1 ax.2.1 ax.2.2))
    (hf : ∀ n, Measurable (fun ax : ℝ × Space × Space ↦ f n ax.1 ax.2.1 ax.2.2))
    (ht : ∀ n t, Measurable (Function.uncurry (weylPairTaylorAmplitude (q n t) (f n t))))
    (hm : ∀ n, Measurable (Function.uncurry (fun t ↦
      Function.uncurry (weylPairRemainderAmplitude (q n t) (f n t)))))
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hA : Measurable A) (hAi : Integrable A (μ.prod ν)) (hA₀ : ∀ z, 0 ≤ A z)
    (hAs : Integrable (fun z ↦ A z * (2 * J (z.1 + z.2))) (μ.prod ν))
    (hAb : ∀ n t z ξ, ‖weylPairTaylorAmplitude (q n t) (f n t) z ξ‖ ≤ A z * J ξ)
    (hb : ∀ n, ∀ᵐ t ∂τ,
      ∃ (Q : WeylAmplitudeBounds (q n t) 0) (F : WeylAmplitudeBounds (f n t) 1),
        ((Q.C₂ * F.C₀ + Q.C₀ * F.C₂) / 8 + Q.C₁ * F.C₁ / 4) *
          ((∫ z, weylPairMoment (-1) (-1) z ∂μ) * ∫ z, weylPairMoment (-1) (-1) z ∂ν) ≤ C)
    (hzero : ∀ n, ∀ᵐ t ∂τ, ∀ y ξ, weylPairShiftSymbol μ ν
      (weylPairTaylorAmplitude (q n t) (f n t)) y ξ = 0)
    (hu : ∀ n, Measurable (u n)) (hEsc : free_of_bounded_frequencies (τ.prod volume) u)
    (hweight : ∀ n, ∀ᵐ t ∂τ, MemLp (fun x ↦ J x • u n (t, x)) 2 volume)
    (hB : ∀ n, ∀ᵐ t ∂τ, ∃ B : ℝ, ∀ x, ‖u n (t, x)‖ ≤ B) :
    let F := fun n (ax : FT) ↦ weylFourierOp μ (q n ax.1)
      (weylFourierOp ν (f n ax.1) (fun x ↦ u n (ax.1, x))) ax.2
    (∀ n, MemLp (F n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (F n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro F
  let R := fun n ↦ lowWeylPairRemainder μ ν (q n) (f n) (u n)
  have hRm (n : ℕ) : Measurable (R n) :=
    measurable_lowMeasuredWeylOp (μ := μ.prod ν) (s := fun z : Space × Space ↦ z.1 + z.2)
      (q := fun t ↦ weylPairRemainderAmplitude (q n t) (f n t))
      (measurable_fst.add measurable_snd) (hm n) (hu n)
  have hFm (n : ℕ) : Measurable (F n) :=
    measurable_timeWeylShiftIntegral (ν := μ) (hq n)
      (measurable_timeWeylShiftIntegral (ν := ν) (hf n) (hu n))
  have he (n : ℕ) : F n =ᵐ[τ.prod volume] R n := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hFm n) (hRm n))).mpr
    filter_upwards [hb n, hzero n, hweight n, hB n] with t ⟨Q, P, _⟩ hzt hwt ⟨B, hBt⟩
    have hslice : Measurable (fun x : Space ↦ u n (t, x)) :=
      (hu n).comp (measurable_const.prodMk measurable_id)
    have ht₂ : MemLp (fun x ↦ u n (t, x)) 2 volume :=
      hwt.mono hslice.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos x).le]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket x))
    have ha := ae_low_signed_order_one_product_sub_quantized
      (ρ := μ.prod ν) (g := fun _ _ ↦ 0)
      (B := fun _ ↦ 0) Q P hμ hν (measurable_fst.add measurable_snd)
      measurable_const (ht n t) hA hAi hA₀ hAs (hAb n t)
      measurable_const (integrable_zero _ _ _) (fun _ ↦ le_rfl)
      (by simp only [zero_mul]; exact integrable_zero _ _ _)
      (fun _ _ ↦ by simp only [norm_zero, zero_mul]; exact le_rfl)
      (fun y ξ ↦ by simpa only [mul_zero, integral_zero] using hzt y ξ)
      hslice ht₂ hwt hBt
    filter_upwards [ha] with x hx
    simpa only [F, R, lowWeylPairRemainder, lowMeasuredWeylOp, zero_mul, integral_zero, sub_zero] using hx
  have hWeight := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (show (-1 : ℝ) < 0 by norm_num) hEsc.1 hEsc.2.1).mp hEsc
  have hr (n : ℕ) := memLp_low_weyl_pair_remainder (μ := μ) (ν := ν)
    (by norm_num [mem_Icc] : (0 : ℝ) ∈ Icc (-2 : ℝ) 3)
    (by norm_num [mem_Icc] : (1 : ℝ) ∈ Icc (-2 : ℝ) 3) (by norm_num)
    hμ hν (hu n) (memLp_spatialFourierWeight_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num) (hEsc.1 n)).1
    (hm n) hC (hb n)
  refine ⟨fun n ↦ (hr n).1.ae_eq (he n).symm, ?_⟩
  have hR : Tendsto (fun n ↦ lpNorm (R n) 2 (τ.prod volume)) atTop (𝓝 0) :=
    tendsto_lpNorm_metric_remainder_zero (.of_forall fun n ↦ (hr n).2) hWeight
  exact hR.congr' (.of_forall fun n ↦ by simp only [← toReal_eLpNorm, eLpNorm_congr_ae (he n)])

/-- When one synthesized factor vanishes in a phase-space neighborhood,
both terms of the first midpoint expansion vanish at the center. This
also applies at the boundary of a left localization lying inside an open
plateau. -/
theorem weylPairShiftSymbol_taylor_eq_zero_of_eventually_zero
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} (y ξ : Space)
    (hq : Integrable (fun z ↦ radianPhase y z * q z ξ) μ)
    (hf : Integrable (fun z ↦ radianPhase y z * f z ξ) ν)
    (hB : Integrable (fun z ↦ radianPhase y (z.1 + z.2) *
      weylPairPoissonAmplitude q f z ξ) (μ.prod ν))
    (hqξ : ∀ e, Integrable (signedFrequencyJet q y ξ e) μ)
    (hqy : ∀ e, Integrable (signedSpaceJet q y ξ e) μ)
    (hfξ : ∀ e, Integrable (signedFrequencyJet f y ξ e) ν)
    (hfy : ∀ e, Integrable (signedSpaceJet f y ξ e) ν) :
    let Q := fun x : Space × Space ↦ weylShiftSymbol μ q x.1 x.2
    let F := fun x : Space × Space ↦ weylShiftSymbol ν f x.1 x.2
    (∀ e, fderiv ℝ Q (y, ξ) (0, e) = ∫ z, signedFrequencyJet q y ξ e z ∂μ) →
    (∀ e, fderiv ℝ Q (y, ξ) (e, 0) = ∫ z, signedSpaceJet q y ξ e z ∂μ) →
    (∀ e, fderiv ℝ F (y, ξ) (0, e) = ∫ z, signedFrequencyJet f y ξ e z ∂ν) →
    (∀ e, fderiv ℝ F (y, ξ) (e, 0) = ∫ z, signedSpaceJet f y ξ e z ∂ν) →
    (Q =ᶠ[𝓝 (y, ξ)] (fun _ ↦ 0)) ∨ (F =ᶠ[𝓝 (y, ξ)] (fun _ ↦ 0)) →
    weylPairShiftSymbol μ ν (weylPairTaylorAmplitude q f) y ξ = 0 := by
  intro Q F hQξ hQy hFξ hFy hloc
  rw [weylPairShiftSymbol_taylor_eq_mul_add_poisson q f y ξ hq hf hB,
    weyl_pair_poisson_eq_neg_highSignedHamilton y ξ hqξ hqy hfξ hfy hQξ hQy hFξ hFy]
  change Q (y, ξ) * F (y, ξ) + _ * -highSignedHamilton F Q (y, ξ) = _
  rcases hloc with h | h
  · have hd : fderiv ℝ Q (y, ξ) = 0 := h.fderiv_eq.trans (fderiv_const_apply 0)
    simp [h.eq_of_nhds, highSignedHamilton, hd]
  · have hd : fderiv ℝ F (y, ξ) = 0 := h.fderiv_eq.trans (fderiv_const_apply 0)
    simp [h.eq_of_nhds, highSignedHamilton, hd]

private theorem fderiv_scalarSliceMap_spatial {w : CT → ℂ}
    (hw : Differentiable ℝ w) (a : ℝ) (y : Space) (i : Fin 3) :
    fderiv ℝ (w ∘ scalarSliceMap a) y (EuclideanSpace.single i 1) =
      fderiv ℝ w (scalarSliceMap a y) (scalarSpatialDirection i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let L := (0 : Space →L[ℝ] ℝ).prod e.toContinuousLinearMap
  have hs : HasFDerivAt (scalarSliceMap a) L y :=
    (hasFDerivAt_const a y).prodMk e.hasFDerivAt
  have hd : L (EuclideanSpace.single i 1) = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
    rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
  rw [((hw _).hasFDerivAt.comp y hs).fderiv, ContinuousLinearMap.comp_apply, hd]

local notation "Sch" => 𝓢(Space, ℂ)

/-- The physical metric in the complex adjoint equation acts on each
Fourier slice by the Schwartz divergence-form metric. -/
theorem positiveMetricDivergence_eq_complex_physical_slice
    {g : Fin 3 → Fin 3 → CT → ℝ} {v : CT → ℂ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hv : ContDiff ℝ ∞ v)
    (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sch) (w : Sch)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (scalarSliceMap a y) : ℂ) = g₀ i j + g₁ i j y)
    (hw : (w : Space → ℂ) = v ∘ scalarSliceMap a) (y : Space) :
    positiveMetricDivergence g₀ g₁ w y = scalarDivergenceOperator g v (scalarSliceMap a y) := by
  let F (i : Fin 3) := ∑ j, g i j • fun x ↦ fderiv ℝ v x (scalarSpatialDirection j)
  have hdv : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have hF i : Differentiable ℝ (F i) :=
    Differentiable.sum fun j _ ↦ ((hg i j).differentiable (by simp)).smul
      ((hdv.clm_apply (contDiff_const (c := scalarSpatialDirection j))).differentiable (by simp))
  have hd (j : Fin 3) (x : Space) :
      metricCoordDeriv j w x = fderiv ℝ v (scalarSliceMap a x) (scalarSpatialDirection j) := by
    rw [metricCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv, hw]
    exact fderiv_scalarSliceMap_spatial (hv.differentiable (by simp)) a x j
  let W (i j : Fin 3) := g₀ i j • metricCoordDeriv j w +
    schwartzMul (g₁ i j) (metricCoordDeriv j w)
  have hWi (i : Fin 3) : ((∑ j, W i j : Sch) : Space → ℂ) = F i ∘ scalarSliceMap a := by
    funext x
    simp only [W, F, Function.comp_apply, Finset.sum_apply, sum_apply, add_apply,
      smul_apply, Pi.smul_apply', schwartzMul_apply, smul_eq_mul, ← add_mul, ← hg₁,
      Complex.real_smul, hd]
  have hwi (i : Fin 3) :
      (∑ j, metricCoordDeriv i (W i j)) y =
        fderiv ℝ (F i) (scalarSliceMap a y) (scalarSpatialDirection i) := by
    have hsum : ∑ j, metricCoordDeriv i (W i j) = metricCoordDeriv i (∑ j, W i j) := by
      unfold metricCoordDeriv
      exact (map_sum (lineDerivOpCLM ℂ Sch (EuclideanSpace.single i (1 : ℝ))) _ _).symm
    rw [hsum, metricCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv, hWi]
    exact fderiv_scalarSliceMap_spatial (hF i) a y i
  have hm : positiveMetricDivergence g₀ g₁ w = -(∑ i, ∑ j, metricCoordDeriv i (W i j)) := by
    rw [positiveMetricDivergence_eq_sum_of_symmetric _ _ _ hsym]
    have hlin (i j : Fin 3) : metricCoordDeriv i (W i j) =
        g₀ i j • metricCoordDeriv i (metricCoordDeriv j w) +
          metricCoordDeriv i (schwartzMul (g₁ i j) (metricCoordDeriv j w)) := by
      let D := lineDerivOpCLM ℂ Sch (EuclideanSpace.single i (1 : ℝ))
      change D _ = _
      simp only [W, map_add, map_smul]
      rfl
    simp only [hlin, neg_smul, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, neg_add]
  rw [hm, neg_apply, sum_apply]
  simp only [hwi, scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply, F]

/-- The unitary angular transform of the physical metric agrees with
the transform of its Schwartz representative. -/
theorem physicalCarrierAngularProfile_scalarDivergenceOperator
    {g : Fin 3 → Fin 3 → CT → ℝ} {v : CT → ℂ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hv : ContDiff ℝ ∞ v)
    (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sch) (w : Sch)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (scalarSliceMap a y) : ℂ) = g₀ i j + g₁ i j y)
    (hw : (w : Space → ℂ) = v ∘ scalarSliceMap a) (x : Space) :
    physicalCarrierAngularProfile (scalarDivergenceOperator g v) (a, x) =
      unitaryAngularFourier (positiveMetricDivergence g₀ g₁ w) x := by
  obtain ⟨ξ, rfl⟩ := adjointAngularFrequency.surjective x
  rw [unitaryAngularFourier_apply, angularFourier, adjointAngularFrequency_apply,
    inv_smul_smul₀ Real.two_pi_pos.ne']
  have he : (positiveMetricDivergence g₀ g₁ w : Space → ℂ) =
      scalarDivergenceOperator g v ∘ scalarSliceMap a :=
    funext (positiveMetricDivergence_eq_complex_physical_slice hg hv a g₀ g₁ w hsym hg₁ hw)
  rw [he]
  change physicalCarrierAngularProfile (scalarDivergenceOperator g v)
    (adjointAngularCoordinates (a, ξ)) = _
  simp only [physicalCarrierAngularProfile, adjointAngularProfile, Pi.smul_apply,
    Function.comp_apply, MeasurableEquiv.symm_apply_apply, Complex.real_smul,
    scalarSpatialFourier]

/-- The projected divergence term in the adjoint carrier equations is the
actual square of the metric Weyl action, with the explicit multiplication
correction, midpoint defect and moving-cutoff commutator. -/
theorem physical_low_projected_metric_eq_weyl_square
    {g : Fin 3 → Fin 3 → CT → ℝ} {v : CT → ℂ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hv : ContDiff ℝ ∞ v)
    (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sch) (w w₀ : Sch)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (scalarSliceMap a y) : ℂ) = g₀ i j + g₁ i j y)
    (hw : (w : Space → ℂ) = v ∘ scalarSliceMap a)
    (H : ℝ) (χ : ℝ → ℝ)
    (hproj : ∀ x, unitaryAngularFourier w₀ x = (carrierP χ H x : ℂ) * unitaryAngularFourier w x)
    (b : Space → Sch) (L : Space → ℂ)
    {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1)
    {ρ : Space → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hρi : Integrable ρ)
    (hμ : Integrable (fun z ↦ (2 * J z) ^ (6 : ℕ))
      (Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))
    (hatom : ∀ η, q 0 η = L η)
    (hdensity : ∀ z ≠ 0, ∀ η, ρ z • q z η =
      (Real.sqrt angularFourierJacobian : ℂ) * unitaryAngularFourier (b η) z)
    (hconstant : ∀ η, L η ^ 2 = 1 + ∑ i : Fin 3, ∑ j : Fin 3,
      g₀ i j * (η.ofLp i : ℂ) * (η.ofLp j : ℂ))
    (hsquare : ∀ η y : Space, (L η + b η y) ^ 2 = L η ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, ((η.ofLp i : ℂ) * (η.ofLp j : ℂ)) * g₁ i j y)
    (x : Space) :
    let μ := Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    carrierP χ H x • physicalCarrierAngularProfile (scalarDivergenceOperator g v) (a, x) =
      weylFourierOp μ q (weylFourierOp μ q (unitaryAngularFourier w₀)) x +
      (unitaryAngularFourier (positiveMetricCorrection g₁ w₀) x -
        weylPairIntegral μ μ (weylSquareRemainderAmplitude q) (unitaryAngularFourier w₀) x) -
      ∑ i : Fin 3, ∑ j : Fin 3,
        lowCarrierCommutator volume H χ (lowCarrierMetricAmplitude (g₁ i j) i j)
          (unitaryAngularFourier w) x := by
  intro μ
  rw [physicalCarrierAngularProfile_scalarDivergenceOperator hg hv a g₀ g₁ w hsym hg₁ hw]
  have hc := fourier_positiveMetricDivergence_carrierP_sub g₀ g₁ H χ w w₀ hproj x
  have hsq := fourier_positiveMetric_sub_weyl_square g₀ g₁ b L w₀ x hq hρ hρ₀ hρi hμ
    hatom hdensity hconstant hsquare
  simp only [Complex.real_smul]
  linear_combination hc + hsq

/-- The compactly extended lower matrix of the physical signed generator,
with its exterior multiplier synthesized at the shift atom. -/
@[expose] def lowSignedPhysicalCorrectionAmplitude
    (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (χ : ℝ → ℝ) (θ H δ c : ℝ) (lam rate : Space → Space → ℝ)
    (ext extRate : Space → ℝ) (i j : Fin 2) : Space → Space → ℂ :=
  let C := fun k r ↦ χ k • lowSignedWeylCorrection
    (oscillatorRegularHillFrame p hP hg) θ k r δ c
  let e := fun ξ ↦ C (H * ext ξ) (extRate ξ) i j
  highSignedShiftAmplitude e (fun y ξ ↦ C (H * lam y ξ) (rate y ξ) i j - e ξ)

/-- The lower matrix amplitude synthesizes the conjugated damping and the
transported frequency derivative of the actual inverse Hill frame. -/
theorem weylShiftSymbol_lowSignedPhysicalCorrectionAmplitude
    (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (χ : ℝ → ℝ) (θ H δ c : ℝ) (lam rate : Space → Space → ℝ)
    (ext extRate : Space → ℝ) (i j : Fin 2) (y ξ : Space) :
    let C := fun k r ↦ χ k • lowSignedWeylCorrection
      (oscillatorRegularHillFrame p hP hg) θ k r δ c
    let e := fun ξ ↦ C (H * ext ξ) (extRate ξ) i j
    ContDiff ℝ 8 (fun z ↦ C (H * lam z ξ) (rate z ξ) i j - e ξ) →
    HasCompactSupport (fun z ↦ C (H * lam z ξ) (rate z ξ) i j - e ξ) →
    weylShiftSymbol highSignedShiftMeasure
      (lowSignedPhysicalCorrectionAmplitude p hP hg χ θ H δ c lam rate ext extRate i j) y ξ =
        C (H * lam y ξ) (rate y ξ) i j := by
  intro C e hd hs
  exact (weylShiftSymbol_highSignedShiftAmplitude e y ξ hd hs).2.trans (by ring)

end
end NLW
