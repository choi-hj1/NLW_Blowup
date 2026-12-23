module

public import NLW.Scalar.JoinCycles
public import NLW.Scalar.JoinSplit
public import NLW.Scalar.JoinFirstMoment
public import NLW.Scalar.JoinKernelWeak

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical spatial brackets for the logarithmic join

The multiplier and the near/far partition use angular frequency. Mathlib
uses cycles in both Fourier integrals. A coordinate derivative contributes
(2π i η_j) at cycles frequency (η), and (i ξ_j) at angular frequency
(ξ = 2π η). The coefficient convolution density is
the cycles transform of the coefficient at `z / (2π)` times `(2π)⁻³`.
-/

public section

namespace NLW

open LineDeriv MeasureTheory Set
open scoped ContDiff FourierTransform LineDeriv RealInnerProductSpace SchwartzMap Topology

local notation "τ" => (2 * Real.pi)
local notation "ST" => (ℝ × Space)

/-- A spatial differential monomial of order at most two. -/
inductive JoinSpatialMonomial
  | zero
  | first (i : Fin 3)
  | second (i k : Fin 3)

/-- The constant-coefficient spatial differential operator in physical coordinates. -/
@[expose] noncomputable def JoinSpatialMonomial.apply (d : JoinSpatialMonomial)
    (u : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  match d with
  | .zero => u
  | .first i => ∂_{EuclideanSpace.single i (1 : ℝ)} u
  | .second i k => ∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single k (1 : ℝ)} u)

/-- The angular-frequency input symbol of the spatial differential monomial. -/
@[expose] noncomputable def JoinSpatialMonomial.symbol (d : JoinSpatialMonomial) (ξ : Space) : ℂ :=
  match d with
  | .zero => 1
  | .first i => Complex.I * (ξ i : ℂ)
  | .second i k => (Complex.I * (ξ i : ℂ)) * (Complex.I * (ξ k : ℂ))

private theorem coord_inv_smul (ξ : Space) (i : Fin 3) :
    (((τ⁻¹ • ξ : Space) i : ℝ) : ℂ) = (τ : ℂ)⁻¹ * (ξ i : ℂ) := by
  change ((τ⁻¹ * ξ i : ℝ) : ℂ) = _
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- The coordinate Fourier rules of `JoinCycles` in angular frequency. -/
theorem JoinSpatialMonomial.angularFourier_apply (d : JoinSpatialMonomial)
    (u : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (d.apply u) ξ = d.symbol ξ * angularFourier u ξ := by
  have hτ : (τ : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
  cases d with
  | zero => simp [JoinSpatialMonomial.apply, JoinSpatialMonomial.symbol]
  | first i =>
      rw [JoinSpatialMonomial.apply, JoinSpatialMonomial.symbol, angularFourier,
        ← SchwartzMap.fourier_coe, fourier_schwartz_coord_deriv_apply, coord_inv_smul]
      rw [angularFourier, ← SchwartzMap.fourier_coe, Complex.real_smul]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp
  | second i k =>
      rw [JoinSpatialMonomial.apply, JoinSpatialMonomial.symbol, angularFourier,
        ← SchwartzMap.fourier_coe, fourier_schwartz_coord_deriv_apply,
        fourier_schwartz_coord_deriv_apply, coord_inv_smul, coord_inv_smul]
      rw [angularFourier, ← SchwartzMap.fourier_coe, Complex.real_smul, Complex.real_smul]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp

/-- In the angular shift integral against volume the coefficient is the
cycles transform at `z / (2π)` times the Jacobian `(2π)⁻³`. -/
theorem joinCoefficientDensity_cycles (c : Space → ℂ) (a : ℝ) (z : Space) :
    joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a z =
      (τ ^ (3 : ℕ))⁻¹ • 𝓕 c (τ⁻¹ • z) := by
  simp only [joinCoefficientDensity, sub_zero, angularFourier]

/-- Multiplying an integrable coefficient by a Schwartz function gives the
convolution of their cycles transforms, pointwise in frequency. -/
theorem fourier_integrable_mul_schwartz {c : Space → ℂ} (hc : Integrable c)
    (v : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (fun x ↦ c x * v x) ξ =
      complexConvolution (𝓕 c) (𝓕 (v : Space → ℂ)) ξ := by
  let w := fourierModulation (-(τ • ξ)) v
  have hw (x : Space) : w x = Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) * v x := by
    rw [fourierModulation_apply, fourierPlaneWave, inner_neg_left, real_inner_smul_left,
      real_inner_comm ξ x]
    push_cast
    ring_nf
  have hs : (∫ x, c x * w x) = ∫ z, 𝓕 c z * 𝓕⁻ (w : Space → ℂ) z := by
    have hswap' := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := volume) (ν := volume) (L := innerₗ Space)
      Real.continuous_fourierChar continuous_inner hc (𝓕⁻ w : 𝓢(Space, ℂ)).integrable
    rw [flip_innerₗ] at hswap'
    change (∫ z, 𝓕 c z * (𝓕⁻ w : 𝓢(Space, ℂ)) z) =
      ∫ x, c x * 𝓕 (↑(𝓕⁻ w : 𝓢(Space, ℂ)) : Space → ℂ) x at hswap'
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] at hswap'
    rw [← SchwartzMap.fourierInv_coe]
    exact hswap'.symm
  have hw' (z : Space) : 𝓕⁻ (w : Space → ℂ) z = 𝓕 (v : Space → ℂ) (ξ - z) := by
    dsimp only [w]
    rw [Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe,
      fourier_fourierModulation_apply, smul_neg, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne',
      one_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, SchwartzMap.fourier_coe]
  rw [Real.fourier_eq', complexConvolution, ← show (∫ z, 𝓕 c z * 𝓕⁻ (w : Space → ℂ) z) =
    ∫ z, 𝓕 c z * 𝓕 (v : Space → ℂ) (ξ - z) from integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [hw']), ← hs]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hw, smul_eq_mul]; ring)

/-- Physical multiplication transforms to angular convolution with the normalized
coefficient density. -/
theorem angularFourier_integrable_mul_eq_joinCoefficientDensity
    {c : Space → ℂ} (hc : Integrable c) (u : 𝓢(Space, ℂ)) (a : ℝ) (ξ : Space) :
    angularFourier (fun x ↦ c x * u x) ξ =
      complexConvolution (joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a)
        (angularFourier u) ξ := by
  rw [angularFourier, fourier_integrable_mul_schwartz hc]
  symm
  calc
    _ = (τ ^ (3 : ℕ))⁻¹ •
        ∫ z : Space, 𝓕 c (τ⁻¹ • z) *
          𝓕 (u : Space → ℂ) (τ⁻¹ • ξ - τ⁻¹ • z) := by
      rw [← integral_smul]
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        dsimp only
        rw [joinCoefficientDensity_cycles, angularFourier, smul_sub, smul_mul_assoc]
    _ = _ := by
      let f : Space → ℂ := fun z ↦ 𝓕 c z * 𝓕 (u : Space → ℂ) (τ⁻¹ • ξ - z)
      have he := Measure.integral_comp_smul_of_nonneg volume
        (fun z : Space ↦ f (τ⁻¹ • z)) τ (hR := Real.two_pi_pos.le)
      simpa only [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul,
        finrank_euclideanSpace_fin, f, complexConvolution] using he.symm

/-- For a Schwartz coefficient the same angular convolution formula follows
directly from the integrable-coefficient identity. -/
theorem angularFourier_schwartz_mul_eq_joinCoefficientDensity
    (c u : 𝓢(Space, ℂ)) (a : ℝ) (ξ : Space) :
    angularFourier (fun x ↦ c x * u x) ξ =
      complexConvolution (joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a)
        (angularFourier u) ξ :=
  angularFourier_integrable_mul_eq_joinCoefficientDensity c.integrable u a ξ

/-- The physical bracket `[c D, J]` of a differential monomial with the
untruncated joining multiplier. Here `J` uses the angular-frequency symbol
`joinSymbol` at the fixed time. -/
@[expose] noncomputable def joinPhysicalSpatialBracket (h δ a : ℝ) (d : JoinSpatialMonomial)
    (c u : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  let J := angularFourierMultiplier (fun ξ ↦ (joinSymbol h δ (a, ξ) : ℂ))
  let T := fun v ↦ SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) c (d.apply v)
  T (J u) - J (T u)

private theorem joinSlice_hasTemperateGrowth {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) :
    (fun ξ : Space ↦ (joinSymbol h δ (a, ξ) : ℂ)).HasTemperateGrowth := by
  rw [← funext (joinSymbolSchwartz_apply h δ a hh ha)]
  exact (joinSymbolSchwartz h δ a hh ha).hasTemperateGrowth

/-- The angular transform of the physical bracket is the exact convolution
commutator used by `JoinSplit`. The coefficient and input profiles are held
constant in the time argument, since the identity is on one spatial slice. -/
theorem angularFourier_joinPhysicalSpatialBracket {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (c u : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (joinPhysicalSpatialBracket h δ a d c u) ξ =
      joinSpatialCommutator h δ a (fun z ↦ joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a z.2)
        (fun z ↦ angularFourier u z.2) d.symbol ξ := by
  let J := angularFourierMultiplier (fun ξ ↦ (joinSymbol h δ (a, ξ) : ℂ))
  let T := fun v ↦ SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) c (d.apply v)
  have hT (v : 𝓢(Space, ℂ)) : (T v : Space → ℂ) = fun x ↦ c x * d.apply v x :=
    funext (SchwartzMap.pairing_apply_apply (ContinuousLinearMap.mul ℂ ℂ) c (d.apply v))
  have hg := joinSlice_hasTemperateGrowth hh ha
  have h₁ : angularFourier (d.apply (J u)) =
      fun η ↦ d.symbol η * ((joinSymbol h δ (a, η) : ℂ) * angularFourier u η) := by
    funext η
    rw [d.angularFourier_apply, angularFourier_angularFourierMultiplier_apply hg]
  have h₂ : angularFourier (d.apply u) = fun η ↦ d.symbol η * angularFourier u η :=
    funext (d.angularFourier_apply u)
  change angularFourier (T (J u) - J (T u)) ξ = _
  have hsub : angularFourier (T (J u) - J (T u)) ξ =
      angularFourier (T (J u)) ξ - angularFourier (J (T u)) ξ := by
    change 𝓕 (↑(T (J u) - J (T u)) : Space → ℂ) (τ⁻¹ • ξ) =
      𝓕 (↑(T (J u)) : Space → ℂ) (τ⁻¹ • ξ) - 𝓕 (↑(J (T u)) : Space → ℂ) (τ⁻¹ • ξ)
    rw [← SchwartzMap.fourier_coe (T (J u) - J (T u)), ← SchwartzMap.fourier_coe (T (J u)),
      ← SchwartzMap.fourier_coe (J (T u)), FourierTransform.fourier_sub]
    rfl
  rw [hsub, angularFourier_angularFourierMultiplier_apply hg, hT, hT,
    angularFourier_schwartz_mul_eq_joinCoefficientDensity c _ a,
    angularFourier_schwartz_mul_eq_joinCoefficientDensity c _ a, h₁, h₂]
  rfl

private theorem integrable_angular_convolution_integrand {c : Space → ℂ}
    (hc : Integrable c) (v : 𝓢(Space, ℂ)) (a : ℝ) (ξ : Space) :
    Integrable (fun z ↦ joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a z *
      angularFourier v (ξ - z)) := by
  have hv : Integrable (angularFourier v) := by
    unfold angularFourier
    rw [← SchwartzMap.fourier_coe]
    have hi : Integrable (𝓕 v : 𝓢(Space, ℂ)) := (𝓕 v).integrable
    exact hi.comp_smul (inv_ne_zero Real.two_pi_pos.ne')
  have hv' : Integrable (fun z : Space ↦ angularFourier v (ξ - z)) :=
    ((volume : Measure Space).measurePreserving_sub_left ξ).integrable_comp_of_integrable hv
  have hc' : Continuous (𝓕 c) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hc
  simp_rw [joinCoefficientDensity_cycles]
  have hm : Continuous (fun z : Space ↦ (τ ^ (3 : ℕ))⁻¹ • 𝓕 c (τ⁻¹ • z)) :=
    (hc'.comp (continuous_id.const_smul (τ⁻¹ : ℝ))).const_smul ((τ ^ (3 : ℕ))⁻¹ : ℝ)
  apply hv'.bdd_mul hm.aestronglyMeasurable
  refine .of_forall (fun z ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm c _) (norm_nonneg _)

private theorem join_spatial_commutator_split_of_integrable {h δ a : ℝ} {c u p : Space → ℂ}
    (ξ : Space)
    (h₁ : Integrable (fun z ↦ c z * (p (ξ - z) * ((joinSymbol h δ (a, ξ - z) : ℂ) * u (ξ - z)))))
    (h₂ : Integrable (fun z ↦ c z * (p (ξ - z) * u (ξ - z)))) :
    joinSpatialCommutator h δ a (fun x ↦ c x.2) (fun x ↦ u x.2) p ξ =
      backwardFourierShift volume c (joinNearShift h δ a p) u ξ +
        joinFarCommutator h δ (fun x ↦ c x.2) (fun x ↦ u x.2) (fun _ _ ↦ p) (a, ξ) := by
  let E : Set Space := {z | japaneseBracket (ξ - z) / 2 ≤ japaneseBracket ξ ∧
    japaneseBracket ξ ≤ 2 * japaneseBracket (ξ - z)}
  let F : Space → ℂ := fun z ↦
    c z * (p (ξ - z) * ((joinSymbol h δ (a, ξ - z) : ℂ) * u (ξ - z))) -
      (joinSymbol h δ (a, ξ) : ℂ) * (c z * (p (ξ - z) * u (ξ - z)))
  have hE : MeasurableSet E := by
    have hj := lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_const.sub measurable_id : Measurable (fun z : Space ↦ ξ - z))
    exact (measurableSet_le (hj.div_const 2) measurable_const).inter
      (measurableSet_le measurable_const (hj.const_mul 2))
  have hF : Integrable F := h₁.sub (h₂.const_mul _)
  have hfar (z : Space) : JoinFar ξ (ξ - z) ↔ z ∉ E := by
    change _ ↔ ¬ (_ / 2 ≤ _ ∧ _ ≤ 2 * _)
    simp only [JoinFar, not_and_or, not_le, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      mul_comm (japaneseBracket ξ) 2, or_comm]
  have hn : backwardFourierShift volume c (joinNearShift h δ a p) u ξ =
      ∫ z, E.indicator F z := by
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    change joinNearShift h δ a p ξ (ξ - z) * (c z * u (ξ - z)) = _
    by_cases hz : z ∈ E
    · have hb : japaneseBracket (ξ - z) / 2 ≤ japaneseBracket ξ ∧
          japaneseBracket ξ ≤ 2 * japaneseBracket (ξ - z) := hz
      rw [indicator_of_mem hz, joinNearShift, ite_eq_left hb, Complex.ofReal_sub]
      dsimp only [F]
      ring
    · have hb : ¬ (japaneseBracket (ξ - z) / 2 ≤ japaneseBracket ξ ∧
          japaneseBracket ξ ≤ 2 * japaneseBracket (ξ - z)) := hz
      rw [indicator_of_notMem hz, joinNearShift, ite_eq_right hb, zero_mul]
  have hf : joinFarCommutator h δ (fun x ↦ c x.2) (fun x ↦ u x.2) (fun _ _ ↦ p) (a, ξ) =
      ∫ z, Eᶜ.indicator F z := by
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    change {y : Space × Space | JoinFar y.1 y.2}.indicator
      (fun y ↦ p y.2 * ((joinSymbol h δ (a, y.2) - joinSymbol h δ (a, y.1) : ℝ) : ℂ))
      (ξ, ξ - z) * (c z * u (ξ - z)) = _
    by_cases hz : z ∈ E
    · have hz' : (ξ, ξ - z) ∉ {y : Space × Space | JoinFar y.1 y.2} :=
        fun hy ↦ (hfar z).mp hy hz
      rw [indicator_of_notMem hz', indicator_of_notMem (show z ∉ Eᶜ from not_not_intro hz), zero_mul]
    · have hz' : (ξ, ξ - z) ∈ {y : Space × Space | JoinFar y.1 y.2} :=
        (hfar z).mpr hz
      rw [indicator_of_mem hz', indicator_of_mem (show z ∈ Eᶜ from hz), Complex.ofReal_sub]
      dsimp only [F]
      ring
  rw [hn, hf, ← integral_add (hF.indicator hE) (hF.indicator hE.compl),
    joinSpatialCommutator, complexConvolution, complexConvolution, ← integral_const_mul,
    ← integral_sub h₁ (h₂.const_mul _)]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  change F z = E.indicator F z + Eᶜ.indicator F z
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz, indicator_of_notMem (show z ∉ Eᶜ from not_not_intro hz), add_zero]
  · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ Eᶜ from hz), zero_add]

/-- The physical bracket equals the precise near and far integrals of
`JoinSplit` at every angular output frequency. The two convolution terms
are integrable on Schwartz slices. -/
theorem angularFourier_joinPhysicalSpatialBracket_split {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (c u : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (joinPhysicalSpatialBracket h δ a d c u) ξ =
      backwardFourierShift volume (joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a)
        (joinNearShift h δ a d.symbol) (angularFourier u) ξ +
      joinFarCommutator h δ (fun z ↦ joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a z.2)
        (fun z ↦ angularFourier u z.2) (fun _ _ ↦ d.symbol) (a, ξ) := by
  rw [angularFourier_joinPhysicalSpatialBracket hh ha]
  apply join_spatial_commutator_split_of_integrable
  · let J := angularFourierMultiplier (fun η ↦ (joinSymbol h δ (a, η) : ℂ))
    have h (η : Space) : angularFourier (d.apply (J u)) η =
        d.symbol η * ((joinSymbol h δ (a, η) : ℂ) * angularFourier u η) := by
      rw [d.angularFourier_apply,
        angularFourier_angularFourierMultiplier_apply (joinSlice_hasTemperateGrowth hh ha)]
    simpa only [h] using integrable_angular_convolution_integrand c.integrable (d.apply (J u)) a ξ
  · simpa only [d.angularFourier_apply] using
      integrable_angular_convolution_integrand c.integrable (d.apply u) a ξ

/-- A smooth compactly supported real coefficient, viewed as a complex Schwartz
function acting by multiplication. -/
noncomputable def joinRealCoefficient {c : Space → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcc : HasCompactSupport c) : 𝓢(Space, ℂ) :=
  (hcc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hc)

/-- The Schwartz coefficient is the original real coefficient pointwise. -/
theorem joinRealCoefficient_apply {c : Space → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcc : HasCompactSupport c) (x : Space) :
    joinRealCoefficient hc hcc x = (c x : ℂ) := by
  unfold joinRealCoefficient
  rfl

/-- All three spatial derivative orders have the exact `JoinSplit`
representation for a smooth compactly supported real coefficient. Schwartz
inputs include the compactly supported tests. -/
theorem angularFourier_joinPhysicalSpatialBracket_real_split {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (u : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (joinPhysicalSpatialBracket h δ a d (joinRealCoefficient hc hcc) u) ξ =
      backwardFourierShift volume
        (joinCoefficientDensity (fun _ x ↦ (c x : ℂ)) (fun _ ↦ 0) a)
        (joinNearShift h δ a d.symbol) (angularFourier u) ξ +
      joinFarCommutator h δ
        (fun z ↦ joinCoefficientDensity (fun _ x ↦ (c x : ℂ)) (fun _ ↦ 0) a z.2)
        (fun z ↦ angularFourier u z.2) (fun _ _ ↦ d.symbol) (a, ξ) := by
  have he := funext (joinRealCoefficient_apply hc hcc)
  simpa only [he] using angularFourier_joinPhysicalSpatialBracket_split hh ha d
    (joinRealCoefficient hc hcc) u ξ

private theorem coordDeriv_eqOn {u v : 𝓢(Space, ℂ)} {s : Set Space}
    (hs : IsOpen s) (huv : EqOn u v s) (i : Fin 3) :
    EqOn (↑(∂_{EuclideanSpace.single i (1 : ℝ)} u : 𝓢(Space, ℂ)))
      (↑(∂_{EuclideanSpace.single i (1 : ℝ)} v : 𝓢(Space, ℂ))) s := by
  intro x hx
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
  have he : (u : Space → ℂ) =ᶠ[𝓝 x] v := hnear.mono huv
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq]

/-- The spatial monomials depend only on the restriction to an open neighborhood. -/
theorem JoinSpatialMonomial.eqOn_apply (d : JoinSpatialMonomial)
    {u v : 𝓢(Space, ℂ)} {s : Set Space} (hs : IsOpen s) (huv : EqOn u v s) :
    EqOn (d.apply u) (d.apply v) s := by
  cases d with
  | zero => exact huv
  | first i => exact coordDeriv_eqOn hs huv i
  | second i k => exact coordDeriv_eqOn hs (coordDeriv_eqOn hs huv k) i

/-- The physical bracket of a differential monomial with convolution by a
Schwartz kernel. -/
@[expose] noncomputable def joinKernelSpatialBracket (d : JoinSpatialMonomial)
    (k c u : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  let B := ContinuousLinearMap.mul ℂ ℂ
  let J := SchwartzMap.convolution B k
  let T := fun v ↦ SchwartzMap.pairing B c (d.apply v)
  T (J u) - J (T u)

private theorem convolution_eqOn_ball {k u v : 𝓢(Space, ℂ)} {r R : ℝ} {x : Space}
    (hk : tsupport (k : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (huv : EqOn u v (Metric.ball x R)) :
    EqOn (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k u)
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k v) (Metric.ball x (R - r)) := by
  intro y hy
  rw [SchwartzMap.convolution_apply, SchwartzMap.convolution_apply, ← complexConvolution_eq,
    ← complexConvolution_eq]
  apply complexConvolution_eq_of_ae_eq_closedBall hk
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
  exact huv (Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle z y x)
    (by linarith only [Metric.mem_closedBall.mp hz, Metric.mem_ball.mp hy])))

/-- For a finite-range kernel, both the coefficient and the test may be
changed outside any ball strictly larger than the kernel range around the
evaluation point. This allows different compact extensions and input cutoffs. -/
theorem joinKernelSpatialBracket_eq_of_eqOn_ball (d : JoinSpatialMonomial)
    {k c c' u v : 𝓢(Space, ℂ)} {r R : ℝ} {x : Space}
    (hr : 0 ≤ r) (hR : r < R) (hk : tsupport (k : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (hc : EqOn c c' (Metric.ball x R)) (hu : EqOn u v (Metric.ball x R)) :
    joinKernelSpatialBracket d k c u x = joinKernelSpatialBracket d k c' v x := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hx : x ∈ Metric.ball x R := Metric.mem_ball_self (hr.trans_lt hR)
  have hx' : x ∈ Metric.ball x (R - r) := Metric.mem_ball_self (sub_pos.mpr hR)
  have hfirst := d.eqOn_apply Metric.isOpen_ball (convolution_eqOn_ball hk hu) hx'
  have hsecond : EqOn (SchwartzMap.pairing B c (d.apply u))
      (SchwartzMap.pairing B c' (d.apply v)) (Metric.ball x R) := by
    intro y hy
    rw [SchwartzMap.pairing_apply_apply, SchwartzMap.pairing_apply_apply]
    exact congrArg₂ (· * ·) (hc hy) (d.eqOn_apply Metric.isOpen_ball hu hy)
  have hconv := convolution_eqOn_ball hk hsecond hx'
  change (SchwartzMap.pairing B c (d.apply (SchwartzMap.convolution B k u)) -
    SchwartzMap.convolution B k (SchwartzMap.pairing B c (d.apply u))) x = _
  rw [joinKernelSpatialBracket, sub_apply, sub_apply, SchwartzMap.pairing_apply_apply,
    SchwartzMap.pairing_apply_apply]
  rw [hc hx, hfirst, hconv]

/-- The actual joining symbol expressed at Mathlib's cycles frequency. -/
noncomputable def joinCyclesSymbol (h δ a : ℝ) (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) : 𝓢(Space, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ Space τ Real.two_pi_pos.ne').toContinuousLinearEquiv
    (joinSymbolSchwartz h δ a hh ha)

/-- The angular symbol is evaluated at `2π η` in a cycles Fourier integral. -/
theorem joinCyclesSymbol_apply (h δ a : ℝ) (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) (η : Space) :
    joinCyclesSymbol h δ a hh ha η = (joinSymbol h δ (a, τ • η) : ℂ) := by
  unfold joinCyclesSymbol
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  exact joinSymbolSchwartz_apply h δ a hh ha _

private theorem convolution_fourierInv_eq_angular_multiplier {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) (u : 𝓢(Space, ℂ)) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ (joinCyclesSymbol h δ a hh ha)) u =
      angularFourierMultiplier (fun ξ ↦ (joinSymbol h δ (a, ξ) : ℂ)) u := by
  let p := joinCyclesSymbol h δ a hh ha
  have he : (p : Space → ℂ) = fun η ↦ (joinSymbol h δ (a, τ • η) : ℂ) :=
    funext (joinCyclesSymbol_apply h δ a hh ha)
  have hpair : SchwartzMap.smulLeftCLM ℂ p (𝓕 u) =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) p (𝓕 u) := by
    ext η
    rw [SchwartzMap.pairing_apply_apply, SchwartzMap.smulLeftCLM_apply_apply p.hasTemperateGrowth]
    rfl
  change _ = SchwartzMap.fourierMultiplierCLM ℂ _ u
  rw [← he, SchwartzMap.fourierMultiplierCLM_apply, hpair]
  rw [show p = (𝓕 (𝓕⁻ p) : 𝓢(Space, ℂ)) from (FourierTransform.fourier_fourierInv_eq p).symm]
  rw [← SchwartzMap.fourier_convolution, FourierTransform.fourierInv_fourier_eq]

/-- The physical bracket with `p_s` is the bracket with convolution by its
untruncated spatial inverse Fourier kernel. -/
theorem joinKernelSpatialBracket_fourierInv_eq {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (c u : 𝓢(Space, ℂ)) :
    joinKernelSpatialBracket d (𝓕⁻ (joinCyclesSymbol h δ a hh ha)) c u =
      joinPhysicalSpatialBracket h δ a d c u := by
  unfold joinKernelSpatialBracket joinPhysicalSpatialBracket
  dsimp only
  rw [convolution_fourierInv_eq_angular_multiplier hh ha,
    convolution_fourierInv_eq_angular_multiplier hh ha]

/-- For a physical kernel cutoff supported in the closed radius-`r` ball,
inputs and coefficients can use any extensions agreeing on a larger open
ball. In particular two compact input cutoffs that equal one on that larger
ball give the same bracket at its center. -/
theorem joinKernelSpatialBracket_physicalCutoff_eq_of_eqOn_ball {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) {ρ c c' u v : 𝓢(Space, ℂ)} {r R : ℝ} {x : Space}
    (hr : 0 ≤ r) (hR : r < R) (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (hc : EqOn c c' (Metric.ball x R)) (hu : EqOn u v (Metric.ball x R)) :
    joinKernelSpatialBracket d (joinPhysicalKernel ρ (joinCyclesSymbol h δ a hh ha)) c u x =
      joinKernelSpatialBracket d (joinPhysicalKernel ρ (joinCyclesSymbol h δ a hh ha)) c' v x :=
  joinKernelSpatialBracket_eq_of_eqOn_ball d hr hR
    ((tsupport_joinPhysicalKernel_subset ρ _).trans hρ) hc hu

/-- The physical bracket with an integrable coefficient. The untruncated
kernel is the inverse cycles transform of the angular symbol at `2π η`. -/
@[expose] noncomputable def joinIntegrableSpatialBracket {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (c : Space → ℂ) (u : 𝓢(Space, ℂ)) (x : Space) : ℂ :=
  let J := angularFourierMultiplier (fun η ↦ (joinSymbol h δ (a, η) : ℂ))
  c x * d.apply (J u) x -
    complexConvolution (𝓕⁻ (joinCyclesSymbol h δ a hh ha) : 𝓢(Space, ℂ))
      (fun y ↦ c y * d.apply u y) x

private theorem integrable_mul_schwartz {c : Space → ℂ} (hc : Integrable c)
    (v : 𝓢(Space, ℂ)) : Integrable (fun x ↦ c x * v x) :=
  hc.mul_bdd v.continuous.aestronglyMeasurable (.of_forall (SchwartzMap.norm_le_seminorm ℝ v))

private theorem angularFourier_sub_integrable {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space) :
    angularFourier (fun x ↦ f x - g x) ξ = angularFourier f ξ - angularFourier g ξ := by
  simp only [angularFourier, Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff _).mpr hf)
    ((Real.fourierIntegral_convergent_iff _).mpr hg)

/-- The exact `JoinSplit` identity holds for every integrable coefficient,
in particular every continuous compactly supported real coefficient after
complexification. No coefficient derivatives enter this representation. -/
theorem angularFourier_joinIntegrableSpatialBracket_split {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) {c : Space → ℂ} (hc : Integrable c) (u : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (joinIntegrableSpatialBracket hh ha d c u) ξ =
      backwardFourierShift volume (joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a)
        (joinNearShift h δ a d.symbol) (angularFourier u) ξ +
      joinFarCommutator h δ (fun z ↦ joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a z.2)
        (fun z ↦ angularFourier u z.2) (fun _ _ ↦ d.symbol) (a, ξ) := by
  let J := angularFourierMultiplier (fun η ↦ (joinSymbol h δ (a, η) : ℂ))
  let k := (𝓕⁻ (joinCyclesSymbol h δ a hh ha) : 𝓢(Space, ℂ))
  let f := fun x ↦ c x * d.apply (J u) x
  let g := fun x ↦ c x * d.apply u x
  have hf : Integrable f := integrable_mul_schwartz hc _
  have hg : Integrable g := integrable_mul_schwartz hc _
  have hkernel : angularFourier k ξ = (joinSymbol h δ (a, ξ) : ℂ) := by
    dsimp only [k]
    rw [angularFourier, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq,
      joinCyclesSymbol_apply, smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
  have hconv : angularFourier (complexConvolution k g) ξ =
      (joinSymbol h δ (a, ξ) : ℂ) * angularFourier g ξ := by
    rw [← hkernel, complexConvolution_eq, angularFourier, Real.fourier_mul_convolution_eq k.integrable hg]
    rfl
  have h₁ (η : Space) : angularFourier (d.apply (J u)) η =
      d.symbol η * ((joinSymbol h δ (a, η) : ℂ) * angularFourier u η) := by
    rw [d.angularFourier_apply,
      angularFourier_angularFourierMultiplier_apply (joinSlice_hasTemperateGrowth hh ha)]
  change angularFourier (fun x ↦ f x - complexConvolution k g x) ξ = _
  rw [angularFourier_sub_integrable hf (integrable_complexConvolution k.integrable hg), hconv]
  dsimp only [f, g]
  rw [angularFourier_integrable_mul_eq_joinCoefficientDensity hc,
    angularFourier_integrable_mul_eq_joinCoefficientDensity hc,
    show angularFourier (d.apply (J u)) = _ from funext h₁,
    show angularFourier (d.apply u) = _ from funext (d.angularFourier_apply u)]
  apply join_spatial_commutator_split_of_integrable
  · simpa only [h₁] using integrable_angular_convolution_integrand hc (d.apply (J u)) a ξ
  · simpa only [d.angularFourier_apply] using
      integrable_angular_convolution_integrand hc (d.apply u) a ξ

/-- The pointwise split for a continuous compactly supported real
coefficient, including coefficients with only finitely many spatial jets. -/
theorem angularFourier_joinIntegrableSpatialBracket_real_split {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) {c : Space → ℝ} (hc : Continuous c) (hcc : HasCompactSupport c)
    (u : 𝓢(Space, ℂ)) (ξ : Space) :
    angularFourier (joinIntegrableSpatialBracket hh ha d (fun x ↦ (c x : ℂ)) u) ξ =
      backwardFourierShift volume
        (joinCoefficientDensity (fun _ x ↦ (c x : ℂ)) (fun _ ↦ 0) a)
        (joinNearShift h δ a d.symbol) (angularFourier u) ξ +
      joinFarCommutator h δ
        (fun z ↦ joinCoefficientDensity (fun _ x ↦ (c x : ℂ)) (fun _ ↦ 0) a z.2)
        (fun z ↦ angularFourier u z.2) (fun _ _ ↦ d.symbol) (a, ξ) :=
  angularFourier_joinIntegrableSpatialBracket_split hh ha d
    ((Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      (hcc.comp_left Complex.ofReal_zero)) u ξ

/-- The function bracket agrees with the Schwartz bracket on Schwartz
coefficients, independently of the choice of compact support. -/
theorem joinIntegrableSpatialBracket_schwartz_apply {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (c u : 𝓢(Space, ℂ)) (x : Space) :
    joinIntegrableSpatialBracket hh ha d c u x = joinPhysicalSpatialBracket h δ a d c u x := by
  rw [← joinKernelSpatialBracket_fourierInv_eq hh ha]
  unfold joinIntegrableSpatialBracket joinKernelSpatialBracket
  rw [sub_apply, SchwartzMap.pairing_apply_apply, convolution_fourierInv_eq_angular_multiplier hh ha,
    SchwartzMap.convolution_apply, ← complexConvolution_eq]
  congr 2

/-- The paper's unitary angular transform gives the same split. Its normalization multiplies both
the input and output transforms, while the coefficient profile keeps the full convolution
normalization. -/
theorem fourier_angularFourierDilation_joinIntegrableSpatialBracket_split
    {h δ a : ℝ} (hh : 0 < h) (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) {c : Space → ℂ} (hc : Integrable c) (u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (angularFourierDilation (joinIntegrableSpatialBracket hh ha d c u)) ξ =
      backwardFourierShift volume (joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a)
        (joinNearShift h δ a d.symbol) (𝓕 (angularFourierDilation u)) ξ +
      joinFarCommutator h δ (fun z ↦ joinCoefficientDensity (fun _ ↦ c) (fun _ ↦ 0) a z.2)
        (fun z ↦ 𝓕 (angularFourierDilation u) z.2) (fun _ _ ↦ d.symbol) (a, ξ) := by
  have hunit (f : Space → ℂ) (η : Space) :
      𝓕 (angularFourierDilation f) η = (Real.sqrt (τ ^ (3 : ℕ)))⁻¹ • angularFourier f η := by
    rw [fourier_angularFourierDilation, angularFourier_eq_integral]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      simp only [fourierPlaneWave, inner_neg_left, real_inner_comm η x,
        mul_comm Complex.I, smul_eq_mul]
  simp_rw [hunit]
  rw [angularFourier_joinIntegrableSpatialBracket_split hh ha d hc, smul_add]
  simp only [joinFarCommutator, backwardFourierShift, hunit, mul_smul_comm, integral_smul]

private theorem JoinSpatialMonomial.apply_sub (d : JoinSpatialMonomial) (u v : 𝓢(Space, ℂ)) :
    d.apply (u - v) = d.apply u - d.apply v := by
  cases d with
  | zero => rfl
  | first i =>
    change lineDerivOpCLM ℂ (𝓢(Space, ℂ)) (EuclideanSpace.single i (1 : ℝ)) (u - v) = _
    exact map_sub _ _ _
  | second i k =>
    change lineDerivOpCLM ℂ (𝓢(Space, ℂ)) (EuclideanSpace.single i (1 : ℝ))
      (lineDerivOpCLM ℂ (𝓢(Space, ℂ)) (EuclideanSpace.single k (1 : ℝ)) (u - v)) = _
    rw [map_sub, map_sub]
    rfl

/-- Changing the convolution kernel changes the physical bracket by exactly
the bracket with the difference kernel. -/
theorem joinKernelSpatialBracket_sub_kernel (d : JoinSpatialMonomial)
    (k k' c u : 𝓢(Space, ℂ)) :
    joinKernelSpatialBracket d (k - k') c u =
      joinKernelSpatialBracket d k c u - joinKernelSpatialBracket d k' c u := by
  unfold joinKernelSpatialBracket
  dsimp only
  ext x
  simp only [map_sub, sub_apply, d.apply_sub]
  ring

/-- The bracket with a physical kernel cutoff is the bracket with `p_s`
plus the bracket with the exact kernel error. -/
theorem joinKernelSpatialBracket_physicalCutoff_eq_add {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (ρ c u : 𝓢(Space, ℂ)) :
    joinKernelSpatialBracket d (joinPhysicalKernel ρ (joinCyclesSymbol h δ a hh ha)) c u =
      joinPhysicalSpatialBracket h δ a d c u +
        joinKernelSpatialBracket d
          (joinPhysicalKernel ρ (joinCyclesSymbol h δ a hh ha) - 𝓕⁻ (joinCyclesSymbol h δ a hh ha)) c u := by
  rw [joinKernelSpatialBracket_sub_kernel, joinKernelSpatialBracket_fourierInv_eq hh ha,
    add_sub_cancel]

end NLW
