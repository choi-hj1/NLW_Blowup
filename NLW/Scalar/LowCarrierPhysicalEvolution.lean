module

public import NLW.Scalar.PhysicalCarrierClosure
public import NLW.Scalar.LowCarrierAtomic
public import NLW.Scalar.PositiveMetricRemainder
public import NLW.Oscillator.SmallChange
public import NLW.Scalar.AdjointCarrierCycles

import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.CarrierCutoff
import NLW.Oscillator.Existence
import NLW.Scalar.BackwardSmoothWeight
import NLW.Scalar.AdjointSecondPair
import NLW.Scalar.AdjointLowSpacetime
import NLW.Scalar.AdjointLowPair
import NLW.Scalar.TemporalProducts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Low carrier physical evolution

The first carrier row reconstructs the displacement before the spatial
operators are applied. The resulting Hill action uses the first three
powers of the positive spatial frequency.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Matrix NNReal Topology SchwartzMap ENNReal FourierTransform

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space

/-- The actual inverse carrier amplitudes reconstruct the physical displacement. -/
theorem physical_carrier_displacement {p n : ℕ} {P g H θ : ℝ → ℝ}
    {b : Fin n → ScalarCoordinates n → ℝ} {c δ : ℝ} {w : ScalarCoordinates n → ℂ}
    (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) (hH : ∀ a, H a ≠ 0) (x : ScalarCoordinates n) :
    let uv := physicalCarrierAmplitudes p P g H θ b c δ w x
    w x = g (θ x.1) • uv.1 + (H x.1 * (oscillatorAlpha p * P (θ x.1))) • uv.2 := by
  dsimp only [physicalCarrierAmplitudes]
  rw [smul_smul, mul_assoc, mul_comm _ (H x.1)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (hH x.1), one_mul]
  exact carrierInverse_reconstruct hp ho hP hg h₀ _ _ _

/-- The same reconstruction holds after the actual low Fourier projection.
The coefficients in the first carrier row depend only on time. -/
theorem adjointLowFourier_physical_carrier_displacement {p : ℕ} {P g H θ χ : ℝ → ℝ}
    {b : Fin 3 → CT → ℝ} {c δ : ℝ} {w : CT → ℂ}
    (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) (hH : ∀ a, H a ≠ 0) (hHc : Continuous H)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (x : FT) :
    let u := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).1
    let v := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).2
    adjointLowFourier χ H w x = g (θ x.1) • adjointLowFourier χ H u x +
      (H x.1 * (oscillatorAlpha p * P (θ x.1))) • adjointLowFourier χ H v x := by
  intro u v
  obtain ⟨hu, hv⟩ := physical_carrier_amplitudes_fourier (p := p) (P := P) (g := g)
    (θ := θ) (c := c) (δ := δ) hb hw hwc hHc x
  change scalarSpatialFourier u x = _ at hu
  change scalarSpatialFourier v x = _ at hv
  rw [adjointLowFourier, adjointLowFourier, adjointLowFourier, hu, hv,
    smul_comm (g (θ x.1)), smul_comm (H x.1 * _), ← smul_add, smul_smul,
    mul_assoc, mul_comm _ (H x.1)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hH x.1), one_mul]
  exact congrArg (_ • ·) (carrierInverse_reconstruct hp ho hP hg h₀ _
    (scalarSpatialFourier w x) _)

/-- The exact cutoff error in the two projected physical carrier equations.
The first term is the derivative of the moving cutoff at fixed Fourier
frequency. -/
@[expose] def physicalLowDriftCommutator (σ : Measure Space)
    (q : ℝ → Space → Space → ℂ) (χ : ℝ → ℝ) (h δ : ℝ) (u : CT → ℂ)
    (x : FT) : ℂ :=
  let m := fun t (ξ : Space) ↦ χ (carrierScale h δ t * scalarBracketFrequency ξ)
  deriv (fun t ↦ m t x.2) x.1 • scalarSpatialFourier u x +
    weylFourierOp σ (adjointMultiplierCommutatorAmplitude (q x.1) (m x.1))
      (fun ξ ↦ scalarSpatialFourier u (x.1, ξ)) x.2

/-- Applying the moving projection to the physical inverse carrier equations
gives both projected transport rows and their exact cutoff commutators. -/
theorem physical_low_carrier_projected_system {p : ℕ} {P g θ χ : ℝ → ℝ}
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → CT → ℝ}
    {m : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {h c δ : ℝ} {w : CT → ℂ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) (hh : 0 < h)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ a, HasDerivAt θ (carrierScale h δ a)⁻¹ a)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hb₁ : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hb₁c : ∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a))
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) (hW : ContDiff ℝ ∞ W)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (x : FT) :
    let H := carrierScale h δ
    let b : Fin 3 → CT → ℝ := fun i y ↦ b₀ i y.1 + b₁ i y
    let u := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).1
    let v := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).2
    let f := scalarShiftedOperator b m
      (fun y ↦ (H y.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ y.1) ^ (p - 1)) + W y) c w
    let r := scalarDivergenceOperator m w + (fun y ↦ (W y + δ ^ 2 / 4) • w y) - f
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁)
    let σ := adjointTransportShiftMeasure
    let D := fun s : CT → ℂ ↦ adjointLowFourierTime χ h δ s x +
      adjointCarrierSpatialDrift σ q (adjointLowFourier χ H s) x
    let C := fun s : CT → ℂ ↦ physicalLowDriftCommutator σ q χ h δ s x
    (∀ s ∈ ({u, v} : Set (CT → ℂ)), ∀ F ∈ ({scalarSpatialFourier s,
      adjointLowFourier χ H s} : Set (FT → ℂ)), Integrable
      (fun z ↦ q x.1 z (x.2 - (1 / 2 : ℝ) • z) * F (x.1, x.2 - z)) σ) →
    (D u + (c + δ / 2) • adjointLowFourier χ H u x =
      adjointLowFourier χ H v x +
        (H x.1 * (oscillatorAlpha p * P (θ x.1) / smallHillEnergy p P g)) •
          adjointLowFourier χ H r x + C u) ∧
    (D v + (c - δ / 2) • adjointLowFourier χ H v x =
      (-(g (θ x.1) / smallHillEnergy p P g)) • adjointLowFourier χ H r x + C v) := by
  intro H b u v f r q σ D C hi
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hH₀ (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hb (i) : ContDiff ℝ ∞ (b i) := ((hb₀ i).comp contDiff_fst).add (hb₁ i)
  obtain ⟨⟨hu, hus⟩, ⟨hv, hvs⟩⟩ :=
    physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH hH₀ hθ hb hw
  have huc := hwc.of_isClosed_subset isClosed_closure hus
  have hvc := hwc.of_isClosed_subset isClosed_closure hvs
  have hwt : IsTest w := ⟨hw, hwc⟩
  have ht {s : CT → ℂ} (hs : IsTest s) : IsTest (scalarTransport b s + c • s) :=
    (isTest_transport hb hs).add (hs.const_smul c)
  have hPot : ContDiff ℝ ∞
      (fun y : CT ↦ (H y.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ y.1) ^ (p - 1)) + W y) :=
    ((((hH.inv hH₀).comp contDiff_fst).pow 2).mul
      (contDiff_const.mul (((oscillator_contDiff hP hg).1.comp (hθ.comp contDiff_fst)).pow _))).add hW
  have hft : IsTest f := ((ht (ht hwt)).add (isTest_divergence hm hwt)).add (hwt.smul hPot)
  have hrt : IsTest r := ((isTest_divergence hm hwt).add
    (hwt.smul (hW.add contDiff_const))).add hft.neg
  have hs := physical_carrier_system (c := c) (m := m) (W := W)
    hp ho hP hg h₀ hH hH₀ (hasDerivAt_carrierScale h δ) hθ hθ' hb hw
  obtain ⟨he₁, he₂⟩ := adjoint_carrier_equations_fourier_of_physical
    (c := c) (h := h) (δ := δ) (β := fun a ↦ g (θ a) / smallHillEnergy p P g)
    hb₀ hb₁ hb₁c hu huc hv hvc hrt.1.continuous hrt.2
    ((((oscillator_contDiff hP hg).1.continuous.const_mul _).div_const _).comp hθ.continuous)
    hs.1 hs.2
  have hc (s : CT → ℂ) (hs : s ∈ ({u, v} : Set (CT → ℂ))) :
      D s - χ (H x.1 * scalarBracketFrequency x.2) •
        (scalarSpatialFourier (scalarTimeDeriv s) x +
          adjointCarrierSpatialDrift σ q (scalarSpatialFourier s) x) = C s :=
    adjointLowFourier_transport_commutator (q := q x.1) s x.2
      (hi s hs _ (Set.mem_insert _ _)) (hi s hs _ (Set.mem_insert_of_mem _ rfl))
  have hcu := hc u (Set.mem_insert _ _)
  have hcv := hc v (Set.mem_insert_of_mem _ rfl)
  have hu₁ := congrArg (fun F : FT → ℂ ↦ χ (H x.1 * scalarBracketFrequency x.2) • F x) he₁
  have hv₁ := congrArg (fun F : FT → ℂ ↦ χ (H x.1 * scalarBracketFrequency x.2) • F x) he₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (χ _), Function.comp_apply] at hu₁ hv₁
  simp only [adjointLowFourier, smul_add] at hcu hcv ⊢
  exact ⟨by linear_combination hcu + hu₁, by linear_combination hcv + hv₁⟩

/-- Expansion of the entries of the reduced Hill symbol, including the
quadratic and cubic powers of the spatial frequency. -/
theorem frequency_mul_smallHillReducedGenerator (P g : ℝ → ℝ) (α E H freq a : ℝ) :
    freq • smallHillReducedGenerator P g α E (H * freq) a =
      !![(H * (α * P a) * g a / E) * freq ^ 2,
        freq + (H ^ 2 * (α * P a) ^ 2 / E) * freq ^ 3;
        (-(g a ^ 2 / E)) * freq, (-(H * (α * P a) * g a / E)) * freq ^ 2] := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [smallHillReducedGenerator, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The exact low carrier action after reconstruction. The spatial metric
error acts on the reconstructed displacement. The drift error from the
dispersion commutator is measured relative to the rate acting on the
first component. -/
theorem low_carrier_evolution_of_spatial_products (L M R : F →ₗ[ℝ] F)
    (g ℓ E H c δ : ℝ) (U V dU dV dLU source cutoffU cutoffV : F)
    (hU : dU + (c + δ / 2) • U =
      V + (H * ℓ / E) • (M (g • U + (H * ℓ) • V) + source) + cutoffU)
    (hV : dV + (c - δ / 2) • V =
      (- (g / E)) • (M (g • U + (H * ℓ) • V) + source) + cutoffV) :
    let Z₁ := L U
    let metricError := (M - L.comp L) (g • U + (H * ℓ) • V)
    let driftError := dLU - L dU - R Z₁
    dLU =
      L V + (H * ℓ * g / E) • L (L Z₁) + (H ^ 2 * ℓ ^ 2 / E) • L (L (L V)) +
      (R Z₁ - (c + δ / 2) • Z₁) +
      ((H * ℓ / E) • L (metricError + source) + L cutoffU + driftError) ∧
    dV =
      (-(g ^ 2 / E)) • L Z₁ + (-(H * ℓ * g / E)) • L (L V) -
      (c - δ / 2) • V +
      ((-(g / E)) • (metricError + source) + cutoffV) := by
  intro Z₁ metricError driftError
  have hu := congrArg L hU
  simp only [map_add, map_smul] at hu
  constructor
  · calc
      dLU = (L dU + (c + δ / 2) • L U) +
          (dLU - L dU - (c + δ / 2) • L U) := by abel
      _ = _ := by
        rw [hu]
        dsimp only [Z₁, metricError, driftError, LinearMap.sub_apply, LinearMap.comp_apply]
        simp only [map_smul, map_add, map_sub]
        module
  · calc
      dV = (dV + (c - δ / 2) • V) - (c - δ / 2) • V := by abel
      _ = _ := by
        rw [hV]
        dsimp only [Z₁, metricError, LinearMap.sub_apply, LinearMap.comp_apply]
        simp only [map_smul, map_add]
        module


/-- The midpoint product for three consecutive scalar Weyl shifts. The
parameter scales their three offsets from the common midpoint. -/
@[expose] def weylCubeMidpointProduct (q : Space → Space → ℂ)
    (x z₁ z₂ z₃ : Space) (t : ℝ) : ℂ :=
  q z₁ (x + (t / 2) • (z₂ + z₃)) *
    q z₂ (x + (t / 2) • (z₃ - z₁)) *
    q z₃ (x - (t / 2) • (z₁ + z₂))

/-- Reversing the three shifts negates the offsets from the common
midpoint. The scalar factors commute. -/
theorem weylCubeMidpointProduct_reverse (q : Space → Space → ℂ)
    (x z₁ z₂ z₃ : Space) (t : ℝ) :
    weylCubeMidpointProduct q x z₃ z₂ z₁ t = weylCubeMidpointProduct q x z₁ z₂ z₃ (-t) := by
  simp only [weylCubeMidpointProduct, neg_div, neg_smul, ← sub_eq_add_neg, sub_neg_eq_add,
    add_comm z₂ z₃, add_comm z₁ z₂]
  have hz : (t / 2) • (z₁ - z₃) = -((t / 2) • (z₃ - z₁)) := by
    rw [← smul_neg, neg_sub]
  rw [hz, ← sub_eq_add_neg]
  ring

/-- Pairing each ordered cubic Weyl product with its reversal cancels the
first midpoint Taylor term. -/
theorem hasDerivAt_weylCubeMidpointProduct_symmetrized {q : Space → Space → ℂ}
    (hq : ∀ z, Differentiable ℝ (q z)) (x z₁ z₂ z₃ : Space) :
    HasDerivAt (fun t ↦ (weylCubeMidpointProduct q x z₁ z₂ z₃ t +
      weylCubeMidpointProduct q x z₃ z₂ z₁ t) / 2) 0 0 := by
  let f := weylCubeMidpointProduct q x z₁ z₂ z₃
  have hf : Differentiable ℝ f := by
    change Differentiable ℝ (fun t : ℝ ↦ q z₁ (x + (t / 2) • (z₂ + z₃)) *
      q z₂ (x + (t / 2) • (z₃ - z₁)) * q z₃ (x - (t / 2) • (z₁ + z₂)))
    fun_prop
  have hd := (hf 0).hasDerivAt
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have hr : HasDerivAt (fun t ↦ f (-t)) (-deriv f 0) 0 := by
    have h₀ : HasDerivAt f (deriv f 0) (-0) := by simpa only [neg_zero] using hd
    simpa only [Function.comp_def, neg_smul, one_smul] using h₀.scomp 0 hneg
  simp_rw [weylCubeMidpointProduct_reverse q x z₁ z₂ z₃]
  have hh := (hd.add hr).const_smul ((2 : ℂ)⁻¹)
  change HasDerivAt (fun t ↦ (2 : ℂ)⁻¹ • (f t + f (-t)))
    (((2 : ℂ)⁻¹) • (deriv f 0 + -deriv f 0)) 0 at hh
  rw [add_neg_cancel, smul_zero] at hh
  simpa only [f, smul_eq_mul, div_eq_mul_inv, mul_comm ((2 : ℂ)⁻¹)] using hh

local notation "Sch" => 𝓢(Space, ℂ)
local notation "𝓤" => unitaryAngularFourier
local notation "c₃" => (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))

/-- The unitary angular profile of a physical spacetime field is the
dilated spatial Fourier profile times the square root of the Jacobian. -/
@[expose] def physicalCarrierAngularProfile (u : CT → ℂ) : FT → ℂ :=
  c₃ • adjointAngularProfile (scalarSpatialFourier u)

/-- A weighted unitary angular profile and the corresponding ordinary
Fourier profile have the same joint norm and square-integrability. -/
theorem physicalCarrierAngularProfile_weight (u : CT → ℂ) (m : ℝ → Space → ℝ) :
    let A := fun x : FT ↦ m x.1 x.2 • physicalCarrierAngularProfile u x
    let F := fun x : FT ↦ m x.1 (adjointAngularFrequency x.2) • scalarSpatialFourier u x
    (MemLp A 2 volume ↔ MemLp F 2 volume) ∧ lpNorm A 2 volume = lpNorm F 2 volume := by
  intro A F
  let G := fun x : FT ↦ m x.1 x.2 • adjointAngularProfile (scalarSpatialFourier u) x
  have hA : A = c₃ • G := by
    funext x
    change m x.1 x.2 • (c₃ • adjointAngularProfile (scalarSpatialFourier u) x) =
      c₃ • (m x.1 x.2 • adjointAngularProfile (scalarSpatialFourier u) x)
    exact smul_comm (m x.1 x.2) c₃ _
  have hc : 0 < c₃ := Real.sqrt_pos.2 (inv_pos.mpr (pow_pos Real.two_pi_pos _))
  have hmem : MemLp A 2 volume ↔ MemLp G 2 volume := by
    rw [hA]
    constructor
    · intro h
      simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h.const_smul c₃⁻¹
    · exact fun h ↦ h.const_smul c₃
  refine ⟨hmem.trans (memLp_adjointAngularMeasure_iff.symm.trans
    (memLp_adjointAngularProfile_iff (scalarSpatialFourier u) m 2)), ?_⟩
  rw [hA, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc.le,
    ← lpNorm_adjointAngularMeasure]
  exact lpNorm_adjointAngularProfile (scalarSpatialFourier u) m 2

/-- The moving projection on the unitary angular profile is the multiplier
by the carrier cutoff in angular frequency. -/
theorem physicalCarrierAngularProfile_low_eq (χ H : ℝ → ℝ) (u : CT → ℂ) (x : FT) :
    (carrierP χ (H x.1) x.2) • physicalCarrierAngularProfile u x =
      (c₃ • adjointAngularProfile (adjointLowFourier χ H u)) x := by
  obtain ⟨z, rfl⟩ := adjointAngularCoordinates.surjective x
  simp only [physicalCarrierAngularProfile, adjointAngularProfile, Pi.smul_apply,
    Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [adjointAngularCoordinates_apply, carrierP, japaneseBracket_adjointAngularFrequency,
    adjointLowFourier, smul_comm]

/-- The projected physical drift in ordinary Fourier coordinates is the
same as the angular Weyl drift on the unitary low profile. Multiplying
the angular drift amplitude by the imaginary unit restores the
symmetrized spatial derivative in the ordinary convention. -/
theorem weylFourierDrift_physicalCarrierAngularProfile_low
    {χ : ℝ → ℝ} {h δ : ℝ} {u : CT → ℂ}
    (hχ : Differentiable ℝ χ) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (σ : Measure Space) (q : ℝ → Space → Space → ℂ) (a : ℝ) (ξ : Space) :
    let H := carrierScale h δ
    let U := fun t η ↦ carrierP χ (H t) η • physicalCarrierAngularProfile u (t, η)
    let A := fun t z η ↦ -Complex.I * q t (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm η)
    weylFourierDrift (Measure.map adjointAngularFrequency σ) A U a (adjointAngularFrequency ξ) =
      c₃ • (adjointLowFourierTime χ h δ u (a, ξ) +
        adjointCarrierSpatialDrift σ q (adjointLowFourier χ H u) (a, ξ)) := by
  intro H U A
  have hu₀ (t : ℝ) (η : Space) :
      U t (adjointAngularFrequency η) = c₃ • adjointLowFourier χ H u (t, η) := by
    have hh := physicalCarrierAngularProfile_low_eq χ H u (adjointAngularCoordinates (t, η))
    simp only [adjointAngularProfile, Pi.smul_apply, Function.comp_apply,
      MeasurableEquiv.symm_apply_apply] at hh
    simpa only [U, adjointAngularCoordinates_apply] using hh
  have ht : deriv (fun t ↦ U t (adjointAngularFrequency ξ)) a =
      c₃ • adjointLowFourierTime χ h δ u (a, ξ) := by
    rw [show (fun t ↦ U t (adjointAngularFrequency ξ)) =
      (fun t ↦ c₃ • adjointLowFourier χ H u (t, ξ)) from funext (fun t ↦ hu₀ t ξ)]
    exact ((hasDerivAt_adjointLowFourierTime hχ hu huc a ξ).const_smul c₃).deriv
  let Q := fun z η ↦ q a (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm η)
  let F := fun η ↦ adjointLowFourier χ H u (a, adjointAngularFrequency.symm η)
  have hU : U a = c₃ • F := by
    funext η
    obtain ⟨y, rfl⟩ := adjointAngularFrequency.surjective η
    simpa only [F, Pi.smul_apply, MeasurableEquiv.symm_apply_apply] using hu₀ a y
  have hs :
      weylFourierOp (Measure.map adjointAngularFrequency σ) (A a) (U a)
        (adjointAngularFrequency ξ) =
      (-Complex.I * (c₃ : ℂ)) * adjointCarrierSpatialDrift σ q
        (adjointLowFourier χ H u) (a, ξ) := by
    rw [adjointCarrierSpatialDrift, ← weylFourierOp_adjointAngularFrequency σ (q a)
      (fun η ↦ adjointLowFourier χ H u (a, η)) ξ, hU]
    change weylFourierOp _ (A a) (c₃ • F) _ = _ * weylFourierOp _ Q F _
    simp only [weylFourierOp, A, Q, Pi.smul_apply, Complex.real_smul, ← integral_const_mul]
    congr 1
    funext z
    ring
  rw [weylFourierDrift, ht, hs]
  simp only [smul_add, Complex.real_smul, ← mul_assoc, mul_neg,
    show Complex.I * Complex.I = -1 by rw [← pow_two, Complex.I_sq], neg_neg, one_mul]

/-- The angular drift cutoff commutator on an actual physical field
has the two terms used by the measured transition estimates. -/
theorem weylFourierDrift_physical_carrier_cutoff_commutator
    {σ : Measure Space} {d : ℝ → Space → Space → ℂ} {u : CT → ℂ}
    {χ : ℝ → ℝ} {h δ a : ℝ} {x : Space}
    (hχ : Differentiable ℝ χ) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    let H := carrierScale h δ
    let F := fun t ξ ↦ physicalCarrierAngularProfile u (t, ξ)
    let U := fun t ξ ↦ carrierP χ (H t) ξ • F t ξ
    Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * F a (x - z)) σ →
    Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * U a (x - z)) σ →
    weylFourierDrift σ d U a x - carrierP χ (H a) x • weylFourierDrift σ d F a x =
      (deriv (fun t ↦ carrierP χ (H t) x) a) • F a x +
        Complex.I * lowCarrierCommutator σ (H a) χ (d a) (F a) x := by
  intro H F U hF hU
  obtain ⟨ξ, rfl⟩ := adjointAngularFrequency.surjective x
  have hf₀ (t : ℝ) : F t (adjointAngularFrequency ξ) = c₃ • scalarSpatialFourier u (t, ξ) := by
    change (c₃ • adjointAngularProfile (scalarSpatialFourier u))
      (adjointAngularCoordinates (t, ξ)) = _
    simp only [Pi.smul_apply, adjointAngularProfile, Function.comp_apply,
      MeasurableEquiv.symm_apply_apply]
  have hf : DifferentiableAt ℝ (fun t ↦ F t (adjointAngularFrequency ξ)) a := by
    rw [funext hf₀]
    exact ((hasDerivAt_scalarSpatialFourier_time hu huc a ξ).const_smul c₃).differentiableAt
  have h := weylFourierDrift_carrierP_sub (σ := σ) (h := h) (δ := δ)
    hχ d F (adjointAngularFrequency ξ) hf hF (by simpa only [U, Complex.real_smul] using hU)
  dsimp only at h
  rw [deriv_carrierP hχ]
  simpa only [U, Complex.real_smul, lowCarrierCommutator] using h

/-- The physical carrier closure gives the saturated displacement,
projected spatial energy, and velocity bounds in the unitary angular
convention used by the measured transition estimates. -/
theorem physical_carrier_closure_angular_inputs
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ} {S : Set Space} {J : ℝ}
    (hS : IsCompact S) (hJ : 0 ≤ J)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hds : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ S)
    (hbc : ∀ i a, |b₀ i a| ≤ J)
    (hdj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ J)
    {χ : ℝ → ℝ} {K δ c L M : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K → χ a = 1) (hzero : ∀ a, 2 * K ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {h B : ℝ} {θ : ℝ → ℝ} {m : Fin 3 → Fin 3 → CT → ℝ}
        {W₀ : CT → ℝ} {w : CT → ℂ},
      let H := carrierScale h δ
      let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
      let f := scalarShiftedOperator b m
        (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W₀ x) c w
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
      let v := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).2
      let W := fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z
      let Z := fun z : FT ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (fun x ↦ H x.1 • scalarTransport b w x) z
      let Uq := fun z : FT ↦ carrierQ (H z.1) z.2 • physicalCarrierAngularProfile u z
      let Usp := fun z : FT ↦
        (japaneseBracket z.2 * carrierP χ (H z.1) z.2) • physicalCarrierAngularProfile u z
      let Vf := physicalCarrierAngularProfile v
      0 < h → h ≤ 1 → 0 ≤ B → (∀ a, HasDerivAt θ (H a)⁻¹ a) →
      (∀ i j, ContDiff ℝ ∞ (m i j)) → (∀ i j x, |m i j x| ≤ M) →
      ContDiff ℝ ∞ W₀ → (∀ x, |W₀ x| ≤ M) →
      ContDiff ℝ ∞ w → HasCompactSupport w → (∀ x : CT, x.1 < 0 → w x = 0) →
      MemLp Z 2 volume → lpNorm W 2 volume ≤ B → lpNorm Z 2 volume ≤ B → scalarL2Norm f ≤ B →
      MemLp Uq 2 volume ∧ MemLp Usp 2 volume ∧ MemLp Vf 2 volume ∧
        lpNorm Uq 2 volume + lpNorm Usp 2 volume + lpNorm Vf 2 volume ≤ C * B := by
  obtain ⟨C, hC, hclosure⟩ := physical_carrier_closure (c := c)
    hp ho hP hg h₀ hS hJ hb₀ hd hds hbc hdj hK hχ hχb hone hzero hL hlog hM hδ
  refine ⟨C, hC, ?_⟩
  intro h B θ m W₀ w H b f u v W Z Uq Usp Vf hh hh₁ hB hθ' hm hmM hW₀ hW₀M hw hwc hwf hZ hWB hZB hfB
  obtain ⟨_, hvc, hUq, hUsp, _, _, hn, _⟩ :=
    hclosure hh hh₁ hB hθ' hm hmM hW₀ hW₀M hw hwc hwf hZ hWB hZB hfB
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hH₀ (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hθ : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ' a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ' a).deriv]
    exact hH.inv hH₀
  have hb (i) : ContDiff ℝ ∞ (b i) := ((hb₀ i).comp contDiff_fst).add (hd i)
  have hv := (physical_carrier_amplitudes_smooth_support (c := c) (δ := δ)
    hP hg hH hH₀ hθ hb hw).2.1
  have hV := memLp_scalarSpatialFourier_test hv hvc
  have hVn : lpNorm (scalarSpatialFourier v) 2 volume = scalarL2Norm v := by
    rw [← scalarL2Norm_eq_lpNorm hV.aestronglyMeasurable]
    unfold scalarL2Norm
    rw [(integral_spatialFourier_sq hv hvc).2]
  have hq := physicalCarrierAngularProfile_weight u (fun a x ↦ carrierQ (H a) x)
  have hsp := physicalCarrierAngularProfile_weight u
    (fun a x ↦ japaneseBracket x * carrierP χ (H a) x)
  have hvf := physicalCarrierAngularProfile_weight v (fun _ _ ↦ 1)
  dsimp only at hq hsp hvf
  have hhsp : (fun z : FT ↦
      (japaneseBracket (adjointAngularFrequency z.2) * carrierP χ (H z.1)
        (adjointAngularFrequency z.2)) • scalarSpatialFourier u z) =
      fun z : FT ↦ scalarBracketFrequency z.2 • adjointLowFourier χ H u z := by
    funext z
    rw [carrierP, japaneseBracket_adjointAngularFrequency, adjointLowFourier, smul_smul]
  rw [hhsp] at hsp
  simp only [one_smul] at hvf
  refine ⟨hq.1.mpr hUq, hsp.1.mpr hUsp, hvf.1.mpr hV, ?_⟩
  change lpNorm (fun z : FT ↦ carrierQ (H z.1) z.2 • physicalCarrierAngularProfile u z) 2 volume +
    lpNorm (fun z : FT ↦
      (japaneseBracket z.2 * carrierP χ (H z.1) z.2) • physicalCarrierAngularProfile u z) 2 volume +
    lpNorm (physicalCarrierAngularProfile v) 2 volume ≤ C * B
  rw [hq.2, hsp.2, hvf.2, hVn]
  linarith only [hn, show 0 ≤ lpNorm (adjointLowFourierTime χ h δ u) 2 volume from lpNorm_nonneg]

private theorem unitaryAngularFourier_at_adjointAngularFrequency (f : Sch) (ξ : Space) :
    𝓤 f (adjointAngularFrequency ξ) = (c₃ : ℂ) * 𝓕 f ξ := by
  rw [unitaryAngularFourier_apply, angularFourier, adjointAngularFrequency_apply,
    inv_smul_smul₀ Real.two_pi_pos.ne', ← SchwartzMap.fourier_coe]

/-- A smooth physical low slice has an actual Schwartz inverse Fourier
representative, with the prescribed Fourier profile. -/
theorem exists_schwartz_physicalCarrierLow_slice {χ H : ℝ → ℝ} {u : CT → ℂ} {K : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (a : ℝ) (hH : 0 < H a) :
    ∃ s : Sch, (s : Space → ℂ) = physicalCarrierLow χ H u ∘ scalarSliceMap a ∧
      ∀ ξ, 𝓕 s ξ = adjointLowFourier χ H u (a, ξ) := by
  let k : Space → ℝ := fun ξ ↦ χ (H a * scalarBracketFrequency ξ)
  have hk : ContDiff ℝ ∞ k := by
    simp only [k, ← japaneseBracket_adjointAngularFrequency, adjointAngularFrequency_apply]
    exact hχ.comp (contDiff_const.mul (contDiff_japaneseBracket.comp
      (contDiff_id.const_smul _)))
  have hkc : HasCompactSupport k := by
    apply (isCompact_closedBall (0 : Space) (2 * K / (H a * (2 * Real.pi)))).of_isClosed_subset
      isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hR
    have hscale := (div_lt_iff₀ (mul_pos hH Real.two_pi_pos)).mp hR
    have hbr : (2 * Real.pi) * ‖ξ‖ ≤ scalarBracketFrequency ξ := by
      rw [← japaneseBracket_adjointAngularFrequency, adjointAngularFrequency_apply]
      simpa only [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le] using
        norm_le_japaneseBracket ((2 * Real.pi) • ξ)
    exact hξ (hzero _ (hscale.le.trans (by
      rw [mul_comm ‖ξ‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbr hH.le)))
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let f : Sch := (carrier_slice_compact huc a).toSchwartzMap
    (hu.comp (contDiff_const.prodMk e.contDiff : ContDiff ℝ ∞ (scalarSliceMap a)))
  let v := SchwartzMap.smulLeftCLM ℂ k (𝓕 f)
  have hv : (v : Space → ℂ) = fun ξ ↦ adjointLowFourier χ H u (a, ξ) := by
    funext ξ
    have hf : (f : Space → ℂ) = u ∘ scalarSliceMap a := rfl
    change SchwartzMap.smulLeftCLM ℂ k (𝓕 f) ξ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (hkc.hasTemperateGrowth hk),
      adjointLowFourier, scalarSpatialFourier, ← hf, SchwartzMap.fourier_coe]
  refine ⟨𝓕⁻ v, ?_, ?_⟩
  · rw [SchwartzMap.fourierInv_coe, hv]
    rfl
  · intro ξ
    rw [FourierTransform.fourier_fourierInv_eq, hv]

/-- The actual physical low fields satisfy the first carrier row pointwise.
This identity permits reconstruction before applying any spatial product. -/
theorem physicalCarrierLow_displacement {p : ℕ} {P g H θ χ : ℝ → ℝ}
    {b : Fin 3 → CT → ℝ} {c δ K : ℝ} {w : CT → ℂ}
    (hp : 1 < p) (ho : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (hH₀ : ∀ t, 0 < H t) (hH : ContDiff ℝ ∞ H)
    (hθ : ContDiff ℝ ∞ θ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hzero : ∀ t, 2 * K ≤ t → χ t = 0) (x : CT) :
    let u := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).1
    let v := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).2
    physicalCarrierLow χ H w x = g (θ x.1) • physicalCarrierLow χ H u x +
      (H x.1 * (oscillatorAlpha p * P (θ x.1))) • physicalCarrierLow χ H v x := by
  intro u v
  have hHne (t) := (hH₀ t).ne'
  obtain ⟨⟨hu, hus⟩, ⟨hv, hvs⟩⟩ :=
    physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH hHne hθ hb hw
  have huc := hwc.of_isClosed_subset isClosed_closure hus
  have hvc := hwc.of_isClosed_subset isClosed_closure hvs
  obtain ⟨W, hWx, hWf⟩ := exists_schwartz_physicalCarrierLow_slice hχ hzero hw hwc x.1 (hH₀ x.1)
  obtain ⟨U, hUx, hUf⟩ := exists_schwartz_physicalCarrierLow_slice hχ hzero hu huc x.1 (hH₀ x.1)
  obtain ⟨V, hVx, hVf⟩ := exists_schwartz_physicalCarrierLow_slice hχ hzero hv hvc x.1 (hH₀ x.1)
  have he : 𝓕 W = 𝓕 (g (θ x.1) • U + (H x.1 * (oscillatorAlpha p * P (θ x.1))) • V) := by
    ext ξ
    rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, FourierTransform.fourier_smul]
    simp only [add_apply, smul_apply, hWf, hUf, hVf]
    exact adjointLowFourier_physical_carrier_displacement (c := c) (δ := δ)
      hp ho hP hg h₀ hHne hH.continuous hb hw hwc (x.1, ξ)
  have he' := congrArg (fun f : Sch ↦ (𝓕⁻ f : Sch) (WithLp.toLp 2 x.2)) he
  simpa only [FourierTransform.fourierInv_fourier_eq, add_apply, smul_apply, hWx, hUx, hVx,
    Function.comp_apply, scalarSliceMap, WithLp.ofLp_toLp, Prod.eta] using he'

/-- The projected carrier reconstruction in the angular convention used
by the metric Weyl products. -/
theorem unitaryAngularFourier_low_carrier_reconstruction {p : ℕ} {P g H θ χ : ℝ → ℝ}
    {b : Fin 3 → CT → ℝ} {c δ a : ℝ} {w : CT → ℂ} {U V wₛ : Sch}
    (hp : 1 < p) (ho : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (hH : ∀ t, H t ≠ 0) (hHc : Continuous H)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwₛ : (wₛ : Space → ℂ) = w ∘ scalarSliceMap a)
    (hU : ∀ ξ, 𝓕 U ξ = adjointLowFourier χ H
      (fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).1) (a, ξ))
    (hV : ∀ ξ, 𝓕 V ξ = adjointLowFourier χ H
      (fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).2) (a, ξ))
    (x : Space) :
    𝓤 (g (θ a) • U + (H a * (oscillatorAlpha p * P (θ a))) • V) x =
      (carrierP χ (H a) x : ℂ) * 𝓤 wₛ x := by
  obtain ⟨ξ, rfl⟩ := adjointAngularFrequency.surjective x
  rw [unitaryAngularFourier_at_adjointAngularFrequency, unitaryAngularFourier_at_adjointAngularFrequency]
  simp only [FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply, smul_apply,
    hU, hV, carrierP, japaneseBracket_adjointAngularFrequency]
  have hr := adjointLowFourier_physical_carrier_displacement (θ := θ) (χ := χ)
    (c := c) (δ := δ) hp ho hP hg h₀ hH hHc hb hw hwc (a, ξ)
  dsimp only at hr
  rw [← hr, adjointLowFourier, Complex.real_smul, mul_left_comm]
  congr 2
  rw [SchwartzMap.fourier_coe, hwₛ]
  rfl

/-- The projected physical divergence is the Weyl dispersion squared on
the reconstructed displacement, plus the exact metric and cutoff errors.
The reconstruction is supplied in angular Fourier units. -/
theorem fourier_low_carrier_projected_metric
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → Sch)
    (a : Space → Sch) (L : Space → ℂ) (w U V : Sch) (g H ℓ : ℝ) (χ : ℝ → ℝ)
    {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1)
    {ρ : Space → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hρi : Integrable ρ)
    (hμ : Integrable (fun z ↦ (2 * japaneseBracket z) ^ (6 : ℕ))
      (Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))
    (hatom : ∀ η, q 0 η = L η)
    (hdensity : ∀ z ≠ 0, ∀ η, ρ z • q z η = (c₃ : ℂ) * 𝓤 (a η) z)
    (hconstant : ∀ η, L η ^ 2 = 1 + ∑ i : Fin 3, ∑ j : Fin 3,
      b₀ i j * (η i : ℂ) * (η j : ℂ))
    (hsquare : ∀ η y : Space, (L η + a η y) ^ 2 = L η ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, ((η i : ℂ) * (η j : ℂ)) * b i j y)
    (hprojection : ∀ x, 𝓤 (g • U + (H * ℓ) • V) x = (carrierP χ H x : ℂ) * 𝓤 w x)
    (x : Space) :
    let μ : Measure Space := Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    let W := g • U + (H * ℓ) • V
    (carrierP χ H x : ℂ) * 𝓤 (positiveMetricDivergence b₀ b w) x =
      weylFourierOp μ q (weylFourierOp μ q (𝓤 W)) x +
      (𝓤 (positiveMetricCorrection b W) x -
        weylPairIntegral μ μ (weylSquareRemainderAmplitude q) (𝓤 W) x) -
      ∑ i : Fin 3, ∑ j : Fin 3,
        lowCarrierCommutator volume H χ (lowCarrierMetricAmplitude (b i j) i j) (𝓤 w) x := by
  intro μ W
  have hcut := fourier_positiveMetricDivergence_carrierP_sub b₀ b H χ w W hprojection x
  have hsq := fourier_positiveMetric_sub_weyl_square b₀ b a L W x hq hρ hρ₀ hρi hμ
    hatom hdensity hconstant hsquare
  dsimp only at hsq
  linear_combination hcut + hsq


/-- Applying the dispersion to the shifted first carrier transport row
contributes the logarithmic metric rate with the diagonal shift
subtracting the original first-row damping. -/
theorem ae_low_carrier_first_row_drift
    {μ ρ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a : ℝ} {d q : ℝ → Space → Space → ℂ} {r qt : Space → Space → ℂ}
    {v : ℝ → Space → ℂ}
    (hd : WeylAmplitudeBounds (d a) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hρ : Integrable (weylPairMoment 0 0) ρ) (hν : Integrable (weylPairMoment 0 0) ν)
    (hv : Continuous (v a)) (hvs : HasCompactSupport (v a))
    (ht : ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hvt : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      deriv (fun t ↦ v t (x - z)) a) ν)
    (hvd : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)) ν)
    (f : Sch) (hf : v a = (f : Space → ℂ))
    (hrRec : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν (d a) (q a) qt y η)
    (hqNonzero : ∀ η y, weylShiftSymbol ν (q a) y η ≠ 0)
    (hqtI : ∀ η, Integrable (fun z ↦ qt z η) ν)
    (hBracketI : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude (d a) (q a) p η) (μ.prod ν))
    (hrI : ∀ η, Integrable (fun z ↦ r z η) ρ)
    (hqI : ∀ η, Integrable (fun z ↦ q a z η) ν)
    (hT : ∀ g : Sch, Integrable (fun p : Space × Space ↦ qt p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (f (p.2 - p.1) * star (g p.2))) (ν.prod volume))
    (hB : ∀ g : Sch, Integrable (fun p : (Space × Space) × Space ↦
      weylPairPoissonAmplitude (d a) (q a) p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (f (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hP : ∀ g : Sch, Integrable (fun p : (Space × Space) × Space ↦
      (r p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
       q a p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
        (f (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((ρ.prod ν).prod volume))
    (hTl : LocallyIntegrable (weylFourierOp ν qt f) volume)
    (hBl : LocallyIntegrable (weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) f) volume)
    (hPl : LocallyIntegrable (weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q a p.2 η) f) volume)
    (c δ : ℝ)
    (hvu : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) * v a (x - z)) ν) :
    let Z₁ := weylFourierOp ν (q a) (v a)
    (fun x ↦ weylFourierDrift μ d (fun t ↦ weylFourierOp ν (q t) (v t)) a x) =ᵐ[volume]
    fun x ↦ weylFourierOp ν (q a) (fun ξ ↦ weylFourierDrift μ d v a ξ +
        (c + δ / 2) • v a ξ) x +
      (weylFourierOp ρ r Z₁ x - (c + δ / 2) • Z₁ x) +
      metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a) x := by
  intro Z₁
  have he := ae_weylFourierDrift_sub_eq_metric_factor hd hr hq hμ hρ hν hv hvs ht hvt hvd
    f hf hrRec hqNonzero hqtI hBracketI hrI hqI hT hB hP hTl hBl hPl
  filter_upwards [he] with x hx
  have hi : Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierDrift μ d v a (x - z)) ν := by
    have hh := (hvt x).add ((hvd x).const_mul Complex.I)
    refine hh.congr (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, weylFourierDrift]
    ring
  have hs : weylFourierOp ν (q a) (fun ξ ↦ weylFourierDrift μ d v a ξ +
      (c + δ / 2) • v a ξ) x =
      weylFourierOp ν (q a) (weylFourierDrift μ d v a) x + (c + δ / 2) • Z₁ x := by
    simp only [Z₁, weylFourierOp, mul_add, mul_smul_comm]
    rw [integral_add hi ((hvu x).fun_smul (c + δ / 2)), integral_smul]
  rw [hs]
  change _ - _ = _ at hx
  simp only [Pi.add_apply] at hx
  linear_combination hx

local notation "J" => japaneseBracket
local notation "N" => fun (τ : Measure ℝ) (f : FT → ℂ) ↦ lpNorm f 2 (τ.prod volume)

/-- The symbol support condition in scaled metric frequency implies the
bracket-frequency support condition on the atomic shift amplitude. The
condition is closed at zero scaled frequency. -/
theorem lowCarrierAtomicAmplitude_eq_zero_of_metric_low_support
    {b : ℝ → Space → Space →L[ℝ] Space} {a H K₀ : ℝ} {ρ : Space → ℝ≥0}
    {m : Space → ℂ} {s : Space → Sch} {q : Space → Space → ℂ}
    (hH : 0 ≤ H) (hK : 0 ≤ K₀)
    (hell : ∀ y ξ, J ξ ≤ K₀ * metricDispersion b a y ξ)
    (hsupp : ∀ y ξ, (1 / 2 : ℝ) < H * metricDispersion b a y ξ →
      m ξ + s ξ y = 0)
    (hq : ∀ z ξ, q z ξ = (c₃ : ℂ) * 𝓤 (s ξ) z)
    {ξ : Space} (hξ : K₀ / 2 < H * J ξ) (z : Space) :
    lowCarrierAtomicAmplitude ρ m q z ξ = 0 := by
  have he := metric_low_symbol_eq_zero_of_bracket hH hK hell hsupp hξ
  have hconst : (s ξ : Space → ℂ) = fun _ ↦ -(m ξ) := by
    funext y
    exact (eq_neg_of_add_eq_zero_right (congrFun he y))
  have ht := (s ξ).tendsto_cocompact
  rw [hconst] at ht
  have hm : -(m ξ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  have hm₀ : m ξ = 0 := neg_eq_zero.mp hm
  have hs₀ : s ξ = 0 := by
    ext y
    exact (congrFun hconst y).trans hm
  rw [lowCarrierAtomicAmplitude, hq, hs₀, hm₀, unitaryAngularFourier_apply, angularFourier]
  simp only [← SchwartzMap.fourier_coe, FourierTransform.fourier_zero, zero_apply, mul_zero,
    smul_zero, ite_self]

/-- A uniform displacement-energy bound controls the unlocalized cutoff
drift after one outer dispersion, jointly in time and space. -/
theorem memLp_low_carrier_displacement_drift
    {τ : Measure ℝ} [SFinite τ] {σ ν : Measure Space} [SFinite σ]
    {χ : ℝ → ℝ} {h δ K₀ : ℝ} {L : ℝ≥0}
    {l q : ℝ → Space → Space → ℂ} {u : ℝ → Space → ℂ}
    (hK : 0 < K₀) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K₀ → χ t = 1) (hzero : ∀ t, 2 * K₀ ≤ t → χ t = 0)
    (hh : 0 ≤ h) (hscale : ∀ᵐ a ∂τ, carrierScale h δ a ≤ 1)
    (hσ : Integrable (fun z ↦ J z ^ (4 : ℕ)) σ)
    (hν : Integrable (fun z ↦ 2 * J z) ν)
    (hlm : ∀ a, Measurable (Function.uncurry (l a)))
    (hqm : ∀ a, Measurable (Function.uncurry (q a)))
    (hum : ∀ a, Measurable (u a))
    (hl : ∀ a z x, ‖l a z x‖ ≤ J x) (hq : ∀ a z x, ‖q a z x‖ ≤ J x) :
    let H := carrierScale h δ
    let m := fun a x ↦ ((deriv (fun t ↦ carrierP χ (H t) x) a : ℝ) : ℂ)
    let G := fun x : FT ↦ carrierQ (H x.1) x.2 • u x.1 x.2
    let E := fun a x ↦
      m a x * u a x + Complex.I * lowCarrierCommutator σ (H a) χ (q a) (u a) x
    let F := fun x : FT ↦ weylShiftIntegral ν (l x.1) (E x.1) x.2
    (∀ a, Measurable (m a)) → Measurable F → MemLp G 2 (τ.prod volume) →
    ∃ C ≥ 0, MemLp F 2 (τ.prod volume) ∧ N τ F ≤ C * N τ G := by
  intro H m G E F hmm hFm hG
  obtain ⟨A, hA, hmA⟩ := exists_lowCarrier_time_saturated_bounds hK hχ hone hzero
  let Cₜ := A * Real.sqrt (1 + (2 * K₀) ^ 2) * |δ|
  let Cₛ := 1 * 2 * ((L : ℝ) * (2 + 2 * K₀) * Real.sqrt 2 * (2 * K₀ + 1)) *
    ∫ z, J z ^ (4 : ℕ) ∂σ
  let Cₗ := ∫ z, 2 * J z ∂ν
  have hCₜ : 0 ≤ Cₜ := by dsimp only [Cₜ]; positivity
  have hCₛ : 0 ≤ Cₛ := by
    dsimp only [Cₛ]
    exact mul_nonneg (by positivity) (integral_nonneg fun x ↦
      pow_nonneg (japaneseBracket_pos x).le _)
  have hCₗ : 0 ≤ Cₗ := integral_nonneg fun x ↦ by positivity [japaneseBracket_pos x]
  refine ⟨Cₗ * (Cₜ + Cₛ), mul_nonneg hCₗ (add_nonneg hCₜ hCₛ), ?_⟩
  apply spacetime_memLp_two_of_slice_bound
    (mul_nonneg hCₗ (add_nonneg hCₜ hCₛ)) hG hFm.aestronglyMeasurable
  filter_upwards [hscale] with a ha
  intro hGa
  let Ft := fun x ↦ J x • (m a x * u a x)
  let Fs := fun x ↦ J x • lowCarrierCommutator σ (H a) χ (q a) (u a) x
  have hgrowth (x) : ‖Ft x‖ ≤ Cₜ * ‖G (a, x)‖ := by
    have hm := (hmA h δ a hh x).2.1
    simp only [Ft, G, norm_smul, norm_mul, Real.norm_of_nonneg (japaneseBracket_pos x).le,
      Real.norm_of_nonneg (carrierQ_pos_le_bracket (H a) x).1.le]
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [m, H, Cₜ, Complex.norm_real, Real.norm_eq_abs] using hm) (norm_nonneg _)
  have hFtMeas : Measurable Ft :=
    lipschitzWith_japaneseBracket.continuous.measurable.smul ((hmm a).mul (hum a))
  let major : Space → ℝ := Cₜ • fun x ↦ ‖G (a, x)‖
  have hmajor : MemLp major 2 volume := hGa.norm.const_smul Cₜ
  have hFt := hmajor.mono' hFtMeas.aestronglyMeasurable (.of_forall hgrowth)
  have hnFt : lpNorm Ft 2 volume ≤ Cₜ * lpNorm (fun x ↦ G (a, x)) 2 volume := by
    calc
      _ ≤ lpNorm major 2 volume := lpNorm_mono_real hmajor hgrowth
      _ = _ := by
        dsimp only [major]
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hCₜ,
          lpNorm_norm hGa.aestronglyMeasurable]
  obtain ⟨hFs, hnFs⟩ := memLp_lowCarrierCommutator_displacement
    (q := q a) (u := u a) (A := 1) (mul_nonneg hh (Real.exp_pos _).le) ha
    (by positivity : 0 ≤ 2 * K₀) zero_le_one hLip hzero (hqm a) (hum a)
    (by simpa only [one_mul] using hq a) hσ hGa
  have hform : (fun x ↦ J x • E a x) = Ft + Complex.I • Fs := by
    funext x
    simp only [E, smul_add, Ft, Fs, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hnorm : lpNorm (Complex.I • Fs) 2 volume = lpNorm Fs 2 volume := by
    rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul]
  have hE₂ : MemLp (fun x ↦ J x • E a x) 2 volume := by
    rw [hform]
    exact hFt.add (hFs.const_smul Complex.I)
  have hEn : lpNorm (fun x ↦ J x • E a x) 2 volume ≤
      (Cₜ + Cₛ) * lpNorm (fun x ↦ G (a, x)) 2 volume := by
    rw [hform, add_mul]
    refine (lpNorm_add_le hFt (by norm_num)).trans ?_
    rw [hnorm]
    exact add_le_add hnFt hnFs
  obtain ⟨hF₂, hFn⟩ := memLp_lowCarrier_outer_dispersion
    (A := fun _ ↦ 1) (hlm a) (.of_forall fun z x ↦ by simpa only [one_mul] using hl a z x)
    (by simpa only [one_mul] using hν) hE₂
  refine ⟨hF₂, hFn.trans ?_⟩
  rw [mul_assoc]
  simpa only [Cₗ, one_mul] using mul_le_mul_of_nonneg_left hEn hCₗ

/-- Both pieces of the cutoff drift commutator on the first carrier row
decay after an outer dispersion and left localization. The incoming
energy is the saturated displacement norm. The differentiated cutoff
uses the same scale as the spatial commutator. -/
theorem tendsto_lpNorm_low_carrier_localized_displacement_drift
    {τ : Measure ℝ} [SFinite τ] {μ : Fin 3 → Measure Space}
    [∀ i, IsFiniteMeasure (μ i)]
    {χ : ℝ → ℝ} {K₀ B δ : ℝ} {L : ℝ≥0} {h : ℕ → ℝ}
    {p l q : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K₀) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K₀ → χ t = 1) (hzero : ∀ t, 2 * K₀ ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (6 : ℕ)) (μ i)) :
    let H := fun n ↦ carrierScale (h n) δ
    let m := fun n a x ↦ ((deriv (fun t ↦ carrierP χ (H n t) x) a : ℝ) : ℂ)
    let G := fun n (ax : FT) ↦ carrierQ (H n ax.1) ax.2 • u n ax.1 ax.2
    let S := fun n (t : FT × (Fin 3 → Space)) ↦
      lowCarrierLocalizedKernel (H n t.1.1) 1 χ
        (p n t.1.1) (l n t.1.1) (q n t.1.1) (u n t.1.1) t.1.2 t.2
    let T := fun n (t : FT × (Fin 2 → Space)) ↦
      lowCarrierTimeLocalizedKernel (p n t.1.1) (l n t.1.1) (m n t.1.1)
        (u n t.1.1) t.1.2 t.2
    let E := fun n (ax : FT) ↦
      Complex.I * weylShiftIntegral (μ 0) (p n ax.1)
        (weylShiftIntegral (μ 1) (l n ax.1)
          (lowCarrierCommutator (μ 2) (H n ax.1) χ (q n ax.1) (u n ax.1))) ax.2 +
      weylShiftIntegral (μ 0) (p n ax.1)
        (weylShiftIntegral (μ 1) (l n ax.1)
          (fun y ↦ m n ax.1 y * u n ax.1 y)) ax.2
    (∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1) →
    (∀ n a z x, K₀ / 2 < H n a * J x → p n a z x = 0) →
    (∀ n a z x, ‖p n a z x‖ ≤ 1) → (∀ n a z x, ‖l n a z x‖ ≤ J x) →
    (∀ n a z x, ‖q n a z x‖ ≤ J x) →
    (∀ n, Measurable (S n)) → (∀ n, Measurable (T n)) →
    (∀ n, Measurable (G n)) → (∀ n, MemLp (G n) 2 (τ.prod volume)) →
    (∀ n, N τ (G n) ≤ B) →
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
    Tendsto (fun n ↦ N τ (E n)) atTop (𝓝 0) := by
  intro H m G S T E hH hsupp hp hl hq hS hT hG hG₂ hGB
  obtain ⟨_, _, hsEq, hspace, hspaceLim⟩ :=
    tendsto_lpNorm_lowCarrierLocalized_measure (μ := μ) (τ := τ) (H := H)
      (p := p) (l := l) (q := q) (v := u) false 0 hK hLip hone hzero hh hh₀ hH hM
      hsupp hp hl (by simpa only [Nat.zero_add, pow_one] using hq) hS
      (by simpa only [Bool.false_eq_true, ite_false, pow_zero, one_mul] using hG)
      (by simpa only [Bool.false_eq_true, ite_false, pow_zero, one_mul] using hG₂)
      (by simpa only [Bool.false_eq_true, ite_false, pow_zero, one_mul] using hGB)
  let ν : Fin 2 → Measure Space := ![μ 0, μ 1]
  let : ∀ i, IsFiniteMeasure (ν i) := by
    intro i
    fin_cases i <;> dsimp [ν] <;> infer_instance
  obtain ⟨C, hC, hCbound⟩ := exists_lowCarrier_time_saturated_bounds hK hχ hone hzero
  let A := C * Real.sqrt (1 + (2 * K₀) ^ 2) * |δ|
  have htimeS (n a x) : H n a * J x < K₀ → m n a x = 0 := by
    intro hx
    exact Complex.ofReal_eq_zero.mpr ((hCbound (h n) δ a (hh₀ n) x).2.2 hx)
  have htimeB (n a x) : J x ^ 1 * ‖m n a x‖ ≤ A * carrierQ (H n a) x := by
    simpa only [m, H, A, pow_one, Complex.norm_real, Real.norm_eq_abs] using
      (hCbound (h n) δ a (hh₀ n) x).2.1
  have hMν (i : Fin 2) : Integrable (fun z ↦ J z ^ (1 + 1 : ℕ)) (ν i) := by
    fin_cases i
    · exact integrable_japaneseBracket_pow_of_le (hM 0) (by decide)
    · exact integrable_japaneseBracket_pow_of_le (hM 1) (by decide)
  obtain ⟨_, htEq, htime, htimeLim⟩ :=
    tendsto_lpNorm_lowCarrierTimeLocalized_measure (μ := ν) (τ := τ)
      (H := H) (p := p) (l := l) (m := m) (v := u) (w := fun n a x ↦ carrierQ (H n a) x)
      1 hK (show 0 ≤ A by dsimp only [A]; positivity) hh hh₀
      (fun n ↦ (hH n).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩)
      hMν hsupp htimeS hp (by simpa only [pow_one] using hl)
      (fun n ↦ .of_forall fun a x ↦ (carrierQ_pos_le_bracket (H n a) x).1.le)
      (fun n ↦ .of_forall (htimeB n)) hT hG hG₂ hGB
  let spaceTerm := fun n (ax : FT) ↦ ∫ z, S n (ax, z) ∂(Measure.pi μ)
  let timeTerm := fun n (ax : FT) ↦ ∫ z, T n (ax, z) ∂(Measure.pi ν)
  have hsMem (n) : MemLp (spaceTerm n) 2 (τ.prod volume) := hspace n
  have htMem (n) : MemLp (timeTerm n) 2 (τ.prod volume) := htime n
  have hsLim : Tendsto (fun n ↦ N τ (spaceTerm n)) atTop (𝓝 0) := hspaceLim
  have htLim : Tendsto (fun n ↦ N τ (timeTerm n)) atTop (𝓝 0) := htimeLim
  have hnorm (n) : N τ (Complex.I • spaceTerm n) = N τ (spaceTerm n) := by
    dsimp only
    rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul]
  have hEq (n) : (Complex.I • spaceTerm n + timeTerm n) =ᵐ[τ.prod volume] E n := by
    filter_upwards [hsEq n, htEq n] with ax hs ht
    simp only [Bool.false_eq_true, ite_false, one_smul] at hs
    change Complex.I * spaceTerm n ax + timeTerm n ax = E n ax
    dsimp only [spaceTerm, timeTerm, ν, E] at *
    rw [hs, ht]
    rfl
  have hE (n) : MemLp (E n) 2 (τ.prod volume) :=
    (memLp_congr_ae (hEq n)).mp (((hsMem n).const_smul Complex.I).add (htMem n))
  have htri (n) : N τ (E n) ≤ N τ (spaceTerm n) + N τ (timeTerm n) := by
    have he : N τ (E n) = N τ (Complex.I • spaceTerm n + timeTerm n) := by
      change lpNorm (E n) 2 (τ.prod volume) =
        lpNorm (Complex.I • spaceTerm n + timeTerm n) 2 (τ.prod volume)
      simp only [← toReal_eLpNorm, eLpNorm_congr_ae (hEq n)]
    rw [he, ← hnorm n]
    exact lpNorm_add_le ((hsMem n).const_smul Complex.I) (by norm_num)
  exact ⟨hE, squeeze_zero (fun _ ↦ lpNorm_nonneg) htri
    (by simpa only [add_zero] using hsLim.add htLim)⟩

end

end NLW
