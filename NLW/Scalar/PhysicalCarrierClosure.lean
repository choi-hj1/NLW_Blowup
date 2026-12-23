module

public import NLW.Scalar.AdjointLowRealization
public import NLW.Scalar.CarrierReconstruction

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.CarrierCutoff
import all NLW.Scalar.AdjointLowSpacetime
import NLW.Oscillator.Existence
import NLW.Scalar.AdjointGraphConvergence
import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Physical carrier amplitudes and their low-frequency estimates -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology FourierTransform SchwartzMap

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "Y" => EuclideanSpace ℝ (Fin 3)
local notation "FT" => ℝ × Y
local notation "N" => fun f : FT → ℂ ↦ lpNorm f 2 volume

variable {n : ℕ}

private theorem carrier_transport_smooth {b : Fin n → ScalarCoordinates n → ℝ}
    {w : ScalarCoordinates n → ℂ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (scalarTransport b w) := by
  have hd {f : ScalarCoordinates n → ℂ} (hf : ContDiff ℝ ∞ f) (e : ScalarCoordinates n) :
      ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x e) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  unfold scalarTransport scalarSkewDirection
  apply (hd hw _).add
  rw [show ∀ (F : Fin n → ScalarCoordinates n → ℂ), (∑ i, F i) =
    (fun x ↦ ∑ i, F i x) from fun F ↦ funext fun x ↦ Finset.sum_apply x _ F]
  exact ContDiff.sum fun i _ ↦ (((hb i).smul (hd hw (scalarSpatialDirection i))).add
    (hd ((hb i).smul hw) (scalarSpatialDirection i))).const_smul (1 / 2 : ℝ)

private theorem carrier_transport_support {b : Fin n → ScalarCoordinates n → ℝ}
    (w : ScalarCoordinates n → ℂ) :
    tsupport (scalarTransport b w) ⊆ tsupport w := by
  intro x hx
  by_contra h
  have hz : w =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hDz : scalarTransport b w =ᶠ[𝓝 x] 0 := by
    have hd : fderiv ℝ w =ᶠ[𝓝 x] fderiv ℝ (0 : ScalarCoordinates n → ℂ) := hz.fderiv
    have hm (i : Fin n) : (b i • w) =ᶠ[𝓝 x] 0 := hz.mono fun y hy ↦ by
      change w y = 0 at hy
      change b i y • w y = 0
      rw [hy, smul_zero]
    have hm' (i : Fin n) : fderiv ℝ (b i • w) =ᶠ[𝓝 x] fderiv ℝ (0 : ScalarCoordinates n → ℂ) :=
      (hm i).fderiv
    filter_upwards [hd, eventually_all.mpr hm'] with y hy hmul
    simp only [fderiv_zero] at hy hmul
    simp [scalarTransport, scalarSkewDirection, hy, hmul]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hDz) hx

/-- The inverse carrier matrix applied to the physical displacement and shifted
momentum. The second row is divided by the physical scale to give velocity. -/
@[expose] def physicalCarrierAmplitudes (p : ℕ) (P g H θ : ℝ → ℝ)
    (b : Fin n → ScalarCoordinates n → ℝ) (c δ : ℝ)
    (w : ScalarCoordinates n → ℂ) (x : ScalarCoordinates n) : ℂ × ℂ :=
  let z := H x.1 • (scalarTransport b w x + (c + δ / 2) • w x)
  let uv := carrierInverse p P g (θ x.1) (w x) z
  (uv.1, (H x.1)⁻¹ • uv.2)

/-- The physical carrier amplitudes are smooth and supported in the support of
the original displacement. -/
theorem physical_carrier_amplitudes_smooth_support {p : ℕ} {P g H θ : ℝ → ℝ}
    {b : Fin n → ScalarCoordinates n → ℝ} {c δ : ℝ} {w : ScalarCoordinates n → ℂ}
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hH : ContDiff ℝ ∞ H) (hH₀ : ∀ a, H a ≠ 0) (hθ : ContDiff ℝ ∞ θ)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hw : ContDiff ℝ ∞ w) :
    let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
    let v := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).2
    (ContDiff ℝ ∞ u ∧ tsupport u ⊆ tsupport w) ∧
      (ContDiff ℝ ∞ v ∧ tsupport v ⊆ tsupport w) := by
  intro u v
  obtain ⟨hPs, hgs⟩ := oscillator_contDiff hP hg
  have hPa := hPs.comp (hθ.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ScalarCoordinates n → ℝ)))
  have hga := hgs.comp (hθ.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ScalarCoordinates n → ℝ)))
  have hz := (hH.comp contDiff_fst).smul
    ((carrier_transport_smooth hb hw).add (hw.const_smul (c + δ / 2)))
  refine ⟨⟨?_, closure_minimal (fun x hx ↦ ?_) isClosed_closure⟩,
    ⟨?_, closure_minimal (fun x hx ↦ ?_) isClosed_closure⟩⟩
  · exact (((contDiff_const.mul hga).div_const _).smul hw).sub
      (((contDiff_const.mul hPa).div_const _).smul hz)
  · by_contra hn
    exact hx (by simp only [u, physicalCarrierAmplitudes, carrierInverse, image_eq_zero_of_notMem_tsupport (fun ht ↦ hn (carrier_transport_support w ht)),
      image_eq_zero_of_notMem_tsupport hn, smul_zero, add_zero, sub_zero])
  · exact ((hH.inv hH₀).comp contDiff_fst).smul
      (((hga.div_const _).smul hz).add (((hPa.pow _).div_const _).smul hw))
  · by_contra hn
    exact hx (by simp only [v, physicalCarrierAmplitudes, carrierInverse, image_eq_zero_of_notMem_tsupport (fun ht ↦ hn (carrier_transport_support w ht)),
      image_eq_zero_of_notMem_tsupport hn, smul_zero, add_zero])

private def carrierDrift (b : Fin n → ScalarCoordinates n → ℝ)
    (x : ScalarCoordinates n) : ScalarCoordinates n := (1, fun i ↦ b i x)

private theorem carrierDrift_eq (b : Fin n → ScalarCoordinates n → ℝ)
    (x : ScalarCoordinates n) :
    carrierDrift b x = (1, 0) + ∑ i, b i x • scalarSpatialDirection i := by
  ext j
  · simp [carrierDrift, scalarSpatialDirection, Prod.fst_sum]
  · simp [carrierDrift, scalarSpatialDirection, Prod.snd_sum, Finset.sum_apply,
      Pi.single_apply, mul_ite]

private theorem carrier_transport_along {b : Fin n → ScalarCoordinates n → ℝ}
    (hb : ∀ i, Differentiable ℝ (b i)) {f : ScalarCoordinates n → ℂ}
    (hf : Differentiable ℝ f) {γ : ℝ → ScalarCoordinates n} {t s : ℝ}
    (hγ : HasDerivAt γ (carrierDrift b (γ t)) t) :
    carrierTransport
      (fun a ↦ (∑ i, fderiv ℝ (b i) (γ a) (scalarSpatialDirection i)) / 2)
      s (f ∘ γ) t = (scalarTransport b f + s • f) (γ t) := by
  have hd := ((hf (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).deriv
  rw [carrierTransport, hd, carrierDrift_eq, map_add, map_sum, Pi.add_apply,
    scalarTransport_apply (fun i ↦ hb i _) (hf _)]
  simp only [map_smul, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_add, Function.comp_apply]
  ring

/-- The pointwise inverse amplitudes satisfy the physical transport system.
The pullback along a local drift characteristic includes half the spatial
divergence in both equations. -/
theorem physical_carrier_system {p : ℕ} {P g H θ : ℝ → ℝ}
    {b : Fin n → ScalarCoordinates n → ℝ}
    {m : Fin n → Fin n → ScalarCoordinates n → ℝ} {W : ScalarCoordinates n → ℝ}
    {c δ : ℝ} {w : ScalarCoordinates n → ℂ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (hH : ContDiff ℝ ∞ H) (hH₀ : ∀ a, H a ≠ 0)
    (hH' : ∀ a, HasDerivAt H (-δ * H a) a)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ a, HasDerivAt θ (H a)⁻¹ a)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hw : ContDiff ℝ ∞ w) :
    let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
    let v := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).2
    let f := scalarShiftedOperator b m
      (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W x) c w
    let r := scalarDivergenceOperator m w + (fun x ↦ (W x + δ ^ 2 / 4) • w x) - f
    scalarTransport b u + (c + δ / 2) • u =
      v + (fun x ↦ (H x.1 * (oscillatorAlpha p * P (θ x.1) / smallHillEnergy p P g)) • r x) ∧
    scalarTransport b v + (c - δ / 2) • v =
      (fun x ↦ (- (g (θ x.1) / smallHillEnergy p P g)) • r x) := by
  intro u v f r
  obtain ⟨⟨hus, _⟩, ⟨hvs, _⟩⟩ :=
    physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH hH₀ hθ hb hw
  have hd : ContDiff ℝ 1 (carrierDrift b) :=
    contDiff_const.prodMk (contDiff_pi.mpr fun i ↦ (hb i).of_le (by simp))
  have hbd i := (hb i).differentiable (by simp)
  have hwd := hw.differentiable (by simp)
  have hs (x : ScalarCoordinates n) :
      (scalarTransport b u + (c + δ / 2) • u) x =
        (v + (fun y ↦ (H y.1 * (oscillatorAlpha p * P (θ y.1) / smallHillEnergy p P g)) • r y)) x ∧
      (scalarTransport b v + (c - δ / 2) • v) x =
        (- (g (θ x.1) / smallHillEnergy p P g)) • r x := by
    obtain ⟨γ, hγx, ε, hε, hγ⟩ :=
      (hd.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ x.1
    let bγ := fun t ↦ (∑ i, fderiv ℝ (b i) (γ t) (scalarSpatialDirection i)) / 2
    have hγe : ∀ᶠ t in 𝓝 x.1, HasDerivAt γ (carrierDrift b (γ t)) t :=
      (show ∀ᶠ t in 𝓝 x.1, t ∈ Ioo (x.1 - ε) (x.1 + ε) from
        Ioo_mem_nhds (by linarith) (by linarith)).mono fun t ht ↦ hγ t ht
    have hγ₀ := hγe.self_of_nhds
    have ht : HasDerivAt (Prod.fst ∘ γ) 1 x.1 :=
      (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt _ hγ₀
    have hHt : HasDerivAt (H ∘ Prod.fst ∘ γ) (-δ * H (γ x.1).1) x.1 := by
      simpa only [mul_one] using (hH' (γ x.1).1).comp x.1 ht
    have hθt : HasDerivAt (θ ∘ Prod.fst ∘ γ) (H (γ x.1).1)⁻¹ x.1 := by
      simpa only [mul_one] using (hθ' (γ x.1).1).comp x.1 ht
    have hA : carrierTransport bγ c (w ∘ γ) =ᶠ[𝓝 x.1]
        (scalarTransport b w + c • w) ∘ γ :=
      hγe.mono fun _ ht' ↦ carrier_transport_along hbd hwd ht'
    have hAs := (carrier_transport_smooth hb hw).add (hw.const_smul c)
    have hAd := hAs.differentiable (by simp)
    have hAt : DifferentiableAt ℝ (carrierTransport bγ c (w ∘ γ)) x.1 :=
      ((hAd _).comp _ hγ₀.differentiableAt).congr_of_eventuallyEq hA
    let UV := carrierAmplitudes p P g (H ∘ Prod.fst ∘ γ) (θ ∘ Prod.fst ∘ γ) bγ c δ (w ∘ γ)
    have huv : UV =ᶠ[𝓝 x.1] (fun y ↦ physicalCarrierAmplitudes p P g H θ b c δ w y) ∘ γ := by
      filter_upwards [hγe] with t ht'
      have he := carrierInverse_momentum (p := p) (H := H ∘ Prod.fst ∘ γ) (t := t) (P := P) (g := g) (θ := θ ∘ Prod.fst ∘ γ)
        (b := bγ) (c := c) (δ := δ) (w ∘ γ) (hH₀ (γ t).1)
      simp only [carrierMomentum, Function.comp_apply] at he
      rw [carrier_transport_along hbd hwd ht', ← RCLike.real_smul_eq_coe_mul] at he
      change UV t = _
      simp only [physicalCarrierAmplitudes, Function.comp_apply, Pi.add_apply, Pi.smul_apply] at he ⊢
      rw [he, smul_smul, inv_mul_cancel₀ (hH₀ (γ t).1), one_smul]
    have hue : (fun t ↦ (UV t).1) =ᶠ[𝓝 x.1] u ∘ γ := huv.mono fun _ h ↦ congrArg Prod.fst h
    have hve : (fun t ↦ (UV t).2) =ᶠ[𝓝 x.1] v ∘ γ := huv.mono fun _ h ↦ congrArg Prod.snd h
    have htransport {s : ℝ} {F : ℝ → ℂ} {a : ScalarCoordinates n → ℂ}
        (he : F =ᶠ[𝓝 x.1] a ∘ γ) (ha : ContDiff ℝ ∞ a) :
        carrierTransport bγ s F x.1 = (scalarTransport b a + s • a) x := by
      have ht' := carrier_transport_along hbd (ha.differentiable (by simp)) (s := s) hγ₀
      rw [carrierTransport, he.deriv_eq, he.self_of_nhds, ← carrierTransport, ht', hγx]
    have hf : carrierResidual p P (H ∘ Prod.fst ∘ γ) (θ ∘ Prod.fst ∘ γ) bγ (W ∘ γ)
        c (w ∘ γ) (scalarDivergenceOperator m w ∘ γ) x.1 = f x := by
      rw [carrierResidual, htransport hA hAs]
      simp only [f, scalarShiftedOperator, Function.comp_apply, hγx, Pi.add_apply, Pi.smul_apply, Pi.smul_apply',
        RCLike.real_smul_eq_coe_mul, RCLike.ofReal_add, RCLike.ofReal_mul,
        RCLike.ofReal_inv, RCLike.ofReal_pow]
      ring
    have he := carrier_system (H := H ∘ Prod.fst ∘ γ) (θ := θ ∘ Prod.fst ∘ γ)
      (b := bγ) (c := c) (δ := δ) (t := x.1) (W₀ := W ∘ γ) (w ∘ γ) (scalarDivergenceOperator m w ∘ γ)
      hp ho hP hg h₀ (hH₀ (γ x.1).1) hHt hθt (hwd.differentiableAt.comp _ hγ₀.differentiableAt) hAt
    change carrierTransport bγ (c + δ / 2) (fun t ↦ (UV t).1) x.1 = _ ∧
      carrierTransport bγ (c + δ / 2 - δ) (fun t ↦ (UV t).2) x.1 = _ at he
    rw [htransport hue hus, htransport hve hvs, hf, hve.self_of_nhds,
      show c + δ / 2 - δ = c - δ / 2 by ring] at he
    simpa only [Function.comp_apply, hγx, r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_neg, mul_div_assoc] using he
  exact ⟨funext fun x ↦ (hs x).1, funext fun x ↦ (hs x).2⟩

/-- The physical flux has the minus-divergence sign of the spatial operator. -/
theorem scalar_divergence_eq_neg_spatial_flux
    (m : Fin n → Fin n → ScalarCoordinates n → ℝ) (w : ScalarCoordinates n → ℂ) :
    scalarDivergenceOperator m w = -(∑ i, scalarSpatialDeriv i
      (∑ j, m i j • scalarSpatialDeriv j w)) := by
  rfl

private theorem carrier_fourier_sub {f g : CT → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    scalarSpatialFourier (f - g) = scalarSpatialFourier f - scalarSpatialFourier g := by
  funext z
  simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_spatial_fourier_kernel hf hfc z)
    (integrable_spatial_fourier_kernel hg hgc z)

/-- Spatial Fourier transformation intertwines the physical inverse rows with
the inverse on Fourier displacement and Fourier scale-weighted transport. -/
theorem physical_carrier_amplitudes_fourier
    {p : ℕ} {P g H θ : ℝ → ℝ} {b : Fin 3 → CT → ℝ} {c δ : ℝ} {w : CT → ℂ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hH : Continuous H) :
    let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
    let v := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).2
    let W := scalarSpatialFourier w
    let Z := scalarSpatialFourier (fun x ↦ H x.1 • scalarTransport b w x)
    let uv := carrierFourierInverse p P g H θ c δ W Z
    ∀ z : FT, scalarSpatialFourier u z = (uv z).1 ∧
      scalarSpatialFourier v z = (H z.1)⁻¹ • (uv z).2 := by
  intro u v W Z uv z
  let A := scalarTransport b w + (c + δ / 2) • w
  let m : CT → ℂ := fun x ↦ H x.1 • A x
  have hDc : HasCompactSupport (scalarTransport b w) :=
    hwc.of_isClosed_subset isClosed_closure (carrier_transport_support w)
  have hD := (carrier_transport_smooth hb hw).continuous
  have hAw : Continuous ((c + δ / 2) • w) := hw.continuous.const_smul _
  have hAc : HasCompactSupport A := hDc.add hwc.smul_left
  have hm : Continuous m := (hH.comp continuous_fst).smul (hD.add hAw)
  have hmc : HasCompactSupport m := hAc.smul_left (f := H ∘ Prod.fst)
  have hs (k : ℝ → ℝ) (f : CT → ℂ) : scalarSpatialFourier (fun x ↦ k x.1 • f x) z =
      k z.1 • scalarSpatialFourier f z := congrFun (spatial_fourier_time_smul k f) z
  have hconst (k : ℝ) (f : CT → ℂ) : scalarSpatialFourier (k • f) z =
      k • scalarSpatialFourier f z := hs (fun _ ↦ k) f
  have he : scalarSpatialFourier m z = Z z + (H z.1 * (c + δ / 2)) • W z := by
    change scalarSpatialFourier (fun x ↦ H x.1 •
      (scalarTransport b w + (c + δ / 2) • w) x) z = _
    rw [hs, spatial_fourier_add hD hDc hAw hwc.smul_left, Pi.add_apply, hconst,
      smul_add, smul_smul]
    exact congrArg (· + (H z.1 * (c + δ / 2)) • W z) (hs H (scalarTransport b w)).symm
  let k₁ : ℝ → ℝ := fun a ↦ (1 + oscillatorAlpha p) * g (θ a) / smallHillEnergy p P g
  let k₂ : ℝ → ℝ := fun a ↦ oscillatorAlpha p * P (θ a) / smallHillEnergy p P g
  let k₃ : ℝ → ℝ := fun a ↦ g (θ a) / smallHillEnergy p P g
  let k₄ : ℝ → ℝ := fun a ↦ P (θ a) ^ p / smallHillEnergy p P g
  constructor
  · change scalarSpatialFourier (k₁ z.1 • w - k₂ z.1 • m) z = _
    rw [carrier_fourier_sub (hw.continuous.const_smul _) hwc.smul_left
      (hm.const_smul _) hmc.smul_left, Pi.sub_apply]
    rw [hconst, hconst, he]
    rfl
  · change scalarSpatialFourier ((H z.1)⁻¹ • (k₃ z.1 • m + k₄ z.1 • w)) z = _
    rw [hconst,
      spatial_fourier_add (hm.const_smul _) hmc.smul_left (hw.continuous.const_smul _) hwc.smul_left,
      Pi.add_apply, hconst, hconst, he]
    rfl

private theorem carrier_memLp_angular {F : FT → ℂ} :
    MemLp F 2 (adjointAngularMeasure 3) ↔ MemLp (F ∘ adjointAngularCoordinates) 2 volume :=
  adjointAngularCoordinates.memLp_map_measure_iff

private theorem carrier_lpNorm_angular (F : FT → ℂ) :
    lpNorm F 2 (adjointAngularMeasure 3) = N (F ∘ adjointAngularCoordinates) := by
  simp only [← toReal_eLpNorm, adjointAngularMeasure,
    adjointAngularCoordinates.measurableEmbedding.eLpNorm_map_measure]

private theorem carrier_fourier_zero {f : CT → ℂ} (hf : ∀ x : CT, x.1 < 0 → f x = 0)
    (z : FT) (hz : z.1 < 0) : scalarSpatialFourier f z = 0 := by
  have he : f ∘ scalarSliceMap z.1 = 0 := funext fun y ↦ hf (scalarSliceMap z.1 y) hz
  rw [scalarSpatialFourier, he, Real.fourier_eq]
  simp

private theorem forward_tsupport {w : CT → ℂ} (hw : ∀ x : CT, x.1 < 0 → w x = 0) :
    tsupport w ⊆ {x : CT | 0 ≤ x.1} :=
  closure_minimal (fun x hx ↦ le_of_not_gt fun h ↦ hx (hw x h))
    (isClosed_le continuous_const continuous_fst)

private theorem carrier_inverse_estimates
    {p : ℕ} {P g : ℝ → ℝ} {c δ K : ℝ} {χ : ℝ → ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) (hδ : 0 ≤ δ)
    (hK : 1 ≤ K) (hχ : Measurable χ) (hbχ : ∀ a, χ a ∈ Icc 0 1)
    (hone : ∀ a, a ≤ K → χ a = 1) (hzero : ∀ a, 2 * K ≤ a → χ a = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h B : ℝ} {θ : ℝ → ℝ} {b : Fin 3 → CT → ℝ} {w : CT → ℂ},
      let H := carrierScale h δ
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
      let v := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).2
      let W := fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z
      let Z := fun z : FT ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (fun x ↦ H x.1 • scalarTransport b w x) z
      let Uq := fun z : FT ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier u z
      let Vr := fun z : FT ↦ carrierR (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier v z
      let err := fun z : FT ↦ scalarSpatialFourier w z - g (θ z.1) • adjointLowFourier χ H u z
      0 < h → h ≤ 1 → 0 ≤ B → Measurable θ →
      (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ x : CT, x.1 < 0 → w x = 0) → MemLp Z 2 volume → N W ≤ B → N Z ≤ B →
      (MemLp Uq 2 volume ∧ N Uq ≤ C * B) ∧ (MemLp Vr 2 volume ∧ N Vr ≤ C * B) ∧
      (MemLp (scalarSpatialFourier v) 2 volume →
        MemLp err 2 volume ∧ N err ≤ h * (C * B + C * N (scalarSpatialFourier v))) := by
  let α := oscillatorAlpha p
  let E := smallHillEnergy p P g
  let A := max 1 (E / α)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 ≤ α := (div_pos zero_lt_two (sub_pos.mpr hp')).le
  have hE := smallHillEnergy_pos hp ho hP hg h₀
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  let C₁ := (1 + α) * Real.sqrt E / E + (α * A / E) * (1 + |c + δ / 2|)
  let C₂ := (Real.sqrt E / E) * (1 + |c + δ / 2|) + A ^ p / E
  let C := C₁ + C₂ + Real.sqrt E * Real.sqrt 2 * C₁ + α * A
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hC : 0 ≤ C := by positivity
  have hCe : Real.sqrt E * Real.sqrt 2 * C₁ ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ α * A by positivity]
  have hCa : α * A ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ Real.sqrt E * Real.sqrt 2 * C₁ by positivity]
  refine ⟨C, hC, ?_⟩
  intro h B θ b w H u v W Z Uq Vr err hh hh₁ hB hθ hb hw hwc hwf hZ hWB hZB
  let H' : ℝ → ℝ := fun a ↦ H (max 0 a)
  have hHs : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id))
  have hH'm : Measurable H' := hHs.continuous.measurable.comp (measurable_const.max measurable_id)
  have hHs' (a : ℝ) : H' a ∈ Ioc 0 h :=
    ⟨mul_pos hh (Real.exp_pos _), (carrierScale_mem_Icc hh.le hδ (le_max_left 0 a)).2⟩
  have hH'e {a : ℝ} (ha : 0 ≤ a) : H' a = H a := congrArg H (max_eq_right ha)
  let F := scalarSpatialFourier w
  let D := scalarSpatialFourier (fun x ↦ H x.1 • scalarTransport b w x)
  let Fa := adjointAngularProfile F
  let Da := adjointAngularProfile D
  let wa : FT → ℂ := fun z ↦ japaneseBracket z.2 • Fa z
  let za : FT → ℂ := fun z ↦ carrierQ (H' z.1) z.2 • Da z
  have pull (G : FT → ℂ) (z : FT) :
      adjointAngularProfile G (adjointAngularCoordinates z) = G z :=
    congrArg G (adjointAngularCoordinates.symm_apply_apply z)
  have hFz (z : FT) (hz : z.1 < 0) : F z = 0 := carrier_fourier_zero hwf z hz
  have hDz (z : FT) (hz : z.1 < 0) : D z = 0 := by
    apply carrier_fourier_zero (f := fun x ↦ H x.1 • scalarTransport b w x) _ z hz
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht ↦
      (not_le_of_gt hx) (forward_tsupport hwf (carrier_transport_support w ht))), smul_zero]
  have hwa : wa ∘ adjointAngularCoordinates = W := by
    funext z
    change japaneseBracket (adjointAngularFrequency z.2) •
      adjointAngularProfile F (adjointAngularCoordinates z) = W z
    rw [pull, japaneseBracket_adjointAngularFrequency]
  have hza : za ∘ adjointAngularCoordinates = Z := by
    funext z
    change carrierQ (H' z.1) (adjointAngularFrequency z.2) •
      adjointAngularProfile D (adjointAngularCoordinates z) =
      carrierQ (H z.1) (adjointAngularFrequency z.2) • D z
    rw [pull]
    by_cases hz : 0 ≤ z.1
    · rw [hH'e hz]
    · rw [hDz z (lt_of_not_ge hz), smul_zero, smul_zero]
  have hF : AEStronglyMeasurable Fa (adjointAngularMeasure 3) := by
    rw [adjointAngularMeasure, adjointAngularCoordinates.measurableEmbedding.aestronglyMeasurable_map_iff,
      show Fa ∘ adjointAngularCoordinates = F from funext (pull F)]
    exact (memLp_scalarSpatialFourier_test hw hwc).aestronglyMeasurable
  have hwaL : MemLp wa 2 (adjointAngularMeasure 3) :=
    carrier_memLp_angular.mpr (hwa ▸ (scalarBracketFrequency_plancherel hw hwc).1)
  have hzaL : MemLp za 2 (adjointAngularMeasure 3) :=
    carrier_memLp_angular.mpr (hza ▸ hZ)
  have hwan : lpNorm wa 2 (adjointAngularMeasure 3) ≤ B := by
    rw [carrier_lpNorm_angular, hwa]
    exact hWB
  have hzan : lpNorm za 2 (adjointAngularMeasure 3) ≤ B := by
    rw [carrier_lpNorm_angular, hza]
    exact hZB
  let UV := carrierFourierInverse p P g H' θ c δ Fa Da
  let va : FT → ℂ := fun z ↦ (H' z.1)⁻¹ • (UV z).2
  let qua : FT → ℂ := fun z ↦ carrierQ (H' z.1) z.2 • (UV z).1
  let qva : FT → ℂ := fun z ↦ carrierQ (H' z.1) z.2 • (UV z).2
  let ea : FT → ℂ := fun z ↦ Fa z - g (θ z.1) • (carrierP χ (H' z.1) z.2 • (UV z).1)
  have hphys := physical_carrier_amplitudes_fourier (p := p) (P := P) (g := g) (θ := θ)
    (c := c) (δ := δ) hb hw hwc hHs.continuous
  have huv (z : FT) :
      UV (adjointAngularCoordinates z) =
        carrierFourierInverse p P g H θ c δ F D z := by
    change carrierInverse p P g (θ z.1) (Fa (adjointAngularCoordinates z))
        (Da (adjointAngularCoordinates z) + (H' z.1 * (c + δ / 2)) • Fa (adjointAngularCoordinates z)) =
      carrierInverse p P g (θ z.1) (F z) (D z + (H z.1 * (c + δ / 2)) • F z)
    simp only [Fa, Da, pull]
    by_cases hz : 0 ≤ z.1
    · rw [hH'e hz]
    · rw [hFz z (lt_of_not_ge hz), smul_zero, smul_zero]
  have huvz (z : FT) (hz : z.1 < 0) : UV (adjointAngularCoordinates z) = (0, 0) := by
    rw [huv z]
    simp only [carrierFourierInverse, carrierInverse, hFz z hz, hDz z hz,
      smul_zero, add_zero, sub_zero]
  have hva : va ∘ adjointAngularCoordinates = scalarSpatialFourier v := by
    funext z
    change (H' z.1)⁻¹ • (UV (adjointAngularCoordinates z)).2 = _
    rw [(hphys z).2]
    by_cases hz : 0 ≤ z.1
    · rw [huv z, hH'e hz]
    · have hzeroUV := congrArg Prod.snd (huvz z (lt_of_not_ge hz))
      rw [← huv z, hzeroUV]
      simp only [smul_zero]
  have hqua : qua ∘ adjointAngularCoordinates = Uq := by
    funext z
    change carrierQ (H' z.1) (adjointAngularFrequency z.2) • (UV (adjointAngularCoordinates z)).1 =
      carrierQ (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier u z
    rw [(hphys z).1, ← huv z]
    by_cases hz : 0 ≤ z.1
    · rw [hH'e hz]
    · rw [huvz z (lt_of_not_ge hz), smul_zero, smul_zero]
  have hqva : qva ∘ adjointAngularCoordinates = Vr := by
    funext z
    change carrierQ (H' z.1) (adjointAngularFrequency z.2) • (UV (adjointAngularCoordinates z)).2 =
      (H z.1 * carrierQ (H z.1) (adjointAngularFrequency z.2)) • scalarSpatialFourier v z
    rw [← congrFun hva z]
    change _ = _ • ((H' z.1)⁻¹ • (UV (adjointAngularCoordinates z)).2)
    by_cases hz : 0 ≤ z.1
    · rw [← hH'e hz, smul_smul, mul_comm (H' z.1), mul_assoc, mul_inv_cancel₀ (hHs' z.1).1.ne',
        mul_one]
    · simp only [huvz z (lt_of_not_ge hz), smul_zero]
  have hea : ea ∘ adjointAngularCoordinates = err := by
    funext z
    change Fa (adjointAngularCoordinates z) -
      g (θ z.1) • (carrierP χ (H' z.1) (adjointAngularFrequency z.2) •
        (UV (adjointAngularCoordinates z)).1) = _
    change _ = F z - g (θ z.1) • adjointLowFourier χ H u z
    simp only [Fa, pull]
    rw [adjointLowFourier, (hphys z).1, ← huv z, carrierP,
      japaneseBracket_adjointAngularFrequency]
    by_cases hz : 0 ≤ z.1
    · rw [hH'e hz]
    · simp only [huvz z (lt_of_not_ge hz), smul_zero]
  have hHscale : ∀ᵐ z : FT ∂adjointAngularMeasure 3, H' z.1 ∈ Ioc 0 h :=
    .of_forall fun z ↦ hHs' z.1
  let Wa := lpNorm wa 2 (adjointAngularMeasure 3)
  let Za := lpNorm za 2 (adjointAngularMeasure 3) + h * |c + δ / 2| * Wa
  let Ua := ((1 + α) * Real.sqrt E / E) * Wa + (α * A / E) * Za
  have hZa : Za ≤ (1 + |c + δ / 2|) * B := by
    have hhB := mul_le_mul (show h * |c + δ / 2| ≤ |c + δ / 2| by
      exact mul_le_of_le_one_left (abs_nonneg _) hh₁) hwan (lpNorm_nonneg) (abs_nonneg _)
    dsimp only [Za, Wa] at *
    linarith only [hhB, hzan]
  have hUa : Ua ≤ C₁ * B := by
    calc
      Ua ≤ ((1 + α) * Real.sqrt E / E) * B + (α * A / E) * ((1 + |c + δ / 2|) * B) :=
        add_le_add (mul_le_mul_of_nonneg_left hwan (by positivity))
          (mul_le_mul_of_nonneg_left hZa (by positivity))
      _ = C₁ * B := by dsimp only [C₁]; ring
  obtain ⟨⟨hqu, hqun⟩, ⟨hqv, hqvn⟩⟩ := memLp_carrierFourierInverse
    (c := c) (δ := δ) hp ho hP hg h₀ hH'm hθ hh.le
    (hHscale.mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩) hF hwaL hzaL
  change MemLp qua 2 (adjointAngularMeasure 3) at hqu
  change MemLp qva 2 (adjointAngularMeasure 3) at hqv
  change lpNorm qua 2 (adjointAngularMeasure 3) ≤ Ua at hqun
  change lpNorm qva 2 (adjointAngularMeasure 3) ≤
    (Real.sqrt E / E) * Za + (A ^ p / E) * Wa at hqvn
  have hC₁C : C₁ ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ Real.sqrt E * Real.sqrt 2 * C₁ by positivity, show 0 ≤ α * A by positivity]
  have hC₂C : C₂ ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ Real.sqrt E * Real.sqrt 2 * C₁ by positivity, show 0 ≤ α * A by positivity]
  have hqvn' : lpNorm qva 2 (adjointAngularMeasure 3) ≤ C₂ * B := by
    refine hqvn.trans ?_
    dsimp only [C₂]
    rw [add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hZa (by positivity))
      (mul_le_mul_of_nonneg_left hwan (by positivity))
  rw [carrier_memLp_angular, hqua] at hqu
  rw [carrier_memLp_angular, hqva] at hqv
  rw [carrier_lpNorm_angular, hqua] at hqun
  rw [carrier_lpNorm_angular, hqva] at hqvn'
  refine ⟨⟨hqu, (hqun.trans hUa).trans (mul_le_mul_of_nonneg_right hC₁C hB)⟩,
    ⟨hqv, hqvn'.trans (mul_le_mul_of_nonneg_right hC₂C hB)⟩, ?_⟩
  intro hv
  have hvaL : MemLp va 2 (adjointAngularMeasure 3) := carrier_memLp_angular.mpr (hva ▸ hv)
  obtain ⟨he, hen⟩ := (carrier_fourier_reconstruction (c := c) (δ := δ)
    hp ho hP hg h₀ hH'm hθ hh.le hHscale hK hχ hbχ hone hzero hF hwaL hzaL).2 hvaL
  change MemLp ea 2 (adjointAngularMeasure 3) at he
  change lpNorm ea 2 (adjointAngularMeasure 3) ≤
    h * (Real.sqrt E * Real.sqrt 2 * Ua + α * A * lpNorm va 2 (adjointAngularMeasure 3)) at hen
  rw [carrier_memLp_angular, hea] at he
  rw [carrier_lpNorm_angular, hea, carrier_lpNorm_angular, hva] at hen
  refine ⟨he, hen.trans (mul_le_mul_of_nonneg_left (add_le_add ?_
    (mul_le_mul_of_nonneg_right hCa (lpNorm_nonneg))) hh.le)⟩
  exact (mul_le_mul_of_nonneg_left hUa (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCe hB)

private theorem carrier_l2_smul_bound {k : CT → ℝ} {f : CT → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hk : ∀ x, |k x| ≤ M) (hf : MemLp f 2 volume) :
    lpNorm (k • f) 2 volume ≤ M * lpNorm f 2 volume := by
  calc
    _ ≤ lpNorm (fun x ↦ M * ‖f x‖) 2 volume := by
      apply lpNorm_mono_real (hf.norm.const_mul M)
      intro x
      change ‖k x • f x‖ ≤ M * ‖f x‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hk x) (norm_nonneg _)
    _ = _ := by
      change lpNorm (M • fun x ↦ ‖f x‖) 2 volume = _
      rw [lpNorm_const_smul, lpNorm_norm hf.aestronglyMeasurable]
      change ‖M‖ * _ = _
      rw [Real.norm_of_nonneg hM]

private theorem carrier_plancherel_lpNorm {f : CT → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    N (scalarSpatialFourier f) = scalarL2Norm f := by
  change lpNorm (scalarSpatialFourier f) 2 volume = _
  rw [← scalarL2Norm_eq_lpNorm (memLp_scalarSpatialFourier_test hf hfc).aestronglyMeasurable]
  unfold scalarL2Norm
  rw [(integral_spatialFourier_sq hf hfc).2]

private theorem carrier_bracket_controls {w : CT → ℂ} {B : ℝ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hWB : N (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ≤ B) :
    lpNorm w 2 volume ≤ B ∧ ∀ i, lpNorm (scalarSpatialDeriv i w) 2 volume ≤ B := by
  have hwL : MemLp w 2 volume := hw.continuous.memLp_of_hasCompactSupport hwc
  have hdL i : MemLp (scalarSpatialDeriv i w) 2 volume :=
    ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hwc.fderiv_apply ℝ (scalarSpatialDirection i))
  let q := lpNorm (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) 2 volume
  have hWnorm : q ^ 2 = scalarL2Norm w ^ 2 +
      ∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2 := by
    change lpNorm (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) 2 volume ^ 2 = _
    rw [← scalarL2Norm_eq_lpNorm (scalarBracketFrequency_plancherel hw hwc).1.aestronglyMeasurable]
    exact (scalarBracketFrequency_plancherel hw hwc).2
  have hq : 0 ≤ q := lpNorm_nonneg
  have hwB : lpNorm w 2 volume ≤ B := by
    rw [← scalarL2Norm_eq_lpNorm hwL.aestronglyMeasurable]
    apply le_trans _ hWB
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hq).mp
    rw [hWnorm]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdB (j : Fin 3) : lpNorm (scalarSpatialDeriv j w) 2 volume ≤ B := by
    rw [← scalarL2Norm_eq_lpNorm (hdL j).aestronglyMeasurable]
    apply le_trans _ hWB
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hq).mp
    rw [hWnorm]
    exact (Finset.single_le_sum
      (f := fun i : Fin 3 ↦ scalarL2Norm (scalarSpatialDeriv i w) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨hwB, hdB⟩

private theorem carrier_test_memLp {f : CT → ℂ} (hf : IsTest f) : MemLp f 2 volume :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2

private theorem carrier_flux_row_l2 {m : Fin 3 → CT → ℝ} {w : CT → ℂ} {M B : ℝ}
    (hM : 0 ≤ M) (hm : ∀ j, ContDiff ℝ ∞ (m j)) (hmM : ∀ j x, |m j x| ≤ M)
    (hw : IsTest w) (hdB : ∀ j, lpNorm (scalarSpatialDeriv j w) 2 volume ≤ B) :
    scalarL2Norm (∑ j, m j • scalarSpatialDeriv j w) ≤ 3 * (M * B) := by
  let F (j : Fin 3) := m j • scalarSpatialDeriv j w
  have hF (j : Fin 3) : IsTest (F j) := (hw.direction (scalarSpatialDirection j)).smul (hm j)
  have hFt : IsTest (∑ j, F j) := IsTest.sum Finset.univ F fun j _ ↦ hF j
  change scalarL2Norm (∑ j, F j) ≤ _
  rw [scalarL2Norm_eq_lpNorm (carrier_test_memLp hFt).aestronglyMeasurable]
  calc
    _ ≤ ∑ j, lpNorm (F j) 2 volume :=
      lpNorm_sum_le (s := Finset.univ) (f := F) (fun j _ ↦ carrier_test_memLp (hF j)) (by norm_num)
    _ ≤ ∑ _j : Fin 3, M * B := Finset.sum_le_sum fun j _ ↦
      (carrier_l2_smul_bound hM (hmM j) (carrier_test_memLp (hw.direction (scalarSpatialDirection j)))).trans
        (mul_le_mul_of_nonneg_left (hdB j) hM)
    _ = _ := by simp [nsmul_eq_mul]

private theorem carrier_source_l2 {k : CT → ℝ} {w f : CT → ℂ} {M B : ℝ}
    (hM : 0 ≤ M) (hk : ContDiff ℝ ∞ k) (hkM : ∀ x, |k x| ≤ M)
    (hw : IsTest w) (hf : IsTest f) (hwB : lpNorm w 2 volume ≤ B) (hfB : scalarL2Norm f ≤ B) :
    scalarL2Norm (k • w - f) ≤ (M + 1) * B := by
  have hkw := carrier_test_memLp (hw.smul hk)
  have hfL := carrier_test_memLp hf
  rw [scalarL2Norm_eq_lpNorm (hkw.sub hfL).aestronglyMeasurable]
  rw [scalarL2Norm_eq_lpNorm hfL.aestronglyMeasurable] at hfB
  calc
    _ ≤ lpNorm (k • w) 2 volume + lpNorm f 2 volume := lpNorm_sub_le hkw (by norm_num)
    _ ≤ M * B + B := add_le_add
      ((carrier_l2_smul_bound hM hkM (carrier_test_memLp hw)).trans
        (mul_le_mul_of_nonneg_left hwB hM)) hfB
    _ = _ := by rw [add_mul, one_mul]

private theorem carrier_residual_flux {p : ℕ} {P H θ : ℝ → ℝ} {c δ M B : ℝ}
    {b : Fin 3 → CT → ℝ} {m : Fin 3 → Fin 3 → CT → ℝ} {W₀ : CT → ℝ} {w : CT → ℂ}
    (hP : ContDiff ℝ ∞ P) (hH : ContDiff ℝ ∞ H) (hH₀ : ∀ a, H a ≠ 0)
    (hθ : ContDiff ℝ ∞ θ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hM : 0 ≤ M) (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) (hmM : ∀ i j x, |m i j x| ≤ M)
    (hW₀ : ContDiff ℝ ∞ W₀) (hW₀M : ∀ x, |W₀ x| ≤ M)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hWB : N (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ≤ B)
    (hfB : scalarL2Norm (scalarShiftedOperator b m
      (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W₀ x) c w) ≤ B) :
    let f := scalarShiftedOperator b m
      (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W₀ x) c w
    let G : Fin 3 → CT → ℂ := fun i ↦ ∑ j, m i j • scalarSpatialDeriv j w
    let R₀ : CT → ℂ := (fun x ↦ (W₀ x + δ ^ 2 / 4) • w x) - f
    (∀ i, ContDiff ℝ ∞ (G i)) ∧ (∀ i, HasCompactSupport (G i)) ∧
    ContDiff ℝ ∞ R₀ ∧ HasCompactSupport R₀ ∧
    scalarDivergenceOperator m w + (fun x ↦ (W₀ x + δ ^ 2 / 4) • w x) - f =
      R₀ - (∑ i, scalarSpatialDeriv i (G i)) ∧
    scalarL2Norm R₀ + (∑ i, scalarL2Norm (G i)) ≤ (M + δ ^ 2 / 4 + 1 + 9 * M) * B := by
  intro f G R₀
  change scalarL2Norm f ≤ B at hfB
  have hwt : IsTest w := ⟨hw, hwc⟩
  have hG (i : Fin 3) : IsTest (G i) :=
    IsTest.sum Finset.univ _ fun j _ ↦ (hwt.direction (scalarSpatialDirection j)).smul (hm i j)
  let D := fun w : CT → ℂ ↦ scalarTransport b w + c • w
  have hDt {w : CT → ℂ} (hwt : IsTest w) : IsTest (D w) :=
    (isTest_transport hb hwt).add (hwt.const_smul c)
  have hRcoeff : ContDiff ℝ ∞ (fun x : CT ↦ W₀ x + δ ^ 2 / 4) := hW₀.add contDiff_const
  have hPot : ContDiff ℝ ∞
      (fun x : CT ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W₀ x) :=
    ((((hH.inv hH₀).comp contDiff_fst).pow 2).mul
      (contDiff_const.mul ((hP.comp (hθ.comp contDiff_fst)).pow _))).add hW₀
  have hft : IsTest f := ((hDt (hDt hwt)).add (isTest_divergence hm hwt)).add (hwt.smul hPot)
  have hRt : IsTest R₀ := by
    refine ⟨(hRcoeff.smul hw).sub hft.1, ?_⟩
    exact (hwt.smul hRcoeff).2.sub hft.2
  have hflux : scalarDivergenceOperator m w + (fun x ↦ (W₀ x + δ ^ 2 / 4) • w x) - f =
      R₀ - ∑ i, scalarSpatialDeriv i (G i) := by
    rw [scalar_divergence_eq_neg_spatial_flux]
    change -(∑ i, scalarSpatialDeriv i (G i)) + (fun x ↦ (W₀ x + δ ^ 2 / 4) • w x) - f =
      ((fun x ↦ (W₀ x + δ ^ 2 / 4) • w x) - f) - ∑ i, scalarSpatialDeriv i (G i)
    abel
  obtain ⟨hwB, hdB⟩ := carrier_bracket_controls hw hwc hWB
  have hk (x : CT) : |W₀ x + δ ^ 2 / 4| ≤ M + δ ^ 2 / 4 :=
    (abs_add_le _ _).trans (add_le_add (hW₀M x) (by rw [abs_of_nonneg (by positivity)]))
  have hR₀B : scalarL2Norm R₀ ≤ (M + δ ^ 2 / 4 + 1) * B :=
    carrier_source_l2 (by positivity) hRcoeff hk hwt hft hwB hfB
  have hsum : (∑ i, scalarL2Norm (G i)) ≤ 3 * (3 * (M * B)) := by
    calc
      _ ≤ ∑ _i : Fin 3, 3 * (M * B) := Finset.sum_le_sum fun i _ ↦
        carrier_flux_row_l2 hM (hm i) (hmM i) hwt hdB
      _ = _ := by simp [nsmul_eq_mul]
  have hfluxB : scalarL2Norm R₀ + (∑ i, scalarL2Norm (G i)) ≤ (M + δ ^ 2 / 4 + 1 + 9 * M) * B := by
    calc
      _ ≤ (M + δ ^ 2 / 4 + 1) * B + 3 * (3 * (M * B)) := add_le_add hR₀B hsum
      _ = _ := by ring
  exact ⟨fun i ↦ (hG i).1, fun i ↦ (hG i).2, hRt.1, hRt.2, hflux, hfluxB⟩

/-- Starting from the weighted transport bound, the compact physical inverse
amplitudes have uniform saturated, velocity, and low spacetime bounds. The
reconstruction error is measured in the spatial Plancherel norm. The cutoff
and the bracket use angular frequency, while time remains in physical units. -/
theorem physical_carrier_closure
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ} {S : Set Y} {J : ℝ}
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
      let Uq := fun z : FT ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier u z
      let Usp := fun z : FT ↦ scalarBracketFrequency z.2 • adjointLowFourier χ H u z
      let Ut := adjointLowFourierTime χ h δ u
      let err := fun z : FT ↦ scalarSpatialFourier w z - g (θ z.1) • adjointLowFourier χ H u z
      0 < h → h ≤ 1 → 0 ≤ B → (∀ a, HasDerivAt θ (H a)⁻¹ a) →
      (∀ i j, ContDiff ℝ ∞ (m i j)) → (∀ i j x, |m i j x| ≤ M) →
      ContDiff ℝ ∞ W₀ → (∀ x, |W₀ x| ≤ M) →
      ContDiff ℝ ∞ w → HasCompactSupport w → (∀ x : CT, x.1 < 0 → w x = 0) →
      MemLp Z 2 volume → N W ≤ B → N Z ≤ B → scalarL2Norm f ≤ B →
      HasCompactSupport u ∧ HasCompactSupport v ∧
      MemLp Uq 2 volume ∧ MemLp Usp 2 volume ∧ MemLp Ut 2 volume ∧ MemLp err 2 volume ∧
      N Uq + scalarL2Norm v + N Usp + N Ut ≤ C * B ∧ N err ≤ C * h * B := by
  obtain ⟨C₁, hC₁, hInv⟩ := carrier_inverse_estimates (c := c)
    hp ho hP hg h₀ hδ hK hχ.continuous.measurable hχb hone hzero
  let α := fun a : ℝ ↦ oscillatorAlpha p * P a / smallHillEnergy p P g
  let β := fun a : ℝ ↦ g a / smallHillEnergy p P g
  let E := smallHillEnergy p P g
  let A := max 1 (E / oscillatorAlpha p)
  let Q := max (oscillatorAlpha p * A / E) (Real.sqrt E / E)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 ≤ oscillatorAlpha p := (div_pos zero_lt_two (sub_pos.mpr hp')).le
  have hE := smallHillEnergy_pos hp ho hP hg h₀
  have hQ : 0 ≤ Q := (div_nonneg (Real.sqrt_nonneg _) hE.le).trans (le_max_right _ _)
  have hαQ (a : ℝ) : |α a| ≤ Q := by
    dsimp only [α]
    rw [abs_div, abs_mul, abs_of_nonneg hα, abs_of_pos hE]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg a).2 hα) hE.le).trans
      (le_max_left _ _)
  have hβQ (a : ℝ) : |β a| ≤ Q := by
    dsimp only [β]
    rw [abs_div, abs_of_pos hE]
    exact (div_le_div_of_nonneg_right (carrier_oscillator_bounds hp ho hP hg a).1 hE.le).trans
      (le_max_right _ _)
  obtain ⟨C₂, hC₂, hLow⟩ := adjoint_low_spacetime_bound_of_physical (c := c) (M := Q)
    hS hJ hb₀ hd hds hbc hdj hK hχ hχb hone hzero hL hlog hQ hδ
  let S₁ := C₁ + (M + δ ^ 2 / 4 + 1) + 9 * M
  let C := C₁ + C₂ * S₁ + C₁ * (1 + C₂ * S₁)
  have hS₁ : 0 ≤ S₁ := by positivity
  have hS₁C : C₁ ≤ S₁ := by
    dsimp only [S₁]
    linarith [sq_nonneg δ]
  refine ⟨C, by positivity, ?_⟩
  intro h B θ m W₀ w H b f u v W Z Uq Usp Ut err hh hh₁ hB hθ' hm hmM hW₀ hW₀M hw hwc hwf hZ hWB hZB hfB
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id))
  have hH₀ (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hθ : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ' a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ' a).deriv]
    exact hH.inv hH₀
  have hb (i : Fin 3) : ContDiff ℝ ∞ (b i) := ((hb₀ i).comp contDiff_fst).add (hd i)
  obtain ⟨⟨hu, hus⟩, ⟨hv, hvs⟩⟩ :=
    physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH hH₀ hθ hb hw
  have huc : HasCompactSupport u := hwc.of_isClosed_subset isClosed_closure hus
  have hvc : HasCompactSupport v := hwc.of_isClosed_subset isClosed_closure hvs
  have huf (x : CT) (hx : x.1 < 0) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ (not_le_of_gt hx) (forward_tsupport hwf (hus ht))
  let G : Fin 3 → CT → ℂ := fun i ↦ ∑ j, m i j • scalarSpatialDeriv j w
  let R₀ : CT → ℂ := (fun x ↦ (W₀ x + δ ^ 2 / 4) • w x) - f
  obtain ⟨hG, hGc, hR₀, hR₀c, hflux, hfluxB⟩ :=
    carrier_residual_flux (p := p) (c := c) (δ := δ) (H := H) (b := b)
      (oscillator_contDiff hP hg).1 hH hH₀ hθ hb hM hm hmM hW₀ hW₀M hw hwc hWB hfB
  have hsys := physical_carrier_system (m := m) (W := W₀) (c := c) hp ho hP hg h₀
    hH hH₀ (hasDerivAt_carrierScale h δ) hθ hθ' hb hw
  dsimp only at hsys
  rw [hflux] at hsys
  obtain ⟨⟨hUq, hUqB⟩, ⟨hVr, hVrB⟩, hErr⟩ :=
    hInv (b := b) hh hh₁ hB hθ.continuous.measurable hb hw hwc hwf hZ hWB hZB
  have hfluxB' : scalarL2Norm R₀ + (∑ i, scalarL2Norm (G i)) ≤ S₁ * B :=
    hfluxB.trans (mul_le_mul_of_nonneg_right (by dsimp only [S₁]; linarith) hB)
  have hscaled : C₁ * B ≤ S₁ * B := mul_le_mul_of_nonneg_right hS₁C hB
  obtain ⟨hsp, ht, hn⟩ := hLow (B := S₁ * B) (u := u) (v := v) (f := R₀) (G := G)
    (α := α ∘ θ) (β := β ∘ θ) hh hh₁ (mul_nonneg hS₁ hB) hu huc huf hv hvc hR₀ hR₀c hG hGc
    (((oscillator_contDiff hP hg).1.continuous.const_mul _).div_const _ |>.comp hθ.continuous)
    (((oscillator_contDiff hP hg).2.continuous.div_const _).comp hθ.continuous).measurable
    (fun a ↦ hαQ (θ a)) (fun a ↦ hβQ (θ a)) hUq hVr (hUqB.trans hscaled)
    (hVrB.trans hscaled) hfluxB' hsys.1 hsys.2
  obtain ⟨he, hen⟩ := hErr (memLp_scalarSpatialFourier_test hv hvc)
  rw [carrier_plancherel_lpNorm hv hvc] at hen
  have hvB : scalarL2Norm v ≤ C₂ * (S₁ * B) := by
    linarith only [hn, show 0 ≤ N Usp from lpNorm_nonneg, show 0 ≤ N Ut from lpNorm_nonneg]
  have hCe : C₁ * (1 + C₂ * S₁) ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ C₂ * S₁ by positivity]
  refine ⟨huc, hvc, hUq, hsp, ht, he, ?_, ?_⟩
  · have hc : C₁ + C₂ * S₁ ≤ C := by
      dsimp only [C]
      linarith [show 0 ≤ C₁ * (1 + C₂ * S₁) by positivity]
    have hsum := add_le_add hUqB hn
    rw [← mul_assoc, ← add_mul] at hsum
    exact (by simpa only [add_assoc] using hsum : N Uq + scalarL2Norm v + N Usp + N Ut ≤
      (C₁ + C₂ * S₁) * B).trans (mul_le_mul_of_nonneg_right hc hB)
  · calc
      N err ≤ h * (C₁ * B + C₁ * scalarL2Norm v) := hen
      _ ≤ h * (C₁ * B + C₁ * (C₂ * (S₁ * B))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvB hC₁)) hh.le
      _ = (C₁ * (1 + C₂ * S₁)) * h * B := by ring
      _ ≤ C * h * B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe hh.le) hB

/-- The physical low projection, obtained by inverting only the spatial
Fourier variables at each time. -/
@[expose] def physicalCarrierLow (χ H : ℝ → ℝ) (u : CT → ℂ) (x : CT) : ℂ :=
  𝓕⁻ (fun ξ : Y ↦ adjointLowFourier χ H u (x.1, ξ)) (WithLp.toLp 2 x.2)

/-- For a smooth cutoff, the Fourier reconstruction estimate is exactly the
physical square-integral estimate of the inverse spatial projection. -/
theorem scalarL2Norm_physical_carrier_reconstruction
    {χ H γ : ℝ → ℝ} {K : ℝ} {w u : CT → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : ∀ a, 2 * K ≤ a → χ a = 0)
    (hH : Measurable H) (hH₀ : ∀ a, 0 < H a) (hγ : Measurable γ)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hF : MemLp (fun z : FT ↦ scalarSpatialFourier w z - γ z.1 • adjointLowFourier χ H u z)
      2 volume) :
    let err : CT → ℂ := fun x ↦ w x - γ x.1 • physicalCarrierLow χ H u x
    MemLp err 2 volume ∧
      scalarL2Norm err =
        N (fun z : FT ↦ scalarSpatialFourier w z - γ z.1 • adjointLowFourier χ H u z) := by
  intro err
  let k (a : ℝ) (ξ : Y) := χ (H a * scalarBracketFrequency ξ)
  have hk (a : ℝ) : ContDiff ℝ ∞ (k a) := by
    simp only [k, ← japaneseBracket_adjointAngularFrequency]
    exact hχ.comp (contDiff_const.mul (contDiff_japaneseBracket.comp (by
      change ContDiff ℝ ∞ (fun ξ : Y ↦ (2 * Real.pi) • ξ)
      exact contDiff_id.const_smul _)))
  have hkc (a : ℝ) : HasCompactSupport (k a) := by
    let R := 2 * K / (H a * (2 * Real.pi))
    apply (isCompact_closedBall (0 : Y) R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hR
    have hscale : 2 * K ≤ H a * ((2 * Real.pi) * ‖ξ‖) := by
      have h := (div_lt_iff₀ (mul_pos (hH₀ a) Real.two_pi_pos)).mp hR
      exact h.le.trans_eq (by ring)
    have hbr : (2 * Real.pi) * ‖ξ‖ ≤ scalarBracketFrequency ξ := by
      rw [← japaneseBracket_adjointAngularFrequency]
      calc
        _ = ‖adjointAngularFrequency ξ‖ := by
          rw [adjointAngularFrequency_apply, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
        _ ≤ _ := norm_le_japaneseBracket _
    exact hξ (hzero _ (hscale.trans (mul_le_mul_of_nonneg_left hbr (hH₀ a).le)))
  have hs (f : CT → ℂ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (a : ℝ) :
      ∃ s : 𝓢(Y, ℂ), (s : Y → ℂ) = f ∘ scalarSliceMap a := by
    exact ⟨(carrier_slice_compact hfc a).toSchwartzMap
      (hf.comp (carrier_slice_smooth a)), rfl⟩
  have hlow (a : ℝ) : ∃ v : 𝓢(Y, ℂ),
      ((v : Y → ℂ) = physicalCarrierLow χ H u ∘ scalarSliceMap a) ∧
      ∀ ξ, 𝓕 v ξ = adjointLowFourier χ H u (a, ξ) := by
    obtain ⟨s, hsu⟩ := hs u hu huc a
    have hkt := (hkc a).hasTemperateGrowth (hk a)
    let S := SchwartzMap.smulLeftCLM ℂ (k a) (𝓕 s)
    have hS : (S : Y → ℂ) = fun ξ ↦ adjointLowFourier χ H u (a, ξ) := by
      funext ξ
      change SchwartzMap.smulLeftCLM ℂ (k a) (𝓕 s) ξ = _
      rw [SchwartzMap.smulLeftCLM_apply_apply hkt,
        adjointLowFourier, scalarSpatialFourier, ← hsu, SchwartzMap.fourier_coe]
    refine ⟨𝓕⁻ S, ?_, ?_⟩
    · rw [SchwartzMap.fourierInv_coe, hS]
      rfl
    · intro ξ
      rw [FourierTransform.fourier_fourierInv_eq, hS]
  have hm : Measurable (physicalCarrierLow χ H u) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
    have hphase : Continuous (fun z : CT × Y ↦
        Complex.exp ((↑(2 * Real.pi * inner ℝ z.2 (e z.1.2)) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.inner (e.continuous.comp
          (continuous_snd.comp continuous_fst))))).mul continuous_const)
    have hcut : Measurable (fun z : FT ↦ χ (H z.1 * scalarBracketFrequency z.2)) := by
      apply hχ.continuous.measurable.comp
      apply (hH.comp measurable_fst).mul
      apply Continuous.measurable
      unfold scalarBracketFrequency
      fun_prop
    have hprof : Measurable (fun z : FT ↦ adjointLowFourier χ H u z) :=
      hcut.smul (measurable_scalarSpatialFourier hu.continuous)
    have hm := hphase.measurable.smul (hprof.comp (measurable_fst.fst.prodMk measurable_snd))
    rw [show physicalCarrierLow χ H u = fun x : CT ↦ ∫ ξ : Y,
      Complex.exp ((↑(2 * Real.pi * inner ℝ ξ (e x.2)) : ℂ) * Complex.I) •
        adjointLowFourier χ H u (x.1, ξ) from funext fun x ↦ Real.fourierInv_eq' _ _]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have herr : ∀ a, ∃ s : 𝓢(Y, ℂ),
      ((s : Y → ℂ) = err ∘ scalarSliceMap a) ∧
      ∀ ξ, 𝓕 s ξ = scalarSpatialFourier w (a, ξ) - γ a • adjointLowFourier χ H u (a, ξ) := by
    intro a
    obtain ⟨s, hsw⟩ := hs w hw hwc a
    obtain ⟨v, hv, hV⟩ := hlow a
    refine ⟨s - γ a • v, ?_, ?_⟩
    · funext y
      simp only [sub_apply, smul_apply, hsw, hv, Function.comp_apply]
      rfl
    · intro ξ
      have hW : 𝓕 s ξ = scalarSpatialFourier w (a, ξ) := by
        rw [scalarSpatialFourier, ← hsw, SchwartzMap.fourier_coe]
      rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul, sub_apply,
        smul_apply, hW, hV]
  have he : scalarSpatialFourier err =
      fun z : FT ↦ scalarSpatialFourier w z - γ z.1 • adjointLowFourier χ H u z := by
    funext z
    obtain ⟨s, hs, hs'⟩ := herr z.1
    rw [scalarSpatialFourier, ← hs, ← SchwartzMap.fourier_coe, hs']
  have hem : Measurable err := hw.continuous.measurable.sub ((hγ.comp measurable_fst).smul hm)
  obtain ⟨hm', hn⟩ := memLp_and_scalarL2Norm_eq_of_schwartz_spatial_slices hem
    (fun a ↦ (herr a).imp fun _ h ↦ h.1) (he ▸ hF)
  refine ⟨hm', ?_⟩
  rw [hn, he, scalarL2Norm_eq_lpNorm hF.aestronglyMeasurable]

end

end NLW
