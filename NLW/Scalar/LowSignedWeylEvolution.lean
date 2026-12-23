module

public import NLW.Scalar.LowWeylDiagonal
public import NLW.Scalar.HighSignedReconstruction
public import NLW.Scalar.LowCarrierPhysicalEvolution

import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Radian Weyl quantization of the low signed frame

The cutoff inverse frame uses a compact spatial Fourier density together with
an atom for the exterior symbol.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- Radian shift amplitude of an entry of the cutoff inverse oscillator frame. -/
@[expose] noncomputable def lowSignedWeylFrameAmplitude (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (χ : ℝ → ℝ)
    (θ H : ℝ) (lam : Space → Space → ℝ) (ext : Space → ℝ) (i j : Fin 2) :
    Space → Space → ℂ :=
  let Q := oscillatorLowWeylFrameSymbol p hP hg χ θ H
  highSignedShiftAmplitude (fun ξ ↦ Q (fun _ ↦ ext) 0 ξ i j)
    (fun y ξ ↦ Q lam y ξ i j - Q (fun _ ↦ ext) 0 ξ i j)

/-- Synthesis of the shift amplitude recovers the evaluated inverse frame,
including the spatially constant part. -/
theorem weylShiftSymbol_lowSignedWeylFrameAmplitude (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (χ : ℝ → ℝ)
    (θ H : ℝ) (lam : Space → Space → ℝ) (ext : Space → ℝ) (i j : Fin 2)
    (y ξ : Space)
    (ha : let Q := oscillatorLowWeylFrameSymbol p hP hg χ θ H
      ContDiff ℝ 8 (fun x ↦ Q lam x ξ i j - Q (fun _ ↦ ext) 0 ξ i j))
    (hs : let Q := oscillatorLowWeylFrameSymbol p hP hg χ θ H
      HasCompactSupport (fun x ↦ Q lam x ξ i j - Q (fun _ ↦ ext) 0 ξ i j)) :
    Integrable (fun z ↦ lowSignedWeylFrameAmplitude p hP hg χ θ H lam ext i j z ξ)
      highSignedShiftMeasure ∧
    weylShiftSymbol highSignedShiftMeasure
      (lowSignedWeylFrameAmplitude p hP hg χ θ H lam ext i j) y ξ =
        oscillatorLowWeylFrameSymbol p hP hg χ θ H lam y ξ i j := by
  let Q := oscillatorLowWeylFrameSymbol p hP hg χ θ H
  obtain ⟨hi, he⟩ := weylShiftSymbol_highSignedShiftAmplitude
    (a := fun x η ↦ Q lam x η i j - Q (fun _ ↦ ext) 0 η i j)
    (fun ξ ↦ Q (fun _ ↦ ext) 0 ξ i j) y ξ ha hs
  exact ⟨hi, he.trans (by ring)⟩

/-- The signed fields obtained by midpoint quantization of the cutoff
inverse frame. Index zero is the plus component. -/
@[expose] noncomputable def lowSignedWeylField (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (χ θ H : ℝ → ℝ)
    (lam : ℝ → Space → Space → ℝ) (ext : ℝ → Space → ℝ)
    (Z : Fin 2 → ℝ → Space → ℂ) (i : Fin 2) (a : ℝ) (ξ : Space) : ℂ :=
  lowWeylTransform highSignedShiftMeasure
    (fun i j t ↦ lowSignedWeylFrameAmplitude p hP hg χ (θ t) (H t) (lam t) (ext t) i j)
    Z i a ξ

/-- The signed fields of the physical displacement. The first projected
carrier amplitude receives the metric dispersion, and the second is the
projected velocity. The cutoff in the carrier projection and the frame
cutoff act on their respective reference and metric dispersions. -/
@[expose] noncomputable def lowSignedWeylPhysicalField (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (χ χ₀ θ H : ℝ → ℝ)
    (b : Fin 3 → ScalarCoordinates 3 → ℝ) (c δ : ℝ) (w : ScalarCoordinates 3 → ℂ)
    (lam : ℝ → Space → Space → ℝ) (ext : ℝ → Space → ℝ)
    (i : Fin 2) (a : ℝ) (ξ : Space) : ℂ :=
  let uv := physicalCarrierAmplitudes p P g H θ b c δ w
  let profile (u : ScalarCoordinates 3 → ℂ) (t : ℝ) (x : Space) :=
    (carrierP χ₀ (H t) x) •
      physicalCarrierAngularProfile u (t, x)
  let L := fun t ↦ highSignedShiftAmplitude (fun x ↦ (ext t x : ℂ))
    (fun y x ↦ ((lam t y x - ext t x : ℝ) : ℂ))
  let Z := ![fun t ↦ weylFourierOp highSignedShiftMeasure (L t) (profile (fun x ↦ (uv x).1) t),
    profile (fun x ↦ (uv x).2)]
  lowSignedWeylField p hP hg χ θ H lam ext Z i a ξ

/-- The fixed-covector derivative and the synthesized drift bracket of a
profile combine by the chain rule before multiplying by any other symbol. -/
theorem low_weyl_profile_time_add_drift
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q : ℝ → Space → Space → ℂ} {qt : Space → Space → ℂ}
    (β : Space → ℂ) (e y ξ : Space) (a : ℝ)
    {f : ℝ → ℝ → ℂ} {lam : ℝ → Space → Space → ℝ} {ft : ℂ}
    {lt ly : ℝ} {lx : Space →L[ℝ] ℝ}
    (hrec : ∀ t y ξ, weylShiftSymbol ν (q t) y ξ = f t (lam t y ξ))
    (hqt : HasDerivAt (fun t ↦ weylShiftSymbol ν (q t) y ξ)
      (weylShiftSymbol ν qt y ξ) a)
    (hft : HasDerivAt (fun t ↦ f t (lam t y ξ))
      (ft + lt • deriv (f a) (lam a y ξ)) a)
    (hf : DifferentiableAt ℝ (f a) (lam a y ξ))
    (hly : HasDerivAt (fun t : ℝ ↦ lam a (y + t • e) ξ) ly 0)
    (hlx : HasFDerivAt (lam a y) lx ξ)
    (hβ : Integrable (fun z ↦ radianPhase y z * β z) μ)
    (hqi : Integrable (fun z ↦ q a z ξ) ν)
    (hqm : Integrable (fun z ↦ ‖z‖ * ‖q a z ξ‖) ν)
    (hqy : Integrable (fun z ↦ radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * q a z ξ)) ν)
    (hpair : Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q a p.2) ξ p.1)) (μ.prod ν))
    (hqx : ∀ z, HasDerivAt (fun t : ℝ ↦ weylShiftSymbol ν (q a) y (ξ + t • z))
      (∫ w, radianPhase y w * fderiv ℝ (q a w) ξ z ∂ν) 0) :
    weylShiftSymbol ν qt y ξ +
      weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (linearDriftAmplitude β e) (q a)) y ξ =
    ft + ((lt : ℂ) + weylShiftSymbol μ (fun z _ ↦ β z) y ξ * (ly : ℂ) -
      ∫ z, (radianPhase y z * (Complex.I * (inner ℝ e ξ : ℂ) * β z)) * (lx z : ℂ) ∂μ) *
      deriv (f a) (lam a y ξ) := by
  have ht := hqt.deriv.symm.trans
    (hft.congr_of_eventuallyEq (.of_forall fun t ↦ hrec t y ξ)).deriv
  have hfy : HasDerivAt (f a) (deriv (f a) (lam a y ξ)) (lam a (y + (0 : ℝ) • e) ξ) := by
    simpa only [zero_smul, add_zero] using hf.hasDerivAt
  have hy := (hasDerivAt_weylShiftSymbol_space y ξ e hqi hqm).deriv.symm.trans
    ((hfy.scomp 0 hly).congr_of_eventuallyEq
      (.of_forall fun t ↦ hrec a (y + t • e) ξ)).deriv
  have hx (z : Space) : deriv (fun t : ℝ ↦ weylShiftSymbol ν (q a) y (ξ + t • z)) 0 =
      lx z • deriv (f a) (lam a y ξ) := by
    have hp := ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add ξ
    have hb : HasFDerivAt (lam a y) lx (ξ + (0 : ℝ) • z) := by
      simpa only [zero_smul, add_zero] using hlx
    have hd : HasDerivAt (fun t : ℝ ↦ lam a y (ξ + t • z)) (lx z) 0 := by
      simpa only [Function.comp_def, one_smul] using hb.comp_hasDerivAt 0 hp
    have hf' : HasDerivAt (f a) (deriv (f a) (lam a y ξ)) (lam a y (ξ + (0 : ℝ) • z)) := by
      simpa only [zero_smul, add_zero] using hf.hasDerivAt
    exact ((hf'.scomp 0 hd).congr_of_eventuallyEq
      (.of_forall fun t ↦ hrec a y (ξ + t • z))).deriv
  rw [ht, weyl_pair_poisson_linearDrift_symbol β (q a) e y ξ hβ hqy hpair,
    hy, integral_linearDrift_frequency_term β (q a) e y ξ hpair hqx]
  simp_rw [hx, Complex.real_smul, ← mul_assoc, integral_mul_const]
  ring

/-- Uniform compact spatial jets of the evaluated cutoff frame and covector
jets of its exterior give uniform zeroth, first and second shift bounds. -/
theorem exists_lowSignedWeylFrameAmplitude_bounds {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℕ} {P g χ : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
      (θ H : ℝ) (lam : Space → Space → ℝ) (ext : Space → ℝ) (i j : Fin 2) {L : ℝ},
      0 ≤ L →
      let Q := oscillatorLowWeylFrameSymbol p hP hg χ θ H
      let b := fun ξ ↦ Q (fun _ ↦ ext) 0 ξ i j
      let A := fun y ξ ↦ Q lam y ξ i j - b ξ
      ContDiff ℝ ∞ (Function.uncurry A) →
      (∀ ξ, tsupport (fun y ↦ A y ξ) ⊆ K) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ A x ξ) y‖ ≤ L) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (A x) ξ) y‖ ≤
        L * japaneseBracket ξ ^ (-1 : ℝ)) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (A x)) ξ) y‖ ≤
        L * japaneseBracket ξ ^ (-2 : ℝ)) →
      ContDiff ℝ 2 b →
      (∀ ξ, ‖b ξ‖ ≤ L) →
      (∀ ξ, ‖fderiv ℝ b ξ‖ ≤ L * japaneseBracket ξ ^ (-1 : ℝ)) →
      (∀ ξ, ‖fderiv ℝ (fderiv ℝ b) ξ‖ ≤ L * japaneseBracket ξ ^ (-2 : ℝ)) →
      ∃ h : WeylAmplitudeBounds (lowSignedWeylFrameAmplitude p hP hg χ θ H lam ext i j) 0,
        h.C₀ = C * L ∧ h.C₁ = C * L ∧ h.C₂ = C * L := by
  obtain ⟨C, hC, h⟩ := exists_highSignedShiftAmplitude_bounds hK
  refine ⟨C, hC, ?_⟩
  intro p P g χ hP hg θ H lam ext i j L hL Q b A ha hs h₀ h₁ h₂ hb hb₀ hb₁ hb₂
  have h' := h (a := A) (p := b) (j := 0) hL ha hs
  simp only [Real.rpow_zero, mul_one, zero_sub] at h'
  exact h' h₀ h₁ h₂ hb hb₀ hb₁ hb₂

/-- The conjugated order-zero coefficient uses the logarithmic rate of the
dispersion along the common drift. -/
@[expose] noncomputable def lowSignedWeylCorrection (R : ℝ × ℝ → Mat)
    (θ k r₁ δ c : ℝ) : Mat :=
  let T := fun s ↦ (R (θ, s))⁻¹
  let C : Mat := Matrix.diagonal ![(↑(r₁ - c - δ / 2) : ℂ), ↑(-c + δ / 2)]
  T k * C * R (θ, k) + ((r₁ - δ) * k) • deriv T k * R (θ, k)

/-- The common and signed principal terms cancel in the inverse-frame identity
on any cutoff plateau, with the divided phase evaluated all the way to zero. -/
theorem exists_low_signed_weyl_plateau_symbol_identity :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let E := smallHillEnergy p P g
      let M := smallHillPeriodMatrix p hPc hgc
      let R := oscillatorRegularHillFrame p hPc hgc
      ∀ {χ : ℝ → ℝ} {θ k H freq r₁ δ c drift : ℝ}, k ∈ Icc 0 (1 / 8) →
        H ≠ 0 → k = H * freq → χ =ᶠ[𝓝 k] (fun _ ↦ 1) →
        let T := fun (θ k : ℝ) ↦ (R (θ, k))⁻¹
        let Q := χ k • T θ k
        let A := (smallHillReducedGenerator P g (oscillatorAlpha p) E k θ).map Complex.ofReal
        let C : Mat := Matrix.diagonal ![(↑(r₁ - c - δ / 2) : ℂ), ↑(-c + δ / 2)]
        let C' := lowSignedWeylCorrection R θ k r₁ δ c
        let D : Mat := Matrix.diagonal ![
          (lowWeylGenerator drift freq (smallBlochPhaseDivided M k) 1 : ℂ) * Complex.I,
          (lowWeylGenerator drift freq (smallBlochPhaseDivided M k) (-1) : ℂ) * Complex.I]
        H⁻¹ • (χ k • deriv (fun s ↦ T s k) θ) + Q * (freq • A) +
          χ k • (((r₁ - δ) * k) • deriv (T θ) k) + Q * C -
          ((drift : ℂ) * Complex.I) • Q + D * Q = C' * Q := by
  obtain ⟨p₀, _, _, hband⟩ := exists_oscillator_regular_hill_frame_band
  refine ⟨p₀, ?_⟩
  intro p P g hp ho hP hg hP₀ he ha hPc hgc E M R χ θ k H freq r₁ δ c drift
    hk hH hs hplateau T Q A C C' D
  obtain ⟨_, _, _, _, _, _, _, hclosed⟩ := hband hp ho hP hg hP₀ he ha
  obtain ⟨hangle, _, hdet⟩ := (hclosed k hk).2.2.2 θ
  have hcut : deriv χ k = 0 :=
    ((hasDerivAt_const k (1 : ℝ)).congr_of_eventuallyEq hplateau).deriv
  have ha' : HasDerivAt (fun s ↦ R (s, k))
      (k • A * R (θ, k) - R (θ, k) * lowFrameDiagonal (smallBlochPhase M k)) θ := by
    simpa only [A, E, R, M, lowFrameDiagonal, neg_mul] using hangle
  have hid := low_weyl_diagonal_symbol_identity (χ := χ) (C := C) (M := M)
    (r₁ := r₁) (δ := δ) (Tk := deriv (T θ) k) hH hs hdet ha'
  dsimp only at hid
  rw [hcut, zero_mul, zero_smul, add_zero, add_zero] at hid
  change H⁻¹ • (χ k • deriv (fun s ↦ T s k) θ) + Q * (freq • A) +
    χ k • (((r₁ - δ) * k) • deriv (T θ) k) + Q * C =
      lowFrameDiagonal (freq * smallBlochPhaseDivided M k) * Q + C' * Q at hid
  change _ - _ + D * Q = _
  rw [hid]
  have hD : D = ((drift : ℂ) * Complex.I) • (1 : Mat) -
      lowFrameDiagonal (freq * smallBlochPhaseDivided M k) :=
    (low_weyl_diagonal_generator_matrix drift freq (smallBlochPhaseDivided M k)).symm
  rw [hD, sub_mul, Matrix.smul_mul, one_mul]
  abel

/-- Any two differentiable scalar profiles of the same dispersion have
zero synthesized first bracket, provided the Fourier first jets are integrable
and differentiate the synthesized symbols. -/
theorem weyl_pair_poisson_profile_eq_zero
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {lam : Space × Space → ℝ} {Q F : ℝ → ℂ} (y ξ : Space)
    (hlam : DifferentiableAt ℝ lam (y, ξ))
    (hQ : DifferentiableAt ℝ Q (lam (y, ξ))) (hF : DifferentiableAt ℝ F (lam (y, ξ)))
    (hqξ : ∀ e, Integrable (signedFrequencyJet q y ξ e) μ)
    (hqy : ∀ e, Integrable (signedSpaceJet q y ξ e) μ)
    (hfξ : ∀ e, Integrable (signedFrequencyJet f y ξ e) ν)
    (hfy : ∀ e, Integrable (signedSpaceJet f y ξ e) ν)
    (hQξ : ∀ e, fderiv ℝ (Q ∘ lam) (y, ξ) (0, e) = ∫ z, signedFrequencyJet q y ξ e z ∂μ)
    (hQy : ∀ e, fderiv ℝ (Q ∘ lam) (y, ξ) (e, 0) = ∫ z, signedSpaceJet q y ξ e z ∂μ)
    (hFξ : ∀ e, fderiv ℝ (F ∘ lam) (y, ξ) (0, e) = ∫ z, signedFrequencyJet f y ξ e z ∂ν)
    (hFy : ∀ e, fderiv ℝ (F ∘ lam) (y, ξ) (e, 0) = ∫ z, signedSpaceJet f y ξ e z ∂ν) :
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude q f) y ξ = 0 := by
  rw [weyl_pair_poisson_eq_neg_highSignedHamilton y ξ hqξ hqy hfξ hfy hQξ hQy hFξ hFy,
    neg_eq_zero, highSignedHamilton]
  apply Finset.sum_eq_zero
  intro i _
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  let B : ((Space × Space) →L[ℝ] ℂ) →ₗ[ℂ] ((Space × Space) →L[ℝ] ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun u v ↦ u (0, e) * v (e, 0) - u (e, 0) * v (0, e))
      (by
        intro u v w
        change (u (0, e) + v (0, e)) * w (e, 0) -
          (u (e, 0) + v (e, 0)) * w (0, e) = _
        ring)
      (by
        intro a u v
        change (a * u (0, e)) * v (e, 0) - (a * u (e, 0)) * v (0, e) =
          a * (u (0, e) * v (e, 0) - u (e, 0) * v (0, e))
        ring)
      (by
        intro u v w
        change u (0, e) * (v (e, 0) + w (e, 0)) -
          u (e, 0) * (v (0, e) + w (0, e)) = _
        ring)
      (by
        intro a u v
        change u (0, e) * (a * v (e, 0)) - u (e, 0) * (a * v (0, e)) =
          a * (u (0, e) * v (e, 0) - u (e, 0) * v (0, e))
        ring)
  exact weyl_poisson_bracket_comp_eq_zero B (fun u ↦ by
    change u (0, e) * u (e, 0) - u (e, 0) * u (0, e) = 0
    ring) hlam hF hQ

/-- The joint norm of an order-zero shift operator is controlled by its
zeroth shift moment. -/
theorem memLp_low_signed_order_zero {μ : Measure Space} [SFinite μ] {τ : Measure ℝ}
    [SFinite τ] {q : ℝ × Space × Space → ℂ} {u : ℝ × Space → ℂ} {A : Space → ℝ}
    (hq : Measurable q) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hA : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ, ∀ ξ, ‖q (t, z, ξ)‖ ≤ A z)
    (hm : Integrable A μ) (hA₀ : ∀ z, 0 ≤ A z) :
    MemLp (timeWeylShiftIntegral μ q u) 2 (τ.prod volume) ∧
      lpNorm (timeWeylShiftIntegral μ q u) 2 (τ.prod volume) ≤
        (∫ z, A z ∂μ) * lpNorm u 2 (τ.prod volume) := by
  simpa only [Real.rpow_zero, sub_zero, abs_zero, add_zero, mul_one, spatialFourierWeight_zero]
    using (memLp_timeWeylShiftIntegral (τ := τ) (ν := μ) (q := q) (u := u) (A := A)
      0 0 hq hu
      (by simpa only [Real.rpow_zero, mul_one] using hA)
      (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hm)
      (integral_nonneg hA₀)
      (by simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, le_refl])
      (by simpa only [spatialFourierWeight_zero] using hu₂))

/-- A quadratic midpoint remainder for the principal-low products is
globally bounded and vanishes after an order-zero localization. -/
theorem low_signed_weyl_pair_remainder_bounds {μ ν σ : Measure Space}
    [SFinite μ] [SFinite ν] [SFinite σ] {τ : Measure ℝ} [SFinite τ]
    {u : ℕ → ℝ × Space → ℂ} {q f : ℕ → ℝ → Space → Space → ℂ}
    {s : ℕ → ℝ × Space × Space → ℂ} {A : Space → ℝ} {C j k : ℝ}
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3) (hjk : j + k = 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hm : ∀ n, Measurable (Function.uncurry (fun a ↦
      Function.uncurry (weylPairRemainderAmplitude (q n a) (f n a)))))
    (hC : 0 ≤ C)
    (hb : ∀ n, ∀ᵐ a ∂τ, ∃ (hq : WeylAmplitudeBounds (q n a) j) (hf : WeylAmplitudeBounds (f n a) k),
      ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
          ∫ z, weylPairMoment (-1) (-1) z ∂ν) ≤ C)
    (hs : ∀ n, Measurable (s n))
    (hA : ∀ n, ∀ᵐ a ∂τ, ∀ᵐ z ∂σ, ∀ x, ‖s n (a, z, x)‖ ≤ A z)
    (hAi : Integrable A σ) (hA₀ : ∀ z, 0 ≤ A z) :
    let E := fun n ↦ lowWeylPairRemainder μ ν (q n) (f n) (u n)
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      (∃ B : ℝ, ∀ n, lpNorm (E n) 2 (τ.prod volume) ≤ B) ∧
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral σ (s n) (E n)) 2 (τ.prod volume))
        atTop (𝓝 0) := by
  intro E
  have hw n := memLp_spatialFourierWeight_of_nonpos
    (show (-1 : ℝ) ≤ 0 by norm_num) (hu.1 n)
  have hnorm n := memLp_low_weyl_pair_remainder hj hk hjk hμ hν
    (hum n) (hw n).1 (hm n) hC (hb n)
  have hmeas (n : ℕ) : Measurable (E n) := by
    change Measurable (lowWeylPairRemainder μ ν (q n) (f n) (u n))
    unfold lowWeylPairRemainder weylPairIntegral
    have harg : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.2, z.1.2 - (1 / 2 : ℝ) • (z.2.1 + z.2.2))) := by fun_prop
    have huarg : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.1.2 - (z.2.1 + z.2.2))) := by fun_prop
    exact (((hm n).comp harg).mul ((hum n).comp huarg)).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨B, hB⟩ := hu.2.1
  refine ⟨fun n ↦ (hnorm n).1, ⟨C * B, fun n ↦ (hnorm n).2.trans ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left ((hw n).2.trans (hB n)) hC
  · exact tendsto_low_weyl_localized_remainder hu hmeas (fun n ↦ (hnorm n).1)
      (fun n ↦ (hnorm n).2) hs hA hAi (integral_nonneg hA₀) le_rfl

/-- A localization on the cutoff plateau kills the cutoff derivative,
up to the decaying error of composing two order-zero Weyl operators. -/
theorem tendsto_low_signed_weyl_cutoff_derivative
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → SchwartzMap Space ℂ}
    {A : Space × Space → ℝ} {χ : ℝ → ℝ}
    {k : ℕ → ℝ → Space → Space → ℝ} {b : ℕ → ℝ → Space → Space → ℂ}
    (hu : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hum : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hqm : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry (q n t))))
    (hfm : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry (f n t))))
    (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hi : Integrable (fun z ↦ A z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hb : ∀ n, ∀ᵐ t ∂τ, ∃ (hq : WeylAmplitudeBounds (q n t) 0) (hf : WeylAmplitudeBounds (f n t) 0),
      ∀ z, hq.C₀ * hf.C₁ * (2 * japaneseBracket z.1) * ‖z.1‖ +
        hq.C₁ * hf.C₀ * (2 * japaneseBracket z.2) * ‖z.2‖ ≤ A z)
    (hplateau : ∀ n t y ξ, weylShiftSymbol μ (q n t) y ξ ≠ 0 →
      χ =ᶠ[𝓝 (k n t y ξ)] (fun _ ↦ 1))
    (hfrec : ∀ n t y ξ, weylShiftSymbol ν (f n t) y ξ =
      Complex.ofReal (deriv χ (k n t y ξ)) * b n t y ξ)
    (hK : ∀ n t (g : SchwartzMap Space ℂ),
      Integrable (fun p : (Space × Space) × Space ↦
        (q n t p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
          f n t p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
            (v n t (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hlocal : ∀ n t, LocallyIntegrable
      (weylPairIntegral μ ν (fun p ξ ↦ q n t p.1 ξ * f n t p.2 ξ) (v n t)) volume) :
    Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦
      weylFourierOp μ (q n p.1) (weylFourierOp ν (f n p.1) (v n p.1)) p.2)
        2 (τ.prod volume)) atTop (𝓝 0) := by
  refine tendsto_low_weyl_disjoint_comp hu hum hqm hfm hA hA₀ hi hb ?_ hK hlocal
  intro n t y ξ
  by_cases hz : weylShiftSymbol μ (q n t) y ξ = 0
  · exact Or.inl hz
  · have hd := ((hasDerivAt_const (k n t y ξ) (1 : ℝ)).congr_of_eventuallyEq
      (hplateau n t y ξ hz)).deriv
    exact Or.inr (by rw [hfrec, hd, Complex.ofReal_zero, zero_mul])

/-- An order-zero transform preserves a global forcing bound and strong decay
of any already localized carrier error. -/
theorem low_signed_weyl_transformed_error_bounds
    {ν : Measure Space} [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q : ℕ → ℝ × Space × Space → ℂ} {f : ℕ → ℝ × Space → ℂ} {A : Space → ℝ}
    (hq : ∀ n, Measurable (q n)) (hf : ∀ n, Measurable (f n))
    (hf₂ : ∀ n, MemLp (f n) 2 (τ.prod volume))
    (hA : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ ξ, ‖q n (t, z, ξ)‖ ≤ A z)
    (hAi : Integrable A ν) (hA₀ : ∀ z, 0 ≤ A z) :
    let F := fun n ↦ timeWeylShiftIntegral ν (q n) (f n)
    (∀ n, MemLp (F n) 2 (τ.prod volume)) ∧
      ((∃ B : ℝ, ∀ n, lpNorm (f n) 2 (τ.prod volume) ≤ B) →
        ∃ B : ℝ, ∀ n, lpNorm (F n) 2 (τ.prod volume) ≤ B) ∧
      (Tendsto (fun n ↦ lpNorm (f n) 2 (τ.prod volume)) atTop (𝓝 0) →
        Tendsto (fun n ↦ lpNorm (F n) 2 (τ.prod volume)) atTop (𝓝 0)) := by
  intro F
  have h n := memLp_low_signed_order_zero (hq n) (hf n) (hf₂ n) (hA n) hAi hA₀
  refine ⟨fun n ↦ (h n).1, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    exact ⟨(∫ z, A z ∂ν) * B,
      fun n ↦ (h n).2.trans (mul_le_mul_of_nonneg_left (hB n) (integral_nonneg hA₀))⟩
  · intro hzero
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (h n).2) ?_
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := ∫ z, A z ∂ν)).mul hzero

/-- The differentiated action of an order-zero frame entry has the fixed
covector derivative and drift bracket as its principal terms. The remaining
two ordered compositions have quadratic Taylor remainders of order minus one. -/
theorem low_signed_weyl_drift_commutator
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a : ℝ}
    {d q : ℝ → Space → Space → ℂ} {qt : Space → Space → ℂ} {v : ℝ → Space → ℂ}
    (hd : WeylAmplitudeBounds (d a) 1) (hq : WeylAmplitudeBounds (q a) 0)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hv : Continuous (v a)) (hvs : HasCompactSupport (v a))
    (ht : ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hvt : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      deriv (fun t ↦ v t (x - z)) a) ν)
    (hvd : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)) ν) :
    ∀ x, weylFourierDrift μ d (fun t ↦ weylFourierOp ν (q t) (v t)) a x -
        weylFourierOp ν (q a) (weylFourierDrift μ d v a) x =
      weylFourierOp ν qt (v a) x +
        weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) (v a) x +
        Complex.I * weylCommutatorRemainder μ ν (d a) (q a) (v a) x := by
  have ho : (1 : ℝ) + 0 - 2 = -1 := by norm_num
  obtain ⟨he, _, _⟩ := weyl_fourier_commutator_expansion (μ := μ) (ν := ν) (-1) hd hq
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by rwa [ho]) (by rwa [ho]) hv hvs
  intro x
  have hlinear : weylFourierOp ν (q a) (weylFourierDrift μ d v a) x =
      weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x +
        Complex.I * weylFourierOp ν (q a) (weylFourierOp μ (d a) (v a)) x := by
    let F (z : Space) := q a z (x - (1 / 2 : ℝ) • z) * deriv (fun t ↦ v t (x - z)) a
    let G (z : Space) := q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)
    calc
      _ = ∫ z, F z + Complex.I * G z ∂ν := by
        apply integral_congr_ae
        exact .of_forall fun z ↦ by simp only [F, G, weylFourierDrift]; ring
      _ = _ := by rw [integral_add (hvt x) ((hvd x).const_mul Complex.I), integral_const_mul]; rfl
  have hpoisson :
      Complex.I * weylPairIntegral μ ν
        (fun p ξ ↦ weylPairPoissonAmplitude (d a) (q a) p ξ / Complex.I) (v a) x =
      weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) (v a) x := by
    simp only [weylPairIntegral, ← integral_const_mul, ← mul_assoc]
    apply integral_congr_ae
    exact .of_forall fun _ ↦ by dsimp only; rw [mul_div_cancel₀ _ Complex.I_ne_zero]
  rw [weylFourierDrift, (ht x).deriv, hlinear]
  have he' := congrArg (Complex.I * ·) (he x)
  rw [mul_sub, mul_add, hpoisson] at he'
  linear_combination he'

/-- The transformed contribution of a carrier error tends to zero if its
part outside a complementary localization tends to zero, and the
complementary symbol is disjoint from the transform. The input carrier error
can be globally bounded while having appreciable norm outside the chosen band. -/
theorem tendsto_low_signed_weyl_transformed_local_error
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → SchwartzMap Space ℂ}
    {A : Space × Space → ℝ} {B_μ B_ν : ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hum : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hqm : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry (q n t))))
    (hfm : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry (f n t))))
    (hq₀ : ∀ n t z x, ‖q n t z x‖ ≤ B_μ) (hf₀ : ∀ n t z x, ‖f n t z x‖ ≤ B_ν)
    (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hi : Integrable (fun z ↦ A z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hb : ∀ n, ∀ᵐ t ∂τ, ∃ (hq : WeylAmplitudeBounds (q n t) 0) (hf : WeylAmplitudeBounds (f n t) 0),
      ∀ z, hq.C₀ * hf.C₁ * (2 * japaneseBracket z.1) * ‖z.1‖ +
        hq.C₁ * hf.C₀ * (2 * japaneseBracket z.2) * ‖z.2‖ ≤ A z)
    (hs : ∀ n t y ξ, weylShiftSymbol μ (q n t) y ξ = 0 ∨ weylShiftSymbol ν (f n t) y ξ = 0)
    (hK : ∀ n t (g : SchwartzMap Space ℂ),
      Integrable (fun p : (Space × Space) × Space ↦
        (q n t p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
          f n t p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
            (v n t (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hlocal : ∀ n t, LocallyIntegrable
      (weylPairIntegral μ ν (fun p ξ ↦ q n t p.1 ξ * f n t p.2 ξ) (v n t)) volume)
    (hsmall : Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦
      v n p.1 p.2 - weylFourierOp ν (f n p.1) (v n p.1) p.2) 2 (τ.prod volume))
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦
      weylFourierOp μ (q n p.1) (v n p.1) p.2) 2 (τ.prod volume)) atTop (𝓝 0) := by
  let N := fun g : ℝ × Space → ℂ ↦ lpNorm g 2 (τ.prod volume)
  let W := fun n (p : ℝ × Space) ↦ v n p.1 p.2
  let V := fun n ↦ timeWeylShiftIntegral ν (Function.uncurry (fun t ↦ Function.uncurry (f n t))) (W n)
  let Op := fun n ↦ timeWeylShiftIntegral μ (Function.uncurry (fun t ↦ Function.uncurry (q n t)))
  have hOp (n) {u : ℝ × Space → ℂ} (hm : Measurable u) (hmem : MemLp u 2 (τ.prod volume)) :=
    memLp_low_signed_order_zero (μ := μ) (hqm n) hm hmem
      (.of_forall fun t ↦ .of_forall fun z x ↦ hq₀ n t z x) (integrable_const B_μ)
      (fun z ↦ (norm_nonneg _).trans (hq₀ n 0 z 0))
  have hV (n) : MemLp (V n) 2 (τ.prod volume) :=
    (memLp_low_signed_order_zero (μ := ν) (hfm n) (hum n) (hu.1 n)
      (.of_forall fun t ↦ .of_forall fun z x ↦ hf₀ n t z x) (integrable_const B_ν)
      (fun z ↦ (norm_nonneg _).trans (hf₀ n 0 z 0))).1
  have hVm (n) : Measurable (V n) := measurable_timeWeylShiftIntegral (hfm n) (hum n)
  have hdiff (n) := hOp n ((hum n).sub (hVm n)) ((hu.1 n).sub (hV n))
  have hsmall' : Tendsto (fun n ↦ N (Op n (W n - V n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hdiff n).2) ?_
    have heq (n : ℕ) : W n - V n = (fun p : ℝ × Space ↦
      v n p.1 p.2 - weylFourierOp ν (f n p.1) (v n p.1) p.2) := by
      funext p
      rw [Pi.sub_apply]
      rfl
    have hlim : Tendsto (fun n ↦ N (W n - V n)) atTop (𝓝 0) := by
      simp_rw [heq]
      exact hsmall
    simpa only [mul_zero] using (tendsto_const_nhds (x := ∫ _ : Space, B_μ ∂μ)).mul hlim
  have hdisjoint : Tendsto (fun n ↦ N (Op n (V n))) atTop (𝓝 0) :=
    tendsto_low_weyl_disjoint_comp hu hum hqm hfm hA hA₀ hi hb hs hK hlocal
  have hadd (n) : Op n (W n) = Op n (W n - V n) + Op n (V n) := by
    funext p
    let L (z : Space) := q n p.1 z (p.2 - (1 / 2 : ℝ) • z)
    have harg : Measurable (fun z : Space ↦ (p.1, z, p.2 - (1 / 2 : ℝ) • z)) := by
      fun_prop
    have hLm : Measurable L := (hqm n).comp harg
    let b := SchwartzMap.seminorm ℝ 0 0 (v n p.1)
    have hWb (x : Space) : ‖W n (p.1, x)‖ ≤ b :=
      SchwartzMap.norm_le_seminorm ℝ (v n p.1) x
    have hVb (x : Space) : ‖V n (p.1, x)‖ ≤ ∫ _ : Space, B_ν * b ∂ν := by
      apply norm_integral_le_of_norm_le (integrable_const _)
      exact .of_forall fun z ↦ by
        change ‖f n p.1 z (x - (1 / 2 : ℝ) • z) * W n (p.1, x - z)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (hf₀ n p.1 z (x - (1 / 2 : ℝ) • z)) (hWb _)
          (norm_nonneg _) ((norm_nonneg _).trans (hf₀ n p.1 z x))
    have hshift : Measurable (fun z : Space ↦ (p.1, p.2 - z)) :=
      measurable_const.prodMk (measurable_const.sub measurable_id)
    have hI {U : ℝ × Space → ℂ} {C : ℝ} (hUm : Measurable U)
        (hUb : ∀ x, ‖U (p.1, x)‖ ≤ C) :
        Integrable (fun z ↦ L z * U (p.1, p.2 - z)) μ := by
      refine (integrable_const (B_μ * C)).mono' (hLm.mul (hUm.comp hshift)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hq₀ n p.1 z (p.2 - (1 / 2 : ℝ) • z)) (hUb _) (norm_nonneg _)
        ((norm_nonneg _).trans (hq₀ n p.1 z p.2))
    change (∫ z, L z * W n (p.1, p.2 - z) ∂μ) =
      (∫ z, L z * (W n (p.1, p.2 - z) - V n (p.1, p.2 - z)) ∂μ) +
        ∫ z, L z * V n (p.1, p.2 - z) ∂μ
    simp_rw [mul_sub]
    rw [integral_sub (hI (hum n) hWb) (hI (hVm n) hVb), sub_add_cancel]
  change Tendsto (fun n ↦ N (Op n (W n))) atTop (𝓝 0)
  refine squeeze_zero (g := fun n ↦ N (Op n (W n - V n)) + N (Op n (V n)))
    (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) ?_
  · rw [hadd]
    exact lpNorm_add_le (hdiff n).1 (by norm_num)
  · simpa only [add_zero] using hsmall'.add hdisjoint

/-- The two projected physical carrier rows in the radian Fourier variable,
with their actual forcing and cutoff commutators. -/
theorem low_signed_weyl_projected_carrier_rows {p : ℕ} {P g θ χ₀ : ℝ → ℝ}
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → ScalarCoordinates 3 → ℝ}
    {m : Fin 3 → Fin 3 → ScalarCoordinates 3 → ℝ} {W : ScalarCoordinates 3 → ℝ}
    {h c δ : ℝ} {w : ScalarCoordinates 3 → ℂ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0) (hh : 0 < h)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ a, HasDerivAt θ (carrierScale h δ a)⁻¹ a)
    (hχ : Differentiable ℝ χ₀)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hb₁ : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hb₁c : ∀ i a, HasCompactSupport (b₁ i ∘ scalarSliceMap a))
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) (hW : ContDiff ℝ ∞ W)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a : ℝ) (ξ : Space) :
    let H := carrierScale h δ
    let b : Fin 3 → ScalarCoordinates 3 → ℝ := fun i y ↦ b₀ i y.1 + b₁ i y
    let u := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).1
    let v := fun y ↦ (physicalCarrierAmplitudes p P g H θ b c δ w y).2
    let f := scalarShiftedOperator b m
      (fun y ↦ (H y.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ y.1) ^ (p - 1)) + W y) c w
    let r := scalarDivergenceOperator m w + (fun y ↦ (W y + δ ^ 2 / 4) • w y) - f
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁)
    let σ := adjointTransportShiftMeasure
    let ξa := adjointAngularFrequency ξ
    let c₃ := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
    let d := fun t z η ↦ -Complex.I * q t (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm η)
    let U := fun s t x ↦ carrierP χ₀ (H t) x • physicalCarrierAngularProfile s (t, x)
    let D := fun s ↦ weylFourierDrift (Measure.map adjointAngularFrequency σ) d (U s) a ξa
    let C := fun s ↦ c₃ • physicalLowDriftCommutator σ q χ₀ h δ s (a, ξ)
    (∀ s ∈ ({u, v} : Set (ScalarCoordinates 3 → ℂ)), ∀ F ∈
      ({scalarSpatialFourier s, adjointLowFourier χ₀ H s} : Set (ℝ × Space → ℂ)),
      Integrable (fun z ↦ q a z (ξ - (1 / 2 : ℝ) • z) * F (a, ξ - z)) σ) →
    (D u + (c + δ / 2) • U u a ξa =
      U v a ξa + (H a * (oscillatorAlpha p * P (θ a) / smallHillEnergy p P g)) •
        U r a ξa + C u) ∧
    (D v + (c - δ / 2) • U v a ξa =
      (-(g (θ a) / smallHillEnergy p P g)) • U r a ξa + C v) := by
  intro H b u v f r q σ ξa c₃ d U D C hi
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hH₀ (t : ℝ) : H t ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hb (i) : ContDiff ℝ ∞ (b i) := ((hb₀ i).comp contDiff_fst).add (hb₁ i)
  obtain ⟨⟨hu, hus⟩, ⟨hv, hvs⟩⟩ :=
    physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH hH₀ hθ hb hw
  have huc := hwc.of_isClosed_subset isClosed_closure hus
  have hvc := hwc.of_isClosed_subset isClosed_closure hvs
  have hUa (s : ScalarCoordinates 3 → ℂ) : U s a ξa = c₃ • adjointLowFourier χ₀ H s (a, ξ) := by
    have he := physicalCarrierAngularProfile_low_eq χ₀ H s (adjointAngularCoordinates (a, ξ))
    simp only [adjointAngularProfile, Pi.smul_apply, Function.comp_apply,
      MeasurableEquiv.symm_apply_apply] at he
    simpa only [U, ξa, c₃, adjointAngularCoordinates_apply] using he
  have hDu := weylFourierDrift_physicalCarrierAngularProfile_low (h := h) (δ := δ)
    hχ hu huc σ q a ξ
  have hDv := weylFourierDrift_physicalCarrierAngularProfile_low (h := h) (δ := δ)
    hχ hv hvc σ q a ξ
  change D u = _ at hDu
  change D v = _ at hDv
  obtain ⟨h₁, h₂⟩ := physical_low_carrier_projected_system (c := c) (m := m) (W := W)
    hp ho hP hg h₀ hh hθ hθ' hb₀ hb₁ hb₁c hm hW hw hwc (a, ξ) hi
  have hs₁ := congrArg (c₃ • ·) h₁
  have hs₂ := congrArg (c₃ • ·) h₂
  constructor
  · rw [hDu, hUa u, hUa v, hUa r]
    simpa only [C, smul_add, smul_comm c₃] using hs₁
  · rw [hDv, hUa v, hUa r]
    simpa only [C, smul_add, smul_comm c₃] using hs₂

end NLW
