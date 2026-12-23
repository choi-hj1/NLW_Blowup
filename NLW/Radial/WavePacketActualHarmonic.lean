module

public import NLW.Angular.SphericalWaveMetricError
public import NLW.Angular.SlowAmplitudeCancellation

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # One harmonic of the planar wave commutator

Lemma 5.5, step 2 of the proof, (5.33). The inner multiplication of the ordered middle multiplier of
one harmonic is multiplication by a slow amplitude times a plane wave; the middle multiplier itself
(`wavePacketMiddle`) also contains Fourier factors, which are not treated here. The planar
commutator of this multiplication, together with the temporal term of the harmonic, is the
differential amplitude error plus the multiplication applied after the pure shift symbol. The
identity is exact on Schwartz inputs under the hypotheses of
`waveHarmonic_commutator_eq_amplitudeError`; no estimate is used here.
-/

public section

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "D" => shiftMomentumDerivation
local notation "K₂" => shiftTransverseLaplacian

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℂ R]

private theorem wavePacket_leibniz (δ : Derivation ℂ R R) (a b : R) :
    δ (a * b) = δ a * b + a * δ b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- Lemma 5.5, step 2 of the proof, the exact product expansion behind (5.33). For an eigenvector
`E` of three commuting derivations, the commutator of the multiplication by `a E` splits into the
derivatives of `a` and `a E` times a constant coefficient polynomial in the derivations. -/
theorem wave_harmonic_commutator_expand (δx δ₁ δ₂ : Derivation ℂ R R)
    (h₁ : ∀ v, δx (δ₁ v) = δ₁ (δx v)) (h₂ : ∀ v, δx (δ₂ v) = δ₂ (δx v))
    (a E u : R) (φ φ₁ φ₂ τ : ℂ) (hE : δx E = φ • E) (hE₁ : δ₁ E = φ₁ • E)
    (hE₂ : δ₂ E = φ₂ • E) :
    (Complex.I / 4 : ℂ) • (δx (a * E * K₂ δ₁ δ₂ u) - K₂ δ₁ δ₂ (a * E * δx u)) -
        (Complex.I * τ) • δx (a * E * δx u) =
      E * ((Complex.I / 4 : ℂ) • (δx a * K₂ δ₁ δ₂ u -
            2 * (δ₁ a * δ₁ (δx u) + δ₂ a * δ₂ (δx u))) -
          ((Complex.I / 4 : ℂ) • K₂ δ₁ δ₂ a + (Complex.I * τ) • δx a +
            (Complex.I / 2 : ℂ) • (φ₁ • δ₁ a + φ₂ • δ₂ a)) * δx u) +
        a * E * ((Complex.I / 4 : ℂ) • (φ • K₂ δ₁ δ₂ u -
            2 * (φ₁ • δ₁ (δx u) + φ₂ • δ₂ (δx u)) - (φ₁ ^ 2 + φ₂ ^ 2) • δx u) -
          (Complex.I * τ) • (φ • δx u + δx (δx u))) := by
  have h2 : algebraMap ℂ R (Complex.I / 2) = 2 * algebraMap ℂ R (Complex.I / 4) := by
    rw [← map_ofNat (algebraMap ℂ R) 2, ← map_mul]
    congr 1
    ring
  simp only [shiftTransverseLaplacian, wavePacket_leibniz, map_add, h₁, h₂, hE, hE₁, hE₂,
    Derivation.map_smul]
  simp only [Algebra.smul_def, map_mul, map_add, map_pow, h2]
  ring

end Algebra

section Schwartz

local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ 0
local notation "e₁" => EuclideanSpace.basisFun (Fin 3) ℝ 1
local notation "e₂" => EuclideanSpace.basisFun (Fin 3) ℝ 2
local notation "m[" v "]" => waveMomentumSymbol v

private def wavePacketSmooth (u : S) : shiftSmoothFunctions Space := ⟨u, u.smooth ⊤⟩

local notation "ι" => wavePacketSmooth

private theorem wavePacketSmooth_injective : Function.Injective wavePacketSmooth := fun _ _ h =>
  SchwartzMap.ext fun x => congrFun (congrArg Subtype.val h) x

private theorem wavePacketSmooth_momentum (v : Space) (u : S) :
    ι (FM (m[v]) u) = D v (ι u) :=
  Subtype.ext (funext fun x => waveMomentumSymbol_apply_eq_shiftMomentumDerivation v u x)

private theorem wavePacketSmooth_add (u v : S) : ι (u + v) = ι u + ι v := rfl
private theorem wavePacketSmooth_sub (u v : S) : ι (u - v) = ι u - ι v := rfl
private theorem wavePacketSmooth_smul (c : ℂ) (u : S) : ι (c • u) = c • ι u := rfl

/-- The linear phase of a spatial frequency in the Fourier normalization. -/
private noncomputable def wavePacketPhase (w : Space) : Space →L[ℝ] ℝ :=
  (2 * Real.pi) • innerSL ℝ w

private theorem wavePacketPhase_temperate (w : Space) : (l2ModulationPhase w).HasTemperateGrowth := by
  change ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ∘
    ((2 * Real.pi) • innerSL ℝ w)).HasTemperateGrowth
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((2 * Real.pi) • innerSL ℝ w).hasTemperateGrowth

private theorem wavePacketSmooth_mul {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hat : a.HasTemperateGrowth) (w : Space) (u : S) :
    ι (CM (a * l2ModulationPhase w) u) =
      (⟨a, ha⟩ : shiftSmoothFunctions Space) * shiftPlaneWave (wavePacketPhase w) * ι u :=
  Subtype.ext (funext fun x => by
    change (CM (a * l2ModulationPhase w) u) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (hat.mul (wavePacketPhase_temperate w))]
    rfl)

private theorem wavePacket_FM_add {f g : Space → ℂ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) (u : S) : FM (f + g) u = FM f u + FM g u := by
  simp only [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.smulLeftCLM_add hf hg,
    add_apply, FourierTransform.fourierInv_add]

private theorem wavePacket_FM_mul {f g : Space → ℂ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) (u : S) : FM (f * g) u = FM f (FM g u) :=
  (SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hf hg u).symm

private theorem wavePacket_FM_smul {f : Space → ℂ} (hf : f.HasTemperateGrowth) (c : ℂ)
    (u : S) : FM (c • f) u = c • FM f u := by
  rw [SchwartzMap.fourierMultiplierCLM_smul hf]
  rfl

private theorem wavePacket_momentum_coord (i : Fin 3) (ξ : Space) :
    m[EuclideanSpace.basisFun (Fin 3) ℝ i] ξ = (((2 * Real.pi) * ξ i : ℝ) : ℂ) := by
  rw [waveMomentumSymbol, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

/-- The pure shift symbol (5.33) as a polynomial in the three momenta. -/
private theorem wavePacket_pureSymbol_eq (l : ℤ) (n s k₁ k₂ : ℝ) :
    waveCancellationPureSymbol l n s k₁ k₂ =
      (-(Complex.I * (l * n : ℝ))) • (m[e₀] * m[e₀]) +
      (-(Complex.I * (l * n : ℝ)) * (-(l * s) : ℝ) -
        Complex.I / 4 * (((l * k₁ : ℝ) : ℂ) ^ 2 + ((l * k₂ : ℝ) : ℂ) ^ 2)) • m[e₀] +
      (Complex.I / 4 * (-(l * s) : ℝ)) • (m[e₁] * m[e₁]) +
      (Complex.I / 4 * (-(l * s) : ℝ)) • (m[e₂] * m[e₂]) +
      (-(Complex.I / 2) * (l * k₁ : ℝ)) • (m[e₁] * m[e₀]) +
      (-(Complex.I / 2) * (l * k₂ : ℝ)) • (m[e₂] * m[e₀]) := by
  funext η
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, wavePacket_momentum_coord, smul_eq_mul,
    waveCancellationPureSymbol, waveShiftSymbol]
  push_cast
  ring

/-- The pure shift symbol is a polynomial of degree two, hence temperate. -/
theorem hasTemperateGrowth_waveCancellationPureSymbol (l : ℤ) (n s k₁ k₂ : ℝ) :
    (waveCancellationPureSymbol l n s k₁ k₂).HasTemperateGrowth := by
  have h (i : Fin 3) := waveMomentumSymbol_hasTemperateGrowth (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hs {f : Space → ℂ} (hf : f.HasTemperateGrowth) (c : ℂ) : (c • f).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const c).mul hf
  rw [wavePacket_pureSymbol_eq]
  exact ((((hs ((h 0).mul (h 0)) _).add (hs (h 0) _)).add (hs ((h 1).mul (h 1)) _)).add
      (hs ((h 2).mul (h 2)) _)).add (hs ((h 1).mul (h 0)) _) |>.add (hs ((h 2).mul (h 0)) _)

private theorem wavePacket_pureSymbol_apply (l : ℤ) (n s k₁ k₂ : ℝ) (u : S) :
    ι (FM (waveCancellationPureSymbol l n s k₁ k₂) u) =
      (Complex.I / 4 : ℂ) • ((((-(l * s) : ℝ)) : ℂ) • K₂ (D e₁) (D e₂) (ι u) -
          2 * (((l * k₁ : ℝ) : ℂ) • D e₁ (D e₀ (ι u)) + ((l * k₂ : ℝ) : ℂ) • D e₂ (D e₀ (ι u))) -
          (((l * k₁ : ℝ) : ℂ) ^ 2 + ((l * k₂ : ℝ) : ℂ) ^ 2) • D e₀ (ι u)) -
        (Complex.I * (l * n : ℝ)) • ((((-(l * s) : ℝ)) : ℂ) • D e₀ (ι u) + D e₀ (D e₀ (ι u))) := by
  have h (i : Fin 3) := waveMomentumSymbol_hasTemperateGrowth (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hh (i j : Fin 3) := (h i).mul (h j)
  have hs {f : Space → ℂ} (hf : f.HasTemperateGrowth) (c : ℂ) : (c • f).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const c).mul hf
  rw [wavePacket_pureSymbol_eq,
    wavePacket_FM_add ((((hs (hh 0 0) _).add (hs (h 0) _)).add (hs (hh 1 1) _)).add
      (hs (hh 2 2) _) |>.add (hs (hh 1 0) _)) (hs (hh 2 0) _),
    wavePacket_FM_add (((hs (hh 0 0) _).add (hs (h 0) _)).add (hs (hh 1 1) _) |>.add
      (hs (hh 2 2) _)) (hs (hh 1 0) _),
    wavePacket_FM_add (((hs (hh 0 0) _).add (hs (h 0) _)).add (hs (hh 1 1) _)) (hs (hh 2 2) _),
    wavePacket_FM_add ((hs (hh 0 0) _).add (hs (h 0) _)) (hs (hh 1 1) _),
    wavePacket_FM_add (hs (hh 0 0) _) (hs (h 0) _),
    wavePacket_FM_smul (hh 0 0), wavePacket_FM_smul (h 0), wavePacket_FM_smul (hh 1 1),
    wavePacket_FM_smul (hh 2 2), wavePacket_FM_smul (hh 1 0), wavePacket_FM_smul (hh 2 0),
    wavePacket_FM_mul (h 0) (h 0), wavePacket_FM_mul (h 1) (h 1), wavePacket_FM_mul (h 2) (h 2),
    wavePacket_FM_mul (h 1) (h 0), wavePacket_FM_mul (h 2) (h 0)]
  simp only [wavePacketSmooth_add, wavePacketSmooth_smul, wavePacketSmooth_momentum,
    shiftTransverseLaplacian]
  have h2 : algebraMap ℂ (shiftSmoothFunctions Space) (Complex.I / 2) =
      2 * algebraMap ℂ (shiftSmoothFunctions Space) (Complex.I / 4) := by
    rw [← map_ofNat (algebraMap ℂ (shiftSmoothFunctions Space)) 2, ← map_mul]
    congr 1
    ring
  simp only [Algebra.smul_def, map_mul, map_neg, map_sub, map_add, map_pow, h2]
  ring

private theorem wavePacket_direction_eq {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (v y : Space) :
    waveAmplitudeDirection a v y =
      Complex.I * (D v (⟨a, ha⟩ : shiftSmoothFunctions Space)).val y := by
  rw [shift_momentum_derivation_apply, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rfl

private theorem wavePacket_direction_twice_eq {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (v y : Space) :
    waveAmplitudeDirection (waveAmplitudeDirection a v) v y =
      -(D v (D v (⟨a, ha⟩ : shiftSmoothFunctions Space))).val y := by
  have h : waveAmplitudeDirection a v =
      (Complex.I • D v (⟨a, ha⟩ : shiftSmoothFunctions Space)).val :=
    funext fun z => wavePacket_direction_eq ha v z
  rw [wavePacket_direction_eq (a := waveAmplitudeDirection a v)
    (by rw [h]; exact shift_smooth_functions_contDiff _)]
  have h' : (⟨waveAmplitudeDirection a v, by rw [h]; exact shift_smooth_functions_contDiff _⟩ :
      shiftSmoothFunctions Space) = Complex.I • D v (⟨a, ha⟩ : shiftSmoothFunctions Space) :=
    Subtype.ext h
  rw [h', Derivation.map_smul]
  change Complex.I * (Complex.I * _) = _
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

private theorem wavePacket_amplitudeError_apply {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (w : Space) (τ κ₁ κ₂ : ℝ) (u : S) :
    ι (waveAmplitudeErrorSchwartz a w e₀ e₁ e₂ τ κ₁ κ₂ u) =
      shiftPlaneWave (wavePacketPhase w) *
        ((Complex.I / 4 : ℂ) • (D e₀ ⟨a, ha⟩ * K₂ (D e₁) (D e₂) (ι u) -
            2 * (D e₁ ⟨a, ha⟩ * D e₁ (D e₀ (ι u)) + D e₂ ⟨a, ha⟩ * D e₂ (D e₀ (ι u)))) -
          ((Complex.I / 4 : ℂ) • K₂ (D e₁) (D e₂) ⟨a, ha⟩ + (Complex.I * τ) • D e₀ ⟨a, ha⟩ +
            (Complex.I / 2 : ℂ) • ((κ₁ : ℂ) • D e₁ ⟨a, ha⟩ + (κ₂ : ℂ) • D e₂ ⟨a, ha⟩)) *
              D e₀ (ι u)) := by
  apply Subtype.ext
  funext y
  change waveAmplitudeErrorSchwartz a w e₀ e₁ e₂ τ κ₁ κ₂ u y = _
  rw [waveAmplitudeErrorSchwartz_apply ha hc, sum_waveAmplitudeErrorSymbol_apply,
    show (⟨u, u.smooth ⊤⟩ : shiftSmoothFunctions Space) = ι u from rfl]
  simp only [waveSingleMomentumCoefficient, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    wavePacket_direction_twice_eq ha, wavePacket_direction_eq ha]
  change _ = l2ModulationPhase w y * (Complex.I / 4 * (_ * _ - 2 * (_ * _ + _ * _)) -
    (Complex.I / 4 * (_ + _) + (Complex.I * τ) * _ +
      Complex.I / 2 * ((κ₁ : ℂ) * _ + (κ₂ : ℂ) * _)) * _)
  have hI (z : ℂ) : -Complex.I * (Complex.I * z) = z := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  simp only [hI]
  ring

private theorem wavePacketPhase_shift (l : ℤ) (s k₁ k₂ : ℝ) (i : Fin 3) :
    wavePacketPhase (waveShiftFrequency l s k₁ k₂) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (l : ℝ) * waveShiftVector s k₁ k₂ i := by
  simp only [wavePacketPhase, waveShiftFrequency, smul_apply, innerSL_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, inner_smul_left, smul_eq_mul]
  simp
  field_simp

/-- Lemma 5.5, step 2 of the proof, (5.33), exact on Schwartz functions. For the multiplication by a
compactly supported smooth amplitude `a` times the harmonic `l` of a plane wave of frequencies `(n,
s, k)`, the spatial commutator with the flat transverse square, minus the temporal term `i l n`,
equals the amplitude error plus the multiplication after the pure shift symbol. The dispersion
relation is not used here. -/
theorem waveHarmonic_commutator_eq_amplitudeError {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (l : ℤ) (n s k₁ k₂ : ℝ) (u : S) :
    let X : End := (FM (m[e₀])).toLinearMap
    let X₁ : End := (FM (m[e₁])).toLinearMap
    let X₂ : End := (FM (m[e₂])).toLinearMap
    let w := waveShiftFrequency l s k₁ k₂
    let P : End := (CM (a * l2ModulationPhase w)).toLinearMap
    ((Complex.I / 4 : ℂ) • waveSpatialDifference X P (X₁ * X₁ + X₂ * X₂) -
        (Complex.I * (l * n : ℝ)) • (X * P * X)) u =
      waveAmplitudeErrorSchwartz a w e₀ e₁ e₂ (l * n) (l * k₁) (l * k₂) u +
        P (FM (waveCancellationPureSymbol l n s k₁ k₂) u) := by
  intro X X₁ X₂ w P
  have hat : a.HasTemperateGrowth := hc.hasTemperateGrowth ha
  apply wavePacketSmooth_injective
  have hE (i : Fin 3) {c : ℝ} (hc : (l : ℝ) * waveShiftVector s k₁ k₂ i = c) :
      D (EuclideanSpace.basisFun (Fin 3) ℝ i) (shiftPlaneWave (wavePacketPhase w)) =
      (c : ℂ) • shiftPlaneWave (wavePacketPhase w) := by
    rw [shift_momentum_derivation_plane_wave, wavePacketPhase_shift, hc]
  change ι ((Complex.I / 4 : ℂ) • (FM (m[e₀]) (P (FM (m[e₁]) (FM (m[e₁]) u) +
      FM (m[e₂]) (FM (m[e₂]) u))) -
      (FM (m[e₁]) (FM (m[e₁]) (P (FM (m[e₀]) u))) + FM (m[e₂]) (FM (m[e₂]) (P (FM (m[e₀]) u))))) -
      (Complex.I * (l * n : ℝ)) • FM (m[e₀]) (P (FM (m[e₀]) u))) =
    ι (_ + CM (a * l2ModulationPhase w) (FM (waveCancellationPureSymbol l n s k₁ k₂) u))
  have hP (v : S) : ι (P v) = (⟨a, ha⟩ : shiftSmoothFunctions Space) *
      shiftPlaneWave (wavePacketPhase w) * ι v := wavePacketSmooth_mul ha hat w v
  rw [wavePacketSmooth_add, wavePacket_amplitudeError_apply ha hc, wavePacketSmooth_mul ha hat,
    wavePacket_pureSymbol_apply]
  simp only [wavePacketSmooth_sub, wavePacketSmooth_smul, wavePacketSmooth_add,
    wavePacketSmooth_momentum, hP]
  have h := wave_harmonic_commutator_expand (D e₀) (D e₁) (D e₂)
    (fun v => shift_momentum_derivation_commute e₀ e₁ v)
    (fun v => shift_momentum_derivation_commute e₀ e₂ v)
    (⟨a, ha⟩ : shiftSmoothFunctions Space) (shiftPlaneWave (wavePacketPhase w)) (ι u)
    ((-(l * s) : ℝ) : ℂ) ((l * k₁ : ℝ) : ℂ) ((l * k₂ : ℝ) : ℂ) ((l * n : ℝ) : ℂ)
    (hE 0 (mul_neg _ _)) (hE 1 rfl) (hE 2 rfl)
  exact h

end Schwartz

end NLW
