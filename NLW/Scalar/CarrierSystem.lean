module

public import NLW.Oscillator.SmallGeneratorBounds
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The carrier system along a characteristic

The translation and scaling modes supply the carrier columns. The transport operator restricts to
differentiation plus the scalar divergence correction. These are the carrier change of basis and its
evolution in (8.3) and (8.4).
-/

public section

namespace NLW

variable {K : Type*} [RCLike K]

/-- The pullback of `D + c` along a characteristic, with scalar correction `b`. -/
@[expose] noncomputable def carrierTransport (b : ℝ → ℝ) (c : ℝ)
    (w : ℝ → K) (t : ℝ) : K :=
  deriv w t + ((b t + c : ℝ) : K) * w t

/-- The second component of the carrier state, `H (D + c + δ/2) w`. -/
@[expose] noncomputable def carrierMomentum (H b : ℝ → ℝ) (c δ : ℝ)
    (w : ℝ → K) (t : ℝ) : K :=
  (H t : K) * carrierTransport b (c + δ / 2) w t

/-- The scalar residual along a characteristic, with `Mw` the pullback of `M w`. -/
@[expose] noncomputable def carrierResidual (p : ℕ) (P H θ b W₀ : ℝ → ℝ)
    (c : ℝ) (w Mw : ℝ → K) (t : ℝ) : K :=
  carrierTransport b c (carrierTransport b c w) t +
    ((H t : K) ^ 2)⁻¹ * (((p : ℝ) * P (θ t) ^ (p - 1) : ℝ) : K) * w t +
    Mw t + (W₀ t : K) * w t

/-- The amplitudes `(u, v)` from the inverse carrier matrix acting on the
variables `(w, H (D + c + δ/2) w)`. The inverse first gives `(u, H v)`. -/
@[expose] noncomputable def carrierAmplitudes (p : ℕ) (P g H θ b : ℝ → ℝ)
    (c δ : ℝ) (w : ℝ → K) (t : ℝ) : K × K :=
  let r := θ t
  let E := (smallHillEnergy p P g : K)
  let z := carrierMomentum H b c δ w t
  (((((1 + oscillatorAlpha p) * g r : ℝ) : K) * w t -
      ((oscillatorAlpha p * P r : ℝ) : K) * z) / E,
    ((g r : K) * z - ((-(P r ^ p) : ℝ) : K) * w t) / E / (H t : K))

private theorem carrier_det {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (r : ℝ) :
    g r * ((1 + oscillatorAlpha p) * g r) -
      (oscillatorAlpha p * P r) * (-(P r ^ p)) = smallHillEnergy p P g := by
  rw [smallHillEnergy_eq hp hP hg r, pow_succ]
  ring

/-- The explicit inverse satisfies both rows of the carrier change of basis. -/
theorem carrier_rows {p : ℕ} {P g H θ b : ℝ → ℝ} {c δ : ℝ} (w : ℝ → K)
    (hp : 1 < p) (hodd : Odd p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    {t : ℝ} (hH : H t ≠ 0) :
    let uv := carrierAmplitudes p P g H θ b c δ w t
    w t = (g (θ t) : K) * uv.1 +
        ((oscillatorAlpha p * P (θ t) : ℝ) : K) * ((H t : K) * uv.2) ∧
    carrierMomentum H b c δ w t = ((-(P (θ t) ^ p) : ℝ) : K) * uv.1 +
        (((1 + oscillatorAlpha p) * g (θ t) : ℝ) : K) * ((H t : K) * uv.2) := by
  have hE : (smallHillEnergy p P g : K) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (smallHillEnergy_pos hp hodd hP hg h₀).ne'
  have hH' : (H t : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hH
  have hd := congrArg (fun x : ℝ => (x : K)) (carrier_det hp hP hg (θ t))
  push_cast at hd
  dsimp only [carrierAmplitudes]
  push_cast
  constructor <;> field_simp [hE, hH'] <;> rw [← hd] <;> ring

private theorem hasDerivAt_carrier_cast {F : ℝ → ℝ} {F' t : ℝ}
    (h : HasDerivAt F F' t) : HasDerivAt (fun a => (F a : K)) (F' : K) t := by
  have hl := (RCLike.ofRealCLM : ℝ →L[ℝ] K).hasFDerivAt (x := F t)
  exact hl.comp_hasDerivAt t h

/-- Both exact carrier equations for the inverse amplitudes, with the residual
given by the squared transport operator, the Hill potential and the spatial terms. -/
theorem carrier_system {p : ℕ} {P g H θ b W₀ : ℝ → ℝ} {c δ : ℝ}
    (w Mw : ℝ → K)
    (hp : 1 < p) (hodd : Odd p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    {t : ℝ} (hH : H t ≠ 0) (hH' : HasDerivAt H (-δ * H t) t)
    (hθ : HasDerivAt θ (H t)⁻¹ t)
    (hw : DifferentiableAt ℝ w t)
    (hDw : DifferentiableAt ℝ (carrierTransport b c w) t) :
    let u := fun a => (carrierAmplitudes p P g H θ b c δ w a).1
    let v := fun a => (carrierAmplitudes p P g H θ b c δ w a).2
    let f := carrierResidual p P H θ b W₀ c w Mw t
    let q := Mw t + ((W₀ t + δ ^ 2 / 4 : ℝ) : K) * w t - f
    carrierTransport b (c + δ / 2) u t =
      v t + ((H t * (oscillatorAlpha p * P (θ t)) / smallHillEnergy p P g : ℝ) : K) * q ∧
    carrierTransport b (c + δ / 2 - δ) v t =
      -((g (θ t) / smallHillEnergy p P g : ℝ) : K) * q := by
  intro u v f q
  let E : K := (smallHillEnergy p P g : K)
  let S : K := (H t : K)
  let d : K := (δ : K)
  let C : K := ((b t + c : ℝ) : K)
  let A : K := C + d / 2
  let V : ℝ := (p : ℝ) * P (θ t) ^ (p - 1)
  let G : ℝ → ℝ := fun a => g (θ a)
  let L : ℝ → ℝ := fun a => oscillatorAlpha p * P (θ a)
  let J : ℝ → ℝ := fun a => -(P (θ a) ^ p)
  let N : ℝ → ℝ := fun a => (1 + oscillatorAlpha p) * g (θ a)
  let z := carrierMomentum H b c δ w
  have hS : S ≠ 0 := RCLike.ofReal_ne_zero.mpr hH
  have hE : E ≠ 0 := RCLike.ofReal_ne_zero.mpr (smallHillEnergy_pos hp hodd hP hg h₀).ne'
  have hg' : HasDerivAt G (J t * (H t)⁻¹) t := (hg (θ t)).comp t hθ
  have hℓ' : HasDerivAt L ((N t - G t) * (H t)⁻¹) t := by
    convert ((hP (θ t)).const_mul (oscillatorAlpha p)).comp t hθ using 1
    · rfl
    · dsimp [G, N]
      ring
  have hj' : HasDerivAt J (-(V * G t) * (H t)⁻¹) t :=
    (hasDerivAt_oscillator_translation_velocity (p := p) (hP (θ t))).comp t hθ
  have hnθ : HasDerivAt (fun r => (1 + oscillatorAlpha p) * g r)
      (-(V * L t) - J t) (θ t) := by
    have hs := hasDerivAt_oscillator_scaling_velocity hp (hP (θ t)) (hg (θ t))
    have hx := (hasDerivAt_id' (θ t)).mul
      (hasDerivAt_oscillator_translation_velocity (p := p) (hP (θ t)))
    convert hs.sub hx using 1
    · ext r
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    · simp only [oscillatorScalingMode]
      dsimp [V, L, J]
      ring
  have hn' : HasDerivAt N ((-(V * L t) - J t) * (H t)⁻¹) t := hnθ.comp t hθ
  have hS' : HasDerivAt (fun a => (H a : K)) (-d * S) t := by
    simpa only [RCLike.ofReal_mul, RCLike.ofReal_neg, d, S] using
      (hasDerivAt_carrier_cast (K := K) hH')
  have hshift : carrierTransport b (c + δ / 2) w =
      fun a => carrierTransport b c w a + (d / 2) * w a := by
    funext a
    unfold carrierTransport
    dsimp [d]
    push_cast
    ring
  have hz : z t = S * (deriv w t + A * w t) := by
    dsimp [z, carrierMomentum, carrierTransport, A, C, d, S]
    push_cast
    ring
  have hq : q = (d ^ 2 / 4) * w t -
      (deriv (carrierTransport b c w) t + C * carrierTransport b c w t) -
      (S ^ 2)⁻¹ * (V : K) * w t := by
    dsimp [q, f, carrierResidual, C, d, V, S]
    rw [show carrierTransport b c (carrierTransport b c w) t =
        deriv (carrierTransport b c w) t +
          ((b t + c : ℝ) : K) * carrierTransport b c w t from rfl]
    push_cast
    ring
  have hz' : HasDerivAt z (-A * z t - (V : K) * S⁻¹ * w t - S * q) t := by
    have hdw := hDw.hasDerivAt.add (hw.hasDerivAt.const_smul (d / 2))
    simp only [smul_eq_mul] at hdw
    change HasDerivAt (fun a => carrierTransport b c w a + (d / 2) * w a) _ t at hdw
    rw [← hshift] at hdw
    have h := hS'.mul hdw
    change HasDerivAt z _ t at h
    convert h using 1
    rw [hq, hz, hshift]
    change _ = -d * S * (carrierTransport b c w t + (d / 2) * w t) +
      S * (deriv (carrierTransport b c w) t + d / 2 * deriv w t)
    rw [show carrierTransport b c w t = deriv w t + C * w t from rfl]
    dsimp only [A]
    field_simp [hS]
    ring
  have hG := hasDerivAt_carrier_cast (K := K) hg'
  have hL := hasDerivAt_carrier_cast (K := K) hℓ'
  have hJ := hasDerivAt_carrier_cast (K := K) hj'
  have hN := hasDerivAt_carrier_cast (K := K) hn'
  push_cast at hG hL hJ hN
  change HasDerivAt (fun a => (G a : K)) ((J t : K) * S⁻¹) t at hG
  change HasDerivAt (fun a => (L a : K)) (((N t : K) - (G t : K)) * S⁻¹) t at hL
  change HasDerivAt (fun a => (J a : K)) (-((V : K) * (G t : K)) * S⁻¹) t at hJ
  change HasDerivAt (fun a => (N a : K)) ((-((V : K) * (L t : K)) - (J t : K)) * S⁻¹) t at hN
  have hu := ((hN.mul hw.hasDerivAt).sub (hL.mul hz')).div_const E
  change HasDerivAt u _ t at hu
  have hv := (((hG.mul hz').sub (hJ.mul hw.hasDerivAt)).div_const E).div hS' hS
  change HasDerivAt v _ t at hv
  change carrierTransport b (c + δ / 2) u t =
        v t + ((H t * L t / smallHillEnergy p P g : ℝ) : K) * q ∧
      carrierTransport b (c + δ / 2 - δ) v t =
        -((G t / smallHillEnergy p P g : ℝ) : K) * q
  have hu₀ : u t = ((N t : K) * w t - (L t : K) * z t) / E := rfl
  have hv₀ : v t = ((G t : K) * z t - (J t : K) * w t) / E / S := rfl
  have hA : ((b t + (c + δ / 2) : ℝ) : K) = A := by
    dsimp only [A, C, d]
    push_cast
    ring
  have hA' : ((b t + (c + δ / 2 - δ) : ℝ) : K) = A - d := by
    dsimp only [A, C, d]
    push_cast
    ring
  simp only [carrierTransport, hu.deriv, hv.deriv, hu₀, hv₀, hA, hA',
    Pi.mul_apply, Pi.sub_apply]
  simp only [RCLike.ofReal_div, RCLike.ofReal_mul]
  change _ + A * _ = _ + S * (L t : K) / E * q ∧
    _ + (A - d) * _ = -((G t : K) / E) * q
  rw [show (H t : K) = S from rfl]
  constructor <;> rw [hz] <;> field_simp [hE, hS] <;> ring

end NLW
