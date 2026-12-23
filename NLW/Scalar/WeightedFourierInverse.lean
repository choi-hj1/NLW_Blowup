module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.RealInverse

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The weighted Fourier inverse on spacetime tails

The estimate on reciprocal-weighted tests gives a real-linear operator between encoded
spacetime L² spaces. The equation is tested against the original Fourier profiles,
using cancellation of the reciprocal weights inside the pairing densities.
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" t "]" => Lp ℂ 2 (Measure.prod (Measure.restrict volume (Set.Ioi t)) (volume : Measure Space))
local notation "J[" t "]" => jointConjReflection (volume.restrict (Set.Ioi t))

/-- The reciprocal of the source multiplier in the weighted inverse estimate. -/
@[expose] noncomputable def weightedFourierSourceReciprocal
    (L : ℝ → ℝ) (Wplus : ST → ℝ) (z : ST) : ℝ :=
  L z.1 ^ (-(1 / 4) : ℝ) * (Wplus z)⁻¹ * japaneseBracket z.2

/-- The reciprocal source multiplier is even when the plus weight is even. -/
theorem weightedFourierSourceReciprocal_even {t : ℝ} (L : ℝ → ℝ) {Wplus : ST → ℝ}
    (hWplus : ∀ᵐ z ∂sourceTailMeasure t, Wplus (z.1, -z.2) = Wplus z) :
    ∀ᵐ z ∂sourceTailMeasure t,
      weightedFourierSourceReciprocal L Wplus (z.1, -z.2) =
        weightedFourierSourceReciprocal L Wplus z :=
  hWplus.mono fun z hz ↦ by
    simp only [weightedFourierSourceReciprocal, hz, japaneseBracket_neg]

/-- The reciprocal and forward source multipliers agree by inversion at positive time scale. -/
theorem weightedFourierSourceReciprocal_eq_inv {L : ℝ → ℝ} (Wplus : ST → ℝ)
    (z : ST) (hL : 0 ≤ L z.1) :
    weightedFourierSourceReciprocal L Wplus z =
      (L z.1 ^ (1 / 4 : ℝ) * Wplus z * (japaneseBracket z.2)⁻¹)⁻¹ := by
  simp only [weightedFourierSourceReciprocal, Real.rpow_neg hL, mul_inv_rev, inv_inv]
  ac_rfl

/-- The reciprocal source multiplier is measurable almost everywhere on a time tail. -/
theorem aemeasurable_weightedFourierSourceReciprocal {t : ℝ} {L : ℝ → ℝ}
    {Wplus : ST → ℝ} (hL : Measurable L) (hWplus : AEMeasurable Wplus (sourceTailMeasure t))
    (hLnonneg : ∀ᵐ z ∂sourceTailMeasure t, 0 ≤ L z.1) :
    AEMeasurable (weightedFourierSourceReciprocal L Wplus) (sourceTailMeasure t) := by
  have hLpow : Measurable (fun z : ST ↦ L z.1 ^ (1 / 4 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).measurable.comp
      (hL.comp measurable_fst)
  have hfreq : Measurable (fun z : ST ↦ japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  refine ((hLpow.aemeasurable.mul hWplus).mul hfreq.inv.aemeasurable).inv.congr ?_
  exact hLnonneg.mono fun z hz ↦ (weightedFourierSourceReciprocal_eq_inv Wplus z hz).symm

/-- An arbitrary raw source is recovered almost everywhere from its forward encoding
when the reciprocal multiplier is nonzero. -/
theorem weightedFourier_decode_of_encode_ae {t : ℝ} {m : ST → ℝ} {F : ST → ℂ} {f : E[t]}
    (hm : ∀ᵐ z ∂sourceTailMeasure t, m z ≠ 0)
    (hf : f =ᵐ[sourceTailMeasure t] fun z ↦ (m z)⁻¹ • F z) :
    (fun z ↦ m z • f z) =ᵐ[sourceTailMeasure t] F := by
  filter_upwards [hm, hf] with z hz he
  rw [he, smul_inv_smul₀ hz]

/-- Multiplying a decoded representative by the forward weight recovers the encoded class
almost everywhere and recovers its norm exactly. -/
theorem weightedFourier_decode_norm {t : ℝ} {m : ST → ℝ}
    (hm : ∀ᵐ z ∂sourceTailMeasure t, m z ≠ 0) (u : E[t]) :
    let f : ST → ℂ := fun z ↦ m z • u z
    (fun z ↦ (m z)⁻¹ • f z) =ᵐ[sourceTailMeasure t] u ∧
      MemLp (fun z ↦ (m z)⁻¹ • f z) 2 (sourceTailMeasure t) ∧
      lpNorm (fun z ↦ (m z)⁻¹ • f z) 2 (sourceTailMeasure t) = ‖u‖ := by
  have heq : (fun z ↦ (m z)⁻¹ • (m z • u z)) =ᵐ[sourceTailMeasure t] u :=
    hm.mono fun z hz ↦ inv_smul_smul₀ hz (u z)
  have hu : MemLp (fun z ↦ u z) 2 (sourceTailMeasure t) := Lp.memLp u
  have h := MemLp.ae_eq heq.symm hu
  refine ⟨heq, h, ?_⟩
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae heq)

/-- The forward source weight recovers the encoded source almost everywhere
and its L² norm exactly. -/
theorem weightedFourier_source_decode_norm {t : ℝ} {L : ℝ → ℝ} {Wplus : ST → ℝ}
    (hpos : ∀ᵐ z ∂sourceTailMeasure t, 0 < L z.1 ∧ Wplus z ≠ 0) (f : E[t]) :
    let F := fun z ↦ weightedFourierSourceReciprocal L Wplus z • f z
    let encoded := fun z ↦ (L z.1 ^ (1 / 4 : ℝ) * Wplus z * (japaneseBracket z.2)⁻¹) • F z
    encoded =ᵐ[sourceTailMeasure t] f ∧ MemLp encoded 2 (sourceTailMeasure t) ∧
      lpNorm encoded 2 (sourceTailMeasure t) = ‖f‖ := by
  have heq : (fun z ↦ (L z.1 ^ (1 / 4 : ℝ) * Wplus z * (japaneseBracket z.2)⁻¹) •
      (weightedFourierSourceReciprocal L Wplus z • f z)) =ᵐ[sourceTailMeasure t] f := by
    filter_upwards [hpos] with z hz
    have hnonzero := mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hz.1 (1 / 4 : ℝ)).ne' hz.2)
      (inv_ne_zero (japaneseBracket_pos z.2).ne')
    rw [weightedFourierSourceReciprocal_eq_inv Wplus z hz.1.le, smul_inv_smul₀ hnonzero]
  exact ⟨heq, MemLp.ae_eq heq.symm (Lp.memLp f),
    congrArg ENNReal.toReal (eLpNorm_congr_ae heq)⟩

private theorem weightedFourier_test_reflection {t : ℝ} {m : ST → ℝ}
    {p q : ST → ℂ} {u v : E[t]}
    (hm : ∀ᵐ z ∂sourceTailMeasure t, m (z.1, -z.2) = m z)
    (hp : u =ᵐ[sourceTailMeasure t] fun z ↦ m z • p z)
    (hq : v =ᵐ[sourceTailMeasure t] fun z ↦ m z • q z)
    (h : ∀ᵐ z ∂sourceTailMeasure t, q z = conj (p (z.1, -z.2))) :
    v = J[t] u := by
  have hpneg :=
    (measurePreserving_joint_frequency_neg (volume.restrict (Set.Ioi t))).quasiMeasurePreserving.ae hp
  apply Lp.ext
  filter_upwards [hm, hq, h, hpneg, coeFn_jointConjReflection_ae u]
    with z hmz hqz hz hpz hJ
  rw [hqz, hz, hJ, hpz, hmz]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

private theorem weightedFourier_pairing {t : ℝ} {m : ST → ℝ} {p : ST → ℂ}
    {a : E[t]} (u : E[t])
    (ha : a =ᵐ[sourceTailMeasure t] fun z ↦ m z • p z) :
    Integrable (fun z ↦ (m z • u z) * conj (p z)) (sourceTailMeasure t) ∧
      inner ℝ a u = ∫ z, ((m z • u z) * conj (p z)).re ∂sourceTailMeasure t := by
  have heq : (fun z ↦ inner ℂ (a z) (u z)) =ᵐ[sourceTailMeasure t]
      (fun z ↦ (m z • u z) * conj (p z)) := by
    filter_upwards [ha] with z hz
    rw [hz, RCLike.inner_apply]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    ac_rfl
  refine ⟨(L2.integrable_inner a u).congr heq, ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  exact heq.mono fun z hz ↦ congrArg Complex.re hz

/-- Duality on the encoded Fourier spaces of a time tail. The adjoint image and the test
are arbitrary joint Fourier profiles, with reflections induced by the same map of tests.
The solution selected in the closed weighted adjoint range commutes with conjugate reflection.
After decoding, both unweighted pairing densities are integrable and their real integrals
agree. Here `f` is the encoded source, so the source profile in the pairing is obtained
by multiplying `f` by the reciprocal source weight. -/
theorem exists_weightedFourierInverse {T : Type*} [AddCommGroup T] [Module ℝ T]
    {t : ℝ} (L : ℝ → ℝ) (Wminus Wplus : ST → ℝ)
    (P w : T → ST → ℂ) (A B : T →ₗ[ℝ] E[t]) (τ : T → T)
    (hL : Measurable L) (hLnonneg : ∀ᵐ z ∂sourceTailMeasure t, 0 ≤ L z.1)
    (hWminusMeas : AEMeasurable Wminus (sourceTailMeasure t))
    (hWplusMeas : AEMeasurable Wplus (sourceTailMeasure t))
    (hWminus : ∀ᵐ z ∂sourceTailMeasure t, Wminus (z.1, -z.2) = Wminus z)
    (hWplus : ∀ᵐ z ∂sourceTailMeasure t, Wplus (z.1, -z.2) = Wplus z)
    (hP : ∀ v, ∀ᵐ z ∂sourceTailMeasure t, P (τ v) z = conj (P v (z.1, -z.2)))
    (hw : ∀ v, ∀ᵐ z ∂sourceTailMeasure t, w (τ v) z = conj (w v (z.1, -z.2)))
    (hA : ∀ v, A v =ᵐ[sourceTailMeasure t] fun z ↦ (Wminus z)⁻¹ • P v z)
    (hB : ∀ v, B v =ᵐ[sourceTailMeasure t]
      fun z ↦ weightedFourierSourceReciprocal L Wplus z • w v z)
    {C : ℝ} (hC : 0 ≤ C) (hEstimate : ∀ v, ‖B v‖ ≤ C * ‖A v‖) :
    ∃ S : E[t] →L[ℝ] E[t],
      ‖S‖ ≤ C ∧
      (∀ f, ‖S f‖ ≤ C * ‖f‖) ∧
      (∀ f, S f ∈ (LinearMap.range A).topologicalClosure) ∧
      (∀ f, S (J[t] f) = J[t] (S f)) ∧
      (∀ f, AEStronglyMeasurable (fun z ↦ (Wminus z)⁻¹ • S f z) (sourceTailMeasure t) ∧
        AEStronglyMeasurable (fun z ↦ weightedFourierSourceReciprocal L Wplus z • f z)
          (sourceTailMeasure t)) ∧
      ∀ v f,
        let lhs := fun z ↦ ((Wminus z)⁻¹ • S f z) * conj (P v z)
        let rhs := fun z ↦ (weightedFourierSourceReciprocal L Wplus z • f z) * conj (w v z)
        Integrable lhs (sourceTailMeasure t) ∧ Integrable rhs (sourceTailMeasure t) ∧
          (∫ z, (lhs z).re ∂sourceTailMeasure t) = ∫ z, (rhs z).re ∂sourceTailMeasure t := by
  have hAJ (v : T) : A (τ v) = J[t] (A v) :=
    weightedFourier_test_reflection (hWminus.mono fun _ hz ↦ congrArg Inv.inv hz)
      (hA v) (hA (τ v)) (hP v)
  have hBJ (v : T) : B (τ v) = J[t] (B v) :=
    weightedFourier_test_reflection (weightedFourierSourceReciprocal_even L hWplus)
      (hB v) (hB (τ v)) (hw v)
  let i : (⊤ : Submodule ℝ E[t]) →ₗ[ℝ] E[t] := Submodule.subtype _
  let e := Submodule.topEquiv (R := ℝ) (M := E[t])
  have hi (u : E[t]) : i (e.symm u) = u := e.apply_symm_apply u
  have hJ := jointConjReflection_involutive (volume.restrict (Set.Ioi t) : Measure ℝ)
  obtain ⟨S, hNorm, hBound, hRange, hEq, hComm⟩ :=
    exists_weightedDualInverse_commuting (e.symm.toLinearMap.comp A)
      (e.symm.toLinearMap.comp B) i i hJ hJ τ
      (fun v ↦ by simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hi] using hAJ v)
      (fun v ↦ by simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hi] using hBJ v)
      hC (fun v ↦ by simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hi] using hEstimate v)
  have hcomp : i.comp (e.symm.toLinearMap.comp A) = A := LinearMap.ext fun v ↦ hi (A v)
  rw [hcomp] at hRange
  have hsrc := aemeasurable_weightedFourierSourceReciprocal hL hWplusMeas hLnonneg
  refine ⟨S, hNorm, hBound, hRange, hComm, ?_, fun v f ↦ ?_⟩
  · intro f
    exact ⟨hWminusMeas.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (S f)),
      hsrc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)⟩
  · obtain ⟨hleft, hl⟩ := weightedFourier_pairing (S f) (hA v)
    obtain ⟨hright, hr⟩ := weightedFourier_pairing f (hB v)
    have hInner : inner ℝ (A v) (S f) = inner ℝ (B v) f := by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hi] using hEq v f
    exact ⟨hleft, hright, hl.symm.trans (hInner.trans hr)⟩

/-- The decoded profile is measurable in the almost-everywhere sense
and is Hermitian for Hermitian input when the operator intertwines conjugate reflection. -/
theorem weightedFourier_decode_hermitian {t : ℝ} {m : ST → ℝ}
    {S : E[t] →L[ℝ] E[t]} (hS : ∀ f, S (J[t] f) = J[t] (S f))
    (hmeas : AEMeasurable m (sourceTailMeasure t))
    (heven : ∀ᵐ z ∂sourceTailMeasure t, m (z.1, -z.2) = m z)
    {f : E[t]} (hf : joint_hermitian_ae (sourceTailMeasure t) f) :
    AEStronglyMeasurable (fun z ↦ m z • S f z) (sourceTailMeasure t) ∧
      joint_hermitian_ae (sourceTailMeasure t) (fun z ↦ m z • S f z) := by
  have hfix : J[t] f = f := (jointConjReflection_eq_self_iff f).2 hf
  refine ⟨hmeas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (S f)), ?_⟩
  have hfixS : J[t] (S f) = S f := (hS f).symm.trans (congrArg S hfix)
  exact ((jointConjReflection_eq_self_iff (S f)).1 hfixS).smul_even heven

private theorem weightedFourier_integral_conj_eq {t : ℝ} {g : ST → ℂ}
    (hg : joint_hermitian_ae (sourceTailMeasure t) g) :
    conj (∫ z, g z ∂sourceTailMeasure t) = ∫ z, g z ∂sourceTailMeasure t := by
  let ρ : ST → ST := fun z ↦ (z.1, -z.2)
  have hρ : MeasurePreserving ρ (sourceTailMeasure t) (sourceTailMeasure t) :=
    measurePreserving_joint_frequency_neg (volume.restrict (Set.Ioi t))
  have hinv : Function.Involutive ρ := fun z ↦ by simp only [ρ, neg_neg, Prod.mk.eta]
  let e : ST ≃ᵐ ST :=
    { toFun := ρ
      invFun := ρ
      left_inv := hinv
      right_inv := hinv
      measurable_toFun := hρ.measurable
      measurable_invFun := hρ.measurable }
  have heq : (fun z ↦ g (ρ z)) =ᵐ[sourceTailMeasure t] fun z ↦ conj (g z) := hg
  calc
    conj (∫ z, g z ∂sourceTailMeasure t) = ∫ z, conj (g z) ∂sourceTailMeasure t :=
      integral_conj.symm
    _ = ∫ z, g (ρ z) ∂sourceTailMeasure t := integral_congr_ae heq.symm
    _ = ∫ z, g z ∂sourceTailMeasure t := hρ.integral_comp e.measurableEmbedding g

private theorem weightedFourier_pairing_hermitian {t : ℝ} {u p : ST → ℂ}
    (hu : joint_hermitian_ae (sourceTailMeasure t) u)
    (hp : joint_hermitian_ae (sourceTailMeasure t) p) :
    joint_hermitian_ae (sourceTailMeasure t) (fun z ↦ u z * conj (p z)) := by
  filter_upwards [hu, hp] with z huz hpz
  simp only [huz, hpz, map_mul]

/-- For Hermitian profiles and tests the real weak identity gives equality of the complex
Fourier integrals themselves. -/
theorem weightedFourier_integral_eq_of_hermitian {t : ℝ} {u F p w : ST → ℂ}
    (hu : joint_hermitian_ae (sourceTailMeasure t) u)
    (hF : joint_hermitian_ae (sourceTailMeasure t) F)
    (hp : joint_hermitian_ae (sourceTailMeasure t) p)
    (hw : joint_hermitian_ae (sourceTailMeasure t) w)
    (hleft : Integrable (fun z ↦ u z * conj (p z)) (sourceTailMeasure t))
    (hright : Integrable (fun z ↦ F z * conj (w z)) (sourceTailMeasure t))
    (hEq : (∫ z, (u z * conj (p z)).re ∂sourceTailMeasure t) =
      ∫ z, (F z * conj (w z)).re ∂sourceTailMeasure t) :
    (∫ z, u z * conj (p z) ∂sourceTailMeasure t) =
      ∫ z, F z * conj (w z) ∂sourceTailMeasure t := by
  apply Complex.ext
  · exact (integral_re hleft).symm.trans (hEq.trans (integral_re hright))
  · have hli := congrArg Complex.im
      (weightedFourier_integral_conj_eq (weightedFourier_pairing_hermitian hu hp))
    have hri := congrArg Complex.im
      (weightedFourier_integral_conj_eq (weightedFourier_pairing_hermitian hF hw))
    simp only [Complex.conj_im] at hli hri
    linarith only [hli, hri]

end NLW
