module

public import NLW.Scalar.TemporalLocalize
public import NLW.Scalar.TemporalPhysicalSum
public import NLW.Scalar.TemporalLocal

import Mathlib.Tactic.Ring

/-! # From the physical PDE to the temporal Fourier equation

Spatial cutoff multiplication and the expanded spatial coefficients give the
canonical order-minus-two Fourier coordinates of the localized weak equation.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "S" => 𝓢(Space, ℂ)
local notation "ν[" a "]" => (Measure.restrict (volume : Measure ℝ) (Ioi a))
local notation "bw[" s "]" => (fun x : Space ↦ ((japaneseBracket x ^ (s : ℤ) : ℝ) : ℂ))
local notation "chart[" f "]" => jointSpatialSlice (temporalHnegTwoProfile (f))

/-- The Fourier coefficient of a fixed physical cutoff has zero diagonal
part and its kernel is the ordinary Mathlib Fourier transform of the cutoff. -/
@[expose] def temporalPhysicalCutoffCoefficient (χ : S) : TemporalFourierCoefficient where
  constant := fun _ ↦ 0
  kernel z := (𝓕 χ : S) z.2
  measurable_constant := measurable_const
  measurable_kernel := (𝓕 χ : S).continuous.measurable.comp measurable_snd

/-- The physical cutoff acting in a Bessel chart has the exact convolution
profile used by `TemporalFourierCoefficient.applyCutoff`. -/
theorem temporalPDECutoff_fourier_profile (s : ℤ) (χ : S) {u : L²} {f : ST → ℂ}
    {t : ℝ} (hu : ⇑u =ᵐ[dx] fun ξ ↦ bw[s] ξ * f (t, ξ)) :
    ⇑(temporalPDECutoff s χ u) =ᵐ[dx] fun ξ ↦
      bw[s] ξ * (temporalPhysicalCutoffCoefficient χ).applyCutoff f (t, ξ) := by
  let k : S := 𝓕 χ
  have hL := (Lp.memLp u).ae_eq hu
  have hU : hL.toLp _ = u := Lp.ext (hL.coeFn_toLp.trans hu.symm)
  have hprod := coeFn_backwardBesselProduct_weighted s (k : Space → ℂ)
    (fun ξ ↦ f (t, ξ)) k.continuous.aestronglyMeasurable
    (integrable_backwardBesselMoment_schwartz s k) hL
  rw [hU] at hprod
  have hcut : temporalPDECutoff s χ u = backwardBesselCoefficient s 0 k u := by
    apply backwardBesselReconstruct_injective (s : ℝ)
    rw [backwardBesselReconstruct_temporalPDECutoff, backwardBesselReconstruct_coefficient]
    have hχ : backwardBesselPhysicalCoefficient 0 k = (χ : Space → ℂ) := by
      funext x
      change (0 : ℂ) + (𝓕⁻ (𝓕 χ) : S) x = χ x
      rw [fourierInv_fourier_eq, zero_add]
    rw [hχ]
  rw [hcut]
  simpa only [backwardBesselCoefficient, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, zero_smul, Pi.zero_apply, zero_add,
    temporalPhysicalCutoffCoefficient, TemporalFourierCoefficient.applyCutoff,
    temporalFourierProduct, one_mul, zero_mul, backwardCoefficientFourier, complexConvolution, k]
    using hprod

private theorem temporalHnegTwoProfile_apply_eq (f : ST → ℂ) (t : ℝ) (ξ : Space) :
    temporalHnegTwoProfile f (t, ξ) = bw[-2] ξ * f (t, ξ) := by
  simp only [temporalHnegTwoProfile, zpow_neg, zpow_ofNat, Complex.real_smul]

private theorem temporal_chart_eq_of_profile {u : L²} {f : ST → ℂ} {t : ℝ}
    (hu : ⇑u =ᵐ[dx] fun ξ ↦ bw[-2] ξ * f (t, ξ)) :
    chart[f] t = u := by
  have he : ⇑u =ᵐ[dx] fun ξ ↦ temporalHnegTwoProfile f (t, ξ) := by
    simpa only [temporalHnegTwoProfile_apply_eq] using hu
  exact Lp.ext ((jointSpatialSlice_ae ((Lp.memLp u).ae_eq he)).trans he.symm)

private theorem integral_temporal_test_congr {a : ℝ} {φ : ℝ → ℝ} {u v : ℝ → L²}
    (hφ : tsupport φ ⊆ Ioi a) (hu : u =ᵐ[ν[a]] v) :
    (∫ t, φ t • u t) = ∫ t, φ t • v t := by
  have hzero (t : ℝ) (ht : t ∉ Ioi a) : φ t = 0 :=
    Function.notMem_support.mp fun h ↦ ht (hφ (subset_tsupport φ h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ show φ t • u t = 0 by rw [hzero t ht, zero_smul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ show φ t • v t = 0 by rw [hzero t ht, zero_smul])]
  exact integral_congr_ae (hu.mono fun t ht ↦ congrArg (φ t • ·) ht)

local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i
local notation "β[" v "," t "]" => (fun i ↦ TemporalCoefficientSlice.ofFamily (v i) t)
local notation "βt[" v "," t "]" => (fun i ↦ TemporalCoefficientSlice.ofFamilyDeriv (v i) t)
local notation "metric[" m "," t "]" => (fun i j ↦ TemporalCoefficientSlice.ofFamily (m i j) t)
local notation "coeff₁[" b "," v "]" => (fun j t ↦ temporalT1Coefficients b β[v,t] j)
local notation "coeffd[" v "]" => (fun j t ↦ temporalDtT1Coefficients βt[v,t] j)
local notation "coeff₂[" b "," v "," m "," W "," P "]" =>
  (fun j t ↦ temporalT2Coefficients b β[v,t] βt[v,t] metric[m,t]
    (TemporalCoefficientSlice.mk (W t) (P t)) j)
local notation "Terms[" is "," C "," hc "," hp "]" =>
  (fun j ↦ temporalExactFourierTerm (is j) (fun t ↦ TemporalCoefficientSlice.constant (C j t))
    (fun t ↦ TemporalCoefficientSlice.profile (C j t)) (hc j) (hp j))

/-- A physically tested wave equation on a domain containing the support of
the fixed spatial cutoff gives the weak time equation in the canonical
order-minus-two Fourier slices of `TemporalScheduledEstimate`. The spatial
operators are the exact finite coefficient tables with Mathlib's cycles
normalization. The global field and source have orders zero and minus one,
respectively, and the time tests are supported in the open tail. -/
theorem temporal_physical_weak_second
    {a b : ℝ} {Ω : Set Space} {w F : ℝ → L²} {wF FF : ST → ℂ}
    {B : ST → Space} {c : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (χ₁ : S) (hχ₁ : tsupport (χ₁ : Space → ℂ) ⊆ Ω)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → S} {W₀ : ST → ℝ} (H V₀ : ℝ → ℝ)
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hU : Continuous (fun t ↦ (H t ^ (2 : ℕ))⁻¹ * V₀ t))
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hhalf : ∀ t x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x e[i]) / 2 - b)
    (hhalfDeriv : ∀ t x, fderiv ℝ c (t, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) (1, 0)) i) x e[i]) / 2)
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ t x, backwardBesselPhysicalCoefficient (Wconst t) (Vprofile t) x = (W₀ (t, x) : ℂ))
    (hc₁ : ∀ j, Measurable (fun t ↦ (coeff₁[b,v] j t).constant))
    (hp₁ : ∀ j, Measurable (fun z : ST ↦ (coeff₁[b,v] j z.1).profile z.2))
    (hcd : ∀ j, Measurable (fun t ↦ (coeffd[v] j t).constant))
    (hpd : ∀ j, Measurable (fun z : ST ↦ (coeffd[v] j z.1).profile z.2))
    (hc₂ : ∀ j, Measurable (fun t ↦ (coeff₂[b,v,m,Wconst,Vprofile] j t).constant))
    (hp₂ : ∀ j, Measurable (fun z : ST ↦ (coeff₂[b,v,m,Wconst,Vprofile] j z.1).profile z.2))
    (hw : LocallyIntegrable w ν[a]) (hF : LocallyIntegrable F ν[a])
    (hwF : ∀ᵐ t ∂ν[a], ⇑(w t) =ᵐ[dx] fun ξ ↦ wF (t, ξ))
    (hFF : ∀ᵐ t ∂ν[a], ⇑(F t) =ᵐ[dx] fun ξ ↦ bw[-1] ξ * FF (t, ξ))
    (hweak : ∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
      tsupport p ⊆ Ioi a ×ˢ Ω →
      (∫ t in Ioi a, backwardBesselReconstruct 0 (w t)
        (backwardTestWave_schwartzSlice hB hc hd hp hpc t)) =
      ∫ t in Ioi a,
        physicalHnegOneSlice (F t) (weightedPhysicalTestSlice p hp hpc t) -
          backwardBesselReconstruct (-2)
            (backwardBesselCoefficient (-2) (Wconst t + ((H t ^ (2 : ℕ))⁻¹ * V₀ t : ℝ))
              (Vprofile t) (backwardBesselLower 2 (w t))) (weightedPhysicalTestSlice p hp hpc t)) :
    let T₁ := Terms[temporalT1Derivatives,coeff₁[b,v],hc₁,hp₁]
    let dtT₁ := Terms[temporalT1Derivatives,coeffd[v],hcd,hpd]
    let T₂ := Terms[temporalT2Derivatives,coeff₂[b,v,m,Wconst,Vprofile],hc₂,hp₂]
    let cutoff := temporalPhysicalCutoffCoefficient χ₁
    let gF := cutoff.applyCutoff wF
    let h₁F := -cutoff.applyCutoff (temporalFourierOperator Finset.univ T₁ wF)
    let h₂F := cutoff.applyCutoff (FF + temporalFourierOperator Finset.univ dtT₁ wF -
      temporalFourierOperator Finset.univ T₂ wF - temporalEquationPotential H V₀ wF)
    let g := chart[gF]
    let h₁ := chart[h₁F]
    let h₂ := chart[h₂F]
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ x, deriv (deriv φ) x • g x) + (∫ x, deriv φ x • h₁ x) = ∫ x, φ x • h₂ x := by
  intro T₁ dtT₁ T₂ cutoff gF h₁F h₂F g h₁ h₂
  let U := fun t ↦ Complex.ofReal ((H t ^ (2 : ℕ))⁻¹ * V₀ t)
  let z₁ := fun t ↦ -backwardBesselWeakAdjointB 0 b v t (w t)
  let zd := fun t ↦ backwardBesselLower 1
    (deriv (fun x ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v x) t (w t))
  let z₂ := fun t ↦ zd t - backwardBesselAdjointC 0 b v m t (w t) +
    backwardBesselCoefficient (-2) (Wconst t) (Vprofile t) (backwardBesselLower 2 (w t))
  let C := temporalPDECutoff (-2) χ₁
  let G := fun t ↦ C (backwardBesselLower 2 (w t))
  let Q₁ := fun t ↦ C (backwardBesselWeakAdjointB 0 b v t (w t))
  let Q₂ := fun t ↦ C (backwardBesselLower 1 (F t) + zd t - z₂ t -
    U t • backwardBesselLower 2 (w t))
  have hcharts : ∀ᵐ t ∂ν[a], g t = G t ∧ h₁ t = Q₁ t ∧ h₂ t = Q₂ t := by
    filter_upwards [hwF, hFF] with t hwt hFt
    have hw₀ : ⇑(w t) =ᵐ[dx] fun ξ ↦ bw[0] ξ * wF (t, ξ) := by
      simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hwt
    have hw₂ : ⇑(backwardBesselLower 2 (w t)) =ᵐ[dx] fun ξ ↦ bw[-2] ξ * wF (t, ξ) :=
      (temporal_fourier_reconstruct_lower 0 2 hw₀).2
    have hF₂ : ⇑(backwardBesselLower 1 (F t)) =ᵐ[dx] fun ξ ↦ bw[-2] ξ * FF (t, ξ) :=
      (temporal_fourier_reconstruct_lower (-1) 1 hFt).2
    obtain ⟨hz₁, hzd, hz₂⟩ := temporal_weak_coefficients_fourier_profiles b t v m B d
      (fun x ↦ W₀ (t, x)) ⟨Wconst t, Vprofile t⟩ (hmatch t) (hmatchDeriv t)
      (hmetric t) (hW t) hwt
    have hf₁ (ξ : Space) := temporalFourierOperator_exact Finset.univ temporalT1Derivatives
      (fun j t ↦ (coeff₁[b,v] j t).constant) (fun j t ↦ (coeff₁[b,v] j t).profile)
      hc₁ hp₁ wF t ξ
    have hfd (ξ : Space) := temporalFourierOperator_exact Finset.univ temporalT1Derivatives
      (fun j t ↦ (coeffd[v] j t).constant) (fun j t ↦ (coeffd[v] j t).profile)
      hcd hpd wF t ξ
    have hf₂ (ξ : Space) := temporalFourierOperator_exact Finset.univ temporalT2Derivatives
      (fun j t ↦ (coeff₂[b,v,m,Wconst,Vprofile] j t).constant)
      (fun j t ↦ (coeff₂[b,v,m,Wconst,Vprofile] j t).profile) hc₂ hp₂ wF t ξ
    have hz₁' : ⇑(z₁ t) =ᵐ[dx] fun ξ ↦ bw[-2] ξ * temporalFourierOperator Finset.univ T₁ wF (t, ξ) :=
      hz₁.mono fun ξ hξ ↦ hξ.trans (congrArg (bw[-2] ξ * ·) (hf₁ ξ).symm)
    have hzd' : ⇑(zd t) =ᵐ[dx] fun ξ ↦ bw[-2] ξ * temporalFourierOperator Finset.univ dtT₁ wF (t, ξ) :=
      hzd.mono fun ξ hξ ↦ hξ.trans (congrArg (bw[-2] ξ * ·) (hfd ξ).symm)
    have hz₂' : ⇑(z₂ t) =ᵐ[dx] fun ξ ↦ bw[-2] ξ * temporalFourierOperator Finset.univ T₂ wF (t, ξ) :=
      hz₂.mono fun ξ hξ ↦ hξ.trans (congrArg (bw[-2] ξ * ·) (hf₂ ξ).symm)
    let R := FF + temporalFourierOperator Finset.univ dtT₁ wF -
      temporalFourierOperator Finset.univ T₂ wF - temporalEquationPotential H V₀ wF
    have hR : ⇑(backwardBesselLower 1 (F t) + zd t - z₂ t - U t • backwardBesselLower 2 (w t))
        =ᵐ[dx] fun ξ ↦ bw[-2] ξ * R (t, ξ) := by
      have hP := (Lp.coeFn_smul (U t) (backwardBesselLower 2 (w t))).trans (hw₂.const_smul (U t))
      have hsum := (Lp.coeFn_add (backwardBesselLower 1 (F t)) (zd t)).trans (hF₂.add hzd')
      have hsub := (Lp.coeFn_sub (backwardBesselLower 1 (F t) + zd t) (z₂ t)).trans (hsum.sub hz₂')
      refine ((Lp.coeFn_sub _ _).trans (hsub.sub hP)).mono fun ξ hξ ↦ ?_
      rw [hξ]
      simp only [R, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, temporalEquationPotential,
        Complex.real_smul, U]
      ring
    refine ⟨temporal_chart_eq_of_profile (temporalPDECutoff_fourier_profile (-2) χ₁ hw₂), ?_,
      temporal_chart_eq_of_profile (temporalPDECutoff_fourier_profile (-2) χ₁ hR)⟩
    apply temporal_chart_eq_of_profile
    have he : Q₁ t = -C (z₁ t) := by
      simp only [Q₁, z₁, map_neg, neg_neg]
    rw [he]
    have hcut := temporalPDECutoff_fourier_profile (-2) χ₁ hz₁'
    filter_upwards [Lp.coeFn_neg (C (z₁ t)), hcut] with ξ hn hξ
    rw [hn]
    change -(C (z₁ t)) ξ = bw[-2] ξ * -cutoff.applyCutoff
      (temporalFourierOperator Finset.univ T₁ wF) (t, ξ)
    rw [hξ, mul_neg]
  intro φ hφ hφc hφs
  have hUc : Continuous U := Complex.continuous_ofReal.comp hU
  have hphys := temporal_localize_weak_second v m χ₁ hχ₁ hWconst
    hUc hVprofile hB hc hd hmatch hmatchDeriv hhalf hhalfDeriv
    hmetric hw hF hweak φ hφ hφc hφs
  change (∫ t, deriv (deriv φ) t • G t) + (∫ t, deriv φ t • Q₁ t) =
    ∫ t, φ t • (C (backwardBesselLower 1 (F t)) + C (zd t) - C (z₂ t) - U t • G t) at hphys
  rw [integral_temporal_test_congr (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hφs))
      (hcharts.mono fun _ ht ↦ ht.1),
    integral_temporal_test_congr (tsupport_deriv_subset.trans hφs) (hcharts.mono fun _ ht ↦ ht.2.1),
    integral_temporal_test_congr hφs (hcharts.mono fun _ ht ↦ ht.2.2)]
  simpa only [Q₂, G, map_add, map_sub, map_smul] using hphys

end NLW
