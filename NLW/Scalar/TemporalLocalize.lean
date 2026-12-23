module

public import NLW.Scalar.TemporalCoefficientCases

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Localized coefficients in the weak time equation

The cutoff multiplies each coefficient after spatial differentiation of the
global field. The Bessel chart and compact spacetime adjoint tests are those
used for the weighted weak velocity estimate.
-/

public section

noncomputable section

open MeasureTheory Set LineDeriv FourierTransform
open scoped ContDiff ENNReal SchwartzMap LineDeriv FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "S'" => 𝓢'(Space, ℂ)
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i
local notation "δ[" i "]" => temporalSlicePartial i
local notation "M" => TemperedDistribution.smulLeftCLM ℂ
local notation "R" => temporalSliceMul
local notation "C[" f "]" => (fun x : Space ↦ ((f : Space → ℝ) x : ℂ))
local notation "L[" χ ", " f "]" => M (fun x ↦ (χ : S) x * ((f : Space → ℝ) x : ℂ))

private theorem real_growth_of_profile {f : Space → ℝ} {c : ℂ} {p : S}
    (hf : ∀ x, backwardBesselPhysicalCoefficient c p x = (f x : ℂ)) :
    f.HasTemperateGrowth := by
  have h : C[f].HasTemperateGrowth := by
    rw [← funext hf]
    exact (Function.HasTemperateGrowth.const c).add (𝓕⁻ p : S).hasTemperateGrowth
  convert Complex.reCLM.hasTemperateGrowth.comp h using 1
  exact funext (fun x ↦ (Complex.ofReal_re (f x)).symm)

private theorem partial_growth {f : Space → ℝ} (hf : f.HasTemperateGrowth) (i : Fin 3) :
    (δ[i] f).HasTemperateGrowth := by
  have hd : (fderiv ℝ f).HasTemperateGrowth := by
    refine ⟨hf.1.fderiv_right (by simp), fun n ↦ ?_⟩
    simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (n + 1)
  exact (ContinuousLinearMap.apply ℝ ℝ e[i]).hasTemperateGrowth.comp hd

private theorem sum_growth {ι : Type*} (f : ι → Space → ℝ) (J : Finset ι)
    (hf : ∀ i ∈ J, (f i).HasTemperateGrowth) :
    (∑ i ∈ J, f i).HasTemperateGrowth := by
  convert Function.HasTemperateGrowth.sum hf using 1
  exact funext (fun x ↦ Finset.sum_apply x J f)

private theorem localize_mul (χ : S) {f : Space → ℝ} (hf : f.HasTemperateGrowth) (u : S') :
    M (χ : Space → ℂ) (R f u) = L[χ, f] u := by
  have hcast : C[f].HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp hf
  rw [temporalSliceMul,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hcast χ.hasTemperateGrowth]
  exact congrArg (fun f : Space → ℂ ↦ M f u)
    (funext fun x ↦ mul_comm (f x : ℂ) (χ x))

/-- The negative of the first weak datum reconstructs to the localized
first spatial coefficient on the global field. -/
theorem temporal_localized_t1_coefficient_cases (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (B : ST → Space) (χ : S)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x =
      (B (t, x) i : ℂ)) (u : L²) :
    let β := fun (i : Fin 3) x ↦ B (t, x) i
    let w := backwardBesselReconstruct 0 u
    (-backwardBesselReconstruct (-2) (temporalPDECutoff (-2) χ (backwardBesselWeakAdjointB 0 b v t u))) =
      (∑ i : Fin 3, L[χ, (2 : ℝ) • β i] (∂_{e[i]} w)) +
        L[χ, fun x ↦ (∑ i : Fin 3, δ[i] (β i) x) + 2 * b] w := by
  intro β w
  have hβ (i : Fin 3) : (β i).HasTemperateGrowth := real_growth_of_profile (hB i)
  have hsum := Function.HasTemperateGrowth.sum (s := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) ↦ partial_growth (hβ i) i)
  have hzero : (fun x ↦ (∑ i : Fin 3, δ[i] (β i) x) + 2 * b).HasTemperateGrowth :=
    hsum.add (Function.HasTemperateGrowth.const (2 * b))
  have hscale (i : Fin 3) : ((2 : ℝ) • β i).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 : ℝ)).smul (hβ i)
  have hlin (i : Fin 3) := localize_mul χ (hscale i)
  have hcut (z : L²) := backwardBesselReconstruct_temporalPDECutoff (-2) χ z
  simp only [Int.cast_neg, Int.cast_ofNat] at hcut
  rw [hcut, ← map_neg, temporal_t1_coefficient_cases b t v B hB u]
  change M (χ : Space → ℂ) ((∑ i : Fin 3, R ((2 : ℝ) • β i) (∂_{e[i]} w)) +
    R (fun x ↦ (∑ i : Fin 3, δ[i] (β i) x) + 2 * b) w) = _
  simp only [map_add, map_sum, localize_mul χ hzero, hlin]

/-- The localized time derivative of the first coefficient, expressed in terms
of spatial derivatives of the global field. -/
theorem temporal_localized_dt1_coefficient_cases (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (B : ST → Space) (χ : S)
    (hB : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ)) (u : L²) :
    let βt := fun (i : Fin 3) x ↦ (fderiv ℝ B (t, x) (1, 0)) i
    let w := backwardBesselReconstruct 0 u
    backwardBesselReconstruct (-2)
      (temporalPDECutoff (-2) χ
          (backwardBesselLower 1
            (deriv (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a) t u))) =
      (∑ i : Fin 3, L[χ, (2 : ℝ) • βt i] (∂_{e[i]} w)) +
        L[χ, ∑ i : Fin 3, δ[i] (βt i)] w := by
  intro βt w
  have hβt (i : Fin 3) : (βt i).HasTemperateGrowth := real_growth_of_profile (hB i)
  have hcut (z : L²) := backwardBesselReconstruct_temporalPDECutoff (-2) χ z
  simp only [Int.cast_neg, Int.cast_ofNat] at hcut
  rw [hcut, temporal_dt1_coefficient_cases b t v B hB u]
  change M (χ : Space → ℂ) ((∑ i : Fin 3, R ((2 : ℝ) • βt i) (∂_{e[i]} w)) +
    R (∑ i : Fin 3, δ[i] (βt i)) w) = _
  have hscale (i : Fin 3) : ((2 : ℝ) • βt i).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 : ℝ)).smul (hβt i)
  have hlin (i : Fin 3) := localize_mul χ (hscale i)
  simp only [map_add, map_sum,
    localize_mul χ (sum_growth _ Finset.univ fun i _ ↦ partial_growth (hβt i) i), hlin]

/-- Every multiplier term of the localized zeroth-time operator, including
the potential `W₀`. The matrix `g` is the transpose of the adjoint test metric.
The spatial derivatives act on the global field. -/
theorem temporal_localized_t2_coefficient_cases (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space) (d : Fin 3 → Fin 3 → ℝ × Space → ℝ)
    (W₀ : Space → ℝ) (Vconst : ℂ) (Vprofile χ : S)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x =
      (B (t, x) i : ℂ))
    (hBt : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hm : ∀ i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ x, backwardBesselPhysicalCoefficient Vconst Vprofile x = (W₀ x : ℂ)) (u : L²) :
    let β := fun (i : Fin 3) x ↦ B (t, x) i
    let βt := fun (i : Fin 3) x ↦ (fderiv ℝ B (t, x) (1, 0)) i
    let g := fun (i j : Fin 3) x ↦ d j i (t, x)
    let c := (1 / 2 : ℝ) • (∑ i : Fin 3, δ[i] (β i)) + fun _ ↦ b
    let w := backwardBesselReconstruct 0 u
    backwardBesselReconstruct (-2)
      (temporalPDECutoff (-2) χ
        (backwardBesselLower 1
            (deriv (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a) t u) -
          backwardBesselAdjointC 0 b v m t u +
          backwardBesselCoefficient (-2) Vconst Vprofile (backwardBesselLower 2 u))) =
      ((∑ i : Fin 3, L[χ, βt i] (∂_{e[i]} w)) +
        L[χ, (1 / 2 : ℝ) • ∑ i : Fin 3, δ[i] (βt i)] w) +
      ((∑ i : Fin 3, ((∑ j : Fin 3, (L[χ, β i * δ[i] (β j)] (∂_{e[j]} w) +
          L[χ, β i * β j] (∂_{e[i]} (∂_{e[j]} w)))) +
        (L[χ, β i * δ[i] c] w + L[χ, β i * c] (∂_{e[i]} w)))) +
      ((∑ j : Fin 3, L[χ, c * β j] (∂_{e[j]} w)) + L[χ, c * c] w)) -
      (∑ i : Fin 3, ∑ j : Fin 3, (L[χ, δ[i] (g i j)] (∂_{e[j]} w) +
        L[χ, g i j] (∂_{e[i]} (∂_{e[j]} w)))) + L[χ, W₀] w := by
  intro β βt g c w
  have hβ (i : Fin 3) : (β i).HasTemperateGrowth := real_growth_of_profile (hB i)
  have hβt (i : Fin 3) : (βt i).HasTemperateGrowth := real_growth_of_profile (hBt i)
  have hg (i j : Fin 3) : (g i j).HasTemperateGrowth := real_growth_of_profile (hm j i)
  have hc : c.HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).smul
      (sum_growth _ Finset.univ fun i _ ↦ partial_growth (hβ i) i)).add
      (Function.HasTemperateGrowth.const b)
  have hzero : ((1 / 2 : ℝ) • ∑ i : Fin 3, δ[i] (βt i)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 / 2 : ℝ)).smul
    (sum_growth _ Finset.univ fun i _ ↦ partial_growth (hβt i) i)
  have hcut (z : L²) := backwardBesselReconstruct_temporalPDECutoff (-2) χ z
  simp only [Int.cast_neg, Int.cast_ofNat] at hcut
  rw [hcut, temporal_t2_coefficient_cases b t v m B d W₀ Vconst Vprofile hB hBt hm hW u]
  have htime (i : Fin 3) := localize_mul χ (hβt i)
  have htransport (i j : Fin 3) := localize_mul χ ((hβ i).mul (partial_growth (hβ j) i))
  have hsquare (i j : Fin 3) := localize_mul χ ((hβ i).mul (hβ j))
  have hshiftDeriv (i : Fin 3) := localize_mul χ ((hβ i).mul (partial_growth hc i))
  have hshiftRight (i : Fin 3) := localize_mul χ ((hβ i).mul hc)
  have hshiftLeft (j : Fin 3) := localize_mul χ (hc.mul (hβ j))
  have hmetricDeriv (i j : Fin 3) := localize_mul χ (partial_growth (hg i j) i)
  have hmetric (i j : Fin 3) := localize_mul χ (hg i j)
  change M (χ : Space → ℂ) (
    ((∑ i : Fin 3, R (βt i) (∂_{e[i]} w)) +
        R ((1 / 2 : ℝ) • ∑ i : Fin 3, δ[i] (βt i)) w) +
      ((∑ i : Fin 3, ((∑ j : Fin 3, (R (β i * δ[i] (β j)) (∂_{e[j]} w) +
          R (β i * β j) (∂_{e[i]} (∂_{e[j]} w)))) +
        (R (β i * δ[i] c) w + R (β i * c) (∂_{e[i]} w)))) +
      ((∑ j : Fin 3, R (c * β j) (∂_{e[j]} w)) + R (c * c) w)) -
      (∑ i : Fin 3, ∑ j : Fin 3, (R (δ[i] (g i j)) (∂_{e[j]} w) +
        R (g i j) (∂_{e[i]} (∂_{e[j]} w)))) + R W₀ w) = _
  simp only [map_add, map_sub, map_sum, htime, localize_mul χ hzero, htransport,
    hsquare, hshiftDeriv, hshiftRight, hshiftLeft, localize_mul χ (hc.mul hc),
    hmetricDeriv, hmetric, localize_mul χ (real_growth_of_profile hW)]

private theorem reconstruct_sub (s : ℝ) (u v : L²) :
    backwardBesselReconstruct s (u - v) =
      backwardBesselReconstruct s u - backwardBesselReconstruct s v := by
  let D : L² →L[ℂ] S' := (TemperedDistribution.besselPotential Space ℂ (-s)).comp
    ((fourierInvCLM ℂ S').comp (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2))
  have hD (z : L²) : D z = backwardBesselReconstruct s z := by
    change TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (z : S')) = _
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  simp only [← hD, map_sub]

/-- The weighted inverse's negative-order physical source uses the same
coordinates as the order-minus-one Bessel reconstruction. -/
theorem temporal_reconstruct_source_eq_physical (F : L²) :
    backwardBesselReconstruct (-1) F = physicalHnegOneSlice F := by
  let D := TemperedDistribution.besselPotential Space ℂ (-(-1 : ℝ)) (𝓕⁻ (F : S'))
  have hD : D = backwardBesselReconstruct (-1) F := by
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff (-1 : ℝ) _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  calc
    backwardBesselReconstruct (-1) F = D := hD.symm
    _ = 𝓕⁻ (𝓕 D : S') := (fourierInv_fourier_eq D).symm
    _ = physicalHnegOneSlice F := by
      unfold D
      rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        fourier_fourierInv_eq, physicalHnegOneSlice]
      simp only [neg_neg, Real.sqrt_eq_rpow, japaneseBracket]

/-- Lowering the weighted inverse's order-minus-one source by one order preserves
the spatial distribution used in the weak equation. -/
theorem temporal_reconstruct_lower_source (F : L²) :
    backwardBesselReconstruct (-2) (backwardBesselLower 1 F) = backwardBesselReconstruct (-1) F := by
  simpa only [Nat.cast_one, show (-1 : ℝ) - 1 = -2 by norm_num] using
    backwardBesselReconstruct_lower (-1) 1 F

/-- The localized field in the order-minus-two chart reconstructs to
multiplication of the global field by the spatial cutoff. -/
theorem temporal_reconstruct_cutoff_field (χ : S) (w : L²) :
    backwardBesselReconstruct (-2) (temporalPDECutoff (-2) χ (backwardBesselLower 2 w)) =
      M (χ : Space → ℂ) (backwardBesselReconstruct 0 w) := by
  have hcut := backwardBesselReconstruct_temporalPDECutoff (-2) χ (backwardBesselLower 2 w)
  simp only [Int.cast_neg, Int.cast_ofNat] at hcut
  rw [hcut]
  congr 1
  simpa only [Nat.cast_ofNat, zero_sub] using backwardBesselReconstruct_lower 0 2 w

/-- The exact localized time equation in the order-minus-two Bessel chart. The source enters in the
order-minus-one chart. The adjoint is tested on smooth compact spacetime tests supported inside the
open time tail and spatial domain. The constant `Wconst` and Fourier profile `Vprofile` specify the
spatial potential W₀, and `U` is the purely temporal potential `h⁻² 𝒱`. The chart terms `dT₁` and
`T₂` reconstruct to the localized coefficient expansions on the original, global field. -/
theorem temporal_localize_weak_second
    {a b : ℝ} {Ω : Set Space} {w F : ℝ → L²} {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (χ₁ : S) (hχ₁ : tsupport (χ₁ : Space → ℂ) ⊆ Ω) {Wconst U : ℝ → ℂ} {Vprofile : ℝ → S}
    (hWconst : Continuous Wconst) (hU : Continuous U) (hVprofile : Continuous Vprofile)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hhalf : ∀ t x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 - b)
    (hhalfDeriv : ∀ t x, fderiv ℝ c (t, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) (1, 0)) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2)
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hw : LocallyIntegrable w (volume.restrict (Ioi a)))
    (hF : LocallyIntegrable F (volume.restrict (Ioi a)))
    (hweak : ∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
      tsupport p ⊆ Ioi a ×ˢ Ω →
      (∫ t in Ioi a, backwardBesselReconstruct 0 (w t)
        (backwardTestWave_schwartzSlice hB hc hd hp hpc t)) =
      ∫ t in Ioi a,
        physicalHnegOneSlice (F t) (weightedPhysicalTestSlice p hp hpc t) -
          backwardBesselReconstruct (-2)
            (backwardBesselCoefficient (-2) (Wconst t + U t) (Vprofile t)
              (backwardBesselLower 2 (w t))) (weightedPhysicalTestSlice p hp hpc t)) :
    let g := fun t ↦ temporalPDECutoff (-2) χ₁ (backwardBesselLower 2 (w t))
    let h₁ := fun t ↦ temporalPDECutoff (-2) χ₁ (backwardBesselWeakAdjointB 0 b v t (w t))
    let dT₁ := fun t ↦ temporalPDECutoff (-2) χ₁
      (backwardBesselLower 1 (deriv (fun x ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v x) t (w t)))
    let T₂ := fun t ↦ temporalPDECutoff (-2) χ₁
      (backwardBesselLower 1 (deriv (fun x ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v x) t (w t)) -
        backwardBesselAdjointC 0 b v m t (w t) +
          backwardBesselCoefficient (-2) (Wconst t) (Vprofile t) (backwardBesselLower 2 (w t)))
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv (deriv φ) t • g t) + (∫ t, deriv φ t • h₁ t) =
        ∫ t, φ t • (temporalPDECutoff (-2) χ₁ (backwardBesselLower 1 (F t)) +
          dT₁ t - T₂ t - U t • g t) := by
  intro g h₁ dT₁ T₂ φ hφ hφc hφs
  have hFl : LocallyIntegrable (fun t ↦ backwardBesselLower 1 (F t))
      (volume.restrict (Ioi a)) := by
    rw [locallyIntegrable_iff]
    exact fun K hK ↦ (backwardBesselLower 1).integrable_comp (hF.integrableOn_isCompact hK)
  have hweak' (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
      (hps : tsupport p ⊆ Ioi a ×ˢ Ω) :
      (∫ t in Ioi a, backwardBesselReconstruct 0 (w t)
        (backwardTestWave_schwartzSlice hB hc hd hp hpc t)) =
      ∫ t in Ioi a, backwardBesselReconstruct (-2)
        (backwardBesselLower 1 (F t) - backwardBesselCoefficient (-2) (Wconst t + U t)
          (Vprofile t) (backwardBesselLower 2 (w t))) (weightedPhysicalTestSlice p hp hpc t) := by
    simpa only [reconstruct_sub, temporal_reconstruct_lower_source,
      temporal_reconstruct_source_eq_physical, sub_apply] using hweak p hp hpc hps
  have h := temporalPDE_weak_second v m χ₁ hχ₁ (hWconst.add hU) hVprofile hB hc hd
    hmatch hmatchDeriv hhalf hhalfDeriv hmetric hw hFl hweak' φ hφ hφc hφs
  refine h.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro t
  have hpot : backwardBesselCoefficient (-2) ((Wconst + U) t) (Vprofile t)
      (backwardBesselLower 2 (w t)) =
      backwardBesselCoefficient (-2) (Wconst t) (Vprofile t) (backwardBesselLower 2 (w t)) +
        U t • backwardBesselLower 2 (w t) := by
    simp only [backwardBesselCoefficient, add_smul, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
    abel
  dsimp only [g, dT₁, T₂]
  rw [hpot]
  simp only [map_add, map_sub, map_smul]
  apply congrArg (fun z : L² ↦ φ t • z)
  abel

end NLW
