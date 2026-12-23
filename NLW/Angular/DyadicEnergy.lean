module

public import NLW.Angular.DyadicLocalization
public import NLW.Angular.DyadicProjection

import Mathlib.Tactic.Positivity

/-! # Sobolev energy from sharp dyadic Fourier projections -/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ Space ℂ

/-- Orthogonal projection onto the subspace with Fourier support in the sharp dyadic shell. -/
@[expose] noncomputable def dyadicFourierProjection (m : ℕ) : L² →L[ℂ] L² :=
  (l2FourierBand (F := ℂ) (dyadicShell m) (measurableSet_dyadicShell m)).starProjection

/-- The extended nonnegative Fourier mass on each shell is exactly the squared norm of
the orthogonal projection, including the shell containing the origin. -/
theorem dyadicShellMass_fourierTransform_eq (U : L²) (m : ℕ) :
    dyadicShellMass (𝓕₂ U : Space → ℂ) m =
      ENNReal.ofReal (‖dyadicFourierProjection m U‖ ^ 2) := by
  have hi : Integrable (fun ξ => ‖𝓕₂ U ξ‖ ^ 2) (volume : Measure Space) := by
    simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using
      (L2.integrable_inner (𝕜 := ℂ) (𝓕₂ U) (𝓕₂ U)).re
  rw [dyadicFourierProjection,
    norm_starProjection_l2FourierBand_sq_eq_integral (measurableSet_dyadicShell m),
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Filter.Eventually.of_forall fun ξ => sq_nonneg ‖𝓕₂ U ξ‖)]
  rfl

/-- The real squared projection norm weighted by the Sobolev weight at the shell's outer radius. -/
@[expose] noncomputable def dyadicProjectionEnergyTerm (s : ℤ) (U : L²) (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ m) ^ (2 * s) * ‖dyadicFourierProjection m U‖ ^ 2

/-- Each weighted squared projection norm is nonnegative at every integer order. -/
theorem dyadicProjectionEnergyTerm_nonneg (s : ℤ) (U : L²) (m : ℕ) :
    0 ≤ dyadicProjectionEnergyTerm s U m := by
  unfold dyadicProjectionEnergyTerm
  positivity

/-- A weighted Fourier shell mass is the extended nonnegative value of the corresponding
weighted squared projection norm. -/
theorem weighted_dyadicShellMass_fourierTransform_eq (s : ℤ) (U : L²) (m : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 * s)) * dyadicShellMass (𝓕₂ U : Space → ℂ) m =
      ENNReal.ofReal (dyadicProjectionEnergyTerm s U m) := by
  rw [dyadicShellMass_fourierTransform_eq, dyadicProjectionEnergyTerm,
    ENNReal.ofReal_mul (by positivity)]

/-- The extended discrete Sobolev energy is exactly the series of weighted projection masses. -/
theorem dyadicSobolevEnergy_fourierTransform_eq_tsum (s : ℤ) (U : L²) :
    dyadicSobolevEnergy s (𝓕₂ U : Space → ℂ) =
      ∑' m, ENNReal.ofReal (dyadicProjectionEnergyTerm s U m) := by
  simp only [dyadicSobolevEnergy, weighted_dyadicShellMass_fourierTransform_eq]

/-- The same discrete energy is the supremum of the real partial sums embedded in
the extended nonnegative reals. -/
theorem dyadicSobolevEnergy_fourierTransform_eq_iSup (s : ℤ) (U : L²) :
    dyadicSobolevEnergy s (𝓕₂ U : Space → ℂ) =
      ⨆ N : ℕ, ENNReal.ofReal (∑ m ∈ Finset.range N, dyadicProjectionEnergyTerm s U m) := by
  rw [dyadicSobolevEnergy_fourierTransform_eq_tsum, ENNReal.tsum_eq_iSup_nat]
  simp only [ENNReal.ofReal_sum_of_nonneg (fun m _ => dyadicProjectionEnergyTerm_nonneg s U m)]

/-- The weighted series of squared projection norms and the continuous Fourier Sobolev
energy bound each other with the constant four to the absolute value of the order. -/
theorem dyadicProjectionEnergy_comparable (s : ℤ) (U : L²) :
    (∑' m, ENNReal.ofReal (dyadicProjectionEnergyTerm s U m)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ s.natAbs) * fourierSobolevEnergy s (𝓕₂ U : Space → ℂ) ∧
    fourierSobolevEnergy s (𝓕₂ U : Space → ℂ) ≤
      ENNReal.ofReal ((4 : ℝ) ^ s.natAbs) * ∑' m, ENNReal.ofReal (dyadicProjectionEnergyTerm s U m) := by
  rw [← dyadicSobolevEnergy_fourierTransform_eq_tsum]
  obtain ⟨hlo, hhi⟩ := fourierSobolevEnergy_comparable s (𝓕₂ U : Space → ℂ)
  have hpos : 0 < ENNReal.ofReal ((4 : ℝ) ^ s.natAbs) := ENNReal.ofReal_pos.mpr (by positivity)
  exact ⟨(ENNReal.inv_mul_le_iff hpos.ne' ENNReal.ofReal_ne_top).1 hlo, hhi⟩

/-- Finite Fourier Sobolev energy bounds every finite weighted sum of squared projection
norms by four to the absolute order times the real value of that energy. -/
theorem sum_dyadicProjectionEnergyTerm_le (s : ℤ) (U : L²) (I : Finset ℕ)
    (h : fourierSobolevEnergy s (𝓕₂ U : Space → ℂ) < ⊤) :
    (∑ m ∈ I, dyadicProjectionEnergyTerm s U m) ≤
      (4 : ℝ) ^ s.natAbs * (fourierSobolevEnergy s (𝓕₂ U : Space → ℂ)).toReal := by
  have hsum := (sum_le_tsum (f := fun m => ENNReal.ofReal (dyadicProjectionEnergyTerm s U m)) I).trans
    (dyadicProjectionEnergy_comparable s U).1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => dyadicProjectionEnergyTerm_nonneg s U m),
    ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hsum
  exact hsum

/-- A uniform bound on the weighted real partial sums bounds the Fourier Sobolev energy
by four to the absolute order times that bound. -/
theorem fourierSobolevEnergy_le_of_sum_dyadicProjectionEnergyTerm_le (s : ℤ) (U : L²)
    {M : ℝ} (hM : ∀ N : ℕ, (∑ m ∈ Finset.range N, dyadicProjectionEnergyTerm s U m) ≤ M) :
    fourierSobolevEnergy s (𝓕₂ U : Space → ℂ) ≤ ENNReal.ofReal ((4 : ℝ) ^ s.natAbs * M) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (dyadicProjectionEnergy_comparable s U).2.trans (mul_le_mul_right ?_ _)
  rw [← dyadicSobolevEnergy_fourierTransform_eq_tsum, dyadicSobolevEnergy_fourierTransform_eq_iSup]
  exact iSup_le fun N => ENNReal.ofReal_le_ofReal (hM N)

/-- Fourier Sobolev energy is finite exactly when the real weighted projection partial
sums have a common upper bound. -/
theorem fourierSobolevEnergy_lt_top_iff_bounded_dyadicProjectionEnergy (s : ℤ) (U : L²) :
    fourierSobolevEnergy s (𝓕₂ U : Space → ℂ) < ⊤ ↔
      ∃ M : ℝ, ∀ N : ℕ, (∑ m ∈ Finset.range N, dyadicProjectionEnergyTerm s U m) ≤ M := by
  constructor
  · intro h
    exact ⟨_, fun N => sum_dyadicProjectionEnergyTerm_le s U (Finset.range N) h⟩
  · rintro ⟨M, hM⟩
    exact (fourierSobolevEnergy_le_of_sum_dyadicProjectionEnergyTerm_le s U hM).trans_lt
      ENNReal.ofReal_lt_top

/-- At finite Fourier Sobolev energy, the real series converges to the real value of the
discrete energy. -/
theorem hasSum_dyadicProjectionEnergyTerm (s : ℤ) (U : L²)
    (h : fourierSobolevEnergy s (𝓕₂ U : Space → ℂ) < ⊤) :
    HasSum (dyadicProjectionEnergyTerm s U)
      (dyadicSobolevEnergy s (𝓕₂ U : Space → ℂ)).toReal := by
  simpa only [weighted_dyadicShellMass_fourierTransform_eq,
    ENNReal.toReal_ofReal (dyadicProjectionEnergyTerm_nonneg s U _)]
    using hasSum_toReal_dyadicSobolevEnergy s (𝓕₂ U : Space → ℂ) h

/-- Finiteness of the Fourier Sobolev energy is equivalent to real summability of the
weighted squared projection norms. -/
theorem fourierSobolevEnergy_lt_top_iff_summable_dyadicProjectionEnergyTerm (s : ℤ) (U : L²) :
    fourierSobolevEnergy s (𝓕₂ U : Space → ℂ) < ⊤ ↔ Summable (dyadicProjectionEnergyTerm s U) := by
  constructor
  · exact fun h => (hasSum_dyadicProjectionEnergyTerm s U h).summable
  · intro h
    apply (fourierSobolevEnergy_lt_top_iff_bounded_dyadicProjectionEnergy s U).2
    exact ⟨_, fun N => h.sum_le_tsum (Finset.range N)
      (fun m _ => dyadicProjectionEnergyTerm_nonneg s U m)⟩

end NLW
