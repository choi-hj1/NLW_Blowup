module

public import NLW.Angular.LayerModel
public import NLW.Angular.LayerMeanAtZero
public import NLW.Angular.LayerPrescribed

/-! # Normalized departure-layer coefficients

The mean correction vanishes at radius zero, and each positive-order
potential is the primitive from the left endpoint. The temporal inverse
fixes the centered part of the next velocity coefficient.
-/

public section

open scoped ContDiff

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ} {Γ : ℝ × ℝ → ℝ}

/-- Evaluate every Fourier coefficient on the radial slice `r` of the slow domain. -/
@[expose] def layerProfileCoefficientTrace (r : ℝ) (hr : a ≤ r) (f : SlowProfile a)
    (y : ℝ × ℝ) (q : WaveLattice) : ℂ :=
  f ⟨(r, y), ⟨hr, Set.mem_univ _⟩⟩ q

/-- The concrete solvers for the formal departure layer, with coefficient traces
at radius zero for the mean and at the left endpoint for the potential. -/
@[expose] def layerProfilePrescribedSolvers (hΓ : ContDiff ℝ ∞ Γ)
    (hpos : ∀ y, 0 < Γ y) (ha : a ≤ 0) {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (cTime c₁ c₂ zFull speedCorrection : SlowProfile a)
    (radialTaylor zerothTaylor : ℕ → SlowProfile a) :
    LayerPrescribedSolvers
      (layerProfileFormalMeanRules hΓ P Λ cTime c₁ c₂ zFull speedCorrection
        radialTaylor zerothTaylor)
      (layerProfileU₀ a Γ hΓ hpos)
      (layerProfileCoefficientTrace 0 ha) (layerProfileCoefficientTrace a le_rfl) where
  solveMean f := ⟨layerProfileLinearInverseAtZero hΓ hpos ha f, by
    have hmean := angularMean_layerProfileLinearInverseAtZero_of_angularMean_eq hΓ hpos ha
      (angularMean_eq_self_of_mem_layerConstantAlgebra f.property)
    exact hmean ▸ angularMean_mem_layerConstantAlgebra _⟩
  solveFast := fastTemporalInverse P
  solveRadial := layerRadialPrimitive
  mean_eq f := by
    change (layerProfileGamma a Γ hΓ + layerProfileU₀ a Γ hΓ hpos) *
        kappaDerivation a (layerProfileLinearInverseAtZero hΓ hpos ha f) +
      (kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) - 1) *
        layerProfileLinearInverseAtZero hΓ hpos ha f = f
    rw [← layerProfileLinearOperator_eq]
    exact layerProfileLinearOperator_layerProfileLinearInverseAtZero hΓ hpos ha f
  fast_eq f hf := fastTemporalDerivation_fastTemporalInverse_of_angularMean_eq_zero hP f hf
  mean_solveFast f := angularMean_fastTemporalInverse P f
  radial_eq f := kappaDerivation_layerRadialPrimitive f
  meanTrace_solveMean f := by
    funext y q
    change layerProfileLinearInverseAtZero hΓ hpos ha f (layerZeroPoint ha y) q = 0
    rw [layerProfileLinearInverseAtZero_zero, RapidSeries.zero_apply]
  potentialTrace_solveRadial f := by
    funext y q
    change layerRadialPrimitive f ⟨(a, y), ⟨le_rfl, Set.mem_univ _⟩⟩ q = 0
    rw [layerRadialPrimitive_apply_boundary, RapidSeries.zero_apply]

/-- At every finite residual degree, the concrete normalized recursion solves
both coefficient equations. The first centered velocity comes from fast inversion.
Each positive order uses the zero-trace mean inverse, the left-endpoint potential
primitive, and fast inversion for the next centered velocity. -/
theorem exists_finite_layer_profile_expansion_normalized (hΓ : ContDiff ℝ ∞ Γ)
    (hpos : ∀ y, 0 < Γ y) (ha : a ≤ 0) {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (cTime c₁ c₂ zFull speedCorrection : SlowProfile a)
    (radialTaylor zerothTaylor : ℕ → SlowProfile a) (N : ℕ) :
    let L := layerProfileFormalData hΓ P Λ cTime c₁ c₂ zFull speedCorrection
      radialTaylor zerothTaylor
    let half := algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ)
    ∃ u h : ℕ → SlowProfile a,
      u 0 = layerProfileU₀ a Γ hΓ hpos ∧ h 0 = layerProfileH₀ a Γ hΓ hpos ∧
      fastTemporalDerivation P (u 0) = 0 ∧
      fastTemporalDerivation P (u 1) = -(2 * L.z * u 0) ∧
      u 1 - angularMean (u 1) = fastTemporalInverse P (-(2 * L.z * u 0)) ∧
      angularMean (u (N + 1)) = 0 ∧
      (∀ j ≤ N,
        L.residualCoeff u h j = 0 ∧
        kappaDerivation a (h j) = L.potentialRhsCoeff u j) ∧
      (∀ j, 0 < j → j ≤ N →
        let b := angularMean (u j)
        let F := L.knownCoeff u h j (u j - b)
        b = layerProfileLinearInverseAtZero hΓ hpos ha (-angularMean F) ∧
        h j = layerRadialPrimitive (L.potentialRhsCoeff u j) ∧
        u (j + 1) - angularMean (u (j + 1)) =
          fastTemporalInverse P (-(F - angularMean F) - 2 * L.z * b +
            half * L.angularSquare (h j)) ∧
        (∀ y q, layerProfileCoefficientTrace 0 ha b y q = 0) ∧
        (∀ y q, layerProfileCoefficientTrace a le_rfl (h j) y q = 0)) ∧
      (∀ j > N + 1, u j = 0) ∧ (∀ j > N, h j = 0) := by
  intro L half
  let M := layerProfileFormalMeanRules hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor
  let S := layerProfilePrescribedSolvers hΓ hpos ha hP Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor
  have hconstant {f : SlowProfile a} (hf : angularMean f = f) :
      f ∈ layerConstantAlgebra a := hf ▸ angularMean_mem_layerConstantAlgebra f
  have hgamma : L.gamma ∈ layerConstantAlgebra a :=
    hconstant (angularMean_layerProfileGamma hΓ)
  have hu₀ : layerProfileU₀ a Γ hΓ hpos ∈ layerConstantAlgebra a :=
    hconstant (angularMean_layerProfileU₀ hΓ hpos)
  obtain ⟨u, h, hu, hh, hfast, hfirst, hmean, hcoeff, hpres, hutail, hhtail⟩ :=
    M.exists_finite_layer_expansion_prescribed S hgamma hu₀ (layerProfile_leading hΓ hpos)
      (layerProfile_angularSquare_H₀ hΓ hpos P Λ) (kappaDerivation_layerProfileH₀ hΓ hpos) N
  refine ⟨u, h, hu, hh, hfast, ?_, ?_, hmean, hcoeff, ?_, hutail, hhtail⟩
  · have hzero := (hcoeff 0 (Nat.zero_le N)).1
    have hlead : (L.gamma + u 0) * L.radial (u 0) = u 0 := by
      rw [hu]
      exact layerProfile_leading hΓ hpos
    have hangle : L.angularSquare (h 0) = 0 := by
      rw [hh]
      exact layerProfile_angularSquare_H₀ hΓ hpos P Λ
    rw [L.residualCoeff_zero_eq u h hlead (M.angular_const (hu.symm ▸ hu₀)) hangle] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  · rw [hu]
    exact hfirst
  · intro j hj hle
    obtain ⟨⟨hb, hp, hn⟩, hmTrace, hpTrace⟩ := hpres j hj hle
    exact ⟨hb, hp, hn, fun y q ↦ congrFun (congrFun hmTrace y) q,
      fun y q ↦ congrFun (congrFun hpTrace y) q⟩

end

end NLW
