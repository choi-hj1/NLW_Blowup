module

public import NLW.Scalar.LevelGapPrincipalMoments

import all NLW.Scalar.LevelGapReverseAction
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelGapPrincipalMoments
import all NLW.Scalar.LevelLowerTimeJetEnvelopes
import all NLW.Scalar.LevelGapCommonPlateau
import all NLW.Scalar.LevelGapSymbolCurves
import all NLW.Scalar.WeylMetricGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier synthesis of the free principal rows -/

public section

noncomputable section

open Function Filter MeasureTheory Set LineDeriv
open scoped ContDiff FourierTransform LineDeriv Matrix Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Sc" => 𝓢(Space, ℂ)
local notation "ST" => ℝ × Space
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)

/-- The physical cycles momentum, including the factor of the scale
on each derivative. -/
@[expose] def levelGapMomentum (H : ℝ) (i : Fin 3) (ξ : Space) : ℂ :=
  (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ)

private theorem level_gap_momentum_midpoint (H : ℝ) (i : Fin 3) (ξ z : Space) :
    levelGapMomentum H i (ξ - (1 / 2 : ℝ) • z) =
      levelGapMomentum H i ξ - (1 / 2 : ℂ) * levelGapMomentum H i z := by
  simp only [levelGapMomentum, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem level_gap_synthesis_of_schwartz_monomial
    (c u : Sc) (c₀ : ℂ) (is : List (Fin 3)) (H : ℝ) (x ξ : Space)
    (hu : ∀ z, (𝓕 u : Sc) z = (is.map fun i ↦ levelGapMomentum H i (ξ - (1 / 2 : ℝ) • z)).prod *
      (𝓕 c : Sc) z) :
    Integrable (fun z ↦ levelGapMonomialShift c c₀ is H z ξ) Σ ∧
      weylShiftSymbol Σ (levelGapMonomialShift c c₀ is H) (κ • x) ξ =
        u x + c₀ * (is.map fun i ↦ levelGapMomentum H i ξ).prod := by
  let A (z : Space) := levelGapMonomialShift c c₀ is H z ξ
  have hv (z : Space) (hz : z ≠ 0) : A z = (𝓕 u : Sc) z := by
    rw [hu]
    simp only [A, levelGapMonomialShift, levelDifferentialWeylAmplitude, ite_eq_right hz,
      levelGapMomentum, mul_comm]
  have hzero : A 0 = c₀ * (is.map fun i ↦ levelGapMomentum H i ξ).prod := by
    simp only [A, levelGapMonomialShift, levelDifferentialWeylAmplitude, eq_self, ite_true, smul_zero,
      sub_zero, levelGapMomentum]
  have hae : A =ᵐ[volume] (𝓕 u : Sc) := (Measure.ae_ne volume (0 : Space)).mono hv
  have hiv : Integrable A volume := (𝓕 u : Sc).integrable.congr hae.symm
  have hid : Integrable A (Measure.dirac 0) := integrable_dirac eNorm_lt_top
  refine ⟨hiv.add_measure hid, ?_⟩
  have hphase (z : Space) : radianPhase (κ • x) z = shiftPhase z x :=
    commonPlateau_radianPhase x z
  have hpv : Integrable (fun z ↦ shiftPhase z x * A z) volume := by
    have hmeas : AEStronglyMeasurable (fun z : Space ↦ shiftPhase z x) volume :=
      (continuous_shiftPhase.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    refine hiv.bdd_mul (c := 1) hmeas ?_
    exact .of_forall fun z ↦ le_of_eq (norm_shiftPhase z x)
  have hpd : Integrable (fun z ↦ shiftPhase z x * A z) (Measure.dirac 0) :=
    integrable_dirac eNorm_lt_top
  unfold weylShiftSymbol
  simp_rw [hphase]
  rw [integral_add_measure hpv hpd, integral_dirac]
  rw [integral_congr_ae (hae.mono fun z hz ↦ congrArg (fun v ↦ shiftPhase z x * v) hz)]
  rw [integral_shift_phase_fourier_schwartz u x, hzero]
  simp [shiftPhase]

/-- A zeroth differential order synthesizes the compact coefficient
together with its exterior atom. -/
theorem level_gap_monomial_synthesis_zero
    (c : Sc) (c₀ : ℂ) (H : ℝ) (x ξ : Space) :
    Integrable (fun z ↦ levelGapMonomialShift c c₀ [] H z ξ) Σ ∧
      weylShiftSymbol Σ (levelGapMonomialShift c c₀ [] H) (κ • x) ξ = c x + c₀ := by
  have h := level_gap_synthesis_of_schwartz_monomial c c c₀ [] H x ξ
    (fun _ ↦ by simp only [List.map_nil, List.prod_nil, one_mul])
  simpa only [List.map_nil, List.prod_nil, mul_one] using h

/-- The first-order factor at the incoming covector gives the negative
half derivative of the compact coefficient in the midpoint symbol. -/
theorem level_gap_monomial_synthesis_one
    (c : Sc) (c₀ : ℂ) (H : ℝ) (i : Fin 3) (x ξ : Space) :
    Integrable (fun z ↦ levelGapMonomialShift c c₀ [i] H z ξ) Σ ∧
      weylShiftSymbol Σ (levelGapMonomialShift c c₀ [i] H) (κ • x) ξ =
        (c x + c₀) * levelGapMomentum H i ξ - (1 / 2 : ℂ) * levelScaledSpatialMonomial H [i] c x := by
  let P := levelGapMomentum H i ξ
  let u : Sc := P • c - (1 / 2 : ℂ) • levelScaledSpatialMonomial H [i] c
  have hu (z : Space) : (𝓕 u : Sc) z =
      ([i].map fun j ↦ levelGapMomentum H j (ξ - (1 / 2 : ℝ) • z)).prod *
        (𝓕 c : Sc) z := by
    dsimp only [u]
    rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul, FourierTransform.fourier_smul,
      sub_apply, smul_apply, smul_apply]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, level_gap_momentum_midpoint]
    simp only [smul_eq_mul, SchwartzMap.fourier_coe, fourier_levelScaledSpatialMonomial,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, levelGapMomentum, P]
    ring
  obtain ⟨hi, h⟩ := level_gap_synthesis_of_schwartz_monomial c u c₀ [i] H x ξ hu
  refine ⟨hi, h.trans ?_⟩
  simp only [u, sub_apply, smul_apply, smul_eq_mul, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, P]
  ring

/-- The second-order factor has both single-derivative corrections and
the positive quarter mixed derivative. The exterior atom contributes
only to the quadratic term. -/
theorem level_gap_monomial_synthesis_two
    (c : Sc) (c₀ : ℂ) (H : ℝ) (i j : Fin 3) (x ξ : Space) :
    Integrable (fun z ↦ levelGapMonomialShift c c₀ [i, j] H z ξ) Σ ∧
      weylShiftSymbol Σ (levelGapMonomialShift c c₀ [i, j] H) (κ • x) ξ =
        (c x + c₀) * (levelGapMomentum H i ξ * levelGapMomentum H j ξ) -
        (1 / 2 : ℂ) * (levelScaledSpatialMonomial H [i] c x * levelGapMomentum H j ξ +
          levelScaledSpatialMonomial H [j] c x * levelGapMomentum H i ξ) +
        (1 / 4 : ℂ) * levelScaledSpatialMonomial H [i, j] c x := by
  let P := levelGapMomentum H i ξ
  let Q := levelGapMomentum H j ξ
  let di := levelScaledSpatialMonomial H [i] c
  let dj := levelScaledSpatialMonomial H [j] c
  let dij := levelScaledSpatialMonomial H [i, j] c
  let u : Sc := (P * Q) • c - (1 / 2 : ℂ) • (Q • di + P • dj) + (1 / 4 : ℂ) • dij
  have hu (z : Space) : (𝓕 u : Sc) z =
      ([i, j].map fun k ↦ levelGapMomentum H k (ξ - (1 / 2 : ℝ) • z)).prod *
        (𝓕 c : Sc) z := by
    simp only [u, di, dj, dij, FourierTransform.fourier_add, FourierTransform.fourier_sub,
      FourierTransform.fourier_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, SchwartzMap.fourier_coe,
      fourier_levelScaledSpatialMonomial, levelGapMomentum, P, Q, PiLp.sub_apply, PiLp.smul_apply,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  obtain ⟨hi, h⟩ := level_gap_synthesis_of_schwartz_monomial c u c₀ [i, j] H x ξ hu
  refine ⟨hi, h.trans ?_⟩
  simp only [u, di, dj, dij, add_apply, sub_apply, smul_apply, smul_eq_mul, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, P, Q]
  ring

private theorem principal_schwartz_monomial_derivative
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (a c₀ : ℝ) (c : Sc)
    (hc : ∀ y, c y + (c₀ : ℂ) = (f (a, y) : ℂ)) (H : ℝ) (i j : Fin 3) (x : Space) :
    levelScaledSpatialMonomial H [i] c x = (H * physicalLevelSpatialDerivative i f (a, x) : ℂ) ∧
    levelScaledSpatialMonomial H [i, j] c x =
      ((H ^ 2 * physicalLevelSpatialDerivative i (physicalLevelSpatialDerivative j f) (a, x) : ℝ) : ℂ) := by
  let f₀ (z : ST) := f z - c₀
  have hfs : ContDiff ℝ ∞ f₀ := hf.sub contDiff_const
  have he (y : Space) : c y = (f₀ (a, y) : ℂ) := by
    rw [show (f₀ (a, y) : ℂ) = (f (a, y) : ℂ) - (c₀ : ℂ) from Complex.ofReal_sub _ _, ← hc y, add_sub_cancel_right]
  have hd (k : Fin 3) : physicalLevelSpatialDerivative k f₀ = physicalLevelSpatialDerivative k f := by
    funext z
    simp only [physicalLevelSpatialDerivative, f₀, fderiv_sub_const]
  have h₁ := scheduled_spatialDerivative_schwartz hfs a c he i x
  have h₂ := scheduled_secondSpatialDerivative_schwartz hfs a c he i j x
  rw [hd] at h₁ h₂
  constructor
  · simpa only [levelScaledSpatialMonomial, Complex.ofReal_one, one_smul, smul_apply, smul_eq_mul]
      using congrArg (fun z : ℂ ↦ (H : ℂ) * z) h₁
  · have hderiv_scaled (p : Fin 3) (z : ℂ) (v : Sc) :
        ∂_{EuclideanSpace.single p (1 : ℝ)} (z • v) =
          z • (∂_{EuclideanSpace.single p (1 : ℝ)} v) :=
      lineDerivOp_smul (EuclideanSpace.single p (1 : ℝ)) z v
    simpa only [levelScaledSpatialMonomial, Complex.ofReal_one, one_smul, hderiv_scaled,
      smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, pow_two, mul_assoc]
      using congrArg (fun z : ℂ ↦ (H : ℂ) * ((H : ℂ) * z)) h₂

/-- The full physical displacement amplitude, with the lower
differential orders carrying the remaining powers of the scale. -/
@[expose] def levelGapDisplacementSynthesisAmplitude
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b H : ℝ) (z ξ : Space) : ℂ :=
  (∑ i, ∑ j, levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] H z ξ) +
    (∑ i, (H : ℂ) * levelGapMonomialShift (q₁ i) 0 [i] H z ξ) +
    (H : ℂ) ^ 2 * levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] H z ξ

private theorem integrable_principal_phase_mul
    {μ : Measure Space} {a : Space → ℂ} (ha : Integrable a μ) (y : Space) :
    Integrable (fun z ↦ radianPhase (κ • y) z * a z) μ := by
  simp_rw [commonPlateau_radianPhase]
  have hm : AEStronglyMeasurable (fun z : Space ↦ shiftPhase z y) μ :=
    (continuous_shiftPhase.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  exact ha.bdd_mul (c := 1) hm (.of_forall fun z ↦ le_of_eq (norm_shiftPhase z y))

/-- Inverting the physical displacement amplitude gives the exact
scaled Weyl polynomial. The frozen metric and constant transport
potential are retained at shift zero. -/
theorem level_gap_scheduled_displacement_synthesis
    (H : ℝ → ℝ) (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (W : ST → ℝ) (g₀ : Fin 3 → Fin 3 → ℝ) (b a : ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (hq₂ : ∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
      ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ))
    (hq₁ : ∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ))
    (hq₀ : ∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ))
    (x ξ : Space) :
    let A := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
    Integrable (fun z ↦ A z ξ) Σ ∧
      weylShiftSymbol Σ A (κ • x) ξ = levelGapScaledDisplacementPolynomial H B g W b a (x, H a • ξ) := by
  intro A
  let C₂ (i j : Fin 3) (z : ST) := B i z * B j z - g i j z
  let C₁ := levelDisplacementLinear B g b
  let d := physicalLevelSpatialDerivative
  have h₂s (i j : Fin 3) : ContDiff ℝ ∞ (C₂ i j) := ((hB i).mul (hB j)).sub (hg i j)
  have hcs : ContDiff ℝ ∞ (physicalLevelTransportCorrection B b) :=
    ((ContDiff.sum fun i _ ↦ scheduled_spatialDerivative_smooth (hB i) i).div_const 2).add
      contDiff_const
  have h₁s (i : Fin 3) : ContDiff ℝ ∞ (C₁ i) :=
    ((((physicalLevelTimeDerivative_test (hB i)).1.add
      (ContDiff.sum fun j _ ↦ (hB j).mul (scheduled_spatialDerivative_smooth (hB i) j))).add
      ((contDiff_const.mul hcs).mul (hB i))).sub
      (ContDiff.sum fun j _ ↦ scheduled_spatialDerivative_smooth (hg j i) j))
  let A₂ (i j : Fin 3) := levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] (H a)
  let A₁ (i : Fin 3) := levelGapMonomialShift (q₁ i) 0 [i] (H a)
  let A₀ := levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] (H a)
  have h₂ (i j : Fin 3) := level_gap_monomial_synthesis_two
    (q₂ i j) (-(g₀ i j : ℂ)) (H a) i j x ξ
  have h₁ (i : Fin 3) := level_gap_monomial_synthesis_one (q₁ i) 0 (H a) i x ξ
  have h₀ := level_gap_monomial_synthesis_zero q₀ ((b ^ 2 : ℝ) : ℂ) (H a) x ξ
  have hAi : Integrable (fun z ↦ A z ξ) Σ :=
    (((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (h₂ i j).1).add
      (integrable_finsetSum Finset.univ fun i _ ↦ ((h₁ i).1).const_mul (H a : ℂ))).add
      (h₀.1.const_mul ((H a : ℂ) ^ 2)))
  have h₂d (i j : Fin 3) := principal_schwartz_monomial_derivative (h₂s i j) a (-(g₀ i j)) (q₂ i j)
    (fun y ↦ by simpa only [Complex.ofReal_neg, ← sub_eq_add_neg] using hq₂ i j y) (H a) i j x
  have h₂d' (i j : Fin 3) := (principal_schwartz_monomial_derivative (h₂s i j) a (-(g₀ i j)) (q₂ i j)
    (fun y ↦ by simpa only [Complex.ofReal_neg, ← sub_eq_add_neg] using hq₂ i j y) (H a) j i x).1
  have h₁d (i : Fin 3) := (principal_schwartz_monomial_derivative (h₁s i) a 0 (q₁ i)
    (fun y ↦ by simpa only [Complex.ofReal_zero, add_zero] using hq₁ i y) (H a) i i x).1
  let p := radianPhase (κ • x)
  have hfree : weylShiftSymbol Σ A (κ • x) ξ =
      (∑ i, ∑ j, weylShiftSymbol Σ (A₂ i j) (κ • x) ξ) +
        (∑ i, (H a : ℂ) * weylShiftSymbol Σ (A₁ i) (κ • x) ξ) +
          (H a : ℂ) ^ 2 * weylShiftSymbol Σ A₀ (κ • x) ξ := by
    have hs₂ : Integrable (fun z ↦ ∑ i, ∑ j, p z * A₂ i j z ξ) Σ :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_principal_phase_mul (h₂ i j).1 x
    have hs₁ : Integrable (fun z ↦ ∑ i, (H a : ℂ) * (p z * A₁ i z ξ)) Σ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (integrable_principal_phase_mul (h₁ i).1 x).const_mul _
    have hs₀ : Integrable (fun z ↦ (H a : ℂ) ^ 2 * (p z * A₀ z ξ)) Σ :=
      (integrable_principal_phase_mul h₀.1 x).const_mul _
    have he (z : Space) : p z * A z ξ =
        (∑ i, ∑ j, p z * A₂ i j z ξ) +
          (∑ i, (H a : ℂ) * (p z * A₁ i z ξ)) + (H a : ℂ) ^ 2 * (p z * A₀ z ξ) := by
      simp only [A, A₂, A₁, A₀, levelGapDisplacementSynthesisAmplitude, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    let G₂ := fun z ↦ ∑ i, ∑ j, p z * A₂ i j z ξ
    let G₁ := fun z ↦ ∑ i, (H a : ℂ) * (p z * A₁ i z ξ)
    let G₀ := fun z ↦ (H a : ℂ) ^ 2 * (p z * A₀ z ξ)
    have hp₂ (i j : Fin 3) : Integrable (fun z ↦ p z * A₂ i j z ξ) Σ :=
      integrable_principal_phase_mul (h₂ i j).1 x
    have hp₁ (i : Fin 3) : Integrable (fun z ↦ (H a : ℂ) * (p z * A₁ i z ξ)) Σ :=
      (integrable_principal_phase_mul (h₁ i).1 x).const_mul _
    calc
      _ = ∫ z, (G₂ + G₁ + G₀) z ∂Σ := by
        unfold weylShiftSymbol
        exact integral_congr_ae (.of_forall he)
      _ = (∫ z, G₂ z ∂Σ) + (∫ z, G₁ z ∂Σ) + ∫ z, G₀ z ∂Σ := by
        rw [integral_add' (hs₂.add hs₁) hs₀, integral_add' hs₂ hs₁]
      _ = _ := by
        dsimp only [G₂, G₁, G₀]
        unfold weylShiftSymbol
        rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hp₂ i j),
          integral_finsetSum _ (fun i _ ↦ hp₁ i), integral_const_mul]
        simp_rw [integral_finsetSum _ (fun j _ ↦ hp₂ _ j), integral_const_mul]
        rfl
  have hP (i : Fin 3) :
      levelGapMomentum (H a) i ξ = ((κ : ℝ) : ℂ) * ((H a • ξ) i : ℂ) * Complex.I := by
    simp only [levelGapMomentum, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  refine ⟨hAi, hfree.trans ?_⟩
  have he₂ (i j : Fin 3) : weylShiftSymbol Σ (A₂ i j) (κ • x) ξ =
      (C₂ i j (a, x) : ℂ) * (levelGapMomentum (H a) i ξ * levelGapMomentum (H a) j ξ) -
        (1 / 2 : ℂ) * ((H a * d i (C₂ i j) (a, x) : ℂ) * levelGapMomentum (H a) j ξ +
          (H a * d j (C₂ i j) (a, x) : ℂ) * levelGapMomentum (H a) i ξ) +
        (1 / 4 : ℂ) * (H a ^ 2 * d i (d j (C₂ i j)) (a, x) : ℝ) := by
    rw [(h₂ i j).2, (h₂d i j).1, (h₂d i j).2, h₂d' i j, ← sub_eq_add_neg, hq₂]
  have he₁ (i : Fin 3) : (H a : ℂ) * weylShiftSymbol Σ (A₁ i) (κ • x) ξ =
      (H a * C₁ i (a, x) : ℂ) * levelGapMomentum (H a) i ξ -
        (1 / 2 : ℂ) * (H a ^ 2 * d i (C₁ i) (a, x) : ℝ) := by
    rw [(h₁ i).2, h₁d i, hq₁, add_zero]
    push_cast
    ring
  have he₀ : (H a : ℂ) ^ 2 * weylShiftSymbol Σ A₀ (κ • x) ξ =
      (H a ^ 2 * levelDisplacementPotentialRemainder B W b (a, x) : ℂ) +
        (H a ^ 2 * b ^ 2 : ℂ) := by
    rw [h₀.2, hq₀]
    push_cast
    ring
  simp only [he₂, he₁, he₀, hP, levelGapScaledDisplacementPolynomial, C₂, C₁, d]
  ring

/-- The physical drift measure is augmented by its constant transport
term at shift zero. The continuous part is the half-density drift. -/
@[expose] def levelGapDriftSynthesisAmplitude
    (B : Fin 3 → ST → ℝ) (a H b : ℝ) (z ξ : Space) : ℂ :=
  if z = 0 then (H : ℂ) * (b : ℂ) else levelScaledGraphDriftAmplitude B a H z ξ

/-- The physical drift and its constant term synthesize precisely the
normalized first-order polynomial. -/
theorem level_gap_scheduled_drift_synthesis
    (H : ℝ → ℝ) (B : Fin 3 → ST → ℝ) (b a : ℝ)
    (bs : Fin 3 → Sc) (hbs : ∀ i y, bs i y = (B i (a, y) : ℂ)) (x ξ : Space) :
    let A := levelGapDriftSynthesisAmplitude B a (H a) b
    Integrable (fun z ↦ A z ξ) Σ ∧
      weylShiftSymbol Σ A (κ • x) ξ = levelGapScaledDriftPolynomial H B b a (x, H a • ξ) := by
  intro A
  let D (z : Space) := ∑ i : Fin 3, levelGapMomentum (H a) i ξ * (𝓕 (bs i) : Sc) z
  have he (z : Space) : levelScaledGraphDriftAmplitude B a (H a) z ξ = D z := by
    rw [levelScaledGraphDriftAmplitude_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [levelGapMomentum, adjointAngularFrequency_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, SchwartzMap.fourier_coe]
    rw [← funext (hbs i)]
    ring
  have hAe : (fun z ↦ A z ξ) =ᵐ[volume] D :=
    (Measure.ae_ne volume (0 : Space)).mono fun z hz ↦
      (ite_eq_right hz).trans (he z)
  have hD : Integrable D volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((𝓕 (bs i) : Sc).integrable.const_mul _)
  have hA : Integrable (fun z ↦ A z ξ) volume := hD.congr hAe.symm
  have hdir : Integrable (fun z ↦ A z ξ) (Measure.dirac 0) := integrable_dirac eNorm_lt_top
  refine ⟨hA.add_measure hdir, ?_⟩
  unfold weylShiftSymbol
  simp_rw [commonPlateau_radianPhase]
  have huv : Integrable (fun z ↦ shiftPhase z x * A z ξ) volume := by
    simpa only [commonPlateau_radianPhase] using integrable_principal_phase_mul hA x
  have hud : Integrable (fun z ↦ shiftPhase z x * A z ξ) (Measure.dirac 0) := integrable_dirac eNorm_lt_top
  rw [integral_add_measure huv hud, integral_dirac,
    integral_congr_ae (hAe.mono fun z hz ↦ congrArg (fun l ↦ shiftPhase z x * l) hz)]
  have hP (i : Fin 3) :
      levelGapMomentum (H a) i ξ = ((κ : ℝ) : ℂ) * ((H a • ξ) i : ℂ) * Complex.I := by
    simp only [levelGapMomentum, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have he' (z : Space) : shiftPhase z x * D z =
      ∑ i, levelGapMomentum (H a) i ξ * (shiftPhase z x * (𝓕 (bs i) : Sc) z) := by
    unfold D
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hi (i : Fin 3) : Integrable (fun z ↦ shiftPhase z x * (𝓕 (bs i) : Sc) z) volume := by
    simpa only [commonPlateau_radianPhase] using integrable_principal_phase_mul (𝓕 (bs i) : Sc).integrable x
  have hp₀ : shiftPhase 0 x = 1 := by simp [shiftPhase, inner_zero_left]
  simp only [he', A, levelGapDriftSynthesisAmplitude, eq_self, ite_true, hp₀, one_mul]
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).const_mul _)]
  simp_rw [integral_const_mul, integral_shift_phase_fourier_schwartz, hP, hbs]
  unfold levelGapScaledDriftPolynomial
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem level_gap_monomial_shift_scale (c : Sc) (c₀ : ℂ)
    (is : List (Fin 3)) (H : ℝ) (z ξ : Space) :
    levelGapMonomialShift c c₀ is H z ξ =
      (H : ℂ) ^ is.length * levelGapMonomialShift c c₀ is 1 z ξ := by
  have h (l : List (Fin 3)) :
      (l.map (fun i ↦ (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
        ((ξ - (1 / 2 : ℝ) • z) i : ℂ))).prod =
      (H : ℂ) ^ l.length * (l.map (fun i ↦ (2 * (Real.pi : ℂ) * Complex.I) *
        ((ξ - (1 / 2 : ℝ) • z) i : ℂ))).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
      ac_rfl
  simp only [levelGapMonomialShift, levelDifferentialWeylAmplitude, Complex.ofReal_one, one_mul, h]
  ring

/-- Scaling the actual displacement amplitude multiplies its two
differential orders and exterior atom by the common square. -/
theorem level_gap_displacement_synthesis_amplitude_scale
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b H : ℝ) (z ξ : Space) :
    levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b H z ξ =
      (H : ℂ) ^ 2 * levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1 z ξ := by
  unfold levelGapDisplacementSynthesisAmplitude
  have h₂ (i j : Fin 3) :
      levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] H z ξ =
        (H : ℂ) ^ 2 * levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] 1 z ξ :=
    level_gap_monomial_shift_scale (q₂ i j) _ [i, j] H z ξ
  have h₁ (i : Fin 3) :
      (H : ℂ) * levelGapMonomialShift (q₁ i) 0 [i] H z ξ =
        (H : ℂ) ^ 2 * levelGapMonomialShift (q₁ i) 0 [i] 1 z ξ := by
    rw [level_gap_monomial_shift_scale (q₁ i) 0 [i] H z ξ]
    simp only [List.length_cons, List.length_nil, zero_add, pow_one, pow_two, mul_assoc]
  have h₀ : levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] H z ξ =
      levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] 1 z ξ := by
    simp only [levelGapMonomialShift, levelDifferentialWeylAmplitude, List.map_nil, List.prod_nil, mul_one]
  simp only [Complex.ofReal_one, one_pow, one_mul, mul_add, Finset.mul_sum, h₂, h₁, h₀]

/-- The actual drift's Fourier density and atom scale together. -/
theorem level_gap_drift_synthesis_amplitude_scale
    (B : Fin 3 → ST → ℝ) (a H b : ℝ) (z ξ : Space) :
    levelGapDriftSynthesisAmplitude B a H b z ξ =
      (H : ℂ) * levelGapDriftSynthesisAmplitude B a 1 b z ξ := by
  by_cases h : z = 0
  · simp only [levelGapDriftSynthesisAmplitude, ite_eq_left h, Complex.ofReal_one, one_mul]
  · simp only [levelGapDriftSynthesisAmplitude, ite_eq_right h, levelScaledGraphDriftAmplitude,
      Complex.ofReal_one, one_mul]

/-- A positive normalization of a shift measure preserves the
pointwise spatial synthesis, including the zero-shift atom. -/
theorem weyl_shift_symbol_normalize_gap_shift
    (J : Space → ℝ) (hJm : Measurable J) (hJ : ∀ z, 0 < J z)
    (a : Space → Space → ℂ) (x ξ : Space) :
    weylShiftSymbol (Σ.withDensity fun z ↦ ENNReal.ofReal (J z))
      (fun z η ↦ a z η / (J z : ℂ)) x ξ = weylShiftSymbol Σ a x ξ := by
  unfold weylShiftSymbol
  rw [integral_withDensity_eq_integral_toReal_smul hJm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hJ z).le, Complex.real_smul, ← mul_assoc, mul_comm (J z : ℂ),
    mul_assoc, mul_comm (J z : ℂ), div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hJ z).ne')]

private theorem weyl_shift_symbol_gap_const_mul (μ : Measure Space)
    (a : Space → Space → ℂ) (c : ℂ) (x ξ : Space) :
    weylShiftSymbol μ (fun z η ↦ c * a z η) x ξ = c * weylShiftSymbol μ a x ξ := by
  unfold weylShiftSymbol
  simp_rw [mul_left_comm _ c, integral_const_mul]

/-- The actual reconstructed velocity, displacement, and inserted drift
symbols produce the physical principal rows of the common Hill insertion. -/
theorem level_gap_scheduled_principal_rows_eq_physical
    {h δ a lo hi b : ℝ} (hh : 0 < h)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (bs : Fin 3 → Sc) (hbs : ∀ i y, bs i y = (B i (a, y) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (hq₂ : ∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
      ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ))
    (hq₁ : ∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ))
    (hq₀ : ∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) :
    let H := sourceScheduleScale h δ
    let F (p : Space × Space) := 2 * weylShiftSymbol Σ (levelGapDriftSynthesisAmplitude B a 1 b) p.1 p.2
    let G (p : Space × Space) := weylShiftSymbol Σ (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1)
      p.1 p.2
    let D (p : Space × Space) := weylShiftSymbol Σ (levelGapDriftSynthesisAmplitude B a (H a) 0) p.1 p.2
    Differentiable ℝ F → Differentiable ℝ G → ∀ x ξ : Space,
      levelGapPrincipalRowSymbols H g lo hi a F G D (κ • x) ξ =
        levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (x, H a • ξ) := by
  intro H F G D hF hG x ξ
  have hHp : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hx (ν : Space) : H a • ((H a)⁻¹ • ν) = ν := by
    rw [smul_smul, mul_inv_cancel₀ hHp.ne', one_smul]
  have heF : (fun p : Space × Space ↦ (H a : ℂ) * F (κ • p.1, (H a)⁻¹ • p.2)) =
      fun p ↦ 2 * levelGapScaledDriftPolynomial H B b a p := by
    funext p
    let η := (H a)⁻¹ • p.2
    have hb := (level_gap_scheduled_drift_synthesis H B b a bs hbs p.1 η).2
    have hscale : levelGapDriftSynthesisAmplitude B a (H a) b =
        fun z ξ ↦ (H a : ℂ) * levelGapDriftSynthesisAmplitude B a 1 b z ξ := by
      funext z ξ
      exact level_gap_drift_synthesis_amplitude_scale B a (H a) b z ξ
    rw [hscale, weyl_shift_symbol_gap_const_mul, show H a • η = p.2 from hx p.2] at hb
    change (H a : ℂ) * (2 * _) = _
    rw [mul_left_comm (H a : ℂ) (2 : ℂ), hb]
  have heG : (fun p : Space × Space ↦ (H a : ℂ) ^ 2 * G (κ • p.1, (H a)⁻¹ • p.2)) =
      levelGapScaledDisplacementPolynomial H B g W b a := by
    funext p
    let η := (H a)⁻¹ • p.2
    have hb := (level_gap_scheduled_displacement_synthesis H B g W g₀ b a
      hB hg q₂ q₁ q₀ hq₂ hq₁ hq₀ p.1 η).2
    have hscale : levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a) =
        fun z ξ ↦ (H a : ℂ) ^ 2 * levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1 z ξ := by
      funext z ξ
      exact level_gap_displacement_synthesis_amplitude_scale q₂ q₁ q₀ g₀ b (H a) z ξ
    rw [hscale, weyl_shift_symbol_gap_const_mul, show H a • η = p.2 from hx p.2] at hb
    exact hb
  have heD : (fun p : Space × Space ↦ D (κ • p.1, (H a)⁻¹ • p.2)) =
      levelGapScaledDriftPolynomial H B 0 a := by
    funext p
    exact ((level_gap_scheduled_drift_synthesis H B 0 a bs hbs p.1 ((H a)⁻¹ • p.2)).2).trans
      (by rw [hx])
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have he := levelGapPrincipalRowSymbols_eq_scaled hHs hg lo hi a hHp hF hG x ξ (D := D)
  dsimp only at he
  rw [heF, heG, heD] at he
  exact he

/-- The reconstructed unscaled drift and displacement symbols are
smooth in position and covector on each actual graph slice. The
regularity is supplied by the coefficient estimates of the trial. -/
theorem contDiff_scheduled_principal_synthesis_of_jets
    {s₀ a b : ℝ} (ha : s₀ < a)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ i j, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (g i j))
    (hWj : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 1 W)
    (bs : Fin 3 → Sc) (hbs : ∀ i y, bs i y = (B i (a, y) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (hq₂ : ∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
      ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ))
    (hq₁ : ∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ))
    (hq₀ : ∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) :
    let F (p : Space × Space) := 2 * weylShiftSymbol Σ (levelGapDriftSynthesisAmplitude B a 1 b) p.1 p.2
    let G (p : Space × Space) := weylShiftSymbol Σ (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1)
      p.1 p.2
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G := by
  intro F G
  let H : ℝ → ℝ := fun _ ↦ 1
  let D := levelGapScaledDriftPolynomial H B b a
  let K := levelGapScaledDisplacementPolynomial H B g W b a
  let P : Space × Space →L[ℝ] Space × Space :=
    (κ⁻¹ • ContinuousLinearMap.fst ℝ Space Space).prod (ContinuousLinearMap.snd ℝ Space Space)
  have hκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hD := principalJetBound_scheduled_drift_polynomial (H := H) (b := b) (R := 0)
    (n := 0) (r := fun _ ↦ 1) le_rfl (fun _ _ ↦ one_pos) (by decide : (0 : WithTop ℕ) ≤ 3)
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (by simpa only [inv_one] using hBj)
  have hK := principalJetBound_scheduled_displacement_polynomial (H := H) (b := b) (R := 0)
    (n := 0) (N := 0) (r := fun _ ↦ 1) le_rfl (fun _ _ ↦ one_pos) (fun _ _ ↦ le_rfl) (by decide)
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hB hg
    (fun i ↦ by simpa only [inv_one] using jets_lower (hBj i) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 3))
    (fun i ↦ by simpa only [inv_one] using jets_lower (hBt i) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 3))
    (fun i j ↦ by simpa only [inv_one] using jets_lower (hgj i j) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 3))
    (by simpa only [inv_one] using jets_lower hWj (by decide : (0 : WithTop ℕ) + 1 ≤ 1))
  have hd : ContDiff ℝ ∞ D := contDiff_of_principal_jet_stretch (f := D) one_pos (hD.1 ⟨a, ha⟩)
  have hk : ContDiff ℝ ∞ K := contDiff_of_principal_jet_stretch (f := K) one_pos (hK.1 ⟨a, ha⟩)
  have heF : F = fun p ↦ 2 * D (P p) := by
    funext p
    have he := (level_gap_scheduled_drift_synthesis H B b a bs hbs (κ⁻¹ • p.1) p.2).2
    change weylShiftSymbol Σ (levelGapDriftSynthesisAmplitude B a 1 b)
      (κ • (κ⁻¹ • p.1)) p.2 = D (κ⁻¹ • p.1, (1 : ℝ) • p.2) at he
    rw [smul_smul, mul_inv_cancel₀ hκ, one_smul, one_smul] at he
    exact congrArg (fun z : ℂ ↦ 2 * z) he
  have heG : G = K ∘ P := by
    funext p
    have he := (level_gap_scheduled_displacement_synthesis H B g W g₀ b a hB hg
      q₂ q₁ q₀ hq₂ hq₁ hq₀ (κ⁻¹ • p.1) p.2).2
    change weylShiftSymbol Σ (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1)
      (κ • (κ⁻¹ • p.1)) p.2 = K (κ⁻¹ • p.1, (1 : ℝ) • p.2) at he
    rw [smul_smul, mul_inv_cancel₀ hκ, one_smul, one_smul] at he
    exact he
  rw [heF, heG]
  exact ⟨contDiff_const.mul (hd.comp P.contDiff), hk.comp P.contDiff⟩

/-- With an auxiliary zero shift, the normalized insertion moment
is exactly the unnormalized two-factor moment. This includes all
atoms from both physical operators. -/
theorem level_gap_normalized_insertion_moment_eq
    (J A : Space → ℝ) (hJm : Measurable J) (hJ : ∀ z, 0 < J z) (n : ℕ) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    let size (r : (Space × Space) × Space) := ‖r.1.1‖ + ‖r.1.2‖ + ‖r.2‖
    let U (r : (Space × Space) × Space) :=
      ((A r.1.1 / J r.1.1) * ‖r.2‖ + (A r.1.1 / J r.1.1) * ‖r.1.1 + r.1.2‖) / 2
    let f (p : Space × Space) := A p.1 * J p.2 * (‖p.1‖ + ‖p.2‖) / 2 * (‖p.1‖ + ‖p.2‖) ^ n
    (Integrable (fun r ↦ U r * size r ^ n) ((μ.prod (Measure.dirac 0)).prod μ) ↔
      Integrable f (Σ.prod Σ)) ∧
    (∫ r, U r * size r ^ n ∂((μ.prod (Measure.dirac 0)).prod μ)) =
      ∫ p, f p ∂(Σ.prod Σ) := by
  intro μ size U f
  let j₀ (z : Space) := (z, (0 : Space))
  let E (p : Space × Space) := (j₀ p.1, p.2)
  have hj : MeasurableEmbedding j₀ := measurableEmbedding_prod_mk_right _
  have hE : MeasurableEmbedding E := hj.prodMap MeasurableEmbedding.id
  have hm : (μ.prod (Measure.dirac 0)).prod μ = Measure.map E (μ.prod μ) := by
    calc
      _ = (Measure.map j₀ μ).prod (Measure.map id μ) := by rw [Measure.map_id, Measure.prod_dirac]
      _ = _ := Measure.map_prod_map μ μ hj.measurable measurable_id
  let ρ (p : Space × Space) := ENNReal.ofReal (J p.1) * ENNReal.ofReal (J p.2)
  have hρ : Measurable ρ :=
    ((hJm.comp measurable_fst).ennreal_ofReal).mul ((hJm.comp measurable_snd).ennreal_ofReal)
  have hρ' : ∀ᵐ p ∂(Σ.prod Σ), ρ p < ⊤ := .of_forall fun p ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hμ : μ.prod μ = (Σ.prod Σ).withDensity ρ :=
    prod_withDensity hJm.ennreal_ofReal hJm.ennreal_ofReal
  have hpt : (fun p ↦ (ρ p).toReal • (U (E p) * size (E p) ^ n)) = f := by
    funext p
    simp only [ρ, E, j₀, U, size, f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hJ p.1).le,
      ENNReal.toReal_ofReal (hJ p.2).le, norm_zero, add_zero, smul_eq_mul]
    field_simp [(hJ p.1).ne']; ring
  constructor
  · rw [hm, hE.integrable_map_iff, hμ, integrable_withDensity_iff_integrable_smul' hρ hρ']
    change Integrable (fun p ↦ (ρ p).toReal • (U (E p) * size (E p) ^ n)) (Σ.prod Σ) ↔ _
    rw [hpt]
  · rw [hm, hE.integral_map, hμ, integral_withDensity_eq_integral_toReal_smul hρ hρ', hpt]

/-- The inserted principal symbol's zeroth-order operator budget is
also invariant under the same normalization. -/
theorem level_gap_normalized_insertion_zeroth_eq
    (J A : Space → ℝ) (hJm : Measurable J) (hJ : ∀ z, 0 < J z) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    let B (p : Space × Space) := A p.1 / J p.1
    (Integrable B (μ.prod (Measure.dirac 0)) ↔ Integrable A Σ) ∧
      (∫ p, B p ∂(μ.prod (Measure.dirac 0))) = ∫ z, A z ∂Σ := by
  intro μ B
  let E (z : Space) := (z, (0 : Space))
  have he : MeasurableEmbedding E := measurableEmbedding_prod_mk_right _
  have hm : μ.prod (Measure.dirac 0) = Measure.map E μ := Measure.prod_dirac _
  have hv : ∀ᵐ z ∂Σ, ENNReal.ofReal (J z) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hpt : (fun z ↦ (ENNReal.ofReal (J z)).toReal • B (E z)) = A := by
    funext z
    simp only [B, E, ENNReal.toReal_ofReal (hJ z).le, smul_eq_mul, mul_comm (J z)]
    exact div_mul_cancel₀ _ (hJ z).ne'
  constructor
  · rw [hm, he.integrable_map_iff]
    change Integrable (B ∘ E) (Σ.withDensity _) ↔ _
    rw [integrable_withDensity_iff_integrable_smul' hJm.ennreal_ofReal hv]
    change Integrable (fun z ↦ (ENNReal.ofReal (J z)).toReal • B (E z)) Σ ↔ _
    rw [hpt]
  · rw [hm, he.integral_map]
    change (∫ z, B (E z) ∂(Σ.withDensity _)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hJm.ennreal_ofReal hv, hpt]

private theorem integrable_of_gap_fifth_moment
    {A : Space → ℝ} (hA : ∀ z, 0 ≤ A z) (hAm : Measurable A)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ) :
    Integrable A Σ ∧ (∫ z, A z ∂Σ) ≤ ∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ := by
  have hb (z : Space) : A z ≤ A z * (1 + ‖z‖) ^ 5 :=
    le_mul_of_one_le_right (hA z) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hi := hAi.mono' hAm.aestronglyMeasurable (.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (hA z)]
    exact hb z)
  exact ⟨hi, integral_mono hi hAi hb⟩

private theorem level_gap_raw_insertion_zeroth_moment
    {A J : Space → ℝ} (hAm : Measurable A) (hJm : Measurable J)
    (hA : ∀ z, 0 ≤ A z) (hJ : ∀ z, 0 ≤ J z)
    (ha : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ)
    (hj : Integrable (fun z ↦ J z * (1 + ‖z‖) ^ 5) Σ) :
    let U (p : Space × Space) := A p.1 * J p.2 * (‖p.1‖ + ‖p.2‖) / 2
    Integrable U (Σ.prod Σ) ∧ (∫ p, U p ∂(Σ.prod Σ)) ≤
      (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) * (∫ z, J z * (1 + ‖z‖) ^ 5 ∂Σ) := by
  intro U
  let f (z : Space) := A z * (1 + ‖z‖) ^ 5
  let g (z : Space) := J z * (1 + ‖z‖) ^ 5
  have hfg : Integrable (fun p : Space × Space ↦ f p.1 * g p.2) (Σ.prod Σ) := ha.mul_prod hj
  have hUm : Measurable U := (((hAm.comp measurable_fst).mul (hJm.comp measurable_snd)).mul
    (measurable_fst.norm.add measurable_snd.norm)).div_const 2
  have hb (p : Space × Space) : U p ≤ f p.1 * g p.2 := by
    have hz := norm_nonneg p.1
    have hw := norm_nonneg p.2
    have hs : (‖p.1‖ + ‖p.2‖) / 2 ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      nlinarith only [hz, hw, mul_nonneg hz hw]
    have hp : 1 ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hz) (le_add_of_nonneg_right hw)
    calc
      U p = (A p.1 * J p.2) * ((‖p.1‖ + ‖p.2‖) / 2) := by unfold U; ring
      _ ≤ (A p.1 * J p.2) * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ^ 5 :=
        mul_le_mul_of_nonneg_left (hs.trans (le_self_pow₀ hp (by decide : (5 : ℕ) ≠ 0)))
          (mul_nonneg (hA p.1) (hJ p.2))
      _ = f p.1 * g p.2 := by unfold f g; rw [mul_pow]; ring
  have hUi : Integrable U (Σ.prod Σ) := hfg.mono' hUm.aestronglyMeasurable (.of_forall fun p ↦ by
    have ha₀ := hA p.1
    have hj₀ := hJ p.2
    rw [Real.norm_of_nonneg (show 0 ≤ U p by dsimp only [U]; positivity)]
    exact hb p)
  exact ⟨hUi, (integral_mono hUi hfg hb).trans_eq (integral_prod_mul f g)⟩

/-- The order-zero and active-count norms required for the actual
principal insertion are controlled by its unnormalized Fourier
envelopes. The first-order exterior defect has the required scale. -/
theorem level_gap_normalized_principal_insertion_budgets
    (J A : Space → ℝ) (hJm : Measurable J) (hAm : Measurable A)
    (hJ : ∀ z, 0 < J z) (hA : ∀ z, 0 ≤ A z)
    {H ρ L₁ L₂ D₁ D₂ : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) (hρ : 0 < ρ) (n : ℕ)
    (ha : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ)
    (hj : Integrable (fun z ↦ J z * (1 + ‖z‖) ^ 5) Σ)
    (ha' : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ)
    (hj' : Integrable (fun z ↦ J z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ)
    (hLa : (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₁)
    (hLj : (∫ z, J z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₂)
    (hDa : (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₁ * H⁻¹ ^ (2 * n + 25 + 6))
    (hDj : (∫ z, J z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₂ * H⁻¹ ^ (2 * n + 25 + 5)) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    let size (r : (Space × Space) × Space) := ‖r.1.1‖ + ‖r.1.2‖ + ‖r.2‖
    let U (r : (Space × Space) × Space) :=
      ((A r.1.1 / J r.1.1) * ‖r.2‖ + (A r.1.1 / J r.1.1) * ‖r.1.1 + r.1.2‖) / 2
    let P (p : Space × Space) := A p.1 / J p.1
    let σ := (μ.prod (Measure.dirac 0)).prod μ
    let m := 2 * (2 * n + 25)
    Integrable P (μ.prod (Measure.dirac 0)) ∧
      (∫ p, P p ∂(μ.prod (Measure.dirac 0))) ≤ L₁ ∧
      Integrable U σ ∧ (∫ r, U r ∂σ) ≤ L₁ * L₂ ∧
      Integrable (fun r ↦ U r * size r ^ m) σ ∧
      H * ((H / ρ) ^ m * ∫ r, U r * size r ^ m ∂σ) ≤
        (2 : ℝ) ^ m * (D₁ * L₂ + L₁ * D₂) * ρ⁻¹ ^ m * H ^ (2 * n + 20) := by
  intro μ size U P σ m
  obtain ⟨hAi, hAi'⟩ := integrable_of_gap_fifth_moment hA hAm ha
  obtain ⟨hPi, hP⟩ := level_gap_normalized_insertion_zeroth_eq J A hJm hJ
  obtain ⟨hU₀, hUb₀⟩ := level_gap_raw_insertion_zeroth_moment hAm hJm hA
    (fun z ↦ (hJ z).le) ha hj
  have hU₀' := level_gap_normalized_insertion_moment_eq J A hJm hJ 0
  simp only [pow_zero, mul_one] at hU₀'
  have hL₀ : 0 ≤ ∫ z, J z * (1 + ‖z‖) ^ 5 ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (hJ z).le (by positivity)
  have hL₁ : 0 ≤ L₁ := (integral_nonneg fun z ↦ mul_nonneg (hA z) (by positivity)).trans hLa
  have hU₁' := level_gap_normalized_insertion_moment_eq J A hJm hJ m
  obtain ⟨hU₁, hUb₁⟩ := level_gap_principal_hill_defect_moments hAm hJm hA (fun z ↦ (hJ z).le)
    hH (2 * n + 25) ha hj ha' hj' hLa hLj hDa hDj
  refine ⟨hPi.mpr hAi, hP.trans_le (hAi'.trans hLa), hU₀'.1.mpr hU₀,
    (hU₀'.2.trans_le hUb₀).trans (mul_le_mul hLa hLj hL₀ hL₁), hU₁'.1.mpr hU₁, ?_⟩
  exact level_gap_principal_hill_active_exterior_power hH.1 hρ n (hU₁'.2.trans_le hUb₁)

/-- The principal right-insertion operator is obtained from the
unnormalized row and cutoff envelopes. The two operator errors have
their projected and active-count bounds, and the equality acts on the
actual Fourier row. -/
theorem exists_level_gap_principal_insertion_from_envelopes
    {H ρ L₁ L₂ D₁ D₂ : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) (hρ : 0 < ρ) (n : ℕ)
    {G : Set Space} (hG : MeasurableSet G)
    {f q : Space → Space → ℂ}
    (hfM : Measurable (Function.uncurry f)) (hqM : Measurable (Function.uncurry q))
    (J A : Space → ℝ) (hJm : Measurable J) (hAm : Measurable A)
    (hJ : ∀ z, 0 < J z) (hA : ∀ z, 0 ≤ A z)
    (hf : ∀ z ξ, ‖f z ξ‖ ≤ A z) (hq : ∀ z ξ, ‖q z ξ‖ ≤ J z)
    (hfL : ∀ z ξ η, ‖f z ξ - f z η‖ ≤ H * A z * ‖ξ - η‖)
    (hqL : ∀ z ξ η, ‖q z ξ - q z η‖ ≤ H * J z * ‖ξ - η‖)
    (hbuffer : ∀ x ∉ G, ∀ z ξ, ‖ξ - x‖ ≤ ρ / H → f z ξ = 0)
    (hone : ∀ y ξ, weylShiftSymbol Σ f y ξ ≠ 0 → weylShiftSymbol Σ q y ξ = 1)
    (ha : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ)
    (hj : Integrable (fun z ↦ J z * (1 + ‖z‖) ^ 5) Σ)
    (ha' : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ)
    (hj' : Integrable (fun z ↦ J z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ)
    (hLa : (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₁)
    (hLj : (∫ z, J z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₂)
    (hDa : (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₁ * H⁻¹ ^ (2 * n + 25 + 6))
    (hDj : (∫ z, J z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₂ * H⁻¹ ^ (2 * n + 25 + 5)) :
    let RowLp := Lp ℂ 2 (volume : Measure Space)
    let m := 2 * (2 * n + 25)
    ∃ P R E : RowLp →L[ℂ] RowLp, ‖P‖ ≤ L₁ ∧ ‖R‖ ≤ H * (L₁ * L₂) ∧
      ‖E‖ ≤ (2 : ℝ) ^ m * (D₁ * L₂ + L₁ * D₂) * ρ⁻¹ ^ m * H ^ (2 * n + 20) ∧
      ∀ (v : Sc) (u z p : RowLp), u =ᵐ[volume] (v : Space → ℂ) →
        z =ᵐ[volume] weylFourierOp Σ q v → p =ᵐ[volume] G.indicator (⇑u) →
        weylFourierOp Σ f v =ᵐ[volume] (P z - (R p + E u) : RowLp) := by
  intro RowLp m
  let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
  let a (p : Space × Space) (ξ : Space) := f p.1 ξ / (J p.1 : ℂ)
  let χ (z ξ : Space) := q z ξ / (J z : ℂ)
  let M (p : Space × Space) := A p.1 / J p.1
  obtain ⟨hPi, hP, hUi, hU, hUmi, hUm⟩ :=
    level_gap_normalized_principal_insertion_budgets J A hJm hAm hJ hA hH hρ n
      ha hj ha' hj' hLa hLj hDa hDj
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal
    (integrable_of_gap_fifth_moment (fun z ↦ (hJ z).le) hJm hj).1.hasFiniteIntegral
  have hJc (z : Space) : ‖(J z : ℂ)‖ = J z := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hJ z).le]
  have haM : Measurable (Function.uncurry a) := by
    exact (hfM.comp (measurable_fst.fst.prodMk measurable_snd)).div
      (Complex.continuous_ofReal.measurable.comp (hJm.comp measurable_fst.fst))
  have hχM : Measurable (Function.uncurry χ) :=
    hqM.div (Complex.continuous_ofReal.measurable.comp (hJm.comp measurable_fst))
  have hMm : Measurable M := (hAm.comp measurable_fst).div (hJm.comp measurable_fst)
  have hab (p : Space × Space) (ξ : Space) : ‖a p ξ‖ ≤ M p := by
    dsimp only [a, M]
    rw [norm_div, hJc]
    exact div_le_div_of_nonneg_right (hf p.1 ξ) (hJ p.1).le
  have hχb (z ξ : Space) : ‖χ z ξ‖ ≤ 1 := by
    dsimp only [χ]
    rw [norm_div, hJc]
    exact (div_le_one (hJ z)).2 (hq z ξ)
  have haL (p : Space × Space) (ξ η : Space) : ‖a p ξ - a p η‖ ≤ H * M p * ‖ξ - η‖ := by
    dsimp only [a, M]
    rw [← sub_div, norm_div, hJc]
    exact (div_le_div_of_nonneg_right (hfL p.1 ξ η) (hJ p.1).le).trans_eq (by ring)
  have hχL (z ξ η : Space) : ‖χ z ξ - χ z η‖ ≤ H * 1 * ‖ξ - η‖ := by
    dsimp only [χ]
    rw [← sub_div, norm_div, hJc]
    exact (div_le_div_of_nonneg_right (hqL z ξ η) (hJ z).le).trans_eq (by field_simp [(hJ z).ne'])
  have habuf (x : Space) (hx : x ∉ G) (p : Space × Space) (ξ : Space) (hξ : ‖ξ - x‖ ≤ ρ / H) :
      a p ξ = 0 := by simp only [a, hbuffer x hx p.1 ξ hξ, zero_div]
  have hχone (y ξ : Space) (hy : weylPairShiftSymbol μ (Measure.dirac 0) a y ξ ≠ 0) :
      weylShiftSymbol μ χ y ξ = 1 := by
    rw [weyl_shift_symbol_normalize_gap_shift J hJm hJ q]
    apply hone y ξ
    rw [weylPairShiftSymbol_dirac_zero μ (fun z ξ ↦ f z ξ / (J z : ℂ)),
      weyl_shift_symbol_normalize_gap_shift J hJm hJ f] at hy
    exact hy
  have hUi' : Integrable (fun r : (Space × Space) × Space ↦
      1 * (M r.1 * ‖r.2‖ + M r.1 * ‖r.1.1 + r.1.2‖) / 2) ((μ.prod (Measure.dirac 0)).prod μ) :=
    by simpa only [M, one_mul] using hUi
  obtain ⟨P, R, E, hPn, hRn, hEn, hproj, hact⟩ :=
    exists_level_pair_operator_gap_insertion (ν := Measure.dirac 0) (τ := μ) hH.1 hρ hG
      haM hχM hMm hMm hPi hab hχb haL hχL habuf hχone hUi'
  have he := hEn m (by simpa only [M, one_mul] using hUmi)
  refine ⟨P, R, E, hPn.trans hP, ?_, ?_, ?_⟩
  · exact hRn.trans (mul_le_mul_of_nonneg_left (by simpa only [M, one_mul] using hU) hH.1.le)
  · exact he.trans (by simpa only [M, one_mul] using hUm)
  · intro v u z p hu hz hp
    rw [← hproj u p hp]
    have hz' : z =ᵐ[volume] weylFourierOp μ χ v := by
      change z =ᵐ[volume] weylFourierOp μ (fun z ξ ↦ q z ξ / (J z : ℂ)) v
      rw [weyl_fourier_op_normalize_gap_shift J hJm hJ q v]
      exact hz
    have ha := hact v u z hu hz'
    rw [level_gap_pair_action_dirac_zero μ (fun z ξ ↦ f z ξ / (J z : ℂ)),
      weyl_fourier_op_normalize_gap_shift J hJm hJ f] at ha
    exact ha

/-- A strictly positive density for the common Hill insertion is
constructed from its actual envelope. The extra fifth and higher
moments are bounded by the same fixed integrable factor. -/
theorem exists_level_gap_positive_hill_density
    {Q : Space → ℝ} (hQm : Measurable Q) (hQ : ∀ z, 0 ≤ Q z)
    {H L D : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) (m : ℕ)
    (hQ₀ : Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ 5) Σ)
    (hQ₁ : Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ (2 * m + 5)) Σ)
    (hL : (∫ z, Q z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L)
    (hD : (∫ z, Q z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5)) :
    let C := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ) ∂Σ
    ∃ J : Space → ℝ, Measurable J ∧ (∀ z, 0 < J z) ∧ (∀ z, Q z ≤ J z) ∧
      Integrable (fun z ↦ J z * (1 + ‖z‖) ^ 5) Σ ∧
      (∫ z, J z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L + C ∧
      Integrable (fun z ↦ J z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
      (∫ z, J z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ (D + C) * H⁻¹ ^ (m + 5) := by
  intro C
  let d := 2 * m + 5
  let B (z : Space) := japaneseBracket z ^ (-4 : ℤ)
  let γ (z : Space) := B z / (1 + ‖z‖) ^ d
  let J (z : Space) := Q z + γ z
  have hB (z : Space) : 0 < B z := zpow_pos (japaneseBracket_pos _) _
  have hBm : Measurable B := ((lipschitzWith_japaneseBracket (E := Space)).continuous.zpow₀ _
    (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).measurable
  have hBi : Integrable B Σ :=
    integrable_japaneseBracket_neg_four.add_measure (integrable_dirac eNorm_lt_top)
  have hC : 0 ≤ C := integral_nonneg fun z ↦ (hB z).le
  have hγ (z : Space) : 0 < γ z := div_pos (hB z) (pow_pos (by positivity) _)
  have hγm : Measurable γ :=
    hBm.div ((measurable_const.add continuous_norm.measurable).pow_const _)
  have hγmom (k : ℕ) (hk : k ≤ d) :
      Integrable (fun z ↦ γ z * (1 + ‖z‖) ^ k) Σ ∧
        (∫ z, γ z * (1 + ‖z‖) ^ k ∂Σ) ≤ C := by
    have hpt (z : Space) : γ z * (1 + ‖z‖) ^ k ≤ B z := by
      dsimp only [γ]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (pow_pos (by positivity : 0 < 1 + ‖z‖) _)).2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (le_add_of_nonneg_right (norm_nonneg _)) hk) (hB z).le
    have hmeas : Measurable (fun z ↦ γ z * (1 + ‖z‖) ^ k) :=
      hγm.mul ((measurable_const.add continuous_norm.measurable).pow_const _)
    have hi : Integrable (fun z ↦ γ z * (1 + ‖z‖) ^ k) Σ :=
      hBi.mono' hmeas.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hγ z).le (by positivity))]
        exact hpt z)
    exact ⟨hi, integral_mono hi hBi hpt⟩
  obtain ⟨hi₀, hb₀⟩ := hγmom 5 (by dsimp only [d]; omega)
  obtain ⟨hi₁, hb₁⟩ := hγmom d le_rfl
  refine ⟨J, hQm.add hγm, fun z ↦ add_pos_of_nonneg_of_pos (hQ z) (hγ z),
    fun z ↦ le_add_of_nonneg_right (hγ z).le, ?_, ?_, ?_, ?_⟩
  · simpa only [J, add_mul, Pi.add_def] using hQ₀.add hi₀
  · simpa only [J, add_mul, integral_add hQ₀ hi₀] using add_le_add hL hb₀
  · simpa only [J, add_mul, Pi.add_def] using hQ₁.add hi₁
  · have hPow : 1 ≤ H⁻¹ ^ (m + 5) := one_le_pow₀ ((one_le_inv₀ hH.1).2 hH.2)
    have hFinal : D * H⁻¹ ^ (m + 5) + C ≤ (D + C) * H⁻¹ ^ (m + 5) := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hC hPow)
    have hQA : Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ d) Σ := hQ₁
    change (∫ z, (Q z + γ z) * (1 + ‖z‖) ^ d ∂Σ) ≤ _
    simp only [add_mul]
    rw [integral_add hQA hi₁]
    simpa only [add_mul] using (add_le_add hD hb₁).trans hFinal

/-- The selected physical Hill cutoff supplies the right insertion for
both principal rows. The same geometric buffer serves either ordering
of the source rows and every active-count reserve. -/
theorem exists_scheduled_principal_hill_insertion_with_moments
    (N w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (hn : 0 < N (σ i)) (hw : 0 < w (σ i))
    (V : ℝ → ℝ) (S : ℝ → Mat) (θ : ℝ → ℝ)
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ j k, Continuous (g j k))
    (a : ℝ) (hHa : H a ∈ Ioc (0 : ℝ) 1) (x₀ : Space) (F G D : Space × Space → ℂ)
    {c C Cb : ℝ} (hc : 0 < c) (hC : 0 < C) (hCb : 0 < Cb)
    (hEll : ∀ y ν : Space,
      c * ‖ν‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ν j * ν k) ∧
        (∑ j, ∑ k, g j k (a, y) * ν j * ν k) ≤ C * ‖ν‖ ^ 2) :
    let K := fun j ↦ N (σ j) / κ
    let width := fun j ↦ w (σ j) / κ
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let annulus := enlargedAnnularBand (H a) (K i) Cb
    let χ := levelGapCommonCutoff N w σ i V S H θ g a
    let rs := levelGapPrincipalRowSymbols H g lo hi a F G D
    let vel := fun y ξ ↦ (rs (κ • y) ξ).1
    let disp := fun y ξ ↦ (rs (κ • y) ξ).2
    let q := levelGapShiftAmplitude χ (χ x₀)
    0 < 2 * Cb * K i - 1 →
    C * (K i / (2 * Cb)) ^ 2 < lo ^ 2 →
    hi ^ 2 < c * (2 * Cb * K i - 1) ^ 2 →
    (∀ s ∈ ({χ, vel, disp} : Set (Space → Space → ℂ)), ∀ ξ,
      ContDiff ℝ 8 (fun x ↦ s x ξ - s x₀ ξ) ∧ HasCompactSupport (fun x ↦ s x ξ - s x₀ ξ)) →
    ∃ ρ > (0 : ℝ), ∀ (n : ℕ) (isDisp : Bool),
      let row := if isDisp then disp else vel
      let f := levelGapShiftAmplitude row (row x₀)
      Measurable (Function.uncurry f) → Measurable (Function.uncurry q) →
      ∀ (Q A : Space → ℝ), Measurable Q → Measurable A →
      (∀ z, 0 ≤ Q z) → (∀ z, 0 ≤ A z) →
      (∀ z ξ, ‖f z ξ‖ ≤ A z) → (∀ z ξ, ‖q z ξ‖ ≤ Q z) →
      (∀ z ξ η, ‖f z ξ - f z η‖ ≤ H a * A z * ‖ξ - η‖) →
      (∀ z ξ η, ‖q z ξ - q z η‖ ≤ H a * Q z * ‖ξ - η‖) →
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
      Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ 5) Σ →
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ →
      Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ →
      ∀ {L₁ L₂ D₁ D₂ : ℝ},
      (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₁ →
      (∫ z, Q z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₂ →
      (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₁ * (H a)⁻¹ ^ (2 * n + 25 + 6) →
      (∫ z, Q z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₂ * (H a)⁻¹ ^ (2 * n + 25 + 5) →
      let RowLp := Lp ℂ 2 (volume : Measure Space)
      let m := 2 * (2 * n + 25)
      let C₀ := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ) ∂Σ
      ∃ P R E : RowLp →L[ℂ] RowLp, ‖P‖ ≤ L₁ ∧ ‖R‖ ≤ H a * (L₁ * (L₂ + C₀)) ∧
        ‖E‖ ≤ (2 : ℝ) ^ m * (D₁ * (L₂ + C₀) + L₁ * (D₂ + C₀)) * ρ⁻¹ ^ m * H a ^ (2 * n + 20) ∧
        ∀ (v : Sc) (u z p : RowLp), u =ᵐ[volume] (v : Space → ℂ) →
          z =ᵐ[volume] weylFourierOp Σ q v → p =ᵐ[volume] annulus.indicator (⇑u) →
          weylFourierOp Σ f v =ᵐ[volume] (P z - (R p + E u) : RowLp) := by
  intro K width lo hi annulus χ rs vel disp q hout hlo hhi hdata
  have hκ := mul_pos zero_lt_two Real.pi_pos
  have hK : 0 < K i := div_pos hn hκ
  have hwidth : 0 < width i := div_pos hw hκ
  obtain ⟨hl, hll, hhh, _, _⟩ := levelTransition_bounds hK hwidth
  have hlg : 0 ≤ lo := (half_pos hK).le.trans hl.le
  have hhg : lo < hi := hll.trans hhh
  obtain ⟨ρ, hρ, hbuffer⟩ := exists_level_gap_uniform_principal_row_buffer
    hc hC hlg hhg hK hCb hout hlo hhi
  refine ⟨ρ, hρ, ?_⟩
  intro n isDisp row f hfM hqM Q A hQm hAm hQ hA hf hq hfL hqL ha hq₀ ha' hq₂ L₁ L₂ D₁ D₂ hLa hLq hDa hDq
  obtain ⟨J, hJm, hJ, hQJ, hj, hLj, hj', hDj⟩ :=
    exists_level_gap_positive_hill_density hQm hQ hHa (2 * n + 25) hq₀ hq₂ hLq hDq
  have hbq (z ξ : Space) : ‖q z ξ‖ ≤ J z := (hq z ξ).trans (hQJ z)
  have hbqL (z ξ η : Space) : ‖q z ξ - q z η‖ ≤ H a * J z * ‖ξ - η‖ :=
    (hqL z ξ η).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hQJ z) hHa.1.le) (norm_nonneg _))
  have hsep (x : Space) (hx : x ∉ annulus) (z ξ : Space) (hξ : ‖ξ - x‖ ≤ ρ / H a) : f z ξ = 0 := by
    obtain ⟨hv, hd⟩ := hbuffer hH hg a hHa.1 hHa.2 hEll x₀ F G D J x hx (z, 0) ξ hξ
    have hz : (J z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hJ z).ne'
    cases isDisp
    · exact (div_eq_zero_iff.mp hv).resolve_right hz
    · exact (div_eq_zero_iff.mp hd).resolve_right hz
  have hg₀ (y ξ : Space) : 0 ≤ levelMetricSq (levelScheduleMetric g a y) (H a • ξ) := by
    rw [levelScheduleMetric_sq]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hEll y (H a • ξ)).1
  have hone (Y ξ : Space) (hY : weylShiftSymbol Σ f Y ξ ≠ 0) : weylShiftSymbol Σ q Y ξ = 1 := by
    obtain ⟨_, hv, hd⟩ := levelGapPrincipalRows_pair_symbol_insertion N w σ i hn hw V S θ
      hH hg a x₀ F G D hg₀ hJm hJ hdata Y ξ
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    rw [← weyl_shift_symbol_normalize_gap_shift J hJm hJ q]
    have he : weylPairShiftSymbol μ (Measure.dirac 0) (fun p ξ ↦ f p.1 ξ / (J p.1 : ℂ)) Y ξ ≠ 0 := by
      rw [weylPairShiftSymbol_dirac_zero μ (fun z ξ ↦ f z ξ / (J z : ℂ)),
        weyl_shift_symbol_normalize_gap_shift J hJm hJ f]
      exact hY
    cases isDisp
    · exact hv he
    · exact hd he
  exact exists_level_gap_principal_insertion_from_envelopes hHa hρ n
    (measurableSet_enlargedAnnularBand (H a) (K i) Cb)
    hfM hqM J A hJm hAm hJ hA hf hbq hfL hbqL hsep hone ha hj ha' hj' hLa hLj hDa hDj

end NLW
