module

public import NLW.Angular.SlowProfileAlgebra
public import NLW.Angular.SeriesDerivation

/-! # Spectral operators on slow profiles

Polynomially bounded symbols act on each rapid Fourier slice. Additive symbols
give convolution derivations, and fixed symbols commute with slow within-jets.
-/

public section

open scoped ContDiff

namespace NLW.SlowProfile

noncomputable section

variable {a : ℝ} {C : ℝ} {k : ℕ}

/-- A fixed polynomially bounded symbol defines a rational-linear operator on slow profiles. -/
@[expose] def multiplierLinearMap (m : WaveLattice → ℂ)
    (hm : ∀ q, ‖m q‖ ≤ C * latticeWeight q ^ k) : SlowProfile a →ₗ[ℚ] SlowProfile a where
  toFun u := ofProfile (fun z q ↦ m q * u.representative z q)
    (u.locallyRapid_representative.mul_multiplier hm)
  map_add' u w := ext fun z q ↦ by
    simp only [ofProfile_apply, representative_apply, add_apply, mul_add]
  map_smul' r u := ext fun z q ↦ by
    simp only [RingHom.id_apply, ofProfile_apply, representative_apply, rat_smul_apply,
      mul_left_comm]

/-- The multiplier acts by scalar multiplication on each coefficient. -/
@[simp] theorem multiplierLinearMap_apply (m : WaveLattice → ℂ)
    (hm : ∀ q, ‖m q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    multiplierLinearMap m hm u z q = m q * u z q :=
  congrArg (m q * ·) (u.representative_apply z q)

/-- Evaluating the lifted multiplier gives the multiplier on that rapid slice. -/
theorem eval_multiplierLinearMap (m : WaveLattice → ℂ)
    (hm : ∀ q, ‖m q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a) (z : profileDomain a) :
    eval z (multiplierLinearMap m hm u) = RapidSeries.multiplierLinearMap m hm (eval z u) :=
  RapidSeries.ext fun q ↦ by
    simp only [eval_apply, multiplierLinearMap_apply, RapidSeries.multiplierLinearMap_apply]

/-- An additive polynomially bounded symbol lifts the rapid convolution derivation to profiles. -/
@[expose] def multiplierDerivation (φ : WaveLattice →+ ℂ)
    (hφ : ∀ q, ‖φ q‖ ≤ C * latticeWeight q ^ k) :
    Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  Derivation.mk' (multiplierLinearMap φ hφ) fun u w ↦ ext fun z q ↦ by
    change eval z (multiplierLinearMap φ hφ (u * w)) q =
      eval z (u * multiplierLinearMap φ hφ w + w * multiplierLinearMap φ hφ u) q
    simp only [map_add, map_mul, eval_multiplierLinearMap]
    exact congrArg (fun g : RapidSeries ↦ g q)
      ((RapidSeries.multiplierDerivation φ hφ).leibniz (eval z u) (eval z w))

/-- The derivation multiplies each Fourier coefficient by its additive symbol. -/
@[simp] theorem multiplierDerivation_apply (φ : WaveLattice →+ ℂ)
    (hφ : ∀ q, ‖φ q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    multiplierDerivation φ hφ u z q = φ q * u z q :=
  multiplierLinearMap_apply φ hφ u z q

/-- Evaluating the lifted derivation gives the rapid-series derivation of that slice. -/
theorem eval_multiplierDerivation (φ : WaveLattice →+ ℂ)
    (hφ : ∀ q, ‖φ q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a) (z : profileDomain a) :
    eval z (multiplierDerivation φ hφ u) = RapidSeries.multiplierDerivation φ hφ (eval z u) :=
  RapidSeries.ext fun q ↦ by
    simp only [eval_apply, multiplierDerivation_apply, RapidSeries.multiplierDerivation_apply]

/-- Every slow within-jet of a multiplied coefficient is the same multiplier of the
original within-jet. -/
theorem iteratedFDerivWithin_multiplierLinearMap (m : WaveLattice → ℂ)
    (hm : ∀ q, ‖m q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a)
    (n : ℕ) (z : profileDomain a) (q : WaveLattice) :
    iteratedFDerivWithin ℝ n (fun y ↦ (multiplierLinearMap m hm u).representative y q)
        (profileDomain a) z =
      m q • iteratedFDerivWithin ℝ n (fun y ↦ u.representative y q) (profileDomain a) z := by
  rw [(multiplierLinearMap m hm u).iteratedFDerivWithin_representative_eq
    (fun y r ↦ m r * u.representative y r)
    (fun y r ↦ by rw [multiplierLinearMap_apply, representative_apply]) n z q]
  change iteratedFDerivWithin ℝ n (m q • fun y ↦ u.representative y q) (profileDomain a) z = _
  exact iteratedFDerivWithin_const_smul_apply
    ((u.locallyRapid_representative.contDiffOn q).contDiffWithinAt z.property |>.of_le (by simp))
    (uniqueDiffOn_profile_domain a) z.property

/-- A fixed mode multiplier commutes with every slow directional derivation on the closed domain. -/
theorem directionalDerivation_multiplierLinearMap (v : ProfilePoint) (m : WaveLattice → ℂ)
    (hm : ∀ q, ‖m q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a) :
    directionalDerivation v (multiplierLinearMap m hm u) =
      multiplierLinearMap m hm (directionalDerivation v u) := by
  apply ext
  intro z q
  rw [directionalDerivation_apply_of_eq v (multiplierLinearMap m hm u)
    (fun y r ↦ m r * u.representative y r)
    (fun y r ↦ by rw [multiplierLinearMap_apply, representative_apply]),
    multiplierLinearMap_apply, directionalDerivation_apply]
  change fderivWithin ℝ (m q • fun y ↦ u.representative y q) (profileDomain a) z v = _
  rw [fderivWithin_const_smul (uniqueDiffOn_profile_domain a z z.property)
    ((u.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) z z.property)]
  rfl

/-- An additive multiplier derivation commutes with every slow directional derivation. -/
theorem directionalDerivation_multiplierDerivation (v : ProfilePoint) (φ : WaveLattice →+ ℂ)
    (hφ : ∀ q, ‖φ q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a) :
    directionalDerivation v (multiplierDerivation φ hφ u) =
      multiplierDerivation φ hφ (directionalDerivation v u) :=
  directionalDerivation_multiplierLinearMap v φ hφ u

/-- An additive multiplier has zero output at the joint zero coefficient. -/
@[simp] theorem multiplierDerivation_apply_zero (φ : WaveLattice →+ ℂ)
    (hφ : ∀ q, ‖φ q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a) (z : profileDomain a) :
    multiplierDerivation φ hφ u z 0 = 0 := by
  rw [multiplierDerivation_apply, map_zero, zero_mul]

/-- An additive multiplier annihilates a profile supported at the joint zero mode. -/
theorem multiplierDerivation_eq_zero_of_support (φ : WaveLattice →+ ℂ)
    (hφ : ∀ q, ‖φ q‖ ≤ C * latticeWeight q ^ k) (u : SlowProfile a)
    (hu : ∀ z : profileDomain a, ∀ q ≠ 0, u z q = 0) :
    multiplierDerivation φ hφ u = 0 := by
  apply ext
  intro z q
  rw [zero_apply]
  by_cases hq : q = 0
  · rw [hq, multiplierDerivation_apply_zero]
  · rw [multiplierDerivation_apply, hu z q hq, mul_zero]

/-- An additive multiplier annihilates every smooth slow zero mode. -/
@[simp] theorem multiplierDerivation_zeroMode (φ : WaveLattice →+ ℂ)
    (hφ : ∀ q, ‖φ q‖ ≤ C * latticeWeight q ^ k) (h : ProfilePoint → ℂ)
    (hh : ContDiffOn ℝ ∞ h (profileDomain a)) :
    multiplierDerivation φ hφ (zeroMode h hh) = 0 :=
  multiplierDerivation_eq_zero_of_support φ hφ _ fun z q hq ↦ by
    simp only [zeroMode_apply, latticeDelta, ite_eq_right hq, mul_zero]

/-- Differentiation in an angular and axial direction of the fast character variables. -/
@[expose] def fastDirectionalDerivation (d : ℕ) (u : ℝ × ℝ) (v : ℝ) :
    Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  multiplierDerivation (RapidSeries.directionalSymbol d u v)
    (C := |u.1| + |u.2| + |v / (d : ℝ)|) (k := 1) fun q ↦ by
      simpa only [RapidSeries.directionalSymbol_apply, pow_one] using
        norm_lattice_char_derivative_multiplier_le d u v q

/-- Evaluating a fast derivative gives the corresponding rapid-series derivative. -/
theorem eval_fastDirectionalDerivation (d : ℕ) (u : ℝ × ℝ) (v : ℝ)
    (f : SlowProfile a) (z : profileDomain a) :
    eval z (fastDirectionalDerivation d u v f) =
      RapidSeries.directionalDerivation d u v (eval z f) :=
  eval_multiplierDerivation _ _ f z

/-- The fast directional derivative acts on each coefficient by the character symbol. -/
@[simp] theorem fastDirectionalDerivation_apply (d : ℕ) (u : ℝ × ℝ) (v : ℝ)
    (f : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    fastDirectionalDerivation d u v f z q = latticeCharDerivativeMultiplier d u v q * f z q :=
  congrArg (fun g : RapidSeries ↦ g q) (eval_fastDirectionalDerivation d u v f z)

/-- Fast axial differentiation with symbol −is. -/
@[expose] def fastAxialDerivation (d : ℕ) : Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  fastDirectionalDerivation d 0 1

/-- Fast temporal differentiation with symbol inₘ. -/
@[expose] def fastTemporalDerivation (P : ℕ) : Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  fastDirectionalDerivation 0 (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0

/-- First fast spatial differentiation with symbol i times the first spatial frequency. -/
@[expose] def fastSpatialDerivation₁ (P Λ : ℕ) : Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  fastDirectionalDerivation 0 ((Λ : ℝ) / (P : ℝ), 0) 0

/-- Second fast spatial differentiation with symbol i times the second spatial frequency. -/
@[expose] def fastSpatialDerivation₂ (P Λ : ℕ) : Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  fastDirectionalDerivation 0 (0, (Λ : ℝ) / (P : ℝ)) 0

/-- The axial derivative multiplies each coefficient by minus its axial frequency times i. -/
@[simp] theorem fastAxialDerivation_apply (d : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    fastAxialDerivation d f z q =
      (Complex.I * (-((quadValue q.2 / (d : ℝ) : ℝ) : ℂ))) * f z q :=
  (congrArg (fun g : RapidSeries ↦ g q) (eval_fastDirectionalDerivation d 0 1 f z)).trans
    (RapidSeries.radialDerivation_apply d (f z) q)

/-- The temporal derivative multiplies each coefficient by its temporal frequency times i. -/
@[simp] theorem fastTemporalDerivation_apply (P : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    fastTemporalDerivation P f z q =
      (Complex.I * ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ)) * f z q :=
  (congrArg (fun g : RapidSeries ↦ g q)
    (eval_fastDirectionalDerivation 0 (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0 f z)).trans
    (RapidSeries.temporalDerivation_apply P (f z) q)

/-- The first fast spatial derivative multiplies by the first spatial frequency times i. -/
@[simp] theorem fastSpatialDerivation₁_apply (P Λ : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    fastSpatialDerivation₁ P Λ f z q =
      (Complex.I * (((Λ : ℝ) * (q.1.1 : ℝ) / (P : ℝ) : ℝ) : ℂ)) * f z q :=
  (congrArg (fun g : RapidSeries ↦ g q)
    (eval_fastDirectionalDerivation 0 ((Λ : ℝ) / (P : ℝ), 0) 0 f z)).trans
    (RapidSeries.angularDerivation₁_apply P Λ (f z) q)

/-- The second fast spatial derivative multiplies by the second spatial frequency times i. -/
@[simp] theorem fastSpatialDerivation₂_apply (P Λ : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    fastSpatialDerivation₂ P Λ f z q =
      (Complex.I * (((Λ : ℝ) * (q.1.2 : ℝ) / (P : ℝ) : ℝ) : ℂ)) * f z q :=
  (congrArg (fun g : RapidSeries ↦ g q)
    (eval_fastDirectionalDerivation 0 (0, (Λ : ℝ) / (P : ℝ)) 0 f z)).trans
    (RapidSeries.angularDerivation₂_apply P Λ (f z) q)

/-- Slow within-differentiation commutes with every fast directional derivation. -/
theorem directionalDerivation_fastDirectionalDerivation (w : ProfilePoint) (d : ℕ)
    (u : ℝ × ℝ) (v : ℝ) (f : SlowProfile a) :
    directionalDerivation w (fastDirectionalDerivation d u v f) =
      fastDirectionalDerivation d u v (directionalDerivation w f) :=
  directionalDerivation_multiplierDerivation w _ _ f

/-- Every fast directional derivative annihilates profiles carried by a smooth joint zero mode. -/
@[simp] theorem fastDirectionalDerivation_zeroMode (d : ℕ) (u : ℝ × ℝ) (v : ℝ)
    (h : ProfilePoint → ℂ) (hh : ContDiffOn ℝ ∞ h (profileDomain a)) :
    fastDirectionalDerivation d u v (zeroMode h hh) = 0 :=
  multiplierDerivation_zeroMode _ _ h hh

/-- Axial differentiation vanishes on all modes with zero axial label. -/
theorem fastAxialDerivation_apply_of_axial_eq_zero (d : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) (hq : q.2 = 0) :
    fastAxialDerivation d f z q = 0 := by
  simp only [fastAxialDerivation_apply, hq, quadValue, Prod.fst_zero,
    Prod.snd_zero, Int.cast_zero, zero_mul, add_zero, zero_div, Complex.ofReal_zero,
    neg_zero, mul_zero]

/-- Temporal differentiation vanishes on all modes with zero angular label. -/
theorem fastTemporalDerivation_apply_of_angular_eq_zero (P : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) (hq : q.1 = 0) :
    fastTemporalDerivation P f z q = 0 := by
  simp only [fastTemporalDerivation_apply, hq, quadValue, Prod.fst_zero,
    Prod.snd_zero, Int.cast_zero, zero_mul, add_zero, zero_div, Complex.ofReal_zero, mul_zero]

/-- The first fast spatial derivative vanishes at zero first angular coordinate. -/
theorem fastSpatialDerivation₁_apply_of_fst_eq_zero (P Λ : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) (hq : q.1.1 = 0) :
    fastSpatialDerivation₁ P Λ f z q = 0 := by
  simp only [fastSpatialDerivation₁_apply, hq, Int.cast_zero, mul_zero, zero_div,
    Complex.ofReal_zero, zero_mul]

/-- The second fast spatial derivative vanishes at zero second angular coordinate. -/
theorem fastSpatialDerivation₂_apply_of_snd_eq_zero (P Λ : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) (hq : q.1.2 = 0) :
    fastSpatialDerivation₂ P Λ f z q = 0 := by
  simp only [fastSpatialDerivation₂_apply, hq, Int.cast_zero, mul_zero, zero_div,
    Complex.ofReal_zero, zero_mul]

/-- Reconstructing a fast derivative gives the derivative of the reconstruction in that direction. -/
theorem reconstruct_fastDirectionalDerivation (d : ℕ) (u : ℝ × ℝ) (v : ℝ)
    (f : SlowProfile a) (z : profileDomain a) :
    latticeReconstruct d (fastDirectionalDerivation d u v f z) =
      latticeDirectionalDeriv u v (latticeReconstruct d (f z)) := by
  change latticeReconstruct d (eval z (fastDirectionalDerivation d u v f)) = _
  rw [eval_fastDirectionalDerivation]
  exact RapidSeries.reconstruct_directionalDerivation d u v (eval z f)

/-- A fast direction with zero axial component differentiates the reconstruction at any axial scale. -/
theorem reconstruct_fastDirectionalDerivation_angular (d : ℕ) (u : ℝ × ℝ)
    (f : SlowProfile a) (z : profileDomain a) :
    latticeReconstruct d (fastDirectionalDerivation 0 u 0 f z) =
      latticeDirectionalDeriv u 0 (latticeReconstruct d (f z)) := by
  have h : fastDirectionalDerivation 0 u 0 f z = fastDirectionalDerivation d u 0 f z :=
    RapidSeries.ext fun q ↦ by
      simp only [fastDirectionalDerivation_apply, latticeCharDerivativeMultiplier,
        mul_zero, sub_zero]
  rw [h, reconstruct_fastDirectionalDerivation]

/-- Reconstructing the axial derivative differentiates the reconstruction in the axial variable. -/
theorem reconstruct_fastAxialDerivation (d : ℕ) (f : SlowProfile a) (z : profileDomain a) :
    latticeReconstruct d (fastAxialDerivation d f z) =
      latticeDirectionalDeriv 0 1 (latticeReconstruct d (f z)) :=
  reconstruct_fastDirectionalDerivation d 0 1 f z

/-- Reconstructing the temporal derivative differentiates along the temporal angular direction. -/
theorem reconstruct_fastTemporalDerivation (P d : ℕ) (f : SlowProfile a)
    (z : profileDomain a) :
    latticeReconstruct d (fastTemporalDerivation P f z) =
      latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
        (latticeReconstruct d (f z)) :=
  reconstruct_fastDirectionalDerivation_angular d _ f z

/-- Reconstructing the first fast spatial derivative gives the scaled first angular derivative. -/
theorem reconstruct_fastSpatialDerivation₁ (P d Λ : ℕ) (f : SlowProfile a)
    (z : profileDomain a) :
    latticeReconstruct d (fastSpatialDerivation₁ P Λ f z) =
      latticeDirectionalDeriv ((Λ : ℝ) / (P : ℝ), 0) 0 (latticeReconstruct d (f z)) :=
  reconstruct_fastDirectionalDerivation_angular d _ f z

/-- Reconstructing the second fast spatial derivative gives the scaled second angular derivative. -/
theorem reconstruct_fastSpatialDerivation₂ (P d Λ : ℕ) (f : SlowProfile a)
    (z : profileDomain a) :
    latticeReconstruct d (fastSpatialDerivation₂ P Λ f z) =
      latticeDirectionalDeriv (0, (Λ : ℝ) / (P : ℝ)) 0 (latticeReconstruct d (f z)) :=
  reconstruct_fastDirectionalDerivation_angular d _ f z

end

end NLW.SlowProfile
