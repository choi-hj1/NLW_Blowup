module

public import NLW.Angular.ProfileDivision
public import NLW.Angular.ProfileSeminorm
public import NLW.Angular.ProfileSpectralOperators

import NLW.Angular.ProfileMultipliers
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Slow jet bounds for spectral operators

A fixed spectral symbol acts on every slow jet, including at the initial time.
Its polynomial order shifts the lattice weight in the jet sum. Slow
directional differentiation instead raises the input jet order by one.
-/

public section

open Set
open scoped ContDiff

namespace NLW.SlowProfile

variable {a : ℝ}

/-- If two profiles are related by a fixed multiplier of order `k` on every slice,
their slow jet sums differ by at most its symbol bound with `k` extra lattice weights. -/
theorem jetSeminorm_le_of_multiplier {u w : SlowProfile a} {m : WaveLattice → ℂ}
    {C : ℝ} {k : ℕ} (hm : ∀ q, ‖m q‖ ≤ C * latticeWeight q ^ k)
    (hw : ∀ (z : profileDomain a) q, w z q = m q * u z q)
    (n j : ℕ) (z : profileDomain a) :
    w.jetSeminorm n j z ≤ C * u.jetSeminorm n (j + k) z := by
  have heq : w = multiplierLinearMap m hm u :=
    ext fun y q ↦ (hw y q).trans (multiplierLinearMap_apply m hm u y q).symm
  subst w
  unfold jetSeminorm profileJetSeminorm
  rw [← (u.summable_jetSeminorm n (j + k) z).tsum_mul_left C]
  refine ((multiplierLinearMap m hm u).summable_jetSeminorm n j z).tsum_le_tsum
    (fun q ↦ ?_) ((u.summable_jetSeminorm n (j + k) z).mul_left C)
  rw [iteratedFDerivWithin_multiplierLinearMap, norm_smul, pow_add]
  calc
    _ ≤ latticeWeight q ^ j * ((C * latticeWeight q ^ k) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ u.representative y q) (profileDomain a) z‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm q) (norm_nonneg _))
        (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) j)
    _ = _ := by ac_rfl

/-- A polynomially bounded spectral operator loses only its symbol order in lattice weights. -/
theorem jetSeminorm_multiplierLinearMap_le (u : SlowProfile a) (m : WaveLattice → ℂ)
    {C : ℝ} {k : ℕ} (hm : ∀ q, ‖m q‖ ≤ C * latticeWeight q ^ k)
    (n j : ℕ) (z : profileDomain a) :
    (multiplierLinearMap m hm u).jetSeminorm n j z ≤ C * u.jetSeminorm n (j + k) z :=
  jetSeminorm_le_of_multiplier hm (multiplierLinearMap_apply m hm u) n j z

/-- A fixed symbol preserves any slow decay envelope, including the spatial distance
weight, with the same prefactor `A` multiplied by the symbol constant. -/
theorem weighted_jetSeminorm_le_of_multiplier {u w : SlowProfile a}
    {m : WaveLattice → ℂ} {C A : ℝ} {k n j : ℕ}
    (hm : ∀ q, ‖m q‖ ≤ C * latticeWeight q ^ k)
    (hw : ∀ (z : profileDomain a) q, w z q = m q * u z q)
    (W : profileDomain a → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hu : ∀ z, W z * u.jetSeminorm n (j + k) z ≤ A) (z : profileDomain a) :
    W z * w.jetSeminorm n j z ≤ C * A := by
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hm 0))
      (pow_pos (zero_lt_one.trans_le (one_le_lattice_weight 0)) _)
  calc
    _ ≤ W z * (C * u.jetSeminorm n (j + k) z) :=
      mul_le_mul_of_nonneg_left (jetSeminorm_le_of_multiplier hm hw n j z) (hW z)
    _ = C * (W z * u.jetSeminorm n (j + k) z) := mul_left_comm _ _ _
    _ ≤ C * A := mul_le_mul_of_nonneg_left (hu z) hC

/-- A mode mask is contractive in every joint slow jet seminorm. -/
theorem jetSeminorm_mask_le (T : Set WaveLattice) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (mask T u).jetSeminorm n j z ≤ u.jetSeminorm n j z := by
  have hm (q : WaveLattice) : ‖T.indicator (fun _ ↦ (1 : ℂ)) q‖ ≤
      1 * latticeWeight q ^ 0 := by
    by_cases hq : q ∈ T
    · simp only [indicator_of_mem hq, norm_one, pow_zero, mul_one, le_refl]
    · simp only [indicator_of_notMem hq, norm_zero, pow_zero, mul_one, zero_le_one]
  have hw (y : profileDomain a) (q : WaveLattice) :
      mask T u y q = T.indicator (fun _ ↦ (1 : ℂ)) q * u y q := by
    by_cases hq : q ∈ T
    · simp only [mask_apply, indicator_of_mem hq, one_mul]
    · simp only [mask_apply, indicator_of_notMem hq, zero_mul]
  simpa only [Nat.add_zero, one_mul] using jetSeminorm_le_of_multiplier hm hw n j z

/-- Division by the inward symbol, with zero on the resonant modes, costs two lattice weights. -/
theorem jetSeminorm_divInwardSymbol_le (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (divInwardSymbol P d Λ hP hd u).jetSeminorm n j z ≤
      ((2 * (d : ℝ) * (P : ℝ) ^ 2) * (4 * (P : ℝ) + 2 * (d : ℝ) * (Λ : ℝ) ^ 2)) *
        u.jetSeminorm n (j + 2) z := by
  apply jetSeminorm_le_of_multiplier (m := fun q ↦ (latticeInwardSymbol P d Λ q : ℂ)⁻¹)
  · intro q
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
    exact abs_inv_quadratic_symbol_le q.1 q.2 P d Λ hP hd
  · intro y q
    rw [divInwardSymbol_apply, div_eq_inv_mul]

/-- A joint fast angular and axial derivative costs one lattice weight. -/
theorem jetSeminorm_fastDirectionalDerivation_le (d : ℕ) (v : ℝ × ℝ) (x : ℝ)
    (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (fastDirectionalDerivation d v x u).jetSeminorm n j z ≤
      (|v.1| + |v.2| + |x / (d : ℝ)|) * u.jetSeminorm n (j + 1) z :=
  jetSeminorm_le_of_multiplier
    (fun q ↦ by simpa only [pow_one] using norm_lattice_char_derivative_multiplier_le d v x q)
    (fastDirectionalDerivation_apply d v x u) n j z

/-- A fast angular derivative in direction `v` costs one lattice weight, with the
sum of the two absolute angular direction components as constant. -/
theorem jetSeminorm_fastAngularDerivation_le (d : ℕ) (v : ℝ × ℝ)
    (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (fastDirectionalDerivation d v 0 u).jetSeminorm n j z ≤
      (|v.1| + |v.2|) * u.jetSeminorm n (j + 1) z := by
  simpa only [zero_div, abs_zero, add_zero] using
    jetSeminorm_fastDirectionalDerivation_le d v 0 u n j z

/-- The first fast spatial partial costs one lattice weight with the angular scale
`|Λ / P|` as constant. -/
theorem jetSeminorm_fastSpatialDerivation₁_le (P Λ : ℕ) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (fastSpatialDerivation₁ P Λ u).jetSeminorm n j z ≤
      |(Λ : ℝ) / (P : ℝ)| * u.jetSeminorm n (j + 1) z := by
  simpa only [fastSpatialDerivation₁, abs_zero, add_zero] using
    jetSeminorm_fastAngularDerivation_le 0 ((Λ : ℝ) / (P : ℝ), 0) u n j z

/-- The second fast spatial partial costs one lattice weight with the same angular scale. -/
theorem jetSeminorm_fastSpatialDerivation₂_le (P Λ : ℕ) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (fastSpatialDerivation₂ P Λ u).jetSeminorm n j z ≤
      |(Λ : ℝ) / (P : ℝ)| * u.jetSeminorm n (j + 1) z := by
  simpa only [fastSpatialDerivation₂, abs_zero, zero_add] using
    jetSeminorm_fastAngularDerivation_le 0 (0, (Λ : ℝ) / (P : ℝ)) u n j z

/-- The fast axial derivative costs one lattice weight with the reciprocal clearing denominator. -/
theorem jetSeminorm_fastAxialDerivation_le (d : ℕ) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (fastAxialDerivation d u).jetSeminorm n j z ≤
      |(d : ℝ)⁻¹| * u.jetSeminorm n (j + 1) z := by
  simpa only [fastAxialDerivation, Prod.fst_zero, Prod.snd_zero, abs_zero, zero_add, one_div] using
    jetSeminorm_fastDirectionalDerivation_le d 0 1 u n j z

/-- The fast temporal derivative costs one lattice weight with the reciprocal temporal denominator. -/
theorem jetSeminorm_fastTemporalDerivation_le (P : ℕ) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (fastTemporalDerivation P u).jetSeminorm n j z ≤
      |(P : ℝ)⁻¹| * u.jetSeminorm n (j + 1) z := by
  apply jetSeminorm_le_of_multiplier
    (m := fun q ↦ Complex.I * ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ))
  · intro q
    rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_one]
    exact abs_lattice_temporal_frequency_le P q
  · exact fastTemporalDerivation_apply P u

/-- The normalized primitive for twice the axial derivative costs one lattice weight. -/
theorem jetSeminorm_radialPrimitive_le (d : ℕ) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (radialPrimitive d u).jetSeminorm n j z ≤ (d : ℝ) / 2 * u.jetSeminorm n (j + 1) z := by
  apply jetSeminorm_le_of_multiplier
    (m := fun q ↦ (-(2 : ℂ) * Complex.I * ((quadValue q.2 / (d : ℝ) : ℝ) : ℂ))⁻¹)
  · intro q
    have hheight : quadHeight q.2 ≤ latticeWeight q :=
      le_add_of_nonneg_left (add_nonneg zero_le_one
        (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))))
    rw [norm_inv, Complex.norm_mul, Complex.norm_mul, norm_neg, Complex.norm_two,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_inv, ← abs_inv, pow_one]
    calc
      _ ≤ (2 : ℝ)⁻¹ * ((d : ℝ) * quadHeight q.2) :=
        mul_le_mul_of_nonneg_left (abs_inv_quadratic_radial_label_le q.2 d) (by positivity)
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_comm (d : ℝ) (2 : ℝ)⁻¹, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg d)) (by positivity)
  · intro y q
    rw [radialPrimitive_apply, latticeRadialPrimitive, div_eq_inv_mul]

/-- A fixed slow direction costs one within-jet order, with its ambient norm as
constant. This estimate holds at the initial boundary as well. -/
theorem jetSeminorm_directionalDerivation_le (v : ProfilePoint) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (directionalDerivation v u).jetSeminorm n j z ≤ ‖v‖ * u.jetSeminorm (n + 1) j z := by
  unfold jetSeminorm profileJetSeminorm
  rw [← (u.summable_jetSeminorm (n + 1) j z).tsum_mul_left ‖v‖]
  refine ((directionalDerivation v u).summable_jetSeminorm n j z).tsum_le_tsum
    (fun q ↦ ?_) ((u.summable_jetSeminorm (n + 1) j z).mul_left ‖v‖)
  rw [(directionalDerivation v u).iteratedFDerivWithin_representative_eq
    (fun y q ↦ fderivWithin ℝ (fun t ↦ u.representative t q) (profileDomain a) y v)
    (fun y q ↦ (directionalDerivation_apply v u y q).symm) n z q]
  have hs := uniqueDiffOn_profile_domain a
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ (fun y ↦ u.representative y q) (profileDomain a))
      (profileDomain a) :=
    ((contDiffOn_succ_iff_fderivWithin hs).mp (u.locallyRapid_representative.contDiffOn q)).2.2
  have h := norm_iteratedFDerivWithin_clm_apply_const (c := v)
    (hD.contDiffWithinAt z.property) hs z.property (n := n) (by simp)
  rw [norm_iteratedFDerivWithin_fderivWithin hs z.property] at h
  calc
    _ ≤ latticeWeight q ^ j * (‖v‖ *
        ‖iteratedFDerivWithin ℝ (n + 1) (fun y ↦ u.representative y q) (profileDomain a) z‖) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) j)
    _ = _ := mul_left_comm _ _ _

/-- The slow κ derivative costs one jet order with constant one. -/
theorem jetSeminorm_kappaDerivation_le (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (kappaDerivation a u).jetSeminorm n j z ≤ u.jetSeminorm (n + 1) j z := by
  simpa [kappaDerivation, Prod.norm_def] using jetSeminorm_directionalDerivation_le (1, 0, 0) u n j z

/-- The first slow spatial partial costs one jet order with constant one. -/
theorem jetSeminorm_spatialDerivation₁_le (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (spatialDerivation₁ a u).jetSeminorm n j z ≤ u.jetSeminorm (n + 1) j z := by
  simpa [spatialDerivation₁, Prod.norm_def] using
    jetSeminorm_directionalDerivation_le (0, 1, 0) u n j z

/-- The second slow spatial partial costs one jet order with constant one. -/
theorem jetSeminorm_spatialDerivation₂_le (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (spatialDerivation₂ a u).jetSeminorm n j z ≤ u.jetSeminorm (n + 1) j z := by
  simpa [spatialDerivation₂, Prod.norm_def] using
    jetSeminorm_directionalDerivation_le (0, 0, 1) u n j z

end NLW.SlowProfile
