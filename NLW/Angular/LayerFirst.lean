module

public import NLW.Angular.LayerRootJets
public import NLW.Angular.MeanReconstruction
public import NLW.Angular.ProfileMultipliers

import NLW.Angular.Generators
import Mathlib.Tactic.Ring

/-! # The first oscillatory logarithmic-layer corrector

Section 4.2 uses the zero-mean primitive of the trace source in the fast torus variables. The slow
and inward radial estimates separate because the trace source is independent of the layer radius.
-/

public section

open Set
open scoped ComplexConjugate ContDiff

namespace NLW

/-- The normalized inverse of the temporal torus derivative on Fourier coefficients. -/
@[expose] noncomputable def latticeTemporalPrimitive (P : ℕ) (f : WaveLattice → ℂ)
    (q : WaveLattice) : ℂ :=
  f q / (Complex.I * ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ))

private theorem quad_value_angle_zero : quadValue (0 : ℤ × ℤ) = 0 := by
  simp [quadValue]

/-- The temporal primitive vanishes on every zero angular label. -/
theorem lattice_temporal_primitive_eq_zero (P : ℕ) (f : WaveLattice → ℂ)
    {q : WaveLattice} (hq : q.1 = 0) : latticeTemporalPrimitive P f q = 0 := by
  simp only [latticeTemporalPrimitive, hq, quad_value_angle_zero, zero_div,
    Complex.ofReal_zero, mul_zero, div_zero]

/-- Inverting the temporal derivative preserves rapid Fourier decay. -/
theorem RapidLattice.temporal_primitive {f : WaveLattice → ℂ} (hf : RapidLattice f) (P : ℕ) :
    RapidLattice (latticeTemporalPrimitive P f) := by
  have heq : latticeTemporalPrimitive P f =
      Complex.I⁻¹ • (fun q ↦ f q / ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ)) := by
    funext q
    simp only [latticeTemporalPrimitive, div_mul_eq_div_div_swap, div_eq_inv_mul _ Complex.I,
      Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact (hf.div_temporal_frequency P).smul _

/-- Temporal inversion preserves the weighted slow-jet bounds of a rapid profile. -/
theorem RapidProfile.temporal_primitive {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (P : ℕ) :
    RapidProfile a S (fun z ↦ latticeTemporalPrimitive P (f z)) := by
  have heq : (fun z ↦ latticeTemporalPrimitive P (f z)) =
      fun z q ↦ Complex.I⁻¹ * (f z q / ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ)) := by
    funext z q
    simp only [latticeTemporalPrimitive, div_mul_eq_div_div_swap, div_eq_inv_mul _ Complex.I]
  rw [heq]
  exact (hf.div_temporal_frequency P).mul_multiplier
      (m := fun _ ↦ Complex.I⁻¹) (B := 1) (k := 0)
      (fun _ ↦ by rw [norm_inv, Complex.norm_I, inv_one, pow_zero, mul_one])

/-- Inverting the real temporal derivative preserves real Fourier data. -/
theorem LatticeConjSymmetric.temporal_primitive {f : WaveLattice → ℂ}
    (hf : LatticeConjSymmetric f) (P : ℕ) :
    LatticeConjSymmetric (latticeTemporalPrimitive P f) := by
  intro q
  simp only [latticeTemporalPrimitive, hf q, map_div₀,
    ← lattice_char_derivative_multiplier_temporal P 0, lattice_char_derivative_multiplier_neg]

/-- Taking the temporal derivative of the primitive retains exactly the nonzero angular modes. -/
theorem temporal_multiplier_lattice_temporal_primitive {P : ℕ} (hP : 0 < P)
    (f : WaveLattice → ℂ) (q : WaveLattice) :
    (Complex.I * ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ)) * latticeTemporalPrimitive P f q =
      f q - (if q.1 = 0 then f q else 0) := by
  by_cases hq : q.1 = 0
  · rw [lattice_temporal_primitive_eq_zero P f hq, mul_zero, ite_eq_left hq, sub_self]
  · have hfreq : quadValue q.1 ≠ 0 :=
      fun he ↦ hq (quad_value_injective (he.trans quad_value_angle_zero.symm))
    rw [ite_eq_right hq, sub_zero, latticeTemporalPrimitive]
    exact mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (div_ne_zero hfreq (Nat.cast_ne_zero.mpr hP.ne'))))

/-- The reconstructed temporal derivative recovers the input after subtracting its torus mean. -/
theorem temporal_deriv_lattice_temporal_primitive {P : ℕ} (hP : 0 < P) (d : ℕ)
    {f : WaveLattice → ℂ} (hf : RapidLattice f) (θ : ℝ × ℝ) (x : ℝ) :
    latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
      (latticeReconstruct d (latticeTemporalPrimitive P f)) θ x =
      latticeReconstruct d f θ x - angularMeanComplex (fun α ↦ latticeReconstruct d f α x) := by
  let g : WaveLattice → ℂ := fun q ↦ if q.1 = 0 then f q else 0
  have hg : RapidLattice g := by
    apply rapid_lattice_iff_weighted_bounded.mpr
    intro j
    obtain ⟨C, hC⟩ := rapid_lattice_iff_weighted_bounded.mp hf j
    refine ⟨max C 0, fun q ↦ ?_⟩
    dsimp only [g]
    split
    · exact (hC q).trans (le_max_left _ _)
    · simp only [norm_zero, mul_zero, le_max_right]
  rw [lattice_directional_deriv_reconstruct (hf.temporal_primitive P),
    angular_mean_complex_lattice_reconstruct hf d θ x]
  simp_rw [lattice_char_derivative_multiplier_temporal, temporal_multiplier_lattice_temporal_primitive hP]
  change latticeSeries (f - g) (latticeChar d θ x) =
    latticeSeries f (latticeChar d θ x) - latticeSeries g (latticeChar d θ x)
  exact lattice_series_sub hf hg (norm_lattice_char d θ x)

/-- Fourier coefficients of the first oscillatory correction, scaled by the logarithmic root. -/
@[expose] noncomputable def layerFirstCoeff (P : ℕ) (Γ r : ℝ)
    (Z : WaveLattice → ℂ) (q : WaveLattice) : ℂ :=
  ((-2 * layerRoot Γ r : ℝ) : ℂ) * latticeTemporalPrimitive P Z q

/-- The reconstructed first oscillatory corrector. Set the axial coordinate to zero
to use a torus trace. -/
@[expose] noncomputable def layerFirst (P d : ℕ) (Γ r : ℝ) (Z : WaveLattice → ℂ)
    (θ : ℝ × ℝ) (x : ℝ) : ℂ :=
  latticeReconstruct d (layerFirstCoeff P Γ r Z) θ x

/-- Every slice of the corrector has rapid Fourier coefficients. -/
theorem rapid_lattice_layer_first_coeff {Z : WaveLattice → ℂ} (hZ : RapidLattice Z)
    (P : ℕ) (Γ r : ℝ) : RapidLattice (layerFirstCoeff P Γ r Z) :=
  (hZ.temporal_primitive P).smul _

/-- The leading root scales the reconstructed temporal primitive. -/
theorem layer_first_eq_smul (P d : ℕ) (Γ r : ℝ) (Z : WaveLattice → ℂ)
    (θ : ℝ × ℝ) (x : ℝ) :
    layerFirst P d Γ r Z θ x =
      (-2 * layerRoot Γ r) • latticeReconstruct d (latticeTemporalPrimitive P Z) θ x := by
  rw [layerFirst, latticeReconstruct]
  exact lattice_series_smul _

/-- The first corrector `u₁` solves `∂_Ω u₁ = -2 Z R̂₀` wherever the trace has zero torus mean. -/
theorem temporal_deriv_layer_first {P : ℕ} (hP : 0 < P) (d : ℕ) (Γ r : ℝ)
    {Z : WaveLattice → ℂ} (hZ : RapidLattice Z) (θ : ℝ × ℝ) (x : ℝ)
    (hmean : angularMeanComplex (fun α ↦ latticeReconstruct d Z α x) = 0) :
    latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
      (layerFirst P d Γ r Z) θ x =
      (-2 * layerRoot Γ r) • latticeReconstruct d Z θ x := by
  have heq : (fun t : ℝ ↦ layerFirst P d Γ r Z
      (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) (x + t * 0)) =
      fun t : ℝ ↦ (-2 * layerRoot Γ r) • latticeReconstruct d
        (latticeTemporalPrimitive P Z)
        (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) (x + t * 0) :=
    funext fun _ ↦ layer_first_eq_smul ..
  unfold latticeDirectionalDeriv
  rw [heq]
  have hd := hasDerivAt_lattice_series d θ
    (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) x 0 (hZ.temporal_primitive P)
  calc
    _ = (-2 * layerRoot Γ r) •
        latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
          (latticeReconstruct d (latticeTemporalPrimitive P Z)) θ x :=
      deriv_const_smul _ hd.differentiableAt
    _ = _ := by rw [temporal_deriv_lattice_temporal_primitive hP d hZ, hmean, sub_zero]

/-- The first corrector has zero torus mean. -/
theorem angular_mean_layer_first (P d : ℕ) (Γ r : ℝ) {Z : WaveLattice → ℂ}
    (hZ : RapidLattice Z) (x : ℝ) :
    angularMeanComplex (fun θ ↦ layerFirst P d Γ r Z θ x) = 0 := by
  simp only [layerFirst]
  rw [angular_mean_complex_lattice_reconstruct (rapid_lattice_layer_first_coeff hZ P Γ r) d 0 x]
  have hzero : (fun q : WaveLattice ↦ if q.1 = 0 then layerFirstCoeff P Γ r Z q else 0) = 0 :=
    funext fun q ↦ by
      split
      · simp only [layerFirstCoeff, lattice_temporal_primitive_eq_zero P Z ‹q.1 = 0›,
          mul_zero, Pi.zero_apply]
      · rfl
  rw [hzero, latticeReconstruct, lattice_series_zero]

/-- The first corrector has period 2π in each fast angle. -/
theorem layer_first_periodic (P d : ℕ) (Γ r : ℝ) (Z : WaveLattice → ℂ)
    (θ : ℝ × ℝ) (x : ℝ) :
    Function.Periodic (fun t ↦ layerFirst P d Γ r Z (t, θ.2) x) (2 * Real.pi) ∧
    Function.Periodic (fun t ↦ layerFirst P d Γ r Z (θ.1, t) x) (2 * Real.pi) := by
  constructor
  · intro t
    exact tsum_congr fun q ↦ congrArg (layerFirstCoeff P Γ r Z q * ·)
      (lattice_char_periodic_fst d θ.2 x q t)
  · intro t
    exact tsum_congr fun q ↦ congrArg (layerFirstCoeff P Γ r Z q * ·)
      (lattice_char_periodic_snd d θ.1 x q t)

/-- Real trace coefficients give a real-valued corrector. -/
theorem im_layer_first_eq_zero (P d : ℕ) (Γ r : ℝ) {Z : WaveLattice → ℂ}
    (hZ : LatticeConjSymmetric Z) (θ : ℝ × ℝ) (x : ℝ) :
    (layerFirst P d Γ r Z θ x).im = 0 := by
  apply LatticeConjSymmetric.im_reconstruct _ d θ x
  intro q
  simp only [layerFirstCoeff, hZ.temporal_primitive P q, map_mul, Complex.conj_ofReal]

/-- An ordered composition of fast torus directional derivatives. -/
@[expose] noncomputable def latticeAngularWord :
    List (ℝ × ℝ) → ((ℝ × ℝ) → ℝ → ℂ) → (ℝ × ℝ) → ℝ → ℂ
  | [], F => F
  | u :: w, F => latticeDirectionalDeriv u 0 (latticeAngularWord w F)

private noncomputable def angularWordMultiplier (d : ℕ)
    (w : List (ℝ × ℝ)) (q : WaveLattice) : ℂ :=
  (w.map fun u ↦ latticeCharDerivativeMultiplier d u 0 q).prod

private theorem rapid_lattice_angular_word {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (d : ℕ) (w : List (ℝ × ℝ)) :
    RapidLattice (fun q ↦ angularWordMultiplier d w q * f q) := by
  induction w with
  | nil => simpa only [angularWordMultiplier, List.map_nil, List.prod_nil, one_mul] using hf
  | cons u w ih =>
      simpa only [angularWordMultiplier, List.map_cons, List.prod_cons, mul_assoc]
        using ih.mul_char_derivative_multiplier d u 0

private theorem rapid_profile_angular_word {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (d : ℕ) (w : List (ℝ × ℝ)) :
    RapidProfile a S (fun z q ↦ angularWordMultiplier d w q * f z q) := by
  induction w with
  | nil => simpa only [angularWordMultiplier, List.map_nil, List.prod_nil, one_mul] using hf
  | cons u w ih =>
      simpa only [angularWordMultiplier, List.map_cons, List.prod_cons, mul_assoc]
        using ih.fast_directional_derivative d u 0

private theorem lattice_angular_word_reconstruct {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (d : ℕ) (w : List (ℝ × ℝ)) :
    latticeAngularWord w (latticeReconstruct d f) =
      latticeReconstruct d (fun q ↦ angularWordMultiplier d w q * f q) := by
  induction w with
  | nil => simp only [latticeAngularWord, angularWordMultiplier, List.map_nil, List.prod_nil, one_mul]
  | cons u w ih =>
      rw [latticeAngularWord, ih, lattice_directional_deriv_reconstruct
        (rapid_lattice_angular_word hf d w)]
      simp only [angularWordMultiplier, List.map_cons, List.prod_cons, mul_assoc]

private theorem lattice_angular_word_layer_first_eq {Z : WaveLattice → ℂ} (hZ : RapidLattice Z)
    (P d : ℕ) (Γ r : ℝ) (w : List (ℝ × ℝ)) (θ : ℝ × ℝ) (x : ℝ) :
    latticeAngularWord w (layerFirst P d Γ r Z) θ x =
      (-2 * layerRoot Γ r) • latticeReconstruct d
        (fun q ↦ angularWordMultiplier d w q * latticeTemporalPrimitive P Z q) θ x := by
  change latticeAngularWord w (latticeReconstruct d (layerFirstCoeff P Γ r Z)) θ x = _
  rw [lattice_angular_word_reconstruct (rapid_lattice_layer_first_coeff hZ P Γ r)]
  have he : (fun q ↦ angularWordMultiplier d w q * layerFirstCoeff P Γ r Z q) =
      ((-2 * layerRoot Γ r : ℝ) : ℂ) •
        (fun q ↦ angularWordMultiplier d w q * latticeTemporalPrimitive P Z q) := by
    funext q
    simp only [layerFirstCoeff, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [he, latticeReconstruct, lattice_series_smul]
  rfl

private theorem norm_slow_jet_lattice_reconstruct_le {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (n d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ profileDomain a, ∀ θ x,
      ‖iteratedFDerivWithin ℝ n (fun y ↦ latticeReconstruct d (f y) θ x)
        (profileDomain a) z‖ ≤ B := by
  obtain ⟨C, hC₀, hC⟩ := hf.exists_jet_majorant n 0 0 0
  let M : WaveLattice → ℝ := fun q ↦ C * (latticeWeight q)⁻¹ ^ 8
  have hM : Summable M := summable_inv_lattice_weight_pow_eight.mul_left C
  refine ⟨∑' q, M q, tsum_nonneg (fun q ↦ mul_nonneg hC₀ (by positivity)), ?_⟩
  intro z hz θ x
  let J := fun q ↦ iteratedFDerivWithin ℝ n (fun y ↦ f y q * latticeChar d θ x q)
    (profileDomain a) z
  have hJ (q : WaveLattice) : ‖J q‖ ≤ M q := by
    have hnorm := iteratedFDerivWithin_const_smul_apply (a := latticeChar d θ x q)
      ((hf.1 q z hz).of_le (by simp : (n : ℕ∞ω) ≤ ∞)) (uniqueDiffOn_profile_domain a) hz
    have he : (fun y ↦ f y q * latticeChar d θ x q) =
        latticeChar d θ x q • (fun y ↦ f y q) :=
      funext fun y ↦ mul_comm _ _
    dsimp only [J]
    rw [he, hnorm, norm_smul, norm_lattice_char, one_mul]
    simpa only [profileSlowWeight, pow_zero, one_mul, mul_one, M] using hC z hz q
  rw [← (hasFTaylorSeriesUpToOn_reconstruct_slow hf d θ x).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by simp) (uniqueDiffOn_profile_domain a) hz]
  have hj := hM.of_nonneg_of_le (fun q ↦ norm_nonneg (J q)) hJ
  exact (norm_tsum_le_tsum_norm hj).trans (hj.tsum_le_tsum hJ hM)

/-- At order zero the corrector has an inward exponential bound without a polynomial
factor, uniformly in the slow parameters and fast angles. -/
theorem norm_layer_first_le_exp {a : ℝ} {S : Set (ℝ × ℝ)}
    {Z : ProfilePoint → WaveLattice → ℂ} (hZ : RapidProfile a S Z) (P d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Γ r, 0 < Γ → ∀ z ∈ profileDomain a, ∀ θ x,
      ‖layerFirst P d Γ r (Z z) θ x‖ ≤ C * Real.exp (r / Γ) := by
  obtain ⟨B, hB₀, hB⟩ := norm_slow_jet_lattice_reconstruct_le (hZ.temporal_primitive P) 0 d
  refine ⟨2 * B, mul_nonneg zero_le_two hB₀, fun Γ r hΓ z hz θ x ↦ ?_⟩
  have hval := hB z hz θ x
  rw [norm_iteratedFDerivWithin_zero] at hval
  rw [layer_first_eq_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two),
    abs_of_nonneg (layer_root_pos hΓ).le]
  calc
    _ ≤ (2 * Real.exp (r / Γ)) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left (layer_root_le_exp hΓ) zero_le_two) hval
        (norm_nonneg _) (mul_nonneg zero_le_two (Real.exp_pos _).le)
    _ = _ := by ring

/-- Any fixed fast angular word and root-parameter and radial jet of the first
corrector, followed by a slow within-jet, is bounded on the inward half-line by a polynomial times exp(r/Γ).
The bound is uniform in the torus angles, in the slow domain, and on the given
positive coefficient interval. -/
theorem norm_mixed_jet_angular_word_layer_first_left_bound {a Γmin Γmax : ℝ} {S : Set (ℝ × ℝ)}
    {Z : ProfilePoint → WaveLattice → ℂ} (hZ : RapidProfile a S Z) (hmin : 0 < Γmin)
    (P d k n : ℕ) (w : List (ℝ × ℝ)) (v : Fin k → ℝ × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ Γ r, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
      ∀ z ∈ profileDomain a, ∀ θ x,
        ‖iteratedFDerivWithin ℝ n (fun y ↦ iteratedFDeriv ℝ k
          (fun p : ℝ × ℝ ↦ latticeAngularWord w (layerFirst P d p.1 p.2 (Z y)) θ x) (Γ, r) v)
          (profileDomain a) z‖ ≤ C * (1 + |r|) ^ N * Real.exp (r / Γ) := by
  obtain ⟨A, hA₀, N, hA⟩ :=
    iteratedFDeriv_layer_root_left_bound (Γmax := Γmax) hmin k v
  have hprimitive := rapid_profile_angular_word (hZ.temporal_primitive P) d w
  obtain ⟨B, hB₀, hB⟩ := norm_slow_jet_lattice_reconstruct_le hprimitive n d
  refine ⟨2 * A * B, by positivity, N, ?_⟩
  intro Γ r hlo hhi hr z hz θ x
  let F : ProfilePoint → ℂ := fun y ↦ latticeReconstruct d
    (fun q ↦ angularWordMultiplier d w q * latticeTemporalPrimitive P (Z y) q) θ x
  let D := iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2) (Γ, r) v
  have hroot : ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2) (Γ, r) :=
    contDiffAt_layer_root (hmin.trans_le hlo)
  have heq : EqOn (fun y ↦ iteratedFDeriv ℝ k
      (fun p : ℝ × ℝ ↦ latticeAngularWord w (layerFirst P d p.1 p.2 (Z y)) θ x) (Γ, r) v)
      ((-2 * D) • F) (profileDomain a) := by
    intro y hy
    simp_rw [lattice_angular_word_layer_first_eq (hZ.slice hy)]
    change iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦
      ((-2 : ℝ) • layerRoot p.1 p.2) • F y) (Γ, r) v = (-2 * D) • F y
    rw [iteratedFDeriv_smul_const_apply (hroot.const_smul (-2 : ℝ))]
    rw [iteratedFDeriv_const_smul_apply' hroot]
    rfl
  have hF : ContDiffWithinAt ℝ n F (profileDomain a) z :=
    ((hasFTaylorSeriesUpToOn_reconstruct_slow hprimitive d θ x).contDiffOn z hz).of_le (by simp)
  rw [iteratedFDerivWithin_congr heq hz n, iteratedFDerivWithin_const_smul_apply hF (uniqueDiffOn_profile_domain a) hz,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)]
  calc
    _ ≤ (2 * (A * (1 + |r|) ^ N * Real.exp (r / Γ))) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hA Γ r hlo hhi hr) zero_le_two)
        (hB z hz θ x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The inward bound for mixed root-parameter, radial and slow derivatives of the
corrector with the fast angles held fixed. -/
theorem norm_mixed_jet_layer_first_left_bound {a Γmin Γmax : ℝ} {S : Set (ℝ × ℝ)}
    {Z : ProfilePoint → WaveLattice → ℂ} (hZ : RapidProfile a S Z) (hmin : 0 < Γmin)
    (P d k n : ℕ) (v : Fin k → ℝ × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ Γ r, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
      ∀ z ∈ profileDomain a, ∀ θ x,
        ‖iteratedFDerivWithin ℝ n (fun y ↦ iteratedFDeriv ℝ k
          (fun p : ℝ × ℝ ↦ layerFirst P d p.1 p.2 (Z y) θ x) (Γ, r) v)
          (profileDomain a) z‖ ≤ C * (1 + |r|) ^ N * Real.exp (r / Γ) :=
  norm_mixed_jet_angular_word_layer_first_left_bound (Γmax := Γmax) hZ hmin P d k n [] v

end NLW
