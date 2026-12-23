module

public import NLW.Angular.LayerFastInverse
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outgoing energy correction

The entrywise normalized temporal primitive acts on the symmetric reaction
matrix. The bounds use one extra lattice weight for temporal inversion.
-/

public section

namespace NLW

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type*}

/-- The symmetric reaction matrix including the transport divergence. -/
@[expose] def outgoingSymmetricReaction [DecidableEq ι] (c divT : ℝ)
    (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 * c - divT) • (1 : Matrix ι ι ℝ) + B + B.transpose

/-- Interchanging the indices preserves the symmetric reaction matrix. -/
theorem transpose_outgoingSymmetricReaction [DecidableEq ι] (c divT : ℝ)
    (B : Matrix ι ι ℝ) :
    (outgoingSymmetricReaction c divT B).transpose = outgoingSymmetricReaction c divT B := by
  ext i j
  simp only [outgoingSymmetricReaction, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, eq_comm (a := j) (b := i)]
  ring

/-- Fourier coefficients of the reaction, its transpose contribution, and
the transport divergence in the differentiated outgoing system. -/
@[expose] def outgoingReactionCoefficients [DecidableEq ι]
    (c divT : ProfilePoint → WaveLattice → ℂ)
    (B : ι → ι → ProfilePoint → WaveLattice → ℂ) (i j : ι) :
    ProfilePoint → WaveLattice → ℂ :=
  fun z q ↦ (if i = j then 2 * c z q - divT z q else 0) + B i j z q + B j i z q

/-- Symmetrizing the coefficients in the two differentiated indices
preserves their rapid decay and slow regularity. -/
theorem rapidProfile_outgoingReactionCoefficients [DecidableEq ι]
    {a : ℝ} {S : Set (ℝ × ℝ)} {c divT : ProfilePoint → WaveLattice → ℂ}
    {B : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hc : RapidProfile a S c) (hd : RapidProfile a S divT)
    (hB : ∀ i j, RapidProfile a S (B i j)) (i j : ι) :
    RapidProfile a S (outgoingReactionCoefficients c divT B i j) := by
  unfold outgoingReactionCoefficients
  by_cases hij : i = j
  · simpa only [ite_eq_left hij] using
      ((((hc.smul 2).sub hd).add (hB i j)).add (hB j i))
  · simpa only [ite_eq_right hij, zero_add] using
      (hB i j).add (hB j i)

/-- The reaction coefficients constructed from the differentiated system
are symmetric in the field indices. -/
theorem outgoingReactionCoefficients_swap [DecidableEq ι]
    (c divT : ProfilePoint → WaveLattice → ℂ)
    (B : ι → ι → ProfilePoint → WaveLattice → ℂ) (i j : ι) :
    outgoingReactionCoefficients c divT B i j = outgoingReactionCoefficients c divT B j i := by
  funext z q
  simp only [outgoingReactionCoefficients, eq_comm (a := j) (b := i)]
  ring

/-- The reaction coefficients inherit the reality condition of the outgoing
system at the selected slow point. -/
theorem conjSymmetric_outgoingReactionCoefficients [DecidableEq ι]
    {c divT : ProfilePoint → WaveLattice → ℂ}
    {B : ι → ι → ProfilePoint → WaveLattice → ℂ} {z : ProfilePoint}
    (hc : LatticeConjSymmetric (c z)) (hd : LatticeConjSymmetric (divT z))
    (hB : ∀ i j, LatticeConjSymmetric (B i j z)) (i j : ι) :
    LatticeConjSymmetric (outgoingReactionCoefficients c divT B i j z) := by
  intro q
  simp only [outgoingReactionCoefficients, map_add, hB i j q, hB j i q]
  by_cases hij : i = j
  · simp only [ite_eq_left hij, map_sub, map_mul, map_ofNat, hc q, hd q]
  · simp only [ite_eq_right hij, map_zero]

private theorem reconstruct_add {f g : WaveLattice → ℂ}
    (hf : RapidLattice f) (hg : RapidLattice g) (θ : ℝ × ℝ) :
    latticeReconstruct 1 (fun q ↦ f q + g q) θ 0 =
      latticeReconstruct 1 f θ 0 + latticeReconstruct 1 g θ 0 := by
  simp only [latticeReconstruct, latticeSeries, add_mul]
  exact (summable_lattice_series hf (norm_lattice_char 1 θ 0)).tsum_add
    (summable_lattice_series hg (norm_lattice_char 1 θ 0))

private theorem reconstruct_sub {f g : WaveLattice → ℂ}
    (hf : RapidLattice f) (hg : RapidLattice g) (θ : ℝ × ℝ) :
    latticeReconstruct 1 (fun q ↦ f q - g q) θ 0 =
      latticeReconstruct 1 f θ 0 - latticeReconstruct 1 g θ 0 := by
  simp only [latticeReconstruct, latticeSeries, sub_mul]
  exact (summable_lattice_series hf (norm_lattice_char 1 θ 0)).tsum_sub
    (summable_lattice_series hg (norm_lattice_char 1 θ 0))

/-- Reconstructing the symmetrized coefficients gives precisely the real
reaction matrix of the differentiated equations. -/
theorem reconstruct_outgoingReactionCoefficients [DecidableEq ι]
    {a : ℝ} {S : Set (ℝ × ℝ)} {c divT : ProfilePoint → WaveLattice → ℂ}
    {B : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hc : RapidProfile a S c) (hd : RapidProfile a S divT)
    (hB : ∀ i j, RapidProfile a S (B i j)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (i j : ι) :
    (latticeReconstruct 1 (outgoingReactionCoefficients c divT B i j z) θ 0).re =
      outgoingSymmetricReaction (latticeReconstruct 1 (c z) θ 0).re
        (latticeReconstruct 1 (divT z) θ 0).re
        (Matrix.of fun k l ↦ (latticeReconstruct 1 (B k l z) θ 0).re) i j := by
  simp only [outgoingSymmetricReaction, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  unfold outgoingReactionCoefficients
  by_cases hij : i = j
  · have hcd : RapidLattice (fun q ↦ 2 * c z q - divT z q) :=
      ((hc.smul 2).sub hd).slice hz
    have hcdb : RapidLattice (fun q ↦ 2 * c z q - divT z q + B i j z q) :=
      (((hc.smul 2).sub hd).add (hB i j)).slice hz
    have hc₂ : RapidLattice (fun q ↦ 2 * c z q) := (hc.smul 2).slice hz
    have htwo : latticeReconstruct 1 (fun q ↦ 2 * c z q) θ 0 =
        2 * latticeReconstruct 1 (c z) θ 0 := by
      simp only [latticeReconstruct, latticeSeries, mul_assoc, tsum_mul_left]
    simp only [ite_eq_left hij, mul_one]
    rw [reconstruct_add hcdb ((hB j i).slice hz),
      reconstruct_add hcd ((hB i j).slice hz),
      reconstruct_sub hc₂ (hd.slice hz), htwo]
    simp only [two_mul, Complex.add_re, Complex.sub_re]
  · simp only [ite_eq_right hij, mul_zero, zero_add]
    rw [reconstruct_add ((hB i j).slice hz) ((hB j i).slice hz), Complex.add_re]

/-- The real symmetric correction is constructed by applying the normalized
fast temporal primitive to each entry of the reaction's Fourier coefficients. -/
@[expose] def outgoingEnergyCorrection (P : ℕ)
    (M : ι → ι → ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) (θ : ℝ × ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ (layerFastInverse P 1 (M i j) z θ 0).re

/-- Symmetric coefficient entries give a symmetric correction at every point. -/
theorem transpose_outgoingEnergyCorrection (P : ℕ)
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, M i j = M j i) (z : ProfilePoint) (θ : ℝ × ℝ) :
    (outgoingEnergyCorrection P M z θ).transpose = outgoingEnergyCorrection P M z θ := by
  ext i j
  change (layerFastInverse P 1 (M j i) z θ 0).re =
    (layerFastInverse P 1 (M i j) z θ 0).re
  rw [hM j i]

/-- Conjugate symmetry gives a real Fourier primitive before projection to real parts. -/
theorem ofReal_outgoingEnergyCorrection (P : ℕ)
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ} {z : ProfilePoint}
    (hM : ∀ i j, LatticeConjSymmetric (M i j z)) (θ : ℝ × ℝ) (i j : ι) :
    (outgoingEnergyCorrection P M z θ i j : ℂ) = layerFastInverse P 1 (M i j) z θ 0 := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, im_layer_fast_inverse_eq_zero P 1 (hM i j)]

/-- The Fourier reconstruction of each correction entry has zero torus mean. -/
theorem angular_mean_outgoingEnergyCorrection {a : ℝ} {S : Set (ℝ × ℝ)} (P : ℕ)
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (hreal : ∀ i j, LatticeConjSymmetric (M i j z)) (i j : ι) :
    angularMeanComplex (fun θ ↦ (outgoingEnergyCorrection P M z θ i j : ℂ)) = 0 := by
  simp_rw [ofReal_outgoingEnergyCorrection P hreal]
  exact angular_mean_layer_fast_inverse (hM i j) P 1 hz 0

/-- Each correction entry is periodic in both fast angles. -/
theorem periodic_outgoingEnergyCorrection (P : ℕ)
    (M : ι → ι → ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint)
    (θ : ℝ × ℝ) (i j : ι) :
    Function.Periodic (fun t ↦ outgoingEnergyCorrection P M z (t, θ.2) i j) (2 * Real.pi) ∧
    Function.Periodic (fun t ↦ outgoingEnergyCorrection P M z (θ.1, t) i j) (2 * Real.pi) := by
  obtain ⟨h₁, h₂⟩ := layer_fast_inverse_periodic P 1 (M i j) z θ 0
  exact ⟨fun t ↦ congrArg Complex.re (h₁ t), fun t ↦ congrArg Complex.re (h₂ t)⟩

/-- Along the fast temporal flow the correction differentiates to the
symmetric reaction with its angular mean subtracted, entry by entry. -/
theorem hasDerivAt_outgoingEnergyCorrection {a : ℝ} {S : Set (ℝ × ℝ)} {P : ℕ}
    (hP : 0 < P) {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ ↦ outgoingEnergyCorrection P M z
      (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) i j)
      ((latticeReconstruct 1 (M i j z) θ 0).re -
        (angularMeanComplex (fun α ↦ latticeReconstruct 1 (M i j z) α 0)).re) 0 := by
  have h := hasDerivAt_layer_fast_inverse (hM i j) hP 1 hz θ 0
  simpa only [outgoingEnergyCorrection, Function.comp_def, Complex.reCLM_apply, Complex.sub_re]
    using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

/-- A zero-mean entry is canceled in full by the fast derivative. -/
theorem hasDerivAt_outgoingEnergyCorrection_of_mean_zero {a : ℝ} {S : Set (ℝ × ℝ)} {P : ℕ}
    (hP : 0 < P) {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (i j : ι)
    (hmean : angularMeanComplex (fun α ↦ latticeReconstruct 1 (M i j z) α 0) = 0) :
    HasDerivAt (fun t : ℝ ↦ outgoingEnergyCorrection P M z
      (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) i j)
      (latticeReconstruct 1 (M i j z) θ 0).re 0 := by
  simpa only [hmean, Complex.zero_re, sub_zero] using
    hasDerivAt_outgoingEnergyCorrection hP hM hz θ i j

/-- The fast part of transport applied to the energy perturbation `ε K` has the same derivative as
`∂_Ω K`. -/
theorem hasDerivAt_smul_outgoingEnergyCorrection_fastTransport
    {a : ℝ} {S : Set (ℝ × ℝ)} {P : ℕ} (hP : 0 < P) {ε : ℝ} (hε : ε ≠ 0)
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ ↦ ε * outgoingEnergyCorrection P M z
      (θ + (t / ε) • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) i j)
      ((latticeReconstruct 1 (M i j z) θ 0).re -
        (angularMeanComplex (fun α ↦ latticeReconstruct 1 (M i j z) α 0)).re) 0 := by
  have hh := (hasDerivAt_id (0 : ℝ)).div_const ε
  have h := hasDerivAt_outgoingEnergyCorrection hP hM hz θ i j
  have hcomp := (HasDerivAt.comp 0 (by simpa only [id_eq, zero_div] using h) hh).const_mul ε
  convert hcomp using 1
  · rfl
  · field_simp

private theorem norm_reCLM_le_one : ‖Complex.reCLM‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm x

/-- Pointwise mixed fast and slow derivatives of the correction cost the
same slow order and one lattice weight beyond the length of the angular word. -/
theorem norm_mixed_jet_outgoingEnergyCorrection_le {a : ℝ} {S : Set (ℝ × ℝ)}
    (P n : ℕ) (w : List (ℝ × ℝ))
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ × ℝ) (i j : ι) :
    ‖iteratedFDerivWithin ℝ n
      (fun y ↦ (latticeAngularWord w (layerFastInverse P 1 (M i j) y) θ 0).re)
      (profileDomain a) z‖ ≤
      ((P : ℝ) * (w.map (fun u ↦ |u.1| + |u.2|)).prod) *
        ∑' q, latticeWeight q ^ (w.length + 1) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ M i j y q) (profileDomain a) z‖ := by
  have hdiff := contDiffOn_angular_word_layer_fast_inverse (hM i j) P 1 w θ 0 z hz
  have h := Complex.reCLM.norm_iteratedFDerivWithin_comp_left hdiff
    (uniqueDiffOn_profile_domain a) hz (show (n : ℕ∞ω) ≤ ∞ by simp)
  refine h.trans ((mul_le_mul_of_nonneg_right norm_reCLM_le_one (norm_nonneg _)).trans ?_)
  simpa only [one_mul, profileSlowWeight, pow_zero, mul_one] using
    norm_mixed_jet_layer_fast_inverse_le (hM i j) P 1 n 0 0 w hz θ 0

/-- The angular derivative used in the single-letter mixed jet is the actual
directional derivative of the correction along the torus. -/
theorem hasDerivAt_outgoingEnergyCorrection_angular {a : ℝ} {S : Set (ℝ × ℝ)} (P : ℕ)
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ u : ℝ × ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ ↦ outgoingEnergyCorrection P M z (θ + t • u) i j)
      (latticeAngularWord [u] (layerFastInverse P 1 (M i j) z) θ 0).re 0 := by
  have h := hasDerivAt_lattice_series 1 θ u 0 0
    (((hM i j).slice hz).temporal_primitive P)
  have hc : HasDerivAt (fun t : ℝ ↦ layerFastInverse P 1 (M i j) z (θ + t • u) 0)
      (latticeAngularWord [u] (layerFastInverse P 1 (M i j) z) θ 0) 0 := by
    unfold latticeAngularWord latticeDirectionalDeriv
    simpa only [layerFastInverse, latticeReconstruct, latticeAngularWord, mul_zero, add_zero] using
      h.differentiableAt.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc

/-- Applying a mixed jet to chosen slow directions multiplies its bound by
the product of the direction norms. Take `(ε, 0)` in each scaled time slot
and `(0, v)` in each spatial slot. -/
theorem abs_mixed_jet_outgoingEnergyCorrection_apply_le {a : ℝ} {S : Set (ℝ × ℝ)}
    (P n : ℕ) (w : List (ℝ × ℝ)) (v : Fin n → ProfilePoint)
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ × ℝ) (i j : ι) :
    |iteratedFDerivWithin ℝ n
      (fun y ↦ (latticeAngularWord w (layerFastInverse P 1 (M i j) y) θ 0).re)
      (profileDomain a) z v| ≤
      (((P : ℝ) * (w.map (fun u ↦ |u.1| + |u.2|)).prod) *
        ∑' q, latticeWeight q ^ (w.length + 1) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ M i j y q) (profileDomain a) z‖) *
        ∏ k, ‖v k‖ := by
  rw [← Real.norm_eq_abs]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (norm_mixed_jet_outgoingEnergyCorrection_le P n w hM hz θ i j)
      (Finset.prod_nonneg fun k _ ↦ norm_nonneg (v k)))

/-- The slow derivative of the energy perturbation in the unscaled time
direction is controlled by the scaled first Fourier jet of the reaction. -/
theorem abs_time_fderivWithin_outgoingEnergyCorrection_le {a : ℝ} {S : Set (ℝ × ℝ)}
    (P : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ × ℝ) (i j : ι) :
    |fderivWithin ℝ (fun y ↦ ε * outgoingEnergyCorrection P M y θ i j)
      (profileDomain a) z (1, 0)| ≤
      (P : ℝ) * ∑' q, latticeWeight q *
        (ε * ‖iteratedFDerivWithin ℝ 1 (fun y ↦ M i j y q) (profileDomain a) z‖) := by
  have hu := uniqueDiffOn_profile_domain a z hz
  have h := abs_mixed_jet_outgoingEnergyCorrection_apply_le P 1 []
    (fun _ ↦ (ε, 0)) hM hz θ i j
  rw [iteratedFDerivWithin_one_apply hu] at h
  have hv : ((ε, 0) : ProfilePoint) = ε • ((1, 0) : ProfilePoint) := by
    simp [Prod.smul_mk, smul_eq_mul]
  have hd := contDiffOn_angular_word_layer_fast_inverse (hM i j) P 1 [] θ 0
  have hd' : DifferentiableWithinAt ℝ (fun y ↦ outgoingEnergyCorrection P M y θ i j)
      (profileDomain a) z :=
    ((Complex.reCLM.contDiff.comp_contDiffOn hd).differentiableOn (by simp)) z hz
  have hnorm : ‖((ε, 0) : ProfilePoint)‖ = ε := by
    simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hε, hε]
  simp only [latticeAngularWord, List.map_nil, List.prod_nil,
    List.length_nil, zero_add, pow_one, mul_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one, hnorm] at h
  rw [hv, map_smul, smul_eq_mul] at h
  rw [(hd'.hasFDerivWithinAt.const_mul ε).fderivWithin hu]
  change |ε * fderivWithin ℝ (fun y ↦ outgoingEnergyCorrection P M y θ i j)
    (profileDomain a) z (1, 0)| ≤ _
  refine h.trans_eq ?_
  calc
    _ = (P : ℝ) * (∑' q, ε * (latticeWeight q *
        ‖iteratedFDerivWithin ℝ 1 (fun y ↦ M i j y q) (profileDomain a) z‖)) := by
      rw [tsum_mul_left]
      ring
    _ = _ := by
      congr 1
      exact tsum_congr fun q ↦ by ring

/-- The spatial derivative of the corrected cross coefficient has no negative
power of `ε`. Here `d_B = 1 + ε d₁` and `I` is the fixed entry of the identity. -/
theorem hasDerivWithinAt_outgoingCrossCoefficient {ε I d₁' K' x : ℝ} (hε : ε ≠ 0)
    {d₁ K : ℝ → ℝ} {s : Set ℝ}
    (hd : HasDerivWithinAt d₁ d₁' s x) (hK : HasDerivWithinAt K K' s x) :
    HasDerivWithinAt (fun t ↦ ((1 + ε * d₁ t) / ε) * (I + ε * K t))
      (d₁' * (I + ε * K x) + (1 + ε * d₁ x) * K') s x := by
  have h := (((hd.const_mul ε).const_add 1).div_const ε).mul
    ((hK.const_mul ε).const_add I)
  convert h using 1
  field_simp

/-- Pointwise bounds on the correction and the two spatial derivatives
control the differentiated cross coefficient. -/
theorem abs_outgoingCrossCoefficient_derivative_le {ε I d₁ d₁' K K' C D E : ℝ}
    (hε : 0 ≤ ε) (hI : |I| ≤ 1) (hd : |d₁| ≤ D) (hd' : |d₁'| ≤ E)
    (hK : |K| ≤ C) (hK' : |K'| ≤ C) :
    |d₁' * (I + ε * K) + (1 + ε * d₁) * K'| ≤
      E * (1 + ε * C) + (1 + ε * D) * C := by
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    apply mul_le_mul hd' _ (abs_nonneg _) ((abs_nonneg _).trans hd')
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hε]
    exact add_le_add hI (mul_le_mul_of_nonneg_left hK hε)
  · rw [abs_mul]
    apply mul_le_mul _ hK' (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg hε ((abs_nonneg _).trans hd)))
    refine (abs_add_le ..).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hε]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hd hε) _

variable [Fintype ι]

/-- Each fixed jet order has a bound uniform in the slow point, torus point,
and all entries of the differentiated system. -/
theorem exists_uniform_mixed_jet_outgoingEnergyCorrection_bound {a : ℝ} {S : Set (ℝ × ℝ)}
    (P n : ℕ) (w : List (ℝ × ℝ))
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ profileDomain a, ∀ θ i j,
      ‖iteratedFDerivWithin ℝ n
        (fun y ↦ (latticeAngularWord w (layerFastInverse P 1 (M i j) y) θ 0).re)
        (profileDomain a) z‖ ≤ C := by
  choose C hC hbound using fun i j ↦
    exists_norm_mixed_jet_layer_fast_inverse_le (hM i j) P 1 n 0 0 w
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j),
    fun z hz θ i j ↦ ?_⟩
  have hd := contDiffOn_angular_word_layer_fast_inverse (hM i j) P 1 w θ 0 z hz
  have h := Complex.reCLM.norm_iteratedFDerivWithin_comp_left hd
    (uniqueDiffOn_profile_domain a) hz (show (n : ℕ∞ω) ≤ ∞ by simp)
  have hij : C i j ≤ ∑ i, ∑ j, C i j :=
    (Finset.single_le_sum (f := C i) (fun k _ ↦ hC i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, C i j)
        (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hC k l) (Finset.mem_univ i))
  refine h.trans ((mul_le_mul_of_nonneg_right norm_reCLM_le_one (norm_nonneg _)).trans ?_)
  simpa only [one_mul, profileSlowWeight, pow_zero] using (hbound i j z hz θ 0).trans hij

/-- Expansion of the corrected transport and reaction matrix. Here `fast`
is the unscaled fast derivative of the correction and `slow` its derivative
under the order-one part of the transport. -/
theorem outgoing_corrected_reaction_identity [DecidableEq ι] (ε c divT : ℝ)
    (B K fast slow : Matrix ι ι ℝ) :
    let R := c • (1 : Matrix ι ι ℝ) + B
    let G := 1 + ε • K
    fast + ε • slow + divT • G - (G * R + R.transpose * G) =
      fast - outgoingSymmetricReaction c divT B +
        ε • (slow + divT • K - (K * R + R.transpose * K)) := by
  dsimp only
  simp only [outgoingSymmetricReaction, add_mul, mul_add, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, smul_add, smul_sub, sub_smul, mul_smul, two_smul, smul_comm divT ε,
    smul_comm c ε]
  abel

/-- For the constructed correction, the corrected reaction consists of the
negative torus mean and an explicit remainder with a factor of `ε`. -/
theorem outgoing_corrected_reaction_eq [DecidableEq ι]
    {a : ℝ} {S : Set (ℝ × ℝ)} {P : ℕ} (hP : 0 < P) {ε : ℝ} (hε : ε ≠ 0)
    {c divT : ProfilePoint → WaveLattice → ℂ}
    {B : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hc : RapidProfile a S c) (hd : RapidProfile a S divT)
    (hB : ∀ i j, RapidProfile a S (B i j)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (slow : Matrix ι ι ℝ) :
    let M := outgoingReactionCoefficients c divT B
    let K := outgoingEnergyCorrection P M z θ
    let G := 1 + ε • K
    let δ := (latticeReconstruct 1 (divT z) θ 0).re
    let R : Matrix ι ι ℝ := (latticeReconstruct 1 (c z) θ 0).re • (1 : Matrix ι ι ℝ) +
      Matrix.of (fun i j ↦ (latticeReconstruct 1 (B i j z) θ 0).re)
    let fast : Matrix ι ι ℝ := fun i j ↦ deriv (fun t : ℝ ↦ ε *
      outgoingEnergyCorrection P M z (θ + (t / ε) • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))
        i j) 0
    let mean : Matrix ι ι ℝ := fun i j ↦
      (angularMeanComplex (fun α ↦ latticeReconstruct 1 (M i j z) α 0)).re
    fast + ε • slow + δ • G - (G * R + R.transpose * G) =
      -mean + ε • (slow + δ • K - (K * R + R.transpose * K)) := by
  intro M K G δ R fast mean
  have hfast : fast =
      outgoingSymmetricReaction (latticeReconstruct 1 (c z) θ 0).re δ
        (Matrix.of fun i j ↦ (latticeReconstruct 1 (B i j z) θ 0).re) - mean := by
    ext i j
    exact ((hasDerivAt_smul_outgoingEnergyCorrection_fastTransport hP hε
      (rapidProfile_outgoingReactionCoefficients hc hd hB) hz θ i j).deriv).trans
        (congrArg (fun x : ℝ ↦ x - mean i j)
          (reconstruct_outgoingReactionCoefficients hc hd hB hz θ i j))
  dsimp only [G, R]
  rw [outgoing_corrected_reaction_identity ε (latticeReconstruct 1 (c z) θ 0).re δ
    (Matrix.of fun i j ↦ (latticeReconstruct 1 (B i j z) θ 0).re) K fast slow, hfast]
  abel

/-- The quadratic form on the differentiated fields indexed by a finite type. -/
@[expose] def outgoingQuadraticForm (K : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * K i j * u j

/-- A uniform entry bound controls the quadratic form with one cardinality factor. -/
theorem abs_outgoingQuadraticForm_le {K : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ i j, |K i j| ≤ C) (u : ι → ℝ) :
    |outgoingQuadraticForm K u| ≤ (Fintype.card ι : ℝ) * C * ∑ i, u i ^ 2 := by
  unfold outgoingQuadraticForm
  calc
    _ ≤ ∑ i, ∑ j, |u i * K i j * u j| :=
      (Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ i, ∑ j, C * ((u i ^ 2 + u j ^ 2) / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_mul]
      calc
        _ ≤ |u i| * C * |u j| := by
          gcongr
          exact hK i j
        _ = C * (|u i| * |u j|) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hC
          have h := sq_nonneg (|u i| - |u j|)
          rw [sub_sq, sq_abs, sq_abs] at h
          linarith
    _ = _ := by
      simp only [← mul_div_assoc, mul_add, add_div, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div,
        ← Finset.mul_sum]
      ring

/-- For a small correction the quadratic form of the corrected identity lies
between one half and twice the squared Euclidean norm. -/
theorem outgoingQuadraticForm_identity_add_smul_bounds [DecidableEq ι]
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) {K : Matrix ι ι ℝ}
    (hK : ∀ i j, |K i j| ≤ C) (hsmall : ε * ((Fintype.card ι : ℝ) * C) ≤ 1 / 2)
    (u : ι → ℝ) :
    (1 / 2) * (∑ i, u i ^ 2) ≤ outgoingQuadraticForm (1 + ε • K) u ∧
      outgoingQuadraticForm (1 + ε • K) u ≤ 2 * ∑ i, u i ^ 2 := by
  have heq : outgoingQuadraticForm (1 + ε • K) u =
      (∑ i, u i ^ 2) + ε * outgoingQuadraticForm K u := by
    simp only [outgoingQuadraticForm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
  have habs : |ε * outgoingQuadraticForm K u| ≤ (1 / 2) * ∑ i, u i ^ 2 := by
    rw [abs_mul, abs_of_nonneg hε]
    calc
      _ ≤ ε * (((Fintype.card ι : ℝ) * C) * ∑ i, u i ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_outgoingQuadraticForm_le hC hK u) hε
      _ = (ε * ((Fintype.card ι : ℝ) * C)) * ∑ i, u i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hsq
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  rw [heq]
  constructor <;> linarith

/-- The constructed correction has a single smallness threshold over the
whole coefficient domain and every differentiated field. -/
theorem exists_outgoingEnergyCorrection_comparability [DecidableEq ι]
    {a : ℝ} {S : Set (ℝ × ℝ)} (P : ℕ)
    {M : ι → ι → ProfilePoint → WaveLattice → ℂ}
    (hM : ∀ i j, RapidProfile a S (M i j)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Icc (0 : ℝ) ε₀, ∀ z ∈ profileDomain a, ∀ θ u,
      (1 / 2) * (∑ i, u i ^ 2) ≤
          outgoingQuadraticForm (1 + ε • outgoingEnergyCorrection P M z θ) u ∧
        outgoingQuadraticForm (1 + ε • outgoingEnergyCorrection P M z θ) u ≤
          2 * ∑ i, u i ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_mixed_jet_outgoingEnergyCorrection_bound P 0 [] hM
  let A := (Fintype.card ι : ℝ) * C
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hC
  have hden : 0 < 2 * (A + 1) := by positivity
  refine ⟨1 / (2 * (A + 1)), one_div_pos.mpr hden, fun ε hε z hz θ u ↦ ?_⟩
  apply outgoingQuadraticForm_identity_add_smul_bounds hε.1 hC _ _ u
  · intro i j
    simpa only [norm_iteratedFDerivWithin_zero, latticeAngularWord, Real.norm_eq_abs,
      outgoingEnergyCorrection] using hb z hz θ i j
  · change ε * A ≤ 1 / 2
    calc
      _ ≤ ε * (A + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.1
      _ ≤ 1 / (2 * (A + 1)) * (A + 1) :=
        mul_le_mul_of_nonneg_right hε.2 (add_nonneg hA zero_le_one)
      _ = 1 / 2 := by field_simp

/-- The same pointwise comparison holds for the full velocity and
spatial-component energy, with the positive time weight on the velocity. -/
theorem outgoing_energy_density_bounds {ν : Type*} [Fintype ν]
    {G : Matrix ι ι ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hG : ∀ u : ι → ℝ, (1 / 2) * (∑ i, u i ^ 2) ≤ outgoingQuadraticForm G u ∧
        outgoingQuadraticForm G u ≤ 2 * ∑ i, u i ^ 2)
    (W : ι → ℝ) (V : ν → ι → ℝ) :
    (1 / 2) * (A * (∑ i, W i ^ 2) + ∑ k, ∑ i, V k i ^ 2) ≤
      A * outgoingQuadraticForm G W + ∑ k, outgoingQuadraticForm G (V k) ∧
    A * outgoingQuadraticForm G W + ∑ k, outgoingQuadraticForm G (V k) ≤
      2 * (A * (∑ i, W i ^ 2) + ∑ k, ∑ i, V k i ^ 2) := by
  constructor
  · rw [mul_add, mul_left_comm (1 / 2) A]
    exact add_le_add (mul_le_mul_of_nonneg_left (hG W).1 hA)
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ (hG (V k)).1)
  · rw [mul_add, mul_left_comm (2 : ℝ) A]
    exact add_le_add (mul_le_mul_of_nonneg_left (hG W).2 hA)
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ (hG (V k)).2)

end

end NLW
