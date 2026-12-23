module

public import NLW.Angular.LayerFirst

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Zero-mean fast temporal inversion in the layer

The same temporal multiplier used for the first layer correction acts on
arbitrary rapid sources. Its small divisor costs one lattice weight. An
angular derivative costs one additional weight, with no increase in the
order of the slow within-jet.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The normalized fast primitive of a slow profile. Taking the axial coordinate
to be zero gives the torus trace used in the layer. -/
@[expose] noncomputable def layerFastInverse (P d : ℕ)
    (f : ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint) : (ℝ × ℝ) → ℝ → ℂ :=
  latticeReconstruct d (latticeTemporalPrimitive P (f z))

/-- The fast primitive has zero normalized torus mean at each slow point. -/
theorem angular_mean_layer_fast_inverse {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (P d : ℕ)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (x : ℝ) :
    angularMeanComplex (fun θ ↦ layerFastInverse P d f z θ x) = 0 := by
  rw [layerFastInverse, angular_mean_complex_lattice_reconstruct
    ((hf.slice hz).temporal_primitive P) d 0 x]
  have hzero : (fun q : WaveLattice ↦
      if q.1 = 0 then latticeTemporalPrimitive P (f z) q else 0) = 0 := by
    funext q
    split
    · exact lattice_temporal_primitive_eq_zero P (f z) ‹q.1 = 0›
    · rfl
  rw [hzero, latticeReconstruct, lattice_series_zero]

/-- The fast temporal derivative of the normalized primitive is the source
with its torus mean removed. -/
theorem temporal_deriv_layer_fast_inverse {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    {P : ℕ} (hP : 0 < P) (d : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (x : ℝ) :
    latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
      (layerFastInverse P d f z) θ x =
      latticeReconstruct d (f z) θ x -
        angularMeanComplex (fun α ↦ latticeReconstruct d (f z) α x) :=
  temporal_deriv_lattice_temporal_primitive hP d (hf.slice hz) θ x

/-- On zero-mean sources the normalized primitive is a right inverse of the
fast temporal derivative. -/
theorem temporal_deriv_layer_fast_inverse_of_mean_zero {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    {P : ℕ} (hP : 0 < P) (d : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (x : ℝ)
    (hmean : angularMeanComplex (fun α ↦ latticeReconstruct d (f z) α x) = 0) :
    latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
      (layerFastInverse P d f z) θ x = latticeReconstruct d (f z) θ x := by
  rw [temporal_deriv_layer_fast_inverse hf hP d hz, hmean, sub_zero]

/-- Along the fast flow, the primitive has derivative given by the oscillatory
part of the source. -/
theorem hasDerivAt_layer_fast_inverse {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    {P : ℕ} (hP : 0 < P) (d : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ layerFastInverse P d f z
        (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) x)
      (latticeReconstruct d (f z) θ x -
        angularMeanComplex (fun α ↦ latticeReconstruct d (f z) α x)) 0 := by
  rw [← temporal_deriv_layer_fast_inverse hf hP d hz]
  have h := hasDerivAt_lattice_series d θ (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))
    x 0 ((hf.slice hz).temporal_primitive P)
  unfold latticeDirectionalDeriv
  simpa only [layerFastInverse, latticeReconstruct, mul_zero, add_zero] using
    h.differentiableAt.hasDerivAt

/-- The primitive has period two pi in each fast coordinate. -/
theorem layer_fast_inverse_periodic (P d : ℕ) (f : ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) (θ : ℝ × ℝ) (x : ℝ) :
    Function.Periodic (fun t ↦ layerFastInverse P d f z (t, θ.2) x) (2 * Real.pi) ∧
    Function.Periodic (fun t ↦ layerFastInverse P d f z (θ.1, t) x) (2 * Real.pi) := by
  constructor
  · intro t
    exact tsum_congr fun q ↦ congrArg (latticeTemporalPrimitive P (f z) q * ·)
      (lattice_char_periodic_fst d θ.2 x q t)
  · intro t
    exact tsum_congr fun q ↦ congrArg (latticeTemporalPrimitive P (f z) q * ·)
      (lattice_char_periodic_snd d θ.1 x q t)

/-- Conjugate-symmetric source coefficients give a real-valued primitive. -/
theorem im_layer_fast_inverse_eq_zero (P d : ℕ) {f : ProfilePoint → WaveLattice → ℂ}
    {z : ProfilePoint} (hf : LatticeConjSymmetric (f z)) (θ : ℝ × ℝ) (x : ℝ) :
    (layerFastInverse P d f z θ x).im = 0 :=
  (hf.temporal_primitive P).im_reconstruct d θ x

/-- The temporal inverse multiplier has growth of order one, including on the
kernel where the multiplier is zero. -/
theorem norm_lattice_temporal_primitive_one_le (P : ℕ) (q : WaveLattice) :
    ‖latticeTemporalPrimitive P 1 q‖ ≤ (P : ℝ) * latticeWeight q := by
  have hh : quadHeight q.1 ≤ latticeWeight q :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (by unfold quadHeight; positivity))
  rw [latticeTemporalPrimitive, Pi.one_apply, one_div, norm_inv, Complex.norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_inv]
  exact (abs_inv_quadratic_temporal_frequency_le q.1 P).trans
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg P))

/-- The Fourier multiplier for an ordered word of fast angular derivatives. -/
@[expose] noncomputable def latticeAngularWordMultiplier
    (d : ℕ) (w : List (ℝ × ℝ)) (q : WaveLattice) : ℂ :=
  (w.map (fun u ↦ latticeCharDerivativeMultiplier d u 0 q)).prod

private theorem norm_lattice_angular_word_multiplier_le (d : ℕ)
    (w : List (ℝ × ℝ)) (q : WaveLattice) :
    ‖latticeAngularWordMultiplier d w q‖ ≤
      (w.map (fun u ↦ |u.1| + |u.2|)).prod * latticeWeight q ^ w.length := by
  induction w with
  | nil =>
    simp only [latticeAngularWordMultiplier, List.map_nil, List.prod_nil, norm_one,
      List.length_nil, pow_zero, mul_one, le_refl]
  | cons u w ih =>
    simp only [latticeAngularWordMultiplier, List.map_cons, List.prod_cons, List.length_cons,
      Complex.norm_mul, pow_succ] at *
    have hu := norm_lattice_char_derivative_multiplier_le d u 0 q
    simp only [zero_div, abs_zero, add_zero] at hu
    calc
      _ ≤ ((|u.1| + |u.2|) * latticeWeight q) *
          ((w.map (fun v ↦ |v.1| + |v.2|)).prod * latticeWeight q ^ w.length) :=
        mul_le_mul hu ih (norm_nonneg _)
          (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (zero_le_one.trans (one_le_lattice_weight q)))
      _ = _ := by ac_rfl

private theorem lattice_angular_word_reconstruct_rapid {f : WaveLattice → ℂ}
    (hf : RapidLattice f) (d : ℕ) (w : List (ℝ × ℝ)) :
    latticeAngularWord w (latticeReconstruct d f) =
      latticeReconstruct d (fun q ↦ latticeAngularWordMultiplier d w q * f q) := by
  induction w with
  | nil => simp only [latticeAngularWord, latticeAngularWordMultiplier,
      List.map_nil, List.prod_nil, one_mul]
  | cons u w ih =>
    rw [latticeAngularWord, ih, lattice_directional_deriv_reconstruct]
    · simp only [latticeAngularWordMultiplier, List.map_cons, List.prod_cons, mul_assoc]
    · exact hf.mul_multiplier (norm_lattice_angular_word_multiplier_le d w)

/-- Applying a fast angular word to the primitive multiplies each Fourier mode
by the product of the angular symbols. -/
theorem lattice_angular_word_layer_fast_inverse {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (P d : ℕ)
    (w : List (ℝ × ℝ)) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    latticeAngularWord w (layerFastInverse P d f z) =
      latticeReconstruct d (fun q ↦
        latticeAngularWordMultiplier d w q * latticeTemporalPrimitive P (f z) q) :=
  lattice_angular_word_reconstruct_rapid ((hf.slice hz).temporal_primitive P) d w

private noncomputable def layerFastWordMultiplier (P d : ℕ)
    (w : List (ℝ × ℝ)) (q : WaveLattice) : ℂ :=
  latticeAngularWordMultiplier d w q * latticeTemporalPrimitive P 1 q

private theorem layer_fast_word_multiplier_mul (P d : ℕ) (w : List (ℝ × ℝ))
    (f : WaveLattice → ℂ) (q : WaveLattice) :
    layerFastWordMultiplier P d w q * f q =
      latticeAngularWordMultiplier d w q * latticeTemporalPrimitive P f q := by
  simp only [layerFastWordMultiplier, latticeTemporalPrimitive, Pi.one_apply,
    div_eq_inv_mul, mul_one, mul_assoc]

private theorem norm_layer_fast_word_multiplier_le (P d : ℕ)
    (w : List (ℝ × ℝ)) (q : WaveLattice) :
    ‖layerFastWordMultiplier P d w q‖ ≤
      ((P : ℝ) * (w.map (fun u ↦ |u.1| + |u.2|)).prod) * latticeWeight q ^ (w.length + 1) := by
  rw [layerFastWordMultiplier, Complex.norm_mul, pow_succ]
  calc
    _ ≤ ((w.map (fun u ↦ |u.1| + |u.2|)).prod * latticeWeight q ^ w.length) *
        ((P : ℝ) * latticeWeight q) :=
      mul_le_mul (norm_lattice_angular_word_multiplier_le d w q)
        (norm_lattice_temporal_primitive_one_le P q) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_lattice_angular_word_multiplier_le d w q))
    _ = _ := by ac_rfl

private theorem rapid_profile_layer_fast_word {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (P d : ℕ) (w : List (ℝ × ℝ)) :
    RapidProfile a S (fun z q ↦ layerFastWordMultiplier P d w q * f z q) :=
  hf.mul_multiplier (norm_layer_fast_word_multiplier_le P d w)

/-- The inverse followed by any finite fast angular word still has a rapid
coefficient profile, with the same slow weights. -/
theorem RapidProfile.angular_word_temporal_primitive {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (P d : ℕ)
    (w : List (ℝ × ℝ)) :
    RapidProfile a S (fun z q ↦
      latticeAngularWordMultiplier d w q * latticeTemporalPrimitive P (f z) q) := by
  simpa only [layer_fast_word_multiplier_mul] using rapid_profile_layer_fast_word hf P d w

private theorem eqOn_angular_word_layer_fast_inverse {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (P d : ℕ)
    (w : List (ℝ × ℝ)) (θ : ℝ × ℝ) (x : ℝ) :
    EqOn (fun y ↦ latticeAngularWord w (layerFastInverse P d f y) θ x)
      (fun y ↦ latticeReconstruct d (fun q ↦ layerFastWordMultiplier P d w q * f y q) θ x)
      (profileDomain a) := by
  intro y hy
  change latticeAngularWord w (layerFastInverse P d f y) θ x =
    latticeReconstruct d (fun q ↦ layerFastWordMultiplier P d w q * f y q) θ x
  rw [lattice_angular_word_layer_fast_inverse hf P d w hy]
  simp only [layer_fast_word_multiplier_mul]

/-- With the fast coordinates fixed, each angular word of the primitive is
smooth on the closed slow half-space. -/
theorem contDiffOn_angular_word_layer_fast_inverse {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (P d : ℕ)
    (w : List (ℝ × ℝ)) (θ : ℝ × ℝ) (x : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ latticeAngularWord w (layerFastInverse P d f z) θ x)
      (profileDomain a) := by
  apply (hasFTaylorSeriesUpToOn_reconstruct_slow (rapid_profile_layer_fast_word hf P d w)
    d θ x).contDiffOn.congr (eqOn_angular_word_layer_fast_inverse hf P d w θ x)

/-- A weighted mixed jet is bounded by a weighted summable Fourier norm of the
source at the same slow order. The exponent is the number of fast derivatives
plus one for the temporal small divisor. -/
theorem norm_mixed_jet_layer_fast_inverse_le {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (P d n b c : ℕ) (w : List (ℝ × ℝ)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ × ℝ) (x : ℝ) :
    profileSlowWeight S b c z *
        ‖iteratedFDerivWithin ℝ n
          (fun y ↦ latticeAngularWord w (layerFastInverse P d f y) θ x)
          (profileDomain a) z‖ ≤
      ((P : ℝ) * (w.map (fun u ↦ |u.1| + |u.2|)).prod) *
        ∑' q, (latticeWeight q ^ (w.length + 1) * profileSlowWeight S b c z) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ := by
  let K := (P : ℝ) * (w.map (fun u ↦ |u.1| + |u.2|)).prod
  let W := profileSlowWeight S b c z
  let g : ProfilePoint → WaveLattice → ℂ :=
    fun y q ↦ layerFastWordMultiplier P d w q * f y q
  have hg : RapidProfile a S g := rapid_profile_layer_fast_word hf P d w
  let J := fun q ↦ iteratedFDerivWithin ℝ n
    (fun y ↦ g y q * latticeChar d θ x q) (profileDomain a) z
  let M := fun q ↦ (latticeWeight q ^ (w.length + 1) * W) *
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight S b c z)
  have hJnorm (q : WaveLattice) : ‖J q‖ =
      ‖iteratedFDerivWithin ℝ n (fun y ↦ g y q) (profileDomain a) z‖ := by
    have hterm : (fun y ↦ g y q * latticeChar d θ x q) =
        fun y ↦ latticeChar d θ x q * g y q := funext fun _ ↦ mul_comm _ _
    dsimp only [J]
    rw [hterm, hg.iteratedFDerivWithin_multiplier _ n q hz, norm_smul,
      norm_lattice_char, one_mul]
  have hJsum : Summable J := by
    apply Summable.of_norm
    simpa only [hJnorm, profileSlowWeight, pow_zero, one_mul] using
      hg.summable_weighted_jet n 0 0 0 hz
  have hJ (q : WaveLattice) : W * ‖J q‖ ≤ K * M q := by
    rw [hJnorm]
    change W * ‖iteratedFDerivWithin ℝ n (fun y ↦
      layerFastWordMultiplier P d w q * f y q) (profileDomain a) z‖ ≤ _
    rw [hf.iteratedFDerivWithin_multiplier _ n q hz, norm_smul]
    calc
      _ ≤ W * ((K * latticeWeight q ^ (w.length + 1)) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_layer_fast_word_multiplier_le P d w q)
            (norm_nonneg _)) hW
      _ = _ := by dsimp only [M]; ac_rfl
  have hM : Summable (fun q ↦ K * M q) :=
    (hf.summable_weighted_jet n (w.length + 1) b c hz).mul_left K
  rw [iteratedFDerivWithin_congr (eqOn_angular_word_layer_fast_inverse hf P d w θ x) hz n,
    ← (hasFTaylorSeriesUpToOn_reconstruct_slow hg d θ x).eq_iteratedFDerivWithin_of_uniqueDiffOn
      (m := n) (by simp) (uniqueDiffOn_profile_domain a) hz]
  change W * ‖∑' q, J q‖ ≤ K * ∑' q, M q
  rw [← tsum_mul_left, ← norm_smul_of_nonneg hW, ← hJsum.tsum_const_smul W]
  exact tsum_of_norm_bounded hM.hasSum fun q ↦ by rw [norm_smul_of_nonneg hW]; exact hJ q

/-- Mixed slow and fast jets satisfy uniform bounds with any prescribed slow
time and spatial weights, with a constant independent of the angles. -/
theorem exists_norm_mixed_jet_layer_fast_inverse_le {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (P d n b c : ℕ) (w : List (ℝ × ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ profileDomain a, ∀ θ x,
      profileSlowWeight S b c z *
        ‖iteratedFDerivWithin ℝ n
          (fun y ↦ latticeAngularWord w (layerFastInverse P d f y) θ x)
          (profileDomain a) z‖ ≤ C := by
  obtain ⟨B, hB⟩ := hf.bounded_weighted_jet_sum n (w.length + 1) b c
  let K := (P : ℝ) * (w.map (fun u ↦ |u.1| + |u.2|)).prod
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg P) (List.prod_nonneg (by
    intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)))
  refine ⟨K * max B 0, mul_nonneg hK (le_max_right _ _), fun z hz θ x ↦ ?_⟩
  exact (norm_mixed_jet_layer_fast_inverse_le hf P d n b c w hz θ x).trans
    (mul_le_mul_of_nonneg_left ((hB z hz).trans (le_max_left _ _)) hK)

private theorem iteratedFDerivWithin_reconstruct_apply {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (d n : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (v : Fin n → ProfilePoint) (θ : ℝ × ℝ) (x : ℝ) :
    iteratedFDerivWithin ℝ n (fun y ↦ latticeReconstruct d (f y) θ x)
      (profileDomain a) z v =
      latticeReconstruct d
        (fun q ↦ iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z v) θ x := by
  let J := fun q ↦ iteratedFDerivWithin ℝ n (fun y ↦ f y q * latticeChar d θ x q)
    (profileDomain a) z
  have hJ (q : WaveLattice) : J q = latticeChar d θ x q •
      iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z := by
    have he : (fun y ↦ f y q * latticeChar d θ x q) =
        fun y ↦ latticeChar d θ x q * f y q := funext fun _ ↦ mul_comm _ _
    dsimp only [J]
    rw [he, hf.iteratedFDerivWithin_multiplier _ n q hz]
  have hsum : Summable J := by
    apply Summable.of_norm
    simpa only [hJ, norm_smul, norm_lattice_char, profileSlowWeight, pow_zero, one_mul] using
      hf.summable_weighted_jet n 0 0 0 hz
  rw [← (hasFTaylorSeriesUpToOn_reconstruct_slow hf d θ x).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by simp) (uniqueDiffOn_profile_domain a) hz]
  change ContinuousMultilinearMap.apply ℝ _ ℂ v (∑' q, J q) = _
  rw [ContinuousLinearMap.map_tsum _ hsum]
  exact tsum_congr fun q ↦ by
    change J q v =
      iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z v * latticeChar d θ x q
    rw [hJ, smul_apply, smul_eq_mul, mul_comm]

/-- Evaluated slow jets commute with both the normalized temporal inverse and
any ordered word of fast angular derivatives. -/
theorem mixed_jet_layer_fast_inverse_eq_of_coeff_jet {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (P d n : ℕ) (w : List (ℝ × ℝ)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (v : Fin n → ProfilePoint) (θ : ℝ × ℝ) (x : ℝ) :
    iteratedFDerivWithin ℝ n (fun y ↦ latticeAngularWord w (layerFastInverse P d f y) θ x)
      (profileDomain a) z v =
      latticeAngularWord w (latticeReconstruct d (latticeTemporalPrimitive P
        (fun q ↦ iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z v))) θ x := by
  let j : WaveLattice → ℂ :=
    fun q ↦ iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z v
  have hj : RapidLattice j := by
    apply rapid_lattice_iff_weighted_bounded.mpr
    intro k
    obtain ⟨B, hB⟩ := hf.2 n k 0 0
    refine ⟨B * (∏ i, ‖v i‖), fun q ↦ ?_⟩
    have hle := (iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z).le_opNorm v
    have hweight := pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) k
    calc
      latticeWeight q ^ k * ‖j q‖ ≤ latticeWeight q ^ k * _ :=
        mul_le_mul_of_nonneg_left hle hweight
      _ ≤ B * (∏ i, ‖v i‖) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ ↦ norm_nonneg (v i))
        simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hB z hz q
  rw [iteratedFDerivWithin_congr (eqOn_angular_word_layer_fast_inverse hf P d w θ x) hz n,
    iteratedFDerivWithin_reconstruct_apply (rapid_profile_layer_fast_word hf P d w) d n hz,
    lattice_angular_word_reconstruct_rapid (hj.temporal_primitive P) d w]
  congr 1
  funext q
  rw [hf.iteratedFDerivWithin_multiplier _ n q hz, smul_apply, smul_eq_mul]
  exact layer_fast_word_multiplier_mul P d w j q

/-- Any angular word commutes with an evaluated slow within-jet of the fast
primitive, including at the boundary of the slow domain. -/
theorem lattice_angular_word_iteratedFDerivWithin_layer_fast_inverse {a : ℝ}
    {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (P d n : ℕ) (w : List (ℝ × ℝ)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (v : Fin n → ProfilePoint) (θ : ℝ × ℝ) (x : ℝ) :
    latticeAngularWord w (fun α t ↦ iteratedFDerivWithin ℝ n
      (fun y ↦ layerFastInverse P d f y α t) (profileDomain a) z v) θ x =
      iteratedFDerivWithin ℝ n (fun y ↦ latticeAngularWord w (layerFastInverse P d f y) θ x)
        (profileDomain a) z v := by
  have h := funext fun α ↦ funext fun t ↦
    mixed_jet_layer_fast_inverse_eq_of_coeff_jet hf P d n [] hz v α t
  simp only [latticeAngularWord] at h
  rw [h, mixed_jet_layer_fast_inverse_eq_of_coeff_jet hf P d n w hz v θ x]

end NLW
