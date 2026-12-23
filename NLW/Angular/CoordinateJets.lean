module

public import NLW.Angular.ProfileJets

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FinCases

/-! # Coordinate jets of slow profiles

The slow parameter space carries the product max norm. Evaluating a multilinear jet
on the coordinate vectors costs at most its operator norm. Conversely, expanding
every argument in coordinates bounds the operator norm by three to the order times
a common bound for the coordinate evaluations.
-/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- The time, first spatial, and second spatial coordinate vectors, in that order. -/
@[expose] def profileCoordinateVector : Fin 3 → ProfilePoint :=
  ![(1, (0, 0)), (0, (1, 0)), (0, (0, 1))]

/-- A coordinate word is indexed from the outermost derivative to the innermost. -/
abbrev ProfileCoordinateWord (n : ℕ) := Fin n → Fin 3

/-- Each coordinate vector has unit norm in the product max norm. -/
theorem norm_profile_coordinate_vector (i : Fin 3) :
    ‖profileCoordinateVector i‖ = 1 := by
  fin_cases i <;> simp [profileCoordinateVector, Prod.norm_def]

private def coordinate (z : ProfilePoint) : Fin 3 → ℝ :=
  ![z.1, z.2.1, z.2.2]

private theorem norm_coordinate_le (z : ProfilePoint) (i : Fin 3) :
    ‖coordinate z i‖ ≤ ‖z‖ := by
  fin_cases i
  · exact norm_fst_le z
  · exact (norm_fst_le z.2).trans (norm_snd_le z)
  · exact (norm_snd_le z.2).trans (norm_snd_le z)

private theorem sum_coordinate_smul (z : ProfilePoint) :
    (∑ i, coordinate z i • profileCoordinateVector i) = z := by
  rw [Fin.sum_univ_three]
  rcases z with ⟨t, x, y⟩
  simp [coordinate, profileCoordinateVector, Prod.smul_mk, Prod.mk_add_mk]

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Evaluating on any coordinate word is bounded by the operator norm. -/
theorem norm_coordinate_word_le {n : ℕ}
    (L : ProfilePoint [×n]→L[ℝ] F) (w : ProfileCoordinateWord n) :
    ‖L (fun i ↦ profileCoordinateVector (w i))‖ ≤ ‖L‖ := by
  simpa only [norm_profile_coordinate_vector, Finset.prod_const_one, mul_one] using
    L.le_opNorm (fun i ↦ profileCoordinateVector (w i))

/-- A common bound on coordinate-word evaluations controls the operator norm with
a factor of `3^n`, the number of words of length `n`. -/
theorem opNorm_le_three_pow_mul_of_coordinate_word_bounds {n : ℕ}
    (L : ProfilePoint [×n]→L[ℝ] F) {C : ℝ}
    (hC : ∀ w : ProfileCoordinateWord n, ‖L (fun i ↦ profileCoordinateVector (w i))‖ ≤ C) :
    ‖L‖ ≤ (3 : ℝ)^n * C := by
  have hC₀ := (norm_nonneg _).trans (hC (fun _ ↦ 0))
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg 3) _) hC₀)
  intro m
  have hexpand : L m = ∑ w : ProfileCoordinateWord n,
      (∏ i, coordinate (m i) (w i)) • L (fun i ↦ profileCoordinateVector (w i)) := by
    calc
      L m = L (fun i ↦ ∑ j, coordinate (m i) j • profileCoordinateVector j) := by
        simp only [sum_coordinate_smul]
      _ = ∑ w : ProfileCoordinateWord n, L (fun i ↦ coordinate (m i) (w i) •
          profileCoordinateVector (w i)) :=
        L.toMultilinearMap.map_sum (fun i j ↦ coordinate (m i) j • profileCoordinateVector j)
      _ = _ := Finset.sum_congr rfl fun w _ ↦ L.toMultilinearMap.map_smul_univ _ _
  rw [hexpand]
  calc
    _ ≤ ∑ w : ProfileCoordinateWord n,
        ‖(∏ i, coordinate (m i) (w i)) • L (fun i ↦ profileCoordinateVector (w i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _w : ProfileCoordinateWord n, (∏ i, ‖m i‖) * C := by
      apply Finset.sum_le_sum
      intro w _
      rw [norm_smul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
        (fun i _ ↦ norm_coordinate_le (m i) (w i))) (hC w)
        (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
    _ = ((3 : ℝ)^n * C) * ∏ i, ‖m i‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ac_rfl

/-- Successive within directional derivatives, with the first direction acting outermost. -/
@[expose] noncomputable def directionalWordWithin (s : Set ProfilePoint)
    (f : ProfilePoint → F) : (n : ℕ) → (Fin n → ProfilePoint) → ProfilePoint → F
  | 0, _ => f
  | n + 1, v => fun z ↦ fderivWithin ℝ (directionalWordWithin s f n (Fin.tail v)) s z (v 0)

/-- Successive within derivatives along the coordinate vectors of a word. -/
@[expose] noncomputable def coordinateWordWithin (s : Set ProfilePoint)
    (f : ProfilePoint → F) {n : ℕ} (w : ProfileCoordinateWord n) : ProfilePoint → F :=
  directionalWordWithin s f n (fun i ↦ profileCoordinateVector (w i))

/-- On a set of unique differentiation, a successive directional derivative
is evaluation of the actual within Fréchet jet on the same tuple. -/
theorem directional_word_within_eq_iteratedFDerivWithin
    {s : Set ProfilePoint} {f : ProfilePoint → F}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) {n : ℕ}
    (v : Fin n → ProfilePoint) {z : ProfilePoint} (hz : z ∈ s) :
    directionalWordWithin s f n v z = iteratedFDerivWithin ℝ n f s z v := by
  induction n generalizing z with
  | zero => rw [directionalWordWithin, iteratedFDerivWithin_zero_apply]
  | succ n ih =>
    have hEq : Set.EqOn (directionalWordWithin s f n (Fin.tail v))
        (fun y ↦ iteratedFDerivWithin ℝ n f s y (Fin.tail v)) s :=
      fun _ hy ↦ ih (Fin.tail v) hy
    have hd := hf.differentiableOn_iteratedFDerivWithin (m := n) (by simp) hs z hz
    change fderivWithin ℝ (directionalWordWithin s f n (Fin.tail v)) s z (v 0) = _
    rw [fderivWithin_congr' hEq hz,
      fderivWithin_continuousMultilinear_apply_const (hs z hz) hd,
      iteratedFDerivWithin_succ_apply_left]
    rfl

/-- The coordinate-word derivative evaluates the actual within Fréchet jet. -/
theorem coordinate_word_within_eq_iteratedFDerivWithin
    {s : Set ProfilePoint} {f : ProfilePoint → F}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) {n : ℕ}
    (w : ProfileCoordinateWord n) {z : ProfilePoint} (hz : z ∈ s) :
    coordinateWordWithin s f w z =
      iteratedFDerivWithin ℝ n f s z (fun i ↦ profileCoordinateVector (w i)) :=
  directional_word_within_eq_iteratedFDerivWithin hs hf _ hz

/-- A real continuous linear map commutes with coordinate-word differentiation.
In particular, this applies to the real and imaginary parts of complex profiles. -/
theorem coordinate_word_within_comp_clm
    {s : Set ProfilePoint} {f : ProfilePoint → F} (A : F →L[ℝ] G)
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) {n : ℕ}
    (w : ProfileCoordinateWord n) {z : ProfilePoint} (hz : z ∈ s) :
    coordinateWordWithin s (A ∘ f) w z = A (coordinateWordWithin s f w z) := by
  rw [coordinate_word_within_eq_iteratedFDerivWithin hs (hf.continuousLinearMap_comp A) w hz,
    coordinate_word_within_eq_iteratedFDerivWithin hs hf w hz,
    A.iteratedFDerivWithin_comp_left (hf.contDiffWithinAt hz) hs hz (by simp)]
  rfl

/-- Coordinate derivatives of the real part are the real parts of the complex
coordinate derivatives, with all differentiation over `ℝ`. -/
theorem coordinate_word_within_re
    {s : Set ProfilePoint} {f : ProfilePoint → ℂ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) {n : ℕ}
    (w : ProfileCoordinateWord n) {z : ProfilePoint} (hz : z ∈ s) :
    coordinateWordWithin s (fun y ↦ (f y).re) w z = (coordinateWordWithin s f w z).re :=
  coordinate_word_within_comp_clm Complex.reCLM hs hf w hz

/-- Coordinate derivatives of the imaginary part are the imaginary parts of the
complex coordinate derivatives, with all differentiation over `ℝ`. -/
theorem coordinate_word_within_im
    {s : Set ProfilePoint} {f : ProfilePoint → ℂ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) {n : ℕ}
    (w : ProfileCoordinateWord n) {z : ProfilePoint} (hz : z ∈ s) :
    coordinateWordWithin s (fun y ↦ (f y).im) w z = (coordinateWordWithin s f w z).im :=
  coordinate_word_within_comp_clm Complex.imCLM hs hf w hz

/-- On the closed profile half-space, every successive coordinate derivative is
bounded by the actual within-jet norm, including on the initial slice. -/
theorem norm_coordinate_word_within_le {a : ℝ} {f : ProfilePoint → F}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {n : ℕ} (w : ProfileCoordinateWord n)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    ‖coordinateWordWithin (profileDomain a) f w z‖ ≤
      ‖iteratedFDerivWithin ℝ n f (profileDomain a) z‖ := by
  rw [coordinate_word_within_eq_iteratedFDerivWithin (uniqueDiffOn_profile_domain a) hf w hz]
  exact norm_coordinate_word_le _ w

/-- A common pointwise weighted bound on successive coordinate derivatives controls
the weighted within-jet norm on the profile half-space with loss `3^n`.
The weight may vanish and may be chosen independently at each point. -/
theorem mul_norm_iteratedFDerivWithin_le_three_pow_mul_of_coordinate_word_bounds
    {a : ℝ} {f : ProfilePoint → F} (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    {n : ℕ} {z : ProfilePoint} (hz : z ∈ profileDomain a) {W C : ℝ} (hW : 0 ≤ W)
    (hC : ∀ w : ProfileCoordinateWord n, W * ‖coordinateWordWithin (profileDomain a) f w z‖ ≤ C) :
    W * ‖iteratedFDerivWithin ℝ n f (profileDomain a) z‖ ≤ (3 : ℝ)^n * C := by
  have h := opNorm_le_three_pow_mul_of_coordinate_word_bounds
    (W • iteratedFDerivWithin ℝ n f (profileDomain a) z) (C := C) (by
      intro w
      rw [smul_apply, norm_smul, Real.norm_of_nonneg hW,
        ← coordinate_word_within_eq_iteratedFDerivWithin (uniqueDiffOn_profile_domain a)
          hf w hz]
      exact hC w)
  rwa [norm_smul, Real.norm_of_nonneg hW] at h

/-- Real and imaginary word bounds give a bound for the complex Fréchet jet
with the same weight and loss `3^n` on the sum of their constants. -/
theorem mul_norm_iteratedFDerivWithin_le_of_re_im_coordinate_word_bounds
    {a : ℝ} {f : ProfilePoint → ℂ} (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    {n : ℕ} {z : ProfilePoint} (hz : z ∈ profileDomain a) {W R I : ℝ} (hW : 0 ≤ W)
    (hR : ∀ w : ProfileCoordinateWord n,
      W * |coordinateWordWithin (profileDomain a) (fun y ↦ (f y).re) w z| ≤ R)
    (hI : ∀ w : ProfileCoordinateWord n,
      W * |coordinateWordWithin (profileDomain a) (fun y ↦ (f y).im) w z| ≤ I) :
    W * ‖iteratedFDerivWithin ℝ n f (profileDomain a) z‖ ≤ (3 : ℝ)^n * (R + I) := by
  apply mul_norm_iteratedFDerivWithin_le_three_pow_mul_of_coordinate_word_bounds hf hz hW
  intro w
  have hR' := hR w
  have hI' := hI w
  rw [coordinate_word_within_re (uniqueDiffOn_profile_domain a) hf w hz] at hR'
  rw [coordinate_word_within_im (uniqueDiffOn_profile_domain a) hf w hz] at hI'
  exact (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hW).trans
    (by rw [mul_add]; exact add_le_add hR' hI')

private theorem profile_weight_nonneg (S : Set (ℝ × ℝ)) (q : WaveLattice)
    (j b c : ℕ) (z : ProfilePoint) :
    0 ≤ latticeWeight q ^ j * profileSlowWeight S b c z :=
  mul_nonneg (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_lattice_weight q)) _)
    (zero_le_one.trans (one_le_profile_slow_weight S b c z))

/-- Rapid profiles are exactly the within-smooth profiles with uniform weighted
bounds on successive coordinate derivatives. At order `n` the same seminorm bound
works from Fréchet jets to words, and `3^n` times a word bound works in reverse. -/
theorem rapidProfile_iff_coordinate_word_bounds
    {a : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ} :
    RapidProfile a S f ↔
      (∀ q, ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a)) ∧
        ∀ n j b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ q,
          ∀ w : ProfileCoordinateWord n,
            (latticeWeight q ^ j * profileSlowWeight S b c z) *
              ‖coordinateWordWithin (profileDomain a) (fun y ↦ f y q) w z‖ ≤ C := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    intro n j b c
    obtain ⟨C, hC⟩ := hf.2 n j b c
    exact ⟨C, fun z hz q w ↦
      (mul_le_mul_of_nonneg_left (norm_coordinate_word_within_le (hf.1 q) w hz)
        (profile_weight_nonneg S q j b c z)).trans (hC z hz q)⟩
  · rintro ⟨hf, hb⟩
    refine ⟨hf, ?_⟩
    intro n j b c
    obtain ⟨C, hC⟩ := hb n j b c
    exact ⟨(3 : ℝ)^n * C, fun z hz q ↦
      mul_norm_iteratedFDerivWithin_le_three_pow_mul_of_coordinate_word_bounds (hf q) hz
        (profile_weight_nonneg S q j b c z) (hC z hz q)⟩

end NLW
