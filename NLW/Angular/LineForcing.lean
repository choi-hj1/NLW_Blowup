module

public import NLW.Angular.ForcedLineEquation
public import NLW.Angular.ProfileJets
public import NLW.Angular.RealSeries

import NLW.Angular.CircleReconstruction
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Fourier synthesis of the forcing on an incident line

The angle used in the forcing is the physical covering angle. Pulling back by
`t ↦ M * t + φ` gives the usual 2π-periodic synthesis on the lattice generator.
-/

public section

open Set
open scoped ComplexConjugate ContDiff Interval

namespace NLW

private noncomputable def lineHarmonic (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((↑((k : ℝ) * t) : ℂ) * Complex.I)

private theorem norm_lineHarmonic (k : ℤ) (t : ℝ) : ‖lineHarmonic k t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem periodic_lineHarmonic (k : ℤ) :
    Function.Periodic (lineHarmonic k) (2 * Real.pi) := by
  intro t
  have h : (↑((k : ℝ) * (t + 2 * Real.pi)) : ℂ) * Complex.I =
      (↑((k : ℝ) * t) : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  simp only [lineHarmonic, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem lineHarmonic_neg (k : ℤ) (t : ℝ) :
    lineHarmonic (-k) t = conj (lineHarmonic k t) := by
  simp only [lineHarmonic, Int.cast_neg, neg_mul, Complex.ofReal_neg, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private theorem two_pi_exponent (k : ℤ) (t : ℝ) :
    2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) / (↑(2 * Real.pi) : ℂ) =
      (↑((k : ℝ) * t) : ℂ) * Complex.I := by
  push_cast
  have hπ : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply (div_eq_iff hπ).2
  ring

/-- The real forcing on the cover is the inverse Fourier series of the modes on `ℤ • p`,
evaluated at the normalized, phase-shifted angle. -/
@[expose] noncomputable def lineForcing (p : WaveLattice) (M : ℕ) (φ : ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) (x : ℝ × (ℝ × ℝ) × ℝ) : ℝ :=
  (∑' k : ℤ, f (x.1, x.2.1) (k • p) *
    Complex.exp ((↑((k : ℝ) * ((x.2.2 - φ) / (M : ℝ))) : ℂ) * Complex.I)).re

variable {a : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
  {p : WaveLattice} {M : ℕ} {φ : ℝ} {z : ProfilePoint}

private theorem line_index_injective (hp : p.1 ≠ 0) :
    Function.Injective (fun k : ℤ ↦ k • p) :=
  IsAddTorsionFree.zsmul_left_injective (fun h ↦ hp (congrArg Prod.fst h))

private theorem summable_line_coefficients (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (hz : z ∈ profileDomain a) : Summable (fun k : ℤ ↦ ‖f z (k • p)‖) := by
  have h : Summable (fun q ↦ ‖f z q‖) := by
    simpa only [profileSlowWeight, pow_zero, one_mul, norm_iteratedFDerivWithin_zero]
      using hf.summable_weighted_jet 0 0 0 0 hz
  exact h.comp_injective (line_index_injective hp)

private theorem ofReal_re_line_series (hreal : LatticeConjSymmetric (f z)) (t : ℝ) :
    ((∑' k : ℤ, f z (k • p) * lineHarmonic k t).re : ℂ) =
      ∑' k : ℤ, f z (k • p) * lineHarmonic k t := by
  have h : conj (∑' k : ℤ, f z (k • p) * lineHarmonic k t) =
      ∑' k : ℤ, f z (k • p) * lineHarmonic k t := by
    rw [Complex.conj_tsum]
    calc
      _ = ∑' k : ℤ, f z ((-k) • p) * lineHarmonic (-k) t := by
        apply tsum_congr
        intro k
        rw [map_mul, neg_smul, hreal (k • p), lineHarmonic_neg]
      _ = _ := (Equiv.neg ℤ).tsum_eq (fun k ↦ f z (k • p) * lineHarmonic k t)
  exact Complex.ext (by simp) (by
    rw [Complex.ofReal_im, Complex.conj_eq_iff_im.mp h])

/-- The inverse series converges absolutely on every slow slice in the profile domain. -/
theorem summable_norm_line_forcing_terms (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (hz : z ∈ profileDomain a) (θ : ℝ) :
    Summable (fun k : ℤ ↦ ‖f z (k • p) * Complex.exp
      ((↑((k : ℝ) * ((θ - φ) / (M : ℝ))) : ℂ) * Complex.I)‖) := by
  change Summable (fun k : ℤ ↦ ‖f z (k • p) * lineHarmonic k ((θ - φ) / (M : ℝ))‖)
  simpa only [norm_mul, norm_lineHarmonic, mul_one] using summable_line_coefficients hf hp hz

/-- Conjugacy of the lattice data makes the complex inverse series real. -/
theorem ofReal_lineForcing_eq_tsum (hreal : LatticeConjSymmetric (f z)) (θ : ℝ) :
    (lineForcing p M φ f (z.1, z.2, θ) : ℂ) =
      ∑' k : ℤ, f z (k • p) * Complex.exp
        ((↑((k : ℝ) * ((θ - φ) / (M : ℝ))) : ℂ) * Complex.I) :=
  ofReal_re_line_series hreal _

/-- Each angular slice is periodic with the full period of the cover. -/
theorem periodic_lineForcing (hM : 0 < M) :
    Function.Periodic (fun θ ↦ lineForcing p M φ f (z.1, z.2, θ))
      (2 * Real.pi * (M : ℝ)) := by
  intro θ
  have hM₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have harg : (θ + 2 * Real.pi * (M : ℝ) - φ) / (M : ℝ) =
      (θ - φ) / (M : ℝ) + 2 * Real.pi := by
    field_simp
    ring
  change (∑' k : ℤ, f z (k • p) *
    lineHarmonic k ((θ + 2 * Real.pi * (M : ℝ) - φ) / (M : ℝ))).re =
    (∑' k : ℤ, f z (k • p) * lineHarmonic k ((θ - φ) / (M : ℝ))).re
  simp only [harg, periodic_lineHarmonic _ _]

/-- The pullback by `t ↦ M * t + φ` has the original coefficients at the line harmonics. -/
theorem fourier_coeff_line_forcing (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (hM : 0 < M) (hz : z ∈ profileDomain a) (hreal : LatticeConjSymmetric (f z)) :
    AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun t ↦ (lineForcing p M φ f (z.1, z.2, (M : ℝ) * t + φ) : ℂ)) =
        fun k : ℤ ↦ f z (k • p) := by
  have harg (t : ℝ) : ((M : ℝ) * t + φ - φ) / (M : ℝ) = t := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')]
  have heq (t : ℝ) :
      (lineForcing p M φ f (z.1, z.2, (M : ℝ) * t + φ) : ℂ) =
        ∑' k : ℤ, f z (k • p) * lineHarmonic k t := by
    rw [ofReal_lineForcing_eq_tsum hreal, harg]
    rfl
  apply fourierCoeffOn_eq_of_hasSum_mul_exp Real.two_pi_pos
  · intro t
    simp only [heq, periodic_lineHarmonic _ _]
  · intro t
    rw [heq]
    simp only [two_pi_exponent]
    have hs : Summable (fun k : ℤ ↦ ‖f z (k • p) * lineHarmonic k t‖) := by
      simpa only [norm_mul, norm_lineHarmonic, mul_one] using summable_line_coefficients hf hp hz
    exact hs.of_norm.hasSum

/-- Extraction in the convention of `ForcedLineEquation` recovers the restriction to the
line, as a lattice family extended by zero off the line. -/
theorem covered_line_coefficients_lineForcing (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (hM : 0 < M) (hz : z ∈ profileDomain a) (hreal : LatticeConjSymmetric (f z)) :
    coveredLineCoefficients p M φ (lineForcing p M φ f) z =
      lineEmbedding p (fun k : ℤ ↦ f z (k • p)) := by
  rw [coveredLineCoefficients, lineWaveCoefficients, fourier_coeff_line_forcing hf hp hM hz hreal]

/-- If the joint zero mode vanishes, the integral of the real forcing over a cover
period is zero. -/
theorem integral_lineForcing_eq_zero (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (hM : 0 < M) (hz : z ∈ profileDomain a) (hreal : LatticeConjSymmetric (f z))
    (hzero : f z 0 = 0) :
    (∫ θ in (0 : ℝ)..2 * Real.pi * (M : ℝ), lineForcing p M φ f (z.1, z.2, θ)) = 0 := by
  let F (t : ℝ) := lineForcing p M φ f (z.1, z.2, t)
  have hcoeff := congrFun (fourier_coeff_line_forcing (φ := φ) hf hp hM hz hreal) (0 : ℤ)
  rw [zero_smul, hzero] at hcoeff
  have h := (fourierCoeffOn_zero_eq_zero_iff Real.two_pi_pos _).mp hcoeff
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), (F ((M : ℝ) * θ + φ) : ℂ)) = 0 at h
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_eq_zero,
    intervalIntegral.integral_comp_mul_add F (Nat.cast_ne_zero.mpr hM.ne') φ,
    mul_zero, zero_add, mul_comm (M : ℝ) (2 * Real.pi), add_comm (2 * Real.pi * (M : ℝ)),
    (periodic_lineForcing (p := p) (φ := φ) (z := z) (f := f) hM).intervalIntegral_add_eq φ 0,
    zero_add] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne'))

/-- Every pair of polynomial slow weights is uniformly bounded against the value
of the forcing, by absolute summation on the line. -/
theorem exists_weighted_lineForcing_bound (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (b c : ℕ) :
    ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ θ,
      profileSlowWeight S b c z * |lineForcing p M φ f (z.1, z.2, θ)| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_weighted_jet_sum 0 0 b c
  refine ⟨C, fun z hz θ ↦ ?_⟩
  let W := profileSlowWeight S b c z
  have hW := zero_le_one.trans (one_le_profile_slow_weight S b c z)
  let A (k : ℤ) := f z (k • p) * lineHarmonic k ((θ - φ) / (M : ℝ))
  have ha : Summable (fun k ↦ ‖A k‖) := summable_norm_line_forcing_terms hf hp hz θ
  have hs : Summable (fun q ↦ W * ‖f z q‖) := by
    simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero, W]
      using hf.summable_weighted_jet 0 0 b c hz
  change W * |(∑' k, A k).re| ≤ _
  calc
    _ ≤ W * (∑' k, ‖A k‖) := mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm ha)) hW
    _ = ∑' k : ℤ, W * ‖f z (k • p)‖ := by
      rw [← ha.tsum_mul_left W]
      simp only [A, norm_mul, norm_lineHarmonic, mul_one]
    _ ≤ ∑' q, W * ‖f z q‖ :=
      (hs.comp_injective (line_index_injective hp)).tsum_le_tsum_of_inj _
        (line_index_injective hp) (fun q _ ↦ mul_nonneg hW (norm_nonneg _)) (fun _ ↦ le_rfl) hs
    _ ≤ C := by
      simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero, W] using hC z hz

private theorem hasFTaylorSeriesUpToOn_tsum_line
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {D : Set E} (hD : Convex ℝ D) (hu : UniqueDiffOn ℝ D) {g : ℤ → E → F}
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) D) {U : ℕ → ℤ → ℝ} (hU : ∀ n, Summable (U n))
    (hb : ∀ n k x, x ∈ D → ‖iteratedFDerivWithin ℝ n (g k) D x‖ ≤ U n k) :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∑' k, g k x)
      (fun x n ↦ ∑' k, iteratedFDerivWithin ℝ n (g k) D x) D := by
  let P (k : ℤ) := ftaylorSeriesWithin ℝ (g k) D
  have hP (k : ℤ) : HasFTaylorSeriesUpToOn ∞ (g k) (P k) D := (hg k).ftaylorSeriesWithin hu
  have habs (n : ℕ) (x : E) (hx : x ∈ D) : Summable (fun k ↦ ‖P k x n‖) :=
    (hU n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hb n k x hx)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    let L := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    change L (∑' k, P k x 0) = _
    rw [L.map_tsum (habs 0 x hx).of_norm]
    exact tsum_congr fun k ↦ (hP k).zero_eq x hx
  · intro n hn x hx
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) F
    let L' := L.toContinuousLinearEquiv.toContinuousLinearMap
    change HasFDerivWithinAt (fun y ↦ ∑' k, P k y n) (L' (∑' k, P k x (n + 1))) D x
    rw [L'.map_tsum (habs (n + 1) x hx).of_norm]
    exact hasFDerivWithinAt_tsum_of_convex hD (hU (n + 1))
      (fun k y hy ↦ (hP k).fderivWithin n hn y hy)
      (fun k y hy ↦ (L.norm_map _).trans_le (hb (n + 1) k y hy)) (habs n) hx
  · intro n hn
    exact continuousOn_tsum (fun k ↦ (hP k).cont n hn) (hU n) (hb n)

private theorem contDiff_covered_harmonic (k : ℤ) (M : ℕ) (φ : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ lineHarmonic k ((t - φ) / (M : ℝ))) := by
  unfold lineHarmonic
  apply Complex.contDiff_exp.comp
  have ht : ContDiff ℝ ∞ (fun t : ℝ ↦ (t - φ) / (M : ℝ)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ht)).mul contDiff_const

private theorem iteratedDeriv_covered_harmonic (k : ℤ) (M : ℕ) (φ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ lineHarmonic k ((t - φ) / (M : ℝ))) =
      fun t ↦ (((k : ℂ) / (M : ℂ)) * Complex.I) ^ n * lineHarmonic k ((t - φ) / (M : ℝ)) := by
  let w := ((k : ℂ) / (M : ℂ)) * Complex.I
  have h (t : ℝ) : HasDerivAt (fun r : ℝ ↦ lineHarmonic k ((r - φ) / (M : ℝ)))
      (lineHarmonic k ((t - φ) / (M : ℝ)) * w) t := by
    have hreal : HasDerivAt (fun r : ℝ ↦ (k : ℝ) * ((r - φ) / (M : ℝ)))
        ((k : ℝ) / (M : ℝ)) t := by
      simpa only [div_eq_mul_inv, one_mul] using
        ((((hasDerivAt_id' t).sub_const φ).div_const (M : ℝ)).const_mul (k : ℝ))
    simpa only [lineHarmonic, w, Complex.ofReal_div, Complex.ofReal_intCast,
      Complex.ofReal_natCast] using (hreal.ofReal_comp.mul_const Complex.I).cexp
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((h t).const_mul (w ^ n)).deriv]
    change w ^ n * (lineHarmonic k ((t - φ) / (M : ℝ)) * w) =
      w ^ (n + 1) * lineHarmonic k ((t - φ) / (M : ℝ))
    rw [pow_succ, mul_assoc, mul_comm (lineHarmonic k _)]

private theorem norm_iteratedFDeriv_covered_harmonic_le (hp : p.1 ≠ 0) (hM : 0 < M)
    (n : ℕ) (k : ℤ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun r : ℝ ↦ lineHarmonic k ((r - φ) / (M : ℝ))) t‖ ≤
      latticeWeight (k • p) ^ n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_covered_harmonic,
    norm_mul, norm_lineHarmonic, mul_one, norm_pow, norm_mul, Complex.norm_I, mul_one,
    norm_div, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ M from Nat.cast_nonneg M)]
  have hindex : 1 + |(k : ℝ)| ≤ latticeWeight (k • p) := by
    have hcoord (i : ℤ) (hi : i ≠ 0) : (1 : ℝ) ≤ |(i : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (1 : ℤ) ≤ |i| from by
        have hi' := abs_pos.mpr hi
        omega)
    have h₁ : 1 ≤ quadHeight p.1 := by
      unfold quadHeight
      by_cases h : p.1.1 = 0
      · have h' : p.1.2 ≠ 0 := fun hz ↦ hp (Prod.ext h hz)
        linarith only [hcoord _ h', abs_nonneg ((p.1.1 : ℤ) : ℝ)]
      · linarith only [hcoord _ h, abs_nonneg ((p.1.2 : ℤ) : ℝ)]
    have h₂ : 0 ≤ quadHeight p.2 := by unfold quadHeight; positivity
    have hw : 1 ≤ latticeWeight p - 1 := by
      unfold latticeWeight
      linarith only [h₁, h₂]
    have h := le_mul_of_one_le_right (abs_nonneg (k : ℝ)) hw
    rw [← lattice_weight_sub_one_zsmul] at h
    linarith only [h]
  apply pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg M))
  calc
    _ ≤ |(k : ℝ)| := div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr hM)
    _ ≤ _ := (le_add_of_nonneg_left zero_le_one).trans hindex

private theorem norm_iteratedFDerivWithin_projection_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set F} {g : F → G} (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (hg : ContDiffOn ℝ ∞ g D) (hD : UniqueDiffOn ℝ D)
    (hu : UniqueDiffOn ℝ (L ⁻¹' D)) {x : E} (hx : L x ∈ D) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (g ∘ L) (L ⁻¹' D) x‖ ≤
      ‖iteratedFDerivWithin ℝ n g D (L x)‖ := by
  rw [L.iteratedFDerivWithin_comp_right hg hD hu hx (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

private noncomputable def lineForcingTerm (p : WaveLattice) (M : ℕ) (φ : ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) (k : ℤ) (x : ProfilePoint × ℝ) : ℂ :=
  f x.1 (k • p) * lineHarmonic k ((x.2 - φ) / (M : ℝ))

private theorem contDiffOn_lineForcingTerm (hf : RapidProfile a S f) (k : ℤ) :
    ContDiffOn ℝ ∞ (lineForcingTerm p M φ f k) (profileDomain a ×ˢ univ) := by
  have hs : MapsTo (fun x : ProfilePoint × ℝ ↦ x.1) (profileDomain a ×ˢ univ)
      (profileDomain a) := fun _ hx ↦ hx.1
  exact ((hf.1 (k • p)).comp contDiff_fst.contDiffOn hs).mul
    (((contDiff_covered_harmonic k M φ).comp contDiff_snd).contDiffOn)

private theorem norm_line_slow_term_jet_le (hf : RapidProfile a S f)
    (k : ℤ) (x : ProfilePoint × ℝ) (hx : x.1 ∈ profileDomain a) (i : ℕ) :
    ‖iteratedFDerivWithin ℝ i (fun y : ProfilePoint × ℝ ↦ f y.1 (k • p))
      (profileDomain a ×ˢ univ) x‖ ≤
      ‖iteratedFDerivWithin ℝ i (fun y ↦ f y (k • p)) (profileDomain a) x.1‖ := by
  let P := ContinuousLinearMap.fst ℝ ProfilePoint ℝ
  have hset : P ⁻¹' profileDomain a = profileDomain a ×ˢ (univ : Set ℝ) := by
    ext y
    simp [P]
  have hu : UniqueDiffOn ℝ (P ⁻¹' profileDomain a) := by
    rw [hset]
    exact (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one
    (fun y ↦ by simpa only [P, ContinuousLinearMap.coe_fst', one_mul] using norm_fst_le y)
  have h := norm_iteratedFDerivWithin_projection_le P
    hP (hf.1 (k • p)) (uniqueDiffOn_profile_domain a) hu
      (x := x) hx i
  rwa [hset] at h

private theorem norm_line_angle_term_jet_le (hp : p.1 ≠ 0) (hM : 0 < M)
    (k : ℤ) (x : ProfilePoint × ℝ) (hx : x.1 ∈ profileDomain a) (i : ℕ) :
    ‖iteratedFDerivWithin ℝ i
      (fun y : ProfilePoint × ℝ ↦ lineHarmonic k ((y.2 - φ) / (M : ℝ)))
      (profileDomain a ×ˢ univ) x‖ ≤ latticeWeight (k • p) ^ i := by
  let B (y : ProfilePoint × ℝ) := lineHarmonic k ((y.2 - φ) / (M : ℝ))
  have hB : ContDiff ℝ ∞ B := (contDiff_covered_harmonic k M φ).comp contDiff_snd
  have hd : UniqueDiffOn ℝ (profileDomain a ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  change ‖iteratedFDerivWithin ℝ i B (profileDomain a ×ˢ univ) x‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hd (hB.contDiffAt.of_le (by simp))
    ⟨hx, mem_univ x.2⟩]
  let P := ContinuousLinearMap.snd ℝ ProfilePoint ℝ
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one
    (fun y ↦ by simpa only [P, ContinuousLinearMap.coe_snd', one_mul] using norm_snd_le y)
  have hproj := norm_iteratedFDerivWithin_projection_le (D := (univ : Set ℝ)) P
    hP (contDiff_covered_harmonic k M φ).contDiffOn uniqueDiffOn_univ
    (by rw [preimage_univ]; exact uniqueDiffOn_univ) (x := x) (mem_univ _) i
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hproj
  exact hproj.trans (norm_iteratedFDeriv_covered_harmonic_le hp hM i k x.2)

private theorem line_forcing_term_jet_majorant (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (hM : 0 < M) (n b c : ℕ) :
    ∃ C : ℝ, ∀ k (x : ProfilePoint × ℝ), x.1 ∈ profileDomain a →
      profileSlowWeight S b c x.1 *
        ‖iteratedFDerivWithin ℝ n (lineForcingTerm p M φ f k) (profileDomain a ×ˢ univ) x‖ ≤
      C * (latticeWeight (k • p))⁻¹ ^ 8 := by
  let D : Set (ProfilePoint × ℝ) := profileDomain a ×ˢ univ
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  choose C _ hC using fun i : ℕ ↦ hf.exists_jet_majorant i n b c
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i, ?_⟩
  intro k x hx
  have hxD : x ∈ D := ⟨hx, mem_univ _⟩
  let A (y : ProfilePoint × ℝ) := f y.1 (k • p)
  let B (y : ProfilePoint × ℝ) := lineHarmonic k ((y.2 - φ) / (M : ℝ))
  let W := profileSlowWeight S b c x.1
  let w := latticeWeight (k • p)
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight S b c x.1)
  have hw : 1 ≤ w := one_le_lattice_weight _
  have hs : MapsTo (fun x : ProfilePoint × ℝ ↦ x.1) D (profileDomain a) := fun _ hy ↦ hy.1
  have hA : ContDiffOn ℝ ∞ A D :=
    (hf.1 (k • p)).comp contDiff_fst.contDiffOn hs
  have hB : ContDiff ℝ ∞ B := (contDiff_covered_harmonic k M φ).comp contDiff_snd
  have hAj (i : ℕ) := norm_line_slow_term_jet_le (p := p) hf k x hx i
  have hBj (i : ℕ) := norm_line_angle_term_jet_le (φ := φ) hp hM k x hx i
  change W * ‖iteratedFDerivWithin ℝ n (fun y ↦ A y * B y) D x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDerivWithin_mul_le hA hB.contDiffOn hD hxD (by simp)) hW).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let V := ‖iteratedFDerivWithin ℝ i (fun y ↦ f y (k • p)) (profileDomain a) x.1‖
  have hn : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ W * ((n.choose i : ℝ) * V * w ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (hAj i) hn)
        ((hBj (n - i)).trans (pow_le_pow_right₀ hw (Nat.sub_le _ _)))
        (norm_nonneg _) (mul_nonneg hn (norm_nonneg _))) hW
    _ = (n.choose i : ℝ) * ((w ^ n * W) * V) := by ring
    _ ≤ (n.choose i : ℝ) * (C i * w⁻¹ ^ 8) :=
      mul_le_mul_of_nonneg_left (hC i x.1 hx (k • p)) hn
    _ = _ := by rw [mul_assoc]

private theorem line_forcing_joint_taylor (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (hM : 0 < M) :
    HasFTaylorSeriesUpToOn ∞ (fun x : ProfilePoint × ℝ ↦ ∑' k, lineForcingTerm p M φ f k x)
      (fun x n ↦ ∑' k, iteratedFDerivWithin ℝ n (lineForcingTerm p M φ f k)
        (profileDomain a ×ˢ univ) x) (profileDomain a ×ˢ univ) := by
  choose C hC using fun n ↦ line_forcing_term_jet_majorant (φ := φ) hf hp hM n 0 0
  refine hasFTaylorSeriesUpToOn_tsum_line
    ((convex_Ici a).prod convex_univ |>.prod convex_univ)
    ((uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ)
    (contDiffOn_lineForcingTerm hf) (U := fun n k ↦ C n * (latticeWeight (k • p))⁻¹ ^ 8)
    (fun n ↦ (summable_inv_lattice_weight_pow_eight.mul_left (C n)).comp_injective
      (line_index_injective hp)) ?_
  intro n k x hx
  simpa only [profileSlowWeight, pow_zero, one_mul] using hC n k x hx.1

/-- The reconstructed forcing is jointly smooth within the closed slow domain,
including at its initial time. -/
theorem contDiffOn_lineForcing (hf : RapidProfile a S f) (hp : p.1 ≠ 0) (hM : 0 < M) :
    ContDiffOn ℝ ∞ (lineForcing p M φ f) (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) := by
  have h := (line_forcing_joint_taylor (φ := φ) hf hp hM).contDiffOn
  let L := (LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ).symm
  have hL : MapsTo L (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ)))
      (profileDomain a ×ˢ univ) := fun _ hx ↦ ⟨⟨hx.1, mem_univ _⟩, mem_univ _⟩
  exact Complex.reCLM.contDiff.comp_contDiffOn
    (h.comp L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn hL)


/-- Arbitrary joint within-jets of the forcing obey both polynomial slow weights.
The estimate is uniform in the physical covering angle. -/
theorem exists_weighted_joint_jet_lineForcing_bound (hf : RapidProfile a S f)
    (hp : p.1 ≠ 0) (hM : 0 < M) (n b c : ℕ) :
    ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ θ : ℝ,
      profileSlowWeight S b c z * ‖iteratedFDerivWithin ℝ n (lineForcing p M φ f)
        (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) (z.1, z.2, θ)‖ ≤ C := by
  let D : Set (ProfilePoint × ℝ) := profileDomain a ×ˢ univ
  let L := (LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ).symm
  let G (x : ProfilePoint × ℝ) := ∑' k, lineForcingTerm p M φ f k x
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  have hT := line_forcing_joint_taylor (φ := φ) hf hp hM
  have hG : ContDiffOn ℝ ∞ G D := hT.contDiffOn
  obtain ⟨B, hB⟩ := line_forcing_term_jet_majorant (φ := φ) hf hp hM n b c
  let U (k : ℤ) := B * (latticeWeight (k • p))⁻¹ ^ 8
  have hU : Summable U :=
    (summable_inv_lattice_weight_pow_eight.mul_left B).comp_injective (line_index_injective hp)
  refine ⟨‖Complex.reCLM‖ * ∑' k, U k, fun z hz θ ↦ ?_⟩
  have hx : (z, θ) ∈ D := ⟨hz, mem_univ _⟩
  have hL : L (z.1, z.2, θ) ∈ D := hx
  have hset : L ⁻¹' D = Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ)) := by
    ext x
    simp [D, L, profileDomain, LinearIsometryEquiv.coe_prodAssoc_symm]
  have hfun : lineForcing p M φ f = (Complex.reCLM ∘ G) ∘ L := by
    funext x
    rfl
  rw [hfun, ← hset]
  rw [L.norm_iteratedFDerivWithin_comp_right _ hu hL n]
  let W := profileSlowWeight S b c z
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight S b c z)
  let J (k : ℤ) := iteratedFDerivWithin ℝ n (lineForcingTerm p M φ f k) D (z, θ)
  have hsum : Summable (fun k ↦ ‖J k‖) := by
    apply hU.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro k
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_profile_slow_weight S b c z)).trans
      (hB k (z, θ) hz)
  have hJ : iteratedFDerivWithin ℝ n G D (z, θ) = ∑' k, J k :=
    (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hu hx).symm
  calc
    _ ≤ W * (‖Complex.reCLM‖ * ‖iteratedFDerivWithin ℝ n G D (z, θ)‖) :=
      mul_le_mul_of_nonneg_left
        (Complex.reCLM.norm_iteratedFDerivWithin_comp_left (hG (z, θ) hx) hu hx (by simp)) hW
    _ = ‖Complex.reCLM‖ * (W * ‖∑' k, J k‖) := by rw [hJ, mul_left_comm]
    _ ≤ ‖Complex.reCLM‖ * (∑' k, U k) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) hW).trans ?_
      rw [← hsum.tsum_mul_left W]
      exact (hsum.mul_left W).tsum_le_tsum (fun k ↦ hB k (z, θ) hz) hU

end NLW
