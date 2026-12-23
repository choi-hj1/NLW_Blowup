module

public import NLW.Angular.LineForcing

import NLW.Angular.CircleReconstruction
import NLW.Angular.LineSuperposition
import NLW.Angular.ProfileLine
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted mixed jets of line forcing

Slow derivatives are taken within the closed slow half-space. Angular
differentiation acts by the physical covering frequency on every Fourier mode.
-/

public section

open Set
open scoped BigOperators ContDiff ComplexConjugate

namespace NLW

variable {a : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
  {p : WaveLattice} {M : ℕ} {φ : ℝ}

/-- The angular Fourier multiplier of order `j`, including the phase of the mode. -/
@[expose] noncomputable def lineForcingAngularFactor
    (M : ℕ) (φ : ℝ) (j : ℕ) (k : ℤ) (θ : ℝ) : ℂ :=
  (((k : ℂ) / (M : ℂ)) * Complex.I) ^ j *
    Complex.exp ((↑((k : ℝ) * ((θ - φ) / (M : ℝ))) : ℂ) * Complex.I)

private theorem line_index_inj (hp : p.1 ≠ 0) :
    Function.Injective (fun k : ℤ ↦ k • p) :=
  IsAddTorsionFree.zsmul_left_injective (fun h ↦ hp (congrArg Prod.fst h))

private theorem one_le_line_height (hp : p.1 ≠ 0) :
    1 ≤ latticeWeight p - 1 := by
  have hcoord (i : ℤ) (hi : i ≠ 0) : (1 : ℝ) ≤ |(i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |i| from by
      have h := abs_pos.mpr hi
      omega)
  have h₁ : 1 ≤ quadHeight p.1 := by
    unfold quadHeight
    by_cases h : p.1.1 = 0
    · have h' : p.1.2 ≠ 0 := fun hz ↦ hp (Prod.ext h hz)
      linarith only [hcoord _ h', abs_nonneg ((p.1.1 : ℤ) : ℝ)]
    · linarith only [hcoord _ h, abs_nonneg ((p.1.2 : ℤ) : ℝ)]
  have h₂ : 0 ≤ quadHeight p.2 := by unfold quadHeight; positivity
  unfold latticeWeight
  linarith only [h₁, h₂]

private theorem abs_index_le_inv_height_mul_weight (hp : p.1 ≠ 0) (k : ℤ) :
    |(k : ℝ)| ≤ (latticeWeight p - 1)⁻¹ * latticeWeight (k • p) := by
  have hh : 0 < latticeWeight p - 1 := zero_lt_one.trans_le (one_le_line_height hp)
  rw [← div_eq_inv_mul, le_div_iff₀ hh, ← lattice_weight_sub_one_zsmul]
  linarith only

private theorem line_jet_scale_nonneg (hp : p.1 ≠ 0) (M j : ℕ) :
    0 ≤ ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j :=
  pow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (inv_nonneg.mpr (zero_le_one.trans (one_le_line_height hp)))) j

/-- The absolute angular multiplier is the corresponding power of the physical frequency. -/
theorem norm_lineForcingAngularFactor (M : ℕ) (φ : ℝ) (j : ℕ) (k : ℤ) (θ : ℝ) :
    ‖lineForcingAngularFactor M φ j k θ‖ = ((M : ℝ)⁻¹) ^ j * |(k : ℝ)| ^ j := by
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  simp only [lineForcingAngularFactor, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_pow, Complex.norm_I, norm_div, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
  rw [div_eq_inv_mul, mul_pow]

/-- A line mode differentiated in the angular variable advances its angular multiplier. -/
theorem hasDerivAt_lineForcingAngularFactor (M : ℕ) (φ : ℝ) (j : ℕ) (k : ℤ) (θ : ℝ) :
    HasDerivAt (lineForcingAngularFactor M φ j k)
      (lineForcingAngularFactor M φ (j + 1) k θ) θ := by
  let w := ((k : ℂ) / (M : ℂ)) * Complex.I
  have h : HasDerivAt (fun r : ℝ ↦ (k : ℝ) * ((r - φ) / (M : ℝ)))
      ((k : ℝ) / (M : ℝ)) θ := by
    simpa only [div_eq_mul_inv, one_mul] using
      ((((hasDerivAt_id' θ).sub_const φ).div_const (M : ℝ)).const_mul (k : ℝ))
  have he := ((h.ofReal_comp.mul_const Complex.I).cexp.const_mul (w ^ j))
  change HasDerivAt (fun r : ℝ ↦ w ^ j *
    Complex.exp ((↑((k : ℝ) * ((r - φ) / (M : ℝ))) : ℂ) * Complex.I)) _ θ
  simpa only [lineForcingAngularFactor, w, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast, pow_succ, mul_left_comm, mul_comm, mul_assoc] using he

/-- The mixed derivative contributed by a single line mode. -/
@[expose] noncomputable def lineForcingModeJet (a : ℝ) (p : WaveLattice)
    (M : ℕ) (φ : ℝ) (f : ProfilePoint → WaveLattice → ℂ)
    (n j : ℕ) (k : ℤ) (z : ProfilePoint) (θ : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ProfilePoint) ℂ :=
  lineForcingAngularFactor M φ j k θ •
    iteratedFDerivWithin ℝ n (fun y ↦ f y (k • p)) (profileDomain a) z

private theorem weighted_modeJet_le (hp : p.1 ≠ 0)
    (n j b c : ℕ) (k : ℤ) (z : ProfilePoint) (θ : ℝ) :
    profileSlowWeight S b c z * ‖lineForcingModeJet a p M φ f n j k z θ‖ ≤
      ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j *
        ((latticeWeight (k • p) ^ j * profileSlowWeight S b c z) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y (k • p)) (profileDomain a) z‖) := by
  have hn : 0 ≤ ((M : ℝ)⁻¹) ^ j := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) j
  have hW := zero_le_one.trans (one_le_profile_slow_weight S b c z)
  rw [lineForcingModeJet, norm_smul, norm_lineForcingAngularFactor]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (abs_index_le_inv_height_mul_weight hp k) j) hn) (norm_nonneg _)) hW).trans ?_
  apply le_of_eq
  simp only [mul_pow]
  ring

/-- All weighted mode jets have a summable majorant. Its coefficient is independent
of the generator, covering degree and phase. The inverse covering degree and inverse
generator height account for physical angular differentiation. -/
theorem exists_weighted_lineForcingModeJet_majorant (hf : RapidProfile a S f)
    (n j b c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : WaveLattice), p.1 ≠ 0 → ∀ (M : ℕ) (φ : ℝ)
      (k : ℤ) (z : ProfilePoint), z ∈ profileDomain a → ∀ θ : ℝ,
      profileSlowWeight S b c z * ‖lineForcingModeJet a p M φ f n j k z θ‖ ≤
        ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j * (C * (latticeWeight (k • p))⁻¹ ^ 8) := by
  obtain ⟨C, hC₀, hC⟩ := hf.exists_jet_majorant n j b c
  refine ⟨C, hC₀, fun p hp M φ k z hz θ ↦ ?_⟩
  exact (weighted_modeJet_le hp n j b c k z θ).trans
    (mul_le_mul_of_nonneg_left (hC z hz (k • p))
      (line_jet_scale_nonneg hp M j))

private theorem summable_lineForcingModeJet (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ) :
    Summable (fun k ↦ ‖lineForcingModeJet a p M φ f n j k z θ‖) := by
  apply (((hf.summable_weighted_jet n j 0 0 hz).comp_injective
    (line_index_inj hp)).mul_left (((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro k
  simpa only [Function.comp_apply, profileSlowWeight, pow_zero, one_mul, mul_one]
    using weighted_modeJet_le (M := M) (φ := φ) (S := S) (f := f) hp n j 0 0 k z θ

/-- The Fourier series of each weighted mixed jet converges uniformly on the whole
slow half-space times the physical covering angle. -/
theorem tendstoUniformlyOn_weighted_lineForcingModeJet (hf : RapidProfile a S f)
    (hp : p.1 ≠ 0) (n j b c : ℕ) :
    TendstoUniformlyOn
      (fun (s : Finset ℤ) (x : ProfilePoint × ℝ) ↦
        ∑ k ∈ s, profileSlowWeight S b c x.1 • lineForcingModeJet a p M φ f n j k x.1 x.2)
      (fun x : ProfilePoint × ℝ ↦
        ∑' k, profileSlowWeight S b c x.1 • lineForcingModeJet a p M φ f n j k x.1 x.2)
      Filter.atTop (profileDomain a ×ˢ univ) := by
  obtain ⟨C, _, hC⟩ := exists_weighted_lineForcingModeJet_majorant hf n j b c
  apply tendstoUniformlyOn_tsum
    (((summable_inv_lattice_weight_pow_eight.mul_left C).comp_injective
      (line_index_inj hp)).mul_left (((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j))
  intro k x hx
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (one_le_profile_slow_weight S b c x.1))]
  exact hC p hp M φ k x.1 hx.1 x.2

/-- Complex synthesis after multiplication by the angular frequency to order `j`. -/
@[expose] noncomputable def complexLineForcingAngularJet (p : WaveLattice)
    (M : ℕ) (φ : ℝ) (f : ProfilePoint → WaveLattice → ℂ)
    (j : ℕ) (z : ProfilePoint) (θ : ℝ) : ℂ :=
  ∑' k : ℤ, lineForcingAngularFactor M φ j k θ * f z (k • p)

private theorem angular_term_norm_le (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (j : ℕ) :
    ∃ U : ℤ → ℝ, Summable U ∧ ∀ k θ,
      ‖lineForcingAngularFactor M φ j k θ * f z (k • p)‖ ≤ U k := by
  obtain ⟨C, _, hC⟩ := exists_weighted_lineForcingModeJet_majorant hf 0 j 0 0
  refine ⟨_, ((summable_inv_lattice_weight_pow_eight.mul_left C).comp_injective
    (line_index_inj hp)).mul_left (((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j), fun k θ ↦ ?_⟩
  have he :
      ‖lineForcingModeJet a p M φ f 0 j k z θ‖ =
      ‖lineForcingAngularFactor M φ j k θ * f z (k • p)‖ := by
    rw [lineForcingModeJet, norm_smul, norm_iteratedFDerivWithin_zero, norm_mul]
  simpa only [he, profileSlowWeight, pow_zero, one_mul, Function.comp_apply] using hC p hp M φ k z hz θ

private theorem hasDerivAt_complexLineForcingAngularJet (hf : RapidProfile a S f)
    (hp : p.1 ≠ 0) {z : ProfilePoint} (hz : z ∈ profileDomain a) (j : ℕ) (θ : ℝ) :
    HasDerivAt (complexLineForcingAngularJet p M φ f j z)
      (complexLineForcingAngularJet p M φ f (j + 1) z θ) θ := by
  obtain ⟨U, hU, h⟩ := angular_term_norm_le (M := M) (φ := φ) hf hp hz (j + 1)
  obtain ⟨V, hV, h'⟩ := angular_term_norm_le (M := M) (φ := φ) hf hp hz j
  exact hasDerivAt_tsum (y₀ := 0) hU
    (fun k t ↦ (hasDerivAt_lineForcingAngularFactor M φ j k t).mul_const (f z (k • p)))
    h ((hV.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ h' k 0)).of_norm) θ

/-- All physical angular derivatives of the real forcing are real parts of the
termwise angular derivatives of its Fourier series. -/
theorem iteratedDeriv_lineForcing_eq_re_angularJet (hf : RapidProfile a S f)
    (hp : p.1 ≠ 0) {z : ProfilePoint} (hz : z ∈ profileDomain a) (j : ℕ) :
    iteratedDeriv j (fun θ ↦ lineForcing p M φ f (z.1, z.2, θ)) =
      fun θ ↦ (complexLineForcingAngularJet p M φ f j z θ).re := by
  induction j with
  | zero =>
      funext θ
      simp only [iteratedDeriv_zero, lineForcing, complexLineForcingAngularJet,
        lineForcingAngularFactor, pow_zero, one_mul]
      congr 1
      exact tsum_congr (fun _ ↦ mul_comm _ _)
  | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext θ
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        (hasDerivAt_complexLineForcingAngularJet hf hp hz j θ)).deriv

/-- Conjugate-symmetric Fourier data reconstruct a real angular jet at every order. -/
theorem ofReal_iteratedDeriv_lineForcing_eq_angularJet (hf : RapidProfile a S f)
    (hp : p.1 ≠ 0) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (hreal : LatticeConjSymmetric (f z)) (j : ℕ) (θ : ℝ) :
    (↑(iteratedDeriv j (fun t ↦ lineForcing p M φ f (z.1, z.2, t)) θ) : ℂ) =
      complexLineForcingAngularJet p M φ f j z θ := by
  rw [iteratedDeriv_lineForcing_eq_re_angularJet hf hp hz]
  have h : conj (complexLineForcingAngularJet p M φ f j z θ) =
      complexLineForcingAngularJet p M φ f j z θ := by
    unfold complexLineForcingAngularJet
    rw [Complex.conj_tsum]
    calc
      _ = ∑' k : ℤ, lineForcingAngularFactor M φ j (-k) θ * f z ((-k) • p) := by
        apply tsum_congr
        intro k
        rw [map_mul, neg_smul, hreal (k • p)]
        congr 1
        simp only [lineForcingAngularFactor, map_mul, map_pow, map_div₀,
          map_intCast, Complex.conj_natCast, Complex.conj_I, Int.cast_neg,
          neg_div, neg_mul, mul_neg, Complex.ofReal_neg, ← Complex.exp_conj,
          Complex.conj_ofReal]
      _ = _ := (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ lineForcingAngularFactor M φ j k θ * f z (k • p))
  exact Complex.ext (by simp) (by rw [Complex.ofReal_im, Complex.conj_eq_iff_im.mp h])

private theorem hasFTaylorSeriesUpToOn_tsum_slow_halfSpace
    {ι : Type*} {a : ℝ} {f : ι → ProfilePoint → ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (profileDomain a))
    {U : ℕ → ι → ℝ} (hU : ∀ n, Summable (U n))
    (hb : ∀ n i z, z ∈ profileDomain a →
      ‖iteratedFDerivWithin ℝ n (f i) (profileDomain a) z‖ ≤ U n i) :
    HasFTaylorSeriesUpToOn ∞ (fun z ↦ ∑' i, f i z)
      (fun z n ↦ ∑' i, iteratedFDerivWithin ℝ n (f i) (profileDomain a) z)
      (profileDomain a) := by
  let s := profileDomain a
  let p (i : ι) := ftaylorSeriesWithin ℝ (f i) s
  have hp (i : ι) : HasFTaylorSeriesUpToOn ∞ (f i) (p i) s :=
    (hf i).ftaylorSeriesWithin (uniqueDiffOn_profile_domain a)
  have hsum (n : ℕ) (z : ProfilePoint) (hz : z ∈ s) :
      Summable (fun i ↦ ‖p i z n‖) :=
    (hU n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hb n i z hz)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change ((∑' i, p i x 0)).curry0 = _
    let L := (continuousMultilinearCurryFin0 ℝ ProfilePoint ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    change L (∑' i, p i x 0) = _
    rw [L.map_tsum (hsum 0 x hx).of_norm]
    exact tsum_congr fun i ↦ (hp i).zero_eq x hx
  · intro n hn x hx
    change HasFDerivWithinAt (fun z ↦ ∑' i, p i z n) ((∑' i, p i x (n + 1))).curryLeft s x
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ProfilePoint) ℂ
    let L' := L.toContinuousLinearEquiv.toContinuousLinearMap
    change HasFDerivWithinAt (fun z ↦ ∑' i, p i z n) (L' (∑' i, p i x (n + 1))) s x
    rw [L'.map_tsum (hsum (n + 1) x hx).of_norm]
    exact hasFDerivWithinAt_tsum_of_convex ((convex_Ici a).prod convex_univ) (hU (n + 1))
      (fun i z hz ↦ (hp i).fderivWithin n hn z hz)
      (fun i z hz ↦ (L.norm_map _).trans_le (hb (n + 1) i z hz)) (hsum n) hx
  · intro n hn
    exact continuousOn_tsum (fun i ↦ (hp i).cont n hn) (hU n) (hb n)

/-- At any fixed physical angle the complex angular jet has the termwise slow
Taylor series, also at the initial boundary. -/
theorem hasFTaylorSeriesUpToOn_complexLineForcingAngularJet (hf : RapidProfile a S f)
    (hp : p.1 ≠ 0) (j : ℕ) (θ : ℝ) :
    HasFTaylorSeriesUpToOn ∞ (fun z ↦ complexLineForcingAngularJet p M φ f j z θ)
      (fun z n ↦ ∑' k, lineForcingModeJet a p M φ f n j k z θ) (profileDomain a) := by
  let g (k : ℤ) (z : ProfilePoint) := lineForcingAngularFactor M φ j k θ * f z (k • p)
  have hg (k : ℤ) : ContDiffOn ℝ ∞ (g k) (profileDomain a) :=
    contDiffOn_const.mul (hf.1 (k • p))
  have he (n : ℕ) (k : ℤ) (z : ProfilePoint) (hz : z ∈ profileDomain a) :
      iteratedFDerivWithin ℝ n (g k) (profileDomain a) z =
        lineForcingModeJet a p M φ f n j k z θ := by
    change iteratedFDerivWithin ℝ n
      (lineForcingAngularFactor M φ j k θ • (fun y ↦ f y (k • p))) (profileDomain a) z = _
    exact iteratedFDerivWithin_const_smul_apply ((hf.1 (k • p)).contDiffWithinAt hz |>.of_le (by simp))
      (uniqueDiffOn_profile_domain a) hz
  choose C _ hC using fun n ↦ exists_weighted_lineForcingModeJet_majorant hf n j 0 0
  have h := hasFTaylorSeriesUpToOn_tsum_slow_halfSpace hg
    (U := fun n k ↦ ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j * (C n * (latticeWeight (k • p))⁻¹ ^ 8))
    (fun n ↦ ((summable_inv_lattice_weight_pow_eight.mul_left (C n)).comp_injective
      (line_index_inj hp)).mul_left _) (fun n k z hz ↦ by
        rw [he n k z hz]
        simpa only [profileSlowWeight, pow_zero, one_mul] using hC n p hp M φ k z hz θ)
  exact h.congr_series (fun n _ z hz ↦ tsum_congr (fun k ↦ he n k z hz))

/-- The mixed jet of the real forcing is the real projection of the Fourier
mixed jet. Slow derivatives are genuine within-derivatives at every slow point. -/
theorem iteratedFDerivWithin_iteratedDeriv_lineForcing (hf : RapidProfile a S f)
    (hp : p.1 ≠ 0) (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ) :
    iteratedFDerivWithin ℝ n
      (fun y : ProfilePoint ↦ iteratedDeriv j (fun t ↦ lineForcing p M φ f (y.1, y.2, t)) θ)
      (profileDomain a) z =
      Complex.reCLM.compContinuousMultilinearMap (∑' k, lineForcingModeJet a p M φ f n j k z θ) := by
  let g (y : ProfilePoint) := complexLineForcingAngularJet p M φ f j y θ
  have hT := hasFTaylorSeriesUpToOn_complexLineForcingAngularJet (M := M) (φ := φ) hf hp j θ
  have he : EqOn (fun y : ProfilePoint ↦
      iteratedDeriv j (fun t ↦ lineForcing p M φ f (y.1, y.2, t)) θ)
      (Complex.reCLM ∘ g) (profileDomain a) :=
    fun y hy ↦ congrFun (iteratedDeriv_lineForcing_eq_re_angularJet hf hp hy j) θ
  rw [iteratedFDerivWithin_congr he hz n,
    Complex.reCLM.iteratedFDerivWithin_comp_left (hT.contDiffOn.contDiffWithinAt hz)
      (uniqueDiffOn_profile_domain a) hz (by simp)]
  exact congrArg _ (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp)
    (uniqueDiffOn_profile_domain a) hz).symm

/-- For conjugate-symmetric input, embedding the real mixed jet into the complex
codomain recovers the full complex mode sum. -/
theorem ofReal_iteratedFDerivWithin_iteratedDeriv_lineForcing
    (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (hreal : ∀ y ∈ profileDomain a, LatticeConjSymmetric (f y))
    (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ) :
    Complex.ofRealCLM.compContinuousMultilinearMap
      (iteratedFDerivWithin ℝ n
        (fun y : ProfilePoint ↦ iteratedDeriv j (fun t ↦ lineForcing p M φ f (y.1, y.2, t)) θ)
        (profileDomain a) z) =
      ∑' k, lineForcingModeJet a p M φ f n j k z θ := by
  let R (y : ProfilePoint) := iteratedDeriv j (fun t ↦ lineForcing p M φ f (y.1, y.2, t)) θ
  let G (y : ProfilePoint) := complexLineForcingAngularJet p M φ f j y θ
  have hT := hasFTaylorSeriesUpToOn_complexLineForcingAngularJet (M := M) (φ := φ) hf hp j θ
  have hR : ContDiffOn ℝ ∞ R (profileDomain a) :=
    (hT.contDiffOn.continuousLinearMap_comp Complex.reCLM).congr (fun y hy ↦
      congrFun (iteratedDeriv_lineForcing_eq_re_angularJet hf hp hy j) θ)
  have he : EqOn (Complex.ofRealCLM ∘ R) G (profileDomain a) :=
    fun y hy ↦ ofReal_iteratedDeriv_lineForcing_eq_angularJet hf hp hy (hreal y hy) j θ
  rw [← Complex.ofRealCLM.iteratedFDerivWithin_comp_left (hR.contDiffWithinAt hz)
    (uniqueDiffOn_profile_domain a) hz (by simp), iteratedFDerivWithin_congr he hz n]
  exact (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp)
    (uniqueDiffOn_profile_domain a) hz).symm

/-- The weighted mixed jet is controlled by the weighted lattice seminorm at
slow order `n` and frequency order `j`, with the inverse covering degree and inverse generator height each
raised to the angular order. -/
theorem weighted_mixed_jet_lineForcing_le (hf : RapidProfile a S f) (hp : p.1 ≠ 0)
    (n j b c : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ) :
    profileSlowWeight S b c z *
      ‖iteratedFDerivWithin ℝ n
        (fun y : ProfilePoint ↦ iteratedDeriv j (fun t ↦ lineForcing p M φ f (y.1, y.2, t)) θ)
        (profileDomain a) z‖ ≤
      ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j *
        ∑' q, (latticeWeight q ^ j * profileSlowWeight S b c z) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ := by
  let W := profileSlowWeight S b c z
  let J (k : ℤ) := lineForcingModeJet a p M φ f n j k z θ
  let U (q : WaveLattice) := (latticeWeight q ^ j * W) *
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight S b c z)
  have hM : 0 ≤ ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j := line_jet_scale_nonneg hp M j
  have hJ : Summable (fun k ↦ ‖J k‖) := summable_lineForcingModeJet hf hp n j hz θ
  have hU : Summable U := hf.summable_weighted_jet n j b c hz
  have hUr := hU.comp_injective (line_index_inj hp)
  have hU₀ (q : WaveLattice) : 0 ≤ U q :=
    mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) hW)
      (norm_nonneg _)
  have hre : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one
    (fun x ↦ by simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul]
      using Complex.abs_re_le_norm x)
  rw [iteratedFDerivWithin_iteratedDeriv_lineForcing hf hp n j hz θ]
  change W * ‖Complex.reCLM.compContinuousMultilinearMap (∑' k, J k)‖ ≤ _
  calc
    _ ≤ W * ‖∑' k, J k‖ :=
      mul_le_mul_of_nonneg_left ((Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hre)) hW
    _ ≤ W * ∑' k, ‖J k‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hJ) hW
    _ = ∑' k, W * ‖J k‖ := (hJ.tsum_mul_left W).symm
    _ ≤ ∑' k : ℤ, ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j * U (k • p) :=
      (hJ.mul_left W).tsum_le_tsum (fun k ↦ weighted_modeJet_le hp n j b c k z θ)
        (hUr.mul_left _)
    _ = ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j * ∑' k : ℤ, U (k • p) := hUr.tsum_mul_left _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hUr.tsum_le_tsum_of_inj _ (line_index_inj hp)
      (fun q _ ↦ hU₀ q) (fun _ ↦ le_rfl) hU) hM

/-- For any prescribed derivative and weight orders the bound is uniform over all
nonzero-angular line generators, covering degrees, phases, and slow points.
The displayed factor gives the gain at positive angular order. -/
theorem exists_uniform_weighted_mixed_jet_lineForcing_bound (hf : RapidProfile a S f)
    (n j b c : ℕ) :
    ∃ C : ℝ, ∀ (p : WaveLattice), p.1 ≠ 0 → ∀ (M : ℕ) (φ : ℝ)
      (z : ProfilePoint), z ∈ profileDomain a → ∀ θ : ℝ,
      profileSlowWeight S b c z *
        ‖iteratedFDerivWithin ℝ n
          (fun y : ProfilePoint ↦ iteratedDeriv j (fun t ↦ lineForcing p M φ f (y.1, y.2, t)) θ)
          (profileDomain a) z‖ ≤ ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j * C := by
  obtain ⟨C, hC⟩ := hf.bounded_weighted_jet_sum n j b c
  exact ⟨C, fun p hp M φ z hz θ ↦
    (weighted_mixed_jet_lineForcing_le hf hp n j b c hz θ).trans
      (mul_le_mul_of_nonneg_left (hC z hz)
        (line_jet_scale_nonneg hp M j))⟩

/-- Extracting the Fourier coefficients of a rapid smooth periodic profile on a line
and pulling back synthesis by the positive-degree covering map recovers the
original profile. -/
theorem lineForcing_lineWaveCoefficients_eq (hp : p.1 ≠ 0) (hM : 0 < M)
    {g : ProfilePoint × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi))
    (hb : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S b c z * ‖iteratedFDeriv ℝ n g (z, t)‖ ≤ C)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (t : ℝ) :
    lineForcing p M φ (fun y ↦ lineWaveCoefficients p (fun u ↦ (g (y, u) : ℂ)))
      (z.1, z.2, (M : ℝ) * t + φ) = g (z, t) := by
  let F (y : ProfilePoint) := lineWaveCoefficients p (fun u ↦ (g (y, u) : ℂ))
  have hF : RapidProfile a S F := rapid_profile_line_wave_coefficients_real hp hg hper hb
  have hreal : LatticeConjSymmetric (F z) :=
    lattice_conj_symmetric_line_wave_coefficients hp (fun _ ↦ Complex.ofReal_im _)
  have hsum : Summable (AddCircle.fourierCoeffOn Real.two_pi_pos (fun u ↦ (g (z, u) : ℂ))) := by
    have hs : Summable (fun q ↦ ‖F z q‖) := by
      simpa only [pow_zero, one_mul] using (hF.slice hz) 0
    have hs' : Summable (fun k : ℤ ↦ ‖F z (k • p)‖) :=
      hs.comp_injective (line_index_inj hp)
    exact (by
      simpa only [F, line_wave_coefficients_apply_zsmul hp] using hs' :
      Summable (fun k ↦ ‖AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun u ↦ (g (z, u) : ℂ)) k‖)).of_norm
  have hcont : Continuous (fun u ↦ (g (z, u) : ℂ)) :=
    Complex.continuous_ofReal.comp (hg.continuous.comp (continuous_const.prodMk continuous_id))
  have hper' : Function.Periodic (fun u ↦ (g (z, u) : ℂ)) (2 * Real.pi) :=
    fun u ↦ congrArg Complex.ofReal (hper z hz u)
  have he (k : ℤ) :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) / (↑(2 * Real.pi) : ℂ) =
        (↑((k : ℝ) * t) : ℂ) * Complex.I := by
    push_cast
    apply (div_eq_iff (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).2
    ring
  have harg : ((M : ℝ) * t + φ - φ) / (M : ℝ) = t := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')]
  apply Complex.ofReal_injective
  rw [ofReal_lineForcing_eq_tsum hreal, harg]
  simpa only [he, F, line_wave_coefficients_apply_zsmul hp] using
    (hasSum_fourierCoeffOn_mul_exp Real.two_pi_pos hcont hper' hsum t).tsum_eq

/-- Projection to a common line and real synthesis commute with finite
superposition of rapid profiles. -/
theorem lineForcing_finset_sum {ι : Type*} (I : Finset ι)
    {F : ι → ProfilePoint → WaveLattice → ℂ} (hF : ∀ i ∈ I, RapidProfile a S (F i))
    (hp : p.1 ≠ 0) {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ) :
    lineForcing p M φ (fun y q ↦ ∑ i ∈ I, F i y q) (z.1, z.2, θ) =
      ∑ i ∈ I, lineForcing p M φ (F i) (z.1, z.2, θ) := by
  simp only [lineForcing, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun i hi ↦
    (summable_norm_line_forcing_terms (M := M) (φ := φ) (hF i hi) hp hz θ).of_norm)]
  exact map_sum Complex.reCLM _ _

/-- The complex series reconstructs the mixed derivative of a finite superposition
of real profiles on a common line, including at the initial time. -/
theorem ofReal_mixed_jet_lineForcing_finset_sum {ι : Type*} (I : Finset ι)
    {F : ι → ProfilePoint → WaveLattice → ℂ} (hF : ∀ i ∈ I, RapidProfile a S (F i))
    (hreal : ∀ i ∈ I, ∀ y ∈ profileDomain a, LatticeConjSymmetric (F i y))
    (hp : p.1 ≠ 0) (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (θ : ℝ) :
    Complex.ofRealCLM.compContinuousMultilinearMap
      (iteratedFDerivWithin ℝ n
        (fun y : ProfilePoint ↦ iteratedDeriv j
          (fun t ↦ ∑ i ∈ I, lineForcing p M φ (F i) (y.1, y.2, t)) θ)
        (profileDomain a) z) =
      ∑' k, lineForcingModeJet a p M φ (fun y q ↦ ∑ i ∈ I, F i y q) n j k z θ := by
  have he : EqOn (fun y : ProfilePoint ↦ iteratedDeriv j
        (fun t ↦ ∑ i ∈ I, lineForcing p M φ (F i) (y.1, y.2, t)) θ)
      (fun y : ProfilePoint ↦ iteratedDeriv j
        (fun t ↦ lineForcing p M φ (fun v q ↦ ∑ i ∈ I, F i v q) (y.1, y.2, t)) θ)
      (profileDomain a) := fun y hy ↦ congrFun (congrArg (iteratedDeriv j)
        (funext (fun t ↦ (lineForcing_finset_sum I hF hp hy t).symm))) θ
  rw [iteratedFDerivWithin_congr he hz n]
  exact ofReal_iteratedFDerivWithin_iteratedDeriv_lineForcing (RapidProfile.finset_sum hF) hp
    (fun y hy ↦ lattice_conj_symmetric_finset_sum (fun i hi ↦ hreal i hi y hy)) n j hz θ

end NLW
