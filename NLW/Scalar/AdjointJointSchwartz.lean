module

public import NLW.Scalar.AdjointSecondPair
import all NLW.Scalar.AdjointGraphConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint Schwartz regularity of the saturated carrier test -/

public section

open Function Set Filter MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap Topology LineDeriv Laplacian

namespace NLW

section PartialFourier

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

private noncomputable def spatialPhase (r : ℝ) : ℂ := Complex.exp (r * Complex.I)

private theorem contDiff_spatialPhase : ContDiff ℝ ∞ spatialPhase := by
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem norm_iteratedFDeriv_spatialPhase (j : ℕ) (r : ℝ) :
    ‖iteratedFDeriv ℝ j spatialPhase r‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hd (r : ℝ) : HasDerivAt spatialPhase (Complex.I * spatialPhase r) r := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const Complex.I).cexp
    change HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((r : ℂ) * Complex.I)) r
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, mul_one, mul_comm] using h
  induction j generalizing r with
  | zero => simp [spatialPhase, Complex.norm_exp_ofReal_mul_I]
  | succ j ih =>
    rw [iteratedDeriv_succ', show deriv spatialPhase = _ from funext (fun x ↦ (hd x).deriv),
      iteratedDeriv_const_mul_field, norm_mul, Complex.norm_I, one_mul, ih]

private noncomputable def spatialPhaseLinear (y : Y) : (ℝ × Y) →L[ℝ] ℝ :=
  (-2 * Real.pi) • (innerSL ℝ y).comp (ContinuousLinearMap.snd ℝ ℝ Y)

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem norm_spatialPhaseLinear_le (y : Y) :
    ‖spatialPhaseLinear y‖ ≤ (2 * Real.pi) * (1 + ‖y‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  change ‖(-2 * Real.pi) * inner ℝ y p.2‖ ≤ _
  rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_assoc (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm (𝕜 := ℝ) y p.2).trans (mul_le_mul (by linarith) (norm_snd_le p)
      (norm_nonneg _) (by linarith [norm_nonneg y])))
      (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) Real.pi_pos.le)

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem bound_phase_derivative (j : ℕ) (p : ℝ × Y) (y : Y) :
    ‖iteratedFDeriv ℝ j (spatialPhase ∘ spatialPhaseLinear y) p‖ ≤
      (2 * Real.pi) ^ j * (1 + ‖y‖) ^ j := by
  rw [(spatialPhaseLinear y).iteratedFDeriv_comp_right contDiff_spatialPhase p
    (mod_cast le_top), ← mul_pow]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
    rw [norm_iteratedFDeriv_spatialPhase, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    gcongr
    exact norm_spatialPhaseLinear_le y)

private noncomputable def spatialSlice (f : 𝓢(ℝ × Y, ℂ)) (t : ℝ) : 𝓢(Y, ℂ) :=
  (SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun y : Y ↦ (t, y))
    (by
      have h : (fun y : Y ↦ (t, y)) =
          (fun _ : Y ↦ (t, (0 : Y))) + (ContinuousLinearMap.inr ℝ ℝ Y : Y → ℝ × Y) := by
        ext y <;> simp
      rw [h]
      exact (Function.HasTemperateGrowth.const _).add
        (ContinuousLinearMap.inr ℝ ℝ Y).hasTemperateGrowth)
    (K := 1) (by
      intro a b
      simpa only [ENNReal.coe_one, one_mul, Prod.edist_eq, edist_self, zero_max] using
        (le_rfl : edist a b ≤ edist a b))) f

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem norm_time_slice_iteratedFDeriv (f : 𝓢(ℝ × Y, ℂ)) (j : ℕ)
    (p : ℝ × Y) (y : Y) :
    ‖iteratedFDeriv ℝ j (fun z : ℝ × Y ↦ f (z.1, y)) p‖ ≤
      ‖iteratedFDeriv ℝ j f (p.1, y)‖ := by
  let L : (ℝ × Y) →L[ℝ] (ℝ × Y) :=
    (ContinuousLinearMap.inl ℝ ℝ Y).comp (ContinuousLinearMap.fst ℝ ℝ Y)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ by
    simpa [L] using norm_fst_le z)
  have he : (fun z : ℝ × Y ↦ f (z.1, y)) = (fun z ↦ f ((0,y) + z)) ∘ L := by
    funext z
    simp [L]
  have ht : ContDiff ℝ ∞ (fun z : ℝ × Y ↦ f ((0,y) + z)) :=
    (f.smooth ⊤).comp (by fun_prop)
  rw [he, L.iteratedFDeriv_comp_right ht p (mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hp : (0, y) + L p = (p.1, y) := by simp [L]
  rw [iteratedFDeriv_comp_add_left j (0,y) (L p), hp]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

private theorem bounded_derivatives_spatialFourier (f : 𝓢(ℝ × Y, ℂ)) :
    let g (p : ℝ × Y) := 𝓕 (spatialSlice f p.1 : Y → ℂ) p.2
    ContDiff ℝ ∞ g ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ j g p‖ ≤ C := by
  let F (p : ℝ × Y) (y : Y) := spatialPhase (spatialPhaseLinear y p) * f (p.1, y)
  have hf (y : Y) : ContDiff ℝ ∞ (F · y) :=
    (contDiff_spatialPhase.comp (spatialPhaseLinear y).contDiff).mul
      (f.smooth ⊤ |>.comp (contDiff_fst.prodMk contDiff_const))
  have hF : ContDiff ℝ ∞ (uncurry F) := by
    have hlin : (fun p : (ℝ × Y) × Y ↦ spatialPhaseLinear p.2 p.1) =
        fun p ↦ (-2 * Real.pi) * inner ℝ p.2 p.1.2 := rfl
    have hphase : ContDiff ℝ ∞ (fun p : (ℝ × Y) × Y ↦ spatialPhaseLinear p.2 p.1) := by
      rw [hlin]
      exact contDiff_const.mul (ContDiff.inner ℝ contDiff_snd (contDiff_snd.comp contDiff_fst))
    exact (contDiff_spatialPhase.comp hphase).mul
      (f.smooth ⊤ |>.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
  let l := (volume : Measure Y).integrablePower
  have hbound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p y,
      ‖iteratedFDeriv ℝ j (F · y) p‖ ≤ C * (1 + ‖y‖) ^ (-(l : ℝ)) := by
    let A (i : ℕ) := 2 ^ (j + l) *
      (Finset.Iic (j + l, i)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
    have hA (i : ℕ) : 0 ≤ A i := by unfold A; positivity
    have hu (i : ℕ) (p : ℝ × Y) (y : Y) :
        ‖iteratedFDeriv ℝ i (fun z : ℝ × Y ↦ f (z.1, y)) p‖ ≤ A i / (1 + ‖y‖) ^ (j + l) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (norm_snd_le (p.1, y)) 1) (j + l)) (norm_time_slice_iteratedFDeriv f i p y)
        (norm_nonneg _) (by positivity)).trans
        (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
          (m := (j + l, i)) le_rfl le_rfl f (p.1, y))
    let C := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (2 * Real.pi) ^ i * A (j - i)
    refine ⟨C, Finset.sum_nonneg (fun i _ ↦ by positivity), fun p y ↦ ?_⟩
    have hm := norm_iteratedFDeriv_mul_le
      (contDiff_spatialPhase.comp (spatialPhaseLinear y).contDiff)
      (f.smooth ⊤ |>.comp (contDiff_fst.prodMk (contDiff_const (c := y)))) p (mod_cast le_top : j ≤ (∞ : ℕ∞ω))
    refine hm.trans ?_
    change _ ≤ C * (1 + ‖y‖) ^ (-(l : ℝ))
    dsimp only [C]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hiy : (1 + ‖y‖) ^ i ≤ (1 + ‖y‖) ^ j :=
      pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by simpa using hi)
    calc
      _ ≤ (j.choose i : ℝ) * ((2 * Real.pi) ^ i * (1 + ‖y‖) ^ j) *
          (A (j - i) / (1 + ‖y‖) ^ (j + l)) := by
        gcongr
        · exact (bound_phase_derivative i p y).trans (by gcongr)
        · exact hu _ _ _
      _ = _ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]
        field_simp
  choose C hC hCy using hbound
  let bound (j : ℕ) (y : Y) := C j * (1 + ‖y‖) ^ (-(l : ℝ))
  have hb (j : ℕ) : Integrable (bound j) :=
    (Measure.integrable_pow_neg_integrablePower (volume : Measure Y)).const_mul _
  have hp (p : ℝ × Y) (j : ℕ) :
      Continuous (fun y ↦ iteratedFDeriv ℝ j (F · y) p) := by
    let L := ContinuousLinearMap.inl ℝ (ℝ × Y) Y
    have he (y : Y) : iteratedFDeriv ℝ j (F · y) p =
        (iteratedFDeriv ℝ j (uncurry F) (p, y)).compContinuousLinearMap fun _ ↦ L := by
      have hs : (F · y) = (fun z ↦ uncurry F ((0,y) + z)) ∘ L := by
        funext z
        simp [L, uncurry]
      have htrans : ContDiff ℝ ∞ (fun z ↦ uncurry F ((0,y) + z)) :=
        hF.comp (by fun_prop)
      rw [hs, L.iteratedFDeriv_comp_right htrans p (mod_cast le_top),
        iteratedFDeriv_comp_add_left]
      simp [L]
    simp_rw [he]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)
      (fun _ : Fin j ↦ L)).continuous.comp
      ((hF.continuous_iteratedFDeriv (mod_cast le_top)).comp
        (continuous_const.prodMk continuous_id))
  have ht := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (F := F) (p := fun p y ↦ ftaylorSeries ℝ (F · y) p)
    (s := univ) (n := ∞) (μ := (volume : Measure Y)) (bound := bound) isOpen_univ
    (fun p _ j _ ↦ (hp p j).aestronglyMeasurable)
    (Eventually.of_forall fun y p _ j _ ↦ hCy j p y)
    (fun j _ ↦ hb j)
    (Eventually.of_forall fun y ↦ (hasFTaylorSeriesUpToOn_univ_iff.mpr (hf y).ftaylorSeries))
  have he (p : ℝ × Y) : 𝓕 (spatialSlice f p.1 : Y → ℂ) p.2 = ∫ y, F p y := by
    rw [Real.fourier_eq']
    rfl
  simp_rw [he]
  refine ⟨contDiffOn_univ.mp ht.contDiffOn, fun j ↦ ⟨∫ y, bound j y, fun p ↦ ?_⟩⟩
  rw [← iteratedFDerivWithin_univ,
    ← ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_univ (mem_univ p)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (hb j)
      (Eventually.of_forall fun y ↦ hCy j p y))

private noncomputable def spatialWeight (p : ℝ × Y) : ℝ := 1 + p.1 ^ 2 + ‖p.2‖ ^ 2

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem spatialWeight_ge_one (p : ℝ × Y) : 1 ≤ spatialWeight p := by
  dsimp [spatialWeight]
  linarith [sq_nonneg p.1, sq_nonneg ‖p.2‖]

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem spatialWeight_hasTemperateGrowth :
    (spatialWeight : ℝ × Y → ℝ).HasTemperateGrowth := by
  unfold spatialWeight
  exact ((Function.HasTemperateGrowth.const _).add
    ((ContinuousLinearMap.fst ℝ ℝ Y).hasTemperateGrowth.pow 2)).add
    ((Function.hasTemperateGrowth_norm_sq Y).comp
      (ContinuousLinearMap.snd ℝ ℝ Y).hasTemperateGrowth)

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem one_add_norm_le_spatialWeight (p : ℝ × Y) :
    1 + ‖p‖ ≤ 2 * spatialWeight p := by
  have h : ‖p‖ ≤ 1 + p.1 ^ 2 + ‖p.2‖ ^ 2 := by
    rw [norm_prod_le_iff]
    constructor
    · rw [← sq_abs p.1, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|p.1| - 1 / 2), sq_nonneg ‖p.2‖]
    · nlinarith [sq_nonneg (‖p.2‖ - 1 / 2), sq_nonneg p.1]
  change ‖p‖ ≤ spatialWeight p at h
  linarith [spatialWeight_ge_one p]

private noncomputable def spatialLaplacian (f : 𝓢(ℝ × Y, ℂ)) : 𝓢(ℝ × Y, ℂ) :=
  let b := stdOrthonormalBasis ℝ Y
  ∑ i, ∂_{((0 : ℝ), b i)} (∂_{((0 : ℝ), b i)} f)

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem spatialSlice_lineDeriv (f : 𝓢(ℝ × Y, ℂ)) (t : ℝ) (d : Y) :
    spatialSlice (∂_{((0 : ℝ),d)} f) t = ∂_{d} (spatialSlice f t) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : (fun y : Y ↦ (t, y)) =
      (fun y : Y ↦ (t, (0 : Y)) + ContinuousLinearMap.inr ℝ ℝ Y y) := by
    funext y
    simp
  change (∂_{((0 : ℝ),d)} f) (t, x) =
    fderiv ℝ (f ∘ fun y : Y ↦ (t, y)) x d
  have h₀ : HasFDerivAt (fun y : Y ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ Y) x :=
    he.symm ▸ (ContinuousLinearMap.inr ℝ ℝ Y).hasFDerivAt.const_add (t, (0 : Y))
  have h := (f.hasFDerivAt (t,x)).comp x h₀
  rw [h.fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rfl

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem spatialSlice_laplacian (f : 𝓢(ℝ × Y, ℂ)) (t : ℝ) :
    spatialSlice (spatialLaplacian f) t = Δ (spatialSlice f t) := by
  unfold spatialLaplacian
  rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ Y)]
  have hsum (g : Fin (Module.finrank ℝ Y) → 𝓢(ℝ × Y, ℂ)) :
      spatialSlice (∑ i, g i) t = ∑ i, spatialSlice (g i) t := by
    ext x
    simp only [sum_apply]
    change (∑ i, g i) (t,x) = _
    simp only [sum_apply]
    rfl
  rw [hsum]
  exact Finset.sum_congr rfl (fun i _ ↦ by
    rw [spatialSlice_lineDeriv, spatialSlice_lineDeriv])

private noncomputable def partialFourierInputWeight (f : 𝓢(ℝ × Y, ℂ)) : 𝓢(ℝ × Y, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × Y ↦ 1 + p.1 ^ 2) f -
    ((2 * Real.pi) ^ 2)⁻¹ • spatialLaplacian f

private theorem fourier_partialFourierInputWeight (f : 𝓢(ℝ × Y, ℂ)) (p : ℝ × Y) :
    𝓕 (spatialSlice (partialFourierInputWeight f) p.1 : Y → ℂ) p.2 =
      spatialWeight p • 𝓕 (spatialSlice f p.1 : Y → ℂ) p.2 := by
  have hs : (fun p : ℝ × Y ↦ 1 + p.1 ^ 2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).add
      ((ContinuousLinearMap.fst ℝ ℝ Y).hasTemperateGrowth.pow 2)
  have he : spatialSlice (partialFourierInputWeight f) p.1 =
      (1 + p.1 ^ 2) • spatialSlice f p.1 - ((2 * Real.pi) ^ 2)⁻¹ • Δ (spatialSlice f p.1) := by
    let G := SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × Y ↦ 1 + p.1 ^ 2) f
    have hm : spatialSlice G p.1 = (1 + p.1 ^ 2) • spatialSlice f p.1 := by
      ext x
      change G (p.1,x) = (1 + p.1 ^ 2) • f (p.1,x)
      exact SchwartzMap.smulLeftCLM_apply_apply hs f _
    have hlin : spatialSlice (partialFourierInputWeight f) p.1 =
        spatialSlice G p.1 - ((2 * Real.pi) ^ 2)⁻¹ • spatialSlice (spatialLaplacian f) p.1 := by
      ext x
      rfl
    rw [hlin, hm, spatialSlice_laplacian]
  rw [← SchwartzMap.fourier_coe, he, FourierTransform.fourier_sub]
  simp only [sub_apply]
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM]
  simp only [FourierTransform.fourier_smul, smul_apply,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq Y),
    SchwartzMap.fourier_coe]
  rw [smul_smul, mul_neg, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0), neg_smul,
    sub_neg_eq_add, one_smul, ← add_smul]
  rfl

private theorem bounded_derivatives_weighted_spatialFourier (f : 𝓢(ℝ × Y, ℂ)) (k : ℕ) :
    let g (p : ℝ × Y) := spatialWeight p ^ k • 𝓕 (spatialSlice f p.1 : Y → ℂ) p.2
    ContDiff ℝ ∞ g ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ j g p‖ ≤ C := by
  induction k generalizing f with
  | zero =>
      simpa only [pow_zero, one_smul] using bounded_derivatives_spatialFourier f
  | succ k ih =>
      simpa only [fourier_partialFourierInputWeight, smul_smul, ← pow_succ] using
        ih (partialFourierInputWeight f)


omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem exists_inverseWeight_derivative_bound (k n : ℕ) :
    ∃ a : ℕ, ∀ j ≤ n, ∃ C : ℝ, ∀ p : ℝ × Y,
      ‖p‖ ^ k * ‖iteratedFDeriv ℝ j
        (fun q : ℝ × Y ↦ (spatialWeight q) ^ (-(a : ℝ))) p‖ ≤ C := by
  obtain ⟨m, D, hD, hder⟩ :=
    (spatialWeight_hasTemperateGrowth (Y := Y)).norm_iteratedFDeriv_le_uniform n
  let a : ℕ := k + m * n
  let r : ℝ := -(a : ℝ)
  let A := ∑ i ∈ Finset.range (n + 1), ‖(descPochhammer ℝ i).eval r‖
  have hA₀ : 0 ≤ A := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  let T := Ioi (0 : ℝ)
  have hT : Set.range (spatialWeight : ℝ × Y → ℝ) ⊆ T := by
    rintro _ ⟨p, rfl⟩
    exact zero_lt_one.trans_le (spatialWeight_ge_one p)
  have hr : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ r) T :=
    contDiffOn_fun_id.rpow_const_of_ne (fun x hx ↦ (show 0 < x from hx).ne')
  have hA (i : ℕ) (hi : i ≤ n) (p : ℝ × Y) :
      ‖iteratedFDerivWithin ℝ i (fun x : ℝ ↦ x ^ r) T (spatialWeight p)‖ ≤
        A * (spatialWeight p) ^ r := by
    have hpos := zero_lt_one.trans_le (spatialWeight_ge_one p)
    have hx : spatialWeight p ∈ T := hpos
    rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioi.uniqueDiffOn
        ((Real.contDiffAt_rpow_const_of_ne hpos.ne') :
          ContDiffAt ℝ i (fun x : ℝ ↦ x ^ r) (spatialWeight p)) hx,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Real.iter_deriv_rpow_const, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    apply mul_le_mul
    · exact Finset.single_le_sum (s := Finset.range (n + 1))
        (f := fun i ↦ ‖(descPochhammer ℝ i).eval r‖) (fun i _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
    · exact Real.rpow_le_rpow_of_exponent_le (spatialWeight_ge_one p)
        (sub_le_self _ (Nat.cast_nonneg i))
    · positivity
    · exact hA₀
  refine ⟨a, fun j hj ↦ ⟨(j.factorial : ℝ) * A * (1 + D) ^ j * 2 ^ (k + m * j), fun p ↦ ?_⟩⟩
  have hpos := zero_lt_one.trans_le (spatialWeight_ge_one p)
  let E := (1 + D) * (1 + ‖p‖) ^ m
  have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by linarith [norm_nonneg p]))
  have hb (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDeriv ℝ i spatialWeight p‖ ≤ E ^ i := by
    calc
      _ ≤ D * (1 + ‖p‖) ^ m := hder i (hij.trans hj) p
      _ ≤ E := by dsimp [E]; gcongr; linarith
      _ ≤ E ^ i := le_self_pow₀ hE (by omega)
  have hcomp := norm_iteratedFDeriv_comp_le' hT (isOpen_Ioi.uniqueDiffOn) hr
    (spatialWeight_hasTemperateGrowth (Y := Y)).1 (mod_cast le_top : j ≤ (∞ : ℕ∞ω)) p
    (fun i hi ↦ hA i (hi.trans hj) p) hb
  change ‖p‖ ^ k * ‖iteratedFDeriv ℝ j ((fun x : ℝ ↦ x ^ r) ∘ spatialWeight) p‖ ≤ _
  calc
    _ ≤ ‖p‖ ^ k * ((j.factorial : ℝ) * (A * spatialWeight p ^ r) * E ^ j) :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ ≤ (1 + ‖p‖) ^ k * ((j.factorial : ℝ) * (A * spatialWeight p ^ r) * E ^ j) := by
      gcongr
      linarith
    _ = (j.factorial : ℝ) * A * (1 + D) ^ j *
        ((1 + ‖p‖) ^ (k + m * j) * spatialWeight p ^ r) := by
      dsimp [E]
      rw [mul_pow, ← pow_mul, pow_add]
      ring
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ (2 * spatialWeight p) ^ (k + m * j) * spatialWeight p ^ r := by
          gcongr
          exact one_add_norm_le_spatialWeight p
        _ = 2 ^ (k + m * j) * (spatialWeight p ^ (k + m * j) * spatialWeight p ^ r) := by
          rw [mul_pow, mul_assoc]
        _ ≤ 2 ^ (k + m * j) * 1 := by
          gcongr
          rw [← Real.rpow_natCast, ← Real.rpow_add hpos, ← Real.rpow_zero (spatialWeight p)]
          exact Real.rpow_le_rpow_of_exponent_le (spatialWeight_ge_one p)
            (by dsimp [r]; exact sub_nonpos.mpr (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left m hj) k))
        _ = _ := mul_one _

/-- Fourier transform in the spatial variable preserves joint Schwartz regularity. -/
noncomputable def jointSpatialFourier (f : 𝓢(ℝ × Y, ℂ)) : 𝓢(ℝ × Y, ℂ) where
  toFun p := 𝓕 (spatialSlice f p.1 : Y → ℂ) p.2
  smooth' := (bounded_derivatives_spatialFourier f).1
  decay' := by
    intro k n
    obtain ⟨a, ha⟩ := exists_inverseWeight_derivative_bound (Y := Y) k n
    let v (p : ℝ × Y) := spatialWeight p ^ (-(a : ℝ))
    let w (p : ℝ × Y) := spatialWeight p ^ a • 𝓕 (spatialSlice f p.1 : Y → ℂ) p.2
    have hv : ContDiff ℝ ∞ v :=
      ContDiff.rpow_const_of_ne (spatialWeight_hasTemperateGrowth (Y := Y)).1
        (fun p ↦ (zero_lt_one.trans_le (spatialWeight_ge_one p)).ne')
    have hw := bounded_derivatives_weighted_spatialFourier f a
    change ContDiff ℝ ∞ w ∧ _ at hw
    have he : (fun p : ℝ × Y ↦ 𝓕 (spatialSlice f p.1 : Y → ℂ) p.2) = fun p ↦ v p • w p := by
      funext p
      change _ = (spatialWeight p ^ (-(a : ℝ))) •
        ((spatialWeight p ^ a) • 𝓕 (spatialSlice f p.1 : Y → ℂ) p.2)
      rw [smul_smul, Real.rpow_neg (zero_lt_one.trans_le (spatialWeight_ge_one p)).le,
        Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le (spatialWeight_ge_one p)).ne'), one_smul]
    choose C hC using (fun i : Fin (n + 1) ↦ ha i (Nat.lt_succ_iff.mp i.isLt))
    choose D hD using hw.2
    let C' (i : ℕ) := ∑ j : Fin (n + 1), |C j|
    have hC' (i : ℕ) (hi : i ≤ n) (p : ℝ × Y) :
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ i v p‖ ≤ C' i :=
      (hC ⟨i, Nat.lt_succ_iff.mpr hi⟩ p).trans
        ((le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ _)))
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C' i * |D (n-i)|, fun p ↦ ?_⟩
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hv hw.1 p
      (mod_cast le_top : n ≤ (∞ : ℕ∞ω))) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ = (n.choose i : ℝ) * (‖p‖ ^ k * ‖iteratedFDeriv ℝ i v p‖) *
          ‖iteratedFDeriv ℝ (n-i) w p‖ := by ring
      _ ≤ _ := by
        gcongr
        · exact hC' i (by simpa using hi) p
        · exact (hD (n-i) p).trans (le_abs_self _)

/-- Evaluation of the joint spatial Fourier transform is the Fourier transform
of the corresponding spatial slice. -/
theorem jointSpatialFourier_apply (f : 𝓢(ℝ × Y, ℂ)) (t : ℝ) (y : Y) :
    jointSpatialFourier f (t,y) = 𝓕 (fun z ↦ f (t,z)) y := by
  change 𝓕 (spatialSlice f t : Y → ℂ) y = _
  rfl

/-- Spatial Fourier inversion on joint Schwartz functions. -/
noncomputable def jointSpatialFourierInv (f : 𝓢(ℝ × Y, ℂ)) : 𝓢(ℝ × Y, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (LinearIsometryEquiv.neg ℝ (E := Y)).toContinuousLinearEquiv)
    (jointSpatialFourier f)

/-- The inverse joint spatial Fourier transform evaluates slice by slice. -/
theorem jointSpatialFourierInv_apply (f : 𝓢(ℝ × Y, ℂ)) (t : ℝ) (y : Y) :
    jointSpatialFourierInv f (t,y) = 𝓕⁻ (fun z ↦ f (t,z)) y := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact jointSpatialFourier_apply f t (-y)

end PartialFourier

section Carrier

variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "CT" => ScalarCoordinates n
local notation "FT" => ℝ × Y

local instance : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure :=
  isAddHaarMeasure_volume_pi (Fin n)

local instance : (volume : Measure CT).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem exists_jointTemperate_time_extension {J : Set ℝ} (hJ : IsCompact J)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    ∃ G : ℝ → ℝ, G.HasTemperateGrowth ∧ EqOn G H J := by
  obtain ⟨R, hR⟩ := hJ.isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : ℝ) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  refine ⟨(b : ℝ → ℝ) * H, b.hasCompactSupport.mul_right.hasTemperateGrowth
    (b.contDiff.mul hH), fun t ht ↦ ?_⟩
  change b t * H t = H t
  rw [b.one_of_mem_closedBall ((Metric.closedBall_subset_closedBall (le_max_left R 1)) (hR ht)),
    one_mul]

/-- Joint time and frequency derivatives of the saturated symbol have polynomial
bounds when the scale has temperate growth. A smooth scale can be localized to
any compact time set using a compactly supported smooth extension. -/
theorem hasTemperateGrowth_joint_carrierQ {H : ℝ → ℝ} (hH : H.HasTemperateGrowth) :
    (fun p : FT ↦ carrierQ (H p.1) (adjointAngularFrequency p.2)).HasTemperateGrowth := by
  let L : FT →L[ℝ] Y := (2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ Y
  let B (p : FT) := japaneseBracket (L p)
  have hB : B.HasTemperateGrowth := by
    change (japaneseBracket ∘ L).HasTemperateGrowth
    have hj : (japaneseBracket : Y → ℝ).HasTemperateGrowth := by
      change (fun x : Y ↦ Real.sqrt (1 + ‖x‖ ^ 2)).HasTemperateGrowth
      simpa only [Real.sqrt_eq_rpow] using
        Function.hasTemperateGrowth_one_add_norm_sq_rpow Y (1 / 2)
    exact hj.comp L.hasTemperateGrowth
  let M (p : FT) := H p.1 * B p
  have hM : M.HasTemperateGrowth :=
    (hH.comp (ContinuousLinearMap.fst ℝ ℝ Y).hasTemperateGrowth).mul hB
  have h := hB.mul ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-(1 / 2))).comp hM)
  convert h using 1
  funext p
  change B p / Real.sqrt (1 + M p ^ 2) =
    B p * (1 + ‖M p‖ ^ 2) ^ (-(1 / 2 : ℝ))
  rw [Real.norm_eq_abs, sq_abs, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Every joint derivative of the actual carrier symbol is polynomially
bounded on a compact time set, even for a scale with unrestricted growth
outside that set. -/
theorem norm_iteratedFDeriv_joint_carrierQ_le_on_compact_time
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {J : Set ℝ} (hJ : IsCompact J) (j : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ p : FT, p.1 ∈ J →
      ‖iteratedFDeriv ℝ j (fun q : FT ↦ carrierQ (H q.1) (adjointAngularFrequency q.2)) p‖ ≤
        C * (1 + ‖p‖) ^ m := by
  obtain ⟨R, hR⟩ := hJ.isBounded.subset_closedBall 0
  obtain ⟨G, hG, hGH⟩ := exists_jointTemperate_time_extension
    (isCompact_closedBall (0 : ℝ) (R + 1)) hH
  obtain ⟨m, C, hC, hb⟩ := (hasTemperateGrowth_joint_carrierQ (n := n) hG)
    |>.norm_iteratedFDeriv_le_uniform j
  refine ⟨m, C, hC, fun p hp ↦ ?_⟩
  have hp' : p.1 ∈ Metric.ball (0 : ℝ) (R + 1) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hR hp)).trans_lt (by linarith))
  have he : (fun q : FT ↦ carrierQ (H q.1) (adjointAngularFrequency q.2)) =ᶠ[𝓝 p]
      (fun q : FT ↦ carrierQ (G q.1) (adjointAngularFrequency q.2)) := by
    have hm := (continuous_fst.continuousAt (x := p)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hp')
    filter_upwards [hm] with q hq
    exact congrArg (fun x ↦ carrierQ x (adjointAngularFrequency q.2))
      (hGH (Metric.ball_subset_closedBall hq)).symm
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hb j le_rfl p

/-- The saturated physical test is jointly Schwartz, with its original
compact time support. The frequency profile is the spatial partial Fourier
transform of the original compact test multiplied by the actual carrier symbol. -/
theorem exists_schwartz_adjointCarrierQPhysical {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) {H : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) :
    ∃ u : 𝓢(CT, ℂ), (u : CT → ℂ) = adjointCarrierQPhysical hw hc H ∧
      tsupport u ⊆ (Prod.fst '' tsupport w) ×ˢ univ := by
  let J := Prod.fst '' tsupport w
  have hJ : IsCompact J := hc.image continuous_fst
  have hwJ : tsupport w ⊆ J ×ˢ univ := fun p hp ↦ ⟨mem_image_of_mem _ hp, mem_univ _⟩
  obtain ⟨G, hG, hGH⟩ := exists_jointTemperate_time_extension hJ hH
  let e : FT ≃L[ℝ] CT := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (hc.toSchwartzMap hw)
  let m (p : FT) := carrierQ (G p.1) (adjointAngularFrequency p.2)
  let v := SchwartzMap.smulLeftCLM ℂ m (jointSpatialFourier f)
  let u := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm (jointSpatialFourierInv v)
  have he (t : ℝ) (ξ : Y) : jointSpatialFourier f (t,ξ) = scalarSpatialFourier w (t, ξ) := by
    rw [jointSpatialFourier_apply]
    rfl
  have hm (t : ℝ) (ξ : Y) :
      v (t, ξ) = 𝓕 (adjointCarrierQTest hw hc H t) ξ := by
    rw [show v (t, ξ) = m (t, ξ) • jointSpatialFourier f (t, ξ) from
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_joint_carrierQ hG) _ _,
      he, fourier_adjointCarrierQTest_apply]
    by_cases ht : t ∈ J
    · rw [show m (t, ξ) = carrierQ (H t) (adjointAngularFrequency ξ) from
        congrArg (fun r ↦ carrierQ r (adjointAngularFrequency ξ)) (hGH ht)]
    · have hz : (w ∘ scalarSliceMap t : Y → ℂ) = 0 := by
        funext y
        change w (t, WithLp.ofLp y) = 0
        exact image_eq_zero_of_notMem_tsupport (fun hy ↦ ht (hwJ hy).1)
      rw [show scalarSpatialFourier w (t, ξ) = 0 by
        rw [scalarSpatialFourier, hz, Real.fourier_eq']; simp, smul_zero, smul_zero]
  have hu : (u : CT → ℂ) = adjointCarrierQPhysical hw hc H := by
    funext x
    change jointSpatialFourierInv v (x.1, WithLp.toLp 2 x.2) = _
    rw [jointSpatialFourierInv_apply, funext (hm x.1),
      ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    rfl
  exact ⟨u, hu, hu.symm ▸ tsupport_adjointCarrierQPhysical_subset hw hc H hJ.isClosed hwJ⟩

/-- Compact smooth tests converge to the actual saturated test in the physical
operator graph, including the carrier-weighted transport, spatial gradients,
and full shifted operator with its rapid potential. -/
theorem exists_compact_adjointCarrierQPhysical_graph_approximation
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) (hb : ∀ i j, (b i j).HasTemperateGrowth)
    {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} (hV₀ : ContDiff ℝ ∞ V₀) (hW₀ : W₀.HasTemperateGrowth)
    {h : ℝ} (hh : 0 < h) (δ c : ℝ) :
    let J := Prod.fst '' tsupport w
    let H := carrierScale h δ
    let V (x : CT) := (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
    let u := adjointCarrierQPhysical hw hc H
    ∃ v : ℕ → 𝓢(CT, ℂ),
      (∀ k, HasCompactSupport (v k : CT → ℂ) ∧ tsupport (v k) ⊆ J ×ˢ univ) ∧
      (∀ z : CT → ℂ, (z = u ∨ ∃ k, z = (v k : CT → ℂ)) →
        MemLp z 2 volume ∧
        MemLp (scalarTimeWeight H (scalarTransport B z)) 2 volume ∧
        MemLp (scalarTimeWeight (fun t ↦ H t ^ 2) (scalarShiftedOperator B b V c z)) 2 volume ∧
        ∀ i, MemLp (scalarSpatialDeriv i (scalarTimeWeight H z)) 2 volume) ∧
      Tendsto (fun k ↦ scalarL2Norm ((v k : CT → ℂ) - u)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ scalarL2Norm (scalarTimeWeight H (scalarTransport B (v k)) -
        scalarTimeWeight H (scalarTransport B u))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ scalarL2Norm
        (scalarTimeWeight (fun t ↦ H t ^ 2) (scalarShiftedOperator B b V c (v k)) -
         scalarTimeWeight (fun t ↦ H t ^ 2) (scalarShiftedOperator B b V c u))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ scalarL2Norm
        (scalarSpatialDeriv i (scalarTimeWeight H (v k)) -
         scalarSpatialDeriv i (scalarTimeWeight H u))) atTop (𝓝 0) := by
  intro J H V u
  have hH : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun t : ℝ ↦ h * Real.exp (-δ * t))
    fun_prop
  have hH₀ (t : ℝ) : H t ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hJ : IsCompact J := hc.image continuous_fst
  obtain ⟨f, hf, hfJ⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  obtain ⟨G, hG, hGV⟩ := exists_jointTemperate_time_extension hJ
    (((hH.inv hH₀).pow 2).mul hV₀)
  obtain ⟨A, hA, hAH⟩ := exists_jointTemperate_time_extension hJ hH
  let U (x : CT) := G x.1 + W₀ x
  have hU : U.HasTemperateGrowth :=
    (hG.comp (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasTemperateGrowth).add hW₀
  let a : CT → ℝ := A ∘ Prod.fst
  have ha : a.HasTemperateGrowth :=
    hA.comp (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasTemperateGrowth
  obtain ⟨v, hv, ht, _, _, _⟩ :=
    exists_compact_scalarShiftedOperator_graph_approximation hB hb hU c f hJ hfJ
  have hshift (z : 𝓢(CT, ℂ)) (hz : tsupport z ⊆ J ×ˢ univ) :
      scalarShiftedOperator B b U c z = scalarShiftedOperator B b V c z := by
    funext x
    have hm : U x • z x = V x • z x := by
      by_cases hx : x.1 ∈ J
      · have he : G x.1 = (H x.1)⁻¹ ^ 2 * V₀ x.1 := hGV hx
        simp only [U, V, he]
      · rw [image_eq_zero_of_notMem_tsupport (fun hy ↦ hx (hz hy).1), smul_zero, smul_zero]
    simp [scalarShiftedOperator, hm]
  let T := graphMul a ∘L graphTransport B
  let Q := graphMul (a ^ 2) ∘L graphShifted B b U c
  let S (i : Fin n) := graphMul a ∘L graphDeriv (scalarSpatialDirection i)
  have hT (z : 𝓢(CT, ℂ)) (hz : tsupport z ⊆ J ×ˢ univ) :
      (T z : CT → ℂ) = scalarTimeWeight H (scalarTransport B z) := by
    change ((graphMul a (graphTransport B z)) : CT → ℂ) = _
    rw [graphMul, SchwartzMap.smulLeftCLM_apply ha]
    change scalarTimeWeight A (graphTransport B z) = _
    rw [graphTransport_apply hB]
    exact scalarTimeWeight_eq_of_eqOn ((tsupport_scalarTransport_subset B z).trans hz) hAH
  have hQ (z : 𝓢(CT, ℂ)) (hz : tsupport z ⊆ J ×ˢ univ) :
      (Q z : CT → ℂ) = scalarTimeWeight (fun t ↦ H t ^ 2) (scalarShiftedOperator B b V c z) := by
    change ((graphMul (a ^ 2) (graphShifted B b U c z)) : CT → ℂ) = _
    rw [graphMul, SchwartzMap.smulLeftCLM_apply (ha.pow 2)]
    change scalarTimeWeight (fun t ↦ A t ^ 2) (graphShifted B b U c z) = _
    rw [graphShifted_apply hB hb hU, hshift z hz]
    exact scalarTimeWeight_eq_of_eqOn ((tsupport_scalarShiftedOperator_subset B b V c z).trans hz)
      (fun t ht ↦ congrArg (fun r : ℝ ↦ r ^ 2) (hAH ht))
  have hS (i : Fin n) (z : 𝓢(CT, ℂ)) (hz : tsupport z ⊆ J ×ˢ univ) :
      (S i z : CT → ℂ) = scalarSpatialDeriv i (scalarTimeWeight H z) := by
    have hd : (graphDeriv (scalarSpatialDirection i) z : CT → ℂ) = scalarSpatialDeriv i z :=
      funext (graphDeriv_apply _ z)
    change ((graphMul a (graphDeriv (scalarSpatialDirection i) z)) : CT → ℂ) = _
    rw [graphMul, SchwartzMap.smulLeftCLM_apply ha,
      scalarSpatialDeriv_timeWeight (hH.differentiable (by simp)) z.differentiable, ← hd]
    exact scalarTimeWeight_eq_of_eqOn ((tsupport_fderiv_apply_subset ℝ _).trans hz) hAH
  have hmap (L : 𝓢(CT, ℂ) →L[ℝ] 𝓢(CT, ℂ)) :
      Tendsto (fun k ↦ scalarL2Norm ((L (v k) : CT → ℂ) - (L f : CT → ℂ))) atTop (𝓝 0) := by
    have hdiff := (L.continuous.continuousAt.tendsto.comp ht).sub
      (tendsto_const_nhds (x := L f))
    have hn := continuous_scalarL2Norm_schwartz.continuousAt.tendsto.comp hdiff
    have hz : scalarL2Norm ((0 : 𝓢(CT, ℂ)) : CT → ℂ) = 0 := by simp [scalarL2Norm]
    change Tendsto (fun k ↦ scalarL2Norm ((L (v k) - L f : 𝓢(CT, ℂ)) : CT → ℂ))
      atTop (𝓝 0)
    simpa only [Function.comp_def, sub_self, hz] using hn
  have hmem (z : 𝓢(CT, ℂ)) (hz : tsupport z ⊆ J ×ˢ univ) :
      MemLp (z : CT → ℂ) 2 volume ∧
      MemLp (scalarTimeWeight H (scalarTransport B z)) 2 volume ∧
      MemLp (scalarTimeWeight (fun t ↦ H t ^ 2) (scalarShiftedOperator B b V c z)) 2 volume ∧
      ∀ i, MemLp (scalarSpatialDeriv i (scalarTimeWeight H z)) 2 volume := by
    refine ⟨z.memLp 2 (by norm_num) volume, ?_, ?_, fun i ↦ ?_⟩
    · rw [← hT z hz]
      exact (T z).memLp 2 (by norm_num) volume
    · rw [← hQ z hz]
      exact (Q z).memLp 2 (by norm_num) volume
    · rw [← hS i z hz]
      exact (S i z).memLp 2 (by norm_num) volume
  change (f : CT → ℂ) = u at hf
  rw [← hf]
  refine ⟨v, hv, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z (rfl | ⟨k, rfl⟩)
    · exact hmem f hfJ
    · exact hmem (v k) (hv k).2
  · exact hmap (ContinuousLinearMap.id ℝ 𝓢(CT, ℂ))
  · have he (k : ℕ) := hT (v k) (hv k).2
    simpa only [hT _ hfJ, he] using hmap T
  · have he (k : ℕ) := hQ (v k) (hv k).2
    simpa only [hQ _ hfJ, he] using hmap Q
  · intro i
    have he (k : ℕ) := hS i (v k) (hv k).2
    simpa only [hS _ _ hfJ, he] using hmap (S i)

/-- The compact-test carrier energy inequality applies to the actual saturated
test on its original forward time support. -/
theorem scalarShiftedOperator_carrier_transport_sq_le_weighted_residual_adjointCarrierQPhysical
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hw₀ : ∀ x ∈ tsupport w, 0 ≤ x.1)
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) (hb : ∀ i j, (b i j).HasTemperateGrowth)
    {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} (hV₀ : ContDiff ℝ ∞ V₀) (hW₀ : W₀.HasTemperateGrowth)
    {K h δ : ℝ} (hK : 0 ≤ K) (hbK : ∀ i j x, |b i j x| ≤ K)
    (hVK : ∀ a, |V₀ a| ≤ K) (hWK : ∀ x, |W₀ x| ≤ K)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (c : ℝ) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let P := scalarShiftedOperator B b (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c u
    scalarL2Norm (scalarTimeWeight H (scalarTransport B u)) ^ 2 ≤
      2 * ((n : ℝ) * K * (∑ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H u)) ^ 2) +
        (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm u ^ 2 +
        scalarL2Norm (scalarTimeWeight (fun a ↦ H a ^ 2) P) * scalarL2Norm u) := by
  intro H u P
  have hJ := hc.image (continuous_fst : Continuous (Prod.fst : CT → ℝ))
  have hJ₀ : Prod.fst '' tsupport w ⊆ Ici (0 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hw₀ x hx
  have hH : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun t : ℝ ↦ h * Real.exp (-δ * t))
    fun_prop
  obtain ⟨f, hf, hfJ⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  dsimp only [P]
  change (f : CT → ℂ) = u at hf
  rw [← hf]
  exact scalarShiftedOperator_carrier_transport_sq_le_weighted_residual_schwartz
    hB hb hV₀ hW₀ hK hbK hVK hWK hh hh₁ hδ c f hJ hJ₀ hfJ

end Carrier

end NLW
