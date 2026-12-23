module

public import NLW.Scalar.JoinProfileEstimate
public import NLW.Scalar.JoinTimeJets

import NLW.Scalar.BackwardSmoothWeight
import NLW.Scalar.JoinConvolutionDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # The smooth tail of the Fourier-localized join

Time differentiation of the cutoff error reduces to a frequency convolution
estimate for the corresponding logarithmic time profile. The cutoff kernel has
unit mass in Mathlib's Fourier convention.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff FourierTransform SchwartzMap Topology

variable {h δ : ℝ}

local notation "logScale" => (fun h δ a : ℝ => Real.log (sourceScheduleScale h δ a)⁻¹)
local notation "joinComplex" => (fun h δ a => fun x : Space => (joinSymbol h δ (a, x) : ℂ))

/-- The symbol error produced by multiplying the physical convolution kernel
of the joining symbol by the Schwartz cutoff `χ`. -/
@[expose] noncomputable def joinError (χ : 𝓢(Space, ℂ)) (h δ a : ℝ) (x : Space) : ℂ :=
  complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ))) (joinComplex h δ a) x - joinComplex h δ a x

private theorem iteratedDeriv_convolution_error {s : Set ℝ} (hs : IsOpen s)
    {K : Space → ℂ} (hK : Integrable K) {p : ℝ → Space → ℂ}
    (hp : ∀ y, ContDiffOn ℝ ∞ (fun b => p b y) s)
    (hcont : ∀ i : ℕ, ContinuousOn
      (fun z : ℝ × Space => iteratedDeriv i (fun b => p b z.2) z.1) (s ×ˢ univ))
    (hbound : ∀ i : ℕ, ∃ C : ℝ, ∀ a ∈ s, ∀ y, ‖iteratedDeriv i (fun b => p b y) a‖ ≤ C)
    (i : ℕ) {a : ℝ} (ha : a ∈ s) (x : Space) :
    iteratedDeriv i (fun b => complexConvolution K (p b) x - p b x) a =
      complexConvolution K (fun y => iteratedDeriv i (fun b => p b y) a) x -
        iteratedDeriv i (fun b => p b x) a := by
  let d (j : ℕ) (b : ℝ) (y : Space) := iteratedDeriv j (fun t => p t y) b
  let e (j : ℕ) (b : ℝ) := complexConvolution K (d j b) x - d j b x
  have hmeas (j : ℕ) (b : ℝ) (hb : b ∈ s) :
      AEStronglyMeasurable (fun y => K y * d j b (x - y)) volume := by
    have hslice : Continuous (fun y : Space => d j b (x - y)) := by
      rw [← continuousOn_univ]
      exact (hcont j).comp (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
        (fun y _ => ⟨hb, mem_univ (x - y)⟩)
    exact hK.aestronglyMeasurable.mul hslice.aestronglyMeasurable
  have hjet (j : ℕ) (b : ℝ) (hb : b ∈ s) (y : Space) :
      HasDerivAt (fun t => d j t y) (d (j + 1) b y) b := by
    have hd := (hp y).differentiableOn_iteratedDerivWithin (m := j) (by simp) hs.uniqueDiffOn
    have hd' := (hd.congr (iteratedDerivWithin_of_isOpen hs).symm b hb).differentiableAt
      (hs.mem_nhds hb)
    simpa only [d, iteratedDeriv_succ] using hd'.hasDerivAt
  have hstep (j : ℕ) (b : ℝ) (hb : b ∈ s) : HasDerivAt (e j) (e (j + 1) b) b := by
    obtain ⟨C, hC⟩ := hbound j
    obtain ⟨D, hD⟩ := hbound (j + 1)
    have hnorm {k : ℕ} {B : ℝ} {t : ℝ}
        (hB : ∀ y, ‖d k t y‖ ≤ B) (y : Space) : ‖K y * d k t (x - y)‖ ≤ ‖K y‖ * B := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
    have hint : Integrable (fun y => K y * d j b (x - y)) :=
      (hK.norm.mul_const C).mono' (hmeas j b hb)
        (Eventually.of_forall (hnorm (hC b hb)))
    have hnear : ∀ᶠ t in 𝓝 b, t ∈ s := hs.mem_nhds hb
    have hconv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs.mem_nhds hb)
      (hnear.mono (fun t ht => hmeas j t ht)) hint (hmeas (j + 1) b hb)
      (Eventually.of_forall (fun y t ht => hnorm (hD t ht) y)) (hK.norm.mul_const D)
      (Eventually.of_forall fun y t ht => (hjet j t ht (x - y)).const_mul (K y))).2
    exact hconv.sub (hjet j b hb x)
  change iteratedDeriv i (fun b => complexConvolution K (p b) x - p b x) a = e i a
  induction i generalizing a with
  | zero => simp only [e, d, iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun b => complexConvolution K (p b) x - p b x)
        =ᶠ[𝓝 a] e j :=
      (show ∀ᶠ t in 𝓝 a, t ∈ s from hs.mem_nhds ha).mono (fun t ht => ih ht)
    exact ((hstep j a ha).congr_of_eventuallyEq heq).deriv

private theorem contDiffOn_joinSymbol_time (hh : 0 < h) (x : Space) :
    ContDiffOn ℝ ∞ (fun a => joinSymbol h δ (a, x)) {a | 1 < logScale h δ a} := by
  refine (contDiffOn_joinSymbol hh).comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_
  intro a ha
  exact (one_lt_inv₀ (mul_pos hh (Real.exp_pos _))).1
    ((Real.log_pos_iff (inv_nonneg.mpr (mul_pos hh (Real.exp_pos _)).le)).1
      (zero_lt_one.trans (show 1 < logScale h δ a from ha)))

private theorem iteratedDeriv_ofReal_joinSymbol (hh : 0 < h) (i : ℕ)
    {a : ℝ} (ha : 1 < logScale h δ a) (x : Space) :
    iteratedDeriv i (fun b => joinComplex h δ b x) a =
      ((iteratedDeriv i (fun b => joinSymbol h δ (b, x)) a : ℝ) : ℂ) := by
  have hs : IsOpen {b : ℝ | 1 < logScale h δ b} :=
    isOpen_lt continuous_const (contDiff_log_inv_sourceScheduleScale hh).continuous
  have hf := (contDiffOn_joinSymbol_time hh x).contDiffAt (hs.mem_nhds ha)
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun b => joinComplex h δ b x) =
    Complex.ofRealCLM ∘ (fun b => joinSymbol h δ (b, x)) from rfl,
    Complex.ofRealCLM.iteratedFDeriv_comp_left hf (by simp)]
  rfl

/-- In the open logarithmic tail, the actual time jet of the error is the
convolution error of the corresponding time jet of the symbol. -/
theorem iteratedDeriv_joinError_eq (χ : 𝓢(Space, ℂ))
    (hh : 0 < h) (i : ℕ) {a : ℝ} (ha : 1 < logScale h δ a) (x : Space) :
    iteratedDeriv i (fun b => joinError χ h δ b x) a =
      complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ)))
        (fun y => ((iteratedDeriv i (fun b => joinSymbol h δ (b, y)) a : ℝ) : ℂ)) x -
      ((iteratedDeriv i (fun b => joinSymbol h δ (b, x)) a : ℝ) : ℂ) := by
  have hL : Continuous (logScale h δ) := (contDiff_log_inv_sourceScheduleScale hh).continuous
  let s : Set ℝ := {b | 1 < logScale h δ b}
  have hs : IsOpen s := isOpen_lt continuous_const hL
  have hcont (j : ℕ) : ContinuousOn
      (fun z : ℝ × Space => iteratedDeriv j (fun b => joinComplex h δ b z.2) z.1) (s ×ˢ univ) := by
    have hden : Continuous (fun z : ℝ × Space => logScale h δ z.1) := hL.comp continuous_fst
    have hne (z : ℝ × Space) (hz : z ∈ s ×ˢ (univ : Set Space)) : logScale h δ z.1 ≠ 0 :=
      (zero_lt_one.trans (show 1 < logScale h δ z.1 from hz.1)).ne'
    have hnum : Continuous (fun z : ℝ × Space => Real.log (japaneseBracket z.2)) :=
      ((contDiff_japaneseBracket.continuous).comp continuous_snd).log
        (fun z => (japaneseBracket_pos z.2).ne')
    have harg := (hnum.continuousOn.div hden.continuousOn hne).sub
      (continuousOn_const : ContinuousOn (fun _ : ℝ × Space => (4 : ℝ)) (s ×ˢ univ))
    have hslope : ContinuousOn (fun _ : ℝ × Space => δ) (s ×ˢ univ) := continuousOn_const
    refine (Complex.continuous_ofReal.comp_continuousOn
      (((hslope.div hden.continuousOn hne).pow j).mul
        ((contDiff_joinTimeProfile j).continuous.comp_continuousOn harg))).congr ?_
    intro z hz
    exact (iteratedDeriv_ofReal_joinSymbol hh j hz.1 z.2).trans
      (congrArg Complex.ofReal (iteratedDeriv_joinSymbol_eq j z.2 (hne z hz)))
  have hbound (j : ℕ) : ∃ B : ℝ, ∀ b ∈ s, ∀ y,
      ‖iteratedDeriv j (fun t => joinComplex h δ t y) b‖ ≤ B := by
    obtain ⟨B, hB, hest⟩ := exists_norm_iteratedDeriv_joinSymbol_le j
    refine ⟨B * ‖δ‖ ^ j, fun b hbs y => ?_⟩
    have hbl : 1 ≤ logScale h δ b := (show 1 < logScale h δ b from hbs).le
    rw [iteratedDeriv_ofReal_joinSymbol hh j hbs, Complex.norm_real]
    exact (hest h δ b y hbl).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (zero_le_one.trans hbl))
          (div_le_self (norm_nonneg _) hbl) _) hB)
  have hdiff (y : Space) : ContDiffOn ℝ ∞ (fun b => joinComplex h δ b y) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_joinSymbol_time hh y)
  unfold joinError
  rw [iteratedDeriv_convolution_error hs (𝓕 χ : 𝓢(Space, ℂ)).integrable
    hdiff hcont hbound i ha x]
  simp_rw [iteratedDeriv_ofReal_joinSymbol hh i ha]

/-- The cutoff error decays to arbitrary order in both scale and output frequency.
The constant is uniform in the schedule, and the bound retains the time jet's
inverse logarithm factor. -/
theorem exists_iteratedDeriv_joinError_le_with_log (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ => 1) (i n R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h δ a : ℝ), 0 < h → 1 < logScale h δ a → ∀ x : Space,
      ‖iteratedDeriv i (fun b => joinError χ h δ b x) a‖ ≤
        C * (‖δ‖ / logScale h δ a) ^ i * sourceScheduleScale h δ a ^ R *
          (japaneseBracket x ^ n)⁻¹ := by
  let P : ℝ → ℂ := fun s => (joinTimeProfile i s : ℂ)
  have hP : ContDiff ℝ ∞ P := Complex.ofRealCLM.contDiff.comp (contDiff_joinTimeProfile i)
  have hleft (s : ℝ) (hs : s ≤ 0) : P s = P 0 := by
    simp only [P, joinTimeProfile_eq_of_nonpos i hs, joinTimeProfile_eq_of_nonpos i le_rfl]
  have hright (s : ℝ) (hs : 1 ≤ s) : P s = P 1 := by
    simp only [P, joinTimeProfile_eq_zero_of_one_le i hs,
      joinTimeProfile_eq_zero_of_one_le i le_rfl]
  obtain ⟨C, hC, hest⟩ := exists_join_profile_estimate hP hleft hright χ hχ n R
  refine ⟨C, hC, fun h δ a hh ha x => ?_⟩
  have hpos : 0 < logScale h δ a := zero_lt_one.trans ha
  let f : Space → ℂ := fun y => P (Real.log (japaneseBracket y) / logScale h δ a - 4)
  let r : ℝ := (δ / logScale h δ a) ^ i
  have hjet : (fun y => ((iteratedDeriv i (fun b => joinSymbol h δ (b, y)) a : ℝ) : ℂ)) = r • f := by
    funext y
    rw [iteratedDeriv_joinSymbol_eq i y hpos.ne']
    simp only [r, f, P, Complex.ofReal_mul, Pi.smul_apply, Complex.real_smul]
  have hr : ‖r‖ = (‖δ‖ / logScale h δ a) ^ i := by
    rw [norm_pow, norm_div, Real.norm_of_nonneg hpos.le]
  have hjetx : ((iteratedDeriv i (fun b => joinSymbol h δ (b, x)) a : ℝ) : ℂ) =
      (r • f) x := congrFun hjet x
  rw [iteratedDeriv_joinError_eq χ hh i ha x, hjet, hjetx, complexConvolution_smul_right]
  simp only [Pi.smul_apply, ← smul_sub, norm_smul, hr]
  calc
    _ ≤ (‖δ‖ / logScale h δ a) ^ i *
        (C * sourceScheduleScale h δ a ^ R * (japaneseBracket x ^ n)⁻¹) :=
      mul_le_mul_of_nonneg_left (hest (sourceScheduleScale h δ a) (mul_pos hh (Real.exp_pos _)) ha.le x)
        (pow_nonneg (div_nonneg (norm_nonneg _) hpos.le) _)
    _ = _ := by ring

/-- The smooth-tail estimate (9.31) at every time order, including order zero. For fixed cutoff,
slope and orders the constant is uniform in the initial positive scale, time and frequency.
-/
theorem exists_iteratedDeriv_joinError_le (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ => 1) (δ : ℝ) (i n R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h a : ℝ), 0 < h → 1 < logScale h δ a → ∀ x : Space,
      ‖iteratedDeriv i (fun b => joinError χ h δ b x) a‖ ≤
        C * sourceScheduleScale h δ a ^ R * (japaneseBracket x ^ n)⁻¹ := by
  obtain ⟨C, hC, hest⟩ := exists_iteratedDeriv_joinError_le_with_log χ hχ i n R
  refine ⟨C * ‖δ‖ ^ i, mul_nonneg hC (pow_nonneg (norm_nonneg _) _),
    fun h a hh ha x => (hest h δ a hh ha x).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos x).le _))
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_pos hh (Real.exp_pos _)).le _)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (zero_le_one.trans ha.le))
      (div_le_self (norm_nonneg _) ha.le) _) hC

/-- On the extension's open tail, the derivative of its Fourier cutoff error
uses the actual time derivative of the extended symbol. -/
theorem deriv_extendedJoinError_eq (χ : 𝓢(Space, ℂ))
    (hh : 0 < h) {a : ℝ} (ha : 2 < logScale h δ a) (x : Space) :
    deriv (fun b =>
      complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ)))
        (fun y => (extendedJoinSymbol h δ (b, y) : ℂ)) x -
      (extendedJoinSymbol h δ (b, x) : ℂ)) a =
      complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ)))
        (fun y => (extendedJoinSymbolDt h δ (a, y) : ℂ)) x -
      (extendedJoinSymbolDt h δ (a, x) : ℂ) := by
  have he : (fun b =>
      complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ)))
        (fun y => (extendedJoinSymbol h δ (b, y) : ℂ)) x -
      (extendedJoinSymbol h δ (b, x) : ℂ)) =ᶠ[𝓝 a]
        fun b => joinError χ h δ b x := by
    refine ((contDiff_log_inv_sourceScheduleScale hh).continuous.continuousAt.eventually
      (lt_mem_nhds ha)).mono ?_
    intro b hb
    simp_rw [extendedJoinSymbol_eq (_, _) (le_of_lt hb), joinError]
  rw [he.deriv_eq, ← iteratedDeriv_one,
    iteratedDeriv_joinError_eq χ hh 1 (one_lt_two.trans ha)]
  simp_rw [extendedJoinSymbolDt_eq hh (_, _) ha, iteratedDeriv_one, joinSymbolDt]

end NLW
