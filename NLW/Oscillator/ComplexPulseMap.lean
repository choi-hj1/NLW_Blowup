module

public import NLW.Oscillator.Pulse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.HasPrimitives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The complex pulse coordinate and its principal branch -/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace NLW

/-- The open strip between the closest zeros of the hyperbolic cosine. -/
@[expose] def pulseStrip : Set ℂ := {z | |z.im| < Real.pi / 2}

/-- The strip of height `π` in both directions, slit along the imaginary axis from
each closest zero of the hyperbolic cosine to the boundary. -/
@[expose] def slitPulseStrip : Set ℂ :=
  {z | |z.im| < Real.pi ∧ (z ∈ pulseStrip ∨ z.re ≠ 0)}

/-- The principal-branch integrand of the complex pulse coordinate. -/
@[expose] noncomputable def complexPulseIntegrand (s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((-2 * (s : ℂ)) * Complex.log (Complex.cosh z))

/-- The normalized complex pulse coordinate, integrated from zero along the real
axis and then vertically using Mathlib's wedge integral. -/
@[expose] noncomputable def complexPulseMap (s : ℝ) (z : ℂ) : ℂ :=
  Complex.wedgeIntegral 0 z (complexPulseIntegrand s)

/-- The central strip is open. -/
theorem isOpen_pulseStrip : IsOpen pulseStrip :=
  isOpen_lt Complex.continuous_im.abs continuous_const

/-- The slit extension is an open subset of the complex plane. -/
theorem isOpen_slitPulseStrip : IsOpen slitPulseStrip :=
  (isOpen_lt Complex.continuous_im.abs continuous_const).inter
    (isOpen_pulseStrip.union (isOpen_ne_fun Complex.continuous_re continuous_const))

private theorem cosh_parts (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
      (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have h : Complex.cosh z =
      Complex.cosh (z.re : ℂ) * Complex.cos (z.im : ℂ) +
        Complex.sinh (z.re : ℂ) * (Complex.sin (z.im : ℂ) * I) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  rw [h, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sinh_ofReal_re]

/-- On the central strip the hyperbolic cosine lies in the open right half-plane. -/
theorem cosh_re_pos_of_mem_pulseStrip {z : ℂ} (hz : z ∈ pulseStrip) :
    0 < (Complex.cosh z).re := by
  rw [(cosh_parts z).1]
  exact mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz))

/-- The principal logarithm of the hyperbolic cosine is defined on the slit strip. -/
theorem cosh_mem_slitPlane_of_mem_slitPulseStrip {z : ℂ} (hz : z ∈ slitPulseStrip) :
    Complex.cosh z ∈ Complex.slitPlane := by
  rcases hz with ⟨hy, hz | hx⟩
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (cosh_re_pos_of_mem_pulseStrip hz))
  by_cases hcentral : z ∈ pulseStrip
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (cosh_re_pos_of_mem_pulseStrip hcentral))
  have hy₀ : z.im ≠ 0 := by
    intro he
    apply hcentral
    change |z.im| < Real.pi / 2
    simpa [he] using Real.pi_div_two_pos
  have hs : Real.sin z.im ≠ 0 := by
    rcases lt_or_gt_of_ne hy₀ with hl | hr
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hl (abs_lt.mp hy).1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hr (abs_lt.mp hy).2).ne'
  exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
    rw [(cosh_parts z).2]
    exact mul_ne_zero (Real.sinh_ne_zero.mpr hx) hs))

/-- Within `|Im z| < π`, the slit strip is exactly the preimage of the principal
logarithm's domain under the hyperbolic cosine. -/
theorem cosh_mem_slitPlane_iff_of_abs_im_lt_pi {z : ℂ} (hz : |z.im| < Real.pi) :
    Complex.cosh z ∈ Complex.slitPlane ↔ z ∈ slitPulseStrip := by
  refine ⟨fun h => ⟨hz, ?_⟩, cosh_mem_slitPlane_of_mem_slitPulseStrip⟩
  by_contra hcut
  have hy : Real.pi / 2 ≤ |z.im| :=
    le_of_not_gt (fun hc => hcut (Or.inl hc))
  have hx : z.re = 0 := by
    by_contra hne
    exact hcut (Or.inr hne)
  have hcos : Real.cos z.im ≤ 0 := by
    rw [← Real.cos_abs z.im]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hy
      (hz.le.trans (le_add_of_nonneg_right Real.pi_div_two_pos.le))
  rw [Complex.mem_slitPlane_iff, (cosh_parts z).1, (cosh_parts z).2,
    hx, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul] at h
  exact h.elim (not_lt_of_ge hcos) (fun hne => hne rfl)

/-- The central strip is contained in the slit extension domain. -/
theorem pulseStrip_subset_slitPulseStrip : pulseStrip ⊆ slitPulseStrip := by
  intro z hz
  exact ⟨lt_trans hz (half_lt_self Real.pi_pos), Or.inl hz⟩

/-- The principal-branch integrand is holomorphic on the slit strip. -/
theorem differentiableOn_complexPulseIntegrand (s : ℝ) :
    DifferentiableOn ℂ (complexPulseIntegrand s) slitPulseStrip := by
  intro z hz
  have hlog := (Complex.hasDerivAt_log (cosh_mem_slitPlane_of_mem_slitPulseStrip hz)).comp z
    (Complex.hasDerivAt_cosh z)
  exact ((hlog.const_mul (-2 * (s : ℂ))).cexp).differentiableAt.differentiableWithinAt

/-- On the slit strip the integrand is the principal complex power `cosh(z)^(-2s)`. -/
theorem complexPulseIntegrand_eq_cpow (s : ℝ) {z : ℂ} (hz : z ∈ slitPulseStrip) :
    complexPulseIntegrand s z = Complex.cosh z ^ (-2 * (s : ℂ)) := by
  rw [complexPulseIntegrand, Complex.cpow_def_of_ne_zero
    (Complex.slitPlane_ne_zero (cosh_mem_slitPlane_of_mem_slitPulseStrip hz)), mul_comm]

/-- On the real axis the principal-branch integrand is the positive real power. -/
theorem complexPulseIntegrand_ofReal (s x : ℝ) :
    complexPulseIntegrand s (x : ℂ) = (Real.cosh x ^ (-2 * s) : ℝ) := by
  rw [complexPulseIntegrand, ← Complex.ofReal_cosh, ← Complex.ofReal_log (Real.cosh_pos x).le,
    Real.rpow_def_of_pos (Real.cosh_pos x), Complex.ofReal_exp, mul_comm ((-2 : ℂ) * s)]
  push_cast
  rfl

private theorem continuous_complexPulseIntegrand_real (s : ℝ) :
    Continuous (fun x : ℝ => complexPulseIntegrand s (x : ℂ)) := by
  have h : Continuous (fun x : ℝ => Real.cosh x ^ (-2 * s)) :=
    Real.continuous_cosh.rpow_const fun x => Or.inl (Real.cosh_pos x).ne'
  simp only [complexPulseIntegrand_ofReal]
  exact Complex.continuous_ofReal.comp h

/-- The complex pulse coordinate restricts to the original real pulse coordinate. -/
@[simp] theorem complexPulseMap_ofReal (s x : ℝ) :
    complexPulseMap s (x : ℂ) = (pulseMap s x : ℂ) := by
  rw [complexPulseMap, Complex.wedgeIntegral, pulseMap]
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_same, smul_zero,
    complexPulseIntegrand_ofReal]
  exact Complex.ofRealLI.intervalIntegral_comp_comm _

/-- The complex pulse coordinate vanishes at the center of the pulse. -/
@[simp] theorem complexPulseMap_zero (s : ℝ) : complexPulseMap s 0 = 0 := by
  simpa only [Complex.ofReal_zero, pulseMap_zero] using complexPulseMap_ofReal s 0

private theorem hasDerivAt_wedgeIntegral_reProdIm {f : ℂ → ℂ} {A B : Set ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hAc : OrdConnected A) (hBc : OrdConnected B)
    (hB₀ : 0 ∈ B) (hf : DifferentiableOn ℂ f (A ×ℂ B))
    (hfReal : Continuous (fun x : ℝ => f (x : ℂ))) {z : ℂ} (hz : z ∈ A ×ℂ B) :
    HasDerivAt (fun w => Complex.wedgeIntegral 0 w f) (f z) z := by
  have hU : IsOpen (A ×ℂ B) :=
    (hA.preimage Complex.continuous_re).inter (hB.preimage Complex.continuous_im)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hz
  have hfBall := hf.mono hrU
  have hlocal := hfBall.isConservativeOn.hasDerivAt_wedgeIntegral hfBall.continuousOn
    (Metric.mem_ball_self hr)
  apply (hlocal.const_add (Complex.wedgeIntegral 0 z f)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with w hw
  have hz' := Complex.mem_reProdIm.mp hz
  have hw' := Complex.mem_reProdIm.mp hw
  have hrect : Complex.Rectangle (z.re : ℂ) ((w.re : ℂ) + (z.im : ℂ) * I) ⊆ A ×ℂ B := by
    intro v hv
    have hv' : v.re ∈ [[z.re, w.re]] ∧ v.im ∈ [[0, z.im]] := by
      simpa [Complex.Rectangle, Complex.mem_reProdIm, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im] using hv
    exact ⟨hAc.uIcc_subset hz'.1 hw'.1 hv'.1, hBc.uIcc_subset hB₀ hz'.2 hv'.2⟩
  have hloop := hf.isConservativeOn _ _ hrect
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at hloop
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at hloop
  have hvert (x a b : ℝ) (hx : x ∈ A) (ha : a ∈ B) (hb : b ∈ B) :
      IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume a b :=
    (hf.continuousOn.comp (by fun_prop) (fun y hy => by
      simpa [Complex.mem_reProdIm, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro hx (hBc.uIcc_subset ha hb hy))).intervalIntegrable
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hfReal.intervalIntegrable (μ := volume) 0 z.re) (hfReal.intervalIntegrable z.re w.re)
  have hv := intervalIntegral.integral_add_adjacent_intervals
    (hvert w.re 0 z.im hw'.1 hB₀ hz'.2) (hvert w.re z.im w.im hw'.1 hz'.2 hw'.2)
  simp only [Complex.wedgeIntegral, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero,
    zero_mul, add_zero]
  rw [← hh, ← hv, smul_add]
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hloop
  linear_combination hloop

private theorem hasDerivAt_complexPulseMap_on_box (s : ℝ) {A B : Set ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hAc : OrdConnected A) (hBc : OrdConnected B)
    (hB₀ : 0 ∈ B) (hsub : A ×ℂ B ⊆ slitPulseStrip) {z : ℂ} (hz : z ∈ A ×ℂ B) :
    HasDerivAt (complexPulseMap s) (complexPulseIntegrand s z) z := by
  change HasDerivAt (fun w => Complex.wedgeIntegral 0 w (complexPulseIntegrand s)) _ z
  exact hasDerivAt_wedgeIntegral_reProdIm hA hB hAc hBc hB₀
    ((differentiableOn_complexPulseIntegrand s).mono hsub)
    (continuous_complexPulseIntegrand_real s) hz

/-- The wedge integral is a primitive of the principal-branch integrand on the slit strip. -/
theorem hasDerivAt_complexPulseMap_of_mem_slitPulseStrip (s : ℝ) {z : ℂ}
    (hz : z ∈ slitPulseStrip) :
    HasDerivAt (complexPulseMap s) (complexPulseIntegrand s z) z := by
  obtain ⟨hy, hcentral | hside⟩ := hz
  · apply hasDerivAt_complexPulseMap_on_box s isOpen_univ isOpen_Ioo
      (ordConnected_univ) (ordConnected_Ioo) ⟨neg_lt_zero.mpr Real.pi_div_two_pos,
        Real.pi_div_two_pos⟩ _ ⟨mem_univ _, abs_lt.mp hcentral⟩
    exact fun _ hv => pulseStrip_subset_slitPulseStrip (abs_lt.mpr hv.2)
  · rcases lt_or_gt_of_ne hside with hleft | hright
    · apply hasDerivAt_complexPulseMap_on_box s isOpen_Iio isOpen_Ioo
        ordConnected_Iio ordConnected_Ioo ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩ _
        ⟨hleft, abs_lt.mp hy⟩
      exact fun _ hv => ⟨abs_lt.mpr hv.2, Or.inr (ne_of_lt hv.1)⟩
    · apply hasDerivAt_complexPulseMap_on_box s isOpen_Ioi isOpen_Ioo
        ordConnected_Ioi ordConnected_Ioo ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩ _
        ⟨hright, abs_lt.mp hy⟩
      exact fun _ hv => ⟨abs_lt.mpr hv.2, Or.inr (ne_of_gt hv.1)⟩

/-- The integrand has a primitive on the slit strip in the sense of Mathlib. -/
theorem isExactOn_complexPulseIntegrand (s : ℝ) :
    Complex.IsExactOn (complexPulseIntegrand s) slitPulseStrip :=
  ⟨complexPulseMap s, fun _ hz => hasDerivAt_complexPulseMap_of_mem_slitPulseStrip s hz⟩

/-- The pointwise derivative of the complex pulse coordinate on the slit strip. -/
theorem deriv_complexPulseMap_of_mem_slitPulseStrip (s : ℝ) {z : ℂ}
    (hz : z ∈ slitPulseStrip) :
    deriv (complexPulseMap s) z = complexPulseIntegrand s z :=
  (hasDerivAt_complexPulseMap_of_mem_slitPulseStrip s hz).deriv

/-- The derivative of the normalized pulse coordinate on the central strip. -/
theorem hasDerivAt_complexPulseMap (s : ℝ) {z : ℂ} (hz : z ∈ pulseStrip) :
    HasDerivAt (complexPulseMap s) (complexPulseIntegrand s z) z :=
  hasDerivAt_complexPulseMap_of_mem_slitPulseStrip s (pulseStrip_subset_slitPulseStrip hz)

/-- The complex pulse coordinate is holomorphic on the entire slit extension. -/
theorem differentiableOn_complexPulseMap (s : ℝ) :
    DifferentiableOn ℂ (complexPulseMap s) slitPulseStrip :=
  fun _ hz => (hasDerivAt_complexPulseMap_of_mem_slitPulseStrip s hz).differentiableAt.differentiableWithinAt


/-- The pointwise derivative of the complex pulse coordinate on the central strip. -/
theorem deriv_complexPulseMap (s : ℝ) {z : ℂ} (hz : z ∈ pulseStrip) :
    deriv (complexPulseMap s) z = complexPulseIntegrand s z :=
  (hasDerivAt_complexPulseMap s hz).deriv

private theorem norm_complexPulseIntegrand_sub_one_le {M s : ℝ} {z : ℂ}
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hs' : s ≤ 1 / 4)
    (hz : ‖Complex.log (Complex.cosh z)‖ ≤ M) :
    ‖complexPulseIntegrand s z - 1‖ ≤ (2 * M * Real.exp (M / 2)) * s := by
  let w := (-2 * (s : ℂ)) * Complex.log (Complex.cosh z)
  have hw : ‖w‖ ≤ 2 * s * M := by
    dsimp [w]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hz (mul_nonneg zero_le_two hs)
  have hw' : ‖w‖ ≤ M / 2 := hw.trans <| by
    calc
      2 * s * M ≤ (2 * (1 / 4)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' zero_le_two) hM
      _ = M / 2 := by ring
  have hexp : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  calc
    ‖complexPulseIntegrand s z - 1‖ = ‖Complex.exp w - 1‖ := rfl
    _ ≤ ‖w‖ * Real.exp ‖w‖ := hexp
    _ ≤ (2 * s * M) * Real.exp (M / 2) :=
      mul_le_mul hw (Real.exp_le_exp.mpr hw') (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg zero_le_two hs) hM)
    _ = (2 * M * Real.exp (M / 2)) * s := by ring

/-- On each compact subset of the slit strip, the pulse coordinate and its complex
derivative differ from the identity and its derivative by a common bound `C * s`,
uniformly for `0 ≤ s ≤ 1/4`. -/
theorem exists_complexPulseMap_deviation_bound_of_subset_slitPulseStrip {K : Set ℂ}
    (hK : IsCompact K) (hKS : K ⊆ slitPulseStrip) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ z ∈ K,
      ‖complexPulseMap s z - z‖ ≤ C * s ∧
        ‖deriv (complexPulseMap s) z - 1‖ ≤ C * s := by
  let L : Set ℂ := (fun p : ℝ × ℂ => p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ K)
  have hL : IsCompact L := (isCompact_Icc.prod hK).image
    (continuous_fst.smul continuous_snd)
  have hLS : L ⊆ slitPulseStrip := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    have hy : |(t • z).im| ≤ |z.im| := by
      rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    obtain ⟨hzπ, hbranch⟩ := hKS hz
    refine ⟨hy.trans_lt hzπ, ?_⟩
    rcases hbranch with hzcentral | hzside
    · exact Or.inl (hy.trans_lt hzcentral)
    · rcases ht.1.eq_or_lt with hzero | hpos
      · left
        change |(t • z).im| < Real.pi / 2
        change (0 : ℝ) = t at hzero
        simpa only [← hzero, zero_smul, Complex.zero_im, abs_zero] using Real.pi_div_two_pos
      · exact Or.inr (by
          rw [Complex.smul_re, smul_eq_mul]
          exact mul_ne_zero hpos.ne' hzside)
  have hlog : ContinuousOn (fun z : ℂ => Complex.log (Complex.cosh z)) L :=
    fun z hz => ((continuousAt_clog (cosh_mem_slitPlane_of_mem_slitPulseStrip (hLS hz))).comp
      Complex.continuous_cosh.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hlog
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 2 * max 0 M * Real.exp (max 0 M / 2)
  have hD : 0 ≤ D :=
    mul_nonneg (mul_nonneg zero_le_two (le_max_left _ _)) (Real.exp_pos _).le
  refine ⟨D * max 1 R, mul_nonneg hD (zero_le_one.trans (le_max_left _ _)), ?_⟩
  intro s hs z hz
  have hbound (w : ℂ) (hw : w ∈ L) : ‖complexPulseIntegrand s w - 1‖ ≤ D * s :=
    norm_complexPulseIntegrand_sub_one_le (le_max_left _ _) hs.1 hs.2
      ((hM w hw).trans (le_max_right _ _))
  have hseg : segment ℝ 0 z ⊆ L := by
    rw [segment_eq_image]
    rintro w ⟨t, ht, rfl⟩
    have htz : (t, z) ∈ Icc (0 : ℝ) 1 ×ˢ K := ⟨ht, hz⟩
    simpa only [smul_zero, zero_add] using (show t • z ∈ L from ⟨(t, z), htz, rfl⟩)
  have hval : ‖complexPulseMap s z - z‖ ≤ (D * s) * ‖z‖ := by
    have hderiv (w : ℂ) (hw : w ∈ segment ℝ 0 z) :
        HasDerivWithinAt (fun w => complexPulseMap s w - w)
          (complexPulseIntegrand s w - 1) (segment ℝ 0 z) w :=
      ((hasDerivAt_complexPulseMap_of_mem_slitPulseStrip s (hLS (hseg hw))).sub
        (hasDerivAt_id' (𝕜 := ℂ) (x := w))).hasDerivWithinAt
    simpa only [complexPulseMap_zero, sub_zero] using
      (convex_segment (𝕜 := ℝ) (0 : ℂ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv (fun w hw => hbound w (hseg hw)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  constructor
  · calc
      ‖complexPulseMap s z - z‖ ≤ (D * s) * ‖z‖ := hval
      _ ≤ (D * s) * max 1 R :=
        mul_le_mul_of_nonneg_left ((hR z hz).trans (le_max_right _ _)) (mul_nonneg hD hs.1)
      _ = (D * max 1 R) * s := by ring
  · rw [deriv_complexPulseMap_of_mem_slitPulseStrip s (hKS hz)]
    exact (hbound z (hseg (right_mem_segment ℝ _ _))).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hD (le_max_left _ _)) hs.1)

/-- The value and derivative bounds on a compact subset of the central strip. -/
theorem exists_complexPulseMap_deviation_bound {K : Set ℂ} (hK : IsCompact K)
    (hKS : K ⊆ pulseStrip) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ z ∈ K,
      ‖complexPulseMap s z - z‖ ≤ C * s ∧
        ‖deriv (complexPulseMap s) z - 1‖ ≤ C * s :=
  exists_complexPulseMap_deviation_bound_of_subset_slitPulseStrip hK
    (hKS.trans pulseStrip_subset_slitPulseStrip)

end NLW
