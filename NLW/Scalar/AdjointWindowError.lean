module

public import NLW.Scalar.AdjointCoercivity
public import NLW.Scalar.ShiftAverage
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelTimeCutoff
import all NLW.Scalar.ShiftAverage
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Module

/-! # Averaged freezing error for the scalar spacetime adjoint -/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff FourierTransform

noncomputable section

variable {n : ℕ}
local notation "CT" => ScalarCoordinates n
local notation "N₂" => scalarL2Norm

/-- The freezing residual at center `s`, with the shift sampled on the time
half-line beginning at `a₀`. -/
@[expose] def adjointWindowError (B : Fin n → CT → ℝ)
    (g : Fin n → Fin n → CT → ℝ) (V : CT → ℝ) (c : ℝ → ℝ) (a₀ T : ℝ)
    (w : CT → ℂ) (p : ℝ × CT) : ℂ :=
  scalarShiftedOperator B g V (c (max a₀ p.1))
      (fun x ↦ normalizedShiftWindow T p.1 x.1 • w x) p.2 -
    normalizedShiftWindow T p.1 p.2.1 • scalarTimeShiftedOperator B g V c w p.2

/-- Expanding the frozen and variable transports retains the negative shift
derivative in the zeroth-order residual. -/
theorem adjointWindowError_apply {B : Fin n → CT → ℝ}
    {g : Fin n → Fin n → CT → ℝ} {V : CT → ℝ} {c : ℝ → ℝ} {w : CT → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hc : Differentiable ℝ c) (hw : ContDiff ℝ ∞ w) (a₀ T s : ℝ) (x : CT) :
    let χ := normalizedShiftWindow T s
    let d := c (max a₀ s)
    adjointWindowError B g V c a₀ T w (s, x) =
      χ x.1 • ((2 * (d - c x.1)) • scalarTransport B w x) +
      χ x.1 • ((d ^ 2 - c x.1 ^ 2 - deriv c x.1) • w x) +
      deriv χ x.1 • ((2 : ℝ) • scalarTransport B w x) +
      deriv χ x.1 • ((2 * d) • w x) + deriv (deriv χ) x.1 • w x := by
  dsimp only
  have hv :
      scalarTimeShiftedOperator B g V c w x =
        scalarTransport B (scalarTransport B w) x +
        (2 * c x.1) • scalarTransport B w x +
        (c x.1 ^ 2 + deriv c x.1) • w x +
        scalarDivergenceOperator g w x + V x • w x := by
    have hD := differentiable_scalarTransport hB hw x
    have hBd := fun i ↦ (hB i).differentiable (by simp) x
    have hwd := hw.differentiable (by simp) x
    have hcw : DifferentiableAt ℝ (fun y : CT ↦ c y.1 • w y) x := ((hc x.1).comp x differentiableAt_fst).smul hwd
    change scalarTransport B (fun y ↦ scalarTransport B w y + c y.1 • w y) x +
      c x.1 • (scalarTransport B w x + c x.1 • w x) +
      scalarDivergenceOperator g w x + V x • w x = _
    rw [scalarTransport_add_at hBd hD hcw, scalarTransport_time_smul hBd (hc x.1) hwd]
    simp only [smul_add, smul_smul]
    module
  have hz := scalarShiftedOperator_const_sub hB g V (c (max a₀ s)) 0 hw
  have hz' := congrFun hz x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    at hz'
  have hzero :
      scalarShiftedOperator B g V 0 w x =
        scalarTransport B (scalarTransport B w) x +
          scalarDivergenceOperator g w x + V x • w x := by
    simp only [scalarShiftedOperator, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply']
  rw [hzero, sub_eq_iff_eq_add] at hz'
  have hχ := scalarShiftedOperator_time_commutator (V := V) (c (max a₀ s)) hB hg hw
    (contDiff_shiftWindow T s) x
  rw [sub_eq_iff_eq_add] at hχ
  simp only [adjointWindowError, hχ, hz', hv, smul_add, smul_smul]
  module

/-- The normalized center average of the squared spacetime norm, followed by
its square root. The product measure here is full Lebesgue measure. -/
@[expose] def adjointWindowNorm (T : ℝ) (r : ℝ × CT → ℂ) : ℝ :=
  N₂ r / Real.sqrt T

/-- The normalized product norm agrees with the iterated spacetime norm in
the center variable. -/
theorem adjointWindowNorm_eq_integral {T : ℝ}
    {r : ℝ × CT → ℂ} (hr : MemLp r 2) :
    adjointWindowNorm T r = Real.sqrt ((∫ s, N₂ (fun x ↦ r (s, x)) ^ 2) / T) := by
  have hi := (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr
  simp only [adjointWindowNorm, scalarL2Norm, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  change Real.sqrt (∫ z, ‖r z‖ ^ 2 ∂(volume.prod volume)) / Real.sqrt T = _
  rw [integral_prod _ hi, Real.sqrt_div (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]

private theorem window_norm_add_le {T : ℝ} {r q : ℝ × CT → ℂ}
    (hr : MemLp r 2) (hq : MemLp q 2) :
    adjointWindowNorm T (r + q) ≤ adjointWindowNorm T r + adjointWindowNorm T q := by
  rw [adjointWindowNorm, adjointWindowNorm, adjointWindowNorm, ← add_div]
  exact div_le_div_of_nonneg_right (l2_add_le hr hq) (Real.sqrt_nonneg _)

private theorem window_mul_estimate {T : ℝ} (hT : 0 < T) (j : ℕ)
    {f : CT → ℂ} (hf : MemLp f 2) {k : ℝ × CT → ℝ} (hk : Continuous k)
    {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ p : ℝ × CT, f p.2 ≠ 0 → iteratedDeriv j (normalizedShiftWindow T p.1) p.2.1 ≠ 0 →
      |k p| ≤ A) :
    let r := fun p : ℝ × CT ↦ iteratedDeriv j (normalizedShiftWindow T p.1) p.2.1 • (k p • f p.2)
    MemLp r 2 ∧ adjointWindowNorm T r ≤
      A * (T⁻¹ ^ j * Real.sqrt (∫ b, iteratedDeriv j shiftWindowBump b ^ 2)) * N₂ f := by
  intro r
  let u : ℝ × CT → ℂ := fun p ↦ iteratedDeriv j (normalizedShiftWindow T p.1) p.2.1 • f p.2
  have hj : Continuous (fun p : ℝ × CT ↦ iteratedDeriv j (normalizedShiftWindow T p.1) p.2.1) :=
    (contDiff_iteratedDeriv_shiftWindow_joint j T).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hm : AEStronglyMeasurable u (volume.prod volume) :=
    continuous_smul.comp_aestronglyMeasurable₂ hj.aestronglyMeasurable
      hf.aestronglyMeasurable.comp_snd
  have hi (x : CT) : (∫ s, ‖u (s, x)‖ ^ 2) =
      ((T⁻¹ ^ j) ^ 2 * T) * (∫ b, iteratedDeriv j shiftWindowBump b ^ 2) * ‖f x‖ ^ 2 :=
    integral_norm_sq_iteratedDeriv_shiftWindow_smul_center j hT x.1 (f x)
  have hprod : Integrable (fun p ↦ ‖u p‖ ^ 2) (volume.prod volume) := by
    apply (integrable_prod_iff' (hm.norm.pow 2)).2
    constructor
    · filter_upwards with x
      simpa only [Pi.pow_apply, u, norm_sq_real_smul] using
        (integrable_iteratedDeriv_shiftWindow_sq j hT x.1).mul_const (‖f x‖ ^ 2)
    · simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), hi]
      exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul _
  have hu : MemLp u 2 := (memLp_two_iff_integrable_sq_norm hm).2 hprod
  have huNorm : adjointWindowNorm T u =
      (T⁻¹ ^ j * Real.sqrt (∫ b, iteratedDeriv j shiftWindowBump b ^ 2)) * N₂ f := by
    change Real.sqrt (∫ p, ‖u p‖ ^ 2 ∂(volume.prod volume)) / Real.sqrt T = _
    rw [integral_prod _ hprod, integral_integral_swap hprod]
    simp_rw [hi, integral_const_mul]
    rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (sq_nonneg _) hT.le)
      (integral_nonneg fun _ ↦ sq_nonneg _)),
      Real.sqrt_mul (mul_nonneg (sq_nonneg _) hT.le), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr hT.le) _)]
    unfold scalarL2Norm
    field_simp [(Real.sqrt_pos.2 hT).ne']
  have hrm : AEStronglyMeasurable r volume :=
    continuous_smul.comp_aestronglyMeasurable₂ hj.aestronglyMeasurable
      (continuous_smul.comp_aestronglyMeasurable₂ hk.aestronglyMeasurable
        hf.aestronglyMeasurable.comp_snd)
  have hb : ∀ p, ‖r p‖ ≤ ‖(A • u) p‖ := by
    intro p
    by_cases hfp : f p.2 = 0
    · simp [r, u, hfp]
    by_cases hjp : iteratedDeriv j (normalizedShiftWindow T p.1) p.2.1 = 0
    · simp [r, u, hjp]
    simp only [r, u, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hA]
    calc
      _ ≤ |iteratedDeriv j (normalizedShiftWindow T p.1) p.2.1| * (A * ‖f p.2‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound p hfp hjp)
          (norm_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  have h := l2_mono hrm (hu.const_smul A) hb
  refine ⟨h.1, ?_⟩
  calc
    adjointWindowNorm T r ≤ adjointWindowNorm T (A • u) :=
      div_le_div_of_nonneg_right h.2 (Real.sqrt_nonneg _)
    _ = _ := by rw [adjointWindowNorm, l2_smul, abs_of_nonneg hA, mul_div_assoc,
      ← adjointWindowNorm, huNorm]; ring

/-- A shift sampled at the clipped center differs by at most the window width
times the derivative bound on the time half-line. -/
theorem abs_shift_clamped_sub_le {c : ℝ → ℝ} {a₀ T L s a : ℝ}
    (hc : Differentiable ℝ c) (hL : 0 ≤ L)
    (hc' : ∀ t ≥ a₀, |deriv c t| ≤ L) (ha : a₀ ≤ a) (hs : |s - a| ≤ T) :
    |c (max a₀ s) - c a| ≤ T * L := by
  have hclip : |max a₀ s - a| ≤ |s - a| := by
    rcases le_total a₀ s with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr ha),
        abs_of_nonpos (sub_nonpos.mpr (h.trans ha))]
      linarith only [h]
  have hm := (convex_Ici a₀).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ hc t) (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hc' t ht)
    ha (show max a₀ s ∈ Ici a₀ from le_max_left _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left (hclip.trans hs) hL).trans_eq (mul_comm _ _))

/-- The freezing residual is jointly square integrable. Its normalized
spacetime norm is bounded by the window and shift variation rates times the
transport and test norms. The constant depends only on the shift bound and
the fixed window profile. -/
theorem adjointWindowError_transport_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {B : Fin n → CT → ℝ}
      {g : Fin n → Fin n → CT → ℝ} {V : CT → ℝ} {c : ℝ → ℝ} {w : CT → ℂ}
      {a₀ T L : ℝ},
      (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      ContDiff ℝ 1 c → (∀ a ≥ a₀, |c a| ≤ M) → (∀ a ≥ a₀, |deriv c a| ≤ L) →
      ContDiff ℝ ∞ w → HasCompactSupport w → (∀ x ∈ tsupport w, a₀ ≤ x.1) →
      1 ≤ T → 0 ≤ L →
      MemLp (adjointWindowError B g V c a₀ T w) 2 ∧
      adjointWindowNorm T (adjointWindowError B g V c a₀ T w) ≤
        C * (T⁻¹ + (T + 1) * L) * (N₂ (scalarTransport B w) + N₂ w) := by
  let m (j : ℕ) := Real.sqrt (∫ b, iteratedDeriv j shiftWindowBump b ^ 2)
  have hm (j : ℕ) : 0 ≤ m j := Real.sqrt_nonneg _
  have hm₀ : m 0 = 1 := by
    simp only [m, iteratedDeriv_zero, integral_shiftWindowBump_sq, Real.sqrt_one]
  refine ⟨2 + (2 * M + 1) + 2 * m 1 + 2 * M * m 1 + m 2, by positivity, ?_⟩
  intro B g V c w a₀ T L hB hg hc hcM hcL hw hwc htail hT hL
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hcd := hc.differentiable one_ne_zero
  let D := scalarTransport B w
  have hDt : IsTest D := isTest_transport hB ⟨hw, hwc⟩
  have hD := memLp_of_continuous_compact hDt.1.continuous hDt.2
  have hW := memLp_of_continuous_compact hw.continuous hwc
  have hDa (x : CT) (hx : D x ≠ 0) : a₀ ≤ x.1 := by
    apply htail x
    by_contra hn
    have hzw : w x = 0 := notMem_tsupport_iff_eventuallyEq.mp hn |>.eq_of_nhds
    have hzD := notMem_tsupport_iff_eventuallyEq.mp hn
    have hzF : fderiv ℝ w x = 0 := by
      rw [hzD.fderiv_eq, fderiv_zero]
      rfl
    apply hx
    change scalarTransport B w x = 0
    rw [scalarTransport_apply (fun i ↦ (hB i).differentiable (by simp) x)
      (hw.differentiable (by simp) x), hzF, hzw]
    simp
  have hWa (x : CT) (hx : w x ≠ 0) : a₀ ≤ x.1 := htail x (subset_tsupport _ hx)
  let d (p : ℝ × CT) := c (max a₀ p.1)
  let e (p : ℝ × CT) := c p.2.1
  let q (p : ℝ × CT) := deriv c p.2.1
  have hd : Continuous d := hc.continuous.comp (continuous_const.max continuous_fst)
  have he : Continuous e := hc.continuous.comp (continuous_fst.comp continuous_snd)
  have hq : Continuous q := (hc.continuous_deriv (by simp)).comp
    (continuous_fst.comp continuous_snd)
  have hdiff (p : ℝ × CT) (ha : a₀ ≤ p.2.1)
      (hχ : iteratedDeriv 0 (normalizedShiftWindow T p.1) p.2.1 ≠ 0) :
      |d p - e p| ≤ T * L :=
    abs_shift_clamped_sub_le hcd hL hcL ha
      (le_of_not_gt fun ht ↦ hχ (iteratedDeriv_shiftWindow_eq_zero_of_lt_abs_sub 0 hTp ht))
  have hdc (p : ℝ × CT) : |d p| ≤ M := hcM _ (le_max_left _ _)
  have ha := window_mul_estimate hTp 0 hD (k := fun p ↦ 2 * (d p - e p))
    ((hd.sub he).const_mul 2) (show 0 ≤ 2 * (T * L) by positivity) (fun p hp hχ ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hdiff p (hDa _ hp) hχ) (by norm_num))
  have hb := window_mul_estimate hTp 0 hW (k := fun p ↦ d p ^ 2 - e p ^ 2 - q p)
    (((hd.pow 2).sub (he.pow 2)).sub hq) (show 0 ≤ 2 * M * (T * L) + L by positivity)
    (fun p hp hχ ↦ by
      have hs := (abs_add_le (d p) (e p)).trans (add_le_add (hdc p) (hcM _ (hWa _ hp)))
      have ht : |d p ^ 2 - e p ^ 2| ≤ 2 * M * (T * L) := by
        rw [show d p ^ 2 - e p ^ 2 = (d p + e p) * (d p - e p) by ring, abs_mul, two_mul]
        exact mul_le_mul hs (hdiff p (hWa _ hp) hχ) (abs_nonneg _) (add_nonneg hM hM)
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add ht (hcL _ (hWa _ hp))))
  have hj := window_mul_estimate hTp 1 hD (A := 2) (k := fun _ ↦ 2) continuous_const
    (by norm_num) (fun _ _ _ ↦ by norm_num)
  have hk := window_mul_estimate hTp 1 hW (k := fun p ↦ 2 * d p) (hd.const_mul 2)
    (show 0 ≤ 2 * M by positivity) (fun p _ _ ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hdc p) (by norm_num))
  have hl := window_mul_estimate hTp 2 hW (A := 1) (k := fun _ ↦ 1) continuous_const
    (by norm_num) (fun _ _ _ ↦ by norm_num)
  dsimp only at ha hb hj hk hl
  have hsum := (((ha.1.add hb.1).add hj.1).add hk.1).add hl.1
  have hrep : adjointWindowError B g V c a₀ T w =
      (fun p ↦ iteratedDeriv 0 (normalizedShiftWindow T p.1) p.2.1 • ((2 * (d p - e p)) • D p.2)) +
      (fun p ↦ iteratedDeriv 0 (normalizedShiftWindow T p.1) p.2.1 • ((d p ^ 2 - e p ^ 2 - q p) • w p.2)) +
      (fun p ↦ iteratedDeriv 1 (normalizedShiftWindow T p.1) p.2.1 • ((2 : ℝ) • D p.2)) +
      (fun p ↦ iteratedDeriv 1 (normalizedShiftWindow T p.1) p.2.1 • ((2 * d p) • w p.2)) +
      (fun p ↦ iteratedDeriv 2 (normalizedShiftWindow T p.1) p.2.1 • ((1 : ℝ) • w p.2)) := by
    funext p
    simpa only [Pi.add_apply, iteratedDeriv_succ, iteratedDeriv_zero, one_smul, d, e, q, D] using
      adjointWindowError_apply hB hg hcd hw a₀ T p.1 p.2
  -- The five terms use window orders zero, zero, one, one, and two.
  let r := T⁻¹ + (T + 1) * L
  have hr₁ : T⁻¹ ≤ r := le_add_of_nonneg_right (by positivity)
  have hr₂ : T⁻¹ ^ 2 ≤ r :=
    (by simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hT) (inv_nonneg.mpr hTp.le) :
      T⁻¹ ^ 2 ≤ T⁻¹).trans hr₁
  have hr₃ : (T + 1) * L ≤ r := le_add_of_nonneg_left (by positivity)
  have hr₄ : T * L ≤ (T + 1) * L :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hL
  have hbl : L ≤ (T + 1) * L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ T + 1 by linarith) hL
  have hcoef : 2 * M * (T * L) + L ≤ (2 * M + 1) * r := by
    calc
      _ ≤ 2 * M * ((T + 1) * L) + (T + 1) * L :=
        add_le_add (mul_le_mul_of_nonneg_left hr₄ (by positivity)) hbl
      _ = (2 * M + 1) * ((T + 1) * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr₃ (by positivity)
  have hnD : 0 ≤ N₂ D := scalarL2Norm_nonneg _
  have hnW : 0 ≤ N₂ w := scalarL2Norm_nonneg _
  have hnDW : ∀ (A t : ℝ), 0 ≤ A → 0 ≤ t → t ≤ r →
      A * t * N₂ D ≤ A * r * (N₂ D + N₂ w) ∧
      A * t * N₂ w ≤ A * r * (N₂ D + N₂ w) := by
    intro A t hA ht ht'
    exact ⟨mul_le_mul (mul_le_mul_of_nonneg_left ht' hA) (le_add_of_nonneg_right hnW)
      hnD (mul_nonneg hA (ht.trans ht')),
      mul_le_mul (mul_le_mul_of_nonneg_left ht' hA) (le_add_of_nonneg_left hnD)
      hnW (mul_nonneg hA (ht.trans ht'))⟩
  have hbounds := add_le_add (add_le_add (add_le_add (add_le_add ha.2 hb.2) hj.2) hk.2) hl.2
  change _ ≤ 2 * (T * L) * (T⁻¹ ^ 0 * m 0) * N₂ D +
    (2 * M * (T * L) + L) * (T⁻¹ ^ 0 * m 0) * N₂ w +
    2 * (T⁻¹ ^ 1 * m 1) * N₂ D +
    (2 * M) * (T⁻¹ ^ 1 * m 1) * N₂ w + 1 * (T⁻¹ ^ 2 * m 2) * N₂ w at hbounds
  simp only [hm₀, pow_zero, pow_one, one_mul, mul_one] at hbounds
  have ht1 := (hnDW 2 (T * L) (by norm_num) (by positivity) (hr₄.trans hr₃)).1
  have ht2 := mul_le_mul hcoef (le_add_of_nonneg_left hnD) hnW
    (mul_nonneg (by positivity) ((inv_nonneg.mpr hTp.le).trans hr₁))
  have ht3 := (hnDW (2 * m 1) T⁻¹ (by positivity) (by positivity) hr₁).1
  have ht4 := (hnDW (2 * M * m 1) T⁻¹ (by positivity) (by positivity) hr₁).2
  have ht5 := (hnDW (m 2) (T⁻¹ ^ 2) (hm 2) (by positivity) hr₂).2
  rw [hrep]
  refine ⟨hsum, ?_⟩
  refine (window_norm_add_le (((ha.1.add hb.1).add hj.1).add hk.1) hl.1).trans
    ((add_le_add
      (window_norm_add_le ((ha.1.add hb.1).add hj.1) hk.1) (le_refl _)).trans
    ((add_le_add (add_le_add (window_norm_add_le (ha.1.add hb.1) hj.1) (le_refl _)) (le_refl _)).trans
    ((add_le_add (add_le_add (add_le_add (window_norm_add_le ha.1 hb.1) (le_refl _)) (le_refl _)) (le_refl _)).trans
    (hbounds.trans ?_))))
  calc
    _ = 2 * (T * L) * N₂ D + (2 * M * (T * L) + L) * N₂ w +
        (2 * m 1) * T⁻¹ * N₂ D + (2 * M * m 1) * T⁻¹ * N₂ w +
        m 2 * T⁻¹ ^ 2 * N₂ w := by ring
    _ ≤ _ := (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5).trans_eq
      (by change _ = _ * r * _; ring)

/-- The averaged freezing error in the time-derivative and spatial bracket
norms of `AdjointCoercivity`. The constant is uniform in the window width,
lower endpoint, potential, and spatial principal coefficients. -/
theorem adjointWindowError_bound {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ C > (0 : ℝ), ∀ {B : Fin n → CT → ℝ}
      {g : Fin n → Fin n → CT → ℝ} {V : CT → ℝ} {c : ℝ → ℝ} {w : CT → ℂ}
      {a₀ T L : ℝ},
      (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ i x, |B i x| ≤ K) →
      (∀ x, |(∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2| ≤ K) →
      ContDiff ℝ 1 c → (∀ a ≥ a₀, |c a| ≤ M) → (∀ a ≥ a₀, |deriv c a| ≤ L) →
      ContDiff ℝ ∞ w → HasCompactSupport w → (∀ x ∈ tsupport w, a₀ ≤ x.1) →
      1 ≤ T → 0 ≤ L →
      MemLp (adjointWindowError B g V c a₀ T w) 2 ∧
      adjointWindowNorm T (adjointWindowError B g V c a₀ T w) ≤
        C * (T⁻¹ + (T + 1) * L) * (N₂ (scalarTimeDeriv w) + adjointBracketNorm w) := by
  obtain ⟨C, hC, herror⟩ := adjointWindowError_transport_bound (n := n) hM
  let A := ((n : ℝ) + 1) * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C * (A + 1), mul_pos hC (by positivity), ?_⟩
  intro B g V c w a₀ T L hB hg hBK hdiv hc hcM hcL hw hwc htail hT hL
  have ht : IsTest w := ⟨hw, hwc⟩
  have h := herror (V := V) hB hg hc hcM hcL hw hwc htail hT hL
  let D := scalarTransport B w
  let u := scalarTimeDeriv w
  have hD : IsTest D := isTest_transport hB ht
  have hu : IsTest u := ht.direction _
  have hLp {f : CT → ℂ} (hf : IsTest f) : MemLp f 2 :=
    memLp_of_continuous_compact hf.1.continuous hf.2
  have hsplit : N₂ D ≤ N₂ (D - u) + N₂ u := by
    have he : D = (D - u) + u := (sub_add_cancel D u).symm
    calc
      N₂ D = N₂ ((D - u) + u) := congrArg N₂ he
      _ ≤ _ := l2_add_le ((hLp hD).sub (hLp hu)) (hLp hu)
  have hdrift : N₂ (D - u) ≤ A * adjointBracketNorm w :=
    norm_spatialDrift_le hK hB hBK hdiv ht
  have hbr := (bracket_bounds hw hwc).1
  have hsum : N₂ D + N₂ w ≤ (A + 1) * (N₂ u + adjointBracketNorm w) := by
    calc
      _ ≤ A * adjointBracketNorm w + N₂ u + adjointBracketNorm w :=
        add_le_add (hsplit.trans (add_le_add hdrift (le_refl _))) hbr
      _ ≤ _ := by
        have hp := mul_nonneg hA (scalarL2Norm_nonneg u)
        nlinarith only [hp]
  have hrate : 0 ≤ T⁻¹ + (T + 1) * L := by
    have : 0 < T := zero_lt_one.trans_le hT
    positivity
  exact ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left hsum (mul_nonneg hC.le hrate)).trans_eq
    (by change _ = C * (A + 1) * _ * (N₂ u + adjointBracketNorm w); ring))⟩

/-- Multiplication by a time cutoff commutes with the spatial Fourier transform
and any spacetime Fourier multiplier acting by a real scalar. -/
theorem scalarSpatialFourier_time_smul_mul (m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (χ : ℝ → ℝ) (w : CT → ℂ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    m z • scalarSpatialFourier (fun x ↦ χ x.1 • w x) z =
      χ z.1 • (m z • scalarSpatialFourier w z) := by
  have hs : scalarSpatialFourier (fun x ↦ χ x.1 • w x) z =
      scalarSpatialFourier (χ z.1 • w) z := by
    unfold scalarSpatialFourier
    congr 1
  rw [hs, fourier_smul_real, Pi.smul_apply, smul_comm]

end

end NLW
