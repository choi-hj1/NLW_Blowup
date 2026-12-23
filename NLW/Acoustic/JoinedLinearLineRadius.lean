module

public import NLW.Acoustic.JoinedLinearLineChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial change of variables of the physical representation

Proposition 5.3(ii): the extended interior problem is expressed in a single physical representation
on a compact spatial ball. In the ball coordinates the outer variable is `x = (κ - 1) / ε` with `κ =
(1 - |y|) / (α L (1 + |y|))`, so that the artificial boundary `x₋` would lie outside the range `|y|
< 1`. The file constructs a smooth decreasing change of variables which is equal to this formula for
`|y| ≤ ρ`, with any given `ρ < 1`, and which maps the unit sphere to `x₋`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

namespace JoinedParams

variable (q : JoinedParams)

/-- The outer variable `x = (κ - 1) / ε` as a function of the physical radius. -/
@[expose] noncomputable def lineOuterOf (r : ℝ) : ℝ :=
  ((1 - r) / (q.α * q.L * (1 + r)) - 1) / q.ε

/-- The derivative of the outer variable, with the opposite sign. -/
private noncomputable def rate (r : ℝ) : ℝ := 2 / (q.α * q.L * q.ε * (1 + r) ^ 2)

private theorem rate_pos {r : ℝ} (hr : -1 < r) : 0 < q.rate r := by
  have h : 0 < 1 + r := by linarith
  have hα := q.alpha_pos
  have hL := q.L_pos
  have hε := q.eps_pos
  unfold rate
  positivity

private theorem hasDerivAt_lineOuterOf {r : ℝ} (hr : -1 < r) :
    HasDerivAt q.lineOuterOf (-q.rate r) r := by
  have h : 1 + r ≠ 0 := by linarith
  have hα := q.alpha_pos.ne'
  have hL := q.L_pos.ne'
  have hε := q.eps_pos.ne'
  have h₁ := ((((hasDerivAt_id r).const_sub 1).div (((hasDerivAt_id r).const_add 1).const_mul
    (q.α * q.L)) (mul_ne_zero (mul_ne_zero hα hL) h)).sub_const 1).div_const q.ε
  refine h₁.congr_deriv ?_
  unfold rate
  simp only [id]
  field_simp
  ring

/-- A smooth cutoff on the line: one on `[-1/4, a]` and zero off `(-1/2, b)`. -/
private noncomputable def cut (a b r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r + 2) * Real.smoothTransition ((b - r) / (b - a))

private theorem contDiff_cut (a b : ℝ) : ContDiff ℝ ∞ (cut a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private theorem cut_mem (a b r : ℝ) : 0 ≤ cut a b r ∧ cut a b r ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

private theorem cut_eq_one {a b r : ℝ} (hab : a < b) (h₀ : 0 ≤ r) (h₁ : r ≤ a) : cut a b r = 1 := by
  rw [cut, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  exact Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

private theorem cut_eq_zero_left {a b r : ℝ} (h : r ≤ -(1 / 2)) : cut a b r = 0 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem cut_eq_zero_right {a b r : ℝ} (hab : a < b) (h : b ≤ r) : cut a b r = 0 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (x := (b - r) / (b - a))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le), mul_zero]

private theorem contDiff_cut_mul_rate (a b : ℝ) : ContDiff ℝ ∞ fun r => cut a b r * q.rate r := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  rcases lt_or_ge (-1) r with hr | hr
  · have h : q.α * q.L * q.ε * (1 + r) ^ 2 ≠ 0 := by
      have h₁ : 0 < 1 + r := by linarith
      have hα := q.alpha_pos
      have hL := q.L_pos
      have hε := q.eps_pos
      positivity
    exact (contDiff_cut a b).contDiffAt.mul (contDiffAt_const.div
      (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).pow 2)) h)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show r < -(1 / 2) by linarith)] with s hs
    rw [cut_eq_zero_left (le_of_lt hs), zero_mul]

/-- The change of variables: a smooth decreasing bijection of the line which agrees with the
outer variable for `0 ≤ r ≤ a` and maps one to `x₋`. -/
theorem exists_line_radius {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) : ∃ X X' : ℝ → ℝ, ContDiff ℝ ∞ X ∧
    (∀ r, HasDerivAt X (-X' r) r) ∧ (∀ r, 0 < X' r) ∧ Function.Surjective X ∧
      (∀ r, 0 ≤ r → r ≤ a → X r = q.lineOuterOf r) ∧ X 1 = q.left := by
  let b : ℝ := (a + 1) / 2
  have hab : a < b := by change a < (a + 1) / 2; linarith
  have hb₁ : b < 1 := by change (a + 1) / 2 < 1; linarith
  let g : ℝ → ℝ := fun r => cut a b r * q.rate r
  have hg : Continuous g := (q.contDiff_cut_mul_rate a b).continuous
  have hcut : Continuous (cut a b) := (contDiff_cut a b).continuous
  have hrate : ContinuousOn q.rate (uIcc 0 1) := fun r hr => by
    rw [uIcc_of_le zero_le_one] at hr
    have h₁ : 0 < 1 + r := by linarith [hr.1]
    have h : q.α * q.L * q.ε * (1 + r) ^ 2 ≠ 0 := by
      have hα := q.alpha_pos
      have hL := q.L_pos
      have hε := q.eps_pos
      positivity
    exact (continuousAt_const.div (continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).pow 2)) h).continuousWithinAt
  have hftc {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
      ∫ s in (0 : ℝ)..r, q.rate s = q.lineOuterOf 0 - q.lineOuterOf r := by
    have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
      (f := fun s => -q.lineOuterOf s) (f' := q.rate) (fun s hs => by
        rw [uIcc_of_le h₀] at hs
        have h₃ := (q.hasDerivAt_lineOuterOf (by linarith [hs.1] : (-1 : ℝ) < s)).neg
        rwa [neg_neg] at h₃)
      ((hrate.mono (uIcc_subset_uIcc left_mem_uIcc (by
        rw [uIcc_of_le zero_le_one]
        exact ⟨h₀, h₁⟩))).intervalIntegrable)
    rw [h₂]
    ring
  let D : ℝ := ∫ r in (0 : ℝ)..1, (1 - cut a b r)
  have hD : 0 < D := intervalIntegral.integral_pos one_pos (continuous_const.sub hcut).continuousOn
    (fun r _ => sub_nonneg.2 (cut_mem a b r).2) ⟨1, right_mem_Icc.2 zero_le_one, by
      rw [cut_eq_zero_right hab hb₁.le, sub_zero]
      exact one_pos⟩
  let N : ℝ := q.lineOuterOf 0 - q.left - ∫ r in (0 : ℝ)..1, g r
  have hN : 0 < N := by
    have h₁ : ∫ r in (0 : ℝ)..1, g r ≤ ∫ r in (0 : ℝ)..1, q.rate r :=
      intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable _ _)
        hrate.intervalIntegrable fun r hr => mul_le_of_le_one_left
          (q.rate_pos (by linarith [hr.1])).le (cut_mem a b r).2
    rw [hftc zero_le_one le_rfl] at h₁
    have h₂ : q.left < q.lineOuterOf 1 := by
      unfold lineOuterOf left
      rw [sub_self, zero_div]
      exact div_lt_div_of_pos_right (by linarith [q.one_le_K]) q.eps_pos
    change 0 < q.lineOuterOf 0 - q.left - _
    linarith
  let c : ℝ := N / D
  have hc : 0 < c := div_pos hN hD
  let P : ℝ → ℝ := fun r => g r + (1 - cut a b r) * c
  have hP : ContDiff ℝ ∞ P := (q.contDiff_cut_mul_rate a b).add
    ((contDiff_const.sub (contDiff_cut a b)).mul contDiff_const)
  have hPpos (r : ℝ) : 0 < P r := by
    change 0 < cut a b r * q.rate r + (1 - cut a b r) * c
    rcases lt_or_ge (-(1 / 2)) r with hr | hr
    · have h₁ := q.rate_pos (show -1 < r by linarith)
      obtain ⟨h₂, h₃⟩ := cut_mem a b r
      rcases h₂.eq_or_lt with h | h
      · rw [← h, zero_mul, zero_add, sub_zero, one_mul]
        exact hc
      · exact add_pos_of_pos_of_nonneg (mul_pos h h₁) (mul_nonneg (sub_nonneg.2 h₃) hc.le)
    · rw [cut_eq_zero_left hr, zero_mul, zero_add, sub_zero, one_mul]
      exact hc
  let X : ℝ → ℝ := fun r => q.lineOuterOf 0 - ∫ s in (0 : ℝ)..r, P s
  have hX (r : ℝ) : HasDerivAt X (-P r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hP.continuous.intervalIntegrable _ _)
      (hP.continuous.stronglyMeasurableAtFilter _ _) hP.continuous.continuousAt).const_sub _
  have hXc : ContDiff ℝ ∞ X := by
    refine contDiff_infty_iff_deriv.2 ⟨fun r => (hX r).differentiableAt, ?_⟩
    rw [show deriv X = fun r => -P r from funext fun r => (hX r).deriv]
    exact hP.neg
  refine ⟨X, P, hXc, hX, hPpos, ?_, fun r h₀ h₁ => ?_, ?_⟩
  · -- the function is onto
    obtain ⟨m, hm, hmP⟩ : ∃ m > (0 : ℝ), ∀ r, m ≤ P r := by
      obtain ⟨r₀, -, hr₀⟩ := (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1)).exists_isMinOn
        ⟨0, by norm_num⟩ hP.continuous.continuousOn
      refine ⟨min (P r₀) c, lt_min (hPpos r₀) hc, fun r => ?_⟩
      by_cases hr : r ∈ Icc (-(1 / 2) : ℝ) 1
      · exact (min_le_left _ _).trans (hr₀ hr)
      · have h : cut a b r = 0 := by
          rcases not_and_or.1 hr with h | h
          · exact cut_eq_zero_left (not_le.1 h).le
          · exact cut_eq_zero_right hab (hb₁.le.trans (not_le.1 h).le)
        refine (min_le_right _ _).trans_eq ?_
        change c = cut a b r * _ + (1 - cut a b r) * c
        rw [h, zero_mul, zero_add, sub_zero, one_mul]
    have h₁ (r : ℝ) (hr : 0 ≤ r) : m * r ≤ ∫ s in (0 : ℝ)..r, P s := by
      have h := intervalIntegral.integral_mono_on hr (intervalIntegrable_const (μ := volume) (c := m))
        (hP.continuous.intervalIntegrable 0 r) fun s _ => hmP s
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h
    have h₂ (r : ℝ) (hr : r ≤ 0) : ∫ s in (0 : ℝ)..r, P s ≤ m * r := by
      have h := intervalIntegral.integral_mono_on hr (intervalIntegrable_const (μ := volume) (c := m))
        (hP.continuous.intervalIntegrable r 0) fun s _ => hmP s
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at h
      rw [intervalIntegral.integral_symm]
      linarith
    intro y
    let M : ℝ := |q.lineOuterOf 0 - y| / m
    have hM : 0 ≤ M := by positivity
    have hMm : m * M = |q.lineOuterOf 0 - y| := mul_div_cancel₀ _ hm.ne'
    have h₃ : X M ≤ y := by
      have h := h₁ M hM
      rw [hMm] at h
      change q.lineOuterOf 0 - _ ≤ y
      linarith [le_abs_self (q.lineOuterOf 0 - y)]
    have h₄ : y ≤ X (-M) := by
      have h := h₂ (-M) (neg_nonpos.2 hM)
      rw [mul_neg, hMm] at h
      change y ≤ q.lineOuterOf 0 - _
      linarith [neg_abs_le (q.lineOuterOf 0 - y)]
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc' (neg_le_self hM) hXc.continuous.continuousOn ⟨h₃, h₄⟩
    exact ⟨r, hr⟩
  · have h : ∫ s in (0 : ℝ)..r, P s = ∫ s in (0 : ℝ)..r, q.rate s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le h₀] at hs
      change cut a b s * q.rate s + (1 - cut a b s) * c = _
      rw [cut_eq_one hab hs.1 (hs.2.trans h₁), one_mul, sub_self, zero_mul, add_zero]
    change q.lineOuterOf 0 - _ = _
    rw [h, hftc h₀ (h₁.trans ha₁.le)]
    ring
  · have h : ∫ s in (0 : ℝ)..1, P s = (∫ s in (0 : ℝ)..1, g s) + D * c := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_add (hg.intervalIntegrable _ _)
        (((continuous_const.sub hcut).mul continuous_const).intervalIntegrable _ _)
    change q.lineOuterOf 0 - _ = _
    rw [h, mul_div_cancel₀ _ hD.ne']
    change q.lineOuterOf 0 - (_ + (q.lineOuterOf 0 - q.left - _)) = _
    ring

/-- The physical radius of the point with the coordinate `κ`. -/
@[expose] noncomputable def lineRadiusOf (κ : ℝ) : ℝ := (1 - q.α * q.L * κ) / (1 + q.α * q.L * κ)

theorem lineRadiusOf_mem {κ : ℝ} (h₀ : 0 < κ) (h₁ : κ ≤ 3 * q.K) :
    0 < q.lineRadiusOf κ ∧ q.lineRadiusOf κ < 1 := by
  have h₂ : 0 < q.α * q.L * κ := mul_pos (mul_pos q.alpha_pos q.L_pos) h₀
  have h₃ := q.mul_L_mul_lt h₁
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem lineRadiusOf_le {κ κ' : ℝ} (h₀ : 0 < κ) (h : κ ≤ κ') : q.lineRadiusOf κ' ≤ q.lineRadiusOf κ := by
  have hl := mul_pos q.alpha_pos q.L_pos
  have h₁ : 0 < q.α * q.L * κ := mul_pos hl h₀
  have h₂ : q.α * q.L * κ ≤ q.α * q.L * κ' := mul_le_mul_of_nonneg_left h hl.le
  rw [lineRadiusOf, lineRadiusOf, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The outer variable at the physical radius of `κ` is `(κ - 1) / ε`. -/
theorem lineOuterOf_radiusOf {κ : ℝ} (h₀ : 0 < κ) :
    q.lineOuterOf (q.lineRadiusOf κ) = (κ - 1) / q.ε := by
  have hl := mul_pos q.alpha_pos q.L_pos
  have h₁ : 0 < q.α * q.L * κ := mul_pos hl h₀
  have h₂ : 1 + q.α * q.L * κ ≠ 0 := by linarith
  have h₃ : (1 - q.lineRadiusOf κ) / (q.α * q.L * (1 + q.lineRadiusOf κ)) = κ := by
    have h₄ : 1 + q.lineRadiusOf κ = 2 / (1 + q.α * q.L * κ) := by
      unfold lineRadiusOf
      field_simp
      ring
    have h₅ : 1 - q.lineRadiusOf κ = 2 * (q.α * q.L * κ) / (1 + q.α * q.L * κ) := by
      unfold lineRadiusOf
      field_simp
      ring
    have hα := q.alpha_pos.ne'
    have hL := q.L_pos.ne'
    rw [h₄, h₅]
    field_simp
  rw [lineOuterOf, h₃]

/-- On the overlap the hyperbolic tangent of the radius is the physical radius. -/
theorem tanh_xi_eq {x : ℝ} (hx : x ∈ q.overlap) :
    Real.tanh (q.xi x) = q.lineRadiusOf (1 + q.ε * x) := by
  have hκ : q.kappa x = 1 + q.ε * x := q.kappa_eq_of_mem (q.overlap_subset_clampInterval hx)
  have hl := mul_pos q.alpha_pos q.L_pos
  have h₁ : Real.exp (-2 * q.xi x) = q.α * q.L * (1 + q.ε * x) := by
    have h := radialKappa_radialXi q.alpha_pos q.L_pos (q.kappa_pos x)
    rw [radialKappa, div_eq_iff hl.ne'] at h
    change Real.exp (-2 * radialXi q.α q.L (q.kappa x)) = _
    rw [h, hκ, mul_comm]
  have h₂ : Real.exp (-2 * q.xi x) = Real.exp (-q.xi x) / Real.exp (q.xi x) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have h₃ := Real.exp_pos (q.xi x)
  have h₄ := Real.exp_pos (-q.xi x)
  rw [lineRadiusOf, ← h₁, h₂, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp

end JoinedParams

/-- Proposition 5.3(ii): the chart of the physical representation. For every `a < 1` and all smooth
functions `θ`, `d > 0`, `s > 0` which agree on the overlap with the phase, the amplitude and the
factor of the sources of Section 5.1, there is a chart with these functions whose outer variable is
`x = (κ - 1) / ε`, `κ = (1 - |y|) / (α L (1 + |y|))`, for `|y| ≤ a`, and which maps the unit sphere
to `x₋`. -/
theorem exists_lineChart (q : JoinedParams) {a : ℝ} (ha : a < 1) {θ d s : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hd : ContDiff ℝ ∞ d) (hs : ContDiff ℝ ∞ s) (hd₀ : ∀ x, 0 < d x)
    (hs₀ : ∀ x, 0 < s x) (hθq : ∀ x ∈ q.overlap, θ x = q.phase x)
    (hdq : ∀ x ∈ q.overlap, d x = q.amplitude x) (hsq : ∀ x ∈ q.overlap, s x = q.sourceFactor x) :
    ∃ c : LineChart q, c.phase = θ ∧ c.amplitude = d ∧ c.sourceFactor = s ∧
      ∀ r, 0 ≤ r → r ≤ a → c.inv r = q.lineOuterOf r := by
  have hK := q.K_pos
  have hε := q.eps_pos
  let a₁ : ℝ := max a (q.lineRadiusOf (9 / 10 * q.K))
  have h₉ := q.lineRadiusOf_mem (κ := 9 / 10 * q.K) (by positivity) (by linarith)
  have ha₀ : 0 ≤ a₁ := h₉.1.le.trans (le_max_right _ _)
  obtain ⟨X, X', hX, hX', hpos, hsurj, hXa, hX1⟩ := q.exists_line_radius ha₀ (max_lt ha h₉.2)
  have hanti : StrictAnti X := strictAnti_of_hasDerivAt_neg hX' fun r => neg_neg_of_pos (hpos r)
  -- the inverse function
  let F : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective (fun r => -X r) hanti.neg
    (neg_surjective.comp hsurj)).toHomeomorph
  have hF (r : ℝ) : F r = -X r := rfl
  have hsymm : ContDiff ℝ ∞ F.symm := F.contDiff_symm_deriv (f' := X') (fun r => (hpos r).ne')
    (fun r => by
      have h := (hX' r).neg
      rw [neg_neg] at h
      exact h) hX.neg
  let Y : ℝ → ℝ := fun x => F.symm (-x)
  have hY : ContDiff ℝ ∞ Y := hsymm.comp contDiff_neg
  have hXY (x : ℝ) : X (Y x) = x := by
    have h := F.apply_symm_apply (-x)
    rw [hF] at h
    exact neg_injective h
  have hYX (r : ℝ) : Y (X r) = r := F.symm_apply_apply r
  have hYanti : StrictAnti Y := fun x y hxy => by
    by_contra hn
    have h := hanti.antitone (not_lt.1 hn)
    rw [hXY, hXY] at h
    linarith
  have hval {κ : ℝ} (h₀ : 9 / 10 * q.K ≤ κ) (h₁ : κ ≤ 3 * q.K) :
      Y ((κ - 1) / q.ε) = q.lineRadiusOf κ := by
    have hκ : 0 < κ := (by positivity : (0 : ℝ) < 9 / 10 * q.K).trans_le h₀
    have h₂ := hXa (q.lineRadiusOf κ) (q.lineRadiusOf_mem hκ h₁).1.le
      ((q.lineRadiusOf_le (by positivity) h₀).trans (le_max_right _ _))
    rw [q.lineOuterOf_radiusOf hκ] at h₂
    rw [← h₂, hYX]
  let ρ : ℝ := q.lineRadiusOf (3 / 2 * q.K)
  have hρ : 0 < ρ := (q.lineRadiusOf_mem (by positivity) (by linarith)).1
  let g : ℝ → ℝ := fun r => Real.smoothTransition ((2 * r - ρ) / ρ) * r⁻¹
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun r => by
    rcases lt_or_ge 0 r with hr | hr
    · exact (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)).contDiffAt.mul
          (contDiffAt_inv ℝ hr.ne')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show r < ρ / 2 by linarith)] with t ht
      have ht' : t < ρ / 2 := ht
      change Real.smoothTransition ((2 * t - ρ) / ρ) * t⁻¹ = 0
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), zero_mul]
  have hmul (x : ℝ) (hx : x < (3 / 2 * q.K - 1) / q.ε) : g (Y x) * Y x = 1 := by
    have h₁ : ρ < Y x := by
      have h := hYanti hx
      rwa [hval (by linarith) (by linarith)] at h
    change Real.smoothTransition ((2 * Y x - ρ) / ρ) * (Y x)⁻¹ * Y x = 1
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hρ).2 (by linarith)), one_mul,
      inv_mul_cancel₀ (hρ.trans h₁).ne']
  have hrad (x : ℝ) (hx : x ∈ q.overlap) : Y x = Real.tanh (q.xi x) := by
    obtain ⟨h₁, h₂⟩ := q.mem_overlap.1 hx
    have h := hval (κ := 1 + q.ε * x) h₁.le (by linarith)
    have h₃ : (1 + q.ε * x - 1) / q.ε = x := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne']
    rw [h₃] at h
    rw [h, q.tanh_xi_eq hx]
  have hleft : Y q.left = 1 := by rw [← hX1, hYX]
  let c : LineChart q :=
    { rad := Y
      inv := X
      radInv := fun x => g (Y x)
      phase := θ
      amplitude := d
      sourceFactor := s
      contDiff_rad := hY
      contDiff_inv := hX
      contDiff_radInv := hg.comp hY
      contDiff_phase := hθ
      contDiff_amplitude := hd
      contDiff_sourceFactor := hs
      inv_rad := hXY
      rad_inv := hYX
      strictAnti_rad := hYanti
      rad_left := hleft
      radInv_mul := hmul
      rad_eq := hrad
      phase_eq := hθq
      amplitude_eq := hdq
      sourceFactor_eq := hsq
      amplitude_pos := hd₀
      sourceFactor_pos := hs₀ }
  exact ⟨c, rfl, rfl, rfl, fun r h₀ h₁ => hXa r h₀ (h₁.trans (le_max_left _ _))⟩

/-- A radius `S ≤ a` with `κ > 1/2` is less than the radius of `κ = 1/2` in a chart which is
explicit for `|y| ≤ a`. This is the condition on `S` in `LineExtensionData`. -/
theorem LineChart.lt_rad_half {q : JoinedParams} (c : LineChart q) {a S : ℝ}
    (hc : ∀ r, 0 ≤ r → r ≤ a → c.inv r = q.lineOuterOf r) (hS₀ : 0 ≤ S) (hSa : S ≤ a)
    (hκ : 1 / 2 < (1 - S) / (q.α * q.L * (1 + S))) : S < c.rad (-(1 / 2) / q.ε) := by
  have h : -(1 / 2) / q.ε < c.inv S := by
    rw [hc S hS₀ hSa]
    exact div_lt_div_of_pos_right (by linarith) q.eps_pos
  have h₁ := c.strictAnti_rad h
  rwa [c.rad_inv] at h₁

end NLW
