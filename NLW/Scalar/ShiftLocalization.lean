module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Localization of a shifted time derivative

The spatial and potential terms can be combined into a time-dependent real-linear
operator. The path can be real or complex Banach-valued, with real time derivatives.
-/

public section

namespace NLW

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shifted derivative along a path. -/
@[expose] noncomputable def shiftedPathDeriv (c : ℝ → ℝ) (w : ℝ → E) (a : ℝ) : E :=
  deriv w a + c a • w a

/-- The square of the shifted derivative together with the common spatial and potential terms. -/
@[expose] noncomputable def shiftedPathOperator (A : ℝ → E →ₗ[ℝ] E) (c : ℝ → ℝ)
    (w : ℝ → E) (a : ℝ) : E :=
  shiftedPathDeriv c (shiftedPathDeriv c w) a + A a (w a)

/-- Expansion of the square, including the derivative of the shift. -/
theorem shifted_path_operator_apply (A : ℝ → E →ₗ[ℝ] E) {c : ℝ → ℝ} {w : ℝ → E}
    {a : ℝ} (hc : DifferentiableAt ℝ c a) (hw : DifferentiableAt ℝ w a)
    (hw' : DifferentiableAt ℝ (deriv w) a) :
    shiftedPathOperator A c w a =
      deriv (deriv w) a + (2 * c a) • deriv w a +
        (c a ^ 2 + deriv c a) • w a + A a (w a) := by
  have h := (hw'.hasDerivAt.add (hc.hasDerivAt.smul hw.hasDerivAt)).deriv
  change deriv (shiftedPathDeriv c w) a = _ at h
  rw [shiftedPathOperator, shiftedPathDeriv, h]
  simp only [shiftedPathDeriv]
  module

/-- The shifted-operator commutator with a scalar time cutoff and a frozen shift. -/
theorem shifted_path_operator_localization (A : ℝ → E →ₗ[ℝ] E)
    {c χ : ℝ → ℝ} {w : ℝ → E} {a : ℝ} (ci : ℝ) (hc : DifferentiableAt ℝ c a)
    (hχ : Differentiable ℝ χ) (hχ' : DifferentiableAt ℝ (deriv χ) a)
    (hw : Differentiable ℝ w) (hw' : DifferentiableAt ℝ (deriv w) a) :
    shiftedPathOperator A (fun _ ↦ ci) (fun b ↦ χ b • w b) a -
        χ a • shiftedPathOperator A c w a =
      (2 * χ a * (ci - c a)) • deriv w a +
        (χ a * (ci ^ 2 - c a ^ 2 - deriv c a)) • w a +
        (2 * deriv χ a) • shiftedPathDeriv (fun _ ↦ ci) w a +
        deriv (deriv χ) a • w a := by
  have hprod (b : ℝ) :
      deriv (fun x ↦ χ x • w x) b = χ b • deriv w b + deriv χ b • w b :=
    ((hχ b).hasDerivAt.smul (hw b).hasDerivAt).deriv
  have hprod' := ((hχ a).hasDerivAt.smul hw'.hasDerivAt).add
    (hχ'.hasDerivAt.smul (hw a).hasDerivAt)
  change HasDerivAt (fun b ↦ χ b • deriv w b + deriv χ b • w b) _ a at hprod'
  rw [← funext hprod] at hprod'
  have hlocal : DifferentiableAt ℝ (fun b ↦ χ b • w b) a :=
    ((hχ a).hasDerivAt.smul (hw a).hasDerivAt).differentiableAt
  rw [shifted_path_operator_apply A (differentiableAt_const ci) hlocal hprod'.differentiableAt,
    shifted_path_operator_apply A hc (hw a) hw', hprod'.deriv, hprod a]
  simp only [shiftedPathDeriv, deriv_const, add_zero, map_smul]
  module

/-- The window of scale `T` centered at `s`. -/
@[expose] noncomputable def shiftWindow (χ : ℝ → ℝ) (T s a : ℝ) : ℝ :=
  χ ((a - s) / T)

/-- The first derivative of a translated and dilated window. -/
theorem hasDerivAt_shiftWindow {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (T s a : ℝ) :
    HasDerivAt (shiftWindow χ T s) (deriv χ ((a - s) / T) / T) a := by
  have ha := ((hasDerivAt_id a).sub_const s).div_const T
  change HasDerivAt (χ ∘ (fun b : ℝ ↦ (b - s) / T)) _ a
  simpa only [id_eq, one_div, one_mul, div_eq_mul_inv] using
    HasDerivAt.comp a (hχ ((a - s) / T)).hasDerivAt ha

/-- The second derivative of a translated and dilated window. -/
theorem hasDerivAt_deriv_shiftWindow {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    (hχ' : Differentiable ℝ (deriv χ)) (T s a : ℝ) :
    HasDerivAt (deriv (shiftWindow χ T s))
      (deriv (deriv χ) ((a - s) / T) / T / T) a := by
  have heq : deriv (shiftWindow χ T s) = fun b ↦ deriv χ ((b - s) / T) / T :=
    funext fun b ↦ (hasDerivAt_shiftWindow hχ T s b).deriv
  rw [heq]
  have h := (hasDerivAt_shiftWindow hχ' T s a).div_const T
  exact h

/-- Freezing at the clipped center costs at most the derivative bound times its
distance from the evaluation time. The entire mean-value segment stays in the half-line. -/
theorem abs_shift_freeze_sub_le {c : ℝ → ℝ} {t₀ τ T a s : ℝ}
    (ha : t₀ ≤ a) (hs : |s - a| ≤ T) (hτ : 0 ≤ τ)
    (hc : ∀ x ≥ t₀, DifferentiableAt ℝ c x) (hc' : ∀ x ≥ t₀, |deriv c x| ≤ τ) :
    |c (max t₀ s) - c a| ≤ τ * T := by
  have hd : |max t₀ s - a| ≤ |s - a| := by
    rcases le_total t₀ s with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr ha),
        abs_of_nonpos (sub_nonpos.mpr (h.trans ha))]
      linarith
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le hc
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hc' x hx) (convex_Ici t₀)
    (show a ∈ Ici t₀ from ha) (show max t₀ s ∈ Ici t₀ from le_max_left _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (hd.trans hs) hτ)

private theorem norm_two_smul_add_le {p q K : ℝ} {u v : E}
    (hp : |p| ≤ K) (hq : |q| ≤ K) :
    ‖p • u + q • v‖ ≤ K * (‖u‖ + ‖v‖) := by
  calc
    _ ≤ ‖p • u‖ + ‖q • v‖ := norm_add_le _ _
    _ ≤ K * ‖u‖ + K * ‖v‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    _ = _ := (mul_add ..).symm

/-- The squared localization error on a contributing window. The same explicit
constant bounds the coefficients of both the path and its time derivative. -/
theorem norm_sq_shift_localization_le (A : ℝ → E →ₗ[ℝ] E)
    {c χ : ℝ → ℝ} {w : ℝ → E} {t₀ T a s C B τ : ℝ}
    (ha : t₀ ≤ a) (hT : 1 ≤ T) (hs : |s - a| ≤ T)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hc : ∀ x ≥ t₀, DifferentiableAt ℝ c x)
    (hc₀ : ∀ x ≥ t₀, |c x| ≤ C) (hc₁ : ∀ x ≥ t₀, |deriv c x| ≤ τ)
    (hχ : ContDiff ℝ 2 χ)
    (hχ₀ : ∀ x, |χ x| ≤ B) (hχ₁ : ∀ x, |deriv χ x| ≤ B)
    (hχ₂ : ∀ x, |deriv (deriv χ) x| ≤ B)
    (hw : Differentiable ℝ w) (hw' : DifferentiableAt ℝ (deriv w) a) :
    ‖shiftedPathOperator A (fun _ ↦ c (max t₀ s)) (fun b ↦ shiftWindow χ T s b • w b) a -
        shiftWindow χ T s a • shiftedPathOperator A c w a‖ ^ 2 ≤
      2 * (B * (3 + 2 * C)) ^ 2 * (1 / T + (T + 1) * τ) ^ 2 *
        (‖deriv w a‖ ^ 2 + ‖w a‖ ^ 2) := by
  let ci := c (max t₀ s)
  let ψ := shiftWindow χ T s
  let g := 1 / T + (T + 1) * τ
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hψ : Differentiable ℝ ψ := fun b ↦
    (hasDerivAt_shiftWindow (hχ.differentiable (by decide)) T s b).differentiableAt
  have hψ' := hasDerivAt_deriv_shiftWindow
    (hχ.differentiable (by decide)) hχ.differentiable_deriv_two T s a
  have he := shifted_path_operator_localization A ci (hc a ha) hψ hψ'.differentiableAt hw hw'
  change ‖shiftedPathOperator A (fun _ ↦ ci) (fun b ↦ ψ b • w b) a -
    ψ a • shiftedPathOperator A c w a‖ ^ 2 ≤ _
  rw [he]
  let p := 2 * ψ a * (ci - c a) + 2 * deriv ψ a
  let q := ψ a * (ci ^ 2 - c a ^ 2 - deriv c a) +
    2 * deriv ψ a * ci + deriv (deriv ψ) a
  have hcollect :
      (2 * ψ a * (ci - c a)) • deriv w a +
        (ψ a * (ci ^ 2 - c a ^ 2 - deriv c a)) • w a +
        (2 * deriv ψ a) • shiftedPathDeriv (fun _ ↦ ci) w a +
        deriv (deriv ψ) a • w a = p • deriv w a + q • w a := by
    simp only [p, q, shiftedPathDeriv]
    module
  rw [hcollect]
  have hψ₀ : |ψ a| ≤ B := hχ₀ _
  have hψ₁ : |deriv ψ a| ≤ B / T := by
    rw [(hasDerivAt_shiftWindow (hχ.differentiable (by decide)) T s a).deriv,
      abs_div, abs_of_pos hT₀]
    exact div_le_div_of_nonneg_right (hχ₁ _) hT₀.le
  have hψ₂ : |deriv (deriv ψ) a| ≤ B / T := by
    rw [hψ'.deriv, abs_div, abs_div, abs_of_pos hT₀]
    exact (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (hχ₂ _) hT₀.le) hT₀.le).trans
      (div_le_self (div_nonneg hB hT₀.le) hT)
  have hi : |ci| ≤ C := hc₀ _ (le_max_left _ _)
  have hd : |ci - c a| ≤ τ * T := abs_shift_freeze_sub_le ha hs hτ hc hc₁
  have hsum : |ci + c a| ≤ 2 * C :=
    (abs_add_le ..).trans (by linarith [hi, hc₀ a ha])
  have hsq : |ci ^ 2 - c a ^ 2 - deriv c a| ≤ τ * T * (2 * C) + τ := by
    rw [show ci ^ 2 - c a ^ 2 = (ci - c a) * (ci + c a) by ring]
    refine ((by simpa only [sub_zero, zero_sub, abs_neg] using
      (abs_sub_le ((ci - c a) * (ci + c a)) 0 (deriv c a))) :
      |(ci - c a) * (ci + c a) - deriv c a| ≤
        |(ci - c a) * (ci + c a)| + |deriv c a|).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul hd hsum (abs_nonneg _) (mul_nonneg hτ hT₀.le)) (hc₁ a ha)
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hp : |p| ≤ B * (3 + 2 * C) * g := calc
    _ ≤ 2 * B * (τ * T) + 2 * (B / T) := by
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hψ₀ (by norm_num)) hd
          (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left hψ₁ (by norm_num)
    _ ≤ 2 * B * g := by
      have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB) hτ
      dsimp [g]
      linarith only [show 2 * B * (τ * T) + 2 * (B / T) + 2 * B * τ =
        2 * B * (1 / T + (T + 1) * τ) by ring, h]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hg
      rw [mul_comm 2 B]
      exact mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 3 + 2 * C by linarith) hB
  have hq : |q| ≤ B * (3 + 2 * C) * g := calc
    _ ≤ B * (τ * T * (2 * C) + τ) + 2 * (B / T) * C + B / T := by
      refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
        (add_le_add ?_ ?_)) hψ₂)
      · rw [abs_mul]
        exact mul_le_mul hψ₀ hsq (abs_nonneg _) hB
      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hψ₁ (by norm_num)) hi
          (abs_nonneg _) (by positivity)
    _ = B * (1 + 2 * C) * g - B * (2 * C * τ + T * τ) := by dsimp [g]; ring
    _ ≤ B * (1 + 2 * C) * g := sub_le_self _ (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hg
      exact mul_le_mul_of_nonneg_left (show 1 + 2 * C ≤ 3 + 2 * C by linarith) hB
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_two_smul_add_le hp hq) 2).trans ?_
  rw [mul_pow, mul_pow]
  have henergy : (‖deriv w a‖ + ‖w a‖) ^ 2 ≤ 2 * (‖deriv w a‖ ^ 2 + ‖w a‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖deriv w a‖ - ‖w a‖)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by dsimp [g]; ring

/-- Outside a translated window the cutoff and its first two derivatives vanish. -/
theorem shift_window_eq_zero_off {χ : ℝ → ℝ} {T a s : ℝ} (hT : 0 < T)
    (hχ : ∀ x, 1 < |x| → χ x = 0) (hs : T < |s - a|) :
    shiftWindow χ T s a = 0 ∧ deriv (shiftWindow χ T s) a = 0 ∧
      deriv (deriv (shiftWindow χ T s)) a = 0 := by
  have hopen : IsOpen {b : ℝ | 1 < |(b - s) / T|} :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).div_const T).abs)
  have ha : a ∈ {b : ℝ | 1 < |(b - s) / T|} := by
    change 1 < |(a - s) / T|
    rwa [abs_div, abs_of_pos hT, lt_div_iff₀ hT, one_mul, abs_sub_comm]
  have he : shiftWindow χ T s =ᶠ[nhds a] (fun _ ↦ 0) :=
    Filter.eventually_of_mem (hopen.mem_nhds ha) fun b hb ↦ hχ _ hb
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_const _ _),
    he.deriv.deriv_eq.trans (by rw [deriv_const', deriv_const])⟩

/-- Continuous averaging over the window centers with measure `ds / T`. Each
fixed-time squared error is integrable and the support interval has length `2 * T`. -/
theorem integral_norm_sq_shift_localization_div_le (A : ℝ → E →ₗ[ℝ] E)
    {c χ : ℝ → ℝ} {w : ℝ → E} {t₀ T a C B τ : ℝ}
    (ha : t₀ ≤ a) (hT : 1 ≤ T) (hC : 0 ≤ C) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hc : ∀ x ≥ t₀, DifferentiableAt ℝ c x)
    (hc₀ : ∀ x ≥ t₀, |c x| ≤ C) (hc₁ : ∀ x ≥ t₀, |deriv c x| ≤ τ)
    (hχ : ContDiff ℝ 2 χ) (hχsupp : ∀ x, 1 < |x| → χ x = 0)
    (hχ₀ : ∀ x, |χ x| ≤ B) (hχ₁ : ∀ x, |deriv χ x| ≤ B)
    (hχ₂ : ∀ x, |deriv (deriv χ) x| ≤ B)
    (hw : Differentiable ℝ w) (hw' : DifferentiableAt ℝ (deriv w) a) :
    (∫ s, ‖shiftedPathOperator A (fun _ ↦ c (max t₀ s))
        (fun b ↦ shiftWindow χ T s b • w b) a -
        shiftWindow χ T s a • shiftedPathOperator A c w a‖ ^ 2) / T ≤
      4 * (B * (3 + 2 * C)) ^ 2 * (1 / T + (T + 1) * τ) ^ 2 *
        (‖deriv w a‖ ^ 2 + ‖w a‖ ^ 2) := by
  let ψ := shiftWindow χ T
  let ci := fun s ↦ c (max t₀ s)
  let f := fun s ↦ ‖shiftedPathOperator A (fun _ ↦ ci s) (fun b ↦ ψ s b • w b) a -
    ψ s a • shiftedPathOperator A c w a‖ ^ 2
  let K := 2 * (B * (3 + 2 * C)) ^ 2 * (1 / T + (T + 1) * τ) ^ 2 *
    (‖deriv w a‖ ^ 2 + ‖w a‖ ^ 2)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hχd := hχ.differentiable (by decide)
  have hχd' := hχ.differentiable_deriv_two
  have hψ₁ (s : ℝ) : deriv (ψ s) a = deriv χ ((a - s) / T) / T :=
    (hasDerivAt_shiftWindow hχd T s a).deriv
  have hψ₂ (s : ℝ) : deriv (deriv (ψ s)) a = deriv (deriv χ) ((a - s) / T) / T / T :=
    (hasDerivAt_deriv_shiftWindow hχd hχd' T s a).deriv
  have hcomm (s : ℝ) :
      shiftedPathOperator A (fun _ ↦ ci s) (fun b ↦ ψ s b • w b) a -
          ψ s a • shiftedPathOperator A c w a =
        (2 * ψ s a * (ci s - c a)) • deriv w a +
          (ψ s a * (ci s ^ 2 - c a ^ 2 - deriv c a)) • w a +
          (2 * deriv (ψ s) a) • shiftedPathDeriv (fun _ ↦ ci s) w a +
          deriv (deriv (ψ s)) a • w a :=
    shifted_path_operator_localization A (ci s) (hc a ha)
    (fun b ↦ (hasDerivAt_shiftWindow hχd T s b).differentiableAt)
    (hasDerivAt_deriv_shiftWindow hχd hχd' T s a).differentiableAt hw hw'
  have hci : Continuous ci := by
    have hOn : ContinuousOn c (Ici t₀) := fun x hx ↦ (hc x hx).continuousAt.continuousWithinAt
    exact hOn.comp_continuous (continuous_const.max continuous_id) (fun _ ↦ le_max_left _ _)
  have harg : Continuous (fun s : ℝ ↦ (a - s) / T) :=
    (continuous_const.sub continuous_id).div_const _
  have hψc : Continuous (fun s ↦ ψ s a) := hχ.continuous.comp harg
  have hψ₁c : Continuous (fun s ↦ deriv (ψ s) a) := by
    simp_rw [hψ₁]
    exact ((hχ.continuous_deriv (by decide)).comp harg).div_const _
  have hψ₂c : Continuous (fun s ↦ deriv (deriv (ψ s)) a) := by
    simp_rw [hψ₂]
    have hd : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
    exact ((hd.continuous_deriv_one.comp harg).div_const _).div_const _
  have hf : Continuous f := by
    dsimp only [f]
    simp_rw [hcomm]
    simp only [shiftedPathDeriv]
    fun_prop
  have hmem (s : ℝ) : s ∈ Icc (a - T) (a + T) ↔ |s - a| ≤ T := by
    rw [mem_Icc, abs_le]
    constructor <;> intro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩
  have hzero (s : ℝ) (hs : s ∉ Icc (a - T) (a + T)) : f s = 0 := by
    obtain ⟨h₀, h₁, h₂⟩ := shift_window_eq_zero_off hT₀ hχsupp
      (lt_of_not_ge (fun h ↦ hs ((hmem s).2 h)))
    change ψ s a = 0 at h₀
    change deriv (ψ s) a = 0 at h₁
    change deriv (deriv (ψ s)) a = 0 at h₂
    dsimp only [f]
    rw [hcomm, h₀, h₁, h₂]
    simp
  have hpoint (s : ℝ) (hs : s ∈ Icc (a - T) (a + T)) : f s ≤ K :=
    norm_sq_shift_localization_le A ha hT ((hmem s).1 hs) hC hB hτ
      hc hc₀ hc₁ hχ hχ₀ hχ₁ hχ₂ hw hw'
  have hfInt : Integrable f := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun s hs ↦ not_not.mp (fun hout ↦ hs (hzero s hout))))
  have hbound : (∫ s, f s) ≤ 2 * T * K := calc
    _ = ∫ s in Icc (a - T) (a + T), f s :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ _ in Icc (a - T) (a + T), K :=
      setIntegral_mono_on hfInt.integrableOn continuous_const.integrableOn_Icc measurableSet_Icc hpoint
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
  change (∫ s, f s) / T ≤ _
  apply (div_le_iff₀ hT₀).2 (hbound.trans_eq ?_)
  dsimp [K]
  ring

/-- Translation, reflection and dilation preserve the averaged squared window
mass. For a bump with squared integral one, this gives a continuous partition of
squares at every time. -/
theorem integral_shift_window_sq_div (χ : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ s, shiftWindow χ T s a ^ 2) / T = ∫ x, χ x ^ 2 := by
  let f := fun x ↦ χ x ^ 2
  have h : (∫ s, shiftWindow χ T s a ^ 2) = T * ∫ x, f x := calc
    _ = ∫ s : ℝ, f ((a + -s) / T) := by simp only [shiftWindow, sub_eq_add_neg, f]
    _ = ∫ s : ℝ, f ((a + s) / T) := by
      simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using
        Measure.integral_comp_mul_left (fun s : ℝ ↦ f ((a + s) / T)) (-1)
    _ = ∫ s : ℝ, f (s / T) := integral_add_left_eq_self (fun s : ℝ ↦ f (s / T)) a
    _ = _ := by rw [Measure.integral_comp_div, abs_of_pos hT, smul_eq_mul]
  rw [h]
  exact (div_eq_iff hT.ne').2 (mul_comm _ _)

/-- The averaged mean-square error from differentiating the localized path is
exactly the squared bump-derivative mass times `‖w a‖² / T²`. -/
theorem integral_norm_sq_shift_window_deriv_error_div
    {χ : ℝ → ℝ} {w : ℝ → E} {T a : ℝ} (hT : 0 < T)
    (hχ : Differentiable ℝ χ) (hw : DifferentiableAt ℝ w a) :
    (∫ s, ‖deriv (fun b ↦ shiftWindow χ T s b • w b) a -
        shiftWindow χ T s a • deriv w a‖ ^ 2) / T =
      (∫ x, deriv χ x ^ 2) * (‖w a‖ ^ 2 / T ^ 2) := by
  have hpoint (s : ℝ) :
      ‖deriv (fun b ↦ shiftWindow χ T s b • w b) a -
        shiftWindow χ T s a • deriv w a‖ ^ 2 =
      shiftWindow (deriv χ) T s a ^ 2 * (‖w a‖ ^ 2 / T ^ 2) := by
    have hprod := ((hasDerivAt_shiftWindow hχ T s a).smul hw.hasDerivAt).deriv
    change deriv (fun b ↦ shiftWindow χ T s b • w b) a = _ at hprod
    rw [hprod, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    simp only [shiftWindow, div_mul_eq_mul_div, mul_div_assoc]
  simp_rw [hpoint]
  rw [integral_mul_const, mul_comm _ (‖w a‖ ^ 2 / T ^ 2), mul_div_assoc,
    integral_shift_window_sq_div (deriv χ) hT a, mul_comm]

end NLW
