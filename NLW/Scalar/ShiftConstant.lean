module

public import NLW.Scalar.ShiftEstimate
public import NLW.Scalar.ShiftWindow
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Constant-shift coercivity on smooth time windows -/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication by a normalized time window preserves the compact test class.
The time region can impose the strict bound `h * Real.exp (-δ * a) < hstar`
on the time scale, and the spatial submodule can impose support in the prescribed
spatial region. -/
theorem shift_window_test {w : ℝ → E} {U : Set ℝ} {V : Submodule ℝ E}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwU : tsupport w ⊆ U) (hwV : ∀ a, w a ∈ V) (T s : ℝ) :
    let v := fun a => normalizedShiftWindow T s a • w a
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧ ∀ a, v a ∈ V :=
  ⟨(contDiff_shiftWindow T s).smul hw, hwc.smul_left,
    (tsupport_smul_subset_right (normalizedShiftWindow T s) w).trans hwU,
    fun a => V.smul_mem _ (hwV a)⟩

/-- Uniform coercivity on admissible compact tests supplies exactly the window premise of
`shift_estimate_of_window_estimate`. The interval endpoints and coercivity constant are unchanged,
including the paper's lower endpoint `1 - α - α * δ + 100 * δ`. -/
theorem shift_window_estimate_of_constant_coercivity
    {t₀ cmin cmax K : ℝ} {U : Set ℝ} {V : Submodule ℝ E}
    (A B Λ G L : ℝ → E →ₗ[ℝ] E) {w : ℝ → E}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwU : tsupport w ⊆ U) (hwV : ∀ a, w a ∈ V)
    (hconstant : ∀ ci ∈ Icc cmin cmax, ∀ v : ℝ → E,
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U → (∀ a, v a ∈ V) →
      √(∫ a in Ici t₀, ‖Λ a (v a)‖ ^ 2) +
          √(∫ a in Ici t₀, ‖deriv v a‖ ^ 2) + √(∫ a in Ici t₀, ‖G a (v a)‖ ^ 2) ≤
        K * (√(∫ a in Ici t₀, ‖shiftedTransportPathOperator A B (fun _ => ci) v a‖ ^ 2) +
          √(∫ a in Ici t₀, ‖L a (v a)‖ ^ 2))) :
    ∀ T ≥ 1, ∀ s ci : ℝ, ci ∈ Icc cmin cmax →
      let v := fun a => normalizedShiftWindow T s a • w a
      √(∫ a in Ici t₀, ‖Λ a (v a)‖ ^ 2) +
          √(∫ a in Ici t₀, ‖deriv v a‖ ^ 2) + √(∫ a in Ici t₀, ‖G a (v a)‖ ^ 2) ≤
        K * (√(∫ a in Ici t₀, ‖shiftedTransportPathOperator A B (fun _ => ci) v a‖ ^ 2) +
          √(∫ a in Ici t₀, ‖L a (v a)‖ ^ 2)) := by
  intro T _ s ci hci
  obtain ⟨hv, hvc, hvU, hvV⟩ := shift_window_test hw hwc hwU hwV T s
  exact hconstant ci hci _ hv hvc hvU hvV

/-- The difference of two shifts on the same path. Freezing a variable shift retains
the derivative term in the zeroth-order coefficient. -/
theorem shifted_transport_path_operator_freeze_sub (A B : ℝ → E →ₗ[ℝ] E)
    {w : ℝ → E} {c : ℝ → ℝ} {a : ℝ} (ci : ℝ)
    (hc : DifferentiableAt ℝ c a) (hw : Differentiable ℝ w)
    (hw' : DifferentiableAt ℝ (deriv w) a)
    (hBw : DifferentiableAt ℝ (fun b => B b (w b)) a) :
    shiftedTransportPathOperator A B (fun _ => ci) w a -
        shiftedTransportPathOperator A B c w a =
      (2 * (ci - c a)) • transportPathDeriv B w a +
        (ci ^ 2 - c a ^ 2 - deriv c a) • w a := by
  have hconst : Differentiable ℝ (deriv (fun _ : ℝ => (1 : ℝ))) := by
    rw [deriv_const']
    exact differentiable_const _
  simpa only [one_smul, deriv_const, deriv_const', zero_mul, mul_zero, add_zero, mul_one, one_mul]
    using shifted_transport_path_operator_localization A B (χ := fun _ => (1 : ℝ))
      ci hc (differentiable_const _) (hconst a) hw hw' hBw

/-- Replacing one constant shift by another costs their difference times a
first-order norm. For shifts of the form `1 - α - α * δ + γ`, the difference is
the difference of the increments, and the zeroth-order factor retains the base shift. -/
theorem lpNorm_shifted_transport_path_operator_const_sub_le
    (A B : ℝ → E →ₗ[ℝ] E) {t₀ ci cj : ℝ} {w : ℝ → E}
    (hw : ContDiff ℝ 2 w)
    (hBw : ∀ a ≥ t₀, DifferentiableAt ℝ (fun b => B b (w b)) a)
    (hD : MemLp (transportPathDeriv B w) 2 (volume.restrict (Ici t₀)))
    (hwL : MemLp w 2 (volume.restrict (Ici t₀))) :
    let μ := volume.restrict (Ici t₀)
    let e := shiftedTransportPathOperator A B (fun _ => ci) w -
      shiftedTransportPathOperator A B (fun _ => cj) w
    MemLp e 2 μ ∧ lpNorm e 2 μ ≤
      |ci - cj| * (2 * lpNorm (transportPathDeriv B w) 2 μ +
        |ci + cj| * lpNorm w 2 μ) := by
  let μ := volume.restrict (Ici t₀)
  let p := 2 * (ci - cj)
  let q := (ci - cj) * (ci + cj)
  let D := transportPathDeriv B w
  let e := shiftedTransportPathOperator A B (fun _ => ci) w -
    shiftedTransportPathOperator A B (fun _ => cj) w
  have htail : ∀ᵐ a ∂μ, t₀ ≤ a := ae_restrict_mem measurableSet_Ici
  have he : p • D + q • w =ᵐ[μ] e := by
    filter_upwards [htail] with a ha
    have h := shifted_transport_path_operator_freeze_sub A B ci (differentiableAt_const cj)
      (hw.differentiable (by decide)) (hw.differentiable_deriv_two a) (hBw a ha)
    change e a = _ at h
    rw [deriv_const, sub_zero, show ci ^ 2 - cj ^ 2 = q by dsimp [q]; ring] at h
    exact h.symm
  have hp := hD.const_smul p
  have hq := hwL.const_smul q
  change MemLp e 2 μ ∧ lpNorm e 2 μ ≤ _
  refine ⟨(hp.add hq).ae_eq he, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae he, toReal_eLpNorm]
  calc
    _ ≤ lpNorm (p • D) 2 μ + lpNorm (q • w) 2 μ := lpNorm_add_le hp (by norm_num)
    _ = _ := by
      rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
        Real.norm_eq_abs]
      dsimp only [p, q, D, μ]
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring

private theorem memLp_smul_and_lpNorm_le {μ : Measure ℝ} {f : ℝ → E} {r : ℝ → ℝ} {k : ℝ}
    (hf : MemLp f 2 μ) (hr : AEStronglyMeasurable r μ) (hk : 0 ≤ k)
    (h : ∀ᵐ a ∂μ, f a ≠ 0 → |r a| ≤ k) :
    MemLp (fun a => r a • f a) 2 μ ∧
      lpNorm (fun a => r a • f a) 2 μ ≤ k * lpNorm f 2 μ := by
  have hbound : ∀ᵐ a ∂μ, ‖r a • f a‖ ≤ ‖(k • f) a‖ := by
    filter_upwards [h] with a ha
    by_cases hz : f a = 0
    · simp only [Pi.smul_apply, hz, smul_zero, le_refl]
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk] using
      mul_le_mul_of_nonneg_right (ha hz) (norm_nonneg (f a))
  have hmajor := hf.const_smul k
  have hmeas := hr.smul hf.aestronglyMeasurable
  refine ⟨hmajor.mono hmeas hbound, ?_⟩
  calc
    _ ≤ lpNorm (k • f) 2 μ :=
      (ENNReal.toReal_le_toReal (hmajor.mono hmeas hbound).eLpNorm_ne_top
        hmajor.eLpNorm_ne_top).2 (eLpNorm_mono_ae hmeas hbound)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hk]

private theorem continuous_mul_memLp_of_hasCompactSupport {μ : Measure ℝ}
    {r : ℝ → ℝ} {f : ℝ → E} (hr : Continuous r) (hrs : HasCompactSupport r)
    (hf : MemLp f 2 μ) : MemLp (fun a => r a • f a) 2 μ := by
  obtain ⟨k, hk⟩ := hrs.exists_bound_of_continuous hr
  have hk₀ := (norm_nonneg (r 0)).trans (hk 0)
  exact (memLp_smul_and_lpNorm_le hf hr.aestronglyMeasurable hk₀
    (ae_of_all _ fun a _ => by simpa only [Real.norm_eq_abs] using hk a)).1

private theorem memLp_shift_window_iteratedDeriv {μ : Measure ℝ} {f : ℝ → E}
    {T : ℝ} (hT : 0 < T) (s : ℝ) (n : ℕ) (hf : MemLp f 2 μ) :
    MemLp (fun a => shiftWindow (iteratedDeriv n shiftWindowBump) T s a • f a) 2 μ := by
  let ψ := normalizedShiftWindow T s
  have hreg : ContDiff ℝ ∞ (iteratedDeriv n ψ) :=
    (contDiff_iteratedDeriv_shiftWindow_joint n T).comp (contDiff_const.prodMk contDiff_id)
  have hs : HasCompactSupport (iteratedDeriv n ψ) :=
    (isCompact_closedBall s T).of_isClosed_subset isClosed_closure
      (tsupport_iteratedDeriv_shiftWindow_subset n hT s)
  have hm := (continuous_mul_memLp_of_hasCompactSupport hreg.continuous hs hf).const_smul (T ^ n)
  have he : T ^ n • (fun a => iteratedDeriv n ψ a • f a) =
      fun a => shiftWindow (iteratedDeriv n shiftWindowBump) T s a • f a := by
    funext a
    simp only [Pi.smul_apply, ψ, iteratedDeriv_shiftWindow, smul_smul, shiftWindow, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hT.ne'), one_mul]
  rwa [he] at hm

private theorem aestronglyMeasurable_restrict_Ici {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContinuousOn f (Ici t₀)) : AEStronglyMeasurable f (volume.restrict (Ici t₀)) := by
  have hmax := hf.comp_continuous (continuous_const.max continuous_id)
    (fun a => show max t₀ a ∈ Ici t₀ from le_max_left _ _)
  apply hmax.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := t₀))] with a ha
  change f (max t₀ a) = f a
  rw [max_eq_right ha]

omit [NormedSpace ℝ E] in
private theorem lpNorm_four_add_le {μ : Measure ℝ} {g₁ g₀ g₂ g₃ : ℝ → E}
    (h₁ : MemLp g₁ 2 μ) (h₀ : MemLp g₀ 2 μ) (h₂ : MemLp g₂ 2 μ) :
    lpNorm (g₁ + g₀ + g₂ + g₃) 2 μ ≤
      lpNorm g₁ 2 μ + lpNorm g₀ 2 μ + lpNorm g₂ 2 μ + lpNorm g₃ 2 μ := by
  calc
    _ ≤ lpNorm (g₁ + g₀ + g₂) 2 μ + lpNorm g₃ 2 μ :=
      lpNorm_add_le ((h₁.add h₀).add h₂) (by norm_num)
    _ ≤ (lpNorm (g₁ + g₀) 2 μ + lpNorm g₂ 2 μ) + lpNorm g₃ 2 μ :=
      add_le_add (lpNorm_add_le (h₁.add h₀) (by norm_num)) (le_refl _)
    _ ≤ _ := add_le_add (add_le_add (lpNorm_add_le h₁ (by norm_num)) (le_refl _)) (le_refl _)

/-- At each center the actual frozen-operator error is in L². The shift difference
costs `T * τ`, its derivative costs `τ`, and the rescaled first and second
bump derivatives carry the factors `2 / T` and `1 / T ^ 2`. -/
theorem lpNorm_shift_window_error_le
    {t₀ T s C τ : ℝ} (A B : ℝ → E →ₗ[ℝ] E)
    {w : ℝ → E} {c : ℝ → ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hw : ContDiff ℝ 2 w)
    (hBw : ∀ a ≥ t₀, DifferentiableAt ℝ (fun b => B b (w b)) a)
    (hc : ∀ a ≥ t₀, DifferentiableAt ℝ c a)
    (hc₀ : ∀ a ≥ t₀, |c a| ≤ C)
    (hc' : ∀ a ≥ t₀, |deriv c a| ≤ τ)
    (hwL : MemLp w 2 (volume.restrict (Ici t₀)))
    (hDwL : MemLp (transportPathDeriv B w) 2 (volume.restrict (Ici t₀))) :
    let μ := volume.restrict (Ici t₀)
    let ψ := normalizedShiftWindow T s
    let ci := c (max t₀ s)
    let D := transportPathDeriv B w
    let e := fun a => shiftedTransportPathOperator A B (fun _ => ci) (fun b => ψ b • w b) a -
      ψ a • shiftedTransportPathOperator A B c w a
    MemLp e 2 μ ∧ lpNorm e 2 μ ≤
      (2 * (τ * T)) * lpNorm (fun a => ψ a • D a) 2 μ +
      (2 * C * (τ * T) + τ) * lpNorm (fun a => ψ a • w a) 2 μ +
      (2 / T) * lpNorm (fun a => shiftWindow (deriv shiftWindowBump) T s a •
        (D a + ci • w a)) 2 μ +
      (1 / T ^ 2) * lpNorm (fun a => shiftWindow (deriv (deriv shiftWindowBump)) T s a • w a) 2 μ := by
  dsimp only
  let μ := volume.restrict (Ici t₀)
  let ψ := normalizedShiftWindow T s
  let ci := c (max t₀ s)
  let D := transportPathDeriv B w
  let e := fun a => shiftedTransportPathOperator A B (fun _ => ci) (fun b => ψ b • w b) a -
    ψ a • shiftedTransportPathOperator A B c w a
  let r₁ := fun a => 2 * (ci - c a)
  let r₀ := fun a => ci ^ 2 - c a ^ 2 - deriv c a
  let f₁ := fun a => ψ a • D a
  let f₀ := fun a => ψ a • w a
  let f₂ := fun a => shiftWindow (deriv shiftWindowBump) T s a • (D a + ci • w a)
  let f₃ := fun a => shiftWindow (deriv (deriv shiftWindowBump)) T s a • w a
  have htail : ∀ᵐ a ∂μ, t₀ ≤ a := ae_restrict_mem measurableSet_Ici
  have hψ (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n ψ) :=
    (contDiff_iteratedDeriv_shiftWindow_joint n T).comp (contDiff_const.prodMk contDiff_id)
  have hψ₁ (a : ℝ) : deriv ψ a = T⁻¹ * shiftWindow (deriv shiftWindowBump) T s a := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, pow_one, shiftWindow] using
      iteratedDeriv_shiftWindow 1 T s a
  have hψ₂ (a : ℝ) : deriv (deriv ψ) a =
      (1 / T ^ 2) * shiftWindow (deriv (deriv shiftWindowBump)) T s a := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, shiftWindow, inv_pow, one_div] using
      iteratedDeriv_shiftWindow 2 T s a
  have hbase {g : ℝ → E} (hg : MemLp g 2 μ) : MemLp (fun a => ψ a • g a) 2 μ := by
    change MemLp (fun a => normalizedShiftWindow T s a • g a) 2 μ
    simpa only [iteratedDeriv_zero, shiftWindow, normalizedShiftWindow] using
      memLp_shift_window_iteratedDeriv hT s 0 hg
  have hf₂ : MemLp f₂ 2 μ := by
    have hg : MemLp (fun a => D a + ci • w a) 2 μ := hDwL.add (hwL.const_smul ci)
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      memLp_shift_window_iteratedDeriv hT s 1 hg
  have hf₃ : MemLp f₃ 2 μ := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      memLp_shift_window_iteratedDeriv hT s 2 hwL
  have hcM : AEStronglyMeasurable c μ :=
    aestronglyMeasurable_restrict_Ici (fun a ha => (hc a ha).continuousAt.continuousWithinAt)
  have hr₁M : AEStronglyMeasurable r₁ μ := (aestronglyMeasurable_const.sub hcM).const_mul _
  have hr₀M : AEStronglyMeasurable r₀ μ :=
    (aestronglyMeasurable_const.sub (hcM.pow 2)).sub (measurable_deriv c).aestronglyMeasurable
  have hsupp (a : ℝ) (ha : ψ a ≠ 0) : |s - a| ≤ T := by
    by_contra! h
    exact ha (by simpa only [iteratedDeriv_zero] using
      iteratedDeriv_shiftWindow_eq_zero_of_lt_abs_sub 0 hT h)
  have h₁ : ∀ᵐ a ∂μ, f₁ a ≠ 0 → |r₁ a| ≤ 2 * (τ * T) := by
    filter_upwards [htail] with a ha hne
    have hs := hsupp a (fun h => hne (by simp only [f₁, h, zero_smul]))
    change |2 * (ci - c a)| ≤ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_shift_freeze_sub_le ha hs hτ hc hc') (by norm_num)
  have h₀ : ∀ᵐ a ∂μ, f₀ a ≠ 0 → |r₀ a| ≤ 2 * C * (τ * T) + τ := by
    filter_upwards [htail] with a ha hne
    have hs := hsupp a (fun h => hne (by simp only [f₀, h, zero_smul]))
    have hd := abs_shift_freeze_sub_le ha hs hτ hc hc'
    have hsum : |ci + c a| ≤ 2 * C :=
      (abs_add_le ..).trans (by linarith only [hc₀ _ (le_max_left t₀ s), hc₀ a ha])
    change |ci ^ 2 - c a ^ 2 - deriv c a| ≤ _
    rw [show ci ^ 2 - c a ^ 2 = (ci + c a) * (ci - c a) by ring, sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_neg]
    exact add_le_add (mul_le_mul hsum hd (abs_nonneg _) (by positivity)) (hc' a ha)
  obtain ⟨hm₁, hn₁⟩ := memLp_smul_and_lpNorm_le (hbase hDwL) hr₁M (by positivity) h₁
  obtain ⟨hm₀, hn₀⟩ := memLp_smul_and_lpNorm_le (hbase hwL) hr₀M (by positivity) h₀
  let g₁ := fun a => r₁ a • f₁ a
  let g₀ := fun a => r₀ a • f₀ a
  let g₂ := (2 / T) • f₂
  let g₃ := (1 / T ^ 2) • f₃
  have he : (g₁ + g₀ + g₂ + g₃) =ᵐ[μ] e := by
    filter_upwards [htail] with a ha
    have hψd := (contDiff_shiftWindow T s).differentiable (by simp)
    have hψdd : Differentiable ℝ (deriv ψ) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (hψ 1).differentiable (by simp)
    have h := shifted_transport_path_operator_localization A B ci (hc a ha) hψd (hψdd a)
      (hw.differentiable (by decide)) (hw.differentiable_deriv_two a) (hBw a ha)
    change e a = _ at h
    rw [h, hψ₁, hψ₂]
    simp only [Pi.add_apply, Pi.smul_apply, g₁, g₀, g₂, g₃, r₁, r₀, f₁, f₀, f₂, f₃, div_eq_mul_inv]
    module
  have hm₂ : MemLp g₂ 2 μ := hf₂.const_smul _
  have hm₃ : MemLp g₃ 2 μ := hf₃.const_smul _
  change MemLp e 2 μ ∧ lpNorm e 2 μ ≤
    (2 * (τ * T)) * lpNorm f₁ 2 μ + (2 * C * (τ * T) + τ) * lpNorm f₀ 2 μ +
      (2 / T) * lpNorm f₂ 2 μ + (1 / T ^ 2) * lpNorm f₃ 2 μ
  refine ⟨(((hm₁.add hm₀).add hm₂).add hm₃).ae_eq he, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae he, toReal_eLpNorm]
  calc
    _ ≤ lpNorm g₁ 2 μ + lpNorm g₀ 2 μ + lpNorm g₂ 2 μ + lpNorm g₃ 2 μ :=
      lpNorm_four_add_le hm₁ hm₀ hm₂
    _ ≤ _ := by
      dsimp only [g₂, g₃]
      rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 / T),
        abs_of_nonneg (by positivity : 0 ≤ 1 / T ^ 2)]
      exact add_le_add (add_le_add (add_le_add hn₁ hn₀) (le_refl _)) (le_refl _)

end NLW
