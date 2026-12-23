module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging the squared carrier (Corollary 8.4)

A periodic primitive removes the oscillation of the squared velocity after phase evaluation.
The weighted integration by parts gives a uniform error in terms of two time (L^2) bounds.
-/

public section

open Function MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace NLW

/-- The mean square of the carrier over one period. -/
@[expose] noncomputable def carrierSquareMean (g : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ x in 0..T, g x ^ 2) / T

/-- The primitive of the centered square, normalized to vanish at phase zero. -/
@[expose] noncomputable def carrierSquarePrimitive (g : ℝ → ℝ) (T x : ℝ) : ℝ :=
  ∫ s in 0..x, g s ^ 2 - carrierSquareMean g T

/-- The normalized primitive vanishes at the reference phase. -/
@[simp] theorem carrierSquarePrimitive_zero (g : ℝ → ℝ) (T : ℝ) :
    carrierSquarePrimitive g T 0 = 0 :=
  intervalIntegral.integral_same

/-- The normalized primitive differentiates to the centered square. -/
theorem hasDerivAt_carrierSquarePrimitive {g : ℝ → ℝ} (hg : Continuous g) (T x : ℝ) :
    HasDerivAt (carrierSquarePrimitive g T) (g x ^ 2 - carrierSquareMean g T) x := by
  have hc : Continuous (fun s ↦ g s ^ 2 - carrierSquareMean g T) :=
    (hg.pow 2).sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- After phase evaluation, the derivative of the primitive is the centered square
multiplied by the inverse weight. -/
theorem hasDerivAt_carrierSquarePrimitive_phase {g H θ : ℝ → ℝ} {T x : ℝ}
    (hg : Continuous g) (hθ : HasDerivAt θ (1 / H x) x) :
    HasDerivAt (fun a ↦ carrierSquarePrimitive g T (θ a))
      ((g (θ x) ^ 2 - carrierSquareMean g T) * (1 / H x)) x :=
  (hasDerivAt_carrierSquarePrimitive hg T (θ x)).comp x hθ

/-- Centering by the mean square makes the normalized primitive periodic. -/
theorem periodic_carrierSquarePrimitive {g : ℝ → ℝ} {T : ℝ}
    (hg : Continuous g) (hp : Periodic g T) (hT : T ≠ 0) :
    Periodic (carrierSquarePrimitive g T) T := by
  have hp' : Periodic (fun s ↦ g s ^ 2 - carrierSquareMean g T) T :=
    fun x ↦ congrArg (fun z : ℝ ↦ z ^ 2 - carrierSquareMean g T) (hp x)
  have hc : Continuous (fun s ↦ g s ^ 2 - carrierSquareMean g T) :=
    (hg.pow 2).sub continuous_const
  have hz : (∫ s in 0..T, g s ^ 2 - carrierSquareMean g T) = 0 := by
    have hsq : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 T :=
      (hg.pow 2).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub hsq (continuous_const.intervalIntegrable 0 T),
      intervalIntegral.integral_const,
      carrierSquareMean, sub_zero, smul_eq_mul]
    field_simp
    simp only [sub_self, mul_zero]
  intro x
  unfold carrierSquarePrimitive
  rw [hp'.intervalIntegral_add_eq_add 0 x (fun a b ↦ hc.intervalIntegrable a b), zero_add,
    hz, add_zero]

/-- The primitive has a global bound depending only on the carrier and its period. -/
theorem exists_bound_carrierSquarePrimitive {g : ℝ → ℝ} {T : ℝ}
    (hg : Continuous g) (hp : Periodic g T) (hT : T ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |carrierSquarePrimitive g T x| ≤ B := by
  have hd : Differentiable ℝ (carrierSquarePrimitive g T) :=
    fun x ↦ (hasDerivAt_carrierSquarePrimitive hg T x).differentiableAt
  have hc := hd.continuous
  obtain ⟨B, hB⟩ := (periodic_carrierSquarePrimitive hg hp hT).isBounded_of_continuous hT hc
    |>.exists_norm_le
  have habs (x : ℝ) : |carrierSquarePrimitive g T x| ≤ B :=
    Real.norm_eq_abs _ ▸ hB _ ⟨x, rfl⟩
  exact ⟨B, (abs_nonneg _).trans (habs 0), habs⟩

/-- A continuous periodic carrier that is nonzero somewhere has a strictly positive mean square. -/
theorem carrierSquareMean_pos {g : ℝ → ℝ} {T : ℝ}
    (hg : Continuous g) (hp : Periodic g T) (hT : 0 < T) (hne : ∃ x, g x ≠ 0) :
    0 < carrierSquareMean g T := by
  obtain ⟨x, hx⟩ := hne
  have hsq : Periodic (fun s ↦ g s ^ 2) T := fun y ↦ congrArg (fun z : ℝ ↦ z ^ 2) (hp y)
  have hpos : 0 < ∫ s in x..x + T, g s ^ 2 :=
    intervalIntegral.integral_pos (lt_add_of_pos_right x hT) (hg.pow 2).continuousOn
      (fun y _ ↦ sq_nonneg (g y))
      ⟨x, ⟨le_rfl, le_add_of_nonneg_right hT.le⟩, sq_pos_of_ne_zero hx⟩
  rw [hsq.intervalIntegral_add_eq x 0, zero_add] at hpos
  exact div_pos hpos hT

/-- The velocity of a nonconstant periodic (C^2) oscillator is a continuous periodic
carrier with positive mean square. Only periodicity and nonconstancy are needed from the
oscillator for these properties. -/
theorem oscillator_velocity_carrier {P : ℝ → ℝ} {T : ℝ}
    (hP : ContDiff ℝ 2 P) (hp : Periodic P T) (hT : 0 < T)
    (hne : ∃ a b, P a ≠ P b) :
    Continuous (deriv P) ∧ Periodic (deriv P) T ∧ 0 < carrierSquareMean (deriv P) T := by
  have hd := hP.differentiable (by norm_num)
  have hc := hP.continuous_deriv (by norm_num)
  have hp' : Periodic (deriv P) T := by
    intro x
    have heq : (fun y ↦ P (y + T)) = P := funext hp
    have h := (hd (x + T)).hasDerivAt.comp x ((hasDerivAt_id x).add_const T)
    change HasDerivAt (fun y ↦ P (y + T)) (deriv P (x + T) * 1) x at h
    rw [heq, mul_one] at h
    exact h.deriv.symm
  have hn : ∃ x, deriv P x ≠ 0 := by
    by_contra! hz
    obtain ⟨a, b, hab⟩ := hne
    exact hab (is_const_of_deriv_eq_zero hd hz a b)
  exact ⟨hc, hp', carrierSquareMean_pos hc hp' hT hn⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem compactSupport_norm_sq {U : ℝ → E} (hU : HasCompactSupport U) :
    HasCompactSupport (fun x ↦ ‖U x‖ ^ 2) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hU ⊢
  exact hU.mono fun x hx ↦ by simp [show U x = 0 from hx]

private theorem compactSupport_inner_deriv {U : ℝ → E} (hU : HasCompactSupport U) :
    HasCompactSupport (fun x ↦ ⟪U x, deriv U x⟫_ℝ) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hU ⊢
  exact hU.mono fun x hx ↦ by simp [show U x = 0 from hx]

/-- Weighted integration by parts on the real time line for a compactly supported carrier
amplitude. The two terms on the right come from differentiating the weight and the energy
density, respectively. -/
theorem carrier_average_integral_eq {g H θ : ℝ → ℝ} {T δ : ℝ} {U : ℝ → E}
    (hg : Continuous g) (hU : ContDiff ℝ 1 U) (hs : HasCompactSupport U)
    (hH : ∀ x, HasDerivAt H (-δ * H x) x) (hH₀ : ∀ x, H x ≠ 0)
    (hθ : ∀ x, HasDerivAt θ (1 / H x) x) :
    (∫ x, (g (θ x) ^ 2 - carrierSquareMean g T) * ‖U x‖ ^ 2) =
      -(∫ x, carrierSquarePrimitive g T (θ x) *
        (H x * (2 * ⟪U x, deriv U x⟫_ℝ - δ * ‖U x‖ ^ 2))) := by
  let F := fun x ↦ H x * ‖U x‖ ^ 2
  let J := fun x ↦ carrierSquarePrimitive g T (θ x)
  have hF (x : ℝ) :
      HasDerivAt F (H x * (2 * ⟪U x, deriv U x⟫_ℝ - δ * ‖U x‖ ^ 2)) x := by
    convert (hH x).mul ((hU.differentiable one_ne_zero x).hasDerivAt.norm_sq) using 1
    ring
  have hJ (x : ℝ) :
      HasDerivAt J ((g (θ x) ^ 2 - carrierSquareMean g T) * (1 / H x)) x :=
    hasDerivAt_carrierSquarePrimitive_phase hg (hθ x)
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hJcont : Continuous J := continuous_iff_continuousAt.mpr fun x ↦ (hJ x).continuousAt
  have hFs : HasCompactSupport F := (compactSupport_norm_sq hs).mul_left
  have hFderiv : deriv F = (fun x ↦ H x * (2 * ⟪U x, deriv U x⟫_ℝ - δ * ‖U x‖ ^ 2)) :=
    funext fun x ↦ (hF x).deriv
  have hJderiv : deriv J = (fun x ↦ (g (θ x) ^ 2 - carrierSquareMean g T) * (1 / H x)) :=
    funext fun x ↦ (hJ x).deriv
  have hFdcont : Continuous (deriv F) := by
    rw [hFderiv]
    exact (continuous_iff_continuousAt.mpr fun x ↦ (hH x).continuousAt).mul
      ((continuous_const.mul (hU.continuous.inner hU.continuous_deriv_one)).sub
        (continuous_const.mul (hU.continuous.norm.pow 2)))
  have hJdcont : Continuous (deriv J) := by
    rw [hJderiv]
    exact (((hg.comp (continuous_iff_continuousAt.mpr fun x ↦ (hθ x).continuousAt)).pow 2).sub
      continuous_const).mul (continuous_const.div
        (continuous_iff_continuousAt.mpr fun x ↦ (hH x).continuousAt) hH₀)
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := F) (g := J) (v := (1 : ℝ))
    (by
      simp_rw [fderiv_apply_one_eq_deriv]
      exact (hFdcont.mul hJcont).integrable_of_hasCompactSupport (hFs.deriv.mul_right))
    (by
      simp_rw [fderiv_apply_one_eq_deriv]
      exact (hFcont.mul hJdcont).integrable_of_hasCompactSupport hFs.mul_right)
    ((hFcont.mul hJcont).integrable_of_hasCompactSupport hFs.mul_right)
    (fun x _ ↦ (hF x).differentiableAt) (fun x _ ↦ (hJ x).differentiableAt)
  simp_rw [fderiv_apply_one_eq_deriv, hFderiv, hJderiv] at hparts
  have hcancel (x : ℝ) :
      F x * ((g (θ x) ^ 2 - carrierSquareMean g T) * (1 / H x)) =
        (g (θ x) ^ 2 - carrierSquareMean g T) * ‖U x‖ ^ 2 := by
    dsimp only [F]
    field_simp [hH₀ x]
  simpa only [hcancel, mul_comm _ (J _), J] using hparts

omit [InnerProductSpace ℝ E] in
private theorem lpNorm_two_sq {f : ℝ → E} (hf : AEStronglyMeasurable f volume) :
    lpNorm f 2 volume ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hr : lpNorm f 2 volume = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
    simpa using lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp) hf
  rw [hr, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg ‖f x‖)

/-- The squared norm of the phase-evaluated carrier amplitude differs from its mean-square
approximation by at most a constant times the maximum weight on the support. Young's inequality
bounds the product of the amplitude and its derivative by the two squared (L^2) norms. -/
theorem abs_carrier_average_error_le {g H θ : ℝ → ℝ} {T δ h B : ℝ} {U : ℝ → E}
    (hg : Continuous g) (hU : ContDiff ℝ 1 U) (hs : HasCompactSupport U)
    (hH : ∀ x, HasDerivAt H (-δ * H x) x) (hH₀ : ∀ x, H x ≠ 0)
    (hθ : ∀ x, HasDerivAt θ (1 / H x) x) (hh : 0 ≤ h)
    (hmax : ∀ x, U x ≠ 0 → |H x| ≤ h)
    (hB : 0 ≤ B) (hJ : ∀ x, |carrierSquarePrimitive g T x| ≤ B) :
    |lpNorm (fun x ↦ g (θ x) • U x) 2 volume ^ 2 -
      carrierSquareMean g T * lpNorm U 2 volume ^ 2| ≤
      B * h * ((|δ| + 1) * lpNorm U 2 volume ^ 2 + lpNorm (deriv U) 2 volume ^ 2) := by
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun x ↦ (hθ x).continuousAt
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun x ↦ (hH x).continuousAt
  have hJc : Continuous (fun x ↦ carrierSquarePrimitive g T (θ x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_carrierSquarePrimitive_phase hg (hθ x)).continuousAt
  have hgU : Continuous (fun x ↦ g (θ x) • U x) := (hg.comp hθc).smul hU.continuous
  have hUsq : Integrable (fun x ↦ ‖U x‖ ^ 2) volume :=
    (hU.continuous.norm.pow 2).integrable_of_hasCompactSupport (compactSupport_norm_sq hs)
  have hDsq : Integrable (fun x ↦ ‖deriv U x‖ ^ 2) volume :=
    (hU.continuous_deriv_one.norm.pow 2).integrable_of_hasCompactSupport
      (compactSupport_norm_sq hs.deriv)
  have hprod : Integrable (fun x ↦ g (θ x) ^ 2 * ‖U x‖ ^ 2) volume :=
    ((hg.comp hθc).pow 2 |>.mul (hU.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      ((compactSupport_norm_sq hs).mul_left)
  let F := fun x ↦ carrierSquarePrimitive g T (θ x) *
    (H x * (2 * ⟪U x, deriv U x⟫_ℝ - δ * ‖U x‖ ^ 2))
  have hF : Integrable F volume :=
    (hJc.mul (hHc.mul ((continuous_const.mul (hU.continuous.inner hU.continuous_deriv_one)).sub
      (continuous_const.mul (hU.continuous.norm.pow 2))))).integrable_of_hasCompactSupport
      (((((compactSupport_inner_deriv hs).mul_left).sub
        ((compactSupport_norm_sq hs).mul_left)).mul_left).mul_left)
  have heq :
      lpNorm (fun x ↦ g (θ x) • U x) 2 volume ^ 2 -
          carrierSquareMean g T * lpNorm U 2 volume ^ 2 = -(∫ x, F x) := by
    rw [lpNorm_two_sq hgU.aestronglyMeasurable, lpNorm_two_sq hU.continuous.aestronglyMeasurable]
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← integral_const_mul, ← integral_sub hprod (hUsq.const_mul _)]
    simpa only [sub_mul, F] using carrier_average_integral_eq (T := T) hg hU hs hH hH₀ hθ
  have hpoint (x : ℝ) :
      |F x| ≤ B * h * ((|δ| + 1) * ‖U x‖ ^ 2 + ‖deriv U x‖ ^ 2) := by
    by_cases hx : U x = 0
    · simp [F, hx, mul_nonneg (mul_nonneg hB hh) (sq_nonneg ‖deriv U x‖)]
    have hinner := abs_real_inner_le_norm (U x) (deriv U x)
    have hyoung : 2 * |⟪U x, deriv U x⟫_ℝ| ≤ ‖U x‖ ^ 2 + ‖deriv U x‖ ^ 2 := by
      nlinarith only [hinner, sq_nonneg (‖U x‖ - ‖deriv U x‖)]
    have henergy : |2 * ⟪U x, deriv U x⟫_ℝ - δ * ‖U x‖ ^ 2| ≤
        (|δ| + 1) * ‖U x‖ ^ 2 + ‖deriv U x‖ ^ 2 := by
      calc
        _ ≤ |2 * ⟪U x, deriv U x⟫_ℝ| + |δ * ‖U x‖ ^ 2| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (2 * ⟪U x, deriv U x⟫_ℝ) (-(δ * ‖U x‖ ^ 2))
        _ = 2 * |⟪U x, deriv U x⟫_ℝ| + |δ| * ‖U x‖ ^ 2 := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg ‖U x‖)]
        _ ≤ _ := by linarith only [hyoung]
    dsimp only [F]
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (hJ _) (hmax x hx) (abs_nonneg _) hB)
      henergy (abs_nonneg _) (mul_nonneg hB hh)
  have hmajor := (((hUsq.const_mul (|δ| + 1)).add hDsq).const_mul (B * h))
  rw [heq, abs_neg]
  calc
    _ ≤ ∫ x, |F x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, B * h * ((|δ| + 1) * ‖U x‖ ^ 2 + ‖deriv U x‖ ^ 2) :=
      integral_mono hF.abs hmajor hpoint
    _ = _ := by
      rw [integral_const_mul, integral_add (hUsq.const_mul _) hDsq, integral_const_mul,
        lpNorm_two_sq hU.continuous.aestronglyMeasurable,
        lpNorm_two_sq hU.continuous_deriv_one.aestronglyMeasurable]

/-- Uniform (O(h)) averaging with two fixed (L^2) bounds. The constant can be chosen
before the weight, phase, or compactly supported amplitude are given. -/
theorem exists_carrier_average_error_constant
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℝ → ℝ} {T : ℝ} (hg : Continuous g) (hp : Periodic g T) (hT : T ≠ 0)
    (δ A D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H θ : ℝ → ℝ) (h : ℝ) (U : ℝ → E),
      ContDiff ℝ 1 U → HasCompactSupport U →
      (∀ x, HasDerivAt H (-δ * H x) x) → (∀ x, H x ≠ 0) →
      (∀ x, HasDerivAt θ (1 / H x) x) → 0 ≤ h →
      (∀ x, U x ≠ 0 → |H x| ≤ h) →
      lpNorm U 2 volume ≤ A → lpNorm (deriv U) 2 volume ≤ D →
      |lpNorm (fun x ↦ g (θ x) • U x) 2 volume ^ 2 -
        carrierSquareMean g T * lpNorm U 2 volume ^ 2| ≤ C * h := by
  obtain ⟨B, hB, hJ⟩ := exists_bound_carrierSquarePrimitive hg hp hT
  refine ⟨B * ((|δ| + 1) * A ^ 2 + D ^ 2), by positivity, ?_⟩
  intro H θ h U hU hs hH hH₀ hθ hh hmax hUb hDb
  have hA₂ := pow_le_pow_left₀ (lpNorm_nonneg (f := U) (p := 2) (μ := volume)) hUb 2
  have hD₂ := pow_le_pow_left₀ (lpNorm_nonneg (f := deriv U) (p := 2) (μ := volume)) hDb 2
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hA₂ (by positivity : 0 ≤ |δ| + 1)) hD₂
  calc
    _ ≤ B * h * ((|δ| + 1) * lpNorm U 2 volume ^ 2 + lpNorm (deriv U) 2 volume ^ 2) :=
      abs_carrier_average_error_le hg hU hs hH hH₀ hθ hh hmax hB hJ
    _ ≤ B * h * ((|δ| + 1) * A ^ 2 + D ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hB hh)
    _ = _ := by ring

/-- If the phase-evaluated carrier amplitude goes to zero in `L²`, then the
amplitude itself goes to zero under the two uniform `L²` bounds and a vanishing weight scale. -/
theorem tendsto_lpNorm_zero_of_carrier {ι : Type*} {l : Filter ι}
    {g : ℝ → ℝ} {T δ A D : ℝ} {h : ι → ℝ}
    {H θ : ι → ℝ → ℝ} {U : ι → ℝ → E}
    (hg : Continuous g) (hp : Periodic g T) (hT : T ≠ 0)
    (hmean : 0 < carrierSquareMean g T) (hsmall : Tendsto h l (𝓝 0))
    (hU : ∀ i, ContDiff ℝ 1 (U i)) (hs : ∀ i, HasCompactSupport (U i))
    (hH : ∀ i x, HasDerivAt (H i) (-δ * H i x) x) (hH₀ : ∀ i x, H i x ≠ 0)
    (hθ : ∀ i x, HasDerivAt (θ i) (1 / H i x) x)
    (hh : ∀ᶠ i in l, 0 ≤ h i)
    (hmax : ∀ᶠ i in l, ∀ x, U i x ≠ 0 → |H i x| ≤ h i)
    (hUb : ∀ᶠ i in l, lpNorm (U i) 2 volume ≤ A)
    (hDb : ∀ᶠ i in l, lpNorm (deriv (U i)) 2 volume ≤ D)
    (hvanish : Tendsto (fun i ↦ lpNorm (fun x ↦ g (θ i x) • U i x) 2 volume) l (𝓝 0)) :
    Tendsto (fun i ↦ lpNorm (U i) 2 volume) l (𝓝 0) := by
  obtain ⟨C, _, havg⟩ := exists_carrier_average_error_constant E hg hp hT δ A D
  have hupper : ∀ᶠ i in l, lpNorm (U i) 2 volume ^ 2 ≤
      (lpNorm (fun x ↦ g (θ i x) • U i x) 2 volume ^ 2 + C * h i) /
        carrierSquareMean g T := by
    filter_upwards [hh, hmax, hUb, hDb] with i hi hm hAi hDi
    have herr := havg (H i) (θ i) (h i) (U i) (hU i) (hs i) (hH i) (hH₀ i) (hθ i)
      hi hm hAi hDi
    apply (le_div_iff₀ hmean).2
    linarith only [neg_le_of_abs_le herr]
  have ht : Tendsto (fun i ↦
      (lpNorm (fun x ↦ g (θ i x) • U i x) 2 volume ^ 2 + C * h i) /
        carrierSquareMean g T) l (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, zero_div] using
      ((hvanish.pow 2).add (hsmall.const_mul C)).div_const (carrierSquareMean g T)
  have hsq := squeeze_zero' (Eventually.of_forall fun i ↦ sq_nonneg (lpNorm (U i) 2 volume))
    hupper ht
  have heq : (Real.sqrt ∘ fun i ↦ lpNorm (U i) 2 volume ^ 2) =
      (fun i ↦ lpNorm (U i) 2 volume) := funext fun _ ↦ Real.sqrt_sq lpNorm_nonneg
  rw [← heq, ← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp hsq

omit [InnerProductSpace ℝ E] in
/-- Convergence of the carrier amplitude transfers to an amplitude whose `L²` distance
is bounded by a constant times the vanishing weight scale. -/
theorem tendsto_lpNorm_zero_of_carrier_approximation {ι : Type*} {l : Filter ι}
    {h : ι → ℝ} {U u : ι → ℝ → E} {C : ℝ}
    (hsmall : Tendsto h l (𝓝 0))
    (hU : ∀ᶠ i in l, MemLp (U i) 2 volume)
    (hvanish : Tendsto (fun i ↦ lpNorm (U i) 2 volume) l (𝓝 0))
    (hclose : ∀ᶠ i in l, MemLp (u i - U i) 2 volume ∧ lpNorm (u i - U i) 2 volume ≤ C * h i) :
    Tendsto (fun i ↦ lpNorm (u i) 2 volume) l (𝓝 0) := by
  have hupper : ∀ᶠ i in l, lpNorm (u i) 2 volume ≤ lpNorm (U i) 2 volume + C * h i := by
    filter_upwards [hU, hclose] with i hUi hi
    exact (lpNorm_le_lpNorm_add_lpNorm_sub' (f := u i) hUi (by norm_num)).trans
      (add_le_add le_rfl hi.2)
  have ht : Tendsto (fun i ↦ lpNorm (U i) 2 volume + C * h i) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hvanish.add (hsmall.const_mul C)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ lpNorm_nonneg) hupper ht

end NLW
