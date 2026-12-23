module

public import NLW.Radial.ConjugationCoefficients
public import NLW.Radial.WeightPositive
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interface multiplier on the ball

The smooth radial cutoff, signed differentiated coefficients, and weight comparison for the second
ball multiplier in Section 5.2. The cutoff here is a function of the distance to the interface in
the clock variable.
-/

public section

open Set Filter
open scoped Topology InnerProductSpace

namespace NLW

/-- The cutoff `χ₁` as a function of displacement from the interface. -/
@[expose] noncomputable def ballRadialCutoff (ε s : ℝ) : ℝ :=
  Real.smoothTransition (2 + (Real.log ε⁻¹ ^ 2)⁻¹ * s)

/-- The cutoff is smooth in the displacement. -/
theorem contDiff_ballRadialCutoff (ε : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ballRadialCutoff ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- The cutoff increases toward the interface. -/
theorem monotone_ballRadialCutoff (ε : ℝ) : Monotone (ballRadialCutoff ε) := by
  intro x y hxy
  exact Real.smoothTransition.monotone
    (add_le_add_right (mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr (sq_nonneg _))) _)

/-- The cutoff takes values between zero and one. -/
theorem ballRadialCutoff_mem_Icc (ε s : ℝ) : ballRadialCutoff ε s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff vanishes to the left of the transition interval. -/
theorem ballRadialCutoff_eq_zero {ε s : ℝ} (hL : 0 < Real.log ε⁻¹ ^ 2)
    (hs : s ≤ -2 * Real.log ε⁻¹ ^ 2) : ballRadialCutoff ε s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [inv_mul_eq_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hL]
  linarith only [hs]

/-- The cutoff equals one from the right endpoint of the transition interval. -/
theorem ballRadialCutoff_eq_one {ε s : ℝ} (hL : 0 < Real.log ε⁻¹ ^ 2)
    (hs : -(Real.log ε⁻¹ ^ 2) ≤ s) : ballRadialCutoff ε s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [inv_mul_eq_div, add_comm, ← sub_le_iff_le_add, le_div_iff₀ hL]
  linarith only [hs]

private theorem hasDerivAt_ballRadialCutoff (ε s : ℝ) :
    HasDerivAt (ballRadialCutoff ε) (deriv (ballRadialCutoff ε) s) s :=
  ((contDiff_ballRadialCutoff ε (n := 1)).differentiable one_ne_zero s).hasDerivAt

/-- The cutoff derivative is nonnegative. -/
theorem deriv_ballRadialCutoff_nonneg (ε s : ℝ) : 0 ≤ deriv (ballRadialCutoff ε) s :=
  (hasDerivAt_ballRadialCutoff ε s).nonneg_of_monotone (monotone_ballRadialCutoff ε)

/-- A nonzero cutoff derivative lies within the closed transition interval. -/
theorem mem_Icc_of_deriv_ballRadialCutoff_ne_zero {ε s : ℝ}
    (hL : 0 < Real.log ε⁻¹ ^ 2) (hs : deriv (ballRadialCutoff ε) s ≠ 0) :
    s ∈ Icc (-2 * Real.log ε⁻¹ ^ 2) (-(Real.log ε⁻¹ ^ 2)) := by
  constructor
  · contrapose! hs
    have h : ballRadialCutoff ε =ᶠ[𝓝 s] fun _ => 0 :=
      (gt_mem_nhds hs).mono fun _ hx => ballRadialCutoff_eq_zero hL hx.le
    exact (h.deriv_eq).trans (deriv_const _ _)
  · contrapose! hs
    have h : ballRadialCutoff ε =ᶠ[𝓝 s] fun _ => 1 :=
      (lt_mem_nhds hs).mono fun _ hx => ballRadialCutoff_eq_one hL hx.le
    exact (h.deriv_eq).trans (deriv_const _ _)

/-- Each derivative has a uniform bound, with an additional inverse transition
width for each differentiation. -/
theorem exists_abs_iteratedDeriv_ballRadialCutoff_le (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε s : ℝ, |iteratedDeriv n (ballRadialCutoff ε) s| ≤
      D * (Real.log ε⁻¹ ^ 2)⁻¹ ^ n := by
  have hcont := (Real.smoothTransition.contDiff (n := n)).continuous_iteratedDeriv' n
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.abs.continuousOn
    (K := Icc (0 : ℝ) 1)
  refine ⟨max 1 M, le_trans zero_le_one (le_max_left ..), ?_⟩
  have hbound (x : ℝ) : |iteratedDeriv n Real.smoothTransition x| ≤ max 1 M := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hM (mem_image_of_mem _ hx)).trans (le_max_right ..)
    · by_cases hleft : x < 0
      · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
          (gt_mem_nhds hleft).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
        rw [h.iteratedDeriv_eq n]
        cases n with
        | zero => simpa only [iteratedDeriv_zero, abs_zero] using
            (le_trans zero_le_one (le_max_left (1 : ℝ) M))
        | succ n =>
          simp only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false, abs_zero]
          exact le_trans zero_le_one (le_max_left ..)
      · have hright : 1 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hleft, h⟩
        have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
          (lt_mem_nhds hright).mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le
        rw [h.iteratedDeriv_eq n]
        cases n with
        | zero => simpa only [iteratedDeriv_zero, abs_one] using (le_max_left (1 : ℝ) M)
        | succ n =>
          simp only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false, abs_zero]
          exact le_trans zero_le_one (le_max_left ..)
  intro ε s
  unfold ballRadialCutoff
  rw [iteratedDeriv_comp_const_mul
    (f := fun x => Real.smoothTransition (2 + x))
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)),
    iteratedDeriv_comp_const_add, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hbound _) (by positivity)).trans_eq (mul_comm ..)

/-- The interface multiplier with its radial cutoff removed. -/
@[expose] noncomputable def ballRadialEnvelope (ε P ρc rc r : ℝ) : ℝ :=
  ε ^ 2 / (4 * P) * ρc * Real.exp (3 * (r - rc))

/-- The second ball multiplier `a₁` at an angular point with interface weight `ρc`. -/
@[expose] noncomputable def ballRadialMultiplier (ε P ρc rc r : ℝ) : ℝ :=
  ballRadialEnvelope ε P ρc rc r * ballRadialCutoff ε (r - rc)

/-- The second multiplier is smooth in radius for fixed angular position. -/
theorem contDiff_ballRadialMultiplier (ε P ρc rc : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (ballRadialMultiplier ε P ρc rc) :=
  (contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
      ((contDiff_ballRadialCutoff ε).comp (contDiff_id.sub contDiff_const))

/-- The second multiplier is nonnegative for physical weights. -/
theorem ballRadialMultiplier_nonneg {ε P ρc rc r : ℝ} (hP : 0 ≤ P) (hρc : 0 ≤ ρc) :
    0 ≤ ballRadialMultiplier ε P ρc rc r :=
  mul_nonneg (by unfold ballRadialEnvelope; positivity) (ballRadialCutoff_mem_Icc ε _).1

/-- Radial differentiation splits into the exponential term and the cutoff term. -/
theorem deriv_ballRadialMultiplier (ε P ρc rc r : ℝ) :
    deriv (ballRadialMultiplier ε P ρc rc) r =
      3 * ballRadialMultiplier ε P ρc rc r +
        ballRadialEnvelope ε P ρc rc r * deriv (ballRadialCutoff ε) (r - rc) := by
  have hr := (hasDerivAt_id r).sub_const rc
  have he := ((hr.const_mul 3).exp.const_mul (ε ^ 2 / (4 * P) * ρc))
  have hχ := (hasDerivAt_ballRadialCutoff ε (r - rc)).comp r hr
  have h := (he.mul hχ).deriv
  unfold ballRadialMultiplier ballRadialEnvelope
  change deriv (fun u => ε ^ 2 / (4 * P) * ρc * Real.exp (3 * (u - rc)) *
    ballRadialCutoff ε (u - rc)) r = _ at h
  rw [h]
  simp only [id_eq, Function.comp_apply, mul_one]
  ring

/-- For the paper parameters, the second multiplier has nonnegative uncut radial coefficient once `α
≤ 1/4`. -/
theorem three_div_four_le_radialConjugationB {α : ℝ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 4) : 3 / 4 ≤ radialConjugationB α := by
  have hs : 1 ≤ Real.sqrt (1 + 2 * α) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith only [hα])
  unfold radialConjugationB
  simpa only [one_mul] using
    (show 3 / 4 ≤ 1 * (1 - α) by linarith only [hα₁]).trans
      (mul_le_mul_of_nonneg_right hs (by linarith only [hα₁]))

/-- The drift `B_b` is at most one throughout the same small-parameter range. -/
theorem radialConjugationB_le_one {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 4) :
    radialConjugationB α ≤ 1 := by
  have hk : 0 ≤ 1 + 2 * α := by linarith only [hα]
  have hb : 0 ≤ 1 - α := by linarith only [hα₁]
  have hB : 0 ≤ radialConjugationB α := mul_nonneg (Real.sqrt_nonneg _) hb
  have hs : radialConjugationB α ^ 2 = 1 - α ^ 2 * (3 - 2 * α) := by
    rw [radialConjugationB, mul_pow, Real.sq_sqrt hk]
    ring
  have hp := mul_nonneg (sq_nonneg α) (show 0 ≤ 3 - 2 * α by linarith only [hα₁])
  nlinarith only [hs, hp, hB]

/-- The signed radial coefficient can lose only half the cutoff-derivative term. -/
theorem ball_radial_coefficient_ge {ε P ρc rc r B : ℝ} (hP : 0 ≤ P) (hρc : 0 ≤ ρc)
    (hB : 3 / 4 ≤ B) :
    -(ballRadialEnvelope ε P ρc rc r * deriv (ballRadialCutoff ε) (r - rc) / 2) ≤
      2 * B * ballRadialMultiplier ε P ρc rc r -
        deriv (ballRadialMultiplier ε P ρc rc) r / 2 := by
  rw [deriv_ballRadialMultiplier]
  have h := mul_nonneg (show 0 ≤ 2 * B - 3 / 2 by linarith only [hB])
    (ballRadialMultiplier_nonneg (ε := ε) (rc := rc) (r := r) hP hρc)
  linarith only [h]

/-- A nonnegative coefficient with logarithmic radial decay at most three
has a nonnegative differentiated product with the second multiplier.
This applies to both the angular coefficient and the potential. -/
theorem deriv_ballRadialMultiplier_mul_nonneg {ε P ρc rc r : ℝ} {C : ℝ → ℝ}
    (hP : 0 ≤ P) (hρc : 0 ≤ ρc) (hC : DifferentiableAt ℝ C r)
    (hC₀ : 0 ≤ C r) (hC₁ : -3 * C r ≤ deriv C r) :
    0 ≤ deriv (fun u => ballRadialMultiplier ε P ρc rc u * C u) r := by
  have ha := (contDiff_ballRadialMultiplier ε P ρc rc (n := 1)).differentiable one_ne_zero r
  have hprod := (ha.hasDerivAt.mul hC.hasDerivAt).deriv
  change deriv (fun u => ballRadialMultiplier ε P ρc rc u * C u) r = _ at hprod
  rw [hprod, deriv_ballRadialMultiplier]
  have h₁ := mul_nonneg (ballRadialMultiplier_nonneg (ε := ε) (rc := rc) (r := r) hP hρc)
    (show 0 ≤ 3 * C r + deriv C r by linarith only [hC₁])
  have h₂ := mul_nonneg
    (mul_nonneg (show 0 ≤ ballRadialEnvelope ε P ρc rc r by unfold ballRadialEnvelope; positivity)
      (deriv_ballRadialCutoff_nonneg ε (r - rc))) hC₀
  linarith only [h₁, h₂]

/-- A nonnegative angular localization term increases toward the interface.
Taking the term to be identically zero gives the constant angular weight. -/
theorem monotone_radialWeightCutoff {p ε : ℝ} {ψ ξ : ℝ → ℝ}
    (hp : 0 ≤ p) (hε : ε ≤ 1) (hε₀ : 0 ≤ ε) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hψ : Monotone ψ) (hξ : Monotone ξ) : Monotone (radialWeightCutoff p ε ψ ξ) := by
  have hpow : ε ^ 3 ≤ 1 := pow_le_one₀ hε₀ hε
  have hrate : 0 ≤ 2 - 2 * ε ^ 3 := by linarith only [hpow]
  intro x y hxy
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hψ (hξ hxy)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hξ hxy) hrate))
      (Real.exp_nonneg _) (hψ₀ _)) hp

/-- The uncut multiplier divided by `t` is bounded by the exact exponential
with rate `3 - 2 B`. The angular weight ratio is at most one by monotonicity. -/
theorem ball_radial_envelope_div_weight_le {ε P lam rc r B : ℝ} {z γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hP : 0 < P) (hlam : 0 < lam) (hr : r ≤ rc)
    (hz : 0 ≤ z r) (hzrc : z r ≤ z rc) (hγ : Continuous γ₀)
    (hγB : ∀ u ∈ Icc r rc, γ₀ u ≤ 2 * B) :
    ballRadialEnvelope ε P (radialWeightRho z rc) rc r /
      radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r ≤
        (2 * lam * P)⁻¹ * Real.exp ((3 - 2 * B) * (r - rc)) := by
  have hzpos : 0 < 1 + z r := by linarith only [hz]
  have hzcpos : 0 < 1 + z rc := by linarith only [hz, hzrc]
  have hi : (∫ u in r..rc, γ₀ u) ≤ (rc - r) * (2 * B) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hr (hγ.intervalIntegrable r rc)
        (continuous_const.intervalIntegrable r rc) hγB)
  have he : Real.exp (3 * (r - rc) + ∫ u in r..rc, γ₀ u) ≤
      Real.exp ((3 - 2 * B) * (r - rc)) := Real.exp_le_exp.mpr (by linarith only [hi])
  have hratio : (1 + z r) / (1 + z rc) ≤ 1 :=
    (div_le_one hzcpos).mpr (add_le_add_right hzrc 1)
  calc
    _ = (2 * lam * P)⁻¹ * ((1 + z r) / (1 + z rc)) *
        Real.exp (3 * (r - rc) + ∫ u in r..rc, γ₀ u) := by
      rw [Real.exp_add]
      unfold ballRadialEnvelope radialWeight radialWeightRho
      rw [Real.exp_neg]
      field_simp [hε.ne', hP.ne', hlam.ne', hzpos.ne', hzcpos.ne', (Real.exp_pos _).ne']
      ring
    _ ≤ _ := by
      have h : (2 * lam * P)⁻¹ * ((1 + z r) / (1 + z rc)) ≤ (2 * lam * P)⁻¹ :=
        mul_le_of_le_one_right (by positivity) hratio
      exact mul_le_mul h he (Real.exp_nonneg _) (by positivity)

/-- The normalization of the second multiplier gives an inverse-cubic bound in `ε` whenever `P_b(K)
≥ c ε²`, in particular from the matching bound for `K ≥ 1`. -/
theorem ball_radial_prefactor_le {ε P c : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hc : 0 < c) (hP : c * ε ^ 2 ≤ P) :
    (2 * ε ^ (3 / 64 : ℝ) * P)⁻¹ ≤ (2 * c * ε ^ 3)⁻¹ := by
  have hlam : ε ≤ ε ^ (3 / 64 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (show (3 / 64 : ℝ) ≤ 1 by norm_num))
  have hPpos : 0 < P := (mul_pos hc (pow_pos hε 2)).trans_le hP
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  calc
    2 * c * ε ^ 3 = 2 * ε * (c * ε ^ 2) := by ring
    _ ≤ 2 * ε ^ (3 / 64 : ℝ) * P :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlam (by norm_num)) hP
        (by positivity) (by positivity)

/-- At depth at least the square of the logarithm, the exponential supplies any
fixed power of `ε`, with an explicit threshold on the logarithm. -/
theorem ball_radial_transition_exp_le_pow {ε s : ℝ} (n : ℕ)
    (hε : 0 < ε) (hlog : (n : ℝ) ≤ Real.log ε⁻¹)
    (hs : s ≤ -(Real.log ε⁻¹ ^ 2)) :
    Real.exp s ≤ ε ^ n := by
  have hlog₀ : 0 ≤ Real.log ε⁻¹ := (Nat.cast_nonneg n).trans hlog
  calc
    _ ≤ Real.exp ((n : ℝ) * -Real.log ε⁻¹) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hlog hlog₀
      nlinarith only [hs, h]
    _ = _ := by rw [Real.exp_natCast_mul, Real.log_inv, neg_neg, Real.exp_log hε]

/-- The contribution of the cutoff derivative is smaller than every prescribed
power of `ε` times the ball weight. The polynomial prefactor may have any
fixed degree. The constant is uniform in radius and angular position. -/
theorem exists_ball_radial_cutoff_loss_le (m n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {ε P lam rc r B H : ℝ} {z γ₀ : ℝ → ℝ},
      0 < ε → max 1 ((m + n : ℕ) : ℝ) ≤ Real.log ε⁻¹ →
      0 < P → 0 < lam → r ≤ rc → 0 ≤ z r → z r ≤ z rc →
      Continuous γ₀ → (∀ u ∈ Icc r rc, γ₀ u ≤ 2 * B) →
      3 / 4 ≤ B → B ≤ 1 → 0 ≤ H → (2 * lam * P)⁻¹ ≤ H * (ε ^ m)⁻¹ →
      -(D * H * ε ^ n * radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r) ≤
        2 * B * ballRadialMultiplier ε P (radialWeightRho z rc) rc r -
          deriv (ballRadialMultiplier ε P (radialWeightRho z rc) rc) r / 2 := by
  obtain ⟨D, hD, hDall⟩ := exists_abs_iteratedDeriv_ballRadialCutoff_le 1
  refine ⟨D, hD, ?_⟩
  intro ε P lam rc r B H z γ₀ hε hlog hP hlam hr hz hzrc hγ hγB hB₀ hB₁ hH hpref
  have hρc : 0 ≤ radialWeightRho z rc := by
    unfold radialWeightRho
    exact inv_nonneg.mpr (by linarith only [hz, hzrc])
  have ht : 0 < radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r :=
    radial_weight_pos (by positivity) hz
  have hsign := ball_radial_coefficient_ge (ε := ε) (rc := rc) (r := r) hP.le hρc hB₀
  by_cases hd : deriv (ballRadialCutoff ε) (r - rc) = 0
  · rw [hd, mul_zero, zero_div, neg_zero] at hsign
    exact (neg_nonpos.mpr (by positivity)).trans hsign
  have hlog₁ : 1 ≤ Real.log ε⁻¹ := (le_max_left ..).trans hlog
  have hL : 1 ≤ Real.log ε⁻¹ ^ 2 := by nlinarith only [hlog₁, sq_nonneg (Real.log ε⁻¹ - 1)]
  have hs := (mem_Icc_of_deriv_ballRadialCutoff_ne_zero (zero_lt_one.trans_le hL) hd).2
  have he : Real.exp ((3 - 2 * B) * (r - rc)) ≤ ε ^ (m + n) := by
    apply le_trans _ (ball_radial_transition_exp_le_pow (m + n) hε ((le_max_right ..).trans hlog) hs)
    have hprod := mul_nonneg (show 0 ≤ 2 - 2 * B by linarith only [hB₁]) (sub_nonneg.mpr hr)
    exact Real.exp_le_exp.mpr (by nlinarith only [hprod])
  have hratio := ball_radial_envelope_div_weight_le hε hP hlam hr hz hzrc hγ hγB
  have he' : ballRadialEnvelope ε P (radialWeightRho z rc) rc r ≤
      H * ε ^ n * radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r := by
    apply (div_le_iff₀ ht).mp
    calc
      _ ≤ _ := hratio
      _ ≤ H * (ε ^ m)⁻¹ * ε ^ (m + n) := mul_le_mul hpref he (Real.exp_nonneg _) (by positivity)
      _ = H * ε ^ n := by
        rw [pow_add, mul_assoc H, ← mul_assoc (ε ^ m)⁻¹, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
  have hderiv : deriv (ballRadialCutoff ε) (r - rc) ≤ D := by
    have hb := hDall ε (r - rc)
    rw [iteratedDeriv_succ, iteratedDeriv_zero, pow_one] at hb
    exact (le_abs_self _).trans (hb.trans
      (mul_le_of_le_one_right hD (inv_le_one_of_one_le₀ hL)))
  have hprod := mul_le_mul he' hderiv (deriv_ballRadialCutoff_nonneg ε _)
    (show 0 ≤ H * ε ^ n * radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r by positivity)
  have hnonneg : 0 ≤ D * H * ε ^ n * radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r := by positivity
  linarith only [hsign, hprod, hnonneg]

/-- On the whole ball the multiplier is bounded by the polynomial prefactor
times the original weight. -/
theorem ball_radial_multiplier_div_weight_le {ε P lam rc r B : ℝ} {z γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hP : 0 < P) (hlam : 0 < lam) (hr : r ≤ rc) (hB : B ≤ 1)
    (hz : 0 ≤ z r) (hzrc : z r ≤ z rc) (hγ : Continuous γ₀)
    (hγB : ∀ u ∈ Icc r rc, γ₀ u ≤ 2 * B) :
    ballRadialMultiplier ε P (radialWeightRho z rc) rc r /
      radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r ≤ (2 * lam * P)⁻¹ := by
  have ht : 0 < radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r :=
    radial_weight_pos (by positivity) hz
  have hρc : 0 ≤ radialWeightRho z rc :=
    inv_nonneg.mpr (by linarith only [hz, hzrc])
  have hrate : 0 ≤ 3 - 2 * B := by linarith only [hB]
  calc
    _ ≤ ballRadialEnvelope ε P (radialWeightRho z rc) rc r /
        radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r := by
      apply div_le_div_of_nonneg_right _ ht.le
      exact mul_le_of_le_one_right (by unfold ballRadialEnvelope; positivity)
        (ballRadialCutoff_mem_Icc ε _).2
    _ ≤ _ := ball_radial_envelope_div_weight_le hε hP hlam hr hz hzrc hγ hγB
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hrate (sub_nonpos.mpr hr)))

/-- Radial derivative of a coefficient with the common hyperbolic denominator. -/
private theorem hasDerivAt_div_sinh_sq {r W₁ a : ℝ} {W ξ : ℝ → ℝ}
    (hW : HasDerivAt W W₁ r) (hξ : HasDerivAt ξ a r) (hx : 0 < ξ r) :
    HasDerivAt (fun u => W u / Real.sinh (ξ u) ^ 2)
      ((W₁ - 2 * a * (Real.cosh (ξ r) / Real.sinh (ξ r)) * W r) /
        Real.sinh (ξ r) ^ 2) r := by
  have hs := (Real.sinh_pos_iff.mpr hx).ne'
  convert hW.div (hξ.sinh.pow 2) (pow_ne_zero _ hs) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- The angular coefficient satisfies the required derivative inequality when
the logarithmic derivative computed in the hyperbolic radius is at least `-3`. -/
theorem neg_three_mul_le_deriv_ball_angular_coeff {r Aξ : ℝ} {A ξ : ℝ → ℝ}
    (hA : HasDerivAt A Aξ (ξ r)) (hξ : HasDerivAt ξ (A (ξ r)) r)
    (hx : 0 < ξ r) (hA₀ : 0 ≤ A (ξ r))
    (hlog : -3 ≤ Aξ - 2 * A (ξ r) * (Real.cosh (ξ r) / Real.sinh (ξ r))) :
    -3 * (A (ξ r) / Real.sinh (ξ r) ^ 2) ≤
      deriv (fun u => A (ξ u) / Real.sinh (ξ u) ^ 2) r := by
  have h := (hasDerivAt_div_sinh_sq (hA.comp r hξ) hξ hx).deriv
  change deriv (fun u => A (ξ u) / Real.sinh (ξ u) ^ 2) r = _ at h
  rw [h, ← mul_div_assoc]
  simp only [Function.comp_apply]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hlog hA₀]

/-- Monotonicity of `1 - A_b` and the upper bound on the hyperbolic denominator's
logarithmic derivative imply the decay bound for the conjugated potential. -/
theorem neg_three_mul_le_deriv_ball_potential {r A₁ q : ℝ} {A ξ : ℝ → ℝ}
    (hA : HasDerivAt A A₁ r) (hξ : HasDerivAt ξ (A r) r)
    (hx : 0 < ξ r) (hA₁ : A₁ ≤ 0) (hAmax : A r ≤ 1) (hq : 0 ≤ q)
    (hdecay : 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 3) :
    -3 * ((1 - A r) / Real.sinh (ξ r) ^ 2 + q) ≤
      deriv (fun u => (1 - A u) / Real.sinh (ξ u) ^ 2 + q) r := by
  have hW : HasDerivAt (fun u => 1 - A u) (-A₁) r := hA.const_sub 1
  rw [((hasDerivAt_div_sinh_sq hW hξ hx).add_const q).deriv]
  have h := mul_le_mul_of_nonneg_right hdecay (sub_nonneg.mpr hAmax)
  have h' := div_le_div_of_nonneg_right
    (show -3 * (1 - A r) ≤ -A₁ - 2 * A r *
        (Real.cosh (ξ r) / Real.sinh (ξ r)) * (1 - A r) by linarith only [h, hA₁])
    (sq_nonneg (Real.sinh (ξ r)))
  rw [mul_div_assoc] at h'
  linarith only [h', hq]

/-- On an angular curve the interface weight uses the squared chord distance. For a curve on the
unit sphere this is the quantity `|ω - ω_*|² / J²` in (5.11). -/
@[expose] noncomputable def ballInterfaceRho {E : Type*} [NormedAddCommGroup E]
    (ε : ℝ) (N₀ : ℕ) (ξc : ℝ) (ω ωstar : E) : ℝ :=
  (1 + (ε ^ N₀ * Real.exp ((1 - ε ^ 3) * ξc)) ^ 2 * ‖ω - ωstar‖ ^ 2)⁻¹

private theorem sinh_ge_exp_div_four {x : ℝ} (hx : 1 ≤ x) :
    Real.exp x / 4 ≤ Real.sinh x := by
  have hp : 2 ≤ Real.exp x := by linarith only [Real.add_one_le_exp x, hx]
  have hm : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx])
  rw [Real.sinh_eq]
  linarith only [hp, hm]

/-- The normalized angular derivative of the interface weight is at most
`4 exp(1) ε^N₀` times the angular speed. The estimate includes the center of
the angular cap because it differentiates squared chord distance. -/
theorem abs_deriv_log_ballInterfaceRho_mul_sqrt_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε ξc ξ A θ : ℝ} {N₀ : ℕ} {ω : ℝ → E} {v ωstar : E}
    (hω : HasDerivAt ω v θ) (hε : 0 ≤ ε) (hξ : 1 ≤ ξ) (hnear : ξc - ξ ≤ 1)
    (hξc : 0 ≤ ξc) (hA : A ≤ 1) :
    Real.sqrt (A / Real.sinh ξ ^ 2) *
      |deriv (fun u => Real.log (ballInterfaceRho ε N₀ ξc (ω u) ωstar)) θ| ≤
        4 * Real.exp 1 * ε ^ N₀ * ‖v‖ := by
  let H := ε ^ N₀ * Real.exp ((1 - ε ^ 3) * ξc)
  let d := ‖ω θ - ωstar‖
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hd : 0 ≤ d := norm_nonneg _
  have hp : 0 < 1 + H ^ 2 * d ^ 2 := by positivity
  have hden := ((hω.sub_const ωstar).norm_sq.const_mul (H ^ 2)).const_add 1
  have hlog := (Real.hasDerivAt_log hp.ne').comp θ hden
  have heq : (fun u => Real.log (ballInterfaceRho ε N₀ ξc (ω u) ωstar)) =
      fun u => -Real.log (1 + H ^ 2 * ‖ω u - ωstar‖ ^ 2) := by
    funext u
    exact Real.log_inv _
  have hderiv : deriv (fun u => Real.log (ballInterfaceRho ε N₀ ξc (ω u) ωstar)) θ =
      -((1 + H ^ 2 * d ^ 2)⁻¹ * (H ^ 2 * (2 * ⟪ω θ - ωstar, v⟫_ℝ))) := by
    rw [heq]
    exact hlog.neg.deriv
  have hb : |deriv (fun u => Real.log (ballInterfaceRho ε N₀ ξc (ω u) ωstar)) θ| ≤
      H * ‖v‖ := by
    rw [hderiv, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le),
      abs_of_nonneg (sq_nonneg H), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (ω θ - ωstar) v)
      (show 0 ≤ H ^ 2 * 2 by positivity)
    have hs := mul_nonneg (sq_nonneg (H * d - 1)) (show 0 ≤ H * ‖v‖ by positivity)
    change H ^ 2 * 2 * |⟪ω θ - ωstar, v⟫_ℝ| ≤ H ^ 2 * 2 * (d * ‖v‖) at hh
    linarith only [hh, hs]
  have hs : 0 < Real.sinh ξ := Real.sinh_pos_iff.mpr (zero_lt_one.trans_le hξ)
  have hsqrt : Real.sqrt (A / Real.sinh ξ ^ 2) ≤ 1 / Real.sinh ξ := by
    calc
      _ ≤ Real.sqrt (1 / Real.sinh ξ ^ 2) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hA (sq_nonneg _))
      _ = _ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hs.le]
  have hdec : Real.exp ((1 - ε ^ 3) * ξc) ≤ Real.exp (ξ + 1) := by
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg (pow_nonneg hε 3) hξc
    linarith only [hnear, h]
  have hexp : Real.exp ((1 - ε ^ 3) * ξc) / Real.sinh ξ ≤ 4 * Real.exp 1 := by
    apply (div_le_iff₀ hs).mpr
    rw [Real.exp_add] at hdec
    have hh := mul_le_mul_of_nonneg_right (sinh_ge_exp_div_four hξ) (Real.exp_nonneg 1)
    linarith only [hdec, hh]
  calc
    _ ≤ (1 / Real.sinh ξ) * (H * ‖v‖) :=
      mul_le_mul hsqrt hb (abs_nonneg _) (by positivity)
    _ = (Real.exp ((1 - ε ^ 3) * ξc) / Real.sinh ξ) * (ε ^ N₀ * ‖v‖) := by
      dsimp [H]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hexp
        (show 0 ≤ ε ^ N₀ * ‖v‖ by positivity)

/-- The angular derivative of the second multiplier is controlled by the multiplier
itself times `ε^N₀`, after scaling by the square root of the angular coefficient. -/
theorem abs_deriv_ballRadialMultiplier_angular_mul_sqrt_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε P rc r ξc ξ A θ : ℝ} {N₀ : ℕ} {ω : ℝ → E} {v ωstar : E}
    (hω : HasDerivAt ω v θ) (hε : 0 ≤ ε) (hP : 0 ≤ P) (hξ : 1 ≤ ξ)
    (hnear : ξc - ξ ≤ 1) (hξc : 0 ≤ ξc) (hA : A ≤ 1) :
    Real.sqrt (A / Real.sinh ξ ^ 2) *
      |deriv (fun u => ballRadialMultiplier ε P (ballInterfaceRho ε N₀ ξc (ω u) ωstar) rc r) θ| ≤
        ballRadialMultiplier ε P (ballInterfaceRho ε N₀ ξc (ω θ) ωstar) rc r *
          (4 * Real.exp 1 * ε ^ N₀ * ‖v‖) := by
  let H := ε ^ N₀ * Real.exp ((1 - ε ^ 3) * ξc)
  let ρ : ℝ → ℝ := fun u => ballInterfaceRho ε N₀ ξc (ω u) ωstar
  let a := ε ^ 2 / (4 * P) * Real.exp (3 * (r - rc)) * ballRadialCutoff ε (r - rc)
  have ha : 0 ≤ a := by
    have hχ := (ballRadialCutoff_mem_Icc ε (r - rc)).1
    dsimp [a]
    positivity
  have hρ : 0 < ρ θ := by
    unfold ρ ballInterfaceRho
    positivity
  have hd : 0 < 1 + H ^ 2 * ‖ω θ - ωstar‖ ^ 2 := by positivity
  have hρd : DifferentiableAt ℝ ρ θ :=
    ((((hω.sub_const ωstar).norm_sq.const_mul (H ^ 2)).const_add 1).inv hd.ne').differentiableAt
  have hlog : deriv (fun u => Real.log (ρ u)) θ = deriv ρ θ / ρ θ :=
    (hρd.hasDerivAt.log hρ.ne').deriv
  have haeq (u : ℝ) : ballRadialMultiplier ε P (ρ u) rc r = a * ρ u := by
    unfold a ballRadialMultiplier ballRadialEnvelope
    ring
  change Real.sqrt _ * |deriv (fun u => ballRadialMultiplier ε P (ρ u) rc r) θ| ≤
    ballRadialMultiplier ε P (ρ θ) rc r * _
  simp only [haeq]
  have hdprod : deriv (fun u => a * ρ u) θ = a * deriv ρ θ :=
    (hρd.hasDerivAt.const_mul a).deriv
  have h := abs_deriv_log_ballInterfaceRho_mul_sqrt_le (N₀ := N₀) (ωstar := ωstar)
    hω hε hξ hnear hξc hA
  change Real.sqrt _ * |deriv (fun u => Real.log (ρ u)) θ| ≤ _ at h
  rw [hlog, abs_div, abs_of_pos hρ] at h
  rw [← mul_div_assoc] at h
  have h' := (div_le_iff₀ hρ).mp h
  have hm := mul_le_mul_of_nonneg_left h' ha
  rw [hdprod, abs_mul, abs_of_nonneg ha]
  linarith only [hm]

/-- Where the radial localization cutoff is one, the interface angular weight is
the endpoint value of the radial localization weight. -/
theorem ballInterfaceRho_eq_radialWeightRho {E : Type*} [NormedAddCommGroup E]
    (ε rc : ℝ) (N₀ : ℕ) (ω ωstar : E) {ψ ξ : ℝ → ℝ} (hψ : ψ (ξ rc) = 1) :
    ballInterfaceRho ε N₀ (ξ rc) ω ωstar =
      radialWeightRho (radialWeightCutoff (ε ^ (2 * N₀) * ‖ω - ωstar‖ ^ 2) ε ψ ξ) rc := by
  unfold ballInterfaceRho radialWeightRho radialWeightCutoff
  rw [hψ, one_mul, pow_mul, mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring_nf

/-- The normalized cutoff loss has the explicit logarithmic threshold `max 1 (3 + n)` for a bound by
`ε^n t`. The lower bound on the matching coefficient is the only polynomial normalization used here.
-/
theorem exists_ball_radial_cutoff_loss_le_of_matching (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {ε α P rc r c : ℝ} {z γ₀ : ℝ → ℝ},
      0 < ε → ε ≤ 1 → max 1 ((3 + n : ℕ) : ℝ) ≤ Real.log ε⁻¹ →
      0 ≤ α → α ≤ 1 / 4 → 0 < c → c * ε ^ 2 ≤ P →
      r ≤ rc → 0 ≤ z r → z r ≤ z rc →
      Continuous γ₀ → (∀ u ∈ Icc r rc, γ₀ u ≤ 2 * radialConjugationB α) →
      -(D * (2 * c)⁻¹ * ε ^ n * radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc z γ₀ r) ≤
        2 * radialConjugationB α * ballRadialMultiplier ε P (radialWeightRho z rc) rc r -
          deriv (ballRadialMultiplier ε P (radialWeightRho z rc) rc) r / 2 := by
  obtain ⟨D, hD, hLoss⟩ := exists_ball_radial_cutoff_loss_le 3 n
  refine ⟨D, hD, ?_⟩
  intro ε α P rc r c z γ₀ hε hε₁ hlog hα hα₁ hc hP hr hz hzrc hγ hγB
  have hPpos : 0 < P := (mul_pos hc (pow_pos hε 2)).trans_le hP
  have hpref := ball_radial_prefactor_le hε hε₁ hc hP
  rw [mul_inv (2 * c)] at hpref
  exact hLoss hε hlog hPpos (Real.rpow_pos_of_pos hε _) hr hz hzrc hγ hγB
    (three_div_four_le_radialConjugationB hα hα₁) (radialConjugationB_le_one hα hα₁)
    (by positivity) hpref

/-- After dividing by the first ball weight, the angular error coefficient is
bounded by the polynomial prefactor times `4 exp(1) ε^N₀` and the angular speed. -/
theorem abs_deriv_ballRadialMultiplier_angular_div_weight_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε P lam rc r ξc ξ A θ B : ℝ} {N₀ : ℕ} {ω : ℝ → E} {v ωstar : E}
    {z γ₀ : ℝ → ℝ}
    (hω : HasDerivAt ω v θ) (hε : 0 < ε) (hP : 0 < P) (hlam : 0 < lam)
    (hξ : 1 ≤ ξ) (hnear : ξc - ξ ≤ 1) (hξc : 0 ≤ ξc) (hA : A ≤ 1)
    (hr : r ≤ rc) (hB : B ≤ 1) (hz : 0 ≤ z r) (hzrc : z r ≤ z rc)
    (hρ : ballInterfaceRho ε N₀ ξc (ω θ) ωstar = radialWeightRho z rc)
    (hγ : Continuous γ₀) (hγB : ∀ u ∈ Icc r rc, γ₀ u ≤ 2 * B) :
    (Real.sqrt (A / Real.sinh ξ ^ 2) *
      |deriv (fun u => ballRadialMultiplier ε P (ballInterfaceRho ε N₀ ξc (ω u) ωstar) rc r) θ|) /
      radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r ≤
        (2 * lam * P)⁻¹ * (4 * Real.exp 1 * ε ^ N₀ * ‖v‖) := by
  have h := abs_deriv_ballRadialMultiplier_angular_mul_sqrt_le (N₀ := N₀) (ωstar := ωstar)
    (rc := rc) (r := r) hω hε.le hP.le hξ hnear hξc hA
  have ht : 0 < radialWeight (lam * ε ^ 2 / 2) rc z γ₀ r :=
    radial_weight_pos (by positivity) hz
  refine (div_le_div_of_nonneg_right h ht.le).trans ?_
  rw [hρ, mul_comm, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ball_radial_multiplier_div_weight_le hε hP hlam hr hB hz hzrc hγ hγB) (by positivity)

end NLW
