module

public import NLW.Acoustic.FullWave
public import NLW.Oscillator.NeutralInverse

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring

/-! # Axis estimates for the truncated graph trial profile

The trial construction sets the order-one coefficient to zero after the first-order
forcing cancels. The homogeneous equation allows the translation mode, and the
orthogonality normalization fixes its coefficient. The remaining finite sum gives
a quadratic axis error, including under a quadratic additive error in the fast angle.
-/

public section

open Function Set
open scoped BigOperators ContDiff

namespace NLW

/-- In the absence of first-order forcing, the periodic coefficient normalized
orthogonally to the translation mode vanishes identically. -/
theorem graph_first_coefficient_eq_zero {p : ℕ} (hp : 1 < p) (hodd : Odd p)
    {P v V₁ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hperiod : Periodic P τ)
    (hVperiod : Periodic V₁ τ) (hV : Differentiable ℝ V₁)
    (heq : ∀ t, HasDerivAt (deriv V₁) (-((p : ℝ) * P t ^ (p - 1) * V₁ t)) t)
    (horth : (∫ t in 0..τ, V₁ t * v t) = 0) : V₁ = 0 := by
  obtain ⟨c, hc⟩ := oscillator_periodic_linearized_eq_smul hp hodd hP hv h₀
    hperiod hτ.ne' (fun t => (hV t).hasDerivAt) heq hVperiod
  simp_rw [hc, mul_assoc, ← pow_two, intervalIntegral.integral_const_mul] at horth
  have hc₀ := (mul_eq_zero.mp horth).resolve_right
    (oscillator_neutral_mass_pos hodd hP hv h₀ hperiod hτ).ne'
  exact funext fun t => by rw [hc t, hc₀, zero_mul, Pi.zero_apply]

/-- The fast-angle primitive in graph time equals the reciprocal ratio used in the
trial series when the decay parameter is nonzero. -/
theorem acoustic_fast_phase_eq_inv_scale {h δ : ℝ} (hδ : δ ≠ 0) (a : ℝ) :
    acousticFastPhase h δ a = 1 / (δ * acousticScale h δ a) := by
  rw [acousticFastPhase, ite_eq_right hδ, acousticScale, neg_mul, Real.exp_neg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
  ring

/-- The trial profile evaluated in graph variables, with order-one coefficient
V₁ and higher coefficients from order two through N. -/
@[expose] noncomputable def truncatedGraphSeries {E : Type*} (h δ : ℝ) (N : ℕ)
    (P θ : ℝ → ℝ) (V₁ : (ℝ × E) → ℝ → ℝ)
    (W : ℕ → (ℝ × E) → ℝ → ℝ) (z : ℝ × E) : ℝ :=
  P (θ z.1) + acousticScale h δ z.1 * V₁ z (θ z.1) +
    ∑ i ∈ Finset.Icc 2 N, acousticScale h δ z.1 ^ i * W i z (θ z.1)

/-- A finite sum with vanishing first coefficient on the axis differs from its
leading oscillation by at most the sum of coefficient bounds times the squared scale. -/
theorem abs_truncated_graph_series_sub_le {E : Type*} [Zero E]
    {h δ a : ℝ} {N : ℕ} {P θ : ℝ → ℝ} {V₁ : (ℝ × E) → ℝ → ℝ}
    {W : ℕ → (ℝ × E) → ℝ → ℝ} {M : ℕ → ℝ}
    (hH₀ : 0 ≤ acousticScale h δ a) (hH₁ : acousticScale h δ a ≤ 1)
    (hfirst : V₁ (a, 0) (θ a) = 0)
    (hW : ∀ i ∈ Finset.Icc 2 N, |W i (a, 0) (θ a)| ≤ M i) :
    |truncatedGraphSeries h δ N P θ V₁ W (a, 0) - P (θ a)| ≤
      (∑ i ∈ Finset.Icc 2 N, M i) * acousticScale h δ a ^ 2 := by
  simp only [truncatedGraphSeries, hfirst, mul_zero, add_zero, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hH₀ _), mul_comm (M i)]
  exact mul_le_mul
    (pow_le_pow_of_le_one hH₀ hH₁ (Finset.mem_Icc.mp hi).1)
    (hW i hi) (abs_nonneg _) (pow_nonneg hH₀ _)

private theorem acoustic_scale_le_one_on_tail {h δ a₀ a : ℝ}
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hscale : acousticScale h δ a₀ ≤ 1) (ha : a₀ < a) :
    acousticScale h δ a ≤ 1 := by
  apply le_trans _ hscale
  unfold acousticScale
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.le (neg_nonpos.mpr hδ))) hh

/-- The axis hypothesis for the trial series at the exact reciprocal fast angle,
with uniform coefficient bounds on the graph tail. -/
theorem abs_truncated_graph_series_axis_le {E : Type*} [Zero E]
    {h δ a₀ : ℝ} {N : ℕ} {P : ℝ → ℝ} {V₁ : (ℝ × E) → ℝ → ℝ}
    {W : ℕ → (ℝ × E) → ℝ → ℝ} {M : ℕ → ℝ}
    (hh : 0 ≤ h) (hδ : 0 < δ) (hscale : acousticScale h δ a₀ ≤ 1)
    (hfirst : ∀ a > a₀, ∀ t, V₁ (a, 0) t = 0)
    (hW : ∀ i ∈ Finset.Icc 2 N, ∀ a > a₀, ∀ t, |W i (a, 0) t| ≤ M i) :
    ∀ a > a₀,
      |truncatedGraphSeries h δ N P (acousticFastPhase h δ) V₁ W (a, 0) -
        P (1 / (δ * acousticScale h δ a))| ≤
      (∑ i ∈ Finset.Icc 2 N, M i) * acousticScale h δ a ^ 2 := by
  intro a ha
  rw [← acoustic_fast_phase_eq_inv_scale hδ.ne']
  exact abs_truncated_graph_series_sub_le (mul_nonneg hh (Real.exp_pos _).le)
    (acoustic_scale_le_one_on_tail hh hδ.le hscale ha)
    (hfirst a ha _) (fun i hi => hW i hi a ha _)

/-- Continuity on the compact slow parameter space and periodicity in the fast
angle give a uniform bound on the coefficient. -/
theorem exists_abs_le_of_compact_periodic {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {F : K × ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hF : Continuous F)
    (hperiod : ∀ x, Periodic (fun t => F (x, t)) τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t, |F (x, t)| ≤ M := by
  have hcompact : IsCompact (univ ×ˢ Icc (0 : ℝ) τ : Set (K × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hcompact.image hF).isBounded.exists_norm_le
  refine ⟨max 0 M, le_max_left _ _, fun x t => ?_⟩
  have ht : F (x, t) ∈ (fun s => F (x, s)) '' Icc (0 : ℝ) τ := by
    rw [show (fun s => F (x, s)) '' Icc (0 : ℝ) τ = range (fun s => F (x, s)) by
      simpa only [zero_add] using (hperiod x).image_Icc hτ 0]
    exact mem_range_self t
  obtain ⟨s, hs, heq⟩ := ht
  have hbound := hM (F (x, t)) ⟨(x, s), ⟨mem_univ _, hs⟩, heq⟩
  exact (Real.norm_eq_abs _ ▸ hbound).trans (le_max_right _ _)

/-- Coefficients on a compact slow parameter space, such as the slow torus,
give the axis hypothesis at the exact reciprocal angle. The order-one term is
set to zero as in the trial construction. -/
theorem exists_abs_truncated_graph_series_axis_le_of_compact
    {E K : Type*} [Zero E] [TopologicalSpace K] [CompactSpace K]
    {h δ a₀ τ : ℝ} (hh : 0 ≤ h) (hδ : 0 < δ) (hscale : acousticScale h δ a₀ ≤ 1)
    (hτ : 0 < τ) (N : ℕ) (P : ℝ → ℝ) (slow : ℝ × E → K)
    (W : ℕ → K × E × ℝ → ℝ)
    (hW : ∀ i, Continuous (fun u : K × ℝ => W i (u.1, 0, u.2)))
    (hperiod : ∀ i x, Periodic (fun t => W i (x, 0, t)) τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a > a₀,
      |truncatedGraphSeries h δ N P (acousticFastPhase h δ) 0
        (fun i z t => W i (slow z, z.2, t)) (a, 0) -
        P (1 / (δ * acousticScale h δ a))| ≤ C * acousticScale h δ a ^ 2 := by
  classical
  choose M hM hbound using fun i => exists_abs_le_of_compact_periodic hτ (hW i) (hperiod i)
  refine ⟨∑ i ∈ Finset.Icc 2 N, M i, Finset.sum_nonneg (fun i _ => hM i), ?_⟩
  exact abs_truncated_graph_series_axis_le hh hδ hscale (fun _ _ _ => rfl)
    (fun i _ a _ t => hbound i (slow (a, 0)) t)

/-- The mean value bound for a periodic continuously differentiable oscillator,
with a constant valid on the entire real line. -/
theorem exists_abs_sub_le_of_periodic_contDiff {P : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hP : ContDiff ℝ 1 P) (hperiod : Periodic P τ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t, |P s - P t| ≤ L * |s - t| := by
  have hdiff : Differentiable ℝ P := hP.differentiable one_ne_zero
  have hper := periodic_of_hasDerivAt (fun t => (hdiff t).hasDerivAt) hperiod
  obtain ⟨L, hL⟩ := (hper.isBounded_of_continuous hτ.ne'
    hP.continuous_deriv_one).exists_norm_le
  refine ⟨max 0 L, le_max_left _ _, fun s t => ?_⟩
  have hbound (x : ℝ) : ‖deriv P x‖ ≤ max 0 L :=
    (hL _ (mem_range_self x)).trans (le_max_right _ _)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hdiff x) (fun x _ => hbound x) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ t) (mem_univ s)

/-- A quadratic additive perturbation of the reciprocal phase ratio preserves
the quadratic axis bound, with cost controlled by the periodic derivative of P. -/
theorem exists_abs_truncated_graph_series_axis_le_of_phase_error {E : Type*} [Zero E]
    {h δ a₀ τ D : ℝ} {N : ℕ} {P θ : ℝ → ℝ} {V₁ : (ℝ × E) → ℝ → ℝ}
    {W : ℕ → (ℝ × E) → ℝ → ℝ} {M : ℕ → ℝ}
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hscale : acousticScale h δ a₀ ≤ 1)
    (hτ : 0 < τ) (hP : ContDiff ℝ 1 P) (hperiod : Periodic P τ)
    (hD : 0 ≤ D) (hM : ∀ i ∈ Finset.Icc 2 N, 0 ≤ M i)
    (hfirst : ∀ a > a₀, V₁ (a, 0) (θ a) = 0)
    (hW : ∀ i ∈ Finset.Icc 2 N, ∀ a > a₀, |W i (a, 0) (θ a)| ≤ M i)
    (hθ : ∀ a > a₀, |θ a - 1 / (δ * acousticScale h δ a)| ≤
      D * acousticScale h δ a ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a > a₀,
      |truncatedGraphSeries h δ N P θ V₁ W (a, 0) -
        P (1 / (δ * acousticScale h δ a))| ≤ C * acousticScale h δ a ^ 2 := by
  obtain ⟨L, hL, hLip⟩ := exists_abs_sub_le_of_periodic_contDiff hτ hP hperiod
  refine ⟨(∑ i ∈ Finset.Icc 2 N, M i) + L * D,
    add_nonneg (Finset.sum_nonneg hM) (mul_nonneg hL hD), fun a ha => ?_⟩
  have hseries := abs_truncated_graph_series_sub_le (P := P) (mul_nonneg hh (Real.exp_pos _).le)
    (acoustic_scale_le_one_on_tail hh hδ hscale ha) (hfirst a ha)
    (fun i hi => hW i hi a ha)
  have hphase := (hLip (θ a) (1 / (δ * acousticScale h δ a))).trans
    (mul_le_mul_of_nonneg_left (hθ a ha) hL)
  exact (abs_sub_le _ (P (θ a)) _).trans <| by
    rw [add_mul, mul_assoc L D]
    exact add_le_add hseries hphase

/-- A multiplicative perturbation of the reciprocal phase incurs one inverse
power of the scale. A cubic error in the multiplier gives a quadratic angle error. -/
theorem abs_reciprocal_phase_sub_le_of_multiplier_error {δ H r D : ℝ}
    (hδ : 0 < δ) (hH : 0 < H) (hr : |r - 1| ≤ D * H ^ 3) :
    |r / (δ * H) - 1 / (δ * H)| ≤ (D / δ) * H ^ 2 := by
  have hden := mul_pos hδ hH
  rw [← sub_div, abs_div, abs_of_pos hden]
  calc
    |r - 1| / (δ * H) ≤ (D * H ^ 3) / (δ * H) :=
      div_le_div_of_nonneg_right hr hden.le
    _ = (D / δ) * H ^ 2 := by
      rw [pow_succ, ← mul_assoc, mul_div_mul_right _ _ hH.ne', mul_comm D, mul_div_assoc]
      exact mul_comm _ _

end NLW

end
