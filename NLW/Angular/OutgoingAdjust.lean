module

public import NLW.Angular.OutgoingTrace
public import NLW.Angular.OutgoingRootBounds
public import NLW.Angular.OutgoingPrimitive
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import NLW.Angular.MovingTilt
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Free outgoing trace corrections

The free trace uses only nonzero angular modes. The order-three potential correction fixes the
potential trace and its radial derivative has order two. A second order-three potential coefficient
can therefore cancel a normalized velocity defect, whereas the order-four potential correction in
the proof of Lemma 4.5 fixes the smaller potential defect at the matching graph.
-/

public section

open Set
open scoped Interval ContDiff ComplexConjugate

namespace NLW

/-- Nonzero angular Fourier labels of the free outgoing trace. -/
abbrev OutgoingLabel := {m : ℤ × ℤ // m ≠ 0}

/-- Radial root for the actual temporal and planar frequencies of a free trace mode. -/
@[expose] noncomputable def outgoingTraceRoot (P Λ : ℕ) (m : OutgoingLabel) (κ : ℝ) : ℝ :=
  outgoingRoot (quadValue m.val / P)
    (planarNormSq ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P)) κ

/-- The outgoing mode with unit angular Fourier coefficient at one. -/
@[expose] noncomputable def outgoingTraceMode (P Λ : ℕ) (m : OutgoingLabel)
    (ε κ : ℝ) (θ : ℝ × ℝ) : ℂ :=
  Complex.exp ((↑((m.val.1 : ℝ) * θ.1 + (m.val.2 : ℝ) * θ.2 -
    (∫ t in (1 : ℝ)..κ, outgoingTraceRoot P Λ m t) / ε) : ℂ) * Complex.I)

/-- The free wave sum for a prescribed family of angular Fourier coefficients. -/
@[expose] noncomputable def outgoingTraceSeries (P Λ : ℕ) (ε κ : ℝ)
    (θ : ℝ × ℝ) (c : OutgoingLabel → ℂ) : ℂ :=
  ∑' m, outgoingTraceMode P Λ m ε κ θ * c m

/-- The normalized multiplier for twice the radial derivative of a mode. -/
@[expose] noncomputable def outgoingTraceVelocityMultiplier (μ : ℝ) : ℂ :=
  -(2 * (μ : ℂ) * Complex.I)

/-- The normalized velocity series, before dividing by the small parameter. -/
@[expose] noncomputable def outgoingTraceVelocity (P Λ : ℕ) (ε κ : ℝ)
    (θ : ℝ × ℝ) (c : OutgoingLabel → ℂ) : ℂ :=
  outgoingTraceSeries P Λ ε κ θ
    (fun m ↦ outgoingTraceVelocityMultiplier (outgoingTraceRoot P Λ m κ) * c m)

private theorem trace_temporal_ne_zero {P : ℕ} (hP : 0 < P) (m : OutgoingLabel) :
    quadValue m.val / (P : ℝ) ≠ 0 := by
  have hzero : quadValue (0 : ℤ × ℤ) = 0 := by norm_num [quadValue]
  exact div_ne_zero (fun h ↦ m.property (quad_value_injective (h.trans hzero.symm)))
    (Nat.cast_ne_zero.mpr hP.ne')

private theorem trace_planar_sq_pos {P Λ : ℕ} (hP : 0 < P) (hΛ : 0 < Λ)
    (m : OutgoingLabel) :
    0 < planarNormSq ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P) := by
  have hp : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hl : (Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΛ.ne'
  unfold planarNormSq
  by_contra! h
  have hx : (Λ : ℝ) * m.val.1 / P = 0 := by
    nlinarith only [h, sq_nonneg ((Λ : ℝ) * m.val.2 / P)]
  have hy : (Λ : ℝ) * m.val.2 / P = 0 := by
    nlinarith only [h, sq_nonneg ((Λ : ℝ) * m.val.1 / P)]
  exact m.property (Prod.ext
    (Int.cast_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right hp)).resolve_left hl))
    (Int.cast_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right hp)).resolve_left hl)))

/-- Every free mode has a nonzero interface root at positive lattice scales. -/
theorem outgoing_trace_root_one_ne_zero {P Λ : ℕ} (hP : 0 < P) (hΛ : 0 < Λ)
    (m : OutgoingLabel) : outgoingTraceRoot P Λ m 1 ≠ 0 := by
  rw [outgoingTraceRoot, outgoing_root_one]
  exact div_ne_zero (trace_planar_sq_pos hP hΛ m).ne'
    (mul_ne_zero (by norm_num) (trace_temporal_ne_zero hP m))

private theorem continuous_trace_root (P Λ : ℕ) (m : OutgoingLabel) :
    Continuous (outgoingTraceRoot P Λ m) := by
  unfold outgoingTraceRoot
  generalize quadValue m.val / (P : ℝ) = n
  generalize planarNormSq ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P) = K
  by_cases hn : n = 0
  · subst n
    simp only [outgoingRoot, mul_zero, zero_mul, div_zero]
    exact continuous_const
  have hd : Continuous (outgoingDiscriminant n K) :=
    continuous_const.sub (((continuous_id.sub continuous_const).mul continuous_const).div_const _)
  exact continuous_const.div
    (continuous_const.mul (continuous_const.add (Real.continuous_sqrt.comp hd)))
    (fun t ↦ mul_ne_zero (mul_ne_zero (by norm_num) hn)
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne')

/-- Each outgoing trace mode has unit modulus. -/
@[simp] theorem norm_outgoing_trace_mode (P Λ : ℕ) (m : OutgoingLabel)
    (ε κ : ℝ) (θ : ℝ × ℝ) : ‖outgoingTraceMode P Λ m ε κ θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- At one the free mode is the ordinary angular character. -/
theorem outgoing_trace_mode_one (P Λ : ℕ) (m : OutgoingLabel) (ε : ℝ)
    (θ : ℝ × ℝ) :
    outgoingTraceMode P Λ m ε 1 θ =
      Complex.exp ((↑((m.val.1 : ℝ) * θ.1 + (m.val.2 : ℝ) * θ.2) : ℂ) * Complex.I) := by
  simp only [outgoingTraceMode, intervalIntegral.integral_same, zero_div, sub_zero]

/-- The radial derivative of the free mode uses the current outgoing root. -/
theorem hasDerivAt_outgoing_trace_mode (P Λ : ℕ) (m : OutgoingLabel)
    (ε κ : ℝ) (θ : ℝ × ℝ) :
    HasDerivAt (fun t ↦ outgoingTraceMode P Λ m ε t θ)
      (outgoingTraceMode P Λ m ε κ θ *
        ((↑(-(outgoingTraceRoot P Λ m κ / ε)) : ℂ) * Complex.I)) κ := by
  have hi := ((continuous_trace_root P Λ m).integral_hasStrictDerivAt 1 κ).hasDerivAt
  have h := (hi.div_const ε).const_sub ((m.val.1 : ℝ) * θ.1 + (m.val.2 : ℝ) * θ.2)
  exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt κ h).mul_const Complex.I).cexp

/-- The velocity multiplier has magnitude twice the absolute radial frequency. -/
@[simp] theorem norm_outgoing_trace_velocity_multiplier (μ : ℝ) :
    ‖outgoingTraceVelocityMultiplier μ‖ = 2 * |μ| := by
  simp [outgoingTraceVelocityMultiplier, Complex.norm_real, Real.norm_eq_abs]

/-- Outgoing roots on the left of one are bounded by their interface values. -/
theorem abs_outgoing_trace_root_le (P Λ : ℕ) (m : OutgoingLabel) {κ : ℝ} (hκ : κ ≤ 1) :
    |outgoingTraceRoot P Λ m κ| ≤ |outgoingTraceRoot P Λ m 1| :=
  abs_outgoing_root_le (by unfold planarNormSq; positivity) hκ

/-- Multiplication by the free mode reproduces the chosen nonconstant coefficients at one. -/
theorem outgoing_trace_series_one (P Λ : ℕ) (ε : ℝ) (θ : ℝ × ℝ)
    (c : OutgoingLabel → ℂ) :
    outgoingTraceSeries P Λ ε 1 θ c =
      ∑' m : OutgoingLabel,
        Complex.exp ((↑((m.val.1 : ℝ) * θ.1 + (m.val.2 : ℝ) * θ.2) : ℂ) * Complex.I) * c m := by
  simp only [outgoingTraceSeries, outgoing_trace_mode_one]

/-- Choose the interface potential correction by subtracting the coefficients already present. -/
theorem outgoing_trace_match_potential (P Λ : ℕ) (ε : ℝ) (θ : ℝ × ℝ)
    {a b : OutgoingLabel → ℂ} (ha : Summable (fun m ↦ ‖a m‖))
    (hb : Summable (fun m ↦ ‖b m‖)) :
    outgoingTraceSeries P Λ ε 1 θ b +
      outgoingTraceSeries P Λ ε 1 θ (fun m ↦ a m - b m) =
      outgoingTraceSeries P Λ ε 1 θ a := by
  have hs (c : OutgoingLabel → ℂ) (hc : Summable (fun m ↦ ‖c m‖)) :
      Summable (fun m ↦ outgoingTraceMode P Λ m ε 1 θ * c m) :=
    Summable.of_norm_bounded hc (fun m ↦ by simp)
  unfold outgoingTraceSeries
  simp_rw [mul_sub]
  rw [(hs _ ha).tsum_sub (hs _ hb), add_sub_cancel]

/-- The free coefficient that reproduces a prescribed normalized velocity at one. -/
@[expose] noncomputable def outgoingVelocityCorrection (P Λ : ℕ)
    (v : OutgoingLabel → ℂ) (m : OutgoingLabel) : ℂ :=
  (outgoingTraceVelocityMultiplier (outgoingTraceRoot P Λ m 1))⁻¹ * v m

/-- The velocity coefficient cancels the normalized velocity discrepancy exactly. -/
theorem outgoing_velocity_correction_exact {P Λ : ℕ} (hP : 0 < P) (hΛ : 0 < Λ)
    (v : OutgoingLabel → ℂ) (m : OutgoingLabel) :
    outgoingTraceVelocityMultiplier (outgoingTraceRoot P Λ m 1) *
      outgoingVelocityCorrection P Λ v m = v m := by
  have hn := outgoing_trace_root_one_ne_zero hP hΛ m
  have hz : outgoingTraceVelocityMultiplier (outgoingTraceRoot P Λ m 1) ≠ 0 := by
    unfold outgoingTraceVelocityMultiplier
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr hn)) Complex.I_ne_zero)
  rw [outgoingVelocityCorrection, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- The exact coefficient cost of correcting velocity is the inverse radial frequency over two. -/
theorem norm_outgoing_velocity_correction (P Λ : ℕ) (v : OutgoingLabel → ℂ)
    (m : OutgoingLabel) :
    ‖outgoingVelocityCorrection P Λ v m‖ = ‖v m‖ / (2 * |outgoingTraceRoot P Λ m 1|) := by
  rw [outgoingVelocityCorrection, norm_mul, norm_inv, norm_outgoing_trace_velocity_multiplier,
    div_eq_mul_inv, mul_comm]

/-- The corrected normalized velocity series agrees at one, mode by mode and hence as a sum. -/
theorem outgoing_trace_match_velocity {P Λ : ℕ} (hP : 0 < P) (hΛ : 0 < Λ)
    (v : OutgoingLabel → ℂ) (ε : ℝ) (θ : ℝ × ℝ) :
    outgoingTraceVelocity P Λ ε 1 θ (outgoingVelocityCorrection P Λ v) =
      outgoingTraceSeries P Λ ε 1 θ v := by
  simp only [outgoingTraceVelocity, outgoing_velocity_correction_exact hP hΛ]


private theorem abs_outgoing_trace_root_le_twice (P Λ : ℕ) (m : OutgoingLabel) (κ : ℝ) :
    |outgoingTraceRoot P Λ m κ| ≤ 2 * |outgoingTraceRoot P Λ m 1| := by
  unfold outgoingTraceRoot
  generalize quadValue m.val / (P : ℝ) = n
  generalize planarNormSq ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P) = K
  rw [outgoing_root_one, outgoingRoot]
  simp only [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _))]
  rw [div_mul_eq_div_div, show 2 * (|K| / (4 * |n|)) = |K| / (2 * |n|) by
    simp only [div_eq_mul_inv, mul_inv]; ring]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _))

private theorem norm_outgoing_trace_mode_deriv (P Λ : ℕ) (m : OutgoingLabel)
    (ε κ : ℝ) (θ : ℝ × ℝ) :
    ‖deriv (fun t ↦ outgoingTraceMode P Λ m ε t θ) κ‖ =
      |outgoingTraceRoot P Λ m κ| / |ε| := by
  rw [(hasDerivAt_outgoing_trace_mode P Λ m ε κ θ).deriv]
  simp [Complex.norm_real, Real.norm_eq_abs]

private theorem norm_tsum_le_of_bound {f : OutgoingLabel → ℂ} {M : OutgoingLabel → ℝ}
    (hM : Summable M) (hf : ∀ m, ‖f m‖ ≤ M m) :
    ‖∑' m, f m‖ ≤ ∑' m, M m := by
  have hs := hM.of_nonneg_of_le (fun m ↦ norm_nonneg (f m)) hf
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hf hM)

/-- A summable root-weighted coefficient bound legitimizes termwise radial differentiation,
including at the interface. Twice the derivative is the normalized velocity divided by `ε`. -/
theorem hasDerivAt_outgoing_trace_series (P Λ : ℕ) (ε κ : ℝ) (θ : ℝ × ℝ)
    {c : OutgoingLabel → ℂ} (h₀ : Summable (fun m ↦ ‖c m‖))
    (h₁ : Summable (fun m ↦ |outgoingTraceRoot P Λ m 1| * ‖c m‖)) :
    HasDerivAt (fun t ↦ outgoingTraceSeries P Λ ε t θ c)
      ((2 * (ε : ℂ))⁻¹ * outgoingTraceVelocity P Λ ε κ θ c) κ := by
  let d (m : OutgoingLabel) (t : ℝ) :=
    outgoingTraceMode P Λ m ε t θ *
      ((↑(-(outgoingTraceRoot P Λ m t / ε)) : ℂ) * Complex.I) * c m
  have hd (m : OutgoingLabel) (t : ℝ) :
      HasDerivAt (fun u ↦ outgoingTraceMode P Λ m ε u θ * c m) (d m t) t :=
    (hasDerivAt_outgoing_trace_mode P Λ m ε t θ).mul_const (c m)
  have hbound (m : OutgoingLabel) (t : ℝ) :
      ‖d m t‖ ≤ (2 / |ε|) * (|outgoingTraceRoot P Λ m 1| * ‖c m‖) := by
    rw [← (hd m t).deriv,
      (hasDerivAt_outgoing_trace_mode P Λ m ε t θ).mul_const (c m) |>.deriv]
    change ‖(outgoingTraceMode P Λ m ε t θ *
      (↑(-(outgoingTraceRoot P Λ m t / ε)) * Complex.I)) * c m‖ ≤ _
    rw [← (hasDerivAt_outgoing_trace_mode P Λ m ε t θ).deriv, norm_mul,
      norm_outgoing_trace_mode_deriv]
    calc
      _ ≤ (2 * |outgoingTraceRoot P Λ m 1| / |ε|) * ‖c m‖ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (abs_outgoing_trace_root_le_twice P Λ m t) (abs_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have hbase : Summable (fun m ↦ outgoingTraceMode P Λ m ε 1 θ * c m) :=
    Summable.of_norm_bounded h₀ (fun m ↦ by simp)
  refine (hasDerivAt_tsum (h₁.mul_left (2 / |ε|)) hd hbound hbase κ).congr_deriv ?_
  rw [outgoingTraceVelocity, outgoingTraceSeries, ← tsum_mul_left]
  apply tsum_congr
  intro m
  simp only [d, outgoingTraceVelocityMultiplier, Complex.ofReal_neg, Complex.ofReal_div]
  by_cases he : ε = 0
  · simp [he]
  · field_simp [Complex.ofReal_ne_zero.mpr he]

/-- Pointwise amplitude bound for the free correction from its absolute coefficient sum. -/
theorem norm_outgoing_trace_series_le (P Λ : ℕ) (ε κ : ℝ) (θ : ℝ × ℝ)
    {c : OutgoingLabel → ℂ} {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hc : ∀ m, ‖c m‖ ≤ M m) :
    ‖outgoingTraceSeries P Λ ε κ θ c‖ ≤ ∑' m, M m :=
  norm_tsum_le_of_bound hM (fun m ↦ by simpa using hc m)

/-- Pointwise velocity bound on the outgoing side from the root-weighted coefficient sum. -/
theorem norm_outgoing_trace_velocity_le (P Λ : ℕ) (ε : ℝ) {κ : ℝ} (hκ : κ ≤ 1)
    (θ : ℝ × ℝ) {c : OutgoingLabel → ℂ} {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hc : ∀ m, 2 * |outgoingTraceRoot P Λ m 1| * ‖c m‖ ≤ M m) :
    ‖outgoingTraceVelocity P Λ ε κ θ c‖ ≤ ∑' m, M m := by
  apply norm_tsum_le_of_bound hM
  intro m
  simp only [norm_mul, norm_outgoing_trace_mode, one_mul, norm_outgoing_trace_velocity_multiplier]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_outgoing_trace_root_le P Λ m hκ) zero_le_two)
    (norm_nonneg _)).trans (hc m)

private theorem iteratedDeriv_trace_sum (a : OutgoingLabel → ℂ)
    {c : OutgoingLabel → ℝ → ℂ} (hc : ∀ m, ContDiff ℝ ∞ (c m))
    {M : ℕ → OutgoingLabel → ℝ} (hM : ∀ j, Summable (M j))
    (hb : ∀ j m y, ‖a m * iteratedDeriv j (c m) y‖ ≤ M j m)
    (j : ℕ) (y : ℝ) :
    iteratedDeriv j (fun u ↦ ∑' m, a m * c m u) y =
      ∑' m, a m * iteratedDeriv j (c m) y := by
  induction j generalizing y with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd (m : OutgoingLabel) (u : ℝ) :
        HasDerivAt (fun z ↦ a m * iteratedDeriv j (c m) z)
          (a m * iteratedDeriv (j + 1) (c m) u) u := by
      rw [iteratedDeriv_succ]
      exact (((hc m).differentiable_iteratedDeriv j (by simp)) u).hasDerivAt.const_mul (a m)
    exact (hasDerivAt_tsum (hM (j + 1)) hd (hb (j + 1))
      (Summable.of_norm_bounded (hM j) (fun m ↦ hb j m 0)) y).deriv

/-- All slow derivatives along a curve in the envelope variables pass through the potential
sum at fixed radius and angles, with the same coefficient majorants. -/
theorem norm_iteratedDeriv_outgoing_trace_series_le (P Λ : ℕ) (ε κ : ℝ) (θ : ℝ × ℝ)
    {c : OutgoingLabel → ℝ → ℂ} (hc : ∀ m, ContDiff ℝ ∞ (c m))
    {M : ℕ → OutgoingLabel → ℝ} (hM : ∀ j, Summable (M j))
    (hb : ∀ j m y, ‖iteratedDeriv j (c m) y‖ ≤ M j m) (j : ℕ) (y : ℝ) :
    ‖iteratedDeriv j (fun u ↦ outgoingTraceSeries P Λ ε κ θ (fun m ↦ c m u)) y‖
      ≤ ∑' m, M j m := by
  simp only [outgoingTraceSeries]
  rw [iteratedDeriv_trace_sum _ hc hM (fun j m y ↦ by simpa using hb j m y)]
  exact norm_outgoing_trace_series_le P Λ ε κ θ (hM j) (fun m ↦ hb j m y)

/-- All slow derivatives along a curve in the envelope variables pass through the velocity
sum at fixed radius and angles, with a single interface root weight. -/
theorem norm_iteratedDeriv_outgoing_trace_velocity_le (P Λ : ℕ) (ε : ℝ)
    {κ : ℝ} (hκ : κ ≤ 1) (θ : ℝ × ℝ)
    {c : OutgoingLabel → ℝ → ℂ} (hc : ∀ m, ContDiff ℝ ∞ (c m))
    {M : ℕ → OutgoingLabel → ℝ} (hM : ∀ j, Summable (M j))
    (hb : ∀ j m y, 2 * |outgoingTraceRoot P Λ m 1| * ‖iteratedDeriv j (c m) y‖ ≤ M j m)
    (j : ℕ) (y : ℝ) :
    ‖iteratedDeriv j (fun u ↦ outgoingTraceVelocity P Λ ε κ θ (fun m ↦ c m u)) y‖
      ≤ ∑' m, M j m := by
  let a (m : OutgoingLabel) := outgoingTraceMode P Λ m ε κ θ *
    outgoingTraceVelocityMultiplier (outgoingTraceRoot P Λ m κ)
  have h (j m y) : ‖a m * iteratedDeriv j (c m) y‖ ≤ M j m := by
    simp only [a, norm_mul, norm_outgoing_trace_mode, one_mul, norm_outgoing_trace_velocity_multiplier]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_outgoing_trace_root_le P Λ m hκ) zero_le_two)
      (norm_nonneg _)).trans (hb j m y)
  simp only [outgoingTraceVelocity, outgoingTraceSeries, ← mul_assoc]
  rw [iteratedDeriv_trace_sum a hc hM h]
  exact norm_tsum_le_of_bound (hM j) (fun m ↦ h j m y)

/-- Mode transport over the matching segment loses at most one radial frequency and
one inverse power of the small parameter. -/
theorem norm_outgoing_trace_mode_sub_one_le (P Λ : ℕ) (m : OutgoingLabel)
    (ε : ℝ) {κ : ℝ} (hκ : κ ≤ 1) (θ : ℝ × ℝ) :
    ‖outgoingTraceMode P Λ m ε κ θ - outgoingTraceMode P Λ m ε 1 θ‖ ≤
      (|outgoingTraceRoot P Λ m 1| / |ε|) * (1 - κ) := by
  have h := (convex_Icc κ 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDerivAt_outgoing_trace_mode P Λ m ε t θ).differentiableAt)
    (fun t (ht : t ∈ Icc κ 1) ↦ by
      rw [norm_outgoing_trace_mode_deriv]
      exact div_le_div_of_nonneg_right (abs_outgoing_trace_root_le P Λ m ht.2) (abs_nonneg _))
    (right_mem_Icc.mpr hκ) (left_mem_Icc.mpr hκ)
  simpa only [Real.norm_eq_abs, abs_sub_comm κ, abs_of_nonneg (sub_nonneg.mpr hκ)] using h

/-- Exact root displacement from the transition value, by subtracting the two
dispersion relations. -/
theorem outgoing_trace_root_one_sub {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (m : OutgoingLabel) {κ : ℝ} (hκ : κ ≤ 1) :
    outgoingTraceRoot P Λ m 1 - outgoingTraceRoot P Λ m κ =
      (1 - κ) * outgoingTraceRoot P Λ m κ ^ 2 / (quadValue m.val / P) := by
  unfold outgoingTraceRoot
  rw [outgoing_root_one]
  let n := quadValue m.val / (P : ℝ)
  let K := planarNormSq ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P)
  have hn : n ≠ 0 := trace_temporal_ne_zero hP m
  have hK : 0 ≤ K := by unfold K planarNormSq; positivity
  have hd := outgoing_root_quadratic hn ((zero_le_one : (0 : ℝ) ≤ 1).trans
    (one_le_outgoing_discriminant hK hκ))
  change K / (4 * n) - outgoingRoot n K κ = (1 - κ) * outgoingRoot n K κ ^ 2 / n
  apply (eq_div_iff hn).mpr
  have hcancel : K / (4 * n) * n = K / 4 := by field_simp
  rw [sub_mul, hcancel]
  linarith only [hd]

/-- Lipschitz bound on the outgoing root over the matching segment. -/
theorem abs_outgoing_trace_root_sub_one_le {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (m : OutgoingLabel) {κ : ℝ} (hκ : κ ≤ 1) :
    |outgoingTraceRoot P Λ m κ - outgoingTraceRoot P Λ m 1| ≤
      (1 - κ) * (|outgoingTraceRoot P Λ m 1| ^ 2 / |quadValue m.val / (P : ℝ)|) := by
  rw [abs_sub_comm, outgoing_trace_root_one_sub hP Λ m hκ, abs_div, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hκ), abs_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_outgoing_trace_root_le P Λ m hκ) 2) (abs_nonneg _))
    (sub_nonneg.mpr hκ)

private theorem norm_sub_tsum_le_of_bound {f g : OutgoingLabel → ℂ}
    (hf : Summable f) (hg : Summable g) {M : OutgoingLabel → ℝ}
    (hM : Summable M) (hb : ∀ m, ‖f m - g m‖ ≤ M m) :
    ‖(∑' m, f m) - ∑' m, g m‖ ≤ ∑' m, M m := by
  rw [← hf.tsum_sub hg]
  exact norm_tsum_le_of_bound hM hb

/-- The trace displacement bound for a summable family of coefficients. -/
theorem norm_outgoing_trace_series_sub_one_le (P Λ : ℕ) (ε : ℝ) {κ : ℝ} (hκ : κ ≤ 1)
    (θ : ℝ × ℝ) {c : OutgoingLabel → ℂ}
    (hc : Summable (fun m ↦ ‖c m‖))
    {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hb : ∀ m, |outgoingTraceRoot P Λ m 1| * ‖c m‖ ≤ M m) :
    ‖outgoingTraceSeries P Λ ε κ θ c - outgoingTraceSeries P Λ ε 1 θ c‖ ≤
      ((1 - κ) / |ε|) * ∑' m, M m := by
  rw [← tsum_mul_left]
  apply norm_sub_tsum_le_of_bound
    (Summable.of_norm_bounded hc (fun m ↦ by simp))
    (Summable.of_norm_bounded hc (fun m ↦ by simp))
    (hM.mul_left _)
  intro m
  rw [← sub_mul, norm_mul]
  calc
    _ ≤ (|outgoingTraceRoot P Λ m 1| / |ε| * (1 - κ)) * ‖c m‖ :=
      mul_le_mul_of_nonneg_right (norm_outgoing_trace_mode_sub_one_le P Λ m ε hκ θ) (norm_nonneg _)
    _ = ((1 - κ) / |ε|) * (|outgoingTraceRoot P Λ m 1| * ‖c m‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb m) (by positivity)

/-- Dividing the prescribed velocity coefficients by the interface multiplier also gives
an explicit summable bound for its potential whenever the inverse-root moment is finite. -/
theorem norm_outgoing_velocity_correction_potential_le (P Λ : ℕ) (ε κ : ℝ) (θ : ℝ × ℝ)
    (v : OutgoingLabel → ℂ)
    (hv : Summable (fun m ↦ ‖v m‖ / (2 * |outgoingTraceRoot P Λ m 1|))) :
    ‖outgoingTraceSeries P Λ ε κ θ (outgoingVelocityCorrection P Λ v)‖ ≤
      ∑' m, ‖v m‖ / (2 * |outgoingTraceRoot P Λ m 1|) :=
  norm_outgoing_trace_series_le P Λ ε κ θ hv
    (fun m ↦ (norm_outgoing_velocity_correction P Λ v m).le)

/-- The prescribed velocity, propagated to a nearby graph, differs from the interface
velocity only by the change of phase and the change of the outgoing root. -/
theorem norm_outgoing_trace_velocity_correction_sub_one_le {P Λ : ℕ}
    (hP : 0 < P) (hΛ : 0 < Λ) (ε : ℝ) {κ : ℝ} (hκ : κ ≤ 1) (θ : ℝ × ℝ)
    {v : OutgoingLabel → ℂ} (hv : Summable (fun m ↦ ‖v m‖))
    {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hb : ∀ m, (|outgoingTraceRoot P Λ m 1| / |ε| +
      |outgoingTraceRoot P Λ m 1| / |quadValue m.val / (P : ℝ)|) * ‖v m‖ ≤ M m) :
    ‖outgoingTraceVelocity P Λ ε κ θ (outgoingVelocityCorrection P Λ v) -
      outgoingTraceSeries P Λ ε 1 θ v‖ ≤ (1 - κ) * ∑' m, M m := by
  let μ (m : OutgoingLabel) (t : ℝ) := outgoingTraceRoot P Λ m t
  let C (m : OutgoingLabel) (t : ℝ) := outgoingTraceMode P Λ m ε t θ
  have hc (m : OutgoingLabel) : 0 < |μ m 1| :=
    abs_pos.mpr (outgoing_trace_root_one_ne_zero hP hΛ m)
  have hr (m : OutgoingLabel) :
      outgoingTraceVelocityMultiplier (μ m κ) * outgoingVelocityCorrection P Λ v m =
        (↑(μ m κ / μ m 1) : ℂ) * v m := by
    simp only [outgoingVelocityCorrection, outgoingTraceVelocityMultiplier, μ, Complex.ofReal_div]
    have hn := Complex.ofReal_ne_zero.mpr (outgoing_trace_root_one_ne_zero hP hΛ m)
    field_simp [hn, Complex.I_ne_zero]
  have hrnorm (m : OutgoingLabel) : ‖(↑(μ m κ / μ m 1) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, div_le_one (hc m)]
    exact abs_outgoing_trace_root_le P Λ m hκ
  have hdiff (m : OutgoingLabel) :
      ‖(↑(μ m κ / μ m 1) : ℂ) - 1‖ ≤
        (1 - κ) * (|μ m 1| / |quadValue m.val / (P : ℝ)|) := by
    have hn : μ m 1 ≠ 0 := abs_pos.mp (hc m)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      div_sub_one hn, abs_div, div_le_iff₀ (hc m)]
    convert abs_outgoing_trace_root_sub_one_le hP Λ m hκ using 1
    dsimp only [μ]
    ring
  unfold outgoingTraceVelocity outgoingTraceSeries
  simp_rw [show ∀ m, outgoingTraceVelocityMultiplier (outgoingTraceRoot P Λ m κ) *
        outgoingVelocityCorrection P Λ v m = (↑(μ m κ / μ m 1) : ℂ) * v m from hr]
  rw [← tsum_mul_left]
  apply norm_sub_tsum_le_of_bound
    (Summable.of_norm_bounded hv (fun m ↦ by
      simp only [norm_mul, norm_outgoing_trace_mode, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hrnorm m)))
    (Summable.of_norm_bounded hv (fun m ↦ by simp))
    (hM.mul_left _)
  intro m
  change ‖C m κ * ((↑(μ m κ / μ m 1) : ℂ) * v m) - C m 1 * v m‖ ≤ _
  have heq : C m κ * ((↑(μ m κ / μ m 1) : ℂ) * v m) - C m 1 * v m =
      ((C m κ - C m 1) + C m κ * ((↑(μ m κ / μ m 1) : ℂ) - 1)) * v m := by ring
  rw [heq, norm_mul]
  calc
    _ ≤ (‖C m κ - C m 1‖ + ‖C m κ * ((↑(μ m κ / μ m 1) : ℂ) - 1)‖) * ‖v m‖ :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ((|μ m 1| / |ε|) * (1 - κ) +
        (1 - κ) * (|μ m 1| / |quadValue m.val / (P : ℝ)|)) * ‖v m‖ := by
      rw [norm_mul, show ‖C m κ‖ = 1 from norm_outgoing_trace_mode .., one_mul]
      exact mul_le_mul_of_nonneg_right
        (add_le_add (norm_outgoing_trace_mode_sub_one_le P Λ m ε hκ θ) (hdiff m)) (norm_nonneg _)
    _ = (1 - κ) * ((|μ m 1| / |ε| + |μ m 1| / |quadValue m.val / (P : ℝ)|) * ‖v m‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb m) (sub_nonneg.mpr hκ)

/-- The leading outgoing potential trace is the normalized primitive of the incoming
incident cosine, with the same radial frequency. -/
theorem outgoing_incident_primitive_trace (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε : ℝ) (i : AngularIndex N) (y θ : ℝ × ℝ) :
    outgoingIncidentPrimitive (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) (1, y, outgoingAngularPhase N Λ ε i 1 θ) =
      anglePrimitive (2 * Real.pi) (angularRadial N Λ i)
        (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ incidentAmplitude N Λ lam p.2.1 * Real.cos p.2.2)
        (1, y, angularPhase (angularLabel N i) (angularOffset N i) θ) := by
  have hr : outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) 1 =
      angularRadial N Λ i := outgoingAngularRoot_one N Λ i
  simp only [outgoingIncidentPrimitive, outgoingAngularPhase_one, hr, anglePrimitive,
    outgoingIncidentWave_one]

/-- With a common leading trace and mean, the first potential adjustment uses the
incoming order-three coefficients minus the particular outgoing coefficients. -/
theorem outgoing_trace_first_adjustment (P Λ : ℕ) (ε : ℝ) (θ : ℝ × ℝ) (base : ℂ)
    {a b : OutgoingLabel → ℂ} (ha : Summable (fun m ↦ ‖a m‖))
    (hb : Summable (fun m ↦ ‖b m‖)) :
    base + (ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε 1 θ a =
      base + (ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε 1 θ b +
        (ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε 1 θ (fun m ↦ a m - b m) := by
  rw [add_assoc, ← mul_add, outgoing_trace_match_potential P Λ ε θ ha hb]

/-- Exact algebra of the transition velocity match. The four error terms are the
layer error, radial Taylor remainder, graph remainder and slope error. -/
theorem outgoing_match_velocity_eq (ε r u₀ Q c₀ B R₁ V₁ R V slope radialErr layerErr : ℝ)
    (hRadial : V = V₁ + (-1 + slope) * (B - 1) + radialErr)
    (hLayer : R = V - ε ^ 2 * u₀ + layerErr) :
    R - R₁ = (V₁ - R₁) + ε ^ 2 * (r - u₀ - Q - c₀) +
      (layerErr + radialErr - (B - 1 - ε ^ 2 * (Q + c₀ - r)) + slope * (B - 1)) := by
  rw [hLayer, hRadial]
  ring

/-- The matching graph velocity discrepancy has the expansion (4.16). Here `f` is the difference of
the inward and outgoing velocities, and `Vout` is the outgoing velocity on the graph. The Taylor
remainder follows from the second radial derivative bound on the whole matching segment.
-/
theorem abs_outgoing_match_velocity_sub_le
    {ε B r u₀ Q c₀ R Vout A S T L : ℝ} {f : ℝ → ℝ}
    (hε : 0 < ε) (hB : B ≤ 1) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hBdist : 1 - B ≤ A * ε ^ 2)
    (hgraph : |B - 1 - ε ^ 2 * (Q + c₀ - r)| ≤ T * ε ^ 3)
    (hslope : |deriv f 1 + 1| ≤ S * ε)
    (hdiff : ∀ t ∈ Icc B 1, ContDiffAt ℝ 2 f t)
    (hsecond : ∀ t ∈ Icc B 1, |deriv (deriv f) t| ≤ T / ε)
    (hlayer : |R - (Vout + f B - ε ^ 2 * u₀)| ≤ L * ε ^ 3) :
    |R - Vout - ε ^ 2 * (r - u₀ + (f 1 / ε ^ 2 - Q - c₀))| ≤
      (L + T * A ^ 2 + T + S * A) * ε ^ 3 := by
  let g (t : ℝ) := f (1 + t)
  have hshift (t : ℝ) : deriv g t = deriv f (1 + t) := deriv_comp_const_add f 1 t
  have hmem (t : ℝ) (ht : t ∈ uIcc 0 (B - 1)) : 1 + t ∈ Icc B 1 := by
    rw [uIcc_of_ge (sub_nonpos.mpr hB)] at ht
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have htaylor := abs_sub_sub_deriv_mul_le_of_abs_deriv_deriv_le
    (f := g) (r := B - 1) (M := T / ε)
    (fun t ht ↦ (hdiff _ (hmem t ht)).comp t (contDiffAt_const.add contDiffAt_id))
    (fun t ht ↦ by
      rw [show deriv g = fun t ↦ deriv f (1 + t) from funext hshift, deriv_comp_const_add]
      exact hsecond _ (hmem t ht))
  have hd : 0 ≤ 1 - B := sub_nonneg.mpr hB
  have hab : |B - 1| = 1 - B := by rw [abs_of_nonpos (sub_nonpos.mpr hB), neg_sub]
  have htaylor' : |f B - f 1 - deriv f 1 * (B - 1)| ≤ (T * A ^ 2) * ε ^ 3 := by
    simp only [g, hshift, add_zero, show 1 + (B - 1) = B by ring, hab] at htaylor
    calc
      _ ≤ (T / ε) * (1 - B) ^ 2 := htaylor
      _ ≤ (T / ε) * (A * ε ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hBdist 2) (by positivity)
      _ = _ := by field_simp
  have hprod : |(deriv f 1 + 1) * (B - 1)| ≤ (S * A) * ε ^ 3 := by
    rw [abs_mul, hab]
    calc
      _ ≤ (S * ε) * (A * ε ^ 2) := mul_le_mul hslope hBdist hd (by positivity)
      _ = _ := by ring
  have hcancel : ε ^ 2 * (f 1 / ε ^ 2) = f 1 := by
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hε.ne')]
  have heq : R - Vout - ε ^ 2 * (r - u₀ + (f 1 / ε ^ 2 - Q - c₀)) =
      ((R - (Vout + f B - ε ^ 2 * u₀)) +
        (f B - f 1 - deriv f 1 * (B - 1))) -
        (B - 1 - ε ^ 2 * (Q + c₀ - r)) + (deriv f 1 + 1) * (B - 1) := by
    rw [show ε ^ 2 * (r - u₀ + (f 1 / ε ^ 2 - Q - c₀)) =
      ε ^ 2 * (r - u₀ - Q - c₀) + ε ^ 2 * (f 1 / ε ^ 2) by ring, hcancel]
    ring
  rw [heq]
  calc
    _ ≤ (|R - (Vout + f B - ε ^ 2 * u₀)| + |f B - f 1 - deriv f 1 * (B - 1)|) +
        |B - 1 - ε ^ 2 * (Q + c₀ - r)| + |(deriv f 1 + 1) * (B - 1)| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (L * ε ^ 3 + (T * A ^ 2) * ε ^ 3) + T * ε ^ 3 + (S * A) * ε ^ 3 :=
      add_le_add (add_le_add (add_le_add hlayer htaylor') hgraph) hprod
    _ = _ := by ring

/-- A matched potential trace and a bounded velocity discrepancy on the segment
give the potential discrepancy by integration, with the factor one half. -/
theorem abs_outgoing_potential_gap_le {B V : ℝ} {f : ℝ → ℝ}
    (hB : B ≤ 1) (htrace : f 1 = 0)
    (hdiff : ∀ κ ∈ Icc B 1, DifferentiableAt ℝ f κ)
    (hvel : ∀ κ ∈ Icc B 1, |2 * deriv f κ| ≤ V) :
    |f B| ≤ V / 2 * (1 - B) := by
  have h := (convex_Icc B 1).norm_image_sub_le_of_norm_deriv_le (C := V / 2) hdiff
    (fun κ hκ ↦ by
      have hk := hvel κ hκ
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hk
      rw [Real.norm_eq_abs]
      linarith only [hk]) (right_mem_Icc.mpr hB) (left_mem_Icc.mpr hB)
  simpa only [htrace, sub_zero, Real.norm_eq_abs, abs_sub_comm B,
    abs_of_nonneg (sub_nonneg.mpr hB)] using h

/-- The velocity contribution of an order-`j+1` free potential correction is
`ε^j` times its normalized velocity series. -/
theorem two_mul_deriv_scaled_outgoing_trace_series (P Λ : ℕ) {ε : ℝ} (hε : ε ≠ 0)
    (κ : ℝ) (θ : ℝ × ℝ) (j : ℕ) {c : OutgoingLabel → ℂ}
    (h₀ : Summable (fun m ↦ ‖c m‖))
    (h₁ : Summable (fun m ↦ |outgoingTraceRoot P Λ m 1| * ‖c m‖)) :
    2 * deriv (fun t ↦ (ε : ℂ) ^ (j + 1) * outgoingTraceSeries P Λ ε t θ c) κ =
      (ε : ℂ) ^ j * outgoingTraceVelocity P Λ ε κ θ c := by
  rw [((hasDerivAt_outgoing_trace_series P Λ ε κ θ h₀ h₁).const_mul
    ((ε : ℂ) ^ (j + 1))).deriv, pow_succ]
  field_simp [Complex.ofReal_ne_zero.mpr hε]

/-- Choosing the order-four coefficients to be the normalized potential defect
at the graph leaves only the trace transport error in its nonconstant part.
The normalized velocity stays bounded by the same root-weighted majorant. -/
theorem outgoing_potential_adjustment_on_graph (P Λ : ℕ) {ε B A : ℝ}
    (hε : 0 < ε) (hB : B ≤ 1) (hdist : 1 - B ≤ A * ε ^ 2) (θ : ℝ × ℝ)
    {c : OutgoingLabel → ℂ} (hc : Summable (fun m ↦ ‖c m‖))
    {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hb : ∀ m, |outgoingTraceRoot P Λ m 1| * ‖c m‖ ≤ M m) :
    ‖(ε : ℂ) ^ 4 * (outgoingTraceSeries P Λ ε 1 θ c -
      outgoingTraceSeries P Λ ε B θ c)‖ ≤ A * (∑' m, M m) * ε ^ 5 ∧
    ‖(ε : ℂ) ^ 3 * outgoingTraceVelocity P Λ ε B θ c‖ ≤ 2 * (∑' m, M m) * ε ^ 3 := by
  have hsum : 0 ≤ ∑' m, M m := tsum_nonneg fun m ↦ (by positivity :
    0 ≤ |outgoingTraceRoot P Λ m 1| * ‖c m‖).trans (hb m)
  constructor
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, norm_sub_rev]
    calc
      _ ≤ ε ^ 4 * (((1 - B) / |ε|) * ∑' m, M m) :=
        mul_le_mul_of_nonneg_left (norm_outgoing_trace_series_sub_one_le P Λ ε hB θ hc hM hb)
          (by positivity)
      _ ≤ ε ^ 4 * ((A * ε ^ 2 / ε) * ∑' m, M m) := by
        rw [abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hdist hε.le) hsum) (by positivity)
      _ = _ := by field_simp
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    calc
      _ ≤ ε ^ 3 * (∑' m, 2 * M m) := mul_le_mul_of_nonneg_left
        (norm_outgoing_trace_velocity_le P Λ ε hB θ (hM.mul_left 2) (fun m ↦ by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hb m) zero_le_two)) (by positivity)
      _ = _ := by rw [tsum_mul_left]; ring

private theorem abs_intCast_le_sq (j : ℤ) : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by
  by_cases hj : j = 0
  · simp [hj]
  have h : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  simpa only [one_mul, ← sq, sq_abs] using
    mul_le_mul_of_nonneg_right h (abs_nonneg (j : ℝ))

/-- At fixed positive scales, the velocity-to-potential coefficient division
is bounded uniformly over all nonzero angular modes. -/
theorem norm_outgoing_velocity_correction_le {P Λ : ℕ} (hP : 0 < P) (hΛ : 0 < Λ)
    (v : OutgoingLabel → ℂ) (m : OutgoingLabel) :
    ‖outgoingVelocityCorrection P Λ v m‖ ≤ (4 * P / (Λ : ℝ) ^ 2) * ‖v m‖ := by
  let n := quadValue m.val / (P : ℝ)
  let K := planarNormSq ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P)
  let q := (m.val.1 : ℝ) ^ 2 + (m.val.2 : ℝ) ^ 2
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hl : 0 < (Λ : ℝ) := Nat.cast_pos.mpr hΛ
  have hn : n ≠ 0 := trace_temporal_ne_zero hP m
  have hK : 0 < K := trace_planar_sq_pos hP hΛ m
  have hscale : K = ((Λ : ℝ) / P) ^ 2 * q := by unfold K planarNormSq q; dsimp only; ring
  have hquad : |quadValue m.val| ≤ 2 * q := by
    have hs : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    unfold quadValue q
    calc
      _ ≤ |(m.val.1 : ℝ)| + |Real.sqrt 2 * (m.val.2 : ℝ)| := abs_add_le _ _
      _ ≤ (m.val.1 : ℝ) ^ 2 + 2 * ((m.val.2 : ℝ) ^ 2) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact add_le_add (abs_intCast_le_sq _) (mul_le_mul hs (abs_intCast_le_sq _)
          (abs_nonneg _) zero_le_two)
      _ ≤ _ := by nlinarith only [sq_nonneg (m.val.1 : ℝ)]
  rw [norm_outgoing_velocity_correction, outgoingTraceRoot, outgoing_root_one]
  change ‖v m‖ / (2 * |K / (4 * n)|) ≤ _
  rw [abs_div, abs_of_pos hK, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hnorm : ‖v m‖ / (2 * (K / (4 * |n|))) = (2 * |n| / K) * ‖v m‖ := by
    field_simp [hK.ne', (abs_pos.mpr hn).ne']
    ring
  rw [hnorm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (div_le_iff₀ hK).mpr
  rw [hscale, show (4 * (P : ℝ) / (Λ : ℝ) ^ 2) * (((Λ : ℝ) / P) ^ 2 * q) =
    2 * ((2 * q) / P) by field_simp; ring]
  have hnabs : |n| = |quadValue m.val| / (P : ℝ) := by
    dsimp only [n]
    rw [abs_div, abs_of_pos hp]
  rw [hnabs]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hquad hp.le) zero_le_two

/-- Every nonnegative weighted absolute summability bound on incoming velocity
coefficients is preserved by the explicit adjustment. -/
theorem summable_norm_outgoing_velocity_correction {P Λ : ℕ} (hP : 0 < P) (hΛ : 0 < Λ)
    {v : OutgoingLabel → ℂ} {w : OutgoingLabel → ℝ} (hw : ∀ m, 0 ≤ w m)
    (hv : Summable (fun m ↦ w m * ‖v m‖)) :
    Summable (fun m ↦ w m * ‖outgoingVelocityCorrection P Λ v m‖) := by
  apply (hv.mul_left (4 * P / (Λ : ℝ) ^ 2)).of_nonneg_of_le
    (fun m ↦ mul_nonneg (hw m) (norm_nonneg _))
  intro m
  calc
    _ ≤ w m * ((4 * P / (Λ : ℝ) ^ 2) * ‖v m‖) :=
      mul_le_mul_of_nonneg_left (norm_outgoing_velocity_correction_le hP hΛ v m) (hw m)
    _ = _ := by ring

/-- Order-two nonconstant velocity cancellation on an `O(ε²)` matching graph.
The order-three potential correction has the explicit inverse-root cost. The
velocity error is order three with the indicated two frequency moments. -/
theorem outgoing_velocity_adjustment_on_graph {P Λ : ℕ} (hP : 0 < P) (hΛ : 0 < Λ)
    {ε B A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : B ≤ 1)
    (hdist : 1 - B ≤ A * ε ^ 2) (θ : ℝ × ℝ)
    {v : OutgoingLabel → ℂ} (hv : Summable (fun m ↦ ‖v m‖))
    {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hb : ∀ m, (|outgoingTraceRoot P Λ m 1| +
      |outgoingTraceRoot P Λ m 1| / |quadValue m.val / (P : ℝ)|) * ‖v m‖ ≤ M m) :
    ‖(ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε B θ (outgoingVelocityCorrection P Λ v)‖ ≤
      ε ^ 3 * (∑' m, ‖v m‖ / (2 * |outgoingTraceRoot P Λ m 1|)) ∧
    ‖(ε : ℂ) ^ 2 * (outgoingTraceSeries P Λ ε 1 θ v -
      outgoingTraceVelocity P Λ ε B θ (outgoingVelocityCorrection P Λ v))‖ ≤
      A * (∑' m, M m) * ε ^ 3 := by
  have hInv : Summable (fun m ↦ ‖v m‖ / (2 * |outgoingTraceRoot P Λ m 1|)) := by
    simpa only [one_mul, norm_outgoing_velocity_correction] using
      summable_norm_outgoing_velocity_correction hP hΛ (w := fun _ ↦ 1)
        (fun _ ↦ zero_le_one) (by simpa only [one_mul] using hv)
  have hsum : 0 ≤ ∑' m, M m := tsum_nonneg fun m ↦ (by positivity :
    0 ≤ (|outgoingTraceRoot P Λ m 1| +
      |outgoingTraceRoot P Λ m 1| / |quadValue m.val / (P : ℝ)|) * ‖v m‖).trans (hb m)
  constructor
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (norm_outgoing_velocity_correction_potential_le P Λ ε B θ v hInv)
      (by positivity)
  · have hscaled (m : OutgoingLabel) :
        (|outgoingTraceRoot P Λ m 1| / |ε| +
          |outgoingTraceRoot P Λ m 1| / |quadValue m.val / (P : ℝ)|) * ‖v m‖ ≤
          ε⁻¹ * M m := by
      rw [abs_of_pos hε, ← div_eq_inv_mul, le_div_iff₀ hε]
      have ha : 0 ≤ |outgoingTraceRoot P Λ m 1| /
          |quadValue m.val / (P : ℝ)| := by positivity
      calc
        _ = (|outgoingTraceRoot P Λ m 1| +
            (|outgoingTraceRoot P Λ m 1| / |quadValue m.val / (P : ℝ)|) * ε) * ‖v m‖ := by
          field_simp [hε.ne']
        _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add le_rfl
          (mul_le_of_le_one_right ha hε₁)) (norm_nonneg _)).trans (hb m)
    have hgraph := norm_outgoing_trace_velocity_correction_sub_one_le hP hΛ ε hB θ
      hv (hM.mul_left ε⁻¹) hscaled
    rw [tsum_mul_left] at hgraph
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, norm_sub_rev]
    calc
      _ ≤ ε ^ 2 * ((1 - B) * (ε⁻¹ * ∑' m, M m)) :=
        mul_le_mul_of_nonneg_left hgraph (by positivity)
      _ ≤ ε ^ 2 * ((A * ε ^ 2) * (ε⁻¹ * ∑' m, M m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdist (by positivity)) (by positivity)
      _ = _ := by field_simp

/-- Reversal of a nonzero Fourier label, as a permutation of the free modes. -/
@[expose] def outgoingLabelNeg : OutgoingLabel ≃ OutgoingLabel where
  toFun m := ⟨-m.val, neg_ne_zero.mpr m.property⟩
  invFun m := ⟨-m.val, neg_ne_zero.mpr m.property⟩
  left_inv m := Subtype.ext (neg_neg m.val)
  right_inv m := Subtype.ext (neg_neg m.val)

/-- The outgoing root changes sign when the angular label is reversed. -/
theorem outgoing_trace_root_neg (P Λ : ℕ) (m : OutgoingLabel) (κ : ℝ) :
    outgoingTraceRoot P Λ (outgoingLabelNeg m) κ = -outgoingTraceRoot P Λ m κ := by
  simp only [outgoingTraceRoot, outgoingLabelNeg, Equiv.coe_fn_mk, quad_value_neg, neg_div,
    planarNormSq, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, mul_neg, neg_sq,
    outgoingRoot, outgoingDiscriminant, div_neg, neg_mul]

/-- Reversing the angular label conjugates the free outgoing character. -/
theorem outgoing_trace_mode_neg (P Λ : ℕ) (m : OutgoingLabel) (ε κ : ℝ) (θ : ℝ × ℝ) :
    outgoingTraceMode P Λ (outgoingLabelNeg m) ε κ θ =
      conj (outgoingTraceMode P Λ m ε κ θ) := by
  unfold outgoingTraceMode
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← neg_mul, ← Complex.ofReal_neg]
  congr 3
  simp_rw [outgoing_trace_root_neg]
  rw [intervalIntegral.integral_neg]
  simp only [outgoingLabelNeg, Equiv.coe_fn_mk, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul]
  ring

/-- The velocity correction preserves the conjugate symmetry of the incoming data. -/
theorem outgoing_velocity_correction_conj (P Λ : ℕ) (v : OutgoingLabel → ℂ)
    (hv : ∀ m, v (outgoingLabelNeg m) = conj (v m)) (m : OutgoingLabel) :
    outgoingVelocityCorrection P Λ v (outgoingLabelNeg m) =
      conj (outgoingVelocityCorrection P Λ v m) := by
  simp only [outgoingVelocityCorrection, hv, outgoing_trace_root_neg,
    outgoingTraceVelocityMultiplier, map_mul, map_inv₀, map_neg, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- The free potential of conjugate-symmetric data is real. -/
theorem outgoing_trace_series_im_eq_zero (P Λ : ℕ) (ε κ : ℝ) (θ : ℝ × ℝ)
    (c : OutgoingLabel → ℂ) (hc : ∀ m, c (outgoingLabelNeg m) = conj (c m)) :
    (outgoingTraceSeries P Λ ε κ θ c).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [outgoingTraceSeries, Complex.conj_tsum]
  calc
    _ = ∑' m, outgoingTraceMode P Λ (outgoingLabelNeg m) ε κ θ * c (outgoingLabelNeg m) := by
      simp only [outgoing_trace_mode_neg, hc, map_mul]
    _ = _ := outgoingLabelNeg.tsum_eq (fun m ↦ outgoingTraceMode P Λ m ε κ θ * c m)

/-- The trace root has polynomially bounded radial derivatives on the outgoing
half-line, including for nonincident modes. -/
theorem abs_iteratedDeriv_outgoing_trace_root_le (P Λ j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : OutgoingLabel) (κ : ℝ), κ ≤ 1 →
      |iteratedDeriv j (outgoingTraceRoot P Λ m) κ| ≤ C * (1 + quadHeight m.val) ^ (4 * j + 3) := by
  obtain ⟨C, hC, hb⟩ := abs_iteratedDeriv_outgoing_root_lattice_le P Λ j
  refine ⟨C, hC, fun m κ hκ ↦ ?_⟩
  unfold outgoingTraceRoot
  simpa only [latticeWeight, Prod.fst, Prod.snd, quad_height_zero, add_zero]
    using hb (m.val, 0) κ m.property hκ

/-- At a fixed matching radius, slow differentiation commutes with the
velocity coefficient selection and has the same uniform coefficient cost. -/
theorem norm_iteratedDeriv_outgoing_velocity_correction_le {P Λ : ℕ}
    (hP : 0 < P) (hΛ : 0 < Λ) {v : OutgoingLabel → ℝ → ℂ} (hv : ∀ m, ContDiff ℝ ∞ (v m))
    (j : ℕ) (m : OutgoingLabel) (y : ℝ) :
    ‖iteratedDeriv j (fun u ↦ outgoingVelocityCorrection P Λ (fun k ↦ v k u) m) y‖ ≤
      (4 * P / (Λ : ℝ) ^ 2) * ‖iteratedDeriv j (v m) y‖ := by
  simp only [outgoingVelocityCorrection]
  rw [iteratedDeriv_const_mul _ ((hv m).of_le (by simp)).contDiffAt]
  exact norm_outgoing_velocity_correction_le hP hΛ (fun k ↦ iteratedDeriv j (v k) y) m

/-- The trace displacement bound holds after any number of slow derivatives
along an envelope curve at fixed angles and at a fixed matching radius. -/
theorem norm_iteratedDeriv_outgoing_trace_series_sub_one_le (P Λ : ℕ)
    (ε : ℝ) {κ : ℝ} (hκ : κ ≤ 1) (θ : ℝ × ℝ)
    {c : OutgoingLabel → ℝ → ℂ} (hc : ∀ m, ContDiff ℝ ∞ (c m))
    (h₀ : ∀ y, Summable (fun m ↦ ‖c m y‖))
    {M : ℕ → OutgoingLabel → ℝ} (hM : ∀ j, Summable (M j))
    (hb : ∀ j m y, |outgoingTraceRoot P Λ m 1| * ‖iteratedDeriv j (c m) y‖ ≤ M j m)
    (j : ℕ) (y : ℝ) :
    ‖iteratedDeriv j (fun u ↦ outgoingTraceSeries P Λ ε κ θ (fun m ↦ c m u) -
      outgoingTraceSeries P Λ ε 1 θ (fun m ↦ c m u)) y‖ ≤
      ((1 - κ) / |ε|) * ∑' m, M j m := by
  let a (m : OutgoingLabel) :=
    outgoingTraceMode P Λ m ε κ θ - outgoingTraceMode P Λ m ε 1 θ
  have hbase (t : ℝ) (u : ℝ) :
      Summable (fun m ↦ outgoingTraceMode P Λ m ε t θ * c m u) := by
    exact Summable.of_norm_bounded (h₀ u) (fun m ↦ by simp)
  have heq :
      (fun u ↦ outgoingTraceSeries P Λ ε κ θ (fun m ↦ c m u) -
        outgoingTraceSeries P Λ ε 1 θ (fun m ↦ c m u)) =
      (fun u ↦ ∑' m, a m * c m u) := by
    funext u
    rw [outgoingTraceSeries, outgoingTraceSeries, ← (hbase κ u).tsum_sub (hbase 1 u)]
    simp only [a, sub_mul]
  have hjet (j m u) :
      ‖a m * iteratedDeriv j (c m) u‖ ≤ ((1 - κ) / |ε|) * M j m := by
    rw [norm_mul]
    calc
      _ ≤ (|outgoingTraceRoot P Λ m 1| / |ε| * (1 - κ)) * ‖iteratedDeriv j (c m) u‖ :=
        mul_le_mul_of_nonneg_right (norm_outgoing_trace_mode_sub_one_le P Λ m ε hκ θ) (norm_nonneg _)
      _ = ((1 - κ) / |ε|) * (|outgoingTraceRoot P Λ m 1| * ‖iteratedDeriv j (c m) u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb j m u) (by positivity)
  rw [heq, iteratedDeriv_trace_sum a hc (fun j ↦ (hM j).mul_left _) hjet, ← tsum_mul_left]
  exact norm_tsum_le_of_bound ((hM j).mul_left _) (fun m ↦ hjet j m y)

/-- Differentiating an order-four potential correction along the matching radius
costs one fast radial derivative and gains the slow graph slope. -/
theorem norm_deriv_outgoing_potential_adjustment_along_graph_le (P Λ : ℕ)
    {ε t D : ℝ} (hε : 0 < ε) {B : ℝ → ℝ} (hB : B t ≤ 1)
    (hBd : DifferentiableAt ℝ B t) (hSlope : |deriv B t| ≤ D * ε ^ 2) (θ : ℝ × ℝ)
    {c : OutgoingLabel → ℂ} (h₀ : Summable (fun m ↦ ‖c m‖))
    {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hb : ∀ m, |outgoingTraceRoot P Λ m 1| * ‖c m‖ ≤ M m) :
    ‖deriv (fun u ↦ (ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε (B u) θ c) t‖ ≤
      D * (∑' m, M m) * ε ^ 5 := by
  have h₁ := hM.of_nonneg_of_le (fun m ↦ mul_nonneg
    (abs_nonneg (outgoingTraceRoot P Λ m 1)) (norm_nonneg (c m))) hb
  have hsum : 0 ≤ ∑' m, M m := tsum_nonneg fun m ↦
    (mul_nonneg (abs_nonneg (outgoingTraceRoot P Λ m 1)) (norm_nonneg (c m))).trans (hb m)
  have hd := ((hasDerivAt_outgoing_trace_series P Λ ε (B t) θ h₀ h₁).scomp t
    hBd.hasDerivAt).const_mul ((ε : ℂ) ^ 4)
  have hv := norm_outgoing_trace_velocity_le P Λ ε hB θ (hM.mul_left 2) (fun m ↦ by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb m) zero_le_two)
  rw [tsum_mul_left] at hv
  simp only [Function.comp_apply] at hd
  rw [hd.deriv]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, norm_inv,
    norm_smul]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  have hD := (abs_nonneg (deriv B t)).trans hSlope
  calc
    _ ≤ ε ^ 4 * ((D * ε ^ 2) * ((2 * ε)⁻¹ * (2 * ∑' m, M m))) := by
      gcongr
    _ = _ := by field_simp

end NLW
