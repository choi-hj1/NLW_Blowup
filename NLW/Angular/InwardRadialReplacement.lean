module

public import NLW.Angular.SlowProfileRadial
public import NLW.Angular.CommonLogIdentity
public import NLW.Radial.RatioExpansion
public import NLW.Acoustic.PhaseGraphMetric

import NLW.Radial.LogBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial replacement for the inward graph

The radial primitive and the finite radial potential have the same normalization
at one. The stationary recurrence fixes the coefficients used by the history.
-/

public section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

noncomputable section

/-- There is at most one normalized sequence satisfying the stationary logarithm recurrence. -/
theorem radial_series_eq_of_stationary_log_recurrence {c d : ℕ → ℝ}
    (hc : c 0 = 1) (hd : d 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hrec' : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff d n = d n - (if n = 1 then 2 else 0)) :
    c = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact hc.trans hd.symm
    have hlog (s : ℕ → ℝ) (hs : s 0 = 1) :
        radialStationaryLogCoeff s n =
          logCoeff (1 : ℝ) (fun i => if i = 0 then 0 else s i) n := by
      unfold radialStationaryLogCoeff
      apply coeff_profileLogPolynomial (Nat.le_succ n) (1 : ℝ) _ (ite_eq_left rfl)
      intro i hi
      rw [Polynomial.coeff_sub, coeff_radialSeriesPolynomial s hi, Polynomial.coeff_one, one_mul]
      by_cases hz : i = 0
      · subst i
        simp only [hs, ite_true, sub_self]
      · simp only [ite_eq_right hz, sub_zero]
    have he : radialStationaryLogCoeff c n = radialStationaryLogCoeff d n := by
      rw [hlog c hc, hlog d hd]
      exact logCoeff_eq_of_agree_below (1 : ℝ) (ite_eq_left rfl) (ite_eq_left rfl)
        (fun i hi => by rw [ih i hi])
    have h := hrec n (Nat.pos_of_ne_zero hn)
    rw [he] at h
    linarith only [h, hrec' n (Nat.pos_of_ne_zero hn)]

/-- The graph potential of the radial solution, normalized at one in the scaled coordinate. -/
@[expose] def inwardRadialPotential (α L : ℝ) (v : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (∫ k in 1..κ, radialRatio α L v (radialXi α L k)) / 2

/-- The normalized truncation through radial Taylor degree `j`, including the leading logarithm. -/
@[expose] def inwardRadialTaylorPotential (c : ℕ → ℝ) (ℓ ε : ℝ) (j : ℕ) (κ : ℝ) : ℝ :=
  c 0 * Real.log κ / 2 +
    ∑ i ∈ Finset.range j, ε ^ (2 * (i + 1)) * radialProfilePotentialCoeff c ℓ (2 * i) κ

/-- The exact potential is zero at the normalization point. -/
@[simp] theorem inwardRadialPotential_one (α L : ℝ) (v : ℝ → ℝ) :
    inwardRadialPotential α L v 1 = 0 := by
  simp [inwardRadialPotential]

/-- Every truncation is zero at the normalization point. -/
@[simp] theorem inwardRadialTaylorPotential_one (c : ℕ → ℝ) (ℓ ε : ℝ) (j : ℕ) :
    inwardRadialTaylorPotential c ℓ ε j 1 = 0 := by
  simp [inwardRadialTaylorPotential]

/-- The normalized radial terms are precisely the zero coefficients of the history profiles. -/
theorem inwardRadialTaylorPotential_eq_history_sum {a : ℝ}
    (c : ℕ → ℝ) (ℓ ε : ℝ) (j : ℕ) (z : profileDomain a) :
    inwardRadialTaylorPotential c ℓ ε j z.val.1 = c 0 * Real.log z.val.1 / 2 +
      ∑ i ∈ Finset.range j, ε ^ (2 * (i + 1)) *
        (SlowProfile.radialPotentialCoeff a c ℓ (2 * i) z 0).re := by
  simp only [inwardRadialTaylorPotential, SlowProfile.radialPotentialCoeff_apply, latticeDelta,
    ite_true, mul_one, Complex.ofReal_re]

private theorem contDiffAt_inward_radial_ratio {α L κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hv : ContDiff ℝ ∞ v) (hκ : 0 < κ) :
    ContDiffAt ℝ ∞ (fun k => radialRatio α L v (radialXi α L k)) κ := by
  have h := (contDiffAt_radial_scaled_ratio hα hL hv hκ).div contDiffAt_id hκ.ne'
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hκ] with k hk
  exact (mul_div_cancel_left₀ _ (mem_Ioi.mp hk).ne').symm

/-- The radial graph speed is twice the derivative of its normalized primitive. -/
theorem hasDerivAt_inwardRadialPotential {α L κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hv : ContDiff ℝ ∞ v) (hκ : 0 < κ) :
    HasDerivAt (inwardRadialPotential α L v)
      (radialRatio α L v (radialXi α L κ) / 2) κ := by
  let R := fun k => radialRatio α L v (radialXi α L k)
  have hcont : ContinuousOn R (Ioi 0) :=
    fun k hk => (contDiffAt_inward_radial_ratio hα hL hv hk).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable R volume 1 κ :=
    (hcont.mono (by
      rw [uIcc, Icc_subset_Ioi_iff (min_le_max)]
      exact lt_min zero_lt_one hκ)).intervalIntegrable
  have hm : StronglyMeasurableAtFilter R (𝓝 κ) :=
    ⟨Ioi 0, Ioi_mem_nhds hκ, (hcont.aestronglyMeasurable measurableSet_Ioi)⟩
  exact (intervalIntegral.integral_hasDerivAt_right hi hm
    (contDiffAt_inward_radial_ratio hα hL hv hκ).continuousAt).div_const 2

/-- For a primitive of the original radial slope, the scaled potential is
the normalized difference of that primitive and the hyperbolic radius, divided by `α`. -/
theorem inwardRadialPotential_eq_normalized_scaled_graph {α L κ : ℝ} {v g : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hv : ContDiff ℝ ∞ v) (hκ : 0 < κ)
    (hg : ∀ ξ, HasDerivAt g (v ξ) ξ) :
    inwardRadialPotential α L v κ =
      (g (radialXi α L κ) - radialXi α L κ -
        (g (radialXi α L 1) - radialXi α L 1)) / α := by
  let G : ℝ → ℝ := fun k => (g (radialXi α L k) - radialXi α L k) / α
  let R : ℝ → ℝ := fun k => radialRatio α L v (radialXi α L k) / 2
  have hpos : uIcc 1 κ ⊆ Ioi 0 := by
    rw [uIcc, Icc_subset_Ioi_iff min_le_max]
    exact lt_min zero_lt_one hκ
  have hG (k : ℝ) (hk : k ∈ uIcc 1 κ) : HasDerivAt G (R k) k := by
    have hx := hasDerivAt_radial_xi hα hL (hpos hk)
    convert (((hg (radialXi α L k)).comp k hx).sub hx).div_const α using 1
    · rfl
    · change radialRatio α L v (radialXi α L k) / 2 = _
      rw [radialRatio, radialKappa_radialXi hα hL (hpos hk)]
      field_simp [hα.ne', (mem_Ioi.mp (hpos hk)).ne']
      ring
  have hR : ContinuousOn R (uIcc 1 κ) := fun k hk =>
    ((contDiffAt_inward_radial_ratio hα hL hv (hpos hk)).div_const 2).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hR.intervalIntegrable
  unfold R at h
  rw [intervalIntegral.integral_div] at h
  change _ = _
  rw [inwardRadialPotential, h]
  dsimp only [G]
  ring

/-- The exact radial primitive is smooth on the open positive half-line. -/
theorem contDiffOn_inwardRadialPotential {α L : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hv : ContDiff ℝ ∞ v) :
    ContDiffOn ℝ ∞ (inwardRadialPotential α L v) (Ioi 0) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2
  refine ⟨fun κ hκ => (hasDerivAt_inwardRadialPotential hα hL hv hκ).differentiableAt
    |>.differentiableWithinAt, ?_⟩
  have hs : ContDiffOn ℝ ∞ (fun k => radialRatio α L v (radialXi α L k) / 2) (Ioi 0) :=
    fun κ hκ => ((contDiffAt_inward_radial_ratio hα hL hv hκ).div_const 2).contDiffWithinAt
  exact hs.congr fun κ hκ => (hasDerivAt_inwardRadialPotential hα hL hv hκ).deriv

/-- The derivative of the truncated potential is half the truncated radial ratio. -/
theorem hasDerivAt_inwardRadialTaylorPotential (c : ℕ → ℝ) (ℓ ε : ℝ) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (inwardRadialTaylorPotential c ℓ ε j)
      (radialTaylorValue c j ((ε ^ 2 * ℓ) * κ) / κ / 2) κ := by
  induction j with
  | zero =>
    convert ((Real.hasDerivAt_log hκ.ne').const_mul (c 0)).div_const 2 using 1
    · funext k
      simp [inwardRadialTaylorPotential]
    · simp [radialTaylorValue, div_eq_mul_inv]
  | succ j ih =>
    have hterm := (hasDerivAt_radialProfilePotentialCoeff c ℓ (2 * j) κ).const_mul
      (ε ^ (2 * (j + 1)))
    rw [show 2 * j % 2 = 0 by omega, ite_eq_left rfl, show 2 * j / 2 = j by omega] at hterm
    convert ih.add hterm using 1
    · funext k
      simp only [inwardRadialTaylorPotential, Finset.sum_range_succ, Pi.add_apply]
      ring
    · rw [radialTaylorValue, Finset.sum_range_succ, ← radialTaylorValue]
      rw [mul_pow, mul_pow, ← pow_mul, pow_succ κ]
      field_simp

/-- The finite radial potential is smooth at every positive radial coordinate. -/
theorem contDiffAt_inwardRadialTaylorPotential (c : ℕ → ℝ) (ℓ ε : ℝ) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) :
    ContDiffAt ℝ ∞ (inwardRadialTaylorPotential c ℓ ε j) κ := by
  unfold inwardRadialTaylorPotential
  exact ((contDiffAt_const.mul (contDiffAt_id.log hκ.ne')).div_const 2).add
    ((ContDiff.sum fun i (_ : i ∈ Finset.range j) =>
      contDiff_const.mul (SlowProfile.contDiff_radialProfilePotentialCoeff c ℓ (2 * i))).contDiffAt)

private theorem radial_log_deriv_shift (i : ℕ) (f : ℝ → ℝ) :
    radialLogDeriv i (fun x => x * deriv f x) = radialLogDeriv (i + 1) f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    rw [radial_log_deriv_succ, ih, radial_log_deriv_succ]

private theorem abs_radialLogDeriv_div_coordinate_le (i : ℕ) {f : ℝ → ℝ} {κ B : ℝ}
    (hκ : 0 < κ) (hf : ContDiffAt ℝ ∞ f κ)
    (hB : ∀ r ≤ i, |radialLogDeriv r f κ| ≤ B) :
    |radialLogDeriv i (fun k => (1 / k) * f k) κ| ≤ (2 ^ i / κ) * B := by
  have hrec : ContDiffAt ℝ ∞ (fun k : ℝ => 1 / k) κ :=
    contDiffAt_const.div contDiffAt_id hκ.ne'
  have hb (r : ℕ) (_ : r ≤ i) : |radialLogDeriv r (fun k => 1 / k) κ| ≤ 1 / κ := by
    rw [radial_log_deriv_one_div_at r hκ.ne', abs_div, abs_neg_one_pow, abs_of_pos hκ]
  simpa only [mul_one_div] using abs_radialLogDeriv_mul_le i hκ hrec hf hb hB

/-- A finite logarithmic jet controls the ordinary radial derivatives at any positive point. -/
theorem abs_iteratedDeriv_le_of_radialLogDeriv (m n : ℕ) (hn : n ≤ m)
    {f : ℝ → ℝ} {κ B : ℝ} (hκ : 0 < κ) (hf : ContDiffAt ℝ ∞ f κ)
    (hB : ∀ i ≤ m, |radialLogDeriv i f κ| ≤ B) :
    |iteratedDeriv n f κ| ≤ (2 ^ m / κ) ^ n * B := by
  induction n generalizing m f B with
  | zero =>
    simpa only [iteratedDeriv_zero, pow_zero, one_mul, radial_log_deriv_zero]
      using hB 0 (Nat.zero_le _)
  | succ n ih =>
    have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
    have hd : ContDiffAt ℝ ∞ (deriv f) κ := hf.derivWithin (show ∞ + 1 ≤ ∞ from le_rfl)
    have hlocal : deriv f =ᶠ[𝓝 κ] fun k => (1 / k) * (k * deriv f k) := by
      filter_upwards [Ioi_mem_nhds hκ] with k hk
      rw [← mul_assoc, one_div_mul_cancel (mem_Ioi.mp hk).ne', one_mul]
    have hjet (i : ℕ) (hi : i ≤ m - 1) :
        |radialLogDeriv i (deriv f) κ| ≤ (2 ^ m / κ) * B := by
      rw [radial_log_deriv_congr_of_eventually_eq i hlocal]
      refine (abs_radialLogDeriv_div_coordinate_le i (B := B) hκ (radial_log_deriv_contDiffAt 1 hf)
        (fun r hr => ?_)).trans ?_
      · change |radialLogDeriv r (fun t => t * deriv f t) κ| ≤ B
        rw [radial_log_deriv_shift]
        exact hB (r + 1) (by omega)
      · exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hκ.le) hB₀
    rw [iteratedDeriv_succ']
    refine (ih (m - 1) (by omega) hd hjet).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) hκ.le) _)
      (by positivity)

private theorem iteratedDeriv_eventually_eq_at (n : ℕ) {f g : ℝ → ℝ} {κ : ℝ}
    (h : f =ᶠ[𝓝 κ] g) : iteratedDeriv n f κ = iteratedDeriv n g κ := by
  induction n generalizing f g with
  | zero => exact h.eq_of_nhds
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih h.deriv

/-- The error in the derivative of the primitive uses the same local radial ratio error. -/
theorem iteratedDeriv_inwardRadialPotential_sub_taylor_succ {α ℓ ε κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < ε ^ 2 * ℓ) (hv : ContDiff ℝ ∞ v) (hκ : 0 < κ)
    (c : ℕ → ℝ) (j n : ℕ) :
    iteratedDeriv (n + 1) (fun k =>
      inwardRadialPotential α (ε ^ 2 * ℓ) v k - inwardRadialTaylorPotential c ℓ ε j k) κ =
    iteratedDeriv n (fun k =>
      radialRatio α (ε ^ 2 * ℓ) v (radialXi α (ε ^ 2 * ℓ) k) -
        radialTaylorValue c j ((ε ^ 2 * ℓ) * k) / k) κ / 2 := by
  let f := fun k => radialRatio α (ε ^ 2 * ℓ) v (radialXi α (ε ^ 2 * ℓ) k) -
    radialTaylorValue c j ((ε ^ 2 * ℓ) * k) / k
  have hEq : deriv (fun k =>
      inwardRadialPotential α (ε ^ 2 * ℓ) v k - inwardRadialTaylorPotential c ℓ ε j k)
        =ᶠ[𝓝 κ] fun k => f k * (1 / 2) := by
    filter_upwards [Ioi_mem_nhds hκ] with k hk
    change deriv (inwardRadialPotential α (ε ^ 2 * ℓ) v -
      inwardRadialTaylorPotential c ℓ ε j) k = _
    rw [((hasDerivAt_inwardRadialPotential hα hL hv hk).sub
      (hasDerivAt_inwardRadialTaylorPotential c ℓ ε j hk)).deriv]
    dsimp only [f]
    ring
  rw [iteratedDeriv_succ', iteratedDeriv_eventually_eq_at n hEq]
  change iteratedDeriv n (fun k => f k * (1 / 2)) κ = iteratedDeriv n f κ / 2
  rw [iteratedDeriv_mul_const_field]
  ring

private theorem abs_sub_of_deriv_bound_on_uIcc {f : ℝ → ℝ} {κ B : ℝ}
    (hf : ∀ x ∈ uIcc 1 κ, DifferentiableAt ℝ f x)
    (hd : ContinuousOn (deriv f) (uIcc 1 κ)) (h₁ : f 1 = 0)
    (hB : ∀ x ∈ uIcc 1 κ, |deriv f x| ≤ B) :
    |f κ| ≤ B * |κ - 1| := by
  have hi := intervalIntegral.integral_deriv_eq_sub hf hd.intervalIntegrable
  rw [h₁, sub_zero] at hi
  rw [← hi, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => by simpa only [Real.norm_eq_abs] using hB x (uIoc_subset_uIcc hx))

private def graphKappa : (ℝ × ℝ × Space) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))

/-- Every mixed derivative of a radial graph lift is the ordinary radial derivative
times the product of the radial components of its directions. -/
theorem iteratedFDeriv_graph_kappa (n : ℕ) {f : ℝ → ℝ} {p : ℝ × ℝ × Space}
    (hf : ContDiffOn ℝ (n : ℕ∞ω) f (Ioi 0)) (hp : 0 < p.2.1)
    (w : Fin n → ℝ × ℝ × Space) :
    iteratedFDeriv ℝ n (fun q : ℝ × ℝ × Space => f q.2.1) p w =
      (∏ i, (w i).2.1) * iteratedDeriv n f p.2.1 := by
  have hu : IsOpen (graphKappa ⁻¹' Ioi (0 : ℝ)) :=
    isOpen_Ioi.preimage graphKappa.continuous
  have hp' : graphKappa p ∈ Ioi (0 : ℝ) := hp
  have hcomp := graphKappa.iteratedFDerivWithin_comp_right hf isOpen_Ioi.uniqueDiffOn
    hu.uniqueDiffOn hp' (i := n) le_rfl
  have hfp := hf.contDiffAt (Ioi_mem_nhds hp)
  have hgp := hfp.comp p graphKappa.contDiff.contDiffAt
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu.uniqueDiffOn hgp hp',
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioi.uniqueDiffOn
      (show ContDiffAt ℝ (n : ℕ∞ω) f (graphKappa p) from hfp) hp'] at hcomp
  change iteratedFDeriv ℝ n (f ∘ graphKappa) p w = _
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  rfl

/-- Radial replacement in a graph with any common correction. This identity also
holds for one-sided derivatives on domains with unique derivatives. A direction
with zero radial component makes the right-hand side vanish. -/
theorem iteratedFDerivWithin_sub_radial_graph (n : ℕ) {f g : ℝ → ℝ}
    {U : ℝ × ℝ × Space → ℝ} {s : Set (ℝ × ℝ × Space)} {p : ℝ × ℝ × Space}
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) (hκ : 0 < p.2.1)
    (hf : ContDiffOn ℝ (n : ℕ∞ω) f (Ioi 0)) (hg : ContDiffOn ℝ (n : ℕ∞ω) g (Ioi 0))
    (hU : ContDiffWithinAt ℝ (n : ℕ∞ω) U s p) (w : Fin n → ℝ × ℝ × Space) :
    (iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ × Space => f q.2.1 + U q) s p -
      iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ × Space => g q.2.1 + U q) s p) w =
      (∏ i, (w i).2.1) * iteratedDeriv n (fun k => f k - g k) p.2.1 := by
  have hf' : ContDiffAt ℝ (n : ℕ∞ω) (fun q : ℝ × ℝ × Space => f q.2.1) p :=
    (hf.contDiffAt (Ioi_mem_nhds hκ)).comp p graphKappa.contDiff.contDiffAt
  have hg' : ContDiffAt ℝ (n : ℕ∞ω) (fun q : ℝ × ℝ × Space => g q.2.1) p :=
    (hg.contDiffAt (Ioi_mem_nhds hκ)).comp p graphKappa.contDiff.contDiffAt
  rw [← fun_iteratedFDerivWithin_sub_apply (hf'.contDiffWithinAt.add hU)
    (hg'.contDiffWithinAt.add hU) hs hp]
  simp only [add_sub_add_right_eq_sub]
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hf'.sub hg') hp]
  exact iteratedFDeriv_graph_kappa n (hf.sub hg) hκ w

/-- The operator norm of the mixed graph error is controlled by the ordinary
radial error, with no dependence on the common correction. -/
theorem norm_iteratedFDerivWithin_sub_radial_graph_le (n : ℕ) {f g : ℝ → ℝ}
    {U : ℝ × ℝ × Space → ℝ} {s : Set (ℝ × ℝ × Space)} {p : ℝ × ℝ × Space}
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) (hκ : 0 < p.2.1)
    (hf : ContDiffOn ℝ (n : ℕ∞ω) f (Ioi 0)) (hg : ContDiffOn ℝ (n : ℕ∞ω) g (Ioi 0))
    (hU : ContDiffWithinAt ℝ (n : ℕ∞ω) U s p) :
    ‖iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ × Space => f q.2.1 + U q) s p -
      iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ × Space => g q.2.1 + U q) s p‖ ≤
      |iteratedDeriv n (fun k => f k - g k) p.2.1| := by
  apply ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _)
  intro w
  rw [iteratedFDerivWithin_sub_radial_graph n hs hp hκ hf hg hU,
    Real.norm_eq_abs, abs_mul, Finset.abs_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (w i).2).trans (norm_snd_le (w i))) (abs_nonneg _)

/-- Twice the graph derivative in the radial direction adds the actual radial
velocity to the velocity of the common correction after phase composition. -/
theorem phaseGraphRadial_add_kappa {U : ℝ × ℝ × Space → ℝ} {f : ℝ → ℝ}
    {p : ℝ × ℝ × Space} {r : ℝ} (hU : DifferentiableAt ℝ U p)
    (hf : HasDerivAt f r p.2.1) :
    phaseGraphRadial (fun q : ℝ × ℝ × Space => f q.2.1 + U q) p =
      2 * r + phaseGraphRadial U p := by
  have h := hf.hasFDerivAt.comp p graphKappa.hasFDerivAt
  change HasFDerivAt (fun q : ℝ × ℝ × Space => f q.2.1)
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) r).comp graphKappa) p at h
  unfold phaseGraphRadial
  change 2 * fderiv ℝ ((fun q : ℝ × ℝ × Space => f q.2.1) + U) p (0, 1, 0) = _
  rw [(h.add hU.hasFDerivAt).fderiv]
  simp [graphKappa, mul_add]

/-- The exact inward graph has radial velocity equal to the physical radial
ratio plus the velocity of the already composed correction. -/
theorem phaseGraphRadial_inwardRadialPotential_add {α L : ℝ} {v : ℝ → ℝ}
    {U : ℝ × ℝ × Space → ℝ} {p : ℝ × ℝ × Space} (hκ : 0 < p.2.1)
    (hα : 0 < α) (hL : 0 < L) (hv : ContDiff ℝ ∞ v) (hU : DifferentiableAt ℝ U p) :
    phaseGraphRadial (fun q : ℝ × ℝ × Space => inwardRadialPotential α L v q.2.1 + U q) p =
      radialRatio α L v (radialXi α L p.2.1) + phaseGraphRadial U p := by
  rw [phaseGraphRadial_add_kappa hU (hasDerivAt_inwardRadialPotential hα hL hv hκ)]
  ring

/-- The finite inward graph has radial velocity equal to the differentiated
Taylor truncation plus the velocity of the already composed correction. -/
theorem phaseGraphRadial_inwardRadialTaylorPotential_add (c : ℕ → ℝ) (ℓ ε : ℝ) (j : ℕ)
    {U : ℝ × ℝ × Space → ℝ} {p : ℝ × ℝ × Space} (hκ : 0 < p.2.1)
    (hU : DifferentiableAt ℝ U p) :
    phaseGraphRadial (fun q : ℝ × ℝ × Space =>
      inwardRadialTaylorPotential c ℓ ε j q.2.1 + U q) p =
      radialTaylorValue c j ((ε ^ 2 * ℓ) * p.2.1) / p.2.1 + phaseGraphRadial U p := by
  rw [phaseGraphRadial_add_kappa hU (hasDerivAt_inwardRadialTaylorPotential c ℓ ε j hκ)]
  ring

/-- Uniform radial replacement for the history's own stationary sequence.
The bound includes the primitive itself, all prescribed ordinary radial derivatives,
and both endpoints. The lower bound `b` can be shared by a family of varying starts.
The value estimate pays the full integration length `2K`. -/
theorem eventually_inwardRadialReplacement_le {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    {ℓ b : ℝ} (hℓ : 0 < ℓ) (hb : b ∈ Ioc 0 1) (m j : ℕ) {A : ℝ} (hA : A ≤ (j : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t →
            (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ κ ∈ Icc b (2 * radialCut ε), ∀ n ≤ m,
            |iteratedDeriv n (fun k =>
              inwardRadialPotential α L v k - inwardRadialTaylorPotential c ℓ ε j k) κ|
              ≤ C * ε ^ A ∧
            ∀ (U : ℝ × ℝ × Space → ℝ) (s : Set (ℝ × ℝ × Space))
              (p : ℝ × ℝ × Space), p.2.1 = κ → p ∈ s → UniqueDiffOn ℝ s →
              ContDiffWithinAt ℝ (n : ℕ∞ω) U s p →
              ‖iteratedFDerivWithin ℝ n
                  (fun q => inwardRadialPotential α L v q.2.1 + U q) s p -
                iteratedFDerivWithin ℝ n
                  (fun q => inwardRadialTaylorPotential c ℓ ε j q.2.1 + U q) s p‖
                ≤ C * ε ^ A := by
  obtain ⟨d, hd, _, hseries, hrec'⟩ := exists_common_radial_series_with_log_identity
  have hcd := radial_series_eq_of_stationary_log_recurrence hc hd hrec hrec'
  subst d
  choose C hC hest using fun i => hseries i j
  let D := ∑ i ∈ Finset.range (m + 1), C i
  let B := (2 : ℝ) ^ m / b
  let T := B * D * (2 * ℓ) ^ (j + 1)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hC i
  have hB₁ : 1 ≤ B := by
    apply (le_div_iff₀ hb.1).2
    rw [one_mul]
    exact hb.2.trans (one_le_pow₀ (by norm_num) (n := m))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have hT : 0 ≤ T := by positivity
  refine ⟨(2 + B ^ m) * T, by positivity, ?_⟩
  have hall := (Finset.range (m + 1)).eventually_all.mpr
    (fun i _ => hest i ℓ b hℓ hb.1)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hall]
    with ε hε hε₁ hεEst
  have hε₀ : 0 < ε := hε
  have hεle : ε ≤ 1 := (mem_Iio.mp hε₁).le
  intro L α hα hαhalf hround hlog v hv hode hcompare κ hκ n hn
  suffices he : |iteratedDeriv n (fun k =>
      inwardRadialPotential α L v k - inwardRadialTaylorPotential c ℓ ε j k) κ|
      ≤ (2 + B ^ m) * T * ε ^ j by
    have hpow : ε ^ j ≤ ε ^ A := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε₀ hεle hA
    have he' := he.trans (mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (2 + B ^ m) * T by positivity))
    refine ⟨he', fun U s p hp hps hs hU => ?_⟩
    have hL : 0 < L := mul_pos (sq_pos_of_pos hε₀) hℓ
    have hf := (contDiffOn_inwardRadialPotential hα hL hv).of_le
      (show (n : ℕ∞ω) ≤ ∞ by simp)
    have hg : ContDiffOn ℝ (n : ℕ∞ω) (inwardRadialTaylorPotential c ℓ ε j) (Ioi 0) :=
      fun k hk => ((contDiffAt_inwardRadialTaylorPotential c ℓ ε j hk).of_le
        (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffWithinAt
    have hmix := norm_iteratedFDerivWithin_sub_radial_graph_le n hs hps
      (hp.symm ▸ hb.1.trans_le hκ.1) hf hg hU
    exact hmix.trans (hp.symm ▸ he')
  have hL : 0 < L := mul_pos (sq_pos_of_pos hε₀) hℓ
  have hK : 0 < radialCut ε := radialCut_pos hε₀
  have hK₁ : 1 ≤ radialCut ε := by
    rw [radialCut, ← Real.rpow_zero ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε₀ hεle (by norm_num)
  have hεK : ε * radialCut ε ≤ 1 := by
    conv_lhs => lhs; rw [← Real.rpow_one ε]
    rw [radialCut, ← Real.rpow_add hε₀]
    exact Real.rpow_le_one hε₀.le hεle (by norm_num)
  let g := fun k => k * radialRatio α L v (radialXi α L k) -
    radialTaylorValue c j (L * k)
  let f := fun k => radialRatio α L v (radialXi α L k) -
    radialTaylorValue c j (L * k) / k
  let E := fun k => inwardRadialPotential α L v k - inwardRadialTaylorPotential c ℓ ε j k
  have hpoly : ContDiff ℝ ∞ (fun k : ℝ => radialTaylorValue c j (L * k)) := by
    unfold radialTaylorValue
    exact ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_const.mul contDiff_id).pow i)
  have hjet (k : ℝ) (hk : k ∈ Icc b (2 * radialCut ε)) (i : ℕ) (hi : i ≤ m) :
      |radialLogDeriv i f k| ≤ T * ε ^ (j + 1) := by
    have hk₀ := hb.1.trans_le hk.1
    have hg : ContDiffAt ℝ ∞ g k :=
      (contDiffAt_radial_scaled_ratio hα hL hv hk₀).sub hpoly.contDiffAt
    have heq : f =ᶠ[𝓝 k] fun t => (1 / t) * g t := by
      filter_upwards [Ioi_mem_nhds hk₀] with t ht
      dsimp only [f, g]
      rw [mul_sub, ← mul_assoc, one_div_mul_cancel (mem_Ioi.mp ht).ne', one_mul,
        div_eq_mul_one_div, mul_comm (1 / t) (radialTaylorValue c j (L * t))]
    have hterm : L * k ≤ (2 * ℓ) * ε := calc
      L * k ≤ L * (2 * radialCut ε) := mul_le_mul_of_nonneg_left hk.2 hL.le
      _ = (2 * ℓ * ε) * (ε * radialCut ε) := by dsimp [L]; ring
      _ ≤ 2 * ℓ * ε := mul_le_of_le_one_right (by positivity) hεK
    have hratio : (2 : ℝ) ^ i / k ≤ B := calc
      _ ≤ 2 ^ m / k := div_le_div_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hi) hk₀.le
      _ ≤ B := div_le_div_of_nonneg_left (by positivity) hb.1 hk.1
    have hgjet (r : ℕ) (hr : r ≤ i) : |radialLogDeriv r g k| ≤ D * (L * k) ^ (j + 1) := by
      have hrmem : r ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hk' : k ∈ Icc b (8 * radialCut ε) := ⟨hk.1, by linarith only [hk.2, hK]⟩
      have hest' := (hεEst r hrmem α hα hαhalf hround hlog v hv hode hcompare k hk').1
      exact hest'.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun r _ => hC r) hrmem) (by positivity))
    rw [radial_log_deriv_congr_of_eventually_eq i heq]
    calc
      _ ≤ (2 ^ i / k) * (D * (L * k) ^ (j + 1)) :=
        abs_radialLogDeriv_div_coordinate_le i hk₀ hg hgjet
      _ ≤ B * (D * ((2 * ℓ) * ε) ^ (j + 1)) :=
        mul_le_mul hratio (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hterm _) hD) (by positivity) hB₀
      _ = T * ε ^ (j + 1) := by rw [mul_pow]; dsimp [T]; ring
  have hE (k : ℝ) (hk : 0 < k) : HasDerivAt E (f k / 2) k := by
    convert (hasDerivAt_inwardRadialPotential hα hL hv hk).sub
      (hasDerivAt_inwardRadialTaylorPotential c ℓ ε j hk) using 1
    dsimp only [f]
    ring
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    have hlen : |κ - 1| ≤ 2 * radialCut ε := by
      rw [abs_le]
      constructor <;> linarith only [hκ.2, hb.1, hκ.1, hK₁]
    have hsub : uIcc 1 κ ⊆ Icc b (2 * radialCut ε) := by
      rw [uIcc]
      exact Icc_subset_Icc (le_min hb.2 hκ.1) (max_le (by linarith only [hK₁]) hκ.2)
    have hcont : ContinuousOn (deriv E) (uIcc 1 κ) := by
      apply ContinuousOn.congr _ (fun x hx => (hE x (hb.1.trans_le (hsub hx).1)).deriv)
      intro x hx
      have hx₀ := hb.1.trans_le (hsub hx).1
      exact (((contDiffAt_inward_radial_ratio hα hL hv hx₀).sub
        (hpoly.contDiffAt.div contDiffAt_id hx₀.ne')).div_const 2).continuousAt.continuousWithinAt
    have hval := abs_sub_of_deriv_bound_on_uIcc
      (f := E) (B := T * ε ^ (j + 1))
      (fun x hx => (hE x (hb.1.trans_le (hsub hx).1)).differentiableAt)
      hcont (by simp [E]) (fun x hx => by
        rw [(hE x (hb.1.trans_le (hsub hx).1)).deriv, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact (div_le_self (abs_nonneg _) (by norm_num)).trans
          (by simpa only [radial_log_deriv_zero] using hjet x (hsub hx) 0 (Nat.zero_le m)))
    change |E κ| ≤ _
    calc
      _ ≤ (T * ε ^ (j + 1)) * (2 * radialCut ε) :=
        hval.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
      _ = (2 * T * ε ^ j) * (ε * radialCut ε) := by rw [pow_succ]; ring
      _ ≤ (2 + B ^ m) * T * ε ^ j := (mul_le_of_le_one_right (by positivity) hεK).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (pow_nonneg hB₀ _)) hT) (by positivity))
  | succ n =>
    have hκ₀ := hb.1.trans_le hκ.1
    have hf : ContDiffAt ℝ ∞ f κ :=
      (contDiffAt_inward_radial_ratio hα hL hv hκ₀).sub
        (hpoly.contDiffAt.div contDiffAt_id hκ₀.ne')
    rw [iteratedDeriv_inwardRadialPotential_sub_taylor_succ hα hL hv hκ₀,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |iteratedDeriv n f κ| / 2 ≤ _
    have hNm : n ≤ m := by omega
    have hpow : (2 ^ m / κ : ℝ) ^ n ≤ B ^ m :=
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) hb.1 hκ.1) n).trans
        (pow_le_pow_right₀ hB₁ hNm)
    calc
      _ ≤ |iteratedDeriv n f κ| := div_le_self (abs_nonneg _) (by norm_num)
      _ ≤ (2 ^ m / κ) ^ n * (T * ε ^ (j + 1)) :=
        abs_iteratedDeriv_le_of_radialLogDeriv m n hNm hκ₀ hf (hjet κ hκ)
      _ ≤ B ^ m * (T * ε ^ j) := mul_le_mul hpow
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε₀.le hεle (Nat.le_succ _)) hT)
        (by positivity) (by positivity)
      _ ≤ (2 + B ^ m) * T * ε ^ j := by
        rw [add_mul, add_mul, mul_assoc (B ^ m) T]
        exact le_add_of_nonneg_left (by positivity)

end

end NLW
