module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! # Time averages at the zero-magnitude end of a ray

Continuous-time Cesàro convergence determines the sign of the branch selected on
an oriented tail. A lower bound on the averaged error then gives a positive
upper average of the weighted control.
-/

public section

open Filter MeasureTheory Set Topology

namespace NLW

/-- The continuous-time average from zero to time `t`. -/
@[expose] noncomputable def timeAverage (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in 0..t, f s) / t

/-- If the control is within every positive tolerance of a constant almost everywhere
on a sufficiently late tail, its continuous-time Cesàro average converges to that constant. -/
theorem tendsto_timeAverage_of_ae_tail {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ t ≥ 0, IntervalIntegrable f volume 0 t)
    (h : ∀ ε > 0, ∃ T, ∀ᵐ s ∂volume.restrict (Ici T), |f s - L| ≤ ε) :
    Tendsto (timeAverage f) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨T, hT⟩ := h (ε / 2) hhalf
  let A := max T 0
  have hA : 0 ≤ A := le_max_right _ _
  let g : ℝ → ℝ := fun s ↦ f s - L
  have hg (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable g volume 0 t :=
    (hf t ht).sub intervalIntegrable_const
  have hprefix : Tendsto (fun t : ℝ ↦ (∫ s in 0..A, g s) / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0)).const_mul
        (∫ s in 0..A, g s)
  have hsmall := Metric.tendsto_nhds.mp hprefix (ε / 2) hhalf
  filter_upwards [hsmall, eventually_ge_atTop A, eventually_gt_atTop (0 : ℝ)]
    with t hsmall ht htpos
  have htail : |∫ s in A..t, g s| ≤ (ε / 2) * (t - A) := by
    have hrestrict : (∀ᵐ s ∂volume.restrict (Ioc A t), |g s| ≤ ε / 2) :=
      ae_restrict_of_ae_restrict_of_subset (fun s hs ↦ (le_max_left T 0).trans hs.1.le) hT
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := A) (b := t) (f := g) (C := ε / 2) (by
        rw [uIoc_of_le ht, ← ae_restrict_iff' measurableSet_Ioc]
        simpa only [Real.norm_eq_abs] using hrestrict)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] using hnorm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hg A hA)
    ((hg A hA).symm.trans (hg t htpos.le))
  have hcenter : timeAverage f t - L = (∫ s in 0..t, g s) / t := by
    rw [show g = (fun s ↦ f s - L) from rfl,
      intervalIntegral.integral_sub (hf t htpos.le) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_div,
      mul_div_cancel_left₀ L htpos.ne', timeAverage]
  rw [Real.dist_eq, hcenter, ← hsplit, add_div]
  rw [Real.dist_eq, sub_zero] at hsmall
  have htail' : |(∫ s in A..t, g s) / t| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos htpos]
    exact (div_le_iff₀ htpos).2 (htail.trans
      (mul_le_mul_of_nonneg_left (sub_le_self t hA) hhalf.le))
  exact (abs_add_le _ _).trans_lt (by linarith only [hsmall, htail'])

/-- A locally interval-integrable real function with an ordinary limit at infinity
has the same limit for its continuous-time Cesàro averages. -/
theorem tendsto_timeAverage {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ t ≥ 0, IntervalIntegrable f volume 0 t)
    (h : Tendsto f atTop (𝓝 L)) : Tendsto (timeAverage f) atTop (𝓝 L) := by
  apply tendsto_timeAverage_of_ae_tail hf
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h ε hε)
  exact ⟨T, ae_restrict_of_forall_mem measurableSet_Ici
    (fun s hs ↦ (by simpa only [Real.dist_eq] using (hT s hs).le))⟩

/-- If a control follows one fixed branch up to a vanishing small-magnitude error,
a positive lower average forces the positive branch. The control approaches that
branch almost everywhere on the tails, and its continuous-time averages converge. -/
theorem ray_zero_positive_branch {k v ρ : ℝ → ℝ} {ks vStar w : ℝ}
    (hks : 0 < ks) (hStar : 0 < vStar)
    (hk : Tendsto k atTop (𝓝 0)) (hk₀ : ∀ᶠ s in atTop, 0 ≤ k s)
    (hρ : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ρ r ≤ ε)
    (hw : w = vStar ∨ w = -vStar)
    (hbranch : ∃ T, ∀ᵐ s ∂volume.restrict (Ici T), k s < ks → |v s - w| ≤ ρ (k s))
    (hv : ∀ t ≥ 0, IntervalIntegrable v volume 0 t)
    (hcontrol : 0 < liminf (timeAverage v) atTop) :
    w = vStar ∧
      (∀ ε > 0, ∃ T, ∀ᵐ s ∂volume.restrict (Ici T), |v s - vStar| ≤ ε) ∧
      Tendsto (timeAverage v) atTop (𝓝 vStar) := by
  obtain ⟨T, hT⟩ := hbranch
  have hclose : ∀ ε > 0, ∃ A, ∀ᵐ s ∂volume.restrict (Ici A), |v s - w| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := hρ ε hε
    have hsmall : ∀ᶠ s in atTop, k s < min ks δ :=
      (tendsto_order.1 hk).2 _ (lt_min hks hδ)
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hk₀.and hsmall)
    refine ⟨max T B, ?_⟩
    have hsub : Ici (max T B) ⊆ Ici T := fun s hs ↦ (le_max_left T B).trans hs
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hT,
      ae_restrict_mem (μ := volume) (measurableSet_Ici (a := max T B))] with s hs hmem
    obtain ⟨hnonneg, hlt⟩ := hB s ((le_max_right T B).trans hmem)
    exact (hs (hlt.trans_le (min_le_left _ _))).trans
      (hmod _ ⟨hnonneg, hlt.trans_le (min_le_right _ _)⟩)
  have havg := tendsto_timeAverage_of_ae_tail hv hclose
  have hwpos : 0 < w := by simpa only [havg.liminf_eq] using hcontrol
  have heq : w = vStar := by
    refine hw.resolve_right ?_
    intro hn
    rw [hn] at hwpos
    exact (not_lt_of_ge (neg_nonpos.mpr hStar.le)) hwpos
  subst w
  exact ⟨rfl, hclose, havg⟩

private theorem eventually_abs_timeAverage_le {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᵐ s, |f s| ≤ M) : ∀ᶠ t in atTop, |timeAverage f t| ≤ M := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [timeAverage, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := 0) (b := t) (f := f) (C := M)
    (hM.mono fun s hs _ ↦ by simpa only [Real.norm_eq_abs] using hs)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos ht] using hb

/-- A Cesàro limit at least one and a lower error average greater than `-1 / 2`
give a positive upper average of the weighted control for every `c ≥ 3 / 4`. -/
theorem ray_zero_weighted_average_pos_of_timeAverage {v e : ℝ → ℝ} {vStar c M B : ℝ}
    (hStar : 1 ≤ vStar) (hc : 3 / 4 ≤ c)
    (hv : ∀ t ≥ 0, IntervalIntegrable v volume 0 t)
    (he : ∀ t ≥ 0, IntervalIntegrable e volume 0 t)
    (hM : ∀ᵐ s, |v s| ≤ M) (hB : ∀ᵐ s, |e s| ≤ B)
    (havg : Tendsto (timeAverage v) atTop (𝓝 vStar))
    (herr : -(1 / 2 : ℝ) < liminf (timeAverage (fun s ↦ v s * e s)) atTop) :
    0 < limsup (timeAverage (fun s ↦ (2 * c + e s) * v s)) atTop := by
  have hc₀ : 0 ≤ 2 * c := by linarith only [hc]
  have hprodBound : ∀ᵐ s, |v s * e s| ≤ M * B := by
    filter_upwards [hM, hB] with s hvs hes
    rw [abs_mul]
    exact mul_le_mul hvs hes (abs_nonneg _) ((abs_nonneg _).trans hvs)
  have hprodInt (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable (fun s ↦ v s * e s) volume 0 t := by
    refine ((he t ht).const_mul M).mono_fun
      ((hv t ht).aestronglyMeasurable_restrict_uIoc.mul
        (he t ht).aestronglyMeasurable_restrict_uIoc) ?_
    filter_upwards [ae_restrict_of_ae (μ := volume) (s := uIoc 0 t) hM] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hs.trans (le_abs_self M)) (abs_nonneg _)
  have hsplit (t : ℝ) (ht : 0 ≤ t) :
      timeAverage (fun s ↦ (2 * c + e s) * v s) t =
        2 * c * timeAverage v t + timeAverage (fun s ↦ v s * e s) t := by
    simp_rw [timeAverage, add_mul, mul_comm (e _) (v _)]
    rw [intervalIntegral.integral_add ((hv t ht).const_mul (2 * c)) (hprodInt t ht),
      intervalIntegral.integral_const_mul, add_div, mul_div_assoc]
  have hprodLower := (eventually_abs_timeAverage_le hprodBound).mono
    (fun t ht ↦ (abs_le.mp ht).1)
  have herrEventually := eventually_lt_of_lt_liminf herr
    (isBoundedUnder_of_eventually_ge hprodLower)
  have hcontrolEventually : ∀ᶠ t in atTop, 2 / 3 < timeAverage v t :=
    (tendsto_order.1 havg).1 _ (lt_of_lt_of_le (by norm_num) hStar)
  have hpositive : ∀ᶠ t in atTop, (1 / 2 : ℝ) ≤ timeAverage (fun s ↦ (2 * c + e s) * v s) t := by
    filter_upwards [hcontrolEventually, herrEventually, eventually_ge_atTop (0 : ℝ)]
      with t hcontrol herrt ht
    rw [hsplit t ht]
    have hcontrolTerm := mul_le_mul_of_nonneg_left hcontrol.le hc₀
    linarith only [hcontrolTerm, herrt, hc]
  have hweightBound : ∀ᵐ s, |(2 * c + e s) * v s| ≤ (2 * c + B) * M := by
    filter_upwards [hM, hB] with s hs he'
    rw [abs_mul]
    have hcoef : |2 * c + e s| ≤ 2 * c + B := by
      calc
        |2 * c + e s| ≤ |2 * c| + |e s| := abs_add_le _ _
        _ ≤ 2 * c + B := by
          rw [abs_of_nonneg hc₀]
          exact add_le_add_right he' _
    exact mul_le_mul hcoef hs (abs_nonneg _) ((abs_nonneg _).trans hcoef)
  have hub := (eventually_abs_timeAverage_le hweightBound).mono
    (fun _ ht ↦ (abs_le.mp ht).2)
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_limsup_of_le (isBoundedUnder_of_eventually_le hub) ?_)
  intro b hb
  obtain ⟨_, hlo, hhi⟩ := (hpositive.and hb).exists
  exact hlo.trans hhi

/-- Pointwise convergence of the control suffices for positivity of the weighted
upper average at the zero-magnitude end. -/
theorem ray_zero_weighted_average_pos {v e : ℝ → ℝ} {vStar c M B : ℝ}
    (hStar : 1 ≤ vStar) (hc : 3 / 4 ≤ c)
    (hv : ∀ t ≥ 0, IntervalIntegrable v volume 0 t)
    (he : ∀ t ≥ 0, IntervalIntegrable e volume 0 t)
    (hM : ∀ᵐ s, |v s| ≤ M) (hB : ∀ᵐ s, |e s| ≤ B)
    (hlim : Tendsto v atTop (𝓝 vStar))
    (herr : -(1 / 2 : ℝ) < liminf (timeAverage (fun s ↦ v s * e s)) atTop) :
    0 < limsup (timeAverage (fun s ↦ (2 * c + e s) * v s)) atTop :=
  ray_zero_weighted_average_pos_of_timeAverage hStar hc hv he hM hB
    (tendsto_timeAverage hv hlim) herr

/-- At the zero-magnitude end, the branch condition and positive lower control
average give the Cesàro limit needed for the positive weighted upper average. -/
theorem ray_zero_weighted_average_pos_of_branch {k v e ρ : ℝ → ℝ}
    {ks vStar c M B : ℝ} (hks : 0 < ks) (hStar : 1 ≤ vStar) (hc : 3 / 4 ≤ c)
    (hk : Tendsto k atTop (𝓝 0)) (hk₀ : ∀ᶠ s in atTop, 0 ≤ k s)
    (hρ : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ρ r ≤ ε)
    (hbranch : ∃ w, (w = vStar ∨ w = -vStar) ∧
      ∃ T, ∀ᵐ s ∂volume.restrict (Ici T), k s < ks → |v s - w| ≤ ρ (k s))
    (hv : ∀ t ≥ 0, IntervalIntegrable v volume 0 t)
    (he : ∀ t ≥ 0, IntervalIntegrable e volume 0 t)
    (hM : ∀ᵐ s, |v s| ≤ M) (hB : ∀ᵐ s, |e s| ≤ B)
    (hcontrol : 0 < liminf (timeAverage v) atTop)
    (herr : -(1 / 2 : ℝ) < liminf (timeAverage (fun s ↦ v s * e s)) atTop) :
    0 < limsup (timeAverage (fun s ↦ (2 * c + e s) * v s)) atTop := by
  obtain ⟨w, hw, htail⟩ := hbranch
  obtain ⟨_, _, havg⟩ := ray_zero_positive_branch hks (zero_lt_one.trans_le hStar)
    hk hk₀ hρ hw htail hv hcontrol
  exact ray_zero_weighted_average_pos_of_timeAverage hStar hc hv he hM hB havg herr

end NLW
