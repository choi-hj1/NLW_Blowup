module

public import NLW.Scalar.FlowLipschitz
public import NLW.Scalar.TrajectoryLimit
import NLW.Scalar.ActionChoice
import NLW.Scalar.JointSmoothFlow
import Mathlib.Topology.MetricSpace.Bounded

/-! # Complete trajectory limits from weak stationarity

The weak identities for the smooth approximating laws yield weighted marginal
preservation for the complete flows. The cutoff budget then permits the
selection of trajectories along a common locally uniform subsequence.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Smooth weakly stationary probability laws concentrated on a common compact set
produce complete trajectories whose state-action pairs converge along a common
subsequence. The limit remains in the target state set, has joint derivative in the
prescribed convex fiber almost everywhere, and satisfies the logarithmic action
envelope and both signed upper action rate bounds. The budget is stated as a real
integral of the cutoff deficit against each approximating law. -/
theorem exists_trajectory_limit_of_weak_stationarity
    {K J : Set E} {F : E → Set (E × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hJ : IsCompact J)
    (hgraph : IsCompact {p : E × (E × ℝ) | p.1 ∈ K ∧ p.2 ∈ F p.1})
    (hconvex : ∀ x ∈ K, Convex ℝ (F x))
    {μ : ℕ → Measure E} [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j, ∀ᵐ x ∂μ j, x ∈ J)
    {Z : ℕ → E → E} {q : ℕ → E → ℝ} {L : ℝ≥0}
    (hZ : ∀ j, ContDiff ℝ ∞ (Z j)) (hZcompact : ∀ j, HasCompactSupport (Z j))
    (hq : ∀ j, ContDiff ℝ ∞ (q j))
    (hZbound : ∀ j x, ‖Z j x‖ ≤ (L : ℝ)) (hqbound : ∀ j x, |q j x| ≤ (L : ℝ))
    (hweak : ∀ j (f : E → ℝ), ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (Z j x) + q j x * f x ∂μ j) = 0)
    {ε radius T : ℕ → ℝ} {θ : ℕ → E → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hradius : Tendsto radius atTop (𝓝 0))
    (hT : Tendsto T atTop atTop) (hTnonneg : ∀ j, 0 ≤ T j)
    (hθmeas : ∀ j, Measurable (θ j)) (hθ : ∀ j x, θ j x ∈ Icc (0 : ℝ) 1)
    (hout : ∀ j x, ε j ≤ Metric.infDist x K → θ j x = 0)
    (hprojection : ∀ j x (ℓ : (E × ℝ) →L[ℝ] ℝ) (b : ℝ),
      (∀ y ∈ K, dist y x ≤ radius j → ∀ w ∈ F y, ℓ w ≤ b) →
      ℓ (Z j x, q j x) ≤ b + |b| * (1 - θ j x))
    (hbudget : ∀ j, (∫ x, (1 - θ j x) ∂μ j) ≤ pathPenaltyBudget (L : ℝ) (T j)) :
    let Xj := fun j ↦ completeFlow
      (show ContDiff ℝ 1 (Z j) from (hZ j).of_le (by simp)) (hZcompact j)
    ∃ (x : ℕ → E) (σ : ℕ → ℕ) (X : ℝ → E) (I : ℝ → ℝ),
      (∀ j, x j ∈ J) ∧ StrictMono σ ∧ LipschitzWith L (fun t ↦ (X t, I t)) ∧
      TendstoLocallyUniformly (fun j t ↦
        (Xj (σ j) t (x (σ j)), flowAction (Xj (σ j)) (q (σ j)) t (x (σ j))))
        (fun t ↦ (X t, I t)) atTop ∧
      MapsTo X univ K ∧ I 0 = 0 ∧
      (∀ n : ℤ, I n ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2)) ∧
      (∀ᵐ t ∂volume, ∃ v ∈ F (X t), HasDerivAt (fun s ↦ (X s, I s)) v t) ∧
      limsup (fun t ↦ I t / t) atTop ≤ 0 ∧ limsup (fun t ↦ I (-t) / t) atTop ≤ 0 := by
  intro Xj
  let hZ₁ (j : ℕ) : ContDiff ℝ 1 (Z j) := (hZ j).of_le (by simp)
  have hdeficit (j : ℕ) (x : E) : 0 ≤ 1 - θ j x := sub_nonneg.mpr (hθ j x).2
  have hbudget' (j : ℕ) :
      (∫⁻ x, ENNReal.ofReal (1 - θ j x) ∂μ j) ≤
        ENNReal.ofReal (pathPenaltyBudget (L : ℝ) (T j)) := by
    have hm : Measurable (fun x ↦ 1 - θ j x) := measurable_const.sub (hθmeas j)
    have hi : Integrable (fun x ↦ 1 - θ j x) (μ j) := by
      refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hdeficit j x)]
      exact sub_le_self _ (hθ j x).1
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hdeficit j))]
    exact ENNReal.ofReal_le_ofReal (hbudget j)
  have hsample (j : ℕ) :
      ∃ x ∈ J,
        (∀ n : ℤ, flowAction (Xj j) (q j) n x ≤
          Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2)) ∧
        (∀ a b, IntervalIntegrable (fun t ↦ 1 - θ j (Xj j t x)) volume a b) ∧
        (∫ t in Icc (-T j) (T j), (1 - θ j (Xj j t x))) ≤ 1 / (T j + 1) := by
    obtain ⟨x, hx, haction, hint, hpenalty⟩ :=
      exists_sample_action_defect_le_of_stationary_flow (μ := μ j) (X := Xj j)
        (s := univ) hJ (hμ j)
        (contDiff_completeFlow (hZ₁ j) (hZcompact j) (hZ j)) (hq j)
        (completeFlow_zero (hZ₁ j) (hZcompact j))
        (completeFlow_add (hZ₁ j) (hZcompact j))
        (hasDerivAt_completeFlow_zero (hZ₁ j) (hZcompact j))
        (hweak j) (hTnonneg j) L.coe_nonneg (hqbound j)
        (ae_of_all _ fun y ↦ mem_univ y) (hθmeas j) (hθ j) (hbudget' j)
    exact ⟨x, hx.1, haction, hint, hpenalty⟩
  choose x hx haction hint hpenalty using hsample
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hJ.isBounded
  have hXzero (j : ℕ) : ‖Xj j 0 (x j)‖ ≤ B := by
    change ‖completeFlow (hZ₁ j) (hZcompact j) 0 (x j)‖ ≤ B
    rw [completeFlow_zero]
    exact mem_closedBall_zero_iff.mp (hB (hx j))
  obtain ⟨σ, X, I, hσ, hlip, hlim, hmem, hIzero, hInt, hinc, hforward, hbackward⟩ :=
    exists_selected_path_limit_with_inclusion hK hKne hgraph hconvex
      (Xj := fun j t ↦ Xj j t (x j))
      (Ij := fun j t ↦ flowAction (Xj j) (q j) t (x j))
      (fun j ↦ lipschitzWith_completeFlow_flowAction
        (hZ₁ j) (hZcompact j) (hq j).continuous (hZbound j) (hqbound j) (x j))
      hXzero (fun j ↦ flowAction_zero (Xj j) (q j) (x j)) haction
      hε hradius hT (tendsto_pathPenalty_threshold_atTop.comp hT)
      (fun j t ↦ hout j (Xj j t (x j))) (fun j t ↦ hdeficit j (Xj j t (x j))) hint
      hpenalty (by
        intro j t ℓ b hb
        rw [(hasDerivAt_completeFlow_flowAction
          (hZ₁ j) (hZcompact j) (hq j).continuous t (x j)).deriv]
        exact hprojection j _ ℓ b hb)
  exact ⟨x, σ, X, I, hx, hσ, hlip, hlim, hmem, hIzero, hInt, hinc, hforward, hbackward⟩

end NLW
