module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Compactness of Lipschitz paths

A common Lipschitz bound and a bound at time zero give a subsequence converging
uniformly on each compact time set. Closed path constraints and vanishing
pointwise distance to a nonempty compact set pass to the limit.
-/

public section

namespace NLW

open Filter Set
open scoped NNReal Topology

/-- A sequence of real-parameter paths in a finite-dimensional real normed space
with a common Lipschitz constant and bounded values at zero has a subsequence
converging uniformly on every compact time set to a path with the same constant. -/
theorem exists_lipschitz_subseq_tendstoLocallyUniformly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → ℝ → E} {L : ℝ≥0} {B : ℝ}
    (hF : ∀ n, LipschitzWith L (F n)) (hzero : ∀ n, ‖F n 0‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (f : ℝ → E), StrictMono σ ∧ LipschitzWith L f ∧
      TendstoLocallyUniformly (F ∘ σ) f atTop := by
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  have hQ : Dense Q := Rat.denseRange_cast
  let : Countable Q := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  let K (t : Q) : Set E := Metric.closedBall 0 (B + (L : ℝ) * dist t.val 0)
  have hK : IsCompact (univ.pi K) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hmem (n : ℕ) : (fun t : Q ↦ F n t.val) ∈ univ.pi K := by
    intro t _
    apply Metric.mem_closedBall.mpr
    calc
      dist (F n t.val) 0 ≤ dist (F n t.val) (F n 0) + dist (F n 0) 0 :=
        dist_triangle _ _ _
      _ ≤ (L : ℝ) * dist t.val 0 + B :=
        add_le_add ((hF n).dist_le_mul _ _) (by simpa only [dist_zero_right] using hzero n)
      _ = B + (L : ℝ) * dist t.val 0 := add_comm _ _
  obtain ⟨g, _, σ, hσ, hg⟩ := hK.tendsto_subseq hmem
  have hpoint (t : Q) : Tendsto (fun n ↦ F (σ n) t.val) atTop (𝓝 (g t)) :=
    tendsto_pi_nhds.mp hg t
  have hglip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    exact le_of_tendsto ((hpoint x).dist (hpoint y))
      (Eventually.of_forall fun n ↦ (hF (σ n)).dist_le_mul x.val y.val)
  have hfl : LipschitzWith L (hQ.extend g) := hQ.lipschitzWith_extend hglip
  refine ⟨σ, hQ.extend g, hσ, hfl, Metric.tendstoLocallyUniformly_iff.mpr ?_⟩
  intro ε hε x
  let δ : ℝ := ε / (6 * ((L : ℝ) + 1))
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hden : 0 < 6 * ((L : ℝ) + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hL zero_lt_one)
  have hδ : 0 < δ := div_pos hε hden
  have hscale : (L : ℝ) * δ ≤ ε / 6 := by
    calc
      (L : ℝ) * δ ≤ ((L : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 6 := by
        dsimp [δ]
        rw [div_mul_eq_div_div, mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos hL zero_lt_one).ne']
  obtain ⟨q, hq, hxq⟩ := hQ.exists_dist_lt x hδ
  let t : Q := ⟨q, hq⟩
  have hval : hQ.extend g q = g t := hQ.extend_eq hglip.continuous t
  refine ⟨Metric.ball q δ, Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hxq), ?_⟩
  filter_upwards [(hpoint t).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 from
    div_pos hε (by norm_num)))] with n hn y hy
  have hnear : (L : ℝ) * dist y q ≤ ε / 6 :=
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le hL).trans hscale
  have hleft : dist (hQ.extend g y) (hQ.extend g q) ≤ ε / 6 :=
    (hfl.dist_le_mul y q).trans hnear
  have hright : dist (F (σ n) q) (F (σ n) y) ≤ ε / 6 := by
    rw [dist_comm]
    exact ((hF (σ n)).dist_le_mul y q).trans hnear
  have hmiddle : dist (hQ.extend g q) (F (σ n) q) < ε / 3 := by
    rw [hval, dist_comm]
    exact Metric.mem_ball.mp hn
  change dist (hQ.extend g y) (F (σ n) y) < ε
  calc
    dist (hQ.extend g y) (F (σ n) y) ≤
        dist (hQ.extend g y) (hQ.extend g q) +
        dist (hQ.extend g q) (F (σ n) q) + dist (F (σ n) q) (F (σ n) y) :=
      dist_triangle4 _ _ _ _
    _ < ε := by linarith only [hleft, hmiddle, hright, hε]

/-- A closed condition in the pointwise topology holds at a locally uniform
limit if it holds eventually along the convergent family. -/
theorem path_mem_closed_of_tendstoLocallyUniformly
    {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → E} {f : ℝ → E} {S : Set (ℝ → E)} (hS : IsClosed S)
    (h : TendstoLocallyUniformly F f l) (hmem : ∀ᶠ n in l, F n ∈ S) :
    f ∈ S :=
  hS.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun t ↦ h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t))
    hmem

/-- If the distance of a sequence of path values to a nonempty compact set
tends to zero at a fixed time, the locally uniform subsequential limit at that
time belongs to the compact set. -/
theorem path_mem_compact_of_tendstoLocallyUniformly_of_infDist
    {E : Type*} [MetricSpace E] {F : ℕ → ℝ → E} {f : ℝ → E} {σ : ℕ → ℕ}
    (hσ : StrictMono σ) (h : TendstoLocallyUniformly (F ∘ σ) f atTop)
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) {t : ℝ}
    (hdist : Tendsto (fun n ↦ Metric.infDist (F n t) K) atTop (𝓝 0)) :
    f t ∈ K := by
  have ht : Tendsto (fun n ↦ F (σ n) t) atTop (𝓝 (f t)) :=
    h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)
  exact (hK.isClosed.mem_iff_infDist_zero hKne).2
    (tendsto_nhds_unique ((Metric.continuous_infDist_pt K).continuousAt.tendsto.comp ht)
      (hdist.comp hσ.tendsto_atTop))

end NLW
