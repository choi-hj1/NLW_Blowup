module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import NLW.Oscillator.IntegralGrowth
import NLW.Oscillator.LinearComparison

/-!
# Parameter differentiation of linear evolution

On a compact time interval, parameter difference quotients converge uniformly to the solution
of the differentiated inhomogeneous equation with zero initial data.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace NLW

private theorem continuousOn_time_slice {F : Type*} [TopologicalSpace F]
    {f : ℝ → ℝ → F} {s t : Set ℝ} {u : ℝ} (hu : u ∈ s)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (s ×ˢ t)) :
    ContinuousOn (f u) t :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hu, hx⟩)

private theorem eventually_norm_sub_le_of_continuousOn_prod
    {F : Type*} [NormedAddCommGroup F] {f : ℝ → ℝ → F} {a b c d u₀ ε : ℝ}
    (hu₀ : u₀ ∈ Icc c d) (hε : 0 < ε)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc c d ×ˢ Icc a b)) :
    ∀ᶠ u in 𝓝[≠] u₀, u ∈ Icc c d → ∀ t ∈ Icc a b, ‖f u t - f u₀ t‖ ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u₀ hδ)] with u hu huc t ht
  simpa only [dist_eq_norm] using
    (hclose (u, t) ⟨huc, ht⟩ (u₀, t) ⟨hu₀, ht⟩
      (by rw [dist_prod_same_right]; exact hu)).le

private theorem eventually_norm_slope_sub_le_of_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → ℝ → F} {a b c d u₀ ε : ℝ} (hu₀ : u₀ ∈ Ioo c d) (hε : 0 < ε)
    (hf : ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun v => f v t) (f' u t) u)
    (hf' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (Icc c d ×ˢ Icc a b)) :
    ∀ᶠ u in 𝓝[≠] u₀, u ∈ Ioo c d →
      ∀ t ∈ Icc a b, ‖slope (fun v => f v t) u₀ u - f' u₀ t‖ ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf') ε hε
  have hne : ∀ᶠ u in 𝓝[≠] u₀, u ≠ u₀ := eventually_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u₀ hδ), hne]
    with u hu hne huc t ht
  have hmv :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => f v t - (v - u₀) • f' u₀ t) (f' := fun v => f' v t - f' u₀ t)
      (fun v hv => by
        apply HasDerivAt.hasDerivWithinAt
        have hlin : HasDerivAt (fun w : ℝ => (w - u₀) • f' u₀ t) (f' u₀ t) v := by
          simpa only [one_smul] using
            (hasDerivAt_id' (x := v)).sub_const u₀ |>.smul_const (f' u₀ t)
        exact (hf v hv.1 t ht).sub hlin)
      (fun v hv => by
        simpa only [dist_eq_norm] using
          (hclose (v, t) ⟨Ioo_subset_Icc_self hv.1, ht⟩ (u₀, t)
            ⟨Ioo_subset_Icc_self hu₀, ht⟩
            (by rw [dist_prod_same_right]; exact hv.2)).le)
      ((convex_Ioo c d).inter (convex_ball u₀ δ))
      (show u₀ ∈ Ioo c d ∩ Metric.ball u₀ δ from ⟨hu₀, Metric.mem_ball_self hδ⟩)
      (show u ∈ Ioo c d ∩ Metric.ball u₀ δ from ⟨huc, hu⟩)
  simp only [sub_self, zero_smul, sub_zero] at hmv
  have hd : u - u₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_module, ← inv_smul_smul₀ hd (f' u₀ t), ← smul_sub, norm_smul, norm_inv]
  have hrem : f u t - (u - u₀) • f' u₀ t - f u₀ t =
      f u t - f u₀ t - (u - u₀) • f' u₀ t := by abel
  rw [hrem] at hmv
  calc
    ‖u - u₀‖⁻¹ * ‖f u t - f u₀ t - (u - u₀) • f' u₀ t‖ ≤
        ‖u - u₀‖⁻¹ * (ε * ‖u - u₀‖) :=
      mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (norm_nonneg _))
    _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd), mul_one]

private theorem norm_bound_of_continuousOn_compact
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] {s : Set X} {f : X → F}
    (hs : IsCompact s) (hf : ContinuousOn f s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hs.bddAbove_image hf.norm
  exact ⟨max M 0, le_max_right _ _, fun x hx =>
    (hM (mem_image_of_mem (fun x => ‖f x‖) hx)).trans (le_max_left _ _)⟩

private theorem integral_norm_le_length_mul
    {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} {a b M : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) :
    (∫ t in a..b, ‖f t‖) ≤ (b - a) * M := by
  calc
    (∫ t in a..b, ‖f t‖) ≤ ∫ _ in a..b, M :=
      intervalIntegral.integral_mono_on hab (hf.norm.intervalIntegrable_of_Icc hab)
        intervalIntegrable_const hM
    _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]

private theorem integral_norm_le_full_interval
    {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    (∫ s in a..t, ‖f s‖) ≤ ∫ s in a..b, ‖f s‖ :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun s => norm_nonneg (f s))
    (hf.norm.intervalIntegrable_of_Icc (ht.1.trans ht.2))

/-- A solution with fixed initial data is differentiable in a scalar parameter at every
time in the closed interval. Its difference quotients converge uniformly there to any
solution of the differentiated equation with zero initial data. The coefficients and their
parameter derivatives are jointly continuous on the parameter-time rectangle, and the
derivative identities are imposed in the interiors of the respective intervals. -/
theorem tendstoUniformlyOn_slope_and_hasDerivAt_of_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b c d u₀ : ℝ} (hab : a ≤ b) (hu₀ : u₀ ∈ Ioo c d)
    {Y g g₁ : ℝ → ℝ → E} {L L₁ : ℝ → ℝ → E →L[ℝ] E}
    {Z : ℝ → E} {y₀ : E}
    (hL : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hL₁ : ContinuousOn (fun p : ℝ × ℝ => L₁ p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hg₁ : ContinuousOn (fun p : ℝ × ℝ => g₁ p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hL' : ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun v => L v t) (L₁ u t) u)
    (hg' : ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun v => g v t) (g₁ u t) u)
    (hY : ∀ u ∈ Icc c d, ContinuousOn (Y u) (Icc a b))
    (hY₀ : ∀ u ∈ Icc c d, Y u a = y₀)
    (hY' : ∀ u ∈ Icc c d, ∀ t ∈ Ioo a b, HasDerivAt (Y u) (L u t (Y u t) + g u t) t)
    (hZ : ContinuousOn Z (Icc a b)) (hZ₀ : Z a = 0)
    (hZ' : ∀ t ∈ Ioo a b,
      HasDerivAt Z (L u₀ t (Z t) + (L₁ u₀ t (Y u₀ t) + g₁ u₀ t)) t) :
    TendstoUniformlyOn (fun u t => slope (fun v => Y v t) u₀ u) Z (𝓝[≠] u₀) (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt (fun u => Y u t) (Z t) u₀ := by
  have hu₀c := Ioo_subset_Icc_self hu₀
  have hLb := continuousOn_time_slice hu₀c hL
  have hgb := continuousOn_time_slice hu₀c hg
  have hYb := hY u₀ hu₀c
  let forcing (t : ℝ) := L₁ u₀ t (Y u₀ t) + g₁ u₀ t
  have hforcing : ContinuousOn forcing (Icc a b) :=
    ((continuousOn_time_slice hu₀c hL₁).clm_apply hYb).add
      (continuousOn_time_slice hu₀c hg₁)
  let M := (‖Y u₀ a‖ + ∫ s in a..b, ‖g u₀ s‖) * Real.exp (∫ s in a..b, ‖L u₀ s‖)
  have hbase_nonneg : 0 ≤ ‖Y u₀ a‖ + ∫ s in a..b, ‖g u₀ s‖ :=
    add_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg_of_forall hab fun s => norm_nonneg (g u₀ s))
  have hM : 0 ≤ M := mul_nonneg hbase_nonneg (Real.exp_pos _).le
  have hYbound (t : ℝ) (ht : t ∈ Icc a b) : ‖Y u₀ t‖ ≤ M := by
    refine (norm_le_mul_exp_integral_of_hasDerivAt_linear hYb hLb hgb (hY' u₀ hu₀c) t ht).trans ?_
    exact mul_le_mul
      (add_le_add_right (integral_norm_le_full_interval hgb ht) _)
      (Real.exp_le_exp.mpr (integral_norm_le_full_interval hLb ht))
      (Real.exp_pos _).le hbase_nonneg
  obtain ⟨K, _, hLbound⟩ :=
    norm_bound_of_continuousOn_compact (isCompact_Icc.prod isCompact_Icc) hL
  let A := (‖Z a‖ + ∫ t in a..b, ‖forcing t‖) * Real.exp (∫ t in a..b, ‖L u₀ t‖)
  have hA : 0 ≤ A :=
    mul_nonneg
      (add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg_of_forall hab fun t => norm_nonneg (forcing t)))
      (Real.exp_pos _).le
  let C := (A + (M + 1)) * (b - a) * Real.exp ((b - a) * K)
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (add_nonneg hA (add_nonneg hM zero_le_one)) (sub_nonneg.mpr hab))
      (Real.exp_pos _).le
  have hlimit : TendstoUniformlyOn (fun u t => slope (fun v => Y v t) u₀ u) Z
      (𝓝[≠] u₀) (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let δ := ε / (C + 1)
    have hCpos : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
    have hδ : 0 < δ := div_pos hε hCpos
    have hsmall : δ * C < ε := by
      calc
        δ * C < δ * (C + 1) :=
          mul_lt_mul_of_pos_left (lt_add_of_pos_right C zero_lt_one) hδ
        _ = ε := div_mul_cancel₀ ε hCpos.ne'
    have hmem : ∀ᶠ u in 𝓝[≠] u₀, u ∈ Ioo c d :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hu₀.1 hu₀.2)
    filter_upwards [hmem, eventually_norm_sub_le_of_continuousOn_prod hu₀c hδ hL,
      eventually_norm_slope_sub_le_of_hasDerivAt hu₀ hδ hL' hL₁,
      eventually_norm_slope_sub_le_of_hasDerivAt hu₀ hδ hg' hg₁]
      with u hui hLclose hLqclose hgqclose t ht
    have hu := Ioo_subset_Icc_self hui
    let Lq (s : ℝ) := slope (fun v => L v s) u₀ u
    let gq (s : ℝ) := slope (fun v => g v s) u₀ u
    let W (s : ℝ) := slope (fun v => Y v s) u₀ u
    let Q (s : ℝ) := Lq s (Y u₀ s) + gq s
    have hLu := continuousOn_time_slice hu hL
    have hW : ContinuousOn W (Icc a b) := by
      simp only [W, slope_def_module]
      exact ((hY u hu).sub hYb).const_smul (u - u₀)⁻¹
    have hQ : ContinuousOn Q (Icc a b) := by
      have hLq : ContinuousOn Lq (Icc a b) := by
        simp only [Lq, slope_def_module]
        exact (hLu.sub hLb).const_smul (u - u₀)⁻¹
      have hgq : ContinuousOn gq (Icc a b) := by
        simp only [gq, slope_def_module]
        exact ((continuousOn_time_slice hu hg).sub
          (continuousOn_time_slice hu₀c hg)).const_smul (u - u₀)⁻¹
      exact (hLq.clm_apply hYb).add hgq
    have hW₀ : W a = 0 := by
      simp only [W, slope_def_module, hY₀ u hu, hY₀ u₀ hu₀c, sub_self, smul_zero]
    have hW' (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt W (L u s (W s) + Q s) s := by
      let q := (u - u₀)⁻¹
      have hraw := ((hY' u hu s hs).sub (hY' u₀ hu₀c s hs)).const_smul q
      have heq : L u s (W s) + Q s =
          q • (L u s (Y u s) + g u s - (L u₀ s (Y u₀ s) + g u₀ s)) := by
        simp only [W, Q, Lq, gq, slope_def_module, map_smul, map_sub]
        change q • (L u s (Y u s) - L u s (Y u₀ s)) +
          (q • (L u s (Y u₀ s) - L u₀ s (Y u₀ s)) + q • (g u s - g u₀ s)) = _
        rw [← smul_add, ← smul_add]
        congr 1
        abel
      rw [heq]
      simp only [W, slope_def_module]
      exact hraw
    have hcoeff := integral_norm_le_length_mul hab (hLu.sub hLb) (hLclose hu)
    have hoperator := integral_norm_le_length_mul hab hLu
      (fun s hs => hLbound (u, s) ⟨hu, hs⟩)
    have herror : (∫ s in a..b, ‖Q s - forcing s‖) ≤ (b - a) * (δ * (M + 1)) := by
      apply integral_norm_le_length_mul hab (hQ.sub hforcing)
      intro s hs
      have heq : Q s - forcing s = (Lq s - L₁ u₀ s) (Y u₀ s) + (gq s - g₁ u₀ s) := by
        change Lq s (Y u₀ s) + gq s - (L₁ u₀ s (Y u₀ s) + g₁ u₀ s) =
          Lq s (Y u₀ s) - L₁ u₀ s (Y u₀ s) + (gq s - g₁ u₀ s)
        abel
      change ‖Q s - forcing s‖ ≤ _
      rw [heq, mul_add, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hgqclose hui s hs))
      exact ((Lq s - L₁ u₀ s).le_opNorm (Y u₀ s)).trans
        (mul_le_mul (hLqclose hui s hs) (hYbound s hs) (norm_nonneg _) hδ.le)
    have hcomparison :=
      norm_sub_le_mul_exp_integral_of_hasDerivAt_linear_inhomogeneous
        hW hZ hLu hLb hQ hforcing hW' hZ' t ht
    rw [dist_comm, dist_eq_norm]
    change ‖W t - Z t‖ < ε
    refine lt_of_le_of_lt ?_ hsmall
    calc
      ‖W t - Z t‖ ≤ (A * (∫ s in a..b, ‖L u s - L u₀ s‖) +
          (∫ s in a..b, ‖Q s - forcing s‖)) * Real.exp (∫ s in a..b, ‖L u s‖) := by
        simpa only [hW₀, hZ₀, sub_zero, norm_zero, zero_add, A] using hcomparison
      _ ≤ (A * ((b - a) * δ) + (b - a) * (δ * (M + 1))) *
          Real.exp ((b - a) * K) :=
        mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hcoeff hA) herror)
          (Real.exp_le_exp.mpr hoperator) (Real.exp_pos _).le
          (add_nonneg (mul_nonneg hA (mul_nonneg (sub_nonneg.mpr hab) hδ.le))
            (mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg hδ.le (add_nonneg hM zero_le_one))))
      _ = δ * C := by dsimp only [C]; ring
  exact ⟨hlimit, fun t ht => hasDerivAt_iff_tendsto_slope.mpr (hlimit.tendsto_at ht)⟩

end NLW
