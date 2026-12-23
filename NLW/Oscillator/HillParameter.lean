module

public import NLW.Oscillator.HillFundamental
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import NLW.Oscillator.LinearEvolution
import NLW.Oscillator.LinearParameter
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Parameter derivatives of the Hill evolution

The potential, initial time, and initial phase are held fixed. The parameter derivatives
are constructed by solving global inhomogeneous linear equations with zero initial phase.
-/

public section

open Set Filter
open scoped Topology

namespace NLW

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a : ℝ} {L L₁ : ℝ → ℝ → E →L[ℝ] E} {g g₁ Y Z : ℝ → ℝ → E} {y₀ : E}

private theorem uniform_forward
    (hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2))
    (hL₁ : Continuous (fun p : ℝ × ℝ => L₁ p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (hg₁ : Continuous (fun p : ℝ × ℝ => g₁ p.1 p.2))
    (hL' : ∀ u t, HasDerivAt (fun v => L v t) (L₁ u t) u)
    (hg' : ∀ u t, HasDerivAt (fun v => g v t) (g₁ u t) u)
    (hY₀ : ∀ u, Y u a = y₀) (hZ₀ : ∀ u, Z u a = 0)
    (hY : ∀ u t, HasDerivAt (Y u) (L u t (Y u t) + g u t) t)
    (hZ : ∀ u t, HasDerivAt (Z u) (L u t (Z u t) + (L₁ u t (Y u t) + g₁ u t)) t)
    (u : ℝ) {b : ℝ} (hab : a ≤ b) :
    TendstoUniformlyOn (fun v t => slope (fun w => Y w t) u v) (Z u) (𝓝[≠] u) (Icc a b) := by
  have hu : u ∈ Ioo (u - 1) (u + 1) :=
    ⟨sub_lt_self _ zero_lt_one, lt_add_of_pos_right _ zero_lt_one⟩
  exact (tendstoUniformlyOn_slope_and_hasDerivAt_of_linear hab hu
    hL.continuousOn hg.continuousOn hL₁.continuousOn hg₁.continuousOn
    (fun v _ t _ => hL' v t) (fun v _ t _ => hg' v t)
    (fun v _ => (fun t _ => (hY v t).continuousAt.continuousWithinAt)) (fun v _ => hY₀ v)
    (fun v _ t _ => hY v t) (fun t _ => (hZ u t).continuousAt.continuousWithinAt) (hZ₀ u)
    (fun t _ => hZ u t)).1

private theorem uniform_on_Icc
    (hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2))
    (hL₁ : Continuous (fun p : ℝ × ℝ => L₁ p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (hg₁ : Continuous (fun p : ℝ × ℝ => g₁ p.1 p.2))
    (hL' : ∀ u t, HasDerivAt (fun v => L v t) (L₁ u t) u)
    (hg' : ∀ u t, HasDerivAt (fun v => g v t) (g₁ u t) u)
    (hY₀ : ∀ u, Y u a = y₀) (hZ₀ : ∀ u, Z u a = 0)
    (hY : ∀ u t, HasDerivAt (Y u) (L u t (Y u t) + g u t) t)
    (hZ : ∀ u t, HasDerivAt (Z u) (L u t (Z u t) + (L₁ u t (Y u t) + g₁ u t)) t)
    (u : ℝ) {l r : ℝ} (hla : l ≤ a) (har : a ≤ r) :
    TendstoUniformlyOn (fun v t => slope (fun w => Y w t) u v) (Z u) (𝓝[≠] u) (Icc l r) := by
  have hrev : Continuous (fun p : ℝ × ℝ => (p.1, -p.2)) :=
    continuous_fst.prodMk continuous_snd.neg
  have hback := uniform_forward (a := -a)
    (L := fun v t => -L v (-t)) (L₁ := fun v t => -L₁ v (-t))
    (g := fun v t => -g v (-t)) (g₁ := fun v t => -g₁ v (-t))
    (Y := fun v t => Y v (-t)) (Z := fun v t => Z v (-t))
    (hL.comp hrev).neg (hL₁.comp hrev).neg (hg.comp hrev).neg (hg₁.comp hrev).neg
    (fun v t => (hL' v (-t)).neg) (fun v t => (hg' v (-t)).neg)
    (fun v => by simpa only [neg_neg] using hY₀ v)
    (fun v => by simpa only [neg_neg] using hZ₀ v)
    (fun v t => by
      simpa only [Function.comp_def, neg_one_smul, neg_add_rev, add_comm,
        neg_apply] using (hY v (-t)).scomp t (hasDerivAt_neg t))
    (fun v t => by
      simpa only [Function.comp_def, neg_one_smul, neg_add, neg_apply]
        using (hZ v (-t)).scomp t (hasDerivAt_neg t))
    u (neg_le_neg hla)
  have hfwd := uniform_forward hL hL₁ hg hg₁ hL' hg' hY₀ hZ₀ hY hZ u har
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hback ε hε,
    Metric.tendstoUniformlyOn_iff.mp hfwd ε hε] with v hvb hvf t ht
  rcases le_total t a with hta | hat
  · simpa only [neg_neg] using hvb (-t) ⟨neg_le_neg hta, neg_le_neg ht.1⟩
  · exact hvf t ⟨hat, ht.2⟩

omit [CompleteSpace E] in
private theorem uniform_solution_forward
    (hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (hY₀ : ∀ u, Y u a = y₀)
    (hY : ∀ u t, HasDerivAt (Y u) (L u t (Y u t) + g u t) t)
    (u b : ℝ) :
    TendstoUniformlyOn Y (Y u) (𝓝 u) (Icc a b) := by
  let s : Set (ℝ × ℝ) := Icc (u - 1) (u + 1) ×ˢ Icc a b
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have huc : u ∈ Icc (u - 1) (u + 1) :=
    ⟨sub_le_self _ zero_le_one, le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuousOn hL.continuousOn
  let F (q : ℝ × ℝ) := (L q.1 q.2 - L u q.2) (Y u q.2) + (g q.1 q.2 - g u q.2)
  have hF : Continuous F := by
    have hpair : Continuous (fun q : ℝ × ℝ => (u, q.2)) :=
      continuous_const.prodMk continuous_snd
    have htime : Continuous (Y u) :=
      continuous_iff_continuousAt.mpr fun t => (hY u t).continuousAt
    exact ((hL.sub (hL.comp hpair)).clm_apply (htime.comp continuous_snd)).add
      (hg.sub (hg.comp hpair))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), gronwallBound 0 (max K 0) δ (b - a) < ε := by
    have hc := (gronwallBound_continuous_ε 0 (max K 0) (b - a)).continuousAt (x := 0)
    exact hc.eventually_lt continuousAt_const (by simpa only [gronwallBound_ε0_δ0] using hε)
  obtain ⟨δ, hδ, hδb⟩ := (Metric.eventually_nhds_iff.mp hsmall)
  let η := δ / 2
  have hη : 0 < η := half_pos hδ
  obtain ⟨ρ, hρ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hs.uniformContinuousOn_of_continuous hF.continuousOn) η hη
  have hparam : Icc (u - 1) (u + 1) ∈ 𝓝 u :=
    Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [hparam, Metric.ball_mem_nhds u hρ] with v hv hvρ t ht
  have hforce (z : ℝ) (hz : z ∈ Icc a b) : ‖F (v, z)‖ ≤ η := by
    have h := hclose (v, z) ⟨hv, hz⟩ (u, z) ⟨huc, hz⟩
      (by rw [dist_prod_same_right]; exact hvρ)
    have hz₀ : F (u, z) = 0 := by simp only [F, sub_self, zero_apply, add_zero]
    simpa only [dist_eq_norm, hz₀, sub_zero] using h.le
  let D (z : ℝ) := Y v z - Y u z
  have hD (z : ℝ) : HasDerivAt D (L v z (D z) + F (v, z)) z := by
    refine ((hY v z).sub (hY u z)).congr_deriv ?_
    simp only [D, F, map_sub, sub_apply]
    abel
  have hD₀ : ‖D a‖ ≤ 0 := by simp only [D, hY₀, sub_self, norm_zero, le_refl]
  have hB := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun z _ => (hD z).continuousAt.continuousWithinAt)
    (fun z _ => (hD z).hasDerivWithinAt) hD₀
    (K := max K 0) (ε := η) (b := b) (fun z hz => by
      have hzc := Ico_subset_Icc_self hz
      have hvz : (v, z) ∈ s := ⟨hv, hzc⟩
      have hKv : ‖L v z‖ ≤ max K 0 := (hK (v, z) hvz).trans (le_max_left _ _)
      exact (norm_add_le _ _).trans <| add_le_add
        (((L v z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hKv (norm_nonneg _)))
        (hforce z hzc)) t ht
  have hηb : gronwallBound 0 (max K 0) η (b - a) < ε :=
    hδb (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; exact half_lt_self hδ)
  rw [dist_eq_norm, norm_sub_rev]
  exact hB.trans_lt (((gronwallBound_mono le_rfl hη.le (le_max_right K 0))
    (sub_le_sub_right ht.2 a)).trans_lt hηb)

omit [CompleteSpace E] in
private theorem continuous_solution_joint
    (hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (hY₀ : ∀ u, Y u a = y₀)
    (hY : ∀ u t, HasDerivAt (Y u) (L u t (Y u t) + g u t) t) :
    Continuous (fun q : ℝ × ℝ => Y q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u, t⟩
  let l := min a t - 1
  let r := max a t + 1
  have ht : Icc l r ∈ 𝓝 t := Icc_mem_nhds
    ((sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _))
    ((le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  have hrev : Continuous (fun q : ℝ × ℝ => (q.1, -q.2)) :=
    continuous_fst.prodMk continuous_snd.neg
  have hb := uniform_solution_forward (a := -a)
    (L := fun v z => -L v (-z)) (g := fun v z => -g v (-z)) (Y := fun v z => Y v (-z))
    (hL.comp hrev).neg (hg.comp hrev).neg
    (fun v => by simpa only [neg_neg] using hY₀ v) (fun v z => by
      simpa only [Function.comp_def, neg_one_smul, neg_add, neg_apply] using
        (hY v (-z)).scomp z (hasDerivAt_neg z)) u (-l)
  have hf := uniform_solution_forward hL hg hY₀ hY u r
  have hnear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ v in 𝓝 u, ∀ z ∈ Icc l r, dist (Y u z) (Y v z) < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hb ε hε,
      Metric.tendstoUniformlyOn_iff.mp hf ε hε] with v hvb hvf z hz
    rcases le_total z a with hza | haz
    · simpa only [neg_neg] using hvb (-z) ⟨neg_le_neg hza, neg_le_neg hz.1⟩
    · exact hvf z ⟨haz, hz.2⟩
  have hc : ContinuousAt (fun q : ℝ × ℝ => Y u q.2) (u, t) :=
    (hY u t).continuousAt.comp continuous_snd.continuousAt
  change Tendsto (fun q : ℝ × ℝ => Y q.1 q.2) (𝓝 (u, t)) (𝓝 (Y u t))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [continuous_fst.continuousAt.eventually (hnear (ε / 2) (half_pos hε)),
    continuous_snd.continuousAt.eventually ht, Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε)]
      with q hq hqt hq'
  have hdiff := dist_triangle (Y q.1 q.2) (Y u q.2) (Y u t)
  rw [dist_comm (Y q.1 q.2) (Y u q.2)] at hdiff
  exact hdiff.trans_lt ((add_lt_add (hq q.2 hqt) hq').trans_eq (add_halves ε))

end Linear

private theorem hasDerivAt_of_uniform_slope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a u : ℝ} {Y : ℝ → ℝ → E} {Z : ℝ → E}
    (h : ∀ {l r}, l ≤ a → a ≤ r →
      TendstoUniformlyOn (fun v t => slope (fun w => Y w t) u v) Z (𝓝[≠] u) (Icc l r))
    (t : ℝ) : HasDerivAt (fun v => Y v t) (Z t) u :=
  hasDerivAt_iff_tendsto_slope.mpr
    ((h (min_le_left a t) (le_max_left a t)).tendsto_at ⟨min_le_right a t, le_max_right a t⟩)

/-- The first frequency derivative of the Hill generator. -/
@[expose] noncomputable def hillGeneratorParamDeriv (u : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-(2 * u)) • ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- The constant second frequency derivative of the Hill generator. -/
@[expose] noncomputable def hillGeneratorParamDerivTwo :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-2 : ℝ) • ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- The first generator derivative acts only on the acceleration. -/
theorem hill_generator_param_deriv_apply (u : ℝ) (p : ℝ × ℝ) :
    hillGeneratorParamDeriv u p = (0, -(2 * u * p.1)) := by
  simp only [hillGeneratorParamDeriv, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply, Prod.smul_mk,
    smul_eq_mul, mul_zero, neg_mul]

/-- The second generator derivative acts only on the acceleration. -/
theorem hill_generator_param_deriv_two_apply (p : ℝ × ℝ) :
    hillGeneratorParamDerivTwo p = (0, -(2 * p.1)) := by
  simp only [hillGeneratorParamDerivTwo, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply, Prod.smul_mk,
    smul_eq_mul, mul_zero, neg_mul]

/-- The Hill generator is differentiable in operator norm at every frequency. -/
theorem hasDerivAt_hillGenerator_param (u w : ℝ) :
    HasDerivAt (fun v => hillGenerator v w) (hillGeneratorParamDeriv u) u := by
  unfold hillGenerator hillGeneratorParamDeriv
  have h : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 u
  exact (((h.add_const w).neg.smul_const _).const_add _)

/-- The operator-norm derivative of the first generator derivative is constant. -/
theorem hasDerivAt_hillGeneratorParamDeriv (u : ℝ) :
    HasDerivAt hillGeneratorParamDeriv hillGeneratorParamDerivTwo u := by
  unfold hillGeneratorParamDeriv hillGeneratorParamDerivTwo
  simpa only [mul_one, Pi.neg_apply] using (((hasDerivAt_id' u).const_mul 2).neg.smul_const
    ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))

variable {W : ℝ → ℝ} (hW : Continuous W) (a : ℝ) (p : ℝ × ℝ)

private theorem continuous_hill_generator_joint (hW : Continuous W) :
    Continuous (fun q : ℝ × ℝ => hillGenerator q.1 (W q.2)) := by
  unfold hillGenerator
  exact continuous_const.add
    (((continuous_fst.pow 2).add (hW.comp continuous_snd)).neg.smul continuous_const)

private theorem continuous_hill_generator_param_deriv :
    Continuous hillGeneratorParamDeriv :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_hillGeneratorParamDeriv u).continuousAt

private noncomputable def hillForced (u : ℝ) (g : ℝ → ℝ × ℝ) (hg : Continuous g) :
    ℝ → ℝ × ℝ :=
  (existsUnique_global_affine_ode (continuous_hill_generator u hW) hg a (0 : ℝ × ℝ)).exists.choose

private theorem hill_forced_initial (u : ℝ) (g : ℝ → ℝ × ℝ) (hg : Continuous g) :
    hillForced hW a u g hg a = 0 :=
  (existsUnique_global_affine_ode (continuous_hill_generator u hW) hg a (0 : ℝ × ℝ)).exists.choose_spec.1

private theorem hasDerivAt_hillForced (u : ℝ) (g : ℝ → ℝ × ℝ) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (hillForced hW a u g hg)
      (hillGenerator u (W t) (hillForced hW a u g hg t) + g t) t :=
  (existsUnique_global_affine_ode (continuous_hill_generator u hW) hg a (0 : ℝ × ℝ)).exists.choose_spec.2 t

private theorem continuous_hillSolution_time (u : ℝ) : Continuous (hillSolution u hW a p) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_hillSolution hW p t).continuousAt

/-- The first frequency variation, constructed by forced linear evolution through the zero state. -/
noncomputable def hillSolutionParamDeriv (u : ℝ) : ℝ → ℝ × ℝ :=
  hillForced hW a u (fun t => hillGeneratorParamDeriv u (hillSolution u hW a p t))
    ((hillGeneratorParamDeriv u).continuous.comp (continuous_hillSolution_time hW a p u))

/-- The first variation has zero initial phase. -/
@[simp] theorem hill_solution_param_deriv_initial (u : ℝ) :
    hillSolutionParamDeriv hW a p u a = 0 :=
  hill_forced_initial hW a u _ _

/-- The first frequency variation solves the differentiated Hill system at every time. -/
theorem hasDerivAt_hillSolutionParamDeriv_time (u t : ℝ) :
    HasDerivAt (hillSolutionParamDeriv hW a p u)
      (hillGenerator u (W t) (hillSolutionParamDeriv hW a p u t) +
        hillGeneratorParamDeriv u (hillSolution u hW a p t)) t :=
  hasDerivAt_hillForced hW a u _ _ t

/-- The first variation is continuous in time. -/
theorem continuous_hillSolutionParamDeriv_time (u : ℝ) :
    Continuous (hillSolutionParamDeriv hW a p u) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_hillSolutionParamDeriv_time hW a p u t).continuousAt

/-- Frequency difference quotients converge uniformly on compact intervals containing
the initial time, with either time direction allowed. -/
theorem tendstoUniformlyOn_slope_hillSolution (u : ℝ) {l r : ℝ} (hla : l ≤ a) (har : a ≤ r) :
    TendstoUniformlyOn (fun v t => slope (fun w => hillSolution w hW a p t) u v)
      (hillSolutionParamDeriv hW a p u) (𝓝[≠] u) (Icc l r) := by
  refine uniform_on_Icc (g := fun _ _ => 0) (g₁ := fun _ _ => 0)
    (continuous_hill_generator_joint hW)
    (continuous_hill_generator_param_deriv.comp continuous_fst)
    continuous_const continuous_const
    (fun v t => hasDerivAt_hillGenerator_param v (W t)) (fun v _ => hasDerivAt_const v 0)
    (fun v => hill_solution_initial (u := v) hW p) (hill_solution_param_deriv_initial hW a p)
    (fun v t => ?_) (fun v t => ?_) u hla har
  · simpa only [add_zero] using hasDerivAt_hillSolution (u := v) (a := a) hW p t
  · simpa only [add_zero] using hasDerivAt_hillSolutionParamDeriv_time hW a p v t

/-- The first variation is the actual frequency derivative, at every real frequency and time. -/
theorem hasDerivAt_hillSolution_param (u t : ℝ) :
    HasDerivAt (fun v => hillSolution v hW a p t) (hillSolutionParamDeriv hW a p u t) u :=
  hasDerivAt_of_uniform_slope (tendstoUniformlyOn_slope_hillSolution hW a p u) t

/-- The global Hill trajectory is jointly continuous in frequency and time. -/
theorem continuous_hillSolution_joint :
    Continuous (fun q : ℝ × ℝ => hillSolution q.1 hW a p q.2) :=
  continuous_solution_joint (g := fun _ _ => 0) (continuous_hill_generator_joint hW)
    continuous_const (fun u => hill_solution_initial (u := u) hW p) (fun u t => by
      simpa only [add_zero] using hasDerivAt_hillSolution (u := u) (a := a) hW p t)

/-- The first variation is jointly continuous in frequency and time. -/
theorem continuous_hillSolutionParamDeriv_joint :
    Continuous (fun q : ℝ × ℝ => hillSolutionParamDeriv hW a p q.1 q.2) :=
  continuous_solution_joint (continuous_hill_generator_joint hW)
    ((continuous_hill_generator_param_deriv.comp continuous_fst).clm_apply
      (continuous_hillSolution_joint hW a p))
    (hill_solution_param_deriv_initial hW a p) (hasDerivAt_hillSolutionParamDeriv_time hW a p)

private theorem continuous_hillSecond_forcing (u : ℝ) :
    Continuous (fun t => (2 : ℝ) • hillGeneratorParamDeriv u (hillSolutionParamDeriv hW a p u t) +
      hillGeneratorParamDerivTwo (hillSolution u hW a p t)) := by
  exact ((continuous_const (y := hillGeneratorParamDeriv u) |>.clm_apply
    (continuous_hillSolutionParamDeriv_time hW a p u)).const_smul (2 : ℝ)).add
    (continuous_const (y := hillGeneratorParamDerivTwo) |>.clm_apply
      (continuous_hillSolution_time hW a p u))

/-- The second frequency variation, constructed by forced linear evolution. -/
noncomputable def hillSolutionParamDerivTwo (u : ℝ) : ℝ → ℝ × ℝ :=
  hillForced hW a u
    (fun t => (2 : ℝ) • hillGeneratorParamDeriv u (hillSolutionParamDeriv hW a p u t) +
      hillGeneratorParamDerivTwo (hillSolution u hW a p t))
    (continuous_hillSecond_forcing hW a p u)

/-- The second variation has zero initial phase. -/
@[simp] theorem hill_solution_param_deriv_two_initial (u : ℝ) :
    hillSolutionParamDerivTwo hW a p u a = 0 :=
  hill_forced_initial hW a u _ _

/-- The second variation satisfies the twice-differentiated Hill system at every time. -/
theorem hasDerivAt_hillSolutionParamDerivTwo_time (u t : ℝ) :
    HasDerivAt (hillSolutionParamDerivTwo hW a p u)
      (hillGenerator u (W t) (hillSolutionParamDerivTwo hW a p u t) +
        ((2 : ℝ) • hillGeneratorParamDeriv u (hillSolutionParamDeriv hW a p u t) +
          hillGeneratorParamDerivTwo (hillSolution u hW a p t))) t :=
  hasDerivAt_hillForced hW a u _ _ t

/-- The second variation is continuous in time. -/
theorem continuous_hillSolutionParamDerivTwo_time (u : ℝ) :
    Continuous (hillSolutionParamDerivTwo hW a p u) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_hillSolutionParamDerivTwo_time hW a p u t).continuousAt

/-- Difference quotients of the first variation converge uniformly to the second variation. -/
theorem tendstoUniformlyOn_slope_hillSolutionParamDeriv (u : ℝ) {l r : ℝ}
    (hla : l ≤ a) (har : a ≤ r) :
    TendstoUniformlyOn (fun v t => slope (fun w => hillSolutionParamDeriv hW a p w t) u v)
      (hillSolutionParamDerivTwo hW a p u) (𝓝[≠] u) (Icc l r) := by
  refine uniform_on_Icc
    (g := fun v t => hillGeneratorParamDeriv v (hillSolution v hW a p t))
    (g₁ := fun v t => hillGeneratorParamDerivTwo (hillSolution v hW a p t) +
      hillGeneratorParamDeriv v (hillSolutionParamDeriv hW a p v t))
    (continuous_hill_generator_joint hW)
    (continuous_hill_generator_param_deriv.comp continuous_fst)
    ((continuous_hill_generator_param_deriv.comp continuous_fst).clm_apply
      (continuous_hillSolution_joint hW a p))
    ?_ (fun v t => hasDerivAt_hillGenerator_param v (W t))
    (fun v t => (hasDerivAt_hillGeneratorParamDeriv v).clm_apply
      (hasDerivAt_hillSolution_param hW a p v t))
    (hill_solution_param_deriv_initial hW a p) (hill_solution_param_deriv_two_initial hW a p)
    (hasDerivAt_hillSolutionParamDeriv_time hW a p) ?_ u hla har
  · exact (hillGeneratorParamDerivTwo.continuous.comp (continuous_hillSolution_joint hW a p)).add
      ((continuous_hill_generator_param_deriv.comp continuous_fst).clm_apply
        (continuous_hillSolutionParamDeriv_joint hW a p))
  · intro v t
    refine (hasDerivAt_hillSolutionParamDerivTwo_time hW a p v t).congr_deriv ?_
    rw [two_smul]
    abel

/-- The second variation is the actual derivative of the first variation. -/
theorem hasDerivAt_hillSolutionParamDeriv_param (u t : ℝ) :
    HasDerivAt (fun v => hillSolutionParamDeriv hW a p v t) (hillSolutionParamDerivTwo hW a p u t) u :=
  hasDerivAt_of_uniform_slope (tendstoUniformlyOn_slope_hillSolutionParamDeriv hW a p u) t

/-- The second variation is jointly continuous in frequency and time. -/
theorem continuous_hillSolutionParamDerivTwo_joint :
    Continuous (fun q : ℝ × ℝ => hillSolutionParamDerivTwo hW a p q.1 q.2) := by
  refine continuous_solution_joint (continuous_hill_generator_joint hW) ?_
    (hill_solution_param_deriv_two_initial hW a p) (hasDerivAt_hillSolutionParamDerivTwo_time hW a p)
  exact (((continuous_hill_generator_param_deriv.comp continuous_fst).clm_apply
    (continuous_hillSolutionParamDeriv_joint hW a p)).const_smul (2 : ℝ)).add
    (hillGeneratorParamDerivTwo.continuous.comp (continuous_hillSolution_joint hW a p))

private theorem continuous_hillThird_forcing (u : ℝ) :
    Continuous (fun t => (3 : ℝ) • hillGeneratorParamDeriv u (hillSolutionParamDerivTwo hW a p u t) +
      (3 : ℝ) • hillGeneratorParamDerivTwo (hillSolutionParamDeriv hW a p u t)) := by
  exact ((continuous_const (y := hillGeneratorParamDeriv u) |>.clm_apply
    (continuous_hillSolutionParamDerivTwo_time hW a p u)).const_smul (3 : ℝ)).add
    ((continuous_const (y := hillGeneratorParamDerivTwo) |>.clm_apply
      (continuous_hillSolutionParamDeriv_time hW a p u)).const_smul (3 : ℝ))

/-- The third frequency variation, constructed by forced linear evolution. -/
noncomputable def hillSolutionParamDerivThree (u : ℝ) : ℝ → ℝ × ℝ :=
  hillForced hW a u
    (fun t => (3 : ℝ) • hillGeneratorParamDeriv u (hillSolutionParamDerivTwo hW a p u t) +
      (3 : ℝ) • hillGeneratorParamDerivTwo (hillSolutionParamDeriv hW a p u t))
    (continuous_hillThird_forcing hW a p u)

/-- The third variation has zero initial phase. -/
@[simp] theorem hill_solution_param_deriv_three_initial (u : ℝ) :
    hillSolutionParamDerivThree hW a p u a = 0 :=
  hill_forced_initial hW a u _ _

/-- The third variation satisfies the three-times-differentiated Hill system at every time. -/
theorem hasDerivAt_hillSolutionParamDerivThree_time (u t : ℝ) :
    HasDerivAt (hillSolutionParamDerivThree hW a p u)
      (hillGenerator u (W t) (hillSolutionParamDerivThree hW a p u t) +
        ((3 : ℝ) • hillGeneratorParamDeriv u (hillSolutionParamDerivTwo hW a p u t) +
          (3 : ℝ) • hillGeneratorParamDerivTwo (hillSolutionParamDeriv hW a p u t))) t :=
  hasDerivAt_hillForced hW a u _ _ t

/-- The third variation is jointly continuous in frequency and time. -/
theorem continuous_hillSolutionParamDerivThree_joint :
    Continuous (fun q : ℝ × ℝ => hillSolutionParamDerivThree hW a p q.1 q.2) := by
  refine continuous_solution_joint (continuous_hill_generator_joint hW) ?_
    (hill_solution_param_deriv_three_initial hW a p)
    (hasDerivAt_hillSolutionParamDerivThree_time hW a p)
  exact (((continuous_hill_generator_param_deriv.comp continuous_fst).clm_apply
    (continuous_hillSolutionParamDerivTwo_joint hW a p)).const_smul (3 : ℝ)).add
    ((hillGeneratorParamDerivTwo.continuous.comp
      (continuous_hillSolutionParamDeriv_joint hW a p)).const_smul (3 : ℝ))

/-- Difference quotients of the second variation converge uniformly to the third variation. -/
theorem tendstoUniformlyOn_slope_hillSolutionParamDerivTwo (u : ℝ) {l r : ℝ}
    (hla : l ≤ a) (har : a ≤ r) :
    TendstoUniformlyOn (fun v t => slope (fun w => hillSolutionParamDerivTwo hW a p w t) u v)
      (hillSolutionParamDerivThree hW a p u) (𝓝[≠] u) (Icc l r) := by
  have hfirst := continuous_hillSolutionParamDeriv_joint hW a p
  have hsecond := continuous_hillSolutionParamDerivTwo_joint hW a p
  have hB := continuous_hill_generator_param_deriv.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  refine uniform_on_Icc
    (g := fun v t => (2 : ℝ) • hillGeneratorParamDeriv v (hillSolutionParamDeriv hW a p v t) +
      hillGeneratorParamDerivTwo (hillSolution v hW a p t))
    (g₁ := fun v t => (2 : ℝ) •
      (hillGeneratorParamDerivTwo (hillSolutionParamDeriv hW a p v t) +
        hillGeneratorParamDeriv v (hillSolutionParamDerivTwo hW a p v t)) +
      hillGeneratorParamDerivTwo (hillSolutionParamDeriv hW a p v t))
    (continuous_hill_generator_joint hW) hB
    (((hB.clm_apply hfirst).const_smul (2 : ℝ)).add
      (hillGeneratorParamDerivTwo.continuous.comp (continuous_hillSolution_joint hW a p)))
    (((((hillGeneratorParamDerivTwo.continuous.comp hfirst).add
      (hB.clm_apply hsecond))).const_smul (2 : ℝ)).add
      (hillGeneratorParamDerivTwo.continuous.comp hfirst))
    (fun v t => hasDerivAt_hillGenerator_param v (W t)) ?_
    (hill_solution_param_deriv_two_initial hW a p) (hill_solution_param_deriv_three_initial hW a p)
    (hasDerivAt_hillSolutionParamDerivTwo_time hW a p) ?_ u hla har
  · intro v t
    have h₁ := (hasDerivAt_hillGeneratorParamDeriv v).clm_apply
      (hasDerivAt_hillSolutionParamDeriv_param hW a p v t)
    have h₂ := (hasDerivAt_const v hillGeneratorParamDerivTwo).clm_apply
      (hasDerivAt_hillSolution_param hW a p v t)
    rw [zero_apply, zero_add] at h₂
    exact (h₁.const_smul (2 : ℝ)).add h₂
  · intro v t
    refine (hasDerivAt_hillSolutionParamDerivThree_time hW a p v t).congr_deriv ?_
    rw [show (3 : ℝ) = 2 + 1 by norm_num]
    simp only [add_smul, one_smul, two_smul]
    abel

/-- The third variation is the actual derivative of the second variation. -/
theorem hasDerivAt_hillSolutionParamDerivTwo_param (u t : ℝ) :
    HasDerivAt (fun v => hillSolutionParamDerivTwo hW a p v t)
      (hillSolutionParamDerivThree hW a p u t) u :=
  hasDerivAt_of_uniform_slope (tendstoUniformlyOn_slope_hillSolutionParamDerivTwo hW a p u) t

/-- The first iterated frequency derivative is the first variation. -/
theorem iteratedDeriv_one_hillSolution_param (t : ℝ) :
    iteratedDeriv 1 (fun u => hillSolution u hW a p t) =
      fun u => hillSolutionParamDeriv hW a p u t := by
  rw [iteratedDeriv_one]
  exact funext fun u => (hasDerivAt_hillSolution_param hW a p u t).deriv

/-- The second iterated frequency derivative is the second variation. -/
theorem iteratedDeriv_two_hillSolution_param (t : ℝ) :
    iteratedDeriv 2 (fun u => hillSolution u hW a p t) =
      fun u => hillSolutionParamDerivTwo hW a p u t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one_hillSolution_param]
  exact funext fun u => (hasDerivAt_hillSolutionParamDeriv_param hW a p u t).deriv

/-- The third iterated frequency derivative is the third variation. -/
theorem iteratedDeriv_three_hillSolution_param (t : ℝ) :
    iteratedDeriv 3 (fun u => hillSolution u hW a p t) =
      fun u => hillSolutionParamDerivThree hW a p u t := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_hillSolution_param]
  exact funext fun u => (hasDerivAt_hillSolutionParamDerivTwo_param hW a p u t).deriv

/-- At each fixed time the Hill phase is three times continuously differentiable in frequency. -/
theorem contDiff_three_hillSolution_param (t : ℝ) :
    ContDiff ℝ 3 (fun u => hillSolution u hW a p t) := by
  refine (contDiff_nat_iff_iteratedDeriv (n := 3)).mpr ⟨?_, ?_⟩
  · intro n hn
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    have hpair : Continuous (fun u : ℝ => (u, t)) := continuous_id.prodMk continuous_const
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [iteratedDeriv_zero]
      simpa only [Function.comp_def] using (continuous_hillSolution_joint hW a p).comp hpair
    · rw [iteratedDeriv_one_hillSolution_param]
      simpa only [Function.comp_def] using (continuous_hillSolutionParamDeriv_joint hW a p).comp hpair
    · rw [iteratedDeriv_two_hillSolution_param]
      simpa only [Function.comp_def] using (continuous_hillSolutionParamDerivTwo_joint hW a p).comp hpair
    · rw [iteratedDeriv_three_hillSolution_param]
      simpa only [Function.comp_def] using (continuous_hillSolutionParamDerivThree_joint hW a p).comp hpair
  · intro n hn
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [iteratedDeriv_zero]
      exact fun u => (hasDerivAt_hillSolution_param hW a p u t).differentiableAt
    · rw [iteratedDeriv_one_hillSolution_param]
      exact fun u => (hasDerivAt_hillSolutionParamDeriv_param hW a p u t).differentiableAt
    · rw [iteratedDeriv_two_hillSolution_param]
      exact fun u => (hasDerivAt_hillSolutionParamDerivTwo_param hW a p u t).differentiableAt

private theorem hillGeneratorParamDeriv_zero_apply (x : ℝ × ℝ) :
    hillGeneratorParamDeriv 0 x = 0 := by
  rw [hill_generator_param_deriv_apply, mul_zero, zero_mul, neg_zero]
  rfl

/-- The first frequency variation vanishes at zero frequency for every time. -/
@[simp] theorem hill_solution_param_deriv_zero (t : ℝ) :
    hillSolutionParamDeriv hW a p 0 t = 0 := by
  have hzero : (fun _ : ℝ => (0 : ℝ × ℝ)) a = 0 ∧
      ∀ s, HasDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (hillGenerator 0 (W s) 0) s :=
    ⟨rfl, fun s => by simpa only [map_zero] using hasDerivAt_const s (0 : ℝ × ℝ)⟩
  have h := (existsUnique_hill_solution 0 hW a (0 : ℝ × ℝ)).unique
    (y₂ := fun _ => 0)
    ⟨hill_solution_param_deriv_initial hW a p 0, fun s => by
      simpa only [hillGeneratorParamDeriv_zero_apply, add_zero] using
        hasDerivAt_hillSolutionParamDeriv_time hW a p 0 s⟩
    hzero
  exact congrFun h t

/-- At zero frequency the second variation is driven by the position of the zero-frequency solution. -/
theorem hasDerivAt_hillSolutionParamDerivTwo_zero_time (t : ℝ) :
    HasDerivAt (hillSolutionParamDerivTwo hW a p 0)
      (hillGenerator 0 (W t) (hillSolutionParamDerivTwo hW a p 0 t) +
        (0, -(2 * hillPosition 0 hW a p t))) t := by
  simpa only [hillGeneratorParamDeriv_zero_apply, smul_zero, zero_add,
    hill_generator_param_deriv_two_apply, hillPosition] using
    hasDerivAt_hillSolutionParamDerivTwo_time hW a p 0 t

/-- The third frequency variation vanishes at zero frequency for every time. -/
@[simp] theorem hill_solution_param_deriv_three_zero (t : ℝ) :
    hillSolutionParamDerivThree hW a p 0 t = 0 := by
  have hzero : (fun _ : ℝ => (0 : ℝ × ℝ)) a = 0 ∧
      ∀ s, HasDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (hillGenerator 0 (W s) 0) s :=
    ⟨rfl, fun s => by simpa only [map_zero] using hasDerivAt_const s (0 : ℝ × ℝ)⟩
  have h := (existsUnique_hill_solution 0 hW a (0 : ℝ × ℝ)).unique
    (y₂ := fun _ => 0)
    ⟨hill_solution_param_deriv_three_initial hW a p 0, fun s => by
      simpa only [hillGeneratorParamDeriv_zero_apply, hill_solution_param_deriv_zero,
        map_zero, smul_zero, add_zero] using hasDerivAt_hillSolutionParamDerivThree_time hW a p 0 s⟩
    hzero
  exact congrFun h t

end NLW
