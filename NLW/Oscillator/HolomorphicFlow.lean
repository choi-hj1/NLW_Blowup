module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-! # Holomorphic solutions of autonomous complex ODEs

The normalized primitive defines a contraction on continuous maps on the closed time disk
that are holomorphic in its interior and take values in the prescribed state disk.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace NLW

private noncomputable def diskExtension {H : ℝ} (u : closedBall (0 : ℂ) H → ℂ) (t : ℂ) : ℂ := by
  classical
  exact if ht : t ∈ closedBall (0 : ℂ) H then u ⟨t, ht⟩ else 0

private theorem diskExtension_apply {H : ℝ} (u : closedBall (0 : ℂ) H → ℂ)
    {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) H) :
    diskExtension u t = u ⟨t, ht⟩ := by
  unfold diskExtension
  exact dite_eq_left ht

private theorem continuousOn_diskExtension {H : ℝ} (u : C(closedBall (0 : ℂ) H, ℂ)) :
    ContinuousOn (diskExtension u) (closedBall 0 H) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert u.continuous using 1
  funext t
  exact diskExtension_apply u t.property

private theorem norm_sub_le_of_disk_deriv_bound {H M : ℝ} (hH : 0 < H) {u d : ℂ → ℂ}
    (hu : ContinuousOn u (closedBall 0 H))
    (hderiv : ∀ t ∈ ball 0 H, HasDerivAt u (d t) t)
    (hbound : ∀ t ∈ ball 0 H, ‖d t‖ ≤ M) {t : ℂ} (ht : t ∈ closedBall 0 H) :
    ‖u t - u 0‖ ≤ M * ‖t‖ := by
  rw [← closure_ball 0 hH.ne'] at ht hu
  refine le_on_closure (fun x hx => ?_) ((hu.sub continuousOn_const).norm)
    (continuousOn_const.mul continuous_norm.continuousOn) ht
  simpa only [Pi.sub_apply, Pi.mul_apply, sub_zero] using
    (convex_ball (0 : ℂ) H).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hderiv x hx).hasDerivWithinAt) hbound (mem_ball_self hH) hx

private theorem exists_disk_primitive {H : ℝ} {M : ℝ≥0} (hH : 0 < H) (z₀ : ℂ)
    {d : ℂ → ℂ} (hd : DifferentiableOn ℂ d (ball 0 H))
    (hbound : ∀ t ∈ ball 0 H, ‖d t‖ ≤ M) :
    ∃ v : C(closedBall (0 : ℂ) H, ℂ),
      diskExtension v 0 = z₀ ∧ ∀ t ∈ ball 0 H, HasDerivAt (diskExtension v) (d t) t := by
  obtain ⟨p, hp₀, hp⟩ := hd.isExactOn_ball.with_val_at 0 z₀
  have hlip : LipschitzOnWith M p (ball 0 H) :=
    (convex_ball (0 : ℂ) H).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hp t ht).hasDerivWithinAt) hbound
  let i : ball (0 : ℂ) H → closedBall (0 : ℂ) H := inclusion ball_subset_closedBall
  have hi : IsUniformInducing i :=
    (isUniformEmbedding_set_inclusion ball_subset_closedBall).isUniformInducing
  have hi_dense : DenseRange i :=
    (denseRange_inclusion_iff ball_subset_closedBall).mpr (by rw [closure_ball 0 hH.ne'])
  have hc : UniformContinuous (fun t : ball (0 : ℂ) H => p t) :=
    hlip.to_restrict.uniformContinuous
  let v : C(closedBall (0 : ℂ) H, ℂ) :=
    ⟨(hi.isDenseInducing hi_dense).extend (fun t : ball (0 : ℂ) H => p t),
      (uniformContinuous_uniformly_extend hi hi_dense hc).continuous⟩
  have hv : EqOn (diskExtension v) p (ball 0 H) := by
    intro t ht
    rw [diskExtension_apply v (ball_subset_closedBall ht)]
    exact uniformly_extend_of_ind hi hi_dense hc ⟨t, ht⟩
  refine ⟨v, (hv (mem_ball_self hH)).trans hp₀, fun t ht =>
    (hp t ht).congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_ball.mem_nhds ht] with x hx
  exact hv hx

private def flowCandidates (H R : ℝ) (z₀ : ℂ) : Set C(closedBall (0 : ℂ) H, ℂ) :=
  {u | DifferentiableOn ℂ (diskExtension u) (ball 0 H) ∧
       ∀ t, u t ∈ closedBall z₀ R}

private theorem isClosed_flowCandidates (H R : ℝ) (z₀ : ℂ) :
    IsClosed (flowCandidates H R z₀) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  have hunif : TendstoUniformlyOn (fun n => diskExtension (u n)) (diskExtension v)
      atTop (ball 0 H) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn t ht
    have htc := ball_subset_closedBall ht
    rw [diskExtension_apply v htc, diskExtension_apply (u n) htc, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist ⟨t, htc⟩).trans_lt hn
  refine ⟨hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hu n).1) isOpen_ball, fun t => ?_⟩
  have ht : Tendsto (fun n => u n t) atTop (𝓝 (v t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hv
  exact isClosed_closedBall.mem_of_tendsto ht (Eventually.of_forall fun n => (hu n).2 t)

/-- The holomorphic Picard theorem on a time disk. The solution is continuous on the
closed disk and satisfies the displacement bound there. -/
theorem exists_holomorphic_flow {f : ℂ → ℂ} {z₀ : ℂ} {H R : ℝ} {M L : ℝ≥0}
    (hH : 0 < H) (hf : DifferentiableOn ℂ f (closedBall z₀ R))
    (hM : ∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ M)
    (hL : LipschitzOnWith L f (closedBall z₀ R))
    (hR : H * (M : ℝ) < R) (hcon : H * (L : ℝ) < 1) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 H) ∧ g 0 = z₀ ∧
      (∀ t ∈ ball 0 H, HasDerivAt g (f (g t)) t) ∧
      ∀ t ∈ closedBall 0 H, ‖g t - z₀‖ ≤ (M : ℝ) * ‖t‖ := by
  classical
  have hR₀ : 0 < R := (mul_nonneg hH.le M.coe_nonneg).trans_lt hR
  let S := flowCandidates H R z₀
  let _ : CompleteSpace S := (isClosed_flowCandidates H R z₀).isComplete.completeSpace_coe
  have base_mem : (ContinuousMap.const (closedBall (0 : ℂ) H) z₀) ∈ S := by
    refine ⟨(differentiableOn_const z₀).congr (fun t ht => ?_), fun t => mem_closedBall_self hR₀.le⟩
    exact diskExtension_apply _ (ball_subset_closedBall ht)
  let _ : Nonempty S := ⟨⟨_, base_mem⟩⟩
  have primitive (u : S) :
      ∃ v : C(closedBall (0 : ℂ) H, ℂ), diskExtension v 0 = z₀ ∧
        ∀ t ∈ ball 0 H, HasDerivAt (diskExtension v) (f (diskExtension u.val t)) t := by
    have hmem : MapsTo (diskExtension u.val) (ball 0 H) (closedBall z₀ R) := by
      intro t ht
      rw [diskExtension_apply _ (ball_subset_closedBall ht)]
      exact u.property.2 _
    exact exists_disk_primitive hH z₀ (hf.comp u.property.1 hmem) (fun t ht => hM _ (hmem ht))
  let v (u : S) := Classical.choose (primitive u)
  have v_zero (u : S) : diskExtension (v u) 0 = z₀ := (Classical.choose_spec (primitive u)).1
  have v_deriv (u : S) (t : ℂ) (ht : t ∈ ball 0 H) :
      HasDerivAt (diskExtension (v u)) (f (diskExtension u.val t)) t :=
    (Classical.choose_spec (primitive u)).2 t ht
  have v_bound (u : S) (t : ℂ) (ht : t ∈ closedBall 0 H) :
      ‖diskExtension (v u) t - z₀‖ ≤ (M : ℝ) * ‖t‖ := by
    rw [← v_zero u]
    refine norm_sub_le_of_disk_deriv_bound hH (continuousOn_diskExtension _) (v_deriv u)
      (fun x hx => ?_) ht
    rw [diskExtension_apply _ (ball_subset_closedBall hx)]
    exact hM _ (u.property.2 _)
  let step (u : S) : S := ⟨v u, ⟨fun t ht => (v_deriv u t ht).differentiableAt.differentiableWithinAt,
    fun t => by
      have ht : ‖(t : ℂ)‖ ≤ H := by simpa only [mem_closedBall, dist_zero_right] using t.property
      rw [mem_closedBall, dist_eq_norm, ← diskExtension_apply (v u) t.property]
      exact (v_bound u t t.property).trans
        ((mul_le_mul_of_nonneg_left ht M.coe_nonneg).trans (by simpa only [mul_comm] using hR.le))⟩⟩
  let K : ℝ≥0 := ⟨H, hH.le⟩ * L
  have hstep : ContractingWith K step := by
    refine ⟨hcon, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    have hc : 0 ≤ (K : ℝ) * dist u.val w.val :=
      mul_nonneg K.coe_nonneg dist_nonneg
    change dist (v u) (v w) ≤ (K : ℝ) * dist u.val w.val
    refine (ContinuousMap.dist_le hc).mpr fun t => ?_
    have ht : ‖(t : ℂ)‖ ≤ H := by simpa only [mem_closedBall, dist_zero_right] using t.property
    have hdiff := norm_sub_le_of_disk_deriv_bound hH
      ((continuousOn_diskExtension (v u)).sub (continuousOn_diskExtension (v w)))
      (fun x hx => (v_deriv u x hx).sub (v_deriv w x hx))
      (M := (L : ℝ) * dist u.val w.val) (fun x hx => ?_) t.property
    · rw [dist_eq_norm, ← diskExtension_apply (v u) t.property,
        ← diskExtension_apply (v w) t.property]
      simp only [Pi.sub_apply, v_zero, sub_self, sub_zero] at hdiff
      exact hdiff.trans <| by
        calc
          (L : ℝ) * dist u.val w.val * ‖(t : ℂ)‖ ≤ (L : ℝ) * dist u.val w.val * H :=
            mul_le_mul_of_nonneg_left ht (mul_nonneg L.coe_nonneg dist_nonneg)
          _ = (K : ℝ) * dist u.val w.val := by
            change _ = (H * (L : ℝ)) * _
            ac_rfl
    · rw [diskExtension_apply _ (ball_subset_closedBall hx),
        diskExtension_apply _ (ball_subset_closedBall hx), ← dist_eq_norm]
      exact (hL.dist_le_mul _ (u.property.2 _) _ (w.property.2 _)).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (f := u.val) (g := w.val) ⟨x, ball_subset_closedBall hx⟩)
          L.coe_nonneg)
  let u := hstep.fixedPoint
  have heq : v u = u.val := congrArg Subtype.val hstep.fixedPoint_isFixedPt.eq
  refine ⟨diskExtension u.val, continuousOn_diskExtension _, ?_, ?_, ?_⟩
  · rw [← heq]
    exact v_zero u
  · intro t ht
    have hd := v_deriv u t ht
    rw [heq] at hd
    exact hd
  · intro t ht
    have hb := v_bound u t ht
    rw [heq] at hb
    exact hb

/-- Solutions that take values in the state disk and share their initial value agree
throughout the open time disk under the Picard contraction bound. -/
theorem holomorphic_flow_eqOn {f g₁ g₂ : ℂ → ℂ} {z₀ : ℂ} {H R : ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L f (closedBall z₀ R)) (hcon : H * (L : ℝ) < 1)
    (h₀ : g₁ 0 = g₂ 0)
    (h₁ : ∀ t ∈ ball 0 H, HasDerivAt g₁ (f (g₁ t)) t)
    (h₂ : ∀ t ∈ ball 0 H, HasDerivAt g₂ (f (g₂ t)) t)
    (hg₁ : MapsTo g₁ (ball 0 H) (closedBall z₀ R))
    (hg₂ : MapsTo g₂ (ball 0 H) (closedBall z₀ R)) :
    EqOn g₁ g₂ (ball 0 H) := by
  intro t ht
  have ht' : ‖t‖ < H := by simpa only [mem_ball, dist_zero_right] using ht
  obtain ⟨r, htr, hrH⟩ := exists_between ht'
  have hr : 0 < r := (norm_nonneg t).trans_lt htr
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 H := closedBall_subset_ball hrH
  have hc₁ : ContinuousOn g₁ (closedBall 0 r) :=
    fun x hx => (h₁ x (hsub hx)).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn g₂ (closedBall 0 r) :=
    fun x hx => (h₂ x (hsub hx)).continuousAt.continuousWithinAt
  let u : C(closedBall (0 : ℂ) r, ℂ) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hc₁⟩
  let v : C(closedBall (0 : ℂ) r, ℂ) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hc₂⟩
  have hnorm : dist u v ≤ (r * (L : ℝ)) * dist u v := by
    refine (ContinuousMap.dist_le
      (mul_nonneg (mul_nonneg hr.le L.coe_nonneg) dist_nonneg)).mpr fun x => ?_
    have hx : ‖(x : ℂ)‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using x.property
    have hbound : ∀ y ∈ ball (0 : ℂ) r, ‖f (g₁ y) - f (g₂ y)‖ ≤ (L : ℝ) * dist u v := by
      intro y hy
      have hyc := ball_subset_closedBall hy
      have hyH := hsub hyc
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul _ (hg₁ hyH) _ (hg₂ hyH)).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (f := u) (g := v) ⟨y, hyc⟩)
          L.coe_nonneg)
    have hdiff := norm_sub_le_of_disk_deriv_bound hr (hc₁.sub hc₂)
      (fun y hy => (h₁ y (hsub (ball_subset_closedBall hy))).sub
        (h₂ y (hsub (ball_subset_closedBall hy)))) hbound x.property
    simp only [Pi.sub_apply, h₀, sub_self, sub_zero] at hdiff
    change dist (g₁ x) (g₂ x) ≤ _
    rw [dist_eq_norm]
    calc
      _ ≤ (L : ℝ) * dist u v * ‖(x : ℂ)‖ := hdiff
      _ ≤ (L : ℝ) * dist u v * r :=
        mul_le_mul_of_nonneg_left hx (mul_nonneg L.coe_nonneg dist_nonneg)
      _ = (r * (L : ℝ)) * dist u v := by ac_rfl
  have hsmall : r * (L : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_right hrH.le L.coe_nonneg).trans_lt hcon
  have huv : u = v := by
    apply dist_eq_zero.mp
    refine le_antisymm (le_of_not_gt fun hpos => ?_) dist_nonneg
    exact (not_lt_of_ge hnorm) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hpos)
  have htc : t ∈ closedBall (0 : ℂ) r := by
    simpa only [mem_closedBall, dist_zero_right] using htr.le
  exact congrArg (fun w : C(closedBall (0 : ℂ) r, ℂ) => w ⟨t, htc⟩) huv

/-- Two local solutions through the center of the state disk agree near zero.
Continuity at zero provides the state-disk condition on a smaller time disk. -/
theorem holomorphic_flow_eventuallyEq {f g₁ g₂ : ℂ → ℂ} {z₀ : ℂ} {H R : ℝ} {L : ℝ≥0}
    (hH : 0 < H) (hR : 0 < R)
    (hL : LipschitzOnWith L f (closedBall z₀ R)) (hcon : H * (L : ℝ) < 1)
    (h₁₀ : g₁ 0 = z₀) (h₂₀ : g₂ 0 = z₀)
    (h₁ : ∀ t ∈ ball 0 H, HasDerivAt g₁ (f (g₁ t)) t)
    (h₂ : ∀ t ∈ ball 0 H, HasDerivAt g₂ (f (g₂ t)) t) :
    g₁ =ᶠ[𝓝 0] g₂ := by
  have hmem : closedBall z₀ R ∈ 𝓝 z₀ :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hR)) ball_subset_closedBall
  have h₁mem : ∀ᶠ t in 𝓝 0, g₁ t ∈ closedBall z₀ R :=
    (h₁ 0 (mem_ball_self hH)).continuousAt.eventually_mem (by rwa [h₁₀])
  have h₂mem : ∀ᶠ t in 𝓝 0, g₂ t ∈ closedBall z₀ R :=
    (h₂ 0 (mem_ball_self hH)).continuousAt.eventually_mem (by rwa [h₂₀])
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (h₁mem.and h₂mem)
  let h := min r H
  have hh : 0 < h := lt_min hr hH
  have hsub : ball (0 : ℂ) h ⊆ ball 0 H := ball_subset_ball (min_le_right r H)
  have hstate : ∀ t ∈ ball (0 : ℂ) h, g₁ t ∈ closedBall z₀ R ∧ g₂ t ∈ closedBall z₀ R :=
    fun t ht => hrs (ball_subset_ball (min_le_left r H) ht)
  have hhcon : h * (L : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right r H) L.coe_nonneg).trans_lt hcon
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hh : (0 : ℂ) ∈ ball 0 h)] with t ht
  exact holomorphic_flow_eqOn hL hhcon (h₁₀.trans h₂₀.symm)
    (fun t ht => h₁ t (hsub ht)) (fun t ht => h₂ t (hsub ht))
    (fun t ht => (hstate t ht).1) (fun t ht => (hstate t ht).2) ht

end NLW
