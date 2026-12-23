module

public import NLW.Physical.LocalBalance
import NLW.Physical.ConeWeight
import NLW.Physical.Flux
import NLW.Physical.TimeEnergy
import NLW.Physical.WeightedEnergy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith

/-! # Vanishing of wave differences inside a shrinking cone -/

public section

open Filter Function Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

private theorem continuous_cone_weight_time_deriv (T : ℝ) :
    Continuous (fun p : ℝ × Space ↦ deriv (fun s ↦ coneWeight T s p.2) p.1) := by
  simp_rw [(hasDerivAt_coneWeight_time T _ _).deriv]
  exact ((expNegInvGlue.contDiff (n := 1)).continuous_deriv_one.comp
    (((continuous_const.sub continuous_fst).pow 2).sub (continuous_snd.norm.pow 2))).mul
    (continuous_const.mul (continuous_const.sub continuous_fst))

private theorem cone_weight_time_deriv_eq_zero {T t : ℝ} {x : Space}
    (hw : coneWeight T t x = 0) : deriv (fun s ↦ coneWeight T s x) t = 0 := by
  have hmin : IsLocalMin (fun s ↦ coneWeight T s x) t :=
    Eventually.of_forall fun s ↦ by
      change coneWeight T t x ≤ coneWeight T s x
      rw [hw]
      exact coneWeight_nonneg T s x
  exact hmin.deriv_eq_zero

private theorem gradient_eq_zero_of_zero_in_ball {f : Space → ℝ} {T : ℝ} {x : Space}
    (hf : ∀ y, ‖y‖ < T → f y = 0) (hx : ‖x‖ < T) : gradient f x = 0 := by
  have hx' : x ∈ ball (0 : Space) T := mem_ball_zero_iff.mpr hx
  have heq : f =ᶠ[𝓝 x] fun _ ↦ 0 :=
    eventually_of_mem (isOpen_ball.mem_nhds hx') fun _ hy ↦ hf _ (mem_ball_zero_iff.mp hy)
  exact ((hasGradientAt_const (𝕜 := ℝ) (c := (0 : ℝ)) (x := x)).congr_of_eventuallyEq heq).gradient

/-- A smooth wave difference with zero displacement and velocity in the initial ball
vanishes inside the corresponding shrinking cone, provided its reaction has a quadratic
upper bound there. Time derivatives are required only at interior times. -/
theorem eq_zero_of_wave_difference_on_cone (z v a : ℝ → Space → ℝ) {b T C : ℝ}
    (hb : 0 < b) (hbT : b < T) (hC : 0 ≤ C)
    (hz : ContinuousOn (Function.uncurry z) (Icc 0 b ×ˢ (Set.univ : Set Space)))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 b ×ˢ (Set.univ : Set Space)))
    (ha : ContinuousOn (Function.uncurry a) (Icc 0 b ×ˢ (Set.univ : Set Space)))
    (hgz : ContinuousOn (fun p : ℝ × Space ↦ gradient (z p.1) p.2)
      (Icc 0 b ×ˢ (Set.univ : Set Space)))
    (hgv : ContinuousOn (fun p : ℝ × Space ↦ gradient (v p.1) p.2)
      (Icc 0 b ×ˢ (Set.univ : Set Space)))
    (hzs : ∀ t ∈ Icc 0 b, ContDiff ℝ ∞ (z t))
    (hvs : ∀ t ∈ Icc 0 b, ContDiff ℝ ∞ (v t))
    (hzt : ∀ t ∈ Ioo 0 b, ∀ x, HasDerivAt (z · x) (v t x) t)
    (hvt : ∀ t ∈ Ioo 0 b, ∀ x, HasDerivAt (v · x) (a t x) t)
    (hgzt : ∀ t ∈ Ioo 0 b, ∀ x,
      HasDerivAt (fun s ↦ gradient (z s) x) (gradient (v t) x) t)
    (hz0 : ∀ x, ‖x‖ < T → z 0 x = 0) (hv0 : ∀ x, ‖x‖ < T → v 0 x = 0)
    (hreact : ∀ t ∈ Ioo 0 b, ∀ x, ‖x‖ < T - t →
      v t x * (a t x - Laplacian.laplacian (z t) x + z t x) ≤
        C * (z t x ^ 2 + v t x ^ 2)) :
    ∀ t ∈ Icc 0 b, ∀ x, ‖x‖ < T - t → z t x = 0 := by
  let w : ℝ → Space → ℝ := coneWeight T
  let wt : ℝ → Space → ℝ := fun t x ↦ deriv (fun s ↦ coneWeight T s x) t
  let N : ℝ → Space → ℝ := fun t x ↦ v t x ^ 2 + ‖gradient (z t) x‖ ^ 2 + z t x ^ 2
  let e : ℝ → Space → ℝ := fun t x ↦ w t x * (N t x / 2)
  let q : ℝ → Space → ℝ := fun t x ↦ wt t x * N t x / 2 + w t x *
    (v t x * a t x + ⟪gradient (v t) x, gradient (z t) x⟫_ℝ + z t x * v t x)
  let F : ℝ → Fin 3 → Space → ℝ := fun t i x ↦
    w t x * v t x * fderiv ℝ (z t) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
  let K := closedBall (0 : Space) T
  have hK : IsCompact K := isCompact_closedBall _ _
  have hT : (0 : ℝ) ≤ T := (hb.trans hbT).le
  have htT : ∀ t ∈ Icc 0 b, t ≤ T := fun _ ht ↦ ht.2.trans hbT.le
  have hwcont : ContinuousOn (Function.uncurry w) (Icc 0 b ×ˢ (Set.univ : Set Space)) :=
    (contDiff_coneWeight (E := Space) T).continuous.continuousOn
  have hwtcont : ContinuousOn (Function.uncurry wt) (Icc 0 b ×ˢ (Set.univ : Set Space)) :=
    (continuous_cone_weight_time_deriv T).continuousOn
  have hN : ContinuousOn (Function.uncurry N) (Icc 0 b ×ˢ (Set.univ : Set Space)) :=
    (((hv.pow 2).add (hgz.norm.pow 2)).add (hz.pow 2))
  have hecont : ContinuousOn (Function.uncurry e) (Icc 0 b ×ˢ (Set.univ : Set Space)) :=
    hwcont.mul (hN.div_const 2)
  have hqcont : ContinuousOn (Function.uncurry q) (Icc 0 b ×ˢ (Set.univ : Set Space)) :=
    ((hwtcont.mul hN).div_const 2).add (hwcont.mul
      (((hv.mul ha).add (hgv.inner hgz)).add (hz.mul hv)))
  have hwK (t : ℝ) (ht : t ∈ Icc 0 b) (x : Space) (hx : x ∉ K) : w t x = 0 := by
    have hx' : T < ‖x‖ := lt_of_not_ge fun h ↦ hx (mem_closedBall_zero_iff.mpr h)
    exact (coneWeight_eq_zero_iff (htT t ht) x).mpr ((sub_le_self T ht.1).trans hx'.le)
  have heK (t : ℝ) (ht : t ∈ Icc 0 b) (x : Space) (hx : x ∉ K) : e t x = 0 := by
    simp only [e, hwK t ht x hx, zero_mul]
  have hqK (t : ℝ) (ht : t ∈ Icc 0 b) (x : Space) (hx : x ∉ K) : q t x = 0 := by
    have hw0 := hwK t ht x hx
    have hwt0 : wt t x = 0 := cone_weight_time_deriv_eq_zero hw0
    simp only [q, hwt0, hw0, zero_mul, zero_div, add_zero]
  have hwd (t : ℝ) : ContDiff ℝ ∞ (w t) :=
    (contDiff_coneWeight (E := Space) T).comp (contDiff_const.prodMk contDiff_id)
  have hF1 (t : ℝ) (ht : t ∈ Icc 0 b) (i : Fin 3) : ContDiff ℝ 1 (F t i) :=
    (((hwd t).of_le (by simp)).mul ((hvs t ht).of_le (by simp))).mul
      (((hzs t ht).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)
  have hFK (t : ℝ) (ht : t ∈ Icc 0 b) (i : Fin 3) : HasCompactSupport (F t i) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hxK
      exact hx (by simp only [F, hwK t ht x hxK, zero_mul])
  have hnn (t : ℝ) (x : Space) : 0 ≤ N t x :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hinit (x : Space) : e 0 x = 0 := by
    by_cases hx : ‖x‖ < T
    · simp only [e, N, hz0 x hx, hv0 x hx, gradient_eq_zero_of_zero_in_ball hz0 hx,
        norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_div, mul_zero]
    · have hw0 : w 0 x = 0 := (coneWeight_eq_zero_iff hT x).mpr (by simpa only [sub_zero] using
        (le_of_not_gt hx))
      simp only [e, hw0, zero_mul]
  have hineq (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Space) :
      q t x ≤ (∑ i, fderiv ℝ (F t i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) +
        (2 * C) * e t x := by
    have ht' := Ioo_subset_Icc_self ht
    have hwt : wt t x ≤ -‖gradient (w t) x‖ := deriv_coneWeight_le_neg_norm_gradient (htT t ht') x
    rw [divergence_weighted_wave_flux (w := w t) (v := v t) (u := z t)
      (hwd t).contDiffAt (hvs t ht').contDiffAt (hzs t ht').contDiffAt]
    by_cases hx : ‖x‖ < T - t
    · exact weighted_wave_energy_time_deriv_le (gradient (z t) x) (gradient (w t) x)
        (gradient (v t) x) (v t x) (z t x) (coneWeight_nonneg T t x) hwt hC (hreact t ht x hx)
    · have hw0 : w t x = 0 := (coneWeight_eq_zero_iff (htT t ht') x).mpr (le_of_not_gt hx)
      have hflux := weighted_wave_flux_sub_nonpos (gradient (z t) x) (gradient (w t) x)
        (v t x) (z t x) hwt
      simpa only [q, e, N, hw0, zero_mul, mul_zero, add_zero, sub_nonpos] using hflux
  have hezero := weighted_energy_eq_zero_of_interior F hK hecont hqcont heK hqK
    (fun t ht x ↦ hasDerivAt_weighted_wave_energy
      ((hasDerivAt_coneWeight_time T t x).differentiableAt.hasDerivAt)
      (hvt t ht x) (hgzt t ht x) (hzt t ht x))
    (fun t ht i ↦ (hF1 t (Ioo_subset_Icc_self ht) i).differentiable one_ne_zero)
    (fun t ht i ↦ hFK t (Ioo_subset_Icc_self ht) i)
    (fun t ht i ↦ integrable_directional_derivative _
      (hF1 t (Ioo_subset_Icc_self ht) i) (hFK t (Ioo_subset_Icc_self ht) i))
    (fun t _ x ↦ mul_nonneg (coneWeight_nonneg T t x) (div_nonneg (hnn t x) (by norm_num)))
    hinit hineq
  intro t ht x hx
  have hwpos : 0 < w t x := (coneWeight_pos_iff (htT t ht) x).mpr hx
  have hNzero : N t x = 0 := by
    have heq : w t x * (N t x / 2) = 0 := hezero t ht x
    have hdiv := (mul_eq_zero.mp heq).resolve_left hwpos.ne'
    linarith only [hdiv]
  have hzsq : z t x ^ 2 ≤ 0 := by
    have h : 0 ≤ v t x ^ 2 + ‖gradient (z t) x‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp only [N] at hNzero
    linarith only [h, hNzero]
  exact sq_eq_zero_iff.mp (le_antisymm hzsq (sq_nonneg _))

end NLW
