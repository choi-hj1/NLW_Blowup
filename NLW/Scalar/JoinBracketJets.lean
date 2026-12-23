module

public import NLW.Statement
public import NLW.Scalar.ShiftWeight
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Spatial jets of the logarithmic join

Rescaling about a frequency by its Japanese bracket puts the jet over a compact
set of parameters. Comparing the rescaled spatial jet to its constant slice at
inverse scale zero supplies the inverse logarithmic scale gain.
-/

public section

namespace NLW

open Filter Set
open scoped ContDiff Topology InnerProductSpace

private theorem iteratedFDeriv_affine_slice {A E F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : A → F} {U : Set A} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {a : A} (ha : a ∈ U) (B : E →L[ℝ] A) (j : ℕ) :
    iteratedFDeriv ℝ j (fun z => f (a + B z)) 0 =
      (iteratedFDeriv ℝ j f a).compContinuousLinearMap (fun _ => B) := by
  let V := (fun w : A => a + w) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ ∞ (fun w : A => f (a + w)) V :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hw => hw)
  have hpre : IsOpen (B ⁻¹' V) := hV.preimage B.continuous
  have h0 : B 0 ∈ V := by simpa [V] using ha
  have h := B.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn hpre.uniqueDiffOn h0
    (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hpre h0, iteratedFDerivWithin_of_isOpen j hV h0,
    iteratedFDeriv_comp_add_left, map_zero, add_zero] at h
  exact h

private abbrev JoinCoordinates := (Space × ℝ × ℝ) × Space

private noncomputable def joinQuadratic (w : JoinCoordinates) : ℝ :=
  1 + 2 * ⟪w.1.1, w.2⟫_ℝ + ‖w.2‖ ^ 2

private theorem contDiff_joinQuadratic : ContDiff ℝ ∞ joinQuadratic :=
  (contDiff_const.add (contDiff_const.mul ((contDiff_fst.comp contDiff_fst).inner ℝ
    contDiff_snd))).add ((contDiff_norm_sq ℝ).comp contDiff_snd)

private theorem exists_norm_rescaled_join_jet_le {P : ℝ → ℂ}
    (hP : ContDiff ℝ ∞ P) {j : ℕ} (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Space) (σ t : ℝ), ‖u‖ ≤ 1 →
      σ ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ‖iteratedFDeriv ℝ j
        (fun z : Space => P (σ + (t / 2) * Real.log (1 + 2 * ⟪u, z⟫_ℝ + ‖z‖ ^ 2))) 0‖ ≤
        C * t := by
  let U : Set JoinCoordinates := {w | 0 < joinQuadratic w}
  let K : Set JoinCoordinates :=
    (Metric.closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ×ˢ {0}
  let F : JoinCoordinates → ℂ :=
    fun w => P (w.1.2.1 + (w.1.2.2 / 2) * Real.log (joinQuadratic w))
  have hU : IsOpen U := isOpen_lt continuous_const contDiff_joinQuadratic.continuous
  have hF : ContDiffOn ℝ ∞ F U := by
    apply hP.comp_contDiffOn
    exact (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn.add
      (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).div_const 2).contDiffOn.mul
        (contDiff_joinQuadratic.contDiffOn.log (fun w (hw : 0 < joinQuadratic w) => hw.ne')))
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_singleton
  have hconv : Convex ℝ K :=
    ((convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      (convex_singleton _)
  have hKU : K ⊆ U := by
    intro w hw
    have hw0 : w.2 = 0 := hw.2
    change 0 < joinQuadratic w
    simp [joinQuadratic, hw0]
  have hcont : ContinuousOn (iteratedFDeriv ℝ (j + 1) F) K := by
    refine ((hF.continuousOn_iteratedFDerivWithin (m := j + 1) (by simp)
      hU.uniqueDiffOn).congr ?_).mono hKU
    intro w hw
    exact (iteratedFDerivWithin_of_isOpen (j + 1) hU hw).symm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro u σ t hu hσ ht
  let a : JoinCoordinates := ((u, σ, t), 0)
  let b : JoinCoordinates := ((u, σ, 0), 0)
  have hu' : u ∈ Metric.closedBall (0 : Space) 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have ha : a ∈ K := ⟨⟨hu', hσ, ht⟩, rfl⟩
  have hb : b ∈ K := ⟨⟨hu', hσ, le_rfl, zero_le_one⟩, rfl⟩
  have hdiff : ∀ w ∈ K, DifferentiableAt ℝ (iteratedFDeriv ℝ j F) w := by
    intro w hw
    exact ((hF w (hKU hw)).contDiffAt (hU.mem_nhds (hKU hw))).differentiableAt_iteratedFDeriv
      (by simp)
  have hbound : ∀ w ∈ K, ‖fderiv ℝ (iteratedFDeriv ℝ j F) w‖ ≤ max M 0 := by
    intro w hw
    rw [norm_fderiv_iteratedFDeriv]
    exact (hM w hw).trans (le_max_left _ _)
  have hab : ‖a - b‖ = t := by
    simp [a, b, Prod.norm_def, Real.norm_eq_abs]
    exact ht.1
  have hmean := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hb ha
  rw [hab] at hmean
  -- Restrict the total jets to spatial directions. This restriction kills the jet at t = 0.
  let B := LinearIsometry.inr ℝ (Space × ℝ × ℝ) Space
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)
    (fun _ : Fin j => B.toContinuousLinearMap)
  have haSlice : (fun z : Space => F (a + B z)) =
      (fun z : Space => P (σ + (t / 2) * Real.log (1 + 2 * ⟪u, z⟫_ℝ + ‖z‖ ^ 2))) := by
    funext z
    simp [F, a, B, joinQuadratic, LinearIsometry.inr_apply]
  have hbSlice : (fun z : Space => F (b + B z)) = fun _ => P σ := by
    funext z
    simp [F, b, B, LinearIsometry.inr_apply]
  have hRzero : R (iteratedFDeriv ℝ j F b) = 0 := by
    change (iteratedFDeriv ℝ j F b).compContinuousLinearMap
      (fun _ => B.toContinuousLinearMap) = 0
    rw [← iteratedFDeriv_affine_slice hU hF (hKU hb) B.toContinuousLinearMap j]
    change iteratedFDeriv ℝ j (fun z : Space => F (b + B z)) 0 = 0
    rw [hbSlice, iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply]
  rw [← haSlice]
  change ‖iteratedFDeriv ℝ j (fun z : Space => F (a + B.toContinuousLinearMap z)) 0‖ ≤ _
  rw [iteratedFDeriv_affine_slice hU hF (hKU ha) B.toContinuousLinearMap j]
  change ‖R (iteratedFDeriv ℝ j F a)‖ ≤ _
  rw [← sub_zero (R (iteratedFDeriv ℝ j F a)), ← hRzero, ← map_sub]
  exact (ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le _ (fun _ => B)).trans hmean

private theorem log_bracket_rescale (x z : Space) :
    Real.log (japaneseBracket (x + japaneseBracket x • z)) =
      Real.log (japaneseBracket x) +
        Real.log (1 + 2 * ⟪(japaneseBracket x)⁻¹ • x, z⟫_ℝ + ‖z‖ ^ 2) / 2 := by
  let r := japaneseBracket x
  let q := 1 + 2 * ⟪r⁻¹ • x, z⟫_ℝ + ‖z‖ ^ 2
  have hr : 0 < r := japaneseBracket_pos x
  have hrsq : r ^ 2 = 1 + ‖x‖ ^ 2 :=
    Real.sq_sqrt (zero_lt_one_add_norm_sq x).le
  have hq : 1 + ‖x + r • z‖ ^ 2 = r ^ 2 * q := by
    dsimp only [q]
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    field_simp [hr.ne']
    linear_combination -hrsq
  have hqpos : 0 < q := by
    apply pos_of_mul_pos_right _ (sq_nonneg r)
    rw [← hq]
    exact zero_lt_one_add_norm_sq _
  change Real.log (japaneseBracket (x + r • z)) = Real.log r + Real.log q / 2
  rw [japaneseBracket, Real.log_sqrt (zero_lt_one_add_norm_sq _).le, hq,
    Real.log_mul (pow_ne_zero _ hr.ne') hqpos.ne', Real.log_pow]
  push_cast
  ring

private theorem contDiff_join_bracket_arg (L : ℝ) :
    ContDiff ℝ ∞ (fun y : Space => Real.log (japaneseBracket y) / L - 4) := by
  have h : ContDiff ℝ ∞ (fun y : Space => 1 + ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hlog := h.log (fun y => (zero_lt_one_add_norm_sq y).ne')
  simp_rw [japaneseBracket, Real.log_sqrt (zero_lt_one_add_norm_sq _).le]
  exact (hlog.div_const 2 |>.div_const L).sub contDiff_const

/-- The logarithmic join is smooth as a function of spatial frequency. -/
theorem contDiff_join_bracket {P : ℝ → ℂ} (hP : ContDiff ℝ ∞ P) (L : ℝ) :
    ContDiff ℝ ∞ (fun y : Space => P (Real.log (japaneseBracket y) / L - 4)) :=
  hP.comp (contDiff_join_bracket_arg L)

/-- Positive-order spatial jets vanish strictly outside the transition interval. -/
theorem iteratedFDeriv_join_bracket_eq_zero_of_not_mem_Icc {P : ℝ → ℂ}
    (hleft : ∀ s ≤ 0, P s = P 0) (hright : ∀ s ≥ 1, P s = P 1)
    {j : ℕ} (hj : 0 < j) {L : ℝ} {x : Space}
    (hx : Real.log (japaneseBracket x) / L - 4 ∉ Icc (0 : ℝ) 1) :
    iteratedFDeriv ℝ j (fun y : Space => P (Real.log (japaneseBracket y) / L - 4)) x = 0 := by
  let arg := fun y : Space => Real.log (japaneseBracket y) / L - 4
  have hc : Continuous arg := (contDiff_join_bracket_arg L).continuous
  by_cases h : arg x < 0
  · have he : (fun y => P (arg y)) =ᶠ[𝓝 x] (fun _ => P 0) := by
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with y hy
      exact hleft _ hy.le
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply]
  · have h' : 1 < arg x := lt_of_not_ge (fun hs => hx ⟨le_of_not_gt h, hs⟩)
    have he : (fun y => P (arg y)) =ᶠ[𝓝 x] (fun _ => P 1) := by
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h'] with y hy
      exact hright _ hy.le
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply]

/-- Each positive-order spatial jet of the logarithmic join gains one inverse
logarithmic scale and one inverse Japanese bracket per derivative. The constant
depends only on the profile and the order. -/
theorem exists_norm_iteratedFDeriv_join_bracket_le {P : ℝ → ℂ}
    (hP : ContDiff ℝ ∞ P) (hleft : ∀ s ≤ 0, P s = P 0) (hright : ∀ s ≥ 1, P s = P 1)
    {j : ℕ} (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ x : Space,
      ‖iteratedFDeriv ℝ j (fun y : Space => P (Real.log (japaneseBracket y) / L - 4)) x‖ ≤
        C * L⁻¹ * (japaneseBracket x ^ j)⁻¹ := by
  obtain ⟨C, hC, hjet⟩ := exists_norm_rescaled_join_jet_le hP hj
  refine ⟨C, hC, ?_⟩
  intro L hL x
  let r := japaneseBracket x
  let σ := Real.log r / L - 4
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := japaneseBracket_pos x
  by_cases hσ : σ ∈ Icc (0 : ℝ) 1
  · have hu : ‖r⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_one₀ hr).2 (norm_le_japaneseBracket x)
    have ht : L⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hLpos.le, inv_le_one_of_one_le₀ hL⟩
    let f := fun y : Space => P (Real.log (japaneseBracket y) / L - 4)
    have heq : (fun z : Space => f (x + r • z)) =
        (fun z : Space => P (σ + (L⁻¹ / 2) *
          Real.log (1 + 2 * ⟪r⁻¹ • x, z⟫_ℝ + ‖z‖ ^ 2))) := by
      funext z
      dsimp only [f]
      rw [log_bracket_rescale]
      change P ((Real.log r + _ / 2) / L - 4) = P (σ + (L⁻¹ / 2) * _)
      congr 1
      dsimp only [σ]
      ring
    have hshift : ContDiff ℝ (j : ℕ∞ω) (fun y : Space => f (x + y)) :=
      ((contDiff_join_bracket hP L).comp (contDiff_const.add contDiff_id)).of_le (by simp)
    -- The spatial dilation contributes one factor of the bracket per derivative.
    have hscale : iteratedFDeriv ℝ j (fun z : Space => f (x + r • z)) 0 =
        r ^ j • iteratedFDeriv ℝ j f x := by
      simpa only [smul_zero, iteratedFDeriv_comp_add_left, add_zero] using
        congrFun (iteratedFDeriv_comp_const_smul r hshift) (0 : Space)
    have h := hjet (r⁻¹ • x) σ L⁻¹ hu hσ ht
    rw [← heq, hscale, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le j)] at h
    change ‖iteratedFDeriv ℝ j f x‖ ≤ C * L⁻¹ * (r ^ j)⁻¹
    exact (le_mul_inv_iff₀ (pow_pos hr j)).2 (by rwa [mul_comm] at h)
  · rw [iteratedFDeriv_join_bracket_eq_zero_of_not_mem_Icc hleft hright hj hσ, norm_zero]
    exact mul_nonneg (mul_nonneg hC (inv_nonneg.mpr hLpos.le))
      (inv_nonneg.mpr (pow_nonneg hr.le j))

/-- The uniform spatial jet bounds in the form used by Taylor moment cancellation. -/
theorem exists_join_bracket_jet_constants {P : ℝ → ℂ}
    (hP : ContDiff ℝ ∞ P) (hleft : ∀ s ≤ 0, P s = P 0) (hright : ∀ s ≥ 1, P s = P 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (L : ℝ), 1 ≤ L → ∀ j : ℕ, 0 < j → ∀ x : Space,
      ‖iteratedFDeriv ℝ j (fun y : Space => P (Real.log (japaneseBracket y) / L - 4)) x‖ ≤
        C j * (japaneseBracket x ^ j)⁻¹ := by
  have hbounds (j : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → 0 < j → ∀ x : Space,
        ‖iteratedFDeriv ℝ j (fun y : Space => P (Real.log (japaneseBracket y) / L - 4)) x‖ ≤
          C * (japaneseBracket x ^ j)⁻¹ := by
    cases j with
    | zero => exact ⟨0, le_rfl, fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ j =>
      obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_join_bracket_le hP hleft hright
        (Nat.succ_pos j)
      refine ⟨C, hC, fun L hL _ x => (h L hL x).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ hL))
        (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos x).le _))
  choose C hC h using hbounds
  exact ⟨C, hC, fun L hL j hj x => h j L hL hj x⟩

/-- The logarithmic join has the low-frequency derivative cutoff used in Taylor
moment cancellation when its scale is written as the logarithm of `H⁻¹`. -/
theorem iteratedFDeriv_join_bracket_eq_zero_of_lt_inv_pow {P : ℝ → ℂ}
    (hleft : ∀ s ≤ 0, P s = P 0) (hright : ∀ s ≥ 1, P s = P 1)
    {j : ℕ} (hj : 0 < j) {H : ℝ} (hH : 0 < H) (hH₁ : H < 1) {x : Space}
    (hx : japaneseBracket x < (H ^ 4)⁻¹) :
    iteratedFDeriv ℝ j
      (fun y : Space => P (Real.log (japaneseBracket y) / Real.log H⁻¹ - 4)) x = 0 := by
  have hlog : 0 < Real.log H⁻¹ := Real.log_pos ((one_lt_inv₀ hH).2 hH₁)
  have hlt := Real.log_lt_log (japaneseBracket_pos x) hx
  rw [← inv_pow, Real.log_pow] at hlt
  have harg : Real.log (japaneseBracket x) / Real.log H⁻¹ - 4 < 0 :=
    sub_neg.mpr ((div_lt_iff₀ hlog).2 hlt)
  exact iteratedFDeriv_join_bracket_eq_zero_of_not_mem_Icc hleft hright hj
    (fun h => harg.not_ge h.1)

end NLW
