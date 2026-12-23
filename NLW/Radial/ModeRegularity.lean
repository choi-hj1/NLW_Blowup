module

public import NLW.Radial.ModeIntegral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Regularity of the integral equations for a spherical mode -/

public section

open Filter Set MeasureTheory
open scoped ContDiff Interval Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem hasDerivWithinAt_modePrimitive {g : ℝ → E} {r x : ℝ}
    (hg : ContinuousOn g (Icc (-r) r)) (hx : x ∈ Icc (-r) r) :
    HasDerivWithinAt (fun y => ∫ t in (0 : ℝ)..y, g t) (g x) (Icc (-r) r) x := by
  have hr : 0 ≤ r := by linarith [hx.1, hx.2]
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr, hr⟩
  have hi : IntervalIntegrable g volume 0 x :=
    (hg.mono (ordConnected_Icc.uIcc_subset hzero hx)).intervalIntegrable
  let _ : Fact (x ∈ Icc (-r) r) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)

omit [CompleteSpace E] in
private theorem hasDerivAt_of_local_mode_interval {f : ℝ → E} {f' : E} {r x : ℝ}
    (hx : x ∈ Ioo (-r) r)
    (h : HasDerivWithinAt f f' (Icc (-r) r) x) : HasDerivAt f f' x :=
  h.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)

private theorem exists_mode_radius {r x : ℝ} (hx : x ∈ Ioo (-r) r) :
    ∃ s : ℝ, x ∈ Ioo (-s) s ∧ Icc (-s) s ⊆ Ioo (-r) r := by
  have hx' := abs_lt.mpr hx
  obtain ⟨s, hxs, hsr⟩ := exists_between hx'
  exact ⟨s, abs_lt.mp hxs, fun y hy => abs_lt.mp ((abs_le.mpr hy).trans_lt hsr)⟩

private theorem hasDerivWithinAt_modeIntegral_zero_of_continuousWithinAt
    (l : ℕ) {g : ℝ → E} {s : Set ℝ}
    (ha : ContinuousWithinAt (modeIntegralAverage l g) s 0) :
    HasDerivWithinAt (modeIntegral l g)
      (g 0 - (↑(2 * l + 2 : ℕ) : ℝ) • modeIntegralAverage l g 0) s 0 := by
  have hk : (↑(2 * l + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hvalue : g 0 - (↑(2 * l + 2 : ℕ) : ℝ) • modeIntegralAverage l g 0 =
      modeIntegralAverage l g 0 := by
    rw [modeIntegralAverage_zero, smul_smul]
    nth_rw 1 [← one_smul ℝ (g 0)]
    rw [← sub_smul]
    congr 1
    field_simp
    ring
  rw [hvalue, hasDerivWithinAt_iff_tendsto_slope]
  refine (ha.mono sdiff_subset).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : y ≠ 0 := by simpa only [mem_singleton_iff] using hy.2
  simp only [slope_def_module, modeIntegral_zero, sub_zero]
  rw [modeIntegral, inv_smul_smul₀ hy0]

private theorem mul_mem_mode_Icc {r x t : ℝ}
    (hx : x ∈ Icc (-r) r) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x ∈ Icc (-r) r := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg x) ht.2).trans (abs_le.mpr hx)

omit [CompleteSpace E] in
private theorem continuousOn_mode_integrand (k : ℕ) {r x : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc (-r) r)) (hx : x ∈ Icc (-r) r) :
    ContinuousOn (fun t : ℝ => t ^ k • g (t * x)) (Icc (0 : ℝ) 1) :=
  (continuous_id.pow _).continuousOn.smul
    (hg.comp (continuous_id.mul continuous_const).continuousOn
      (fun _ ht => mul_mem_mode_Icc hx ht))

omit [CompleteSpace E] in
private theorem continuousOn_weighted_mode_average (k : ℕ) {r : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc (-r) r)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, t ^ k • g (t * x)) (Icc (-r) r) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm
  intro x hx
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ => C) (μ := volume)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((continuousOn_mode_integrand k hg hy).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one).aestronglyMeasurable_restrict_uIoc
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
      (hC (mem_image_of_mem _ (mul_mem_mode_Icc hy ⟨ht.1.le, ht.2⟩)))
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact continuousWithinAt_const.smul
      ((hg _ (mul_mem_mode_Icc hx ⟨ht.1.le, ht.2⟩)).comp
        (continuous_const.mul continuous_id).continuousWithinAt
        (fun _ hy => mul_mem_mode_Icc hy ⟨ht.1.le, ht.2⟩))

omit [CompleteSpace E] in
private theorem hasDerivWithinAt_weighted_mode_average (k : ℕ) {r x : ℝ} {g g' : ℝ → E}
    (hg' : ContinuousOn g' (Icc (-r) r))
    (hd : ∀ y ∈ Icc (-r) r, HasDerivWithinAt g (g' y) (Icc (-r) r) y)
    (hx : x ∈ Icc (-r) r) :
    HasDerivWithinAt (fun y => ∫ t in (0 : ℝ)..1, t ^ k • g (t * y))
      (∫ t in (0 : ℝ)..1, t ^ (k + 1) • g' (t * x)) (Icc (-r) r) x := by
  have hg : ContinuousOn g (Icc (-r) r) := fun y hy => (hd y hy).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg'.norm
  have hbound (y : ℝ) (hy : y ∈ Icc (-r) r) : ‖g' y‖ ≤ C :=
    hC (mem_image_of_mem _ hy)
  have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun y => t ^ k • g (t * y)) (t ^ (k + 1) • g' (t * x))
        (Icc (-r) r) x := by
    have hinner := (hasDerivAt_const_mul (x := x) t).hasDerivWithinAt (s := Icc (-r) r)
    have hc := (hd _ (mul_mem_mode_Icc hx ht)).scomp x hinner
      (fun _ hy => mul_mem_mode_Icc hy ht)
    rw [pow_succ, ← smul_smul]
    exact hc.fun_const_smul (t ^ k)
  have hi (y : ℝ) (hy : y ∈ Icc (-r) r) :
      IntervalIntegrable (fun t : ℝ => t ^ k • g (t * y)) volume 0 1 :=
    (continuousOn_mode_integrand k hg hy).intervalIntegrable_of_Icc zero_le_one
  let F (y t : ℝ) : E := (y - x)⁻¹ • (t ^ k • g (t * y) - t ^ k • g (t * x))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (F := F) (fun _ => C) ?_ ?_ intervalIntegrable_const ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((hi y hy.1).aestronglyMeasurable_restrict_uIoc.sub
      (hi x hx).aestronglyMeasurable_restrict_uIoc).const_smul (y - x)⁻¹
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hdist : ‖y - x‖ > 0 := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      simpa only [mem_singleton_iff] using hy.2))
    have hdiff := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hbound (mul_mem_mode_Icc hx htc) (mul_mem_mode_Icc hy.1 htc)
    have hscaled : ‖t * y - t * x‖ ≤ ‖y - x‖ := by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg htc.1]
      exact mul_le_of_le_one_left (norm_nonneg _) htc.2
    dsimp only [F]
    rw [← smul_sub, norm_smul, norm_inv, inv_mul_le_iff₀ hdist, norm_smul,
      Real.norm_of_nonneg (pow_nonneg htc.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ htc.1 htc.2)).trans
      ((hdiff.trans (mul_le_mul_of_nonneg_left hscaled ((norm_nonneg _).trans (hbound x hx)))).trans_eq
        (mul_comm C _))
  · refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hlim := hasDerivWithinAt_iff_tendsto_slope.mp (hslice t ⟨ht.1.le, ht.2⟩)
    change Tendsto (fun y => slope (fun z => t ^ k • g (t * z)) x y) _ _ at hlim
    simpa only [F, slope_def_module] using hlim
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_module, ← intervalIntegral.integral_sub (hi y hy.1) (hi x hx),
      ← intervalIntegral.integral_smul]

omit [CompleteSpace E] in
private theorem contDiffOn_weighted_mode_average {r : ℝ} (hr : 0 < r)
    (m k : ℕ) {g : ℝ → E} (hg : ContDiffOn ℝ m g (Icc (-r) r)) :
    ContDiffOn ℝ m (fun x => ∫ t in (0 : ℝ)..1, t ^ k • g (t * x)) (Icc (-r) r) := by
  induction m generalizing k g with
  | zero =>
    exact contDiffOn_zero.mpr (continuousOn_weighted_mode_average k hg.continuousOn)
  | succ m ih =>
    have hs : UniqueDiffOn ℝ (Icc (-r) r) :=
      uniqueDiffOn_Icc ((neg_lt_zero.mpr hr).trans hr)
    change ContDiffOn ℝ ((m : ℕ∞ω) + 1) _ _ at hg ⊢
    obtain ⟨hd, _, hg'⟩ := (contDiffOn_succ_iff_derivWithin hs).mp hg
    have hav (x : ℝ) (hx : x ∈ Icc (-r) r) :=
      hasDerivWithinAt_weighted_mode_average k hg'.continuousOn
        (fun y hy => (hd y hy).hasDerivWithinAt) hx
    exact (contDiffOn_succ_iff_derivWithin hs).mpr
      ⟨fun x hx => (hav x hx).differentiableWithinAt, fun h => by simp at h,
        (ih (k + 1) hg').congr (fun x hx => (hav x hx).derivWithin (hs x hx))⟩

omit [CompleteSpace E] in
/-- The mode average preserves finite regularity on the closed source interval. -/
theorem contDiffOn_modeIntegralAverage_Icc (l : ℕ) {m : ℕ} {r : ℝ} {g : ℝ → E}
    (hr : 0 < r) (hg : ContDiffOn ℝ m g (Icc (-r) r)) :
    ContDiffOn ℝ m (modeIntegralAverage l g) (Icc (-r) r) :=
  contDiffOn_weighted_mode_average hr m (2 * l + 2) hg

/-- The one-sided derivative formula for the regular primitive also holds at zero. -/
theorem hasDerivWithinAt_modeIntegral_eq_average (l : ℕ) {r x : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc (-r) r)) (hx : x ∈ Icc (-r) r) :
    HasDerivWithinAt (modeIntegral l g)
      (g x - (↑(2 * l + 2 : ℕ) : ℝ) • modeIntegralAverage l g x) (Icc (-r) r) x := by
  by_cases hx0 : x = 0
  · subst x
    exact hasDerivWithinAt_modeIntegral_zero_of_continuousWithinAt l
      (continuousOn_weighted_mode_average (2 * l + 2) hg 0 hx)
  · convert hasDerivWithinAt_modeIntegral l hg hx hx0 using 1
    rw [modeIntegral, smul_smul, div_mul_cancel₀ _ hx0]

/-- The regular primitive gains one derivative up to both endpoints of a positive-radius interval. -/
theorem contDiffOn_succ_modeIntegral_Icc (l : ℕ) {m : ℕ} {r : ℝ} {g : ℝ → E}
    (hr : 0 < r) (hg : ContDiffOn ℝ m g (Icc (-r) r)) :
    ContDiffOn ℝ ((m : ℕ∞ω) + 1) (modeIntegral l g) (Icc (-r) r) := by
  have hs : UniqueDiffOn ℝ (Icc (-r) r) :=
    uniqueDiffOn_Icc ((neg_lt_zero.mpr hr).trans hr)
  rw [contDiffOn_succ_iff_derivWithin hs]
  have hd (x : ℝ) (hx : x ∈ Icc (-r) r) :=
    hasDerivWithinAt_modeIntegral_eq_average l hg.continuousOn hx
  exact ⟨fun x hx => (hd x hx).differentiableWithinAt, fun h => by simp at h,
    (hg.sub ((contDiffOn_modeIntegralAverage_Icc l hr hg).const_smul _)).congr
      (fun x hx => (hd x hx).derivWithin (hs x hx))⟩

private theorem contDiffOn_succ_modePrimitive_Icc {m : ℕ} {g : ℝ → E} {r : ℝ}
    (hr : 0 < r) (hg : ContDiffOn ℝ m g (Icc (-r) r)) :
    ContDiffOn ℝ ((m : ℕ∞ω) + 1) (fun y => ∫ t in (0 : ℝ)..y, g t) (Icc (-r) r) := by
  have hs : UniqueDiffOn ℝ (Icc (-r) r) :=
    uniqueDiffOn_Icc ((neg_lt_zero.mpr hr).trans hr)
  rw [contDiffOn_succ_iff_derivWithin hs]
  have hd := fun x hx => hasDerivWithinAt_modePrimitive hg.continuousOn (x := x) hx
  exact ⟨fun x hx => (hd x hx).differentiableWithinAt, fun h => by simp at h,
    hg.congr (fun x hx => (hd x hx).derivWithin (hs x hx))⟩

/-- Both components of a continuous solution of the regular mode integral equations
are smooth on the closed source interval, including at the origin. -/
theorem contDiffOn_of_mode_integral_equations_Icc (l : ℕ) {r : ℝ}
    {𝕜 : Type*} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {h u v : ℝ → E} {c₀ c₁ : ℝ → 𝕜} {u₀ : E} (hr : 0 < r)
    (hh : ContDiffOn ℝ ∞ h (Icc (-r) r))
    (hc₀ : ContDiffOn ℝ ∞ c₀ (Icc (-r) r))
    (hc₁ : ContDiffOn ℝ ∞ c₁ (Icc (-r) r))
    (hu : ContinuousOn u (Icc (-r) r)) (hv : ContinuousOn v (Icc (-r) r))
    (hu_eq : EqOn u (fun x => u₀ + ∫ t in (0 : ℝ)..x, v t) (Icc (-r) r))
    (hv_eq : EqOn v (modeIntegral l (fun x => h x + c₁ x • v x + c₀ x • u x))
      (Icc (-r) r)) :
    ContDiffOn ℝ ∞ u (Icc (-r) r) ∧ ContDiffOn ℝ ∞ v (Icc (-r) r) := by
  have hall (m : ℕ) :
      ContDiffOn ℝ m u (Icc (-r) r) ∧ ContDiffOn ℝ m v (Icc (-r) r) := by
    induction m with
    | zero => exact ⟨contDiffOn_zero.mpr hu, contDiffOn_zero.mpr hv⟩
    | succ m ih =>
      have hm : (m : ℕ∞ω) ≤ ∞ := by simp
      have hsource := ((hh.of_le hm).add ((hc₁.of_le hm).smul ih.2)).add
        ((hc₀.of_le hm).smul ih.1)
      exact ⟨(contDiffOn_const.add (contDiffOn_succ_modePrimitive_Icc hr ih.2)).congr hu_eq,
        (contDiffOn_succ_modeIntegral_Icc l hr hsource).congr hv_eq⟩
  exact ⟨contDiffOn_infty.mpr (fun m => (hall m).1),
    contDiffOn_infty.mpr (fun m => (hall m).2)⟩

omit [CompleteSpace E] in
private theorem contDiffOn_mode_Ioo_of_Icc {n : ℕ∞ω} {f : ℝ → E} {r : ℝ}
    (h : ∀ s > 0, Icc (-s) s ⊆ Ioo (-r) r → ContDiffOn ℝ n f (Icc (-s) s)) :
    ContDiffOn ℝ n f (Ioo (-r) r) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨s, hxs, hsub⟩ := exists_mode_radius hx
  refine ⟨Ioo (-s) s, isOpen_Ioo, hxs, (h s ((abs_nonneg x).trans_lt (abs_lt.mpr hxs)) hsub).mono ?_⟩
  exact inter_subset_right.trans Ioo_subset_Icc_self

/-- The mode derivative on the open interval extends through the origin by the average formula. -/
theorem hasDerivAt_modeIntegral_eq_average (l : ℕ) {g : ℝ → E} {r x : ℝ}
    (hg : ContinuousOn g (Ioo (-r) r)) (hx : x ∈ Ioo (-r) r) :
    HasDerivAt (modeIntegral l g)
      (g x - (↑(2 * l + 2 : ℕ) : ℝ) • modeIntegralAverage l g x) x := by
  obtain ⟨s, hxs, hsub⟩ := exists_mode_radius hx
  exact hasDerivAt_of_local_mode_interval hxs
    (hasDerivWithinAt_modeIntegral_eq_average l (hg.mono hsub) (Ioo_subset_Icc_self hxs))

/-- The regular radial primitive gains one derivative on the symmetric open interval. -/
theorem contDiffOn_succ_modeIntegral (l : ℕ) {m : ℕ} {g : ℝ → E} {r : ℝ}
    (hg : ContDiffOn ℝ m g (Ioo (-r) r)) :
    ContDiffOn ℝ ((m : ℕ∞ω) + 1) (modeIntegral l g) (Ioo (-r) r) :=
  contDiffOn_mode_Ioo_of_Icc (fun _ hs hsub => contDiffOn_succ_modeIntegral_Icc l hs (hg.mono hsub))

/-- A global source of finite regularity gives a global mode primitive one derivative smoother. -/
theorem contDiff_succ_modeIntegral (l : ℕ) {m : ℕ} {g : ℝ → E} (hg : ContDiff ℝ m g) :
    ContDiff ℝ ((m : ℕ∞ω) + 1) (modeIntegral l g) := by
  rw [← contDiffOn_univ]
  apply contDiffOn_of_locally_contDiffOn
  intro x _
  refine ⟨Ioo (-(|x| + 1)) (|x| + 1), isOpen_Ioo, abs_lt.mp (lt_add_one _), ?_⟩
  rw [univ_inter]
  exact contDiffOn_succ_modeIntegral l hg.contDiffOn

/-- Both components of a continuous solution of the regular mode integral equations
are smooth on the symmetric open interval. -/
theorem contDiffOn_of_mode_integral_equations (l : ℕ) {r : ℝ}
    {𝕜 : Type*} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {h u v : ℝ → E} {c₀ c₁ : ℝ → 𝕜} {u₀ : E}
    (hh : ContDiffOn ℝ ∞ h (Ioo (-r) r))
    (hc₀ : ContDiffOn ℝ ∞ c₀ (Ioo (-r) r))
    (hc₁ : ContDiffOn ℝ ∞ c₁ (Ioo (-r) r))
    (hu : ContinuousOn u (Ioo (-r) r)) (hv : ContinuousOn v (Ioo (-r) r))
    (hu_eq : EqOn u (fun x => u₀ + ∫ t in (0 : ℝ)..x, v t) (Ioo (-r) r))
    (hv_eq : EqOn v (modeIntegral l (fun x => h x + c₁ x • v x + c₀ x • u x))
      (Ioo (-r) r)) :
    ContDiffOn ℝ ∞ u (Ioo (-r) r) ∧ ContDiffOn ℝ ∞ v (Ioo (-r) r) := by
  have hlocal (s : ℝ) (hs : 0 < s) (hsub : Icc (-s) s ⊆ Ioo (-r) r) :=
    contDiffOn_of_mode_integral_equations_Icc l hs (hh.mono hsub) (hc₀.mono hsub) (hc₁.mono hsub)
      (hu.mono hsub) (hv.mono hsub) (hu_eq.mono hsub) (hv_eq.mono hsub)
  exact ⟨contDiffOn_mode_Ioo_of_Icc (fun s hs hsub => (hlocal s hs hsub).1),
    contDiffOn_mode_Ioo_of_Icc (fun s hs hsub => (hlocal s hs hsub).2)⟩

end NLW
