module

public import NLW.Angular.InwardPacketInitialGraph

import all NLW.Angular.InwardActualTrace
import all NLW.Angular.InwardGraphJetBudget
import NLW.Angular.InwardTaper
import NLW.Angular.InwardExteriorTiltJets
import NLW.Angular.FrameSupport
import NLW.Angular.UniformPullback
import NLW.Angular.JointJetBound
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Whole-plane jets of the inward packet blend -/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane
local notation "Chart" => ℝ × Phase

private theorem collar_continuous_planarNorm : Continuous frameChartPlanarNorm := by
  unfold frameChartPlanarNorm
  fun_prop

/-- The global smooth cutoff has an explicit loss of one inverse collar
radius per derivative. The unit-radius constants depend only on the order. -/
theorem exists_norm_iteratedFDeriv_inwardSpatialTaper_le (n : ℕ) :
    ∃ B ≥ 0, ∀ {D : ℝ}, 0 < D → ∀ j ≤ n, ∀ y : Plane,
      ‖iteratedFDeriv ℝ j (inwardSpatialTaper D) y‖ ≤ B * D⁻¹ ^ j := by
  have hs : ContDiff ℝ ∞ unitInwardTaper := by
    have h : inwardSpatialTaper 1 = unitInwardTaper := by
      funext y
      change unitInwardTaper ((1 : ℝ)⁻¹ • y) = _
      rw [inv_one, one_smul]
    rw [← h]
    exact contDiff_inwardSpatialTaper 1
  have hc : HasCompactSupport unitInwardTaper := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 4)
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have he : ‖y‖ ≤ frameChartPlanarNorm y := by
      rw [norm_prod_le_iff]
      constructor
      · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [Real.norm_eq_abs, sq_abs, frameChart_pair_norm_sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [Real.norm_eq_abs, sq_abs, frameChart_pair_norm_sq]
        exact le_add_of_nonneg_left (sq_nonneg _)
    by_contra! hn
    apply hy
    have hz := inwardSpatialTaper_eq_zero (D := 1) zero_lt_one
      (y := y) (by linarith only [hn, he])
    change unitInwardTaper ((1 : ℝ)⁻¹ • y) = 0 at hz
    rwa [inv_one, one_smul] at hz
  obtain ⟨B, hB, hb⟩ := hc.exists_bound_iteratedFDeriv hs n
  refine ⟨B, hB, fun {D} hD j hj y => ?_⟩
  change ‖iteratedFDeriv ℝ j (fun y => unitInwardTaper (D⁻¹ • y)) y‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul _ (hs.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hD.le) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb j hj _) (pow_nonneg (inv_nonneg.mpr hD.le) _)

private theorem collar_norm_iteratedFDeriv_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : F → G}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- Multiplication by the packet cutoff needs bounds for the other factor
only on the closed support disk. The binomial sum records the finite
derivative losses even when the collar radius is small. -/
theorem norm_iteratedFDeriv_inwardSpatialTaper_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Plane) (hL : ‖L‖ ≤ 1)
    {D B : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E)
    (hτ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (inwardSpatialTaper D) (L x)‖ ≤ B * D⁻¹ ^ j)
    (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hjet : frameChartPlanarNorm (L x) ≤ 4 * D →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C j) :
    ‖iteratedFDeriv ℝ n (fun y => inwardSpatialTaper D (L y) * f y) x‖ ≤
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (B * D⁻¹ ^ j) * C (n - j) := by
  by_cases hx : frameChartPlanarNorm (L x) ≤ 4 * D
  · refine (norm_iteratedFDeriv_mul_le ((contDiff_inwardSpatialTaper D).comp L.contDiff)
      hf x (by simp)).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range_succ_iff.mp hj
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left ((collar_norm_iteratedFDeriv_comp_le L hL
        (contDiff_inwardSpatialTaper D) j x).trans (hτ j hj')) (by positivity))
      (hjet hx _ (Nat.sub_le n j)) (norm_nonneg _) (by positivity)
  · have he : (fun y => inwardSpatialTaper D (L y) * f y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_const (collar_continuous_planarNorm.comp
        L.continuous)).mem_nhds (lt_of_not_ge hx)] with y hy
      have hy' : 4 * D < frameChartPlanarNorm (L y) := hy
      rw [inwardSpatialTaper_eq_zero hD hy'.le, zero_mul]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    have hz : iteratedFDeriv ℝ n (fun _ : E => (0 : ℝ)) x = 0 := by
      cases n with
      | zero => ext w; rw [iteratedFDeriv_zero_apply]; rfl
      | succ n => rw [iteratedFDeriv_succ_const, Pi.zero_apply]
    rw [hz, norm_zero]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (hC (n - j))

private theorem collar_norm_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => c * f y) x‖ = |c| * ‖iteratedFDeriv ℝ n f x‖ := by
  change ‖iteratedFDeriv ℝ n (c • f) x‖ = _
  rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs]

private theorem collar_norm_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (n : ℕ) (x : ℝ × E) :
    ‖iteratedFDeriv ℝ n (fun y : ℝ × E => b y.1) x‖ ≤ |iteratedDeriv n b x.1| := by
  calc
    _ ≤ ‖iteratedFDeriv ℝ n b x.1‖ :=
      collar_norm_iteratedFDeriv_comp_le (ContinuousLinearMap.fst ℝ ℝ E)
        (ContinuousLinearMap.norm_fst_le ℝ ℝ E) hb n x
    _ = _ := by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

/-- A bound on unit tangential arguments is an operator-norm bound,
including the zeroth derivative with no directional arguments. -/
theorem collar_norm_multilinear_le_of_unit_args {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v, (∀ i, ‖v i‖ ≤ 1) → |A v| ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  let u := fun i => ‖v i‖⁻¹ • v i
  have hu (i : Fin n) : ‖u i‖ ≤ 1 := by
    by_cases hi : v i = 0
    · simp [u, hi]
    · rw [show u i = ‖v i‖⁻¹ • v i from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
  have he : (fun i => ‖v i‖ • u i) = v := by
    funext i
    by_cases hi : v i = 0
    · simp [u, hi]
    · rw [show u i = ‖v i‖⁻¹ • v i from rfl, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hi), one_smul]
  conv_lhs => rw [← he, A.map_smul_univ, norm_smul,
    Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg (v i)), mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using h u hu)
    (Finset.prod_nonneg fun i _ => norm_nonneg (v i))

/-- The closed-half-line mixed jet bounds stated with unit tangential
directions supply the mixed slice operator norms, with the same constant. -/
theorem norm_iteratedFDeriv_inward_actual_trace_slice_le
    {a t C : ℝ} {R : ℝ × InwardTraceParameters → ℝ}
    (hR : ContDiffOn ℝ ∞ R (Ici a ×ˢ univ)) (ht : a ≤ t)
    (x : InwardTraceParameters) (n j : ℕ) (hC : 0 ≤ C)
    (h : ∀ w : Fin n → InwardTraceParameters, (∀ i, ‖w i‖ ≤ 1) →
      |inwardActualTraceJet a R j w t x| ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => iteratedDerivWithin j (fun s => R (s, y)) (Ici a) t) x‖ ≤ C := by
  apply collar_norm_multilinear_le_of_unit_args hC
  intro w hw
  rw [← InwardSequenceStage.iteratedFDerivWithin_mixed_radial hR ht x n j w]
  exact h w hw

private theorem collar_deriv_radial_slice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : E) :
    deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
  have h : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hf.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t h).deriv

private theorem collar_iteratedDeriv_scaled {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ε : ℝ) (m : ℕ) :
    iteratedDeriv m (fun t => f (1 + ε * t)) =
      fun t => ε ^ m * iteratedDeriv m f (1 + ε * t) := by
  have hshift : ContDiff ℝ ∞ (fun t => f (1 + t)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h := iteratedDeriv_comp_const_mul (hshift.of_le (by simp)) (n := m) ε
  rw [iteratedDeriv_comp_const_add] at h
  exact h

/-- For a smooth velocity on the closed half-line, mixed tangential and
radial slice bounds give the joint derivative bound in the chart with
radius `1 + ε * r`. Exactly `ε ^ j` accompanies the `j` extra radial
derivatives, with one unscaled radial derivative already in the field. -/
theorem norm_iteratedFDeriv_inward_scaled_radial_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a ε r C : ℝ} {R : ℝ × E → ℝ} (hR : ContDiff ℝ ∞ R)
    (hε : 0 < ε) (hr : a ≤ 1 + ε * r) (x : E) (n : ℕ) (hC : 0 ≤ C)
    (hjet : ∀ j k : ℕ, j + k = n →
      ‖iteratedFDeriv ℝ k (fun y => iteratedDerivWithin (j + 1)
        (fun t => R (t, y)) (Ici a) (1 + ε * r)) x‖ ≤ C / ε ^ j) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × E =>
      fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)) (r, x)‖ ≤ (2 : ℝ) ^ n * C := by
  let f := fun p : ℝ × E => fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)
  have hf : ContDiff ℝ ∞ f := (contDiff_inwardTraceDirectional hR _).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
  let b := (a - 1) / ε
  have hb : b ≤ r := (div_le_iff₀ hε).2 (by linarith only [hr])
  have hs : UniqueDiffOn ℝ (Ici b ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Ici b).prod uniqueDiffOn_univ
  have hpoint : (r, x) ∈ Ici b ×ˢ (univ : Set E) := ⟨hb, mem_univ _⟩
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.contDiffAt.of_le (by simp)) hpoint]
  apply norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ hb (mem_univ x)
    n hf.contDiffOn hC
  intro j k hjk
  have hEq : (fun y => iteratedDerivWithin j (fun t => f (t, y)) (Ici b) r) =
      fun y => ε ^ j * iteratedDeriv (j + 1) (fun t => R (t, y)) (1 + ε * r) := by
    funext y
    have hsmooth : ContDiff ℝ ∞ (fun t => R (t, y)) :=
      hR.comp (contDiff_id.prodMk contDiff_const)
    have hder : ContDiff ℝ ∞ (deriv (fun t => R (t, y))) :=
      (hsmooth.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
    have hslice : ContDiff ℝ ∞ (fun t => f (t, y)) :=
      hf.comp (contDiff_id.prodMk contDiff_const)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici b)
      (hslice.contDiffAt.of_le (by simp)) hb]
    change iteratedDeriv j (fun t => f (t, y)) r = _
    simp only [f, ← collar_deriv_radial_slice hR]
    rw [collar_iteratedDeriv_scaled hder, iteratedDeriv_succ']
  have hwithin : (fun y => iteratedDerivWithin (j + 1) (fun t => R (t, y))
      (Ici a) (1 + ε * r)) = fun y => iteratedDeriv (j + 1) (fun t => R (t, y)) (1 + ε * r) := by
    funext y
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a)
      ((hR.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp)) hr
  have hjet' := hjet j k hjk
  rw [hwithin] at hjet'
  have haux : ∀ (m : ℕ) (G : ℝ × E → ℝ), ContDiff ℝ ∞ G →
      ContDiff ℝ ∞ (fun p : ℝ × E => iteratedDeriv m (fun t => G (t, p.2)) p.1) := by
    intro m
    induction m with
    | zero => intro G hG; simpa only [iteratedDeriv_zero, Prod.eta] using hG
    | succ m ih =>
      intro G hG
      have he' (y : E) : deriv (fun t => G (t, y)) =
          fun t => inwardTraceDirectional (1, 0) G (t, y) :=
        funext fun t => collar_deriv_radial_slice hG t y
      simp only [iteratedDeriv_succ', he']
      exact ih _ (contDiff_inwardTraceDirectional hG _)
  have hsm : ContDiff ℝ ∞ (fun y => iteratedDeriv (j + 1)
      (fun t => R (t, y)) (1 + ε * r)) :=
    (haux _ R hR).comp (contDiff_const.prodMk contDiff_id)
  rw [hEq, collar_norm_const_mul _ hsm, abs_of_nonneg (pow_nonneg hε.le _)]
  exact (mul_le_mul_of_nonneg_left hjet' (pow_nonneg hε.le _)).trans_eq
    (mul_div_cancel₀ _ (pow_ne_zero _ hε.ne'))

private abbrev collarSlow : Phase →L[ℝ] Plane := ContinuousLinearMap.snd ℝ Plane Plane

private abbrev collarChartSlow : Chart →L[ℝ] Plane :=
  collarSlow.comp (ContinuousLinearMap.snd ℝ ℝ Phase)

private theorem collarChartSlow_norm : ‖collarChartSlow‖ ≤ 1 :=
  calc
    ‖collarChartSlow‖ ≤ ‖collarSlow‖ * ‖ContinuousLinearMap.snd ℝ ℝ Phase‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ Plane Plane)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ Phase) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

/-- On the whole plane the smaller blend equals the background plus the
smaller cutoff times the outer blend minus the background. The outer blend
agrees with the actual chart velocity on a neighborhood of the closed
support of the smaller cutoff. -/
theorem inwardPacketInitialVelocity_eq_outer_blend {D J : ℝ}
    (hD : 0 < D) (hDJ : 8 * D < J) (p : UnitSphere) (ρ : ℝ)
    {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V) (z : Chart) :
    inwardPacketInitialVelocity p J D ρ g V z =
      2 * deriv g z.1 + inwardSpatialTaper D z.2.2 *
        (inwardPacketInitialVelocity p J (2 * D) ρ g V z - 2 * deriv g z.1) := by
  rw [inwardPacketInitialVelocity_eq hD (by linarith only [hD, hDJ]) p ρ hg hV z]
  by_cases hz : frameChartPlanarNorm z.2.2 ≤ 4 * D
  · rw [inwardPacketInitialVelocity_eq (show 0 < 2 * D by positivity)
      (by linarith only [hDJ]) p ρ hg hV z,
      inwardSpatialTaper_eq_one (show 0 < 2 * D by positivity)
        (show frameChartPlanarNorm z.2.2 ≤ 3 * (2 * D) by linarith only [hD, hz])]
    ring
  · rw [inwardSpatialTaper_eq_zero hD (le_of_not_ge hz)]
    ring

/-- The canceled radius-one trace of the smaller blend has a global jet
bound using only jets on its closed support disk and the scalar background
trace. The loss at order `n` is the displayed finite Leibniz sum. -/
theorem norm_iteratedFDeriv_inwardPacketInitialVelocity_trace_le
    {D J ε B Cb : ℝ} (hD : 0 < D) (hDJ : 8 * D < J) (hε : 0 < ε)
    (p : UnitSphere) (ρ : ℝ) (N n : ℕ)
    {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ} {Q : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V) (hQ : ContDiff ℝ ∞ Q)
    (hB : 0 ≤ B) (hCb : 0 ≤ Cb) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hbg : |(2 * deriv g 1 - 1) / ε ^ 2| ≤ Cb) (z : Phase)
    (hτ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (inwardSpatialTaper D) z.2‖ ≤ B * D⁻¹ ^ j)
    (hlocal : frameChartPlanarNorm z.2 ≤ 4 * D →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y : Phase =>
        (inwardPacketInitialVelocity p J (2 * D) ρ g V (1, y) -
          (1 + ε * fderiv ℝ Q y (angularTime N, 0))) / ε ^ 2) z‖ ≤ C j) :
    ‖iteratedFDeriv ℝ n (fun y : Phase =>
        (inwardPacketInitialVelocity p J D ρ g V (1, y) -
          (1 + ε * fderiv ℝ (inwardPacketInitialQuadratic D Q) y (angularTime N, 0))) /
          ε ^ 2) z‖ ≤
      Cb + ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (B * D⁻¹ ^ j) * (C (n - j) + Cb) := by
  let b := (2 * deriv g 1 - 1) / ε ^ 2
  let f := fun y : Phase =>
    (inwardPacketInitialVelocity p J (2 * D) ρ g V (1, y) -
      (1 + ε * fderiv ℝ Q y (angularTime N, 0))) / ε ^ 2
  have hf : ContDiff ℝ ∞ f := by
    have hR := contDiff_inwardPacketInitialVelocity (show 0 < 2 * D by positivity)
      (show 4 * (2 * D) < J by linarith only [hDJ]) p ρ hg hV
    exact ((hR.comp (contDiff_const.prodMk contDiff_id)).sub
      (contDiff_const.add (contDiff_const.mul (contDiff_inwardTraceDirectional hQ _)))).div_const _
  have hconst (j : ℕ) : ‖iteratedFDeriv ℝ j (fun _ : Phase => b) z‖ ≤ Cb := by
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbg
    | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hCb
  have he : (fun y : Phase =>
      (inwardPacketInitialVelocity p J D ρ g V (1, y) -
        (1 + ε * fderiv ℝ (inwardPacketInitialQuadratic D Q) y (angularTime N, 0))) / ε ^ 2) =
      fun y => b + inwardSpatialTaper D y.2 * (f y - b) := by
    funext y
    rw [inwardPacketInitialVelocity_trace_sub_eq hD (by linarith only [hD, hDJ]) p ρ ε N hg hV hQ]
    by_cases hy : frameChartPlanarNorm y.2 ≤ 4 * D
    · dsimp only [f, b]
      rw [inwardPacketInitialVelocity_eq (show 0 < 2 * D by positivity)
        (show 4 * (2 * D) < J by linarith only [hDJ]) p ρ hg hV,
        inwardSpatialTaper_eq_one (show 0 < 2 * D by positivity)
          (show frameChartPlanarNorm y.2 ≤ 3 * (2 * D) by linarith only [hy, hD])]
      field_simp [hε.ne']
      ring
    · rw [inwardSpatialTaper_eq_zero hD (le_of_not_ge hy)]
      dsimp only [b]
      ring
  have hp : ContDiff ℝ ∞ (fun y : Phase => inwardSpatialTaper D y.2 * (f y - b)) :=
    ((contDiff_inwardSpatialTaper D).comp contDiff_snd).mul (hf.sub contDiff_const)
  rw [he, fun_iteratedFDeriv_add (f := fun _ : Phase => b)
    contDiff_const (hp.of_le (by simp))]
  refine (norm_add_le _ _).trans (add_le_add (hconst n) ?_)
  exact norm_iteratedFDeriv_inwardSpatialTaper_mul_le collarSlow
    (ContinuousLinearMap.norm_snd_le ℝ Plane Plane) hD hB (hf.sub contDiff_const) n z hτ
    (fun j => C j + Cb) (fun j => add_nonneg (hC j) hCb) (fun hz j hj => by
      rw [fun_iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by simp)) contDiffAt_const]
      exact (norm_sub_le _ _).trans (add_le_add (hlocal hz j hj) (hconst j)))

/-- Mixed directional estimates from the common history can be inserted
directly into the scaled joint radial estimate. The power `ε ^ (j + 1)`
normalizes a velocity jet with `j + 1` radial slots. -/
theorem norm_iteratedFDeriv_inward_scaled_radial_le_of_trace_jets
    {a ε r C : ℝ} {R : ℝ × InwardTraceParameters → ℝ}
    (hR : ContDiff ℝ ∞ R) (hε : 0 < ε) (hr : a ≤ 1 + ε * r)
    (x : InwardTraceParameters) (n : ℕ) (hC : 0 ≤ C)
    (hjet : ∀ j k : ℕ, j + k = n → ∀ w : Fin k → InwardTraceParameters,
      (∀ i, ‖w i‖ ≤ 1) →
      ε ^ (j + 1) * |inwardActualTraceJet a R (j + 1) w (1 + ε * r) x| ≤ C * ε) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × InwardTraceParameters =>
      fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)) (r, x)‖ ≤ (2 : ℝ) ^ n * C := by
  refine norm_iteratedFDeriv_inward_scaled_radial_le hR hε hr x n hC (fun j k hjk => ?_)
  apply norm_iteratedFDeriv_inward_actual_trace_slice_le hR.contDiffOn hr x k (j + 1)
    (div_nonneg hC (pow_nonneg hε.le _))
  intro w hw
  apply (le_div_iff₀ (pow_pos hε _)).2
  have hh := hjet j k hjk w hw
  rw [pow_succ, mul_comm (ε ^ j) ε, mul_assoc, mul_comm C ε] at hh
  simpa only [mul_comm] using le_of_mul_le_mul_left hh hε

/-- Radial differentiation commutes with the spatial blend before or
after the radius is scaled. -/
theorem fderiv_inwardPacketInitialVelocity_eq_outer_blend {D J : ℝ} {ε : ℝ}
    (hD : 0 < D) (hDJ : 8 * D < J) (p : UnitSphere) (ρ : ℝ)
    {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V) (z : Chart) :
    fderiv ℝ (inwardPacketInitialVelocity p J D ρ g V) (1 + ε * z.1, z.2) (1, 0) =
      2 * iteratedDeriv 2 g (1 + ε * z.1) + inwardSpatialTaper D z.2.2 *
        (fderiv ℝ (inwardPacketInitialVelocity p J (2 * D) ρ g V) (1 + ε * z.1, z.2)
          (1, 0) - 2 * iteratedDeriv 2 g (1 + ε * z.1)) := by
  let R := inwardPacketInitialVelocity p J D ρ g V
  let W := inwardPacketInitialVelocity p J (2 * D) ρ g V
  have hR : ContDiff ℝ ∞ R := contDiff_inwardPacketInitialVelocity hD
    (by linarith only [hD, hDJ]) p ρ hg hV
  have hW : ContDiff ℝ ∞ W := contDiff_inwardPacketInitialVelocity (by positivity)
    (by linarith only [hDJ]) p ρ hg hV
  rw [← collar_deriv_radial_slice hR, ← collar_deriv_radial_slice hW]
  have he : (fun t => R (t, z.2)) =
      fun t => 2 * deriv g t + inwardSpatialTaper D z.2.2 * (W (t, z.2) - 2 * deriv g t) :=
    funext fun t => inwardPacketInitialVelocity_eq_outer_blend hD hDJ p ρ hg hV (t, z.2)
  rw [he]
  have hg' : ContDiff ℝ ∞ (deriv g) :=
    (hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
  have h₁ : ContDiff ℝ ∞ (fun t => 2 * deriv g t) := contDiff_const.mul hg'
  have h₂ : ContDiff ℝ ∞ (fun t => W (t, z.2) - 2 * deriv g t) :=
    (hW.comp (contDiff_id.prodMk contDiff_const)).sub h₁
  have hd₁ := h₁.differentiable (by simp) (1 + ε * z.1)
  have hd₂ := h₂.differentiable (by simp) (1 + ε * z.1)
  have hwSlice : ContDiff ℝ ∞ (fun t => W (t, z.2)) :=
    hW.comp (contDiff_id.prodMk contDiff_const)
  have hdW := hwSlice.differentiable (by simp) (1 + ε * z.1)
  rw [deriv_fun_add hd₁ (hd₂.const_mul (inwardSpatialTaper D z.2.2)),
    deriv_const_mul_field (inwardSpatialTaper D z.2.2), deriv_fun_sub hdW hd₁,
    deriv_const_mul_field (2 : ℝ),
    iteratedDeriv_succ, iteratedDeriv_one]

/-- Scaled joint radial jets pass through the actual packet cutoff with the
same finite Leibniz loss as the radius-one jets. The local term is the
difference from the same radial background on the closed support disk. -/
theorem norm_iteratedFDeriv_inwardPacketInitialVelocity_scaled_radial_le
    {D J ε B Cb : ℝ} (hD : 0 < D) (hDJ : 8 * D < J)
    (p : UnitSphere) (ρ : ℝ) (n : ℕ)
    {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    (hB : 0 ≤ B) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (z : Chart)
    (hbg : |iteratedDeriv n (fun r => 2 * iteratedDeriv 2 g (1 + ε * r)) z.1| ≤ Cb)
    (hτ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (inwardSpatialTaper D) z.2.2‖ ≤ B * D⁻¹ ^ j)
    (hlocal : frameChartPlanarNorm z.2.2 ≤ 4 * D →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y : Chart =>
        fderiv ℝ (inwardPacketInitialVelocity p J (2 * D) ρ g V) (1 + ε * y.1, y.2) (1, 0) -
          2 * iteratedDeriv 2 g (1 + ε * y.1)) z‖ ≤ C j) :
    ‖iteratedFDeriv ℝ n (fun y : Chart =>
      fderiv ℝ (inwardPacketInitialVelocity p J D ρ g V) (1 + ε * y.1, y.2) (1, 0)) z‖ ≤
      Cb + ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (B * D⁻¹ ^ j) * C (n - j) := by
  let b := fun t => 2 * iteratedDeriv 2 g (1 + ε * t)
  let f := fun y : Chart =>
    fderiv ℝ (inwardPacketInitialVelocity p J (2 * D) ρ g V) (1 + ε * y.1, y.2) (1, 0) -
      b y.1
  have hb : ContDiff ℝ ∞ b := by
    have hg' : ContDiff ℝ ∞ (deriv g) :=
      (hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
    have hg'' : ContDiff ℝ ∞ (deriv (deriv g)) :=
      (hg'.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
    dsimp only [b]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact contDiff_const.mul (hg''.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hf : ContDiff ℝ ∞ f := by
    have h := contDiff_inwardPacketInitialVelocity (show 0 < 2 * D by positivity)
      (show 4 * (2 * D) < J by linarith only [hDJ]) p ρ hg hV
    exact ((contDiff_inwardTraceDirectional h _).comp
      ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).sub
      (hb.comp contDiff_fst)
  have he := funext (fun y =>
    fderiv_inwardPacketInitialVelocity_eq_outer_blend (ε := ε) hD hDJ p ρ hg hV y)
  rw [he]
  change ‖iteratedFDeriv ℝ n (fun y => b y.1 + inwardSpatialTaper D y.2.2 * f y) z‖ ≤ _
  have hc : ContDiff ℝ ∞ (fun y : Chart => b y.1) := hb.comp contDiff_fst
  have hp : ContDiff ℝ ∞ (fun y : Chart => inwardSpatialTaper D y.2.2 * f y) :=
    ((contDiff_inwardSpatialTaper D).comp contDiff_snd.snd).mul hf
  rw [fun_iteratedFDeriv_add (hc.of_le (by simp)) (hp.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add ((collar_norm_radial hb n z).trans hbg)
    (norm_iteratedFDeriv_inwardSpatialTaper_mul_le collarChartSlow
      collarChartSlow_norm hD hB hf n z hτ C hC hlocal))

/-- The affine radial rescaling is a contraction when `|ε| ≤ 1`.
For a smooth difference of velocities, one extra jet of the difference
controls every scaled joint jet of its radial derivative. -/
theorem norm_iteratedFDeriv_scaled_radial_of_joint_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : |ε| ≤ 1) {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (z : ℝ × E) :
    ‖iteratedFDeriv ℝ n (fun y : ℝ × E =>
      fderiv ℝ F (1 + ε * y.1, y.2) (1, 0)) z‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) F (1 + ε * z.1, z.2)‖ := by
  let L : (ℝ × E) →L[ℝ] (ℝ × E) :=
    (ε • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(ε * y.1, y.2)‖ ≤ 1 * ‖y‖
    rw [Prod.norm_mk, one_mul, norm_mul, Real.norm_eq_abs ε]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hε).trans (norm_fst_le y))
      (norm_snd_le y)
  let F' := fun y : ℝ × E => fderiv ℝ F y (1, 0)
  let b : ℝ × E := (1, 0)
  let H := fun y => F' (b + y)
  have hH : ContDiff ℝ ∞ H := (contDiff_inwardTraceDirectional hF _).comp
    (contDiff_const.add contDiff_id)
  have he : (fun y : ℝ × E => fderiv ℝ F (1 + ε * y.1, y.2) (1, 0)) = H ∘ L := by
    funext y
    change fderiv ℝ F (1 + ε * y.1, y.2) (1, 0) =
      fderiv ℝ F (1 + ε * y.1, 0 + y.2) (1, 0)
    rw [zero_add]
  rw [he]
  refine (collar_norm_iteratedFDeriv_comp_le L hL hH n z).trans ?_
  change ‖iteratedFDeriv ℝ n (fun y => F' (b + y)) (L z)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  change ‖iteratedFDeriv ℝ n F' (1 + ε * z.1, 0 + z.2)‖ ≤ _
  rw [zero_add]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro w
  rw [show (iteratedFDeriv ℝ n F' (1 + ε * z.1, z.2)) w =
      (iteratedFDeriv ℝ n (fderiv ℝ F) (1 + ε * z.1, z.2)) w (1, 0) from
      iteratedFDeriv_clm_apply_const_apply hfd (by simp)]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa only [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
      using (ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ n (fderiv ℝ F) (1 + ε * z.1, z.2)) w))

/-- A canceled radius-one trace bound yields the centered velocity bound
needed for the displaced heat trace. The contribution of the matching
angular slope is recorded at the same tangential order. -/
theorem norm_iteratedFDeriv_inward_velocity_trace_sub_one_le
    {ε C Cq : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {R : Chart → ℝ} {Q : Phase → ℝ} (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (N n : ℕ) (z : Phase)
    (htrace : ‖iteratedFDeriv ℝ n (fun y : Phase =>
      (R (1, y) - (1 + ε * fderiv ℝ Q y (angularTime N, 0))) / ε ^ 2) z‖ ≤ C)
    (hq : ‖iteratedFDeriv ℝ n (fun y : Phase => fderiv ℝ Q y (angularTime N, 0)) z‖ ≤ Cq) :
    ‖iteratedFDeriv ℝ n (fun y : Phase => R (1, y) - 1) z‖ ≤ (C + Cq) * ε := by
  let q := fun y : Phase => fderiv ℝ Q y (angularTime N, 0)
  let f := fun y : Phase => (R (1, y) - (1 + ε * q y)) / ε ^ 2
  have hqs : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hfs : ContDiff ℝ ∞ f :=
    (((hR.comp (contDiff_const.prodMk contDiff_id)).sub
      (contDiff_const.add (contDiff_const.mul hqs))).div_const _)
  have he : (fun y : Phase => R (1, y) - 1) =
      fun y => ε ^ 2 * f y + ε * q y := by
    funext y
    dsimp only [f]
    field_simp [hε.ne']
    ring
  have hfc : ContDiff ℝ ∞ (fun y => ε ^ 2 * f y) := contDiff_const.mul hfs
  have hqc : ContDiff ℝ ∞ (fun y => ε * q y) := contDiff_const.mul hqs
  rw [he, fun_iteratedFDeriv_add (hfc.of_le (by simp)) (hqc.of_le (by simp))]
  refine (norm_add_le _ _).trans ?_
  rw [collar_norm_const_mul _ hfs, collar_norm_const_mul _ hqs,
    abs_of_nonneg (sq_nonneg _), abs_of_pos hε]
  have hC := (norm_nonneg _).trans htrace
  have hpow : ε ^ 2 ≤ ε := by simpa only [pow_two, one_mul] using
    mul_le_mul_of_nonneg_right hε₁ hε.le
  calc
    _ ≤ ε ^ 2 * C + ε * Cq :=
      add_le_add (mul_le_mul_of_nonneg_left htrace (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hq hε.le)
    _ ≤ ε * C + ε * Cq := add_le_add_left (mul_le_mul_of_nonneg_right hpow hC) _
    _ = _ := by ring

/-- Every point of the closed support disk is either in the local
physical packet core or far enough from every packet to use the rapid
history estimate. The extra unit in the exterior distance is kept. -/
theorem InwardPacketData.collar_core_or_packet_exterior
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hD : 1 ≤ D) (hdD : d ≤ D) (hJ : 8 * D < J)
    (k : Fin P.count) {y : Plane} (hy : frameChartPlanarNorm y ≤ 4 * D) :
    let v := frameChartDirection (P.centers k) J y
    dist v (P.centers k) < 3 * D / J ∨
      ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q := by
  classical
  intro v
  by_cases hf : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q
  · exact Or.inr hf
  · push Not at hf
    obtain ⟨i, q, hq, hnear⟩ := hf
    have hJ₀ := zero_lt_one.trans_le P.radius_ge_one
    have hD₀ := zero_lt_one.trans_le hD
    have hyJ : frameChartPlanarNorm y < J := hy.trans_lt (by linarith only [hD₀, hJ])
    have he : J • (v : Space) = frameChart (P.centers k) J y := by
      change J • (sphereNormalize (frameChart (P.centers k) J y) : Space) = _
      rw [coe_sphereNormalize_frameChart _ hJ₀ hyJ.le, smul_smul,
        mul_inv_cancel₀ hJ₀.ne', one_smul]
    let x := sphereDilation hJ₀ v
    have hx : x ∈ frameChartSupport (P.centers k) J (4 * D) :=
      (mem_frameChartSupport_iff (show 4 * D < J by linarith only [hD₀, hJ])).2 ⟨y, hy, he.symm⟩
    have hclose : x ∈ Metric.ball (sphereDilation hJ₀ q) (2 * D) := by
      rw [Metric.mem_ball, show x = sphereDilation hJ₀ v from rfl, dist_sphereDilation, mul_comm]
      exact ((lt_div_iff₀ hJ₀).mp hnear).trans (by linarith only [hdD, hD])
    obtain ⟨hi, _, _, hsep⟩ := P.geometry.frameChart_packet_neighborhood
      hJ₀ hD₀ (by linarith only [hD₀, hJ]) hq hclose
    have hik : i = k := by
      by_contra hne
      have h := hsep hne x hx
      rw [dist_self] at h
      linarith only [h, hD]
    subst i
    rw [show x = sphereDilation hJ₀ v from rfl, dist_sphereDilation, mul_comm] at hi
    exact Or.inl ((lt_div_iff₀ hJ₀).2 hi)

/-- The physical chart with the independent lifted phase loses at most
one power of epsilon at every positive derivative order. The constant
depends on the order and the fixed shear coefficient. -/
theorem exists_norm_iteratedFDeriv_inward_packet_velocity_chart_le
    (n : ℕ) (hn : 0 < n) (ρ : ℝ) :
    ∃ C ≥ 0, ∀ (p : UnitSphere) {J ε : ℝ}, 1 ≤ J → 0 < ε → ε ≤ 1 →
      ∀ z : Chart, frameChartPlanarNorm z.2.2 ≤ J / 2 →
      ‖iteratedFDeriv ℝ n (fun y : Chart =>
        (y.1, frameChart p J y.2.2, y.2.1 - (ρ / ε) • y.2.2)) z‖ ≤ C * ε⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_inwardExteriorChart_le n hn ρ
  refine ⟨1 + C, by positivity, fun p J ε hJ hε hε₁ z hz => ?_⟩
  have hJ₀ := zero_lt_one.trans_le hJ
  let L : Chart →L[ℝ] Phase := collarChartSlow.prod
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Phase))
  let M : Chart →L[ℝ] InwardSpherePoint :=
    (ContinuousLinearMap.inl ℝ ℝ (Space × Plane)).comp (ContinuousLinearMap.fst ℝ ℝ Phase)
  let T := fun y : Phase => ((0 : ℝ), frameChart p J y.1, y.2 - (ρ / ε) • y.1)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(y.2.2, y.2.1)‖ ≤ 1 * ‖y‖
    rw [one_mul, Prod.norm_mk]
    exact max_le ((norm_snd_le y.2).trans (norm_snd_le y))
      ((norm_fst_le y.2).trans (norm_snd_le y))
  have hM : ‖M‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(y.1, (0 : Space × Plane))‖ ≤ 1 * ‖y‖
    simpa only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg y.1), one_mul] using
      (norm_fst_le y)
  let U : Set Phase := Prod.fst ⁻¹' frameChartDisk J
  have hU : IsOpen U :=
    (isOpen_lt (collar_continuous_planarNorm.comp continuous_fst) continuous_const)
  have hzU : L z ∈ U := hz.trans_lt (half_lt_self hJ₀)
  have hT : ContDiffOn ℝ ∞ T U := by
    intro y hy
    have hc : ContDiffAt ℝ ∞ (fun y : Phase => frameChart p J y.1) y :=
      (contDiffAt_frameChart p (show y.1 ∈ frameChartDisk J from hy)).comp y
        contDiff_fst.contDiffAt
    exact (contDiffAt_const.prodMk (hc.prodMk
      ((contDiff_snd.sub (contDiff_fst.const_smul _)).contDiffAt))).contDiffWithinAt
  have hTL : ContDiffAt ℝ ∞ (T ∘ L) z :=
    (hT.contDiffAt (hU.mem_nhds hzU)).comp z L.contDiff.contDiffAt
  have hTLj : ‖iteratedFDeriv ℝ n (T ∘ L) z‖ ≤ C * ε⁻¹ := by
    have h := L.iteratedFDerivWithin_comp_right hT hU.uniqueDiffOn
      (hU.preimage L.continuous).uniqueDiffOn hzU (show (n : ℕ∞ω) ≤ ∞ by simp)
    rw [iteratedFDerivWithin_of_isOpen _ (hU.preimage L.continuous) hzU,
      iteratedFDerivWithin_of_isOpen _ hU hzU] at h
    rw [h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
      (hbound p hJ hε hε₁ 0 (L z) hz)
  have hMj : ‖iteratedFDeriv ℝ n (fun y => M y) z‖ ≤ 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun y => M y) = fun _ => M from
      funext fun _ => M.fderiv]
    by_cases hj : j = 0
    · subst j
      simpa only [norm_iteratedFDeriv_zero] using hM
    · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
      exact zero_le_one
  have he : (fun y : Chart => (y.1, frameChart p J y.2.2, y.2.1 - (ρ / ε) • y.2.2)) =
      fun y => M y + (T ∘ L) y := by
    funext y
    change (y.1, frameChart p J y.2.2, y.2.1 - (ρ / ε) • y.2.2) =
      (y.1 + 0, (0 : Space) + frameChart p J y.2.2, 0 + (y.2.1 - (ρ / ε) • y.2.2))
    rw [add_zero, zero_add, zero_add]
  have hm : ContDiffAt ℝ (n : ℕ∞ω) (fun y => M y) z := M.contDiff.contDiffAt
  rw [he, fun_iteratedFDeriv_add_apply hm (hTL.of_le (by simp))]
  exact (norm_add_le _ _).trans ((add_le_add
    (hMj.trans ((one_le_inv₀ hε).2 hε₁)) hTLj).trans_eq (by ring))

namespace InwardSequenceStage

/-- The actual core velocity has arbitrary mixed radial order at the
scaled cost `ε ^ (1 - j)` for the perturbation of the background. The
estimate uses the existing sharp fast reconstruction and the retained slow
coefficient bounds of the same stage. -/
theorem abs_inwardActualTraceJet_core_sub_radial_le
    {a aStar J D d ε K α L Cs Cf : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (S : InwardSequenceStage a (fun _ : Unit => P.count)) (r : ℕ) (k : Fin P.count)
    (ha : 0 < a) (hα : 0 < α) (hL : 0 < L) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hCs : 0 ≤ Cs) (hCf : 0 ≤ Cf)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {V : Plane × ℝ × Space → ℝ} (hV : ∀ m : ℕ, EqOn (iteratedFDeriv ℝ m V)
      (iteratedFDerivWithin ℝ m
        (fun p => S.physicalPotential P A r ε K (inwardRadialPotential α L v)
          (p.2.1, J • p.2.2, p.1)) (univ ×ˢ (Ici a ×ˢ univ))) (univ ×ˢ (Ici a ×ˢ univ)))
    (z : ℝ × InwardTraceParameters) (ht : a ≤ z.1)
    (hK : 0 < K) (htK : z.1 < K / 4)
    (hy : z.2.1 ∈ frameChartDisk J)
    (hx : dist (frameChartDirection (P.centers k) J z.2.1) (P.centers k) < 3 * D / J)
    (n j : ℕ) (w : Fin n → InwardTraceParameters) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hslow : ∀ m ≤ r,
      let G := inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
        (fun q => ((S.slow () m).value q : ℂ))
      ε ^ (m + 2) * ‖iteratedFDeriv ℝ n (fun x => iteratedDerivWithin (j + 1)
        (fun s => G (s, x)) (Ici a) z.1) z.2.1‖ ≤ Cs * ε ^ 2)
    (hfast : ∀ m ≤ r + 2,
      ‖iteratedFDerivWithin ℝ (n + (j + 1))
        (fastTrace (a := fun _ : Unit => a) (fun _ : Unit => P) A.d (u := ()) S k m)
        (inwardAxialDomain a) ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤
        Cf * (if m ≤ 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m))) :
    ε ^ j * |inwardActualTraceJet a (inwardActualChartVelocity P A ε k V) j w z.1 z.2 -
      (if n = 0 then iteratedDeriv j (fun t => radialRatio α L v (radialXi α L t)) z.1 else 0)| ≤
      (2 * ((r + 1 : ℕ) : ℝ) * Cs + 2 * (Cf * (n + (j + 1) : ℕ) +
        ((r + 2 : ℕ) : ℝ) * Cf) + 2 * Cf) * ε := by
  let F := fastTrace (a := fun _ : Unit => a) (fun _ : Unit => P) A.d (u := ()) S k
  have hF' : ∀ m ≤ r + 2, ContDiffOn ℝ ∞ (F m) (inwardAxialDomain a) := by
    intro m hm
    exact ((hF k m hm).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct A.d).1
  have hsplit := iteratedFDerivWithin_inwardActualChartVelocity_split
    P A S r ha hα hL hv hF hV k z ht hK htK hy hx n j w
  have hb := abs_chartSlow_velocity_jet_le P S r k n j ht w hw hslow hε.le
  obtain ⟨hf, hf₀⟩ := abs_fastTrace_velocity_sub_axial_le hε hε₁ hCf F r hF' ht j hw hfast
  dsimp only at hsplit hb hf hf₀
  let B := 2 * (Cf * (n + (j + 1) : ℕ) + ((r + 2 : ℕ) : ℝ) * Cf)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have he₂ : ε ^ 2 ≤ ε := by simpa only [pow_two, one_mul] using
    mul_le_mul_of_nonneg_right hε₁ hε.le
  have hep : ε ^ j ≤ 1 := pow_le_one₀ hε.le hε₁
  unfold inwardActualTraceJet
  rw [show (z.1, z.2) = z from Prod.eta z, hsplit]
  rw [show ∀ x y t : ℝ, x + y + t - x = y + t from fun x y t => by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hε.le _)).trans ?_
  rw [mul_add]
  refine (add_le_add (b := 2 * ((r + 1 : ℕ) : ℝ) * Cs * ε)
    (d := B * ε + ε * (2 * Cf)) ?_ ?_).trans_eq ?_
  · refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hε.le _)).trans ?_
    exact (mul_le_of_le_one_left (by positivity) hep).trans
      (mul_le_mul_of_nonneg_left he₂ (by positivity))
  ·
    calc
      _ ≤ ε ^ j * (B * ε ^ 2 / ε ^ j +
          ε * |fastTraceAxialJet (a := a) (F 0) j w ((z.1, ε⁻¹ * (z.1 - 1)), z.2)| / ε ^ j) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hε.le _)
        let u := ε * fastTraceAxialJet (a := a) (F 0) j w
          ((z.1, ε⁻¹ * (z.1 - 1)), z.2) / ε ^ j
        have hu : |u| = ε * |fastTraceAxialJet (a := a) (F 0) j w
            ((z.1, ε⁻¹ * (z.1 - 1)), z.2)| / ε ^ j := by
          dsimp only [u]
          rw [abs_div, abs_mul, abs_of_pos hε, abs_of_nonneg (pow_nonneg hε.le _)]
        have hh := (abs_add_le (_ - u) u).trans (add_le_add hf hu.le)
        rw [sub_add_cancel] at hh
        exact hh
      _ ≤ ε ^ j * (B * ε ^ 2 / ε ^ j + ε * (2 * Cf) / ε ^ j) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf₀ hε.le) (pow_nonneg hε.le _)) _) (pow_nonneg hε.le _)
      _ = B * ε ^ 2 + ε * (2 * Cf) := by field_simp [hε.ne']
      _ ≤ B * ε + ε * (2 * Cf) := add_le_add_left (mul_le_mul_of_nonneg_left he₂ hB) _
  · dsimp only [B]
    ring

/-- The outer representative has the same mixed core error jets as the
actual chart velocity after subtracting the extended radial background.
The half-line equality of the two background potentials suffices. -/
theorem inwardActualTraceJet_outer_sub_background_eq
    {a aStar J D d ε α L : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (hD : 0 < D) (hDJ : 8 * D < J) (k : Fin P.count)
    (ha : 0 < a) (hα : 0 < α) (hL : 0 < L)
    {g v : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hv : ContDiff ℝ ∞ v) (hV : ContDiff ℝ ∞ V)
    (hgb : EqOn g (inwardRadialPotential α L v) (Ici a))
    {t : ℝ} (ht : a ≤ t) {z : InwardTraceParameters}
    (hz : frameChartPlanarNorm z.1 ≤ 4 * D)
    (n j : ℕ) (w : Fin n → InwardTraceParameters) :
    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
    inwardActualTraceJet a (fun y : ℝ × InwardTraceParameters =>
      inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V (y.1, (y.2.2, y.2.1)) -
        2 * deriv g y.1) j w t z =
      inwardActualTraceJet a (inwardActualChartVelocity P A ε k V) j w t z -
        (if n = 0 then iteratedDeriv j (fun s => radialRatio α L v (radialXi α L s)) t else 0) := by
  intro ρ
  let R := fun y : ℝ × InwardTraceParameters =>
    inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V (y.1, (y.2.2, y.2.1))
  let b := fun s => 2 * deriv g s
  let s : Set (ℝ × InwardTraceParameters) := Ici a ×ˢ univ
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hp : (t, z) ∈ s := ⟨ht, mem_univ _⟩
  have hR : ContDiff ℝ ∞ R := (contDiff_inwardPacketInitialVelocity
    (show 0 < 2 * D by positivity) (by linarith only [hDJ]) (P.centers k) ρ hg hV).comp
    (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
  have hb : ContDiff ℝ ∞ b :=
    contDiff_const.mul (hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
  let Rb := fun t => radialRatio α L v (radialXi α L t)
  have hbEq : EqOn b Rb (Ici a) := by
    intro u hu
    have hd : HasDerivWithinAt (inwardRadialPotential α L v) (Rb u / 2) (Ici a) u :=
      (hasDerivAt_inwardRadialPotential hα hL hv (ha.trans_le hu)).hasDerivWithinAt
    have hg' : HasDerivWithinAt g (deriv g u) (Ici a) u :=
      (hg.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
    have hu' := uniqueDiffOn_Ici a u hu
    change 2 * deriv g u = Rb u
    rw [← hg'.derivWithin hu', derivWithin_congr hgb (hgb hu), hd.derivWithin hu']
    ring
  have hRb : ContDiffAt ℝ ∞ Rb t := by
    have ht₀ := ha.trans_le ht
    refine ((contDiffAt_radial_scaled_ratio hα hL hv ht₀).div contDiffAt_id
      ht₀.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht₀] with u hu
    exact (mul_div_cancel_left₀ _ (mem_Ioi.mp hu).ne').symm
  have hmix := inwardActualTraceJet_inward_packet_initial_velocity_eq
    (a := a) (ε := ε) P A (show 0 < 2 * D by positivity)
    (show 4 * (2 * D) < J by linarith only [hDJ]) k hg hV (t := t) (z := z)
    (show frameChartPlanarNorm z.1 < 3 * (2 * D) by linarith only [hz, hD]) j w
  have heq : iteratedDerivWithin j b (Ici a) t = iteratedDeriv j Rb t := by
    rw [iteratedDerivWithin_congr hbEq ht,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a) (hRb.of_le (by simp)) ht]
  unfold inwardActualTraceJet at hmix ⊢
  change iteratedFDerivWithin ℝ (n + j) (fun y => R y - b y.1) s (t, z) _ = _
  have hbb : ContDiff ℝ ∞ (fun y : ℝ × InwardTraceParameters => b y.1) := hb.comp contDiff_fst
  rw [fun_iteratedFDerivWithin_sub_apply
    (hR.contDiffAt.contDiffWithinAt.of_le (by simp)) (hbb.contDiffAt.contDiffWithinAt.of_le (by simp)) hs hp,
    sub_apply, hmix,
    radial_mixed_jet_eq hb.contDiffOn ht, heq]

/-- Switching to angle-first coordinates preserves the scaled jet bound
for a velocity difference. The radial background is differentiated at
fixed slow position and angle. -/
theorem norm_iteratedFDeriv_inward_scaled_radial_sub_background_le_of_trace_jets
    {a ε C : ℝ} {R₀ : Chart → ℝ} {g : ℝ → ℝ}
    (hR₀ : ContDiff ℝ ∞ R₀) (hg : ContDiff ℝ ∞ g) (hε : 0 < ε) (hC : 0 ≤ C)
    (z : Chart) (ht : a ≤ 1 + ε * z.1) (n : ℕ)
    (hjet : ∀ j l : ℕ, j + l = n → ∀ w : Fin l → InwardTraceParameters,
      (∀ i, ‖w i‖ ≤ 1) →
      ε ^ (j + 1) * |inwardActualTraceJet a (fun y : ℝ × InwardTraceParameters =>
        R₀ (y.1, (y.2.2, y.2.1)) - 2 * deriv g y.1)
        (j + 1) w (1 + ε * z.1) (z.2.2, z.2.1)| ≤ C * ε) :
    ‖iteratedFDeriv ℝ n (fun y : Chart =>
      fderiv ℝ R₀ (1 + ε * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 g (1 + ε * y.1)) z‖ ≤
      (2 : ℝ) ^ n * C := by
  let b := fun t => 2 * deriv g t
  let R₁ := fun y : Chart => R₀ y - b y.1
  let E : Chart →L[ℝ] Chart := (ContinuousLinearMap.fst ℝ ℝ Phase).prod
    (collarChartSlow.prod
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Phase)))
  have hE : ‖E‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    change max ‖y.1‖ (max ‖y.2.2‖ ‖y.2.1‖) ≤ max ‖y.1‖ (max ‖y.2.1‖ ‖y.2.2‖)
    rw [max_comm ‖y.2.2‖ ‖y.2.1‖]
  have hb : ContDiff ℝ ∞ b :=
    contDiff_const.mul (hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
  have hR₁ : ContDiff ℝ ∞ R₁ := hR₀.sub (hb.comp contDiff_fst)
  let R := R₁ ∘ E
  have hR : ContDiff ℝ ∞ R := hR₁.comp E.contDiff
  let W := fun y : Chart => fderiv ℝ R (1 + ε * y.1, y.2) (1, 0)
  have hW : ContDiff ℝ ∞ W := (contDiff_inwardTraceDirectional hR _).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
  have he : (fun y : Chart => fderiv ℝ R₀ (1 + ε * y.1, y.2) (1, 0) -
      2 * iteratedDeriv 2 g (1 + ε * y.1)) = W ∘ E := by
    funext y
    change _ = fderiv ℝ R (1 + ε * y.1, (y.2.2, y.2.1)) (1, 0)
    rw [← collar_deriv_radial_slice hR, ← collar_deriv_radial_slice hR₀]
    change _ = deriv (fun t => R₀ (t, y.2) - b t) _
    have hs : ContDiff ℝ ∞ (fun t => R₀ (t, y.2)) := hR₀.comp
      (contDiff_id.prodMk contDiff_const)
    rw [deriv_fun_sub (hs.differentiable (by simp) _) (hb.differentiable (by simp) _)]
    simp only [b, deriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_zero]
  change ‖iteratedFDeriv ℝ n (fun y : Chart => fderiv ℝ R₀ (1 + ε * y.1, y.2) (1, 0) -
      2 * iteratedDeriv 2 g (1 + ε * y.1)) z‖ ≤ (2 : ℝ) ^ n * C
  rw [he]
  refine (collar_norm_iteratedFDeriv_comp_le E hE hW n z).trans ?_
  change ‖iteratedFDeriv ℝ n W (z.1, (z.2.2, z.2.1))‖ ≤ _
  exact norm_iteratedFDeriv_inward_scaled_radial_le_of_trace_jets hR hε ht _
    n hC hjet

/-- The smooth outer blend represents the physical velocity on a
neighborhood of the entire support of the inner blend. The equality uses
the original physical potential on the closed half-line, including its
starting value. -/
theorem inwardPacketInitialVelocity_outer_eq_physicalVelocity
    {a aStar J D d ε K : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (S : InwardSequenceStage a (fun _ : Unit => P.count)) (r : ℕ) (k : Fin P.count)
    (hD : 0 < D) (hDJ : 8 * D < J)
    {Gb g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a)) (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    (hext : EqOn V (fun z => S.physicalPotential P A r ε K Gb (z.2.1, J • z.2.2, z.1))
      ((univ : Set Plane) ×ˢ (Ici a ×ˢ (univ : Set Space))))
    (hfast : ∀ k j, j ≤ r + 2 → RapidProfile a univ
      (S.fast () k j).representative)
    {z : Chart} (ht : a ≤ z.1) (hy : frameChartPlanarNorm z.2.2 ≤ 5 * D) :
    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
    inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V z =
      S.physicalVelocity P A r ε K Gb (z.1, frameChart (P.centers k) J z.2.2, z.2.1 - ρ • z.2.2) := by
  intro ρ
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  let B := fun t : ℝ => (z.2.1 - ρ • z.2.2, t, J⁻¹ • frameChart (P.centers k) J z.2.2)
  have hB : HasDerivAt B ((0 : Plane), (1 : ℝ), (0 : Space)) z.1 :=
    (hasDerivAt_const z.1 _).prodMk ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 _))
  have hder := ((hV.differentiable (by simp) (B z.1)).hasFDerivAt.comp_hasDerivAt z.1 hB)
  have heq : EqOn (V ∘ B) (fun t => S.physicalPotential P A r ε K Gb
      (t, frameChart (P.centers k) J z.2.2, z.2.1 - ρ • z.2.2)) (Ici a) := by
    intro t ht'
    have h := hext (show B t ∈ univ ×ˢ (Ici a ×ˢ univ) from ⟨mem_univ _, ht', mem_univ _⟩)
    simpa only [B, Function.comp_apply, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul] using h
  rw [inwardPacketInitialVelocity_eq (show 0 < 2 * D by positivity)
    (show 4 * (2 * D) < J by linarith only [hDJ]) (P.centers k) ρ hg hV z,
    inwardSpatialTaper_eq_one (show 0 < 2 * D by positivity)
      (show frameChartPlanarNorm z.2.2 ≤ 3 * (2 * D) by linarith only [hD, hy]),
    sub_self, zero_mul, one_mul, zero_add]
  change 2 * fderiv ℝ V (B z.1) (0, 1, 0) =
    inwardGraphRadial a (S.physicalPotential P A r ε K Gb)
      (z.1, frameChart (P.centers k) J z.2.2, z.2.1 - ρ • z.2.2)
  rw [inwardGraphRadial_eq_derivWithin (S.contDiffOn_physicalPotential P A r ε K hGb hfast) ht,
    ← hder.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a z.1 ht),
    derivWithin_congr heq (heq ht)]

/-- All ambient outer-blend jets on the inner support are the within
jets of the original physical velocity pulled back to the packet frame.
The angular translation and the physical scale in the frame are retained. -/
theorem iteratedFDeriv_inwardPacketInitialVelocity_outer_eq_physicalVelocity
    {a aStar J D d ε K : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (S : InwardSequenceStage a (fun _ : Unit => P.count)) (r : ℕ) (k : Fin P.count)
    (hD : 0 < D) (hDJ : 8 * D < J)
    {Gb g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a)) (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    (hext : EqOn V (fun z => S.physicalPotential P A r ε K Gb (z.2.1, J • z.2.2, z.1))
      ((univ : Set Plane) ×ˢ (Ici a ×ˢ (univ : Set Space))))
    (hfast : ∀ k j, j ≤ r + 2 → RapidProfile a univ
      (S.fast () k j).representative)
    {z : Chart} (ht : a ≤ z.1) (hy : frameChartPlanarNorm z.2.2 ≤ 4 * D) (n : ℕ) :
    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
    iteratedFDeriv ℝ n (inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V) z =
      iteratedFDerivWithin ℝ n (fun y : Chart =>
        S.physicalVelocity P A r ε K Gb
          (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2))
        (Ici a ×ˢ univ) z := by
  intro ρ
  let s : Set Chart := Ici a ×ˢ univ
  let R := inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V
  let F := fun y : Chart => S.physicalVelocity P A r ε K Gb
    (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2)
  have hz : z ∈ s := ⟨ht, mem_univ _⟩
  have hR : ContDiff ℝ ∞ R := contDiff_inwardPacketInitialVelocity (by positivity)
    (by linarith only [hDJ]) _ _ hg hV
  have hnear' : ∀ᶠ y : Chart in 𝓝 z, frameChartPlanarNorm y.2.2 < 5 * D :=
    (isOpen_lt (collar_continuous_planarNorm.comp continuous_snd.snd)
      continuous_const).mem_nhds (show frameChartPlanarNorm z.2.2 < 5 * D by
        linarith only [hy, hD])
  have hnear := hnear'.filter_mono (nhdsWithin_le_nhds (s := s))
  have he : R =ᶠ[𝓝[s] z] F := by
    filter_upwards [self_mem_nhdsWithin, hnear] with y hys hy'
    exact inwardPacketInitialVelocity_outer_eq_physicalVelocity
      P A S r k hD hDJ hGb hg hV hext hfast hys.1 hy'.le
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
    (hR.contDiffAt.of_le (by simp)) hz]
  exact he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin hz) n

/-- Rapid exterior estimates for the physical fast velocity survive
pullback and radial scaling. At order `n` the physical smallness exponent is increased by `n + 1`
to absorb the phase shear in the chart and the extra radial derivative.
The half-line identity is required only in the local chart domain. -/
theorem norm_iteratedFDeriv_scaled_radial_exterior_le
    {a J ρ ε δ q B A₀ : ℝ}
    (p : UnitSphere) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ : δ ≤ J) (hA₀ : 1 ≤ A₀)
    {F : InwardSpherePoint → ℝ} (hF : ContDiffOn ℝ ∞ F (inwardSphereDomain a))
    {W : Chart → ℝ} (hW : ContDiff ℝ ∞ W)
    (n : ℕ) (z : Chart) (hr : a ≤ 1 + ε * z.1)
    (hz : frameChartPlanarNorm z.2.2 < δ)
    (hrep : EqOn W (fun y : Chart => F
      (y.1, frameChart p J y.2.2, y.2.1 - ρ • y.2.2))
      (Ici a ×ˢ {y : Phase | frameChartPlanarNorm y.2 < δ}))
    (hphysical : ∀ j ≤ n + 1,
      ‖iteratedFDerivWithin ℝ j F (inwardSphereDomain a)
        (1 + ε * z.1, frameChart p J z.2.2, z.2.1 - ρ • z.2.2)‖ ≤
        B * ε ^ (q + (n + 1 : ℕ)))
    (hchart : ∀ j ≤ n + 1, 0 < j →
      ‖iteratedFDeriv ℝ j (fun y : Chart =>
        (y.1, frameChart p J y.2.2, y.2.1 - ρ • y.2.2)) (1 + ε * z.1, z.2)‖ ≤ A₀ * ε⁻¹) :
    ‖iteratedFDeriv ℝ n (fun y : Chart =>
      fderiv ℝ W (1 + ε * y.1, y.2) (1, 0)) z‖ ≤
      ((n + 1).factorial : ℝ) * B * A₀ ^ (n + 1) * ε ^ q := by
  let U : Set Phase := {y | frameChartPlanarNorm y.2 < δ}
  let s : Set Chart := Ici a ×ˢ U
  let T := fun y : Chart => (y.1, frameChart p J y.2.2, y.2.1 - ρ • y.2.2)
  let x := (1 + ε * z.1, z.2)
  have hx : x ∈ s := ⟨hr, hz⟩
  have hU : IsOpen U := isOpen_lt (collar_continuous_planarNorm.comp continuous_snd) continuous_const
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod hU.uniqueDiffOn
  have ht : MapsTo T s (inwardSphereDomain a) := by
    intro y hy
    change a ≤ y.1 ∧ _ ∈ (univ : Set (Space × Plane))
    exact ⟨hy.1, mem_univ _⟩
  have hTs : ∀ y ∈ s, ContDiffAt ℝ ∞ T y := by
    intro y hy
    have hy' : y.2.2 ∈ frameChartDisk J := (show frameChartPlanarNorm y.2.2 < δ from
      hy.2).trans_le hδ
    have hchart := (contDiffAt_frameChart p hy').comp y
      (contDiff_snd.snd.contDiffAt : ContDiffAt ℝ ∞ (fun u : Chart => u.2.2) y)
    exact contDiff_fst.contDiffAt.prodMk (hchart.prodMk
      ((contDiff_snd.fst.sub (contDiff_snd.snd.const_smul ρ)).contDiffAt))
  have hD : 1 ≤ A₀ * ε⁻¹ :=
    one_le_mul_of_one_le_of_one_le hA₀ ((one_le_inv₀ hε).2 hε₁)
  refine (norm_iteratedFDeriv_scaled_radial_of_joint_le (by rwa [abs_of_pos hε]) hW n z).trans ?_
  rw [← show x = (1 + ε * z.1, z.2) from rfl,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hs (hW.contDiffAt.of_le (by simp)) hx,
    iteratedFDerivWithin_congr hrep hx]
  have hc := norm_iteratedFDerivWithin_comp_le (n := n + 1) hF
    (show ContDiffOn ℝ ∞ T s from fun y hy => (hTs y hy).contDiffWithinAt)
    (by simp) (uniqueDiffOn_inwardSphereDomain a) hs ht hx hphysical (fun j hj hj' => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((hTs x hx).of_le (by simp)) hx]
      exact (hchart j hj' (by omega)).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hD hj))
  refine hc.trans_eq ?_
  rw [Real.rpow_add hε, Real.rpow_natCast, mul_pow]
  calc
    _ = (((n + 1).factorial : ℝ) * B * A₀ ^ (n + 1) * ε ^ q) *
        (ε ^ (n + 1) * ε⁻¹ ^ (n + 1)) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, mul_one]

/-- At each fixed order the rapid exterior pullback has a uniform constant
independent of the individual packet, radius and history stage. The input
power is raised by exactly the displayed sufficient loss `n + 1`. -/
theorem exists_norm_iteratedFDeriv_scaled_radial_exterior_le (n : ℕ) (ρ₀ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : UnitSphere) {a J ε δ q B : ℝ},
      0 < ε → ε ≤ 1 → 1 ≤ J → δ ≤ J →
      ∀ {F : InwardSpherePoint → ℝ}, ContDiffOn ℝ ∞ F (inwardSphereDomain a) →
      ∀ {W : Chart → ℝ}, ContDiff ℝ ∞ W → ∀ z : Chart,
      a ≤ 1 + ε * z.1 → frameChartPlanarNorm z.2.2 < δ →
      frameChartPlanarNorm z.2.2 ≤ J / 2 →
      EqOn W (fun y : Chart => F (y.1, frameChart p J y.2.2, y.2.1 - (ρ₀ / ε) • y.2.2))
        (Ici a ×ˢ {y : Phase | frameChartPlanarNorm y.2 < δ}) →
      (∀ j ≤ n + 1, ‖iteratedFDerivWithin ℝ j F (inwardSphereDomain a)
        (1 + ε * z.1, frameChart p J z.2.2, z.2.1 - (ρ₀ / ε) • z.2.2)‖ ≤
        B * ε ^ (q + (n + 1 : ℕ))) →
      ‖iteratedFDeriv ℝ n (fun y : Chart =>
        fderiv ℝ W (1 + ε * y.1, y.2) (1, 0)) z‖ ≤ C * B * ε ^ q := by
  choose C hC hbound using fun j : ℕ =>
    exists_norm_iteratedFDeriv_inward_packet_velocity_chart_le (j + 1) (Nat.succ_pos j) ρ₀
  let A₀ := 1 + ∑ j ∈ Finset.range (n + 1), C j
  have hA₀ : 1 ≤ A₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC j)
  refine ⟨((n + 1).factorial : ℝ) * A₀ ^ (n + 1), by positivity, ?_⟩
  intro p a J ε δ q B hε hε₁ hJ hδ F hF W hW z hr hz hzJ he hjet
  refine (norm_iteratedFDeriv_scaled_radial_exterior_le p hε hε₁ hδ hA₀ hF hW
    n z hr hz he hjet (fun j hj hj₀ => ?_)).trans_eq (by ring)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
  refine (hbound i p hJ hε hε₁ (1 + ε * z.1, z.2) hzJ).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun l _ => hC l) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)) (inv_nonneg.mpr hε.le)

/-- Any smooth physical velocity on the closed half-line has a global
smooth chart representative through the collar. The representative is
obtained by extending the given velocity on that same half-line. -/
theorem exists_contDiff_inward_packet_collar_representative
    {a D J : ℝ} (hD : 0 < D) (hDJ : 6 * D < J) (p : UnitSphere) (ρ : ℝ)
    {F : InwardSpherePoint → ℝ} (hF : ContDiffOn ℝ ∞ F (inwardSphereDomain a)) :
    ∃ U : Chart → ℝ, ContDiff ℝ ∞ U ∧
      EqOn U (fun y : Chart => F (y.1, frameChart p J y.2.2, y.2.1 - ρ • y.2.2))
        (Ici a ×ˢ {y : Phase | frameChartPlanarNorm y.2 < 5 * D}) := by
  have hJ : 0 < J := by linarith only [hD, hDJ]
  obtain ⟨G, hG, hEq, _, _⟩ := exists_contDiff_halfSpace_extension a hF
  let V := fun y : Plane × ℝ × Space => G (y.2.1, J • y.2.2, y.1)
  have hV : ContDiff ℝ ∞ V := hG.comp
    (contDiff_snd.fst.prodMk ((contDiff_snd.snd.const_smul J).prodMk contDiff_fst))
  refine ⟨inwardPacketPhasePotential hD p J ρ V,
    contDiff_inwardPacketPhasePotential hD hDJ p ρ hV, ?_⟩
  intro y hy
  have hy' : frameChartPlanarNorm y.2.2 ≤ 5 * D :=
    (show frameChartPlanarNorm y.2.2 < 5 * D from hy.2).le
  change G (y.1, J • (inwardPlanarCutoffFiveSix hD y.2.2 • (J⁻¹ • frameChart p J y.2.2)),
    y.2.1 - ρ • y.2.2) = _
  rw [inwardPlanarCutoffFiveSix_eq_one hD hy', one_smul, smul_smul, mul_inv_cancel₀ hJ.ne',
    one_smul]
  exact hEq ⟨hy.1, mem_univ _⟩

/-- The physical history's exterior fast jet estimate applies to the
actual outer representative minus a smooth representative of its tapered
slow velocity. Both are compared on the same closed radial half-line. -/
theorem exists_norm_iteratedFDeriv_inward_packet_exterior_fast_scaled_le
    {N Λ : ℕ} (A : IncidentLabels N Λ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a aStar J D d ε K q B : ℝ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit => P.count)) (r : ℕ) (k : Fin P.count),
      0 < D → 8 * D < J → 0 < ε → ε ≤ 1 →
      ∀ {Gb g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ} {U : Chart → ℝ},
        ContDiffOn ℝ ∞ Gb (Ici a) → ContDiff ℝ ∞ g → ContDiff ℝ ∞ V → ContDiff ℝ ∞ U →
        EqOn V (fun z => S.physicalPotential P A r ε K Gb (z.2.1, J • z.2.2, z.1))
          ((univ : Set Plane) ×ˢ (Ici a ×ˢ (univ : Set Space))) →
        (∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) →
        ∀ z : Chart, a ≤ 1 + ε * z.1 → frameChartPlanarNorm z.2.2 ≤ 4 * D →
        let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
        let Rslow := inwardGraphRadial a (inwardTaperedGraph K Gb (S.physicalSlow P r ε))
        let F := fun y => S.physicalVelocity P A r ε K Gb y - Rslow y
        EqOn U (fun y : Chart => Rslow
          (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2))
          (Ici a ×ˢ {y : Phase | frameChartPlanarNorm y.2 < 5 * D}) →
        (∀ j ≤ n + 1, ‖iteratedFDerivWithin ℝ j F (inwardSphereDomain a)
          (1 + ε * z.1, frameChart (P.centers k) J z.2.2, z.2.1 - ρ • z.2.2)‖ ≤
          B * ε ^ (q + (n + 1 : ℕ))) →
        ‖iteratedFDeriv ℝ n (fun y : Chart =>
          fderiv ℝ (fun x => inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V x - U x)
            (1 + ε * y.1, y.2) (1, 0)) z‖ ≤ C * B * ε ^ q := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedFDeriv_scaled_radial_exterior_le n
    ((Λ : ℝ) / (A.P : ℝ))
  refine ⟨C, hC, ?_⟩
  intro a aStar J D d ε K q B P S r k hD hDJ hε hε₁ Gb g V U hGb hg hV hU hext hfast z ht hz
    ρ Rslow F hrep hbound
  have hS : ContDiffOn ℝ ∞ Rslow (inwardSphereDomain a) := by
    have h := contDiffOn_inwardTaperedGraph (K := K) hGb (S.contDiffOn_physicalSlow P r ε)
    have hd := h.fderivWithin (uniqueDiffOn_inwardSphereDomain a) (m := ∞) (by simp)
    exact contDiffOn_const.mul (hd.clm_apply contDiffOn_const)
  have hF : ContDiffOn ℝ ∞ F (inwardSphereDomain a) :=
    (S.contDiffOn_physicalVelocity P A r ε K hGb hfast).sub hS
  have hW : ContDiff ℝ ∞
      (fun x : Chart => inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V x - U x) :=
    (contDiff_inwardPacketInitialVelocity (show 0 < 2 * D by positivity)
      (by linarith only [hDJ]) _ _ hg hV).sub hU
  exact hb (P.centers k) hε hε₁ P.radius_ge_one (show 5 * D ≤ J by linarith only [hD, hDJ])
    hF hW z ht (hz.trans_lt (by linarith only [hD]))
    (hz.trans (by linarith only [hDJ]))
    (fun y hy => by
      have hy' : frameChartPlanarNorm y.2.2 ≤ 5 * D := (show frameChartPlanarNorm y.2.2 < 5 * D
        from hy.2).le
      change inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V y - U y =
        F (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2)
      have hslow := hrep hy
      change U y = Rslow (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2) at hslow
      rw [inwardPacketInitialVelocity_outer_eq_physicalVelocity P A S r k hD hDJ
        hGb hg hV hext hfast hy.1 hy', hslow]) hbound

/-- A radius-one core and exterior decomposition for the packet gives
the whole-plane input to the Fourier corrector. The same cutoff is used
for the quadratic profile and the velocity. -/
theorem norm_iteratedFDeriv_inward_packet_canceled_trace_le
    {aStar J D d ε B Cb : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (k : Fin P.count) (hD : 1 ≤ D) (hdD : d ≤ D) (hDJ : 8 * D < J) (hε : 0 < ε)
    {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ} {Q : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V) (hQ : ContDiff ℝ ∞ Q)
    (n : ℕ) (z : Phase) (hB : 0 ≤ B) (hCb : 0 ≤ Cb)
    (Ccore Cext : ℕ → ℝ) (hcore₀ : ∀ j, 0 ≤ Ccore j)
    (hbg : |(2 * deriv g 1 - 1) / ε ^ 2| ≤ Cb)
    (hτ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (inwardSpatialTaper D) z.2‖ ≤ B * D⁻¹ ^ j) :
    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
    let W := fun y : Phase =>
      (inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V (1, y) -
        (1 + ε * fderiv ℝ Q y (angularTime N, 0))) / ε ^ 2
    (frameChartPlanarNorm z.2 ≤ 4 * D →
      dist (frameChartDirection (P.centers k) J z.2) (P.centers k) < 3 * D / J →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j W z‖ ≤ Ccore j) →
    (frameChartPlanarNorm z.2 ≤ 4 * D →
      (∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist (frameChartDirection (P.centers k) J z.2) q) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j W z‖ ≤ Cext j) →
    ‖iteratedFDeriv ℝ n (fun y : Phase =>
      (inwardPacketInitialVelocity (P.centers k) J D ρ g V (1, y) -
        (1 + ε * fderiv ℝ (inwardPacketInitialQuadratic D Q) y (angularTime N, 0))) / ε ^ 2) z‖ ≤
      Cb + ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (B * D⁻¹ ^ j) * (max (Ccore (n - j)) (Cext (n - j)) + Cb) := by
  intro ρ W hcore hext
  refine norm_iteratedFDeriv_inwardPacketInitialVelocity_trace_le
    (zero_lt_one.trans_le hD) hDJ hε (P.centers k) ρ N n hg hV hQ hB hCb
    (fun j => max (Ccore j) (Cext j)) (fun j => (hcore₀ j).trans (le_max_left _ _)) hbg z hτ
    (fun hz j hj => ?_)
  rcases P.collar_core_or_packet_exterior hD hdD hDJ k hz with hc | he
  · exact (hcore hz hc j hj).trans (le_max_left _ _)
  · exact (hext hz he j hj).trans (le_max_right _ _)

/-- The actual packet's separate core and exterior bounds give the
whole-plane radial budget for the blended velocity. The background is
included only once and the two local constants enter through their maximum. -/
theorem norm_iteratedFDeriv_inward_packet_scaled_radial_le
    {aStar J D d ε B Cb : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (k : Fin P.count) (hD : 1 ≤ D) (hdD : d ≤ D) (hDJ : 8 * D < J)
    {g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    (n : ℕ) (z : Chart) (hB : 0 ≤ B)
    (Ccore Cext : ℕ → ℝ) (hcore₀ : ∀ j, 0 ≤ Ccore j)
    (hbg : |iteratedDeriv n (fun r => 2 * iteratedDeriv 2 g (1 + ε * r)) z.1| ≤ Cb)
    (hτ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (inwardSpatialTaper D) z.2.2‖ ≤ B * D⁻¹ ^ j) :
    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
    let W := fun y : Chart =>
      fderiv ℝ (inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V)
        (1 + ε * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 g (1 + ε * y.1)
    (frameChartPlanarNorm z.2.2 ≤ 4 * D →
      dist (frameChartDirection (P.centers k) J z.2.2) (P.centers k) < 3 * D / J →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j W z‖ ≤ Ccore j) →
    (frameChartPlanarNorm z.2.2 ≤ 4 * D →
      (∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤
        dist (frameChartDirection (P.centers k) J z.2.2) q) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j W z‖ ≤ Cext j) →
    ‖iteratedFDeriv ℝ n (fun y : Chart =>
      fderiv ℝ (inwardPacketInitialVelocity (P.centers k) J D ρ g V)
        (1 + ε * y.1, y.2) (1, 0)) z‖ ≤
      Cb + ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (B * D⁻¹ ^ j) * max (Ccore (n - j)) (Cext (n - j)) := by
  intro ρ W hcore hext
  refine norm_iteratedFDeriv_inwardPacketInitialVelocity_scaled_radial_le
    (zero_lt_one.trans_le hD) hDJ (P.centers k) ρ n hg hV hB
    (fun j => max (Ccore j) (Cext j)) (fun j => (hcore₀ j).trans (le_max_left _ _)) z hbg hτ
    (fun hz j hj => ?_)
  rcases P.collar_core_or_packet_exterior hD hdD hDJ k hz with hc | he
  · exact (hcore hz hc j hj).trans (le_max_left _ _)
  · exact (hext hz he j hj).trans (le_max_right _ _)

end InwardSequenceStage

end NLW
