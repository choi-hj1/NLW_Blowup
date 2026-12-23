module

public import NLW.Angular.SymmetricDiagonal
public import NLW.Angular.SymmetricLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.ProjIcc

/-! # Simultaneous limits of finite-mode Galerkin equations

Uniform Sobolev bounds control the coefficient derivatives through the bounded
right-hand side in the next weaker norm. Once a fixed mode enters the truncation,
its integrated equation has zero defect. These facts give one subsequence and one
coefficient limit solving the evolution in every Sobolev norm.
-/

public section

namespace NLW

open Filter Set MeasureTheory
open scoped Topology ENNReal Interval

local notation "L2(" ι "," E ")" => lp (fun _ : ι => E) 2

/-- The squared norm of a weighted realization is the weighted sum of squared
coefficient norms. -/
theorem weightedL2_norm_sq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (x : ι → E)
    (hx : Summable (fun k => w k * ‖x k‖ ^ 2)) :
    ‖weightedL2 w hw x hx‖ ^ 2 = ∑' k, w k * ‖x k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by simp) (weightedL2 w hw x hx)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, weightedL2_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw _)] at h
  exact h

private theorem continuous_apply_of_bounded {T X Y : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : T → X →L[ℝ] Y} {C : ℝ} (hA : ∀ x, Continuous (fun t => A t x))
    (hbound : ∀ t, ‖A t‖ ≤ C) {u : T → X} (hu : Continuous u) :
    Continuous (fun t => A t (u t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hzero : Tendsto (fun s => A s (u s - u t)) (𝓝 t) (𝓝 0) := by
    apply squeeze_zero_norm (fun s => (A s).le_of_opNorm_le (hbound s) _)
    have hc : ContinuousAt (fun s => C * ‖u s - u t‖) t :=
      continuousAt_const.mul ((hu.continuousAt (x := t)).sub continuousAt_const).norm
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto
  have hsum := hzero.add (hA (u t)).continuousAt
  change Tendsto (fun s => A s (u s)) (𝓝 t) (𝓝 (A t (u t)))
  simpa only [map_sub, sub_add_cancel, zero_add] using hsum

/-- A uniform bound on an `ℓ²` majorant of the coordinate derivatives gives
the same Lipschitz bound in `ℓ²`. The mean-value estimate applies first to finite
coordinate sums, which converge to the original vectors. -/
theorem norm_sub_le_of_lp_coefficients_hasDerivWithinAt {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℝ} (hs : Convex ℝ s)
    (u g : ℝ → L2(ι,E)) (d : ℝ → ι → E) {K : ℝ}
    (hd : ∀ t ∈ s, ∀ k, HasDerivWithinAt (fun x => u x k) (d t k) s t)
    (hcoord : ∀ t ∈ s, ∀ k, ‖d t k‖ ≤ ‖g t k‖)
    (hbound : ∀ t ∈ s, ‖g t‖ ≤ K) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖u y - u x‖ ≤ K * ‖y - x‖ := by
  let P (S : Finset ι) (t : ℝ) := ∑ k ∈ S, lp.single 2 k (u t k)
  have hP (S : Finset ι) (t : ℝ) (ht : t ∈ s) :
      HasDerivWithinAt (P S) (∑ k ∈ S, lp.single 2 k (d t k)) s t := by
    apply HasDerivWithinAt.fun_sum
    intro k _
    exact ((lp.singleContinuousLinearMap ℝ (fun _ : ι => E) 2 k).hasFDerivAt).comp_hasDerivWithinAt t
      (hd t ht k)
  have hle (S : Finset ι) (t : ℝ) (ht : t ∈ s) :
      ‖∑ k ∈ S, lp.single 2 k (d t k)‖ ≤ K := by
    refine (lp.norm_mono (by simp) (fun k => ?_)).trans (hbound t ht)
    simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
    split_ifs with hk
    · exact hcoord t ht k
    · rw [norm_zero]
      exact norm_nonneg _
  have hfinite (S : Finset ι) : ‖P S y - P S x‖ ≤ K * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hP S) (hle S) hs hx hy
  have hlim (t : ℝ) : Tendsto (fun S => P S t) atTop (𝓝 (u t)) :=
    lp.hasSum_single (by simp) (u t)
  exact le_of_tendsto (((hlim y).sub (hlim x)).norm) (Eventually.of_forall hfinite)

/-- For a convergent family of Galerkin paths, the projected coefficient derivative
equations yield the full continuously differentiable evolution in the target space.
Each mode need only belong to the finite cutoff eventually. -/
theorem exists_contDiff_galerkin_limit_of_cutoff {ι X E : Type*} [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (J : X →L[ℝ] L2(ι,E)) (A : Icc a b → X →L[ℝ] L2(ι,E)) (f : Icc a b → L2(ι,E))
    (U : ℕ → Icc a b → X) (V : Icc a b → X) (cutoff : ℕ → Finset ι)
    (hcutoff : ∀ k, ∀ᶠ n in atTop, k ∈ cutoff n) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, Continuous (fun t => A t x)) (hbound : ∀ t, ‖A t‖ ≤ C)
    (hf : Continuous f) (hU : ∀ n, Continuous (U n)) (hconv : TendstoUniformly U V atTop)
    (hderiv : ∀ n (t : Icc a b) k, HasDerivWithinAt
      (fun s => J (U n (projIcc a b hab s)) k)
      (if k ∈ cutoff n then (A t (U n t) + f t) k else 0) (Icc a b) t) :
    ∃ W : ℝ → L2(ι,E), ContDiff ℝ 1 W ∧ (∀ t : Icc a b, W t = J (V t)) ∧
      ∀ t : Icc a b, HasDerivAt W (A t (V t) + f t) t := by
  let p := projIcc a b hab
  let G (n : ℕ) (k : ι) (s : ℝ) := (A (p s) (U n (p s)) + f (p s)) k
  let d (n : ℕ) (t : Icc a b) (k : ι) :=
    if k ∈ cutoff n then 0 else -(∫ s in a..(t : ℝ), G n k s)
  have hdefect (t : Icc a b) (k : ι) : Tendsto (fun n => d n t k) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((hcutoff k).mono fun n hn => (ite_eq_left hn).symm)
  have heq (n : ℕ) (t : Icc a b) (k : ι) : J (U n t) k =
      J (U n ⟨a, left_mem_Icc.mpr hab⟩) k + (∫ s in a..(t : ℝ), G n k s) + d n t k := by
    let g (s : ℝ) := if k ∈ cutoff n then G n k s else 0
    have hG : Continuous (G n k) := (lp.lipschitzWith_one_eval 2 k).continuous.comp
      (((continuous_apply_of_bounded hA hbound (hU n)).add hf).comp continuous_projIcc)
    have hg : Continuous g := by
      by_cases hn : k ∈ cutoff n
      · simpa only [g, ite_eq_left hn] using hG
      · simpa only [g, ite_eq_right hn] using (continuous_const : Continuous (fun _ : ℝ => (0 : E)))
    have hpath : Continuous (fun s : ℝ => J (U n (p s)) k) :=
      (lp.lipschitzWith_one_eval 2 k).continuous.comp
        (J.continuous.comp ((hU n).comp continuous_projIcc))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      hpath.continuousOn (fun s hs => by
        have hs' := hs.2.trans_le t.property.2
        have h := hderiv n ⟨s, hs.1.le, hs'.le⟩ k
        simpa only [g, G, p, projIcc_of_mem hab (show s ∈ Icc a b from ⟨hs.1.le, hs'.le⟩)]
          using h.hasDerivAt (Icc_mem_nhds hs.1 hs'))
      (hg.intervalIntegrable a t)
    have hpa : p a = ⟨a, left_mem_Icc.mpr hab⟩ := projIcc_of_mem hab (left_mem_Icc.mpr hab)
    have hpt : p t = t := projIcc_of_mem hab t.property
    change (∫ s in a..(t : ℝ), g s) = J (U n (p t)) k - J (U n (p a)) k at hFTC
    rw [hpa, hpt] at hFTC
    have hi (hn : k ∈ cutoff n) : (∫ s in a..(t : ℝ), g s) = ∫ s in a..(t : ℝ), G n k s := by
      simp only [g, ite_eq_left hn]
    by_cases hn : k ∈ cutoff n
    · simp only [d, ite_eq_left hn, add_zero]
      rw [← hi hn, hFTC, add_sub_cancel]
    · simp only [g, ite_eq_right hn, intervalIntegral.integral_zero] at hFTC
      simp only [d, ite_eq_right hn, add_neg_cancel_right]
      exact sub_eq_zero.mp hFTC.symm
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  have hinit : Tendsto (fun n => J (U n t₀)) atTop (𝓝 (J (V t₀))) :=
    J.continuous.continuousAt.tendsto.comp (hconv.tendsto_at t₀)
  obtain ⟨W, hW, _, hWV, hWd, _, _⟩ :=
    exists_contDiff_galerkin_limit hab J A f U V (J (V t₀)) d hC hA hbound hf hU hconv
      hinit hdefect heq
  exact ⟨W, hW, hWV, hWd⟩

/-- Uniform all-order bounds and the finite-mode coefficient equations give one
subsequence converging uniformly in time in every chart and Sobolev norm. The
approximations are uniformly equicontinuous in each norm. The limit retains the
bounds at each time, and each weighted realization extends to a
continuously differentiable path with the full right-hand side on the interval.
The same unweighted coefficient derivative is used in every norm in the
truncation equations. -/
theorem exists_subseq_sobolev_galerkin_limit {J M E : Type*} {ι : J → Type*}
    [Nonempty M] [Countable J] [∀ j, Countable (ι j)] [∀ j, DecidableEq (ι j)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a ≤ b)
    (u du : (j : J) → ℕ → ℝ → ι j → E)
    (weight : (j : J) → ι j → ℝ) (hweight : ∀ j k, 1 ≤ weight j k)
    (hproper : ∀ j (R : ℝ), {k | weight j k ≤ R}.Finite)
    (order : M → ℝ) (next : M → M) (hnext : ∀ r, order (next r) = order r + 1)
    (C : J → M → ℝ) (hC : ∀ j r, 0 ≤ C j r)
    (hb : ∀ j r n t, t ∈ Icc a b →
      Summable (fun k => weight j k ^ order r * ‖u j n t k‖ ^ 2) ∧
        (∑' k, weight j k ^ order r * ‖u j n t k‖ ^ 2) ≤ C j r)
    (cutoff : (j : J) → ℕ → Finset (ι j))
    (hcutoff : ∀ j k, ∀ᶠ n in atTop, k ∈ cutoff j n)
    (A : (j : J) → M → Icc a b → L2(ι j,E) →L[ℝ] L2(ι j,E))
    (f : (j : J) → M → Icc a b → L2(ι j,E))
    (B : J → M → ℝ) (hB : ∀ j r, 0 ≤ B j r)
    (hA : ∀ j r x, Continuous (fun t => A j r t x))
    (hbound : ∀ j r t, ‖A j r t‖ ≤ B j r) (hf : ∀ j r, Continuous (f j r))
    (hderiv : ∀ j n k t, t ∈ Icc a b →
      HasDerivWithinAt (fun s => u j n s k) (du j n t k) (Icc a b) t) :
    let U (j : J) (r : M) (n : ℕ) (t : Icc a b) :=
      weightedL2 (fun k => weight j k ^ order r)
        (fun k => Real.rpow_nonneg (zero_le_one.trans (hweight j k)) (order r))
        (u j n t) (hb j r n t t.property).1
    (∀ j r n (t : Icc a b) k, Real.sqrt (weight j k ^ order r) • du j n t k =
      if k ∈ cutoff j n then (A j r t (U j (next r) n t) + f j r t) k else 0) →
    (∀ j k, UniformEquicontinuous (fun n (t : Icc a b) => u j n t k)) ∧
    (∀ j r, UniformEquicontinuous (U j r)) ∧
    ∃ (φ : ℕ → ℕ) (v : (j : J) → Icc a b → ι j → E)
        (V : (j : J) → M → Icc a b → L2(ι j,E)),
      StrictMono φ ∧
      (∀ j k, TendstoUniformly (fun n (t : Icc a b) => u j (φ n) t k)
        (fun t => v j t k) atTop) ∧
      (∀ j r t k, V j r t k = Real.sqrt (weight j k ^ order r) • v j t k) ∧
      (∀ j r t, Summable (fun k => weight j k ^ order r * ‖v j t k‖ ^ 2) ∧
        (∑' k, weight j k ^ order r * ‖v j t k‖ ^ 2) ≤ C j r) ∧
      (∀ j r, TendstoUniformly (fun n => U j r (φ n)) (V j r) atTop) ∧
      ∀ j r, ∃ W : ℝ → L2(ι j,E), ContDiff ℝ 1 W ∧
        (∀ t : Icc a b, W t = V j r t) ∧
        ∀ t : Icc a b, HasDerivAt W (A j r t (V j (next r) t) + f j r t) t := by
  intro U heq
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hp (j : J) (k : ι j) : 0 < weight j k := zero_lt_one.trans_le (hweight j k)
  have hUnorm (j : J) (r : M) (n : ℕ) (t : Icc a b) :
      ‖U j r n t‖ ≤ Real.sqrt (C j r) := by
    apply Real.le_sqrt_of_sq_le
    rw [show ‖U j r n t‖ ^ 2 = _ from weightedL2_norm_sq _ _ _ _]
    exact (hb j r n t t.property).2
  have hfBound (j : J) (r : M) : ∃ K : ℝ, ∀ t, ‖f j r t‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image (hf j r).norm.continuousOn
    exact ⟨K, fun t => hK ⟨t, mem_univ _, rfl⟩⟩
  choose K hK using hfBound
  let rhs (j : J) (r : M) (n : ℕ) (t : Icc a b) :=
    A j r t (U j (next r) n t) + f j r t
  let speed (j : J) (r : M) : NNReal :=
    ⟨B j r * Real.sqrt (C j (next r)) + max (K j r) 0,
      add_nonneg (mul_nonneg (hB j r) (Real.sqrt_nonneg _)) (le_max_right _ _)⟩
  have hspeed (j : J) (r : M) (n : ℕ) (t : Icc a b) :
      ‖rhs j r n t‖ ≤ (speed j r : ℝ) :=
    (norm_add_le _ _).trans (add_le_add
      (((A j r t).le_of_opNorm_le (hbound j r t) _).trans
        (mul_le_mul_of_nonneg_left (hUnorm j (next r) n t) (hB j r)))
      ((hK j r t).trans (le_max_left _ _)))
  have hcoord (j : J) (r : M) (n : ℕ) (t : Icc a b) (k : ι j) :
      ‖Real.sqrt (weight j k ^ order r) • du j n t k‖ ≤ ‖rhs j r n t k‖ := by
    rw [heq j r n t k]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  let r₀ : M := Classical.choice ‹Nonempty M›
  let D (j : J) (k : ι j) :=
    (speed j r₀ : ℝ) / Real.sqrt (weight j k ^ order r₀)
  have hD (j : J) (n : ℕ) (k : ι j) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖du j n t k‖ ≤ D j k := by
    let s : Icc a b := ⟨t, ht⟩
    have hscaled := (hcoord j r₀ n s k).trans
      ((lp.norm_apply_le_norm (by simp) (rhs j r₀ n s) k).trans (hspeed j r₀ n s))
    have hsqrt := Real.sqrt_pos.2 (Real.rpow_pos_of_pos (hp j k) (order r₀))
    apply (le_div_iff₀ hsqrt).mpr
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt.le,
      mul_comm (Real.sqrt (weight j k ^ order r₀))] using hscaled
  refine ⟨fun j => uniformEquicontinuous_coefficients_of_hasDerivWithinAt
    (u j) (du j) (D j) (hderiv j) (hD j), ?_, ?_⟩
  · intro j r
    apply LipschitzWith.uniformEquicontinuous (U j r) (speed j r)
    intro n
    rw [lipschitzWith_iff_dist_le_mul]
    intro y x
    let p := projIcc a b hab
    have h :=
      norm_sub_le_of_lp_coefficients_hasDerivWithinAt (convex_Icc a b)
        (fun s => U j r n (p s)) (fun s => rhs j r n (p s))
        (fun s k => Real.sqrt (weight j k ^ order r) • du j n s k)
        (fun t ht k => by
          apply (HasDerivWithinAt.const_smul (Real.sqrt (weight j k ^ order r))
            (hderiv j n k t ht)).congr_of_mem _ ht
          intro s hs
          change U j r n (projIcc a b hab s) k = _
          rw [projIcc_of_mem hab hs]
          rfl)
        (fun t ht k => by simpa only [p, projIcc_of_mem hab ht] using hcoord j r n ⟨t, ht⟩ k)
        (fun t _ => hspeed j r n (p t)) x.property y.property
    simpa only [p, projIcc_of_mem hab x.property, projIcc_of_mem hab y.property, Subtype.dist_eq,
      dist_eq_norm] using h
  · obtain ⟨φ, v, hφ, _, hmode, hcompact⟩ :=
      exists_subseq_sobolev_tendstoUniformlyOn_Icc_all u du weight D order C hC
        hp hproper hb hderiv hD
    have hshift (r : M) : order (next r) - 1 = order r := by rw [hnext, add_sub_cancel_right]
    choose P Q hP _ hPcoef hQcoef hv hconv using hcompact
    let V (j : J) (r : M) := Q j (next r)
    have hVcoef (j : J) (r : M) (t : Icc a b) (k : ι j) :
        V j r t k = Real.sqrt (weight j k ^ order r) • v j t k := by
      simpa only [V, hshift] using hQcoef j (next r) t k
    have hPU (j : J) (r : M) (n : ℕ) : P j (next r) n = U j r (φ n) := by
      funext t
      apply lp.ext
      funext k
      change P j (next r) n t k = Real.sqrt (weight j k ^ order r) • u j (φ n) t k
      simpa only [hshift] using hPcoef j (next r) n t k
    have hconvU (j : J) (r : M) : TendstoUniformly (fun n => U j r (φ n)) (V j r) atTop := by
      rw [← funext (hPU j r)]
      exact hconv j (next r)
    refine ⟨φ, v, V, hφ, hmode, hVcoef, hv, hconvU, ?_⟩
    · intro j r
      let L := weightedL2Inclusion (E := E) (fun k => weight j k ^ order (next r))
        (fun k => weight j k ^ order r) (fun k => Real.rpow_nonneg (hp j k).le (order r))
        (fun k => Real.rpow_le_rpow_of_exponent_le (hweight j k)
          (by rw [hnext]; exact le_add_of_nonneg_right zero_le_one))
      have hL (n : ℕ) (t : Icc a b) (k : ι j) :
          L (U j (next r) (φ n) t) k = Real.sqrt (weight j k ^ order r) • u j (φ n) t k := by
        dsimp only [L]
        apply weightedL2Inclusion_apply_of_eq_sqrt_smul _ _ _ _ _ k
          (Real.rpow_pos_of_pos (hp j k) (order (next r)))
        exact weightedL2_apply _ _ _ _ k
      have hLV (t : Icc a b) : L (V j (next r) t) = V j r t := by
        ext k
        rw [hVcoef j r t k]
        dsimp only [L]
        exact weightedL2Inclusion_apply_of_eq_sqrt_smul _ _ _ _ _ k
          (Real.rpow_pos_of_pos (hp j k) (order (next r))) (hVcoef j (next r) t k)
      obtain ⟨W, hW, hWt, hWd⟩ :=
        exists_contDiff_galerkin_limit_of_cutoff hab L (A j r) (f j r)
          (fun n => U j (next r) (φ n)) (V j (next r)) (fun n => cutoff j (φ n))
          (fun k => hφ.tendsto_atTop.eventually (hcutoff j k)) (hB j r) (hA j r) (hbound j r)
          (hf j r) (fun n => hPU j (next r) n ▸ hP j (next (next r)) n) (hconvU j (next r))
          (fun n t k => by
            rw [← heq j r (φ n) t k]
            apply (HasDerivWithinAt.const_smul (Real.sqrt (weight j k ^ order r))
              (hderiv j (φ n) k t t.property)).congr_of_mem _ t.property
            intro s hs
            rw [hL, projIcc_of_mem hab hs]
            rfl)
      exact ⟨W, hW, fun t => (hWt t).trans (hLV t), hWd⟩

end NLW
