module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import NLW.Angular.RoundSlowActualWords
import all NLW.Angular.RoundSlowActualWords
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint regularity from a time rate and spatial derivatives

Tools for Lemma 4.7 (Section 4.5). A function on a closed time interval times an open spatial set,
with a continuous time rate and a spatial derivative at each fixed time, is differentiable jointly,
and one order of joint regularity is gained if both partial derivatives have it. The quotient words
of the slow equation keep the joint regularity of the words of the numerator and of the denominator.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The joint derivative on a time interval times an open set, from a
continuous time rate and the spatial derivative at the fixed time. -/
theorem hasFDerivWithinAt_outerSlow_prod {f ft : ℝ × E → ℝ} {I : Set ℝ} {U : Set E}
    (hI : Convex ℝ I)
    (ht : ∀ p ∈ I ×ˢ U, HasDerivWithinAt (fun s => f (s, p.2)) (ft p) I p.1)
    (hc : ContinuousOn ft (I ×ˢ U)) {p : ℝ × E} (hp : p ∈ I ×ˢ U) {L : E →L[ℝ] ℝ}
    (hx : HasFDerivAt (fun x => f (p.1, x)) L p.2) :
    HasFDerivWithinAt f ((ContinuousLinearMap.toSpanSingleton ℝ (ft p)).coprod L) (I ×ˢ U) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have hhalf : 0 < η / 2 := by positivity
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousWithinAt_iff.mp (hc p hp) (η / 2) hhalf
  have hspace := Asymptotics.isLittleO_iff.mp hx.isLittleO hhalf
  have hproj : Tendsto Prod.snd (𝓝[I ×ˢ U] p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ),
    hproj.eventually hspace] with q hq hnear hsmall
  have hseg : uIcc p.1 q.1 ⊆ I := hI.ordConnected.uIcc_subset hp.1 hq.1
  have hdist (v : ℝ) (hv : v ∈ uIcc p.1 q.1) : dist v p.1 ≤ dist q.1 p.1 := by
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc hv
  have hderiv (v : ℝ) (hv : v ∈ uIcc p.1 q.1) :
      HasDerivWithinAt (fun s => f (s, q.2) - ft p * s) (ft (v, q.2) - ft p) (uIcc p.1 q.1) v := by
    have hmul : HasDerivWithinAt (fun s : ℝ => ft p * s) (ft p) (uIcc p.1 q.1) v := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id v).const_mul (ft p)).hasDerivWithinAt
    exact ((ht (v, q.2) ⟨hseg hv, hq.2⟩).mono hseg).fun_sub hmul
  have hbound (v : ℝ) (hv : v ∈ uIcc p.1 q.1) : ‖ft (v, q.2) - ft p‖ ≤ η / 2 := by
    have hclose : dist (v, q.2) p < δ := by
      apply lt_of_le_of_lt _ (show dist q p < δ from hnear)
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le_max (hdist v hv) le_rfl
    simpa only [dist_eq_norm_sub] using
      (hlocal (show (v, q.2) ∈ I ×ˢ U from ⟨hseg hv, hq.2⟩) hclose).le
  have htime := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (min p.1 q.1) (max p.1 q.1)) left_mem_uIcc right_mem_uIcc
  have hfirst : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
  have hsecond : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
  have hsplit : f q - f p - (ContinuousLinearMap.toSpanSingleton ℝ (ft p)).coprod L (q - p) =
      (f (q.1, q.2) - ft p * q.1 - (f (p.1, q.2) - ft p * p.1)) +
        (f (p.1, q.2) - f (p.1, p.2) - L (q.2 - p.2)) := by
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    change f (q.1, q.2) - f (p.1, p.2) - ((q.1 - p.1) * ft p + L (q.2 - p.2)) = _
    ring
  rw [hsplit]
  calc
    _ ≤ η / 2 * ‖q.1 - p.1‖ + η / 2 * ‖q.2 - p.2‖ :=
      (norm_add_le _ _).trans (add_le_add htime hsmall)
    _ ≤ η / 2 * ‖q - p‖ + η / 2 * ‖q - p‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst hhalf.le)
        (mul_le_mul_of_nonneg_left hsecond hhalf.le)
    _ = _ := by ring

/-- One order of joint regularity from the regularity of the two partial
derivatives. -/
theorem contDiffOn_succ_outerSlow_prod {f ft : ℝ × E → ℝ} {fx : ℝ × E → E →L[ℝ] ℝ} {n : ℕ}
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (ht : ∀ p ∈ Icc a b ×ˢ U, HasDerivWithinAt (fun s => f (s, p.2)) (ft p) (Icc a b) p.1)
    (hx : ∀ p ∈ Icc a b ×ˢ U, HasFDerivAt (fun x => f (p.1, x)) (fx p) p.2)
    (hct : ContDiffOn ℝ n ft (Icc a b ×ˢ U)) (hcx : ContDiffOn ℝ n fx (Icc a b ×ˢ U)) :
    ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b ×ˢ U) := by
  have hS : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hU.uniqueDiffOn
  have hD (p : ℝ × E) (hp : p ∈ Icc a b ×ˢ U) :=
    hasFDerivWithinAt_outerSlow_prod (convex_Icc a b) ht hct.continuousOn hp (hx p hp)
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hS]
  refine ⟨fun p hp => (hD p hp).differentiableWithinAt,
    fun hn => (WithTop.natCast_ne_top n hn).elim, ?_⟩
  have hc : ContDiffOn ℝ n (fun p => (ContinuousLinearMap.toSpanSingleton ℝ (ft p)).coprod (fx p))
      (Icc a b ×ˢ U) := by
    let e := ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := E) (G := ℝ) ℝ
    exact e.toContinuousLinearMap.contDiff.comp_contDiffOn
      (((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        hct).prodMk hcx)
  exact hc.congr fun p hp => (hD p hp).fderivWithin (hS p hp)

/-- The ordered quotient words keep the joint regularity of the words of
the numerator and of the denominator. -/
theorem contDiffOn_roundSlowSpatialQuotient {ι : Type*} {U : Set E} {f g : List ι → E → ℝ}
    {N : ℕ} {n : ℕ∞ω} (h₀ : ∀ x ∈ U, f [] x ≠ 0)
    (hf : ∀ w : List ι, w.length ≤ N → ContDiffOn ℝ n (f w) U)
    (hg : ∀ w : List ι, w.length ≤ N → ContDiffOn ℝ n (g w) U) :
    ∀ w : List ι, w.length ≤ N → ContDiffOn ℝ n
      (fun x => roundSlowSpatialQuotient (fun v => f v x) (fun v => g v x) w) U := by
  intro w
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    intro hw
    let L := slowWordProductRemainder w
    have hsum : ∀ (P : List (List ι × List ι)), (∀ uv ∈ P, uv ∈ L) →
        ContDiffOn ℝ n (fun x => (P.map (fun (u, v) =>
          f u x * roundSlowSpatialQuotient (fun a => f a x) (fun a => g a x) v)).sum) U := by
      intro P hP
      induction P with
      | nil => exact contDiffOn_const
      | cons uv P ihP =>
        obtain ⟨u, v⟩ := uv
        obtain ⟨hu, hs⟩ := actualWord_split_length (hP (u, v) List.mem_cons_self)
        exact ((hf u (by omega)).mul (ih v (show v.length < w.length by omega) (by omega))).add
          (ihP (fun uv huv => hP uv (List.mem_cons_of_mem _ huv)))
    exact (((hg w hw).sub (hsum L (fun _ h => h))).div (hf [] (Nat.zero_le _)) h₀).congr
      (fun x _ => roundSlowSpatialQuotient_eq _ _ w)

end NLW
