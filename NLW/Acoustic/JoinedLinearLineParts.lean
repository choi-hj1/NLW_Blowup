module

public import NLW.Acoustic.JoinedLinearLineTorus
import all NLW.Acoustic.TimeLineOutwardExtTorusJet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integration by parts on the torus times a ball

Section 6.5, Theorem 3(ii). For a smooth periodic function with bounded support in space which
vanishes on the unit sphere the integral of a derivative in one of the four directions over the
torus times the unit ball is zero: the extension by zero is Lipschitz along the direction, and the
integral over the torus times space is invariant under translations. Hence the derivatives of a
smooth function which vanishes on the unit sphere are weak derivatives, tested with functions which
may cross the sphere.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance joinedLinearLineParts_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable

/-- A Lipschitz function on the line which vanishes on the frontier of a set stays Lipschitz after
it is replaced by zero off the set. -/
private theorem lipschitz_indicator {w : ℝ → ℝ} {L : ℝ≥0} (hw : LipschitzWith L w) {A : Set ℝ}
    (h0 : ∀ s ∈ frontier A, w s = 0) : LipschitzWith L (A.indicator w) := by
  have key {s t : ℝ} (hs : s ∈ A) (ht : t ∉ A) : |w s| ≤ L * |s - t| := by
    have hc : (uIcc s t ∩ frontier A).Nonempty := by
      by_contra hn
      have hsub : uIcc s t ⊆ interior A ∪ interior Aᶜ := by
        rw [← compl_frontier_eq_union_interior]
        exact fun u hu h => hn ⟨u, hu, h⟩
      have hs' : s ∈ interior A := (hsub left_mem_uIcc).resolve_right fun h => interior_subset h hs
      have ht' : t ∈ interior Aᶜ := (hsub right_mem_uIcc).resolve_left fun h => ht (interior_subset h)
      obtain ⟨u, -, h₁, h₂⟩ := (isPreconnected_uIcc (a := s) (b := t)) _ _ isOpen_interior
        isOpen_interior hsub ⟨s, left_mem_uIcc, hs'⟩ ⟨t, right_mem_uIcc, ht'⟩
      exact interior_subset h₂ (interior_subset h₁)
    obtain ⟨u, hu, huA⟩ := hc
    have h := hw.dist_le_mul s u
    rw [h0 u huA, Real.dist_eq, sub_zero, Real.dist_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    rw [abs_sub_comm s u, abs_sub_comm s t]
    exact abs_sub_left_of_mem_uIcc hu
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq]
  by_cases hs : s ∈ A <;> by_cases ht : t ∈ A
  · rw [indicator_of_mem hs, indicator_of_mem ht, ← Real.dist_eq, ← Real.dist_eq]
    exact hw.dist_le_mul s t
  · rw [indicator_of_mem hs, indicator_of_notMem ht, sub_zero]
    exact key hs ht
  · rw [indicator_of_notMem hs, indicator_of_mem ht, zero_sub, abs_neg, abs_sub_comm]
    exact key ht hs
  · rw [indicator_of_notMem hs, indicator_of_notMem ht, sub_self, abs_zero]
    positivity

local instance joinedLinearLineParts_circle_isAddHaar : (volume : Measure Circle₂).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure (AddCircle (2 * Real.pi))).prod
    (volume : Measure (AddCircle (2 * Real.pi)))).IsAddHaarMeasure)

/-- The translation of the torus times space preserves the volume. -/
private theorem integral_shift (v : ℝ × ℝ) (d : ST) (s : ℝ) (F : Circle₂ × Space → ℝ) :
    ∫ p, F (timeLineOutwardExtShift v d s p) ∂(volume : Measure Circle₂).prod (volume : Measure Space) =
      ∫ p, F p ∂(volume : Measure Circle₂).prod (volume : Measure Space) :=
  integral_add_right_eq_self (μ := (volume : Measure Circle₂).prod (volume : Measure Space)) F
    (torusTube v 0 (s * d.1, 0), s • d.2)

variable {q : JoinedParams}

/-- The integral over the torus times the unit ball of a derivative of a smooth periodic function
with bounded support which vanishes on the unit sphere is zero. -/
theorem integral_linePhys_eq_zero {w : Ball} (hw : w ∈ joinedLinearBallPeriodic) {r : ℝ}
    (hr : ∀ y : Cell, r ≤ ‖y.2‖ → (w : Cell → ℝ) y = 0)
    (h1 : ∀ y : Cell, ‖y.2‖ = 1 → (w : Cell → ℝ) y = 0) (i : Fin 4) :
    ∫ p, lineTorusFun (q.linePhys i w) p ∂(volume : Measure Circle₂).prod
      ((volume : Measure Space).restrict (Metric.ball 0 1)) = 0 := by
  let μ := (volume : Measure Circle₂).prod (volume : Measure Space)
  let B : Set (Circle₂ × Space) := univ ×ˢ Metric.ball 0 1
  let T := timeLineOutwardExtShift q.lineDirection (spacetimeBasisDirection i)
  let f := lineTorusFun w
  let f' := lineTorusFun (q.linePhys i w)
  have hw' := linePhys_mem_periodic q i hw
  have hf : Continuous f := continuous_lineTorusFun hw
  have hf' : Continuous f' := continuous_lineTorusFun hw'
  have hB : IsOpen B := isOpen_univ.prod Metric.isOpen_ball
  have hT : Continuous fun z : ℝ × (Circle₂ × Space) => T z.1 z.2 := by
    have h : Continuous fun s : ℝ => torusTube q.lineDirection 0
        (s * (spacetimeBasisDirection i).1, 0) :=
      (continuous_torus_tube _ _).comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    exact ((continuous_fst.comp continuous_snd).add (h.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_snd).add (continuous_fst.smul continuous_const))
  have hT₀ (p : Circle₂ × Space) : T 0 p = p := by
    have h := lineTorusPoint_add_smul q (lineTorusRep p) i 0
    rw [zero_smul, add_zero, lineTorusPoint_rep] at h
    exact h.symm
  have hderiv (p : Circle₂ × Space) (s : ℝ) : HasDerivAt (fun s => f (T s p)) (f' (T s p)) s :=
    hasDerivAt_lineTorusShift q hw hw' p s
  have hfr (p : Circle₂ × Space) (hp : r ≤ ‖p.2‖) : f p = 0 :=
    hr _ (by rwa [lineTorusRep_snd])
  have hf1 (p : Circle₂ × Space) (hp : ‖p.2‖ = 1) : f p = 0 := h1 _ (by rwa [lineTorusRep_snd])
  -- the derivative is bounded
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, ∀ p, ‖f' p‖ ≤ L := by
    obtain ⟨M, hM⟩ := ((isCompact_univ (X := Circle₂)).prod
      (isCompact_closedBall (0 : Space) r)).exists_bound_of_continuousOn hf'.continuousOn
    refine ⟨⟨max M 0, le_max_right _ _⟩, fun p => ?_⟩
    by_cases hp : ‖p.2‖ ≤ r
    · exact (hM p ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩).trans (le_max_left _ _)
    · have h₂ : (fun s => f (T s p)) =ᶠ[𝓝 0] fun _ => 0 := by
        have hc : ContinuousAt (fun s => ‖(T s p).2‖) 0 :=
          ((continuous_snd.comp (hT.comp (continuous_id.prodMk continuous_const))).norm).continuousAt
        have h₃ : r < ‖(T 0 p).2‖ := by
          rw [hT₀]
          exact not_le.1 hp
        exact (hc.eventually (lt_mem_nhds h₃)).mono fun s hs => hfr _ (le_of_lt hs)
      have h₃ := (hderiv p 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h₂)
      rw [hT₀] at h₃
      rw [h₃, norm_zero]
      exact le_max_right _ _
  -- the extension by zero is Lipschitz along the direction
  have hlip (p : Circle₂ × Space) : LipschitzWith L fun s => B.indicator f (T s p) := by
    have hcont : Continuous fun s => T s p := hT.comp (continuous_id.prodMk continuous_const)
    have h₂ : LipschitzWith L fun s => f (T s p) :=
      lipschitzWith_of_nnNorm_deriv_le (fun s => (hderiv p s).differentiableAt) fun s => by
        rw [(hderiv p s).deriv]
        exact hL _
    have h₃ := lipschitz_indicator h₂ (A := (fun s => T s p) ⁻¹' B) fun s hs => by
      have h₄ : T s p ∈ frontier B := hcont.frontier_preimage_subset B hs
      have h₅ : (T s p).2 ∈ Metric.sphere (0 : Space) 1 := by
        rw [frontier_univ_prod_eq] at h₄
        exact Metric.frontier_ball_subset_sphere h₄.2
      exact hf1 _ (mem_sphere_zero_iff_norm.1 h₅)
    exact h₃
  let R : ℝ := max r 0 + ‖(spacetimeBasisDirection i).2‖
  let K : Set (Circle₂ × Space) := univ ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 R)
  have hKz (p : Circle₂ × Space) (hp : p ∉ K) {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) 1) :
      B.indicator f (T s p) = 0 := by
    have h₂ : r ≤ ‖(T s p).2‖ := by
      have h₃ : R < ‖p.2‖ := not_le.1 fun h => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩
      have h₄ : ‖p.2‖ ≤ ‖(T s p).2‖ + ‖s • (spacetimeBasisDirection i).2‖ := by
        have h₅ : p.2 = (T s p).2 - s • (spacetimeBasisDirection i).2 := (add_sub_cancel_right _ _).symm
        conv_lhs => rw [h₅]
        exact norm_sub_le _ _
      have h₅ : ‖s • (spacetimeBasisDirection i).2‖ ≤ ‖(spacetimeBasisDirection i).2‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 hs).le
      linarith [le_max_left r 0]
    rw [indicator_apply_eq_zero]
    exact fun _ => hfr _ h₂
  have hball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self one_pos
  have hmeas (s : ℝ) : AEStronglyMeasurable (fun p => B.indicator f (T s p)) μ :=
    ((hf.measurable.indicator hB.measurableSet).comp
      (hT.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
  have hbd : ∃ M : ℝ, ∀ p, ‖f p‖ ≤ M := by
    obtain ⟨M, hM⟩ := ((isCompact_univ (X := Circle₂)).prod
      (isCompact_closedBall (0 : Space) r)).exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max M 0, fun p => ?_⟩
    by_cases hp : ‖p.2‖ ≤ r
    · exact (hM p ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩).trans (le_max_left _ _)
    · rw [hfr p (not_le.1 hp).le, norm_zero]
      exact le_max_right _ _
  have hint : Integrable (fun p => B.indicator f (T 0 p)) μ := by
    obtain ⟨M, hM⟩ := hbd
    have hKi : Integrable (K.indicator fun _ => M) μ :=
      (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
    refine hKi.mono' (hmeas 0) (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp]
      exact (norm_indicator_le_norm_self _ _).trans (hM _)
    · rw [hKz p hp hball, indicator_of_notMem hp, norm_zero]
  have hsphere : ∀ᵐ p ∂μ, ‖p.2‖ ≠ 1 := by
    have h₂ : ∀ᵐ x ∂(volume : Measure Space), ‖x‖ ≠ 1 := by
      have h₃ : (volume : Measure Space) (Metric.sphere 0 1) = 0 :=
        Measure.addHaar_sphere _ _ _
      filter_upwards [compl_mem_ae_iff.2 h₃] with x hx h
      exact hx (mem_sphere_zero_iff_norm.2 h)
    exact Measure.quasiMeasurePreserving_snd.ae h₂
  have hD : HasDerivAt (fun s => ∫ p, B.indicator f (T s p) ∂μ) (∫ p, B.indicator f' p ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (bound := K.indicator fun _ => (L : ℝ))
      (Metric.ball_mem_nhds (0 : ℝ) one_pos) (Eventually.of_forall hmeas) hint
      (hf'.measurable.indicator hB.measurableSet).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_) ((integrable_indicator_iff hK.measurableSet).2
        (integrableOn_const hK.measure_lt_top.ne)) ?_).2
    · by_cases hp : p ∈ K
      · rw [indicator_of_mem hp]
        have h₂ : Real.nnabs (L : ℝ) = L := Real.nnabs_of_nonneg L.2 |>.trans (Real.toNNReal_coe)
        rw [h₂]
        exact (hlip p).lipschitzOnWith
      · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
        rw [hKz p hp hs, hKz p hp ht, dist_self]
        positivity
    · filter_upwards [hsphere] with p hp
      have hcont : ContinuousAt (fun s => ‖(T s p).2‖) 0 :=
        ((continuous_snd.comp (hT.comp (continuous_id.prodMk continuous_const))).norm).continuousAt
      rcases lt_or_gt_of_ne hp with h | h
      · have hpB : p ∈ B := ⟨mem_univ _, mem_ball_zero_iff.2 h⟩
        rw [indicator_of_mem hpB]
        have h₂ := hderiv p 0
        rw [hT₀] at h₂
        refine h₂.congr_of_eventuallyEq ?_
        filter_upwards [hcont.eventually (gt_mem_nhds (show ‖(T 0 p).2‖ < 1 by rwa [hT₀]))] with s hs
        exact indicator_of_mem (show T s p ∈ B from ⟨mem_univ _, mem_ball_zero_iff.2 hs⟩) f
      · have hpB : p ∉ B := fun h' : p ∈ B => absurd (mem_ball_zero_iff.1 h'.2) (not_lt.2 h.le)
        rw [indicator_of_notMem hpB]
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hcont.eventually (lt_mem_nhds (show 1 < ‖(T 0 p).2‖ by rwa [hT₀]))] with s hs
        exact indicator_of_notMem (fun h' : T s p ∈ B => absurd (mem_ball_zero_iff.1 h'.2)
          (not_lt.2 (le_of_lt hs))) f
  have hconst : (fun s => ∫ p, B.indicator f (T s p) ∂μ) = fun _ => ∫ p, B.indicator f p ∂μ :=
    funext fun s => integral_shift q.lineDirection (spacetimeBasisDirection i) s (B.indicator f)
  rw [hconst] at hD
  have h₂ := hD.unique (hasDerivAt_const (0 : ℝ) _)
  rw [integral_indicator hB.measurableSet] at h₂
  have h₃ : μ.restrict B = (volume : Measure Circle₂).prod
      ((volume : Measure Space).restrict (Metric.ball 0 1)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h₃] at h₂
  exact h₂

/-- The derivatives of a smooth periodic function are weak derivatives on the torus times the unit
ball. The tests are supported over the open set `O`; either `O` lies in the open unit ball or the
function vanishes on the unit sphere. -/
theorem hasPartialOn_linePhys {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) {O : Set Space}
    (h : O ⊆ Metric.ball 0 1 ∨ ∀ y : Cell, ‖y.2‖ = 1 → (u : Cell → ℝ) y = 0) (i : Fin 4)
    {ψ : Circle₂ × Space → ℝ} (hψ : ContDiff ℝ ∞ (ψ ∘ timeLineOutwardExtCover))
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (univ : Set Circle₂) ×ˢ O) :
    ∫ p, lineTorusFun u p * timeLineOutwardExtPartial q.lineDirection i ψ p
        ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict (Metric.ball 0 1)) =
      -∫ p, lineTorusFun (q.linePhys i u) p * ψ p
        ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict (Metric.ball 0 1)) := by
  obtain ⟨g, hg, rfl⟩ := exists_lineTorusFun_eq hψ
  have hu' := linePhys_mem_periodic q i hu
  have hg' := linePhys_mem_periodic q i hg
  rw [timeLineOutwardExtPartial_lineTorusFun q hg hg']
  obtain ⟨r, hr⟩ := (hc.isCompact.image continuous_snd).isBounded.subset_closedBall (0 : Space)
  have hz (y : Cell) (hy : lineTorusPoint y ∉ tsupport (lineTorusFun g)) : (g : Cell → ℝ) y = 0 := by
    rw [← lineTorusFun_point hg]
    exact image_eq_zero_of_notMem_tsupport hy
  have h₀ := integral_linePhys_eq_zero (q := q) (w := u * g) (mul_mem hu hg) (r := r + 1)
    (fun y hy => by
      refine mul_eq_zero_of_right _ (hz y fun h' => ?_)
      have h₁ := mem_closedBall_zero_iff.1 (hr ⟨_, h', rfl⟩)
      rw [lineTorusPoint_snd] at h₁
      linarith) (fun y hy => by
      rcases h with h | h
      · refine mul_eq_zero_of_right _ (hz y fun h' => ?_)
        have h₁ := mem_ball_zero_iff.1 (h (hs h').2)
        rw [lineTorusPoint_snd] at h₁
        linarith
      · exact mul_eq_zero_of_left (h y hy) _) i
  have h₁ : lineTorusFun (q.linePhys i (u * g)) = fun p =>
      lineTorusFun u p * lineTorusFun (q.linePhys i g) p +
        lineTorusFun (q.linePhys i u) p * lineTorusFun g p := by
    funext p
    change (q.linePhys i (u * g) : Cell → ℝ) _ = _
    rw [Derivation.leibniz]
    change (u : Cell → ℝ) _ * (q.linePhys i g : Cell → ℝ) _ +
      (g : Cell → ℝ) _ * (q.linePhys i u : Cell → ℝ) _ = _
    rw [mul_comm ((g : Cell → ℝ) _)]
    rfl
  have hfin : IsFiniteMeasureOnCompacts ((volume : Measure Circle₂).prod
      ((volume : Measure Space).restrict (Metric.ball 0 1))) := inferInstance
  have hint {a b : Ball} (ha : a ∈ joinedLinearBallPeriodic) (hb : b ∈ joinedLinearBallPeriodic) :
      Integrable (fun p => lineTorusFun a p * lineTorusFun b p) ((volume : Measure Circle₂).prod
        ((volume : Measure Space).restrict (Metric.ball 0 1))) := by
    obtain ⟨M, hM⟩ := ((isCompact_univ (X := Circle₂)).prod
      (isCompact_closedBall (0 : Space) 1)).exists_bound_of_continuousOn
        ((continuous_lineTorusFun ha).mul (continuous_lineTorusFun hb)).continuousOn
    have hfm : IsFiniteMeasure ((volume : Measure Space).restrict (Metric.ball 0 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine Integrable.of_bound ((continuous_lineTorusFun ha).mul
      (continuous_lineTorusFun hb)).aestronglyMeasurable M ?_
    have hm : ∀ᵐ p ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict
        (Metric.ball 0 1)), p.2 ∈ Metric.ball (0 : Space) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
    filter_upwards [hm] with p hp
    exact hM p ⟨mem_univ _, Metric.ball_subset_closedBall hp⟩
  rw [h₁, integral_add (hint hu hg') (hint hu' hg)] at h₀
  linarith

end NLW
