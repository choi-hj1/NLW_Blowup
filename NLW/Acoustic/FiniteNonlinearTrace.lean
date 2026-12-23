module

public import NLW.Acoustic.FiniteNonlinearLifespan
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.TorusSphereProjectionSobolev
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Initial trace convergence for nonlinear acoustic Galerkin schemes -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : sphereProb.IsOpenPosMeasure := by
  unfold sphereProb
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

local instance : outerTransverseMeasure.IsOpenPosMeasure := by
  unfold outerTransverseMeasure outerTorusMeasure
  infer_instance

/-- Continuous representatives on a section are uniquely determined by
their six square-integrable classes. -/
theorem shiftedAcousticArrayToL2_injective :
    Function.Injective shiftedAcousticArrayToL2 := by
  intro f g hfg
  apply ContinuousMap.ext
  intro x
  funext i
  let ev : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let F := ev.compLeftContinuous ℝ X f
  let G := ev.compLeftContinuous ℝ X g
  have h : ContinuousMap.toLp 2 outerTransverseMeasure ℝ F =
      ContinuousMap.toLp 2 outerTransverseMeasure ℝ G :=
    congrArg (fun z : H => z i) hfg
  exact congrArg (fun c : C(X, ℝ) => c x)
    (ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) outerTransverseMeasure h)

/-- Inclusion into a larger trial space preserves the continuous lift,
since the underlying square-integrable class stays the same. -/
theorem shiftedAcousticTrialArrayLift_inclusion {N M : ℕ} (hNM : N ≤ M)
    (u : shiftedAcousticTrial N) :
    shiftedAcousticTrialArrayLift M ⟨(u : H), monotone_shiftedAcousticTrial hNM u.property⟩ =
      shiftedAcousticTrialArrayLift N u := by
  apply shiftedAcousticArrayToL2_injective
  rw [shiftedAcousticArrayToL2_trial, shiftedAcousticArrayToL2_trial]

private theorem projectedWord_of_inclusion {N M : ℕ} (hNM : N ≤ M) {J : ℝ}
    {w : List Letter} {u d : H} (hd : HasShiftedAcousticTangentialWord J w u d) :
    let uN := (shiftedAcousticTrial N).orthogonalProjectionOnto u
    (graphTangentialWord (D M J) w
      (⟨(uN : H), monotone_shiftedAcousticTrial hNM uN.property⟩ : shiftedAcousticTrial M) : H) =
      (shiftedAcousticTrial N).starProjection d :=
  (hasShiftedAcousticTangentialWord_trial M J w _).unique (hd.starProjection N)

/-- Differences of lifted projected traces are bounded by the finite sum
of the spectral differences of the original word derivatives. The same
trial embedding is used after placing both projections in a larger space. -/
theorem norm_sub_shiftedAcousticArrayLift_trace_le {J : ℝ} {m : ℕ} {C : ℝ}
    (hEmbed : ∀ N (z : shiftedAcousticTrial N),
      ‖shiftedAcousticTrialArrayLift N z‖ ≤ C * shiftedProjectedWordNorm J m z)
    (u : H) (d : List Letter → H)
    (hd : ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w u (d w)) (N M : ℕ) :
    ‖shiftedAcousticTrialArrayLift N ((shiftedAcousticTrial N).orthogonalProjectionOnto u) -
      shiftedAcousticTrialArrayLift M ((shiftedAcousticTrial M).orthogonalProjectionOnto u)‖ ≤
      C * Real.sqrt (∑ w ∈ graphWordsThrough Letter m,
        ‖(shiftedAcousticTrial N).starProjection (d w) -
          (shiftedAcousticTrial M).starProjection (d w)‖ ^ 2) := by
  let K := max N M
  let p := (shiftedAcousticTrial N).orthogonalProjectionOnto u
  let q := (shiftedAcousticTrial M).orthogonalProjectionOnto u
  have hN : N ≤ K := le_max_left _ _
  have hM : M ≤ K := le_max_right _ _
  let p' : shiftedAcousticTrial K := ⟨(p : H), monotone_shiftedAcousticTrial hN p.property⟩
  let q' : shiftedAcousticTrial K := ⟨(q : H), monotone_shiftedAcousticTrial hM q.property⟩
  have hp : shiftedAcousticTrialArrayLift K p' = shiftedAcousticTrialArrayLift N p :=
    shiftedAcousticTrialArrayLift_inclusion hN p
  have hq : shiftedAcousticTrialArrayLift K q' = shiftedAcousticTrialArrayLift M q :=
    shiftedAcousticTrialArrayLift_inclusion hM q
  change ‖shiftedAcousticTrialArrayLift N p - shiftedAcousticTrialArrayLift M q‖ ≤ _
  rw [← hp, ← hq, ← map_sub]
  have he :
      (∑ w ∈ graphWordsThrough Letter m, ‖graphTangentialWord (D K J) w (p' - q')‖ ^ 2) =
        ∑ w ∈ graphWordsThrough Letter m,
          ‖(shiftedAcousticTrial N).starProjection (d w) -
            (shiftedAcousticTrial M).starProjection (d w)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwp : (graphTangentialWord (D K J) w p' : H) =
        (shiftedAcousticTrial N).starProjection (d w) :=
      projectedWord_of_inclusion hN (hd w (mem_graphWordsThrough.mp hw))
    have hwq : (graphTangentialWord (D K J) w q' : H) =
        (shiftedAcousticTrial M).starProjection (d w) :=
      projectedWord_of_inclusion hM (hd w (mem_graphWordsThrough.mp hw))
    rw [map_sub]
    change ‖(graphTangentialWord (D K J) w p' : H) -
      (graphTangentialWord (D K J) w q' : H)‖ ^ 2 = _
    rw [hwp, hwq]
  exact (hEmbed K (p' - q')).trans_eq (congrArg (fun s : ℝ => C * Real.sqrt s) he)

private theorem cauchySeq_of_pair_control {Y : Type*} [PseudoMetricSpace Y]
    {f : ℕ → Y} {e : ℕ × ℕ → ℝ} (he : Tendsto e (atTop ×ˢ atTop) (𝓝 0))
    (hf : ∀ N M, dist (f N) (f M) ≤ e (N, M)) : CauchySeq f := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.mp he ε hε
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hs
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max n k, fun N hN M hM => ?_⟩
  have hNM : (N, M) ∈ s ×ˢ t :=
    ⟨hn N ((le_max_left _ _).trans hN), hk M ((le_max_right _ _).trans hM)⟩
  have hgood : dist (e (N, M)) 0 < ε := hst hNM
  rw [dist_zero_right, Real.norm_eq_abs] at hgood
  exact (hf N M).trans_lt ((le_abs_self _).trans_lt hgood)

/-- The lifted projected section converges uniformly once its original trace
has the words controlled by the trial Sobolev embedding. The uniform limit
is identified by the strong spectral convergence in section L². -/
theorem tendsto_shiftedAcousticArrayLift_trace {J : ℝ} {m : ℕ} {C : ℝ}
    (hEmbed : ∀ N (z : shiftedAcousticTrial N),
      ‖shiftedAcousticTrialArrayLift N z‖ ≤ C * shiftedProjectedWordNorm J m z)
    (g : C(X, Fin 6 → ℝ)) (d : List Letter → H)
    (hd : ∀ w, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (d w)) :
    Tendsto (fun N : ℕ => shiftedAcousticTrialArrayLift N
      ((shiftedAcousticTrial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g)))
      atTop (𝓝 g) := by
  let u := shiftedAcousticArrayToL2 g
  let W := graphWordsThrough Letter m
  let f (N : ℕ) := shiftedAcousticTrialArrayLift N
    ((shiftedAcousticTrial N).orthogonalProjectionOnto u)
  have hdiff (w : List Letter) :
      Tendsto (fun p : ℕ × ℕ => ‖(shiftedAcousticTrial p.1).starProjection (d w) -
        (shiftedAcousticTrial p.2).starProjection (d w)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
    have h := tendsto_shiftedAcousticTrial_starProjection (d w)
    simpa only [Function.comp_def, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((h.comp tendsto_fst).sub (h.comp tendsto_snd)).norm.pow 2)
  have hsum : Tendsto (fun p : ℕ × ℕ => C * Real.sqrt (∑ w ∈ W,
      ‖(shiftedAcousticTrial p.1).starProjection (d w) -
        (shiftedAcousticTrial p.2).starProjection (d w)‖ ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
    have hs := tendsto_finsetSum W (fun w _ => hdiff w)
    simpa only [Function.comp_def, Finset.sum_const_zero, Real.sqrt_zero, mul_zero] using
      tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp hs)
  have hC : CauchySeq f := cauchySeq_of_pair_control hsum fun N M => by
    rw [dist_eq_norm]
    exact norm_sub_shiftedAcousticArrayLift_trace_le hEmbed u d hd N M
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hC
  have hL := (shiftedAcousticArrayToL2.continuous.tendsto G).comp hG
  have he : (fun n => shiftedAcousticArrayToL2 (f n)) =
      (fun n => (shiftedAcousticTrial n).starProjection u) := by
    funext n
    exact shiftedAcousticArrayToL2_trial n _
  change Tendsto (fun n => shiftedAcousticArrayToL2 (f n)) atTop
    (𝓝 (shiftedAcousticArrayToL2 G)) at hL
  rw [he] at hL
  have hGu : shiftedAcousticArrayToL2 G = shiftedAcousticArrayToL2 g :=
    tendsto_nhds_unique hL (tendsto_shiftedAcousticTrial_starProjection u)
  have heq : G = g := shiftedAcousticArrayToL2_injective hGu
  change Tendsto f atTop (𝓝 g)
  rw [← heq]
  exact hG

private abbrev TraceAmbient := (ℝ × ℝ) × Space
private abbrev TraceCover := (ℝ × ℝ) × UnitSphere

private def traceCoverMap (p : TraceCover) : X :=
  ((((p.1.1 : ℝ) : UnitAddCircle), ((p.1.2 : ℝ) : UnitAddCircle)), p.2)

private theorem isOpenQuotientMap_traceCoverMap : IsOpenQuotientMap traceCoverMap :=
  (QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk).prodMap
    IsOpenQuotientMap.id

private def traceCoverAmbient (p : TraceCover) : TraceAmbient := (p.1, p.2)

private theorem continuous_traceCoverAmbient : Continuous traceCoverAmbient :=
  continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)

private noncomputable def tracePhaseVelocity (j : Fin 2) : ℝ × ℝ :=
  if j = 0 then (1, 0) else (0, 1)

private noncomputable def tracePhaseDisplacement (j : Letter) (s : ℝ) : ℝ × ℝ :=
  j.elim (fun i => ((tracePhaseVelocity i).1 * s, (tracePhaseVelocity i).2 * s)) (fun _ => 0)

private noncomputable def traceAmbientFlow (J : ℝ) (j : Letter) (s : ℝ)
    (p : TraceAmbient) : TraceAmbient :=
  (p.1 + tracePhaseDisplacement j s, shiftedAcousticTangentialRotation J j s p.2)

private noncomputable def traceFlow (J : ℝ) (j : Letter) (s : ℝ) : C(X, X) :=
  torusSphereTransform (shiftedAcousticTangentialPhase j s)
    (shiftedAcousticTangentialRotation J j s)

private noncomputable def traceCoverFlow (J : ℝ) (j : Letter) (s : ℝ)
    (p : TraceCover) : TraceCover :=
  (p.1 + tracePhaseDisplacement j s, sphereMap (shiftedAcousticTangentialRotation J j s) p.2)

private theorem traceCoverMap_flow (J : ℝ) (j : Letter) (s : ℝ) (p : TraceCover) :
    traceCoverMap (traceCoverFlow J j s p) = traceFlow J j s (traceCoverMap p) := by
  apply Prod.ext
  · cases j with
    | inl i =>
      apply Prod.ext <;> simp only [traceCoverMap, traceCoverFlow, traceFlow, torusSphereTransform,
        tracePhaseDisplacement, Sum.elim_inl, shiftedAcousticTangentialPhase, outerPhaseShift,
        tracePhaseVelocity, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, AddCircle.coe_add]
    | inr i =>
      apply Prod.ext <;> simp [traceCoverMap, traceCoverFlow, traceFlow, torusSphereTransform,
        tracePhaseDisplacement, shiftedAcousticTangentialPhase]
  · rfl

private theorem traceCoverAmbient_flow (J : ℝ) (j : Letter) (s : ℝ) (p : TraceCover) :
    traceCoverAmbient (traceCoverFlow J j s p) = traceAmbientFlow J j s (traceCoverAmbient p) := rfl

private theorem trace_rotPlane_add (i j : Fin 3) (hij : i ≠ j) (s t : ℝ) (x : Space) :
    rotPlane i j hij (s + t) x = rotPlane i j hij t (rotPlane i j hij s x) := by
  apply PiLp.ext
  intro k
  by_cases hi : k = i
  · subst k
    simp only [rot_plane_apply, ite_true, ite_eq_right hij.symm, Real.cos_add, Real.sin_add]
    ring
  · by_cases hj : k = j
    · subst k
      simp only [rot_plane_apply, ite_true, ite_eq_right hij.symm, Real.cos_add, Real.sin_add]
      ring
    · simp only [rot_plane_apply, ite_eq_right hi, ite_eq_right hj]

private theorem traceAmbientFlow_add (J : ℝ) (j : Letter) (s t : ℝ) (p : TraceAmbient) :
    traceAmbientFlow J j (s + t) p = traceAmbientFlow J j t (traceAmbientFlow J j s p) := by
  cases j with
  | inl i =>
    apply Prod.ext
    · apply Prod.ext <;> simp only [traceAmbientFlow, tracePhaseDisplacement, Sum.elim_inl,
        Prod.fst_add, Prod.snd_add, mul_add, add_assoc]
    · rfl
  | inr i =>
    simp only [traceAmbientFlow, tracePhaseDisplacement, Sum.elim_inr, add_zero,
      shiftedAcousticTangentialRotation, mul_add, trace_rotPlane_add]

private theorem contDiff_traceAmbientFlow (J : ℝ) (j : Letter) :
    ContDiff ℝ ∞ (Function.uncurry (traceAmbientFlow J j)) := by
  have h₁ : ContDiff ℝ ∞ (fun p : ℝ × TraceAmbient => p.2.1 + tracePhaseDisplacement j p.1) := by
    apply contDiff_snd.fst.add
    cases j
    · simp only [tracePhaseDisplacement, Sum.elim_inl]
      fun_prop
    · exact contDiff_const
  have h₂ : ContDiff ℝ ∞ (fun p : ℝ × TraceAmbient =>
      shiftedAcousticTangentialRotation J j p.1 p.2.2) := by
    cases j with
    | inl i => exact contDiff_snd.snd
    | inr i =>
      let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
      apply e.contDiff.comp
      apply contDiff_pi.mpr
      intro k
      have hx (l : Fin 3) : ContDiff ℝ ∞ (fun p : ℝ × TraceAmbient => p.2.2 l) := by
        let ev : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) l
        exact ev.contDiff.comp (contDiff_snd.snd : ContDiff ℝ ∞ (fun p : ℝ × TraceAmbient => p.2.2))
      change ContDiff ℝ ∞ (fun p : ℝ × TraceAmbient => rotPlane i (i + 1)
        (ne_fin_three_succ i) (J⁻¹ * p.1) p.2.2 k)
      simp only [rot_plane_apply]
      have hcos : ContDiff ℝ ∞ (fun p : ℝ × TraceAmbient => Real.cos (J⁻¹ * p.1)) :=
        Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
      have hsin : ContDiff ℝ ∞ (fun p : ℝ × TraceAmbient => Real.sin (J⁻¹ * p.1)) :=
        Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
      split_ifs
      · exact ((hcos).mul (hx i)).sub ((hsin).mul (hx (i + 1)))
      · exact ((hsin).mul (hx i)).add ((hcos).mul (hx (i + 1)))
      · exact hx k
  exact h₁.prodMk h₂

private theorem continuous_traceFlow (J : ℝ) (j : Letter) :
    Continuous (fun p : ℝ × X => traceFlow J j p.1 p.2) := by
  have hθ : Continuous (shiftedAcousticTangentialPhase j) := by
    cases j with
    | inl i =>
      exact ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)).prodMk
        ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))
    | inr i => exact continuous_const
  have hr : Continuous (fun p : ℝ × X => shiftedAcousticTangentialRotation J j p.1 p.2.2) := by
    cases j with
    | inl i => exact continuous_subtypeVal.comp continuous_snd.snd
    | inr i =>
      exact (continuous_rot_plane _ _ _).comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd.snd))
  exact (continuous_snd.fst.add (hθ.comp continuous_fst)).prodMk (hr.subtype_mk _)

private theorem traceFlow_zero (J : ℝ) (j : Letter) : traceFlow J j 0 = ContinuousMap.id X := by
  apply ContinuousMap.ext
  intro p
  cases j with
  | inl i =>
    apply Prod.ext
    · simp [traceFlow, torusSphereTransform, shiftedAcousticTangentialPhase, outerPhaseShift]
    · rfl
  | inr i =>
    apply Prod.ext
    · simp [traceFlow, torusSphereTransform, shiftedAcousticTangentialPhase]
    · apply Subtype.ext
      change rotPlane i (i + 1) _ (J⁻¹ * 0) (p.2 : Space) = p.2
      rw [mul_zero, rot_plane_zero_apply]

private noncomputable def traceAmbientDerivative (J : ℝ) (j : Letter)
    (f : TraceAmbient → Fin 6 → ℝ) (p : TraceAmbient) : Fin 6 → ℝ :=
  fderiv ℝ (fun z : ℝ × TraceAmbient => f (traceAmbientFlow J j z.1 z.2)) (0, p) (1, 0)

private theorem contDiff_traceAmbientDerivative (J : ℝ) (j : Letter)
    {f : TraceAmbient → Fin 6 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (traceAmbientDerivative J j f) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × TraceAmbient => f (traceAmbientFlow J j z.1 z.2)) :=
    hf.comp (contDiff_traceAmbientFlow J j)
  have h' := h.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  exact (h'.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

private theorem hasDerivAt_traceAmbientFlow_zero (J : ℝ) (j : Letter)
    {f : TraceAmbient → Fin 6 → ℝ} (hf : ContDiff ℝ ∞ f) (p : TraceAmbient) :
    HasDerivAt (fun s => f (traceAmbientFlow J j s p)) (traceAmbientDerivative J j f p) 0 := by
  have hC : ContDiff ℝ ∞ (fun z : ℝ × TraceAmbient => f (traceAmbientFlow J j z.1 z.2)) :=
    hf.comp (contDiff_traceAmbientFlow J j)
  have h : DifferentiableAt ℝ (fun z : ℝ × TraceAmbient => f (traceAmbientFlow J j z.1 z.2))
      (0, p) := hC.differentiable (by simp) (0, p)
  exact h.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p)) 0
    (HasDerivAt.prodMk (hasDerivAt_id 0) (hasDerivAt_const 0 p))

private theorem traceOrbit_derivative_of_ambient (J : ℝ) (j : Letter)
    {g : C(X, Fin 6 → ℝ)} {f : TraceAmbient → Fin 6 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ∀ p : TraceCover, g (traceCoverMap p) = f (traceCoverAmbient p))
    (p : TraceCover) (t : ℝ) :
    HasDerivAt (fun s => g (traceFlow J j s (traceCoverMap p)))
      (traceAmbientDerivative J j f (traceAmbientFlow J j t (traceCoverAmbient p))) t := by
  have h (r : ℝ) :
      g (traceFlow J j r (traceCoverMap p)) =
        f (traceAmbientFlow J j (r - t) (traceAmbientFlow J j t (traceCoverAmbient p))) := by
    rw [← traceCoverMap_flow, hg, traceCoverAmbient_flow, ← traceAmbientFlow_add,
      show t + (r - t) = r by ring]
  let z := traceAmbientFlow J j t (traceCoverAmbient p)
  have hz : HasDerivAt (fun s => f (traceAmbientFlow J j s z))
      (traceAmbientDerivative J j f z) (t - t) := by
    rw [sub_self]
    exact hasDerivAt_traceAmbientFlow_zero J j hf z
  simpa only [h] using HasDerivAt.comp_sub_const t t hz

private theorem traceAmbientFlow_zero (J : ℝ) (j : Letter) (p : TraceAmbient) :
    traceAmbientFlow J j 0 p = p := by
  cases j with
  | inl i =>
    apply Prod.ext
    · apply Prod.ext <;> simp [traceAmbientFlow, tracePhaseDisplacement,
        shiftedAcousticTangentialRotation]
    · rfl
  | inr i =>
    simp [traceAmbientFlow, tracePhaseDisplacement, shiftedAcousticTangentialRotation]

private theorem shiftedAcousticArrayToL2_component (g : C(X, Fin 6 → ℝ)) (i : Fin 6) :
    shiftedAcousticArrayToL2 g i =
      ContinuousMap.toLp 2 outerTransverseMeasure ℝ
        ((ContinuousLinearMap.proj i).compLeftContinuous ℝ X g) := rfl

private theorem exists_shiftedAcousticTrace_derivative (J : ℝ) (j : Letter)
    {g : C(X, Fin 6 → ℝ)} {f : TraceAmbient → Fin 6 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ∀ p : TraceCover, g (traceCoverMap p) = f (traceCoverAmbient p)) :
    ∃ g' : C(X, Fin 6 → ℝ),
      (∀ p : TraceCover, g' (traceCoverMap p) =
        traceAmbientDerivative J j f (traceCoverAmbient p)) ∧
      HasShiftedAcousticTangentialDeriv J j (shiftedAcousticArrayToL2 g) (shiftedAcousticArrayToL2 g') := by
  let d (x : X) := deriv (fun s => g (traceFlow J j s x)) 0
  have he (p : TraceCover) : d (traceCoverMap p) =
      traceAmbientDerivative J j f (traceCoverAmbient p) := by
    simpa only [d, traceAmbientFlow_zero] using (traceOrbit_derivative_of_ambient J j hf hg p 0).deriv
  have hc : Continuous d := isOpenQuotientMap_traceCoverMap.continuous_comp_iff.mp (by
    simpa only [Function.comp_def, he] using
      (contDiff_traceAmbientDerivative J j hf).continuous.comp continuous_traceCoverAmbient)
  let g' : C(X, Fin 6 → ℝ) := ⟨d, hc⟩
  refine ⟨g', he, ?_⟩
  have hpoint (s : ℝ) (x : X) :
      HasDerivAt (fun r => g (traceFlow J j r x)) (g' (traceFlow J j s x)) s := by
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    rw [← traceCoverMap_flow]
    change HasDerivAt _ (d (traceCoverMap (traceCoverFlow J j s p))) _
    rw [he, traceCoverAmbient_flow]
    exact traceOrbit_derivative_of_ambient J j hf hg p s
  have hcp : Continuous (fun p : ℝ × X => g' (traceFlow J j p.1 p.2)) :=
    g'.continuous.comp (continuous_traceFlow J j)
  have hL (i : Fin 6) :
      HasDerivAt (fun s => torusSpherePullback (shiftedAcousticTangentialPhase j s)
        (shiftedAcousticTangentialRotation J j s) (shiftedAcousticArrayToL2 g i))
        (shiftedAcousticArrayToL2 g' i) 0 := by
    let ev : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let F (s : ℝ) := (ev.compLeftContinuous ℝ X g).comp (traceFlow J j s)
    let F' (s : ℝ) := (ev.compLeftContinuous ℝ X g').comp (traceFlow J j s)
    have hc' : Continuous (fun p : ℝ × X => F' p.1 p.2) :=
      (continuous_apply i).comp hcp
    have hpoint' (t : ℝ) (x : X) : HasDerivAt (fun s => F s x) (F' t x) t :=
      ev.hasFDerivAt.comp_hasDerivAt t (hpoint t x)
    have hdt := hasDerivAt_continuousMap_of_joint_deriv hc' hpoint' 0
    have hzero : F' 0 = ev.compLeftContinuous ℝ X g' := by
      simp only [F', traceFlow_zero, ContinuousMap.comp_id]
    rw [hzero] at hdt
    have h := (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).hasFDerivAt.comp_hasDerivAt 0 hdt
    simpa only [F, ev, Function.comp_def,
      shiftedAcousticArrayToL2_component, traceFlow, ← torusSpherePullback_toLp] using h
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => Lp ℝ 2 outerTransverseMeasure)
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr hL)

/-- A smooth ambient extension in the two lifted phase coordinates and the
sphere's ambient space supplies every strong Galerkin word on the genuine
six-component initial trace. -/
theorem exists_shiftedAcousticTrace_words_of_smooth
    (J : ℝ) (g : C(X, Fin 6 → ℝ)) (f : ((ℝ × ℝ) × Space) → Fin 6 → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y)) :
    ∃ d : List Letter → C(X, Fin 6 → ℝ), d [] = g ∧ ∀ w,
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (shiftedAcousticArrayToL2 (d w)) := by
  classical
  have h (w : List Letter) :
      ∃ v : C(X, Fin 6 → ℝ), ∃ F : TraceAmbient → Fin 6 → ℝ, ContDiff ℝ ∞ F ∧
        (∀ p : TraceCover, v (traceCoverMap p) = F (traceCoverAmbient p)) ∧
        HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (shiftedAcousticArrayToL2 v) := by
    induction w with
    | nil =>
      exact ⟨g, f, hf, fun p => hg p.1 p.2, rfl⟩
    | cons j w ih =>
      obtain ⟨v, F, hF, hv, hw⟩ := ih
      obtain ⟨v', hv', hwd⟩ := exists_shiftedAcousticTrace_derivative J j hF hv
      exact ⟨v', _, contDiff_traceAmbientDerivative J j hF, hv',
        shiftedAcousticArrayToL2 v, hw, hwd⟩
  let d (w : List Letter) : C(X, Fin 6 → ℝ) := (h w).choose
  have hd (w : List Letter) :
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (shiftedAcousticArrayToL2 (d w)) :=
    (h w).choose_spec.choose_spec.2.2
  exact ⟨d, shiftedAcousticArrayToL2_injective (hd []).symm, hd⟩

/-- A periodic smooth formula on the real phase cover descends to the
actual continuous section, with its values preserved on the unit sphere. -/
theorem exists_shiftedAcousticTrace_of_periodic
    (f : ((ℝ × ℝ) × Space) → Fin 6 → ℝ) (hf : Continuous f)
    (h₁ : ∀ (s : ℝ) (y : UnitSphere), Function.Periodic (fun t => f ((t, s), y)) 1)
    (h₂ : ∀ (s : ℝ) (y : UnitSphere), Function.Periodic (fun t => f ((s, t), y)) 1) :
    ∃ g : C(X, Fin 6 → ℝ), ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y) := by
  classical
  have hQ := isOpenQuotientMap_traceCoverMap
  have hFibre {p q : TraceCover} (h : traceCoverMap p = traceCoverMap q) :
      f (traceCoverAmbient p) = f (traceCoverAmbient q) := by
    rcases p with ⟨⟨s, t⟩, y⟩
    rcases q with ⟨⟨s', t'⟩, y'⟩
    have hy : y = y' := congrArg Prod.snd h
    subst y'
    have hs : (s : UnitAddCircle) = s' := congrArg (fun x : X => x.1.1) h
    have ht : (t : UnitAddCircle) = t' := congrArg (fun x : X => x.1.2) h
    have hL : f ((s, t), y) = f ((s', t), y) := by
      simpa only [Function.Periodic.lift_coe] using congrArg (h₁ t y).lift hs
    have hR : f ((s', t), y) = f ((s', t'), y) := by
      simpa only [Function.Periodic.lift_coe] using congrArg (h₂ s' y).lift ht
    exact hL.trans hR
  let g (x : X) := f (traceCoverAmbient ((hQ.surjective x).choose))
  have hg (p : TraceCover) : g (traceCoverMap p) = f (traceCoverAmbient p) :=
    hFibre (hQ.surjective (traceCoverMap p)).choose_spec
  have hG : Continuous g := hQ.continuous_comp_iff.mp
    (by simpa only [Function.comp_def, hg] using hf.comp continuous_traceCoverAmbient)
  exact ⟨⟨g, hG⟩, fun θ y => hg (θ, y)⟩

/-- The smooth trace and its finite strong word derivatives imply spectral
convergence in the actual continuous lift. The only embedding input is the
uniform norm bound on the already retained trial spaces. -/
theorem tendsto_shiftedAcousticArrayLift_trace_of_smooth {J : ℝ} {m : ℕ} {C : ℝ}
    (hEmbed : ∀ N (z : shiftedAcousticTrial N),
      ‖shiftedAcousticTrialArrayLift N z‖ ≤ C * shiftedProjectedWordNorm J m z)
    (g : C(X, Fin 6 → ℝ)) (f : ((ℝ × ℝ) × Space) → Fin 6 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y)) :
    Tendsto (fun N : ℕ => shiftedAcousticTrialArrayLift N
      ((shiftedAcousticTrial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g)))
      atTop (𝓝 g) := by
  obtain ⟨d, _, hd⟩ := exists_shiftedAcousticTrace_words_of_smooth J g f hf hg
  exact tendsto_shiftedAcousticArrayLift_trace hEmbed g (fun w => shiftedAcousticArrayToL2 (d w))
    (fun w _ => hd w)

/-- A strict margin for the initial mass matrix and nonzero secant denominators
persist for the initial projected state at every sufficiently large cutoff.
The background carries its own sphere direction, which may agree with the
sphere position just on a chart patch. The admissible points have a common
compact range. -/
theorem exists_finiteAcousticInitialMargin_of_smooth_trace
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {J : ℝ} {m : ℕ} {C : ℝ}
    (hEmbed : ∀ N (z : shiftedAcousticTrial N),
      ‖shiftedAcousticTrialArrayLift N z‖ ≤ C * shiftedProjectedWordNorm J m z)
    (B : ℝ → C(X, FiniteAcousticBackground)) (a : ℝ)
    (g : C(X, Fin 6 → ℝ)) (f : ((ℝ × ℝ) × Space) → Fin 6 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y))
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ (x : X) (z : Fin 6 → ℝ), let p : FiniteAcousticPoint := (B a x, g x)
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    let v₀ := shiftedAcousticArrayToL2 g
    ∃ N₀ : ℕ, ∃ K : Set FiniteAcousticPoint, IsCompact K ∧
      K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      (∀ N ≥ N₀, ∀ x, finiteAcousticTrialPoint N B
        (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) x ∈ K) ∧
      (∀ p ∈ K, ∀ z : Fin 6 → ℝ, (c / 2) * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) ∧
      ∀ N ≥ N₀, (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) ∈
        finiteAcousticPositiveTube N mode hε α ℓ δ γ B := by
  intro v₀
  obtain ⟨N₀, K, hK, hKD, hKi, hKM⟩ :=
    exists_finiteAcousticInitialPointMargin_of_tendsto mode hε α ℓ δ γ B a v₀ g
      (tendsto_shiftedAcousticArrayLift_trace_of_smooth hEmbed g f hf hg) hD hc hM
  refine ⟨N₀, K, hK, hKD, hKi, hKM, fun N hN => ?_⟩
  have hp : (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) ∈
      finiteAcousticTrialDomain N mode ε α ℓ γ B := by
    unfold finiteAcousticTrialDomain
    exact fun x => hKD (hKi N hN x)
  exact mem_finiteAcousticPositiveTube_of_pointwise N mode hε α ℓ δ γ hp (half_pos hc)
    (fun x => hKM _ (hKi N hN x))

private theorem shiftedAcousticTraceWord_append {J : ℝ} {u : H}
    {d : List Letter → H} (hd : ∀ w, HasShiftedAcousticTangentialWord J w u (d w))
    (w p : List Letter) :
    HasShiftedAcousticTangentialWord J p (d w) (d (p ++ w)) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨v, hv, hv'⟩ := hd ((i :: p) ++ w)
    have he : v = d (p ++ w) := hv.unique (hd (p ++ w))
    rw [he] at hv'
    exact ⟨d (p ++ w), ih, hv'⟩

/-- At every finite tangential word, the lifted differentiated projections
converge uniformly to the continuous representative of the corresponding
strong derivative of the smooth trace. -/
theorem exists_tendsto_shiftedAcousticArrayLift_trace_words_of_smooth
    {J : ℝ} {m : ℕ} {C : ℝ}
    (hEmbed : ∀ N (z : shiftedAcousticTrial N),
      ‖shiftedAcousticTrialArrayLift N z‖ ≤ C * shiftedProjectedWordNorm J m z)
    (g : C(X, Fin 6 → ℝ)) (f : ((ℝ × ℝ) × Space) → Fin 6 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y)) :
    ∃ d : List Letter → C(X, Fin 6 → ℝ), d [] = g ∧ ∀ w,
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (shiftedAcousticArrayToL2 (d w)) ∧
      Tendsto (fun N : ℕ => shiftedAcousticTrialArrayLift N
        (graphTangentialWord (D N J) w
          ((shiftedAcousticTrial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g))))
        atTop (𝓝 (d w)) := by
  obtain ⟨d, h₀, hd⟩ := exists_shiftedAcousticTrace_words_of_smooth J g f hf hg
  refine ⟨d, h₀, fun w => ⟨hd w, ?_⟩⟩
  have hproj (N : ℕ) :
      graphTangentialWord (D N J) w
          ((shiftedAcousticTrial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g)) =
        (shiftedAcousticTrial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 (d w)) := by
    apply Subtype.ext
    exact graphTangentialWord_shiftedAcoustic_initialTrace N (hd w)
  simpa only [hproj] using tendsto_shiftedAcousticArrayLift_trace hEmbed (d w)
    (fun p => shiftedAcousticArrayToL2 (d (p ++ w)))
    (fun p _ => shiftedAcousticTraceWord_append hd w p)

end NLW
