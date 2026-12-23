module

public import NLW.Acoustic.FiniteFlowCharts

import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteFlowCharts
import Mathlib.Tactic.Ring

/-! # Tangential words of coefficients of finite regularity

Lemma 6.5 and Theorem 3(i), continuation across the light cone. The coefficients of the linearized
system are functions of the radius, the two angles and the direction, of class `C^k` and periodic in
the angles. Their derivatives along the two translations and the three rotations, of total order at
most `k`, are continuous sections over the torus and the sphere depending continuously on the
radius.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "L" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow

local instance outwardFoliationWordsCompactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A pointwise derivative which is a continuous path of sections is a
derivative in the uniform norm. -/
theorem hasDerivAt_section_of_pointwise {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [CompleteSpace W] {F F' : ℝ → C(K, W)} (hc : Continuous F')
    (hd : ∀ t x, HasDerivAt (fun s ↦ F s x) (F' t x) t) (t : ℝ) : HasDerivAt F (F' t) t := by
  have he (s : ℝ) : F s = F t + ∫ r in t..s, F' r := by
    apply ContinuousMap.ext
    intro x
    have h := (ContinuousMap.evalCLM ℝ x : C(K, W) →L[ℝ] W).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) t s)
    have h' : ∫ r in t..s, F' r x = F s x - F t x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r x)
        (((ContinuousMap.evalCLM ℝ x : C(K, W) →L[ℝ] W).continuous.comp
          hc).intervalIntegrable _ _)
    change F s x = F t x + (ContinuousMap.evalCLM ℝ x : C(K, W) →L[ℝ] W) (∫ r in t..s, F' r)
    rw [← h]
    change F s x = F t x + ∫ r in t..s, F' r x
    rw [h', add_sub_cancel]
  exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (F t)).congr_of_eventuallyEq (Eventually.of_forall he)

private def outwardFoliationWord (J : ℝ) (F : ℝ × E → W) : List L → ℝ × E → W
  | [] => F
  | j :: w => fun q ↦ fderiv ℝ (outwardFoliationWord J F w) q (0, flowVelocity J q.2 j)

private theorem contDiff_flowVelocity (J : ℝ) (j : L) {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : E ↦ flowVelocity J p j) := by
  cases j with
  | inl i => exact contDiff_const
  | inr i =>
    have hx (l : Fin 3) : ContDiff ℝ n (fun p : E ↦ p.2 l) := (spaceCoord l).contDiff
    have h₁ : ContDiff ℝ n (fun p : E ↦ p.2 i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
        p.2 (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i) :=
      ((hx i).smul contDiff_const).sub ((hx (i + 1)).smul contDiff_const)
    exact contDiff_const.prodMk (h₁.const_smul J⁻¹)

private theorem contDiff_outwardFoliationWord (J : ℝ) {F : ℝ × E → W} {k : ℕ}
    (hF : ContDiff ℝ k F) (w : List L) {n : ℕ} (hw : w.length + n ≤ k) :
    ContDiff ℝ n (outwardFoliationWord J F w) := by
  induction w generalizing n with
  | nil => exact hF.of_le (by exact_mod_cast (by simpa using hw))
  | cons j w ih =>
    have h := ih (n := n + 1) (by simp only [List.length_cons] at hw; omega)
    exact (h.fderiv_right (by exact_mod_cast le_rfl)).clm_apply
      (contDiff_const.prodMk ((contDiff_flowVelocity J j).comp contDiff_snd))

private theorem hasDerivAt_outwardFoliationFlow (J : ℝ) (j : L) (p : E) (r : ℝ) :
    HasDerivAt (fun s ↦ traceAmbientFlow J j s p)
      (flowVelocity J (traceAmbientFlow J j r p) j) r := by
  have h : HasDerivAt (fun s ↦ traceAmbientFlow J j s (traceAmbientFlow J j r p))
      (flowVelocity J (traceAmbientFlow J j r p) j) (r - r) := by
    rw [sub_self]
    exact hasDerivAt_ambientFlow J _ j
  have h' := HasDerivAt.comp_sub_const r r h
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change traceAmbientFlow J j s p = traceAmbientFlow J j (s - r) (traceAmbientFlow J j r p)
  rw [← traceAmbientFlow_add, show r + (s - r) = s by ring]

private theorem isOpenQuotientMap_outwardFoliationCover :
    IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) traceCoverMap) :=
  IsOpenQuotientMap.id.prodMap isOpenQuotientMap_traceCoverMap

private theorem outwardFoliation_word_orbit {J : ℝ} {j : L} {F : ℝ × E → W}
    (hF : Differentiable ℝ F) {g : ℝ × X → W}
    (hg : ∀ t p, g (t, traceCoverMap p) = F (t, traceCoverAmbient p)) (t r : ℝ)
    (p : TraceCover) :
    HasDerivAt (fun s ↦ g (t, flow J j s (traceCoverMap p)))
      (fderiv ℝ F (t, traceAmbientFlow J j r (traceCoverAmbient p))
        (0, flowVelocity J (traceAmbientFlow J j r (traceCoverAmbient p)) j)) r := by
  have he (s : ℝ) : g (t, flow J j s (traceCoverMap p)) =
      F (t, traceAmbientFlow J j s (traceCoverAmbient p)) := by
    change g (t, traceFlow J j s (traceCoverMap p)) = _
    rw [← traceCoverMap_flow, hg, traceCoverAmbient_flow]
  simp only [he]
  exact (hF _).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r t).prodMk (hasDerivAt_outwardFoliationFlow J j _ r))

private theorem exists_outwardFoliation_section {J : ℝ} {F : ℝ × E → W} {k : ℕ}
    (hF : ContDiff ℝ k F)
    (h₁ : ∀ t s (y : UnitSphere), Function.Periodic (fun r ↦ F (t, ((r, s), (y : Space)))) 1)
    (h₂ : ∀ t s (y : UnitSphere), Function.Periodic (fun r ↦ F (t, ((s, r), (y : Space)))) 1)
    (w : List L) (hw : w.length ≤ k) :
    ∃ g : C(ℝ × X, W), ∀ t p, g (t, traceCoverMap p) =
      outwardFoliationWord J F w (t, traceCoverAmbient p) := by
  have hQ := isOpenQuotientMap_outwardFoliationCover
  have descend (G : ℝ × E → W) (hG : Continuous G) (g : ℝ × X → W)
      (hg : ∀ t p, g (t, traceCoverMap p) = G (t, traceCoverAmbient p)) : Continuous g := by
    refine hQ.continuous_comp_iff.mp ?_
    have : g ∘ Prod.map (id : ℝ → ℝ) traceCoverMap =
        fun q : ℝ × TraceCover ↦ G (q.1, traceCoverAmbient q.2) := funext fun q ↦ hg q.1 q.2
    rw [this]
    exact hG.comp (continuous_fst.prodMk (continuous_traceCoverAmbient.comp continuous_snd))
  induction w with
  | nil =>
    have hFibre (t : ℝ) {p q : TraceCover} (h : traceCoverMap p = traceCoverMap q) :
        F (t, traceCoverAmbient p) = F (t, traceCoverAmbient q) := by
      rcases p with ⟨⟨s, r⟩, y⟩
      rcases q with ⟨⟨s', r'⟩, y'⟩
      have hy : y = y' := congrArg Prod.snd h
      subst y'
      have hs : (s : UnitAddCircle) = s' := congrArg (fun x : X ↦ x.1.1) h
      have hr : (r : UnitAddCircle) = r' := congrArg (fun x : X ↦ x.1.2) h
      have hl : F (t, ((s, r), (y : Space))) = F (t, ((s', r), (y : Space))) := by
        simpa only [Function.Periodic.lift_coe] using congrArg (h₁ t r y).lift hs
      have hr' : F (t, ((s', r), (y : Space))) = F (t, ((s', r'), (y : Space))) := by
        simpa only [Function.Periodic.lift_coe] using congrArg (h₂ t s' y).lift hr
      exact hl.trans hr'
    let g (q : ℝ × X) := F (q.1, traceCoverAmbient
      ((isOpenQuotientMap_traceCoverMap.surjective q.2).choose))
    have hg (t : ℝ) (p : TraceCover) : g (t, traceCoverMap p) = F (t, traceCoverAmbient p) :=
      hFibre t (isOpenQuotientMap_traceCoverMap.surjective (traceCoverMap p)).choose_spec
    exact ⟨⟨g, descend F hF.continuous g hg⟩, hg⟩
  | cons j w ih =>
    obtain ⟨g, hg⟩ := ih (by simp only [List.length_cons] at hw; omega)
    have hd : Differentiable ℝ (outwardFoliationWord J F w) :=
      (contDiff_outwardFoliationWord J hF w (n := 1)
        (by simpa only [List.length_cons] using hw)).differentiable (by simp)
    have hG : Continuous (outwardFoliationWord J F (j :: w)) :=
      (contDiff_outwardFoliationWord J hF (j :: w) (n := 0) (by simpa using hw)).continuous
    let g' (q : ℝ × X) := deriv (fun s ↦ g (q.1, flow J j s q.2)) 0
    have hg' (t : ℝ) (p : TraceCover) : g' (t, traceCoverMap p) =
        outwardFoliationWord J F (j :: w) (t, traceCoverAmbient p) := by
      have h := (outwardFoliation_word_orbit (J := J) (j := j) hd hg t 0 p).deriv
      rw [traceAmbientFlow_zero] at h
      exact h
    exact ⟨⟨g', descend _ hG g' hg'⟩, hg'⟩

/-- Section 6.5, Theorem 3(i): a field of class `C^k` of the radius, the angles and the direction,
periodic in the angles, has continuous tangential words through order `k`. They are derivatives
along the five flows, their ambient lifts keep the remaining regularity jointly in all variables,
and, when `k ≥ 1`, the field itself has a continuous radial derivative in the uniform norm. -/
theorem exists_outwardFoliation_words [CompleteSpace W] (J : ℝ) {F : ℝ × E → W} {k : ℕ}
    (hF : ContDiff ℝ k F)
    (h₁ : ∀ t s (y : UnitSphere), Function.Periodic (fun r ↦ F (t, ((r, s), (y : Space)))) 1)
    (h₂ : ∀ t s (y : UnitSphere), Function.Periodic (fun r ↦ F (t, ((s, r), (y : Space)))) 1) :
    ∃ P : List L → ℝ → C(X, W),
      (∀ t (θ : ℝ × ℝ) (y : UnitSphere),
        P [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, (y : Space)))) ∧
      (∀ w, w.length ≤ k → Continuous (P w)) ∧
      (∀ t w, w.length < k → ∀ j r x, HasDerivAt (fun s ↦ P w t (flow J j s x))
        (P (j :: w) t (flow J j r x)) r) ∧
      (∀ t w, w.length < k → ∀ j,
        HasDerivAt (fun r ↦ (P w t).comp (flow J j r)) (P (j :: w) t) 0) ∧
      (∀ w n, w.length + n ≤ k → ContDiffOn ℝ n (fun q : ℝ × E ↦
        P w q.1 (((q.2.1.1 : UnitAddCircle), (q.2.1.2 : UnitAddCircle)),
          finiteAcousticDirection q.2.2)) {q | q.2.2 ≠ 0}) ∧
      (1 ≤ k → ∃ P' : ℝ → C(X, W), Continuous P' ∧ ∀ t, HasDerivAt (P []) (P' t) t) := by
  classical
  have hex (w : List L) : ∃ g : C(ℝ × X, W), w.length ≤ k → ∀ t p, g (t, traceCoverMap p) =
      outwardFoliationWord J F w (t, traceCoverAmbient p) := by
    by_cases hw : w.length ≤ k
    · obtain ⟨g, hg⟩ := exists_outwardFoliation_section (J := J) hF h₁ h₂ w hw
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose g hg using hex
  let P (w : List L) (t : ℝ) : C(X, W) := (g w).curry t
  have hval (w : List L) (hw : w.length ≤ k) (t : ℝ) (p : TraceCover) :
      P w t (traceCoverMap p) = outwardFoliationWord J F w (t, traceCoverAmbient p) := hg w hw t p
  have hdiff (w : List L) (hw : w.length < k) : Differentiable ℝ (outwardFoliationWord J F w) :=
    (contDiff_outwardFoliationWord J hF w (n := 1) hw).differentiable (by simp)
  have hflow (t : ℝ) (w : List L) (hw : w.length < k) (j : L) (r : ℝ) (x : X) :
      HasDerivAt (fun s ↦ P w t (flow J j s x)) (P (j :: w) t (flow J j r x)) r := by
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have h := outwardFoliation_word_orbit (J := J) (j := j) (hdiff w hw) (hg w hw.le) t r p
    have he : P (j :: w) t (flow J j r (traceCoverMap p)) =
        fderiv ℝ (outwardFoliationWord J F w)
          (t, traceAmbientFlow J j r (traceCoverAmbient p))
            (0, flowVelocity J (traceAmbientFlow J j r (traceCoverAmbient p)) j) := by
      change P (j :: w) t (traceFlow J j r (traceCoverMap p)) = _
      rw [← traceCoverMap_flow, hval _ (by simpa using hw), traceCoverAmbient_flow]
      rfl
    rw [he]
    exact h
  refine ⟨P, fun t θ y ↦ hval [] (Nat.zero_le _) t (θ, y),
    fun w _ ↦ (g w).curry.continuous, hflow, fun t w hw j ↦ ?_, fun w n hw ↦ ?_, fun hk ↦ ?_⟩
  · have hc : Continuous (fun p : ℝ × X ↦ (P (j :: w) t).comp (flow J j p.1) p.2) :=
      (P (j :: w) t).continuous.comp (continuous_finiteAcousticTangentialFlow J j)
    have h := hasDerivAt_section_of_pointwise
      (F := fun r ↦ (P w t).comp (flow J j r))
      (F' := fun r ↦ (P (j :: w) t).comp (flow J j r))
      (ContinuousMap.continuous_of_continuous_uncurry _ hc)
      (fun r x ↦ hflow t w hw j r x) 0
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using h
  · have hdir : ContDiffOn ℝ n (fun q : ℝ × E ↦ ((q.1, (q.2.1, ‖q.2.2‖⁻¹ • q.2.2)) : ℝ × E))
        {q | q.2.2 ≠ 0} := by
      intro q hq
      have hy : ContDiffAt ℝ n (fun q : ℝ × E ↦ q.2.2) q := contDiff_snd.snd.contDiffAt
      exact (contDiffAt_fst.prodMk (contDiff_snd.fst.contDiffAt.prodMk
        (((hy.norm ℝ hq).inv (norm_ne_zero_iff.mpr hq)).smul hy))).contDiffWithinAt
    refine ((contDiff_outwardFoliationWord J hF w hw).comp_contDiffOn hdir).congr
      fun q hq ↦ ?_
    have h := hval w (by omega) q.1 (q.2.1, finiteAcousticDirection q.2.2)
    refine h.trans ?_
    change outwardFoliationWord J F w (q.1, (q.2.1, (finiteAcousticDirection q.2.2 : Space))) = _
    rw [finiteAcousticDirection_coe hq]
    rfl
  · have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hk)
    let F' (q : ℝ × E) := fderiv ℝ F q (1, 0)
    have hF' : Continuous F' := (hF1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hF0 : ContDiff ℝ (0 : ℕ) F' := contDiff_zero.mpr hF'
    have hline (q : ℝ × E) : HasDerivAt (fun r ↦ F (r, q.2)) (F' q) q.1 :=
      ((hF1.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    have hper {p p' : E} (h : ∀ r, F (r, p) = F (r, p')) (t : ℝ) : F' (t, p) = F' (t, p') :=
      (hline (t, p)).unique ((funext h : (fun r ↦ F (r, p)) = _) ▸ hline (t, p'))
    obtain ⟨g', hg'⟩ := exists_outwardFoliation_section (J := J) hF0
      (fun t s y r ↦ hper (fun q ↦ h₁ q s y r) t) (fun t s y r ↦ hper (fun q ↦ h₂ q s y r) t)
      [] le_rfl
    refine ⟨fun t ↦ g'.curry t, g'.curry.continuous, fun t ↦ ?_⟩
    refine hasDerivAt_section_of_pointwise (F := P []) (F' := fun t ↦ g'.curry t)
      g'.curry.continuous (fun r x ↦ ?_) t
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have hP (r : ℝ) : P [] r (traceCoverMap p) = F (r, traceCoverAmbient p) :=
      hval [] (Nat.zero_le _) r p
    simp only [hP]
    exact (hg' r p).symm ▸ hline (r, traceCoverAmbient p)

end NLW
