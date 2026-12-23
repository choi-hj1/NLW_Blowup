module

public import NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.OuterExactField
import NLW.Acoustic.OuterExactRetract
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearTrace

/-! # Paths of sections from functions on the lifted section

Section 6.2. A periodic function on the lifted section with one continuous derivative at the points
of a closed slab over the unit sphere defines a path of continuous sections on the torus times the
sphere. The path is differentiable in the supremum norm in the evolution parameter, one-sided at the
ends, and along the five tangential flows. The function need not be regular away from the slab.

The results summarized here hold under the hypotheses of `exists_outerExact_section`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => (ℝ × ℝ) × UnitSphere
local notation "flow" => finiteAcousticTangentialFlow

local instance instCompactSpaceUnitSphereOuterExactSection : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A continuous function of the time, the real angles and the direction which is periodic in
the angles is a path of sections. -/
private theorem exists_path_of_cover {E : Type*} [TopologicalSpace E] {f : ℝ × Cover → E}
    (hf : Continuous f)
    (h₁ : ∀ (t s : ℝ) (y : UnitSphere), Function.Periodic (fun r ↦ f (t, ((r, s), y))) 1)
    (h₂ : ∀ (t r : ℝ) (y : UnitSphere), Function.Periodic (fun s ↦ f (t, ((r, s), y))) 1) :
    ∃ B : ℝ → C(X, E), Continuous B ∧ ∀ (t : ℝ) (c : Cover), B t (traceCoverMap c) = f (t, c) := by
  have hF (p q : ℝ × Cover) (h : timeCoverMap p = timeCoverMap q) : f p = f q := by
    rcases p with ⟨t, ⟨r, s⟩, y⟩
    rcases q with ⟨t', ⟨r', s'⟩, y'⟩
    have ht : t = t' := congrArg (fun z : ℝ × X ↦ z.1) h
    have hy : y = y' := congrArg (fun z : ℝ × X ↦ z.2.2) h
    subst t'
    subst y'
    have hr : (r : UnitAddCircle) = r' := congrArg (fun z : ℝ × X ↦ z.2.1.1) h
    have hs : (s : UnitAddCircle) = s' := congrArg (fun z : ℝ × X ↦ z.2.1.2) h
    have hl : f (t, ((r, s), y)) = f (t, ((r', s), y)) := by
      simpa only [Function.Periodic.lift_coe] using congrArg (h₁ t s y).lift hr
    have hr' : f (t, ((r', s), y)) = f (t, ((r', s'), y)) := by
      simpa only [Function.Periodic.lift_coe] using congrArg (h₂ t r' y).lift hs
    exact hl.trans hr'
  let p (q : ℝ × X) := (isOpenQuotientMap_timeCoverMap.surjective q).choose
  let G (q : ℝ × X) := f (p q)
  have hG (q : ℝ × Cover) : G (timeCoverMap q) = f q :=
    hF _ q (isOpenQuotientMap_timeCoverMap.surjective (timeCoverMap q)).choose_spec
  have hGc : Continuous G := by
    apply isOpenQuotientMap_timeCoverMap.continuous_comp_iff.mp
    exact hf.congr fun q ↦ (hG q).symm
  exact ⟨fun t ↦ ⟨fun x ↦ G (t, x), hGc.comp (continuous_const.prodMk continuous_id)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ hGc, fun t c ↦ hG (t, c)⟩

/-- The derivative of a path of sections in the supremum norm on a closed interval, from the
pointwise derivatives. -/
private theorem hasDerivWithinAt_path {a b : ℝ} {B V : ℝ → C(X, Vec)} (hV : Continuous V)
    (hB : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r ↦ B r x) (V t x) (Icc a b) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt B (V t) (Icc a b) t := by
  have he : ∀ t ∈ Icc a b, B t = B a + ∫ r in a..t, V r := by
    intro t ht
    ext x : 1
    let e : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (f := fun r ↦ B r x) (f' := fun r ↦ V r x)
      (fun r hr ↦ ((hB r (hsub hr) x).continuousWithinAt).mono hsub)
      (fun r hr ↦ (hB r (hsub (Ioo_subset_Icc_self hr)) x).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2)))
      ((e.continuous.comp hV).intervalIntegrable a t)
    change B t x = B a x + e (∫ r in a..t, V r)
    rw [← e.intervalIntegral_comp_comm (hV.intervalIntegrable _ _)]
    change B t x = B a x + ∫ r in a..t, V r x
    rw [hx, add_sub_cancel]
  intro t ht
  have hd := ((intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable a t)
    hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).const_add (B a))
  exact hd.hasDerivWithinAt.congr he (he t ht)

/-- The velocity of the tangential flow with a given letter, in the lifted variables. -/
private noncomputable def outerExactFlowVector (J : ℝ) (j : Letter) (e : Angles × Space) :
    Angles × Space :=
  fderiv ℝ (Function.uncurry (traceAmbientFlow J j)) (0, e) (1, 0)

private theorem continuous_outerExactFlowVector (J : ℝ) (j : Letter) :
    Continuous (outerExactFlowVector J j) :=
  (((contDiff_traceAmbientFlow J j).continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

private theorem hasDerivAt_outerExactFlow (J : ℝ) (j : Letter) (e : Angles × Space) :
    HasDerivAt (fun r ↦ traceAmbientFlow J j r e) (outerExactFlowVector J j e) 0 :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry (traceAmbientFlow J j))
    (f := fun s : ℝ ↦ (s, e)) 0
    (((contDiff_traceAmbientFlow J j).differentiable (by simp) (0, e)).hasFDerivAt)
    (HasDerivAt.prodMk (hasDerivAt_id 0) (hasDerivAt_const 0 e))

private theorem outerExactFlowVector_periodic (J : ℝ) (j : Letter) (θ v : Angles) (y : Space) :
    outerExactFlowVector J j (θ + v, y) = outerExactFlowVector J j (θ, y) := by
  have h := hasDerivAt_outerExactFlow J j (θ, y)
  have h' : HasDerivAt (fun r ↦ traceAmbientFlow J j r (θ + v, y))
      (outerExactFlowVector J j (θ, y)) 0 := by
    have he : (fun r ↦ traceAmbientFlow J j r (θ + v, y)) =
        fun r ↦ traceAmbientFlow J j r (θ, y) + (v, 0) := by
      funext r
      simp only [traceAmbientFlow, Prod.mk_add_mk, add_zero]
      congr 1
      abel
    rw [he]
    exact h.add_const _
  exact (hasDerivAt_outerExactFlow J j (θ + v, y)).unique h'

/-- Section 6.2: a periodic function on the lifted section which has one continuous derivative at
the points of the closed slab `[a, b]` over the unit sphere defines a path of sections with
derivatives in the supremum norm, in the evolution parameter and along the tangential flows. -/
theorem exists_outerExact_section {a b : ℝ} (hab : a ≤ b) (J : ℝ) {F : Phys → Vec}
    (hFp : AcousticPhysicalPeriodic F)
    (hF : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ContDiffAt ℝ 1 F (t, θ, (y : Space))) :
    ∃ (S St : ℝ → C(X, Vec)) (Sx : Letter → ℝ → C(X, Vec)),
      Continuous S ∧ Continuous St ∧ (∀ j, Continuous (Sx j)) ∧
      (∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
        S t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, θ, (y : Space))) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt S (St t) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, ∀ (j : Letter) (s : ℝ),
        HasDerivAt (fun r ↦ (S t).comp (flow J j r)) ((Sx j t).comp (flow J j s)) s := by
  let c (t : ℝ) : ℝ := max a (min b t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcm (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hce {t : ℝ} (ht : t ∈ Icc a b) : c t = t := by
    simp only [c, min_eq_right ht.2, max_eq_right ht.1]
  let ι (q : ℝ × Cover) : Phys := (c q.1, q.2.1, (q.2.2 : Space))
  have hι : Continuous ι := (hc.comp continuous_fst).prodMk ((continuous_snd.fst).prodMk
    (continuous_subtypeVal.comp continuous_snd.snd))
  have hdF : AcousticPhysicalPeriodic (fderiv ℝ F) := hFp.fderiv
  have hFc : Continuous (fun q ↦ F (ι q)) := continuous_iff_continuousAt.mpr fun q ↦
    ContinuousAt.comp (x := q) (f := ι) (g := F) (hF _ (hcm q.1) q.2.1 q.2.2).continuousAt
      hι.continuousAt
  have hDc : Continuous (fun q ↦ fderiv ℝ F (ι q)) := continuous_iff_continuousAt.mpr fun q ↦
    ContinuousAt.comp (x := q) (f := ι) (g := fderiv ℝ F)
      ((hF _ (hcm q.1) q.2.1 q.2.2).fderiv_right (m := 0) (by norm_num)).continuousAt
      hι.continuousAt
  obtain ⟨S, hSc, hS⟩ := exists_path_of_cover hFc
    (fun t s y ↦ acousticPhysicalPeriodic_firstAngle hFp (c t) s y)
    (fun t r y ↦ acousticPhysicalPeriodic_secondAngle hFp (c t) r y)
  obtain ⟨St, hStc, hSt⟩ := exists_path_of_cover (hDc.clm_apply
    (continuous_const (y := ((1, (0, 0), 0) : Phys))))
    (fun t s y ↦ (acousticPhysicalPeriodic_firstAngle hdF (c t) s y).comp
      (fun T ↦ T ((1, (0, 0), 0) : Phys)))
    (fun t r y ↦ (acousticPhysicalPeriodic_secondAngle hdF (c t) r y).comp
      (fun T ↦ T ((1, (0, 0), 0) : Phys)))
  let W (j : Letter) (q : ℝ × Cover) : Phys :=
    (0, outerExactFlowVector J j (q.2.1, (q.2.2 : Space)))
  have hWc (j : Letter) : Continuous (W j) := continuous_const.prodMk
    ((continuous_outerExactFlowVector J j).comp ((continuous_snd.fst).prodMk
      (continuous_subtypeVal.comp continuous_snd.snd)))
  have hx (j : Letter) := exists_path_of_cover (f := fun q ↦ fderiv ℝ F (ι q) (W j q))
    (hDc.clm_apply (hWc j))
    (fun t s y r ↦ by
      have h₁ := acousticPhysicalPeriodic_firstAngle hdF (c t) s y r
      have h₂ := outerExactFlowVector_periodic J j (r, s) (1, 0) (y : Space)
      simp only [Prod.mk_add_mk, add_zero] at h₂
      simp only [ι, W, h₂]
      exact congrArg (fun T : Phys →L[ℝ] Vec ↦ T (0, outerExactFlowVector J j ((r, s), (y : Space)))) h₁)
    (fun t r y s ↦ by
      have h₁ := acousticPhysicalPeriodic_secondAngle hdF (c t) r y s
      have h₂ := outerExactFlowVector_periodic J j (r, s) (0, 1) (y : Space)
      simp only [Prod.mk_add_mk, add_zero] at h₂
      simp only [ι, W, h₂]
      exact congrArg (fun T : Phys →L[ℝ] Vec ↦ T (0, outerExactFlowVector J j ((r, s), (y : Space)))) h₁)
  choose Sx hSxc hSx using hx
  have hval {t : ℝ} (ht : t ∈ Icc a b) (p : Cover) :
      S t (traceCoverMap p) = F (t, p.1, (p.2 : Space)) := by
    rw [hS t p]
    simp only [ι, hce ht]
  refine ⟨S, St, Sx, hSc, hStc, hSxc, fun t ht θ y ↦ hval ht (θ, y),
    hasDerivWithinAt_path hStc fun t ht x ↦ ?_, fun t ht j s ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have hd := ((hF t ht p.1 p.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (p.1, (p.2 : Space))))
    have he : St t (traceCoverMap p) = fderiv ℝ F (t, p.1, (p.2 : Space)) (1, 0) := by
      rw [hSt t p]
      simp only [ι, hce ht]
      rfl
    rw [he]
    exact hd.hasDerivWithinAt.congr (fun r hr ↦ hval hr p) (hval ht p)
  · refine outerExact_hasDerivAt_comp_tangentialFlow (fun r x ↦ ?_) s
    refine outerExact_hasDerivAt_flow (f := S t) (fun x ↦ ?_) r x
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have h₀ : traceAmbientFlow J j 0 (traceCoverAmbient p) = traceCoverAmbient p :=
      traceAmbientFlow_zero J j _
    have hFd : HasFDerivAt F (fderiv ℝ F (t, traceCoverAmbient p))
        (t, traceAmbientFlow J j 0 (traceCoverAmbient p)) := by
      rw [h₀]
      exact ((hF t ht p.1 p.2).differentiableAt (by simp)).hasFDerivAt
    have hd := hFd.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_outerExactFlow J j (traceCoverAmbient p)))
    have he : Sx j t (traceCoverMap p) = fderiv ℝ F (t, traceCoverAmbient p)
        (0, outerExactFlowVector J j (traceCoverAmbient p)) := by
      rw [hSx j t p]
      simp only [ι, W, hce ht]
      rfl
    rw [he]
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    change S t (traceFlow J j r (traceCoverMap p)) = _
    rw [← traceCoverMap_flow]
    exact hval ht (traceCoverFlow J j r p)

end NLW
