module

public import NLW.Acoustic.FiniteNonlinearTame
import NLW.Acoustic.FiniteTrialNormalVelocity
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace

/-! # Local nonlinear acoustic solutions for smooth periodic backgrounds -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Ambient" => (ℝ × ℝ) × Space
local notation "Cover" => (ℝ × ℝ) × UnitSphere

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private abbrev timeCoverMap (p : ℝ × Cover) : ℝ × X := (p.1, traceCoverMap p.2)

private theorem isOpenQuotientMap_timeCoverMap : IsOpenQuotientMap timeCoverMap :=
  IsOpenQuotientMap.id.prodMap isOpenQuotientMap_traceCoverMap

private theorem continuous_of_time_cover {E : Type*} [TopologicalSpace E]
    {G : ℝ × X → E} {f : ℝ × Ambient → E} (hf : Continuous f)
    (hG : ∀ p : ℝ × Cover, G (timeCoverMap p) = f (p.1, traceCoverAmbient p.2)) :
    Continuous G := by
  apply isOpenQuotientMap_timeCoverMap.continuous_comp_iff.mp
  simpa only [Function.comp_def, hG] using
    hf.comp (continuous_fst.prodMk (continuous_traceCoverAmbient.comp continuous_snd))

private theorem exists_continuous_of_time_cover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × Ambient → E) (hf : Continuous f)
    (hF : ∀ p q : ℝ × Cover, timeCoverMap p = timeCoverMap q →
      f (p.1, traceCoverAmbient p.2) = f (q.1, traceCoverAmbient q.2)) :
    ∃ B : ℝ → C(X, E), ∀ p : ℝ × Cover,
      B p.1 (traceCoverMap p.2) = f (p.1, traceCoverAmbient p.2) := by
  classical
  let p (q : ℝ × X) := (isOpenQuotientMap_timeCoverMap.surjective q).choose
  let G (q : ℝ × X) := f ((p q).1, traceCoverAmbient (p q).2)
  have hG (q : ℝ × Cover) : G (timeCoverMap q) = f (q.1, traceCoverAmbient q.2) :=
    hF _ q (isOpenQuotientMap_timeCoverMap.surjective (timeCoverMap q)).choose_spec
  have hc := continuous_of_time_cover hf hG
  exact ⟨fun t => ⟨fun x => G (t, x), hc.comp (continuous_const.prodMk continuous_id)⟩, hG⟩

private theorem hasDerivAt_continuousMap_of_pointwise {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B V : ℝ → C(X, E)} (hV : Continuous V)
    (h : ∀ t x, HasDerivAt (fun r => B r x) (V t x) t) (t : ℝ) :
    HasDerivAt B (V t) t := by
  have he (s : ℝ) : B s = B t + ∫ r in t..s, V r := by
    apply ContinuousMap.ext
    intro x
    let e : C(X, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
    have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r x)
      ((e.continuous.comp hV).intervalIntegrable t s)
    change B s x = B t x + e (∫ r in t..s, V r)
    rw [← e.intervalIntegral_comp_comm (hV.intervalIntegrable _ _)]
    change B s x = B t x + ∫ r in t..s, V r x
    rw [hx, add_sub_cancel]
  have hd := (intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable t t)
    hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).const_add (B t)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall he)

private theorem contDiff_background_of_cover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : ℝ → C(X, E)) (f : ℝ × Ambient → E) (hf : ContDiff ℝ ∞ f)
    (hB : ∀ p : ℝ × Cover, B p.1 (traceCoverMap p.2) = f (p.1, traceCoverAmbient p.2)) :
    ContDiff ℝ ∞ B := by
  apply contDiff_iff_forall_nat_le.mpr
  intro n _
  induction n generalizing B f with
  | zero =>
    apply contDiff_zero.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_of_time_cover hf.continuous hB
  | succ n ih =>
    let f' (p : ℝ × Ambient) := fderiv ℝ f p (1, 0)
    have hf' : ContDiff ℝ ∞ f' := (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hdf (p : Ambient) (t : ℝ) : HasDerivAt (fun r => f (r, p)) (f' (t, p)) t :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
    have hfibre (p q : ℝ × Cover) (he : timeCoverMap p = timeCoverMap q) :
        f' (p.1, traceCoverAmbient p.2) = f' (q.1, traceCoverAmbient q.2) := by
      have ht : p.1 = q.1 := congrArg (fun y : ℝ × X => y.1) he
      have hx : traceCoverMap p.2 = traceCoverMap q.2 := congrArg (fun y : ℝ × X => y.2) he
      have hfun : (fun t => f (t, traceCoverAmbient p.2)) = fun t => f (t, traceCoverAmbient q.2) := by
        funext t
        exact (hB (t, p.2)).symm.trans ((congrArg (B t) hx).trans (hB (t, q.2)))
      have h := hdf (traceCoverAmbient p.2) p.1
      rw [hfun, ht] at h
      rw [ht]
      exact h.unique (hdf (traceCoverAmbient q.2) q.1)
    obtain ⟨V, hV⟩ := exists_continuous_of_time_cover f' hf'.continuous hfibre
    have hVc : Continuous V :=
      ContinuousMap.continuous_of_continuous_uncurry _ (continuous_of_time_cover hf'.continuous hV)
    have hd (t : ℝ) : HasDerivAt B (V t) t := by
      apply hasDerivAt_continuousMap_of_pointwise hVc
      intro r x
      obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
      rw [hV (r, p)]
      exact (hdf (traceCoverAmbient p) r).congr_of_eventuallyEq
        (Eventually.of_forall fun s => hB (s, p))
    have he : deriv B = V := funext fun t => (hd t).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, he]
    exact ⟨fun t => (hd t).differentiableAt, by simp, ih V f' hf' hV (by simp)⟩

private theorem ambient_background_word (J : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → C(X, E)) (f : ℝ × Ambient → E) (hf : ContDiff ℝ ∞ f)
    (hB : ∀ p : ℝ × Cover, B p.1 (traceCoverMap p.2) = f (p.1, traceCoverAmbient p.2))
    (w : List Letter) :
    ∃ F : ℝ × Ambient → E, ContDiff ℝ ∞ F ∧ ∀ p : ℝ × Cover,
      finiteTrialWord J w (B p.1) (traceCoverMap p.2) = F (p.1, traceCoverAmbient p.2) := by
  induction w with
  | nil => exact ⟨f, hf, hB⟩
  | cons j w ih =>
    obtain ⟨F, hF, hread⟩ := ih
    let lift (p : ℝ × (ℝ × Ambient)) := F (p.2.1, traceAmbientFlow J j p.1 p.2.2)
    have hlift : ContDiff ℝ ∞ lift :=
      hF.comp (contDiff_snd.fst.prodMk ((contDiff_traceAmbientFlow J j).comp
        (contDiff_fst.prodMk contDiff_snd.snd)))
    let G (p : ℝ × Ambient) := fderiv ℝ lift (0, p) (1, 0)
    have hG : ContDiff ℝ ∞ G :=
      ((hlift.fderiv_right (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    refine ⟨G, hG, fun p => ?_⟩
    have he (s : ℝ) : finiteTrialWord J w (B p.1) (finiteTrialFlow J j s (traceCoverMap p.2)) =
        lift (s, (p.1, traceCoverAmbient p.2)) := by
      change finiteTrialWord J w (B p.1) (traceFlow J j s (traceCoverMap p.2)) = _
      rw [← traceCoverMap_flow]
      exact hread (p.1, traceCoverFlow J j s p.2)
    have hd : HasDerivAt (fun s => lift (s, (p.1, traceCoverAmbient p.2)))
        (G (p.1, traceCoverAmbient p.2)) 0 :=
      (hlift.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 _))
    rw [finiteTrialWord]
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall he)).deriv

/-- A smooth ambient formula for the background gives a smooth time curve
of continuous sections and all continuous spatial flow derivatives. -/
theorem finiteAcousticBackground_regular_of_ambient (J : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (f : ℝ × Ambient → FiniteAcousticBackground)
    (hf : ContDiff ℝ ∞ f)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (t, (θ, y))) :
    ContDiff ℝ ∞ B ∧
    (∀ w : List Letter, Continuous (fun p : ℝ × X => finiteTrialWord J w (B p.1) p.2)) ∧
    ∀ (t : ℝ) (w : List Letter) (j : Letter) (x : X) (s : ℝ),
      DifferentiableAt ℝ (fun r => finiteTrialWord J w (B t) (finiteTrialFlow J j r x)) s := by
  have hB' (p : ℝ × Cover) := hB p.1 p.2.1 p.2.2
  refine ⟨contDiff_background_of_cover B f hf hB', ?_, ?_⟩
  · intro w
    obtain ⟨F, hF, he⟩ := ambient_background_word J B f hf hB' w
    exact continuous_of_time_cover hF.continuous he
  · intro t w j x s
    obtain ⟨F, hF, he⟩ := ambient_background_word J B f hf hB' w
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have hflow : ContDiff ℝ ∞ (fun r => F (t, traceAmbientFlow J j r (traceCoverAmbient p))) :=
      hF.comp (contDiff_const.prodMk ((contDiff_traceAmbientFlow J j).comp
        (contDiff_id.prodMk contDiff_const)))
    apply (hflow.differentiable (by simp) s).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro r
    change finiteTrialWord J w (B t) (traceFlow J j r (traceCoverMap p)) = _
    rw [← traceCoverMap_flow]
    exact he (t, traceCoverFlow J j r p)

/-- A smooth periodic ambient formula descends to the genuine time-dependent
background on the phase torus and unit sphere. -/
theorem exists_finiteAcousticBackground_of_periodic
    (f : ℝ × Ambient → FiniteAcousticBackground) (hf : Continuous f)
    (h₁ : ∀ (t s : ℝ) (y : UnitSphere), Function.Periodic (fun r => f (t, ((r, s), y))) 1)
    (h₂ : ∀ (t r : ℝ) (y : UnitSphere), Function.Periodic (fun s => f (t, ((r, s), y))) 1) :
    ∃ B : ℝ → C(X, FiniteAcousticBackground), ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (t, (θ, y)) := by
  have hF (p q : ℝ × Cover) (h : timeCoverMap p = timeCoverMap q) :
      f (p.1, traceCoverAmbient p.2) = f (q.1, traceCoverAmbient q.2) := by
    rcases p with ⟨t, ⟨r, s⟩, y⟩
    rcases q with ⟨t', ⟨r', s'⟩, y'⟩
    have ht : t = t' := congrArg (fun z : ℝ × X => z.1) h
    have hy : y = y' := congrArg (fun z : ℝ × X => z.2.2) h
    subst t'
    subst y'
    have hr : (r : UnitAddCircle) = r' := congrArg (fun z : ℝ × X => z.2.1.1) h
    have hs : (s : UnitAddCircle) = s' := congrArg (fun z : ℝ × X => z.2.1.2) h
    have hl : f (t, ((r, s), y)) = f (t, ((r', s), y)) := by
      simpa only [Function.Periodic.lift_coe] using congrArg (h₁ t s y).lift hr
    have hr' : f (t, ((r', s), y)) = f (t, ((r', s'), y)) := by
      simpa only [Function.Periodic.lift_coe] using congrArg (h₂ t r' y).lift hs
    exact hl.trans hr'
  obtain ⟨B, hB⟩ := exists_continuous_of_time_cover f hf hF
  exact ⟨B, fun t θ y => hB (t, θ, y)⟩

/-- A local evolution in continuous sections, with a positive mass bound
and tangential words given by differentiation along the actual flows. -/
@[expose] def FiniteAcousticLocalEvolution
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (a b c : ℝ) (k : ℕ)
    (g : C(X, Fin 6 → ℝ)) (G : List Letter → ℝ → C(X, Fin 6 → ℝ))
    (V : ℝ → C(X, Fin 6 → ℝ)) : Prop :=
  let I := Icc a b
  G [] a = g ∧ ContinuousOn V I ∧
    (∀ w : List Letter, w.length ≤ k → ContinuousOn (G w) I) ∧
    (∀ t ∈ I, ∀ w : List Letter, w.length < k → ∀ (j : Letter) (s : ℝ),
      HasDerivAt (fun r => (G w t).comp (finiteAcousticTangentialFlow J j r))
        ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j s)) s) ∧
    ∀ t ∈ I, HasDerivWithinAt (G []) (V t) I t ∧
      ∀ x : X, (B t x, G [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
        (∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) ∧
        (Matrix.of (C.1 x) *ᵥ V t x) +
          (∑ j, Matrix.of (C.2.1 j x) *ᵥ
            finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
          (Matrix.of (C.2.2.1 x) *ᵥ G [] t x) + C.2.2.2 x

/-- The flow derivatives of a local evolution also give the strong section
words of its continuous state, at each time including both endpoints. -/
theorem FiniteAcousticLocalEvolution.hasShiftedAcousticTangentialWord
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ}
    {g : C(X, Fin 6 → ℝ)} {G : List Letter → ℝ → C(X, Fin 6 → ℝ)} {V : ℝ → C(X, Fin 6 → ℝ)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {t : ℝ} (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length ≤ k) :
    HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t))
      (shiftedAcousticArrayToL2 (G w t)) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hw' : w.length < k := hw
    refine ⟨shiftedAcousticArrayToL2 (G w t), ih hw'.le, ?_⟩
    have hd := shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt 0 (h.2.2.2.1 t ht w hw' j 0)
    simpa only [HasShiftedAcousticTangentialDeriv, Function.comp_def,
      shiftedAcousticArrayToL2_comp_tangentialFlow, finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using hd

/-- Smooth periodic ambient data have a pointwise local evolution with the
exact initial section and a positive normal mass on its interval of
existence. The mass uses the extended background direction, allowing smooth
global extensions that agree with the geometric frame only on one patch. -/
theorem exists_finiteAcousticNonlinearLocalSolution
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × Ambient → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (a : ℝ) (g : C(X, Fin 6 → ℝ)) (f : Ambient → Fin 6 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y))
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ (x : X) (z : Fin 6 → ℝ), let p : FiniteAcousticPoint := (B a x, g x)
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + T) (c / 4) (m - 5) g G V := by
  obtain ⟨hBt, hBc, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  have htame := finiteAcousticSpatialTame_of_continuous_background_words 0 m hm mode hε α ℓ δ γ
    Ω hJ B a (half_pos (half_pos hc)) (fun w _ => hBc w) (fun t w j x _ => hBd t w j x 0)
  obtain ⟨T, hT, _, _, _, _, G, V, _, _, hg₀, hv, _, hwords, hflow, he⟩ :=
    exists_finiteAcousticNonlinearCauchy_of_spatial_tame 0 m hm mode hε α ℓ δ γ Ω hJ hBt a
      g f hf hg hD hc hM htame
  exact ⟨T, hT, G, V, hg₀, hv, fun w hw => (hwords w hw).2.1, hflow, he⟩

/-- Local existence directly from periodic ambient formulas for the
background and initial data. Both sections descend to the phase torus
before taking the Galerkin limit. The mass uses the extended background
direction, allowing smooth global extensions that agree with the geometric
frame only on one patch. -/
theorem exists_finiteAcousticNonlinearLocalSolution_of_periodic
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (a : ℝ)
    (F : ℝ × Ambient → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hF₁ : ∀ (t s : ℝ) (y : UnitSphere), Function.Periodic (fun r => F (t, ((r, s), y))) 1)
    (hF₂ : ∀ (t r : ℝ) (y : UnitSphere), Function.Periodic (fun s => F (t, ((r, s), y))) 1)
    (f : Ambient → Fin 6 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf₁ : ∀ (s : ℝ) (y : UnitSphere), Function.Periodic (fun r => f ((r, s), y)) 1)
    (hf₂ : ∀ (r : ℝ) (y : UnitSphere), Function.Periodic (fun s => f ((r, s), y)) 1)
    (hD : ∀ (θ : ℝ × ℝ) (y : UnitSphere), (F (a, (θ, y)), f (θ, y)) ∈
      finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ (θ : ℝ × ℝ) (y : UnitSphere) (z : Fin 6 → ℝ),
      let p : FiniteAcousticPoint := (F (a, (θ, y)), f (θ, y))
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ B : ℝ → C(X, FiniteAcousticBackground), ∃ g : C(X, Fin 6 → ℝ),
      (∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y))) ∧
      (∀ (θ : ℝ × ℝ) (y : UnitSphere),
        g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y)) ∧
      ∃ T > (0 : ℝ), ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + T) (c / 4) (m - 5) g G V := by
  obtain ⟨B, hB⟩ := exists_finiteAcousticBackground_of_periodic F hF.continuous hF₁ hF₂
  obtain ⟨g, hg⟩ := exists_shiftedAcousticTrace_of_periodic f hf.continuous hf₁ hf₂
  refine ⟨B, g, hB, hg, exists_finiteAcousticNonlinearLocalSolution m hm mode hε α ℓ δ γ Ω hJ
    B F hF hB a g f hf hg ?_ hc ?_⟩
  · intro x
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact (hB a θ y).symm ▸ (hg θ y).symm ▸ hD θ y
  · intro x z
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact (hB a θ y).symm ▸ (hg θ y).symm ▸ hM θ y z

/-- Local restart from a continuous trace having strong section L² words
through order `m`. Continuous representatives of the highest initial
words may be taken in section L². The starting time is arbitrary. -/
theorem exists_finiteAcousticNonlinearLocalRestart
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × Ambient → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (a : ℝ) (g : C(X, Fin 6 → ℝ)) (d : List Letter → H)
    (hd : ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (d w))
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, g x)).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + T) (c / 4) (m - 5) g G V := by
  classical
  obtain ⟨hBt, hBc, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let g₀ := shiftedAcousticArrayToL2 g
  have htrace := tendsto_shiftedAcousticArrayLift_trace (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
    g d (fun w hw => hd w (hw.trans (by omega : 4 ≤ m)))
  obtain ⟨N₀, K₀, hK₀, hK₀U, hinit, hM₀⟩ :=
    exists_finiteAcousticInitialPointMargin_of_tendsto mode hε α ℓ δ γ B a g₀ g htrace hD hc hM
  have htame := finiteAcousticSpatialTame_of_continuous_background_words N₀ m hm mode hε α ℓ δ γ
    Ω hJ B a (half_pos (half_pos hc)) (fun w _ => hBc w) (fun t w j x _ => hBd t w j x 0)
  obtain ⟨T, hT, R, hR, _, _, M, L, hu⟩ :=
    exists_uniform_finiteAcousticNonlinear_of_tame_bounds N₀ m mode hε α ℓ δ γ J Ω hBt
      (half_pos hc) g₀ d hd hK₀ hK₀U hinit hM₀ htame
  let N (n : ℕ) := n + N₀
  have hN (n : ℕ) : N₀ ≤ N n := Nat.le_add_left _ _
  have hdeg : StrictMono N := fun _ _ h => Nat.add_lt_add_right h N₀
  choose u hu₀ huLip huWord hsol using fun n => hu (N n) (hN n)
  obtain ⟨S, hS, hST, K, hK, hKU, hPoint, hMass⟩ :=
    exists_finiteAcousticNonlinear_common_point_range mode hε α ℓ δ γ hBt.continuous hT
      (half_pos hc) u huLip hK₀ hK₀U (fun n x => by rw [hu₀ n]; exact hinit _ (hN n) x) hM₀
  let I := Icc a (a + S)
  have hI : I ⊆ Icc a (a + T) := fun _ ht => ⟨ht.1, ht.2.trans (add_le_add_right hST a)⟩
  have hab : a ≤ a + S := le_add_of_nonneg_right hS.le
  have ha : a ∈ I := ⟨le_rfl, hab⟩
  have hL (n : ℕ) : LipschitzOnWith L (fun t => (u n t : H)) I := by
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using
      (huWord n [] (Nat.zero_le (m - 1))).mono hI
  obtain ⟨φ, hφ, U, hU⟩ := exists_subseq_finiteAcoustic_section_limit hab (by omega : 1 ≤ m)
    (show J ≠ 0 by linarith) hR.le u (fun n t ht => (hsol n t (hI ht)).2.2.2.1.le) hL
  let N' := N ∘ φ
  let u' (n : ℕ) : ℝ → shiftedAcousticTrial (N' n) := u (φ n)
  let v (n : ℕ) (t : ℝ) :=
    finiteAcousticNonlinearField (N' n) mode hε α ℓ δ γ J Ω B (t, u' n t)
  have hsol' (n : ℕ) (t : ℝ) (ht : t ∈ I) : HasDerivAt (u' n) (v n t) t :=
    (hsol (φ n) t (hI ht)).2.1
  have hUc (n : ℕ) : ContinuousOn (u' n) I := HasDerivAt.continuousOn (hsol' n)
  obtain ⟨Y, hY, _, _, hYW⟩ := exists_finiteAcoustic_strong_word_limits
    (show J ≠ 0 by linarith) hR.le u' U hU hUc (fun n t ht => (hsol (φ n) t (hI ht)).2.2.2.1.le)
  have hG (w : List Letter) (hw : w.length ≤ m - 5) :=
    exists_uniform_finiteAcoustic_lifted_word_limit
      (C := 536 * √(4 * Real.pi * J ^ 2)) (k := 4) (by positivity)
      (fun _ x => norm_shiftedAcousticTrialArrayLift_le hJ x) u' hUc Y hY w (by omega)
  choose G hG using hG
  let Z (w : List Letter) : ℝ → C(X, Fin 6 → ℝ) :=
    if hw : w.length ≤ m - 5 then G w hw else 0
  have hZ (w : List Letter) (hw : w.length ≤ m - 5) : Z w = G w hw := dite_eq_left hw
  have hLift (w : List Letter) (hw : w.length ≤ m - 5) (t : ℝ) (ht : t ∈ I) :
      shiftedAcousticArrayToL2 (Z w t) = Y w t := by
    rw [hZ w hw]
    exact (hG w hw).2.2 t ht
  have hZ₀ (t : ℝ) (ht : t ∈ I) : shiftedAcousticArrayToL2 (Z [] t) = U t :=
    (hLift [] (Nat.zero_le _) t ht).trans (hYW [] (by simp; omega) t ht).symm
  have hG₀ : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (N' n) (u' n t))
      (Z []) atTop I := by
    rw [hZ [] (Nat.zero_le _)]
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using (hG [] (Nat.zero_le _)).1
  let w (i : Letter) : List Letter := [i]
  have hw (j : Letter) : (w j).length ≤ m - 5 := by dsimp [w]; omega
  let W (j : Fin 4) (t : ℝ) := finiteAcousticClockDirections Ω (fun i => Y (w i) t) j
  have hW₀ (i : Letter) : TendstoUniformlyOn
      (fun n t => (shiftedAcousticTrialTangentialDeriv (N' n) J i (u' n t) : H))
      (Y (w i)) atTop I := by
    simpa only [w, graphTangentialWord, ContinuousLinearMap.comp_id] using
      hY (w i) (by dsimp [w]; omega)
  have hW (j : Fin 4) : TendstoUniformlyOn
      (fun n t => (finiteAcousticTrialFluxDeriv Ω (N' n) J j (u' n t) : H)) (W j) atTop I := by
    simpa only [finiteAcousticTrialFluxDeriv_coe_apply, W] using
      tendstoUniformlyOn_finiteAcousticClockDirections hW₀ Ω j
  obtain ⟨hU₀, _, V, _, hV, hE, hIntegral⟩ :=
    exists_finiteAcousticNonlinearEvolution_of_compactness mode hε α ℓ δ γ J Ω hBt hab
      (half_pos (half_pos hc)) (hdeg.comp hφ).tendsto_atTop u' g₀ (fun n => hu₀ (φ n)) hsol'
      U W (Z []) hU hW hG₀ hK hKU (fun n => hPoint (φ n)) hMass
  have hVc (n : ℕ) : ContinuousOn (v n) I := by
    intro t ht
    have hf := (contDiffAt_finiteAcousticNonlinearField (N' n) mode hε α ℓ δ γ J Ω hBt
      (hsol (φ n) t (hI ht)).1).continuousAt
    have hpair : ContinuousAt (fun r => (r, u' n r)) t :=
      (HasDerivAt.prodMk (hasDerivAt_id t) (hsol' n t ht)).continuousAt
    exact (hf.comp (f := fun r => (r, u' n r)) hpair).continuousWithinAt
  have hv5 (n : ℕ) (t : ℝ) (ht : t ∈ I) : shiftedProjectedWordNorm J 5 (v n t) ≤ (L : ℝ) :=
    (shifted_projected_word_norm_mono J (by omega : 5 ≤ m - 1) _).trans
      (hsol (φ n) t (hI ht)).2.2.2.2.2
  obtain ⟨V', hV'c, _, hV'L⟩ :=
    exists_finiteAcoustic_continuous_normal_limit hJ L.coe_nonneg v V hV hVc hv5
  have hPoint' := (tendstoUniformlyOn_finiteAcousticTrialCoefficients mode hε α ℓ δ γ B u' (Z [])
    hG₀ hK hKU (fun n => hPoint (φ n))).1
  have hZI (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
      Z [] t = Z [] s + ∫ r in s..t, V' r := by
    apply shiftedAcousticArrayToL2_injective
    rw [map_add, hZ₀ t ht, hZ₀ s hs]
    have hseg : uIcc s t ⊆ I := uIcc_subset_Icc hs ht
    rw [← shiftedAcousticArrayToL2.intervalIntegral_comp_comm ((hV'c.mono hseg).intervalIntegrable)]
    exact (hIntegral s hs t ht).trans (congrArg (U s + ·)
      (intervalIntegral.integral_congr fun x hx => (hV'L x (hseg hx)).symm))
  refine ⟨S, hS, Z, V', shiftedAcousticArrayToL2_injective ((hZ₀ a ha).trans hU₀),
    hV'c, fun q hq => by rw [hZ q hq]; exact (hG q hq).2.1, ?_, ?_⟩
  · intro t ht q hq j s
    have hq' : (j :: q).length ≤ m - 5 := hq
    obtain ⟨y, hy, hj⟩ := hYW (j :: q) (by omega) t ht
    rw [hy.unique (hYW q (by omega) t ht), ← hLift q hq.le t ht, ← hLift (j :: q) hq' t ht] at hj
    exact hj.hasDerivAt_continuous_flow s
  · intro t ht
    have hDom (x : X) : (B t x, Z [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
      hKU (hPoint' t ht x)
    let d₁ (j : Fin 4) := finiteAcousticClockDirections Ω (fun i => Z (w i) t) j
    have hdEval (x : X) (j : Fin 4) : d₁ j x =
        finiteAcousticClockDirections Ω (fun i => Z [i] t x) j :=
      map_finiteAcousticClockDirections (ContinuousMap.evalCLM ℝ x).toLinearMap Ω _ j
    have hflux : (fun j => shiftedAcousticArrayToL2 (d₁ j)) = fun j => W j t := by
      funext j
      calc
        shiftedAcousticArrayToL2 (d₁ j) =
            finiteAcousticClockDirections Ω (fun i => shiftedAcousticArrayToL2 (Z (w i) t)) j :=
          map_finiteAcousticClockDirections shiftedAcousticArrayToL2.toLinearMap Ω _ j
        _ = W j t := by
          unfold W
          rw [show (fun i => shiftedAcousticArrayToL2 (Z (w i) t)) =
            fun i => Y (w i) t from funext (fun i => hLift _ (hw i) t ht)]
    have he : FiniteAcousticSectionEvolution
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (Z [] t)))
        (shiftedAcousticArrayToL2 (Z [] t)) (shiftedAcousticArrayToL2 (V' t))
        (fun j => shiftedAcousticArrayToL2 (d₁ j)) := by
      rw [hZ₀ t ht, hV'L t ht, hflux]
      exact (hE t ht).2
    refine ⟨hasDerivWithinAt_of_shifted_normal_integral hV'c hZI ht, fun x => ⟨hDom x, ?_, ?_⟩⟩
    swap
    · simpa only [hdEval] using finiteAcousticSectionEvolution_pointwise _ _ _ _ he x
    intro z
    have hMassEq : (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
        ((B t).prodMk (Z [] t))).1 x =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, Z [] t x)).1 :=
      congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
        ((B t).prodMk (Z [] t)) hDom x)
    rw [hMassEq, show c / 4 = c / 2 / 2 by ring]
    exact hMass _ (hPoint' t ht x) z

end NLW
