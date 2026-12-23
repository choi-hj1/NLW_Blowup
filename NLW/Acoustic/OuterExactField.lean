module

public import NLW.Acoustic.OuterExactReadout
public import NLW.Acoustic.OuterExactReference
public import NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.OuterExactReference
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # The coefficients along a solution as fields on the whole sphere

Section 6.2, after (6.6). The coefficients of the finite system are computed in the frame of a cap
and do not depend on the cap. Along a solution on the whole sphere they are therefore functions of
the time and of the point. These functions have continuous first derivatives in time and along the
tangential generators.

The results summarized here hold under the hypotheses of
`OuterExactSolution.exists_coefficient_field`.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Coef" => Mat × (Letter → Mat) × Mat × Vec
local notation "flow" => finiteAcousticTangentialFlow

local instance instCompactSpaceUnitSphereOuterExactField : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A relation which determines its value, and which near every point of `S` has a
continuous solution, has a continuous solution on `S`. -/
private theorem exists_continuousOn_of_local {T E : Type*} [TopologicalSpace T]
    [TopologicalSpace E] [Nonempty E] {S : Set T} {D : T → E → Prop}
    (huniq : ∀ t ∈ S, ∀ e e', D t e → D t e' → e = e')
    (hloc : ∀ t ∈ S, ∃ U ∈ 𝓝 t, ∃ q : T → E, ContinuousOn q (S ∩ U) ∧ ∀ s ∈ S ∩ U, D s (q s)) :
    ∃ q : T → E, ContinuousOn q S ∧ ∀ s ∈ S, D s (q s) := by
  have hex : ∀ t, ∃ e, t ∈ S → D t e := fun t ↦ by
    by_cases ht : t ∈ S
    · obtain ⟨U, hU, q, -, hq⟩ := hloc t ht
      exact ⟨q t, fun _ ↦ hq t ⟨ht, mem_of_mem_nhds hU⟩⟩
    · exact ⟨Classical.arbitrary E, fun h ↦ (ht h).elim⟩
  choose q hq using hex
  refine ⟨q, fun t ht ↦ ?_, hq⟩
  obtain ⟨U, hU, g, hg, hgD⟩ := hloc t ht
  have h₁ : ContinuousWithinAt g S t :=
    (continuousWithinAt_inter hU).mp (hg t ⟨ht, mem_of_mem_nhds hU⟩)
  refine h₁.congr_of_eventuallyEq ?_ (huniq t ht _ _ (hq t ht) (hgD t ⟨ht, mem_of_mem_nhds hU⟩))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with s hs hsU
  exact huniq s hs _ _ (hq s hs) (hgD s ⟨hs, hsU⟩)

/-- The tangential flows are one-parameter groups. -/
theorem outerExact_flow_add (J : ℝ) (j : Letter) (s r : ℝ) (x : X) :
    flow J j (s + r) x = flow J j r (flow J j s x) := by
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
  change traceFlow J j (s + r) (traceCoverMap p) = traceFlow J j r (traceFlow J j s (traceCoverMap p))
  rw [← traceCoverMap_flow, ← traceCoverMap_flow, ← traceCoverMap_flow]
  have hinj {p q : TraceCover} (h : traceCoverAmbient p = traceCoverAmbient q) : p = q := by
    rcases p with ⟨θ, y⟩
    rcases q with ⟨θ', y'⟩
    have h₁ : θ = θ' := congrArg Prod.fst h
    have h₂ : (y : Space) = (y' : Space) := congrArg Prod.snd h
    rw [h₁, Subtype.ext h₂]
  exact congrArg traceCoverMap (hinj (by
    rw [traceCoverAmbient_flow, traceCoverAmbient_flow, traceCoverAmbient_flow, traceAmbientFlow_add]))

/-- A derivative along the flow at the start of every orbit is a derivative at every
time. -/
theorem outerExact_hasDerivAt_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℝ}
    {j : Letter} {f q : X → E} (h : ∀ x, HasDerivAt (fun r ↦ f (flow J j r x)) (q x) 0) (s : ℝ)
    (x : X) : HasDerivAt (fun r ↦ f (flow J j r x)) (q (flow J j s x)) s := by
  have hh := HasDerivAt.comp_sub_const s s (show HasDerivAt _ _ (s - s) by
    rw [sub_self]; exact h (flow J j s x))
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  change f (flow J j r x) = f (flow J j (r - s) (flow J j s x))
  rw [← outerExact_flow_add, add_sub_cancel]

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles}
  {height reference : Phys → ℝ} {a b μ : ℝ} {k : ℕ} {G : List Letter → ℝ → C(X, Vec)}
  {V : ℝ → C(X, Vec)}

/-- Section 6.2: in every cap the background of the comparison extends to a section on the whole
sphere with one continuous derivative in time and along the generators. -/
theorem exists_outerExact_capSection (hε : ε ≠ 0) (J : ℝ) (Ω : Angles) (hh : ContDiff ℝ ∞ height)
    (hhp : AcousticPhysicalPeriodic height) (href : ContDiff ℝ ∞ reference)
    (hrefp : AcousticPhysicalPeriodic reference)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (pole : UnitSphere) :
    ∃ (B : ℝ → C(X, FiniteAcousticBackground)) (Bx : Letter → ℝ → C(X, FiniteAcousticBackground)),
      ContDiff ℝ 1 B ∧ (∀ j, Continuous (Bx j)) ∧
      (∀ t j s x, HasDerivAt (fun r ↦ B t (flow J j r x)) (Bx j t (flow J j s x)) s) ∧
      ∀ (t : ℝ) (θ : Angles) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole (1 / 4) →
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = acousticCapBackground pole y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)) := by
  obtain ⟨ρ, hρ, hcap, hid⟩ := exists_smooth_acousticSphericalCap_clamp pole (r := 1 / 4)
    (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let F := outerExactCapBackground mode ε J Ω height reference pole ρ
  have hF : ContDiff ℝ ∞ F := contDiff_outerExactCapBackground hε hh href hrate hρ hcap
  have hper := acousticPhysicalTensorBackground_periodic mode ε J Ω hhp hrefp
  obtain ⟨B, hB⟩ := exists_finiteAcousticBackground_of_periodic F hF.continuous
    (fun t s y u ↦ congrArg (acousticCapBackground pole (ρ y))
      (acousticPhysicalPeriodic_firstAngle hper t s (ρ y : Space) u))
    (fun t u y s ↦ congrArg (acousticCapBackground pole (ρ y))
      (acousticPhysicalPeriodic_secondAngle hper t u (ρ y : Space) s))
  obtain ⟨hB₁, Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_disk_flow_deriv J B F hF hB
  refine ⟨B, Bx, hB₁, hBxc, hBx, fun t θ y hy ↦ ?_⟩
  rw [hB t θ y]
  simp only [F, outerExactCapBackground, hid y hy]

/-- Section 6.2: the values and the equation of a solution, read through a background section of a
cap, in the five tangential generators. -/
theorem OuterExactSolution.cap_equation
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V)
    (href : ContDiff ℝ ∞ reference) {t : ℝ} (ht : t ∈ Icc a b) (θ : Angles)
    (pole y : UnitSphere) (hy : (y : Space) ∈ acousticSphericalCap pole (1 / 4)) :
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let q : FiniteAcousticPoint := (acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), G [] t x)
    let C := outerExactCoefficients mode ε α L δ 0 Ω q
    q ∈ finiteAcousticPointDomain mode ε α L 0 ∧
      (∀ z : Vec, μ * (∑ j, z j ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
      Matrix.of C.1 *ᵥ V t x + (∑ j, Matrix.of (C.2.1 j) *ᵥ G [j] t x) =
        Matrix.of C.2.2.1 *ᵥ G [] t x + C.2.2.2 := by
  intro x q C
  obtain ⟨p, hp, hd, hm, heq⟩ := h.equation t ht θ y
  obtain ⟨hd', hc⟩ := seedPhysical_cap_domain_and_coefficients mode ε α L δ J Ω height reference
    href t θ y pole p hy hp (G [] t x) hd
  have hphys := finiteAcousticPointCoefficients_eq_physical mode ε α L δ 0 q y rfl
  have hC := hphys.trans hc
  rw [← hC] at heq
  refine ⟨hd', fun z ↦ ?_, ?_⟩
  · have h₁ := hm z
    rw [← hC] at h₁
    exact h₁
  · rw [sum_finiteAcousticClockDirections_mulVec] at heq
    refine Eq.trans ?_ heq
    refine congrArg (Matrix.of (finiteAcousticPointCoefficients mode ε α L δ 0 q).1 *ᵥ V t x + ·)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    let e : Mat →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ := (Matrix.ofLinearEquiv ℝ).toLinearMap
    exact congrArg (fun A : Matrix (Fin 6) (Fin 6) ℝ ↦ A *ᵥ G [j] t x)
      (map_finiteAcousticGeneratorFlux e Ω
        (finiteAcousticPointCoefficients mode ε α L δ 0 q).2.1 j)

/-- Section 6.2: the coefficients along a solution are functions on the interval times the torus and
the whole sphere, with continuous derivatives in time and along the tangential generators. In the
frame of every cap they are the coefficients of the system. -/
theorem OuterExactSolution.exists_coefficient_field
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V) (hε : ε ≠ 0)
    (hab : a < b) (hk : 1 ≤ k) (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (href : ContDiff ℝ ∞ reference) (hrefp : AcousticPhysicalPeriodic reference)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) :
    ∃ (C Ct : ℝ → X → Coef) (Cx : Letter → ℝ → X → Coef),
      ContinuousOn (uncurry C) (Icc a b ×ˢ (univ : Set X)) ∧
      ContinuousOn (uncurry Ct) (Icc a b ×ˢ (univ : Set X)) ∧
      (∀ j, ContinuousOn (uncurry (Cx j)) (Icc a b ×ˢ (univ : Set X))) ∧
      (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s ↦ C s x) (Ct t x) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ∀ j s x,
        HasDerivAt (fun r ↦ C t (flow J j r x)) (Cx j t (flow J j s x)) s) ∧
      ∀ t ∈ Icc a b, ∀ (θ : Angles) (pole y : UnitSphere),
        (y : Space) ∈ acousticSphericalCap pole (1 / 4) →
        C t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          outerExactCoefficients mode ε α L δ 0 Ω (acousticCapBackground pole y
            (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
              G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) := by
  let Φ := outerExactCoefficients mode ε α L δ 0 Ω
  have hΦ : ContDiffOn ℝ ∞ Φ (finiteAcousticPointDomain mode ε α L 0) :=
    contDiffOn_outerExactCoefficients hε
  have hdo := isOpen_finiteAcousticPointDomain mode hε α L 0
  choose B Bx hB₁ hBxc hBx hBv using
    exists_outerExact_capSection (mode := mode) hε J Ω hh hhp href hrefp hrate
  let P (p : UnitSphere) (t : ℝ) (x : X) : FiniteAcousticPoint := (B p t x, G [] t x)
  let N (p : UnitSphere) : Set X := {x | (x.2 : Space) ∈ acousticSphericalCap p (1 / 4)}
  have hNo (p : UnitSphere) : IsOpen (N p) := (isOpen_acousticSphericalCap p (1 / 4)).preimage
    (continuous_subtypeVal.comp continuous_snd)
  have hNm (x : X) : x ∈ N x.2 := acousticPole_mem_cap x.2 (by norm_num)
  have hdom {t : ℝ} (ht : t ∈ Icc a b) (p : UnitSphere) {x : X} (hx : x ∈ N p) :
      P p t x ∈ finiteAcousticPointDomain mode ε α L 0 := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have h₁ := (h.cap_equation href ht θ p y hx).1
    have h₂ : B p t (traceCoverMap (θ, y)) = _ := hBv p t θ y hx
    simp only [P, h₂]
    exact h₁
  -- The coefficients do not depend on the cap.
  have hind {t : ℝ} (ht : t ∈ Icc a b) (p p' : UnitSphere) {x : X} (hx : x ∈ N p) (hx' : x ∈ N p') :
      Φ (P p t x) = Φ (P p' t x) := by
    have hd := hdom ht p' hx'
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have h₁ : B p t (traceCoverMap (θ, y)) = _ := hBv p t θ y hx
    have h₂ : B p' t (traceCoverMap (θ, y)) = _ := hBv p' t θ y hx'
    simp only [P, h₁, h₂] at hd ⊢
    have h₃ := (seedPhysical_cap_domain_and_coefficients mode ε α L δ J Ω height reference href t θ
      y p p' hx hx' _ hd).2
    have h₄ := (finiteAcousticPointCoefficients_eq_physical mode ε α L δ 0 (acousticCapBackground p y
      (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
        G [] t (traceCoverMap (θ, y))) y rfl).trans (h₃.trans
        (finiteAcousticPointCoefficients_eq_physical mode ε α L δ 0 _ y rfl).symm)
    simp only [Φ, outerExactCoefficients, h₄]
  let C (t : ℝ) (x : X) : Coef := Φ (P x.2 t x)
  have hC {t : ℝ} (ht : t ∈ Icc a b) (p : UnitSphere) {x : X} (hx : x ∈ N p) :
      C t x = Φ (P p t x) := hind ht x.2 p (hNm x) hx
  -- Continuity of the ingredients.
  have hev {E : Type} [NormedAddCommGroup E] {u : ℝ → C(X, E)} (hu : Continuous u) :
      Continuous (fun z : ℝ × X ↦ u z.1 z.2) :=
    continuous_eval.comp ((hu.comp continuous_fst).prodMk continuous_snd)
  have hPc (p : UnitSphere) : Continuous (fun z : ℝ × X ↦ P p z.1 z.2) :=
    (hev (hB₁ p).continuous).prodMk (hev (h.continuous_words []))
  have hU (z : ℝ × X) : univ ×ˢ N z.2.2 ∈ 𝓝 z :=
    (isOpen_univ.prod (hNo _)).mem_nhds ⟨mem_univ _, hNm z.2⟩
  have hmaps (z : ℝ × X) : MapsTo (fun w : ℝ × X ↦ P z.2.2 w.1 w.2)
      ((Icc a b ×ˢ (univ : Set X)) ∩ univ ×ˢ N z.2.2) (finiteAcousticPointDomain mode ε α L 0) :=
    fun w hw ↦ hdom hw.1.1 _ hw.2.2
  have hDc (z : ℝ × X) {e : ℝ × X → FiniteAcousticPoint} (he : Continuous e) :
      ContinuousOn (fun w : ℝ × X ↦ fderiv ℝ Φ (P z.2.2 w.1 w.2) (e w))
        ((Icc a b ×ˢ (univ : Set X)) ∩ univ ×ˢ N z.2.2) :=
    ((hΦ.continuousOn_fderiv_of_isOpen hdo (by simp)).comp (hPc _).continuousOn (hmaps z)).clm_apply
      he.continuousOn
  have hΦd {q : FiniteAcousticPoint} (hq : q ∈ finiteAcousticPointDomain mode ε α L 0) :
      HasFDerivAt Φ (fderiv ℝ Φ q) q :=
    ((hΦ.contDiffAt (hdo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  let evB (x : X) : C(X, FiniteAcousticBackground) →L[ℝ] FiniteAcousticBackground :=
    ContinuousMap.evalCLM ℝ x
  let evG (x : X) : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
  have hCc : ContinuousOn (uncurry C) (Icc a b ×ˢ (univ : Set X)) := by
    intro z hz
    refine (continuousWithinAt_inter (hU z)).mp ?_
    refine ((hΦ.continuousOn.comp (hPc z.2.2).continuousOn (hmaps z)).congr
      fun w hw ↦ hC hw.1.1 z.2.2 hw.2.2) z ⟨hz, mem_univ _, hNm z.2⟩
  obtain ⟨Ct, hCtc, hCt⟩ := exists_continuousOn_of_local (S := Icc a b ×ˢ (univ : Set X))
    (D := fun z (e : Coef) ↦ HasDerivWithinAt (fun s ↦ C s z.2) e (Icc a b) z.1)
    (fun z hz e e' h₁ h₂ ↦ (uniqueDiffOn_Icc hab z.1 hz.1).eq_deriv _ h₁ h₂)
    (fun z hz ↦ ⟨_, hU z, fun w ↦ fderiv ℝ Φ (P z.2.2 w.1 w.2) (deriv (B z.2.2) w.1 w.2, V w.1 w.2),
      hDc z ((hev ((hB₁ _).continuous_deriv le_rfl)).prodMk (hev h.continuous_velocity)),
      fun w hw ↦ by
        have h₁ : HasDerivAt (fun s ↦ B z.2.2 s w.2) (deriv (B z.2.2) w.1 w.2) w.1 :=
          (evB w.2).hasFDerivAt.comp_hasDerivAt w.1
            (((hB₁ z.2.2).differentiable one_ne_zero) w.1).hasDerivAt
        have h₂ : HasDerivWithinAt (fun s ↦ G [] s w.2) (V w.1 w.2) (Icc a b) w.1 :=
          (evG w.2).hasFDerivAt.comp_hasDerivWithinAt w.1
            (h.time_deriv w.1 hw.1.1)
        have h₃ : HasDerivWithinAt (fun s ↦ Φ (P z.2.2 s w.2)) (fderiv ℝ Φ (P z.2.2 w.1 w.2)
            (deriv (B z.2.2) w.1 w.2, V w.1 w.2)) (Icc a b) w.1 :=
          HasFDerivAt.comp_hasDerivWithinAt (l := Φ) (l' := fderiv ℝ Φ (P z.2.2 w.1 w.2))
            (f := fun s ↦ P z.2.2 s w.2) w.1 (hΦd (hdom hw.1.1 _ hw.2.2))
              (h₁.hasDerivWithinAt.prodMk h₂)
        exact h₃.congr (fun s hs ↦ hC hs _ hw.2.2) (hC hw.1.1 _ hw.2.2)⟩)
  have hxj (j : Letter) := exists_continuousOn_of_local (S := Icc a b ×ˢ (univ : Set X))
    (D := fun z (e : Coef) ↦ HasDerivAt (fun r ↦ C z.1 (flow J j r z.2)) e 0)
    (fun z hz e e' h₁ h₂ ↦ h₁.unique h₂)
    (fun z hz ↦ ⟨_, hU z, fun w ↦ fderiv ℝ Φ (P z.2.2 w.1 w.2) (Bx z.2.2 j w.1 w.2, G [j] w.1 w.2),
      hDc z ((hev (hBxc _ j)).prodMk (hev (h.continuous_words [j]))),
      fun w hw ↦ by
        have h₀ : flow J j 0 w.2 = w.2 := by rw [finiteAcousticTangentialFlow_zero]; rfl
        have h₁ := hBx z.2.2 w.1 j 0 w.2
        have h₂ : HasDerivAt (fun r ↦ G [] w.1 (flow J j r w.2)) (G [j] w.1 (flow J j 0 w.2)) 0 :=
          (evG w.2).hasFDerivAt.comp_hasDerivAt 0
            (h.flow_deriv w.1 hw.1.1 [] (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) j 0)
        rw [h₀] at h₁ h₂
        have hcts : Continuous (fun r : ℝ ↦ flow J j r w.2) :=
          (continuous_finiteAcousticTangentialFlow J j).comp (continuous_id.prodMk continuous_const)
        have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), flow J j r w.2 ∈ N z.2.2 :=
          hcts.continuousAt.eventually_mem ((hNo _).mem_nhds (by rw [h₀]; exact hw.2.2))
        have hq : HasFDerivAt Φ (fderiv ℝ Φ (P z.2.2 w.1 w.2)) (P z.2.2 w.1 (flow J j 0 w.2)) := by
          rw [h₀]
          exact hΦd (hdom hw.1.1 _ hw.2.2)
        have h₃ : HasDerivAt (fun r ↦ Φ (P z.2.2 w.1 (flow J j r w.2))) (fderiv ℝ Φ
            (P z.2.2 w.1 w.2) (Bx z.2.2 j w.1 w.2, G [j] w.1 w.2)) 0 :=
          HasFDerivAt.comp_hasDerivAt (l := Φ) (l' := fderiv ℝ Φ (P z.2.2 w.1 w.2))
            (f := fun r ↦ P z.2.2 w.1 (flow J j r w.2)) 0 hq (h₁.prodMk h₂)
        exact h₃.congr_of_eventuallyEq
          (hnear.mono fun r hr ↦ hC hw.1.1 _ hr)⟩)
  choose Cx hCxc hCx using hxj
  refine ⟨C, fun t x ↦ Ct (t, x), fun j t x ↦ Cx j (t, x), hCc, hCtc, hCxc,
    fun t ht x ↦ hCt (t, x) ⟨ht, mem_univ _⟩,
    fun t ht j s x ↦ outerExact_hasDerivAt_flow (f := C t)
      (fun x ↦ hCx j (t, x) ⟨ht, mem_univ _⟩) s x, fun t ht θ p y hy ↦ ?_⟩
  have h₁ : C t (traceCoverMap (θ, y)) = _ := hC ht p (x := traceCoverMap (θ, y)) hy
  have h₂ : B p t (traceCoverMap (θ, y)) = _ := hBv p t θ y hy
  refine h₁.trans ?_
  simp only [P, h₂]
  rfl

end NLW
