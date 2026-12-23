module

public import NLW.Acoustic.OuterDampingGlue
import NLW.Acoustic.OuterDampingReadback
import NLW.Acoustic.OuterDampingEquivalence
import all NLW.Acoustic.OuterDampingEquivalence
import all NLW.Acoustic.OuterDampingData
import all NLW.Acoustic.OuterDampingPullback
import all NLW.Acoustic.OuterDampingJetSystem
import all NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A graph read from the glued section solves the scaled equation

Section 6.2, after (6.6): the constraints persist, so the solution of the first order system comes
from a phase. Let a graph `U` differ from the comparison potential by the first component of the
glued section, at the points of the slab and on the unit sphere. Then the array of `U` is the glued
section, and `U` solves the scaled equation at the damping of the section.

The results summarized here hold under the hypotheses of `DampingCaps.Glued.array_eq` and
`DampingCaps.Glued.scaledAcousticGraphRhs_eq_zero`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingRealize : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Two functions which agree on the unit sphere have the same derivatives
along the generators of the section. -/
theorem damping_fderiv_eq_of_sphere {J : ℝ} {Ω : ℝ × ℝ} {F : P → ℝ} {F₂ : E → ℝ} {t : ℝ}
    {θ : ℝ × ℝ} {y : UnitSphere} (hF : DifferentiableAt ℝ F (t, θ, (y : Space)))
    (hF₂ : DifferentiableAt ℝ F₂ (θ, (y : Space)))
    (heq : ∀ᶠ z : E in 𝓝 (θ, (y : Space)), ‖z.2‖ = 1 → F (t, z) = F₂ z) (i : Fin 4) :
    fderiv ℝ F (t, θ, (y : Space)) (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ) =
      fderiv ℝ F₂ (θ, (y : Space))
        (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2 := by
  obtain ⟨c, hc₀, hcn, hc⟩ := exists_finiteAcousticPhysical_orbit J Ω θ y i
  let Y := (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2
  have hc' : HasDerivAt c Y 0 := by
    have h := hc 0
    rwa [hc₀] at h
  have h₁ : HasDerivAt (fun r ↦ F₂ (c r)) (fderiv ℝ F₂ (θ, (y : Space)) Y) 0 :=
    (hc₀.symm ▸ hF₂.hasFDerivAt : HasFDerivAt F₂ (fderiv ℝ F₂ (θ, (y : Space)))
      (c 0)).comp_hasDerivAt 0 hc'
  have h₂ : HasDerivAt (fun r ↦ F (t, c r)) (fderiv ℝ F (t, θ, (y : Space)) (0, Y)) 0 :=
    (hc₀.symm ▸ hF.hasFDerivAt : HasFDerivAt F (fderiv ℝ F (t, θ, (y : Space)))
      (t, c 0)).comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) t).prodMk hc')
  have hcc : Tendsto c (𝓝 0) (𝓝 (θ, (y : Space))) := hc₀ ▸ hc'.continuousAt
  have hev : (fun r ↦ F (t, c r)) =ᶠ[𝓝 0] fun r ↦ F₂ (c r) := by
    filter_upwards [hcc.eventually heq] with r hr
    exact hr (hcn r)
  have hgen' (i : Fin 4) : ((0 : ℝ), (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2) =
      acousticPhysicalSectionGenerators J Ω (y : Space) i.succ :=
    Fin.cases rfl (fun _ ↦ rfl) i
  have hgen : ((0 : ℝ), Y) = acousticPhysicalSectionGenerators J Ω (y : Space) i.succ := hgen' i
  rw [← hgen]
  exact (h₁.unique (h₂.congr_of_eventuallyEq hev.symm)).symm

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ} {u : OuterDampingUndamped k ε α ℓ J a D Ω}
  {f : P → ℝ} {base : ℝ → P → ℝ} {cap η₀ : ℝ} {m r : ℕ} {C : DampingCaps u f base cap η₀ m r}

/-- The graph `U` is read from the glued section at the point `z` of the lifted
slab: it is regular there, and it differs from the comparison potential by the
scaled first component. -/
def DampingReads (u : OuterDampingUndamped k ε α ℓ J a D Ω) (f : P → ℝ)
    (G : List L → ℝ → C(X, Vec)) (U : P → ℝ) (z : P) : Prop :=
  ContDiffAt ℝ 2 U (u.height z, z.2) ∧ ∀ hz : ‖z.2.2‖ = 1, U (u.height z, z.2) =
    f (u.height z, z.2) + FiniteGraphNormalization.outgoing.potentialVariationScale ε *
      G [] z.1 (((z.2.1.1 : UnitAddCircle), (z.2.1.2 : UnitAddCircle)),
        ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩) 0

/-- Section 6.2, after (6.6): the array of a graph read from the glued section is the glued section.
-/
theorem DampingCaps.Glued.array_eq {δ : ℝ} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : C.Glued δ G V) (hr : 2 ≤ r) (hf : ContDiff ℝ ∞ f) (hδ : δ ∈ Icc 0 cap)
    (hb : ContDiff ℝ 2 (base δ)) {U : P → ℝ} {t : ℝ} (ht : t ∈ Ioo a D) (θ : ℝ × ℝ)
    (y : UnitSphere) (hU : ∀ᶠ z in 𝓝 ((t, θ, (y : Space)) : P), DampingReads u f G U z) :
    dampingArray ε J Ω u.height U f (t, θ, (y : Space)) =
      G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
  have hε := u.eps_pos.ne'
  have hJ : J ≠ 0 := by linarith only [u.radius_large]
  have htI := Ioo_subset_Icc_self ht
  let mode : FiniteGraphNormalization := .outgoing
  let x : P := (t, θ, (y : Space))
  let ξ : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  let Ψ : P → ℝ := dampingPotential ε u.height U f
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hσ : mode.potentialVariationScale ε ≠ 0 := by
    change FiniteGraphNormalization.outgoing.potentialVariationScale ε ≠ 0
    simp [FiniteGraphNormalization.potentialVariationScale, hε]
  have hUx : ContDiffAt ℝ 2 U (u.height x, x.2) := hU.self_of_nhds.1
  have hfx : ContDiffAt ℝ 2 f (u.height x, x.2) := (hf.of_le (by simp)).contDiffAt
  have hΨ : ContDiffAt ℝ 2 Ψ x := contDiffAt_dampingPotential u.height_smooth hUx hfx
  have hΨd : DifferentiableAt ℝ Ψ x := hΨ.differentiableAt (by simp)
  have hread {z : P} (hz : DampingReads u f G U z) (hn : ‖z.2.2‖ = 1) :
      Ψ z = G [] z.1 (((z.2.1.1 : UnitAddCircle), (z.2.1.2 : UnitAddCircle)),
        ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hn⟩) 0 := by
    change (mode.potentialVariationScale ε)⁻¹ * (U (u.height z, z.2) - f (u.height z, z.2)) = _
    rw [hz.2 hn, add_sub_cancel_left, inv_mul_cancel_left₀ hσ]
  have h0 : Ψ x = G [] t ξ 0 := hread hU.self_of_nhds hyn
  -- The derivatives along the section.
  have hwords (j : L) :
      HasDerivAt (fun q ↦ (G [] t).comp (finiteAcousticTangentialFlow J j q)) (G [j] t) 0 := by
    have h' := h.space t htI [] (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) j 0
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using h'
  have hlift : DifferentiableAt ℝ (fun z : E ↦ finiteAcousticAmbientLift (G [] t) z 0)
      (θ, (y : Space)) := by
    have h' := (hasFDerivAt_finiteAcousticAmbientLift hJ (p := (θ, (y : Space)))
      (norm_ne_zero_iff.mp (by rw [hyn]; exact one_ne_zero)) hwords).differentiableAt
    exact differentiableAt_pi.mp h' 0
  have hsec : Tendsto (fun z : E ↦ ((t, z) : P)) (𝓝 (θ, (y : Space))) (𝓝 x) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hgrad (i : Fin 4) : acousticPhysicalSectionGradient J Ω Ψ x i =
      (finiteGraphWeight ε i)⁻¹ * G [] t ξ i.succ.succ := by
    rw [h.gradient hr hf hδ hb htI θ y i]
    refine damping_fderiv_eq_of_sphere hΨd hlift ?_ i
    filter_upwards [hsec.eventually hU] with z hz hn
    rw [hread hz hn]
    exact (congrFun (finiteAcousticAmbientLift_unit (G [] t) z.1
      ⟨z.2, mem_sphere_zero_iff_norm.mpr hn⟩) 0).symm
  -- The time derivative.
  have htime : fderiv ℝ Ψ x (1, (0, 0), 0) = V t ξ 0 := by
    have h₁ : HasDerivAt (fun s ↦ Ψ (s, θ, (y : Space))) (fderiv ℝ Ψ x (1, (0, 0), 0)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((s, θ, (y : Space)) : P)) t hΨd.hasFDerivAt
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (θ, (y : Space))))
    have h₂ : HasDerivAt (fun s ↦ G [] s ξ 0) (V t ξ 0) t := by
      have hv := (h.time t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hv' : HasDerivAt (fun s ↦ G [] s ξ) (V t ξ) t :=
        (ContinuousMap.evalCLM ℝ ξ : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt t hv
      exact hasDerivAt_pi.mp hv' 0
    have hline : Tendsto (fun s : ℝ ↦ ((s, θ, (y : Space)) : P)) (𝓝 t) (𝓝 x) :=
      (continuous_id.prodMk continuous_const).tendsto _
    refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
    filter_upwards [hline.eventually hU] with s hs
    exact hread hs hyn
  -- The radial slot from the first kinematic row.
  obtain ⟨pole, -, hdom, hmass, heq⟩ := h.equation (by omega) hδ htI θ y
  let p : FiniteAcousticPoint := (acousticCapBackground pole y
    (acousticPhysicalTensorBackground .outgoing ε J Ω u.height f (t, θ, y)), G [] t ξ)
  have hd : p.speed ≠ 0 := (show p.speed ≠ 0 ∧ _ from hdom).1
  have hbne : mode.b ε p.speed ≠ 0 := finite_graph_normalization_b_ne_zero mode hε hd
  have hkin := (finiteAcousticPhysicalPoint_unweighted_kinematic_rows mode hε α ℓ δ 0 p y (V t ξ)
    (finiteAcousticClockDirections Ω (fun i ↦ G [i] t ξ)) (half_pos u.mass_pos) hmass heq).1
  have hk₁ := (dampingJet_kinematic (J := J) (Ω := Ω) (x := x) u.height_smooth hUx hfx hε).1
  have hrad : dampingRadial ε u.height U f x =
      G [] t ξ 1 - mode.eta ε * ((finiteGraphWeight ε 0)⁻¹ * G [] t ξ (0 : Fin 4).succ.succ) := by
    have h₁ : mode.b ε p.speed * dampingRadial ε u.height U f x = V t ξ 0 := by
      rw [← htime]
      exact hk₁.symm
    have h₂ : V t ξ 0 = mode.b ε p.speed * (G [] t ξ 1 - mode.eta ε *
        ((finiteGraphWeight ε 0)⁻¹ * G [] t ξ (0 : Fin 4).succ.succ)) := by
      refine hkin.trans (congrArg _ ?_)
      change finiteGraphOrdinaryVelocity ε (mode.eta ε) (G [] t ξ 1)
        (fun i ↦ G [] t ξ i.succ.succ) = _
      rw [finiteGraphOrdinaryVelocity]
      ring
    exact mul_left_cancel₀ hbne (h₁.trans h₂)
  rw [dampingArray_eq_readings]
  funext i
  refine Fin.cases h0 (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · change dampingRadial ε u.height U f x + mode.eta ε * acousticPhysicalSectionGradient J Ω Ψ x 0 =
      G [] t ξ 1
    rw [hgrad, hrad, sub_add_cancel]
  · change finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω Ψ x i = G [] t ξ i.succ.succ
    rw [hgrad, mul_inv_cancel_left₀ (dampingWeight_ne_zero hε i)]

/-- Section 6.2 and the limit `δ → 0` in Corollary 6.4: a graph read from the glued section at the
damping `δ` solves the scaled equation at this damping, at times `a < t < D`, for `0 ≤ δ ≤ cap`. -/
theorem DampingCaps.Glued.scaledAcousticGraphRhs_eq_zero {δ : ℝ} {G : List L → ℝ → C(X, Vec)}
    {V : ℝ → C(X, Vec)} (h : C.Glued δ G V) (hr : 2 ≤ r) (hf : ContDiff ℝ ∞ f)
    (hδ : δ ∈ Icc 0 cap) (hb : ContDiff ℝ 2 (base δ)) {U : P → ℝ} {t : ℝ} (ht : t ∈ Ioo a D)
    (θ : ℝ × ℝ) (y : UnitSphere)
    (hU : ∀ᶠ z in 𝓝 ((t, θ, (y : Space)) : P), DampingReads u f G U z) :
    scaledAcousticGraphRhs α ℓ δ (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
      (u.height (t, θ, (y : Space))) y = 0 := by
  have hε := u.eps_pos.ne'
  have hJ : J ≠ 0 := by linarith only [u.radius_large]
  have htI := Ioo_subset_Icc_self ht
  let x : P := (t, θ, (y : Space))
  let ξ : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  let A : P → Vec := dampingArray ε J Ω u.height U f
  have hUx : ContDiffAt ℝ 2 U (u.height x, x.2) := hU.self_of_nhds.1
  have hfx : ContDiffAt ℝ 2 f (u.height x, x.2) := (hf.of_le (by simp)).contDiffAt
  have hA : DifferentiableAt ℝ A x :=
    (hasFDerivAt_dampingArray (J := J) (Ω := Ω) (x := x) u.height_smooth hUx hfx).1
  have hev : ∀ᶠ z : P in 𝓝 x, ∀ hz : ‖z.2.2‖ = 1,
      A z = G [] z.1 (((z.2.1.1 : UnitAddCircle), (z.2.1.2 : UnitAddCircle)),
        ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩) := by
    have hto : ∀ᶠ z : P in 𝓝 x, z.1 ∈ Ioo a D :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hU.eventually_nhds, hto] with z hz hzt hn
    exact h.array_eq hr hf hδ hb hzt z.2.1 ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hn⟩ hz
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hAx : A x = G [] t ξ := hev.self_of_nhds hyn
  have hsec : Tendsto (fun z : E ↦ ((t, z) : P)) (𝓝 (θ, (y : Space))) (𝓝 x) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hline : Tendsto (fun s : ℝ ↦ ((s, θ, (y : Space)) : P)) (𝓝 t) (𝓝 x) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have htime : V t ξ = fderiv ℝ A x (1, (0, 0), 0) :=
    section_time_eq_fderiv u.start_lt htI (h.time t htI) hA
      ((hline.eventually hev).filter_mono nhdsWithin_le_nhds |>.mono fun s hs ↦ hs hyn)
  have hspace (i : Fin 4) : finiteAcousticClockDirections Ω (fun j ↦ G [j] t ξ) i =
      fderiv ℝ A x (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ) := by
    refine finiteAcousticClockDirections_eq_fderiv (g := G [] t) (d := fun j ↦ G [j] t) hJ Ω
      (fun j ↦ ?_) hA (hsec.eventually hev) i
    have h' := h.space t htI [] (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) j 0
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using h'
  obtain ⟨pole, hcap, hdom, hmass, heq⟩ := h.equation (by omega) hδ htI θ y
  rw [show G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = A x from hAx.symm]
    at hdom hmass heq
  rw [show V t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = _ from htime,
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (hspace i)] at heq
  exact (damping_system_iff_scaledAcousticGraphRhs (J := J) (Ω := Ω) (δ := δ) u.height_smooth
    (fun x ↦ (u.height_rate x).ne) pole hUx hfx hε u.radius_eq hcap (half_pos u.mass_pos)
    hdom hmass).mp heq

end NLW
