module

public import NLW.Acoustic.SeedTaperCover
public import NLW.Acoustic.OuterDampingAmbient
public import NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import NLW.Angular.ChartSourceJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families of the layer algebra as functions on the section

Section 4.2. A family of functions on the charts with translated angles is read as a function of the
evolution parameter, of the two angles of period one and of the direction. The derivatives in the
letters of Section 6.2 (the evolution parameter, the two angles, and the three rotations divided by
the radius over `ε`) of such a function are read from families of the same algebra: the radial
derivative, `2 π` times the derivatives in the angles, and the scaled rotations of the charts. Hence
the words have the bounds of the algebra, for all radii. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The chart coordinates of a point of the section; the first coordinate is unchanged. -/
@[expose] def seedInnerChart (k : K) (z : Phys) : Lift :=
  ((z.1, A.coverPosition k z.2.2),
    (2 * Real.pi) • z.2.1 + (A.shear / A.eps (A.base k)) • A.coverPosition k z.2.2)

/-- The points of the section over an interval whose direction is not zero and belongs to a chart
after normalization. -/
@[expose] def seedInnerDom (k : K) (I : Set ℝ) : Set Phys :=
  {z | z.1 ∈ I ∧ z.2.2 ≠ 0 ∧ A.radius (A.base k) • (sphereNormalize z.2.2 : Space) ∈
    frameChartHemisphere (A.center k) (A.radius (A.base k)) ∧ A.coverPosition k z.2.2 ∈ A.disk k}

/-- The family of the derivative in one letter. -/
@[expose] def seedInnerLetter (l : MixedLetter) (F : K → Lift → ℝ) : K → Lift → ℝ :=
  match l with
  | none => seedTaperDir ((1, 0), 0) F
  | some (.inl i) => fun k q ↦ 2 * Real.pi * seedTaperDir (0, if i = 0 then (1, 0) else (0, 1)) F k q
  | some (.inr i) => A.rot (i, i + 1) F

/-- The family of a word of derivatives. -/
@[expose] def seedInnerWord (F : K → Lift → ℝ) : List MixedLetter → K → Lift → ℝ
  | [] => F
  | l :: w => A.seedInnerLetter l (seedInnerWord F w)

variable {A} {F : K → Lift → ℝ} {k : K} {I : Set ℝ} {z : Phys}

theorem Good.seedInner_letter (hF : A.Good F) (l : MixedLetter) : A.Good (A.seedInnerLetter l F) :=
  match l with
  | none => hF.dirR
  | some (.inl _) => (Good.const (A := A) (2 * Real.pi)).mul (hF.dirF _)
  | some (.inr i) => hF.rot (i, i + 1)

theorem Good.seedInner_word (hF : A.Good F) (w : List MixedLetter) : A.Good (A.seedInnerWord F w) := by
  induction w with
  | nil => exact hF
  | cons l w ih => exact ih.seedInner_letter l

private theorem ne_zero_of_mem (hz : z ∈ A.seedInnerDom k I) : z.2.2 ≠ 0 := hz.2.1

private theorem proj_zero (p : UnitSphere) : frameProjection p (0 : Space) = 0 := by
  rw [← frameProjectionCLM_apply, map_zero]

private theorem continuousAt_position (hz : z ∈ A.seedInnerDom k I) :
    ContinuousAt (fun x : Phys ↦ A.coverPosition k x.2.2) z :=
  (contDiffAt_coverPosition k (ne_zero_of_mem hz)).continuousAt.comp (f := fun x : Phys ↦ x.2.2)
    continuous_snd.snd.continuousAt

theorem isOpen_seedInnerDom (hI : IsOpen I) : IsOpen (A.seedInnerDom k I) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  have hz₀ := ne_zero_of_mem hz
  have hn : ContinuousAt (fun x : Phys ↦ (sphereNormalize x.2.2 : Space)) z :=
    (hasFDerivAt_sphereNormalize hz₀).continuousAt.comp (f := fun x : Phys ↦ x.2.2)
      continuous_snd.snd.continuousAt
  have hc : ContinuousAt (fun x : Phys ↦ sphereFrame (A.center k)
      (A.radius (A.base k) • (sphereNormalize x.2.2 : Space)) 2) z := by
    have h : Continuous fun x : Space ↦ sphereFrame (A.center k) (A.radius (A.base k) • x) 2 := by fun_prop
    exact h.continuousAt.comp (f := fun x : Phys ↦ (sphereNormalize x.2.2 : Space)) hn
  filter_upwards [continuous_fst.continuousAt.eventually (hI.mem_nhds hz.1),
    continuous_snd.snd.continuousAt.eventually (isOpen_ne.mem_nhds hz₀),
    hc.eventually (lt_mem_nhds hz.2.2.1.2),
    (continuousAt_position hz).eventually ((A.disk_open k).mem_nhds hz.2.2.2)] with x h₁ h₂ h₃ h₄
  refine ⟨h₁, h₂, ⟨?_, h₃⟩, h₄⟩
  rw [norm_smul, Real.norm_of_nonneg (A.radius_pos _).le,
    mem_sphere_zero_iff_norm.mp (sphereNormalize x.2.2).2, mul_one]

theorem seedInnerChart_mem (hI : I ⊆ Ioo (A.lo k) A.hi) (hz : z ∈ A.seedInnerDom k I) :
    A.seedInnerChart k z ∈ A.dom k := ⟨⟨hI hz.1, hz.2.2.2⟩, mem_univ _⟩

theorem point_seedInnerChart (hz : z ∈ A.seedInnerDom k I) :
    A.point k (A.seedInnerChart k z).1.2 = sphereNormalize z.2.2 := A.point_projection hz.2.2.1

theorem contDiffAt_seedInnerChart (hz : z.2.2 ≠ 0) : ContDiffAt ℝ ∞ (A.seedInnerChart k) z := by
  have hy : ContDiffAt ℝ ∞ (fun x : Phys ↦ A.coverPosition k x.2.2) z :=
    (contDiffAt_coverPosition k hz).comp (f := fun x : Phys ↦ x.2.2) z contDiffAt_snd.snd
  exact (contDiffAt_fst.prodMk hy).prodMk
    ((contDiffAt_snd.fst.const_smul (2 * Real.pi)).add (hy.const_smul _))

/-- The derivative of the chart coordinates in a direction which is tangent to the sphere. -/
private theorem fderiv_chart (hz : z.2.2 ≠ 0) (r : ℝ) (θ : Angles) {w : Space} (hw : ⟪z.2.2, w⟫ = 0) :
    fderiv ℝ (A.seedInnerChart k) z (r, θ, w) =
      ((r, A.radius (A.base k) • frameProjection (A.center k) (‖z.2.2‖⁻¹ • w)),
        (2 * Real.pi) • θ + (A.shear / A.eps (A.base k)) • A.radius (A.base k) •
          frameProjection (A.center k) (‖z.2.2‖⁻¹ • w)) := by
  have hx : HasFDerivAt (fun q : Phys ↦ q.2.2) ((ContinuousLinearMap.snd ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) z :=
    ((ContinuousLinearMap.snd ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))).hasFDerivAt
  have hθ : HasFDerivAt (fun q : Phys ↦ q.2.1) ((ContinuousLinearMap.fst ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) z :=
    ((ContinuousLinearMap.fst ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))).hasFDerivAt
  have hn := HasFDerivAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space))
    (f := fun q : Phys ↦ q.2.2) z (hasFDerivAt_sphereNormalize hz) hx
  have hy : HasFDerivAt (fun q : Phys ↦ A.coverPosition k q.2.2) _ z :=
    (frameProjectionCLM (A.center k)).hasFDerivAt.comp z (hn.const_smul (A.radius (A.base k)))
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk hy).prodMk
    ((hθ.const_smul (2 * Real.pi)).add (hy.const_smul (A.shear / A.eps (A.base k))))
  have hyw : frameProjectionCLM (A.center k) (A.radius (A.base k) • ((‖z.2.2‖⁻¹ •
      (ContinuousLinearMap.id ℝ Space - (innerSL ℝ (sphereNormalize z.2.2 : Space)).smulRight
        (sphereNormalize z.2.2 : Space))) w)) =
          A.radius (A.base k) • frameProjection (A.center k) (‖z.2.2‖⁻¹ • w) := by
    have h₀ : ⟪(sphereNormalize z.2.2 : Space), w⟫ = 0 := by
      rw [coe_sphereNormalize_of_ne_zero hz, real_inner_smul_left, hw, mul_zero]
    change frameProjectionCLM (A.center k) (A.radius (A.base k) • (‖z.2.2‖⁻¹ •
      (w - ⟪(sphereNormalize z.2.2 : Space), w⟫ • (sphereNormalize z.2.2 : Space)))) = _
    rw [h₀, zero_smul, sub_zero, map_smul]
    rfl
  refine (DFunLike.congr_fun h.fderiv (r, θ, w)).trans ?_
  exact Prod.ext (Prod.ext rfl hyw)
    (congrArg (fun y ↦ (2 * Real.pi) • θ + (A.shear / A.eps (A.base k)) • y) hyw)

private theorem inner_rotation (x : Space) (i : Fin 3) :
    ⟪x, x i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) - x (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i⟫ = 0 := by
  have h (j : Fin 3) : ⟪x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫ = x j := by
    rw [real_inner_comm, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h, h, mul_comm, sub_self]

/-- The derivative in one letter of a function which is read from a family on an open set, at the
points where the family is differentiable. -/
theorem seedInner_letter_eq {f : Phys → ℝ} {U : Set Phys} (hU : IsOpen U) (hUd : U ⊆ A.seedInnerDom k I)
    (hF : ∀ z ∈ U, DifferentiableAt ℝ (F k) (A.seedInnerChart k z))
    (hf : EqOn f (F k ∘ A.seedInnerChart k) U) {J : ℝ}
    (hJ : A.eps (A.base k) * J = A.radius (A.base k)) (l : MixedLetter) :
    EqOn (fun z ↦ fderiv ℝ f z (dampingVelocity J l z)) (A.seedInnerLetter l F k ∘ A.seedInnerChart k)
      U := fun z hzU ↦ by
  have hz := hUd hzU
  have hz₀ := ne_zero_of_mem hz
  have hc := (contDiffAt_seedInnerChart (A := A) (k := k) hz₀).differentiableAt (by simp)
  have hFd := hF z hzU
  have h₁ : fderiv ℝ f z = (fderiv ℝ (F k) (A.seedInnerChart k z)).comp (fderiv ℝ (A.seedInnerChart k) z) :=
    ((hf.eventuallyEq_of_mem (hU.mem_nhds hzU)).fderiv_eq).trans
      (hFd.hasFDerivAt.comp z hc.hasFDerivAt).fderiv
  change fderiv ℝ f z (dampingVelocity J l z) = A.seedInnerLetter l F k (A.seedInnerChart k z)
  rw [h₁, ContinuousLinearMap.comp_apply]
  have h0 : ⟪z.2.2, (0 : Space)⟫ = 0 := inner_zero_right _
  rcases l with _ | i | i
  · change fderiv ℝ (F k) _ (fderiv ℝ (A.seedInnerChart k) z (1, (0 : Angles), (0 : Space))) = _
    rw [fderiv_chart hz₀ 1 0 h0]
    refine congrArg (fderiv ℝ (F k) (A.seedInnerChart k z)) (Prod.ext (Prod.ext rfl ?_) ?_)
    · rw [smul_zero, proj_zero, smul_zero]
    · rw [smul_zero, proj_zero, smul_zero, smul_zero, smul_zero, zero_add]
  · change fderiv ℝ (F k) _ (fderiv ℝ (A.seedInnerChart k) z ((0 : ℝ), tracePhaseVelocity i, (0 : Space))) =
      2 * Real.pi * fderiv ℝ (F k) (A.seedInnerChart k z) (0, if i = 0 then (1, 0) else (0, 1))
    rw [fderiv_chart hz₀ 0 _ h0, ← smul_eq_mul (2 * Real.pi), ← map_smul]
    refine congrArg (fderiv ℝ (F k) (A.seedInnerChart k z)) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · exact (mul_zero _).symm
    · rw [smul_zero, proj_zero, smul_zero]
      exact (smul_zero _).symm
    · rw [smul_zero, proj_zero, smul_zero, smul_zero, add_zero]
      rfl
  · let rv (x : Space) : Space := x i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
      x (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i
    have hsm (c : ℝ) (x : Space) : rv (c • x) = c • rv x := by
      change (c * x i) • _ - (c * x (i + 1)) • _ = c • (x i • _ - x (i + 1) • _)
      rw [smul_sub, smul_smul, smul_smul]
    have hw : ⟪z.2.2, J⁻¹ • rv z.2.2⟫ = 0 := by
      rw [real_inner_smul_right, inner_rotation, mul_zero]
    have hε := (A.eps_pos (A.base k)).ne'
    have hJ₀ : J ≠ 0 := fun h ↦ (A.radius_pos (A.base k)).ne' (by rw [← hJ, h, mul_zero])
    have hy : A.radius (A.base k) • frameProjection (A.center k) (‖z.2.2‖⁻¹ • J⁻¹ • rv z.2.2) =
        A.eps (A.base k) • A.frame (i, i + 1) k (A.seedInnerChart k z) := by
      have h₂ : A.frame (i, i + 1) k (A.seedInnerChart k z) =
          frameProjection (A.center k) (rv (sphereNormalize z.2.2 : Space)) := by
        rw [← point_seedInnerChart hz]
        rfl
      rw [h₂, coe_sphereNormalize_of_ne_zero hz₀, hsm, smul_comm ‖z.2.2‖⁻¹ J⁻¹,
        ← frameProjectionCLM_apply, map_smul, smul_smul, ← hJ, mul_assoc, mul_inv_cancel₀ hJ₀, mul_one,
        frameProjectionCLM_apply]
    change fderiv ℝ (F k) _ (fderiv ℝ (A.seedInnerChart k) z ((0 : ℝ), (0 : Angles), J⁻¹ • rv z.2.2)) =
      fderiv ℝ (F k) (A.seedInnerChart k z) ((0, A.eps (A.base k) • A.frame (i, i + 1) k (A.seedInnerChart k z)),
        A.shear • A.frame (i, i + 1) k (A.seedInnerChart k z))
    rw [fderiv_chart hz₀ 0 0 hw, hy, smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hε]

/-- The families of the letters are smooth where the family is. -/
theorem contDiffAt_seedInnerLetter {p : Lift} (hp : p.1.2 ∈ A.disk k) (hF : ContDiffAt ℝ ∞ (F k) p) (l : MixedLetter) :
    ContDiffAt ℝ ∞ (A.seedInnerLetter l F k) p := by
  have h₁ (d : Lift) : ContDiffAt ℝ ∞ (fun p ↦ fderiv ℝ (F k) p d) p :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  rcases l with _ | i | i
  · exact h₁ _
  · exact contDiffAt_const.mul (h₁ _)
  · exact contDiffAt_rot hF hp _

theorem contDiffAt_seedInnerWord {p : Lift} (hp : p.1.2 ∈ A.disk k) (hF : ContDiffAt ℝ ∞ (F k) p) (w : List MixedLetter) :
    ContDiffAt ℝ ∞ (A.seedInnerWord F w k) p := by
  induction w with
  | nil => exact hF
  | cons l w ih => exact contDiffAt_seedInnerLetter hp ih l

/-- The words of a function which is read from a family on an open set, at the points where the
family is smooth, are read from the families of the words. -/
theorem seedInner_word_eq_of_smooth {f : Phys → ℝ} {U : Set Phys} (hU : IsOpen U) (hUd : U ⊆ A.seedInnerDom k I)
    (hF : ∀ z ∈ U, ContDiffAt ℝ ∞ (F k) (A.seedInnerChart k z)) (hf : EqOn f (F k ∘ A.seedInnerChart k) U)
    {J : ℝ} (hJ : A.eps (A.base k) * J = A.radius (A.base k)) (w : List MixedLetter) :
    EqOn (dampingAmbientWord J f w) (A.seedInnerWord F w k ∘ A.seedInnerChart k) U := by
  induction w with
  | nil => exact hf
  | cons l w ih =>
    exact seedInner_letter_eq hU hUd (fun z hz ↦ (contDiffAt_seedInnerWord (hUd hz).2.2.2 (hF z hz) w).differentiableAt
      (by simp)) ih hJ l

/-- The words of a function which is read from a family of the algebra on an open set are read from
the families of the words. -/
theorem seedInner_word_eq {f : Phys → ℝ} (hF : A.Good F) {U : Set Phys} (hU : IsOpen U)
    (hUd : U ⊆ A.seedInnerDom k I) (hIs : I ⊆ Ioo (A.lo k) A.hi) (hf : EqOn f (F k ∘ A.seedInnerChart k) U)
    {J : ℝ} (hJ : A.eps (A.base k) * J = A.radius (A.base k)) (w : List MixedLetter) :
    EqOn (dampingAmbientWord J f w) (A.seedInnerWord F w k ∘ A.seedInnerChart k) U :=
  seedInner_word_eq_of_smooth hU hUd (fun _ hz ↦ hF.reg.contDiffAt (seedInnerChart_mem hIs (hUd hz))) hf hJ w

end SeedTaperAtlas

end NLW
