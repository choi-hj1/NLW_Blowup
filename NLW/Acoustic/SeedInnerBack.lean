module

public import NLW.Acoustic.SeedInnerScale
public import NLW.Acoustic.OuterExactTime
public import NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.ShiftedOuterSystemRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The background of the transition

Sections 4.2 and 4.4: the evolution parameters are related by `s = ε² r`. For a height `h` in the
parameter `s` and a potential the background of the transition at `(r, θ, y)` in a cap is the
diagonal multiple `seedInnerBackground ε` of the background of the outgoing normalization at `(ε² r,
θ, y)`. This includes the connection of the moving section. -/

public section

open Filter Set
open scoped ContDiff

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Dir" => AcousticPhysicalDirection

/-- The change of the evolution parameter, `s = ε² r`. -/
noncomputable def seedInnerClock {ε : ℝ} (hε : ε ≠ 0) : Phys ≃L[ℝ] Phys :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (ε ^ 2) (pow_ne_zero 2 hε))).prodCongr
    (ContinuousLinearEquiv.refl ℝ (Angles × Space))

theorem seedInnerClock_apply {ε : ℝ} (hε : ε ≠ 0) (x : Phys) : seedInnerClock hε x = (ε ^ 2 * x.1, x.2) :=
  Prod.ext (mul_comm _ _) rfl

variable {ε J : ℝ} {Ω : Angles} {h G : Phys → ℝ}

private theorem transitionHeight_eq (hε : ε ≠ 0) (h : Phys → ℝ) :
    outerExactTransitionHeight ε h = h ∘ seedInnerClock hε := funext fun x ↦ by
  rw [Function.comp_apply, seedInnerClock_apply]
  rfl

private theorem fderiv_comp_clock (hε : ε ≠ 0) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Phys → W)
    (x v : Phys) : fderiv ℝ (f ∘ seedInnerClock hε) x v =
      fderiv ℝ f (seedInnerClock hε x) (seedInnerClock hε v) :=
  congrArg (fun T : Phys →L[ℝ] W ↦ T v) ((seedInnerClock hε).comp_right_fderiv (f := f) (x := x))

private theorem clock_tangent (hε : ε ≠ 0) (v : Angles × Space) : seedInnerClock hε ((0, v) : Phys) = (0, v) := by
  rw [seedInnerClock_apply, mul_zero]

private theorem clock_generator (hε : ε ≠ 0) (y : Space) (i : Fin 4) :
    seedInnerClock hε (acousticPhysicalSectionGenerators J Ω y i.succ) =
      acousticPhysicalSectionGenerators J Ω y i.succ := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact clock_tangent hε _
  · exact clock_tangent hε _

/-- The gradients along the section. -/
private theorem gradient_comp_clock (hε : ε ≠ 0) (f : Phys → ℝ) (x : Phys) :
    acousticPhysicalSectionGradient J Ω (f ∘ seedInnerClock hε) x =
      acousticPhysicalSectionGradient J Ω f (seedInnerClock hε x) := funext fun i ↦ by
  have h₁ : (seedInnerClock hε x).2 = x.2 := by rw [seedInnerClock_apply]
  change fderiv ℝ (f ∘ seedInnerClock hε) x _ = fderiv ℝ f _ (acousticPhysicalSectionGenerators J Ω
    (seedInnerClock hε x).2.2 i.succ)
  rw [fderiv_comp_clock, h₁, clock_generator]

/-- The speeds of the height agree. -/
theorem seedInner_heightSpeed (hε : ε ≠ 0) (h : Phys → ℝ) (x : Phys) :
    acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h) x =
      acousticPhysicalHeightSpeed .outgoing ε h (seedInnerClock hε x) := by
  change -(fderiv ℝ (outerExactTransitionHeight ε h) x (1, (0, 0), 0)) / ε ^ 2 =
    -(fderiv ℝ h (seedInnerClock hε x) (1, (0, 0), 0))
  have h₁ : seedInnerClock hε ((1, (0, 0), 0) : Phys) = (ε ^ 2) • ((1, (0, 0), 0) : Phys) := by
    rw [seedInnerClock_apply]
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) ?_)
    · exact (mul_zero _).symm
    · exact (mul_zero _).symm
    · exact (smul_zero _).symm
  rw [transitionHeight_eq hε, fderiv_comp_clock, h₁, map_smul, smul_eq_mul, neg_div,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]

/-- The columns of the frame. -/
private theorem columns_eq (hε : ε ≠ 0) (d : ℝ) (sh : Fin 4 → ℝ) (y : Space) (b : Fin 5) :
    acousticPhysicalSignedColumns .transition ε d sh y b =
      seedInnerColumn ε b • acousticPhysicalSignedColumns .outgoing ε d sh y b := by
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · change (-ε ^ 2 * d)⁻¹ • _ = (ε ^ 2)⁻¹ • (-d)⁻¹ • _
    rw [smul_smul]
    congr 1
    rw [← mul_inv]
    congr 1
    ring
  · exact (one_smul ℝ _).symm

/-- The velocities of the section. -/
private theorem velocity_eq (hε : ε ≠ 0) (d : ℝ) (sh : Fin 4 → ℝ) (y : Space) (u : Dir) :
    seedInnerClock hε (acousticPhysicalSectionVelocity .transition ε J Ω d sh y u) =
      acousticPhysicalSectionVelocity .outgoing ε J Ω d sh y u := by
  have h₁ (mode : FiniteGraphNormalization) : acousticPhysicalSectionVelocity mode ε J Ω d sh y u =
      ∑ b, acousticPhysicalSignedColumns mode ε d sh y b u • acousticPhysicalSectionGenerators J Ω y b := by
    rw [acousticPhysicalSectionVelocity, _root_.sum_apply]
    rfl
  rw [h₁, h₁, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, columns_eq hε]
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · change ((ε ^ 2)⁻¹ * _) • seedInnerClock hε ((1, (0, 0), 0) : Phys) = _
    have h₂ : seedInnerClock hε ((1, (0, 0), 0) : Phys) = (ε ^ 2) • ((1, (0, 0), 0) : Phys) := by
      rw [seedInnerClock_apply]
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) ?_)
      · exact (mul_zero _).symm
      · exact (mul_zero _).symm
      · exact (smul_zero _).symm
    rw [h₂, smul_smul, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hε), one_mul]
    rfl
  · rw [clock_generator]
    change ((1 : ℝ) * _) • _ = _
    rw [one_mul]
    rfl

/-- The connections of the section. -/
private theorem connection_eq (hε : ε ≠ 0) (h : Phys → ℝ) (x : Phys) (b : Fin 5) :
    acousticPhysicalConnection .transition ε J Ω
        (acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h))
        (acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε h)) x b =
      seedInnerColumn ε b • acousticPhysicalConnection .outgoing ε J Ω (acousticPhysicalHeightSpeed .outgoing ε h)
        (acousticPhysicalSectionGradient J Ω h) (seedInnerClock hε x) b := by
  let S := seedInnerClock hε
  let F : Phys → Dir →L[ℝ] ℝ := fun v ↦ acousticPhysicalSignedColumns .outgoing ε
    (acousticPhysicalHeightSpeed .outgoing ε h v) (acousticPhysicalSectionGradient J Ω h v) v.2.2 b
  have hsp : acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h) =
      fun v ↦ acousticPhysicalHeightSpeed .outgoing ε h (S v) := funext (seedInner_heightSpeed hε h)
  have hsh : acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε h) =
      fun v ↦ acousticPhysicalSectionGradient J Ω h (S v) := by
    rw [transitionHeight_eq hε]
    exact funext (gradient_comp_clock hε h)
  have h₂ (v : Phys) : (S v).2.2 = v.2.2 := by
    change (seedInnerClock hε v).2.2 = _
    rw [seedInnerClock_apply]
  have hF : (fun v ↦ acousticPhysicalSignedColumns .transition ε
      (acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h) v)
        (acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε h) v) v.2.2 b) =
      (seedInnerColumn ε b • F) ∘ S := funext fun v ↦ by
    rw [columns_eq hε, hsp, hsh]
    change _ = seedInnerColumn ε b • acousticPhysicalSignedColumns .outgoing ε _ _ (S v).2.2 b
    rw [h₂]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change fderiv ℝ (fun v ↦ acousticPhysicalSignedColumns .transition ε
    (acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h) v)
      (acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε h) v) v.2.2 b) x
        (acousticPhysicalSectionVelocity .transition ε J Ω
          (acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h) x)
            (acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε h) x) x.2.2 u) =
    seedInnerColumn ε b • fderiv ℝ F (S x) (acousticPhysicalSectionVelocity .outgoing ε J Ω
      (acousticPhysicalHeightSpeed .outgoing ε h (S x)) (acousticPhysicalSectionGradient J Ω h (S x)) (S x).2.2 u)
  rw [hF, fderiv_comp_clock, velocity_eq hε, hsp, hsh, h₂, fderiv_const_smul_field]
  rfl

/-- Section 4.2 and Section 4.4, `s = ε² r`: in a cap, the background of the transition for the
height `h (ε² r, ·)` at `(r, θ, y)` is the diagonal multiple of the background of the outgoing
normalization for the height `h` at `(ε² r, θ, y)`. -/
theorem seedInner_capBackground (hε : ε ≠ 0) (h G : Phys → ℝ) (pole : UnitSphere) (r : ℝ) (θ : Angles) (y : Space) :
    acousticCapBackground pole y (acousticPhysicalTensorBackground .transition ε J Ω
        (outerExactTransitionHeight ε h) G (r, (θ, y))) =
      seedInnerBackground ε (acousticCapBackground pole y
        (acousticPhysicalTensorBackground .outgoing ε J Ω h G (ε ^ 2 * r, (θ, y)))) := by
  let S := seedInnerClock hε
  let x : Phys := (r, (θ, y))
  have hx : S x = (ε ^ 2 * r, (θ, y)) := seedInnerClock_apply hε x
  let b₀ : Phys → ℝ := fun z ↦ FiniteGraphNormalization.outgoing.b ε (acousticPhysicalHeightSpeed .outgoing ε h z)
  have hb : (fun z ↦ FiniteGraphNormalization.transition.b ε
      (acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h) z)) = (ε • b₀) ∘ S :=
    funext fun z ↦ by
      rw [seedInner_heightSpeed hε]
      change _ / 2 = ε * (_ / (2 * ε))
      field_simp
      rfl
  have hbt : fderiv ℝ ((ε • b₀) ∘ S) x (1, (0, 0), 0) = ε ^ 3 * fderiv ℝ b₀ (S x) (1, (0, 0), 0) := by
    have h₂ : S ((1, (0, 0), 0) : Phys) = (ε ^ 2) • ((1, (0, 0), 0) : Phys) := by
      change seedInnerClock hε _ = _
      rw [seedInnerClock_apply]
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) ?_)
      · exact (mul_zero _).symm
      · exact (mul_zero _).symm
      · exact (smul_zero _).symm
    rw [fderiv_comp_clock, h₂, map_smul, fderiv_const_smul_field]
    change ε ^ 2 * (ε * fderiv ℝ b₀ (S x) (1, (0, 0), 0)) = _
    ring
  have hbg : acousticPhysicalSectionGradient J Ω ((ε • b₀) ∘ S) x =
      ε • acousticPhysicalSectionGradient J Ω b₀ (S x) := by
    rw [gradient_comp_clock]
    funext i
    change fderiv ℝ (ε • b₀) (S x) _ = ε * fderiv ℝ b₀ (S x) _
    rw [fderiv_const_smul_field]
    rfl
  have hsp := seedInner_heightSpeed hε h x
  have hsh : acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε h) x =
      acousticPhysicalSectionGradient J Ω h (S x) := by
    rw [transitionHeight_eq hε]
    exact gradient_comp_clock hε h x
  rw [← hx]
  change ((((_, _), (acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε h) x, _)),
    ((acousticPhysicalSectionGradient J Ω (fun z ↦ FiniteGraphNormalization.transition.b ε
        (acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h) z)) x,
      fderiv ℝ (fun z ↦ FiniteGraphNormalization.transition.b ε
        (acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h) z)) x (1, (0, 0), 0)),
      ((fun i j a ↦ acousticPhysicalConnection .transition ε J Ω
        (acousticPhysicalHeightSpeed .transition ε (outerExactTransitionHeight ε h))
          (acousticPhysicalSectionGradient J Ω (outerExactTransitionHeight ε h)) x a
            (acousticCapPhysicalDirections pole y i) (acousticCapPhysicalDirections pole y j)), _))), _) = _
  rw [hb, hbt, hbg, hsh]
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext hsp ?_) rfl) (Prod.ext rfl (Prod.ext ?_ rfl))) ?_
  · change outerExactTransitionHeight ε h x = h (S x)
    rw [transitionHeight_eq hε]
    rfl
  · funext i j a
    change acousticPhysicalConnection .transition ε J Ω _ _ x a _ _ = seedInnerColumn ε a * _
    rw [connection_eq hε]
    rfl
  · have hq : ((outerExactTransitionHeight ε h x, x.2) : Phys) = (h (S x), (S x).2) := by
      refine Prod.ext ?_ ?_
      · rw [transitionHeight_eq hε]
        rfl
      · rw [hx]
    change ((acousticCapComparisonFirst pole y (acousticPhysicalProfileDifferential ε J Ω G
        (outerExactTransitionHeight ε h x, x.2)), acousticCapComparisonSecond pole y
          (acousticPhysicalProfileHessian ε J Ω G (outerExactTransitionHeight ε h x, x.2))), (1 : ℝ)) = _
    rw [hq]
    rfl

/-- The same identity for the background read at a retraction to a cap. -/
theorem seedInner_capBackground_retract (hε : ε ≠ 0) (h G : Phys → ℝ) (pole : UnitSphere) (ρ : Space → UnitSphere) :
    outerExactCapBackground .transition ε J Ω (outerExactTransitionHeight ε h) G pole ρ =
      fun z ↦ seedInnerBackground ε (outerExactCapBackground .outgoing ε J Ω h G pole ρ (ε ^ 2 * z.1, z.2)) :=
  funext fun z ↦ seedInner_capBackground hε h G pole z.1 z.2.1 (ρ z.2.2 : Space)

end NLW
