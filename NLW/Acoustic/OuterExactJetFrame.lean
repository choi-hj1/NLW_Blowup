module

public import NLW.Acoustic.OuterExactTwoJet
public import NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactTwoJet
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The scaled two-jet through derivatives at fixed height

Section 6.2, for (6.9). The scaled first and second derivatives of a function of the height, the
angles and the direction in the frame of a cap are linear in its derivatives of order one and two
along `∂_κ`, the two time angles and the three rotations divided by `J`. The coefficients are
products of fixed functions of the direction and at most two factors `ε⁻¹`.

The results summarized here hold under the hypotheses of `outerExactDifferential_eq` and
`outerExactHessian_eq`.
-/

public section

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "Angles" => ℝ × ℝ

/-- The components of the scaled directions of a cap along the derivatives at fixed height,
without their factors `ε⁻¹`: the radial direction, the clock and the two angular directions. -/
def outerExactJetCoeff (Ω : Angles) (p : UnitSphere) (i : Fin 4) (j : MixedLetter) (y : Space) : ℝ :=
  match j with
  | none => if i = 0 then 1 else 0
  | some (.inl k) => if i = 1 then (if k = 0 then Ω.1 else Ω.2) else 0
  | some (.inr l) => Fin.cases 0 (Fin.cases 0 fun m ↦ acousticCapRotationCoordinates p y m l) i

/-- The factor `ε⁻¹` of all directions but the radial one. -/
def outerExactJetScale (ε : ℝ) (i : Fin 4) : ℝ := if i = 0 then 1 else ε⁻¹

/-- The components of the bracket of two rotations along the rotations. -/
def outerExactJetBracket (l l' m : Fin 3) (y : Space) : ℝ :=
  ⟪acousticOuterRotationVector y l,
    acousticOuterRotationVector (acousticOuterRotationVector y m) l'⟫_ℝ

variable {ε J : ℝ} {Ω : Angles} {p : UnitSphere} {f : Phys → ℝ}

private theorem velocity_inr (J : ℝ) (l : Fin 3) (q : Phys) :
    dampingVelocity J (some (.inr l)) q = (0, (0, J⁻¹ • acousticOuterRotationVector q.2.2 l)) := rfl

/-- The scaled directions of a cap along the derivatives at fixed height. -/
private theorem directions_eq {r : ℝ} (κ : ℝ) (θ : Angles) (y : UnitSphere)
    (hy : (y : Space) ∈ acousticSphericalCap p r) (i : Fin 4) :
    acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections p (y : Space) i) =
      ∑ j : MixedLetter, (outerExactJetScale ε i * outerExactJetCoeff Ω p i j y) •
        dampingVelocity J j ((κ, (θ, (y : Space))) : Phys) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_two]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun m ↦ ?_) i) i
  · simp [outerExactJetCoeff, outerExactJetScale, acousticPhysicalProfileDirections, dampingVelocity,
      acousticPhysicalAngularProjection]
  · have h (l : Fin 3) : outerExactJetCoeff Ω p 1 (some (.inr l)) y = 0 := rfl
    change acousticPhysicalProfileDirections ε J Ω ((0, 1), 0) = _
    simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl, h]
    ext <;> simp [outerExactJetCoeff, outerExactJetScale, acousticPhysicalProfileDirections,
      dampingVelocity, acousticPhysicalAngularProjection, flowVelocity, tracePhaseVelocity]
  · let i₀ : Fin 4 := m.succ.succ
    have h₀ : i₀ ≠ 0 := Fin.succ_ne_zero _
    have h₁ : i₀ ≠ 1 := by
      intro h
      have := congrArg Fin.val h
      simp [i₀] at this
    have c₀ : outerExactJetCoeff Ω p i₀ none y = 0 := ite_eq_right h₀
    have c₁ (k : Fin 2) : outerExactJetCoeff Ω p i₀ (some (.inl k)) y = 0 := ite_eq_right h₁
    have c₂ (l : Fin 3) : outerExactJetCoeff Ω p i₀ (some (.inr l)) y =
        acousticCapRotationCoordinates p y m l := rfl
    have hs : outerExactJetScale ε i₀ = ε⁻¹ := ite_eq_right h₀
    have hres := acousticCapRotationCoordinates_resolve p y hy J m
    have hsum : ∑ l, (ε⁻¹ * acousticCapRotationCoordinates p y m l) •
        ((0, (0, J⁻¹ • acousticOuterRotationVector (y : Space) l)) : Phys) =
          (0, (0, ε⁻¹ • (J⁻¹ • acousticCapFrame p y m))) := by
      rw [← hres, Finset.smul_sum]
      refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) ?_)
      simp [Prod.snd_sum, mul_smul]
    change acousticPhysicalProfileDirections ε J Ω ((0, 0), acousticCapFrame p y m) = _
    simp only [show (m.succ.succ : Fin 4) = i₀ from rfl, c₀, c₁, c₂, hs, velocity_inr, mul_zero,
      zero_smul, zero_add]
    refine Eq.trans ?_ hsum.symm
    refine Prod.ext (by simp [acousticPhysicalProfileDirections]) (Prod.ext ?_ ?_)
    · simp [acousticPhysicalProfileDirections]
    · simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, mul_smul]
      exact smul_comm _ _ _

/-- The first scaled derivatives through the derivatives at fixed height. -/
theorem outerExactDifferential_eq {r : ℝ} (κ : ℝ) (θ : Angles) (y : UnitSphere)
    (hy : (y : Space) ∈ acousticSphericalCap p r) (i : Fin 4) :
    acousticPhysicalProfileDifferential ε J Ω f (κ, (θ, (y : Space)))
        (acousticCapPhysicalDirections p (y : Space) i) =
      ∑ j : MixedLetter, (outerExactJetScale ε i * outerExactJetCoeff Ω p i j y) *
        dampingAmbientWord J f [j] (κ, (θ, (y : Space))) := by
  change fderiv ℝ f _ (acousticPhysicalProfileDirections ε J Ω _) = _
  rw [directions_eq κ θ y hy i, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _

private theorem rotation_add_smul (l : Fin 3) (v w : Space) (c : ℝ) :
    acousticOuterRotationVector (v + c • w) l =
      acousticOuterRotationVector v l + c • acousticOuterRotationVector w l := by
  simp only [acousticOuterRotationVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  module

/-- A rotation as a linear map. -/
private def rotationMap (l : Fin 3) : Space →ₗ[ℝ] Space where
  toFun v := acousticOuterRotationVector v l
  map_add' v w := by simpa using rotation_add_smul l v w 1
  map_smul' c v := by
    have h := rotation_add_smul l 0 v c
    have h₀ : acousticOuterRotationVector (0 : Space) l = 0 := by simp [acousticOuterRotationVector]
    rw [zero_add, h₀, zero_add] at h
    exact h

/-- The derivative of the velocity of a letter. -/
private def velocityMap (J : ℝ) (j : MixedLetter) : Phys →ₗ[ℝ] Phys :=
  match j with
  | none => 0
  | some (.inl _) => 0
  | some (.inr l) => (LinearMap.inr ℝ ℝ (Angles × Space)).comp ((LinearMap.inr ℝ Angles Space).comp
      ((J⁻¹ • rotationMap l).comp ((LinearMap.snd ℝ Angles Space).comp
        (LinearMap.snd ℝ ℝ (Angles × Space)))))

private theorem fderiv_velocity (J : ℝ) (j : MixedLetter) (q v : Phys) :
    fderiv ℝ (dampingVelocity J j) q v = velocityMap J j v := by
  rcases j with _ | j | l
  · change fderiv ℝ (fun _ : Phys ↦ ((1, 0) : Phys)) q v = 0
    simp
  · change fderiv ℝ (fun _ : Phys ↦ ((0, (tracePhaseVelocity j, 0)) : Phys)) q v = 0
    simp
  · have h : dampingVelocity J (some (.inr l)) =
        (LinearMap.toContinuousLinearMap (velocityMap J (some (.inr l))) : Phys → Phys) := by
      funext z
      rfl
    rw [h, ContinuousLinearMap.fderiv]
    rfl

/-- A word of two letters as a second derivative and a first one. -/
private theorem word_two_eq {q : Phys} (hf : ContDiffAt ℝ 2 f q) (j l : MixedLetter) :
    dampingAmbientWord J f [j, l] q = fderiv ℝ (fderiv ℝ f) q (dampingVelocity J j q)
      (dampingVelocity J l q) + fderiv ℝ f q (velocityMap J l (dampingVelocity J j q)) := by
  have h₁ : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (dampingVelocity J l) q :=
    ((contDiff_dampingVelocity J l (n := 1)).differentiable (by simp)) q
  change fderiv ℝ (fun z ↦ fderiv ℝ f z (dampingVelocity J l z)) q (dampingVelocity J j q) = _
  rw [(h₁.hasFDerivAt.clm_apply h₂.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [fderiv_velocity]
  exact add_comm _ _

private theorem inner_rotation_antisymm (l : Fin 3) (v w : Space) :
    ⟪v, acousticOuterRotationVector w l⟫_ℝ = -⟪acousticOuterRotationVector v l, w⟫_ℝ := by
  simp only [acousticOuterRotationVector, PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases l <;> simp [EuclideanSpace.basisFun_apply]

/-- The second scaled derivatives through the derivatives at fixed height. The brackets of the
rotations have one factor `J⁻¹`. -/
theorem outerExactHessian_eq (hJ : J ≠ 0) {r : ℝ} (κ : ℝ) (θ : Angles) (y : UnitSphere)
    (hy : (y : Space) ∈ acousticSphericalCap p r) (hf : ContDiffAt ℝ 2 f (κ, (θ, (y : Space))))
    (i k : Fin 4) :
    acousticPhysicalProfileHessian ε J Ω f (κ, (θ, (y : Space)))
        (acousticCapPhysicalDirections p (y : Space) i) (acousticCapPhysicalDirections p (y : Space) k) =
      ∑ j : MixedLetter, ∑ l : MixedLetter,
        ((outerExactJetScale ε i * outerExactJetCoeff Ω p i j y) *
          (outerExactJetScale ε k * outerExactJetCoeff Ω p k l y)) *
            dampingAmbientWord J f [j, l] (κ, (θ, (y : Space))) -
      ∑ l' : Fin 3, (∑ l : Fin 3, ∑ m : Fin 3,
        (outerExactJetScale ε k * outerExactJetCoeff Ω p k (some (.inr l)) y) *
          (outerExactJetScale ε i * outerExactJetCoeff Ω p i (some (.inr m)) y) *
            (J⁻¹ * outerExactJetBracket l' l m y)) *
              dampingAmbientWord J f [some (.inr l')] (κ, (θ, (y : Space))) := by
  let q : Phys := (κ, (θ, (y : Space)))
  let c (i : Fin 4) (j : MixedLetter) : ℝ := outerExactJetScale ε i * outerExactJetCoeff Ω p i j y
  let V (i : Fin 4) : Phys :=
    acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections p (y : Space) i)
  have hV (i : Fin 4) : V i = ∑ j, c i j • dampingVelocity J j q := directions_eq κ θ y hy i
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  -- The spatial part of a direction and the bracket term.
  have hVs (i : Fin 4) : (V i).2.2 = (ε * J)⁻¹ • (acousticCapPhysicalDirections p (y : Space) i).2 := rfl
  have hVr (i : Fin 4) : (V i).2.2 =
      ∑ m, (c i (some (.inr m)) * J⁻¹) • acousticOuterRotationVector (y : Space) m := by
    rw [hV, Fintype.sum_option, Fintype.sum_sum_type]
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd]
    have h₀ : (dampingVelocity J none q).2.2 = 0 := rfl
    have h₁ (k : Fin 2) : (dampingVelocity J (some (.inl k)) q).2.2 = 0 := rfl
    have h₂ (m : Fin 3) : (dampingVelocity J (some (.inr m)) q).2.2 =
        J⁻¹ • acousticOuterRotationVector (y : Space) m := rfl
    simp only [h₀, h₁, h₂, smul_zero, Finset.sum_const_zero, zero_add, mul_smul]
  let u : Space := ∑ l, (c k (some (.inr l)) * J⁻¹) • acousticOuterRotationVector (V i).2.2 l
  have hu : ∑ l : MixedLetter, c k l • velocityMap J l (V i) = (0, (0, u)) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have h₀ : velocityMap J none (V i) = 0 := rfl
    have h₁ (k : Fin 2) : velocityMap J (some (.inl k)) (V i) = 0 := rfl
    have h₂ (l : Fin 3) : velocityMap J (some (.inr l)) (V i) =
        (0, (0, J⁻¹ • acousticOuterRotationVector (V i).2.2 l)) := rfl
    simp only [h₀, h₁, h₂, smul_zero, Finset.sum_const_zero, zero_add, u]
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) ?_)
    simp [Prod.snd_sum, mul_smul]
  -- The radial component of the bracket term cancels the normal term of the covariant derivative.
  have hyu : ⟪(y : Space), u⟫_ℝ = -(((ε * J)⁻¹) ^ 2 *
      ⟪(acousticCapPhysicalDirections p (y : Space) i).2,
        (acousticCapPhysicalDirections p (y : Space) k).2⟫_ℝ) := by
    have h₁ : ⟪(y : Space), u⟫_ℝ = -⟪(V k).2.2, (V i).2.2⟫_ℝ := by
      rw [hVr k]
      simp only [u, inner_sum, sum_inner, inner_smul_left, inner_smul_right, inner_rotation_antisymm,
        conj_trivial, mul_neg, Finset.sum_neg_distrib]
    rw [h₁, hVs, hVs, inner_smul_left, inner_smul_right, real_inner_comm]
    simp only [conj_trivial]
    ring
  have hru (l' : Fin 3) : ⟪acousticOuterRotationVector (y : Space) l', u⟫_ℝ =
      ∑ l, ∑ m, c k (some (.inr l)) * c i (some (.inr m)) *
        (J⁻¹ * (J⁻¹ * outerExactJetBracket l' l m y)) := by
    simp only [u, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : acousticOuterRotationVector (V i).2.2 l =
        ∑ m, (c i (some (.inr m)) * J⁻¹) •
          acousticOuterRotationVector (acousticOuterRotationVector (y : Space) m) l := by
      rw [hVr i]
      exact (map_sum (rotationMap l) _ _).trans (Finset.sum_congr rfl fun m _ ↦ map_smul _ _ _)
    rw [hl, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_right]
    simp only [outerExactJetBracket]
    ring
  have hres : u = ⟪(y : Space), u⟫_ℝ • (y : Space) +
      ∑ l', ⟪acousticOuterRotationVector (y : Space) l', u⟫_ℝ • acousticOuterRotationVector (y : Space) l' := by
    rw [acoustic_outer_rotation_resolution, hyn, one_pow, one_smul]
    abel
  have hDu : fderiv ℝ f q (0, (0, u)) = ⟪(y : Space), u⟫_ℝ * fderiv ℝ f q (0, (0, 0), (y : Space)) +
      ∑ l', (J * ⟪acousticOuterRotationVector (y : Space) l', u⟫_ℝ) *
        dampingAmbientWord J f [some (.inr l')] q := by
    let T : Space →ₗ[ℝ] ℝ := (fderiv ℝ f q).toLinearMap.comp
      ((LinearMap.inr ℝ ℝ (Angles × Space)).comp (LinearMap.inr ℝ Angles Space))
    have hT (v : Space) : T v = fderiv ℝ f q (0, (0, v)) := rfl
    have hw (l' : Fin 3) : T (acousticOuterRotationVector (y : Space) l') =
        J * dampingAmbientWord J f [some (.inr l')] q := by
      have h : dampingAmbientWord J f [some (.inr l')] q =
          T (J⁻¹ • acousticOuterRotationVector (y : Space) l') := rfl
      rw [h, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hJ]
    change T u = ⟪(y : Space), u⟫_ℝ * T (y : Space) + _
    conv_lhs => rw [hres]
    rw [map_add, map_smul, map_sum, smul_eq_mul]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun l' _ ↦ ?_)
    rw [map_smul, smul_eq_mul, hw]
    ring
  -- The second derivative along the two directions.
  have hD₂ : fderiv ℝ (fderiv ℝ f) q (V i) (V k) =
      ∑ j, ∑ l, (c i j * c k l) * dampingAmbientWord J f [j, l] q - fderiv ℝ f q (0, (0, u)) := by
    have h₁ : fderiv ℝ f q (0, (0, u)) = ∑ j, ∑ l, (c i j * c k l) *
        fderiv ℝ f q (velocityMap J l (dampingVelocity J j q)) := by
      rw [← hu, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, hV i, map_sum, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul]
      ring
    have h₂ : fderiv ℝ (fderiv ℝ f) q (V i) (V k) = ∑ j, ∑ l, (c i j * c k l) *
        fderiv ℝ (fderiv ℝ f) q (dampingVelocity J j q) (dampingVelocity J l q) := by
      have ha : fderiv ℝ (fderiv ℝ f) q (V i) =
          ∑ j, c i j • fderiv ℝ (fderiv ℝ f) q (dampingVelocity J j q) := by
        rw [hV i, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
      rw [ha, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, hV k, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      exact (mul_assoc _ _ _).symm
    rw [h₁, h₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [word_two_eq hf]
    ring
  have hHess : acousticPhysicalProfileHessian ε J Ω f q (acousticCapPhysicalDirections p (y : Space) i)
      (acousticCapPhysicalDirections p (y : Space) k) = fderiv ℝ (fderiv ℝ f) q (V i) (V k) -
        ((ε * J)⁻¹ ^ 2 * fderiv ℝ f q (0, (0, 0), (y : Space))) *
          ⟪(acousticCapPhysicalDirections p (y : Space) i).2,
            (acousticCapPhysicalDirections p (y : Space) k).2⟫_ℝ := by
    simp only [acousticPhysicalProfileHessian, acousticPhysicalAngularMetric, sub_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    rfl
  change acousticPhysicalProfileHessian ε J Ω f q _ _ = _
  rw [hHess, hD₂, hDu, hyu]
  have hlast : ∑ l', (J * ⟪acousticOuterRotationVector (y : Space) l', u⟫_ℝ) *
      dampingAmbientWord J f [some (.inr l')] q = ∑ l', (∑ l, ∑ m, c k (some (.inr l)) *
        c i (some (.inr m)) * (J⁻¹ * outerExactJetBracket l' l m y)) *
          dampingAmbientWord J f [some (.inr l')] q := by
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [hru, Finset.mul_sum]
    refine congrArg (· * _) (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp
  rw [hlast]
  ring

end NLW
