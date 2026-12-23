module

public import NLW.Radial.PrincipalSmallFamily
public import NLW.Radial.PrincipalSmallExpPlane
public import NLW.Radial.PrincipalSmallOuter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The average over small rotations on the outer interval

Appendix B.1. The average over rotations uses a probability measure on the vectors `v` with `|v| ≤
1` that is invariant under the linear isometries, and the rotations with vectors `τ v / S`, where
`S` is the radius of the sphere. This is the average against an invariant (central) probability
measure; the point mass at zero is one such measure. A central kernel of width `τ / S` with its Haar
density is the case of a measure given by that kernel, which is not constructed here. The average is
symmetric and commutes with `∂ₓ`, `∂_Ω` and the three scaled rotations.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace NLW

/-- The unit ball of rotation vectors. -/
noncomputable abbrev SmallVector := Metric.closedBall (0 : Space) 1

/-- The action of a linear isometry on the rotation vectors. -/
@[expose] noncomputable def smallVectorMap (e : Space ≃ₗᵢ[ℝ] Space) (v : SmallVector) : SmallVector :=
  ⟨e v, by
    rw [mem_closedBall_zero_iff, e.norm_map]
    exact mem_closedBall_zero_iff.1 v.2⟩

theorem continuous_smallVectorMap (e : Space ≃ₗᵢ[ℝ] Space) : Continuous (smallVectorMap e) :=
  (e.continuous.comp continuous_subtypeVal).subtype_mk _

/-- A probability measure on the rotation vectors invariant under the isometries. -/
structure SmallRotationLaw (ν : Measure SmallVector) : Prop where
  /-- The measure has mass one. -/
  mass : IsProbabilityMeasure ν
  /-- The measure is invariant under the isometries. -/
  invariant : ∀ e : Space ≃ₗᵢ[ℝ] Space, MeasurePreserving (smallVectorMap e) ν ν

/-- The point mass at zero, for which the average is the identity. -/
theorem smallRotationLaw_dirac : SmallRotationLaw (Measure.dirac ⟨0, by simp⟩) where
  mass := Measure.dirac.isProbabilityMeasure
  invariant e := by
    refine ⟨(continuous_smallVectorMap e).measurable, ?_⟩
    have h₀ : smallVectorMap e ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext e.map_zero
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (continuous_smallVectorMap e).measurable hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ ((continuous_smallVectorMap e).measurable hs)]
    change s.indicator 1 (smallVectorMap e ⟨0, _⟩) = _
    rw [h₀]

/-- The additional flows of the averages: `none` for a translation of the torus with
velocity `Ω'`, and `some v` for the rotations with vectors `t v / S`. -/
@[expose] noncomputable def smallAuxFlow (S : ℝ) (Ω' : ℝ × ℝ) :
    Option SmallVector → SmallPointFlow SmallLine (smallLineMeasure S)
  | none => (((smallPhaseFlow Ω').fst (ν := sphereProb)).smul (joinedAngularArea S)).snd
  | some v =>
      (((smallExpFlow S v).snd (μ := outerTorusMeasure)).smul (joinedAngularArea S)).snd

private theorem smallAuxFlow_torus (S : ℝ) (Ω' : ℝ × ℝ) (t : ℝ) (z : SmallLine) :
    (smallAuxFlow S Ω' none).map t z = (z.1, z.2.1 + outerPhaseShift Ω' t, z.2.2) := rfl

theorem smallAuxFlow_rotation (S : ℝ) (Ω' : ℝ × ℝ) (v : SmallVector) (t : ℝ) (z : SmallLine) :
    (smallAuxFlow S Ω' (some v)).map t z = (z.1, z.2.1, (smallExpFlow S v).map t z.2.2) := rfl

section Flow

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [BorelSpace X]
  [R1Space X] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

/-- The relation of two pairs of maps on `L²`. -/
theorem SmallPointFlow.lpFlow_conj (φ ψ φ' ψ' : SmallPointFlow X μ) {s t s' t' : ℝ}
    (h : ∀ x, ψ.map t (φ.map s x) = φ'.map s' (ψ'.map t' x)) (u : Lp ℝ 2 μ) :
    φ.lpFlow.act s (ψ.lpFlow.act t u) = ψ'.lpFlow.act t' (φ'.lpFlow.act s' u) := by
  apply Lp.ext
  filter_upwards [φ.lpFlow_ae s (ψ.lpFlow.act t u), ψ'.lpFlow_ae t' (φ'.lpFlow.act s' u),
    (φ.measurePreserving s).quasiMeasurePreserving.ae_eq_comp (ψ.lpFlow_ae t u),
    (ψ'.measurePreserving t').quasiMeasurePreserving.ae_eq_comp (φ'.lpFlow_ae s' u)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  exact h₃.trans ((congrArg u (h x)).trans h₄.symm)

omit [TopologicalSpace X] [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] in
private theorem inner_act (T : AcousticTranslationFlow (Lp ℝ 2 μ)) (t : ℝ) (u w : Lp ℝ 2 μ) :
    ⟪T.act t u, w⟫_ℝ = ⟪u, T.act (-t) w⟫_ℝ := by
  rw [← (T.act (-t)).inner_map_map, ← T.act_add, neg_add_cancel, T.act_zero]

end Flow

variable (S : ℝ) (Ω' : ℝ × ℝ) (τ : ℝ)

/-- The rotation with vector `τ v / S` on `L²`. -/
@[expose] noncomputable def smallRotationMember (v : SmallVector) :
    Lp ℝ 2 (smallLineMeasure S) →ₗᵢ[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  (smallAuxFlow S Ω' (some v)).lpFlow.act τ

theorem continuous_smallRotationMember (u : Lp ℝ 2 (smallLineMeasure S)) :
    Continuous fun v => smallRotationMember S Ω' τ v u := by
  have hv : Continuous fun p : SmallVector × SmallLine => (S⁻¹ * τ) • (p.1 : Space) :=
    (continuous_subtypeVal.comp continuous_fst).const_smul (S⁻¹ * τ)
  have hy : Continuous fun p : SmallVector × SmallLine => (p.2.2.2 : Space) :=
    continuous_subtypeVal.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have he : Continuous fun p : SmallVector × SmallLine =>
      (smallExpFlow S p.1).map τ p.2.2.2 :=
    continuous_induced_rng.2 (continuous_smallExp.comp (hv.prodMk hy))
  have hg : Continuous fun p : SmallVector × SmallLine =>
      (smallAuxFlow S Ω' (some p.1)).map τ p.2 :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk he)
  have h := continuous_small_comp (μ := smallLineMeasure S)
    (g := fun v : SmallVector => (smallAuxFlow S Ω' (some v)).map τ) hg
    fun v => (smallAuxFlow S Ω' (some v)).measurePreserving τ
  have hu : Continuous fun v : SmallVector => (v, u) := continuous_id.prodMk continuous_const
  refine (h.comp hu).congr fun v => ?_
  rfl

variable (ν : Measure SmallVector) [IsProbabilityMeasure ν]

/-- The average over the rotations with vectors `τ v / S`. -/
@[expose] noncomputable def smallRotationMean :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  smallFamilyAverage ν (continuous_smallRotationMember S Ω' τ)

private theorem expFlow_neg (S : ℝ) (v : Space) (t : ℝ) (y : UnitSphere) :
    (smallExpFlow S (-v)).map t y = (smallExpFlow S v).map (-t) y := by
  apply Subtype.ext
  change smallExp ((S⁻¹ * t) • -v) y = smallExp ((S⁻¹ * -t) • v) y
  rw [smul_neg, mul_neg, neg_smul]

private theorem auxFlow_neg (S : ℝ) (Ω' : ℝ × ℝ) (v : SmallVector) (t : ℝ) (z : SmallLine) :
    (smallAuxFlow S Ω' (some (smallVectorMap (LinearIsometryEquiv.neg ℝ) v))).map t z =
      (smallAuxFlow S Ω' (some v)).map (-t) z := by
  rw [smallAuxFlow_rotation, smallAuxFlow_rotation]
  exact congrArg (fun y => (z.1, z.2.1, y)) (expFlow_neg S v t z.2.2)

private theorem outerFlow_radial_aux (S : ℝ) (Ω Ω' : ℝ × ℝ) (v : SmallVector) (s t : ℝ)
    (z : SmallLine) : (smallOuterFlow S Ω none).map s ((smallAuxFlow S Ω' (some v)).map t z) =
      (smallAuxFlow S Ω' (some v)).map t ((smallOuterFlow S Ω none).map s z) := by
  rw [smallAuxFlow_rotation, smallAuxFlow_rotation, smallOuterFlow_radial, smallOuterFlow_radial]

private theorem outerFlow_phase_aux (S : ℝ) (Ω Ω' : ℝ × ℝ) (v : SmallVector) (s t : ℝ)
    (z : SmallLine) :
    (smallOuterFlow S Ω (some none)).map s ((smallAuxFlow S Ω' (some v)).map t z) =
      (smallAuxFlow S Ω' (some v)).map t ((smallOuterFlow S Ω (some none)).map s z) := by
  rw [smallAuxFlow_rotation, smallAuxFlow_rotation, smallOuterFlow_phase, smallOuterFlow_phase]

private theorem outerFlow_rotation_aux (S : ℝ) (Ω Ω' : ℝ × ℝ) (k : Fin 3) (v : SmallVector)
    (s t : ℝ) (z : SmallLine) :
    (smallAuxFlow S Ω' (some (smallVectorMap (rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * s))
        v))).map t ((smallOuterFlow S Ω (some (some k))).map s z) =
      (smallOuterFlow S Ω (some (some k))).map s ((smallAuxFlow S Ω' (some v)).map t z) := by
  rw [smallAuxFlow_rotation, smallAuxFlow_rotation, smallOuterFlow_rotation,
    smallOuterFlow_rotation]
  exact congrArg (fun y => (z.1, z.2.1, y)) (smallRotationFlow_smallExpFlow S k v s t z.2.2).symm

private theorem torusFlow_aux (S : ℝ) (Ω' : ℝ × ℝ) (v : SmallVector) (s t : ℝ) (z : SmallLine) :
    (smallAuxFlow S Ω' none).map s ((smallAuxFlow S Ω' (some v)).map t z) =
      (smallAuxFlow S Ω' (some v)).map t ((smallAuxFlow S Ω' none).map s z) := by
  rw [smallAuxFlow_rotation, smallAuxFlow_rotation, smallAuxFlow_torus, smallAuxFlow_torus]

variable {S Ω' τ ν} (hν : SmallRotationLaw ν)
include hν

omit [IsProbabilityMeasure ν] in
private theorem integral_vectorMap (e : Space ≃ₗᵢ[ℝ] Space) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : SmallVector → E} (hf : Continuous f) :
    ∫ v, f (smallVectorMap e v) ∂ν = ∫ v, f v ∂ν := by
  have h := hν.invariant e
  have h₁ := integral_map (μ := ν) h.measurable.aemeasurable (f := f)
    (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  rw [← h₁, h.map_eq]

omit [IsProbabilityMeasure ν] hν in
private theorem member_neg (v : SmallVector) (u : Lp ℝ 2 (smallLineMeasure S)) :
    smallRotationMember S Ω' τ (smallVectorMap (LinearIsometryEquiv.neg ℝ) v) u =
      (smallAuxFlow S Ω' (some v)).lpFlow.act (-τ) u := by
  apply Lp.ext
  filter_upwards [(smallAuxFlow S Ω' (some (smallVectorMap (LinearIsometryEquiv.neg ℝ)
    v))).lpFlow_ae τ u, (smallAuxFlow S Ω' (some v)).lpFlow_ae (-τ) u] with z h₁ h₂
  exact h₁.trans ((congrArg u (auxFlow_neg S Ω' v τ z)).trans h₂.symm)

/-- The average over the rotations is symmetric. -/
theorem smallRotationMean_symm (x y : Lp ℝ 2 (smallLineMeasure S)) :
    ⟪smallRotationMean S Ω' τ ν x, y⟫_ℝ = ⟪x, smallRotationMean S Ω' τ ν y⟫_ℝ := by
  let T := smallRotationMember S Ω' τ
  have hT := continuous_smallRotationMember S Ω' τ
  have hi (u : Lp ℝ 2 (smallLineMeasure S)) : Integrable (fun v => T v u) ν :=
    (hT u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ (u w : Lp ℝ 2 (smallLineMeasure S)) :
      ⟪w, smallRotationMean S Ω' τ ν u⟫_ℝ = ∫ v, ⟪w, T v u⟫_ℝ ∂ν :=
    ((innerSL ℝ w).integral_comp_comm (hi u)).symm
  rw [real_inner_comm, h₁, h₁, ← integral_vectorMap hν (LinearIsometryEquiv.neg ℝ)
    (continuous_const.inner (hT x))]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change ⟪y, smallRotationMember S Ω' τ (smallVectorMap (LinearIsometryEquiv.neg ℝ) v) x⟫_ℝ =
    ⟪x, (smallAuxFlow S Ω' (some v)).lpFlow.act τ y⟫_ℝ
  rw [member_neg, real_inner_comm, inner_act, neg_neg]

/-- The average over the rotations commutes with the flows of `∂ₓ`, `∂_Ω` and the scaled rotations.
-/
theorem smallRotationMean_flow (Ω : ℝ × ℝ) (i : SmallDirection) (t : ℝ)
    (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallOuterFlow S Ω i).lpFlow.act t (smallRotationMean S Ω' τ ν u) =
      smallRotationMean S Ω' τ ν ((smallOuterFlow S Ω i).lpFlow.act t u) := by
  let F := (smallOuterFlow S Ω i).lpFlow.act t
  have hT := continuous_smallRotationMember S Ω' τ
  have h₁ : F (smallRotationMean S Ω' τ ν u) = ∫ v, F (smallRotationMember S Ω' τ v u) ∂ν :=
    map_smallFamilyAverage ν (T := smallRotationMember S Ω' τ) hT F.toContinuousLinearMap u
  have hc : Continuous fun v => F (smallRotationMember S Ω' τ v u) := F.continuous.comp (hT u)
  rw [h₁]
  rcases i with _ | _ | k
  · exact integral_congr_ae (ae_of_all _ fun v => SmallPointFlow.lpFlow_comm _ _
      (outerFlow_radial_aux S Ω Ω' v) t τ u)
  · exact integral_congr_ae (ae_of_all _ fun v => SmallPointFlow.lpFlow_comm _ _
      (outerFlow_phase_aux S Ω Ω' v) t τ u)
  · rw [← integral_vectorMap hν (rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * t)) hc]
    exact integral_congr_ae (ae_of_all _ fun v => SmallPointFlow.lpFlow_conj
      (smallOuterFlow S Ω (some (some k))) (smallAuxFlow S Ω' (some (smallVectorMap
        (rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * t)) v))) (smallOuterFlow S Ω (some (some k)))
      (smallAuxFlow S Ω' (some v)) (outerFlow_rotation_aux S Ω Ω' k v t τ) u)

omit hν in
/-- The average over the rotations commutes with the translations of the torus. -/
theorem smallRotationMean_aux (t : ℝ) (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallAuxFlow S Ω' none).lpFlow.act t (smallRotationMean S Ω' τ ν u) =
      smallRotationMean S Ω' τ ν ((smallAuxFlow S Ω' none).lpFlow.act t u) :=
  (map_smallFamilyAverage ν (continuous_smallRotationMember S Ω' τ)
    ((smallAuxFlow S Ω' none).lpFlow.act t).toContinuousLinearMap u).trans
      (integral_congr_ae (ae_of_all _ fun v => SmallPointFlow.lpFlow_comm _ _
        (torusFlow_aux S Ω' v) t τ u))

end NLW
