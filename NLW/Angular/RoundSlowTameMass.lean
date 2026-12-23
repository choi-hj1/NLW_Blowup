module

public import NLW.Angular.RoundSlowProjectedBounds
public import NLW.Angular.RoundDiskSobolev

import all NLW.Angular.RoundSlowCauchy
import NLW.Angular.MixedLaplacian
import NLW.Angular.LowTransfer
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tame mass estimates on a round slow time slice -/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Plane" => Fin 3 × Fin 3
local notation "Word" => List Plane

/-- Physical-area spherical (L^2) norm of a smooth ambient field restricted to the sphere. -/
@[expose] noncomputable def roundPhysicalL2 (J : ℝ) {f : Space → ℝ} (hf : Continuous f) : ℝ :=
  √(4 * Real.pi * J ^ 2) * ‖roundSphereL2 hf‖

/-- The physical-area norm of a scaled coordinate word. -/
@[expose] noncomputable def roundPhysicalWordL2 (J : ℝ) (v : Word)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) : ℝ :=
  roundPhysicalL2 J (contDiff_scaledAngularWord J v hf).continuous

/-- The physical word norm agrees with the local square norm on the whole sphere. -/
theorem roundPhysicalWordL2_eq_localSquareNorm (J : ℝ) (v : Word)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundPhysicalWordL2 J v hf =
      localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => f (x : Space))) :=
  (localSquareNorm_physicalSphereArea_scaledSphereWord J v hf).symm

private theorem roundPhysicalL2_nonneg (J : ℝ) {f : Space → ℝ} (hf : Continuous f) :
    0 ≤ roundPhysicalL2 J hf :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem roundPhysicalL2_mul_le (J : ℝ) {a b : Space → ℝ}
    (ha : Continuous a) (hb : Continuous b) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : UnitSphere, ‖a x‖ ≤ B) :
    roundPhysicalL2 J (ha.mul hb) ≤ B * roundPhysicalL2 J hb := by
  unfold roundPhysicalL2
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (norm_roundSphereL2_mul_le ha hb hB h) (Real.sqrt_nonneg _)

private theorem roundPhysicalL2_congr (J : ℝ) {f g : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : f = g) :
    roundPhysicalL2 J hf = roundPhysicalL2 J hg := by
  subst g
  rfl

private theorem roundPhysicalL2_mul_comm (J : ℝ) {a b : Space → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    roundPhysicalL2 J (ha.mul hb) = roundPhysicalL2 J (hb.mul ha) := by
  unfold roundPhysicalL2
  congr 3
  exact funext fun x => mul_comm (a x) (b x)

private theorem roundPhysicalL2_list_sum_le {ι : Type*} (J : ℝ)
    (l : List ι) (F : ι → Space → ℝ) (hF : ∀ i, Continuous (F i))
    (hs : Continuous (fun x => (l.map fun i => F i x).sum)) :
    roundPhysicalL2 J hs ≤ (l.map fun i => roundPhysicalL2 J (hF i)).sum := by
  induction l with
  | nil =>
    have hz : roundSphereL2 hs = 0 := by
      apply Lp.ext
      filter_upwards [coe_roundSphereL2 hs,
        Lp.coeFn_zero (E := ℝ) (p := 2) (μ := sphereProb)] with x hx hy
      rw [hx, hy]
      rfl
    change √(4 * Real.pi * J ^ 2) * ‖roundSphereL2 hs‖ ≤ 0
    rw [hz, norm_zero, mul_zero]
  | cons i l ih =>
    have hl : Continuous (fun x => (l.map fun j => F j x).sum) := by
      convert hs.sub (hF i) using 1
      funext x
      change _ = F i x + _ - F i x
      exact (add_sub_cancel_left (F i x) _).symm
    change roundPhysicalL2 J ((hF i).add hl) ≤
      roundPhysicalL2 J (hF i) + (l.map fun j => roundPhysicalL2 J (hF j)).sum
    unfold roundPhysicalL2
    rw [roundSphereL2_add (hF i) hl]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans
      (by rw [mul_add]; exact add_le_add le_rfl (ih hl))

private theorem scaledAngularWord_const_of_positive (J c : ℝ) (v : Word)
    (hv : 0 < v.length) : scaledAngularWord J v (fun _ => c) = fun _ => 0 := by
  cases v with
  | nil => simp at hv
  | cons ij v =>
    cases v with
    | nil => simp [scaledAngularWord, angularDerivative]
    | cons k v =>
      rw [show scaledAngularWord J (ij :: k :: v) (fun _ => c) =
        scaledAngularWord J [ij] (scaledAngularWord J (k :: v) (fun _ => c)) from rfl,
        scaledAngularWord_const_of_positive J c (k :: v) (by simp),
        scaledAngularWord_zero]
termination_by v.length

private theorem scaledAngularWord_const_add (J c : ℝ) (v : Word)
    {w : Space → ℝ} (hw : ContDiff ℝ ∞ w) (hv : 0 < v.length) :
    scaledAngularWord J v (fun x => c + w x) = scaledAngularWord J v w := by
  have h := scaledAngularWord_add_const_mul J 1 v
    (contDiff_const (c := c) : ContDiff ℝ ∞ (fun _ : Space => c)) hw
  simpa only [one_mul, scaledAngularWord_const_of_positive J c v hv, zero_add] using h

/-- Differentiate the identity ((widehat R+w)(widehat R+w)^{-1}=1).
Each term contains a positive word of (w) and a shorter reciprocal word. -/
theorem scaledAngularWord_add_inv_eq_coefficient_sum (J Rref : ℝ) (v : Word)
    {w : Space → ℝ} (hw : ContDiff ℝ ∞ w) (hR : ∀ x, Rref + w x ≠ 0)
    (hv : 0 < v.length) (x : Space) :
    scaledAngularWord J v (fun z => (Rref + w z)⁻¹) x =
      -(Rref + w x)⁻¹ *
        ((rotationCoefficientSplits v).map fun q =>
          scaledAngularWord J q.1 w x *
            scaledAngularWord J q.2 (fun z => (Rref + w z)⁻¹) x).sum := by
  let R : Space → ℝ := fun z => Rref + w z
  have hRs : ContDiff ℝ ∞ R := contDiff_const.add hw
  have hIs : ContDiff ℝ ∞ (fun z => (R z)⁻¹) := hRs.inv hR
  have he := scaledAngularWord_mul_sub_eq_coefficient_sum J v hRs hIs x
  have hp : (fun z => R z * (R z)⁻¹) = fun _ => (1 : ℝ) :=
    funext fun z => mul_inv_cancel₀ (hR z)
  rw [hp, scaledAngularWord_const_of_positive J 1 v hv] at he
  have hsplit : ((rotationCoefficientSplits v).map fun q =>
      scaledAngularWord J q.1 R x * scaledAngularWord J q.2 (fun z => (R z)⁻¹) x) =
      ((rotationCoefficientSplits v).map fun q =>
        scaledAngularWord J q.1 w x * scaledAngularWord J q.2 (fun z => (R z)⁻¹) x) := by
    apply List.map_congr_left
    intro q hq
    rw [scaledAngularWord_const_add J Rref q.1 hw (rotationCoefficientSplits_length hq).1]
  rw [hsplit] at he
  change scaledAngularWord J v (fun z => (R z)⁻¹) x = _
  rw [← he]
  change _ = -(R x)⁻¹ * (0 - R x * scaledAngularWord J v (fun z => (R z)⁻¹) x)
  rw [zero_sub, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ (hR x), one_mul]

private noncomputable def coordinateRotation (ij : Plane) : Space →L[ℝ] Space :=
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let P := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ)
  (P ij.1).smulRight (b ij.2) - (P ij.2).smulRight (b ij.1)

private theorem coordinateRotation_apply (ij : Plane) (x : Space) :
    coordinateRotation ij x =
      x ij.1 • EuclideanSpace.basisFun (Fin 3) ℝ ij.2 -
        x ij.2 • EuclideanSpace.basisFun (Fin 3) ℝ ij.1 := rfl

private theorem scaledRotationDeriv_coordinateRotation (J : ℝ) (ij : Plane) (f : Space → ℝ) :
    scaledRotationDeriv J (coordinateRotation ij) f = scaledAngularWord J [ij] f := by
  funext x
  simp only [scaledRotationDeriv, scaledAngularWord, angularDerivative, coordinateRotation_apply,
    map_smul, smul_eq_mul]

private theorem rotationWord_coordinateRotation (J : ℝ) (v : Word) (f : Space → ℝ) :
    rotationWord J (v.map coordinateRotation) f = scaledAngularWord J v f := by
  induction v with
  | nil => rfl
  | cons ij v ih =>
    rw [List.map_cons, rotationWord_cons, ih, scaledRotationDeriv_coordinateRotation]
    rfl

private theorem scaledRotationDeriv_wedge (J : ℝ) (u v : Space)
    (A : Space →L[ℝ] Space)
    (hA : ∀ x, A x = inner ℝ u x • v - inner ℝ v x • u) (f : Space → ℝ) :
    scaledRotationDeriv J A f =
      fun x => ∑ i : Plane, (u i.1 * v i.2) * scaledAngularWord J [i] f x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hrepr (y : Space) : (∑ i, y i • b i) = y := by
    simpa only [EuclideanSpace.basisFun_inner, b] using b.sum_repr' y
  have hin (a x : Space) : inner ℝ a x = ∑ i : Fin 3, a i * x i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hvec (x : Space) : A x =
      ∑ ij : Plane, (u ij.1 * v ij.2) • coordinateRotation ij x := by
    rw [hA, hin u, hin v]
    simp only [Finset.univ_product_univ.symm, Finset.sum_product, coordinateRotation_apply,
      smul_sub, Finset.sum_sub_distrib]
    change _ = (∑ i : Fin 3, ∑ j : Fin 3, (u i * v j) • (x i • b j)) -
      (∑ i : Fin 3, ∑ j : Fin 3, (u i * v j) • (x j • b i))
    congr 1
    · rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← hrepr v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_smul]
      ring_nf
    · rw [Finset.sum_comm, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← hrepr u, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_smul]
      ring_nf
  funext x
  simp only [scaledRotationDeriv, ← scaledRotationDeriv_coordinateRotation, hvec,
    Finset.smul_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun ij _ => ?_
  ring

/-- Each transported cap rotation is a linear combination of ordered coordinate rotations
with coefficients of absolute value at most one. -/
theorem exists_transportedRoundDiskRotation_coordinate_expansion
    (p : UnitSphere) (E : Space ≃ₗᵢ[ℝ] Space) (i : Bool) :
    ∃ c : Plane → ℝ, (∀ ij, ‖c ij‖ ≤ 1) ∧ ∀ (J : ℝ) (f : Space → ℝ),
      scaledRotationDeriv J (transportedRoundDiskRotation p E i) f =
        fun x => ∑ ij : Plane, c ij * scaledAngularWord J [ij] f x := by
  let e := sphereFrame p
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let a : Fin 3 := if i then 1 else 0
  let u := E (e.symm (b 2))
  let v := E (e.symm (b a))
  have hu : ‖u‖ = 1 := by simp [u, b]
  have hv : ‖v‖ = 1 := by simp [v, b]
  refine ⟨fun ij => u ij.1 * v ij.2, fun ij => ?_, fun J f => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (by rw [← hu]; exact PiLp.norm_apply_le _ _)
      (by rw [← hv]; exact PiLp.norm_apply_le _ _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  · apply scaledRotationDeriv_wedge J u v
    intro x
    have hinner (k : Fin 3) :
        inner ℝ (E (e.symm (b k))) x = e (E.symm x) k := by
      rw [← EuclideanSpace.basisFun_inner]
      calc
        _ = inner ℝ (e.symm (b k)) (E.symm x) := by
          nth_rw 1 [← E.apply_symm_apply x]
          exact E.inner_map_map _ _
        _ = inner ℝ (b k) (e (E.symm x)) := by
          simpa only [e.apply_symm_apply] using
            (e.inner_map_map (e.symm (b k)) (E.symm x)).symm
    change E (e.symm ((e (E.symm x) 2) • b a - (e (E.symm x) a) • b 2)) =
      inner ℝ u x • v - inner ℝ v x • u
    simp only [map_sub, map_smul, u, v, hinner]

private theorem scaledRotationDeriv_comp_smul (J c : ℝ) (A : Space →L[ℝ] Space)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    scaledRotationDeriv J A (fun x => f (c • x)) =
      fun x => scaledRotationDeriv J A f (c • x) := by
  let T : Space →L[ℝ] Space := c • ContinuousLinearMap.id ℝ Space
  funext x
  have hd := (((hf.differentiable (by simp) (T x)).hasFDerivAt).comp x T.hasFDerivAt).fderiv
  change (fderiv ℝ (f ∘ T) x) (J⁻¹ • A x) = _
  rw [hd]
  change (fderiv ℝ f (c • x)) (c • (J⁻¹ • A x)) =
    (fderiv ℝ f (c • x)) (J⁻¹ • A (c • x))
  rw [map_smul A, smul_comm c J⁻¹]

private theorem rotationWord_comp_smul (J c : ℝ) (v : List (Space →L[ℝ] Space))
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    rotationWord J v (fun x => f (c • x)) = fun x => rotationWord J v f (c • x) := by
  induction v with
  | nil => rfl
  | cons A v ih =>
    rw [rotationWord_cons, ih, scaledRotationDeriv_comp_smul J c A (contDiff_rotationWord J v hf)]
    rfl

private theorem roundPhysicalL2_finset_sum_le {ι : Type*} (J : ℝ)
    (l : Finset ι) (F : ι → Space → ℝ) (hF : ∀ i, Continuous (F i))
    (hs : Continuous (fun x => ∑ i ∈ l, F i x)) :
    roundPhysicalL2 J hs ≤ ∑ i ∈ l, roundPhysicalL2 J (hF i) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    have h := roundPhysicalL2_list_sum_le J ([] : List ι) F hF
      (by exact continuous_const)
    exact h
  | insert i l hi ih =>
    have hl : Continuous (fun x => ∑ j ∈ l, F j x) :=
      continuous_finsetSum l fun j _ => hF j
    have he : roundPhysicalL2 J hs ≤
        roundPhysicalL2 J (hF i) + roundPhysicalL2 J hl := by
      have heq : (fun x => ∑ j ∈ insert i l, F j x) =
          fun x => F i x + ∑ j ∈ l, F j x := funext fun x => Finset.sum_insert hi
      rw [roundPhysicalL2_congr J hs ((hF i).add hl) heq]
      unfold roundPhysicalL2
      rw [roundSphereL2_add (hF i) hl, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
    rw [Finset.sum_insert hi]
    exact he.trans (add_le_add le_rfl (ih hl))

private theorem roundPhysicalL2_const_mul_le (J c : ℝ) {f : Space → ℝ}
    (hf : Continuous f) :
    roundPhysicalL2 J (continuous_const.mul hf : Continuous (fun x => c * f x)) ≤
      ‖c‖ * roundPhysicalL2 J hf :=
  roundPhysicalL2_mul_le J continuous_const hf (norm_nonneg _) (fun _ => le_rfl)

private theorem roundPhysicalL2_adapted_words_le (J : ℝ) (p : UnitSphere)
    (E : Space ≃ₗᵢ[ℝ] Space) (l : List Bool) (v : Word)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (h : ∀ w : Word, w.length = v.length + l.length → roundPhysicalWordL2 J w hf ≤ B) :
    roundPhysicalWordL2 J v
      (contDiff_rotationWord J (l.map (transportedRoundDiskRotation p E)) hf) ≤
      (9 : ℝ) ^ l.length * B := by
  induction l generalizing v with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    exact h v (by simp)
  | cons i l ih =>
    let g := rotationWord J (l.map (transportedRoundDiskRotation p E)) f
    have hg : ContDiff ℝ ∞ g := contDiff_rotationWord J _ hf
    obtain ⟨c, hc, hcoord⟩ := exists_transportedRoundDiskRotation_coordinate_expansion p E i
    let F (ij : Plane) := fun x => c ij * scaledAngularWord J (v ++ [ij]) g x
    have hF (ij : Plane) : ContDiff ℝ ∞ (F ij) :=
      contDiff_const.mul (contDiff_scaledAngularWord J (v ++ [ij]) hg)
    have he : scaledAngularWord J v
        (rotationWord J ((i :: l).map (transportedRoundDiskRotation p E)) f) =
        fun x => ∑ ij : Plane, F ij x := by
      rw [List.map_cons, rotationWord_cons, hcoord J g, scaledAngularWord_finset_sum]
      · funext x
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [scaledAngularWord_const_mul J (c ij) v (contDiff_scaledAngularWord J [ij] hg)]
        change _ = c ij * scaledAngularWord J (v ++ [ij]) g x
        rw [scaledAngularWord_append]
      · exact fun ij _ => contDiff_const.mul (contDiff_scaledAngularWord J [ij] hg)
    have hs := roundPhysicalL2_finset_sum_le J Finset.univ F (fun ij => (hF ij).continuous)
      (ContDiff.sum (fun ij _ => hF ij)).continuous
    have hb (ij : Plane) :
        roundPhysicalL2 J (hF ij).continuous ≤ (9 : ℝ) ^ l.length * B := by
      have hN := roundPhysicalL2_nonneg J (contDiff_scaledAngularWord J (v ++ [ij]) hg).continuous
      have hih := ih (v ++ [ij]) (fun w hw => by
        apply h w
        simp only [List.length_append, List.length_cons, List.length_nil] at hw ⊢
        omega)
      exact (roundPhysicalL2_const_mul_le J (c ij) _).trans
        ((mul_le_of_le_one_left hN (hc ij)).trans hih)
    unfold roundPhysicalWordL2
    rw [roundPhysicalL2_congr J _ (ContDiff.sum (fun ij _ => hF ij)).continuous he]
    refine hs.trans ((Finset.sum_le_sum fun ij _ => hb ij).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, List.length_cons, pow_succ]
    norm_num
    ring

private local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem localSquareNorm_le_roundPhysicalL2 (J : ℝ) (S : Set UnitSphere)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    localSquareNorm (physicalSphereArea J) S (fun x => f (x : Space)) ≤
      roundPhysicalL2 J hf.continuous := by
  have hfull := localSquareNorm_physicalSphereArea_scaledSphereWord J [] hf
  change localSquareNorm (physicalSphereArea J) univ (fun x => f (x : Space)) =
    roundPhysicalL2 J hf.continuous at hfull
  rw [← hfull]
  apply Real.sqrt_le_sqrt
  rw [Measure.restrict_univ]
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => sq_nonneg _)
    (((hf.continuous.comp continuous_subtypeVal).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- Two spare physical rotation orders control a coordinate word pointwise,
uniformly for spheres of radius at least four. -/
theorem norm_scaledAngularWord_le_roundPhysicalL2 {J : ℝ} (hJ : 4 ≤ J)
    (v : Word) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (h : ∀ w : Word, w.length ≤ v.length + 2 → roundPhysicalWordL2 J w hf ≤ B)
    (x : UnitSphere) :
    ‖scaledAngularWord J v f x‖ ≤ 134 * B := by
  let fJ : Space → ℝ := fun y => f (J⁻¹ • y)
  have hfJ : ContDiff ℝ ∞ fJ := hf.comp
    (show ContDiff ℝ ∞ (fun y : Space => J⁻¹ • y) from (contDiff_id.const_smul J⁻¹))
  let V := v.map coordinateRotation
  have hJp : 0 < J := by linarith only [hJ]
  have hx : J * sphericalArc x x < 1 := by
    have hn : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    rw [sphericalArc, real_inner_self_eq_norm_sq, hn, one_pow, Real.arccos_one, mul_zero]
    exact zero_lt_one
  obtain ⟨E, _, hb⟩ :=
    norm_rotationWord_le_physicalArcBall_sobolev zero_lt_one (by linarith only [hJ]) x x hx hfJ V
  dsimp only at hb
  let A := transportedRoundDiskRotation x E
  let S := {y : UnitSphere | J * sphericalArc y x < 1}
  let N := fun l : List Bool =>
    localSquareNorm (physicalSphereArea J) S
      (fun y => rotationWord J (l.map A ++ V) fJ (J • (y : Space)))
  have hd (L : List (Space →L[ℝ] Space)) (y : UnitSphere) :
      rotationWord J L fJ (J • (y : Space)) = rotationWord J L f y := by
    rw [rotationWord_comp_smul J J⁻¹ L hf]
    change rotationWord J L f (J⁻¹ • (J • (y : Space))) = _
    rw [smul_smul, inv_mul_cancel₀ hJp.ne', one_smul]
  have heq (l : List Bool) : rotationWord J (l.map A ++ V) f =
      rotationWord J (l.map A) (scaledAngularWord J v f) := by
    induction l with
    | nil => exact rotationWord_coordinateRotation J v f
    | cons i l ih =>
      rw [List.map_cons, List.cons_append, rotationWord_cons, rotationWord_cons, ih]
  have hn (l : List Bool) (hl : l.length ≤ 2) : N l ≤ (9 : ℝ) ^ l.length * B := by
    change localSquareNorm (physicalSphereArea J) S
      (fun y : UnitSphere => rotationWord J (l.map A ++ V) fJ (J • (y : Space))) ≤ _
    simp_rw [hd, heq]
    have hl₂ := roundPhysicalL2_adapted_words_le J x E l [] (contDiff_scaledAngularWord J v hf) (B := B)
    refine (localSquareNorm_le_roundPhysicalL2 J S (contDiff_rotationWord J _
      (contDiff_scaledAngularWord J v hf))).trans (hl₂ fun w hw => ?_)
    unfold roundPhysicalWordL2
    rw [roundPhysicalL2_congr J _ (contDiff_scaledAngularWord J (w ++ v) hf).continuous
      (scaledAngularWord_append J w v f).symm]
    apply h (w ++ v)
    simp only [List.length_append, List.length_nil, zero_add] at hw ⊢
    omega
  have h0 := hn [] (by decide)
  have h1 := hn [false] (by decide)
  have h2 := hn [true] (by decide)
  have h3 := hn [false, true] (by decide)
  change ‖rotationWord J V fJ (J • (x : Space))‖ ≤
    (8 / 1 : ℝ) * N [] + 2 * N [false] + 3 * N [true] + 1 * N [false, true] at hb
  rw [hd, rotationWord_coordinateRotation] at hb
  norm_num at h0 h1 h2 h3 hb
  rw [Real.norm_eq_abs]
  linarith only [hb, h0, h1, h2, h3]

private theorem rotationCoefficientSplits_card_le (v : Word) {m : ℕ}
    (hv : v.length ≤ m) : ((rotationCoefficientSplits v).length : ℝ) ≤ 2 ^ m := by
  have he (w : Word) : (rotationCoefficientSplits w).length + 1 = 2 ^ w.length := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [rotationCoefficientSplits, List.length_cons, List.length_append,
        List.length_map, pow_succ]
      omega
  have hn : (rotationCoefficientSplits v).length ≤ 2 ^ m :=
    (Nat.le_of_lt (by rw [← he]; omega)).trans (Nat.pow_le_pow_right (by decide) hv)
  exact_mod_cast hn

private theorem list_sum_map_le_mul_length {ι : Type*} (l : List ι) (F : ι → ℝ)
    (B : ℝ) (h : ∀ i ∈ l, F i ≤ B) : (l.map F).sum ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).trans_eq (add_comm _ _)

private theorem norm_list_sum_map_le {ι : Type*} (l : List ι) (F : ι → ℝ) :
    ‖(l.map F).sum‖ ≤ (l.map fun i => ‖F i‖).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem contDiff_list_sum_map {ι : Type*} (l : List ι) (F : ι → Space → ℝ)
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    ContDiff ℝ ∞ (fun x => (l.map fun i => F i x).sum) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih => exact (hF i).add ih

/-- Tame bounds for the actual reciprocal. At positive order the physical (L^2)
estimate is linear in the perturbation budget. With two spare orders the same
linear bound holds pointwise. The undifferentiated reciprocal is bounded by the trap. -/
theorem exists_roundSlow_reciprocal_tame (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ {J Rref W : ℝ} (_hJ : 4 ≤ J) {w : Space → ℝ}
      (hw : ContDiff ℝ ∞ w) (hR : ∀ x, Rref + w x ≠ 0)
      (_htrap : ∀ x : UnitSphere, 1 / 2 ≤ Rref + w x) (_hW : W ≤ 1)
      (_hwW : ∀ v : Word, v.length ≤ m → roundPhysicalWordL2 J v hw ≤ W),
      let hI : ContDiff ℝ ∞ (fun x => (Rref + w x)⁻¹) := (contDiff_const.add hw).inv hR
      (∀ v : Word, 0 < v.length → v.length ≤ m → roundPhysicalWordL2 J v hI ≤ C * W) ∧
      (∀ v : Word, 0 < v.length → v.length + 2 ≤ m →
        ∀ x : UnitSphere, ‖scaledAngularWord J v (fun z => (Rref + w z)⁻¹) x‖ ≤ C * W) := by
  let D : ℝ := 1 + 268 * 2 ^ m
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  let K (k : ℕ) : ℝ := 2 * D ^ k
  have hK (k : ℕ) : 0 ≤ K k := by dsimp [K]; positivity
  have hmono {j k : ℕ} (hjk : j ≤ k) : K j ≤ K k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hjk) (by norm_num)
  refine ⟨K m, (by simpa [K] using hmono (Nat.zero_le m)), ?_⟩
  intro J Rref W hJ w hw hR htrap hW hwW hI
  let I : Space → ℝ := fun x => (Rref + w x)⁻¹
  have hWn : 0 ≤ W := (roundPhysicalL2_nonneg J _).trans (hwW [] (by simp))
  have hI₀ (x : UnitSphere) : ‖I x‖ ≤ 2 := by
    have hx : 0 < Rref + w x := by linarith only [htrap x]
    rw [show I x = (Rref + w x)⁻¹ from rfl, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx), ← one_div]
    apply (div_le_iff₀ hx).2
    linarith only [htrap x]
  have hwS (v : Word) (hv : v.length + 2 ≤ m) (x : UnitSphere) :
      ‖scaledAngularWord J v w x‖ ≤ 134 * W :=
    norm_scaledAngularWord_le_roundPhysicalL2 hJ v hw (fun q hq => hwW q (hq.trans hv)) x
  have hb (k : ℕ) (v : Word) (hv : v.length = k) :
      (0 < k → k ≤ m → roundPhysicalWordL2 J v hI ≤ K k * W) ∧
      (k + 2 ≤ m → ∀ x : UnitSphere,
        ‖scaledAngularWord J v I x‖ ≤ if k = 0 then K k else K k * W) := by
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      cases k with
      | zero =>
        have he : v = [] := List.length_eq_zero_iff.mp hv
        subst v
        simp only [Nat.lt_irrefl, false_implies, true_and, K, pow_zero, mul_one]
        exact fun _ => hI₀
      | succ k =>
        let l := rotationCoefficientSplits v
        let F (q : Word × Word) := fun x =>
          scaledAngularWord J q.1 w x * scaledAngularWord J q.2 I x
        have hF (q : Word × Word) : ContDiff ℝ ∞ (F q) :=
          (contDiff_scaledAngularWord J q.1 hw).mul (contDiff_scaledAngularWord J q.2 hI)
        have hFs := contDiff_list_sum_map l F hF
        have hcoef (q : Word × Word) (hq : q ∈ l) :=
          rotationCoefficientSplits_length (v := v) hq
        have hshort (q : Word × Word) (hq : q ∈ l) : q.2.length ≤ k := by
          have := (hcoef q hq).2.2
          omega
        have hsup (q : Word × Word) (hq : q ∈ l) (hqm : q.2.length + 2 ≤ m)
            (x : UnitSphere) : ‖scaledAngularWord J q.2 I x‖ ≤ K k := by
          have hqk := hshort q hq
          have hqi := (ih q.2.length (by omega) q.2 rfl).2 hqm x
          refine hqi.trans ?_
          split
          · exact hmono hqk
          · exact (mul_le_of_le_one_right (hK _) hW).trans (hmono hqk)
        have hrec := scaledAngularWord_add_inv_eq_coefficient_sum J Rref v hw hR (by omega)
        have hfactor : 2 * (2 ^ m * (134 * W * K k)) ≤ K (k + 1) * W := by
          have hinc : 0 ≤ K k * W := mul_nonneg (hK _) hWn
          dsimp only [K, D] at hinc ⊢
          rw [pow_succ]
          nlinarith only [hinc]
        constructor
        · intro _ hkm
          have hprod (q : Word × Word) (hq : q ∈ l) :
              roundPhysicalL2 J (hF q).continuous ≤ 134 * W * K k := by
            obtain ⟨hq₁, hqsum, _⟩ := hcoef q hq
            let hqW := (contDiff_scaledAngularWord J q.1 hw).continuous
            let hqI := (contDiff_scaledAngularWord J q.2 hI).continuous
            by_cases hz : q.2.length = 0
            · have he : q.2 = [] := List.length_eq_zero_iff.mp hz
              have hi0 (x : UnitSphere) : ‖scaledAngularWord J q.2 I x‖ ≤ 2 := by
                rw [he]
                exact hI₀ x
              change roundPhysicalL2 J (hqW.mul hqI) ≤ _
              rw [roundPhysicalL2_mul_comm J hqW hqI]
              have hh := (roundPhysicalL2_mul_le J hqI hqW (by norm_num) hi0).trans
                (mul_le_mul_of_nonneg_left (hwW q.1 (by omega)) (by norm_num))
              refine hh.trans ?_
              have hk : 2 ≤ K k := by simpa [K] using hmono (Nat.zero_le k)
              nlinarith only [mul_le_mul_of_nonneg_left hk hWn, mul_nonneg hWn (hK k)]
            · have hq₂ := hshort q hq
              by_cases hlow : q.1.length + 2 ≤ m
              · have hi := (ih q.2.length (by omega) q.2 rfl).1 (by omega) (by omega)
                have hi' := hi.trans ((mul_le_of_le_one_right (hK _) hW).trans (hmono hq₂))
                exact (roundPhysicalL2_mul_le J hqW hqI (by positivity)
                  (hwS q.1 hlow)).trans (mul_le_mul_of_nonneg_left hi' (by positivity))
              · have hi := hsup q hq (by omega)
                change roundPhysicalL2 J (hqW.mul hqI) ≤ _
                rw [roundPhysicalL2_mul_comm J hqW hqI]
                refine (roundPhysicalL2_mul_le J hqI hqW (hK k) hi).trans
                  ((mul_le_mul_of_nonneg_left (hwW q.1 (by omega)) (hK k)).trans ?_)
                nlinarith only [mul_nonneg hWn (hK k)]
          have hsum := (roundPhysicalL2_list_sum_le J l F (fun q => (hF q).continuous)
            hFs.continuous).trans (list_sum_map_le_mul_length l _ _ hprod)
          have hsum' := hsum.trans (mul_le_mul_of_nonneg_right
            (rotationCoefficientSplits_card_le v (m := m) (by omega)) (by positivity : 0 ≤ 134 * W * K k))
          have hneg (x : UnitSphere) : ‖-I x‖ ≤ 2 := by rw [norm_neg]; exact hI₀ x
          unfold roundPhysicalWordL2
          rw [roundPhysicalL2_congr J _ (hI.continuous.neg.mul hFs.continuous) (funext hrec)]
          exact (roundPhysicalL2_mul_le J hI.continuous.neg hFs.continuous
            (by norm_num) hneg).trans ((mul_le_mul_of_nonneg_left hsum' (by norm_num)).trans hfactor)
        · intro hkm x
          simp only [Nat.succ_ne_zero, ite_false]
          rw [hrec x, norm_mul, norm_neg]
          have hnorm : ‖(l.map fun q => F q x).sum‖ ≤ (l.length : ℝ) * (134 * W * K k) := by
            apply (norm_list_sum_map_le l (fun q => F q x)).trans
            apply list_sum_map_le_mul_length
            intro q hq
            have hq' := hcoef q hq
            change ‖scaledAngularWord J q.1 w x * scaledAngularWord J q.2 I x‖ ≤ _
            rw [norm_mul]
            exact mul_le_mul (hwS q.1 (by omega) x) (hsup q hq (by omega) x)
              (norm_nonneg _) (by positivity)
          have hnorm' := hnorm.trans (mul_le_mul_of_nonneg_right
            (rotationCoefficientSplits_card_le v (m := m) (by omega)) (by positivity : 0 ≤ 134 * W * K k))
          exact (mul_le_mul (hI₀ x) hnorm' (norm_nonneg _) (by norm_num)).trans hfactor
  constructor
  · intro v hv hvm
    exact ((hb v.length v rfl).1 hv hvm).trans (mul_le_mul_of_nonneg_right (hmono hvm) hWn)
  · intro v hv hvm x
    have h := (hb v.length v rfl).2 hvm x
    rw [ite_eq_right (Nat.ne_of_gt hv)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hmono (by omega)) hWn)

/-- An ambient representative of a trapped slice can be chosen with a positive
denominator everywhere, while agreeing with the original field near the sphere. -/
theorem exists_roundSlow_positive_extension {Rref : ℝ} {w : Space → ℝ}
    (hw : ContDiff ℝ ∞ w) (htrap : ∀ x : UnitSphere, 1 / 2 ≤ Rref + w x) :
    ∃ w₀ : Space → ℝ, ContDiff ℝ ∞ w₀ ∧ (∀ x, 1 / 4 ≤ Rref + w₀ x) ∧
      ∀ x : UnitSphere, w₀ =ᶠ[𝓝 (x : Space)] w := by
  let R : Space → ℝ := fun x => Rref + w x
  let χ : ℝ → ℝ := fun r => Real.smoothTransition (8 * r - 2)
  let T : ℝ → ℝ := fun r => 1 / 4 + χ r * (r - 1 / 4)
  let w₀ : Space → ℝ := fun x => T (R x) - Rref
  have hR : ContDiff ℝ ∞ R := contDiff_const.add hw
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hT : ContDiff ℝ ∞ T :=
    contDiff_const.add (hχ.mul (contDiff_id.sub contDiff_const))
  refine ⟨w₀, (hT.comp hR).sub contDiff_const, ?_, ?_⟩
  · intro x
    have he : Rref + w₀ x = T (R x) := by dsimp [w₀]; ring
    rw [he]
    change 1 / 4 ≤ 1 / 4 + χ (R x) * (R x - 1 / 4)
    by_cases h : 1 / 4 ≤ R x
    · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.mpr h))
    · have hz : χ (R x) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith only [le_of_not_ge h])
      rw [hz, zero_mul, add_zero]
  · intro x
    have hmem : {y : Space | 3 / 8 < R y} ∈ 𝓝 (x : Space) :=
      (isOpen_lt continuous_const hR.continuous).mem_nhds
        (show 3 / 8 < R x by have h := htrap x; change 1 / 2 ≤ R x at h; linarith only [h])
    filter_upwards [hmem] with y hy
    have hy' : 3 / 8 < R y := hy
    have hone : χ (R y) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith only [hy'])
    change 1 / 4 + χ (R y) * (R y - 1 / 4) - Rref = w y
    rw [hone, one_mul]
    dsimp [R]
    ring

/-- Rotation words preserve agreement in a neighborhood. -/
theorem scaledAngularWord_eventuallyEq (J : ℝ) (v : Word) {f g : Space → ℝ} {x : Space}
    (h : f =ᶠ[𝓝 x] g) : scaledAngularWord J v f =ᶠ[𝓝 x] scaledAngularWord J v g := by
  induction v with
  | nil => exact h
  | cons ij v ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    change J⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord J v f) y =
      J⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord J v g) y
    rw [angularDerivative, angularDerivative, hy]

/-- A change of ambient representative away from the sphere leaves physical word
norms unchanged when the representatives agree near each point of the sphere. -/
theorem roundPhysicalWordL2_eq_of_eventuallyEq_sphere (J : ℝ) (v : Word)
    {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ x : UnitSphere, f =ᶠ[𝓝 (x : Space)] g) :
    roundPhysicalWordL2 J v hf = roundPhysicalWordL2 J v hg := by
  let hf' := (contDiff_scaledAngularWord J v hf).continuous
  let hg' := (contDiff_scaledAngularWord J v hg).continuous
  have he : roundSphereL2 hf' = roundSphereL2 hg' := by
    apply Lp.ext
    filter_upwards [coe_roundSphereL2 hf', coe_roundSphereL2 hg'] with x hx hy
    rw [hx, hy]
    exact (scaledAngularWord_eventuallyEq J v (h x)).eq_of_nhds
  change roundPhysicalL2 J hf' = roundPhysicalL2 J hg'
  rw [roundPhysicalL2, roundPhysicalL2, he]

/-- Every positive rotation word of the actual mass is the corresponding
word of the reciprocal. The other terms in the mass are constant on the slice. -/
theorem scaledAngularWord_outgoingSlowA_add {Rref : ℝ} {w : Space → ℝ} (hw : ContDiff ℝ ∞ w)
    (hR : ∀ x, Rref + w x ≠ 0) (J ε c₀ s : ℝ) (v : Word) (hv : 0 < v.length) :
    scaledAngularWord J v (fun x => outgoingSlowA ε c₀ s (Rref + w x)) =
      scaledAngularWord J v (fun x => (Rref + w x)⁻¹) := by
  let I : Space → ℝ := fun x => (Rref + w x)⁻¹
  have hi : ContDiff ℝ ∞ I := (contDiff_const.add hw).inv hR
  have ha : (fun x => outgoingSlowA ε c₀ s (Rref + w x)) =
      fun x => (-1 + s - ε ^ 2 * c₀) + I x := by
    funext x
    simp only [outgoingSlowA, one_div, I]
    ring
  rw [ha, scaledAngularWord_const_add J _ v hi hv]

/-- The reaction in the slow difference equation at a fixed time. -/
@[expose] noncomputable def roundSlowReaction (Rref Rref_s : ℝ) (w : Space → ℝ) : Space → ℝ :=
  fun x => Rref_s / ((Rref + w x) * Rref) * w x

/-- The reaction is the reference velocity multiplied by the reciprocal difference. -/
theorem roundSlowReaction_eq_reciprocal_sub {Rref Rref_s : ℝ} {w : Space → ℝ}
    (href : Rref ≠ 0) (hR : ∀ x, Rref + w x ≠ 0) :
    roundSlowReaction Rref Rref_s w =
      fun x => Rref_s * (Rref⁻¹ - (Rref + w x)⁻¹) := by
  funext x
  unfold roundSlowReaction
  field_simp [href, hR x]
  ring

/-- The finite index set for rotation words of orders zero through (m). -/
@[expose] def roundPhysicalWords : ℕ → Finset Word
  | 0 => {[]}
  | m + 1 => {[]} ∪ Finset.univ.biUnion (fun ij : Plane => (roundPhysicalWords m).image (ij :: ·))

/-- Membership in the physical Sobolev sum is the word length bound. -/
@[simp] theorem mem_roundPhysicalWords {m : ℕ} {v : Word} :
    v ∈ roundPhysicalWords m ↔ v.length ≤ m := by
  induction m generalizing v with
  | zero => simp [roundPhysicalWords]
  | succ m ih =>
    cases v with
    | nil => simp [roundPhysicalWords]
    | cons ij v => simp [roundPhysicalWords, ih]

/-- Physical Sobolev norm using the sum of the physical (L^2) norms of coordinate
rotation words. This is equivalent at fixed order to their square-sum norm. -/
@[expose] noncomputable def roundPhysicalSobolev (J : ℝ) (m : ℕ)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) : ℝ :=
  ∑ v ∈ roundPhysicalWords m, roundPhysicalWordL2 J v hf

/-- Each physical word norm is controlled by the corresponding physical Sobolev norm. -/
theorem roundPhysicalWordL2_le_sobolev (J : ℝ) {m : ℕ} {v : Word} {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hv : v.length ≤ m) :
    roundPhysicalWordL2 J v hf ≤ roundPhysicalSobolev J m hf :=
  Finset.single_le_sum (f := fun q => roundPhysicalWordL2 J q hf)
    (fun q _ => roundPhysicalL2_nonneg J (contDiff_scaledAngularWord J q hf).continuous)
    (mem_roundPhysicalWords.mpr hv)

private theorem roundPhysicalSobolev_nonneg (J : ℝ) (m : ℕ) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) : 0 ≤ roundPhysicalSobolev J m hf :=
  Finset.sum_nonneg fun _ _ => roundPhysicalL2_nonneg J _

private theorem roundPhysicalL2_add_le (J : ℝ) {f g : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    roundPhysicalL2 J (hf.add hg) ≤ roundPhysicalL2 J hf + roundPhysicalL2 J hg := by
  unfold roundPhysicalL2
  rw [roundSphereL2_add hf hg, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

private theorem norm_roundSlowReaction_word_le (J : ℝ) (v : Word) {Rref Rref_s W C : ℝ}
    {w : Space → ℝ} (hw : ContDiff ℝ ∞ w) (href : 1 / 2 ≤ Rref)
    (hR : ∀ x, Rref + w x ≠ 0)
    (htrap : ∀ x : UnitSphere, 1 / 2 ≤ Rref + w x)
    (hC : 4 ≤ C)
    (hw₀ : roundPhysicalWordL2 J [] hw ≤ W)
    (hI : 0 < v.length → roundPhysicalWordL2 J v ((contDiff_const.add hw).inv hR) ≤ C * W) :
    let hQ : ContDiff ℝ ∞ (roundSlowReaction Rref Rref_s w) :=
      (contDiff_const.div ((contDiff_const.add hw).mul contDiff_const)
        (fun x => mul_ne_zero (hR x) (by linarith only [href]))).mul hw
    roundPhysicalWordL2 J v hQ ≤ ‖Rref_s‖ * (C * W) := by
  intro hQ
  have hr : 0 < Rref := by linarith only [href]
  have hWn := (roundPhysicalL2_nonneg J hw.continuous).trans hw₀
  by_cases hv : 0 < v.length
  · let I : Space → ℝ := fun x => (Rref + w x)⁻¹
    have hi : ContDiff ℝ ∞ I := (contDiff_const.add hw).inv hR
    have he : roundSlowReaction Rref Rref_s w =
        fun x => Rref_s * Rref⁻¹ + (-Rref_s) * I x := by
      rw [roundSlowReaction_eq_reciprocal_sub hr.ne' hR]
      funext x
      dsimp only [I]
      ring
    unfold roundPhysicalWordL2
    have hwq : scaledAngularWord J v (roundSlowReaction Rref Rref_s w) =
        fun x => (-Rref_s) * scaledAngularWord J v I x := by
      rw [he, scaledAngularWord_add_const_mul J _ v contDiff_const hi,
        scaledAngularWord_const_of_positive J _ v hv]
      simp only [zero_add]
    rw [roundPhysicalL2_congr J _ (continuous_const.mul
      (contDiff_scaledAngularWord J v hi).continuous) hwq]
    have h := (roundPhysicalL2_const_mul_le J (-Rref_s)
      (contDiff_scaledAngularWord J v hi).continuous).trans
      (mul_le_mul_of_nonneg_left (hI hv) (norm_nonneg _))
    rwa [norm_neg] at h
  · have he : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v
    let a : Space → ℝ := fun x => Rref_s / ((Rref + w x) * Rref)
    have ha : Continuous a := continuous_const.div
      ((continuous_const.add hw.continuous).mul continuous_const)
      (fun x => mul_ne_zero (hR x) hr.ne')
    have hab (x : UnitSphere) : ‖a x‖ ≤ ‖Rref_s‖ * C := by
      have hx := htrap x
      have hpos : 0 < (Rref + w x) * Rref := by
        exact mul_pos (by linarith only [hx]) hr
      have hp := mul_le_mul hx href (by norm_num) (by linarith only [hx])
      have hden : 1 ≤ C * ((Rref + w x) * Rref) := by
        calc
          1 = 4 * ((1 / 2 : ℝ) * (1 / 2)) := by norm_num
          _ ≤ 4 * ((Rref + w x) * Rref) := mul_le_mul_of_nonneg_left hp (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right hC hpos.le
      unfold a
      rw [norm_div, Real.norm_of_nonneg hpos.le]
      apply (div_le_iff₀ hpos).2
      rw [mul_assoc]
      exact le_mul_of_one_le_right (norm_nonneg _) hden
    change roundPhysicalL2 J (ha.mul hw.continuous) ≤ _
    exact (roundPhysicalL2_mul_le J ha hw.continuous (by positivity) hab).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hw₀ (by positivity))

/-- On a trapped slice the physical Sobolev norm of the reaction is bounded by
the reference time velocity times the physical Sobolev norm of the perturbation. -/
theorem exists_roundSlow_reaction_tame (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J Rref Rref_s : ℝ} (_hJ : 4 ≤ J) {w : Space → ℝ}
      (hw : ContDiff ℝ ∞ w) (href : 1 / 2 ≤ Rref)
      (hR : ∀ x, Rref + w x ≠ 0)
      (_htrap : ∀ x : UnitSphere, 1 / 2 ≤ Rref + w x)
      (_hsmall : roundPhysicalSobolev J m hw ≤ 1),
      let hQ : ContDiff ℝ ∞ (roundSlowReaction Rref Rref_s w) :=
        (contDiff_const.div ((contDiff_const.add hw).mul contDiff_const)
          (fun x => mul_ne_zero (hR x) (by linarith only [href]))).mul hw
      roundPhysicalSobolev J m hQ ≤
        C * (‖Rref_s‖ * roundPhysicalSobolev J m hw) := by
  obtain ⟨B, hB, hInv⟩ := exists_roundSlow_reciprocal_tame m hm
  let C₀ := B + 4
  have hC₀ : 4 ≤ C₀ := by dsimp [C₀]; linarith only [hB]
  refine ⟨((roundPhysicalWords m).card : ℝ) * C₀, by positivity, ?_⟩
  intro J Rref Rref_s hJ w hw href hR htrap hsmall hQ
  let W := roundPhysicalSobolev J m hw
  have hW := roundPhysicalSobolev_nonneg J m hw
  obtain ⟨hI, _⟩ := hInv hJ hw hR htrap hsmall
    (fun v hv => roundPhysicalWordL2_le_sobolev J hw hv)
  have hsum := Finset.sum_le_sum (s := roundPhysicalWords m) fun v hv =>
    norm_roundSlowReaction_word_le J v (Rref_s := Rref_s) hw href hR htrap hC₀
      (roundPhysicalWordL2_le_sobolev J hw (by simp))
      (fun hp => (hI v hp (mem_roundPhysicalWords.mp hv)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) hW))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact hsum.trans_eq (by change _ = _ * C₀ * (‖Rref_s‖ * W); ring)

/-- A time-slice estimate for the projected slow difference equation with its actual
mass and reaction. The gradient budget bounds positive potential words through
order (m+1). Both the smallness threshold and the estimate are uniform in
the trial degree and the sphere radius. -/
theorem exists_roundPolynomialTrial_slow_velocity_tame (m : ℕ) (hm : 4 ≤ m)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {n : ℕ} {J ε c₀ s Rref Rref_s E : ℝ}
        (_hJ : 4 ≤ J) (_hs : 0 < s) (_hs' : s ≤ 3 / 2)
        {w u g f : Space → ℝ} (hw : ContDiff ℝ ∞ w)
        (hu : u ∈ roundPolynomialSpace n) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
        (href : 1 / 2 ≤ Rref) (hR : ∀ x, Rref + w x ≠ 0)
        (_htrap : ∀ x : UnitSphere, 1 / 2 ≤ Rref + w x)
        (_hvel : ‖Rref_s‖ ≤ L) (_hsmall : roundPhysicalSobolev J m hw ≤ δ * s)
        (_hwE : roundPhysicalSobolev J m hw ≤ E)
        (_hgE : ∀ v : Word, 0 < v.length → v.length ≤ m + 1 →
          roundPhysicalWordL2 J v hg ≤ E),
        let A : Space → ℝ := fun x => outgoingSlowA ε c₀ s (Rref + w x)
        let hA : ContDiff ℝ ∞ A :=
          (((contDiff_const.div (contDiff_const.add hw) hR).sub contDiff_const).add
            contDiff_const).sub contDiff_const
        let hQ : ContDiff ℝ ∞ (roundSlowReaction Rref Rref_s w) :=
          (contDiff_const.div ((contDiff_const.add hw).mul contDiff_const)
            (fun x => mul_ne_zero (hR x) (by linarith only [href]))).mul hw
        let hu₀ := contDiff_of_mem_roundPolynomialSpace hu
        let hLap := (contDiff_const (c := ((J ^ 2)⁻¹ / 2 : ℝ))).mul
          (contDiff_sphericalLaplaceAt hg)
        (∀ x : UnitSphere, s / 2 ≤ A x) →
        (roundPolynomialTrial n).starProjection
          (roundSphereL2 ((hA.mul hu₀).add hLap).continuous) =
          (roundPolynomialTrial n).starProjection (roundSphereL2 (hf.add hQ).continuous) →
        s * roundPhysicalSobolev J (m - 1) hu₀ ≤ C * (E + roundPhysicalSobolev J m hf) := by
  obtain ⟨C₀, hC₀, hInv⟩ := exists_roundSlow_reciprocal_tame m (by omega)
  let B := C₀ + 4
  let N : ℝ := (roundPhysicalWords (m - 1)).card
  let D : ℝ := N * 2 ^ m * (134 * B)
  have hB : 4 ≤ B := by dsimp [B]; linarith only [hC₀]
  have hBn : 0 ≤ B := by linarith only [hB]
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let δ : ℝ := (4 * (1 + D))⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd₄ : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [← one_div, div_le_iff₀ (by positivity : 0 < 4 * (1 + D))]
    linarith only [hD]
  let K : ℝ := 1 + L * B + 9 / 4
  have hK : 1 ≤ K := by dsimp [K]; linarith only [mul_nonneg hL hBn]
  refine ⟨δ, 4 * (1 + N) * K, hd, by positivity, ?_⟩
  intro n J ε c₀ s Rref Rref_s E hJ hs hs' w u g f hw hu hg hf href hR htrap hvel
    hsmall hwE hgE A hA hQ hu₀ hLap hpos he
  let W := roundPhysicalSobolev J m hw
  let U := roundPhysicalSobolev J (m - 1) hu₀
  let F := roundPhysicalSobolev J m hf
  have hWn : 0 ≤ W := roundPhysicalSobolev_nonneg J m hw
  have hUn : 0 ≤ U := roundPhysicalSobolev_nonneg J _ hu₀
  have hFn : 0 ≤ F := roundPhysicalSobolev_nonneg J m hf
  have hEn : 0 ≤ E := hWn.trans hwE
  have hW : W ≤ 1 := by
    exact hsmall.trans (((mul_le_mul hd₄ hs' hs.le (by norm_num)).trans (by norm_num)))
  obtain ⟨hI₂, hIsup⟩ := hInv hJ hw hR htrap hW
    (fun v hv => roundPhysicalWordL2_le_sobolev J hw hv)
  have hcoef (v : Word) (hv : 0 < v.length) :
      scaledAngularWord J v A = scaledAngularWord J v (fun x => (Rref + w x)⁻¹) :=
    scaledAngularWord_outgoingSlowA_add hw hR J ε c₀ s v hv
  have hterm (v : Word) (hv : v.length ≤ m - 1) (q : Word × Word)
      (hq : q ∈ rotationCoefficientSplits v) :
      roundPhysicalL2 J ((contDiff_scaledAngularWord J q.1 hA).mul
        (contDiff_scaledAngularWord J q.2 hu₀)).continuous ≤ 134 * B * W * U := by
    obtain ⟨hq₁, hqsum, _⟩ := rotationCoefficientSplits_length hq
    let hqa := (contDiff_scaledAngularWord J q.1 hA).continuous
    let hqu := (contDiff_scaledAngularWord J q.2 hu₀).continuous
    have hbW : 0 ≤ B * W := mul_nonneg hBn hWn
    have hB0 : C₀ * W ≤ B * W := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hWn
    change roundPhysicalL2 J (hqa.mul hqu) ≤ _
    by_cases hlow : q.1.length + 2 ≤ m
    · have hQa (x : UnitSphere) : ‖scaledAngularWord J q.1 A x‖ ≤ 134 * B * W := by
        rw [hcoef q.1 hq₁]
        have ht := (hIsup q.1 hq₁ hlow x).trans hB0
        have hh : B * W ≤ 134 * B * W := by nlinarith only [hbW]
        exact ht.trans hh
      exact (roundPhysicalL2_mul_le J hqa hqu (by positivity) hQa).trans
        (mul_le_mul_of_nonneg_left
          (roundPhysicalWordL2_le_sobolev J hu₀ (by omega)) (by positivity))
    · have hQu (x : UnitSphere) : ‖scaledAngularWord J q.2 u x‖ ≤ 134 * U :=
        norm_scaledAngularWord_le_roundPhysicalL2 hJ q.2 hu₀
          (fun z hz => roundPhysicalWordL2_le_sobolev J hu₀ (by omega)) x
      have hQa : roundPhysicalL2 J hqa ≤ B * W := by
        unfold hqa
        rw [roundPhysicalL2_congr J _ _ (hcoef q.1 hq₁)]
        exact (hI₂ q.1 hq₁ (by omega)).trans hB0
      rw [roundPhysicalL2_mul_comm J hqa hqu]
      exact (roundPhysicalL2_mul_le J hqu hqa (by positivity) hQu).trans
        ((mul_le_mul_of_nonneg_left hQa (by positivity)).trans_eq (by ring))
  have hword (v : Word) (hv : v.length ≤ m - 1) :
      s / 2 * roundPhysicalWordL2 J v hu₀ ≤
        K * (E + F) + 2 ^ m * (134 * B * W * U) := by
    have hJp : 0 < J := by linarith only [hJ]
    have hp := roundPolynomialTrial_slow_velocity_word_le hA hu hg (hf.add hQ) hJp hpos he v
    dsimp only at hp
    have hp' := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg (4 * Real.pi * J ^ 2))
    rw [mul_add, mul_add, mul_left_comm _ (s / 2), mul_left_comm _ (1 / 4 : ℝ),
      Finset.mul_sum, ← List.sum_map_mul_left] at hp'
    change s / 2 * roundPhysicalWordL2 J v hu₀ ≤ roundPhysicalWordL2 J v (hf.add hQ) +
      (1 / 4 : ℝ) * ∑ ij : Plane, roundPhysicalWordL2 J (v ++ [ij, ij]) hg +
      ((rotationCoefficientSplits v).map fun q =>
        roundPhysicalL2 J ((contDiff_scaledAngularWord J q.1 hA).mul
          (contDiff_scaledAngularWord J q.2 hu₀)).continuous).sum at hp'
    have hf' : roundPhysicalWordL2 J v (hf.add hQ) ≤ F + L * (B * E) := by
      have hlin := scaledAngularWord_add_const_mul J 1 v hf hQ
      simp only [one_mul] at hlin
      have hsum : roundPhysicalWordL2 J v (hf.add hQ) ≤
          roundPhysicalWordL2 J v hf + roundPhysicalWordL2 J v hQ := by
        unfold roundPhysicalWordL2
        rw [roundPhysicalL2_congr J _ ((contDiff_scaledAngularWord J v hf).continuous.add
          (contDiff_scaledAngularWord J v hQ).continuous) hlin]
        exact roundPhysicalL2_add_le J _ _
      have hrea := norm_roundSlowReaction_word_le J v (Rref_s := Rref_s) hw href hR htrap hB
        (roundPhysicalWordL2_le_sobolev J hw (by simp))
        (fun h => (hI₂ v h (by omega)).trans (mul_le_mul_of_nonneg_right
          (by dsimp [B]; linarith only [hC₀]) hWn))
      have hra := hrea.trans (mul_le_mul hvel
        (mul_le_mul_of_nonneg_left hwE hBn) (mul_nonneg hBn hWn) hL)
      exact hsum.trans (add_le_add (roundPhysicalWordL2_le_sobolev J hf (by omega)) hra)
    have hgrad : (1 / 4 : ℝ) * (∑ ij : Plane, roundPhysicalWordL2 J (v ++ [ij, ij]) hg)
        ≤ (9 / 4 : ℝ) * E := by
      have hb := Finset.sum_le_sum (s := Finset.univ) fun (ij : Plane) _ =>
        hgE (v ++ [ij, ij]) (by simp) (by simp; omega)
      have hc := mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (1 / 4 : ℝ))
      refine hc.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring
    have hcomm := (list_sum_map_le_mul_length (rotationCoefficientSplits v) _ _
      (hterm v hv)).trans (mul_le_mul_of_nonneg_right
        (rotationCoefficientSplits_card_le v (m := m) (by omega)) (by positivity : 0 ≤ 134 * B * W * U))
    refine hp'.trans (add_le_add ((add_le_add hf' hgrad).trans ?_) hcomm)
    dsimp only [K]
    nlinarith only [hEn, hFn, mul_nonneg hFn (mul_nonneg hL hBn)]
  have hsum := Finset.sum_le_sum (s := roundPhysicalWords (m - 1))
    fun v hv => hword v (mem_roundPhysicalWords.mp hv)
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  change s / 2 * U ≤ N * (K * (E + F) + 2 ^ m * (134 * B * W * U)) at hsum
  have hδD : D * δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 4 * (1 + D))]
    linarith only [hD]
  have hDW : D * W ≤ (1 / 4 : ℝ) * s :=
    (mul_le_mul_of_nonneg_left hsmall hD).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδD hs.le)
  have hAbs := mul_le_mul_of_nonneg_right hDW hUn
  have hsum' : s / 2 * U ≤ N * K * (E + F) + D * W * U := by
    convert hsum using 1
    dsimp [D]
    ring
  have hfin : s * U ≤ 4 * N * K * (E + F) := by linarith only [hsum', hAbs]
  exact hfin.trans (by
    have h := mul_nonneg (by linarith only [hK] : 0 ≤ K) (add_nonneg hEn hFn)
    nlinarith only [h])

end NLW
