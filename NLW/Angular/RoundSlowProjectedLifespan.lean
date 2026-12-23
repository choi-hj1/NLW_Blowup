module

public import NLW.Angular.RoundSlowPolynomialLimit
public import NLW.Angular.RoundSlowNonlinearEnergy
public import NLW.Angular.SymmetricLifespan

import all NLW.Angular.RoundSlowCauchy
import all NLW.Angular.RoundSlowPolynomialLimit
import all NLW.Acoustic.ShiftedTorusContinuation
import NLW.Angular.MixedLaplacian
import NLW.Angular.LowTransfer
import NLW.Angular.TracePropagation
import NLW.Angular.RoundSlowTameMass
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite-dimensional evolution of the round slow system -/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The trial space has a linear lift to ambient polynomials of the same degree. -/
theorem exists_roundPolynomialTrial_linear_lift (n : ℕ) :
    ∃ L : roundPolynomialTrial n →ₗ[ℝ] roundPolynomialSpace n,
      ∀ v, roundSphereL2 (contDiff_of_mem_roundPolynomialSpace (L v).property).continuous =
        (v : Lp ℝ 2 sphereProb) := by
  classical
  let V := roundPolynomialTrial n
  let b := Module.finBasis ℝ V
  have hb (i : Fin (Module.finrank ℝ V)) :
      ∃ p : roundPolynomialSpace n, roundPolynomialRestriction n p =
        (b i : Lp ℝ 2 sphereProb) := by
    obtain ⟨p, hp, he⟩ := mem_roundPolynomialTrial_iff.mp (b i).property
    exact ⟨⟨p, hp⟩, he⟩
  choose p hp using hb
  let L := b.constr ℝ p
  have he : (roundPolynomialRestriction n).comp L = V.subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, b.constr_basis]
    exact hp i
  exact ⟨L, fun v => DFunLike.congr_fun he v⟩

/-- A fixed linear choice of ambient representative for spherical polynomial coefficients. -/
noncomputable def roundPolynomialTrialLift (n : ℕ) :
    roundPolynomialTrial n →ₗ[ℝ] roundPolynomialSpace n :=
  (exists_roundPolynomialTrial_linear_lift n).choose

/-- Restriction of the chosen ambient representative recovers the trial coefficient. -/
theorem roundSphereL2_roundPolynomialTrialLift (n : ℕ) (v : roundPolynomialTrial n) :
    roundSphereL2
      (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n v).property).continuous =
      (v : Lp ℝ 2 sphereProb) :=
  (exists_roundPolynomialTrial_linear_lift n).choose_spec v

/-- Each scaled rotation word of the lifted polynomial is a continuous linear
function of the trial coefficients, with values in continuous spherical functions. -/
noncomputable def roundPolynomialTrialWord (n : ℕ) (J : ℝ)
    (word : List (Fin 3 × Fin 3)) : roundPolynomialTrial n →L[ℝ] C(UnitSphere, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        ⟨fun x => scaledAngularWord J word (roundPolynomialTrialLift n v) x,
          (contDiff_scaledAngularWord J word
            (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n v).property)).continuous.comp continuous_subtypeVal⟩
      map_add' := fun u v => by
        ext x
        change scaledAngularWord J word (↑(roundPolynomialTrialLift n (u + v))) x = _
        rw [map_add]
        exact congrFun (by
          simpa only [one_mul] using scaledAngularWord_add_const_mul J 1 word
            (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n u).property)
            (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n v).property))
          (x : Space)
      map_smul' := fun c v => by
        ext x
        change scaledAngularWord J word (↑(roundPolynomialTrialLift n (c • v))) x = _
        rw [map_smul]
        exact congrFun (scaledAngularWord_const_mul J c word
          (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n v).property))
          (x : Space) }

/-- Evaluation of a trial word uses the ambient lift and the actual scaled rotations. -/
theorem roundPolynomialTrialWord_apply (n : ℕ) (J : ℝ) (word : List (Fin 3 × Fin 3))
    (v : roundPolynomialTrial n) (x : UnitSphere) :
    roundPolynomialTrialWord n J word v x =
      scaledAngularWord J word (roundPolynomialTrialLift n v) x := by
  unfold roundPolynomialTrialWord
  rfl

/-- The scaled round Laplacian divided by two is linear on trial coefficients. -/
noncomputable def roundPolynomialTrialHalfLaplace (n : ℕ) (J : ℝ) :
    roundPolynomialTrial n →L[ℝ] C(UnitSphere, ℝ) :=
  (1 / 4 : ℝ) • ∑ ij : Fin 3 × Fin 3, roundPolynomialTrialWord n J [ij, ij]

/-- The trial-space second-order operator is the actual scaled round Laplacian divided by two. -/
theorem roundPolynomialTrialHalfLaplace_apply (n : ℕ) {J : ℝ} (hJ : 0 < J)
    (v : roundPolynomialTrial n) (x : UnitSphere) :
    roundPolynomialTrialHalfLaplace n J v x =
      ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (roundPolynomialTrialLift n v) x := by
  have h := inv_sq_mul_scaledAngularWord_sphericalLaplaceAt hJ
    (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n v).property) [] x
  simp only [List.nil_append] at h
  change (J ^ 2)⁻¹ * sphericalLaplaceAt (roundPolynomialTrialLift n v) x = _ at h
  simp only [roundPolynomialTrialHalfLaplace, smul_apply, sum_apply,
    roundPolynomialTrialWord_apply, smul_eq_mul]
  linarith only [h]

private noncomputable def roundSlowTrialValue (n : ℕ) (r : ℝ → ℝ)
    (t : ℝ) (w : roundPolynomialTrial n) : C(UnitSphere, ℝ) :=
  ContinuousMap.const UnitSphere (r t) + roundPolynomialTrialWord n 1 [] w

/-- The slow mass evaluated on a polynomial trial velocity. -/
noncomputable def roundSlowTrialMass (n : ℕ) (c : ℝ) (r : ℝ → ℝ)
    (t : ℝ) (w : roundPolynomialTrial n) : C(UnitSphere, ℝ) :=
  Ring.inverse (roundSlowTrialValue n r t w) + ContinuousMap.const UnitSphere (t - 1 - c)

private theorem roundSlowTrialValue_unit (n : ℕ) (r : ℝ → ℝ) (t : ℝ)
    (w : roundPolynomialTrial n) (h : ∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] w x) :
    IsUnit (roundSlowTrialValue n r t w) :=
  (ContinuousMap.isUnit_iff_forall_isUnit _).mpr fun x => isUnit_iff_ne_zero.mpr (h x).ne'

private theorem roundSlowTrialValue_inverse_apply (n : ℕ) (r : ℝ → ℝ) (t : ℝ)
    (w : roundPolynomialTrial n) (h : ∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] w x)
    (x : UnitSphere) :
    Ring.inverse (roundSlowTrialValue n r t w) x =
      (r t + roundPolynomialTrialWord n 1 [] w x)⁻¹ := by
  have he := congrArg (fun f : C(UnitSphere, ℝ) => f x)
    (Ring.mul_inverse_cancel _ (roundSlowTrialValue_unit n r t w h))
  change (r t + roundPolynomialTrialWord n 1 [] w x) *
    Ring.inverse (roundSlowTrialValue n r t w) x = 1 at he
  apply (mul_left_cancel₀ (h x).ne')
  rw [he, mul_inv_cancel₀ (h x).ne']

/-- The mass is the reciprocal of the total velocity plus the affine time term. -/
theorem roundSlowTrialMass_apply (n : ℕ) (c : ℝ) (r : ℝ → ℝ) (t : ℝ)
    (w : roundPolynomialTrial n) (h : ∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] w x)
    (x : UnitSphere) :
    roundSlowTrialMass n c r t w x =
      1 / (r t + roundPolynomialTrialWord n 1 [] w x) - 1 + t - c := by
  change Ring.inverse (roundSlowTrialValue n r t w) x + (t - 1 - c) = _
  rw [roundSlowTrialValue_inverse_apply n r t w h x, one_div]
  ring

private noncomputable def roundSlowTrialForcing (n : ℕ) (J : ℝ) (r : ℝ → ℝ)
    (source : ℝ → C(UnitSphere, ℝ)) (t : ℝ) (w g : roundPolynomialTrial n) :
    C(UnitSphere, ℝ) :=
  source t - roundPolynomialTrialHalfLaplace n J g +
    (deriv r t / r t) •
      (Ring.inverse (roundSlowTrialValue n r t w) * roundPolynomialTrialWord n 1 [] w)

/-- The coupled spherical Galerkin vector field uses the compressed mass for the
velocity and the time integral equation for the potential. -/
noncomputable def roundSlowTrialField (n : ℕ) (J c : ℝ) (r : ℝ → ℝ)
    (source : ℝ → C(UnitSphere, ℝ)) (t : ℝ)
    (z : roundPolynomialTrial n × roundPolynomialTrial n) :
    roundPolynomialTrial n × roundPolynomialTrial n :=
  (Ring.inverse
      (graphGalerkinCompression (roundPolynomialTrial n)
        (roundSphereMass (roundSlowTrialMass n c r t z.1)))
      ((roundPolynomialTrial n).orthogonalProjectionOnto
        (ContinuousMap.toLp 2 sphereProb ℝ (roundSlowTrialForcing n J r source t z.1 z.2))),
    -(1 / 2 : ℝ) • z.1)

private theorem roundSlowTrialMass_unit (n : ℕ) (A : C(UnitSphere, ℝ)) {d : ℝ}
    (hd : 0 < d) (hA : ∀ x, d ≤ A x) :
    IsUnit (graphGalerkinCompression (roundPolynomialTrial n) (roundSphereMass A)) := by
  obtain ⟨e, he, _⟩ := roundPolynomialTrial_mass_exists_inverse n A hd hA
  rw [← he]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective

/-- On a positive mass margin the first component solves the compressed equation,
and the second component is exactly minus half the velocity. -/
theorem roundSlowTrialField_equation (n : ℕ) {J : ℝ} (hJ : 0 < J) (c : ℝ) (r : ℝ → ℝ)
    (source : ℝ → C(UnitSphere, ℝ)) (t : ℝ)
    (z : roundPolynomialTrial n × roundPolynomialTrial n) {d : ℝ} (hd : 0 < d)
    (hr : r t ≠ 0)
    (hR : ∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] z.1 x)
    (hA : ∀ x, d ≤ roundSlowTrialMass n c r t z.1 x) :
    let V := roundPolynomialTrial n
    let A := roundSlowTrialMass n c r t z.1
    let F := roundSlowTrialField n J c r source t z
    (∃ f : C(UnitSphere, ℝ),
      (∀ x, f x = source t x -
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (roundPolynomialTrialLift n z.2) x +
        deriv r t / ((r t + roundPolynomialTrialWord n 1 [] z.1 x) * r t) *
          roundPolynomialTrialWord n 1 [] z.1 x) ∧
      V.orthogonalProjectionOnto (roundSphereMass A F.1) =
        V.orthogonalProjectionOnto (ContinuousMap.toLp 2 sphereProb ℝ f)) ∧
      F.2 = -(1 / 2 : ℝ) • z.1 := by
  intro V A F
  let B := graphGalerkinCompression V (roundSphereMass A)
  let f := roundSlowTrialForcing n J r source t z.1 z.2
  refine ⟨⟨f, ?_, ?_⟩, rfl⟩
  · intro x
    change source t x - roundPolynomialTrialHalfLaplace n J z.2 x +
      (deriv r t / r t) * (Ring.inverse (roundSlowTrialValue n r t z.1) x *
        roundPolynomialTrialWord n 1 [] z.1 x) = _
    rw [roundPolynomialTrialHalfLaplace_apply n hJ,
      roundSlowTrialValue_inverse_apply n r t z.1 hR x]
    field_simp [hr, (hR x).ne']
  · change (B * Ring.inverse B) (V.orthogonalProjectionOnto
      (ContinuousMap.toLp 2 sphereProb ℝ f)) = _
    rw [Ring.mul_inverse_cancel _ (roundSlowTrialMass_unit n A hd hA)]
    rfl

private theorem contDiffAt_roundSlowTrialValue {n : ℕ} {k : ℕ∞ω} {r : ℝ → ℝ}
    {t : ℝ} {z : roundPolynomialTrial n × roundPolynomialTrial n}
    (hr : ContDiff ℝ k r) :
    ContDiffAt ℝ k (fun q : ℝ × (roundPolynomialTrial n × roundPolynomialTrial n) =>
      roundSlowTrialValue n r q.1 q.2.1) (t, z) := by
  let C := ContinuousLinearMap.const (R := ℝ) (M := ℝ) UnitSphere
  exact ((C.contDiff.comp (hr.comp contDiff_fst)).add
    ((roundPolynomialTrialWord n 1 []).contDiff.comp
      (contDiff_fst.comp contDiff_snd))).contDiffAt

private theorem contDiffAt_roundSlow_ringInverse {E R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing R] [NormedAlgebra ℝ R]
    [HasSummableGeomSeries R] {k : ℕ∞ω} {x : E} {f : E → R}
    (hf : ContDiffAt ℝ k f x) (hu : IsUnit (f x)) :
    ContDiffAt ℝ k (fun y => Ring.inverse (f y)) x := by
  obtain ⟨u, hu⟩ := hu
  have h : ContDiffAt ℝ k Ring.inverse (f x) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact h.comp x hf

/-- The coupled field has the stated differentiability order wherever the total velocity,
reference velocity, and compressed mass are invertible by the stated margins. -/
theorem contDiffAt_roundSlowTrialField {k : ℕ∞ω} (n : ℕ) (J c : ℝ) (r : ℝ → ℝ)
    (source : ℝ → C(UnitSphere, ℝ)) (hr : ContDiff ℝ (k + 1) r) (hf : ContDiff ℝ k source)
    (t : ℝ) (z : roundPolynomialTrial n × roundPolynomialTrial n) {d : ℝ} (hd : 0 < d)
    (hr₀ : r t ≠ 0) (hR : ∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] z.1 x)
    (hA : ∀ x, d ≤ roundSlowTrialMass n c r t z.1 x) :
    ContDiffAt ℝ k (Function.uncurry (roundSlowTrialField n J c r source)) (t, z) := by
  let V := roundPolynomialTrial n
  let q₀ := (t, z)
  let R (q : ℝ × (V × V)) := roundSlowTrialValue n r q.1 q.2.1
  let A (q : ℝ × (V × V)) := roundSlowTrialMass n c r q.1 q.2.1
  let B (q : ℝ × (V × V)) := graphGalerkinCompression V (roundSphereMass (A q))
  let f (q : ℝ × (V × V)) := roundSlowTrialForcing n J r source q.1 q.2.1 q.2.2
  let C := ContinuousLinearMap.const (R := ℝ) (M := ℝ) UnitSphere
  have hr₁ : ContDiff ℝ k r := hr.of_le (by simp)
  have hrd : ContDiff ℝ k (deriv r) := ContDiff.deriv' hr
  have hRi : ContDiffAt ℝ k (fun q => Ring.inverse (R q)) q₀ :=
    contDiffAt_roundSlow_ringInverse (contDiffAt_roundSlowTrialValue hr₁)
      (roundSlowTrialValue_unit n r t z.1 hR)
  have hAc : ContDiffAt ℝ k A q₀ := hRi.add
    ((C.contDiff.comp ((contDiff_fst.sub contDiff_const).sub contDiff_const)).contDiffAt)
  have hMass : ContDiffAt ℝ k (fun q => roundSphereMass (A q)) q₀ := by
    unfold roundSphereMass
    let L := ContinuousMap.toLp (E := ℝ) ⊤ sphereProb ℝ
    have hL : ContDiffAt ℝ k (fun q => L (A q)) q₀ := L.contDiff.contDiffAt.comp q₀ hAc
    exact ((ContinuousLinearMap.mul ℝ ℝ).holderL sphereProb ⊤ 2 2).contDiff.contDiffAt.comp q₀ hL
  have hB : ContDiffAt ℝ k B q₀ :=
    contDiffAt_const.clm_comp (hMass.clm_comp contDiffAt_const)
  have hBi : ContDiffAt ℝ k (fun q => Ring.inverse (B q)) q₀ := by
    obtain ⟨u, hu⟩ := roundSlowTrialMass_unit n _ hd hA
    have h : ContDiffAt ℝ k Ring.inverse (B q₀) := by
      change (u : V →L[ℝ] V) = B q₀ at hu
      rw [← hu]
      exact contDiffAt_ringInverse ℝ (R := V →L[ℝ] V) u
    exact h.comp q₀ hB
  have hreaction : ContDiffAt ℝ k (fun q : ℝ × (V × V) => deriv r q.1 / r q.1) q₀ :=
    (hrd.comp contDiff_fst).contDiffAt.div (hr₁.comp contDiff_fst).contDiffAt hr₀
  have hfc : ContDiffAt ℝ k f q₀ :=
    ((hf.comp contDiff_fst).contDiffAt.sub
      ((roundPolynomialTrialHalfLaplace n J).contDiff.comp
        (contDiff_snd.comp contDiff_snd)).contDiffAt).add
      (hreaction.smul (hRi.mul ((roundPolynomialTrialWord n 1 []).contDiff.comp
        (contDiff_fst.comp contDiff_snd)).contDiffAt))
  have hprojection := (V.orthogonalProjectionOnto.comp
    (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ)).contDiff.contDiffAt.comp q₀ hfc
  exact (hBi.clm_apply hprojection).prodMk
    ((contDiff_fst.comp contDiff_snd).const_smul _).contDiffAt

/-- Smooth inputs give smooth trial trajectories up to both endpoints of a
positive-margin interval. -/
theorem contDiffOn_roundSlowTrial_solution (n : ℕ) (J c : ℝ) {a b d : ℝ} (hab : a < b)
    (r : ℝ → ℝ) (source : ℝ → C(UnitSphere, ℝ)) (hr : ContDiff ℝ ∞ r)
    (hf : ContDiff ℝ ∞ source) (hd : 0 < d)
    (z : ℝ → roundPolynomialTrial n × roundPolynomialTrial n)
    (hz : IsIntervalODESolution (roundSlowTrialField n J c r source) z a b)
    (hm : ∀ t ∈ Icc a b, r t ≠ 0 ∧
      (∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] (z t).1 x) ∧
      ∀ x, d ≤ roundSlowTrialMass n c r t (z t).1 x) :
    ContDiffOn ℝ ∞ z (Icc a b) := by
  have hu := uniqueDiffOn_Icc hab
  have hDz : DifferentiableOn ℝ z (Icc a b) := fun t ht => (hz t ht).differentiableWithinAt
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr hDz.continuousOn
  | succ k hk =>
    have hdv : ContDiffOn ℝ (k : ℕ∞ω) (derivWithin z (Icc a b)) (Icc a b) := by
      have hF : ContDiffOn ℝ (k : ℕ∞ω)
          (fun t => roundSlowTrialField n J c r source t (z t)) (Icc a b) := by
        intro t ht
        obtain ⟨hr₀, hR, hA⟩ := hm t ht
        have hrk : ContDiff ℝ ((k : ℕ∞ω) + 1) r := by
          simpa only [Nat.cast_succ] using contDiff_infty.mp hr (k + 1)
        have h := contDiffAt_roundSlowTrialField (k := (k : ℕ∞ω)) n J c r source hrk
          (contDiff_infty.mp hf k) t (z t) hd hr₀ hR hA
        exact h.comp_contDiffWithinAt (f := fun s => (s, z s)) t
          (contDiffWithinAt_id.prodMk (hk t ht))
      exact hF.congr fun t ht => (hz t ht).derivWithin (hu t ht)
    have hstep : ContDiffOn ℝ ((k : ℕ∞ω) + 1) z (Icc a b) :=
      (contDiffOn_succ_iff_derivWithin hu).2 ⟨hDz, by simp, hdv⟩
    simpa only [Nat.cast_succ] using hstep

/-- Smooth dependence of the trial coefficients gives joint smoothness of
their ambient polynomial representatives. -/
theorem contDiffOn_roundPolynomialTrialLift (n : ℕ) {I : Set ℝ}
    {z : ℝ → roundPolynomialTrial n} (hz : ContDiffOn ℝ ∞ z I) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => (roundPolynomialTrialLift n (z p.1) : Space → ℝ) p.2)
      (I ×ˢ univ) := by
  classical
  let b := Module.finBasis ℝ (roundPolynomialTrial n)
  let L := roundPolynomialTrialLift n
  let e (i : Fin (Module.finrank ℝ (roundPolynomialTrial n))) :=
    (b.coord i).toContinuousLinearMap
  have he (p : ℝ × Space) : ∑ i, e i (z p.1) * (L (b i) : Space → ℝ) p.2 = (L (z p.1) : Space → ℝ) p.2 := by
    have h := congrArg (fun v : roundPolynomialTrial n => (L v : Space → ℝ) p.2) (b.sum_repr (z p.1))
    simpa only [e, b.coord_apply, LinearMap.coe_toContinuousLinearMap', map_sum, map_smul,
      Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × Space => z p.1) (I ×ˢ univ) :=
    hz.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  refine (ContDiffOn.sum (s := Finset.univ) fun i _ => ?_).congr fun p _ => (he p).symm
  have hpoly : ContDiff ℝ ∞ (fun x : Space => (L (b i) : Space → ℝ) x) :=
    contDiff_of_mem_roundPolynomialSpace (L (b i)).property
  exact ((e i).contDiff.contDiffOn.comp hp (mapsTo_univ _ _)).mul
    (hpoly.comp contDiff_snd).contDiffOn

private theorem exists_bound_and_forward_lipschitz_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → E → E} {T : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hF : ∀ q ∈ Icc 0 T ×ˢ closure Ω, ContDiffAt ℝ 1 (Function.uncurry F) q) :
    ∃ M : ℝ≥0, (∀ t ∈ Icc 0 T, ∀ z ∈ Ω, ‖F t z‖ ≤ M) ∧
      IsForwardLocallyLipschitzOn F T Ω := by
  let D := Icc (0 : ℝ) T ×ˢ closure Ω
  have hD : IsCompact D := isCompact_Icc.prod
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure)
  have hc : ContinuousOn (Function.uncurry F) D :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hD.bddAbove_image hc.norm
  let N : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨N, fun t ht z hz => (hM ⟨(t, z), ⟨ht, subset_closure hz⟩, rfl⟩).trans
    (le_max_left _ _), ?_⟩
  intro t ht z hz
  have hAt := hF (t, z) ⟨Ico_subset_Icc_self ht, subset_closure hz⟩
  obtain ⟨L, U, hU, hLU⟩ := hAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨q, hq, hqΩ⟩ := Metric.isOpen_iff.mp hΩ z hz
  let ρ : ℝ≥0 := ⟨min r q / 2, (half_pos (lt_min hr hq)).le⟩
  have hρr : (ρ : ℝ) < r := (half_lt_self (lt_min hr hq)).trans_le (min_le_left _ _)
  have hρq : (ρ : ℝ) < q := (half_lt_self (lt_min hr hq)).trans_le (min_le_right _ _)
  refine ⟨ρ, half_pos (lt_min hr hq), (closedBall_subset_ball hρq).trans hqΩ, L, ?_⟩
  intro s hs
  have hst : dist s t < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hle := hs.2.trans (min_le_right _ _)
    exact (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hle)).trans_lt hρr
  have hmem (x : E) (hx : x ∈ closedBall z ρ) : (s, x) ∈ U := by
    apply hrU
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hst, (mem_closedBall.mp hx).trans_lt hρr⟩
  rw [lipschitzOnWith_iff_dist_le_mul] at hLU ⊢
  intro x hx y hy
  have hb := hLU (s, x) (hmem x hx) (s, y) (hmem y hy)
  rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hb

/-- A bounded open trial tube with positive reciprocal and mass margins on
its closure has a bounded field and forward Lipschitz constants at each degree. -/
theorem roundSlowTrialField_bounded_tube (n : ℕ) (J c a T : ℝ) (r : ℝ → ℝ)
    (source : ℝ → C(UnitSphere, ℝ)) (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 1 source)
    {Ω : Set (roundPolynomialTrial n × roundPolynomialTrial n)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {d : ℝ} (hd : 0 < d)
    (hm : ∀ t ∈ Icc 0 T, ∀ z ∈ closure Ω,
      r (a + t) ≠ 0 ∧
      (∀ x, 0 < r (a + t) + roundPolynomialTrialWord n 1 [] z.1 x) ∧
      ∀ x, d ≤ roundSlowTrialMass n c r (a + t) z.1 x) :
    let F := fun t z => roundSlowTrialField n J c r source (a + t) z
    ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ closure Ω) ∧
    ∃ M : ℝ≥0, (∀ t ∈ Icc 0 T, ∀ z ∈ Ω, ‖F t z‖ ≤ M) ∧
      IsForwardLocallyLipschitzOn F T Ω := by
  intro F
  have hs (q : ℝ × (roundPolynomialTrial n × roundPolynomialTrial n))
      (hq : q ∈ Icc 0 T ×ˢ closure Ω) :
      ContDiffAt ℝ 1 (Function.uncurry F) q := by
    obtain ⟨h₁, h₂, h₃⟩ := hm q.1 hq.1 q.2 hq.2
    exact (contDiffAt_roundSlowTrialField (k := 1) n J c r source hr hf
      (a + q.1) q.2 hd h₁ h₂ h₃).comp q
      (((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffAt)
  exact ⟨fun q hq => (hs q hq).continuousAt.continuousWithinAt,
    exists_bound_and_forward_lipschitz_of_contDiffAt hΩ hΩb hs⟩

/-- The potential's displacement in the trial norm is controlled by the
time integral of the velocity norm. This estimate is independent of the degree. -/
theorem roundSlowTrial_potential_displacement_le (n : ℕ) {a b : ℝ}
    {w g : ℝ → roundPolynomialTrial n}
    (hw : ContinuousOn w (Icc a b))
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (-(1 / 2 : ℝ) • w t) (Icc a b) t) :
    ∀ t ∈ Icc a b, ‖g t - g a‖ ≤ (1 / 2 : ℝ) * ∫ s in a..t, ‖w s‖ := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hd : ∀ s ∈ Ioo a t, HasDerivAt g (-(1 / 2 : ℝ) • w s) s := by
    intro s hs
    exact (hg s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hwc : ContinuousOn w (uIcc a t) := by
    rw [uIcc_of_le ht.1]
    exact hw.mono hsub
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((HasDerivWithinAt.continuousOn hg).mono hsub) hd ((hwc.const_smul (-(1 / 2 : ℝ))).intervalIntegrable)
  rw [← hi]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_eq ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_const_mul]

/-- A single degree has a solution on a positive interval inside any given
positive-margin tube about its initial state. -/
theorem exists_roundSlowTrial_in_tube (n : ℕ) (J c a : ℝ) {T R : ℝ}
    (hT : 0 < T) (hR : 0 < R) (r : ℝ → ℝ) (source : ℝ → C(UnitSphere, ℝ))
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 1 source)
    (z₀ : roundPolynomialTrial n × roundPolynomialTrial n) {d : ℝ} (hd : 0 < d)
    (hm : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall z₀ R,
      r (a + t) ≠ 0 ∧
      (∀ x, 0 < r (a + t) + roundPolynomialTrialWord n 1 [] z.1 x) ∧
      ∀ x, d ≤ roundSlowTrialMass n c r (a + t) z.1 x) :
    ∃ S ∈ Ioc 0 T, ∃ z : ℝ → roundPolynomialTrial n × roundPolynomialTrial n,
      z 0 = z₀ ∧ MapsTo z (Icc 0 S) (closedBall z₀ (R / 2)) ∧
      IsIntervalODESolution (fun t v => roundSlowTrialField n J c r source (a + t) v) z 0 S := by
  let F := fun t v => roundSlowTrialField n J c r source (a + t) v
  have hclosure : closure (ball z₀ R) ⊆ closedBall z₀ R :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  obtain ⟨hFc, M, hMb, hMl⟩ := roundSlowTrialField_bounded_tube n J c a T r source hr hf
    isOpen_ball isBounded_ball hd (fun t ht z hz => hm t ht z (hclosure hz))
  let S := min T (R / (2 * ((M : ℝ) + 1)))
  have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
  have hS : 0 < S := lt_min hT (div_pos hR hden)
  have hST : S ≤ T := min_le_left _ _
  have hLip : IsForwardLocallyLipschitzOn F S (ball z₀ R) := by
    intro t ht x hx
    obtain ⟨ρ, hρ, hsub, L, hL⟩ := hMl t ⟨ht.1, ht.2.trans_le hST⟩ x hx
    exact ⟨ρ, hρ, hsub, L, fun s hs => hL s
      ⟨hs.1, hs.2.trans (min_le_min_right _ hST)⟩⟩
  have hbound (t : ℝ) (ht : t ∈ Icc 0 S) (z) (hz : z ∈ ball z₀ R) :
      ‖F t z‖ ≤ M := hMb t ⟨ht.1, ht.2.trans hST⟩ z hz
  refine ⟨S, ⟨hS, hST⟩, exists_interval_ode_of_closed_trapping hS
    (mem_ball_self hR) isClosed_closedBall (closedBall_subset_ball (half_lt_self hR))
    (hFc.mono (prod_mono (Icc_subset_Icc_right hST) subset_closure))
    hLip hbound ?_⟩
  intro b hb u hu hmaps hode t ht
  have hnorm := norm_image_sub_le_of_norm_deriv_le_segment' hode
    (fun s hs => hbound s ⟨hs.1, hs.2.le.trans hb.2⟩ _ (hmaps (Ico_subset_Icc_self hs))) t ht
  rw [hu, sub_zero] at hnorm
  rw [mem_closedBall, dist_eq_norm]
  have htime : t ≤ R / (2 * ((M : ℝ) + 1)) :=
    ht.2.trans (hb.2.trans (min_le_right _ _))
  calc
    ‖u t - z₀‖ ≤ (M : ℝ) * t := hnorm
    _ ≤ ((M : ℝ) + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht.1
    _ ≤ R / 2 := by
      have h := (le_div_iff₀ hden).mp htime
      linarith only [h]

private theorem tendstoUniformlyOn_roundSlow_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {u : ℕ → ℝ → E} {U : ℝ → E}
    (hc : ∀ n, ContinuousOn (u n) (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (h : TendstoUniformlyOn u U atTop (Icc a b)) :
    TendstoUniformlyOn (fun n t => ∫ s in a..t, u n s) (fun t => ∫ s in a..t, U s)
      atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  let δ := ε / (b - a + 1)
  have hden : 0 < b - a + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [h δ hδ] with n hn t ht
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_sub
    ((hc n).mono hsub).intervalIntegrable (hU.mono hsub).intervalIntegrable]
  calc
    _ ≤ δ * |t - a| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
      (by simpa only [dist_comm, dist_eq_norm] using (hn s (hsub (uIoc_subset_uIcc hs))).le)
    _ ≤ δ * (b - a) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hδ.le
    _ < ε := by
      have he : δ * (b - a + 1) = ε := div_mul_cancel₀ ε hden.ne'
      linarith only [he, hδ]

/-- Uniform convergence of a velocity word on a chosen subsequence gives
uniform convergence of the corresponding potential word on the same
subsequence, for zero initial potential perturbation. -/
theorem tendstoUniformlyOn_roundSlowTrial_integrated_word {a b J : ℝ} (hab : a ≤ b)
    (φ : ℕ → ℕ) (word : List (Fin 3 × Fin 3))
    (w g : (n : ℕ) → ℝ → roundPolynomialTrial (φ n))
    (W : ℝ → C(UnitSphere, ℝ)) (hW : ContinuousOn W (Icc a b))
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hg₀ : ∀ n, g n a = 0)
    (hg : ∀ n t, t ∈ Icc a b →
      HasDerivWithinAt (g n) (-(1 / 2 : ℝ) • w n t) (Icc a b) t)
    (hconv : TendstoUniformlyOn (fun n t => roundPolynomialTrialWord (φ n) J word (w n t))
      W atTop (Icc a b)) :
    TendstoUniformlyOn (fun n t => roundPolynomialTrialWord (φ n) J word (g n t))
      (fun t => ∫ s in a..t, -(1 / 2 : ℝ) • W s) atTop (Icc a b) := by
  let L := fun n => roundPolynomialTrialWord (φ n) J word
  let k : ℝ := -(1 / 2)
  have hc (n : ℕ) : ContinuousOn (fun t => k • L n (w n t)) (Icc a b) :=
    ((L n).continuous.comp_continuousOn (hw n)).const_smul k
  have hscale : TendstoUniformlyOn (fun n t => k • L n (w n t))
      (fun t => k • W t) atTop (Icc a b) :=
    (uniformContinuous_const_smul k).comp_tendstoUniformlyOn hconv
  have hint := tendstoUniformlyOn_roundSlow_integral hab hc
    (hW.const_smul k) hscale
  refine hint.congr (Eventually.of_forall fun n t ht => ?_)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have he (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun p => L n (g n p)) (k • L n (w n s)) (Icc a b) s := by
    change HasDerivWithinAt ((L n) ∘ g n) (k • L n (w n s)) (Icc a b) s
    rw [← map_smul]
    exact (L n).hasFDerivAt.comp_hasDerivWithinAt s (hg n s hs)
  have hi : IntervalIntegrable (fun s => k • L n (w n s)) volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (hc n).mono hsub
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((HasDerivWithinAt.continuousOn he).mono hsub)
    (fun s hs => (he s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) hi
  simpa only [hg₀ n, map_zero, sub_zero] using hFTC

/-- Spatial word compactness for the trial velocities propagates to the
potential words by time integration along the very same subsequence. -/
theorem exists_subseq_roundSlowTrial_integrated_words {a b J : ℝ} (hab : a ≤ b)
    (hJ : 0 < J) (m : ℕ) (w g : (n : ℕ) → ℝ → roundPolynomialTrial n) (B D : ℝ≥0)
    (hw : ∀ n, ContinuousOn (w n) (Icc a b))
    (hg₀ : ∀ n, g n a = 0)
    (hg : ∀ n t, t ∈ Icc a b →
      HasDerivWithinAt (g n) (-(1 / 2 : ℝ) • w n t) (Icc a b) t)
    (hb : ∀ n t, t ∈ Icc a b → ∀ v : List (Fin 3 × Fin 3), v.length ≤ m + 1 →
      ∀ x : UnitSphere, ‖roundPolynomialTrialWord n J v (w n t) x‖ ≤ B)
    (ht : ∀ n (x : UnitSphere) (v : List (Fin 3 × Fin 3)), v.length ≤ m →
      ∀ t ∈ Icc a b, ∃ d : ℝ, ‖d‖ ≤ D ∧
        HasDerivWithinAt (fun s => roundPolynomialTrialWord n J v (w n s) x)
          d (Icc a b) t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ W : List (Fin 3 × Fin 3) → ℝ → C(UnitSphere, ℝ),
        ∀ v, v.length ≤ m →
          ContinuousOn (W v) (Icc a b) ∧
          (∀ t : Icc a b, ∀ x,
            W v t x = scaledSphereWord J v (fun y => W [] t y) x) ∧
          TendstoUniformlyOn (fun n t => roundPolynomialTrialWord (φ n) J v (w (φ n) t))
            (W v) atTop (Icc a b) ∧
          TendstoUniformlyOn (fun n t => roundPolynomialTrialWord (φ n) J v (g (φ n) t))
            (fun t => ∫ s in a..t, -(1 / 2 : ℝ) • W v s) atTop (Icc a b) := by
  classical
  let u (n : ℕ) (t : ℝ) : Space → ℝ := roundPolynomialTrialLift n (w n t)
  obtain ⟨φ, hφ, V, hV⟩ := exists_subseq_tendstoUniformly_roundSlow_scaledSphereWord hJ m u B D
    (fun n t => contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (w n t)).property)
    (fun n t ht v hv x => by simpa only [roundPolynomialTrialWord_apply] using hb n t ht v hv x)
    (fun n x v hv t ht₀ => by
      have h := ht n x v hv t ht₀
      simpa only [roundPolynomialTrialWord_apply] using h)
  let F (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ m) (t : Icc a b) :
      C(UnitSphere, ℝ) :=
    ⟨scaledSphereWord J v (V t), (hV v hv).1.comp (continuous_const.prodMk continuous_id)⟩
  let W (v : List (Fin 3 × Fin 3)) (t : ℝ) : C(UnitSphere, ℝ) :=
    if hv : v.length ≤ m then F v hv (projIcc a b hab t) else 0
  have he (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ m) (t : Icc a b) :
      W v t = F v hv t := by
    rw [show W v t = F v hv (projIcc a b hab t) from dite_eq_left hv, projIcc_val]
  refine ⟨φ, hφ, W, fun v hv => ?_⟩
  have hW : ContinuousOn (W v) (Icc a b) := by
    have hF : Continuous (F v hv) :=
      ContinuousMap.continuous_of_continuous_uncurry _ (hV v hv).1
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hF.congr fun t => (he v hv t).symm)
  have hconv : TendstoUniformlyOn
      (fun n t => roundPolynomialTrialWord (φ n) J v (w (φ n) t))
      (W v) atTop (Icc a b) := by
    apply roundSlow_uniformOn_continuousMap_iff.mpr
    have hleft : (fun n (q : ↥(Icc a b) × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J v (w (φ n) q.1) q.2) =
      (fun n q => scaledAngularWord J v (u (φ n) q.1) q.2) := by
      funext n q
      exact roundPolynomialTrialWord_apply (φ n) J v (w (φ n) q.1) q.2
    have hright : (fun q : ↥(Icc a b) × UnitSphere => W v q.1 q.2) =
      (fun q => scaledSphereWord J v (V q.1) q.2) := by
      funext q
      exact congrArg (fun f : C(UnitSphere, ℝ) => f q.2) (he v hv q.1)
    rw [hleft, hright]
    exact (hV v hv).2
  refine ⟨hW, ?_, hconv, ?_⟩
  · intro t x
    rw [he v hv t]
    have hh : (fun y => W [] t y) = V t := by
      funext y
      rw [he [] (Nat.zero_le _) t]
      rfl
    rw [hh]
    rfl
  · exact tendstoUniformlyOn_roundSlowTrial_integrated_word hab φ v
      (fun n => w (φ n)) (fun n => g (φ n)) (W v) hW
      (fun n => hw (φ n)) (fun n => hg₀ (φ n)) (fun n => hg (φ n)) hconv

private theorem toLp_roundPolynomialTrialWord_zero (n : ℕ) (v : roundPolynomialTrial n) :
    ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (roundPolynomialTrialWord n 1 [] v) =
      (v : Lp ℝ 2 sphereProb) := by
  rw [← roundSphereL2_roundPolynomialTrialLift n v]
  unfold roundSphereL2
  congr 1

private theorem toLp_roundSlowTrial_mass_mul (n : ℕ) (A : C(UnitSphere, ℝ))
    (v : roundPolynomialTrial n) :
    ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (A * roundPolynomialTrialWord n 1 [] v) =
      roundSphereMass A (v : Lp ℝ 2 sphereProb) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp sphereProb (p := 2) (𝕜 := ℝ)
      (A * roundPolynomialTrialWord n 1 [] v),
    coe_roundSphereMass A (v : Lp ℝ 2 sphereProb),
    ContinuousMap.coeFn_toLp sphereProb (p := 2) (𝕜 := ℝ)
      (roundPolynomialTrialWord n 1 [] v)] with x h₁ h₂ h₃
  rw [toLp_roundPolynomialTrialWord_zero] at h₃
  rw [h₁, h₂, h₃]
  rfl

/-- The trial field gives the projected equation for any continuous
ambient representatives of the mass and reaction source. -/
theorem roundSlowTrialField_projected_ambient (n : ℕ) {J : ℝ} (hJ : 0 < J)
    (c : ℝ) (r : ℝ → ℝ) (source : ℝ → C(UnitSphere, ℝ)) (t : ℝ)
    (z : roundPolynomialTrial n × roundPolynomialTrial n) {d : ℝ} (hd : 0 < d)
    (hr : r t ≠ 0) (hR : ∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] z.1 x)
    (hA : ∀ x, d ≤ roundSlowTrialMass n c r t z.1 x)
    {mass forcing : Space → ℝ} (hmass : Continuous mass) (hforcing : Continuous forcing)
    (hm : ∀ x : UnitSphere, mass x = roundSlowTrialMass n c r t z.1 x)
    (hf : ∀ x : UnitSphere, forcing x = source t x +
      deriv r t / ((r t + roundPolynomialTrialWord n 1 [] z.1 x) * r t) *
        roundPolynomialTrialWord n 1 [] z.1 x) :
    let u := roundPolynomialTrialLift n (roundSlowTrialField n J c r source t z).1
    let g := roundPolynomialTrialLift n z.2
    let hu := contDiff_of_mem_roundPolynomialSpace u.property
    let hg := contDiff_of_mem_roundPolynomialSpace g.property
    let hLap := (continuous_const (y := (J ^ 2)⁻¹ / 2)).mul
      (contDiff_sphericalLaplaceAt hg).continuous
    (roundPolynomialTrial n).starProjection
      (roundSphereL2 ((hmass.mul hu.continuous).add hLap)) =
      (roundPolynomialTrial n).starProjection (roundSphereL2 hforcing) := by
  intro u g hu hg hLap
  let V := roundPolynomialTrial n
  let F := roundSlowTrialField n J c r source t z
  let A := roundSlowTrialMass n c r t z.1
  let L := roundPolynomialTrialHalfLaplace n J z.2
  let Tu := roundPolynomialTrialWord n 1 [] F.1
  let P := ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
  obtain ⟨⟨f, hfx, hproj⟩, _⟩ :=
    roundSlowTrialField_equation n hJ c r source t z hd hr hR hA
  have hleft : roundSphereL2 ((hmass.mul hu.continuous).add hLap) = P (A * Tu + L) := by
    unfold roundSphereL2
    congr 1
    ext x
    change mass x * (u : Space → ℝ) x + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt g x =
      roundSlowTrialMass n c r t z.1 x * roundPolynomialTrialWord n 1 [] F.1 x +
        roundPolynomialTrialHalfLaplace n J z.2 x
    simp only [hm, roundPolynomialTrialWord_apply, roundPolynomialTrialHalfLaplace_apply n hJ,
      scaledAngularWord, u, g, F]
  have hright : roundSphereL2 hforcing = P (f + L) := by
    unfold roundSphereL2
    congr 1
    ext x
    change forcing x = f x + L x
    rw [hf, hfx, roundPolynomialTrialHalfLaplace_apply n hJ]
    ring
  rw [hleft, hright, map_add, map_add, toLp_roundSlowTrial_mass_mul, map_add, map_add]
  exact congrArg (fun q : V => (q : Lp ℝ 2 sphereProb) + V.starProjection (P L)) hproj

/-- The classical mass equation follows from uniform convergence of the
trial velocities and scaled Laplacians on a common closed interval. -/
theorem roundSlowTrial_classical_mass_limit {a b c d J : ℝ} (hab : a < b) (hd : 0 < d)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r)
    (source : ℝ → C(UnitSphere, ℝ)) (hf : ContDiff ℝ 1 source)
    (z : (n : ℕ) → ℝ → roundPolynomialTrial (φ n) × roundPolynomialTrial (φ n))
    (hz : ∀ n, IsIntervalODESolution (roundSlowTrialField (φ n) J c r source) (z n) a b)
    (W L : ℝ → C(UnitSphere, ℝ))
    (hW : ContinuousOn W (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hwconv : TendstoUniformlyOn
      (fun n t => roundPolynomialTrialWord (φ n) 1 [] (z n t).1) W atTop (Icc a b))
    (hlconv : TendstoUniformlyOn
      (fun n t => roundPolynomialTrialHalfLaplace (φ n) J (z n t).2) L atTop (Icc a b))
    (hwb : ∃ B : ℝ, ∀ n t, t ∈ Icc a b →
      ‖roundPolynomialTrialWord (φ n) 1 [] (z n t).1‖ ≤ B)
    (hrb : ∀ t ∈ Icc a b, d ≤ r t)
    (hpos : ∀ n t, t ∈ Icc a b → ∀ x,
      d ≤ r t + roundPolynomialTrialWord (φ n) 1 [] (z n t).1 x ∧
      d ≤ roundSlowTrialMass (φ n) c r t (z n t).1 x) :
    ∀ t ∈ Icc a b, ∀ x,
      d ≤ r t + W t x ∧ d ≤ 1 / (r t + W t x) - 1 + t - c ∧
      HasDerivWithinAt (fun s => W s x)
        ((source t x - L t x + deriv r t / ((r t + W t x) * r t) * W t x) /
          (1 / (r t + W t x) - 1 + t - c)) (Icc a b) t := by
  let w n t := roundPolynomialTrialWord (φ n) 1 [] (z n t).1
  let lap n t := roundPolynomialTrialHalfLaplace (φ n) J (z n t).2
  let F n t := roundSlowTrialField (φ n) J c r source t (z n t)
  let A n t := roundSlowTrialMass (φ n) c r t (z n t).1
  let recip n t := Ring.inverse (roundSlowTrialValue (φ n) r t (z n t).1)
  let wt n t := roundPolynomialTrialWord (φ n) 1 [] (F n t).1
  let reaction n t := (deriv r t / r t) • (recip n t * w n t)
  let H n t := A n t * wt n t - reaction n t
  let f n t := source t - lap n t
  have hc (n : ℕ) : ContinuousOn (z n) (Icc a b) := HasDerivWithinAt.continuousOn (hz n)
  have hq (n : ℕ) : ContinuousOn (fun t => (t, z n t)) (Icc a b) :=
    continuousOn_id.prodMk (hc n)
  have hwc (n : ℕ) : ContinuousOn (w n) (Icc a b) :=
    (roundPolynomialTrialWord (φ n) 1 []).continuous.comp_continuousOn (hc n).fst
  have hlc (n : ℕ) : ContinuousOn (lap n) (Icc a b) :=
    (roundPolynomialTrialHalfLaplace (φ n) J).continuous.comp_continuousOn (hc n).snd
  have hR n t ht x : 0 < r t + w n t x := hd.trans_le (hpos n t ht x).1
  have hrc (n : ℕ) : ContinuousOn (recip n) (Icc a b) := by
    intro t ht
    have h := contDiffAt_roundSlow_ringInverse
      (contDiffAt_roundSlowTrialValue (n := φ n) (k := 1) (t := t) (z := z n t) (hr.of_le (by norm_num)))
      (roundSlowTrialValue_unit (φ n) r t (z n t).1 (hR n t ht))
    exact h.continuousAt.comp_continuousWithinAt (f := fun s => (s, z n s)) (hq n t ht)
  have hAc (n : ℕ) : ContinuousOn (A n) (Icc a b) := by
    change ContinuousOn (recip n + fun t => ContinuousMap.const UnitSphere (t - 1 - c)) (Icc a b)
    exact (hrc n).add (((ContinuousLinearMap.const (R := ℝ) (M := ℝ) UnitSphere).continuous.comp
      ((continuous_id.sub continuous_const).sub continuous_const)).continuousOn)
  have hwtc (n : ℕ) : ContinuousOn (wt n) (Icc a b) := by
    have hFc : ContinuousOn (F n) (Icc a b) := by
      intro t ht
      have h := contDiffAt_roundSlowTrialField (k := 1) (φ n) J c r source hr hf t (z n t) hd
        (hd.trans_le (hrb t ht)).ne' (hR n t ht) (fun x => (hpos n t ht x).2)
      exact h.continuousAt.comp_continuousWithinAt (f := fun s => (s, z n s)) (hq n t ht)
    exact (roundPolynomialTrialWord (φ n) 1 []).continuous.comp_continuousOn hFc.fst
  have hreact (n : ℕ) : ContinuousOn (reaction n) (Icc a b) := by
    have hdr : ContDiff ℝ 1 (deriv r) := ContDiff.deriv' hr
    change ContinuousOn ((fun t => deriv r t / r t) • (recip n * w n)) (Icc a b)
    exact (hdr.continuous.continuousOn.div hr.continuous.continuousOn
      (fun t ht => (hd.trans_le (hrb t ht)).ne')).smul ((hrc n).mul (hwc n))
  have hproj n t (ht : t ∈ Icc a b) :
      (roundPolynomialTrial (φ n)).starProjection (ContinuousMap.toLp 2 sphereProb ℝ (H n t)) =
      (roundPolynomialTrial (φ n)).starProjection (ContinuousMap.toLp 2 sphereProb ℝ (f n t)) := by
    let V := roundPolynomialTrial (φ n)
    let B := graphGalerkinCompression V (roundSphereMass (A n t))
    let P := V.orthogonalProjectionOnto.comp (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ)
    have he : P (A n t * wt n t) = P (f n t + reaction n t) := by
      change V.orthogonalProjectionOnto
        (ContinuousMap.toLp 2 sphereProb ℝ (A n t * wt n t)) = _
      rw [toLp_roundSlowTrial_mass_mul]
      change (B * Ring.inverse B) (P (f n t + reaction n t)) = _
      rw [Ring.mul_inverse_cancel _ (roundSlowTrialMass_unit (φ n) _ hd
        (fun x => (hpos n t ht x).2))]
      rfl
    have he' : P (H n t) = P (f n t) := by
      change P (A n t * wt n t - reaction n t) = _
      rw [map_sub, he, map_add, add_sub_cancel_right]
    exact congrArg Subtype.val he'
  have hsource : TendstoUniformlyOn (fun _ : ℕ => source) source atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  apply roundPolynomialTrial_classical_mass_limit (c := c) hab hd hφ r (hr.of_le (by norm_num))
    w wt f H W (fun t => source t - L t) hW (hf.continuous.continuousOn.sub hL)
    hwconv (hsource.sub hlconv)
    hwc (fun n => hf.continuous.continuousOn.sub (hlc n))
    (fun n => ((hAc n).mul (hwtc n)).sub (hreact n)) hwb hrb ?_ ?_ ?_ hproj
  · intro n t ht x
    have ha := roundSlowTrialMass_apply (φ n) c r t (z n t).1 (hR n t ht) x
    exact ⟨(hpos n t ht x).1, ha ▸ (hpos n t ht x).2⟩
  · intro n t ht x
    let E := (ContinuousMap.evalCLM ℝ x).comp
      ((roundPolynomialTrialWord (φ n) 1 []).comp
        (ContinuousLinearMap.fst ℝ (roundPolynomialTrial (φ n)) (roundPolynomialTrial (φ n))))
    exact E.hasFDerivAt.comp_hasDerivWithinAt t (hz n t ht)
  · intro n t ht x
    change A n t x * wt n t x - (deriv r t / r t) * (recip n t x * w n t x) = _
    rw [roundSlowTrialMass_apply (φ n) c r t (z n t).1 (hR n t ht) x]
    change _ - (deriv r t / r t) *
      (Ring.inverse (roundSlowTrialValue (φ n) r t (z n t).1) x * w n t x) = _
    rw [roundSlowTrialValue_inverse_apply (φ n) r t (z n t).1 (hR n t ht) x]
    change
      (1 / (r t + w n t x) - 1 + t - c) * wt n t x -
        (deriv r t / r t) * ((r t + w n t x)⁻¹ * w n t x) =
      (1 / (r t + w n t x) - 1 + t - c) * wt n t x -
        deriv r t / ((r t + w n t x) * r t) * w n t x
    congr 1
    field_simp [(hR n t ht x).ne', (hd.trans_le (hrb t ht)).ne']

/-- The potential word limits identify the actual spherical Laplacian of
the zero-word limit. -/
theorem roundSlowTrial_halfLaplace_limit {a b J : ℝ} (hJ : J ≠ 0)
    {φ : ℕ → ℕ} (g : (n : ℕ) → ℝ → roundPolynomialTrial (φ n))
    (hg : ∀ n, ContinuousOn (g n) (Icc a b))
    (G : List (Fin 3 × Fin 3) → ℝ → C(UnitSphere, ℝ))
    (hG : ∀ v, v.length ≤ 2 → TendstoUniformlyOn
      (fun n t => roundPolynomialTrialWord (φ n) J v (g n t)) (G v) atTop (Icc a b)) :
    ∃ L : ℝ → C(UnitSphere, ℝ), ContinuousOn L (Icc a b) ∧
      TendstoUniformlyOn (fun n t => roundPolynomialTrialHalfLaplace (φ n) J (g n t))
        L atTop (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ x,
        L t x = ((J ^ 2)⁻¹ / 2) * sphereLaplacian (fun y => G [] t y) x := by
  classical
  let L (t : ℝ) := (1 / 4 : ℝ) • ∑ ij : Fin 3 × Fin 3, G [ij, ij] t
  have hsum (s : Finset (Fin 3 × Fin 3)) : TendstoUniformlyOn
      (fun n t => ∑ ij ∈ s, roundPolynomialTrialWord (φ n) J [ij, ij] (g n t))
      (fun t => ∑ ij ∈ s, G [ij, ij] t) atTop (Icc a b) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Metric.tendstoUniformlyOn_iff, dist_self]
      exact fun _ hε => Eventually.of_forall fun _ _ _ => hε
    | insert ij s hij hs =>
      have hleft :
          (fun n t => ∑ k ∈ insert ij s, roundPolynomialTrialWord (φ n) J [k, k] (g n t)) =
          ((fun n t => roundPolynomialTrialWord (φ n) J [ij, ij] (g n t)) +
            fun n t => ∑ k ∈ s, roundPolynomialTrialWord (φ n) J [k, k] (g n t)) := by
        funext n t
        exact Finset.sum_insert hij
      have hright : (fun t => ∑ k ∈ insert ij s, G [k, k] t) =
          (G [ij, ij] + fun t => ∑ k ∈ s, G [k, k] t) := by
        funext t
        exact Finset.sum_insert hij
      rw [hleft, hright]
      exact (hG [ij, ij] le_rfl).add hs
  have hconv : TendstoUniformlyOn
      (fun n t => roundPolynomialTrialHalfLaplace (φ n) J (g n t)) L atTop (Icc a b) := by
    simpa only [roundPolynomialTrialHalfLaplace, smul_apply, sum_apply, Function.comp_def, L] using
      (uniformContinuous_const_smul (1 / 4 : ℝ)).comp_tendstoUniformlyOn (hsum Finset.univ)
  refine ⟨L, hconv.continuousOn (Frequently.of_forall fun n =>
    (roundPolynomialTrialHalfLaplace (φ n) J).continuous.comp_continuousOn (hg n)), hconv, ?_⟩
  let u (n : ℕ) (t : ℝ) : Space → ℝ := roundPolynomialTrialLift (φ n) (g n t)
  let v (q : ↥(Icc a b) × UnitSphere) (word : {v : List (Fin 3 × Fin 3) // v.length ≤ 2}) :=
    G word q.1 q.2
  have hl (word : {v : List (Fin 3 × Fin 3) // v.length ≤ 2}) :
      TendstoUniformly (fun n (q : ↥(Icc a b) × UnitSphere) =>
        scaledAngularWord J word.val (u n q.1) q.2) (fun q => v q word) atTop := by
    simpa only [roundPolynomialTrialWord_apply] using
      roundSlow_uniformOn_continuousMap_iff.mp (hG word word.property)
  have hvc (word : {v : List (Fin 3 × Fin 3) // v.length ≤ 2}) :
      Continuous (fun q => v q word) :=
    (hl word).continuous (Frequently.of_forall fun n => by
      have hh : Continuous
          (fun t : Icc a b => roundPolynomialTrialWord (φ n) J word (g n t)) :=
        continuousOn_iff_continuous_domRestrict.mp
          ((roundPolynomialTrialWord (φ n) J word).continuous.comp_continuousOn (hg n))
      simpa only [Function.comp_apply, roundPolynomialTrialWord_apply] using
        (hh.comp continuous_fst).eval continuous_snd)
  have he := roundSlow_scaledSphereWord_eq_limit (φ := id) hJ
    (fun n t => contDiff_of_mem_roundPolynomialSpace
      (roundPolynomialTrialLift (φ n) (g n t)).property) v hvc hl
  intro t ht x
  have hwords (ij : Fin 3 × Fin 3) :
      G [ij, ij] t x = scaledSphereWord J [ij, ij] (fun y => G [] t y) x :=
    (he ⟨t, ht⟩ [ij, ij] le_rfl x).symm
  have hLap := congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J (fun y => G [] t y)) x
  simp only [L, smul_apply, sum_apply, smul_eq_mul, hwords]
  linarith only [hLap]

/-- A uniformly convergent projected velocity has the prescribed initial
trace on the physical disk, and its equation restricts to the moving disks. -/
theorem roundSlowTrial_restrict_physicalRoundDisk {a b J : ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (p : UnitSphere) (radius : ℝ → ℝ)
    (w : (n : ℕ) → ℝ → roundPolynomialTrial (φ n)) (u₀ : C(UnitSphere, ℝ))
    (W : ℝ → C(UnitSphere, ℝ)) (data : UnitSphere → ℝ) (f : ℝ → UnitSphere → ℝ)
    (hproj : ∀ n, (w n a : Lp ℝ 2 sphereProb) =
      (roundPolynomialTrial (φ n)).starProjection (ContinuousMap.toLp 2 sphereProb ℝ u₀))
    (ha : a ≤ b)
    (hconv : TendstoUniformlyOn (fun n t => roundPolynomialTrialWord (φ n) 1 [] (w n t))
      W atTop (Icc a b))
    (hdata : EqOn u₀ data (physicalRoundDisk p J (radius a)))
    (hd : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => W s x) (f t x) (Icc a b) t) :
    EqOn (W a) data (physicalRoundDisk p J (radius a)) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ physicalRoundDisk p J (radius t),
        HasDerivWithinAt (fun s => W s x) (f t x)
          {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t := by
  let u (n : ℕ) := (roundPolynomialTrial n).starProjection (ContinuousMap.toLp 2 sphereProb ℝ u₀)
  let v (n : ℕ) : roundPolynomialTrial n :=
    ⟨u n, (roundPolynomialTrial n).starProjection_apply_mem _⟩
  let U n := roundPolynomialTrialWord n 1 [] (v n)
  have hv (n : ℕ) : v (φ n) = w n a := Subtype.ext (hproj n).symm
  have hlim : TendstoUniformly (fun n x => U (φ n) x) (W a) atTop := by
    have hh := (roundSlow_uniformOn_continuousMap_iff.mp hconv).comp
      (fun x : UnitSphere => (⟨a, left_mem_Icc.mpr ha⟩, x))
    simpa only [Function.comp_def, U, hv] using hh
  exact roundSlow_restrict_physicalRoundDisk hφ p radius U u₀ (W a) (fun t x => W t x) f data
    (fun n => toLp_roundPolynomialTrialWord_zero n (v n)) hlim (fun _ => rfl) hdata hd

private theorem roundPolynomialTrialWord_empty (n : ℕ) (J K : ℝ) (v : roundPolynomialTrial n) :
    roundPolynomialTrialWord n J [] v = roundPolynomialTrialWord n K [] v := by
  ext x
  rw [roundPolynomialTrialWord_apply, roundPolynomialTrialWord_apply]
  rfl

/-- A uniformly controlled family of projected slow solutions has a
classical spherical limit whose initial velocity agrees with the cap data. -/
theorem exists_roundSlowTrial_classical_limit_on_disk {a b J c d : ℝ}
    (hab : a < b) (hJ : 0 < J) (hd : 0 < d) (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r)
    (source : ℝ → C(UnitSphere, ℝ)) (hf : ContDiff ℝ 1 source)
    (z : (n : ℕ) → ℝ → roundPolynomialTrial n × roundPolynomialTrial n)
    (hz : ∀ n, IsIntervalODESolution (roundSlowTrialField n J c r source) (z n) a b)
    (B D : ℝ≥0) (u₀ : C(UnitSphere, ℝ)) (p : UnitSphere) (radius : ℝ → ℝ)
    (data : UnitSphere → ℝ) (hdata : EqOn u₀ data (physicalRoundDisk p J (radius a)))
    (hinit : ∀ n, ((z n a).1 : Lp ℝ 2 sphereProb) =
      (roundPolynomialTrial n).starProjection (ContinuousMap.toLp 2 sphereProb ℝ u₀))
    (hg₀ : ∀ n, (z n a).2 = 0)
    (hrb : ∀ t ∈ Icc a b, d ≤ r t)
    (hpos : ∀ n t, t ∈ Icc a b → ∀ x,
      d ≤ r t + roundPolynomialTrialWord n 1 [] (z n t).1 x ∧
      d ≤ roundSlowTrialMass n c r t (z n t).1 x)
    (hb : ∀ n t, t ∈ Icc a b → ∀ v : List (Fin 3 × Fin 3), v.length ≤ 3 →
      ∀ x : UnitSphere, ‖roundPolynomialTrialWord n J v (z n t).1 x‖ ≤ B)
    (ht : ∀ n t, t ∈ Icc a b → ∀ v : List (Fin 3 × Fin 3), v.length ≤ 2 →
      ∀ x : UnitSphere,
        ‖roundPolynomialTrialWord n J v (roundSlowTrialField n J c r source t (z n t)).1 x‖ ≤ D) :
    ∃ W G : ℝ → C(UnitSphere, ℝ),
      EqOn (W a) data (physicalRoundDisk p J (radius a)) ∧ G a = 0 ∧
      ∀ t ∈ Icc a b, ∀ x ∈ physicalRoundDisk p J (radius t),
        d ≤ r t + W t x ∧ d ≤ 1 / (r t + W t x) - 1 + t - c ∧
        HasDerivWithinAt (fun s => G s x) (-(1 / 2 : ℝ) * W t x)
          {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t ∧
        HasDerivWithinAt (fun s => W s x)
          ((source t x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x +
            deriv r t / ((r t + W t x) * r t) * W t x) /
            (1 / (r t + W t x) - 1 + t - c))
          {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t := by
  let w n t := (z n t).1
  let g n t := (z n t).2
  have hzc (n : ℕ) : ContinuousOn (z n) (Icc a b) := HasDerivWithinAt.continuousOn (hz n)
  have hg (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (g n) (-(1 / 2 : ℝ) • w n t) (Icc a b) t :=
    let E := ContinuousLinearMap.snd ℝ (roundPolynomialTrial n) (roundPolynomialTrial n)
    E.hasFDerivAt.comp_hasDerivWithinAt t (hz n t ht)
  have hwt (n : ℕ) (x : UnitSphere) (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ 2)
      (t : ℝ) (hs : t ∈ Icc a b) : ∃ q : ℝ, ‖q‖ ≤ D ∧
      HasDerivWithinAt (fun s => roundPolynomialTrialWord n J v (w n s) x) q (Icc a b) t := by
    let E := (ContinuousMap.evalCLM ℝ x).comp ((roundPolynomialTrialWord n J v).comp
      (ContinuousLinearMap.fst ℝ (roundPolynomialTrial n) (roundPolynomialTrial n)))
    exact ⟨_, ht n t hs v hv x, E.hasFDerivAt.comp_hasDerivWithinAt t (hz n t hs)⟩
  obtain ⟨φ, hφ, W, hW⟩ := exists_subseq_roundSlowTrial_integrated_words hab.le hJ 2 w g B D
    (fun n => (hzc n).fst) hg₀ hg hb hwt
  let G (v : List (Fin 3 × Fin 3)) (t : ℝ) := ∫ s in a..t, -(1 / 2 : ℝ) • W v s
  obtain ⟨L, hL, hlconv, hlap⟩ := roundSlowTrial_halfLaplace_limit hJ.ne' (fun n => g (φ n))
    (fun n => (hzc (φ n)).snd) G (fun v hv => (hW v hv).2.2.2)
  have hwconv : TendstoUniformlyOn
      (fun n t => roundPolynomialTrialWord (φ n) 1 [] (w (φ n) t)) (W []) atTop (Icc a b) :=
    ((hW [] (Nat.zero_le _)).2.2.1).congr
      (Eventually.of_forall fun n t _ => roundPolynomialTrialWord_empty (φ n) J 1 (w (φ n) t))
  have hwb : ∃ M : ℝ, ∀ n t, t ∈ Icc a b →
      ‖roundPolynomialTrialWord (φ n) 1 [] (w (φ n) t)‖ ≤ M := by
    refine ⟨B, fun n t hz => (ContinuousMap.norm_le _ B.coe_nonneg).mpr fun x => ?_⟩
    rw [roundPolynomialTrialWord_empty (φ n) 1 J]
    exact hb (φ n) t hz [] (Nat.zero_le _) x
  have hlim := roundSlowTrial_classical_mass_limit hab hd hφ r hr source hf
    (fun n => z (φ n)) (fun n => hz (φ n)) (W []) L (hW [] (Nat.zero_le _)).1 hL
    hwconv hlconv hwb hrb (fun n => hpos (φ n))
  obtain ⟨htrace, hrestrict⟩ := roundSlowTrial_restrict_physicalRoundDisk hφ p radius
    (fun n => w (φ n)) u₀ (W []) data _ (fun n => hinit (φ n)) hab.le hwconv hdata
    (fun t ht x => (hlim t ht x).2.2)
  refine ⟨W [], G [], htrace, intervalIntegral.integral_same, ?_⟩
  intro t ht x hx
  refine ⟨(hlim t ht x).1, (hlim t ht x).2.1, ?_, ?_⟩
  · let E : C(UnitSphere, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    have hcont : ContinuousOn (fun s => -(1 / 2 : ℝ) * W [] s x) (Icc a b) :=
      (E.continuous.comp_continuousOn (hW [] (Nat.zero_le _)).1).const_mul _
    have hEq (s : ℝ) (hs : s ∈ Icc a b) :
        G [] s x = ∫ τ in a..s, -(1 / 2 : ℝ) * W [] τ x := by
      have hsub : uIcc a s ⊆ Icc a b := by
        rw [uIcc_of_le hs.1]
        exact Icc_subset_Icc_right hs.2
      have hi := (((hW [] (Nat.zero_le _)).1).const_smul (-(1 / 2 : ℝ))).mono hsub
      exact (E.intervalIntegral_comp_comm hi.intervalIntegrable).symm
    exact ((roundSlow_hasDerivWithinAt_integral ht hcont).congr_of_mem hEq ht).mono fun _ hs =>
      hs.1
  · rw [← hlap t ht x]
    exact hrestrict t ht x hx

/-- A degree-independent velocity bound keeps the potential in a strictly
smaller trial-space ball throughout the interval. -/
theorem roundSlowTrial_potential_mem_ball_of_velocity_bound (n : ℕ) {a b M R : ℝ}
    {w g : ℝ → roundPolynomialTrial n} (hM : 0 ≤ M) (hR : (b - a) * M / 2 < R)
    (hw : ContinuousOn w (Icc a b))
    (hb : ∀ t ∈ Icc a b, ‖w t‖ ≤ M)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (-(1 / 2 : ℝ) • w t) (Icc a b) t) :
    MapsTo g (Icc a b) (ball (g a) R) := by
  intro t ht
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hi : (∫ s in a..t, ‖w s‖) ≤ ∫ _ in a..t, M :=
    intervalIntegral.integral_mono_on ht.1
      ((hw.norm.mono hsub).intervalIntegrable) (intervalIntegrable_const)
      (fun s hs => hb s (Icc_subset_Icc_right ht.2 hs))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [mem_ball, dist_eq_norm]
  calc
    ‖g t - g a‖ ≤ (1 / 2 : ℝ) * ∫ s in a..t, ‖w s‖ :=
      roundSlowTrial_potential_displacement_le n hw hg t ht
    _ ≤ (1 / 2 : ℝ) * ((t - a) * M) := mul_le_mul_of_nonneg_left hi (by norm_num)
    _ ≤ (b - a) * M / 2 := by
      have h := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hM
      linarith only [h]
    _ < R := hR

/-- Two spare physical rotation orders control a trial velocity word
pointwise by the normalized energy, uniformly over the trial degree. -/
theorem norm_roundSlowTrialWord_le_normalized_energy (n m : ℕ) {J t : ℝ}
    (hJ : 4 ≤ J) (ht : 0 < t) (A : ℝ → Space → ℝ)
    (w g : ℝ → roundPolynomialTrial n) (hA : Continuous (A t))
    (hpos : ∀ x : UnitSphere, t / 2 ≤ A t x)
    (v : List (Fin 3 × Fin 3)) (hv : v.length + 2 ≤ m) (x : UnitSphere) :
    ‖roundPolynomialTrialWord n J v (w t) x‖ ≤ 268 *
      √(roundSlowProjectedEnergy J m A
        (fun s => roundPolynomialTrialLift n (w s))
        (fun s => roundPolynomialTrialLift n (g s)) t / t) := by
  let e := √(roundSlowProjectedEnergy J m A
    (fun s => roundPolynomialTrialLift n (w s))
    (fun s => roundPolynomialTrialLift n (g s)) t / t)
  have hw := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (w t)).property
  have hg := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (g t)).property
  rw [roundPolynomialTrialWord_apply]
  have h := norm_scaledAngularWord_le_roundPhysicalL2 hJ v hw (B := 2 * e) ?_ x
  · exact h.trans_eq (by change 134 * (2 * e) = 268 * e; ring)
  · intro u hu
    rw [roundPhysicalWordL2_eq_localSquareNorm, ← roundSlowAreaNorm_scaledAngularWord J u hw]
    exact roundSlowAreaNorm_word_le_energy
      (w := fun s => (roundPolynomialTrialLift n (w s) : Space → ℝ))
      (g := fun s => (roundPolynomialTrialLift n (g s) : Space → ℝ))
      ht hA hw hg hpos (hu.trans hv)

/-- A normalized energy bound places the actual trial mass strictly inside
the reference comparison margins. -/
theorem roundSlowTrialMass_strict_margins_of_energy (n m : ℕ) {ε c₀ J t : ℝ}
    (hm : 2 ≤ m) (hJ : 4 ≤ J) (ht : 0 < t) (ht' : t ≤ 3 / 2)
    (r : ℝ → ℝ) (hr : 3 / 4 ≤ r t) (A : ℝ → Space → ℝ)
    (w g : ℝ → roundPolynomialTrial n) (hA : Continuous (A t))
    (hpos : ∀ x : UnitSphere, t / 2 ≤ A t x)
    (href : |outgoingSlowA ε c₀ t (r t) - t| ≤ t / 4)
    (hsmall : 268 * √(roundSlowProjectedEnergy J m A
      (fun s => roundPolynomialTrialLift n (w s))
      (fun s => roundPolynomialTrialLift n (g s)) t / t) ≤ t / 32) :
    ∀ x : UnitSphere, 1 / 2 ≤ r t + roundPolynomialTrialWord n 1 [] (w t) x ∧
      t / 2 < roundSlowTrialMass n (ε ^ 2 * c₀) r t (w t) x ∧
      roundSlowTrialMass n (ε ^ 2 * c₀) r t (w t) x < 2 * t := by
  have hw (x : UnitSphere) : |roundPolynomialTrialWord n 1 [] (w t) x| ≤ t / 32 := by
    rw [roundPolynomialTrialWord_empty n 1 J, ← Real.norm_eq_abs]
    exact (norm_roundSlowTrialWord_le_normalized_energy n m hJ ht A w g hA hpos [] hm x).trans
      hsmall
  have hR (x : UnitSphere) : 1 / 2 ≤ r t + roundPolynomialTrialWord n 1 [] (w t) x := by
    linarith only [(abs_le.mp (hw x)).1, ht', hr]
  intro x
  have hh : |(r t + roundPolynomialTrialWord n 1 [] (w t) x) - r t| ≤ t / 32 := by
    rw [add_sub_cancel_left]
    exact hw x
  have hmargin := outgoingSlowA_strict_margins_of_reference ht ht' hr href hh
  exact ⟨hR x, by
    rw [roundSlowTrialMass_apply n _ r t (w t) (fun y => by linarith only [hR y])]
    exact hmargin⟩

/-- Conversion of the lifted trial norm to physical area has the same scale
factor in every degree. -/
theorem roundSlowAreaNorm_roundPolynomialTrialLift (n : ℕ) (J : ℝ)
    (v : roundPolynomialTrial n) :
    roundSlowAreaNorm J (roundPolynomialTrialLift n v) = √(4 * Real.pi * J ^ 2) * ‖v‖ := by
  rw [roundSlowAreaNorm_eq J
    (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n v).property).continuous,
    roundSphereL2_roundPolynomialTrialLift]
  rfl

/-- An improved normalized energy controls every kinetic and potential word
in the trial tube. The zero potential word follows from the integrated
velocity bound and the zero initial potential. -/
theorem roundSlowTrial_word_caps_of_normalized_energy (n m : ℕ) {a b J B : ℝ}
    (ha : 0 < a) (hb : b ≤ 3 / 2) (hB : 0 < B) (A : ℝ → Space → ℝ)
    (w g : ℝ → roundPolynomialTrial n) (hwc : ContinuousOn w (Icc a b))
    (hg₀ : g a = 0)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (-(1 / 2 : ℝ) • w t) (Icc a b) t)
    (hA : ∀ t ∈ Icc a b, Continuous (A t))
    (hpos : ∀ t ∈ Icc a b, ∀ x : UnitSphere, t / 2 ≤ A t x)
    (hsmall : ∀ t ∈ Icc a b,
      √(roundSlowProjectedEnergy J m A (fun s => roundPolynomialTrialLift n (w s))
        (fun s => roundPolynomialTrialLift n (g s)) t / t) < B) :
    ∀ t ∈ Icc a b,
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
        roundSlowAreaNorm J (scaledAngularWord J v (roundPolynomialTrialLift n (w t))) < 2 * B) ∧
      ∀ v : List (Fin 3 × Fin 3), v.length ≤ m + 1 →
        roundSlowAreaNorm J (scaledAngularWord J v (roundPolynomialTrialLift n (g t))) < 2 * B := by
  let W (t : ℝ) : Space → ℝ := roundPolynomialTrialLift n (w t)
  let G (t : ℝ) : Space → ℝ := roundPolynomialTrialLift n (g t)
  let K := √(4 * Real.pi * J ^ 2)
  have hW (t : ℝ) := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (w t)).property
  have hG (t : ℝ) := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (g t)).property
  have hw (t : ℝ) (ht : t ∈ Icc a b) (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ m) :
      roundSlowAreaNorm J (scaledAngularWord J v (W t)) < 2 * B :=
    (roundSlowAreaNorm_word_le_energy (w := W) (g := G) (ha.trans_le ht.1)
      (hA t ht) (hW t) (hG t) (hpos t ht) hv).trans_lt
      (mul_lt_mul_of_pos_left (hsmall t ht) (by norm_num))
  intro t ht
  refine ⟨fun v hv => hw t ht v hv, ?_⟩
  intro v hv
  by_cases hnil : v = []
  · subst v
    change roundSlowAreaNorm J (G t) < _
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hvb (s : ℝ) (hs : s ∈ Icc a b) : K * ‖w s‖ ≤ 2 * B := by
      have h := hw s hs [] (Nat.zero_le _)
      change roundSlowAreaNorm J (W s) < _ at h
      rw [roundSlowAreaNorm_roundPolynomialTrialLift] at h
      exact h.le
    have hi : (∫ s in a..t, K * ‖w s‖) ≤ ∫ _ in a..t, 2 * B :=
      intervalIntegral.integral_mono_on ht.1
        ((hwc.norm.const_mul K).mono hsub).intervalIntegrable intervalIntegrable_const
        (fun s hs => hvb s (Icc_subset_Icc_right ht.2 hs))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hi
    have hpot := roundSlowTrial_potential_displacement_le n hwc hg t ht
    rw [hg₀, sub_zero] at hpot
    rw [roundSlowAreaNorm_roundPolynomialTrialLift]
    calc
      K * ‖g t‖ ≤ K * ((1 / 2 : ℝ) * ∫ s in a..t, ‖w s‖) :=
        mul_le_mul_of_nonneg_left hpot (Real.sqrt_nonneg _)
      _ ≤ (t - a) * B := by linarith only [hi]
      _ < 2 * B := mul_lt_mul_of_pos_right (by linarith only [ht.2, ha, hb]) hB
  · have hvl : 0 < v.length := List.length_pos_iff.mpr hnil
    exact (roundSlowAreaNorm_potential_word_le_energy (w := W) (g := G)
      (ha.trans_le ht.1) (ht.2.trans hb) (hA t ht) (hW t) (hG t)
      (fun x => (div_nonneg (ha.trans_le ht.1).le (by norm_num)).trans (hpos t ht x)) hvl hv).trans_lt
      (mul_lt_mul_of_pos_left (hsmall t ht) (by norm_num))

end NLW
