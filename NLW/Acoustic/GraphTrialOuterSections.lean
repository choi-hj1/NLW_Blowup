module

public import NLW.Acoustic.GraphTrialOuterSeed
public import NLW.Acoustic.FinitePhysicalConstraint
public import NLW.Acoustic.FiniteNonlinearGluing
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalBracket
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin

/-! # Reading the full-slab finite evolution on outer sections

The finite-system existence theorem supplies time and word derivatives in
continuous sections. On a physical chart these give the physical point
equations, and the scalar constraint propagates from the initial section.
-/

public section

open Set
open scoped ContDiff Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "P" => AcousticPhysicalSectionPoint
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

/-- **Continuation of the exact phase** (Corollary 6.4): when the global background reads the
geometric cap background, the full-slab evolution supplies the point equation with no loss in its
mass constant. -/
theorem FiniteAcousticLocalEvolution.physical_cap_equation
    {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {hε : ε ≠ 0} {Ω : Angles}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b μ : ℝ} {k : ℕ}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (he : FiniteAcousticLocalEvolution mode hε α L δ 0 J Ω B a b μ k g G V)
    (height profile : P → ℝ) {t : ℝ} (ht : t ∈ Icc a b)
    (θ : Angles) (y pole : UnitSphere)
    (hB : B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile
        (t, θ, y))) :
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let p : FiniteAcousticPoint :=
      (acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile
        (t, θ, y)), G [] t x)
    let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y
    let W := finiteAcousticClockDirections Ω (fun j => G [j] t x)
    p ∈ finiteAcousticPointDomain mode ε α L 0 ∧
    (∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w)) ∧
    Matrix.of C.1 *ᵥ V t x + (∑ i, Matrix.of (C.2.1 i) *ᵥ W i) =
      Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2 := by
  intro x p C W
  have hp : (B t x, G [] t x) = p := congrArg (fun q => (q, G [] t x)) hB
  have hEq := (he.2.2.2.2 t ht).2
  let C' := finiteAcousticSectionCoefficientsOfPoint mode hε α L δ 0 ((B t).prodMk (G [] t))
  have hCoeff : (C'.1 x, fun j => C'.2.1 j x, C'.2.2.1 x, C'.2.2.2 x) = C := by
    refine (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α L δ 0
      ((B t).prodMk (G [] t)) (fun x' => (hEq x').1) x).trans ?_
    change finiteAcousticPointCoefficients mode ε α L δ 0 (B t x, G [] t x) = C
    rw [hp]
    exact finiteAcousticPointCoefficients_physical mode ε α L δ 0 p y rfl
  have hA := congrArg (fun q : FiniteAcousticCoefficientTuple => q.1) hCoeff
  have hF (j : Fin 4) := congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.1 j) hCoeff
  have hD := congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.2.1) hCoeff
  have hS := congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.2.2) hCoeff
  change C'.1 x = C.1 at hA
  change ∀ j, C'.2.1 j x = C.2.1 j at hF
  change C'.2.2.1 x = C.2.2.1 at hD
  change C'.2.2.2 x = C.2.2.2 at hS
  refine ⟨hp ▸ (hEq x).1, ?_, ?_⟩
  · rw [← hA]
    exact (hEq x).2.1
  · simp only [← hA, ← hF, ← hD, ← hS]
    exact (hEq x).2.2

/-- **Continuation of the exact phase** (Corollary 6.4): a full-slab physical evolution with the
scalar Cauchy array of the interior trace has compatible gradient rows at every section, including
both endpoints. -/
theorem FiniteAcousticLocalEvolution.physical_gradient_of_initial_array
    {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {hε : ε ≠ 0} {Ω : Angles}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b μ : ℝ} {k : ℕ}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (he : FiniteAcousticLocalEvolution mode hε α L δ 0 J Ω B a b μ k g G V)
    (hab : a ≤ b) (hk : 2 ≤ k) (hJ : J ≠ 0) (hμ : 0 < μ)
    (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hp : ContDiff ℝ ∞ potential)
    (hinit : ∀ (θ : Angles) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    (hB : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ∃ pole : UnitSphere,
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y))) :
    ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere) (i : Fin 4),
      (finiteGraphWeight ε i)⁻¹ *
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) i.succ.succ =
        fderiv ℝ (fun z => finiteAcousticAmbientLift (G [] t) z 0) (θ, y)
          (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2 := by
  classical
  let G' (w : List Letter) (t : ℝ) :=
    if w.length ≤ k then G w (projIcc a b hab t) else 0
  have hG' (w : List Letter) (hw : w.length ≤ k) (t : ℝ) (ht : t ∈ Icc a b) :
      G' w t = G w t := by simp only [G', ite_eq_left hw, projIcc_of_mem hab ht]
  have hc (w : List Letter) : Continuous (G' w) := by
    by_cases hw : w.length ≤ k
    · simp only [G', ite_eq_left hw]
      exact (he.2.2.1 w hw).comp_continuous
        (continuous_subtypeVal.comp (continuous_projIcc (h := hab)))
        (fun t => (projIcc a b hab t).property)
    · simp only [G', ite_eq_right hw]
      exact continuous_const
  have hnil : ([] : List Letter).length ≤ k := Nat.zero_le k
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hg := finiteAcousticPhysical_gradient_eq_of_glued hJ hε Ω mode α L δ hab
    height profile potential velocity hh hhp hp G' V hc
    (fun t ht => ((he.2.2.2.2 t ht).1).congr (fun s hs => hG' [] hnil s hs) (hG' [] hnil t ht))
    (fun t ht w hw j => by
      rw [hG' w (by omega) t ht, hG' (j :: w) (by simp only [List.length_cons]; omega) t ht]
      simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
        he.2.2.2.1 t ht w (hw.trans_le hk) j 0)
    (fun θ y => by rw [hG' [] hnil a ha, he.1, hinit]) hμ
    (fun t ht θ y => by
      obtain ⟨pole, hpole⟩ := hB t ht θ y
      refine ⟨pole, ?_⟩
      dsimp only
      simp only [hG' [] hnil t ht, hG' [_] (show 1 ≤ k by omega) t ht]
      exact (he.physical_cap_equation height profile ht θ y pole hpole).2)
  intro t ht θ y i
  simpa only [hG' [] hnil t ht] using hg t ht θ y i

/-- Endpoint brackets for a continuous height give an interior evolution
time for every height in the open null slab. -/
theorem exists_mem_Ioo_acoustic_height_eq {a b K : ℝ} (hab : a < b)
    (height : P → ℝ) (hh : Continuous height) (θ : Angles) (y : UnitSphere)
    (ha : K ≤ height (a, θ, y)) (hb : height (b, θ, y) ≤ -(1 / 4 : ℝ))
    {κ : ℝ} (hκ : κ ∈ Ioo (-(1 / 4 : ℝ)) K) :
    ∃ t ∈ Ioo a b, height (t, θ, y) = κ := by
  have hc : Continuous (fun t : ℝ => height (t, θ, (y : Space))) :=
    hh.comp (continuous_id.prodMk continuous_const)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hab.le hc.continuousOn
    (show κ ∈ Icc (height (b, θ, y)) (height (a, θ, y)) from
      ⟨hb.trans hκ.1.le, hκ.2.le.trans ha⟩)
  refine ⟨t, ⟨?_, ?_⟩, he⟩
  · exact lt_of_le_of_ne ht.1 (fun h => (hκ.2.trans_le ha).ne (by simpa only [h] using he.symm))
  · exact lt_of_le_of_ne ht.2 (fun h => (hb.trans_lt hκ.1).ne (by simpa only [h] using he))

/-- **Continuation of the exact phase** (Corollary 6.4): glue the full-slab cap evolutions,
propagate the scalar trace constraint, and read the physical section equation at every bracketed
null height. The jet hypothesis concerns only the coordinate change for the individual patch
solutions. -/
theorem seed_outer_continued_of_patch_evolutions
    {ι : Type*} (mode : FiniteGraphNormalization) {α L K ε δ J μ r a b : ℝ} {Ω : Angles}
    {H d Gb : ℝ → ℝ} {F U : Cover → ℝ}
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hμ : 0 < μ) (hd : ∀ κ, d κ ≠ 0)
    (hU : ∀ (θ : Angles) (κ : ℝ), κ ∈ Ioo (-(1 / 4 : ℝ)) K → ∀ y : UnitSphere,
      ContDiffAt ℝ 2 U (θ, κ, (y : Space)))
    (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hp : ContDiff ℝ ∞ potential)
    (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (ha : ∀ (θ : Angles) (y : UnitSphere), K ≤ height (a, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ -(1 / 4 : ℝ))
    (hab : a < b) {k : ℕ} (hk : 2 ≤ k)
    (A : ι → FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k)
    (D : ι → Set UnitSphere) (hD : ∀ i, IsOpen (D i))
    (hcover : ∀ y, ∃ i, y ∈ D i) (hstop : ∀ i, b ≤ (A i).stop)
    (hmass : ∀ i, μ ≤ (A i).margin)
    (pole : ι → UnitSphere) (hcap : ∀ i (y : UnitSphere), y ∈ D i →
      (y : Space) ∈ acousticSphericalCap (pole i) r)
    (hB : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), y ∈ D i →
      (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y)))
    (hinit : ∀ i (θ : Angles) (y : UnitSphere), y ∈ D i →
      (A i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    (hoverlap : ∀ i j, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ D i → x.2 ∈ D j →
      (A i).words [] t x = (A j).words [] t x)
    (hjets : ∀ i, ∀ t ∈ Ioo a b, ∀ (θ : Angles) (y : UnitSphere) (hy : y ∈ D i),
      let κ := height (t, θ, y)
      κ ∈ Ioo (-(1 / 4 : ℝ)) K →
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let p : FiniteAcousticPoint := ((A i).background t x, (A i).words [] t x)
      let W := finiteAcousticClockDirections Ω (fun j => (A i).words [j] t x)
      let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun q : Chart ↦ U (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 κ y
          (acousticCapBasis (pole i) y (hcap i y hy))
      finiteAcousticPointJet mode ε 0 p = acousticOuterFirst j ∧
        seedOuterPhysicalSecondJet mode ε p ((A i).velocity t x) W = acousticOuterSecond j) :
    ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
      let Q := seedOuterGraph K ε Ω (fun s ↦ s • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q ↦ F (q.1 • (ε⁻¹ • Ω) + θ, q.2)) (seedOuterLift K ε Ω H d Gb F U)
      ContDiffAt ℝ 2 Q (0, κ, (y : Space)) ∧ scaledAcousticGraphRhs α L δ Q 0 κ y = 0 := by
  obtain ⟨G, V, _, hGc, hread, hVread, htime, hflow⟩ :=
    exists_finiteAcousticGluedWords hε hab A D hD hcover hstop hoverlap
  have h0 (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length < 2) (j : Letter) :
      HasDerivAt (fun u => (G w t).comp (finiteAcousticTangentialFlow J j u)) (G (j :: w) t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      hflow t ht w (hw.trans_le hk) j 0
  have hlocal (i : ι) (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles) (y : UnitSphere) (hy : y ∈ D i) :
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let p : FiniteAcousticPoint :=
        (acousticCapBackground (pole i) y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y)), G [] t x)
      let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y
      let W := finiteAcousticClockDirections Ω (fun j => G [j] t x)
      p ∈ finiteAcousticPointDomain mode ε α L 0 ∧
        (∀ w : Vec, μ * (∑ j, w j ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w)) ∧
        Matrix.of C.1 *ᵥ V t x + (∑ j, Matrix.of (C.2.1 j) *ᵥ W j) =
          Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2 := by
    dsimp only
    set x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    have hw (j : Letter) := hread [j] (show 1 ≤ k by omega) i t ht x hy
    simp only [hread [] (Nat.zero_le k) i t ht x hy, hw, hVread i t ht x hy]
    obtain ⟨hdom, hM, heq⟩ := (A i).equation.physical_cap_equation height profile
      ⟨ht.1, ht.2.trans (hstop i)⟩ θ y (pole i) (hB i t ht θ y hy)
    exact ⟨hdom, fun w => (mul_le_mul_of_nonneg_right (hmass i)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hM w), heq⟩
  have hg := finiteAcousticPhysical_gradient_eq_of_glued hJ hε Ω mode α L δ hab.le
    height profile potential velocity hh hhp hp G V hGc htime h0
    (fun θ y => by
      obtain ⟨i, hi⟩ := hcover y
      rw [hread [] (Nat.zero_le k) i a ⟨le_rfl, hab.le⟩ _ hi, (A i).equation.1, hinit i θ y hi]) hμ
    (fun t ht θ y => by
      obtain ⟨i, hi⟩ := hcover y
      exact ⟨pole i, (hlocal i t ht θ y hi).2⟩)
  apply seed_outer_continued_of_physical_sections mode hε hJ hμ hd hU height profile hh hnz
    (fun t w => G w t) (fun t x => V t x)
  intro θ κ hκ y
  obtain ⟨t, ht, he⟩ := exists_mem_Ioo_acoustic_height_eq hab height hh.continuous θ y
    (ha θ y) (hb θ y) hκ
  obtain ⟨i, hi⟩ := hcover y
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hdom, hM, hsys⟩ := hlocal i t ht' θ y hi
  refine ⟨t, pole i, hcap i y hi, h0 t ht', hg t ht', hdom, hM, hsys, he, ?_⟩
  have hj := hjets i t ht θ y hi (he.symm ▸ hκ)
  dsimp only at hj ⊢
  rw [hB i t ht' θ y hi, he] at hj
  set x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hw (j : Letter) := hread [j] (show 1 ≤ k by omega) i t ht' x hi
  simp only [hread [] (Nat.zero_le k) i t ht' x hi, hw, hVread i t ht' x hi]
  exact hj

/-- The normalized scalar Cauchy data of an interior profile are its
comparison difference on the starting graph and the radial velocity
difference in the velocity normalization. Their pullback time derivative
satisfies the same potential row as the continued evolution. -/
theorem acousticPhysical_trace_potential_row
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (height interior profile : P → ℝ) (x : P)
    (hh : DifferentiableAt ℝ height x)
    (hU : DifferentiableAt ℝ interior (height x, x.2))
    (hF : DifferentiableAt ℝ profile (height x, x.2)) :
    let Q := interior - profile
    let p := (height x, x.2)
    let σ := mode.potentialVariationScale ε
    let h := fun z : P => σ⁻¹ * Q (height z, z.2)
    let u := (mode.velocityVariationScale ε)⁻¹ * (2 * fderiv ℝ Q p (1, (0, 0), 0))
    fderiv ℝ h x (1, (0, 0), 0) =
      mode.b ε (acousticPhysicalHeightSpeed mode ε height x) * u := by
  intro Q p σ h u
  let v : P := (1, (0, 0), 0)
  let Φ := fun z : P => (height z, z.2)
  have hΦ : HasFDerivAt Φ ((fderiv ℝ height x).prod (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) x :=
    hh.hasFDerivAt.prodMk hasFDerivAt_snd
  have hDer := (((hU.sub hF).hasFDerivAt.comp x hΦ).const_mul σ⁻¹).fderiv
  change fderiv ℝ h x = _ at hDer
  have hv : ((fderiv ℝ height x).prod (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) v =
      fderiv ℝ height x v • v := by
    apply Prod.ext
    · change fderiv ℝ height x v = fderiv ℝ height x v * 1
      rw [mul_one]
    · change (0 : Angles × Space) = fderiv ℝ height x v • 0
      rw [smul_zero]
  change fderiv ℝ h x v = _
  rw [hDer]
  change σ⁻¹ * fderiv ℝ Q p
    (((fderiv ℝ height x).prod (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) v) = _
  rw [hv, map_smul, smul_eq_mul]
  dsimp only [u, σ, v]
  cases mode <;> simp only [FiniteGraphNormalization.b, FiniteGraphNormalization.potentialVariationScale,
    FiniteGraphNormalization.velocityVariationScale, acousticPhysicalHeightSpeed] <;>
    field_simp [hε]

/-- The nonzero-rate height map sends the lifted section velocity to the
fixed-height physical direction on every angular tangent vector. -/
theorem acousticPhysical_heightMap_fderiv_velocity
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (J : ℝ) (Ω : Angles)
    (height : P → ℝ) (x : P) (hh : DifferentiableAt ℝ height x)
    (hnz : fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hy : ‖x.2.2‖ = 1) (d : AcousticPhysicalDirection) (hd : inner ℝ x.2.2 d.2 = 0) :
    fderiv ℝ (fun z : P => (height z, z.2)) x
      (acousticPhysicalSectionVelocity mode ε J Ω
        (acousticPhysicalHeightSpeed mode ε height x)
        (acousticPhysicalSectionGradient J Ω height x) x.2.2 d) =
      acousticPhysicalProfileDirections ε J Ω d := by
  rw [(hh.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
  apply Prod.ext
  · exact acousticPhysicalSectionVelocity_height mode hε J Ω height hnz d
  · change (acousticPhysicalSectionVelocity mode ε J Ω _ _ _ d).2 = _
    rw [acousticPhysicalSectionVelocity_snd, hy, hd, one_pow, one_smul, zero_smul, sub_zero,
      ← mul_inv, mul_comm ε⁻¹ d.1.2]
    simp only [acousticPhysicalProfileDirections, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, smul_smul]
    rfl

/-- The first physical jet of a differentiable section potential can be
read directly from its normalized array. Here `D` is the differential of
the perturbation potential in evolution coordinates, before moving back to
fixed height. -/
theorem finiteAcousticPointJet_eq_cap_differential
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles)
    (height profile : P → ℝ) (x : P) (pole : UnitSphere) (z : Vec) (D : P →L[ℝ] ℝ) :
    let speed := acousticPhysicalHeightSpeed mode ε height x
    let shear := acousticPhysicalSectionGradient J Ω height x
    let q : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * z i.succ.succ
    let v := finitePhysicalJetV (mode.b ε speed) (z 1 - mode.eta ε * q 0) q
    let p : FiniteAcousticPoint :=
      (acousticCapBackground pole x.2.2 (acousticPhysicalTensorBackground mode ε J Ω height profile x), z)
    let S := acousticPhysicalSectionVelocity mode ε J Ω speed shear x.2.2
    (∀ i, D (acousticPhysicalSectionGenerators J Ω x.2.2 i) = v i) →
    finiteAcousticPointJet mode ε 0 p = p.prevFirst + mode.potentialVariationScale ε •
      acousticCapComparisonFirst pole x.2.2 (D.comp S) := by
  intro speed shear q v p S hv
  let M := acousticOuterSignedFrame mode ε speed shear
    (ε⁻¹ • acousticCapRotationCoordinates pole x.2.2)
  let w := M *ᵥ v
  have hw (i : Fin 4) : D (S (acousticCapPhysicalDirections pole x.2.2 i)) = w i := by
    rw [show S = _ from rfl]
    simp only [S, acousticPhysicalSectionVelocity, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul, hv]
    change _ = ∑ j, M i j * v j
    have hM := acousticPhysicalSignedColumns_cap mode ε speed shear pole x.2.2
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t => t * v j)
      (congrArg (fun A : Matrix (Fin 4) (Fin 5) ℝ => A i j) hM)
  have hU : finiteGraphOrdinaryVelocity ε (mode.eta ε) (z 1) (fun i => z i.succ.succ) =
      z 1 - mode.eta ε * q 0 := by
    simp only [finiteGraphOrdinaryVelocity, q]
    ring
  change p.prevFirst + (mode.potentialVariationScale ε * 1) •
      acousticOuterShiftFirst 0 (z 0)
        (2 * (M *ᵥ Fin.cases (mode.b ε speed * finiteGraphOrdinaryVelocity ε (mode.eta ε)
          (z 1) (fun i => z i.succ.succ)) q) 0,
          (M *ᵥ Fin.cases (mode.b ε speed * finiteGraphOrdinaryVelocity ε (mode.eta ε)
          (z 1) (fun i => z i.succ.succ)) q) 1,
          (M *ᵥ Fin.cases (mode.b ε speed * finiteGraphOrdinaryVelocity ε (mode.eta ε)
          (z 1) (fun i => z i.succ.succ)) q) 2,
          (M *ᵥ Fin.cases (mode.b ε speed * finiteGraphOrdinaryVelocity ε (mode.eta ε)
          (z 1) (fun i => z i.succ.succ)) q) 3) = _
  rw [hU]
  change p.prevFirst + (mode.potentialVariationScale ε * 1) •
      acousticOuterShiftFirst 0 (z 0) (2 * w 0, w 1, w 2, w 3) = _
  simp only [acousticOuterShiftFirst, zero_mul, sub_zero, mul_one, acousticCapComparisonFirst,
    ContinuousLinearMap.comp_apply, hw]

/-- The comparison first tensor uses the same directional derivatives as the
scaled graph jet when the reference angular radii agree. -/
theorem acousticCapComparisonFirst_eq_scaledAcousticGraphJet
    {ε J R κ : ℝ} (hR : R = ε * J) (Ω θ : Angles) (y pole : UnitSphere)
    {r : ℝ} (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (U : P → ℝ) (hU : DifferentiableAt ℝ U (κ, θ, y)) :
    acousticCapComparisonFirst pole y (acousticPhysicalProfileDifferential ε J Ω U (κ, θ, y)) =
      acousticOuterFirst (scaledAcousticGraphJet R
        (fun q : Chart => U (q.2.1, q.1 • (ε⁻¹ • Ω) + θ, q.2.2)) 0 κ y
        (acousticCapBasis pole y hcap)) := by
  let q : Chart := (0, κ, y)
  let T : Chart →L[ℝ] P :=
    ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • Ω)).prod
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))
  let Φ := fun v : Chart => (v.2.1, v.1 • (ε⁻¹ • Ω) + θ, v.2.2)
  have hΦ : HasFDerivAt Φ T q :=
    hasFDerivAt_snd.fst.prodMk
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • Ω)).hasFDerivAt.add_const θ
        |>.prodMk hasFDerivAt_snd.snd)
  have hq : Φ q = (κ, θ, (y : Space)) := by simp [Φ, q]
  have h := ((hq.symm ▸ hU : DifferentiableAt ℝ U (Φ q)).hasFDerivAt.comp q hΦ).fderiv
  change fderiv ℝ (fun v : Chart => U (Φ v)) q = _ at h
  rw [hq] at h
  change _ = acousticOuterFirst (scaledAcousticGraphJet R (fun v : Chart => U (Φ v)) 0 κ y _)
  simp only [acousticCapComparisonFirst, acousticPhysicalProfileDifferential, acousticOuterFirst,
    scaledAcousticGraphJet, phaseGraphRadial, ← show q = (0, κ, (y : Space)) from rfl, h,
    ContinuousLinearMap.comp_apply]
  have h₁ (i : Fin 2) :
      acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y i.succ.succ) =
        R⁻¹ • T (0, 0, acousticCapBasis pole y hcap i.succ) := by
    rw [acousticCapPhysicalDirections_angular, acousticCapBasis_apply pole y hcap i.succ, hR]
    simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, T]
  rw [show (2 : Fin 4) = (0 : Fin 2).succ.succ from rfl,
    show (3 : Fin 4) = (1 : Fin 2).succ.succ from rfl, h₁, h₁, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hr : acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y 0) = T (0, 1, 0) := by
    simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, T]
  have ht : acousticPhysicalProfileDirections ε J Ω (acousticCapPhysicalDirections pole y 1) = T (1, 0, 0) := by
    simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, T]
  rw [hr, ht]
  rfl

/-- First-jet identification for a height pullback. The hypotheses match
section derivatives of the scalar perturbation to their array slots; no
identity between fixed-height jets is assumed. -/
theorem finiteAcousticPointJet_eq_scaledAcousticGraphJet_of_pullback
    (mode : FiniteGraphNormalization) {ε J R : ℝ} (hε : ε ≠ 0) (hR : R = ε * J)
    (Ω θ : Angles) (t : ℝ) (y pole : UnitSphere)
    {r : ℝ} (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (height profile U : P → ℝ) (z : Vec)
    (hh : DifferentiableAt ℝ height (t, θ, y))
    (hnz : fderiv ℝ height (t, θ, y) (1, (0, 0), 0) ≠ 0)
    (hf : DifferentiableAt ℝ profile (height (t, θ, y), θ, y))
    (hU : DifferentiableAt ℝ U (height (t, θ, y), θ, y)) :
    let x : P := (t, θ, y)
    let κ := height x
    let σ := mode.potentialVariationScale ε
    let h := fun s : P => σ⁻¹ * (U - profile) (height s, s.2)
    let q : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * z i.succ.succ
    let v := finitePhysicalJetV (mode.b ε (acousticPhysicalHeightSpeed mode ε height x))
      (z 1 - mode.eta ε * q 0) q
    let p : FiniteAcousticPoint :=
      (acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile x), z)
    (∀ i, fderiv ℝ h x (acousticPhysicalSectionGenerators J Ω (y : Space) i) = v i) →
    finiteAcousticPointJet mode ε 0 p = acousticOuterFirst (scaledAcousticGraphJet R
      (fun s : Chart => U (s.2.1, s.1 • (ε⁻¹ • Ω) + θ, s.2.2)) 0 κ y
      (acousticCapBasis pole y hcap)) := by
  intro x κ σ h q v p hv
  rw [finiteAcousticPointJet_eq_cap_differential mode ε J Ω height profile x pole z
    (fderiv ℝ h x) hv, ← acousticCapComparisonFirst_eq_scaledAcousticGraphJet hR Ω θ y pole hcap U hU]
  let T := (fderiv ℝ height x).prod (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))
  have hT : HasFDerivAt (fun s : P => (height s, s.2)) T x := hh.hasFDerivAt.prodMk hasFDerivAt_snd
  have hcalc := (((hU.sub hf).hasFDerivAt.comp x hT).const_mul σ⁻¹).fderiv
  change fderiv ℝ h x = _ at hcalc
  let S := acousticPhysicalSectionVelocity mode ε J Ω (acousticPhysicalHeightSpeed mode ε height x)
    (acousticPhysicalSectionGradient J Ω height x) (y : Space)
  let d := acousticCapPhysicalDirections pole (y : Space)
  let DF := acousticPhysicalProfileDifferential ε J Ω profile (κ, θ, y)
  let DU := acousticPhysicalProfileDifferential ε J Ω U (κ, θ, y)
  have hd (i : Fin 4) :
      σ * fderiv ℝ h x (S (d i)) = DU (d i) - DF (d i) := by
    have hspan := acousticPhysical_heightMap_fderiv_velocity mode hε J Ω height x hh hnz
      (mem_sphere_zero_iff_norm.mp y.property) (d i) (acousticCapPhysicalDirections_tangent pole y hcap i)
    rw [hT.fderiv] at hspan
    have hσ : σ ≠ 0 := by
      cases mode
      · exact pow_ne_zero _ hε
      · exact neg_ne_zero.mpr hε
    rw [hcalc, (hU.hasFDerivAt.sub hf.hasFDerivAt).fderiv]
    change σ * (σ⁻¹ * (fderiv ℝ U (κ, θ, y) - fderiv ℝ profile (κ, θ, y)) (T (S (d i)))) = _
    rw [← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
    change T (S (d i)) = _ at hspan
    rw [hspan]
    rfl
  change acousticCapComparisonFirst pole y DF + σ •
    acousticCapComparisonFirst pole y ((fderiv ℝ h x).comp S) = acousticCapComparisonFirst pole y DU
  have hadd (i : Fin 4) : DF (d i) + σ * fderiv ℝ h x (S (d i)) = DU (d i) := by
    rw [hd, add_sub_cancel]
  have hrad : 2 * DF (d 0) + σ * (2 * fderiv ℝ h x (S (d 0))) = 2 * DU (d 0) := by
    rw [mul_left_comm σ 2, ← mul_add, hadd]
  exact Prod.ext hrad (Prod.ext (hadd 1) (Prod.ext (hadd 2) (hadd 3)))

/-- The connection-corrected matrix is the ordered second derivative in
physical directions, not just a symmetric matrix. This is the second-order
product rule for arbitrary differentiable frame and coefficient columns. -/
theorem acousticMovingFrame_ordered_fderiv
    (Z : Fin 5 → P → P) (W : Fin 5 → P → AcousticPhysicalDirection →L[ℝ] ℝ)
    (x : P) (f : P → ℝ) (hf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (d : Fin 4 → AcousticPhysicalDirection)
    (hZ : ∀ k, DifferentiableAt ℝ (Z k) x) (hW : ∀ k, DifferentiableAt ℝ (W k) x)
    (i j : Fin 4) :
    let V := acousticMovingFrameVelocity Z W
    let S : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i k => W k x (d i)
    let v : Fin 5 → ℝ := fun k => fderiv ℝ f x (Z k x)
    let H : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun k l =>
      fderiv ℝ (fun y => fderiv ℝ f y (Z l y)) x (Z k x)
    let Γ : Fin 5 → ℝ := fun k => fderiv ℝ (W k) x (V (d i) x) (d j)
    fderiv ℝ (fun y => fderiv ℝ f y (V (d j) y)) x (V (d i) x) =
      (S * H * Sᵀ) i j + Γ ⬝ᵥ v := by
  intro V S v H Γ
  have hV (a : AcousticPhysicalDirection) : DifferentiableAt ℝ (V a) x := by
    unfold V acousticMovingFrameVelocity
    exact DifferentiableAt.fun_sum fun k _ =>
      ((hW k).clm_apply (differentiableAt_const a)).smul (hZ k)
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun k l =>
    fderiv ℝ f x (fderiv ℝ (Z l) x (Z k x))
  let K : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun k l =>
    fderiv ℝ (fderiv ℝ f) x (Z k x) (Z l x)
  have hH : H = B + K := by
    apply Matrix.ext
    intro k l
    simp only [H, B, K, Matrix.of_apply, Matrix.add_apply, fderiv_clm_apply hf (hZ l)]
    rfl
  have hK : fderiv ℝ (fderiv ℝ f) x (V (d i) x) (V (d j) x) = (S * K * Sᵀ) i j := by
    simp only [V, acousticMovingFrameVelocity, map_sum, map_smul,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, S, K, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [fderiv_clm_apply hf (hV (d j))]
  change fderiv ℝ f x (fderiv ℝ (V (d j)) x (V (d i) x)) +
      fderiv ℝ (fderiv ℝ f) x (V (d i) x) (V (d j) x) = _
  rw [acousticMovingFrameOrderedContraction Z W x (fderiv ℝ f x) d hZ hW i j, hK, hH,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  change (S * B * Sᵀ) i j + Γ ⬝ᵥ v + (S * K * Sᵀ) i j = _
  abel

end NLW
