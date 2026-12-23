module

public import NLW.Acoustic.FinitePhysicalSlabAgreement
public import NLW.Acoustic.GraphTrialOuterSections
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Ring

/-! # Intrinsic capwise outer slabs for the seed

A common tensor background and scalar Cauchy array give agreement on buffered
caps. The glued state satisfies the physical system in each cap frame and
retains the scalar gradient constraint. A decreasing section height gives
a scalar readout on the fixed-height strip.
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => Angles × ℝ × Space

private local instance instCompactSpaceUnitSphere_SeedIntrinsicOuterSlab :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem seedIntrinsic_patch_initial_value
    {mode : FiniteGraphNormalization} {ε α L δ J a : ℝ} {hε : ε ≠ 0}
    {Ω : Angles} {k : ℕ}
    (P : FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k) (x : X) :
    P.words [] a x = P.initial x := by
  have he : P.words [] a = P.initial := P.equation.1
  exact congrArg (fun f : C(X, Vec) ↦ f x) he

private theorem seedIntrinsic_patch_point_equation
    {mode : FiniteGraphNormalization} {ε α L δ J a μ : ℝ} {hε : ε ≠ 0}
    {Ω : Angles} {k : ℕ}
    (P : FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k)
    (hμ : μ ≤ P.margin) (height reference : Phys → ℝ)
    {t : ℝ} (ht : t ∈ Icc a P.stop) (θ : Angles) (y pole : UnitSphere)
    (hB : P.background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      acousticCapBackground pole y
        (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)))
    {u v : Vec} {w : Letter → Vec}
    (hu : u = P.words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))
    (hv : v = P.velocity t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))
    (hw : w = fun j ↦ P.words [j] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) :
    let q : FiniteAcousticPoint :=
      (acousticCapBackground pole y
        (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), u)
    let D := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 q y
    q ∈ finiteAcousticPointDomain mode ε α L 0 ∧
    (∀ z : Vec, μ * (∑ j, z j ^ 2) ≤ z ⬝ᵥ (Matrix.of D.1 *ᵥ z)) ∧
    Matrix.of D.1 *ᵥ v +
      (∑ j, Matrix.of (D.2.1 j) *ᵥ finiteAcousticClockDirections Ω w j) =
      Matrix.of D.2.2.1 *ᵥ u + D.2.2.2 := by
  subst u
  subst v
  subst w
  have hl := P.equation.physical_cap_equation height reference ht θ y pole hB
  refine ⟨hl.1, fun z ↦ ?_, hl.2.2⟩
  exact (mul_le_mul_of_nonneg_right hμ
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg (z j))).trans (hl.2.1 z)

/-- Corollary 6.4. Glue the buffered physical patches with a common scalar trace. The resulting
global arrays satisfy the point equation on every buffered cap and propagate the scalar gradient
constraint from the initial section. -/
theorem exists_seedIntrinsicOuterSlab_of_buffered_patches
    {ι : Type*} (mode : FiniteGraphNormalization)
    {ε α L δ J Rstart Kreach C b R μ : ℝ} {Ω : Angles} {k : ℕ}
    (hε : 0 < ε) (hJ : 0 < J) (hk : 2 ≤ k)
    (hstart : 0 < Rstart) (hC : 0 ≤ C) (hKreach : 16 ≤ Kreach)
    (hKC : 3 * C ≤ Kreach) (hab : ε ^ 2 * Rstart < b)
    (hR : 0 ≤ R) (hμ : 0 < μ)
    (height reference potential velocity : Phys → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (href : ContDiff ℝ ∞ reference) (hp : ContDiff ℝ ∞ potential)
    (A : ι → FiniteAcousticPatchEvolution mode hε.ne' α L δ 0 J Ω (ε ^ 2 * Rstart) k)
    (hstop : ∀ i, b ≤ (A i).stop) (hmass : ∀ i, μ ≤ (A i).margin)
    (pole : ι → UnitSphere) (ρ radius : ι → ℝ)
    (hregion : ∀ i, ball (pole i) (ρ i / J) ⊆ (A i).region)
    (hcover : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i) ((ρ i - R) / J))
    (hcap : ∀ i (y : UnitSphere), y ∈ (A i).region →
      (y : Space) ∈ acousticSphericalCap (pole i) (radius i))
    (hbackground : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A i).region →
      (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)))
    (hinit : ∀ i (θ : Angles) (y : UnitSphere), y ∈ (A i).region →
      (A i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω (ε ^ 2 * Rstart) potential velocity (θ, y))
    (hprincipal : ∀ i, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ (A i).region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α L 0 C t
        ((A i).background t x, (A i).words [] t x))
    (hreach : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach Kreach ε Rstart t ≤ R) :
    ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      let a := ε ^ 2 * Rstart
      let I := Icc a b
      let U := fun i ↦ ball (pole i) ((ρ i - R) / J)
      Continuous V ∧ (∀ w, Continuous (G w)) ∧
      (∀ w, w.length ≤ k → ∀ i t, t ∈ I → ∀ x : X, x.2 ∈ U i →
        G w t x = (A i).words w t x) ∧
      (∀ i t, t ∈ I → ∀ x : X, x.2 ∈ U i → V t x = (A i).velocity t x) ∧
      (∀ t ∈ I, HasDerivWithinAt (G []) (V t) I t) ∧
      (∀ t ∈ I, ∀ w : List Letter, w.length < k → ∀ (j : Letter) (s : ℝ),
        HasDerivAt (fun u ↦ (G w t).comp (finiteAcousticTangentialFlow J j u))
          ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j s)) s) ∧
      (∀ (θ : Angles) (y : UnitSphere),
        G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
      (∀ i, ∀ t ∈ I, ∀ (θ : Angles) (y : UnitSphere), y ∈ U i →
        let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
        let q : FiniteAcousticPoint :=
          (acousticCapBackground (pole i) y
            (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), G [] t x)
        let D := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 q y
        q ∈ finiteAcousticPointDomain mode ε α L 0 ∧
        (∀ z : Vec, μ * (∑ j, z j ^ 2) ≤ z ⬝ᵥ (Matrix.of D.1 *ᵥ z)) ∧
        Matrix.of D.1 *ᵥ V t x +
          (∑ j, Matrix.of (D.2.1 j) *ᵥ
            finiteAcousticClockDirections Ω (fun l ↦ G [l] t x) j) =
          Matrix.of D.2.2.1 *ᵥ G [] t x + D.2.2.2) ∧
      ∀ t ∈ I, ∀ (θ : Angles) (y : UnitSphere) (j : Fin 4),
        (finiteGraphWeight ε j)⁻¹ *
          G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) j.succ.succ =
          fderiv ℝ (fun z ↦ finiteAcousticAmbientLift (G [] t) z 0) (θ, y)
            (acousticPhysicalSectionGenerators J Ω (y : Space) j.succ).2 := by
  let a := ε ^ 2 * Rstart
  let I := Icc a b
  let U (i : ι) := ball (pole i) ((ρ i - R) / J)
  have hU (i : ι) : U i ⊆ (A i).region :=
    (ball_subset_ball (div_le_div_of_nonneg_right (sub_le_self _ hR) hJ.le)).trans (hregion i)
  have hinitEq (i j : ι) (x : X) (hi : x.2 ∈ (A i).region) (hj : x.2 ∈ (A j).region) :
      (A i).initial x = (A j).initial x := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact (hinit i θ y hi).trans (hinit j θ y hj).symm
  have hframe := finiteAcousticPatchEvolution_overlap_frame_of_tensorBackground
    A pole radius (acousticPhysicalTensorBackground mode ε J Ω height reference)
    (fun x u v ↦ acousticPhysicalProfileHessian_symmetric ε J Ω href (height x, x.2) u v)
    hcap hbackground
  have hk₁ : 1 ≤ k := (by decide : 1 ≤ 2).trans hk
  have hmatch := finiteAcousticPatchEvolution_agree_on_buffered_caps
    hε hJ hk₁ hstart hC hKreach hKC A hstop pole ρ hregion hinitEq hframe hprincipal hreach
  obtain ⟨G, V, hVc, hGc, hG, hV, htime, hflow⟩ :=
    exists_finiteAcousticGluedWords hε.ne' hab A U (fun _ ↦ isOpen_ball) hcover hstop hmatch
  have ha : a ∈ I := ⟨le_rfl, hab.le⟩
  have htrace (θ : Angles) (y : UnitSphere) :
      G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y) := by
    obtain ⟨i, hi⟩ := hcover y
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    have hx : x.2 ∈ U i := hi
    calc
      G [] a x = (A i).words [] a x := hG [] (Nat.zero_le k) i a ha x hx
      _ = (A i).initial x := seedIntrinsic_patch_initial_value (A i) x
      _ = acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y) :=
        hinit i θ y (hU i hx)
  have hpoint (i : ι) (t : ℝ) (ht : t ∈ I) (θ : Angles) (y : UnitSphere) (hy : y ∈ U i) :
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let q : FiniteAcousticPoint :=
        (acousticCapBackground (pole i) y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), G [] t x)
      let D := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 q y
      q ∈ finiteAcousticPointDomain mode ε α L 0 ∧
      (∀ z : Vec, μ * (∑ j, z j ^ 2) ≤ z ⬝ᵥ (Matrix.of D.1 *ᵥ z)) ∧
      Matrix.of D.1 *ᵥ V t x +
        (∑ j, Matrix.of (D.2.1 j) *ᵥ
          finiteAcousticClockDirections Ω (fun l ↦ G [l] t x) j) =
        Matrix.of D.2.2.1 *ᵥ G [] t x + D.2.2.2 := by
    intro x q D
    have ht' : t ∈ Icc a (A i).stop := ⟨ht.1, ht.2.trans (hstop i)⟩
    have hx : x.2 ∈ U i := hy
    exact seedIntrinsic_patch_point_equation (A i) (hmass i) height reference ht' θ y
      (pole i) (hbackground i t ht θ y (hU i hy))
      (hG [] (Nat.zero_le k) i t ht x hx) (hV i t ht x hx)
      (funext fun l ↦ hG [l] hk₁ i t ht x hx)
  refine ⟨G, V, hVc, hGc, hG, hV, htime, hflow, htrace, hpoint, ?_⟩
  refine finiteAcousticPhysical_gradient_eq_of_glued hJ.ne' hε.ne' Ω mode α L δ hab.le
    height reference potential velocity hh hhp hp G V hGc htime ?_ htrace hμ ?_
  · intro t ht w hw j
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      hflow t ht w (hw.trans_le hk) j 0
  · intro t ht θ y
    obtain ⟨i, hi⟩ := hcover y
    exact ⟨pole i, (hpoint i t ht θ y hi).2⟩

/-- Corollary 6.4, the limit `δ → 0`, at order zero. Construct the scalar profile from a section
array by inverting the common height. The reconstruction satisfies the potential row at every
section in the strip, and its damping difference is bounded by the section difference with a single
constant. -/
theorem exists_seedIntrinsicFixedHeightProfile
    {ε a b K : ℝ} (hab : a < b) (mode : FiniteGraphNormalization)
    (height : Phys → ℝ) (hh : Continuous height)
    (hmono : ∀ (θ : Angles) (y : UnitSphere),
      StrictAntiOn (fun t : ℝ ↦ height (t, θ, y)) (Icc a b))
    (ha : ∀ (θ : Angles) (y : UnitSphere), K ≤ height (a, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ -(1 / 4 : ℝ))
    (reference : Cover → ℝ) (u : ℝ → ℝ → C(X, Vec)) :
    ∃ F : ℝ → Angles → Ioo (-(1 / 4 : ℝ)) K → UnitSphere → ℝ,
      (∀ δ, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere)
        (h : height (t, θ, y) ∈ Ioo (-(1 / 4 : ℝ)) K),
        F δ θ ⟨height (t, θ, y), h⟩ y =
          reference (θ, height (t, θ, y), (y : Space)) +
            mode.potentialVariationScale ε *
              u δ t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0) ∧
      ∀ δ τ, (∀ t ∈ Icc a b, ‖u δ t - u 0 t‖ ≤ τ) →
        ∀ θ κ y, ‖F δ θ κ y - F 0 θ κ y‖ ≤ ‖mode.potentialVariationScale ε‖ * τ := by
  classical
  have hex (θ : Angles) (κ : Ioo (-(1 / 4 : ℝ)) K) (y : UnitSphere) :
      ∃ t ∈ Ioo a b, height (t, θ, y) = (κ : ℝ) :=
    exists_mem_Ioo_acoustic_height_eq hab height hh θ y (ha θ y) (hb θ y) κ.property
  choose time htime heq using hex
  let F (δ : ℝ) (θ : Angles) (κ : Ioo (-(1 / 4 : ℝ)) K) (y : UnitSphere) :=
    reference (θ, (κ : ℝ), (y : Space)) +
      mode.potentialVariationScale ε *
        u δ (time θ κ y) (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0
  refine ⟨F, ?_, ?_⟩
  · intro δ t ht θ y h
    let κ : Ioo (-(1 / 4 : ℝ)) K := ⟨height (t, θ, y), h⟩
    have ht' : time θ κ y = t :=
      (hmono θ y).injOn (Ioo_subset_Icc_self (htime θ κ y)) ht (heq θ κ y)
    change F δ θ κ y = _
    simp only [F, ht', κ]
  · intro δ τ hτ θ κ y
    let t := time θ κ y
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let σ := mode.potentialVariationScale ε
    have hn : ‖u δ t x 0 - u 0 t x 0‖ ≤ τ :=
      (norm_le_pi_norm ((u δ t - u 0 t) x) (0 : Fin 6)).trans
        (((u δ t - u 0 t).norm_coe_le_norm x).trans
          (hτ t (Ioo_subset_Icc_self (htime θ κ y))))
    have hd : F δ θ κ y - F 0 θ κ y = σ * (u δ t x 0 - u 0 t x 0) := by
      change (_ + σ * u δ t x 0) - (_ + σ * u 0 t x 0) = _
      ring
    rw [hd, norm_mul]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg σ)

end NLW
