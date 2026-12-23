module

public import NLW.Acoustic.OuterExactPropagation
public import NLW.Acoustic.OuterExactConstraint
import NLW.Acoustic.SeedIntrinsicOuterSlab
import all NLW.Acoustic.SeedIntrinsicOuterSlab
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FinitePhysicalTensorSolution

/-! # The whole-sphere solution through the transition

Section 6.3: one Cauchy problem on the sphere. The finite system is written in angular frames, which
exist on caps only, so the solution is glued from cap evolutions. They have the same scalar Cauchy
data and the same physical background, and they agree on the overlaps by finite propagation with
constant speed. The theorem assumes that the travelled distance `outgoingReachSpeed K ε s₀ * (b -
a)`, in the units of the rotations, is less than `J / 16`. For the intended parameters (fixed `s₀`,
`K = K₀ / ε` with fixed `K₀`, an interval of logarithmic length) this distance is of order `ε⁻¹ log
(1 / ε)`, which is negligible against the exponentially large `J` of the paper. The start `a` is
arbitrary; for the transition it is the tilted graph on which the data are read from the interior
solution.
-/

public section

open Metric Set
open scoped ContDiff InnerProductSpace Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

local instance instCompactSpaceUnitSphereOuterExactSlab : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem outerExact_ball_subset_cap (pole : UnitSphere) {ρ : ℝ} (hρ : ρ ≤ 1 / 8) :
    Metric.ball pole ρ ⊆ {y : UnitSphere | (y : Space) ∈ acousticSphericalCap pole (1 / 4)} := by
  intro y hy
  have hd : ‖(y : Space) - (pole : Space)‖ < ρ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hy
    exact hy
  have hy₁ : ‖(y : Space)‖ = 1 := by simp
  have hp₁ : ‖(pole : Space)‖ = 1 := by simp
  have hsq := norm_sub_sq_real (y : Space) (pole : Space)
  rw [hy₁, hp₁, real_inner_comm] at hsq
  have hn := norm_nonneg ((y : Space) - (pole : Space))
  have hd₂ : ‖(y : Space) - (pole : Space)‖ ^ 2 ≤ 1 / 64 := by nlinarith only [hd, hρ, hn]
  have hin : 127 / 128 ≤ ⟪(pole : Space), (y : Space)⟫_ℝ := by nlinarith only [hsq, hd₂]
  change (y : Space) ∈ acousticSphericalCap pole (1 / 4)
  rw [mem_acousticSphericalCap_iff (by norm_num) (by norm_num)]
  refine lt_of_lt_of_le ?_ hin
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Section 6.3: a solution of the physical finite system on the whole torus times the sphere, on
the evolution interval `[a, b]`, for the section height `height` and the comparison potential
`reference`. The words `G w` and the velocity `V` are continuous. The equation is read in a cap
frame at every point, with time matrix at least `μ`. The last field is the gradient constraint: the
components of the array are the derivatives of its potential. -/
structure OuterExactSolution (mode : FiniteGraphNormalization) (ε α L δ J : ℝ) (Ω : Angles)
    (height reference : Phys → ℝ) (a b μ : ℝ) (k : ℕ)
    (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)) : Prop where
  continuous_velocity : Continuous V
  continuous_words : ∀ w, Continuous (G w)
  time_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt (G []) (V t) (Icc a b) t
  flow_deriv : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length < k → ∀ (j : Letter) (s : ℝ),
    HasDerivAt (fun u ↦ (G w t).comp (finiteAcousticTangentialFlow J j u))
      ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j s)) s
  equation : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ∃ pole : UnitSphere,
    (y : Space) ∈ acousticSphericalCap pole (1 / 4) ∧
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let q : FiniteAcousticPoint := (acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), G [] t x)
    let D := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 q y
    q ∈ finiteAcousticPointDomain mode ε α L 0 ∧
    (∀ z : Vec, μ * (∑ j, z j ^ 2) ≤ z ⬝ᵥ (Matrix.of D.1 *ᵥ z)) ∧
    Matrix.of D.1 *ᵥ V t x + (∑ j, Matrix.of (D.2.1 j) *ᵥ
      finiteAcousticClockDirections Ω (fun l ↦ G [l] t x) j) =
      Matrix.of D.2.2.1 *ᵥ G [] t x + D.2.2.2
  gradient : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere) (j : Fin 4),
    (finiteGraphWeight ε j)⁻¹ *
      G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) j.succ.succ =
      fderiv ℝ (fun z ↦ finiteAcousticAmbientLift (G [] t) z 0) (θ, y)
        (acousticPhysicalSectionGenerators J Ω (y : Space) j.succ).2

/-- Section 6.3: gluing of cap evolutions with constant propagation speed. The caps have radius `1 /
4`, their poles are a `1 / 16`-net, and the travelled distance `outgoingReachSpeed K ε s₀ * (b - a)`
is less than `J / 16`. The common data come from a differentiable potential. The glued solution has
the words of each cap evolution on the smaller balls. -/
theorem exists_outerExactSolution_of_patches
    {ι : Type*} (mode : FiniteGraphNormalization)
    {ε α L δ J a b s₀ K C μ : ℝ} {Ω : Angles} {k : ℕ}
    (hε : 0 < ε) (hJ : 0 < J) (hk : 2 ≤ k) (hs₀ : 0 < s₀) (hC : 0 ≤ C) (hK : 16 ≤ ε * K)
    (hKC : 3 * C ≤ ε * K) (hab : a < b) (hμ : 0 < μ)
    (hreach : outgoingReachSpeed K ε s₀ * (b - a) < J / 16)
    (height reference potential velocity : Phys → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (href : ContDiff ℝ ∞ reference) 
    (hp : ∀ z : Angles × Space, ‖z.2‖ = 1 → DifferentiableAt ℝ potential (a, z))
    (A : ι → FiniteAcousticPatchEvolution mode hε.ne' α L δ 0 J Ω a k)
    (hstop : ∀ i, b ≤ (A i).stop) (hmass : ∀ i, μ ≤ (A i).margin)
    (pole : ι → UnitSphere)
    (hregion : ∀ i, (A i).region = {y : UnitSphere | (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4)})
    (hnet : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i) (1 / 16))
    (hbackground : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A i).region →
      (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)))
    (hinit : ∀ i (θ : Angles) (y : UnitSphere), y ∈ (A i).region →
      (A i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    (hprincipal : ∀ i, ∀ t ∈ Ioo a b, ∀ x : X, x.2 ∈ (A i).region →
      FiniteAcousticOutgoingSlowPrincipalBounds mode ε α L 0 C s₀
        ((A i).background t x, (A i).words [] t x)) :
    ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V ∧
      (∀ (θ : Angles) (y : UnitSphere),
        G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
      ∀ w, w.length ≤ k → ∀ i, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ ball (pole i) (1 / 16) →
        G w t x = (A i).words w t x := by
  let U (i : ι) := ball (pole i) (1 / 16 : ℝ)
  have hbuffer (i : ι) (y : UnitSphere) (hy : y ∈ U i) :
      ball y (J / 16 / J) ⊆ (A i).region := by
    rw [show J / 16 / J = 1 / 16 by field_simp, hregion i]
    refine Subset.trans (fun z hz ↦ ?_)
      (outerExact_ball_subset_cap (pole i) (le_refl (1 / 8 : ℝ)))
    have h := (dist_triangle z y (pole i)).trans_lt (add_lt_add hz hy)
    rw [mem_ball]
    linarith only [h]
  have hU (i : ι) : U i ⊆ (A i).region := fun y hy ↦
    hbuffer i y hy (mem_ball_self (by positivity))
  have hinitEq (i j : ι) (x : X) (hi : x.2 ∈ (A i).region) (hj : x.2 ∈ (A j).region) :
      (A i).initial x = (A j).initial x := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact (hinit i θ y hi).trans (hinit j θ y hj).symm
  have hcap (i : ι) (y : UnitSphere) (hy : y ∈ (A i).region) :
      (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) := by
    rw [hregion i] at hy
    exact hy
  have hframe := finiteAcousticPatchEvolution_overlap_frame_of_tensorBackground
    A pole (fun _ ↦ 1 / 4) (acousticPhysicalTensorBackground mode ε J Ω height reference)
    (fun x u v ↦ acousticPhysicalProfileHessian_symmetric ε J Ω href (height x, x.2) u v)
    hcap hbackground
  have hk₁ : 1 ≤ k := (by decide : 1 ≤ 2).trans hk
  have hv : 0 ≤ outgoingReachSpeed K ε s₀ := by
    have : 0 ≤ K := (pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 16).trans_le hK) hε.le).le
    unfold outgoingReachSpeed
    positivity
  have hmatch (i j : ι) (t : ℝ) (ht : t ∈ Icc a b) (x : X) (hi : x.2 ∈ U i) (hj : x.2 ∈ U j) :
      (A i).words [] t x = (A j).words [] t x :=
    (A i).outerExact_eq_at_of_constant_speed hε hJ hk₁ hs₀ hC hK hKC (A j) (hstop i) (hstop j)
      (hinitEq i j) (hframe i j) (hprincipal i) ht x
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hv).trans_lt hreach)
      (subset_inter (hbuffer i x.2 hi) (hbuffer j x.2 hj))
  obtain ⟨G, V, hVc, hGc, hG, hV, htime, hflow⟩ :=
    exists_finiteAcousticGluedWords hε.ne' hab A U (fun _ ↦ isOpen_ball) hnet hstop hmatch
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have htrace (θ : Angles) (y : UnitSphere) :
      G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y) := by
    obtain ⟨i, hi⟩ := hnet y
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    have hx : x.2 ∈ U i := hi
    calc
      G [] a x = (A i).words [] a x := hG [] (Nat.zero_le k) i a ha x hx
      _ = (A i).initial x := seedIntrinsic_patch_initial_value (A i) x
      _ = _ := hinit i θ y (hU i hx)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles) (y : UnitSphere) : ∃ pole : UnitSphere,
      (y : Space) ∈ acousticSphericalCap pole (1 / 4) ∧
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let q : FiniteAcousticPoint := (acousticCapBackground pole y
        (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), G [] t x)
      let D := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 q y
      q ∈ finiteAcousticPointDomain mode ε α L 0 ∧
      (∀ z : Vec, μ * (∑ j, z j ^ 2) ≤ z ⬝ᵥ (Matrix.of D.1 *ᵥ z)) ∧
      Matrix.of D.1 *ᵥ V t x + (∑ j, Matrix.of (D.2.1 j) *ᵥ
        finiteAcousticClockDirections Ω (fun l ↦ G [l] t x) j) =
        Matrix.of D.2.2.1 *ᵥ G [] t x + D.2.2.2 := by
    obtain ⟨i, hi⟩ := hnet y
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    have hx : x.2 ∈ U i := hi
    exact ⟨pole i, hcap i y (hU i hi), seedIntrinsic_patch_point_equation (A i) (hmass i) height
      reference ⟨ht.1, ht.2.trans (hstop i)⟩ θ y (pole i) (hbackground i t ht θ y (hU i hi))
      (hG [] (Nat.zero_le k) i t ht x hx) (hV i t ht x hx)
      (funext fun l ↦ hG [l] hk₁ i t ht x hx)⟩
  refine ⟨G, V, ⟨hVc, hGc, htime, hflow, hpoint, ?_⟩, htrace, hG⟩
  refine outerExact_gradient_eq_of_glued hJ.ne' hε.ne' Ω mode α L δ hab.le
    height reference potential velocity hh hhp hp G V hGc htime ?_ htrace hμ ?_
  · intro t ht w hw j
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      hflow t ht w (hw.trans_le hk) j 0
  · intro t ht θ y
    obtain ⟨p, -, h⟩ := hpoint t ht θ y
    exact ⟨p, h.2⟩

end NLW
