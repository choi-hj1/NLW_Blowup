module

public import NLW.Acoustic.SeedTaperRotation
import NLW.Angular.ChartSourceJets
import NLW.Cauchy.Rotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The calculus of scaled rotations

Section 4.2: the scaled rotations are derivations of the class which preserve global families. On a
global family they are the rotation derivatives on the unit sphere times `ε/J`. On a family without
angular dependence they are `ε` times a function of the class.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

/-- A family without dependence on the angles. -/
@[expose] def SeedTaperSlow {K : Type*} (W : SeedTaperWindow K) (F : K → Lift → ℝ) : Prop :=
  ∀ k, ∀ z ∈ W.slab k, ∀ α β, F k (z, α) = F k (z, β)

theorem SeedTaperSlow.dir_fast {K : Type*} {W : SeedTaperWindow K} {F : K → Lift → ℝ}
    (h : SeedTaperSlow W F) (hr : SeedTaperReg W F) (w : Angles) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperDir (0, w) F k q = 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((q.1, q.2 + s • w) : Lift)) (0, w) 0 := by
    have h2 := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q.2
    rw [one_smul] at h2
    exact (hasDerivAt_const _ _).prodMk h2
  have h3 : HasFDerivAt (F k) (fderiv ℝ (F k) q) (q.1, q.2 + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact (hr.differentiableAt hq).hasFDerivAt
  have h2 := h3.comp_hasDerivAt (0 : ℝ) h1
  have h4 : (F k ∘ fun s : ℝ ↦ ((q.1, q.2 + s • w) : Lift)) = fun _ ↦ F k (q.1, q.2) :=
    funext fun s ↦ h k q.1 hq.1 _ _
  rw [h4] at h2
  exact h2.unique (hasDerivAt_const _ _)

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ}

theorem abs_eps_le (A : SeedTaperAtlas ι K) (k : K) : |A.eps (A.base k)| ≤ 1 := by
  rw [abs_of_pos (A.eps_pos _)]
  exact A.eps_le_one _

variable (A) in
/-- The slow part of a scaled rotation, divided by `ε`. -/
@[expose] def slowRot (a : Plane) (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (A.frame a k q).1 * seedTaperDir ((0, (1, 0)), 0) F k q +
    (A.frame a k q).2 * seedTaperDir ((0, (0, 1)), 0) F k q

variable (A) in
/-- The fast part of a scaled rotation. -/
@[expose] def fastRot (a : Plane) (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (A.frame a k q).1 * seedTaperDir (0, (1, 0)) F k q +
    (A.frame a k q).2 * seedTaperDir (0, (0, 1)) F k q

variable (A) in
theorem rot_eq (a : Plane) (F : K → Lift → ℝ) (k : K) (q : Lift) :
    A.rot a F k q = A.eps (A.base k) * A.slowRot a F k q + A.shear * A.fastRot a F k q := by
  have h1 : (((0, A.eps (A.base k) • A.frame a k q), A.shear • A.frame a k q) : Lift) =
      A.eps (A.base k) • ((A.frame a k q).1 • (((0, (1, 0)), 0) : Lift) +
        (A.frame a k q).2 • (((0, (0, 1)), 0) : Lift)) +
      A.shear • ((A.frame a k q).1 • ((0, (1, 0)) : Lift) +
        (A.frame a k q).2 • ((0, (0, 1)) : Lift)) := by
    ext <;> simp
  rw [rot, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  rfl

theorem slowRot_class (hF : SeedTaperClass A.toSeedTaperWindow F) (a : Plane) :
    SeedTaperClass A.toSeedTaperWindow (A.slowRot a F) :=
  ((A.frame_class a).1.mul (hF.dir _)).add ((A.frame_class a).2.mul (hF.dir _))

/-- The scaled rotations preserve the class. -/
theorem rot_class (hF : SeedTaperClass A.toSeedTaperWindow F) (a : Plane) :
    SeedTaperClass A.toSeedTaperWindow (A.rot a F) :=
  (((slowRot_class hF a).const_mul A.abs_eps_le).add
    ((((A.frame_class a).1.mul (hF.dir _)).add ((A.frame_class a).2.mul (hF.dir _))).const_mul
      (c := fun _ ↦ A.shear) (C := |A.shear|) fun _ ↦ le_rfl)).congr
        fun k q _ ↦ A.rot_eq a F k q

/-- On a family without angular dependence a scaled rotation gains `ε`. -/
theorem rot_eq_of_slow (hF : SeedTaperSlow A.toSeedTaperWindow F)
    (hr : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a F k q = A.eps (A.base k) * A.slowRot a F k q := by
  rw [A.rot_eq, fastRot, hF.dir_fast hr _ hq, hF.dir_fast hr _ hq]
  ring

theorem rot_congr (he : ∀ k, EqOn (G k) (F k) (A.dom k)) (a : Plane) (k : K) :
    EqOn (A.rot a G k) (A.rot a F k) (A.dom k) := fun q hq ↦ by
  have h1 : G k =ᶠ[𝓝 q] F k := (he k).eventuallyEq_of_mem ((A.isOpen_dom k).mem_nhds hq)
  exact DFunLike.congr_fun h1.fderiv_eq _

theorem rot_add (hF : SeedTaperReg A.toSeedTaperWindow F) (hG : SeedTaperReg A.toSeedTaperWindow G)
    (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (fun k q ↦ F k q + G k q) k q = A.rot a F k q + A.rot a G k q :=
  DFunLike.congr_fun (fderiv_fun_add (hF.differentiableAt hq) (hG.differentiableAt hq)) _

theorem rot_mul (hF : SeedTaperReg A.toSeedTaperWindow F) (hG : SeedTaperReg A.toSeedTaperWindow G)
    (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (fun k q ↦ F k q * G k q) k q = A.rot a F k q * G k q + F k q * A.rot a G k q := by
  refine (DFunLike.congr_fun
    (fderiv_fun_mul (hF.differentiableAt hq) (hG.differentiableAt hq)) _).trans ?_
  change F k q * A.rot a G k q + G k q * A.rot a F k q = _
  ring

theorem rot_const_mul (hF : SeedTaperReg A.toSeedTaperWindow F) (c : K → ℝ) (a : Plane) {k : K}
    {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (fun k q ↦ c k * F k q) k q = c k * A.rot a F k q :=
  DFunLike.congr_fun (fderiv_const_mul (hF.differentiableAt hq) (c k)) _

/-- On the family of functions on the sphere the scaled rotation is `ε/J` times
the rotation derivative. The first variable is arbitrary in this statement. -/
theorem rot_pull_at {f : ι → ℝ → Angles → UnitSphere → ℝ} {k : K} {q : Lift}
    (hy : q.1.2 ∈ A.disk k) (hdiff : DifferentiableAt ℝ (F k) q)
    (hf : F k =ᶠ[𝓝 q] A.pull f k) (a : Plane) :
    A.rot a F k q = A.pull (fun i r θ v ↦ A.eps i / A.radius i *
      sphereAngularDerivative a.1 a.2 (f i r θ) v) k q := by
  obtain ⟨i, j⟩ := a
  have hJ := A.radius_pos (A.base k)
  have hε := A.eps_pos (A.base k)
  let v := A.point k q.1.2
  change _ = A.eps (A.base k) / A.radius (A.base k) * sphereAngularDerivative i j
    (f (A.base k) q.1.1 (q.2 - (A.shear / A.eps (A.base k)) • q.1.2)) v
  by_cases hij : i ≠ j
  swap
  · have h1 : A.frame (i, j) k q = 0 := by
      have h2 : i = j := not_not.mp hij
      simp only [frame, h2, sub_self]
      simp [frameProjection]
    have h3 : A.rot (i, j) F k q = fderiv ℝ (F k) q 0 := by
      rw [rot, h1, smul_zero, smul_zero]
      rfl
    rw [h3, map_zero, sphereAngularDerivative, dite_eq_right hij, mul_zero]
  · rw [sphereAngularDerivative, dite_eq_left hij]
    let c := A.center k
    let J := A.radius (A.base k)
    let curve : ℝ → ℝ × ℝ := fun s ↦ frameProjection c (J • rotPlane i j hij s (v : Space))
    have hv : J • (v : Space) = frameChart c J q.1.2 := by
      rw [A.coe_point hy, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
    have h0 : curve 0 = q.1.2 := by
      simp only [curve, rot_plane_zero_apply, hv, frameProjection_frameChart]
    have hd : HasDerivAt curve (J • A.frame (i, j) k q) 0 := by
      have h1 := (hasDerivAt_rot_plane i j hij 0 (v : Space)).const_smul J
      have h2 := (frameProjectionCLM c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      rw [map_smul] at h2
      simp only [rot_plane_zero_apply] at h2
      exact h2
    let σ := A.shear / A.eps (A.base k)
    let θ := q.2 - σ • q.1.2
    have h3 : HasDerivAt (fun s ↦ (((q.1.1, curve s), θ + σ • curve s) : Lift))
        ((0, J • A.frame (i, j) k q), σ • J • A.frame (i, j) k q) 0 :=
      ((hasDerivAt_const _ _).prodMk hd).prodMk ((hd.const_smul σ).const_add θ)
    have hq0 : (((q.1.1, curve 0), θ + σ • curve 0) : Lift) = q := by
      rw [h0]
      exact Prod.ext rfl (sub_add_cancel _ _)
    have h4 : HasFDerivAt (F k) (fderiv ℝ (F k) q) ((q.1.1, curve 0), θ + σ • curve 0) := by
      rw [hq0]
      exact hdiff.hasFDerivAt
    have h5 := h4.comp_hasDerivAt (0 : ℝ) h3
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), curve s ∈ A.disk k ∧
        J • ((sphereMap (rotPlane i j hij s) v : UnitSphere) : Space) ∈
          frameChartHemisphere c J := by
      have h6 : ∀ᶠ s in 𝓝 (0 : ℝ), curve s ∈ A.disk k :=
        hd.continuousAt.eventually ((A.disk_open k).mem_nhds (by rw [h0]; exact hy))
      have h7 : ContinuousAt (fun s : ℝ ↦ inner ℝ (J • rotPlane i j hij s (v : Space)) (c : Space))
          0 := ((hasDerivAt_rot_plane i j hij 0 (v : Space)).continuousAt.const_smul J).inner
            continuousAt_const
      have h8 : 0 < inner ℝ (J • rotPlane i j hij 0 (v : Space)) (c : Space) := by
        rw [rot_plane_zero_apply, hv]
        exact (mem_frameChartHemisphere_iff.mp
          (frameChart_mem_hemisphere c (A.mem_chartDisk hy))).2
      filter_upwards [h6, h7.eventually (lt_mem_nhds h8)] with s hs hs'
      refine ⟨hs, mem_frameChartHemisphere_iff.mpr ⟨?_, hs'⟩⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hJ,
        mem_sphere_zero_iff_norm.mp (sphereMap (rotPlane i j hij s) v).property, mul_one]
    have h6 : (fun s ↦ f (A.base k) q.1.1 θ (sphereMap (rotPlane i j hij s) v)) =ᶠ[𝓝 0]
        F k ∘ fun s ↦ (((q.1.1, curve s), θ + σ • curve s) : Lift) := by
      have hc : ContinuousAt (fun s ↦ (((q.1.1, curve s), θ + σ • curve s) : Lift)) 0 :=
        h3.continuousAt
      have hf' : ∀ᶠ p in 𝓝 (((q.1.1, curve 0), θ + σ • curve 0) : Lift), F k p = A.pull f k p := by
        rw [hq0]
        exact hf
      filter_upwards [hnear, hc.eventually hf'] with s hs hs'
      refine Eq.trans ?_ hs'.symm
      have h7 : A.point k (curve s) = sphereMap (rotPlane i j hij s) v :=
        A.point_projection (k := k) hs.2
      change _ = f (A.base k) q.1.1 (θ + σ • curve s - σ • curve s) (A.point k (curve s))
      rw [h7, add_sub_cancel_right]
    rw [(h5.congr_of_eventuallyEq h6).deriv]
    have h8 : (((0, A.eps (A.base k) • A.frame (i, j) k q), A.shear • A.frame (i, j) k q) : Lift) =
        (A.eps (A.base k) / J) • ((0, J • A.frame (i, j) k q), σ • J • A.frame (i, j) k q) := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact (mul_zero _).symm
      · change _ = (A.eps (A.base k) / J) • J • _
        rw [smul_smul, div_mul_cancel₀ _ hJ.ne']
      · change _ = (A.eps (A.base k) / J) • σ • J • _
        rw [smul_smul, smul_smul]
        refine congrArg (· • A.frame (i, j) k q) ?_
        simp only [σ, J]
        field_simp
    rw [rot, h8, map_smul, smul_eq_mul]

/-- The formula for the scaled rotations of a global family on the charts. -/
theorem rot_pull {f : ι → ℝ → Angles → UnitSphere → ℝ} (hf : ∀ k, EqOn (F k) (A.pull f k) (A.dom k))
    (hr : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) (k : K) :
    EqOn (A.rot a F k) (A.pull (fun i r θ v ↦ A.eps i / A.radius i *
      sphereAngularDerivative a.1 a.2 (f i r θ) v) k) (A.dom k) := fun _ hq ↦
  rot_pull_at hq.1.2 (hr.differentiableAt hq)
    ((hf k).eventuallyEq_of_mem ((A.isOpen_dom k).mem_nhds hq)) a

/-- The scaled rotations preserve global families. -/
theorem Global.rot (hF : A.Global F) (hr : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) :
    A.Global (A.rot a F) := by
  obtain ⟨f, hf⟩ := hF
  exact ⟨_, rot_pull hf hr a⟩

end SeedTaperAtlas

end NLW
