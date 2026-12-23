module

public import NLW.Acoustic.SeedTaperMeanRot
public import NLW.Acoustic.SeedTaperIdentity
import all NLW.Acoustic.SeedTaperIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residual of the inward potential on the moving graphs

Section 3.3, (3.20) (Section 3.4, proof of Lemma 3.10). The model residual of the inward potential
at a point of a graph is expressed by the traces of the potential and of the velocity on the graph
and by the coefficients of the graph, given that the trace of the potential on the graphs is
regular.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperGraph

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} (g : SeedTaperGraph C)

/-- The restriction of the inward potential to the graphs. -/
@[expose] def inwardTrace (k : K) (q : Lift) : ℝ := g.inward k (g.map k q)

private theorem nullVelocity_differentiableAt {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    DifferentiableAt ℝ (fun p ↦ fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q) :=
  (((g.inward_smooth k q hq).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).differentiableAt (by simp)

private theorem near {k : K} {q : Lift} (hq : q ∈ A.dom k) {S F : Lift → ℝ}
    (h : ∀ p ∈ A.dom k, S p = F (g.map k p)) : S =ᶠ[𝓝 q] F ∘ seedTaperGraphMap (g.height k) := by
  filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp using h p hp

private theorem null_eq {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    fderiv ℝ (g.inward k) (g.map k q) seedTaperNull =
      1 / 2 * (1 + A.eps (A.base k) * C.velocity k q) := by
  have h1 := g.velocity_eq k q hq
  change 2 * fderiv ℝ (g.inward k) (g.map k q) seedTaperNull = _ at h1
  linarith only [h1]

private theorem slope_eq' {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    2 * fderiv ℝ (fun p ↦ fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q) seedTaperNull =
      -1 + C.charge k q + A.eps (A.base k) * C.slope k q := g.slope_eq k q hq

private theorem halfVelocity_reg : SeedTaperReg A.toSeedTaperWindow
    fun k q ↦ 1 / 2 * (1 + A.eps (A.base k) * C.velocity k q) :=
  ((SeedTaperAtlas.Good.const A (1 / 2)).mul ((SeedTaperAtlas.Good.const A 1).add
    ((SeedTaperAtlas.Good.eps A).mul C.velocity_good))).reg

private theorem rot_halfVelocity (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (fun k q ↦ 1 / 2 * (1 + A.eps (A.base k) * C.velocity k q)) k q =
      1 / 2 * (A.eps (A.base k) * A.rot a C.velocity k q) := by
  have hv := (C.velocity_good.reg.differentiableAt hq).hasFDerivAt
  exact DFunLike.congr_fun (((hv.const_mul (A.eps (A.base k))).const_add 1).const_mul
    (1 / 2)).fderiv (A.rotDir a k q)

/-- The scaled rotations of the velocity at fixed null height. -/
private theorem rot_null (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (fun k p ↦ fderiv ℝ (g.inward k) p seedTaperNull) k (g.map k q) =
      1 / 2 * (A.eps (A.base k) * A.rot a C.velocity k q) - A.eps (A.base k) ^ 2 *
        C.transport a k q * (1 / 2 * (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)) := by
  have h1 := SeedTaperAtlas.rot_comp_graph (A := A) (B := g.height)
    (F := fun k p ↦ fderiv ℝ (g.inward k) p seedTaperNull)
    (S := fun k q ↦ 1 / 2 * (1 + A.eps (A.base k) * C.velocity k q))
    (g.height_differentiableAt hq) (g.nullVelocity_differentiableAt hq)
    (g.near hq fun p hp ↦ (g.null_eq hp).symm) a
  have h2 : A.rot a g.height k q = A.eps (A.base k) ^ 2 * C.transport a k q := by
    rw [g.transport_eq a k q hq]
    exact g.dir_height _ hq
  rw [rot_halfVelocity a hq, h2] at h1
  have h3 := g.slope_eq' hq
  refine h1.trans ?_
  change _ - _ * fderiv ℝ (fun p ↦ fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
    seedTaperNull = _
  linear_combination -(1 / 2 * A.eps (A.base k) ^ 2 * C.transport a k q) * h3

/-- The scaled rotations of the inward potential at fixed null height. -/
private theorem rot_inward (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) : A.rot a g.inward k (g.map k q) = A.rot a g.inwardTrace k q -
      1 / 2 * A.eps (A.base k) ^ 2 * (C.transport a k q *
        (1 + A.eps (A.base k) * C.velocity k q)) := by
  have h1 := SeedTaperAtlas.rot_comp_graph (A := A) (B := g.height) (F := g.inward)
    (S := g.inwardTrace) (g.height_differentiableAt hq)
    ((g.inward_smooth k q hq).differentiableAt (by simp)) (g.near hq fun _ _ ↦ rfl) a
  have h2 : A.rot a g.height k q = A.eps (A.base k) ^ 2 * C.transport a k q := by
    rw [g.transport_eq a k q hq]
    exact g.dir_height _ hq
  rw [h2] at h1
  refine h1.trans ?_
  change _ - _ * fderiv ℝ (g.inward k) (g.map k q) seedTaperNull = _
  rw [g.null_eq hq]
  ring

/-- The squares of the scaled rotations of the inward potential. -/
private theorem rot_rot_inward (ht : SeedTaperReg A.toSeedTaperWindow g.inwardTrace) (a : Plane)
    {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (A.rot a g.inward) k (g.map k q) = A.rot a (A.rot a g.inwardTrace) k q -
      1 / 2 * A.eps (A.base k) ^ 2 * ((1 + A.eps (A.base k) * C.velocity k q) *
        A.rot a (C.transport a) k q) -
      A.eps (A.base k) ^ 3 * (C.transport a k q * A.rot a C.velocity k q) +
      1 / 2 * A.eps (A.base k) ^ 4 * (C.transport a k q ^ 2 *
        (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)) := by
  have hT := C.transport_good a
  have hU := (SeedTaperAtlas.Good.const A 1).add ((SeedTaperAtlas.Good.eps A).mul C.velocity_good)
  have hr : SeedTaperReg A.toSeedTaperWindow (A.rot a g.inwardTrace) := by
    have hf := A.frame_class a
    have hc (c : K → ℝ) : SeedTaperReg A.toSeedTaperWindow fun k _ ↦ c k :=
      ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
    refine (((hc fun k ↦ A.eps (A.base k)).mul ((hf.1.reg.mul (ht.dir _)).add
      (hf.2.reg.mul (ht.dir _)))).add ((hc fun _ ↦ A.shear).mul
        ((hf.1.reg.mul (ht.dir _)).add (hf.2.reg.mul (ht.dir _))))).congr fun k q _ ↦
          A.rot_eq a g.inwardTrace k q
  have h1 := SeedTaperAtlas.rot_comp_graph (A := A) (B := g.height) (F := A.rot a g.inward)
    (S := fun k q ↦ A.rot a g.inwardTrace k q + -(1 / 2 * A.eps (A.base k) ^ 2) *
      (C.transport a k q * (1 + A.eps (A.base k) * C.velocity k q)))
    (g.height_differentiableAt hq)
    ((SeedTaperAtlas.contDiffAt_rot (g.inward_smooth k q hq) (show (g.map k q).1.2 ∈ A.disk k
      from hq.1.2) a).differentiableAt (by simp))
    (g.near hq fun p hp ↦ by
      rw [g.rot_inward a hp]
      ring) a
  have h2 : A.rot a g.height k q = A.eps (A.base k) ^ 2 * C.transport a k q := by
    rw [g.transport_eq a k q hq]
    exact g.dir_height _ hq
  have h3 := SeedTaperAtlas.fderiv_rot_null (A := A) (F := g.inward) (g.inward_smooth k q hq)
    (show (g.map k q).1.2 ∈ A.disk k from hq.1.2) a
  change fderiv ℝ (A.rot a g.inward k) (g.map k q) ((1, 0), 0) =
    A.rot a (fun k p ↦ fderiv ℝ (g.inward k) p seedTaperNull) k (g.map k q) at h3
  have h4 := g.rot_null a hq
  have hc : SeedTaperReg A.toSeedTaperWindow fun (k : K) (_ : Lift) ↦
      -(1 / 2 * A.eps (A.base k) ^ 2) :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have h5 := SeedTaperAtlas.rot_add (A := A) hr (hc.mul (hT.mul hU).reg) a hq
  have h6 := SeedTaperAtlas.rot_const_mul (A := A) (hT.mul hU).reg
    (fun k ↦ -(1 / 2 * A.eps (A.base k) ^ 2)) a hq
  have h7 := SeedTaperAtlas.rot_mul (A := A) hT.reg hU.reg a hq
  have h8 : A.rot a (fun k q ↦ 1 + A.eps (A.base k) * C.velocity k q) k q =
      A.eps (A.base k) * A.rot a C.velocity k q := by
    have hv := (C.velocity_good.reg.differentiableAt hq).hasFDerivAt
    exact DFunLike.congr_fun ((hv.const_mul (A.eps (A.base k))).const_add 1).fderiv
      (A.rotDir a k q)
  rw [h8] at h7
  rw [h5, h6, h7, h2] at h1
  refine h1.trans ?_
  change _ - _ * fderiv ℝ (A.rot a g.inward k) (g.map k q) ((1, 0), 0) = _
  rw [h3, h4]
  ring

/-- (3.20) before averaging: the model residual of the inward potential on the graph. -/
theorem model_inward_eq (ht : SeedTaperReg A.toSeedTaperWindow g.inwardTrace) (L : ι → ℝ) {k : K}
    {q : Lift} (hq : q ∈ A.dom k) :
    A.model L g.inward k (g.map k q) =
      seedTaperDir (seedTaperTimeDir A.time) C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.gap k q + A.eps (A.base k) * C.tilt k q) *
          (-1 + C.charge k q + A.eps (A.base k) * C.slope k q) +
        1 / (2 * A.eps (A.base k) ^ 2) * (1 / 2 * ∑ a, A.rot a (A.rot a g.inwardTrace) k q) +
        (1 + A.eps (A.base k) * C.velocity k q) * (C.charge k q +
          A.eps (A.base k) * C.curvature k q) -
        1 / 2 * A.eps (A.base k) * (1 / 2 * ∑ a, C.transport a k q * A.rot a C.velocity k q) +
        2 * L (A.base k) := by
  have he := (A.eps_pos (A.base k)).ne'
  have htilt := g.tilt_eq k q hq
  have hcurv := g.curvature_eq k q hq
  have hN := g.null_eq hq
  -- The time derivative of the velocity.
  have hF : DifferentiableAt ℝ (fun p ↦ 2 * fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q) :=
    (g.nullVelocity_differentiableAt hq).const_mul 2
  have h1 := seedTaper_fderiv_comp_graph (B := g.height k)
    (S := fun q ↦ 1 + A.eps (A.base k) * C.velocity k q) (g.height_differentiableAt hq) hF
    (g.near hq fun p hp ↦ (g.velocity_eq k p hp).symm) (seedTaperTimeDir A.time)
  have hv := (C.velocity_good.reg.differentiableAt hq).hasFDerivAt
  have h2 : fderiv ℝ (fun q ↦ 1 + A.eps (A.base k) * C.velocity k q) q (seedTaperTimeDir A.time) =
      A.eps (A.base k) * seedTaperDir (seedTaperTimeDir A.time) C.velocity k q :=
    DFunLike.congr_fun ((hv.const_mul (A.eps (A.base k))).const_add 1).fderiv _
  have h3 : fderiv ℝ (g.height k) q (seedTaperTimeDir A.time) =
      A.eps (A.base k) ^ 2 * seedTaperDir (seedTaperTimeDir A.time) g.rise k q :=
    g.dir_height _ hq
  have h4 : fderiv ℝ (fun p ↦ 2 * fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
      seedTaperNull = -1 + C.charge k q + A.eps (A.base k) * C.slope k q := by
    rw [fderiv_const_mul (g.nullVelocity_differentiableAt hq)]
    exact g.slope_eq' hq
  have h5 : seedTaperTangent (seedTaperTimeDir A.time) = seedTaperTimeDir A.time := rfl
  rw [h2, h3, h5] at h1
  change _ = _ * fderiv ℝ (fun p ↦ 2 * fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
    seedTaperNull + fderiv ℝ (fun p ↦ 2 * fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
      (seedTaperTimeDir A.time) at h1
  rw [h4] at h1
  have h6 : (g.map k q).1.1 = 1 + A.eps (A.base k) ^ 2 * g.rise k q := rfl
  have h7 : 2 * fderiv ℝ (g.inward k) (g.map k q) seedTaperNull =
      1 + A.eps (A.base k) * C.velocity k q := g.velocity_eq k q hq
  simp only [SeedTaperAtlas.model, h4, h6, h7, g.rot_rot_inward ht _ hq]
  have h8 : ∑ a : Plane, (A.rot a (A.rot a g.inwardTrace) k q -
      1 / 2 * A.eps (A.base k) ^ 2 * ((1 + A.eps (A.base k) * C.velocity k q) *
        A.rot a (C.transport a) k q) -
      A.eps (A.base k) ^ 3 * (C.transport a k q * A.rot a C.velocity k q) +
      1 / 2 * A.eps (A.base k) ^ 4 * (C.transport a k q ^ 2 *
        (-1 + C.charge k q + A.eps (A.base k) * C.slope k q))) =
      ∑ a : Plane, A.rot a (A.rot a g.inwardTrace) k q -
        1 / 2 * A.eps (A.base k) ^ 2 * ((1 + A.eps (A.base k) * C.velocity k q) *
          ∑ a : Plane, A.rot a (C.transport a) k q) -
        A.eps (A.base k) ^ 3 * (∑ a : Plane, C.transport a k q * A.rot a C.velocity k q) +
        1 / 2 * A.eps (A.base k) ^ 4 * ((∑ a : Plane, C.transport a k q ^ 2) *
          (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h8]
  generalize ∑ a : Plane, A.rot a (A.rot a g.inwardTrace) k q = X₁ at *
  generalize ∑ a : Plane, A.rot a (C.transport a) k q = X₂ at *
  generalize ∑ a : Plane, C.transport a k q * A.rot a C.velocity k q = X₃ at *
  generalize ∑ a : Plane, C.transport a k q ^ 2 = X₄ at *
  generalize fderiv ℝ (fun p ↦ 2 * fderiv ℝ (g.inward k) p seedTaperNull) (g.map k q)
    (seedTaperTimeDir A.time) = Y at *
  generalize seedTaperDir (seedTaperTimeDir A.time) g.rise k q = D at *
  generalize 1 / (1 + A.eps (A.base k) * C.velocity k q) = V at *
  have h9 : Y / A.eps (A.base k) = seedTaperDir (seedTaperTimeDir A.time) C.velocity k q -
      A.eps (A.base k) * D * (-1 + C.charge k q + A.eps (A.base k) * C.slope k q) := by
    rw [div_eq_iff he]
    linear_combination -h1
  rw [h9]
  have h10 : 1 / (2 * A.eps (A.base k) ^ 2) * (1 / 2 * (X₁ - 1 / 2 * A.eps (A.base k) ^ 2 *
      ((1 + A.eps (A.base k) * C.velocity k q) * X₂) - A.eps (A.base k) ^ 3 * X₃ +
        1 / 2 * A.eps (A.base k) ^ 4 * (X₄ *
          (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)))) =
      1 / (2 * A.eps (A.base k) ^ 2) * (1 / 2 * X₁) -
        1 / 8 * ((1 + A.eps (A.base k) * C.velocity k q) * X₂) -
          1 / 4 * A.eps (A.base k) * X₃ + 1 / 8 * A.eps (A.base k) ^ 2 * (X₄ *
            (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)) := by
    field_simp
    ring
  rw [h10]
  linear_combination (-1 + C.charge k q + A.eps (A.base k) * C.slope k q) * htilt -
    1 / 4 * (1 + A.eps (A.base k) * C.velocity k q) * hcurv

end SeedTaperGraph

end NLW
