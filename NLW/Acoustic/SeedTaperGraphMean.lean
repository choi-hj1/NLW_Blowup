module

public import NLW.Acoustic.SeedTaperGraphModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean of the residual on the moving graphs

Section 3.3, (3.20) and the proof of Lemma 3.10. The angular mean of the model residual of the
inward potential on the graphs, with an error of `ε³` times a function of the class. The leading
terms are the gap, the slow Laplacians of the means of the potential and of the graph, a flux
divergence, a mean product and the constant `2 L`. The hypotheses are the regularity of the trace of
the potential on the graphs and the lower bound `1/2` of `1 + ε` times the velocity.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

section Mean

variable {K : Type*} {W : SeedTaperWindow K} {F G : K → Lift → ℝ}

theorem seedTaperMean_const_mul (c : K → ℝ) (F : K → Lift → ℝ) (k : K) (q : Lift) :
    seedTaperMean (fun k q ↦ c k * F k q) k q = c k * seedTaperMean F k q :=
  angularMean_const_mul _ _

theorem seedTaperMean_sum {B : Type*} (s : Finset B) {F : B → K → Lift → ℝ}
    (hF : ∀ b ∈ s, SeedTaperReg W (F b)) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperMean (fun k q ↦ ∑ b ∈ s, F b k q) k q = ∑ b ∈ s, seedTaperMean (F b) k q := by
  classical
  have hsum (s : Finset B) (hF : ∀ b ∈ s, SeedTaperReg W (F b)) :
      SeedTaperReg W fun k q ↦ ∑ b ∈ s, F b k q :=
    ⟨fun k ↦ ContDiffOn.sum fun b hb ↦ (hF b hb).smooth k,
      fun k z hz t s' ↦ Finset.sum_congr rfl fun b hb ↦ (hF b hb).per₁ k z hz t s',
      fun k z hz t s' ↦ Finset.sum_congr rfl fun b hb ↦ (hF b hb).per₂ k z hz t s'⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact angularMean_const 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    rw [seedTaperMean_add (hF b (Finset.mem_insert_self b s))
      (hsum s fun c hc ↦ hF c (Finset.mem_insert_of_mem hc)) hq,
      ih fun c hc ↦ hF c (Finset.mem_insert_of_mem hc)]

end Mean

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ}

theorem slowRot_congr (h : ∀ k, EqOn (F k) (G k) (A.dom k)) (a : Plane) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) : A.slowRot a F k q = A.slowRot a G k q := by
  rw [slowRot_eq, slowRot_eq]
  exact seedTaperDir_congr h _ k hq

theorem slowRot_const_mul (c : K → ℝ) (hF : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) {k : K}
    {q : Lift} (hq : q ∈ A.dom k) :
    A.slowRot a (fun k q ↦ c k * F k q) k q = c k * A.slowRot a F k q := by
  rw [slowRot_eq, slowRot_eq]
  exact seedTaperDir_const_mul hF c _ hq

theorem slowRot_sub (hF : SeedTaperReg A.toSeedTaperWindow F)
    (hG : SeedTaperReg A.toSeedTaperWindow G) (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.slowRot a (fun k q ↦ F k q - G k q) k q = A.slowRot a F k q - A.slowRot a G k q := by
  rw [slowRot_eq, slowRot_eq, slowRot_eq]
  exact seedTaperDir_sub hF hG _ hq

end SeedTaperAtlas

namespace SeedTaperGraph

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} (g : SeedTaperGraph C)

/-- The time derivative of the graph. -/
@[expose] def motion (k : K) (q : Lift) : ℝ :=
  seedTaperDir (seedTaperTimeDir A.time) g.rise k q

/-- The charge with its correction: `-1/4` times the Laplacian of the graph. -/
@[expose] def _root_.NLW.SeedTaperCoeff.fullCharge (C : SeedTaperCoeff A) (k : K) (q : Lift) : ℝ :=
  C.charge k q + A.eps (A.base k) * C.curvature k q

/-- The difference of the motion of the graph and of the velocity, divided by `ε`. -/
@[expose] def lag (k : K) (q : Lift) : ℝ :=
  g.rise k q + 1 / 4 * (1 / 2 * ∑ a, C.transport a k q ^ 2) -
    C.velocity k q ^ 2 * (1 + A.eps (A.base k) * C.velocity k q)⁻¹ +
      (C.gap k q + A.eps (A.base k) * C.tilt k q)

variable {g}

theorem motion_good : A.Good g.motion := g.rise_good.dirT

theorem fullCharge_good : A.Good C.fullCharge :=
  C.charge_good.add ((SeedTaperAtlas.Good.eps A).mul C.curvature_good)

theorem gap_good : A.Good C.gap := ⟨C.gap_prop.cls, C.gap_global⟩

theorem lag_good (hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q) :
    A.Good g.lag := by
  have hc := SeedTaperAtlas.Good.const A
  have he := SeedTaperAtlas.Good.eps A
  have hsq {F : K → Lift → ℝ} (hF : A.Good F) : A.Good fun k q ↦ F k q ^ 2 :=
    (hF.mul hF).congr fun _ _ _ ↦ sq _
  exact ((g.rise_good.add ((hc (1 / 4)).mul ((hc (1 / 2)).mul (SeedTaperAtlas.Good.sum _
    fun a _ ↦ hsq (C.transport_good a))))).sub ((hsq C.velocity_good).mul
      (((hc 1).add (he.mul C.velocity_good)).inv (by norm_num : (0 : ℝ) < 1 / 2) hV))).add
        (gap_good.add (he.mul C.tilt_good))

/-- (3.18), given `1/2 ≤ 1 + ε velocity`: the velocity on the graph follows the motion of the graph
up to `ε`. -/
theorem velocity_eq_motion (hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q)
    {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    C.velocity k q = g.motion k q - A.eps (A.base k) * g.lag k q := by
  have he := (A.eps_pos (A.base k)).ne'
  have hv : 1 + A.eps (A.base k) * C.velocity k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hV k q hq)).ne'
  have h1 := g.tilt_eq k q hq
  have h2 : 1 / (1 + A.eps (A.base k) * C.velocity k q) = 1 - A.eps (A.base k) * C.velocity k q +
      A.eps (A.base k) ^ 2 * (C.velocity k q ^ 2 *
        (1 + A.eps (A.base k) * C.velocity k q)⁻¹) := by
    field_simp
    ring
  rw [h2] at h1
  apply mul_left_cancel₀ he
  unfold motion lag
  linear_combination h1

/-- The flux of the graph. -/
@[expose] def flux (g : SeedTaperGraph C) (a : Plane) (k : K) (q : Lift) : ℝ :=
  g.motion k q * C.transport a k q

variable (g)

private theorem transport_reg (a : Plane) : SeedTaperReg A.toSeedTaperWindow (C.transport a) :=
  (C.transport_good a).reg

private theorem lap_rise (g : SeedTaperGraph C) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    1 / 2 * ∑ a, A.rot a (C.transport a) k q = -4 * C.fullCharge k q := g.curvature_eq k q hq

private theorem mean_half_sum {F : Plane → K → Lift → ℝ}
    (hF : ∀ a, SeedTaperReg A.toSeedTaperWindow (F a)) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperMean (fun k q ↦ 1 / 2 * ∑ a, F a k q) k q =
      1 / 2 * ∑ a, seedTaperMean (F a) k q := by
  rw [seedTaperMean_const_mul (fun _ ↦ 1 / 2) (fun k q ↦ ∑ a, F a k q),
    seedTaperMean_sum _ (fun a _ ↦ hF a) hq]

/-- The mean of the charge with its correction. -/
private theorem mean_fullCharge {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperMean C.fullCharge k q = -(1 / 4) * (A.eps (A.base k) ^ 2 *
      (1 / 2 * ∑ a, A.slowRot a (A.slowRot a (seedTaperMean g.rise)) k q)) := by
  have hm : SeedTaperReg A.toSeedTaperWindow (seedTaperMean g.rise) := g.rise_good.reg.mean
  have hsr (a : Plane) : SeedTaperReg A.toSeedTaperWindow (A.slowRot a (seedTaperMean g.rise)) :=
    (SeedTaperAtlas.slowRot_class g.rise_good.mean.1 a).reg
  have h1 : seedTaperMean C.fullCharge k q =
      seedTaperMean (fun k q ↦ -(1 / 4) * (1 / 2 * ∑ a, A.rot a (C.transport a) k q)) k q :=
    seedTaperMean_congr (W := A.toSeedTaperWindow) (fun k q hq ↦ by
      rw [g.lap_rise hq]
      ring) hq
  have h2 (a : Plane) : seedTaperMean (A.rot a (C.transport a)) k q = A.eps (A.base k) *
      (A.eps (A.base k) * A.slowRot a (A.slowRot a (seedTaperMean g.rise)) k q) := by
    rw [SeedTaperAtlas.mean_rot (transport_reg a) a hq]
    refine congrArg (A.eps (A.base k) * ·) ?_
    rw [← SeedTaperAtlas.slowRot_const_mul (fun k ↦ A.eps (A.base k)) (hsr a) a hq]
    refine SeedTaperAtlas.slowRot_congr (fun k q hq ↦ ?_) a hq
    rw [← SeedTaperAtlas.mean_rot g.rise_good.reg a hq]
    exact seedTaperMean_congr (W := A.toSeedTaperWindow) (fun k q hq ↦ g.transport_eq a k q hq) hq
  rw [h1, seedTaperMean_const_mul (fun _ ↦ -(1 / 4)) (fun k q ↦ 1 / 2 *
    ∑ a, A.rot a (C.transport a) k q), mean_half_sum (fun a ↦ ((C.transport_good a).rot a).reg) hq]
  simp only [h2, ← Finset.mul_sum]
  ring

/-- The mean product of the motion and of the charge. -/
private theorem mean_motion_charge {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperMean (fun k q ↦ g.motion k q * C.fullCharge k q) k q =
      -(1 / 4) * (A.eps (A.base k) * (1 / 2 * ∑ a, A.slowRot a (seedTaperMean (g.flux a)) k q)) := by
  have hD : A.Good g.motion := motion_good
  have h1 : seedTaperMean (fun k q ↦ g.motion k q * C.fullCharge k q) k q =
      seedTaperMean (fun k q ↦ -(1 / 4) * (1 / 2 *
        ∑ a, g.motion k q * A.rot a (C.transport a) k q)) k q :=
    seedTaperMean_congr (W := A.toSeedTaperWindow) (fun k q hq ↦ by
      rw [← Finset.mul_sum]
      linear_combination 1 / 4 * g.motion k q * g.lap_rise hq) hq
  have h2 (a : Plane) : seedTaperMean (fun k q ↦ g.motion k q * A.rot a (C.transport a) k q) k q =
      A.eps (A.base k) * A.slowRot a (seedTaperMean (g.flux a)) k q := by
    have h3 := SeedTaperAtlas.mean_mul_rot hD.reg (transport_reg a) a (hD.rot a).reg
      ((C.transport_good a).rot a).reg hq
    have h4 : seedTaperMean (fun k q ↦ A.rot a g.motion k q * C.transport a k q) k q = 0 := by
      have h5 := seedTaperMean_dir_fast (W := A.toSeedTaperWindow)
        ((C.transport_good a).mul (C.transport_good a)).reg
          (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ)) hq
      have h6 : seedTaperMean (seedTaperDir (0, (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ)))
          fun k q ↦ C.transport a k q * C.transport a k q) k q =
            seedTaperMean (fun k q ↦ 2 * (A.rot a g.motion k q * C.transport a k q)) k q :=
        seedTaperMean_congr (W := A.toSeedTaperWindow) (fun k q hq ↦ by
          rw [seedTaperDir_mul (transport_reg a) (transport_reg a) _ hq]
          have h7 : seedTaperDir (0, (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ)))
              (C.transport a) k q = A.rot a g.motion k q := by
            rw [seedTaperDir_congr (fun k q hq ↦ g.transport_eq a k q hq) _ k hq]
            exact SeedTaperAtlas.dir_fast_rot g.rise_good.reg _ a hq
          rw [h7]
          ring) hq
      rw [h6, seedTaperMean_const_mul (fun _ ↦ 2)
        (fun k q ↦ A.rot a g.motion k q * C.transport a k q)] at h5
      linarith only [h5]
    rw [h4, sub_zero] at h3
    exact h3
  rw [h1, seedTaperMean_const_mul (fun _ ↦ -(1 / 4)) (fun k q ↦ 1 / 2 *
    ∑ a, g.motion k q * A.rot a (C.transport a) k q),
    mean_half_sum (fun a ↦ (hD.mul ((C.transport_good a).rot a)).reg) hq]
  simp only [h2, ← Finset.mul_sum]
  ring

/-- The mean of the pairing of the graph with the velocity. -/
private theorem mean_pairing (g : SeedTaperGraph C) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperMean (fun k q ↦ 1 / 2 * ∑ a, C.transport a k q * A.rot a C.velocity k q) k q =
      A.eps (A.base k) * (1 / 2 * ∑ a, A.slowRot a
        (seedTaperMean fun k q ↦ C.transport a k q * C.velocity k q) k q) +
          4 * seedTaperMean (fun k q ↦ C.velocity k q * C.fullCharge k q) k q := by
  have hv := C.velocity_good
  have h1 (a : Plane) := SeedTaperAtlas.mean_mul_rot (transport_reg (C := C) a) hv.reg a
    ((C.transport_good a).rot a).reg (hv.rot a).reg hq
  have h2 : seedTaperMean (fun k q ↦ 1 / 2 * ∑ a, A.rot a (C.transport a) k q *
      C.velocity k q) k q = seedTaperMean (fun k q ↦ -4 * (C.velocity k q * C.fullCharge k q)) k q :=
    seedTaperMean_congr (W := A.toSeedTaperWindow) (fun k q hq ↦ by
      rw [← Finset.sum_mul]
      linear_combination C.velocity k q * g.lap_rise hq) hq
  rw [mean_half_sum (fun a ↦ (((C.transport_good a).rot a).mul hv).reg) hq,
    seedTaperMean_const_mul (fun _ ↦ -4) (fun k q ↦ C.velocity k q * C.fullCharge k q)] at h2
  rw [mean_half_sum (fun a ↦ ((C.transport_good a).mul (hv.rot a)).reg) hq]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination -h2

/-- (3.20) with the errors in the class: the angular mean of the model residual of the inward
potential on the graphs. The hypotheses are the regularity of the trace of the potential on the
graphs and the lower bound of the velocity. -/
theorem exists_mean_model (ht : SeedTaperReg A.toSeedTaperWindow g.inwardTrace)
    (hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q) :
    ∃ E, SeedTaperClass A.toSeedTaperWindow E ∧ ∀ (L : ι → ℝ) k, ∀ q ∈ A.dom k,
      seedTaperMean (fun k q ↦ A.model L g.inward k (g.map k q)) k q =
        1 / 2 * (1 / 2 * ∑ a, A.slowRot a (A.slowRot a (seedTaperMean g.inwardTrace)) k q) +
          2 * L (A.base k) + A.eps (A.base k) ^ 2 * (C.gap k q -
            1 / 4 * (1 / 2 * ∑ a, A.slowRot a (seedTaperMean (g.flux a)) k q) +
            seedTaperMean (fun k q ↦ g.lag k q * C.fullCharge k q) k q -
            1 / 4 * (1 / 2 * ∑ a, A.slowRot a (A.slowRot a (seedTaperMean g.rise)) k q)) +
          A.eps (A.base k) ^ 3 * E k q := by
  have hc := SeedTaperAtlas.Good.const A
  have he := SeedTaperAtlas.Good.eps A
  have hv := C.velocity_good
  have hκ : A.Good C.fullCharge := fullCharge_good
  have hD : A.Good g.motion := motion_good
  have hl : A.Good g.lag := lag_good hV
  -- The error of the product of the tilt and of the slope.
  let e₂ : K → Lift → ℝ := fun k q ↦ C.tilt k q - C.tilt k q * C.charge k q -
    (C.gap k q + A.eps (A.base k) * C.tilt k q) * C.slope k q
  have he₂ : A.Good e₂ := (C.tilt_good.sub (C.tilt_good.mul C.charge_good)).sub
    ((gap_good.add (he.mul C.tilt_good)).mul C.slope_good)
  have hTl (a : Plane) : A.Good fun k q ↦ C.transport a k q * g.lag k q :=
    (C.transport_good a).mul hl
  let E : K → Lift → ℝ := fun k q ↦ seedTaperMean e₂ k q + 1 / 2 * (1 / 2 * ∑ a,
    A.slowRot a (seedTaperMean fun k q ↦ C.transport a k q * g.lag k q) k q)
  refine ⟨E, he₂.mean.1.add ((hc (1 / 2)).1.mul ((hc (1 / 2)).1.mul (SeedTaperClass.sum _
    fun a _ ↦ SeedTaperAtlas.slowRot_class (hTl a).mean.1 a))), fun L k q hq ↦ ?_⟩
  have hreg (a : Plane) : SeedTaperReg A.toSeedTaperWindow (A.rot a (A.rot a g.inwardTrace)) := by
    have hcst (c : K → ℝ) : SeedTaperReg A.toSeedTaperWindow fun k _ ↦ c k :=
      ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
    have key {F : K → Lift → ℝ} (hF : SeedTaperReg A.toSeedTaperWindow F) :
        SeedTaperReg A.toSeedTaperWindow (A.rot a F) := by
      have hf := A.frame_class a
      exact (((hcst fun k ↦ A.eps (A.base k)).mul ((hf.1.reg.mul (hF.dir _)).add
        (hf.2.reg.mul (hF.dir _)))).add ((hcst fun _ ↦ A.shear).mul
          ((hf.1.reg.mul (hF.dir _)).add (hf.2.reg.mul (hF.dir _))))).congr fun k q _ ↦
            A.rot_eq a F k q
    exact key (key ht)
  -- The pointwise formula as a sum of regular functions.
  let c₁ : K → ℝ := fun k ↦ 1 / (2 * A.eps (A.base k) ^ 2)
  have hcst (c : K → ℝ) : SeedTaperReg A.toSeedTaperWindow fun k _ ↦ c k :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have hS₁ : SeedTaperReg A.toSeedTaperWindow fun k q ↦ 1 / 2 *
      ∑ a, A.rot a (A.rot a g.inwardTrace) k q :=
    (hcst fun _ ↦ 1 / 2).mul ⟨fun k ↦ ContDiffOn.sum fun a _ ↦ (hreg a).smooth k,
      fun k z hz t s ↦ Finset.sum_congr rfl fun a _ ↦ (hreg a).per₁ k z hz t s,
      fun k z hz t s ↦ Finset.sum_congr rfl fun a _ ↦ (hreg a).per₂ k z hz t s⟩
  have hP : A.Good fun k q ↦ 1 / 2 * ∑ a, C.transport a k q * A.rot a C.velocity k q :=
    (hc (1 / 2)).mul (SeedTaperAtlas.Good.sum _ fun a _ ↦ (C.transport_good a).mul (hv.rot a))
  have hform (k : K) (q : Lift) (hq : q ∈ A.dom k) :
      A.model L g.inward k (g.map k q) =
        ((((seedTaperDir (seedTaperTimeDir A.time) C.velocity k q +
          A.eps (A.base k) ^ 2 * C.gap k q) +
          -A.eps (A.base k) ^ 2 * (C.gap k q * C.charge k q)) +
          A.eps (A.base k) ^ 3 * e₂ k q) +
          c₁ k * (1 / 2 * ∑ a, A.rot a (A.rot a g.inwardTrace) k q)) +
          ((C.fullCharge k q + A.eps (A.base k) * (C.velocity k q * C.fullCharge k q)) +
            (-(1 / 2 * A.eps (A.base k)) * (1 / 2 * ∑ a, C.transport a k q *
              A.rot a C.velocity k q) + 2 * L (A.base k))) := by
    rw [g.model_inward_eq ht L hq]
    simp only [e₂, c₁, SeedTaperCoeff.fullCharge]
    ring
  have r₁ := (hv.dirT).reg
  have r₂ : SeedTaperReg A.toSeedTaperWindow fun k q ↦ A.eps (A.base k) ^ 2 * C.gap k q :=
    (hcst fun k ↦ A.eps (A.base k) ^ 2).mul C.gap_prop.cls.reg
  have r₃ : SeedTaperReg A.toSeedTaperWindow fun k q ↦ -A.eps (A.base k) ^ 2 *
      (C.gap k q * C.charge k q) :=
    (hcst fun k ↦ -A.eps (A.base k) ^ 2).mul (C.gap_prop.cls.reg.mul C.charge_good.reg)
  have r₄ : SeedTaperReg A.toSeedTaperWindow fun k q ↦ A.eps (A.base k) ^ 3 * e₂ k q :=
    (hcst fun k ↦ A.eps (A.base k) ^ 3).mul he₂.reg
  have r₅ : SeedTaperReg A.toSeedTaperWindow fun k q ↦ c₁ k * (1 / 2 *
      ∑ a, A.rot a (A.rot a g.inwardTrace) k q) := (hcst c₁).mul hS₁
  have r₆ : SeedTaperReg A.toSeedTaperWindow fun k q ↦ A.eps (A.base k) *
      (C.velocity k q * C.fullCharge k q) :=
    (hcst fun k ↦ A.eps (A.base k)).mul (hv.mul hκ).reg
  have r₇ : SeedTaperReg A.toSeedTaperWindow fun k q ↦ -(1 / 2 * A.eps (A.base k)) * (1 / 2 *
      ∑ a, C.transport a k q * A.rot a C.velocity k q) :=
    (hcst fun k ↦ -(1 / 2 * A.eps (A.base k))).mul hP.reg
  have r₈ := hcst fun k ↦ 2 * L (A.base k)
  have hslow : SeedTaperSlow A.toSeedTaperWindow C.gap := fun k z hz α β ↦
    C.gap_prop.indep k (z, α) ⟨hz, mem_univ _⟩ (z, β) ⟨hz, mem_univ _⟩ rfl
  have m₁ : seedTaperMean (seedTaperDir (seedTaperTimeDir A.time) C.velocity) k q = 0 :=
    seedTaperMean_dir_fast hv.reg _ hq
  have m₂ : seedTaperMean C.gap k q = C.gap k q := by
    have h1 := seedTaperMean_slow_mul hslow (fun _ _ ↦ 1) hq
    simp only [mul_one] at h1
    refine h1.trans ?_
    change C.gap k q * angularMean (fun _ ↦ (1 : ℝ)) = _
    rw [angularMean_const, mul_one]
  have m₃ : seedTaperMean (fun k q ↦ C.gap k q * C.charge k q) k q = 0 := by
    rw [seedTaperMean_slow_mul hslow _ hq, C.charge_mean k q hq, mul_zero]
  have m₅ : seedTaperMean (fun k q ↦ 1 / 2 * ∑ a, A.rot a (A.rot a g.inwardTrace) k q) k q =
      A.eps (A.base k) ^ 2 * (1 / 2 * ∑ a, A.slowRot a
        (A.slowRot a (seedTaperMean g.inwardTrace)) k q) := by
    have h1 (a : Plane) : seedTaperMean (A.rot a (A.rot a g.inwardTrace)) k q =
        A.eps (A.base k) * (A.eps (A.base k) * A.slowRot a
          (A.slowRot a (seedTaperMean g.inwardTrace)) k q) := by
      have hf := A.frame_class a
      have hr : SeedTaperReg A.toSeedTaperWindow (A.rot a g.inwardTrace) :=
        (((hcst fun k ↦ A.eps (A.base k)).mul ((hf.1.reg.mul (ht.dir _)).add
          (hf.2.reg.mul (ht.dir _)))).add ((hcst fun _ ↦ A.shear).mul
            ((hf.1.reg.mul (ht.dir _)).add (hf.2.reg.mul (ht.dir _))))).congr fun k q _ ↦
              A.rot_eq a g.inwardTrace k q
      have hs : SeedTaperReg A.toSeedTaperWindow (A.slowRot a (seedTaperMean g.inwardTrace)) :=
        (hf.1.reg.mul (ht.mean.dir _)).add (hf.2.reg.mul (ht.mean.dir _))
      rw [SeedTaperAtlas.mean_rot hr a hq]
      refine congrArg (A.eps (A.base k) * ·) ?_
      rw [← SeedTaperAtlas.slowRot_const_mul (fun k ↦ A.eps (A.base k)) hs a hq]
      exact SeedTaperAtlas.slowRot_congr (fun k q hq ↦ SeedTaperAtlas.mean_rot ht a hq) a hq
    rw [mean_half_sum hreg hq]
    simp only [h1, ← Finset.mul_sum]
    ring
  -- The product of the velocity and of the charge.
  have m₆ : seedTaperMean (fun k q ↦ C.velocity k q * C.fullCharge k q) k q =
      seedTaperMean (fun k q ↦ g.motion k q * C.fullCharge k q) k q - A.eps (A.base k) *
        seedTaperMean (fun k q ↦ g.lag k q * C.fullCharge k q) k q := by
    have h1 : seedTaperMean (fun k q ↦ C.velocity k q * C.fullCharge k q) k q =
        seedTaperMean (fun k q ↦ g.motion k q * C.fullCharge k q - A.eps (A.base k) *
          (g.lag k q * C.fullCharge k q)) k q :=
      seedTaperMean_congr (W := A.toSeedTaperWindow) (fun k q hq ↦ by
        rw [velocity_eq_motion hV hq]
        ring) hq
    rw [h1, seedTaperMean_sub (hD.mul hκ).reg ((hcst fun k ↦ A.eps (A.base k)).mul
      (hl.mul hκ).reg) hq, seedTaperMean_const_mul (fun k ↦ A.eps (A.base k))
        (fun k q ↦ g.lag k q * C.fullCharge k q)]
  -- The flux with the velocity.
  have m₇ (a : Plane) : A.slowRot a (seedTaperMean fun k q ↦ C.transport a k q *
      C.velocity k q) k q = A.slowRot a (seedTaperMean (g.flux a)) k q - A.eps (A.base k) *
        A.slowRot a (seedTaperMean fun k q ↦ C.transport a k q * g.lag k q) k q := by
    have hfl : A.Good (g.flux a) := hD.mul (C.transport_good a)
    rw [← SeedTaperAtlas.slowRot_const_mul (fun k ↦ A.eps (A.base k)) (hTl a).mean.reg a hq,
      ← SeedTaperAtlas.slowRot_sub hfl.mean.reg
        ((hcst fun k ↦ A.eps (A.base k)).mul (hTl a).mean.reg) a hq]
    refine SeedTaperAtlas.slowRot_congr (fun k q hq ↦ ?_) a hq
    rw [← seedTaperMean_const_mul (fun k ↦ A.eps (A.base k))
      (fun k q ↦ C.transport a k q * g.lag k q), ← seedTaperMean_sub hfl.reg
        ((hcst fun k ↦ A.eps (A.base k)).mul (hTl a).reg) hq]
    exact seedTaperMean_congr (W := A.toSeedTaperWindow) (fun k q hq ↦ by
      rw [velocity_eq_motion hV hq]
      unfold flux
      ring) hq
  have m₈ := mean_pairing g hq
  simp only [m₇, Finset.sum_sub_distrib, ← Finset.mul_sum] at m₈
  have m₉ := mean_fullCharge g hq
  have m₁₀ := mean_motion_charge g hq
  have m₁₁ : seedTaperMean (fun (k : K) (_ : Lift) ↦ 2 * L (A.base k)) k q = 2 * L (A.base k) :=
    angularMean_const _
  rw [seedTaperMean_congr (W := A.toSeedTaperWindow) hform hq,
    seedTaperMean_add ((((r₁.add r₂).add r₃).add r₄).add r₅) ((hκ.reg.add r₆).add (r₇.add r₈)) hq,
    seedTaperMean_add (((r₁.add r₂).add r₃).add r₄) r₅ hq,
    seedTaperMean_add ((r₁.add r₂).add r₃) r₄ hq, seedTaperMean_add (r₁.add r₂) r₃ hq,
    seedTaperMean_add r₁ r₂ hq, seedTaperMean_add (hκ.reg.add r₆) (r₇.add r₈) hq,
    seedTaperMean_add hκ.reg r₆ hq, seedTaperMean_add r₇ r₈ hq,
    seedTaperMean_const_mul (fun k ↦ A.eps (A.base k) ^ 2) C.gap,
    seedTaperMean_const_mul (fun k ↦ -A.eps (A.base k) ^ 2) (fun k q ↦ C.gap k q * C.charge k q),
    seedTaperMean_const_mul (fun k ↦ A.eps (A.base k) ^ 3) e₂,
    seedTaperMean_const_mul c₁ (fun k q ↦ 1 / 2 * ∑ a, A.rot a (A.rot a g.inwardTrace) k q),
    seedTaperMean_const_mul (fun k ↦ A.eps (A.base k)) (fun k q ↦ C.velocity k q * C.fullCharge k q),
    seedTaperMean_const_mul (fun k ↦ -(1 / 2 * A.eps (A.base k))) (fun k q ↦ 1 / 2 *
      ∑ a, C.transport a k q * A.rot a C.velocity k q),
    m₁, m₂, m₃, m₅, m₈, m₆, m₉, m₁₀, m₁₁]
  have he0 := (A.eps_pos (A.base k)).ne'
  have h1 : c₁ k * (A.eps (A.base k) ^ 2 * (1 / 2 * ∑ a, A.slowRot a
      (A.slowRot a (seedTaperMean g.inwardTrace)) k q)) = 1 / 2 * (1 / 2 * ∑ a, A.slowRot a
        (A.slowRot a (seedTaperMean g.inwardTrace)) k q) := by
    simp only [c₁]
    field_simp
  rw [h1]
  simp only [E]
  ring

end SeedTaperGraph

end NLW
