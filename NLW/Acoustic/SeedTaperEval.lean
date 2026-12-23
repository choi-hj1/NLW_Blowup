module

public import NLW.Acoustic.SeedTaperTraces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taylor's formula on the logarithmic interval

Section 4.2: evaluation of a profile near `κ = 1` at a small function of the layer coordinates, its
Taylor formulas at `κ = 1` of first and second order, and the derivatives of the evaluated profile.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperAtlas

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
  {hε₀ : ε₀ < 1} {F G : K → Lift → ℝ} {ξ : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}

variable (S ε₀) in
/-- The trace of a profile at `κ = 1` as a function of the layer coordinates. -/
@[expose] def traceAt (F : K → Lift → ℝ) : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ :=
  S.evalAt F fun _ _ ↦ 0

private theorem zero_mem_interval (hlo : ∀ k, S.lo k = -2) (k : K) :
    (0 : ℝ) ∈ Ioo (S.lo k) S.hi := by
  rw [hlo]
  exact ⟨by norm_num, S.hi_pos⟩

theorem Good.traceAt (hlo : ∀ k, S.lo k = -2) (hF : S.Good F) :
    (S.layer M hi ε₀ hM hhi hε₀).Good (S.traceAt ε₀ F) :=
  hF.evalAt hlo (Good.const _ 0) fun k _ _ ↦ zero_mem_interval hlo k.1

section Eval

variable (hlo : ∀ k, S.lo k = -2) (hF : S.Good F)
  (hξ : (S.layer M hi ε₀ hM hhi hε₀).Good ξ)
  (hξb : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, ξ k q ∈ Ioo (S.lo k.1) S.hi)
  {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift} (hq : q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k)

include hF hξb hq in
/-- Taylor's formula of first order for an evaluated profile. -/
theorem evalAt_eq_add : S.evalAt F ξ k q = S.traceAt ε₀ F k q +
    ξ k q * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) F)) ξ k q :=
  hF.reg.eq_zero_add (q := seedTaperGraphMap (ξ k) q) ⟨⟨hξb k q hq, hq.1.2⟩, mem_univ _⟩

theorem traceAt_avg (F : K → Lift → ℝ) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) :
    S.traceAt ε₀ (seedTaperAvg 0 F) k q = S.traceAt ε₀ F k q := by
  change ∫ t in (0 : ℝ)..1, t ^ 0 * F k.1 ((t * 0, q.1.2), q.2) = F k.1 ((0, q.1.2), q.2)
  simp only [pow_zero, one_mul, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]

include hF hξb hq in
/-- Taylor's formula of second order for an evaluated profile. -/
theorem evalAt_eq_add_add : S.evalAt F ξ k q = S.traceAt ε₀ F k q +
    ξ k q * S.traceAt ε₀ (seedTaperDir ((1, 0), 0) F) k q + ξ k q ^ 2 *
      S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0)
        (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) F)))) ξ k q := by
  rw [evalAt_eq_add hF hξb hq, evalAt_eq_add (hF.dirR.avg 0) hξb hq, traceAt_avg]
  ring

include hF hξ hξb hq in
/-- A derivative of an evaluated profile, for a direction which fixes the
argument. -/
theorem dir_evalAt_of_eq_zero (d : Lift) (hd : seedTaperDir d ξ k q = 0) :
    seedTaperDir d (S.evalAt F ξ) k q = S.evalAt (seedTaperDir (seedTaperTangent d) F) ξ k q := by
  rw [dir_evalAt hF.reg hξ.reg hξb d hq, hd, zero_mul, zero_add]

private theorem rot_eq_dir {ι K : Type*} (A : SeedTaperAtlas ι K) (a : Plane) (G : K → Lift → ℝ)
    (k : K) (q : Lift) : A.rot a G k q = seedTaperDir (A.rotDir a k q) G k q := rfl

private theorem tangent_rotDir {ι K : Type*} (A : SeedTaperAtlas ι K) (a : Plane) (k : K)
    (q : Lift) : seedTaperTangent (A.rotDir a k q) = A.rotDir a k q := rfl

private theorem layer_frame (a : Plane) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) :
    (S.layer M hi ε₀ hM hhi hε₀).frame a k q = S.frame a k.1 q := rfl

private theorem layer_rotDir (a : Plane) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) :
    (S.layer M hi ε₀ hM hhi hε₀).rotDir a k q = S.rotDir a k.1 q := by
  rw [rotDir, rotDir, layer_frame]
  rfl

private theorem evalAt_rot (a : Plane) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) :
    S.evalAt (S.rot a F) ξ k q = S.evalAt (seedTaperDir (S.rotDir a k.1 q) F) ξ k q := by
  rw [evalAt, evalAt, rot_eq_dir, rotDir_graph]

include hF hξ hξb hq in
/-- A scaled rotation of an evaluated profile, if the argument depends on the
radius only. -/
theorem rot_evalAt (a : Plane) (hd : (S.layer M hi ε₀ hM hhi hε₀).rot a ξ k q = 0) :
    (S.layer M hi ε₀ hM hhi hε₀).rot a (S.evalAt F ξ) k q = S.evalAt (S.rot a F) ξ k q := by
  rw [rot_eq_dir] at hd
  rw [rot_eq_dir, dir_evalAt hF.reg hξ.reg hξb _ hq, hd, zero_mul, zero_add, tangent_rotDir,
    layer_rotDir, evalAt_rot]

end Eval

section Trace

variable (hlo : ∀ k, S.lo k = -2) (hF : S.Good F) {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
  (hq : q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k)

include hlo hF hq in
theorem dir_traceAt (d : Lift) : seedTaperDir d (S.traceAt ε₀ F) k q =
    S.traceAt ε₀ (seedTaperDir (seedTaperTangent d) F) k q :=
  dir_evalAt_of_eq_zero hF (Good.const _ 0) (fun k _ _ ↦ zero_mem_interval hlo k.1) hq d
    (seedTaperDir_const (fun _ ↦ 0) d k q)

include hlo hF hq in
theorem dir_null_traceAt : seedTaperDir seedTaperNull (S.traceAt ε₀ F) k q = 0 := by
  rw [dir_traceAt hlo hF hq]
  have h1 : seedTaperTangent seedTaperNull = 0 := rfl
  change fderiv ℝ (F k.1) _ (seedTaperTangent seedTaperNull) = 0
  rw [h1, map_zero]

include hlo hF hq in
theorem rot_traceAt (a : Plane) : (S.layer M hi ε₀ hM hhi hε₀).rot a (S.traceAt ε₀ F) k q =
    S.traceAt ε₀ (S.rot a F) k q :=
  rot_evalAt hF (Good.const _ 0) (fun k _ _ ↦ zero_mem_interval hlo k.1) hq a
    (seedTaperDir_const (fun _ ↦ 0) _ k q)

/-- Functions which are equal on the slices have equal traces. -/
theorem traceAt_congr (h : ∀ k, ∀ q ∈ S.dom k, F k q = G k q) (hlo : ∀ k, S.lo k = -2)
    (hq : q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k) :
    S.traceAt ε₀ F k q = S.traceAt ε₀ G k q :=
  h k.1 _ ⟨⟨zero_mem_interval hlo k.1, hq.1.2⟩, mem_univ _⟩

end Trace

/-- The gap on the logarithmic interval. -/
theorem traceAt_gap {Γ : K → Lift → ℝ} (hlo : ∀ k, S.lo k = -2)
    (h : SeedTaperGap S.toSeedTaperWindow Γ) (hΓ : S.Global Γ) :
    SeedTaperGap (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow (S.traceAt ε₀ Γ) := by
  have hm {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
      (hq : q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k) :
      (((0, q.1.2), q.2) : Lift) ∈ S.dom k.1 :=
    ⟨⟨zero_mem_interval hlo k.1, hq.1.2⟩, mem_univ _⟩
  obtain ⟨c, hc, h1⟩ := h.exists_lower
  obtain ⟨C, hC, h2⟩ := h.exists_upper
  refine ⟨(Good.traceAt hlo ⟨h.cls, hΓ⟩).1, fun k q hq q' hq' he ↦ ?_,
    ⟨c, hc, fun k q hq ↦ h1 k.1 _ (hm hq)⟩, ⟨C, hC, fun k q hq ↦ h2 k.1 _ (hm hq)⟩⟩
  exact h.indep k.1 _ (hm hq) _ (hm hq') he

end SeedTaperAtlas

end NLW
