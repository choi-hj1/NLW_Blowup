module

public import NLW.Acoustic.SeedTaperEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The moving graph

Section 4.1, (4.8): the graphs `B = 1 + ε² (-r + Q^out(ε² r) + c₀) + ε³ B₁` on the logarithmic
interval, their smallness for small `ε`, and their derivatives.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperTraces

variable {ι K : Type*} {S : SeedTaperAtlas ι K} (T : SeedTaperTraces S)

/-- The outgoing coordinate `(κ - 1)/ε = -ε r` of the graph with parameter `r`. -/
@[expose] def outArg (S : SeedTaperAtlas ι K) {ε₀ : ℝ} (k : {k // S.eps (S.base k) ≤ ε₀})
    (q : Lift) : ℝ := -(S.eps (S.base k.1) * q.1.1)

/-- The function `(B - 1)/ε²` of the moving graphs ((4.8)). -/
@[expose] def rise (ε₀ : ℝ) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) : ℝ :=
  -q.1.1 + S.evalAt T.outgoing (outArg S) k q + T.shift +
    S.eps (S.base k.1) * S.traceAt ε₀ T.correction k q

/-- The scaled null coordinate `(B - 1)/ε` of the moving graphs. -/
@[expose] def inArg (ε₀ : ℝ) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) : ℝ :=
  S.eps (S.base k.1) * T.rise ε₀ k q

/-- The smallness of the interval (Section 4.2): the arguments of the profiles stay in `[-1, 1]`,
and `1 + ε speed` and `1 + ε velocity` are at least `1/2`. -/
structure Small (M hi ε₀ : ℝ) (hM : 0 < M) (hhi : 0 < hi) (hε₀ : ε₀ < 1) : Prop where
  outArg_le : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, |outArg S k q| ≤ 1
  inArg_le : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, |T.inArg ε₀ k q| ≤ 1
  speed_le : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, 1 / 2 ≤ 1 + S.eps (S.base k.1) *
    S.evalAt (seedTaperDir ((1, 0), 0) T.outgoing) (outArg S) k q
  velocity_le : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, 1 / 2 ≤ 1 + S.eps (S.base k.1) *
    S.evalAt T.wave (T.inArg ε₀) k q

private theorem unit_mem (T : SeedTaperTraces S) {x : ℝ} (hx : |x| ≤ 1) (k : K) :
    x ∈ Ioo (S.lo k) S.hi := by
  rw [T.lo_eq, T.hi_eq]
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- For every interval the moving graph satisfies the smallness conditions for
all small `ε`. -/
theorem exists_small (M hi : ℝ) (hM : 0 < M) (hhi : 0 < hi) :
    ∃ (ε₀ : ℝ) (hε₀ : ε₀ < 1), 0 < ε₀ ∧ T.Small M hi ε₀ hM hhi hε₀ := by
  obtain ⟨X, hX, hb⟩ := T.exists_profile_bound
  obtain ⟨ε₀, hpos, hlt, hsm⟩ := exists_seedTaper_eps_mul_log_le M (1 + hi + 2 * X + |T.shift|)
  have key {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
      (hq : q ∈ (S.layer M hi ε₀ hM hhi hlt).dom k) {y : ℝ}
      (hy : |y| ≤ |q.1.1| + 2 * X + |T.shift|) : |S.eps (S.base k.1) * y| ≤ 1 / 2 := by
    have he := S.eps_pos (S.base k.1)
    have h1 : -M * Real.log (S.eps (S.base k.1))⁻¹ - 1 < q.1.1 := hq.1.1.1
    have h2 : q.1.1 < hi := hq.1.1.2
    have hlog : 0 ≤ Real.log (S.eps (S.base k.1))⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ he).2 (S.eps_le_one _))
    have h3 : |q.1.1| ≤ M * Real.log (S.eps (S.base k.1))⁻¹ + 1 + hi := by
      have h4 := mul_nonneg hM.le hlog
      refine abs_le.mpr ⟨by linarith only [h1, hhi], by linarith only [h2, h4]⟩
    rw [abs_mul, abs_of_pos he]
    refine le_trans (mul_le_mul_of_nonneg_left (hy.trans ?_) he.le) (hsm _ he k.2)
    linarith only [h3]
  have hS := abs_nonneg T.shift
  have hout {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
      (hq : q ∈ (S.layer M hi ε₀ hM hhi hlt).dom k) : |outArg S k q| ≤ 1 / 2 := by
    rw [outArg, abs_neg]
    exact key hq (by linarith only [hX, hS])
  have hhalf {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| ≤ 1 := hx.trans (by norm_num)
  have hmem {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
      (hq : q ∈ (S.layer M hi ε₀ hM hhi hlt).dom k) {x : ℝ} (hx : |x| ≤ 1 / 2) :
      (((x, q.1.2), q.2) : Lift) ∈ S.dom k.1 :=
    ⟨⟨T.unit_mem (hhalf hx) k.1, hq.1.2⟩, mem_univ _⟩
  have hin {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
      (hq : q ∈ (S.layer M hi ε₀ hM hhi hlt).dom k) : |T.inArg ε₀ k q| ≤ 1 / 2 := by
    refine key hq ?_
    have h1 := (hb k.1 _ (hmem hq (hout hq))).1
    have h2 := (hb k.1 _ (hmem hq (x := 0) (by rw [abs_zero]; norm_num))).2.1
    have he := S.eps_pos (S.base k.1)
    have h3 : |S.eps (S.base k.1) * S.traceAt ε₀ T.correction k q| ≤ X := by
      rw [abs_mul, abs_of_pos he]
      exact (mul_le_of_le_one_left (abs_nonneg _) (S.eps_le_one _)).trans h2
    have h4 := abs_add_le (-q.1.1 + S.evalAt T.outgoing (outArg S) k q + T.shift)
      (S.eps (S.base k.1) * S.traceAt ε₀ T.correction k q)
    have h5 := abs_add_le (-q.1.1 + S.evalAt T.outgoing (outArg S) k q) T.shift
    have h6 := abs_add_le (-q.1.1) (S.evalAt T.outgoing (outArg S) k q)
    rw [abs_neg] at h6
    change |S.evalAt T.outgoing (outArg S) k q| ≤ X at h1
    unfold rise
    linarith only [h1, h3, h4, h5, h6]
  have hX' {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
      (hq : q ∈ (S.layer M hi ε₀ hM hhi hlt).dom k) {y : ℝ} (hy : |y| ≤ X) :
      1 / 2 ≤ 1 + S.eps (S.base k.1) * y := by
    have h1 := (abs_le.mp (key hq (y := y) (by
      linarith only [hy, hX, hS, abs_nonneg q.1.1]))).1
    linarith only [h1]
  exact ⟨ε₀, hlt, hpos, fun k q hq ↦ hhalf (hout hq), fun k q hq ↦ hhalf (hin hq),
    fun k q hq ↦ hX' hq (hb k.1 _ (hmem hq (hout hq))).2.2.2,
    fun k q hq ↦ hX' hq (hb k.1 _ (hmem hq (hin hq))).2.2.1⟩

variable {T} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

/-- The atlas of the logarithmic interval. -/
local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀

theorem outArg_good : (𝔸).Good (outArg S) :=
  ((SeedTaperAtlas.Good.eps (𝔸)).mul (𝔸).good_radius).neg

section Small

variable (h : T.Small M hi ε₀ hM hhi hε₀)
include h

theorem Small.outArg_mem (k) (q : Lift) (hq : q ∈ (𝔸).dom k) :
    outArg S k q ∈ Ioo (S.lo k.1) S.hi := T.unit_mem (h.outArg_le k q hq) k.1

theorem Small.inArg_mem (k) (q : Lift) (hq : q ∈ (𝔸).dom k) :
    T.inArg ε₀ k q ∈ Ioo (S.lo k.1) S.hi := T.unit_mem (h.inArg_le k q hq) k.1

theorem Small.out_good {F : K → Lift → ℝ} (hF : S.Good F) :
    (𝔸).Good (S.evalAt F (outArg S)) := hF.evalAt T.lo_eq outArg_good h.outArg_mem

theorem Small.rise_good : (𝔸).Good (T.rise ε₀) :=
  ((((𝔸).good_radius.neg.add (h.out_good T.outgoing_good)).add
    (SeedTaperAtlas.Good.const _ T.shift)).add
      ((SeedTaperAtlas.Good.eps (𝔸)).mul (T.correction_good.traceAt T.lo_eq)))

theorem Small.inArg_good : (𝔸).Good (T.inArg ε₀) :=
  (SeedTaperAtlas.Good.eps (𝔸)).mul h.rise_good

theorem Small.in_good {F : K → Lift → ℝ} (hF : S.Good F) :
    (𝔸).Good (S.evalAt F (T.inArg ε₀)) := hF.evalAt T.lo_eq h.inArg_good h.inArg_mem

/-- The derivatives of the graphs at a fixed radius. -/
theorem Small.dir_rise {d : Lift} {k} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    seedTaperDir d (T.rise ε₀) k q = -d.1.1 +
      seedTaperDir d (S.evalAt T.outgoing (outArg S)) k q +
        S.eps (S.base k.1) * seedTaperDir d (S.traceAt ε₀ T.correction) k q := by
  have hr := (𝔸).good_radius
  have ho := h.out_good T.outgoing_good
  have hc := T.correction_good.traceAt (hM := hM) (hhi := hhi) (hε₀ := hε₀) T.lo_eq
  have h1 := seedTaperDir_add ((hr.neg.add ho).add (SeedTaperAtlas.Good.const _ T.shift)).reg
    ((SeedTaperAtlas.Good.eps (𝔸)).mul hc).reg d hq
  have h2 := seedTaperDir_add (hr.neg.add ho).reg (SeedTaperAtlas.Good.const _ T.shift).reg d hq
  have h3 := seedTaperDir_add hr.neg.reg ho.reg d hq
  have h4 := seedTaperDir_const_mul hc.reg (fun k ↦ (𝔸).eps ((𝔸).base k)) d hq
  have h5 : seedTaperDir d (fun (_ : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) ↦ -q.1.1) k q =
      -d.1.1 := by
    let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
    exact DFunLike.congr_fun (ℓ.hasFDerivAt (x := q)).neg.fderiv d
  have h6 := seedTaperDir_const (fun _ : {k // S.eps (S.base k) ≤ ε₀} ↦ T.shift) d k q
  refine h1.trans ?_
  rw [h2, h3, h4, h5, h6, add_zero]
  rfl

theorem Small.dir_null_rise {k} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    seedTaperDir seedTaperNull (T.rise ε₀) k q = -(1 + S.eps (S.base k.1) *
      S.evalAt (seedTaperDir ((1, 0), 0) T.outgoing) (outArg S) k q) := by
  rw [h.dir_rise hq, SeedTaperAtlas.dir_null_traceAt T.lo_eq T.correction_good hq,
    SeedTaperAtlas.dir_evalAt T.outgoing_good.reg outArg_good.reg h.outArg_mem _ hq]
  have h1 : seedTaperDir seedTaperNull (outArg S) k q = -S.eps (S.base k.1) := by
    have h2 := seedTaperDir_const_mul (W := (𝔸).toSeedTaperWindow) (𝔸).good_radius.reg
      (fun k ↦ -(𝔸).eps ((𝔸).base k)) seedTaperNull hq
    have h3 : outArg S (ε₀ := ε₀) = fun k q ↦ -(𝔸).eps ((𝔸).base k) * q.1.1 := by
      funext k q
      exact (neg_mul _ _).symm
    have h4 : seedTaperDir seedTaperNull
        (fun (_ : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) ↦ q.1.1) k q = 1 := by
      let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
      exact DFunLike.congr_fun (ℓ.hasFDerivAt (x := q)).fderiv seedTaperNull
    rw [h3, h2, h4, mul_one]
    rfl
  have h5 : S.evalAt (seedTaperDir (seedTaperTangent seedTaperNull) T.outgoing) (outArg S) k q =
      0 := by
    have h6 : seedTaperTangent seedTaperNull = 0 := rfl
    change fderiv ℝ (T.outgoing k.1) _ (seedTaperTangent seedTaperNull) = 0
    rw [h6, map_zero]
  rw [h1, h5]
  change -(1 : ℝ) + _ + _ = _
  ring

/-- A scaled rotation of the graphs. -/
theorem Small.rot_rise (a : Plane) {k} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    (𝔸).rot a (T.rise ε₀) k q = S.evalAt (S.rot a T.outgoing) (outArg S) k q +
      S.eps (S.base k.1) * S.traceAt ε₀ (S.rot a T.correction) k q := by
  have h1 := h.dir_rise (d := (𝔸).rotDir a k q) hq
  have h2 : (𝔸).rot a (outArg S) k q = 0 := by
    have h3 := seedTaperDir_const_mul (W := (𝔸).toSeedTaperWindow) (𝔸).good_radius.reg
      (fun k ↦ -(𝔸).eps ((𝔸).base k)) ((𝔸).rotDir a k q) hq
    have h4 : outArg S (ε₀ := ε₀) = fun k q ↦ -(𝔸).eps ((𝔸).base k) * q.1.1 := by
      funext k q
      exact (neg_mul _ _).symm
    have h5 : seedTaperDir ((𝔸).rotDir a k q)
        (fun (_ : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) ↦ q.1.1) k q = 0 := by
      let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
      exact DFunLike.congr_fun (ℓ.hasFDerivAt (x := q)).fderiv ((𝔸).rotDir a k q)
    rw [SeedTaperAtlas.rot_apply, h4]
    refine h3.trans ?_
    rw [h5, mul_zero]
  have h6 := SeedTaperAtlas.rot_evalAt T.outgoing_good outArg_good h.outArg_mem hq a h2
  have h7 := SeedTaperAtlas.rot_traceAt (hM := hM) (hhi := hhi) (hε₀ := hε₀) T.lo_eq
    T.correction_good hq a
  refine h1.trans ?_
  change -(0 : ℝ) + (𝔸).rot a (S.evalAt T.outgoing (outArg S)) k q + S.eps (S.base k.1) *
    (𝔸).rot a (S.traceAt ε₀ T.correction) k q = _
  rw [h6, h7, neg_zero, zero_add]

end Small

end SeedTaperTraces

end NLW
