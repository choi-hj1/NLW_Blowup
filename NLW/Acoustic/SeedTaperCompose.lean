module

public import NLW.Acoustic.SeedTaperSlice
public import NLW.Acoustic.SeedTaperChain
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic interval over a family of slices

Section 4.2. The profiles near `κ = 1` are functions of the scaled coordinate `x = (κ - 1)/ε` on a
fixed interval. On the logarithmic interval of the layer they are evaluated at small functions of
the layer coordinates. For slices with left end `-2` and an argument of the class with values in the
slices, this substitution maps the class of the slices to the class of the layer. It also preserves
functions on the sphere.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperAtlas

variable {ι K : Type*} (S : SeedTaperAtlas ι K)

/-- The atlas of the logarithmic interval from `-M log(1/ε) - 1` to `hi`, for
the parameters with `ε ≤ ε₀`. -/
@[expose] def layer (M hi ε₀ : ℝ) (hM : 0 < M) (hhi : 0 < hi) (hε₀ : ε₀ < 1) :
    SeedTaperAtlas {i // S.eps i ≤ ε₀} {k // S.eps (S.base k) ≤ ε₀} where
  lo k := -M * Real.log (S.eps (S.base k.1))⁻¹ - 1
  hi := hi
  disk k := S.disk k.1
  lo_lt k := by
    have h1 : 0 < Real.log (S.eps (S.base k.1))⁻¹ :=
      Real.log_pos ((one_lt_inv₀ (S.eps_pos _)).2 (k.2.trans_lt hε₀))
    have h2 := mul_pos hM h1
    linarith only [h2]
  hi_pos := hhi
  disk_open k := S.disk_open k.1
  disk_convex k := S.disk_convex k.1
  base k := ⟨S.base k.1, k.2⟩
  center k := S.center k.1
  eps i := S.eps i.1
  radius i := S.radius i.1
  shear := S.shear
  time := S.time
  left i := -M * Real.log (S.eps i.1)⁻¹ - 1
  time_pos := S.time_pos
  eps_pos i := S.eps_pos i.1
  eps_le_one i := S.eps_le_one i.1
  one_le_radius i := S.one_le_radius i.1
  lo_eq _ := rfl
  disk_small k := S.disk_small k.1
  cover i v := by
    obtain ⟨k, hk, h1, h2⟩ := S.cover i.1 v
    refine ⟨⟨k, by rw [hk]; exact i.2⟩, Subtype.ext hk, h1, h2⟩

/-- Evaluation of a family of slices at a function of the layer coordinates. -/
@[expose] def evalAt {ε₀ : ℝ} (F : K → Lift → ℝ)
    (ξ : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) :
    ℝ := F k.1 (seedTaperGraphMap (ξ k) q)

variable {S} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} {F : K → Lift → ℝ}
  {ξ : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}

private theorem graph_mem (hξb : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k,
      ξ k q ∈ Ioo (S.lo k.1) S.hi) {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
    (hq : q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k) :
    seedTaperGraphMap (ξ k) q ∈ S.dom k.1 := ⟨⟨hξb k q hq, hq.1.2⟩, mem_univ _⟩

private theorem evalAt_reg (hF : SeedTaperReg S.toSeedTaperWindow F)
    (hξ : SeedTaperReg (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow ξ)
    (hξb : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, ξ k q ∈ Ioo (S.lo k.1) S.hi) :
    SeedTaperReg (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow (S.evalAt F ξ) := by
  refine ⟨fun k q hq ↦ ?_, fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (seedTaperGraphMap (ξ k)) q := by
      unfold seedTaperGraphMap
      exact ((hξ.contDiffAt hq).prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd
    exact ((hF.contDiffAt (graph_mem hξb hq)).comp q h1).contDiffWithinAt
  · have h1 := hξ.per₁ k z hz t s
    have h2 := (graph_mem (q := (z, (s, t))) hξb ⟨hz, mem_univ _⟩).1
    change F k.1 ((ξ k (z, (s + 2 * Real.pi, t)), z.2), (s + 2 * Real.pi, t)) = _
    rw [show ξ k (z, (s + 2 * Real.pi, t)) = ξ k (z, (s, t)) from h1]
    exact hF.per₁ k.1 _ h2 t s
  · have h1 := hξ.per₂ k z hz s t
    have h2 := (graph_mem (q := (z, (s, t))) hξb ⟨hz, mem_univ _⟩).1
    change F k.1 ((ξ k (z, (s, t + 2 * Real.pi)), z.2), (s, t + 2 * Real.pi)) = _
    rw [show ξ k (z, (s, t + 2 * Real.pi)) = ξ k (z, (s, t)) from h1]
    exact hF.per₂ k.1 _ h2 s t

/-- The chain rule for the evaluation. -/
theorem dir_evalAt (hF : SeedTaperReg S.toSeedTaperWindow F)
    (hξ : SeedTaperReg (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow ξ)
    (hξb : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, ξ k q ∈ Ioo (S.lo k.1) S.hi) (d : Lift)
    {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
    (hq : q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k) :
    seedTaperDir d (S.evalAt F ξ) k q =
      seedTaperDir d ξ k q * S.evalAt (seedTaperDir ((1, 0), 0) F) ξ k q +
        S.evalAt (seedTaperDir (seedTaperTangent d) F) ξ k q :=
  seedTaper_fderiv_comp_graph (hξ.differentiableAt hq) (hF.differentiableAt (graph_mem hξb hq))
    (Filter.EventuallyEq.refl _ _) d

/-- If the slices have left end `-2`, evaluation at a function of the class with
values in the slices maps the class of the slices to the class of the layer. -/
theorem evalAt_class (hlo : ∀ k, S.lo k = -2) (hF : SeedTaperClass S.toSeedTaperWindow F)
    (hξ : SeedTaperClass (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow ξ)
    (hξb : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, ξ k q ∈ Ioo (S.lo k.1) S.hi) :
    SeedTaperClass (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow (S.evalAt F ξ) := by
  have hzero {F : K → Lift → ℝ} (hF : SeedTaperClass S.toSeedTaperWindow F) :
      SeedTaperJets (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow 0 (S.evalAt F ξ) := by
    obtain ⟨C, hC, b, hb⟩ := (hF 0).exists_abs_le
    have hS := S.hi_pos
    refine seedTaperJets_zero_of_abs_le (evalAt_reg hF.reg hξ.reg hξb)
      (C := C * (3 + S.hi) ^ b) (by positivity) 0 fun k q hq ↦ ?_
    have hm := graph_mem hξb hq
    rw [pow_zero, mul_one]
    refine (hb k.1 _ hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (S.one_le_wt hm)) ?_ _) hC)
    have h1 := (hξb k q hq).1
    rw [hlo] at h1
    change 1 + S.hi - ξ k q ≤ 3 + S.hi
    linarith only [h1]
  intro n
  induction n generalizing F with
  | zero => exact hzero hF
  | succ n ih =>
    exact (hzero hF).succ_of_dir fun d ↦ (((hξ.dir d n).mul (ih (hF.dir _))).add
      (ih (hF.dir (seedTaperTangent d)))).congr fun k q hq ↦ dir_evalAt hF.reg hξ.reg hξb d hq

/-- Evaluation preserves functions on the sphere. -/
theorem Global.evalAt (hF : S.Global F) (hξ : (S.layer M hi ε₀ hM hhi hε₀).Global ξ)
    (hξb : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, ξ k q ∈ Ioo (S.lo k.1) S.hi) :
    (S.layer M hi ε₀ hM hhi hε₀).Global (S.evalAt F ξ) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨x, hx⟩ := hξ
  refine ⟨fun i r θ v ↦ f i.1 (x i r θ v) θ v, fun k q hq ↦ ?_⟩
  refine (hf k.1 (graph_mem hξb hq)).trans ?_
  change f (S.base k.1) (ξ k q) (q.2 - _ • q.1.2) (S.point k.1 q.1.2) = _
  rw [hx k hq]
  rfl

theorem Good.evalAt (hlo : ∀ k, S.lo k = -2) (hF : S.Good F)
    (hξ : (S.layer M hi ε₀ hM hhi hε₀).Good ξ)
    (hξb : ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, ξ k q ∈ Ioo (S.lo k.1) S.hi) :
    (S.layer M hi ε₀ hM hhi hε₀).Good (S.evalAt F ξ) :=
  ⟨evalAt_class hlo hF.1 hξ.1 hξb, hF.2.evalAt hξ.2 hξb⟩

theorem Good.avg {A : SeedTaperAtlas ι K} {F : K → Lift → ℝ} (hF : A.Good F) (j : ℕ) :
    A.Good (seedTaperAvg j F) := by
  refine ⟨hF.1.avg j, ?_⟩
  obtain ⟨f, hf⟩ := hF.2
  refine ⟨fun i r θ v ↦ ∫ t in (0 : ℝ)..1, t ^ j * f i (t * r) θ v, fun k q hq ↦ ?_⟩
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have h1 : (0 : ℝ) ∈ Ioo (A.lo k) A.hi := ⟨by linarith only [A.lo_lt k], A.hi_pos⟩
  have h2 := (convex_Ioo (A.lo k) A.hi) h1 hq.1.1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [smul_zero, zero_add, smul_eq_mul] at h2
  exact congrArg (t ^ j * ·) (hf k (x := ((t * q.1.1, q.1.2), q.2)) ⟨⟨h2, hq.1.2⟩, mem_univ _⟩)

/-- The first coordinate belongs to the algebra. -/
theorem good_radius (A : SeedTaperAtlas ι K) : A.Good fun (_ : K) (q : Lift) ↦ q.1.1 := by
  refine ⟨?_, A.global_radial fun _ r ↦ r⟩
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have hreg : SeedTaperReg A.toSeedTaperWindow fun (_ : K) (q : Lift) ↦ q.1.1 :=
    ⟨fun _ ↦ ℓ.contDiff.contDiffOn, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have hh := A.hi_pos
  have hz : SeedTaperJets A.toSeedTaperWindow 0 fun (_ : K) (q : Lift) ↦ q.1.1 :=
    seedTaperJets_zero_of_abs_le hreg (C := 1 + A.hi) (by positivity) 1 fun k q hq ↦ by
      rw [pow_one]
      exact A.abs_radius_le_wt hq
  intro n
  cases n with
  | zero => exact hz
  | succ n =>
    exact hz.succ_of_dir fun d ↦ ((seedTaperClass_const (W := A.toSeedTaperWindow)
      (c := fun _ : K ↦ d.1.1) (C := |d.1.1|) fun _ ↦ le_rfl) n).congr fun k q _ ↦
        DFunLike.congr_fun (ℓ.hasFDerivAt (x := q)).fderiv d

theorem Good.zero_slice {A : SeedTaperAtlas ι K} {F : K → Lift → ℝ} (hF : A.Good F) :
    A.Good (seedTaperZero F) := by
  have hr := A.good_radius.mul (hF.dirR.avg 0)
  refine (hF.sub hr).congr fun k q hq ↦ ?_
  have h1 := hF.reg.eq_zero_add hq
  beta_reduce
  linarith only [h1]

end SeedTaperAtlas

end NLW
