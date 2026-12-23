module

public import NLW.Acoustic.OuterOverlapFlat
public import NLW.Acoustic.SeedTaperRotate
public import NLW.Acoustic.SeedTaperChain
public import NLW.Acoustic.SeedTaperSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Flat families on smaller chart disks

A window over smaller disks in the charts of an atlas, with the same radial intervals. The scaled rotations and the
integral operator of the atlas act on the restrictions to such a window, and they preserve the families which depend
on the angles only at high order. The composition of a family with a graph in the radial variable preserves them too.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace OuterOverlapFlat

variable {K : Type*} {W : SeedTaperWindow K} {f : K → Lift → ℝ} {e : K → ℝ} {P a : ℕ}

/-- The averages along the radial variable preserve flat families. -/
theorem avg (hf : OuterOverlapFlat W e P a f) (n : ℕ) : OuterOverlapFlat W e P a (seedTaperAvg n f) := by
  refine ⟨hf.cls.avg n, (hf.time.avg n).congr fun k q hq ↦ ?_⟩
  have h₁ := hf.cls.reg.dir_avg n (seedTaperTimeDir P) hq
  rw [h₁]
  change _ * ((0 : ℝ) * _ + _) = _
  rw [zero_mul, zero_add]
  unfold seedTaperAvg
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ mul_left_comm _ _ _

end OuterOverlapFlat

section Comp

variable {K₁ K₂ : Type*} {W₁ : SeedTaperWindow K₁} {W₂ : SeedTaperWindow K₂} {i : K₁ → K₂} {F : K₂ → Lift → ℝ}
  {ξ : K₁ → Lift → ℝ}

private theorem comp_reg (hF : SeedTaperReg W₂ F) (hξ : SeedTaperReg W₁ ξ)
    (hm : ∀ k, ∀ q ∈ W₁.dom k, seedTaperGraphMap (ξ k) q ∈ W₂.dom (i k)) :
    SeedTaperReg W₁ fun k q ↦ F (i k) (seedTaperGraphMap (ξ k) q) := by
  refine ⟨fun k q hq ↦ ?_, fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (seedTaperGraphMap (ξ k)) q := by
      unfold seedTaperGraphMap
      exact ((hξ.contDiffAt hq).prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd
    exact ((hF.contDiffAt (hm k q hq)).comp q h1).contDiffWithinAt
  · have h2 := (hm k (z, (s, t)) ⟨hz, mem_univ _⟩).1
    change F (i k) ((ξ k (z, (s + 2 * Real.pi, t)), z.2), (s + 2 * Real.pi, t)) = _
    rw [show ξ k (z, (s + 2 * Real.pi, t)) = ξ k (z, (s, t)) from hξ.per₁ k z hz t s]
    exact hF.per₁ (i k) _ h2 t s
  · have h2 := (hm k (z, (s, t)) ⟨hz, mem_univ _⟩).1
    change F (i k) ((ξ k (z, (s, t + 2 * Real.pi)), z.2), (s, t + 2 * Real.pi)) = _
    rw [show ξ k (z, (s, t + 2 * Real.pi)) = ξ k (z, (s, t)) from hξ.per₂ k z hz s t]
    exact hF.per₂ (i k) _ h2 s t

private theorem dir_comp (hF : SeedTaperReg W₂ F) (hξ : SeedTaperReg W₁ ξ)
    (hm : ∀ k, ∀ q ∈ W₁.dom k, seedTaperGraphMap (ξ k) q ∈ W₂.dom (i k)) (d : Lift) {k : K₁} {q : Lift}
    (hq : q ∈ W₁.dom k) : seedTaperDir d (fun k q ↦ F (i k) (seedTaperGraphMap (ξ k) q)) k q =
      seedTaperDir d ξ k q * seedTaperDir ((1, 0), 0) F (i k) (seedTaperGraphMap (ξ k) q) +
        seedTaperDir (seedTaperTangent d) F (i k) (seedTaperGraphMap (ξ k) q) :=
  seedTaper_fderiv_comp_graph (hξ.differentiableAt hq) (hF.differentiableAt (hm k q hq))
    (Filter.EventuallyEq.refl _ _) d

/-- The composition with a graph in the radial variable maps the class of a window whose radial intervals are bounded
from below by `c` to the class of the other window. -/
theorem SeedTaperClass.outerOverlap_comp {c : ℝ} (hc : ∀ k, c ≤ W₂.lo k) (hF : SeedTaperClass W₂ F)
    (hξ : SeedTaperClass W₁ ξ) (hm : ∀ k, ∀ q ∈ W₁.dom k, seedTaperGraphMap (ξ k) q ∈ W₂.dom (i k)) :
    SeedTaperClass W₁ fun k q ↦ F (i k) (seedTaperGraphMap (ξ k) q) := by
  have hzero {F : K₂ → Lift → ℝ} (hF : SeedTaperClass W₂ F) :
      SeedTaperJets W₁ 0 fun k q ↦ F (i k) (seedTaperGraphMap (ξ k) q) := by
    obtain ⟨C, hC, b, hb⟩ := (hF 0).exists_abs_le
    refine seedTaperJets_zero_of_abs_le (comp_reg hF.reg hξ.reg hm) (C := C * |1 + W₂.hi - c| ^ b)
      (by positivity) 0 fun k q hq ↦ ?_
    have hq' := hm k q hq
    rw [pow_zero, mul_one]
    refine (hb (i k) _ hq').trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (W₂.one_le_wt hq')) ?_ _) hC)
    have h1 : W₂.lo (i k) < ξ k q := hq'.1.1.1
    refine le_trans ?_ (le_abs_self _)
    change 1 + W₂.hi - ξ k q ≤ _
    linarith only [h1, hc (i k)]
  intro n
  induction n generalizing F with
  | zero => exact hzero hF
  | succ n ih =>
    exact (hzero hF).succ_of_dir fun d ↦ (((hξ.dir d n).mul (ih (hF.dir _))).add
      (ih (hF.dir (seedTaperTangent d)))).congr fun k q hq ↦ dir_comp hF.reg hξ.reg hm d hq

/-- The composition of a flat family with a flat graph in the radial variable is flat. -/
theorem OuterOverlapFlat.comp {e₂ : K₂ → ℝ} {P a : ℕ} {c : ℝ} (hc : ∀ k, c ≤ W₂.lo k)
    (hF : OuterOverlapFlat W₂ e₂ P a F) (hξ : OuterOverlapFlat W₁ (fun k ↦ e₂ (i k)) P a ξ)
    (hm : ∀ k, ∀ q ∈ W₁.dom k, seedTaperGraphMap (ξ k) q ∈ W₂.dom (i k)) :
    OuterOverlapFlat W₁ (fun k ↦ e₂ (i k)) P a fun k q ↦ F (i k) (seedTaperGraphMap (ξ k) q) := by
  refine ⟨hF.cls.outerOverlap_comp hc hξ.cls hm,
    ((hξ.time.mul ((hF.cls.dir ((1, 0), 0)).outerOverlap_comp hc hξ.cls hm)).add
      (hF.time.outerOverlap_comp hc hξ.cls hm)).congr fun k q hq ↦ ?_⟩
  have h₁ := dir_comp hF.cls.reg hξ.cls.reg hm (seedTaperTimeDir P) hq
  have h₂ : seedTaperTangent (seedTaperTimeDir P) = seedTaperTimeDir P := rfl
  rw [h₁, h₂, mul_add, ← mul_assoc]

end Comp

/-- A window with smaller disks in the charts of an atlas `A` and with the same radial intervals. -/
structure OuterOverlapSub {ι K K' : Type*} (A : SeedTaperAtlas ι K) (W : SeedTaperWindow K') (j : K' → K) : Prop where
  lo : ∀ k, W.lo k = A.lo (j k)
  hi : W.hi = A.hi
  disk : ∀ k, W.disk k ⊆ A.disk (j k)

/-- The restriction of the family `F` to the smaller disks is flat of order `a`: its time derivative is
`ε ^ a` times a family of the class. -/
@[expose] def OuterOverlapSubFlat {ι K K' : Type*} (A : SeedTaperAtlas ι K) (W : SeedTaperWindow K') (j : K' → K)
    (a : ℕ) (F : K → Lift → ℝ) : Prop :=
  OuterOverlapFlat W (fun k ↦ A.eps (A.base (j k))) A.time a fun k ↦ F (j k)

namespace OuterOverlapSubFlat

variable {ι K K' : Type*} {A : SeedTaperAtlas ι K} {W : SeedTaperWindow K'} {j : K' → K} {F G : K → Lift → ℝ} {a : ℕ}

theorem add (hF : OuterOverlapSubFlat A W j a F) (hG : OuterOverlapSubFlat A W j a G) :
    OuterOverlapSubFlat A W j a fun k q ↦ F k q + G k q := OuterOverlapFlat.add hF hG

theorem sub (hF : OuterOverlapSubFlat A W j a F) (hG : OuterOverlapSubFlat A W j a G) :
    OuterOverlapSubFlat A W j a fun k q ↦ F k q - G k q := OuterOverlapFlat.sub hF hG

theorem mul (hF : OuterOverlapSubFlat A W j a F) (hG : OuterOverlapSubFlat A W j a G) :
    OuterOverlapSubFlat A W j a fun k q ↦ F k q * G k q := OuterOverlapFlat.mul hF hG

theorem neg (hF : OuterOverlapSubFlat A W j a F) : OuterOverlapSubFlat A W j a fun k q ↦ -F k q :=
  OuterOverlapFlat.neg hF

theorem pow (hF : OuterOverlapSubFlat A W j a F) (n : ℕ) : OuterOverlapSubFlat A W j a fun k q ↦ F k q ^ n := by
  induction n with
  | zero =>
    exact OuterOverlapFlat.congr (OuterOverlapFlat.const (c := fun _ ↦ 1) (C := 1) fun _ ↦ abs_one.le)
      fun _ _ _ ↦ pow_zero _
  | succ n ih => exact OuterOverlapFlat.congr (OuterOverlapFlat.mul ih hF) fun _ _ _ ↦ pow_succ _ _

theorem sum {B : Type*} (s : Finset B) {F : B → K → Lift → ℝ} (hF : ∀ b ∈ s, OuterOverlapSubFlat A W j a (F b)) :
    OuterOverlapSubFlat A W j a fun k q ↦ ∑ b ∈ s, F b k q := OuterOverlapFlat.sum s hF

theorem dir (hF : OuterOverlapSubFlat A W j a F) (d : Lift) : OuterOverlapSubFlat A W j a (seedTaperDir d F) :=
  OuterOverlapFlat.dir hF d

theorem avg (hF : OuterOverlapSubFlat A W j a F) (n : ℕ) : OuterOverlapSubFlat A W j a (seedTaperAvg n F) :=
  OuterOverlapFlat.avg hF n

end OuterOverlapSubFlat

namespace OuterOverlapSub

variable {ι K K' : Type*} {A : SeedTaperAtlas ι K} {W : SeedTaperWindow K'} {j : K' → K}
  (h : OuterOverlapSub A W j) {F G Γ : K → Lift → ℝ} {a : ℕ}
include h

theorem dom {k : K'} {q : Lift} (hq : q ∈ W.dom k) : q ∈ A.dom (j k) := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := hq
  rw [h.lo, h.hi] at h₁
  exact ⟨⟨h₁, h.disk k h₂⟩, mem_univ _⟩

theorem cls (hF : SeedTaperClass A.toSeedTaperWindow F) : SeedTaperClass W fun k ↦ F (j k) := fun n ↦ by
  obtain ⟨hr, C, hC, b, hb⟩ := hF n
  refine ⟨⟨fun k ↦ (hr.smooth (j k)).mono fun q hq ↦ h.dom hq,
    fun k z hz t ↦ hr.per₁ (j k) z (h.dom (q := (z, 0)) ⟨hz, mem_univ _⟩).1 t,
    fun k z hz s ↦ hr.per₂ (j k) z (h.dom (q := (z, 0)) ⟨hz, mem_univ _⟩).1 s⟩, C, hC, b, fun k q hq ↦ ?_⟩
  have h₁ : W.wt q = A.wt q := by
    unfold SeedTaperWindow.wt
    rw [h.hi]
  rw [h₁]
  exact hb (j k) q (h.dom hq)

theorem gap (hΓ : SeedTaperGap A.toSeedTaperWindow Γ) : SeedTaperGap W fun k ↦ Γ (j k) where
  cls := h.cls hΓ.cls
  indep k q hq q' hq' he := hΓ.indep (j k) q (h.dom hq) q' (h.dom hq') he
  exists_lower := hΓ.exists_lower.imp fun _ hc ↦ ⟨hc.1, fun k q hq ↦ hc.2 (j k) q (h.dom hq)⟩
  exists_upper := hΓ.exists_upper.imp fun _ hc ↦ ⟨hc.1, fun k q hq ↦ hc.2 (j k) q (h.dom hq)⟩

theorem slow (hF : SeedTaperClass A.toSeedTaperWindow F) (hs : SeedTaperSlow A.toSeedTaperWindow F) :
    OuterOverlapSubFlat A W j a F :=
  OuterOverlapFlat.of_slow (h.cls hF) fun k z hz ↦ hs (j k) z (h.dom (q := (z, 0)) ⟨hz, mem_univ _⟩).1

/-- The integral operator of the atlas preserves flat restrictions. -/
theorem tail (hΓ : SeedTaperGap A.toSeedTaperWindow Γ) (hF : OuterOverlapSubFlat A W j a F) :
    OuterOverlapSubFlat A W j a (seedTaperTail A.toSeedTaperWindow Γ F) :=
  (OuterOverlapFlat.tail hF (h.gap hΓ)).congr fun k q _ ↦ by
    unfold seedTaperTail SeedTaperWindow.start
    rw [h.lo]
    rfl

/-- The scaled rotations of the atlas preserve flat restrictions. -/
theorem rot (hF : OuterOverlapSubFlat A W j a F) (p : Plane) : OuterOverlapSubFlat A W j a (A.rot p F) := by
  have hf := A.frame_class p
  have h₁ : OuterOverlapSubFlat A W j a fun k q ↦ (A.frame p k q).1 := h.slow hf.1 fun _ _ _ _ _ ↦ rfl
  have h₂ : OuterOverlapSubFlat A W j a fun k q ↦ (A.frame p k q).2 := h.slow hf.2 fun _ _ _ _ _ ↦ rfl
  have hslow := (OuterOverlapFlat.mul h₁ (OuterOverlapFlat.dir hF ((0, (1, 0)), 0))).add
    (OuterOverlapFlat.mul h₂ (OuterOverlapFlat.dir hF ((0, (0, 1)), 0)))
  have hfast := (OuterOverlapFlat.mul h₁ (OuterOverlapFlat.dir hF (0, (1, 0)))).add
    (OuterOverlapFlat.mul h₂ (OuterOverlapFlat.dir hF (0, (0, 1))))
  exact ((hslow.const_mul fun k ↦ A.abs_eps_le (j k)).add
    (hfast.const_mul (c := fun _ ↦ A.shear) (C := |A.shear|) fun _ ↦ le_rfl)).congr fun k q _ ↦
      A.rot_eq p F (j k) q

end OuterOverlapSub

end NLW
