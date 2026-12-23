module

public import NLW.Angular.LayerMovingDefect
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The function class of the logarithmic layer

Section 4.2: on the logarithmic interval a bounded coefficient may grow like a fixed power of `1 +
|r|`, and the same is required of all its derivatives in the radius, the slow chart position and the
two fast angles. This module defines this class for families of functions on charts and proves that
it is an algebra.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The radial intervals and the chart disks of a family of layers. The left
end `lo` tends to minus infinity like a logarithm in the application, and the
right end `hi` is fixed. -/
structure SeedTaperWindow (K : Type*) where
  /-- The left end of the radial interval. -/
  lo : K → ℝ
  /-- The common right end. -/
  hi : ℝ
  /-- The chart disk. -/
  disk : K → Set (ℝ × ℝ)
  lo_lt : ∀ k, lo k < -1
  hi_pos : 0 < hi
  disk_open : ∀ k, IsOpen (disk k)
  disk_convex : ∀ k, Convex ℝ (disk k)

namespace SeedTaperWindow

variable {K : Type*} (W : SeedTaperWindow K)

/-- The slow variables: the radius and the chart position. -/
@[expose] def slab (k : K) : Set (ℝ × (ℝ × ℝ)) := Ioo (W.lo k) W.hi ×ˢ W.disk k

/-- The slow variables together with the two angles. -/
@[expose] def dom (k : K) : Set Lift := W.slab k ×ˢ univ

/-- The weight, comparable with `1 + |r|` on the radial interval. -/
@[expose] def wt (q : Lift) : ℝ := 1 + W.hi - q.1.1

theorem isOpen_slab (k : K) : IsOpen (W.slab k) := isOpen_Ioo.prod (W.disk_open k)

theorem isOpen_dom (k : K) : IsOpen (W.dom k) := (W.isOpen_slab k).prod isOpen_univ

theorem convex_dom (k : K) : Convex ℝ (W.dom k) :=
  ((convex_Ioo _ _).prod (W.disk_convex k)).prod convex_univ

theorem one_le_wt {k : K} {q : Lift} (hq : q ∈ W.dom k) : 1 ≤ W.wt q := by
  have h : q.1.1 < W.hi := hq.1.1.2
  unfold wt
  linarith only [h]

theorem abs_radius_le_wt {k : K} {q : Lift} (hq : q ∈ W.dom k) : |q.1.1| ≤ (1 + W.hi) * W.wt q := by
  have h : q.1.1 < W.hi := hq.1.1.2
  have h0 := W.hi_pos
  unfold wt
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith only [h, h0]

theorem wt_le (q : Lift) : W.wt q ≤ (1 + W.hi) * (1 + |q.1.1|) := by
  have h0 := W.hi_pos
  have h1 := neg_abs_le q.1.1
  have h2 := mul_nonneg h0.le (abs_nonneg q.1.1)
  unfold wt
  nlinarith only [h0, h1, h2]

end SeedTaperWindow

variable {K : Type*} {W : SeedTaperWindow K} {f g : K → Lift → ℝ} {n : ℕ}

/-- Smoothness on the charts and periodicity in the two angles. -/
structure SeedTaperReg (W : SeedTaperWindow K) (f : K → Lift → ℝ) : Prop where
  smooth : ∀ k, ContDiffOn ℝ ∞ (f k) (W.dom k)
  per₁ : ∀ k, ∀ z ∈ W.slab k, ∀ t, Function.Periodic (fun s ↦ f k (z, (s, t))) (2 * Real.pi)
  per₂ : ∀ k, ∀ z ∈ W.slab k, ∀ s, Function.Periodic (fun t ↦ f k (z, (s, t))) (2 * Real.pi)

/-- All mixed derivatives through order `n` grow at most like a power of the
weight, uniformly in the family. -/
@[expose] def SeedTaperJets (W : SeedTaperWindow K) (n : ℕ) (f : K → Lift → ℝ) : Prop :=
  SeedTaperReg W f ∧ ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ k, ∀ q ∈ W.dom k,
    LayerMovingJetLE n q (f k) (C * W.wt q ^ b)

/-- The bounded coefficients of Section 4.2, with all their derivatives. -/
@[expose] def SeedTaperClass (W : SeedTaperWindow K) (f : K → Lift → ℝ) : Prop :=
  ∀ n, SeedTaperJets W n f

/-- The derivative of a family in a fixed direction. -/
@[expose] def seedTaperDir (d : Lift) (f : K → Lift → ℝ) : K → Lift → ℝ :=
  fun k q ↦ fderiv ℝ (f k) q d

theorem SeedTaperReg.contDiffAt (h : SeedTaperReg W f) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    ContDiffAt ℝ ∞ (f k) q := (h.smooth k).contDiffAt ((W.isOpen_dom k).mem_nhds hq)

theorem SeedTaperReg.differentiableAt (h : SeedTaperReg W f) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : DifferentiableAt ℝ (f k) q :=
  (h.contDiffAt hq).differentiableAt (by simp)

theorem SeedTaperReg.congr (h : SeedTaperReg W f) (he : ∀ k, EqOn (g k) (f k) (W.dom k)) :
    SeedTaperReg W g := by
  refine ⟨fun k ↦ (h.smooth k).congr (he k), fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
  · have h1 := h.per₁ k z hz t s
    exact (he k ⟨hz, mem_univ _⟩).trans (h1.trans (he k ⟨hz, mem_univ _⟩).symm)
  · have h1 := h.per₂ k z hz s t
    exact (he k ⟨hz, mem_univ _⟩).trans (h1.trans (he k ⟨hz, mem_univ _⟩).symm)

theorem SeedTaperJets.congr (h : SeedTaperJets W n f) (he : ∀ k, EqOn (g k) (f k) (W.dom k)) :
    SeedTaperJets W n g := by
  obtain ⟨hr, C, hC, b, hb⟩ := h
  refine ⟨hr.congr he, C, hC, b, fun k q hq j hj ↦ ?_⟩
  have h1 : g k =ᶠ[𝓝 q] f k := (he k).eventuallyEq_of_mem ((W.isOpen_dom k).mem_nhds hq)
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h1 j).eq_of_nhds]
  exact hb k q hq j hj

theorem SeedTaperClass.congr (h : SeedTaperClass W f) (he : ∀ k, EqOn (g k) (f k) (W.dom k)) :
    SeedTaperClass W g := fun n ↦ (h n).congr he

theorem SeedTaperClass.reg (h : SeedTaperClass W f) : SeedTaperReg W f := (h 0).1

theorem SeedTaperJets.mono {m : ℕ} (h : SeedTaperJets W n f) (hm : m ≤ n) :
    SeedTaperJets W m f := by
  obtain ⟨hr, C, hC, b, hb⟩ := h
  exact ⟨hr, C, hC, b, fun k q hq j hj ↦ hb k q hq j (hj.trans hm)⟩

/-- The bound of the values. -/
theorem SeedTaperJets.exists_abs_le (h : SeedTaperJets W n f) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ k, ∀ q ∈ W.dom k, |f k q| ≤ C * W.wt q ^ b := by
  obtain ⟨-, C, hC, b, hb⟩ := h
  refine ⟨C, hC, b, fun k q hq ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb k q hq 0 (Nat.zero_le _)

/-- Order zero is the bound of the values. -/
theorem seedTaperJets_zero_of_abs_le (hr : SeedTaperReg W f) {C : ℝ} (hC : 0 ≤ C) (b : ℕ)
    (h : ∀ k, ∀ q ∈ W.dom k, |f k q| ≤ C * W.wt q ^ b) : SeedTaperJets W 0 f := by
  refine ⟨hr, C, hC, b, fun k q hq j hj ↦ ?_⟩
  obtain rfl := Nat.le_zero.mp hj
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h k q hq

/-- Constant families with a common bound. -/
theorem seedTaperClass_const {c : K → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C) :
    SeedTaperClass W (fun k _ ↦ c k) := by
  intro n
  have hC : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨⟨fun k ↦ contDiffOn_const, fun k z _ t s ↦ rfl, fun k z _ s t ↦ rfl⟩, max C 0, hC, 0,
    fun k q _ j _ ↦ ?_⟩
  rw [pow_zero, mul_one]
  cases j with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hc k).trans (le_max_left _ _)
  | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hC

theorem SeedTaperReg.add (hf : SeedTaperReg W f) (hg : SeedTaperReg W g) :
    SeedTaperReg W (fun k q ↦ f k q + g k q) :=
  ⟨fun k ↦ (hf.smooth k).add (hg.smooth k),
    fun k z hz t s ↦ congrArg₂ (· + ·) (hf.per₁ k z hz t s) (hg.per₁ k z hz t s),
    fun k z hz s t ↦ congrArg₂ (· + ·) (hf.per₂ k z hz s t) (hg.per₂ k z hz s t)⟩

theorem SeedTaperReg.mul (hf : SeedTaperReg W f) (hg : SeedTaperReg W g) :
    SeedTaperReg W (fun k q ↦ f k q * g k q) :=
  ⟨fun k ↦ (hf.smooth k).mul (hg.smooth k),
    fun k z hz t s ↦ congrArg₂ (· * ·) (hf.per₁ k z hz t s) (hg.per₁ k z hz t s),
    fun k z hz s t ↦ congrArg₂ (· * ·) (hf.per₂ k z hz s t) (hg.per₂ k z hz s t)⟩

theorem SeedTaperJets.add (hf : SeedTaperJets W n f) (hg : SeedTaperJets W n g) :
    SeedTaperJets W n (fun k q ↦ f k q + g k q) := by
  obtain ⟨hfr, C, hC, b, hb⟩ := hf
  obtain ⟨hgr, D, hD, d, hd⟩ := hg
  refine ⟨hfr.add hgr, C + D, add_nonneg hC hD, b + d, fun k q hq j hj ↦ ?_⟩
  have hw := W.one_le_wt hq
  change ‖iteratedFDeriv ℝ j (f k + g k) q‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hfr.contDiffAt hq).of_le (by simp))
    ((hgr.contDiffAt hq).of_le (by simp)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hb k q hq j hj).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw (Nat.le_add_right _ _)) hC))
    ((hd k q hq j hj).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw (Nat.le_add_left _ _)) hD)))

theorem SeedTaperJets.mul (hf : SeedTaperJets W n f) (hg : SeedTaperJets W n g) :
    SeedTaperJets W n (fun k q ↦ f k q * g k q) := by
  obtain ⟨hfr, C, hC, b, hb⟩ := hf
  obtain ⟨hgr, D, hD, d, hd⟩ := hg
  refine ⟨hfr.mul hgr, 2 ^ n * (C * D), by positivity, b + d, fun k q hq j hj ↦ ?_⟩
  have hw := zero_le_one.trans (W.one_le_wt hq)
  have hchoose : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have hopen := W.isOpen_dom k
  have h1 := norm_iteratedFDerivWithin_mul_le (hfr.smooth k) (hgr.smooth k) hopen.uniqueDiffOn hq
    (n := j) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hopen hq] at h1
  refine h1.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C * W.wt q ^ b * (D * W.wt q ^ d)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hb k q hq i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj))
          (hd k q hq _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (by positivity)) (by positivity)
    _ = 2 ^ j * (C * D * W.wt q ^ (b + d)) := by
      rw [← Finset.sum_mul, hchoose, pow_add]
      ring
    _ ≤ 2 ^ n * (C * D * W.wt q ^ (b + d)) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = _ := by ring

theorem SeedTaperClass.add (hf : SeedTaperClass W f) (hg : SeedTaperClass W g) :
    SeedTaperClass W (fun k q ↦ f k q + g k q) := fun n ↦ (hf n).add (hg n)

theorem SeedTaperClass.mul (hf : SeedTaperClass W f) (hg : SeedTaperClass W g) :
    SeedTaperClass W (fun k q ↦ f k q * g k q) := fun n ↦ (hf n).mul (hg n)

theorem SeedTaperClass.const_mul (hf : SeedTaperClass W f) {c : K → ℝ} {C : ℝ}
    (hc : ∀ k, |c k| ≤ C) : SeedTaperClass W (fun k q ↦ c k * f k q) :=
  (seedTaperClass_const hc).mul hf

theorem SeedTaperJets.neg (hf : SeedTaperJets W n f) : SeedTaperJets W n (fun k q ↦ -f k q) :=
  (((seedTaperClass_const (W := W) (c := fun _ : K ↦ (-1 : ℝ)) (C := 1) (fun _ ↦ by simp)) n).mul
    hf).congr fun _ _ _ ↦ by simp

theorem SeedTaperClass.neg (hf : SeedTaperClass W f) : SeedTaperClass W (fun k q ↦ -f k q) :=
  fun n ↦ (hf n).neg

theorem SeedTaperJets.sub (hf : SeedTaperJets W n f) (hg : SeedTaperJets W n g) :
    SeedTaperJets W n (fun k q ↦ f k q - g k q) :=
  (hf.add hg.neg).congr fun _ _ _ ↦ sub_eq_add_neg _ _

theorem SeedTaperClass.sub (hf : SeedTaperClass W f) (hg : SeedTaperClass W g) :
    SeedTaperClass W (fun k q ↦ f k q - g k q) := fun n ↦ (hf n).sub (hg n)

theorem SeedTaperClass.sum {A : Type*} (s : Finset A) {F : A → K → Lift → ℝ}
    (hF : ∀ i ∈ s, SeedTaperClass W (F i)) : SeedTaperClass W (fun k q ↦ ∑ i ∈ s, F i k q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (seedTaperClass_const (W := W) (c := fun _ : K ↦ (0 : ℝ)) (C := 0) (by simp)).congr
      fun _ _ _ ↦ by simp
  | insert i s hi ih =>
    exact ((hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))).congr
        fun _ _ _ ↦ Finset.sum_insert hi

end NLW
