module

public import NLW.Acoustic.SeedTaperDeriv
public import NLW.Angular.LayerRoot
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic profile in the class of the layer

Section 4.2. The leading velocity `R̂₀` ((4.11)) with `R̂₀ + Γ log R̂₀ = r` is written as the
exponential of `ℓ = log R̂₀`. The functions `ℓ`, `R̂₀` and `1/(Γ + R̂₀)` belong to the class: each
derivative grows at most like a power of the weight, uniformly in the family, for a coefficient `Γ`
as in `SeedTaperGap`. The product of `R̂₀` with any function of the class is bounded, since `R̂₀`
decays exponentially on the left.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K} {f Γ : K → Lift → ℝ} {n : ℕ}

theorem SeedTaperReg.inv (h : SeedTaperReg W f) (h0 : ∀ k, ∀ q ∈ W.dom k, f k q ≠ 0) :
    SeedTaperReg W (fun k q ↦ (f k q)⁻¹) :=
  ⟨fun k ↦ (h.smooth k).inv (h0 k), fun k z hz t s ↦ congrArg Inv.inv (h.per₁ k z hz t s),
    fun k z hz s t ↦ congrArg Inv.inv (h.per₂ k z hz s t)⟩

theorem seedTaperDir_inv (h : SeedTaperReg W f) (d : Lift) {k : K} {q : Lift} (hq : q ∈ W.dom k)
    (h0 : f k q ≠ 0) : seedTaperDir d (fun k q ↦ (f k q)⁻¹) k q =
      -(seedTaperDir d f k q * ((f k q)⁻¹ * (f k q)⁻¹)) := by
  have h1 := ((hasDerivAt_inv h0).comp_hasFDerivAt q (h.differentiableAt hq).hasFDerivAt).fderiv
  have h2 := DFunLike.congr_fun h1 d
  change fderiv ℝ (fun p ↦ (f k p)⁻¹) q d = -(f k q ^ 2)⁻¹ * fderiv ℝ (f k) q d at h2
  change fderiv ℝ (fun p ↦ (f k p)⁻¹) q d = _
  rw [h2, sq, mul_inv]
  unfold seedTaperDir
  ring

/-- The class is closed under reciprocals of functions with a positive lower
bound. -/
theorem SeedTaperClass.inv (h : SeedTaperClass W f) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ k, ∀ q ∈ W.dom k, c ≤ f k q) : SeedTaperClass W (fun k q ↦ (f k q)⁻¹) := by
  have h0 : ∀ k, ∀ q ∈ W.dom k, f k q ≠ 0 := fun k q hq ↦ (hc.trans_le (hlow k q hq)).ne'
  have hr := h.reg.inv h0
  have hz : SeedTaperJets W 0 (fun k q ↦ (f k q)⁻¹) := by
    refine seedTaperJets_zero_of_abs_le hr (inv_nonneg.mpr hc.le) 0 fun k q hq ↦ ?_
    rw [pow_zero, mul_one, abs_of_pos (inv_pos.mpr (hc.trans_le (hlow k q hq)))]
    exact inv_anti₀ hc (hlow k q hq)
  intro n
  induction n with
  | zero => exact hz
  | succ n ih =>
    exact hz.succ_of_dir fun d ↦ ((((h.dir d) n).mul (ih.mul ih)).neg).congr
      fun k q hq ↦ seedTaperDir_inv h.reg d hq (h0 k q hq)

/-- The coefficient `Γ` of the layer equation: a function of the chart position alone, in the class,
with values in a compact subset of the positive axis (Section 4.2). -/
structure SeedTaperGap (W : SeedTaperWindow K) (Γ : K → Lift → ℝ) : Prop where
  cls : SeedTaperClass W Γ
  indep : ∀ k, ∀ q ∈ W.dom k, ∀ q' ∈ W.dom k, q.1.2 = q'.1.2 → Γ k q = Γ k q'
  exists_lower : ∃ c > 0, ∀ k, ∀ q ∈ W.dom k, c ≤ Γ k q
  exists_upper : ∃ C > 0, ∀ k, ∀ q ∈ W.dom k, Γ k q ≤ C

/-- The leading velocity `R̂₀` of the layer. -/
@[expose] def seedTaperRoot (Γ : K → Lift → ℝ) (k : K) (q : Lift) : ℝ := layerRoot (Γ k q) q.1.1

/-- The logarithm of the leading velocity. -/
@[expose] def seedTaperLog (Γ : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  Real.log (seedTaperRoot Γ k q)

/-- The reciprocal of the leading time coefficient `Γ + R̂₀`. -/
@[expose] def seedTaperRate (Γ : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (Γ k q + seedTaperRoot Γ k q)⁻¹

namespace SeedTaperGap

variable (h : SeedTaperGap W Γ)
include h

theorem pos {k : K} {q : Lift} (hq : q ∈ W.dom k) : 0 < Γ k q := by
  obtain ⟨c, hc, hle⟩ := h.exists_lower
  exact hc.trans_le (hle k q hq)

theorem root_pos {k : K} {q : Lift} (hq : q ∈ W.dom k) : 0 < seedTaperRoot Γ k q :=
  layer_root_pos (h.pos hq)

theorem rate_pos {k : K} {q : Lift} (hq : q ∈ W.dom k) : 0 < seedTaperRate Γ k q :=
  inv_pos.mpr (add_pos (h.pos hq) (h.root_pos hq))

theorem rate_mul {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    (Γ k q + seedTaperRoot Γ k q) * seedTaperRate Γ k q = 1 :=
  mul_inv_cancel₀ (add_pos (h.pos hq) (h.root_pos hq)).ne'

/-- The leading velocity is bounded on the whole interval. -/
theorem exists_root_le : ∃ C > 0, ∀ k, ∀ q ∈ W.dom k, seedTaperRoot Γ k q ≤ C := by
  obtain ⟨c, hc, hle⟩ := h.exists_lower
  refine ⟨Real.exp (W.hi / c), Real.exp_pos _, fun k q hq ↦ ?_⟩
  refine (layer_root_le_exp (h.pos hq)).trans (Real.exp_le_exp.mpr ?_)
  have h1 : q.1.1 < W.hi := hq.1.1.2
  rcases le_total q.1.1 0 with h2 | h2
  · exact (div_nonpos_of_nonpos_of_nonneg h2 (h.pos hq).le).trans
      (div_nonneg W.hi_pos.le hc.le)
  · exact div_le_div₀ W.hi_pos.le h1.le hc (hle k q hq)

private theorem reg_root : SeedTaperReg W (seedTaperRoot Γ) := by
  refine ⟨fun k q hq ↦ ?_, fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun p : Lift ↦ (Γ k p, p.1.1)) q :=
      (h.cls.reg.contDiffAt hq).prodMk (contDiffAt_fst.comp q contDiffAt_fst)
    have h2 : ContDiffAt ℝ ∞ (seedTaperRoot Γ k) q :=
      (contDiffAt_layer_root (h.pos hq)).comp (f := fun p : Lift ↦ (Γ k p, p.1.1)) q h1
    exact h2.contDiffWithinAt
  · exact congrArg (layerRoot · z.1) (h.cls.reg.per₁ k z hz t s)
  · exact congrArg (layerRoot · z.1) (h.cls.reg.per₂ k z hz s t)

private theorem reg_log : SeedTaperReg W (seedTaperLog Γ) := by
  have h1 := h.reg_root
  refine ⟨fun k ↦ (h1.smooth k).log fun q hq ↦ (h.root_pos hq).ne', fun k z hz t s ↦ ?_,
    fun k z hz s t ↦ ?_⟩
  · exact congrArg Real.log (h1.per₁ k z hz t s)
  · exact congrArg Real.log (h1.per₂ k z hz s t)

private theorem reg_rate : SeedTaperReg W (seedTaperRate Γ) :=
  (h.cls.reg.add h.reg_root).inv fun _ _ hq ↦ (add_pos (h.pos hq) (h.root_pos hq)).ne'

/-- The derivatives of the leading velocity. -/
theorem dir_root (d : Lift) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperDir d (seedTaperRoot Γ) k q = seedTaperRoot Γ k q *
      ((d.1.1 - seedTaperLog Γ k q * seedTaperDir d Γ k q) * seedTaperRate Γ k q) := by
  have h1 : HasFDerivAt (fun p : Lift ↦ (Γ k p, p.1.1)) ((fderiv ℝ (Γ k) q).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))) q :=
    (h.cls.reg.differentiableAt hq).hasFDerivAt.prodMk (hasFDerivAt_fst.comp q hasFDerivAt_fst)
  have h2 := ((contDiffAt_layer_root (n := 1) (r := q.1.1) (h.pos hq)).differentiableAt
    (by simp)).hasFDerivAt.comp (f := fun p : Lift ↦ (Γ k p, p.1.1)) q h1
  have h3 := DFunLike.congr_fun h2.fderiv d
  refine h3.trans ?_
  change fderiv ℝ (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2) (Γ k q, q.1.1)
    (fderiv ℝ (Γ k) q d, d.1.1) = _
  rw [fderiv_layer_root_apply (h.pos hq)]
  simp only [seedTaperRoot, seedTaperLog, seedTaperRate, seedTaperDir, div_eq_mul_inv]
  ring

theorem dir_log (d : Lift) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperDir d (seedTaperLog Γ) k q =
      (d.1.1 - seedTaperLog Γ k q * seedTaperDir d Γ k q) * seedTaperRate Γ k q := by
  have h0 := h.root_pos hq
  have h1 := ((h.reg_root.differentiableAt hq).hasFDerivAt.log h0.ne').fderiv
  have h2 := DFunLike.congr_fun h1 d
  change _ = (seedTaperRoot Γ k q)⁻¹ * seedTaperDir d (seedTaperRoot Γ) k q at h2
  refine h2.trans ?_
  rw [h.dir_root d hq, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]

theorem dir_rate (d : Lift) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperDir d (seedTaperRate Γ) k q =
      -((seedTaperDir d Γ k q + seedTaperDir d (seedTaperRoot Γ) k q) *
        (seedTaperRate Γ k q * seedTaperRate Γ k q)) := by
  have h1 := seedTaperDir_inv (h.cls.reg.add h.reg_root) d hq
    (add_pos (h.pos hq) (h.root_pos hq)).ne'
  rw [seedTaperDir_add h.cls.reg h.reg_root d hq] at h1
  exact h1

private theorem jets_all (n : ℕ) : SeedTaperJets W n (seedTaperRoot Γ) ∧
    SeedTaperJets W n (seedTaperLog Γ) ∧ SeedTaperJets W n (seedTaperRate Γ) := by
  obtain ⟨c, hc, hle⟩ := h.exists_lower
  obtain ⟨B, hB, hroot⟩ := h.exists_root_le
  have h0 : SeedTaperJets W 0 (seedTaperRoot Γ) :=
    seedTaperJets_zero_of_abs_le h.reg_root hB.le 0 fun k q hq ↦ by
      rw [pow_zero, mul_one, abs_of_pos (h.root_pos hq)]
      exact hroot k q hq
  have h1 : SeedTaperJets W 0 (seedTaperLog Γ) := by
    refine seedTaperJets_zero_of_abs_le h.reg_log
      (show 0 ≤ (1 + W.hi + B) / c by have := W.hi_pos; positivity) 1 fun k q hq ↦ ?_
    have h2 := layer_root_add_mul_log (r := q.1.1) (h.pos hq)
    have h3 : seedTaperLog Γ k q = (q.1.1 - seedTaperRoot Γ k q) / Γ k q := by
      rw [eq_div_iff (h.pos hq).ne', eq_sub_iff_add_eq, mul_comm, add_comm]
      exact h2
    rw [h3, abs_div, abs_of_pos (h.pos hq), pow_one, div_mul_eq_mul_div]
    refine div_le_div₀ (mul_nonneg (by have := W.hi_pos; positivity)
      (zero_le_one.trans (W.one_le_wt hq))) ?_ hc (hle k q hq)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (h.root_pos hq), add_mul]
    refine add_le_add (W.abs_radius_le_wt hq) ((hroot k q hq).trans ?_)
    exact le_mul_of_one_le_right hB.le (W.one_le_wt hq)
  have h2 : SeedTaperJets W 0 (seedTaperRate Γ) := by
    refine seedTaperJets_zero_of_abs_le h.reg_rate (inv_nonneg.mpr hc.le) 0 fun k q hq ↦ ?_
    rw [pow_zero, mul_one, abs_of_pos (h.rate_pos hq)]
    exact inv_anti₀ hc ((hle k q hq).trans (le_add_of_nonneg_right (h.root_pos hq).le))
  induction n with
  | zero => exact ⟨h0, h1, h2⟩
  | succ n ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    have hl (d : Lift) : SeedTaperJets W n (seedTaperDir d (seedTaperLog Γ)) :=
      ((((seedTaperClass_const (W := W) (c := fun _ : K ↦ d.1.1) (C := |d.1.1|)
        (fun _ ↦ le_rfl)) n).sub (i1.mul (h.cls.dir d n))).mul i2).congr
          fun k q hq ↦ h.dir_log d hq
    have hu (d : Lift) : SeedTaperJets W n (seedTaperDir d (seedTaperRoot Γ)) :=
      (i0.mul (hl d)).congr fun k q hq ↦ by
        change _ = seedTaperRoot Γ k q * seedTaperDir d (seedTaperLog Γ) k q
        rw [h.dir_log d hq]
        exact h.dir_root d hq
    exact ⟨h0.succ_of_dir hu, h1.succ_of_dir hl, h2.succ_of_dir fun d ↦
      ((((h.cls.dir d n).add (hu d)).mul (i2.mul i2)).neg).congr fun k q hq ↦ h.dir_rate d hq⟩

theorem root_class : SeedTaperClass W (seedTaperRoot Γ) := fun n ↦ (h.jets_all n).1

theorem log_class : SeedTaperClass W (seedTaperLog Γ) := fun n ↦ (h.jets_all n).2.1

theorem rate_class : SeedTaperClass W (seedTaperRate Γ) := fun n ↦ (h.jets_all n).2.2

/-- The exponential decay of the leading velocity absorbs any power of the weight (Section 4.2).
-/
theorem exists_root_mul_wt_le (b : ℕ) :
    ∃ C > 0, ∀ k, ∀ q ∈ W.dom k, seedTaperRoot Γ k q * W.wt q ^ b ≤ C := by
  obtain ⟨c, hc, hle⟩ := h.exists_lower
  obtain ⟨D, hD, hge⟩ := h.exists_upper
  have hhi := W.hi_pos
  have hbf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  refine ⟨Real.exp (W.hi / c) * (1 + W.hi) ^ b +
    b.factorial * D ^ b * Real.exp ((1 + W.hi) / D), by positivity, fun k q hq ↦ ?_⟩
  have hw := W.one_le_wt hq
  have hr : q.1.1 < W.hi := hq.1.1.2
  have hroot := layer_root_le_exp (r := q.1.1) (h.pos hq)
  change seedTaperRoot Γ k q ≤ _ at hroot
  rcases le_total 0 q.1.1 with h0 | h0
  · refine le_add_of_le_of_nonneg (mul_le_mul (hroot.trans (Real.exp_le_exp.mpr
      (div_le_div₀ hhi.le hr.le hc (hle k q hq)))) (pow_le_pow_left₀ (zero_le_one.trans hw) ?_ _)
      (by positivity) (Real.exp_pos _).le) (by positivity)
    unfold SeedTaperWindow.wt
    linarith only [h0]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 : q.1.1 / Γ k q ≤ q.1.1 / D := by
      have := mul_le_mul_of_nonpos_left (inv_anti₀ (h.pos hq) (hge k q hq)) h0
      simpa only [div_eq_mul_inv] using this
    have h2 := (div_le_iff₀ hbf).1 (Real.pow_div_factorial_le_exp (W.wt q / D)
      (div_nonneg (zero_le_one.trans hw) hD.le) b)
    rw [div_pow, div_le_iff₀ (pow_pos hD b)] at h2
    calc
      _ ≤ Real.exp (q.1.1 / D) * (Real.exp (W.wt q / D) * b.factorial * D ^ b) :=
        mul_le_mul (hroot.trans (Real.exp_le_exp.mpr h1)) h2 (by positivity) (Real.exp_pos _).le
      _ = b.factorial * D ^ b * (Real.exp (q.1.1 / D) * Real.exp (W.wt q / D)) := by ring
      _ = _ := by
        rw [← Real.exp_add, ← add_div]
        congr 3
        unfold SeedTaperWindow.wt
        ring

end SeedTaperGap

/-- A function of the class times the leading velocity is bounded without a
weight. -/
theorem SeedTaperClass.exists_root_mul_le (hf : SeedTaperClass W f) (h : SeedTaperGap W Γ) :
    ∃ C > 0, ∀ k, ∀ q ∈ W.dom k, |seedTaperRoot Γ k q * f k q| ≤ C := by
  obtain ⟨C, hC, b, hb⟩ := (hf 0).exists_abs_le
  obtain ⟨D, hD, hd⟩ := h.exists_root_mul_wt_le b
  refine ⟨C * D + 1, by positivity, fun k q hq ↦ ?_⟩
  have h0 := h.root_pos hq
  rw [abs_mul, abs_of_pos h0]
  calc
    _ ≤ seedTaperRoot Γ k q * (C * W.wt q ^ b) := mul_le_mul_of_nonneg_left (hb k q hq) h0.le
    _ = C * (seedTaperRoot Γ k q * W.wt q ^ b) := by ring
    _ ≤ C * D := mul_le_mul_of_nonneg_left (hd k q hq) hC
    _ ≤ _ := by linarith only

end NLW
