module

public import NLW.Acoustic.SeedTaperTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The potential of a layer velocity in the class

Section 4.2: the potential of a velocity `R̂₀ f`, with `R̂₀` of (4.11), is `R̂₀` times a function of
the class, with all derivatives, for `f` in the class and a coefficient `Γ` satisfying
`SeedTaperGap`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K} {f g Γ : K → Lift → ℝ} {n : ℕ}

/-- The value of a family at the left end of integration. -/
@[expose] def seedTaperAtStart (W : SeedTaperWindow K) (g : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  g k ((W.start k, q.1.2), q.2)

private theorem start_mem_dom {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    (((W.start k, q.1.2), q.2) : Lift) ∈ W.dom k := ⟨⟨W.start_mem k, hq.1.2⟩, mem_univ _⟩

theorem SeedTaperReg.atStart (h : SeedTaperReg W g) : SeedTaperReg W (seedTaperAtStart W g) :=
  ⟨fun k ↦ (h.smooth k).comp (f := fun q : Lift ↦ (((W.start k, q.1.2), q.2) : Lift))
      (by fun_prop) fun _ hq ↦ start_mem_dom hq,
    fun k z hz t s ↦ h.per₁ k (W.start k, z.2) ⟨W.start_mem k, hz.2⟩ t s,
    fun k z hz s t ↦ h.per₂ k (W.start k, z.2) ⟨W.start_mem k, hz.2⟩ s t⟩

private theorem dir_atStart (h : SeedTaperReg W g) (d : Lift) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperDir d (seedTaperAtStart W g) k q =
      seedTaperAtStart W (seedTaperDir (seedTaperTangent d) g) k q := by
  have h1 : HasFDerivAt (fun q : Lift ↦ (((W.start k, q.1.2), q.2) : Lift))
      (((0 : Lift →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))).prod
          (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))) q :=
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_snd.comp q hasFDerivAt_fst)).prodMk
      hasFDerivAt_snd
  exact DFunLike.congr_fun
    (((h.differentiableAt (start_mem_dom hq)).hasFDerivAt.comp q h1).fderiv) d

private theorem tail_eq (h : SeedTaperGap W Γ) (hf : SeedTaperReg W f) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperTail W Γ f k q = (seedTaperRoot Γ k q)⁻¹ *
      (seedTaperPrim (fun k q ↦ seedTaperRoot Γ k q * f k q) k q -
        seedTaperAtStart W (seedTaperPrim fun k q ↦ seedTaperRoot Γ k q * f k q) k q) := by
  have h0 : (0 : ℝ) ∈ Ioo (W.lo k) W.hi := ⟨by linarith only [W.lo_lt k], W.hi_pos⟩
  have hG := h.root_class.reg.mul hf
  have h1 := intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable_line hq h0 hq.1.1)
    (hG.intervalIntegrable_line hq h0 (W.start_mem k))
  exact congrArg ((seedTaperRoot Γ k q)⁻¹ * ·) h1.symm

theorem SeedTaperReg.tail (hf : SeedTaperReg W f) (h : SeedTaperGap W Γ) :
    SeedTaperReg W (seedTaperTail W Γ f) := by
  have hG := (h.root_class.reg.mul hf).prim
  have h1 := (h.root_class.reg.inv fun _ _ hq ↦ (h.root_pos hq).ne').mul
    ((hG.add ((seedTaperClass_const (W := W) (c := fun _ : K ↦ (-1 : ℝ)) (C := 1)
      (fun _ ↦ by simp)).reg.mul hG.atStart)))
  refine h1.congr fun k q hq ↦ ?_
  rw [tail_eq h hf hq]
  ring

/-- The derivatives of the potential divided by the leading velocity. -/
theorem SeedTaperReg.dir_tail (hf : SeedTaperReg W f) (h : SeedTaperGap W Γ) (d : Lift) {k : K}
    {q : Lift} (hq : q ∈ W.dom k) : seedTaperDir d (seedTaperTail W Γ f) k q =
      d.1.1 * f k q - seedTaperDir d (seedTaperLog Γ) k q * seedTaperTail W Γ f k q +
        seedTaperTail W Γ (fun k q ↦ seedTaperDir (seedTaperTangent d) (seedTaperLog Γ) k q *
          f k q + seedTaperDir (seedTaperTangent d) f k q) k q := by
  have hU := h.root_class.reg
  have hG := hU.mul hf
  have hP := hG.prim
  have hU0 := h.root_pos hq
  have hinv := hU.inv fun _ _ hq ↦ (h.root_pos hq).ne'
  have hsub : SeedTaperReg W fun k q ↦
      seedTaperPrim (fun k q ↦ seedTaperRoot Γ k q * f k q) k q -
        seedTaperAtStart W (seedTaperPrim fun k q ↦ seedTaperRoot Γ k q * f k q) k q :=
    ⟨fun k ↦ (hP.smooth k).sub (hP.atStart.smooth k),
      fun k z hz t s ↦ congrArg₂ (· - ·) (hP.per₁ k z hz t s) (hP.atStart.per₁ k z hz t s),
      fun k z hz s t ↦ congrArg₂ (· - ·) (hP.per₂ k z hz s t) (hP.atStart.per₂ k z hz s t)⟩
  have h1 := seedTaperDir_congr (W := W) (g := seedTaperTail W Γ f) (fun k q hq ↦ tail_eq h hf hq)
    d k hq
  rw [h1, seedTaperDir_mul hinv hsub d hq, seedTaperDir_inv hU d hq hU0.ne',
    seedTaperDir_sub hP hP.atStart d hq, dir_atStart hP d hq, hG.dir_prim d hq]
  have hd := hG.dir (seedTaperTangent d)
  have h2 : seedTaperAtStart W (seedTaperDir (seedTaperTangent d)
      (seedTaperPrim fun k q ↦ seedTaperRoot Γ k q * f k q)) k q =
        seedTaperAtStart W (seedTaperPrim (seedTaperDir (seedTaperTangent d)
          fun k q ↦ seedTaperRoot Γ k q * f k q)) k q := by
    have h3 := hG.dir_prim (seedTaperTangent d) (start_mem_dom hq)
    have h4 : (seedTaperTangent d).1.1 = 0 := rfl
    rw [h4, zero_mul, zero_add] at h3
    exact h3
  rw [h2]
  have h0 : (0 : ℝ) ∈ Ioo (W.lo k) W.hi := ⟨by linarith only [W.lo_lt k], W.hi_pos⟩
  have h5 := intervalIntegral.integral_interval_sub_left
    (hd.intervalIntegrable_line hq h0 hq.1.1)
    (hd.intervalIntegrable_line hq h0 (W.start_mem k))
  have h6 : seedTaperPrim (seedTaperDir (seedTaperTangent d)
      fun k q ↦ seedTaperRoot Γ k q * f k q) k q -
        seedTaperAtStart W (seedTaperPrim (seedTaperDir (seedTaperTangent d)
          fun k q ↦ seedTaperRoot Γ k q * f k q)) k q =
      seedTaperRoot Γ k q * seedTaperTail W Γ
        (fun k q ↦ seedTaperDir (seedTaperTangent d) (seedTaperLog Γ) k q *
          f k q + seedTaperDir (seedTaperTangent d) f k q) k q := by
    unfold seedTaperTail
    rw [mul_inv_cancel_left₀ hU0.ne']
    refine h5.trans (intervalIntegral.integral_congr fun s hs ↦ ?_)
    have hs' := ordConnected_Ioo.uIcc_subset (W.start_mem k) hq.1.1 hs
    have hm : (((s, q.1.2), q.2) : Lift) ∈ W.dom k := ⟨⟨hs', hq.1.2⟩, mem_univ _⟩
    have h7 := seedTaperDir_mul hU hf (seedTaperTangent d) hm
    have h8 := h.dir_root (seedTaperTangent d) hm
    rw [← h.dir_log (seedTaperTangent d) hm] at h8
    refine h7.trans ?_
    rw [h8]
    ring
  have h9 := h.dir_root d hq
  rw [← h.dir_log d hq] at h9
  have h10 := (tail_eq h hf hq).symm
  rw [h9]
  linear_combination (exp := 1) (seedTaperRoot Γ k q)⁻¹ * h6 -
    seedTaperDir d (seedTaperLog Γ) k q * h10 +
      (d.1.1 * f k q + seedTaperTail W Γ (fun k q ↦
        seedTaperDir (seedTaperTangent d) (seedTaperLog Γ) k q * f k q +
          seedTaperDir (seedTaperTangent d) f k q) k q -
        (seedTaperRoot Γ k q)⁻¹ * seedTaperDir d (seedTaperLog Γ) k q *
          (seedTaperPrim (fun k q ↦ seedTaperRoot Γ k q * f k q) k q -
            seedTaperAtStart W (seedTaperPrim fun k q ↦ seedTaperRoot Γ k q * f k q) k q)) *
        (mul_inv_cancel₀ hU0.ne')

/-- The potential of a velocity `R̂₀ f` divided by `R̂₀` belongs to the class. -/
theorem SeedTaperClass.tail (hf : SeedTaperClass W f) (h : SeedTaperGap W Γ) :
    SeedTaperClass W (seedTaperTail W Γ f) := by
  intro n
  induction n generalizing f with
  | zero => exact (hf 0).tail_zero h (hf.reg.tail h)
  | succ n ih =>
    refine ((hf 0).tail_zero h (hf.reg.tail h)).succ_of_dir fun d ↦ ?_
    have h1 : SeedTaperClass W fun k q ↦
        seedTaperDir (seedTaperTangent d) (seedTaperLog Γ) k q * f k q +
          seedTaperDir (seedTaperTangent d) f k q :=
      ((h.log_class.dir _).mul hf).add (hf.dir _)
    exact ((((hf.const_mul (c := fun _ ↦ d.1.1) (C := |d.1.1|) fun _ ↦ le_rfl) n).sub
      ((h.log_class.dir d n).mul (ih hf))).add (ih h1)).congr
        fun k q hq ↦ hf.reg.dir_tail h d hq

/-- The radial derivative of the potential is the integrand. -/
theorem SeedTaperReg.dir_radial_root_mul_tail (hf : SeedTaperReg W f) (h : SeedTaperGap W Γ)
    {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperDir ((1, 0), 0) (fun k q ↦ seedTaperRoot Γ k q * seedTaperTail W Γ f k q) k q =
      seedTaperRoot Γ k q * f k q := by
  have h1 := h.dir_root ((1, 0), 0) hq
  rw [← h.dir_log ((1, 0), 0) hq] at h1
  rw [seedTaperDir_mul h.root_class.reg (hf.tail h) _ hq, h1, hf.dir_tail h _ hq]
  have h2 : seedTaperTail W Γ (fun k q ↦
      seedTaperDir (seedTaperTangent ((1, 0), 0)) (seedTaperLog Γ) k q * f k q +
        seedTaperDir (seedTaperTangent ((1, 0), 0)) f k q) k q = 0 := by
    have h3 : seedTaperTangent ((1, 0), 0) = 0 := rfl
    simp only [seedTaperTail, h3, seedTaperDir, map_zero, zero_mul, add_zero, mul_zero,
      intervalIntegral.integral_zero]
  rw [h2]
  ring

end NLW
