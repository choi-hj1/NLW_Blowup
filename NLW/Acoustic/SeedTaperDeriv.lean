module

public import NLW.Acoustic.SeedTaperClass
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives in the class of the logarithmic layer

Section 4.2: the class is closed under derivatives in fixed directions, and a family belongs to it
as soon as its values and its first derivatives do, order by order. The second statement is the
induction used for the radial integral operators of the layer recursion.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K} {f g : K → Lift → ℝ} {n : ℕ}

private theorem fderiv_shift {k : K} {v : ℝ × ℝ}
    (h : ∀ q ∈ W.dom k, f k (q.1, q.2 + v) = f k q) {q : Lift} (hq : q ∈ W.dom k) :
    fderiv ℝ (f k) (q.1, q.2 + v) = fderiv ℝ (f k) q := by
  have h1 : (fun p : Lift ↦ f k (p + (0, v))) =ᶠ[𝓝 q] f k := by
    filter_upwards [(W.isOpen_dom k).mem_nhds hq] with p hp
    have h2 : p + (0, v) = (p.1, p.2 + v) := Prod.ext (add_zero _) rfl
    rw [h2]
    exact h p hp
  have h3 := h1.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h3
  have h2 : q + (0, v) = (q.1, q.2 + v) := Prod.ext (add_zero _) rfl
  rwa [h2] at h3

theorem SeedTaperReg.dir (h : SeedTaperReg W f) (d : Lift) :
    SeedTaperReg W (seedTaperDir d f) := by
  refine ⟨fun k ↦ ?_, fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
  · exact ((h.smooth k).fderiv_of_isOpen (W.isOpen_dom k) (m := ∞) (by simp)).clm_apply
      contDiffOn_const
  · have h1 : ∀ q ∈ W.dom k, f k (q.1, q.2 + (2 * Real.pi, 0)) = f k q := fun q hq ↦ by
      have h2 : q.2 + (2 * Real.pi, 0) = (q.2.1 + 2 * Real.pi, q.2.2) :=
        Prod.ext rfl (add_zero _)
      rw [h2]
      exact h.per₁ k q.1 hq.1 q.2.2 q.2.1
    have h3 := fderiv_shift h1 (q := (z, (s, t))) ⟨hz, mem_univ _⟩
    have h2 : ((s, t) : ℝ × ℝ) + (2 * Real.pi, 0) = (s + 2 * Real.pi, t) :=
      Prod.ext rfl (add_zero _)
    rw [h2] at h3
    exact DFunLike.congr_fun h3 d
  · have h1 : ∀ q ∈ W.dom k, f k (q.1, q.2 + (0, 2 * Real.pi)) = f k q := fun q hq ↦ by
      have h2 : q.2 + (0, 2 * Real.pi) = (q.2.1, q.2.2 + 2 * Real.pi) :=
        Prod.ext (add_zero _) rfl
      rw [h2]
      exact h.per₂ k q.1 hq.1 q.2.1 q.2.2
    have h3 := fderiv_shift h1 (q := (z, (s, t))) ⟨hz, mem_univ _⟩
    have h2 : ((s, t) : ℝ × ℝ) + (0, 2 * Real.pi) = (s, t + 2 * Real.pi) :=
      Prod.ext (add_zero _) rfl
    rw [h2] at h3
    exact DFunLike.congr_fun h3 d

/-- One order of derivatives is lost by a derivative in a fixed direction. -/
theorem SeedTaperJets.dir (h : SeedTaperJets W (n + 1) f) (d : Lift) :
    SeedTaperJets W n (seedTaperDir d f) := by
  obtain ⟨hr, C, hC, b, hb⟩ := h
  refine ⟨hr.dir d, ‖d‖ * C, by positivity, b, fun k q hq j hj ↦ ?_⟩
  have hopen := W.isOpen_dom k
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (f k)) q :=
    (hr.contDiffAt hq).fderiv_right (m := ∞) (by simp)
  have h2 : ‖ContinuousLinearMap.apply ℝ ℝ d‖ ≤ ‖d‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ by
      rw [mul_comm]
      exact L.le_opNorm d
  have h3 := (ContinuousLinearMap.apply ℝ ℝ d).norm_iteratedFDeriv_comp_left (n := j) h1 (by simp)
  change ‖iteratedFDeriv ℝ j (ContinuousLinearMap.apply ℝ ℝ d ∘ fderiv ℝ (f k)) q‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv] at h3
  refine h3.trans ?_
  rw [mul_assoc]
  exact mul_le_mul h2 (hb k q hq (j + 1) (Nat.succ_le_succ hj)) (norm_nonneg _) (norm_nonneg _)

theorem SeedTaperClass.dir (h : SeedTaperClass W f) (d : Lift) :
    SeedTaperClass W (seedTaperDir d f) := fun n ↦ (h (n + 1)).dir d

theorem seedTaperDir_congr (he : ∀ k, EqOn (g k) (f k) (W.dom k)) (d : Lift) (k : K) :
    EqOn (seedTaperDir d g k) (seedTaperDir d f k) (W.dom k) := fun q hq ↦ by
  have h1 : g k =ᶠ[𝓝 q] f k := (he k).eventuallyEq_of_mem ((W.isOpen_dom k).mem_nhds hq)
  exact DFunLike.congr_fun h1.fderiv_eq d

theorem seedTaperDir_add (hf : SeedTaperReg W f) (hg : SeedTaperReg W g) (d : Lift) {k : K}
    {q : Lift} (hq : q ∈ W.dom k) : seedTaperDir d (fun k q ↦ f k q + g k q) k q =
      seedTaperDir d f k q + seedTaperDir d g k q :=
  DFunLike.congr_fun (fderiv_fun_add (hf.differentiableAt hq) (hg.differentiableAt hq)) d

theorem seedTaperDir_sub (hf : SeedTaperReg W f) (hg : SeedTaperReg W g) (d : Lift) {k : K}
    {q : Lift} (hq : q ∈ W.dom k) : seedTaperDir d (fun k q ↦ f k q - g k q) k q =
      seedTaperDir d f k q - seedTaperDir d g k q :=
  DFunLike.congr_fun (fderiv_fun_sub (hf.differentiableAt hq) (hg.differentiableAt hq)) d

theorem seedTaperDir_mul (hf : SeedTaperReg W f) (hg : SeedTaperReg W g) (d : Lift) {k : K}
    {q : Lift} (hq : q ∈ W.dom k) : seedTaperDir d (fun k q ↦ f k q * g k q) k q =
      seedTaperDir d f k q * g k q + f k q * seedTaperDir d g k q := by
  have h := DFunLike.congr_fun (fderiv_fun_mul (hf.differentiableAt hq) (hg.differentiableAt hq)) d
  refine h.trans ?_
  change f k q * fderiv ℝ (g k) q d + g k q * fderiv ℝ (f k) q d = _
  unfold seedTaperDir
  ring

theorem seedTaperDir_const_mul (hf : SeedTaperReg W f) (c : K → ℝ) (d : Lift) {k : K}
    {q : Lift} (hq : q ∈ W.dom k) : seedTaperDir d (fun k q ↦ c k * f k q) k q =
      c k * seedTaperDir d f k q :=
  DFunLike.congr_fun (fderiv_const_mul (hf.differentiableAt hq) (c k)) d

theorem seedTaperDir_const (c : K → ℝ) (d : Lift) (k : K) (q : Lift) :
    seedTaperDir d (fun k _ ↦ c k) k q = 0 := by
  simp only [seedTaperDir, fderiv_fun_const, zero_apply]

theorem seedTaperDir_add_dir (d e : Lift) (f : K → Lift → ℝ) (k : K) (q : Lift) :
    seedTaperDir (d + e) f k q = seedTaperDir d f k q + seedTaperDir e f k q :=
  map_add (fderiv ℝ (f k) q) d e

theorem seedTaperDir_smul_dir (c : ℝ) (d : Lift) (f : K → Lift → ℝ) (k : K) (q : Lift) :
    seedTaperDir (c • d) f k q = c * seedTaperDir d f k q :=
  map_smul (fderiv ℝ (f k) q) c d

private def liftVec (i : Fin 5) : Lift :=
  ![((1, (0, 0)), (0, 0)), ((0, (1, 0)), (0, 0)), ((0, (0, 1)), (0, 0)), ((0, (0, 0)), (1, 0)),
    ((0, (0, 0)), (0, 1))] i

private def liftDual (i : Fin 5) : Lift →L[ℝ] ℝ :=
  let F := ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
  let S := ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
  let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let b := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let c := ContinuousLinearMap.fst ℝ ℝ ℝ
  let e := ContinuousLinearMap.snd ℝ ℝ ℝ
  ![a.comp F, c.comp (b.comp F), e.comp (b.comp F), c.comp S, e.comp S] i

private theorem lift_functional_eq_sum (L : Lift →L[ℝ] ℝ) :
    L = ∑ i, L (liftVec i) • liftDual i := by
  ext <;> simp [liftVec, liftDual, Fin.sum_univ_five] <;> rfl

/-- Order by order, a family belongs to the class if its values and its
directional derivatives do. -/
theorem SeedTaperJets.succ_of_dir (h0 : SeedTaperJets W 0 f)
    (hd : ∀ d, SeedTaperJets W n (seedTaperDir d f)) : SeedTaperJets W (n + 1) f := by
  obtain ⟨hr, C, hC, b, hb⟩ := h0
  choose _ D hD e he using fun i ↦ hd (liftVec i)
  refine ⟨hr, C + ∑ i, ‖liftDual i‖ * D i, by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (norm_nonneg (liftDual i)) (hD i)
    linarith only [this, hC], b + ∑ i, e i, fun k q hq j hj ↦ ?_⟩
  have hw := W.one_le_wt hq
  have hw0 := zero_le_one.trans hw
  have hS : 0 ≤ ∑ i, ‖liftDual i‖ * D i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hD i)
  cases j with
  | zero =>
    refine (hb k q hq 0 le_rfl).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hS) (pow_le_pow_right₀ hw (Nat.le_add_right _ _))
      (pow_nonneg hw0 _) (add_nonneg hC hS)
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    have h1 : fderiv ℝ (f k) = fun q ↦ ∑ i, seedTaperDir (liftVec i) f k q • liftDual i :=
      funext fun q ↦ lift_functional_eq_sum _
    let Φ (i : Fin 5) : ℝ →L[ℝ] (Lift →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (liftDual i)
    have hΦ (i : Fin 5) : ‖Φ i‖ ≤ ‖liftDual i‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
        change ‖x • liftDual i‖ ≤ _
        rw [norm_smul, mul_comm]
    have hs (i : Fin 5) : ContDiffAt ℝ ∞ (seedTaperDir (liftVec i) f k) q :=
      (hr.dir (liftVec i)).contDiffAt hq
    have h2 (i : Fin 5) : ContDiffAt ℝ (j : ℕ∞ω) (Φ i ∘ seedTaperDir (liftVec i) f k) q :=
      ((Φ i).contDiff.contDiffAt.comp q (hs i)).of_le (by simp)
    have h3 : fderiv ℝ (f k) = ∑ i, Φ i ∘ seedTaperDir (liftVec i) f k := by
      rw [h1]
      funext p
      rw [Finset.sum_apply]
      rfl
    rw [h3, iteratedFDeriv_sum_apply (fun i _ ↦ h2 i)]
    refine (norm_sum_le _ _).trans ?_
    have h4 (i : Fin 5) : ‖iteratedFDeriv ℝ j (Φ i ∘ seedTaperDir (liftVec i) f k) q‖ ≤
        ‖liftDual i‖ * D i * W.wt q ^ (b + ∑ i, e i) := by
      refine ((Φ i).norm_iteratedFDeriv_comp_left (n := j) (hs i) (by simp)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul (hΦ i) ((he i k q hq j (Nat.le_of_succ_le_succ hj)).trans ?_)
        (norm_nonneg _) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_add_left _ _))) (hD i)
    refine (Finset.sum_le_sum fun i _ ↦ h4 i).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (pow_nonneg hw0 _)

end NLW
