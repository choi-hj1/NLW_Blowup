module

public import NLW.Acoustic.SeedTaperModel
public import NLW.Angular.LayerTaper
public import NLW.Angular.LayerLogEndpoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions with the weight of the leading velocity

Section 4.2. All derivatives of a product of the leading velocity with a function of the class are
bounded by the leading velocity times a power of the weight. At radii below `-M log(1/ε) + c`, the
leading velocity times a power of the weight is at most a constant times `ε^p` for every `0 ≤ p <
M/sup Γ`. Radial translates of smooth functions with bounded derivatives, such as the cutoffs,
belong to the algebra. The leading velocity is `R̂₀` ((4.11)).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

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

/-- The jets of a function at one point from its value and the jets of its
directional derivatives in finitely many directions. -/
theorem exists_seedTaper_jet_succ : ∃ M ≥ (1 : ℝ), ∃ D : Fin 5 → Lift,
    ∀ {F : Lift → ℝ} {q : Lift} {n : ℕ} {X : ℝ}, 0 ≤ X → ContDiffAt ℝ ∞ F q → |F q| ≤ X →
      (∀ i, LayerMovingJetLE n q (fun p ↦ fderiv ℝ F p (D i)) X) →
      LayerMovingJetLE (n + 1) q F (M * X) := by
  have hS : 0 ≤ ∑ i, ‖liftDual i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine ⟨1 + ∑ i, ‖liftDual i‖, le_add_of_nonneg_right hS, liftVec, ?_⟩
  intro F q n X hX hF h0 hd j hj
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact h0.trans (le_mul_of_one_le_left hX (le_add_of_nonneg_right hS))
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    let Φ (i : Fin 5) : ℝ →L[ℝ] (Lift →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (liftDual i)
    have hΦ (i : Fin 5) : ‖Φ i‖ ≤ ‖liftDual i‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
        change ‖x • liftDual i‖ ≤ _
        rw [norm_smul, mul_comm]
    have hs (i : Fin 5) : ContDiffAt ℝ ∞ (fun p ↦ fderiv ℝ F p (liftVec i)) q :=
      (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h2 (i : Fin 5) : ContDiffAt ℝ (j : ℕ∞ω) (Φ i ∘ fun p ↦ fderiv ℝ F p (liftVec i)) q :=
      ((Φ i).contDiff.contDiffAt.comp q (hs i)).of_le (by simp)
    have h3 : fderiv ℝ F = ∑ i, Φ i ∘ fun p ↦ fderiv ℝ F p (liftVec i) := by
      funext p
      rw [Finset.sum_apply]
      exact lift_functional_eq_sum _
    rw [h3, iteratedFDeriv_sum_apply (fun i _ ↦ h2 i)]
    refine (norm_sum_le _ _).trans ?_
    have h4 (i : Fin 5) : ‖iteratedFDeriv ℝ j (Φ i ∘ fun p ↦ fderiv ℝ F p (liftVec i)) q‖ ≤
        ‖liftDual i‖ * X := by
      refine ((Φ i).norm_iteratedFDeriv_comp_left (n := j) (hs i) (by simp)).trans ?_
      exact mul_le_mul (hΦ i) (hd i j (Nat.le_of_succ_le_succ hj)) (norm_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum fun i _ ↦ h4 i).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hX

variable {ι K : Type*} {W : SeedTaperWindow K} {f Γ : K → Lift → ℝ}

/-- All jets of `R̂₀ f` are bounded by `R̂₀` times a power of the weight. -/
theorem SeedTaperClass.exists_root_mul_jet (hf : SeedTaperClass W f) (h : SeedTaperGap W Γ)
    (n : ℕ) : ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ k, ∀ q ∈ W.dom k,
      LayerMovingJetLE n q (fun q ↦ seedTaperRoot Γ k q * f k q)
        (C * (seedTaperRoot Γ k q * W.wt q ^ b)) := by
  obtain ⟨M, hM, D, hstep⟩ := exists_seedTaper_jet_succ
  have hzero {f : K → Lift → ℝ} (hf : SeedTaperClass W f) : ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ k,
      ∀ q ∈ W.dom k, |seedTaperRoot Γ k q * f k q| ≤ C * (seedTaperRoot Γ k q * W.wt q ^ b) := by
    obtain ⟨C, hC, b, hb⟩ := (hf 0).exists_abs_le
    refine ⟨C, hC, b, fun k q hq ↦ ?_⟩
    rw [abs_mul, abs_of_pos (h.root_pos hq), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb k q hq) (h.root_pos hq).le
  induction n generalizing f with
  | zero =>
    obtain ⟨C, hC, b, hb⟩ := hzero hf
    refine ⟨C, hC, b, fun k q hq j hj ↦ ?_⟩
    obtain rfl := Nat.le_zero.mp hj
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hb k q hq
  | succ n ih =>
    obtain ⟨C, hC, b, hb⟩ := hzero hf
    have hd (i : Fin 5) : SeedTaperClass W fun k q ↦
        seedTaperDir (D i) (seedTaperLog Γ) k q * f k q + seedTaperDir (D i) f k q :=
      ((h.log_class.dir _).mul hf).add (hf.dir _)
    choose E hE e he using fun i ↦ ih (hd i)
    have hS : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ ↦ hE i
    refine ⟨M * (C + ∑ i, E i), mul_nonneg (zero_le_one.trans hM) (add_nonneg hC hS),
      b + ∑ i, e i, fun k q hq ↦ ?_⟩
    have hw := W.one_le_wt hq
    have hw0 := zero_le_one.trans hw
    have hr := h.root_pos hq
    have hX : 0 ≤ (C + ∑ i, E i) * (seedTaperRoot Γ k q * W.wt q ^ (b + ∑ i, e i)) := by positivity
    have hle {c : ℝ} {m : ℕ} (hc : 0 ≤ c) (hcC : c ≤ C + ∑ i, E i) (hm : m ≤ b + ∑ i, e i) :
        c * (seedTaperRoot Γ k q * W.wt q ^ m) ≤
          (C + ∑ i, E i) * (seedTaperRoot Γ k q * W.wt q ^ (b + ∑ i, e i)) :=
      mul_le_mul hcC (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hm) hr.le)
        (mul_nonneg hr.le (pow_nonneg hw0 _)) (add_nonneg hC hS)
    rw [mul_assoc]
    refine hstep hX ((h.root_class.reg.mul hf.reg).contDiffAt hq)
      ((hb k q hq).trans (hle hC (le_add_of_nonneg_right hS) (Nat.le_add_right _ _))) fun i ↦ ?_
    have h1 : (fun p ↦ fderiv ℝ (fun q ↦ seedTaperRoot Γ k q * f k q) p (D i)) =ᶠ[𝓝 q]
        fun p ↦ seedTaperRoot Γ k p * (seedTaperDir (D i) (seedTaperLog Γ) k p * f k p +
          seedTaperDir (D i) f k p) := by
      filter_upwards [(W.isOpen_dom k).mem_nhds hq] with p hp
      have h2 := seedTaperDir_mul h.root_class.reg hf.reg (D i) hp
      have h3 := h.dir_root (D i) hp
      rw [← h.dir_log (D i) hp] at h3
      refine h2.trans ?_
      rw [h3]
      ring
    intro j hj
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h1 j).eq_of_nhds]
    exact (he i k q hq j hj).trans (hle (hE i)
      ((Finset.single_le_sum (fun i _ ↦ hE i) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left hC))
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (Nat.le_add_left _ _)))

/-- Below the logarithmic radius `-M log(1/ε) + c` the leading velocity absorbs every power of the
weight and is at most `ε^p` for `p < M/sup Γ` (Section 4.2). -/
theorem SeedTaperGap.exists_root_mul_wt_le_rpow (h : SeedTaperGap W Γ) {D M p c : ℝ} (hD : 0 < D)
    (hΓ : ∀ k, ∀ q ∈ W.dom k, Γ k q ≤ D) (hM : 0 < M) (hp : 0 ≤ p) (hpM : p < M / D) (_hc : 0 ≤ c)
    (b : ℕ) : ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ k, ∀ q ∈ W.dom k,
      q.1.1 ≤ -M * Real.log ε⁻¹ + c → seedTaperRoot Γ k q * W.wt q ^ b ≤ C * ε ^ p := by
  obtain ⟨C₁, hC₁, h₁⟩ := h.exists_root_mul_wt_le b
  obtain ⟨C₂, hC₂, h₂⟩ := exists_bound_layer_tail b 0 p M D c hM hD
    (by simpa only [zero_add] using hpM)
  let δ := Real.exp (-(c / M))
  have hδ : 0 < δ := Real.exp_pos _
  have hhi := W.hi_pos
  refine ⟨C₁ * (δ ^ p)⁻¹ + (1 + W.hi) ^ b * C₂ + 1, by positivity, fun {ε} hε hε₁ k q hq hr ↦ ?_⟩
  have hεp : 0 ≤ ε ^ p := Real.rpow_nonneg hε.le _
  have hpos := h.root_pos hq
  have hw := W.one_le_wt hq
  rcases le_total q.1.1 0 with h0 | h0
  · have h3 := h₂ hε hε₁ (h.pos hq) (hΓ k q hq) h0 hr
    rw [neg_zero, Real.rpow_zero, one_mul, Real.rpow_natCast] at h3
    have h4 : seedTaperRoot Γ k q * W.wt q ^ b ≤
        (1 + W.hi) ^ b * ((1 + |q.1.1|) ^ b * Real.exp (q.1.1 / Γ k q)) := by
      have h5 : W.wt q ^ b ≤ (1 + W.hi) ^ b * (1 + |q.1.1|) ^ b := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (zero_le_one.trans hw) (W.wt_le q) _
      calc
        _ ≤ Real.exp (q.1.1 / Γ k q) * ((1 + W.hi) ^ b * (1 + |q.1.1|) ^ b) :=
          mul_le_mul (layer_root_le_exp (h.pos hq)) h5 (by positivity) (Real.exp_pos _).le
        _ = _ := by ring
    refine (h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hεp
    have : 0 ≤ C₁ * (δ ^ p)⁻¹ := by positivity
    linarith only [this]
  · have h3 : δ ≤ ε := by
      rw [← Real.exp_log hε]
      apply Real.exp_le_exp.mpr
      rw [Real.log_inv] at hr
      have h4 : M * Real.log ε ≥ -c := by linarith only [hr, h0]
      rw [neg_le, div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ hM]
      linarith only [h4]
    refine (h₁ k q hq).trans ?_
    have h4 : δ ^ p ≤ ε ^ p := Real.rpow_le_rpow hδ.le h3 hp
    have h5 : 0 < δ ^ p := Real.rpow_pos_of_pos hδ _
    calc
      C₁ = C₁ * (δ ^ p)⁻¹ * δ ^ p := by rw [mul_assoc, inv_mul_cancel₀ h5.ne', mul_one]
      _ ≤ C₁ * (δ ^ p)⁻¹ * ε ^ p := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have : 0 ≤ (1 + W.hi) ^ b * C₂ := by positivity
        linarith only [this]) hεp

/-- Translates of a function with bounded derivatives belong to the algebra of
the layer. -/
theorem SeedTaperAtlas.Good.translate (A : SeedTaperAtlas ι K) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ r, |iteratedDeriv n φ r| ≤ C) (s : ι → ℝ) :
    A.Good fun k q ↦ φ (q.1.1 - s (A.base k)) := by
  refine ⟨?_, A.global_radial fun i r ↦ φ (r - s i)⟩
  have hreg {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : SeedTaperReg A.toSeedTaperWindow
      fun k q ↦ φ (q.1.1 - s (A.base k)) :=
    ⟨fun k ↦ (hφ.comp (contDiff_fst.fst.sub contDiff_const)).contDiffOn, fun _ _ _ _ _ ↦ rfl,
      fun _ _ _ _ _ ↦ rfl⟩
  intro n
  induction n generalizing φ with
  | zero =>
    obtain ⟨C, hC⟩ := hb 0
    refine seedTaperJets_zero_of_abs_le (hreg hφ) (le_max_right C 0) 0 fun k q _ ↦ ?_
    rw [pow_zero, mul_one]
    have h1 := hC (q.1.1 - s (A.base k))
    rw [iteratedDeriv_zero] at h1
    exact h1.trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨C, hC⟩ := hb 0
    have hz : SeedTaperJets A.toSeedTaperWindow 0 fun k q ↦ φ (q.1.1 - s (A.base k)) := by
      refine seedTaperJets_zero_of_abs_le (hreg hφ) (le_max_right C 0) 0 fun k q _ ↦ ?_
      rw [pow_zero, mul_one]
      have h1 := hC (q.1.1 - s (A.base k))
      rw [iteratedDeriv_zero] at h1
      exact h1.trans (le_max_left _ _)
    have hd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have h2 := ih hd fun m ↦ by
      obtain ⟨C, hC⟩ := hb (m + 1)
      exact ⟨C, fun r ↦ by rw [← iteratedDeriv_succ']; exact hC r⟩
    refine hz.succ_of_dir fun d ↦ ((seedTaperClass_const (W := A.toSeedTaperWindow)
      (c := fun _ : K ↦ d.1.1) (C := |d.1.1|) fun _ ↦ le_rfl) n |>.mul h2).congr fun k q _ ↦ ?_
    have h3 : HasFDerivAt (fun q : Lift ↦ q.1.1 - s (A.base k))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))) q :=
      (hasFDerivAt_fst.comp q hasFDerivAt_fst).sub_const _
    have h4 := ((hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q h3).fderiv
    refine (DFunLike.congr_fun h4 d).trans ?_
    exact mul_comm _ _

end NLW
