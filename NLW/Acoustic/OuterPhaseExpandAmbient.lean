module

public import NLW.Acoustic.OuterPhaseTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The description of a profile without waves from its ambient derivatives

Theorem 2 (Section 6.4). The small terms of the expansions of the phase are compositions `F (L q +
b)` of functions with bounded derivatives and of affine maps, which contain the rapid angles. Their
first two derivatives in the directions `(t, r, v)`, with `v` measured at radius `J`, give the
description `OuterPhaseLeading` without waves. The bounds are asked in all directions `v` of the
ambient space, also normal to the sphere.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- The size of a direction `(t, r, v)`. -/
@[expose] def outerPhaseExpandSize (t r : ℝ) (v : Space) : ℝ := |t| + |r| + ‖v‖

theorem outerPhaseExpandSize_nonneg (t r : ℝ) (v : Space) : 0 ≤ outerPhaseExpandSize t r v := by
  unfold outerPhaseExpandSize
  positivity

/-- The first two derivatives of `E` at the point `p` are at most `b₁` and `b₂` in the directions
`(t, r, v)`, with `v` measured at radius `J`. -/
structure OuterPhaseExpandJet (J b₁ b₂ : ℝ) (E : Profile → ℝ) (p : Profile) : Prop where
  regular : ContDiffAt ℝ 2 E p
  first : ∀ (t r : ℝ) (v : Space),
    |fderiv ℝ E p (t, r, J⁻¹ • v)| ≤ b₁ * outerPhaseExpandSize t r v
  second : ∀ (t r t' r' : ℝ) (v v' : Space),
    |outerPhaseSecond E p (t, r, J⁻¹ • v) (t', r', J⁻¹ • v')| ≤
      b₂ * (outerPhaseExpandSize t r v * outerPhaseExpandSize t' r' v')

namespace OuterPhaseExpandJet

variable {J b₁ b₂ c₁ c₂ : ℝ} {E F : Profile → ℝ} {p : Profile}

theorem mono (h : OuterPhaseExpandJet J b₁ b₂ E p) (h₁ : b₁ ≤ c₁) (h₂ : b₂ ≤ c₂) :
    OuterPhaseExpandJet J c₁ c₂ E p := by
  refine ⟨h.regular, fun t r v ↦ (h.first t r v).trans ?_, fun t r t' r' v v' ↦
    (h.second t r t' r' v v').trans ?_⟩
  · exact mul_le_mul_of_nonneg_right h₁ (outerPhaseExpandSize_nonneg _ _ _)
  · exact mul_le_mul_of_nonneg_right h₂
      (mul_nonneg (outerPhaseExpandSize_nonneg _ _ _) (outerPhaseExpandSize_nonneg _ _ _))

theorem congr (h : OuterPhaseExpandJet J b₁ b₂ E p) (he : F =ᶠ[𝓝 p] E) :
    OuterPhaseExpandJet J b₁ b₂ F p := by
  refine ⟨h.regular.congr_of_eventuallyEq he, fun t r v ↦ ?_, fun t r t' r' v v' ↦ ?_⟩
  · rw [he.fderiv_eq]
    exact h.first t r v
  · rw [outerPhaseSecond, he.fderiv.fderiv_eq]
    exact h.second t r t' r' v v'

theorem add (h : OuterPhaseExpandJet J b₁ b₂ E p) (h' : OuterPhaseExpandJet J c₁ c₂ F p) :
    OuterPhaseExpandJet J (b₁ + c₁) (b₂ + c₂) (fun q ↦ E q + F q) p := by
  refine ⟨h.regular.add h'.regular, fun t r v ↦ ?_, fun t r t' r' v v' ↦ ?_⟩
  · rw [fderiv_fun_add (h.regular.differentiableAt (by simp)) (h'.regular.differentiableAt (by simp)),
      add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.first t r v) (h'.first t r v))
  · rw [outerPhaseSecond_add h.regular h'.regular, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.second t r t' r' v v') (h'.second t r t' r' v v'))

theorem zero (J : ℝ) (p : Profile) : OuterPhaseExpandJet J 0 0 (fun _ ↦ 0) p := by
  refine ⟨contDiffAt_const, fun t r v ↦ ?_, fun t r t' r' v v' ↦ ?_⟩
  · simp
  · simp [outerPhaseSecond]

theorem sum {ι : Type*} (s : Finset ι) {b₁ b₂ : ι → ℝ} {E : ι → Profile → ℝ}
    (h : ∀ i ∈ s, OuterPhaseExpandJet J (b₁ i) (b₂ i) (E i) p) :
    OuterPhaseExpandJet J (∑ i ∈ s, b₁ i) (∑ i ∈ s, b₂ i) (fun q ↦ ∑ i ∈ s, E i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OuterPhaseExpandJet.zero J p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem const_mul (h : OuterPhaseExpandJet J b₁ b₂ E p) (c : ℝ) :
    OuterPhaseExpandJet J (|c| * b₁) (|c| * b₂) (fun q ↦ c * E q) p := by
  have he : fderiv ℝ (fun q ↦ c * E q) =ᶠ[𝓝 p] fun q ↦ c • fderiv ℝ E q :=
    (h.regular.eventually (by simp)).mono fun q hq ↦
      fderiv_const_mul (hq.differentiableAt (by simp)) c
  have hd : DifferentiableAt ℝ (fderiv ℝ E) p :=
    (h.regular.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨contDiffAt_const.mul h.regular, fun t r v ↦ ?_, fun t r t' r' v v' ↦ ?_⟩
  · rw [he.eq_of_nhds, smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.first t r v) (abs_nonneg c)
  · rw [outerPhaseSecond, he.fderiv_eq, fderiv_fun_const_smul hd]
    change |c * outerPhaseSecond E p _ _| ≤ _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.second t r t' r' v v') (abs_nonneg c)

/-- The derivatives of a product, one factor of which is a bounded function. -/
theorem mul {A : ℝ} (h : OuterPhaseExpandJet J b₁ b₂ E p) (h' : OuterPhaseExpandJet J c₁ c₂ F p)
    {B : ℝ} (hA : |E p| ≤ A) (hB : |F p| ≤ B) (hb : 0 ≤ b₁) (hc : 0 ≤ c₁) :
    OuterPhaseExpandJet J (A * c₁ + B * b₁) (A * c₂ + B * b₂ + 2 * (b₁ * c₁))
      (fun q ↦ E q * F q) p := by
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans hA
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans hB
  have hE := h.regular.differentiableAt (by simp)
  have hF := h'.regular.differentiableAt (by simp)
  have he : fderiv ℝ (fun q ↦ E q * F q) =ᶠ[𝓝 p] fun q ↦ E q • fderiv ℝ F q + F q • fderiv ℝ E q := by
    filter_upwards [h.regular.eventually (by simp), h'.regular.eventually (by simp)] with q h₁ h₂
    exact fderiv_fun_mul (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  have hdE : DifferentiableAt ℝ (fderiv ℝ E) p :=
    (h.regular.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (h'.regular.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨h.regular.mul h'.regular, fun t r v ↦ ?_, fun t r t' r' v v' ↦ ?_⟩
  · rw [he.eq_of_nhds]
    change |E p * fderiv ℝ F p _ + F p * fderiv ℝ E p _| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul hA (h'.first t r v) (abs_nonneg _) hA₀)
      (mul_le_mul hB (h.first t r v) (abs_nonneg _) hB₀)
  · have hN := outerPhaseExpandSize_nonneg t r v
    have hN' := outerPhaseExpandSize_nonneg t' r' v'
    set e : Profile := (t, r, J⁻¹ • v)
    set e' : Profile := (t', r', J⁻¹ • v')
    have hsec : outerPhaseSecond (fun q ↦ E q * F q) p e e' =
        E p * outerPhaseSecond F p e e' + fderiv ℝ E p e * fderiv ℝ F p e' +
          (F p * outerPhaseSecond E p e e' + fderiv ℝ F p e * fderiv ℝ E p e') := by
      have hd := (hE.hasFDerivAt.smul hdF.hasFDerivAt).add (hF.hasFDerivAt.smul hdE.hasFDerivAt)
      rw [outerPhaseSecond, he.fderiv_eq]
      exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hd.fderiv) e)) e'
    rw [hsec]
    have k₁ : |E p * outerPhaseSecond F p e e'| ≤
        A * (c₂ * (outerPhaseExpandSize t r v * outerPhaseExpandSize t' r' v')) := by
      rw [abs_mul]
      exact mul_le_mul hA (h'.second t r t' r' v v') (abs_nonneg _) hA₀
    have k₂ : |F p * outerPhaseSecond E p e e'| ≤
        B * (b₂ * (outerPhaseExpandSize t r v * outerPhaseExpandSize t' r' v')) := by
      rw [abs_mul]
      exact mul_le_mul hB (h.second t r t' r' v v') (abs_nonneg _) hB₀
    have k₃ : |fderiv ℝ E p e * fderiv ℝ F p e'| ≤
        b₁ * outerPhaseExpandSize t r v * (c₁ * outerPhaseExpandSize t' r' v') := by
      rw [abs_mul]
      exact mul_le_mul (h.first t r v) (h'.first t' r' v') (abs_nonneg _) (mul_nonneg hb hN)
    have k₄ : |fderiv ℝ F p e * fderiv ℝ E p e'| ≤
        c₁ * outerPhaseExpandSize t r v * (b₁ * outerPhaseExpandSize t' r' v') := by
      rw [abs_mul]
      exact mul_le_mul (h'.first t r v) (h.first t' r' v') (abs_nonneg _) (mul_nonneg hc hN)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k₁ k₃))
      ((abs_add_le _ _).trans (add_le_add k₂ k₄))).trans_eq ?_)
    ring

/-- The description without waves: the first derivatives are at most `ε η / 2` and the second ones
at most `η / 2`, for `0 ≤ ε ≤ 1` and `J ≥ 1`. -/
theorem leading {ι : Type*} {ε η κ : ℝ} {n : UnitSphere} {w : ι → OuterPhaseWave}
    (h : OuterPhaseExpandJet J (ε * (η / 2)) (η / 2) E (0, κ, (n : Space))) (hJ : 1 ≤ J)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η) : OuterPhaseLeading J ε η 0 0 ∅ w E κ n := by
  have hεη : 0 ≤ ε * η := mul_nonneg hε hη
  have hεη₁ : ε * η ≤ η := mul_le_of_le_one_left hη hε₁
  refine ⟨h.regular, ?_, fun t v _ ↦ ?_, fun t r t' r' v _ ↦ ?_, fun Y e hY he ↦ ?_⟩
  · have h₁ := h.first 0 1 0
    simp only [smul_zero, outerPhaseExpandSize, abs_zero, abs_one, norm_zero, zero_add, add_zero,
      mul_one] at h₁
    rw [sub_zero]
    linarith only [h₁, hεη, hεη₁, hη]
  · have h₁ := h.first t 0 v
    simp only [outerPhaseExpandSize, abs_zero, add_zero] at h₁
    rw [Finset.sum_empty, mul_zero, sub_zero]
    have hN : 0 ≤ |t| + ‖v‖ := by positivity
    have h₂ := mul_le_mul_of_nonneg_right (show ε * (η / 2) ≤ ε * η by linarith only [hεη]) hN
    exact h₁.trans h₂
  · have h₁ := h.second t r t' r' v 0
    simp only [smul_zero, outerPhaseExpandSize, norm_zero, add_zero] at h₁
    rw [Finset.sum_empty, zero_mul, zero_mul, zero_add, sub_zero]
    refine h₁.trans ?_
    have hN : 0 ≤ (|t| + |r| + ‖v‖) * (|t'| + |r'|) := by positivity
    calc _ ≤ η * ((|t| + |r| + ‖v‖) * (|t'| + |r'|)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hη]) hN
      _ = _ := by ring
  · have h₁ := h.second 0 0 0 0 Y e
    have h₂ := h.first 0 0 (n : Space)
    simp only [outerPhaseExpandSize, abs_zero, zero_add] at h₁
    simp only [outerPhaseExpandSize, abs_zero, zero_add, norm_eq_of_mem_sphere, mul_one] at h₂
    have hN : 0 ≤ ‖Y‖ * ‖e‖ := by positivity
    rw [Finset.sum_empty, sub_zero, inner_outerPhase_hessian h.regular hY he]
    have h₃ : J⁻¹ ^ 2 * ⟪Y, e⟫_ℝ * fderiv ℝ E (0, κ, (n : Space)) (0, 0, (n : Space)) =
        J⁻¹ * ⟪Y, e⟫_ℝ * fderiv ℝ E (0, κ, (n : Space)) (0, 0, J⁻¹ • (n : Space)) := by
      have h₄ : ((0, 0, J⁻¹ • (n : Space)) : Profile) = J⁻¹ • ((0, 0, (n : Space)) : Profile) := by simp
      rw [h₄, map_smul, smul_eq_mul]
      ring
    have h₅ : |J⁻¹ ^ 2 * ⟪Y, e⟫_ℝ * fderiv ℝ E (0, κ, (n : Space)) (0, 0, (n : Space))| ≤
        ‖Y‖ * ‖e‖ * (ε * (η / 2)) := by
      rw [h₃, abs_mul, abs_mul]
      refine mul_le_mul ?_ h₂ (abs_nonneg _) hN
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hJ))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hJ)).trans
        (abs_real_inner_le_norm _ _)
    refine (abs_sub _ _).trans ((add_le_add h₁ h₅).trans ?_)
    calc _ = (η / 2 + ε * η / 2) * (‖Y‖ * ‖e‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hεη₁]) hN

end OuterPhaseExpandJet

/-- The composition of a function with bounded first two derivatives and an affine map whose linear
part has size `c` in the directions `(t, r, v)`. -/
theorem outerPhaseExpandJet_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J b₁ b₂ c : ℝ} {F : V → ℝ} (L : Profile →L[ℝ] V) (b : V) {p : Profile} (hc : 0 ≤ c)
    (hb₂ : 0 ≤ b₂) (hF : ContDiffAt ℝ 2 F (L p + b))
    (h₁ : ‖fderiv ℝ F (L p + b)‖ ≤ b₁) (h₂ : ‖fderiv ℝ (fderiv ℝ F) (L p + b)‖ ≤ b₂)
    (hL : ∀ (t r : ℝ) (v : Space), ‖L (t, r, J⁻¹ • v)‖ ≤ c * outerPhaseExpandSize t r v) :
    OuterPhaseExpandJet J (b₁ * c) (b₂ * c ^ 2) (fun q ↦ F (L q + b)) p := by
  have hA (q : Profile) : HasFDerivAt (fun q ↦ L q + b) L q := L.hasFDerivAt.add_const b
  have hcont : ContinuousAt (fun q ↦ L q + b) p := (hA p).continuousAt
  have he : fderiv ℝ (fun q ↦ F (L q + b)) =ᶠ[𝓝 p] fun q ↦ (fderiv ℝ F (L q + b)).comp L := by
    filter_upwards [hcont.eventually (hF.eventually (by simp))] with q hq
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp q (hA q)).fderiv
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) (L p + b) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨hF.comp p (L.contDiff.contDiffAt.add contDiffAt_const), fun t r v ↦ ?_,
    fun t r t' r' v v' ↦ ?_⟩
  · rw [he.eq_of_nhds, ContinuousLinearMap.comp_apply, mul_assoc]
    exact ((fderiv ℝ F (L p + b)).le_opNorm _).trans
      (mul_le_mul h₁ (hL t r v) (norm_nonneg _) ((norm_nonneg _).trans h₁))
  · set e : Profile := (t, r, J⁻¹ • v)
    set e' : Profile := (t', r', J⁻¹ • v')
    have hsec : outerPhaseSecond (fun q ↦ F (L q + b)) p e e' =
        fderiv ℝ (fderiv ℝ F) (L p + b) (L e) (L e') := by
      have hd : HasFDerivAt (fun q ↦ fderiv ℝ F (L q + b)) _ p :=
        hdF.hasFDerivAt.comp p (hA p)
      have hd' := (ContinuousLinearMap.compL ℝ Profile V ℝ).flip L |>.hasFDerivAt.comp p hd
      rw [outerPhaseSecond, he.fderiv_eq]
      exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hd'.fderiv) e)) e'
    rw [hsec, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have hN := outerPhaseExpandSize_nonneg t r v
    calc _ ≤ b₂ * (c * outerPhaseExpandSize t r v) * (c * outerPhaseExpandSize t' r' v') := by
          gcongr
          · exact hL t r v
          · exact hL t' r' v'
      _ = _ := by ring

end NLW
