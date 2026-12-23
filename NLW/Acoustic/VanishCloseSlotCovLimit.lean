module

public import NLW.Scalar.FrozenSequence
public import NLW.Scalar.FreeFrequency
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

import all NLW.Scalar.FrozenSequence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frozen pairing with a row error which is not small

Lemma 8.9, the integration by parts in time. The metrics of the finite-scale system are compared
with smooth functions of the limiting carrier variables, and this comparison leaves a row error
which is bounded by the accuracy of the approximation but does not tend to zero along the sequence.
The pairing is therefore estimated at one scale, with the row error in the bound. The test is a
matrix of quantized scalar symbols in the slow variables, with coefficients depending on the fast
angle.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => L² →L[ℂ] L²
local notation "PairOp" => Pair →L[ℂ] Pair
local notation "⟪" u ", " v "⟫" => inner ℂ u v
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)

/-- The operator on pairs with a given matrix of entries, as a bounded linear map of
the entries. -/
@[expose] def slotCovMatrixOp : (Fin 2 → Fin 2 → Op) →L[ℂ] PairOp :=
  ∑ i, ∑ j, ((ContinuousLinearMap.compL ℂ Pair L² Pair
      ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 2 ↦ L²).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ L²) i))).comp
    ((ContinuousLinearMap.compL ℂ Pair L² L²).flip (PiLp.proj 2 (fun _ : Fin 2 ↦ L²) j))).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ Op) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ Fin 2 → Op) i))

theorem slotCovMatrixOp_apply (A : Fin 2 → Fin 2 → Op) (u : Pair) (i : Fin 2) :
    slotCovMatrixOp A u i = ∑ j, A i j (u j) := by
  fin_cases i <;> simp [slotCovMatrixOp, Fin.sum_univ_two]

section Principal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The derivative of the tested quadratic form when the generator acts on the solution as
a given vector `v`. -/
private theorem hasDerivAt_slotCov_quadratic {H : ℝ → ℝ} {Y : ℝ → E} {Q : ℝ → E →L[ℂ] E}
    {T R : E →L[ℂ] E} {F v : E} {t H' : ℝ} (hH : HasDerivAt H H' t) (hH₀ : H t ≠ 0)
    (hY : HasDerivAt Y ((H t)⁻¹ • v + F) t) (hQ : HasDerivAt Q ((H t)⁻¹ • T + R) t) :
    HasDerivAt (fun s ↦ ⟪Y s, H s • Q s (Y s)⟫)
      (⟪Y t, T (Y t) + Q t v⟫ + ⟪v, Q t (Y t)⟫ +
        ⟪Y t, H' • Q t (Y t) + H t • R (Y t) + H t • Q t F⟫ + ⟪F, H t • Q t (Y t)⟫) t := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hQr : HasDerivAt (fun s ↦ (Q s).restrictScalars ℝ)
      (((H t)⁻¹ • T + R).restrictScalars ℝ) t := restrict.hasFDerivAt.comp_hasDerivAt t hQ
  have h_app : HasDerivAt (fun s ↦ Q s (Y s))
      (((H t)⁻¹ • T + R) (Y t) + Q t ((H t)⁻¹ • v + F)) t := hQr.clm_apply hY
  refine (hY.inner ℂ (hH.smul h_app)).congr_deriv ?_
  have hT : ((H t)⁻¹ • T + R) (Y t) = (H t)⁻¹ • T (Y t) + R (Y t) := rfl
  have hleft : ⟪(H t)⁻¹ • v, H t • Q t (Y t)⟫ = ⟪v, Q t (Y t)⟫ := by
    rw [inner_smul_left_eq_smul, ← inner_smul_right_eq_smul, smul_smul,
      inv_mul_cancel₀ hH₀, one_smul]
  have hQscale : Q t ((H t)⁻¹ • v) = (H t)⁻¹ • Q t v :=
    map_smul ((Q t).restrictScalars ℝ) _ _
  change ⟪Y t, H t • (((H t)⁻¹ • T + R) (Y t) + Q t ((H t)⁻¹ • v + F)) + H' • Q t (Y t)⟫ +
    ⟪(H t)⁻¹ • v + F, H t • Q t (Y t)⟫ = _
  simp only [hT, map_add, hQscale, smul_add, smul_smul, mul_inv_cancel₀ hH₀, one_smul,
    inner_add_left, inner_add_right, hleft]
  abel

/-- The integration by parts for a tested solution which vanishes at both ends. The
generator enters only through the vectors `v` and `w`, and only real parts are used. -/
private theorem abs_re_integral_slotCov_principal_le {a b : ℝ} (hab : a ≤ b) {H H' : ℝ → ℝ}
    {Y F v w l : ℝ → E} {Q T R : ℝ → E →L[ℂ] E} {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hH : ∀ t ∈ uIcc a b, HasDerivAt H (H' t) t) (hH₀ : ∀ t ∈ uIcc a b, H t ≠ 0)
    (hY : ∀ t ∈ uIcc a b, HasDerivAt Y ((H t)⁻¹ • v t + F t) t)
    (hQ : ∀ t ∈ uIcc a b, HasDerivAt Q ((H t)⁻¹ • T t + R t) t)
    (hw : ∀ t ∈ uIcc a b, (⟪Q t (Y t), v t⟫).re = (⟪w t, Y t⟫).re) (hYa : Y a = 0) (hYb : Y b = 0)
    (hh : ∀ t ∈ Ioc a b, |H t| ≤ δ ∧ |H' t| ≤ δ) (hq : ∀ t ∈ Ioc a b, ‖Q t‖ ≤ M ∧ ‖R t‖ ≤ M)
    (hHm : AEStronglyMeasurable H (μ[a,b])) (hHm' : AEStronglyMeasurable H' (μ[a,b]))
    (hQm : AEStronglyMeasurable Q (μ[a,b])) (hRm : AEStronglyMeasurable R (μ[a,b]))
    (hY₂ : MemLp Y 2 (μ[a,b])) (hF₂ : MemLp F 2 (μ[a,b])) (hl₂ : MemLp l 2 (μ[a,b])) :
    let D := fun t ↦ T t (Y t) + w t + Q t (v t) - l t
    MemLp D 2 (μ[a,b]) → |(∫ t in a..b, ⟪Y t, l t⟫).re| ≤ lpNorm Y 2 (μ[a,b]) *
      (lpNorm D 2 (μ[a,b]) + 2 * δ * M * (lpNorm Y 2 (μ[a,b]) + lpNorm F 2 (μ[a,b]))) := by
  intro D hD
  have hb {G : ℝ → E →L[ℂ] E} {k : ℝ → ℝ} (hk : ∀ t ∈ Ioc a b, |k t| ≤ δ)
      (hG : ∀ t ∈ Ioc a b, ‖G t‖ ≤ M) (hkm : AEStronglyMeasurable k (μ[a,b]))
      (hGm : AEStronglyMeasurable G (μ[a,b])) {f : ℝ → E} (hf : MemLp f 2 (μ[a,b])) :
      MemLp (fun t ↦ k t • G t (f t)) 2 (μ[a,b]) ∧
        lpNorm (fun t ↦ k t • G t (f t)) 2 (μ[a,b]) ≤ δ * M * lpNorm f 2 (μ[a,b]) := by
    refine memLp_lpNorm_le_of_bound hf (hkm.smul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hGm.prodMk hf.aestronglyMeasurable))) (mul_nonneg hδ hM) fun t ht ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hk t ht) (((G t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hG t ht) (norm_nonneg _))) (norm_nonneg _) hδ
  obtain ⟨h₁, b₁⟩ := hb (fun t ht ↦ (hh t ht).2) (fun t ht ↦ (hq t ht).1) hHm' hQm hY₂
  obtain ⟨h₂, b₂⟩ := hb (fun t ht ↦ (hh t ht).1) (fun t ht ↦ (hq t ht).2) hHm hRm hY₂
  obtain ⟨h₃, b₃⟩ := hb (fun t ht ↦ (hh t ht).1) (fun t ht ↦ (hq t ht).1) hHm hQm hF₂
  obtain ⟨h₄, b₄⟩ := hb (fun t ht ↦ (hh t ht).1) (fun t ht ↦ (hq t ht).1) hHm hQm hY₂
  let err := D + (((fun t ↦ H' t • Q t (Y t)) + fun t ↦ H t • R t (Y t)) + fun t ↦ H t • Q t (F t))
  have hs := (h₁.add h₂).add h₃
  have herr : MemLp err 2 (μ[a,b]) := hD.add hs
  obtain ⟨hi₁, -⟩ := interval_inner_bound hab hY₂ hl₂
  obtain ⟨hi₂, bi₂⟩ := interval_inner_bound hab hY₂ herr
  obtain ⟨hi₃, bi₃⟩ := interval_inner_bound hab hF₂ h₄
  have hd t (ht : t ∈ uIcc a b) : HasDerivAt (fun s ↦ (⟪Y s, H s • Q s (Y s)⟫).re)
      (Complex.reCLM (⟪Y t, l t⟫ + ⟪Y t, err t⟫ + ⟪F t, H t • Q t (Y t)⟫)) t := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slotCov_quadratic (hH t ht)
      (hH₀ t ht) (hY t ht) (hQ t ht))).congr_deriv ?_
    have h₁ : (⟪v t, Q t (Y t)⟫).re = (⟪Y t, w t⟫).re := by
      rw [← inner_conj_symm, Complex.conj_re, hw t ht, ← inner_conj_symm (w t), Complex.conj_re]
    simp only [err, D, Pi.add_apply, inner_add_right, inner_sub_right, Complex.reCLM_apply,
      Complex.add_re, Complex.sub_re, h₁]
    ring
  have hi := (hi₁.add hi₂).add hi₃
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Complex.reCLM.integrable_comp hi.1 |> fun h ↦ ⟨h, Complex.reCLM.integrable_comp hi.2⟩)
  have hi₁₂ : IntervalIntegrable (fun t ↦ ⟪Y t, l t⟫ + ⟪Y t, err t⟫) volume a b := hi₁.add hi₂
  rw [Complex.reCLM.intervalIntegral_comp_comm hi, intervalIntegral.integral_add hi₁₂ hi₃,
    intervalIntegral.integral_add hi₁ hi₂, hYa, hYb, inner_zero_left, inner_zero_left, sub_self,
    Complex.reCLM_apply, Complex.add_re, Complex.add_re] at hft
  have heq : (∫ t in a..b, ⟪Y t, l t⟫).re =
      -(∫ t in a..b, ⟪Y t, err t⟫).re - (∫ t in a..b, ⟪F t, H t • Q t (Y t)⟫).re := by
    linarith
  have hn : lpNorm err 2 (μ[a,b]) ≤ lpNorm D 2 (μ[a,b]) +
      ((δ * M * lpNorm Y 2 (μ[a,b]) + δ * M * lpNorm Y 2 (μ[a,b])) +
        δ * M * lpNorm F 2 (μ[a,b])) :=
    (lpNorm_add_le hD (by norm_num)).trans (add_le_add le_rfl
      ((lpNorm_add_le (h₁.add h₂) (by norm_num)).trans
        (add_le_add ((lpNorm_add_le h₁ (by norm_num)).trans (add_le_add b₁ b₂)) b₃)))
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add ((Complex.abs_re_le_norm _).trans
    (bi₂.trans (mul_le_mul_of_nonneg_left hn lpNorm_nonneg)))
    ((Complex.abs_re_le_norm _).trans
      (bi₃.trans (mul_le_mul_of_nonneg_left b₄ lpNorm_nonneg)))).trans_eq ?_
  ring

end Principal

/-- Lemma 8.9: the pairing of a solution of `U' = H⁻¹ v + F` with a vector `l` is bounded by the row
error `Q_θ U + w + Q v - l` and by terms carrying the scale. Here `Q` is a matrix of quantized
symbols `A i j` with coefficients `R i j` at the fast angle `θ' = H⁻¹`. For `v = A U + r` one takes
`w = A^* Q U + Q^* r`, so `v` may contain a part which is not a function of `U`. The constant
depends only on the bounds of the coefficients, of the operators and of their slow derivatives. -/
theorem abs_re_integral_slotCov_pairing_le {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {a b h δ η : ℝ}, a ≤ b → 0 < h → 0 ≤ δ → 0 ≤ η →
      let H t := h * Real.exp (-δ * t)
      (∀ t ∈ Ioc a b, H t ≤ η) →
      ∀ {θ : ℝ → ℝ} {R : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {A A' : Fin 2 → Fin 2 → ℝ → Op}
        {U F v w l : ℝ → Pair},
      (∀ t, HasDerivAt θ (H t)⁻¹ t) → (∀ i j, ContDiff ℝ 1 fun t ↦ R t i j) →
      (∀ t i j, ‖R t i j‖ ≤ r) →
      (∀ i j, ∀ t ∈ uIcc a b, HasDerivAt (A i j) (A' i j t) t ∧ ContinuousAt (A' i j) t) →
      (∀ i j t, ‖A i j t‖ ≤ C ∧ ‖A' i j t‖ ≤ C) →
      U a = 0 → U b = 0 →
      (∀ t ∈ uIcc a b, HasDerivAt U ((H t)⁻¹ • v t + F t) t) →
      MemLp U 2 (μ[a,b]) → MemLp F 2 (μ[a,b]) → MemLp l 2 (μ[a,b]) →
      let Q t := slotCovMatrixOp fun i j ↦ R (θ t) i j • A i j t
      let T t := slotCovMatrixOp fun i j ↦ deriv (fun s ↦ R s i j) (θ t) • A i j t
      (∀ t ∈ uIcc a b, (⟪Q t (U t), v t⟫).re = (⟪w t, U t⟫).re) →
      let e t := T t (U t) + w t + Q t (v t) - l t
      MemLp e 2 (μ[a,b]) →
      |(∫ t in a..b, ⟪U t, l t⟫).re| ≤ lpNorm U 2 (μ[a,b]) * (lpNorm e 2 (μ[a,b]) +
        (1 + δ) * η * M * (lpNorm U 2 (μ[a,b]) + lpNorm F 2 (μ[a,b]))) := by
  let W := slotCovMatrixOp
  let m := ‖W‖ * (r * C)
  have hm : 0 ≤ m := by positivity
  refine ⟨2 * m, by positivity, ?_⟩
  intro a b h δ η hab hh hδ hη H hHη θ R A A' U F v w l hθ hR hRb hA hAb hUa hUb hU hU₂ hF₂ hl₂
    Q T hw e he
  have hH (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hHd (t : ℝ) : HasDerivAt H (-δ * H t) t := by
    refine ((((hasDerivAt_id t).const_mul (-δ)).exp).const_mul h).congr_deriv ?_
    change h * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (h * Real.exp (-δ * t))
    ring
  have hHc : Continuous H := by fun_prop
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ t).continuousAt
  let q (t : ℝ) : Fin 2 → Fin 2 → Op := fun i j ↦ R (θ t) i j • A i j t
  let qs (t : ℝ) : Fin 2 → Fin 2 → Op := fun i j ↦ R (θ t) i j • A' i j t
  let qf (t : ℝ) : Fin 2 → Fin 2 → Op := fun i j ↦ deriv (fun s ↦ R s i j) (θ t) • A i j t
  have hqd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt q ((H t)⁻¹ • qf t + qs t) t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have h₁ : HasDerivAt (fun s ↦ R (θ s) i j) ((H t)⁻¹ • deriv (fun s ↦ R s i j) (θ t)) t :=
      (((hR i j).differentiable (by simp) (θ t)).hasDerivAt).scomp t (hθ t)
    refine (h₁.smul (hA i j t ht).1).congr_deriv ?_
    change R (θ t) i j • A' i j t + ((H t)⁻¹ • deriv (fun s ↦ R s i j) (θ t)) • A i j t =
      (H t)⁻¹ • (deriv (fun s ↦ R s i j) (θ t) • A i j t) + R (θ t) i j • A' i j t
    rw [smul_assoc, add_comm]
  have hQd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt Q ((H t)⁻¹ • T t + W (qs t)) t := by
    have h := (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hqd t ht)
    rw [map_add, map_smul] at h
    exact h
  have hsm {B : Fin 2 → Fin 2 → ℝ → Op} (hB : ∀ i j t, ‖B i j t‖ ≤ C) (t : ℝ) :
      ‖W fun i j ↦ R (θ t) i j • B i j t‖ ≤ m := by
    refine (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    rw [norm_smul]
    exact mul_le_mul (hRb _ i j) (hB i j t) (norm_nonneg _) hr
  have hsub : Ioc a b ⊆ uIcc a b := Ioc_subset_Icc_self.trans Icc_subset_uIcc
  have hQc : ContinuousOn Q (Ioc a b) := fun t ht ↦
    (hQd t (hsub ht)).continuousAt.continuousWithinAt
  have hsc : ContinuousOn (fun t ↦ W (qs t)) (Ioc a b) := fun t ht ↦ by
    refine (W.continuous.continuousAt.comp (f := qs) (continuousAt_pi.mpr fun i ↦
      continuousAt_pi.mpr fun j ↦ ?_)).continuousWithinAt
    exact ((hR i j).continuous.comp hθc).continuousAt.smul (hA i j t (hsub ht)).2
  have hbound := abs_re_integral_slotCov_principal_le (δ := (1 + δ) * η) (M := m) hab
    (by positivity) hm (fun t _ ↦ hHd t) (fun t _ ↦ (hH t).ne') hU hQd hw hUa hUb
    (fun t ht ↦ by
      have h₁ := hHη t ht
      have h₂ := mul_nonneg hδ hη
      have h₃ := mul_le_mul_of_nonneg_left h₁ hδ
      rw [abs_of_pos (hH t), neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hδ (hH t).le)]
      constructor <;> linarith)
    (fun t _ ↦ ⟨hsm (fun i j t ↦ (hAb i j t).1) t, hsm (fun i j t ↦ (hAb i j t).2) t⟩)
    hHc.aestronglyMeasurable (continuous_const.mul hHc).aestronglyMeasurable
    (hQc.aestronglyMeasurable measurableSet_Ioc) (hsc.aestronglyMeasurable measurableSet_Ioc)
    hU₂ hF₂ hl₂ he
  exact hbound.trans_eq (by ring)

end NLW
