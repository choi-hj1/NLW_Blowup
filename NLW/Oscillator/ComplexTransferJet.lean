module

public import NLW.Oscillator.HillComplex

import NLW.Oscillator.LinearEvolution
import NLW.Oscillator.LinearParameter
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Frequency variation of the incoming complex Hill transfer

For a continuous real potential, the frequency derivative of the incoming amplitude
pair solves a forced linear ODE with zero initial data.
-/

public section

open Set
open scoped Topology

namespace NLW

variable {W : ℝ → ℝ} {u a b t : ℝ}

private theorem continuous_free_phase :
    Continuous (fun p : ℝ × ℝ => 2 * ((p.1 : ℂ) * Complex.I * p.2)) :=
  continuous_const.mul (((Complex.ofRealCLM.continuous.comp continuous_fst).mul
    continuous_const).mul (Complex.ofRealCLM.continuous.comp continuous_snd))

private theorem continuousOn_freeCoeffGenerator (hW : Continuous W) :
    ContinuousOn (fun p : ℝ × ℝ => freeCoeffGenerator W p.1 p.2) {p | 0 < p.1} := by
  apply continuousOn_clm_apply.mpr
  intro z
  have hscalar : ContinuousOn (fun p : ℝ × ℝ => (W p.2 : ℂ) / (2 * (p.1 : ℂ)))
      {p | 0 < p.1} :=
    (Complex.ofRealCLM.continuous.comp (hW.comp continuous_snd)).continuousOn.div
      (continuous_const.mul (Complex.ofRealCLM.continuous.comp continuous_fst)).continuousOn
      (fun p hp => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hp)))
  simp only [freeCoeffGenerator_apply]
  exact ((hscalar.mul continuousOn_const).mul
    (continuousOn_const.add (continuous_free_phase.neg.cexp.continuousOn.const_mul z.2))).prodMk
    ((hscalar.neg.mul continuousOn_const).mul
      ((continuous_free_phase.cexp.continuousOn.const_mul z.1).add continuousOn_const))

private theorem continuousOn_freeCoeffGeneratorDu (hW : Continuous W) :
    ContinuousOn (fun p : ℝ × ℝ => freeCoeffGeneratorDu W p.1 p.2) {p | 0 < p.1} := by
  apply continuousOn_clm_apply.mpr
  intro z
  have hinv : ContinuousOn (fun p : ℝ × ℝ => -(p.1⁻¹)) {p | 0 < p.1} :=
    (continuous_fst.continuousOn.inv₀ fun _ hp => ne_of_gt hp).neg
  have hscalar : ContinuousOn (fun p : ℝ × ℝ => W p.2 / (2 * p.1)) {p | 0 < p.1} :=
    (hW.comp continuous_snd).continuousOn.div (continuous_fst.const_mul 2).continuousOn
      (fun _ hp => (mul_pos two_pos hp).ne')
  have htime : Continuous (fun p : ℝ × ℝ => 2 * (p.2 : ℂ)) :=
    (Complex.ofRealCLM.continuous.comp continuous_snd).const_mul 2
  simp only [freeCoeffGeneratorDu_apply]
  exact (hinv.smul ((continuousOn_clm_apply.mp (continuousOn_freeCoeffGenerator hW)) z)).add
    (hscalar.smul (((htime.mul_const z.2).mul continuous_free_phase.neg.cexp).continuousOn.prodMk
      ((htime.mul_const z.1).mul continuous_free_phase.cexp).continuousOn))

private theorem hasDerivAt_of_variation_forward
    {L L₁ : ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)} {Y : ℝ → ℝ → ℂ × ℂ}
    {Z : ℝ → ℂ × ℂ} {y₀ : ℂ × ℂ}
    (hu : 0 < u) (hab : a ≤ b)
    (hL : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) {p | 0 < p.1})
    (hL₁ : ContinuousOn (fun p : ℝ × ℝ => L₁ p.1 p.2) {p | 0 < p.1})
    (hL' : ∀ v > 0, ∀ s, HasDerivAt (fun w => L w s) (L₁ v s) v)
    (hY₀ : ∀ v > 0, Y v a = y₀) (hZ₀ : Z a = 0)
    (hY : ∀ v > 0, ∀ s, HasDerivAt (Y v) (L v s (Y v s)) s)
    (hZ : ∀ s, HasDerivAt Z (L u s (Z s) + L₁ u s (Y u s)) s) :
    HasDerivAt (fun v => Y v b) (Z b) u := by
  have hhalf : 0 < u / 2 := half_pos hu
  have huI : u ∈ Ioo (u / 2) (u + 1) := ⟨half_lt_self hu, lt_add_one u⟩
  have hsub : Icc (u / 2) (u + 1) ×ˢ Icc a b ⊆ {p : ℝ × ℝ | 0 < p.1} :=
    fun _ hp => hhalf.trans_le hp.1.1
  refine (tendstoUniformlyOn_slope_and_hasDerivAt_of_linear hab huI
    (g := fun _ _ => 0) (g₁ := fun _ _ => 0)
    (hL.mono hsub) continuousOn_const (hL₁.mono hsub) continuousOn_const
    (fun v hv s _ => hL' v (hhalf.trans hv.1) s)
    (fun _ _ _ _ => hasDerivAt_const _ _)
    (fun v hv => HasDerivAt.continuousOn (fun s _ => hY v (hhalf.trans_le hv.1) s))
    (fun v hv => hY₀ v (hhalf.trans_le hv.1)) ?_
    (HasDerivAt.continuousOn (fun s _ => hZ s)) hZ₀ ?_).2 b ⟨hab, le_rfl⟩
  · intro v hv s _
    rw [add_zero]
    exact hY v (hhalf.trans_le hv.1) s
  · intro s _
    rw [add_zero]
    exact hZ s

/-- The actual first frequency derivative of the incoming complex amplitude pair. -/
noncomputable def hillComplexCoeffsDu (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a t : ℝ) : ℂ × ℂ :=
  deriv (fun v => hillComplexCoeffs v hW a t) u

private theorem hillComplexCoeffsDu_spec (hW : Continuous W) (hu : 0 < u) :
    hillComplexCoeffsDu u hW a a = 0 ∧
      (∀ s, HasDerivAt (fun v => hillComplexCoeffs v hW a s) (hillComplexCoeffsDu u hW a s) u) ∧
      ∀ s, HasDerivAt (hillComplexCoeffsDu u hW a)
        (freeCoeffGenerator W u s (hillComplexCoeffsDu u hW a s) +
          freeCoeffGeneratorDu W u s (hillComplexCoeffs u hW a s)) s := by
  let Y (v : ℝ) := hillComplexCoeffs v hW a
  have hY₀ (v : ℝ) (hv : 0 < v) : Y v a = (1, 0) := hill_complex_coeffs_initial hW hv.ne'
  have hY (v : ℝ) (hv : 0 < v) (s : ℝ) :
      HasDerivAt (Y v) (freeCoeffGenerator W v s (Y v s)) s :=
    hasDerivAt_hillComplexCoeffs hW hv.ne'
  have hL := continuousOn_freeCoeffGenerator hW
  have hL₁ := continuousOn_freeCoeffGeneratorDu hW
  have hslice : Continuous (fun s : ℝ => (u, s)) := continuous_const.prodMk continuous_id
  have hforcing : Continuous (fun s => freeCoeffGeneratorDu W u s (Y u s)) :=
    (hL₁.comp_continuous hslice (fun _ => hu)).clm_apply
      (continuous_iff_continuousAt.mpr fun s => (hY u hu s).continuousAt)
  obtain ⟨Z, ⟨hZ₀, hZ⟩, _⟩ :=
    existsUnique_global_affine_ode (hL.comp_continuous hslice (fun _ => hu)) hforcing a 0
  have hvar (s : ℝ) : HasDerivAt (fun v => Y v s) (Z s) u := by
    rcases le_total a s with has | hsa
    · exact hasDerivAt_of_variation_forward hu has hL hL₁
        (fun v hv t => hasDerivAt_freeCoeffGenerator W hv.ne' t) hY₀ hZ₀ hY hZ
    · have hflip : Continuous (fun p : ℝ × ℝ => (p.1, -p.2)) :=
        continuous_fst.prodMk continuous_snd.neg
      have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, -p.2)) {p | 0 < p.1} {p | 0 < p.1} :=
        fun _ hp => hp
      have h := hasDerivAt_of_variation_forward (a := -a) (b := -s)
        (L := fun v t => -freeCoeffGenerator W v (-t))
        (L₁ := fun v t => -freeCoeffGeneratorDu W v (-t))
        (Y := fun v t => Y v (-t)) (Z := fun t => Z (-t))
        hu (neg_le_neg hsa) (hL.comp hflip.continuousOn hmaps).neg
        (hL₁.comp hflip.continuousOn hmaps).neg
        (fun v hv t => (hasDerivAt_freeCoeffGenerator W hv.ne' (-t)).neg)
        (fun v hv => by simpa only [neg_neg] using hY₀ v hv)
        (by simpa only [neg_neg] using hZ₀)
        (fun v hv t => by
          simpa only [Function.comp_def, neg_one_smul, neg_apply] using
            (hY v hv (-t)).scomp t (hasDerivAt_neg' (x := t)))
        (fun t => by
          simpa only [Function.comp_def, neg_one_smul, neg_add, neg_apply] using
            (hZ (-t)).scomp t (hasDerivAt_neg' (x := t)))
      simpa only [neg_neg] using h
  have heq : hillComplexCoeffsDu u hW a = Z :=
    funext fun s => (hvar s).deriv
  rw [heq]
  exact ⟨hZ₀, hvar, hZ⟩

/-- The incoming state is frequency independent, so its variation starts at zero. -/
@[simp] theorem hill_complex_coeffs_du_initial (hW : Continuous W) (hu : 0 < u) :
    hillComplexCoeffsDu u hW a a = 0 :=
  (hillComplexCoeffsDu_spec hW hu).1

/-- The incoming amplitude pair is differentiable at every positive real frequency. -/
theorem hasDerivAt_hillComplexCoeffs_freq (hW : Continuous W) (hu : 0 < u) :
    HasDerivAt (fun v => hillComplexCoeffs v hW a t) (hillComplexCoeffsDu u hW a t) u :=
  (hillComplexCoeffsDu_spec hW hu).2.1 t

/-- Time evolution of the frequency derivative, with forcing from the differentiated generator. -/
theorem hasDerivAt_hillComplexCoeffsDu_time (hW : Continuous W) (hu : 0 < u) :
    HasDerivAt (hillComplexCoeffsDu u hW a)
      (freeCoeffGenerator W u t (hillComplexCoeffsDu u hW a t) +
        freeCoeffGeneratorDu W u t (hillComplexCoeffs u hW a t)) t :=
  (hillComplexCoeffsDu_spec hW hu).2.2 t

/-- The outgoing transfer pair has the frequency derivative computed by the variation ODE. -/
theorem hasDerivAt_hillComplexTransfer_freq (hW : Continuous W) (hu : 0 < u) :
    HasDerivAt (fun v => (transferA v (hillTransfer v hW a b), transferB v (hillTransfer v hW a b)))
      (hillComplexCoeffsDu u hW a b) u := by
  apply (hasDerivAt_hillComplexCoeffs_freq hW hu).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact (hill_complex_coeffs_eq_transfer hW (mem_Ioi.mp hv).ne').symm

/-- The transmitted amplitude has the first component of the variation as its derivative. -/
theorem hasDerivAt_hillTransferA_freq (hW : Continuous W) (hu : 0 < u) :
    HasDerivAt (fun v => transferA v (hillTransfer v hW a b))
      (hillComplexCoeffsDu u hW a b).1 u := by
  exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt u
    (hasDerivAt_hillComplexTransfer_freq hW hu)

/-- The reflected amplitude has the second component of the variation as its derivative. -/
theorem hasDerivAt_hillTransferB_freq (hW : Continuous W) (hu : 0 < u) :
    HasDerivAt (fun v => transferB v (hillTransfer v hW a b))
      (hillComplexCoeffsDu u hW a b).2 u := by
  exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt u
    (hasDerivAt_hillComplexTransfer_freq hW hu)

end NLW
