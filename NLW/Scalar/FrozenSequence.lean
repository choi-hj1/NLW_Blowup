module

public import NLW.Scalar.CircleFrozen
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Frozen covariance from a sequence of forced evolutions

The factor multiplying the tested quadratic form cancels the fast scale in
both the evolution and the test derivative. The remaining terms are controlled
by products of time-`L²` norms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "⟪" u ", " v "⟫" => inner ℂ u v
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)
local notation "Op" => E →L[ℂ] E

/-- Differentiate the tested quadratic form, moving the fast generator in
the first slot onto the test by its adjoint. -/
theorem hasDerivAt_frozen_quadratic {H : ℝ → ℝ} {Y : ℝ → E} {Q : ℝ → Op}
    {A T R : Op} {F : E} {t H' : ℝ} (hH : HasDerivAt H H' t) (hH₀ : H t ≠ 0)
    (hY : HasDerivAt Y ((H t)⁻¹ • A (Y t) + F) t)
    (hQ : HasDerivAt Q ((H t)⁻¹ • T + R) t) :
    HasDerivAt (fun s ↦ ⟪Y s, H s • Q s (Y s)⟫)
      (⟪Y t, T (Y t) + A.adjoint (Q t (Y t)) + Q t (A (Y t))⟫ +
        ⟪Y t, H' • Q t (Y t) + H t • R (Y t) + H t • Q t F⟫ +
        ⟪F, H t • Q t (Y t)⟫) t := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hQr : HasDerivAt (fun s ↦ (Q s).restrictScalars ℝ)
      (((H t)⁻¹ • T + R).restrictScalars ℝ) t :=
    restrict.hasFDerivAt.comp_hasDerivAt t hQ
  have h_app : HasDerivAt (fun s ↦ Q s (Y s))
      (((H t)⁻¹ • T + R) (Y t) + Q t ((H t)⁻¹ • A (Y t) + F)) t :=
    hQr.clm_apply hY
  refine (hY.inner ℂ (hH.smul h_app)).congr_deriv ?_
  have hT : ((H t)⁻¹ • T + R) (Y t) = (H t)⁻¹ • T (Y t) + R (Y t) := rfl
  have hleft : ⟪(H t)⁻¹ • A (Y t), H t • Q t (Y t)⟫ =
      ⟪Y t, A.adjoint (Q t (Y t))⟫ := by
    rw [inner_smul_left_eq_smul, ← inner_smul_right_eq_smul, smul_smul,
      inv_mul_cancel₀ hH₀, one_smul, ContinuousLinearMap.adjoint_inner_right]
  have hQscale : Q t ((H t)⁻¹ • A (Y t)) = (H t)⁻¹ • Q t (A (Y t)) :=
    map_smul ((Q t).restrictScalars ℝ) _ _
  change ⟪Y t, H t • (((H t)⁻¹ • T + R) (Y t) +
    Q t ((H t)⁻¹ • A (Y t) + F)) + H' • Q t (Y t)⟫ +
    ⟪(H t)⁻¹ • A (Y t) + F, H t • Q t (Y t)⟫ = _
  simp only [hT, map_add, hQscale, smul_add, smul_smul, mul_inv_cancel₀ hH₀, one_smul,
    inner_add_left, inner_add_right, hleft]
  abel

omit [CompleteSpace E] in
private theorem interval_inner_bound {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E}
    (hf : MemLp f 2 (μ[a,b])) (hg : MemLp g 2 (μ[a,b])) :
    IntervalIntegrable (fun t ↦ ⟪f t, g t⟫) volume a b ∧
      ‖∫ t in a..b, ⟪f t, g t⟫‖ ≤ lpNorm f 2 (μ[a,b]) * lpNorm g 2 (μ[a,b]) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪f t, g t⟫) (μ[a,b]) :=
    continuous_inner.comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hprod : Integrable (fun t ↦ ‖f t‖ * ‖g t‖) (μ[a,b]) :=
    hf.norm.integrable_mul hg.norm
  have hnorm : ∀ t, ‖⟪f t, g t⟫‖ ≤ ‖f t‖ * ‖g t‖ := fun _ ↦ norm_inner_le_norm _ _
  have hi := hprod.mono' hmeas (Eventually.of_forall hnorm)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm hprod (Eventually.of_forall hnorm)).trans ?_)
  have hpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hof : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hc := integral_mul_norm_le_Lp_mul_Lq hpq (hof.symm ▸ hf) (hof.symm ▸ hg)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using hc

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem memLp_lpNorm_le_of_bound {a b : ℝ} {f g : ℝ → E} {C : ℝ}
    (hg : MemLp g 2 (μ[a,b])) (hf : AEStronglyMeasurable f (μ[a,b]))
    (hC : 0 ≤ C) (h : ∀ t ∈ Ioc a b, ‖f t‖ ≤ C * ‖g t‖) :
    MemLp f 2 (μ[a,b]) ∧ lpNorm f 2 (μ[a,b]) ≤ C * lpNorm g 2 (μ[a,b]) := by
  have hdom : ∀ᵐ t ∂μ[a,b], ‖f t‖ ≤ C • ‖g t‖ :=
    (ae_restrict_mem measurableSet_Ioc).mono h
  have hmajor := hg.norm.const_smul C
  refine ⟨hmajor.mono' hf hdom, ?_⟩
  have hb := eLpNorm_mono_ae_real (p := 2) hf hdom
  calc
    _ ≤ lpNorm (C • fun t ↦ ‖g t‖) 2 (μ[a,b]) :=
      ENNReal.toReal_mono hmajor.eLpNorm_ne_top hb
    _ = _ := by
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hC,
        lpNorm_norm hg.aestronglyMeasurable]

/-- After integration by parts, the principal pairing is bounded by the
boundary term, the spatial product defect, and the slow and forcing terms.
The defect is an error in the action of the principal operator on the field. -/
theorem norm_integral_frozen_principal_le {a b : ℝ} (hab : a ≤ b)
    {H H' : ℝ → ℝ} {Y F : ℝ → E} {A Q T R L : ℝ → Op} {δ M N : ℝ}
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hH : ∀ t ∈ uIcc a b, HasDerivAt H (H' t) t)
    (hH₀ : ∀ t ∈ uIcc a b, H t ≠ 0)
    (hY : ∀ t ∈ uIcc a b, HasDerivAt Y ((H t)⁻¹ • A t (Y t) + F t) t)
    (hQ : ∀ t ∈ uIcc a b, HasDerivAt Q ((H t)⁻¹ • T t + R t) t)
    (hweights : ∀ t ∈ Ioc a b, |H t| ≤ δ ∧ |H' t| ≤ δ)
    (htests : ∀ t ∈ Ioc a b, ‖Q t‖ ≤ M ∧ ‖R t‖ ≤ N)
    (hHmeas : AEStronglyMeasurable H (μ[a,b]))
    (hH'meas : AEStronglyMeasurable H' (μ[a,b]))
    (hQmeas : AEStronglyMeasurable Q (μ[a,b]))
    (hRmeas : AEStronglyMeasurable R (μ[a,b]))
    (hY₂ : MemLp Y 2 (μ[a,b])) (hF₂ : MemLp F 2 (μ[a,b]))
    (hL₂ : MemLp (fun t ↦ L t (Y t)) 2 (μ[a,b])) :
    let D := fun t ↦ T t (Y t) + (A t).adjoint (Q t (Y t)) + Q t (A t (Y t)) - L t (Y t)
    MemLp D 2 (μ[a,b]) →
    ‖∫ t in a..b, ⟪Y t, L t (Y t)⟫‖ ≤
      ‖⟪Y b, H b • Q b (Y b)⟫ - ⟪Y a, H a • Q a (Y a)⟫‖ +
      lpNorm Y 2 (μ[a,b]) * (lpNorm D 2 (μ[a,b]) +
        δ * (M + N) * lpNorm Y 2 (μ[a,b]) + 2 * δ * M * lpNorm F 2 (μ[a,b])) := by
  intro D hD
  let slow := fun t ↦ H' t • Q t (Y t) + H t • R t (Y t)
  let right := fun t ↦ H t • Q t (F t)
  let tested := fun t ↦ H t • Q t (Y t)
  have scaledBound {G : ℝ → Op} {w : ℝ → ℝ} {C : ℝ}
      (hw : ∀ t ∈ Ioc a b, |w t| ≤ δ) (hG : ∀ t ∈ Ioc a b, ‖G t‖ ≤ C)
      (hC : 0 ≤ C) (v : ℝ → E) (t : ℝ) (ht : t ∈ Ioc a b) :
      ‖w t • G t (v t)‖ ≤ δ * C * ‖v t‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hw t ht)
      (((G t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hG t ht) (norm_nonneg _)))
      (norm_nonneg _) hδ
  have hq t ht := (htests t ht).1
  have hr t ht := (htests t ht).2
  have hh t ht := (hweights t ht).1
  have hh' t ht := (hweights t ht).2
  have hslow_meas : AEStronglyMeasurable slow (μ[a,b]) :=
    (hH'meas.smul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hQmeas.prodMk hY₂.aestronglyMeasurable))).add
      (hHmeas.smul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hRmeas.prodMk hY₂.aestronglyMeasurable)))
  obtain ⟨hslow, bslow⟩ := memLp_lpNorm_le_of_bound hY₂ hslow_meas
    (mul_nonneg hδ (add_nonneg hM hN)) (fun t ht ↦ by
      calc
        _ ≤ δ * M * ‖Y t‖ + δ * N * ‖Y t‖ :=
          (norm_add_le _ _).trans (add_le_add (scaledBound hh' hq hM Y t ht)
            (scaledBound hh hr hN Y t ht))
        _ = _ := by ring)
  obtain ⟨hright, bright⟩ := memLp_lpNorm_le_of_bound hF₂
    (hHmeas.smul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hQmeas.prodMk hF₂.aestronglyMeasurable)) :
      AEStronglyMeasurable right (μ[a,b])) (mul_nonneg hδ hM) (scaledBound hh hq hM F)
  obtain ⟨htested, btested⟩ := memLp_lpNorm_le_of_bound hY₂
    (hHmeas.smul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hQmeas.prodMk hY₂.aestronglyMeasurable)) :
      AEStronglyMeasurable tested (μ[a,b])) (mul_nonneg hδ hM) (scaledBound hh hq hM Y)
  let err := D + slow + right
  have herr : MemLp err 2 (μ[a,b]) := (hD.add hslow).add hright
  obtain ⟨hiL, _⟩ := interval_inner_bound hab hY₂ hL₂
  obtain ⟨hierr, bierr⟩ := interval_inner_bound hab hY₂ herr
  obtain ⟨hiforce, biforce⟩ := interval_inner_bound hab (g := tested) hF₂ htested
  have hd t (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s ↦ ⟪Y s, H s • Q s (Y s)⟫)
        (⟪Y t, L t (Y t)⟫ + ⟪Y t, err t⟫ + ⟪F t, tested t⟫) t := by
    refine (hasDerivAt_frozen_quadratic (hH t ht) (hH₀ t ht) (hY t ht) (hQ t ht)).congr_deriv ?_
    simp only [err, D, slow, right, tested, Pi.add_apply, inner_add_right, inner_sub_right]
    abel
  have hboundary := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hiL.add hierr).add hiforce)
  have hsum : IntervalIntegrable (fun t ↦ ⟪Y t, L t (Y t)⟫ + ⟪Y t, err t⟫) volume a b :=
    hiL.add hierr
  rw [intervalIntegral.integral_add hsum hiforce,
    intervalIntegral.integral_add hiL hierr] at hboundary
  have heq : (∫ t in a..b, ⟪Y t, L t (Y t)⟫) =
      (⟪Y b, H b • Q b (Y b)⟫ - ⟪Y a, H a • Q a (Y a)⟫) -
        (∫ t in a..b, ⟪Y t, err t⟫) - (∫ t in a..b, ⟪F t, tested t⟫) := by
    rw [← hboundary]
    abel
  have hnormerr : lpNorm err 2 (μ[a,b]) ≤ lpNorm D 2 (μ[a,b]) +
      δ * (M + N) * lpNorm Y 2 (μ[a,b]) + δ * M * lpNorm F 2 (μ[a,b]) := by
    exact (lpNorm_add_le (hD.add hslow) (by norm_num)).trans
      (add_le_add ((lpNorm_add_le hD (by norm_num)).trans (add_le_add (le_refl _) bslow)) bright)
  rw [heq]
  calc
    _ ≤ ‖⟪Y b, H b • Q b (Y b)⟫ - ⟪Y a, H a • Q a (Y a)⟫‖ +
        lpNorm Y 2 (μ[a,b]) *
          (lpNorm D 2 (μ[a,b]) + δ * (M + N) * lpNorm Y 2 (μ[a,b]) +
            δ * M * lpNorm F 2 (μ[a,b])) +
        lpNorm F 2 (μ[a,b]) * (δ * M * lpNorm Y 2 (μ[a,b])) :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (le_refl _)
          (bierr.trans (mul_le_mul_of_nonneg_left hnormerr lpNorm_nonneg))))
        (biforce.trans (mul_le_mul_of_nonneg_left btested lpNorm_nonneg)))
    _ = _ := by ring

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

section Circle

open CircleIntervalLift

variable {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace S]

/-- The scaled Hill generator as a continuous matrix field on the circle-valued base. -/
noncomputable def circleScaledHillGenerator (angle : C(X, AddCircle (2 * Real.pi)))
    (slow : C(X, S)) (k : C(S, ℝ)) (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (hV : Periodic V (2 * Real.pi)) : C(X, Mat) :=
  let f := k.comp slow
  let v := circleHillPotential angle V hV
  ⟨fun x ↦ complexScaledHillGenerator (f x) (v x), by
    apply continuous_matrix
    simp only [Fin.forall_fin_two, complexScaledHillGenerator, scaledHillGenerator,
      RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨continuous_const, Complex.continuous_ofReal.comp f.continuous⟩,
      ⟨Complex.continuous_ofReal.comp
        (f.continuous.neg.sub (v.continuous.div f.continuous (fun x ↦ (hk (slow x)).ne'))),
        continuous_const⟩⟩⟩

/-- The descended covariance operator consists of the descended fast derivative
and the two products with the circle Hill generator. -/
theorem circleCovarianceOperatorTest_eq (angle : C(X, AddCircle (2 * Real.pi)))
    (slow : C(X, S)) (k : C(S, ℝ)) (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (hV : Periodic V (2 * Real.pi)) (Q Qθ : C(X × ℝ, Mat))
    (hQ : ∀ x, Periodic (fun t ↦ Q (x, t)) (2 * Real.pi))
    (hQθ : ∀ x, Periodic (fun t ↦ Qθ (x, t)) (2 * Real.pi)) :
    let A := circleScaledHillGenerator angle slow k V hk hV
    let q := descendPeriodic angle Q hQ
    circleCovarianceOperatorTest angle slow k V hk hV Q Qθ hQ hQθ =
      descendPeriodic angle Qθ hQθ + star A * q + q * A := by
  intro A q
  apply ContinuousMap.ext
  intro x
  obtain ⟨z, rfl⟩ := proj_surjective angle x
  have hA : A (proj angle z) =
      complexScaledHillGenerator (k (slow (proj angle z))) (V (repr angle z)) := by
    change complexScaledHillGenerator _ (circleHillPotential angle V hV (proj angle z)) = _
    rw [circleHillPotential_proj, ContinuousMap.comp_apply]
  simp only [circleCovarianceOperatorTest_proj, covarianceOperator, add_apply,
    mul_apply, ContinuousMap.star_apply, Matrix.star_eq_conjTranspose,
    q, descendPeriodic_proj, hA]

end Circle

omit [CompleteSpace E] in
private theorem aeStronglyMeasurable_frozen_apply {a b : ℝ} {B : ℝ → Op} {f : ℝ → E}
    (hB : AEStronglyMeasurable B (μ[a,b])) (hf : AEStronglyMeasurable f (μ[a,b])) :
    AEStronglyMeasurable (fun t ↦ B t (f t)) (μ[a,b]) :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hB.prodMk hf)

/-- For one frozen covariance test, the limiting real pairing with its covariance
symbol `B` vanishes. The operator sequences `Q`, `T`, `G` and `L` represent
`q`, `qθ`, `A` and `B`, respectively. The product defect compares the two
generator products acting on the evolving vector with the action of `L - T`.
The derivative of `Q` has fast part `T` divided by the time weight and a
uniformly bounded slow part. The integration interval may vary with the index. -/
theorem frozen_test_of_matrix_pairing_tendsto {X : Type*} [TopologicalSpace X]
    (Λ : C(X, Mat) →ₗ[ℝ] ℝ) (q qθ A B : C(X, Mat))
    (hB : B = qθ + (star A * q + q * A))
    {Q T G L : ℕ → ℝ → Op}
    {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n) {H H' : ℕ → ℝ → ℝ} {Y F : ℕ → ℝ → E}
    {δ : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hδ : ∀ n, 0 ≤ δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (hH : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (H n) (H' n t) t)
    (hH₀ : ∀ n t, t ∈ uIcc (a n) (b n) → H n t ≠ 0)
    (hweights : ∀ n t, t ∈ Ioc (a n) (b n) → |H n t| ≤ δ n ∧ |H' n t| ≤ δ n)
    (hHmeas : ∀ n, AEStronglyMeasurable (H n) (μ[a n,b n]))
    (hH'meas : ∀ n, AEStronglyMeasurable (H' n) (μ[a n,b n]))
    (hY₂ : ∀ n, MemLp (Y n) 2 (μ[a n,b n])) (hF₂ : ∀ n, MemLp (F n) 2 (μ[a n,b n]))
    (hsize : ∀ n, lpNorm (Y n) 2 (μ[a n,b n]) ≤ K ∧ lpNorm (F n) 2 (μ[a n,b n]) ≤ K)
    (hquantize_q : ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      AEStronglyMeasurable (Q n) (μ[a n,b n]) ∧ ∀ t ∈ Ioc (a n) (b n), ‖Q n t‖ ≤ M)
    (hquantize_B : ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      AEStronglyMeasurable (L n) (μ[a n,b n]) ∧ ∀ t ∈ Ioc (a n) (b n), ‖L n t‖ ≤ M)
    (hevol : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (Y n)
      ((H n t)⁻¹ • G n t (Y n t) + F n t) t)
    (hproducts :
      let d := fun n t ↦ (G n t).adjoint (Q n t (Y n t)) + Q n t (G n t (Y n t)) -
        (L n t - T n t) (Y n t)
      (∀ n, MemLp (d n) 2 (μ[a n,b n])) ∧
        Tendsto (fun n ↦ lpNorm (d n) 2 (μ[a n,b n])) atTop (𝓝 0))
    (htest :
      ∃ (R : ℕ → ℝ → Op) (N : ℝ), 0 ≤ N ∧
        (∀ n, AEStronglyMeasurable (R n) (μ[a n,b n])) ∧
        (∀ n t, t ∈ Ioc (a n) (b n) → ‖R n t‖ ≤ N) ∧
        (∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (Q n) ((H n t)⁻¹ • T n t + R n t) t) ∧
        Tendsto (fun n ↦ ‖⟪Y n (b n), H n (b n) • Q n (b n) (Y n (b n))⟫ -
          ⟪Y n (a n), H n (a n) • Q n (a n) (Y n (a n))⟫‖) atTop (𝓝 0))
    (hpairing : Tendsto (fun n ↦ (∫ t in a n..b n, ⟪Y n t, L n t (Y n t)⟫).re)
      atTop (𝓝 (Λ B))) : Λ B = 0 := by
  subst B
  let d := fun n t ↦ (G n t).adjoint (Q n t (Y n t)) + Q n t (G n t (Y n t)) -
    (L n t - T n t) (Y n t)
  let endpoint := fun n ↦ ‖⟪Y n (b n), H n (b n) • Q n (b n) (Y n (b n))⟫ -
    ⟪Y n (a n), H n (a n) • Q n (a n) (Y n (a n))⟫‖
  obtain ⟨M, hM, hq⟩ := hquantize_q
  obtain ⟨MB, hMB, hL⟩ := hquantize_B
  obtain ⟨R, N, hN, hRmeas, hRbound, hQderiv, hend⟩ := htest
  obtain ⟨hd₂, hdlim⟩ := hproducts
  have hdefect n :
      (fun t ↦ T n t (Y n t) + (G n t).adjoint (Q n t (Y n t)) +
        Q n t (G n t (Y n t)) - L n t (Y n t)) = d n := by
    funext t
    change _ = (G n t).adjoint (Q n t (Y n t)) + Q n t (G n t (Y n t)) -
      (L n t (Y n t) - T n t (Y n t))
    abel
  have hbound n : ‖∫ t in a n..b n, ⟪Y n t, L n t (Y n t)⟫‖ ≤
      endpoint n + K * (lpNorm (d n) 2 (μ[a n,b n]) +
        δ n * ((M + N) * K + 2 * M * K)) := by
    have hBLp := (memLp_lpNorm_le_of_bound (hY₂ n)
      (aeStronglyMeasurable_frozen_apply (hL n).1 (hY₂ n).aestronglyMeasurable)
      hMB (fun t ht ↦ ((L n t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hL n).2 t ht) (norm_nonneg _)))).1
    have hb := norm_integral_frozen_principal_le (hab n) (hδ n) hM hN (hH n) (hH₀ n) (hevol n)
      (hQderiv n) (hweights n) (fun t ht ↦ ⟨(hq n).2 t ht, hRbound n t ht⟩)
      (hHmeas n) (hH'meas n) (hq n).1 (hRmeas n) (hY₂ n) (hF₂ n) hBLp
    dsimp only at hb
    rw [hdefect n] at hb
    have hy := (hsize n).1
    have hf := (hsize n).2
    refine (hb (hd₂ n)).trans (add_le_add (le_refl _) ?_)
    have hslowConst := mul_nonneg (hδ n) (add_nonneg hM hN)
    have hforceConst := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hδ n)) hM
    have hnonneg : 0 ≤ lpNorm (d n) 2 (μ[a n,b n]) +
        δ n * (M + N) * lpNorm (Y n) 2 (μ[a n,b n]) +
          2 * δ n * M * lpNorm (F n) 2 (μ[a n,b n]) :=
      add_nonneg (add_nonneg lpNorm_nonneg (mul_nonneg hslowConst lpNorm_nonneg))
        (mul_nonneg hforceConst lpNorm_nonneg)
    calc
      _ ≤ K * (lpNorm (d n) 2 (μ[a n,b n]) +
          δ n * (M + N) * lpNorm (Y n) 2 (μ[a n,b n]) +
            2 * δ n * M * lpNorm (F n) 2 (μ[a n,b n])) :=
        mul_le_mul_of_nonneg_right hy hnonneg
      _ ≤ K * (lpNorm (d n) 2 (μ[a n,b n]) + δ n * (M + N) * K + 2 * δ n * M * K) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hy hslowConst))
          (mul_le_mul_of_nonneg_left hf hforceConst)) hK
      _ = _ := by ring
  have hlim : Tendsto (fun n ↦ endpoint n + K *
      (lpNorm (d n) 2 (μ[a n,b n]) + δ n * ((M + N) * K + 2 * M * K))) atTop (𝓝 0) := by
    change Tendsto endpoint atTop (𝓝 0) at hend
    change Tendsto (fun n ↦ lpNorm (d n) 2 (μ[a n,b n])) atTop (𝓝 0) at hdlim
    simpa only [zero_mul, add_zero, mul_zero] using
      hend.add ((hdlim.add (hδlim.mul_const ((M + N) * K + 2 * M * K))).const_mul K)
  have hzero := squeeze_zero_norm hbound hlim
  exact tendsto_nhds_unique hpairing (Complex.continuous_re.continuousAt.tendsto.comp hzero)

section Circle

open CircleIntervalLift

/-- A limiting matrix pairing satisfies the frozen circle covariance equation if
each smooth periodic angle profile times a weight from a dense slow class has
an operator realization. The evolution and intervals are common to all tests.
The test operators, remainder bounds, product defect, and pairing convergence
are required separately for each test. -/
theorem isCircleFrozenCovariance_of_dense_pairing_tendsto
    {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace S] [CompactSpace S]
    (Λ : C(X, Mat) →L[ℝ] ℝ) (angle : C(X, AddCircle (2 * Real.pi)))
    (slow : C(X, S)) (k : C(S, ℝ)) (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (hV : Periodic V (2 * Real.pi)) {D : Set C(S, ℝ)} (hD : Dense D)
    {G : ℕ → ℝ → Op} {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n)
    {H H' : ℕ → ℝ → ℝ} {Y F : ℕ → ℝ → E}
    {δ : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hδ : ∀ n, 0 ≤ δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (hH : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (H n) (H' n t) t)
    (hH₀ : ∀ n t, t ∈ uIcc (a n) (b n) → H n t ≠ 0)
    (hweights : ∀ n t, t ∈ Ioc (a n) (b n) → |H n t| ≤ δ n ∧ |H' n t| ≤ δ n)
    (hHmeas : ∀ n, AEStronglyMeasurable (H n) (μ[a n,b n]))
    (hH'meas : ∀ n, AEStronglyMeasurable (H' n) (μ[a n,b n]))
    (hY₂ : ∀ n, MemLp (Y n) 2 (μ[a n,b n])) (hF₂ : ∀ n, MemLp (F n) 2 (μ[a n,b n]))
    (hsize : ∀ n, lpNorm (Y n) 2 (μ[a n,b n]) ≤ K ∧ lpNorm (F n) 2 (μ[a n,b n]) ≤ K)
    (hevol : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (Y n)
      ((H n t)⁻¹ • G n t (Y n t) + F n t) t)
    (hrealize : ∀ w ∈ D, ∀ (R : ℝ → Mat) (hR : ContDiff ℝ ∞ R)
      (hper : Periodic R (2 * Real.pi)),
      let B := w.comp slow • circleFrozenCovarianceTest angle slow k V hk hV R hR hper
      ∃ Q T L : ℕ → ℝ → Op,
        let d := fun n t ↦ (G n t).adjoint (Q n t (Y n t)) + Q n t (G n t (Y n t)) -
          (L n t - T n t) (Y n t)
        (∃ M : ℝ, 0 ≤ M ∧ ∀ n, AEStronglyMeasurable (Q n) (μ[a n,b n]) ∧
          ∀ t ∈ Ioc (a n) (b n), ‖Q n t‖ ≤ M) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ n, AEStronglyMeasurable (L n) (μ[a n,b n]) ∧
          ∀ t ∈ Ioc (a n) (b n), ‖L n t‖ ≤ M) ∧
        ((∀ n, MemLp (d n) 2 (μ[a n,b n])) ∧
          Tendsto (fun n ↦ lpNorm (d n) 2 (μ[a n,b n])) atTop (𝓝 0)) ∧
        (∃ (U : ℕ → ℝ → Op) (N : ℝ), 0 ≤ N ∧
          (∀ n, AEStronglyMeasurable (U n) (μ[a n,b n])) ∧
          (∀ n t, t ∈ Ioc (a n) (b n) → ‖U n t‖ ≤ N) ∧
          (∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (Q n) ((H n t)⁻¹ • T n t + U n t) t) ∧
          Tendsto (fun n ↦ ‖⟪Y n (b n), H n (b n) • Q n (b n) (Y n (b n))⟫ -
            ⟪Y n (a n), H n (a n) • Q n (a n) (Y n (a n))⟫‖) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ (∫ t in a n..b n, ⟪Y n t, L n t (Y n t)⟫).re)
          atTop (𝓝 (Λ B))) :
    IsCircleFrozenCovariance Λ.toLinearMap angle slow k V hk hV := by
  apply IsCircleFrozenCovariance.of_dense_weights hD
  intro w hw R hR hper
  obtain ⟨Q, T, L, hq, hL, hprod, htest, hpair⟩ := hrealize w hw R hR hper
  let A := circleScaledHillGenerator angle slow k V hk hV
  let profile : C(X × ℝ, Mat) := ⟨fun z ↦ R z.2, hR.continuous.comp continuous_snd⟩
  let profileθ : C(X × ℝ, Mat) :=
    ⟨fun z ↦ deriv R z.2, (hR.continuous_deriv (by simp)).comp continuous_snd⟩
  have hprofile : ∀ x, Periodic (fun t ↦ profile (x, t)) (2 * Real.pi) := fun _ ↦ hper
  have hprofileθ : ∀ x, Periodic (fun t ↦ profileθ (x, t)) (2 * Real.pi) :=
    periodic_angle_derivative profile profileθ hprofile
      (fun _ t ↦ (hR.differentiable (by simp) t).hasDerivAt)
  let q := w.comp slow • descendPeriodic angle profile hprofile
  let qθ := w.comp slow • descendPeriodic angle profileθ hprofileθ
  let B := w.comp slow • circleFrozenCovarianceTest angle slow k V hk hV R hR hper
  have hB : B = qθ + (star A * q + q * A) := by
    have htest_eq : circleFrozenCovarianceTest angle slow k V hk hV R hR hper =
        circleCovarianceOperatorTest angle slow k V hk hV profile profileθ hprofile hprofileθ := by
      apply ContinuousMap.ext
      intro x
      obtain ⟨z, rfl⟩ := proj_surjective angle x
      rw [circleFrozenCovarianceTest_proj, circleCovarianceOperatorTest_proj]
      rfl
    change w.comp slow • circleFrozenCovarianceTest angle slow k V hk hV R hR hper = _
    rw [htest_eq, circleCovarianceOperatorTest_eq]
    apply ContinuousMap.ext
    intro x
    simp only [q, qθ, add_apply, mul_apply, ContinuousMap.smul_apply',
      smul_add, Matrix.mul_smul, Matrix.smul_mul, A, add_assoc]
  exact frozen_test_of_matrix_pairing_tendsto Λ.toLinearMap q qθ A B hB
    hab hK hδ hδlim hH hH₀ hweights hHmeas hH'meas hY₂ hF₂ hsize
    hq hL hevol hprod htest hpair

end Circle

end NLW
