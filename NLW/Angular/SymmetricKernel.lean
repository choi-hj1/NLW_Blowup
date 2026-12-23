module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Symmetric averaging kernels on real L²

The row and column masses control the squared norm by Cauchy–Schwarz and Tonelli.
Localization controls the kernel of the commutator with a Lipschitz coefficient.
The measure is s-finite for the product integration arguments.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace NLW

section ScalarMultiplier

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem memLp_scalar_mul {a : X → ℝ} (ha : Measurable a) {B : ℝ≥0}
    (hB : ∀ x, ‖a x‖ ≤ B) (f : Lp ℝ 2 μ) : MemLp (fun x ↦ a x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (ha.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))

private noncomputable def scalarMultiplierLinear {a : X → ℝ} (ha : Measurable a) {B : ℝ≥0}
    (hB : ∀ x, ‖a x‖ ≤ B) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_scalar_mul ha hB f).toLp (fun x ↦ a x * f x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_scalar_mul ha hB (f + g)),
      MemLp.coeFn_toLp (memLp_scalar_mul ha hB f),
      MemLp.coeFn_toLp (memLp_scalar_mul ha hB g),
      Lp.coeFn_add ((memLp_scalar_mul ha hB f).toLp _) ((memLp_scalar_mul ha hB g).toLp _),
      Lp.coeFn_add f g] with x hfg hf hg hadd hsum
    rw [hfg, hadd, Pi.add_apply, hf, hg, hsum, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_scalar_mul ha hB (c • f)),
      MemLp.coeFn_toLp (memLp_scalar_mul ha hB f),
      Lp.coeFn_smul c ((memLp_scalar_mul ha hB f).toLp _),
      Lp.coeFn_smul c f] with x hcf hf hsmul hinput
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf, hinput, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- Multiplication on real L² by a bounded measurable scalar coefficient. -/
noncomputable def l2ScalarMultiplier {a : X → ℝ} (ha : Measurable a) {B : ℝ≥0}
    (hB : ∀ x, ‖a x‖ ≤ B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (scalarMultiplierLinear ha hB).mkContinuous B (by
    intro f
    change ‖(memLp_scalar_mul ha hB f).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
    rw [← ENNReal.ofReal_coe_nnreal]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (memLp_scalar_mul ha hB f).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)) 2)

/-- An almost-everywhere representative of the real L² scalar multiplier. -/
theorem l2ScalarMultiplier_apply_ae {a : X → ℝ} (ha : Measurable a) {B : ℝ≥0}
    (hB : ∀ x, ‖a x‖ ≤ B) (f : Lp ℝ 2 μ) :
    ⇑(l2ScalarMultiplier (μ := μ) ha hB f) =ᵐ[μ] fun x ↦ a x * f x :=
  MemLp.coeFn_toLp (memLp_scalar_mul ha hB f)

end ScalarMultiplier

/-- A jointly measurable, symmetric, nonnegative kernel with unit row mass. -/
structure SymmetricAveragingKernel {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  weight : X × X → ℝ≥0
  measurable_weight : Measurable weight
  symmetric : ∀ x y, weight (x, y) = weight (y, x)
  row_mass : ∀ x, (∫⁻ y, (weight (x, y) : ℝ≥0∞) ∂μ) = 1

namespace SymmetricAveragingKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (K : SymmetricAveragingKernel μ)

/-- Package a nonnegative real kernel given with unit Bochner row integrals. -/
noncomputable def ofRealKernel (J : X × X → ℝ) (hJm : Measurable J)
    (hnonneg : ∀ p, 0 ≤ J p) (hsymm : ∀ x y, J (x, y) = J (y, x))
    (hmass : ∀ x, (∫ y, J (x, y) ∂μ) = 1) : SymmetricAveragingKernel μ where
  weight p := (J p).toNNReal
  measurable_weight := measurable_real_toNNReal.comp hJm
  symmetric x y := congrArg Real.toNNReal (hsymm x y)
  row_mass x := by
    have hi : Integrable (fun y ↦ J (x, y)) μ := by
      by_contra h
      have hz := integral_undef h
      rw [hmass x] at hz
      exact one_ne_zero hz
    have hcoe (y : X) : ((J (x, y)).toNNReal : ℝ≥0∞) = ENNReal.ofReal (J (x, y)) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (hnonneg (x, y))]
    simp_rw [hcoe]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y ↦ hnonneg (x, y)),
      hmass x, ENNReal.ofReal_one]

/-- The packaged real kernel retains the original density pointwise. -/
theorem ofRealKernel_weight (J : X × X → ℝ) (hJm : Measurable J)
    (hnonneg : ∀ p, 0 ≤ J p) (hsymm : ∀ x y, J (x, y) = J (y, x))
    (hmass : ∀ x, (∫ y, J (x, y) ∂μ) = 1) (p : X × X) :
    ((ofRealKernel J hJm hnonneg hsymm hmass).weight p : ℝ) = J p := by
  rw [ofRealKernel]
  exact Real.coe_toNNReal _ (hnonneg p)

/-- Symmetry makes each column a probability density as well. -/
theorem col_mass (y : X) : (∫⁻ x, (K.weight (x, y) : ℝ≥0∞) ∂μ) = 1 := by
  simp_rw [K.symmetric _ y]
  exact K.row_mass y

variable [SFinite μ]

private theorem lintegral_weight_mul {q : X → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ x, ∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * q y ∂μ ∂μ) = ∫⁻ y, q y ∂μ := by
  have hm : Measurable (fun p : X × X ↦ (K.weight p : ℝ≥0∞) * q p.2) :=
    K.measurable_weight.coe_nnreal_ennreal.mul (hq.comp measurable_snd)
  rw [lintegral_lintegral_swap (f := fun x y ↦ (K.weight (x, y) : ℝ≥0∞) * q y) hm.aemeasurable]
  apply lintegral_congr
  intro y
  have hy : Measurable (fun x ↦ (K.weight (x, y) : ℝ≥0∞)) :=
    (K.measurable_weight.comp measurable_prodMk_right).coe_nnreal_ennreal
  rw [lintegral_mul_const _ hy, K.col_mass, one_mul]

private theorem lintegral_weight_mul_fst {q : X → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ p, (K.weight p : ℝ≥0∞) * q p.1 ∂μ.prod μ) = ∫⁻ x, q x ∂μ := by
  have hm : Measurable (fun p : X × X ↦ (K.weight p : ℝ≥0∞) * q p.1) :=
    K.measurable_weight.coe_nnreal_ennreal.mul (hq.comp measurable_fst)
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun y ↦ (K.weight (x, y) : ℝ≥0∞)) :=
    (K.measurable_weight.comp measurable_prodMk_left).coe_nnreal_ennreal
  change (∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * q x ∂μ) = q x
  rw [lintegral_mul_const _ hx, K.row_mass, one_mul]

private theorem lintegral_weight_mul_snd {q : X → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ p, (K.weight p : ℝ≥0∞) * q p.2 ∂μ.prod μ) = ∫⁻ y, q y ∂μ := by
  have hm : Measurable (fun p : X × X ↦ (K.weight p : ℝ≥0∞) * q p.2) :=
    K.measurable_weight.coe_nnreal_ennreal.mul (hq.comp measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  exact K.lintegral_weight_mul hq

omit [SFinite μ] in
private theorem row_cauchy_schwarz (x : X) {q : X → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * q y ∂μ) ≤
      (∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * q y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  let w : X → ℝ≥0∞ := fun y ↦ K.weight (x, y)
  have hw : Measurable w :=
    (K.measurable_weight.comp measurable_prodMk_left).coe_nnreal_ennreal
  have hs (y : X) : (w y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w y := by
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have ht (y : X) : w y ^ (1 / 2 : ℝ) * w y ^ (1 / 2 : ℝ) = w y := by
    rw [← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, hs]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun y ↦ w y ^ (1 / 2 : ℝ)) (g := fun y ↦ w y ^ (1 / 2 : ℝ) * q y)
    (hw.aemeasurable.pow_const _) ((hw.aemeasurable.pow_const _).mul hq.aemeasurable)
  simp only [Pi.mul_apply, ← mul_assoc, ht, ENNReal.mul_rpow_of_nonneg _ _
    (by norm_num : (0 : ℝ) ≤ 2), hs] at h
  change _ ≤ (∫⁻ y, w y ∂μ) ^ (1 / 2 : ℝ) * _ at h
  rwa [show (∫⁻ y, w y ∂μ) = 1 from K.row_mass x, ENNReal.one_rpow, one_mul] at h

omit [SFinite μ] in
private theorem eLpNorm_two_rpow {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)]

omit [SFinite μ] in
private theorem enorm_mul_le {J : X × X → ℝ} {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) (x y : X) (v : ℝ) :
    ‖J (x, y) * v‖ₑ ≤ (C : ℝ≥0∞) * ((K.weight (x, y) : ℝ≥0∞) * ‖v‖ₑ) := by
  have h := ENNReal.ofReal_le_ofReal (hJ (x, y))
  rw [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal] at h
  rw [eNorm_mul, ← mul_assoc]
  gcongr

/-- The integral of a dominated row against an L² input exists for almost every row. -/
theorem ae_integrable_row {J : X × X → ℝ} (hJm : Measurable J) {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ J (x, y) * f y) μ := by
  have hq := (Lp.stronglyMeasurable f).measurable.eNorm
  have hm : Measurable (fun p : X × X ↦ (K.weight p : ℝ≥0∞) * ‖f p.2‖ₑ ^ (2 : ℝ)) :=
    K.measurable_weight.coe_nnreal_ennreal.mul ((hq.comp measurable_snd).pow_const _)
  have hfin : (∫⁻ x, ∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * ‖f y‖ₑ ^ (2 : ℝ) ∂μ ∂μ) < ⊤ := by
    rw [K.lintegral_weight_mul (hq.pow_const _), ← eLpNorm_two_rpow (Lp.aestronglyMeasurable f)]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top f)
  filter_upwards [ae_lt_top hm.lintegral_prod_right' hfin.ne] with x hx
  refine ⟨((hJm.comp measurable_prodMk_left).mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  calc
    _ ≤ ∫⁻ y, (C : ℝ≥0∞) * ((K.weight (x, y) : ℝ≥0∞) * ‖f y‖ₑ) ∂μ :=
      lintegral_mono fun y ↦ K.enorm_mul_le hJ x y (f y)
    _ = (C : ℝ≥0∞) * ∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * ‖f y‖ₑ ∂μ :=
      lintegral_const_mul _ ((K.measurable_weight.comp measurable_prodMk_left).coe_nnreal_ennreal.mul hq)
    _ ≤ (C : ℝ≥0∞) * (∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
      mul_le_mul' le_rfl (K.row_cauchy_schwarz x hq)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne)

/-- A real jointly measurable kernel dominated by C times the averaging density obeys the
L² Schur bound with constant C. -/
theorem eLpNorm_integral_le {J : X × X → ℝ} (hJm : Measurable J) {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) (f : Lp ℝ 2 μ) :
    eLpNorm (fun x ↦ ∫ y, J (x, y) * f y ∂μ) 2 μ ≤ (C : ℝ≥0∞) * eLpNorm f 2 μ := by
  have hq := (Lp.stronglyMeasurable f).measurable.eNorm
  have hF : StronglyMeasurable (fun x ↦ ∫ y, J (x, y) * f y ∂μ) :=
    (hJm.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right'
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), eLpNorm_two_rpow hF.aestronglyMeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), eLpNorm_two_rpow (Lp.aestronglyMeasurable f)]
  calc
    _ ≤ ∫⁻ x, (C : ℝ≥0∞) ^ (2 : ℝ) *
        (∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      have hpoint : ‖∫ y, J (x, y) * f y ∂μ‖ₑ ≤
          (C : ℝ≥0∞) * (∫⁻ y, (K.weight (x, y) : ℝ≥0∞) * ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine (lintegral_mono fun y ↦ K.enorm_mul_le hJ x y (f y)).trans ?_
        have hx : Measurable (fun y ↦ (K.weight (x, y) : ℝ≥0∞) * ‖f y‖ₑ) :=
          (K.measurable_weight.comp measurable_prodMk_left).coe_nnreal_ennreal.mul hq
        rw [lintegral_const_mul _ hx]
        exact mul_le_mul' le_rfl (K.row_cauchy_schwarz x hq)
      apply (ENNReal.rpow_le_rpow hpoint (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    _ = _ := by
      have hm : Measurable (fun p : X × X ↦ (K.weight p : ℝ≥0∞) * ‖f p.2‖ₑ ^ (2 : ℝ)) :=
        K.measurable_weight.coe_nnreal_ennreal.mul ((hq.comp measurable_snd).pow_const _)
      rw [lintegral_const_mul _ hm.lintegral_prod_right', K.lintegral_weight_mul (hq.pow_const _)]

private theorem memLp_integral {J : X × X → ℝ} (hJm : Measurable J) {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) (f : Lp ℝ 2 μ) :
    MemLp (fun x ↦ ∫ y, J (x, y) * f y ∂μ) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2
    ((K.eLpNorm_integral_le hJm hJ f).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_ne_top f).lt_top))

omit [SFinite μ] in
private theorem integral_row_congr (J : X × X → ℝ) {f g : X → ℝ} (h : f =ᵐ[μ] g) (x : X) :
    (∫ y, J (x, y) * f y ∂μ) = ∫ y, J (x, y) * g y ∂μ :=
  integral_congr_ae (h.mono fun y hy ↦ congrArg (J (x, y) * ·) hy)

private noncomputable def integralLinear {J : X × X → ℝ} (hJm : Measurable J) {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (K.memLp_integral hJm hJ f).toLp (fun x ↦ ∫ y, J (x, y) * f y ∂μ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (K.memLp_integral hJm hJ (f + g)),
      MemLp.coeFn_toLp (K.memLp_integral hJm hJ f),
      MemLp.coeFn_toLp (K.memLp_integral hJm hJ g),
      Lp.coeFn_add ((K.memLp_integral hJm hJ f).toLp _) ((K.memLp_integral hJm hJ g).toLp _),
      K.ae_integrable_row hJm hJ f, K.ae_integrable_row hJm hJ g] with x hfg hf hg hadd hif hig
    rw [hfg, hadd, Pi.add_apply, hf, hg, integral_row_congr J (Lp.coeFn_add f g) x]
    simp only [Pi.add_apply, mul_add, integral_add hif hig]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (K.memLp_integral hJm hJ (c • f)),
      MemLp.coeFn_toLp (K.memLp_integral hJm hJ f),
      Lp.coeFn_smul c ((K.memLp_integral hJm hJ f).toLp _)] with x hcf hf hsmul
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf,
      integral_row_congr J (Lp.coeFn_smul c f) x, ← integral_const_mul]
    congr 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem norm_integralLinear_le {J : X × X → ℝ} (hJm : Measurable J) {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) (f : Lp ℝ 2 μ) :
    ‖K.integralLinear hJm hJ f‖ ≤ (C : ℝ) * ‖f‖ := by
  change ‖(K.memLp_integral hJm hJ f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
    (K.eLpNorm_integral_le hJm hJ f)

/-- A dominated real kernel, acting by integration as a bounded operator on real L². -/
noncomputable def integralOperator {J : X × X → ℝ} (hJm : Measurable J) {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (K.integralLinear hJm hJ).mkContinuous C (K.norm_integralLinear_le hJm hJ)

/-- The operator is represented almost everywhere by its row integral. -/
theorem integralOperator_apply_ae {J : X × X → ℝ} (hJm : Measurable J) {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) (f : Lp ℝ 2 μ) :
    ⇑(K.integralOperator hJm hJ f) =ᵐ[μ] fun x ↦ ∫ y, J (x, y) * f y ∂μ :=
  MemLp.coeFn_toLp (K.memLp_integral hJm hJ f)

/-- The dominated integral operator has norm at most the domination constant. -/
theorem norm_integralOperator_le {J : X × X → ℝ} (hJm : Measurable J) {C : ℝ≥0}
    (hJ : ∀ p, ‖J p‖ ≤ (C : ℝ) * K.weight p) : ‖K.integralOperator hJm hJ‖ ≤ (C : ℝ) :=
  LinearMap.mkContinuous_norm_le _ C.coe_nonneg _

omit [SFinite μ] in
private theorem weight_bound (p : X × X) :
    ‖(K.weight p : ℝ)‖ ≤ ((1 : ℝ≥0) : ℝ) * K.weight p := by
  simp [Real.norm_of_nonneg (K.weight p).coe_nonneg]

/-- The averaging operator of a symmetric probability kernel. -/
noncomputable def average : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  K.integralOperator K.measurable_weight.coe_nnreal_real K.weight_bound

/-- The averaging operator is represented by the original kernel integral. -/
theorem average_apply_ae (f : Lp ℝ 2 μ) :
    ⇑(K.average f) =ᵐ[μ] fun x ↦ ∫ y, (K.weight (x, y) : ℝ) * f y ∂μ :=
  K.integralOperator_apply_ae K.measurable_weight.coe_nnreal_real K.weight_bound f

/-- Symmetric probability averaging is a contraction on real L². -/
theorem norm_average_le_one : ‖K.average‖ ≤ 1 := by
  simpa only [average, NNReal.coe_one] using
    K.norm_integralOperator_le K.measurable_weight.coe_nnreal_real K.weight_bound

private theorem integrable_pairing (f g : Lp ℝ 2 μ) :
    Integrable (fun p : X × X ↦ (K.weight p : ℝ) * f p.2 * g p.1) (μ.prod μ) := by
  have hf := (Lp.stronglyMeasurable f).measurable.eNorm.pow_const (2 : ℝ)
  have hg := (Lp.stronglyMeasurable g).measurable.eNorm.pow_const (2 : ℝ)
  have hm := K.measurable_weight.coe_nnreal_ennreal
  refine ⟨(K.measurable_weight.coe_nnreal_real.mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) |>.mul
    ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  calc
    _ ≤ ∫⁻ p : X × X, (K.weight p : ℝ≥0∞) * ‖f p.2‖ₑ ^ (2 : ℝ) +
        (K.weight p : ℝ≥0∞) * ‖g p.1‖ₑ ^ (2 : ℝ) ∂μ.prod μ := by
      apply lintegral_mono
      intro p
      have h : ‖f p.2‖ * ‖g p.1‖ ≤ ‖f p.2‖ ^ 2 + ‖g p.1‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖f p.2‖ - ‖g p.1‖), sq_nonneg ‖f p.2‖, sq_nonneg ‖g p.1‖]
      have he := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ofReal_norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
        Nat.cast_ofNat] at he
      dsimp only
      rw [eNorm_mul, eNorm_mul, mul_assoc, ← mul_add, ← ofReal_norm,
        Real.norm_of_nonneg (K.weight p).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right he _
    _ = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) + ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
      have hleft : Measurable (fun p : X × X ↦ (K.weight p : ℝ≥0∞) * ‖f p.2‖ₑ ^ (2 : ℝ)) :=
        hm.mul (hf.comp measurable_snd)
      rw [lintegral_add_left hleft, K.lintegral_weight_mul_snd hf, K.lintegral_weight_mul_fst hg]
    _ < ⊤ := by
      rw [← eLpNorm_two_rpow (Lp.aestronglyMeasurable f), ← eLpNorm_two_rpow (Lp.aestronglyMeasurable g)]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top f),
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top g)⟩

/-- Fubini and kernel symmetry give symmetry of the bounded averaging operator. -/
theorem isSymmetric_average : (K.average : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).IsSymmetric := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, ∫ y, (K.weight (x, y) : ℝ) * f y * g x ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [K.average_apply_ae f] with x hx
      rw [Real.inner_apply]
      change (K.average f) x * g x = _
      rw [hx, integral_mul_const]
    _ = ∫ y, ∫ x, (K.weight (x, y) : ℝ) * f y * g x ∂μ ∂μ :=
      integral_integral_swap (K.integrable_pairing f g)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [K.average_apply_ae g] with y hy
      rw [Real.inner_apply]
      change _ = f y * (K.average g) y
      rw [hy, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        dsimp only
        rw [K.symmetric x y]
        ring

/-- Symmetric probability averaging is self-adjoint on real L². -/
theorem isSelfAdjoint_average : IsSelfAdjoint K.average :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr K.isSymmetric_average

section Metric

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

omit [SFinite μ] [OpensMeasurableSpace X] in
private theorem localized_difference_bound {τ : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) (p : X × X) :
    ‖(K.weight p : ℝ) * (a p.2 - a p.1)‖ ≤ ((L * τ : ℝ≥0) : ℝ) * K.weight p := by
  rcases le_or_gt (dist p.1 p.2) (τ : ℝ) with hnear | hfar
  · have hdiff : ‖a p.2 - a p.1‖ ≤ (L : ℝ) * τ := by
      rw [← dist_eq_norm, dist_comm (a p.2)]
      exact (ha.dist_le_mul p.1 p.2).trans (mul_le_mul_of_nonneg_left hnear L.coe_nonneg)
    rw [norm_mul, Real.norm_of_nonneg (K.weight p).coe_nonneg, NNReal.coe_mul, mul_comm _ (K.weight p : ℝ)]
    exact mul_le_mul_of_nonneg_left hdiff (K.weight p).coe_nonneg
  · rcases p with ⟨x, y⟩
    simp only [hsupp x y hfar, NNReal.coe_zero, zero_mul, norm_zero, mul_zero, le_refl]

/-- The coefficient-difference integral for a kernel supported within distance τ. It defines a
bounded operator even when the Lipschitz coefficient is unbounded. -/
noncomputable def localizedCommutator {τ : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  K.integralOperator (K.measurable_weight.coe_nnreal_real.mul
    ((ha.continuous.measurable.comp measurable_snd).sub
      (ha.continuous.measurable.comp measurable_fst))) (K.localized_difference_bound hsupp ha)

/-- The localized commutator is represented by the coefficient-difference kernel. -/
theorem localizedCommutator_apply_ae {τ : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) (f : Lp ℝ 2 μ) :
    ⇑(K.localizedCommutator hsupp ha f) =ᵐ[μ]
      fun x ↦ ∫ y, (K.weight (x, y) : ℝ) * (a y - a x) * f y ∂μ :=
  K.integralOperator_apply_ae _ (K.localized_difference_bound hsupp ha) f

/-- The L² operator norm of the localized commutator is at most τ times the
Lipschitz constant of the coefficient. -/
theorem norm_localizedCommutator_le {τ : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) :
    ‖K.localizedCommutator hsupp ha‖ ≤ (L : ℝ) * τ :=
  K.norm_integralOperator_le _ (K.localized_difference_bound hsupp ha)

/-- For a bounded coefficient, the difference kernel gives the commutator in the order
averaging after multiplication minus multiplication after averaging. -/
theorem localizedCommutator_eq_sub_comp {τ : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → ℝ} {L B : ℝ≥0} (ha : LipschitzWith L a) (hB : ∀ x, ‖a x‖ ≤ B) :
    K.localizedCommutator hsupp ha =
      K.average.comp (l2ScalarMultiplier ha.continuous.measurable hB) -
        (l2ScalarMultiplier ha.continuous.measurable hB).comp K.average := by
  let M := l2ScalarMultiplier (μ := μ) ha.continuous.measurable hB
  have hM (f : Lp ℝ 2 μ) : ⇑(M f) =ᵐ[μ] fun x ↦ a x * f x :=
    l2ScalarMultiplier_apply_ae ha.continuous.measurable hB f
  apply ContinuousLinearMap.ext
  intro f
  change K.localizedCommutator hsupp ha f = K.average (M f) - M (K.average f)
  apply Lp.ext
  filter_upwards [K.localizedCommutator_apply_ae hsupp ha f, Lp.coeFn_sub (K.average (M f)) (M (K.average f)),
    K.average_apply_ae (M f), hM (K.average f), K.average_apply_ae f,
    K.ae_integrable_row K.measurable_weight.coe_nnreal_real K.weight_bound (M f),
    K.ae_integrable_row K.measurable_weight.coe_nnreal_real K.weight_bound f]
    with x hc hsub hAM hMA hA hiM hi
  rw [hc, hsub, Pi.sub_apply, hAM, hMA, hA, ← integral_const_mul,
    ← integral_sub hiM (hi.const_mul (a x))]
  apply integral_congr_ae
  filter_upwards [hM f] with y hy
  rw [hy]
  ring

/-- The L² norm of the commutator with a bounded Lipschitz coefficient is at most
the product of the support radius and the Lipschitz constant. -/
theorem norm_average_commutator_le {τ : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → ℝ} {L B : ℝ≥0} (ha : LipschitzWith L a) (hB : ∀ x, ‖a x‖ ≤ B) :
    ‖K.average.comp (l2ScalarMultiplier ha.continuous.measurable hB) -
      (l2ScalarMultiplier ha.continuous.measurable hB).comp K.average‖ ≤ (L : ℝ) * τ := by
  rw [← K.localizedCommutator_eq_sub_comp hsupp ha hB]
  exact K.norm_localizedCommutator_le hsupp ha

end Metric

end SymmetricAveragingKernel
end NLW
