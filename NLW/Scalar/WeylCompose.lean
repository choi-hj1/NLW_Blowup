module

public import NLW.Statement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact composition of Fourier-side Weyl operators

Two successive shifts give a product-measure integral whose amplitudes are evaluated at
opposite signed displacements from the common midpoint. Polynomial shift moments justify
the integral for every output frequency, including for measures with atoms.
-/

public section

namespace NLW

open MeasureTheory
open scoped ComplexConjugate

/-- Fourier-side Weyl action with shift measure `μ` and amplitude indexed by the shift. -/
@[expose] noncomputable def weylFourierOp (μ : Measure Space) (q : Space → Space → ℂ)
    (v : Space → ℂ) (ξ : Space) : ℂ :=
  ∫ z, q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z) ∂μ

/-- The ordered product of the two shift amplitudes at a common midpoint. -/
@[expose] noncomputable def weylComposeAmplitude (q f : Space → Space → ℂ) (z z' ξm : Space) : ℂ :=
  q z (ξm + (1 / 2 : ℝ) • z') * f z' (ξm - (1 / 2 : ℝ) • z)

private theorem half_smul_add_half_smul (z : Space) :
    (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
  rw [← add_smul]
  norm_num

private theorem weylComposeAmplitude_eq (q f : Space → Space → ℂ) (ξ z z' : Space) :
    weylComposeAmplitude q f z z' (ξ - (1 / 2 : ℝ) • (z + z')) =
      q z (ξ - (1 / 2 : ℝ) • z) * f z' (ξ - z - (1 / 2 : ℝ) • z') := by
  unfold weylComposeAmplitude
  rw [smul_add]
  rw [show ξ - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z') + (1 / 2 : ℝ) • z' =
    ξ - (1 / 2 : ℝ) • z by abel]
  rw [show ξ - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z') - (1 / 2 : ℝ) • z =
    ξ - z - (1 / 2 : ℝ) • z' by
      calc
        _ = ξ - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) - (1 / 2 : ℝ) • z' := by abel
        _ = _ := by rw [half_smul_add_half_smul]]

private theorem norm_half_smul_le (z : Space) : ‖(1 / 2 : ℝ) • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  linarith only [norm_nonneg z]

private theorem weyl_first_weight_le (ξ z : Space) :
    1 + ‖z‖ + ‖ξ - (1 / 2 : ℝ) • z‖ ≤ (2 + ‖ξ‖) * (1 + ‖z‖) := by
  have hs := norm_sub_le ξ ((1 / 2 : ℝ) • z)
  nlinarith only [hs, norm_half_smul_le z, norm_nonneg ξ,
    mul_nonneg (norm_nonneg ξ) (norm_nonneg z)]

private theorem weyl_second_weight_le (ξ z z' : Space) :
    1 + ‖z'‖ + ‖ξ - z - (1 / 2 : ℝ) • z'‖ ≤
      ((2 + ‖ξ‖) * (1 + ‖z‖)) * (1 + ‖z'‖) := by
  have hs := norm_sub_le (ξ - z) ((1 / 2 : ℝ) • z')
  have hz := norm_sub_le ξ z
  have hbase : 2 + ‖ξ‖ + ‖z‖ ≤ (2 + ‖ξ‖) * (1 + ‖z‖) := by
    nlinarith only [norm_nonneg z, mul_nonneg (norm_nonneg ξ) (norm_nonneg z)]
  calc
    _ ≤ (2 + ‖ξ‖ + ‖z‖) * (1 + ‖z'‖) := by
      nlinarith only [hs, hz, norm_half_smul_le z', norm_nonneg z',
        mul_nonneg (norm_nonneg ξ) (norm_nonneg z'),
        mul_nonneg (norm_nonneg z) (norm_nonneg z')]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbase (by positivity)

/-- The exact midpoint integrand is absolutely integrable for bounded measurable inputs
(in particular bounded compactly supported inputs). The shift moments are of degrees
`m + n` for the outer measure and `n` for the inner measure when the amplitudes have joint
polynomial growth of degrees `m` and `n`, respectively. -/
theorem integrable_weyl_compose_integrand {μ ν : Measure Space}
    {q f : Space → Space → ℂ} {v : Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hv : Measurable v) {m n : ℕ} {Cq Cf B : ℝ}
    (hCq : 0 ≤ Cq) (hCf : 0 ≤ Cf)
    (hq_growth : ∀ z η, ‖q z η‖ ≤ Cq * (1 + ‖z‖ + ‖η‖) ^ m)
    (hf_growth : ∀ z η, ‖f z η‖ ≤ Cf * (1 + ‖z‖ + ‖η‖) ^ n)
    (hv_bound : ∀ η, ‖v η‖ ≤ B)
    (hμ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (m + n)) μ)
    (hν : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ n) ν) (ξ : Space) :
    Integrable (fun s : Space × Space ↦
      weylComposeAmplitude q f s.1 s.2 (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) *
        v (ξ - (s.1 + s.2))) (μ.prod ν) := by
  let K := Cq * (2 + ‖ξ‖) ^ m * (Cf * (2 + ‖ξ‖) ^ n) * B
  have hm := (hμ.mul_prod hν).const_mul K
  have hB : 0 ≤ B := (norm_nonneg (v 0)).trans (hv_bound 0)
  simp_rw [weylComposeAmplitude_eq]
  refine hm.mono' ?_ (Filter.Eventually.of_forall ?_)
  · have hqarg : Measurable (fun s : Space × Space ↦ (s.1, ξ - (1 / 2 : ℝ) • s.1)) := by
      fun_prop
    have hfarg : Measurable (fun s : Space × Space ↦ (s.2, ξ - s.1 - (1 / 2 : ℝ) • s.2)) := by
      fun_prop
    have hvarg : Measurable (fun s : Space × Space ↦ ξ - (s.1 + s.2)) := by fun_prop
    exact (((hq.comp hqarg).mul (hf.comp hfarg)).mul (hv.comp hvarg)).aestronglyMeasurable
  · rintro ⟨z, z'⟩
    dsimp only
    rw [norm_mul, norm_mul]
    have hqb : ‖q z (ξ - (1 / 2 : ℝ) • z)‖ ≤
        Cq * ((2 + ‖ξ‖) * (1 + ‖z‖)) ^ m :=
      (hq_growth _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (weyl_first_weight_le ξ z) _) hCq)
    have hfb : ‖f z' (ξ - z - (1 / 2 : ℝ) • z')‖ ≤
        Cf * (((2 + ‖ξ‖) * (1 + ‖z‖)) * (1 + ‖z'‖)) ^ n :=
      (hf_growth _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (weyl_second_weight_le ξ z z') _) hCf)
    calc
      _ ≤ (Cq * ((2 + ‖ξ‖) * (1 + ‖z‖)) ^ m) *
          (Cf * (((2 + ‖ξ‖) * (1 + ‖z‖)) * (1 + ‖z'‖)) ^ n) * B :=
        mul_le_mul (mul_le_mul hqb hfb (norm_nonneg _) ((norm_nonneg _).trans hqb))
          (hv_bound _) (norm_nonneg _) (by positivity)
      _ = _ := by
        simp only [K, mul_pow, pow_add]
        ring

/-- Successive Fourier-side Weyl actions equal a single product-measure integral evaluated
at the midpoint of the total shift. This identity holds pointwise under explicit absolute
moment assumptions and allows arbitrary finite positive shift measures. -/
theorem weyl_fourier_op_comp {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hv : Measurable v) {m n : ℕ} {Cq Cf B : ℝ}
    (hCq : 0 ≤ Cq) (hCf : 0 ≤ Cf)
    (hq_growth : ∀ z η, ‖q z η‖ ≤ Cq * (1 + ‖z‖ + ‖η‖) ^ m)
    (hf_growth : ∀ z η, ‖f z η‖ ≤ Cf * (1 + ‖z‖ + ‖η‖) ^ n)
    (hv_bound : ∀ η, ‖v η‖ ≤ B)
    (hμ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (m + n)) μ)
    (hν : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ n) ν) (ξ : Space) :
    weylFourierOp μ q (weylFourierOp ν f v) ξ =
      ∫ s : Space × Space,
        weylComposeAmplitude q f s.1 s.2 (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) *
          v (ξ - (s.1 + s.2)) ∂(μ.prod ν) := by
  rw [integral_prod _ (integrable_weyl_compose_integrand hq hf hv hCq hCf
    hq_growth hf_growth hv_bound hμ hν ξ)]
  simp only [weylFourierOp, weylComposeAmplitude_eq, sub_add_eq_sub_sub,
    ← integral_const_mul, mul_assoc]

/-- For the pairing linear in its first argument, the formal adjoint conjugates the
amplitude and reflects the shift measure. A finite moment and compact support of the
continuous pairing test justify the change of variables and both uses of Fubini. -/
theorem weyl_fourier_op_adjoint {μ : Measure Space} [IsFiniteMeasure μ]
    {q : Space → Space → ℂ} {v w : Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hv : Measurable v)
    (hw : Continuous w) (hw_support : HasCompactSupport w)
    {m : ℕ} {C B : ℝ} (hC : 0 ≤ C)
    (hq_growth : ∀ z η, ‖q z η‖ ≤ C * (1 + ‖z‖ + ‖η‖) ^ m)
    (hv_bound : ∀ η, ‖v η‖ ≤ B)
    (hμ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ m) μ) :
    (∫ ξ, weylFourierOp μ q v ξ * conj (w ξ)) =
      ∫ η, v η * conj (weylFourierOp (μ.map fun z : Space ↦ -z)
        (fun z ξ ↦ conj (q (-z) ξ)) w η) := by
  obtain ⟨R, hR, hsupport⟩ := hw_support.isBounded.exists_pos_norm_le
  have hB : 0 ≤ B := (norm_nonneg (v 0)).trans (hv_bound 0)
  let K (s : Space × Space) :=
    q s.1 (s.2 - (1 / 2 : ℝ) • s.1) * v (s.2 - s.1) * conj (w s.2)
  have hK : Integrable K (μ.prod volume) := by
    have hw_int : Integrable w volume := hw.integrable_of_hasCompactSupport hw_support
    have hmajor := (hμ.mul_prod hw_int.norm).const_mul (C * (2 + R) ^ m * B)
    refine hmajor.mono' ?_ (Filter.Eventually.of_forall ?_)
    · have hqarg : Measurable (fun s : Space × Space ↦
          (s.1, s.2 - (1 / 2 : ℝ) • s.1)) := by fun_prop
      have hvarg : Measurable (fun s : Space × Space ↦ s.2 - s.1) := by fun_prop
      exact (((hq.comp hqarg).mul (hv.comp hvarg)).mul
        (Complex.continuous_conj.measurable.comp (hw.measurable.comp measurable_snd))
        ).aestronglyMeasurable
    · rintro ⟨z, ξ⟩
      by_cases hz : w ξ = 0
      · simp [K, hz]
      have hξ : ‖ξ‖ ≤ R := hsupport ξ (subset_tsupport w hz)
      have hξ' : 2 + ‖ξ‖ ≤ 2 + R := by linarith only [hξ]
      have hweight := (weyl_first_weight_le ξ z).trans
        (mul_le_mul_of_nonneg_right hξ' (by positivity))
      have hq_bound : ‖q z (ξ - (1 / 2 : ℝ) • z)‖ ≤
          C * ((2 + R) * (1 + ‖z‖)) ^ m :=
        (hq_growth _ _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hweight _) hC)
      dsimp only [K]
      rw [norm_mul, norm_mul, Complex.norm_conj]
      calc
        _ ≤ (C * ((2 + R) * (1 + ‖z‖)) ^ m * B) * ‖w ξ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hq_bound (hv_bound _) (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = _ := by simp only [mul_pow]; ring
  let e := MeasurableEquiv.shearAddRight Space
  have he : MeasurePreserving e (μ.prod (volume : Measure Space)) (μ.prod volume) :=
    measurePreserving_prod_add μ volume
  have hK' := he.integrable_comp_of_integrable hK
  have hshift (z η : Space) :
      K (e (z, η)) = q z (η + (1 / 2 : ℝ) • z) * v η * conj (w (η + z)) := by
    change K (z, z + η) = _
    have hhalf : z + η - (1 / 2 : ℝ) • z = η + (1 / 2 : ℝ) • z := by
      calc
        _ = ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + η - (1 / 2 : ℝ) • z := by
          rw [half_smul_add_half_smul]
        _ = _ := by abel
    dsimp only [K]
    rw [hhalf, add_sub_cancel_left, add_comm z η]
  have hreflect (η : Space) :
      weylFourierOp (μ.map fun z : Space ↦ -z) (fun z ξ ↦ conj (q (-z) ξ)) w η =
        ∫ z, conj (q z (η + (1 / 2 : ℝ) • z)) * w (η + z) ∂μ := by
    change (∫ z, conj (q (-z) (η - (1 / 2 : ℝ) • z)) * w (η - z)
      ∂(μ.map (MeasurableEquiv.neg Space))) = _
    rw [integral_map_equiv (MeasurableEquiv.neg Space)]
    congr 1
    funext z
    change conj (q (-(-z)) (η - (1 / 2 : ℝ) • (-z))) * w (η - (-z)) = _
    simp only [neg_neg, smul_neg, sub_neg_eq_add]
  calc
    _ = ∫ s, K s ∂(μ.prod volume) := by
      rw [integral_prod_symm _ hK]
      simp only [weylFourierOp, ← integral_mul_const, K]
    _ = ∫ s, (K ∘ e) s ∂(μ.prod volume) := (he.integral_comp' K).symm
    _ = _ := by
      rw [integral_prod_symm _ hK']
      simp only [Function.comp_apply, hshift, hreflect, ← integral_conj, ← integral_const_mul,
        map_mul, Complex.conj_conj]
      congr 1
      funext η
      congr 1
      funext z
      ring

end NLW
