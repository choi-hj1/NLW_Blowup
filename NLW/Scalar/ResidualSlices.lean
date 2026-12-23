module

public import NLW.Scalar.PhysicalSource
public import NLW.Scalar.FieldIntegrability

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Residual and coefficient slice integrability

Spatial Cauchy–Schwarz gives the slice integrability used for Fourier inversion in Section 9.4. The
residual pays for the frequency scale of the fourth-order weight, whereas the coefficients use an
unscaled second moment.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

private theorem lpNorm_two_eq_sqrt_integral_sq {f : Space → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    lpNorm f 2 volume = Real.sqrt (∫ x, f x ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf,
    Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem integrable_sq_inv_bracket :
    Integrable (fun x : Space ↦ ((1 + ‖x‖ ^ 2)⁻¹) ^ 2) := by
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Space)) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine hi.congr (.of_forall fun x ↦ ?_)
  change (1 + ‖x‖ ^ 2) ^ (-4 / 2 : ℝ) = ((1 + ‖x‖ ^ 2)⁻¹) ^ 2
  rw [show (-4 / 2 : ℝ) = -2 by norm_num, Real.rpow_neg (by positivity), inv_pow]
  norm_num [Real.rpow_two]

/-- The spatial Cauchy–Schwarz constant for two inhomogeneous derivatives. -/
@[expose] noncomputable def fourierSecondMomentConstant : ℝ :=
  lpNorm (fun x : Space ↦ (1 + ‖x‖ ^ 2)⁻¹) 2 volume

private theorem memLp_scaled_inv_bracket {s : ℝ} (hs : 0 < s) :
    MemLp (fun x : Space ↦ (1 + ‖s • x‖ ^ 2)⁻¹) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    ((by fun_prop : Continuous (fun x : Space ↦ 1 + ‖s • x‖ ^ 2)).inv₀
      (fun _ ↦ by positivity)).aestronglyMeasurable).2
  exact integrable_sq_inv_bracket.comp_smul hs.ne'

private theorem lpNorm_scaled_inv_bracket {s : ℝ} (hs : 0 < s) :
    lpNorm (fun x : Space ↦ (1 + ‖s • x‖ ^ 2)⁻¹) 2 volume =
      Real.sqrt ((s ^ 3)⁻¹) * fourierSecondMomentConstant := by
  rw [fourierSecondMomentConstant,
    lpNorm_two_eq_sqrt_integral_sq (memLp_scaled_inv_bracket hs).aestronglyMeasurable,
    lpNorm_two_eq_sqrt_integral_sq (by
      simpa only [one_smul] using (memLp_scaled_inv_bracket zero_lt_one).aestronglyMeasurable),
    Measure.integral_comp_smul_of_nonneg volume
      (fun x : Space ↦ ((1 + ‖x‖ ^ 2)⁻¹) ^ 2) s (hR := hs.le),
    finrank_euclideanSpace_fin, smul_eq_mul, Real.sqrt_mul (by positivity)]

private theorem integrable_lpNorm_le_of_inverse_weight {q v : Space → ℂ} {b : Space → ℝ}
    (hq : AEStronglyMeasurable q volume) (hv : MemLp v 2 volume) (hb : MemLp b 2 volume)
    (h : ∀ x, ‖q x‖ ≤ ‖b x‖ * ‖v x‖) :
    Integrable q ∧ lpNorm q 1 volume ≤ lpNorm b 2 volume * lpNorm v 2 volume := by
  have hprod : MemLp (b • v) 1 volume := hb.smul hv
  have hdom : ∀ x, ‖q x‖ ≤ ‖(b • v) x‖ := fun x ↦ by
    change ‖q x‖ ≤ ‖b x • v x‖
    rw [norm_smul]
    exact h x
  have hq₁ := hprod.of_le hq (.of_forall hdom)
  refine ⟨memLp_one_iff_integrable.mp hq₁, ?_⟩
  simp only [← toReal_eLpNorm, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hb.eLpNorm_ne_top hv.eLpNorm_ne_top)
  exact (eLpNorm_mono_ae hq (.of_forall hdom)).trans
    (eLpNorm_smul_le_mul_eLpNorm hb.aestronglyMeasurable hv.aestronglyMeasurable)

/-- The inhomogeneous second spatial Fourier moment controls the Fourier mass
with a constant independent of the scale. -/
theorem integrable_lpNorm_le_of_fourier_second_moment {q : Space → ℂ}
    (hq₂ : MemLp (fun x : Space ↦ (1 + ‖x‖ ^ 2) • q x) 2 volume) :
    Integrable q ∧ lpNorm q 1 volume ≤ fourierSecondMomentConstant *
      lpNorm (fun x : Space ↦ (1 + ‖x‖ ^ 2) • q x) 2 volume := by
  have hb : MemLp (fun x : Space ↦ (1 + ‖x‖ ^ 2)⁻¹) 2 volume := by
    simpa only [one_smul] using memLp_scaled_inv_bracket zero_lt_one
  have hcancel (x : Space) : (1 + ‖x‖ ^ 2)⁻¹ • ((1 + ‖x‖ ^ 2) • q x) = q x := by
    rw [← mul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hq : AEStronglyMeasurable q volume :=
    (hb.aestronglyMeasurable.smul hq₂.aestronglyMeasurable).congr (.of_forall hcancel)
  exact integrable_lpNorm_le_of_inverse_weight hq hq₂ hb fun x ↦ by
    rw [← norm_smul, hcancel]

private theorem one_add_scaled_norm_sq_le_two_d4 (H : ℝ) (x : Space) :
    1 + ‖H ^ 5 • x‖ ^ 2 ≤ 2 * d4 H (japaneseBracket x) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, d4]
  have hbr : ‖x‖ ^ 2 ≤ japaneseBracket x ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) (norm_le_japaneseBracket x) 2
  have hmul := mul_le_mul_of_nonneg_left hbr (sq_nonneg (H ^ 5))
  rw [← mul_pow] at hmul
  nlinarith only [hmul, sq_nonneg ((H ^ 5 * japaneseBracket x) ^ 2 - 1)]

/-- Cauchy–Schwarz with a rescaled reciprocal second moment bounds the
Fourier mass of a residual by its fourth-order weighted norm. -/
theorem integrable_lpNorm_le_of_d4_residual_slice {H F₀ : ℝ} {W : Space → ℝ}
    {R : Space → ℂ} (hH : 0 < H) (hW : ∀ x, Real.exp F₀ ≤ W x)
    (hR : AEStronglyMeasurable R volume)
    (hr : MemLp (fun x ↦ (W x * d4 H (japaneseBracket x)) • R x) 2 volume) :
    Integrable R ∧ lpNorm R 1 volume ≤
      2 * fourierSecondMomentConstant * Real.sqrt ((H ^ (15 : ℕ))⁻¹) *
        (Real.exp F₀)⁻¹ *
        lpNorm (fun x ↦ (W x * d4 H (japaneseBracket x)) • R x) 2 volume := by
  let b := fun x : Space ↦ (1 + ‖H ^ 5 • x‖ ^ 2)⁻¹
  let v := fun x : Space ↦ (W x * d4 H (japaneseBracket x)) • R x
  let k := 2 * (Real.exp F₀)⁻¹
  have hb : MemLp b 2 volume := memLp_scaled_inv_bracket (pow_pos hH _)
  have hk : 0 < k := by dsimp [k]; positivity
  have hdom (x : Space) : ‖R x‖ ≤ ‖b x‖ * ‖(k • v) x‖ := by
    have hd : 0 < d4 H (japaneseBracket x) := by unfold d4; positivity
    have hw := (Real.exp_pos F₀).trans_le (hW x)
    have hratio : 1 + ‖H ^ 5 • x‖ ^ 2 ≤ k * (W x * d4 H (japaneseBracket x)) := by
      apply (one_add_scaled_norm_sq_le_two_d4 H x).trans
      dsimp only [k]
      rw [mul_assoc, ← mul_assoc (Real.exp F₀)⁻¹]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_mul_of_one_le_left hd.le
      exact (one_le_inv_mul₀ (Real.exp_pos F₀)).2 (hW x)
    have hbpos : 0 < 1 + ‖H ^ 5 • x‖ ^ 2 := by positivity
    dsimp only [b]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le), Pi.smul_apply]
    change ‖R x‖ ≤ _ * ‖k • ((W x * d4 H (japaneseBracket x)) • R x)‖
    simp only [norm_smul, Real.norm_of_nonneg hk.le, Real.norm_of_nonneg (mul_pos hw hd).le]
    simp only [norm_smul] at hratio hbpos
    rw [← mul_assoc k, ← mul_assoc]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact (one_le_inv_mul₀ hbpos).2 hratio
  obtain ⟨hi, hle⟩ := integrable_lpNorm_le_of_inverse_weight hR (hr.const_smul k) hb hdom
  refine ⟨hi, hle.trans_eq ?_⟩
  rw [show lpNorm b 2 volume = _ from lpNorm_scaled_inv_bracket (pow_pos hH 5),
    lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hk.le, ← pow_mul]
  dsimp only [k, v]
  ring

/-- Joint square integrability of the fourth-order weighted residual also
gives Fourier integrability on almost every slice. -/
theorem ae_integrable_residual_slice_of_joint_weighted_memLp
    {μ : Measure ℝ} [SFinite μ] {H F₀ : ℝ → ℝ}
    {W : ℝ × Space → ℝ} {R : ℝ × Space → ℂ}
    (hH : ∀ᵐ a ∂μ, 0 < H a) (hW : ∀ᵐ a ∂μ, ∀ x, Real.exp (F₀ a) ≤ W (a, x))
    (hR : Measurable R)
    (hw : Measurable (fun z : ℝ × Space ↦ (W z * d4 (H z.1) (japaneseBracket z.2)) • R z))
    (hr : MemLp (fun z : ℝ × Space ↦ (W z * d4 (H z.1) (japaneseBracket z.2)) • R z)
      2 (μ.prod volume)) :
    ∀ᵐ a ∂μ, Integrable (fun x ↦ R (a, x)) := by
  obtain ⟨hslice, _, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hw hr
  filter_upwards [hH, hW, hslice] with a ha hwa hra
  exact (integrable_lpNorm_le_of_d4_residual_slice ha hwa
    (hR.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hra).1

section

variable {h δ C D_R t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "U" => (fun a (x : Space) ↦ W (a, x) * d4 (H a) (japaneseBracket x))

private theorem exp_le_thresholdWeight_of_nonneg {L : Finset ℕ} {K Δ : ℕ → ℝ}
    {f s scale lam : ℝ} (hΔ : ∀ i ∈ L, 0 ≤ Δ i) :
    Real.exp f ≤ thresholdWeight L K Δ f s scale lam := by
  unfold thresholdWeight
  apply Real.exp_le_exp.mpr
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i hi ↦ hΔ i (mem_thresholdLevels.mp hi).1

/-- The scheduled weighted residual estimate in Section 9.4 gives integrable slices with an explicit
decaying bound, almost everywhere on the tail. -/
theorem ae_integrable_residual_slice_of_weighted_bound {R : ℝ × Space → ℂ}
    (hh : 0 < h) (hR : Measurable R)
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hr : ∀ᵐ a ∂μ[t₀],
      MemLp (fun x ↦ U a x • R (a, x)) 2 volume ∧
        lpNorm (fun x ↦ U a x • R (a, x)) 2 volume ≤ D_R * Real.exp (F₀ a) * H a ^ 180) :
    ∀ᵐ a ∂μ[t₀], Integrable (fun x ↦ R (a, x)) ∧
      lpNorm (fun x ↦ R (a, x)) 1 volume ≤
        2 * fourierSecondMomentConstant * D_R * H a ^ (345 / 2 : ℝ) := by
  filter_upwards [hΔ, hr] with a haΔ har
  have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hw (x : Space) : Real.exp (F₀ a) ≤ W (a, x) := by
    exact exp_le_thresholdWeight_of_nonneg haΔ
  obtain ⟨hi, hb⟩ := integrable_lpNorm_le_of_d4_residual_slice hH hw
    (hR.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable har.1
  refine ⟨hi, hb.trans (le_trans (mul_le_mul_of_nonneg_left har.2 ?_) ?_)⟩
  · unfold fourierSecondMomentConstant
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg)
      (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.exp_pos _).le)
  · have hpow : Real.sqrt ((H a ^ (15 : ℕ))⁻¹) * H a ^ 180 = H a ^ (345 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul hH.le,
        ← Real.rpow_natCast (H a) 180, ← Real.rpow_add hH]
      norm_num
    calc
      _ = (2 * fourierSecondMomentConstant * D_R) *
          ((Real.exp (F₀ a))⁻¹ * Real.exp (F₀ a)) *
          (Real.sqrt ((H a ^ (15 : ℕ))⁻¹) * H a ^ 180) := by ring
      _ = 2 * fourierSecondMomentConstant * D_R * H a ^ (345 / 2 : ℝ) := by
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one, hpow]
      _ ≤ _ := le_rfl

/-- The residual Fourier mass has a uniform bound in terms of the scale at
the initial tail time. -/
theorem ae_integrable_residual_slice_of_weighted_bound_uniform {R : ℝ × Space → ℂ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hDR : 0 ≤ D_R) (hR : Measurable R)
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hr : ∀ᵐ a ∂μ[t₀],
      MemLp (fun x ↦ U a x • R (a, x)) 2 volume ∧
        lpNorm (fun x ↦ U a x • R (a, x)) 2 volume ≤ D_R * Real.exp (F₀ a) * H a ^ 180) :
    ∀ᵐ a ∂μ[t₀], Integrable (fun x ↦ R (a, x)) ∧
      lpNorm (fun x ↦ R (a, x)) 1 volume ≤
        2 * fourierSecondMomentConstant * D_R * H t₀ ^ (345 / 2 : ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_integrable_residual_slice_of_weighted_bound hh hR hΔ hr] with a ha hb
  refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
  · have hH : H a ≤ H t₀ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.le
      exact mul_le_mul_of_nonpos_left (le_of_lt ha) (neg_nonpos.mpr hδ)
    exact Real.rpow_le_rpow (mul_pos hh (Real.exp_pos _)).le hH (by norm_num)
  · unfold fourierSecondMomentConstant
    exact mul_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg) hDR

end

/-- Separate zeroth and second Fourier moments give the inhomogeneous
moment bound used for the coefficients. -/
theorem integrable_lpNorm_le_of_fourier_moments {q : Space → ℂ}
    (h₀ : MemLp q 2 volume) (h₂ : MemLp (fun x ↦ ‖x‖ ^ 2 • q x) 2 volume) :
    Integrable q ∧ lpNorm q 1 volume ≤ fourierSecondMomentConstant *
      (lpNorm q 2 volume + lpNorm (fun x ↦ ‖x‖ ^ 2 • q x) 2 volume) := by
  have heq : (fun x : Space ↦ (1 + ‖x‖ ^ 2) • q x) = q + (fun x ↦ ‖x‖ ^ 2 • q x) := by
    funext x
    rw [add_smul, one_smul, Pi.add_apply]
  obtain ⟨hi, hb⟩ := integrable_lpNorm_le_of_fourier_second_moment
    (heq ▸ h₀.add h₂)
  rw [heq] at hb
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left (lpNorm_add_le h₀ (by norm_num))
    lpNorm_nonneg)⟩

/-- A uniform second-moment bound supplies integrable coefficient slices and
a uniform bound on their Fourier mass. -/
theorem ae_integrable_coefficient_slice_of_fourier_second_moment
    {μ : Measure ℝ} {c : ℝ → Space → ℂ} {D : ℝ}
    (hc : ∀ᵐ a ∂μ,
      MemLp (fun x : Space ↦ (1 + ‖x‖ ^ 2) • c a x) 2 volume ∧
        lpNorm (fun x : Space ↦ (1 + ‖x‖ ^ 2) • c a x) 2 volume ≤ D) :
    ∀ᵐ a ∂μ, Integrable (c a) ∧ lpNorm (c a) 1 volume ≤ fourierSecondMomentConstant * D := by
  filter_upwards [hc] with a ha
  obtain ⟨hi, hb⟩ := integrable_lpNorm_le_of_fourier_second_moment ha.1
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left ha.2 lpNorm_nonneg)⟩

section

variable {p : ℕ} {h δ C D D₂ D_R Cq t₀ : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "f" => sourceFullExponent levels Δ F₀
local notation "U" => (fun a (x : Space) ↦ W (a, x) * d4 (H a) (japaneseBracket x))
local notation "V" => (fun a (x : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (F₀ a) C (H a)
    (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x))
local notation "fieldMass" => (fun (a : ℝ) (v : Space → ℂ) ↦
  fieldTimeWeight h δ a * lpNorm v 1 volume)
local notation "weightedField" => (fun (a : ℝ) (v : Space → ℂ) ↦
  lpNorm (fun x ↦ V a x • v x) 2 volume)

/-- The late source fixed point satisfies its physical polynomial identity. The residual uses its
weighted fourth-order bound and the coefficients use uniform second moments. The field uses the
mixed time bounds of Section 9.4. -/
theorem eventually_existsUnique_sourceDecode_nonproduct_fixedPoint_of_residual_slices
    (c : ℕ → ℝ → Space → ℂ) (R : ℝ × Space → ℂ) (q : ∀ t, E[t] → ℝ → Space → ℂ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hDR : 0 ≤ D_R) (hCq : 0 ≤ Cq)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (hR : Measurable R)
    (hRslice : ∀ᵐ a ∂μ[t₀],
      let r := fun x : Space ↦ U a x • R (a, x)
      MemLp r 2 volume ∧ lpNorm r 2 volume ≤ D_R * Real.exp (F₀ a) * H a ^ 180)
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    (hcoeff : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀],
      MemLp (fun x ↦ U a x • c l a x) 2 volume ∧
        lpNorm (fun x ↦ U a x • c l a x) 2 volume ≤ D * Real.exp (F₀ a))
    (hcoeffMoment : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀],
      MemLp (fun x : Space ↦ (1 + ‖x‖ ^ 2) • c l a x) 2 volume ∧
        lpNorm (fun x : Space ↦ (1 + ‖x‖ ^ 2) • c l a x) 2 volume ≤ D₂)
    (hq : ∀ t ≥ t₀, ∀ u, Measurable (Function.uncurry (q t u)))
    (hqAdd : ∀ t ≥ t₀, ∀ x y,
      Function.uncurry (q t (x + y)) =ᵐ[sourceTailMeasure t]
        Function.uncurry (q t x) + Function.uncurry (q t y))
    (hqSmul : ∀ t ≥ t₀, ∀ (r : ℝ) u,
      Function.uncurry (q t (r • u)) =ᵐ[sourceTailMeasure t] r • Function.uncurry (q t u))
    (hfieldSlice : ∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t],
      MemLp (fun x ↦ V a x • q t u a x) 2 volume ∧
        fieldMass a (q t u a) ≤ Cq * ‖u‖)
    (hfieldTime : ∀ t ≥ t₀, ∀ u,
      MemLp (fun a ↦ fieldMass a (q t u a)) 2 (μ[t]) ∧
        MemLp (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ∧
        lpNorm (fun a ↦ fieldMass a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖ ∧
        lpNorm (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖) :
    ∀ᶠ t in atTop, ∃! F : E[t], ‖F‖ ≤ 1 ∧
      (∀ᵐ z ∂sourceTailMeasure t,
        sourceDecode H f W F z =
          R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F) z) ∧
      ∀ᵐ a ∂μ[t], Integrable (fun ξ ↦ sourceDecode H f W F (a, ξ)) ∧ ∀ x : Space,
        𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x =
          𝓕⁻ (fun ξ ↦ R (a, ξ)) x - ∑ l ∈ Finset.Icc 2 p,
            H a ^ (-2 : ℝ) • (𝓕⁻ (c l a) x * (𝓕⁻ (q t F a) x) ^ l) := by
  have hRintegrable :=
    (ae_integrable_residual_slice_of_weighted_bound hh hR
      (hΔ.mono fun _ ha i hi ↦ (ha i hi).1) hRslice).mono fun _ ha ↦ ha.1
  have hcoeff' (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∀ᵐ a ∂μ[t₀], Integrable (c l a) ∧ MemLp (fun x ↦ U a x • c l a x) 2 volume ∧
        lpNorm (c l a) 1 volume ≤ max D (fourierSecondMomentConstant * D₂) ∧
        lpNorm (fun x ↦ U a x • c l a x) 2 volume ≤
          max D (fourierSecondMomentConstant * D₂) * Real.exp (F₀ a) := by
    filter_upwards [hcoeff l hl,
      ae_integrable_coefficient_slice_of_fourier_second_moment (hcoeffMoment l hl)]
      with a ha hm
    exact ⟨hm.1, ha.1, hm.2.trans (le_max_right _ _),
      ha.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  have hfieldSlice' (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) :
      ∀ᵐ a ∂μ[t], Integrable (q t u a) ∧ MemLp (fun x ↦ V a x • q t u a x) 2 volume ∧
        fieldMass a (q t u a) ≤ Cq * ‖u‖ := by
    have hle : μ[t] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)
    filter_upwards [ae_mono hle hΔ, hfieldSlice t ht u] with a ha hv
    have hW (x : Space) : Real.exp (F₀ a) ≤
        thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (F₀ a) C (H a)
          (japaneseBracket x) :=
      exp_le_thresholdWeight_of_nonneg fun i hi ↦ (ha i hi).1
    have hqa : AEStronglyMeasurable (q t u a) volume :=
      ((hq t ht u).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hi := integrable_lpNorm_le_of_d4_residual_slice
      (mul_pos hh (Real.exp_pos (-δ * a))) hW hqa hv.1
    exact ⟨hi.1, hv⟩
  exact eventually_existsUnique_sourceDecode_nonproduct_fixedPoint_with_physical_identity c R q
    hh hh₁ hδ ht₀ hC (hD.trans (le_max_left _ _)) hDR hCq hK hgap hactive hΔ hcap hR
    hRintegrable hRslice hc hcoeff' hq hqAdd hqSmul hfieldSlice' hfieldTime

end

end NLW
