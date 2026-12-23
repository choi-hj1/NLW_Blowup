module

public import NLW.Scalar.LevelGapPhysicalEnergyAssembly
public import NLW.Scalar.LevelGapTruncation

import all NLW.Scalar.LevelGapActualAnnulus
import all NLW.Scalar.LevelGapPhysicalEvolution
import all NLW.Scalar.LevelGapProjectedTransport
import all NLW.Scalar.LevelGapSymbolCurves
import all NLW.Scalar.AnnularCost
import NLW.Acoustic.GraphLevelPotentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower-order sources for the physical Hill pairing

The adjoint output is evaluated on the original compact test. The
zeroth-order evolution coefficients and the forcing enter through
localized Fourier pairings.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- The lower-order source after the two Hill principal terms have been
removed from the transport equations. The lower-left entry multiplies the
original displacement, so it contains no inverse scale. -/
@[expose] def physicalGapLowerSource (δ b : ℝ) (W q Z₁ w Dw U : ℝ) : ℝ × ℝ :=
  (δ * Z₁, U - 2 * b * Dw - (b ^ 2 + W + q) * w)

/-- The lower-order source uses the full physical adjoint output. In
particular, no drift derivatives from the transport square are dropped. -/
theorem physical_gap_lower_source_eq
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {V w : ST → ℝ} {h δ b : ℝ} (hh : 0 < h) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hg : ∀ j k, ContDiff ℝ ∞ (g j k)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (q : ST → ℝ) (x : ST) :
    let H := sourceScheduleScale h δ x.1
    let e := levelPhysicalCoordinates
    let D := scalarTransport (E := ℝ) (fun j ↦ B j ∘ e)
    let z := (H⁻¹ * w x, D (w ∘ e) (e.symm x))
    let W := V x - H⁻¹ ^ 2 * V₀ x.1
    let d := fun i (f : ST → ℝ) y ↦ fderiv ℝ f y (0, levelGapSpatialDirection i)
    let dt := physicalLevelTimeDerivative
    let c := fun y ↦ (∑ i, d i (B i) y) / 2 + b
    let U := dt (dt w) x + (∑ i, 2 * B i x * d i (dt w) x) + (2 * c x) * dt w x +
      (∑ i, ∑ j, (B i x * B j x - g i j x) * d i (d j w) x) +
      (∑ i, (dt (B i) x + (∑ j, B j x * d j (B i) x) +
        2 * c x * B i x - ∑ j, d j (g j i) x) * d i w x) +
      (dt c x + (∑ i, B i x * d i c x) + (c x) ^ 2 + V x) * w x
    annularPhysicalRemainder δ b H W (q x) z +
        (0, physicalLevelOperator B g V b w x) =
      physicalGapLowerSource δ b W (q x) z.1 (w x) z.2 U := by
  intro H e D z W d dt c U
  have hH : H ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hU : physicalLevelOperator B g V b w x = U :=
    physicalLevelOperator_differential_expansion hB hg hw b x
  rw [hU, annularPhysicalRemainder, physicalGapLowerSource]
  apply Prod.ext
  · change δ * z.1 + 0 = δ * z.1
    exact add_zero _
  · change -2 * b * z.2 - H * (b ^ 2 + W + q x) * (H⁻¹ * w x) + U =
      U - 2 * b * z.2 - (b ^ 2 + W + q x) * w x
    field_simp [hH]
    ring

/-- A coefficient times an annular Weyl action uses the enlarged projection
on the two local inputs. The separated term uses the absolute moment of
the actual pair of shifts. -/
theorem norm_level_gap_lower_source_pairing_le
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H K C : ℝ} (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    {m : Space → ℂ} {q : Space → Space → ℂ} {A : Space → ℝ}
    (hm : Measurable m) (hq : Measurable (Function.uncurry q)) (hA : Measurable A)
    (hqA : ∀ z y, ‖q z y‖ ≤ A z)
    (hband : ∀ z y, q z y ≠ 0 → y ∈ annularBand H K C)
    (hmi : Integrable (fun z ↦ ‖m z‖) μ) (hAi : Integrable A ν)
    (n : ℕ)
    (hn : Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n * (‖m p.1‖ * A p.2)) (μ.prod ν))
    (u v f : L²)
    (hf : ⇑f =ᵐ[volume] weylPairIntegral μ ν
      (fun p y ↦ m p.1 * q p.2 (y - (1 / 2 : ℝ) • p.1)) u) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    ‖inner ℂ v f‖ ≤
      ((∫ z, ‖m z‖ ∂μ) * (∫ z, A z ∂ν)) * (‖P v‖ * ‖P u‖) +
      ((H / (K / (2 * C))) ^ n *
        ∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ n * (‖m p.1‖ * A p.2) ∂(μ.prod ν)) *
        (‖v‖ * ‖u‖) := by
  intro P
  obtain ⟨R, E, hRE, hP, hR, hE⟩ :=
    level_gap_mul_weyl_shift_bound hH hK hC hm hq hA hqA hband hmi hAi n hn
  have he : f = R u + E u := Lp.ext (hf.trans (hRE u).symm)
  have hop (L : L² →L[ℂ] L²) (s t : L²) :
      ‖inner ℂ s (L t)‖ ≤ ‖L‖ * (‖s‖ * ‖t‖) := by
    calc
      _ ≤ ‖s‖ * ‖L t‖ := norm_inner_le_norm _ _
      _ ≤ ‖s‖ * (‖L‖ * ‖t‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm t) (norm_nonneg _)
      _ = _ := by ring
  rw [he, inner_add_right, hP]
  exact (norm_add_le _ _).trans (add_le_add
    ((hop R (P v) (P u)).trans (mul_le_mul_of_nonneg_right hR (by positivity)))
    ((hop E v u).trans (mul_le_mul_of_nonneg_right hE (by positivity))))

private theorem lower_gap_shift_congr_ae {μ : Measure Space} [SFinite μ]
    (q : Space → Space → ℂ) {u v : Space → ℂ}
    (hu : Measurable u) (hv : Measurable v) (h : u =ᵐ[volume] v) :
    weylFourierOp μ q u =ᵐ[volume] weylFourierOp μ q v := by
  have hm : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have he : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ z ∂μ, u (x - z) = v (x - z) := by
    have hset : MeasurableSet {p : Space × Space | u (p.1 - p.2) = v (p.1 - p.2)} :=
      measurableSet_eq_fun (hu.comp hm) (hv.comp hm)
    apply (Measure.ae_ae_comm hset).mpr
    exact .of_forall fun z ↦ (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae h
  filter_upwards [he] with x hx
  exact integral_congr_ae (hx.mono fun z hz ↦ congrArg
    (fun c ↦ q z (x - (1 / 2 : ℝ) • z) * c) hz)

private theorem lower_gap_fourier_toLp (u : S) :
    (T (u.toLp 2 volume) : Space → ℂ) =ᵐ[volume] (𝓕 u : S) := by
  have he : T (u.toLp 2 volume) = (𝓕 u : S).toLp 2 volume := SchwartzMap.toLp_fourier_eq u
  rw [he]
  exact (𝓕 u : S).coeFn_toLp two_ne_zero volume

/-- Schwartz multiplication gives the constant-in-midpoint Fourier kernel,
including the zero-shift atom for the constant part. -/
theorem fourier_level_gap_affine_multiplication
    (c : ℂ) (m u : S) :
    let a := fun z : Space ↦ if z = 0 then c else (𝓕 m : S) z
    let f := c • u + adjointSchwartzProduct m u
    (∀ y, f y = (c + m y) * u y) ∧
    (T (f.toLp 2 volume) : Space → ℂ) =ᵐ[volume]
      weylFourierOp (volume + Measure.dirac 0) (fun z (_ : Space) ↦ a z) (T (u.toLp 2 volume)) := by
  intro a f
  have hprod (y : Space) : adjointSchwartzProduct m u y = m y * u y := by
    rw [adjointSchwartzProduct,
      SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul]
  refine ⟨fun y ↦ by simp only [f, add_apply, smul_apply,
    smul_eq_mul, hprod, add_mul], ?_⟩
  refine (lower_gap_fourier_toLp f).trans ?_
  have he := lower_gap_shift_congr_ae (μ := volume + Measure.dirac 0)
    (fun z _ ↦ a z) (𝓕 u : S).continuous.measurable
    (Lp.stronglyMeasurable (T (u.toLp 2 volume))).measurable (lower_gap_fourier_toLp u).symm
  refine (Filter.EventuallyEq.trans ?_ he)
  apply Filter.Eventually.of_forall
  intro x
  change (𝓕 f : S) x = weylFourierOp (volume + Measure.dirac 0) (fun z _ ↦ a z) (𝓕 u : S) x
  dsimp only [a]
  have hi : Integrable (fun z : Space ↦ (𝓕 m : S) z * (𝓕 u : S) (x - z)) := by
    refine ((𝓕 m : S).integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 (𝓕 u : S))).mono'
      (((𝓕 m : S).continuous.mul ((𝓕 u : S).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ (𝓕 u : S) (x - z))
      (norm_nonneg _)
  rw [weyl_fourier_op_volume_add_dirac_zero (fun _ ↦ c) (fun z _ ↦ (𝓕 m : S) z)
    (𝓕 u : S) x hi]
  simp only [f, FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply,
    smul_apply, smul_eq_mul]
  congr 1
  rw [SchwartzMap.fourier_coe, show (adjointSchwartzProduct m u : Space → ℂ) =
    (fun y ↦ m y * u y) from funext hprod, fourier_schwartz_product_integral]
  rfl

private theorem lower_gap_weyl_measurable {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} (hq : Measurable (Function.uncurry q))
    {u : Space → ℂ} (hu : Measurable u) : Measurable (weylFourierOp μ q u) := by
  have hmeas : Measurable (fun p : Space × Space ↦
      q p.2 (p.1 - (1 / 2 : ℝ) • p.2) * u (p.1 - p.2)) :=
    (hq.comp (show Measurable (fun p : Space × Space ↦
      (p.2, p.1 - (1 / 2 : ℝ) • p.2)) by fun_prop)).mul
      (hu.comp (measurable_fst.sub measurable_snd))
  exact (hmeas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

private theorem lower_gap_comp_integrable_ae
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {A B : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ z y, ‖q z y‖ ≤ A z) (hb : ∀ z y, ‖f z y‖ ≤ B z)
    (hAi : Integrable A μ) (hBi : Integrable B ν) (u : L²) :
    ∀ᵐ x ∂(volume : Measure Space), Integrable (fun p : Space × Space ↦
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (μ.prod ν) := by
  let a (p : Space × Space) (y : Space) := weylComposeAmplitude q f p.1 p.2 y
  have haM : Measurable (Function.uncurry a) := by
    apply Measurable.mul
    · exact hq.comp (show Measurable (fun p : (Space × Space) × Space ↦
        (p.1.1, p.2 + (1 / 2 : ℝ) • p.1.2)) by fun_prop)
    · exact hf.comp (show Measurable (fun p : (Space × Space) × Space ↦
        (p.1.2, p.2 - (1 / 2 : ℝ) • p.1.1)) by fun_prop)
  exact pair_integrable_ae haM
    ((hA.comp measurable_fst).mul (hB.comp measurable_snd)) (hAi.mul_prod hBi)
    (fun p y ↦ by
      dsimp only [a, weylComposeAmplitude]
      rw [norm_mul]
      exact mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans (ha p.1 0))) u

/-- Two bounded Weyl actions compose by the actual midpoint two-shift
formula for their square-integrable representatives. -/
theorem level_gap_lower_source_comp_ae
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {A B : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ z y, ‖q z y‖ ≤ A z) (hb : ∀ z y, ‖f z y‖ ≤ B z)
    (hAi : Integrable A μ) (hBi : Integrable B ν)
    {u v w : L²}
    (hv : ⇑v =ᵐ[volume] weylFourierOp ν f u)
    (hw : ⇑w =ᵐ[volume] weylFourierOp μ q v) :
    ⇑w =ᵐ[volume] weylPairIntegral μ ν
      (fun p y ↦ weylComposeAmplitude q f p.1 p.2 y) u := by
  have hi := lower_gap_comp_integrable_ae hq hf hA hB ha hb hAi hBi u
  have hV := lower_gap_weyl_measurable (μ := ν) hf (Lp.stronglyMeasurable u).measurable
  refine hw.trans ((lower_gap_shift_congr_ae q (Lp.stronglyMeasurable v).measurable hV hv).trans ?_)
  filter_upwards [hi] with x hx
  exact weyl_fourier_op_comp_of_integrable q f u x hx

/-- The ordered product with a multiplication coefficient on the input
side also uses the enlarged annulus on both local inputs. -/
theorem norm_level_gap_weyl_mul_pairing_le
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H K C : ℝ} (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    {m : Space → ℂ} {q : Space → Space → ℂ} {A : Space → ℝ}
    (hm : Measurable m) (hq : Measurable (Function.uncurry q)) (hA : Measurable A)
    (hqA : ∀ z y, ‖q z y‖ ≤ A z)
    (hband : ∀ z y, q z y ≠ 0 → y ∈ annularBand H K C)
    (hmi : Integrable (fun z ↦ ‖m z‖) ν) (hAi : Integrable A μ)
    (n : ℕ)
    (hn : Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n * (A p.1 * ‖m p.2‖)) (μ.prod ν))
    (u v f : L²)
    (hf : ⇑f =ᵐ[volume] weylPairIntegral μ ν
      (fun p y ↦ q p.1 (y + (1 / 2 : ℝ) • p.2) * m p.2) u) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    ‖inner ℂ v f‖ ≤
      ((∫ z, A z ∂μ) * (∫ z, ‖m z‖ ∂ν)) * (‖P v‖ * ‖P u‖) +
      ((H / (K / (2 * C))) ^ n *
        ∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ n * (A p.1 * ‖m p.2‖) ∂(μ.prod ν)) *
        (‖v‖ * ‖u‖) := by
  intro P
  let B (p : Space × Space) := H⁻¹ * (A p.1 * ‖m p.2‖)
  let a (p : Space × Space) (y : Space) := q p.1 (y + (1 / 2 : ℝ) • p.2) * m p.2
  have hB : Measurable B := measurable_const.mul
    ((hA.comp measurable_fst).mul (hm.norm.comp measurable_snd))
  have hBi : Integrable B (μ.prod ν) := (hAi.mul_prod hmi).const_mul _
  have ha : Measurable (Function.uncurry a) :=
    (hq.comp (show Measurable (fun p : (Space × Space) × Space ↦
      (p.1.1, p.2 + (1 / 2 : ℝ) • p.1.2)) by fun_prop)).mul (hm.comp measurable_fst.snd)
  have hbound (p y) : ‖a p y‖ ≤ H * B p := by
    dsimp only [B, a]
    rw [← mul_assoc H, mul_inv_cancel₀ hH.ne', one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hqA _ _) (norm_nonneg _)
  have hsupport (p y) (hne : a p y ≠ 0) :
      y ∈ annularBand H K C ∨ y + (1 / 2 : ℝ) • p.2 ∈ annularBand H K C ∨
        y - (1 / 2 : ℝ) • p.1 ∈ annularBand H K C :=
    .inr (.inl (hband p.1 _ (fun hz ↦ hne (by simp only [a, hz, zero_mul]))))
  obtain ⟨R, E, hRE, hP, hR, hE⟩ :=
    exists_level_gap_annular_split hH hK hC ha hB hBi hbound hsupport
  have he : f = R u + E u := Lp.ext (hf.trans (hRE u).symm)
  have hR' : ‖R‖ ≤ (∫ z, A z ∂μ) * (∫ z, ‖m z‖ ∂ν) := by
    refine hR.trans_eq ?_
    simp only [B, integral_const_mul, ← mul_assoc H, mul_inv_cancel₀ hH.ne', one_mul]
    exact integral_prod_mul A (fun z ↦ ‖m z‖)
  have hBn : Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ n * B p)
      (μ.prod ν) := by
    convert hn.const_mul H⁻¹ using 1
    ext p
    dsimp only [B]
    ring
  have hE' := hE n hBn
  have hfactor (p : Space × Space) :
      (‖p.1‖ + ‖p.2‖) ^ n * B p =
        H⁻¹ * ((‖p.1‖ + ‖p.2‖) ^ n * (A p.1 * ‖m p.2‖)) := by
    dsimp only [B]
    ring
  simp_rw [hfactor, integral_const_mul] at hE'
  rw [show H * (H / (K / (2 * C))) ^ n * (H⁻¹ *
      ∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ n * (A p.1 * ‖m p.2‖) ∂(μ.prod ν)) =
    (H / (K / (2 * C))) ^ n *
      ∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ n * (A p.1 * ‖m p.2‖) ∂(μ.prod ν) by
        field_simp [hH.ne']] at hE'
  have hop (L : L² →L[ℂ] L²) (s t : L²) :
      ‖inner ℂ s (L t)‖ ≤ ‖L‖ * (‖s‖ * ‖t‖) := by
    calc
      _ ≤ ‖s‖ * ‖L t‖ := norm_inner_le_norm _ _
      _ ≤ ‖s‖ * (‖L‖ * ‖t‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm t) (norm_nonneg _)
      _ = _ := by ring
  rw [he, inner_add_right, hP]
  exact (norm_add_le _ _).trans (add_le_add
    ((hop R (P v) (P u)).trans (mul_le_mul_of_nonneg_right hR' (by positivity)))
    ((hop E v u).trans (mul_le_mul_of_nonneg_right hE' (by positivity))))

/-- A physical Weyl entry applied to a coefficient times a compact test
has a bound in terms of the original test on the enlarged annulus. -/
theorem level_gap_physical_affine_source_pairing_le
    {μ : Measure Space} [SFinite μ]
    {H K C : ℝ} (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    (c : ℂ) (m u : S) (v : L²)
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : Measurable A)
    (hqA : ∀ z y, ‖q z y‖ ≤ A z)
    (hband : ∀ z y, q z y ≠ 0 → y ∈ annularBand H K C)
    (hAi : Integrable A μ) (n : ℕ)
    (Q : L² →L[ℂ] L²)
    (hQ : ∀ f : L², (T (Q f) : Space → ℂ) =ᵐ[volume] weylFourierOp μ q (T f)) :
    let ν := volume + Measure.dirac (0 : Space)
    let a (z : Space) := if z = 0 then c else (𝓕 m : S) z
    let M := fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ n * (A p.1 * ‖a p.2‖)
    let P := enlargedThresholdProjection C H K
    Integrable M (μ.prod ν) →
    ‖inner ℂ v (Q ((c • u + adjointSchwartzProduct m u).toLp 2 volume))‖ ≤
      ((∫ z, A z ∂μ) * (∫ z, ‖a z‖ ∂ν)) * (‖P v‖ * ‖P (u.toLp 2 volume)‖) +
      ((H / (K / (2 * C))) ^ n * ∫ p, M p ∂(μ.prod ν)) * (‖v‖ * ‖u.toLp 2 volume‖) := by
  intro ν a M P hM
  let f := c • u + adjointSchwartzProduct m u
  have ha : Measurable a :=
    measurable_const.ite (measurableSet_singleton 0) (𝓕 m : S).continuous.measurable
  have hne : ∀ᵐ z : Space ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have hai : Integrable (fun z ↦ ‖a z‖) ν := by
    refine (integrable_add_measure).2 ⟨(𝓕 m : S).integrable.norm.congr ?_,
      integrable_dirac (by simp)⟩
    filter_upwards [hne] with z hz
    simp only [a, hz, ite_false]
  have hcomp := level_gap_lower_source_comp_ae (μ := μ) (ν := ν)
    (q := q) (f := fun z _ ↦ a z) hq (ha.comp measurable_fst) hA ha.norm
    hqA (fun _ _ ↦ le_rfl) hAi hai
    (fourier_level_gap_affine_multiplication c m u).2 (hQ (f.toLp 2 volume))
  have h := norm_level_gap_weyl_mul_pairing_le hH hK hC ha hq hA hqA hband hai hAi n hM
    (T (u.toLp 2 volume)) (T v) (T (Q (f.toLp 2 volume))) hcomp
  simpa only [P, levelGapFrequencyProjection_fourierTransform, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.inner_map_map] using h

/-- The physical transport velocity has a full-slice bound from the first
absolute drift moment and the original displacement and ordinary velocity. -/
theorem norm_level_gap_full_transport_le
    {B : Fin 3 → ST → ℝ} {a : ℝ} (b : Fin 3 → S)
    (hb : ∀ j y, b j y = (B j (a, y) : ℂ)) (u ut : S) :
    ‖(ut + adjointSpatialDriftSlice b u).toLp 2 volume‖ ≤ ‖ut.toLp 2 volume‖ +
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) *
        lpNorm (fun x ↦ japaneseBracket x • T (u.toLp 2 volume) x) 2 volume := by
  let q (z y : Space) :=
    ∑ i, (𝓕 (b i) : S) z * (((adjointAngularFrequency y) i : ℂ) * Complex.I)
  have hq : Measurable (Function.uncurry q) := by
    apply Finset.measurable_sum
    intro i _
    exact ((𝓕 (b i) : S).continuous.measurable.comp measurable_fst).mul
      ((Complex.continuous_ofReal.measurable.comp
        ((EuclideanSpace.proj i).continuous.measurable.comp
          (adjointAngularFrequency.measurable.comp measurable_snd))).mul measurable_const)
  have hqm (z y : Space) : ‖q z y‖ ≤ projectedTransportDensity b z * japaneseBracket y := by
    unfold q
    refine (norm_sum_le _ _).trans ?_
    simp only [projectedTransportDensity, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      adjointAngularFrequency_apply, PiLp.smul_apply, norm_smul,
      Real.norm_of_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)]
    calc
      _ = (2 * Real.pi * ‖(𝓕 (b i) : S) z‖) * ‖y i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((PiLp.norm_apply_le y i).trans (norm_le_japaneseBracket y)) (by positivity)
  have hFourier (x : Space) :
      (𝓕 (adjointSpatialDriftSlice b u) : S) x = weylFourierOp volume q (𝓕 u : S) x := by
    rw [fourier_spatial_drift_eq_graph_weyl B a b hb u x]
    have hqeq : adjointGraphDriftAmplitude B a =
        fun z y ↦ q (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm y) := by
      funext z y
      rw [adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude B a b
        (fun i ↦ funext (hb i))]
      simp only [adjointSpatialDriftAmplitude, adjointSpatialSkewAmplitude, q,
        MeasurableEquiv.apply_symm_apply]
    rw [hqeq]
    exact weylFourierOp_adjointAngularFrequency volume q (𝓕 u : S) x
  have hW := (lower_gap_fourier_toLp u).mono fun x hx ↦ congrArg (japaneseBracket x • ·) hx
  have hΛ := (memLp_bracket_fourier_toLp u).ae_eq hW
  have hmi : Integrable (fun z ↦ projectedTransportDensity b z * japaneseBracket z) := by
    simpa only [pow_one] using integrable_projectedTransportDensity b 1
  have h := (memLp_weylShiftIntegral (μ := volume) (A := projectedTransportDensity b)
    (v := (𝓕 u : S)) 1 1 hq (by simpa only [Real.rpow_one] using Filter.Eventually.of_forall hqm)
    (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one, mul_left_comm] using
      hmi.const_mul 2)
    (by simpa only [Real.rpow_one] using hΛ)).2.2
  simp only [sub_self, Real.rpow_zero, one_smul, abs_zero, abs_one, zero_add, Real.rpow_one,
    mul_left_comm (projectedTransportDensity b _), integral_const_mul] at h
  have hDrift : ‖(adjointSpatialDriftSlice b u).toLp 2 volume‖ ≤
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) *
        lpNorm (fun x ↦ japaneseBracket x • T (u.toLp 2 volume) x) 2 volume := by
    have hnorm : ‖T ((adjointSpatialDriftSlice b u).toLp 2 volume)‖ =
        ‖(adjointSpatialDriftSlice b u).toLp 2 volume‖ := (Lp.fourierTransformₗᵢ Space ℂ).norm_map _
    rw [← hnorm]
    change lpNorm (⇑(T ((adjointSpatialDriftSlice b u).toLp 2 volume))) 2 volume ≤ _
    have hb₁ : lpNorm (⇑(T ((adjointSpatialDriftSlice b u).toLp 2 volume))) 2 volume =
        lpNorm (⇑(𝓕 (adjointSpatialDriftSlice b u) : S)) 2 volume :=
      lpNorm_congr_of_ae (lower_gap_fourier_toLp (adjointSpatialDriftSlice b u))
    have hb₂ : lpNorm (fun x ↦ japaneseBracket x • T (u.toLp 2 volume) x) 2 volume =
        lpNorm (fun x ↦ japaneseBracket x • (𝓕 u : S) x) 2 volume := lpNorm_congr_of_ae hW
    rw [hb₁, hb₂]
    exact (lpNorm_congr_of_ae (Filter.Eventually.of_forall hFourier)).le.trans h
  let F := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)
  change ‖F (ut + adjointSpatialDriftSlice b u)‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add_right hDrift _)

/-- The full displacement, velocity, and adjoint-source mass grows by at
most one inverse scale relative to the original unweighted test mass. -/
theorem level_gap_lower_source_mass_le
    {B : Fin 3 → ST → ℝ} {a H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (b : Fin 3 → S) (hb : ∀ j y, b j y = (B j (a, y) : ℂ)) (u ut U : S) :
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    H⁻¹ * ‖u.toLp 2 volume‖ + ‖(ut + adjointSpatialDriftSlice b u).toLp 2 volume‖ + ‖U.toLp 2 volume‖ ≤
      (1 + M) * H⁻¹ * annularTailMass (T (u.toLp 2 volume)) (T (ut.toLp 2 volume)) (T (U.toLp 2 volume)) := by
  intro M
  let bw := lpNorm (fun x ↦ japaneseBracket x • T (u.toLp 2 volume) x) 2 volume
  have hM : 0 ≤ M := mul_nonneg two_pos.le
    (integral_nonneg fun x ↦ mul_nonneg (projectedTransportDensity_nonneg b x)
      (japaneseBracket_pos x).le)
  have hInv := (one_le_inv₀ hH).mpr hH₁
  have hLp (v : L²) : lpNorm (⇑(T v)) 2 volume = ‖v‖ :=
    calc
      _ = ‖T v‖ := toReal_eLpNorm.symm
      _ = _ := (Lp.fourierTransformₗᵢ Space ℂ).norm_map v
  have hw : ‖u.toLp 2 volume‖ ≤ bw := by
    rw [← hLp]
    unfold bw
    simp only [← toReal_eLpNorm]
    apply ENNReal.toNNReal_mono (memLp_bracket_fourier_toLp u).eLpNorm_ne_top
    apply eLpNorm_mono (Lp.memLp (T (u.toLp 2 volume))).aestronglyMeasurable
    intro x
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos x).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket x)
  have hd := norm_level_gap_full_transport_le b hb u ut
  change ‖(ut + adjointSpatialDriftSlice b u).toLp 2 volume‖ ≤ ‖ut.toLp 2 volume‖ + M * bw at hd
  change _ ≤ (1 + M) * H⁻¹ *
    (bw + lpNorm (⇑(T (ut.toLp 2 volume))) 2 volume + lpNorm (⇑(T (U.toLp 2 volume))) 2 volume)
  rw [hLp, hLp]
  calc
    _ ≤ H⁻¹ * bw + (‖ut.toLp 2 volume‖ + M * bw) + ‖U.toLp 2 volume‖ :=
      add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hInv)) hd) _
    _ ≤ (H⁻¹ + M * H⁻¹) * bw + (H⁻¹ * ‖ut.toLp 2 volume‖) + H⁻¹ * ‖U.toLp 2 volume‖ := by
      have h₁ := mul_le_mul_of_nonneg_right hInv (norm_nonneg (ut.toLp 2 volume))
      have h₂ := mul_le_mul_of_nonneg_right hInv (norm_nonneg (U.toLp 2 volume))
      have h₃ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hInv) (show 0 ≤ bw from lpNorm_nonneg)
      rw [add_mul]
      linarith only [h₁, h₂, h₃]
    _ ≤ (1 + M) * H⁻¹ * (bw + ‖ut.toLp 2 volume‖ + ‖U.toLp 2 volume‖) := by
      have h₁ := mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hH.le)) (norm_nonneg (ut.toLp 2 volume))
      have h₂ := mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hH.le)) (norm_nonneg (U.toLp 2 volume))
      nlinarith only [h₁, h₂]

local notation "GapL²" => WithLp 2 (L² × L²)

/-- Schwartz representatives for the physical source, with its constant
base shifts and its variable lower-left coefficient. -/
@[expose] def levelGapLowerSourceSchwartz (δ b : ℝ) (c : ℂ)
    (m : S) (z₁ z₂ w U : S) : S × S :=
  ((δ : ℂ) • z₁, U + ((-2 * b : ℝ) : ℂ) • z₂ + (c • w + adjointSchwartzProduct m w))

/-- The two Schwartz rows used in the source pairing agree pointwise with
the residual plus the actual compact-test adjoint output. -/
theorem level_gap_lower_source_schwartz_apply
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {V w : ST → ℝ} (h δ b a V₀ : ℝ) (q : Space → ℝ)
    (c : ℂ) (m z₁ z₂ s U : S)
    (hm : ∀ y, c + m y = (-(b ^ 2 + (V (a, y) -
      (sourceScheduleScale h δ a)⁻¹ ^ 2 * V₀) + q y) : ℝ))
    (h₁ : ∀ y, z₁ y = ((sourceScheduleScale h δ a)⁻¹ * w (a, y) : ℝ))
    (h₂ : ∀ y, z₂ y = (scalarTransport (E := ℝ) (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ))
    (hs : ∀ y, s y = (w (a, y) : ℂ))
    (hU : ∀ y, U y = (physicalLevelOperator B g V b w (a, y) : ℂ))
    (y : Space) :
    let H := sourceScheduleScale h δ a
    let Z := (H⁻¹ * w (a, y), scalarTransport (E := ℝ)
      (fun j ↦ B j ∘ levelPhysicalCoordinates) (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y))
    let R := annularPhysicalRemainder δ b H (V (a, y) - H⁻¹ ^ 2 * V₀) (q y) Z +
      (0, physicalLevelOperator B g V b w (a, y))
    let f := levelGapLowerSourceSchwartz δ b c m z₁ z₂ s U
    h ≠ 0 → f.1 y = (R.1 : ℂ) ∧ f.2 y = (R.2 : ℂ) := by
  intro H Z R f hh
  have hH : H ≠ 0 := mul_ne_zero hh (Real.exp_pos _).ne'
  have he := (fourier_level_gap_affine_multiplication c m s).1 y
  dsimp only [f, R, levelGapLowerSourceSchwartz]
  rw [annularPhysicalRemainder]
  constructor
  · simp only [smul_apply, smul_eq_mul, h₁, Complex.ofReal_mul, Prod.fst_add, add_zero, Z, H]
  · rw [add_apply, add_apply, smul_apply, smul_eq_mul, he, hm, h₂, hs, hU, Prod.snd_add]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    have hz : (H : ℂ) * ((Z.1 : ℝ) : ℂ) = (w (a, y) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      change H * (H⁻¹ * w (a, y)) = w (a, y)
      rw [← mul_assoc, mul_inv_cancel₀ hH, one_mul]
    change _ = _ - (H : ℂ) * _ * ((Z.1 : ℝ) : ℂ) + _
    calc
      _ = _ := by
        rw [show ∀ A : ℂ, (H : ℂ) * A * ((Z.1 : ℝ) : ℂ) =
          A * (w (a, y) : ℂ) from fun A ↦ by rw [mul_comm (H : ℂ), mul_assoc, hz]]
        ring

/-- Reweight a source pairing whose local part uses the physical projected
slice norm and whose distant part uses a true high shift moment. The
projected term carries (H^{1/4}) and the distant term carries (H^2). -/
theorem level_gap_weighted_lower_source_pairing_of_moments
    {H F F₀ C loc e M D L C₀ C₁ : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {u ut U : Space → ℂ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hu : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • u ξ)) 2 volume)
    (hut : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • ut ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    {n : ℕ} (hn : 4 * (levels.card + 3) + 8 ≤ n)
    (hD : 0 ≤ D) (hM : M ≤ D * H ^ (-((n : ℝ) + 4) / 2))
    (hL : 0 ≤ L)
    (he : |e| ≤ L * loc ^ 2 + H ^ n * M * H⁻¹ ^ 2 * annularTailMass u ut U ^ 2) :
    let X := annularTailX levels K Δ F₀ C H u ut
    let Y := annularTailY levels K Δ F₀ C H U
    let weight := Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)
    weight * loc ^ 2 ≤ (C₀ * H ^ (1 / 4 : ℝ) + C₁ * H ^ 2) *
      (X ^ 2 + Y ^ 2) →
    weight * |e| ≤
      (L * C₀ * H ^ (1 / 4 : ℝ) + (L * C₁ + 8 * D) * H ^ 2) * (X ^ 2 + Y ^ 2) := by
  intro X Y weight hloc
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hn' : (4 : ℝ) * ((levels.card : ℝ) + 3) + 8 ≤ n := by exact_mod_cast hn
  have hexp : ((2 * (levels.card + 3) : ℕ) : ℝ) ≤ (n : ℝ) + (-((n : ℝ) + 4) / 2) - 2 := by
    push_cast
    linarith only [hn']
  have hcoeff : H ^ n * M * H⁻¹ ^ 2 ≤ D * H ^ (2 * (levels.card + 3)) := by
    calc
      _ ≤ H ^ n * (D * H ^ (-((n : ℝ) + 4) / 2)) * H⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (pow_nonneg hH.le _)) (sq_nonneg _)
      _ = D * H ^ ((n : ℝ) + (-((n : ℝ) + 4) / 2) - 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hH, Real.rpow_add hH, Real.rpow_natCast,
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hH.le, Real.rpow_natCast, inv_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ hexp) hD
  have htail := level_gap_separated_mass_sq_le hH hsmall hF hΔ hu hut hU
    (n := 2 * (levels.card + 3)) le_rfl
  change weight * H ^ (2 * (levels.card + 3)) * annularTailMass u ut U ^ 2 ≤
    8 * H ^ 2 * (X ^ 2 + Y ^ 2) at htail
  have hw : 0 ≤ weight := by dsimp only [weight]; positivity
  calc
    _ ≤ weight * (L * loc ^ 2 + H ^ n * M * H⁻¹ ^ 2 * annularTailMass u ut U ^ 2) :=
      mul_le_mul_of_nonneg_left he hw
    _ ≤ weight * (L * loc ^ 2 + (D * H ^ (2 * (levels.card + 3))) * annularTailMass u ut U ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) _) hw
    _ = L * (weight * loc ^ 2) +
        D * (weight * H ^ (2 * (levels.card + 3)) * annularTailMass u ut U ^ 2) := by ring
    _ ≤ L * ((C₀ * H ^ (1 / 4 : ℝ) + C₁ * H ^ 2) *
        (X ^ 2 + Y ^ 2)) + D * (8 * H ^ 2 * (X ^ 2 + Y ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hloc hL) (mul_le_mul_of_nonneg_left htail hD)
    _ = _ := by ring

private theorem lower_gap_real_block_pairing (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (z v : GapL²) :
    inner ℝ z (levelGapWeylBlock Q v) =
      (∑ i, ∑ j, inner ℂ (T (physicalGapRow z i)) (Q i j (T (physicalGapRow v j)))).re := by
  have hre (u v : L²) : inner ℝ u v = (inner ℂ u v).re := by
    rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℂ), ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) u v)]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_eq_re_inner ℂ (u x) (v x))
  have hentry (i j : Fin 2) :
      inner ℝ z (levelGapWeylBlockEntry i j (Q i j) v) =
        (inner ℂ (T (physicalGapRow z i)) (Q i j (T (physicalGapRow v j)))).re := by
    have hi (x : L²) :
        inner ℝ z
            ((WithLp.prodContinuousLinearEquiv 2 ℂ L² L²).symm
              (![ContinuousLinearMap.inl ℂ L² L², ContinuousLinearMap.inr ℂ L² L²] i x)) =
          inner ℝ (physicalGapRow z i) x := by
      fin_cases i <;> simp [WithLp.prod_inner_apply, physicalGapRow]
    have hval :
        levelGapWeylBlockEntry i j (Q i j) v =
          (WithLp.prodContinuousLinearEquiv 2 ℂ L² L²).symm
            (![ContinuousLinearMap.inl ℂ L² L², ContinuousLinearMap.inr ℂ L² L²] i
              ((Lp.fourierTransformₗᵢ Space ℂ).symm (Q i j (T (physicalGapRow v j))))) := by
      fin_cases j <;> rfl
    rw [hval, hi, hre, ← (Lp.fourierTransformₗᵢ Space ℂ).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  simp only [levelGapWeylBlock, Fin.sum_univ_two, add_apply,
    inner_add_right, hentry, Complex.add_re]

/-- Bounds for the source entries add to bounds for each differentiated
pairing. The conjugate pairing uses symmetry of the physical Hill block. -/
theorem level_gap_physical_source_block_pairings_le
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²) (z u : GapL²)
    (hsym : ∀ x y : GapL²,
      inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y)
    (B : Fin 2 → Fin 2 → ℝ)
    (hB : ∀ i j, ‖inner ℂ (T (physicalGapRow z i))
      (Q i j (T (physicalGapRow u j)))‖ ≤ B i j) :
    |inner ℝ z (levelGapWeylBlock Q u)| ≤ ∑ i, ∑ j, B i j ∧
    |inner ℝ u (levelGapWeylBlock Q z)| ≤ ∑ i, ∑ j, B i j := by
  have h := lower_gap_real_block_pairing Q z u
  have hb : |inner ℝ z (levelGapWeylBlock Q u)| ≤ ∑ i, ∑ j, B i j := by
    rw [h, ← Real.norm_eq_abs]
    let S₀ := ∑ i, ∑ j, inner ℂ (T (physicalGapRow z i)) (Q i j (T (physicalGapRow u j)))
    have hRe : ‖S₀.re‖ ≤ ‖S₀‖ := RCLike.norm_re_le_norm S₀
    exact hRe.trans ((norm_sum_le Finset.univ _).trans (Finset.sum_le_sum
      fun i _ ↦ (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ hB i j)))
  exact ⟨hb, by rw [hsym u z, real_inner_comm]; exact hb⟩

/-- The lower-order term with a spatially constant multiplier is the
same Fourier estimate with a pure zero-shift coefficient. -/
theorem level_gap_constant_source_entry_le
    {μ : Measure Space} [SFinite μ] {H K C : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : Measurable A)
    (hqa : ∀ z y, ‖q z y‖ ≤ A z)
    (hb : ∀ z y, q z y ≠ 0 → y ∈ annularBand H K C)
    (hAi : Integrable A μ) (n : ℕ)
    (hn : Integrable (fun p : Space ↦ ‖p‖ ^ n * A p) μ)
    (Q : L² →L[ℂ] L²) (hQ : ∀ u : L², ⇑(Q u) =ᵐ[volume] weylFourierOp μ q u)
    (u v : L²) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    ‖inner ℂ v (Q u)‖ ≤ (∫ z, A z ∂μ) * (‖P v‖ * ‖P u‖) +
      ((H / (K / (2 * C))) ^ n * ∫ p, ‖p‖ ^ n * A p ∂μ) * (‖v‖ * ‖u‖) := by
  intro P
  let J := Measure.dirac (0 : Space)
  let I : Space → Space → ℂ := fun _ _ ↦ 1
  have hI : ∀ w : L², weylFourierOp J I w = ⇑w := by
    intro w
    funext x
    simp [J, I, weylFourierOp]
  have hcomp := level_gap_lower_source_comp_ae (μ := μ) (ν := J) (q := q) (f := I)
    hq measurable_const hA (measurable_const (a := (1 : ℝ))) hqa
    (fun _ _ ↦ by simp [I]) hAi (integrable_const _) (by rw [hI]) (hQ u)
  have hint : Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n * (A p.1 * ‖(1 : ℂ)‖)) (μ.prod J) := by
    dsimp only [J]
    rw [Measure.prod_dirac]
    rw [integrable_map_measure]
    · change Integrable (fun p : Space ↦ (‖p‖ + ‖(0 : Space)‖) ^ n * (A p * ‖(1 : ℂ)‖)) μ
      simpa only [norm_one, norm_zero, add_zero, mul_one] using hn
    · exact ((measurable_fst.norm.add measurable_snd.norm).pow_const n |>.mul
        ((hA.comp measurable_fst).mul measurable_const)).aestronglyMeasurable
    · exact (measurable_id.prodMk measurable_const).aemeasurable
  have h := norm_level_gap_weyl_mul_pairing_le (μ := μ) (ν := J) (m := fun _ ↦ 1)
    hH hK hC measurable_const hq hA hqa hb (by simp [J]) hAi n hint u v (Q u) hcomp
  simp only [J, norm_one, integral_const, measureReal_def, Measure.dirac_apply_of_mem
    (mem_univ _), ENNReal.toReal_one, smul_eq_mul, mul_one] at h
  have hmap : Measurable (fun x : Space ↦ (x, (0 : Space))) := measurable_id.prodMk measurable_const
  rw [Measure.prod_dirac, integral_map hmap.aemeasurable] at h
  · simpa only [Function.comp_apply, norm_zero, add_zero, P] using h
  · exact (((measurable_fst.norm.add measurable_snd.norm).pow_const n).mul
      (hA.comp measurable_fst)).aestronglyMeasurable

/-- For each source term the unweighted coefficient is its zeroth shift
moment and the distant coefficient is its absolute shift moment of order `n`.
The same estimate applies to both positions of the source in the physical
quadratic form. -/
theorem level_gap_lower_source_two_pairings_le
    {μ : Measure Space} [SFinite μ] {H K C : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    (δ b : ℝ) (c : ℂ) (m z₁ z₂ w U : S)
    (q : Fin 2 → Fin 2 → Space → Space → ℂ)
    (A : Fin 2 → Fin 2 → Space → ℝ)
    (hqm : ∀ i j, Measurable (Function.uncurry (q i j)))
    (hAm : ∀ i j, Measurable (A i j))
    (hqa : ∀ i j z y, ‖q i j z y‖ ≤ A i j z)
    (hb : ∀ i j z y, q i j z y ≠ 0 → y ∈ annularBand H K C)
    (hAi : ∀ i j, Integrable (A i j) μ)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j u, ⇑(Q i j u) =ᵐ[volume] weylFourierOp μ (q i j) u)
    (hsym : ∀ x y : GapL²,
      inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y)
    (n : ℕ) :
    let ν := volume + Measure.dirac (0 : Space)
    let m₀ (z : Space) := if z = 0 then c else (𝓕 m : S) z
    let J (i : Fin 2) (p : Space × Space) :=
      (‖p.1‖ + ‖p.2‖) ^ n * (A i 1 p.1 * ‖m₀ p.2‖)
    let P := enlargedThresholdProjection C H K
    let z : GapL² := WithLp.toLp 2 (z₁.toLp 2 volume, z₂.toLp 2 volume)
    let s := levelGapLowerSourceSchwartz δ b c m z₁ z₂ w U
    let v : GapL² := WithLp.toLp 2 (s.1.toLp 2 volume, s.2.toLp 2 volume)
    let loc := ‖P (z₁.toLp 2 volume)‖ + ‖P (z₂.toLp 2 volume)‖ + ‖P (w.toLp 2 volume)‖ + ‖P (U.toLp 2 volume)‖
    let mass := ‖z₁.toLp 2 volume‖ + ‖z₂.toLp 2 volume‖ + ‖w.toLp 2 volume‖ + ‖U.toLp 2 volume‖
    let a₀ (i : Fin 2) := |δ| * (∫ p, A i 0 p ∂μ) +
      (2 * |b| + 1 + ∫ p, ‖m₀ p‖ ∂ν) * (∫ p, A i 1 p ∂μ)
    let a₁ (i : Fin 2) := (K / (2 * C))⁻¹ ^ n *
      (|δ| * (∫ p, ‖p‖ ^ n * A i 0 p ∂μ) +
        (2 * |b| + 1) * (∫ p, ‖p‖ ^ n * A i 1 p ∂μ) + ∫ p, J i p ∂(μ.prod ν))
    (∀ i j, Integrable (fun p : Space ↦ ‖p‖ ^ n * A i j p) μ) →
    (∀ i, Integrable (J i) (μ.prod ν)) →
    |inner ℝ z (levelGapWeylBlock Q v)| ≤ (∑ i, a₀ i) * loc ^ 2 + H ^ n * (∑ i, a₁ i) * mass ^ 2 ∧
    |inner ℝ v (levelGapWeylBlock Q z)| ≤ (∑ i, a₀ i) * loc ^ 2 + H ^ n * (∑ i, a₁ i) * mass ^ 2 := by
  intro ν m₀ J P z s v loc mass a₀ a₁ hn hJ
  let F := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)
  let P' := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
  have hP (u : L²) : P' (T u) = T (P u) :=
    levelGapFrequencyProjection_fourierTransform C H K u
  have h₀ (i j) : 0 ≤ ∫ p, A i j p ∂μ :=
    integral_nonneg fun p ↦ (norm_nonneg _).trans (hqa i j p 0)
  have h₁ (i j) : 0 ≤ ∫ p : Space, ‖p‖ ^ n * A i j p ∂μ :=
    integral_nonneg fun p ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _)
      ((norm_nonneg _).trans (hqa i j p 0))
  have hloc₀ : 0 ≤ loc := by dsimp only [loc]; positivity
  have hmass₀ : 0 ≤ mass := by dsimp only [mass]; positivity
  have hp₁ : ‖P (z₁.toLp 2 volume)‖ ≤ loc := by
    dsimp only [loc]
    linarith only [norm_nonneg (P (z₂.toLp 2 volume)), norm_nonneg (P (w.toLp 2 volume)), norm_nonneg (P (U.toLp 2 volume))]
  have hp₂ : ‖P (z₂.toLp 2 volume)‖ ≤ loc := by
    dsimp only [loc]
    linarith only [norm_nonneg (P (z₁.toLp 2 volume)), norm_nonneg (P (w.toLp 2 volume)), norm_nonneg (P (U.toLp 2 volume))]
  have hpw : ‖P (w.toLp 2 volume)‖ ≤ loc := by
    dsimp only [loc]
    linarith only [norm_nonneg (P (z₁.toLp 2 volume)), norm_nonneg (P (z₂.toLp 2 volume)), norm_nonneg (P (U.toLp 2 volume))]
  have hpU : ‖P (U.toLp 2 volume)‖ ≤ loc := by
    dsimp only [loc]
    linarith only [norm_nonneg (P (z₁.toLp 2 volume)), norm_nonneg (P (z₂.toLp 2 volume)), norm_nonneg (P (w.toLp 2 volume))]
  have hm₁ : ‖z₁.toLp 2 volume‖ ≤ mass := by
    dsimp only [mass]
    linarith only [norm_nonneg (z₂.toLp 2 volume), norm_nonneg (w.toLp 2 volume), norm_nonneg (U.toLp 2 volume)]
  have hm₂ : ‖z₂.toLp 2 volume‖ ≤ mass := by
    dsimp only [mass]
    linarith only [norm_nonneg (z₁.toLp 2 volume), norm_nonneg (w.toLp 2 volume), norm_nonneg (U.toLp 2 volume)]
  have hmw : ‖w.toLp 2 volume‖ ≤ mass := by
    dsimp only [mass]
    linarith only [norm_nonneg (z₁.toLp 2 volume), norm_nonneg (z₂.toLp 2 volume), norm_nonneg (U.toLp 2 volume)]
  have hmU : ‖U.toLp 2 volume‖ ≤ mass := by
    dsimp only [mass]
    linarith only [norm_nonneg (z₁.toLp 2 volume), norm_nonneg (z₂.toLp 2 volume), norm_nonneg (w.toLp 2 volume)]
  have hpRows (i : Fin 2) : ‖P (physicalGapRow z i)‖ ≤ loc := by
    fin_cases i
    · exact hp₁
    · exact hp₂
  have hmRows (i : Fin 2) : ‖physicalGapRow z i‖ ≤ mass := by
    fin_cases i
    · exact hm₁
    · exact hm₂
  let ρ := K / (2 * C)
  have hρ : 0 < ρ := div_pos hK (by positivity)
  have hcross (i : Fin 2) (f : S) (hf₀ : ‖P (f.toLp 2 volume)‖ ≤ loc)
      (hf₁ : ‖f.toLp 2 volume‖ ≤ mass) (l t : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t) :
      l * (‖P (physicalGapRow z i)‖ * ‖P (f.toLp 2 volume)‖) +
        t * (‖physicalGapRow z i‖ * ‖f.toLp 2 volume‖) ≤ l * loc ^ 2 + t * mass ^ 2 := by
    rw [sq, sq]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul (hpRows i) hf₀ (norm_nonneg _) hloc₀) hl)
      (mul_le_mul_of_nonneg_left (mul_le_mul (hmRows i) hf₁ (norm_nonneg _) hmass₀) ht)
  let C₀ (i j : Fin 2) := (∫ p, A i j p ∂μ) * loc ^ 2 +
    (H / ρ) ^ n * (∫ p : Space, ‖p‖ ^ n * A i j p ∂μ) * mass ^ 2
  have hconst (i j : Fin 2) (f : S) (hf₀ : ‖P (f.toLp 2 volume)‖ ≤ loc)
      (hf₁ : ‖f.toLp 2 volume‖ ≤ mass) :
      ‖inner ℂ (T (physicalGapRow z i)) (Q i j (T (f.toLp 2 volume)))‖ ≤ C₀ i j := by
    have he := level_gap_constant_source_entry_le hH hK hC (hqm i j) (hAm i j)
      (hqa i j) (hb i j) (hAi i j) n (hn i j) (Q i j) (hQ i j)
      (T (f.toLp 2 volume)) (T (physicalGapRow z i))
    dsimp only at he
    rw [show levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C) = P' from rfl,
      hP, hP, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at he
    exact he.trans (hcross i f hf₀ hf₁ _ _ (h₀ i j)
      (mul_nonneg (pow_nonneg (div_nonneg hH.le hρ.le) _) (h₁ i j)))
  let C₁ (i : Fin 2) := (∫ p, A i 1 p ∂μ) * (∫ p, ‖m₀ p‖ ∂ν) * loc ^ 2 +
    (H / ρ) ^ n * (∫ p, J i p ∂(μ.prod ν)) * mass ^ 2
  have haff (i : Fin 2) :
      ‖inner ℂ (T (physicalGapRow z i))
        (Q i 1 (T ((c • w + adjointSchwartzProduct m w).toLp 2 volume)))‖ ≤ C₁ i := by
    let E := (Lp.fourierTransformₗᵢ Space ℂ).toContinuousLinearEquiv
    let Qp := E.symm.toContinuousLinearMap.comp ((Q i 1).comp E.toContinuousLinearMap)
    have hQp (f : L²) : (T (Qp f) : Space → ℂ) =ᵐ[volume] weylFourierOp μ (q i 1) (T f) := by
      change (T ((Lp.fourierTransformₗᵢ Space ℂ).symm (Q i 1 (T f))) : Space → ℂ) =ᵐ[volume] _
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hQ i 1 (T f)
    have he := level_gap_physical_affine_source_pairing_le hH hK hC c m w
      (physicalGapRow z i) (hqm i 1) (hAm i 1) (hqa i 1) (hb i 1) (hAi i 1) n Qp hQp (hJ i)
    rw [← (Lp.fourierTransformₗᵢ Space ℂ).inner_map_map] at he
    change ‖inner ℂ (T (physicalGapRow z i))
      (T ((Lp.fourierTransformₗᵢ Space ℂ).symm (Q i 1 (T ((c • w + adjointSchwartzProduct m w).toLp 2 volume)))))‖ ≤ _ at he
    rw [LinearIsometryEquiv.apply_symm_apply] at he
    exact he.trans (hcross i w hpw hmw _ _ (mul_nonneg (h₀ i 1) (integral_nonneg fun _ ↦ norm_nonneg _))
      (mul_nonneg (pow_nonneg (div_nonneg hH.le hρ.le) _)
        (integral_nonneg fun p ↦ mul_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
          (mul_nonneg ((norm_nonneg _).trans (hqa i 1 p.1 0)) (norm_nonneg _)))))
  let D (i j : Fin 2) := if j = 0 then |δ| * C₀ i 0 else (2 * |b| + 1) * C₀ i 1 + C₁ i
  have hD (i j : Fin 2) : ‖inner ℂ (T (physicalGapRow z i))
      (Q i j (T (physicalGapRow v j)))‖ ≤ D i j := by
    have h₁' := hconst i 0 z₁ hp₁ hm₁
    have h₂' := hconst i 1 z₂ hp₂ hm₂
    have hU' := hconst i 1 U hpU hmU
    fin_cases j
    · change ‖inner ℂ (T (physicalGapRow z i)) (Q i 0 (T (F ((δ : ℂ) • z₁))))‖ ≤ |δ| * C₀ i 0
      rw [map_smul, map_smul, map_smul, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h₁' (abs_nonneg _)
    · change ‖inner ℂ (T (physicalGapRow z i))
        (Q i 1 (T (F (U + ((-2 * b : ℝ) : ℂ) • z₂ + (c • w + adjointSchwartzProduct m w)))))‖ ≤
          (2 * |b| + 1) * C₀ i 1 + C₁ i
      rw [map_add, map_add, map_add, map_add, map_add, map_add, inner_add_right, inner_add_right,
        map_smul, map_smul, map_smul, inner_smul_right]
      apply le_trans (norm_add_le _ _)
      apply le_trans (add_le_add_left (norm_add_le _ _) _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos]
      exact (add_le_add (add_le_add hU' (mul_le_mul_of_nonneg_left h₂' (by positivity)))
        (haff i)).trans_eq (by ring)
  have hsum : (∑ i, ∑ j, D i j) =
      (∑ i, a₀ i) * loc ^ 2 + H ^ n * (∑ i, a₁ i) * mass ^ 2 := by
    simp only [Fin.sum_univ_two, D, C₀, C₁, a₀, a₁, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      div_eq_mul_inv, mul_pow, ρ]
    ring
  rw [← hsum]
  exact level_gap_physical_source_block_pairings_le Q z v hsym D hD

private theorem level_gap_projection_smul {C H K : ℝ} (c : ℂ) (u : L²) :
    enlargedThresholdProjection C H K (c • u) = c • enlargedThresholdProjection C H K u := by
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [fourierTransform_enlargedThresholdProjection_ae C H K (c • u),
    fourierTransform_enlargedThresholdProjection_ae C H K u,
    Lp.coeFn_smul c (T (enlargedThresholdProjection C H K u)),
    Lp.coeFn_smul c (T u)] with x hcu hu hp hs
  have he : T (c • u) = c • T u := map_smul T c u
  rw [hcu, hp, Pi.smul_apply, hu, he, hs, Pi.smul_apply, smul_comm]

private theorem level_gap_projected_transport_cost_of_moment_growth {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) {B : Fin 3 → ST → ℝ} {v : ScalarCoordinates 3 → ℂ}
    (b : Fin 3 → S) (s st : S) (U : L²)
    (hBd : ∀ j, ContDiff ℝ ∞ (B j)) (hv : ContDiff ℝ ∞ v)
    (hb : ∀ j y, b j y = (B j (a, y) : ℂ))
    (hs : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y))
    {J : ℝ} (hJ : 0 ≤ J) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let F := smoothLevel γ (δ / 32) A t i a
    let G := l2FourierProjection (annularBand H (K i) C) (measurableSet_annularBand H (K i) C)
    let D := st + adjointSpatialDriftSlice b s
    let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
    let Y := annularTailY levels K Δ (γ * a) C H (T U)
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    let m := 2 * (levels.card + 7)
    let N := (K i / (2 * C) / 2)⁻¹ ^ m * J
    (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) ≤
      J * H ^ (-(((m + 3 : ℕ) : ℝ) / 2)) →
    (∀ y, D y = scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates) v (scalarSliceMap a y)) ∧
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) *
        (H⁻¹ * ‖G (s.toLp 2 volume)‖ + ‖G (D.toLp 2 volume)‖ + ‖G U‖) ^ 2 ≤
        (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := by
  intro H levels Δ F G D X Y M m N hmoment
  let P := enlargedThresholdProjection C H (K i)
  let w := s.toLp 2 volume
  let dw := st.toLp 2 volume
  let W := fun x ↦ japaneseBracket x • T w x
  let norm₂ (f : Space → ℂ) := lpNorm f 2 volume
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hsmall : H ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff hH (Real.exp_pos _), Real.log_exp]
    rw [Real.log_inv] at hL
    linarith only [hL]
  have hC₁ : 1 ≤ C := by linarith only [hC]
  have hK (j : ℕ) : 0 < K j := by
    induction j with
    | zero => exact (mul_pos (by norm_num : (0 : ℝ) < 100) (zero_lt_one.trans_le hC₁)).trans hK₀
    | succ j hj => exact (by positivity : 0 < 10 ^ 5 * p * C ^ 4 * K j).trans (hgap j)
  have hΛ := memLp_bracket_fourier_toLp s
  have hd := norm_projected_scalarTransport_slice_le b s st hBd hv hb hs hst
    hH (hK i) hC₁ m
  dsimp only at hd
  refine ⟨hd.1, ?_⟩
  let bracketW := (Lp.fourierTransformₗᵢ Space ℂ).symm (hΛ.toLp W)
  have hPl : ‖P bracketW‖ = norm₂ ((enlargedAnnularBand H (K i) C).indicator W) :=
    norm_projected_bracket w hΛ
  have hproj (u : L²) : ‖G u‖ ≤ ‖P u‖ := norm_annular_projection_le_enlarged (hK i) hC₁ u
  have hρ : 0 < K i / (2 * C) / 2 :=
    div_pos (div_pos (hK i) (mul_pos two_pos (zero_lt_one.trans_le hC₁))) two_pos
  have hN : 0 ≤ N := mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _) hJ
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hexp : ((levels.card + 5 : ℕ) : ℝ) ≤ (m : ℝ) - (((m + 3 : ℕ) : ℝ) / 2) := by
    dsimp only [m]
    push_cast
    linarith
  have htailPower : H ^ m * (K i / (2 * C) / 2)⁻¹ ^ m *
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) ≤
      N * H ^ (levels.card + 5) := by
    refine (mul_le_mul_of_nonneg_left hmoment (mul_nonneg (pow_nonneg hH.le _)
      (pow_nonneg (inv_nonneg.mpr hρ.le) _))).trans ?_
    calc
      _ = N * H ^ ((m : ℝ) - (((m + 3 : ℕ) : ℝ) / 2)) := by
        rw [sub_eq_add_neg, Real.rpow_add hH, Real.rpow_natCast]
        dsimp only [N]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ hexp) hN
  let base := H⁻¹ * ‖P w‖ + ‖P dw‖ + ‖P U‖
  let mass := annularTailMass (T w) (T dw) (T U)
  let tail := N * (H ^ (levels.card + 5) * mass)
  have htransport : H⁻¹ * ‖G w‖ + ‖G (D.toLp 2 volume)‖ + ‖G U‖ ≤
      base + M * ‖P bracketW‖ + tail := by
    have hdt : ‖G (D.toLp 2 volume)‖ ≤ ‖G dw‖ + M *
      norm₂ ((enlargedAnnularBand H (K i) C).indicator W) +
      (H / (K i / (2 * C) / 2)) ^ m *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) *
        norm₂ W := hd.2
    rw [← hPl, div_eq_mul_inv, mul_pow] at hdt
    have htail : H ^ m * (K i / (2 * C) / 2)⁻¹ ^ m *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) *
        norm₂ W ≤ tail := by
      calc
        _ ≤ (N * H ^ (levels.card + 5)) * norm₂ W :=
          mul_le_mul_of_nonneg_right htailPower lpNorm_nonneg
        _ = N * (H ^ (levels.card + 5) * norm₂ W) := by ring
        _ ≤ tail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by dsimp only [mass, annularTailMass, W]; exact le_add_of_nonneg_right lpNorm_nonneg |>.trans (le_add_of_nonneg_right lpNorm_nonneg)) (pow_nonneg hH.le _)) hN
    have hgw := mul_le_mul_of_nonneg_left (hproj w) (inv_nonneg.mpr hH.le)
    have hgd := hproj dw
    have hgu := hproj U
    dsimp only [base]
    linarith only [hdt, htail, hgw, hgd, hgu]
  have hbase := smooth_annular_physical_slice_squared_cost ht hA hB hC hp hK₀ hgap
    hh hh₁ hδ ha hL γ i w dw U hΛ
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * base ^ 2 ≤
    16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) at hbase
  have hlocal := smooth_annular_projected_bracket_squared_cost ht hA hB hC hp hK₀ hgap
    hh hh₁ hδ ha hL γ i w dw U hΛ
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * ‖P bracketW‖ ^ 2 ≤
    16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) at hlocal
  have hΔ (j : ℕ) := smoothStageIncrement_bounds (ht j) (hA j) hh hh₁ hδ ha
  have hF : γ * a ≤ F := by
    have hm : Monotone (fun j ↦ smoothLevel γ (δ / 32) A t j a) :=
      monotone_smoothLevel (by positivity) ht a
    have he := hm (Nat.zero_le i)
    change smoothLevel γ (δ / 32) A t 0 a ≤ F at he
    rwa [smoothLevel_zero] at he
  have htail₂ := projected_transport_reweighted_tail (levels := levels) (K := K)
    (C := C) hH hsmall hL hF (fun j ↦ (hΔ j).1) (fun j _ ↦ (hΔ j).2.2)
    hN hΛ (Lp.memLp (T dw)) (Lp.memLp (T U))
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * tail ^ 2 ≤
    8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) at htail₂
  let weight := Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ)
  have hweight₀ : 0 ≤ weight := by dsimp only [weight]; positivity
  calc
    _ ≤ weight * (base + M * ‖P bracketW‖ + tail) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htransport 2) hweight₀
    _ ≤ weight * (3 * (base ^ 2 + (M * ‖P bracketW‖) ^ 2 + tail ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (base - M * ‖P bracketW‖), sq_nonneg (base - tail), sq_nonneg (M * ‖P bracketW‖ - tail)])
        hweight₀
    _ = 3 * (weight * base ^ 2 + M ^ 2 * (weight * ‖P bracketW‖ ^ 2) + weight * tail ^ 2) := by ring
    _ ≤ 3 * (16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) +
        M ^ 2 * (16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2))) +
        8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hbase
        (mul_le_mul_of_nonneg_left hlocal (sq_nonneg _))) htail₂) (by norm_num)
    _ = _ := by ring

/-- Both norms needed for the lower-order sources are obtained from the
compact test. The local norm uses the larger input projection in the
transport estimate. The full norm is paid for by one inverse scale. -/
theorem level_gap_lower_source_slice_cost
    {A widths K : ℕ → ℝ}
    (ht : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) {B : Fin 3 → ST → ℝ} {v : ScalarCoordinates 3 → ℂ}
    (hb : ∀ j, ContDiff ℝ ∞ (B j)) (hv : ContDiff ℝ ∞ v)
    (b : Fin 3 → S) (s st U : S)
    (hbs : ∀ j y, b j y = (B j (a, y) : ℂ))
    (hs : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y))
    {J : ℝ} (hJ : 0 ≤ J) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
    let Δ := fun j ↦ smoothStageIncrement A widths δ j a
    let F := smoothLevel γ (δ / 32) A widths i a
    let G := enlargedThresholdProjection (C / 2) H (K i)
    let D := st + adjointSpatialDriftSlice b s
    let Z₁ := (((H⁻¹ : ℝ) : ℂ) • s : S).toLp 2 volume
    let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
    let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    let m := 2 * (levels.card + 7)
    let N := (K i / (2 * C) / 2)⁻¹ ^ m * J
    (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) ≤
      J * H ^ (-(((m + 3 : ℕ) : ℝ) / 2)) →
    Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) *
      (‖G Z₁‖ + ‖G (D.toLp 2 volume)‖ + ‖G (s.toLp 2 volume)‖ + ‖G (U.toLp 2 volume)‖) ^ 2 ≤
        (192 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 96 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) ∧
    ‖Z₁‖ + ‖D.toLp 2 volume‖ + ‖s.toLp 2 volume‖ + ‖U.toLp 2 volume‖ ≤
      (2 * (1 + M)) * H⁻¹ * annularTailMass (T (s.toLp 2 volume)) (T (st.toLp 2 volume)) (T (U.toLp 2 volume)) := by
  intro H levels Δ F G D Z₁ X Y M m N hmoment
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)
  have hZ₁ : Z₁ = (((H⁻¹ : ℝ) : ℂ) • s.toLp 2 volume : L²) :=
    map_smul L _ _
  have hnorm : ‖Z₁‖ = H⁻¹ * ‖s.toLp 2 volume‖ := by
    rw [hZ₁, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hH.le)]
  have hGnorm : ‖G Z₁‖ = H⁻¹ * ‖G (s.toLp 2 volume)‖ := by
    dsimp only [G]
    rw [hZ₁, level_gap_projection_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hH.le)]
  let loc := H⁻¹ * ‖G (s.toLp 2 volume)‖ + ‖G (D.toLp 2 volume)‖ + ‖G (U.toLp 2 volume)‖
  have hloc : Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * loc ^ 2 ≤
      (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := by
    dsimp only [loc, G]
    simp only [enlarged_threshold_projection_half_eq_annular]
    exact (level_gap_projected_transport_cost_of_moment_growth ht hA hsched hC hp hK₀ hgap
      hh hh₁ hδ ha hL γ i b s st (U.toLp 2 volume) hb hv hbs hs hst hJ hmoment).2
  have hExp : Real.exp (-2 * F) = Real.exp (-F) ^ 2 := by
    rw [show -2 * F = -F + -F by ring, Real.exp_add, pow_two]
  have hInv : 1 ≤ H⁻¹ := (one_le_inv₀ hH).mpr hH₁
  constructor
  · rw [hExp, hGnorm]
    have hn := le_mul_of_one_le_left (norm_nonneg (G (s.toLp 2 volume))) hInv
    have ha₁ : H⁻¹ * ‖G (s.toLp 2 volume)‖ + ‖G (D.toLp 2 volume)‖ + ‖G (s.toLp 2 volume)‖ + ‖G (U.toLp 2 volume)‖ ≤
        2 * loc := by
      dsimp only [loc]
      linarith only [hn, norm_nonneg (G (D.toLp 2 volume)), norm_nonneg (G (U.toLp 2 volume))]
    calc
      _ ≤ Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (2 * loc) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha₁ 2) (by positivity)
      _ = 4 * (Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * loc ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hloc (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  · rw [hnorm]
    have hmass := level_gap_lower_source_mass_le hH hH₁ b hbs s st U
    dsimp only at hmass
    have hn := le_mul_of_one_le_left (norm_nonneg (s.toLp 2 volume)) hInv
    have hd : 0 ≤ ‖D.toLp 2 volume‖ := norm_nonneg _
    have hu : 0 ≤ ‖U.toLp 2 volume‖ := norm_nonneg _
    calc
      _ ≤ 2 * (H⁻¹ * ‖s.toLp 2 volume‖ + ‖D.toLp 2 volume‖ + ‖U.toLp 2 volume‖) := by
        linarith only [hn, hd, hu]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmass two_pos.le).trans_eq (by ring)

/-- The absolute moment of the two actual shifts is bounded by one high
moment and one zeroth moment in each ordering. -/
theorem level_gap_source_product_shift_moment
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {A B : Space → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ p, 0 ≤ A p) (hB : ∀ p, 0 ≤ B p)
    (hAi : Integrable A μ) (hBi : Integrable B ν) (n : ℕ)
    (hAn : Integrable (fun p ↦ ‖p‖ ^ n * A p) μ)
    (hBn : Integrable (fun p ↦ ‖p‖ ^ n * B p) ν) :
    let f (p : Space × Space) := (‖p.1‖ + ‖p.2‖) ^ n * (A p.1 * B p.2)
    Integrable f (μ.prod ν) ∧
    (∫ p, f p ∂(μ.prod ν)) ≤ (2 : ℝ) ^ n *
      ((∫ p, ‖p‖ ^ n * A p ∂μ) * (∫ p, B p ∂ν) +
        (∫ p, A p ∂μ) * (∫ p, ‖p‖ ^ n * B p ∂ν)) := by
  intro f
  let g₁ (p : Space × Space) := (‖p.1‖ ^ n * A p.1) * B p.2
  let g₂ (p : Space × Space) := A p.1 * (‖p.2‖ ^ n * B p.2)
  have h₁ : Integrable g₁ (μ.prod ν) := hAn.mul_prod hBi
  have h₂ : Integrable g₂ (μ.prod ν) := hAi.mul_prod hBn
  have hi := (h₁.add h₂).const_mul ((2 : ℝ) ^ n)
  have hf (p : Space × Space) : f p ≤ (2 : ℝ) ^ n * (g₁ p + g₂ p) := by
    let x := ‖p.1‖
    let y := ‖p.2‖
    have hxy : x + y ≤ 2 * max x y := by
      linarith only [le_max_left x y, le_max_right x y]
    have hpow : max x y ^ n ≤ x ^ n + y ^ n := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
    have hb : (x + y) ^ n ≤ (2 : ℝ) ^ n * (x ^ n + y ^ n) := by
      calc
        _ ≤ (2 * max x y) ^ n := pow_le_pow_left₀ (by dsimp only [x, y]; positivity) hxy n
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    change (x + y) ^ n * (A p.1 * B p.2) ≤ _
    exact (mul_le_mul_of_nonneg_right hb (mul_nonneg (hA _) (hB _))).trans_eq (by
      dsimp only [g₁, g₂, x, y]
      ring)
  have hfM : Measurable f :=
    ((measurable_fst.norm.add measurable_snd.norm).pow_const n).mul
      ((hAm.comp measurable_fst).mul (hBm.comp measurable_snd))
  have hfi := hi.mono' hfM.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      (mul_nonneg (hA _) (hB _)))]
    exact hf p)
  refine ⟨hfi, (integral_mono hfi hi hf).trans_eq ?_⟩
  rw [integral_const_mul, show (g₁ + g₂) = (fun p ↦ g₁ p + g₂ p) from rfl, integral_add h₁ h₂]
  congr 1
  exact congrArg₂ (· + ·) (integral_prod_mul (fun p ↦ ‖p‖ ^ n * A p) B)
    (integral_prod_mul A (fun p ↦ ‖p‖ ^ n * B p))

/-- Uniform low jets and half-scale high jets of the compact drift give
the two physical transport moments, with constants chosen for the entire
time tail. The high moment allows the loss from two extra derivatives. -/
theorem exists_level_gap_lower_drift_moment_constants
    {s₀ : ℝ} {H : ℝ → ℝ} {B : Fin 3 → ST → ℝ} {K : Set Space}
    (hK : IsCompact K) (hKo : ∀ i a y, y ∉ K → B i (a, y) = 0)
    (hH : ∀ a > s₀, H a ∈ Ioc (0 : ℝ) 1)
    (hlo : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (B i))
    (hhi : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (B i)) :
    ∃ M : ℝ, ∃ J : ℕ → ℝ, 0 ≤ M ∧ (∀ m, 0 ≤ J m) ∧
      ∀ a > s₀, ∀ b : Fin 3 → S, (∀ i y, b i y = (B i (a, y) : ℂ)) →
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) ≤ M ∧
        ∀ m : ℕ, (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) ≤
          J m * H a ^ (-(((m + 3 : ℕ) : ℝ) / 2)) := by
  choose L hL hlo' using fun i ↦ (hlo i).exists_uniform_fourier_shift_moments hK (hKo i)
  choose A C hA hC hhi' using fun i ↦ (hhi i).exists_fourier_shift_bounds hK (hKo i) hH
  refine ⟨2 * (2 * Real.pi) * ∑ i, L i 1, fun m ↦ 2 * (2 * Real.pi) * ∑ i, C i (m + 1),
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hL i 1),
    fun m ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hC i (m + 1)), ?_⟩
  intro a ha b hb
  have he (i : Fin 3) : (⇑(𝓕 (b i) : S)) = 𝓕 (fun y : Space ↦ (B i (a, y) : ℂ)) := by
    rw [SchwartzMap.fourier_coe, funext (hb i)]
  have hsum (n : ℕ) :
      2 * (∫ z, projectedTransportDensity b z * japaneseBracket z ^ n) =
        2 * (2 * Real.pi) * ∑ i, ∫ z, japaneseBracket z ^ n * ‖(𝓕 (b i) : S) z‖ := by
    have hI (i : Fin 3) : Integrable (fun z ↦ japaneseBracket z ^ n * ‖(𝓕 (b i) : S) z‖) := by
      simp_rw [he]
      exact (hhi' i a ha n).2.1
    simp only [projectedTransportDensity, mul_assoc, Finset.sum_mul, integral_const_mul]
    congr 1
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hI i)]
    apply congrArg (fun t : ℝ ↦ 2 * (Real.pi * t))
    apply integral_congr_ae
    exact .of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  constructor
  · have h := hsum 1
    simp only [pow_one] at h
    rw [h]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      simp_rw [he]
      simpa only [pow_one] using (hlo' i 1 (by norm_num) a ha).2) (by positivity)
  · intro m
    rw [hsum]
    let R := H a ^ (-(((m + 3 : ℕ) : ℝ) / 2))
    have hb' (i : Fin 3) : (∫ z, japaneseBracket z ^ (m + 1) * ‖(𝓕 (b i) : S) z‖) ≤
        C i (m + 1) * R := by
      simp_rw [he]
      exact (hhi' i a ha (m + 1)).2.2
    calc
      _ = (2 * (2 * Real.pi)) * (∑ i, ∫ z, japaneseBracket z ^ (m + 1) * ‖(𝓕 (b i) : S) z‖) := by ring
      _ ≤ (2 * (2 * Real.pi)) * (∑ i, C i (m + 1) * R) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hb' i) (by positivity)
      _ = _ := by
        change (2 * (2 * Real.pi)) * (∑ i, C i (m + 1) * R) = ((2 * (2 * Real.pi)) * ∑ i, C i (m + 1)) * R
        calc
          _ = (2 * (2 * Real.pi)) * ((∑ i, C i (m + 1)) * R) :=
            congrArg _ (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [← mul_assoc]

/-- A single envelope for the physical symbol entries retains the uniform
zeroth moment and the half-scale high moment of degree `2 * d`. Its
constants depend on the spatial support and the fixed jet bounds. -/
theorem exists_level_gap_lower_symbol_moments
    {ι : Type*} {K : Set Space} (hK : IsCompact K)
    {H L₀ L : ℝ} (hH : 0 < H) (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L) (d : ℕ)
    {f : ι → Space → Space → ℂ} {e : ι → Space → ℂ}
    (hf : ∀ i ξ, ContDiff ℝ ∞ (fun y ↦ f i y ξ - e i ξ))
    (hs : ∀ i ξ, tsupport (fun y ↦ f i y ξ - e i ξ) ⊆ K)
    (hlow : ∀ i j, j ≤ 4 → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f i x ξ - e i ξ) y‖ ≤ L₀)
    (hhigh : ∀ i j, j ≤ 2 * (d + 2) → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f i x ξ - e i ξ) y‖ ≤ L * H⁻¹ ^ (d + 2))
    (helow : ∀ i ξ, ‖e i ξ‖ ≤ L₀)
    (hehigh : ∀ i ξ, ‖e i ξ‖ ≤ L * H⁻¹ ^ (d + 2)) :
    let μ := volume + Measure.dirac (0 : Space)
    let C₀ := compactFourierDecayConstant 2 K * L₀ *
      (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + L₀
    let C₁ := ((2 : ℝ) ^ (2 * d) * compactFourierDecayConstant (d + 2) K * L) *
      (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + L
    ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
      (∀ i z ξ, ‖levelGapShiftAmplitude (f i) (e i) z ξ‖ ≤ A z) ∧
      Integrable A μ ∧ (∫ z, A z ∂μ) ≤ C₀ ∧
      Integrable (fun z ↦ ‖z‖ ^ (2 * d) * A z) μ ∧
      (∫ z, ‖z‖ ^ (2 * d) * A z ∂μ) ≤ C₁ * H⁻¹ ^ (d + 2) := by
  intro μ C₀ C₁
  let B := levelGapShiftEnvelope 2 K L₀ L₀
  let D := levelGapShiftEnvelope (d + 2) K (L * H⁻¹ ^ (d + 2)) (L * H⁻¹ ^ (d + 2))
  let A (z : Space) := min (B z) (D z)
  have hL' : 0 ≤ L * H⁻¹ ^ (d + 2) := mul_nonneg hL (pow_nonneg (inv_nonneg.mpr hH.le) _)
  have hM : Measurable A :=
    (measurable_levelGapShiftEnvelope _ _ _ _).min (measurable_levelGapShiftEnvelope _ _ _ _)
  have hA (z : Space) : 0 ≤ A z :=
    le_min (levelGapShiftEnvelope_nonneg _ _ hL₀ hL₀ z) (levelGapShiftEnvelope_nonneg _ _ hL' hL' z)
  have hbound (i z ξ) : ‖levelGapShiftAmplitude (f i) (e i) z ξ‖ ≤ A z := by
    apply le_min
    · exact norm_levelGapShiftAmplitude_le hK (fun ξ ↦ (hf i ξ).of_le (by simp))
        (hs i) (hlow i) (helow i) z ξ
    · exact norm_levelGapShiftAmplitude_le (n := d + 2) hK (fun ξ ↦ (hf i ξ).of_le
        (show ((2 * (d + 2) : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.2 le_top))
        (hs i) (hhigh i) (hehigh i) z ξ
  have hB : Integrable B μ ∧ (∫ z, B z ∂μ) ≤ C₀ := by
    simpa only [pow_zero, mul_one, one_mul] using
      (levelGapShiftEnvelope_moment (K := K) (d := 0) (n := 2) (by decide) hL₀ hL₀)
  obtain ⟨hDi, hDb⟩ := levelGapShiftEnvelope_moment (K := K) (n := d + 2) (d := 2 * d)
    (by omega) hL' hL'
  have hAB (z : Space) : A z ≤ B z := min_le_left _ _
  have hAD (z : Space) : ‖z‖ ^ (2 * d) * A z ≤ D z * (1 + ‖z‖) ^ (2 * d) := by
    rw [mul_comm (‖z‖ ^ (2 * d))]
    exact mul_le_mul (min_le_right _ _)
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _)
      (pow_nonneg (norm_nonneg _) _) (levelGapShiftEnvelope_nonneg _ _ hL' hL' z)
  have hAi : Integrable A μ := hB.1.mono' hM.aestronglyMeasurable
    (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hA z)]; exact hAB z)
  have hAn : Integrable (fun z ↦ ‖z‖ ^ (2 * d) * A z) μ :=
    hDi.mono' ((continuous_norm.measurable.pow_const _).mul hM).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hA z))]
        exact hAD z)
  refine ⟨A, hM, hA, hbound, hAi, (integral_mono hAi hB.1 hAB).trans hB.2, hAn, ?_⟩
  exact ((integral_mono hAn hDi hAD).trans hDb).trans_eq (by dsimp only [C₁]; ring)

/-- The Fourier coefficient of a constant plus a Schwartz function has a
zero-shift atom. The atom costs at most the absolute constant in every
absolute shift moment. -/
theorem level_gap_affine_shift_moment_le (c : ℂ) (m : S) (n : ℕ) :
    let ν := volume + Measure.dirac (0 : Space)
    let f (z : Space) := if z = 0 then c else (𝓕 m : S) z
    Integrable (fun z ↦ ‖z‖ ^ n * ‖f z‖) ν ∧
    (∫ z, ‖z‖ ^ n * ‖f z‖ ∂ν) ≤
      (∫ z, japaneseBracket z ^ n * ‖(𝓕 m : S) z‖) + ‖c‖ := by
  intro ν f
  let g (z : Space) := ‖z‖ ^ n * ‖f z‖
  let b (z : Space) := ‖z‖ ^ n * ‖(𝓕 m : S) z‖
  let B (z : Space) := japaneseBracket z ^ n * ‖(𝓕 m : S) z‖
  have hB : Integrable B := by
    apply Integrable.congr (integrable_norm_mul_japaneseBracket_pow (𝓕 m : S).integrable
      (by simpa only [mul_comm] using SchwartzMap.integrable_pow_mul volume (𝓕 m : S) n))
    exact .of_forall fun z ↦ mul_comm _ _
  have hne : ∀ᵐ z : Space ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have he : g =ᵐ[volume] b := by
    filter_upwards [hne] with z hz
    simp only [g, b, f, hz, ite_false]
  have hb (z : Space) : b z ≤ B z := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_japaneseBracket _) _) (norm_nonneg _)
  have hbi : Integrable b := hB.mono'
    (((continuous_norm.measurable.pow_const n).mul (𝓕 m : S).continuous.measurable.norm)).aestronglyMeasurable
    (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (by dsimp only [b]; positivity)]; exact hb z)
  have hgi := hbi.congr he.symm
  have hg₀ : Integrable g (Measure.dirac 0) := integrable_dirac (by simp)
  refine ⟨hgi.add_measure hg₀, ?_⟩
  change (∫ z, g z ∂ν) ≤ (∫ z, B z) + ‖c‖
  rw [integral_add_measure hgi hg₀, integral_congr_ae he, integral_dirac]
  refine add_le_add (integral_mono hbi hB hb) ?_
  simp only [g, norm_zero, f, ite_true]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ le_rfl zero_le_one)

/-- The lower-left multiplication coefficient may carry a spatially
constant part. The actual Fourier moments of its variable part follow
from the low and high jets on the whole physical time tail. -/
theorem exists_level_gap_affine_source_moment_constants
    {s₀ : ℝ} {H : ℝ → ℝ} {W : ST → ℝ} {K : Set Space}
    (c : ℂ) (hK : IsCompact K) (hKo : ∀ a y, y ∉ K → W (a, y) = 0)
    (hH : ∀ a > s₀, H a ∈ Ioc (0 : ℝ) 1)
    (hlo : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 2 W)
    (hhi : GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ W) :
    ∃ L : ℝ, ∃ D : ℕ → ℝ, 0 ≤ L ∧ (∀ n, 0 ≤ D n) ∧
      ∀ a > s₀, ∀ m : S, (∀ y, m y = (W (a, y) : ℂ)) →
        let ν := volume + Measure.dirac (0 : Space)
        let f (z : Space) := if z = 0 then c else (𝓕 m : S) z
        Integrable (fun z ↦ ‖f z‖) ν ∧ (∫ z, ‖f z‖ ∂ν) ≤ L ∧
        ∀ n : ℕ, Integrable (fun z ↦ ‖z‖ ^ n * ‖f z‖) ν ∧
          (∫ z, ‖z‖ ^ n * ‖f z‖ ∂ν) ≤ D n * H a ^ (-(((n + 2 : ℕ) : ℝ) / 2)) := by
  obtain ⟨L, hL, hlo'⟩ := hlo.exists_uniform_fourier_shift_moments hK hKo
  obtain ⟨_, D, _, hD, hhi'⟩ := hhi.exists_fourier_shift_bounds hK hKo hH
  refine ⟨L 0 + ‖c‖, fun n ↦ D n + ‖c‖, add_nonneg (hL 0) (norm_nonneg _),
    fun n ↦ add_nonneg (hD n) (norm_nonneg _), ?_⟩
  intro a ha m hm ν f
  have he : (⇑(𝓕 m : S)) = 𝓕 (fun y : Space ↦ (W (a, y) : ℂ)) := by
    rw [SchwartzMap.fourier_coe, funext hm]
  have h0 := level_gap_affine_shift_moment_le c m 0
  simp only [pow_zero, one_mul] at h0
  have hl := (hlo' 0 (by norm_num) a ha).2
  simp only [pow_zero, one_mul] at hl
  refine ⟨h0.1, h0.2.trans (add_le_add_left (by rwa [he]) _), ?_⟩
  intro n
  have hb := level_gap_affine_shift_moment_le c m n
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [he, add_mul]
  apply add_le_add (hhi' a ha n).2.2
  apply le_mul_of_one_le_right (norm_nonneg _)
  rw [← Real.rpow_zero (H a)]
  exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2
    (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) two_pos.le))

/-- Substitute the full-slice mass bound in the separated source cost,
then use the two time weights and the active-stage reserve. -/
theorem level_gap_weighted_lower_source_pairings_le
    {H F F₀ C loc mass N M D L C₀ C₁ e₁ e₂ : ℝ}
    {levels : Finset ℕ} {K Δ : ℕ → ℝ} {u ut U : Space → ℂ}
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hu : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • u ξ)) 2 volume)
    (hut : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • ut ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    {n : ℕ} (hn : 4 * (levels.card + 3) + 8 ≤ n)
    (hD : 0 ≤ D) (hM₀ : 0 ≤ M) (hM : M ≤ D * H ^ (-((n : ℝ) + 4) / 2))
    (hL : 0 ≤ L)
    (hmass₀ : 0 ≤ mass) (hmass : mass ≤ N * H⁻¹ * annularTailMass u ut U)
    (he₁ : |e₁| ≤ L * loc ^ 2 + H ^ n * M * mass ^ 2)
    (he₂ : |e₂| ≤ L * loc ^ 2 + H ^ n * M * mass ^ 2) :
    let X := annularTailX levels K Δ F₀ C H u ut
    let Y := annularTailY levels K Δ F₀ C H U
    let weight := Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)
    let cost := (L * C₀ * H ^ (1 / 4 : ℝ) + (L * C₁ + 8 * (D * N ^ 2)) * H ^ 2) *
      (X ^ 2 + Y ^ 2)
    weight * loc ^ 2 ≤ (C₀ * H ^ (1 / 4 : ℝ) + C₁ * H ^ 2) * (X ^ 2 + Y ^ 2) →
      weight * |e₁| ≤ cost ∧ weight * |e₂| ≤ cost := by
  intro X Y weight cost hloc
  have he {e : ℝ} (he : |e| ≤ L * loc ^ 2 + H ^ n * M * mass ^ 2) :
      |e| ≤ L * loc ^ 2 + H ^ n * (M * N ^ 2) * H⁻¹ ^ 2 * annularTailMass u ut U ^ 2 := by
    refine he.trans ?_
    calc
      _ ≤ L * loc ^ 2 + H ^ n * M * (N * H⁻¹ * annularTailMass u ut U) ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmass₀ hmass 2)
          (mul_nonneg (pow_nonneg hH.le _) hM₀)) _
      _ = _ := by ring
  have hD' := mul_nonneg hD (sq_nonneg N)
  have hM' : M * N ^ 2 ≤ (D * N ^ 2) * H ^ (-((n : ℝ) + 4) / 2) :=
    (mul_le_mul_of_nonneg_right hM (sq_nonneg N)).trans_eq (by ring)
  exact ⟨level_gap_weighted_lower_source_pairing_of_moments
    hH hsmall hF hΔ hu hut hU hn hD' hM' hL (he he₁) hloc,
    level_gap_weighted_lower_source_pairing_of_moments
    hH hsmall hF hΔ hu hut hU hn hD' hM' hL (he he₂) hloc⟩

/-- Uniform moments of the physical symbol envelope and the multiplier
give uniform local coefficients and high-moment coefficients with the
same half-scale loss. These are the coefficients in
`level_gap_lower_source_two_pairings_le`. -/
theorem level_gap_source_stage_coefficients_le
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {ρ R : ℝ}
    (hρ : 0 < ρ) (δ b : ℝ) (n : ℕ)
    (A : Fin 2 → Fin 2 → Space → ℝ) (B : Space → ℝ)
    (hAm : ∀ i j, Measurable (A i j)) (hBm : Measurable B)
    (hA : ∀ i j z, 0 ≤ A i j z) (hB : ∀ z, 0 ≤ B z)
    (hAi : ∀ i j, Integrable (A i j) μ) (hBi : Integrable B ν)
    (hAn : ∀ i j, Integrable (fun p ↦ ‖p‖ ^ n * A i j p) μ)
    (hBn : Integrable (fun p ↦ ‖p‖ ^ n * B p) ν)
    {L₀ L₁ D₀ D₁ : ℝ}
    (hL₀ : ∀ i j, (∫ p, A i j p ∂μ) ≤ L₀) (hL₁ : (∫ p, B p ∂ν) ≤ L₁)
    (hD₀ : ∀ i j, (∫ p, ‖p‖ ^ n * A i j p ∂μ) ≤ D₀ * R)
    (hD₁ : (∫ p, ‖p‖ ^ n * B p ∂ν) ≤ D₁ * R) :
    let J (i : Fin 2) (p : Space × Space) := (‖p.1‖ + ‖p.2‖) ^ n * (A i 1 p.1 * B p.2)
    let a₀ (i : Fin 2) := |δ| * (∫ p, A i 0 p ∂μ) +
      (2 * |b| + 1 + ∫ p, B p ∂ν) * (∫ p, A i 1 p ∂μ)
    let a₁ (i : Fin 2) := ρ⁻¹ ^ n *
      (|δ| * (∫ p, ‖p‖ ^ n * A i 0 p ∂μ) +
        (2 * |b| + 1) * (∫ p, ‖p‖ ^ n * A i 1 p ∂μ) + ∫ p, J i p ∂(μ.prod ν))
    (∀ i, Integrable (J i) (μ.prod ν)) ∧
    (∑ i, a₀ i) ≤ 2 * ((|δ| + 2 * |b| + 1 + L₁) * L₀) ∧
    (∑ i, a₁ i) ≤
      (2 * ρ⁻¹ ^ n * ((|δ| + 2 * |b| + 1) * D₀ + (2 : ℝ) ^ n * (D₀ * L₁ + L₀ * D₁))) * R := by
  intro J a₀ a₁
  have hJ (i : Fin 2) := level_gap_source_product_shift_moment (hAm i 1) hBm (hA i 1) hB
    (hAi i 1) hBi n (hAn i 1) hBn
  have hL₀' : 0 ≤ L₀ := (integral_nonneg (hA 0 0)).trans (hL₀ 0 0)
  have hL₁' : 0 ≤ L₁ := (integral_nonneg hB).trans hL₁
  have hJ' (i : Fin 2) : (∫ p, J i p ∂(μ.prod ν)) ≤
      ((2 : ℝ) ^ n * (D₀ * L₁ + L₀ * D₁)) * R := by
    refine (hJ i).2.trans ?_
    calc
      _ ≤ (2 : ℝ) ^ n * ((D₀ * R) * L₁ + L₀ * (D₁ * R)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul (hD₀ i 1) hL₁ (integral_nonneg hB) ((integral_nonneg fun p ↦
              mul_nonneg (pow_nonneg (norm_nonneg _) _) (hA i 1 p)).trans (hD₀ i 1)))
            (mul_le_mul (hL₀ i 1) hD₁ (integral_nonneg fun p ↦
              mul_nonneg (pow_nonneg (norm_nonneg _) _) (hB p)) hL₀')) (by positivity)
      _ = _ := by ring
  have hlow (i : Fin 2) : a₀ i ≤ (|δ| + 2 * |b| + 1 + L₁) * L₀ := by
    dsimp only [a₀]
    calc
      _ ≤ |δ| * L₀ + (2 * |b| + 1 + L₁) * L₀ :=
        add_le_add (mul_le_mul_of_nonneg_left (hL₀ i 0) (abs_nonneg _))
          (mul_le_mul (add_le_add_right hL₁ _) (hL₀ i 1) (integral_nonneg (hA i 1)) (by positivity))
      _ = _ := by ring
  have hhigh (i : Fin 2) : a₁ i ≤
      (ρ⁻¹ ^ n * ((|δ| + 2 * |b| + 1) * D₀ + (2 : ℝ) ^ n * (D₀ * L₁ + L₀ * D₁))) * R := by
    dsimp only [a₁]
    calc
      _ ≤ ρ⁻¹ ^ n * (|δ| * (D₀ * R) + (2 * |b| + 1) * (D₀ * R) +
          ((2 : ℝ) ^ n * (D₀ * L₁ + L₀ * D₁)) * R) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hD₀ i 0) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hD₀ i 1) (by positivity))) (hJ' i)) (by positivity)
      _ = _ := by ring
  refine ⟨fun i ↦ (hJ i).1, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    exact (add_le_add (hlow 0) (hlow 1)).trans_eq (by ring)
  · rw [Fin.sum_univ_two]
    exact (add_le_add (hhigh 0) (hhigh 1)).trans_eq (by ring)

private theorem level_gap_source_weighted_inputs_memLp
    {H F₀ C : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ} {u ut U : Space → ℂ}
    (hH : 0 < H) (hL : 1 ≤ Real.log H⁻¹) (hΔ : ∀ j, 0 ≤ Δ j)
    (hu : MemLp (fun x ↦ japaneseBracket x • u x) 2 volume)
    (hut : MemLp ut 2 volume) (hU : MemLp U 2 volume) :
    MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • u ξ)) 2 volume ∧
    MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • ut ξ) 2 volume ∧
    MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume := by
  have hbr : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hweight (c : ℝ) (x : Space) :
      (thresholdWeight levels K Δ F₀ c H (japaneseBracket x))⁻¹ ≤ Real.exp (-F₀) := by
    rw [thresholdWeight, ← Real.exp_neg, Real.exp_le_exp]
    exact neg_le_neg (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hΔ j))
  have hq₀ : 0 ≤ (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hmplus : Measurable (annularTailPlus levels K Δ F₀ C H) :=
    measurable_const.mul (((measurable_thresholdWeight levels K Δ F₀ C⁻¹ H).comp hbr).inv)
  have hplus₀ (x : Space) : 0 ≤ annularTailPlus levels K Δ F₀ C H x :=
    mul_nonneg hq₀ (inv_nonneg.mpr (Real.exp_pos _).le)
  have hplus (x : Space) : annularTailPlus levels K Δ F₀ C H x ≤
      (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-F₀) :=
    mul_le_mul_of_nonneg_left (hweight C⁻¹ x) hq₀
  refine ⟨memLp_smul_of_bounded hmplus hplus₀ hplus hu, ?_, ?_⟩
  · exact memLp_smul_of_bounded
      (m := annularTailVelocity levels K Δ F₀ C H)
      (hmplus.mul (measurable_const.min (measurable_const.mul hbr)))
      (fun x ↦ mul_nonneg (hplus₀ x)
        (le_min zero_le_one (mul_nonneg hH.le (japaneseBracket_pos x).le)))
      (fun x ↦ (mul_le_of_le_one_right (hplus₀ x) (min_le_left _ _)).trans (hplus x)) hut
  · exact memLp_smul_of_bounded
      (m := annularTailMinus levels K Δ F₀ C H)
      (((measurable_thresholdWeight levels K Δ F₀ C H).comp hbr).inv)
      (fun _ ↦ inv_nonneg.mpr (Real.exp_pos _).le) (hweight C) hU

/-- Both lower-order physical source pairings have the explicit
(H^{1/4}) local cost and (H^2) separated cost in the compact-test
(X_a,Y_a) norms. The prescribed shift moments are those of the
annular Hill block, drift and multiplication coefficient. -/
theorem level_gap_physical_weighted_lower_source_pairings
    {A widths K : ℕ → ℝ}
    (ht : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ β : ℝ) (i : ℕ) {B : Fin 3 → ST → ℝ} {v : ScalarCoordinates 3 → ℂ}
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hv : ContDiff ℝ ∞ v)
    (b : Fin 3 → S) (s st U m : S) (c : ℂ)
    (hb : ∀ j y, b j y = (B j (a, y) : ℂ))
    (hs : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y))
    {μ : Measure Space} [SFinite μ]
    (q : Fin 2 → Fin 2 → Space → Space → ℂ)
    (E : Fin 2 → Fin 2 → Space → ℝ)
    (hqm : ∀ i j, Measurable (Function.uncurry (q i j)))
    (hEm : ∀ i j, Measurable (E i j))
    (hqa : ∀ i j z y, ‖q i j z y‖ ≤ E i j z)
    (hEi : ∀ i j, Integrable (E i j) μ)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j u, ⇑(Q i j u) =ᵐ[volume] weylFourierOp μ (q i j) u)
    (hsym : ∀ x y : GapL²,
      inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y)
    {J L₀ L₁ D₀ D₁ : ℝ} (hJ : 0 ≤ J) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
    let Δ := fun j ↦ smoothStageIncrement A widths δ j a
    let F := smoothLevel γ (δ / 32) A widths i a
    let n := 4 * (levels.card + 3) + 8
    let nD := 2 * (levels.card + 7)
    let ρ := K i / (2 * (C / 2))
    let R := H ^ (-((n : ℝ) + 4) / 2)
    let ν := volume + Measure.dirac (0 : Space)
    let m₀ (z : Space) := if z = 0 then c else (𝓕 m : S) z
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    let N := (K i / (2 * C) / 2)⁻¹ ^ nD * J
    let L := 2 * ((|δ| + 2 * |β| + 1 + L₁) * L₀)
    let D := 2 * ρ⁻¹ ^ n * ((|δ| + 2 * |β| + 1) * D₀ + 2 ^ n * (D₀ * L₁ + L₀ * D₁))
    let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
    let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
    let Z₁ := ((H⁻¹ : ℝ) : ℂ) • s
    let Z₂ := st + adjointSpatialDriftSlice b s
    let z : GapL² := WithLp.toLp 2 (Z₁.toLp 2 volume, Z₂.toLp 2 volume)
    let f := levelGapLowerSourceSchwartz δ β c m Z₁ Z₂ s U
    let u : GapL² := WithLp.toLp 2 (f.1.toLp 2 volume, f.2.toLp 2 volume)
    let weight := Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)
    let cost := (192 * L * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) +
      (96 * L * N ^ 2 + 8 * (D * (2 * (1 + M)) ^ 2)) * H ^ 2) * (X ^ 2 + Y ^ 2)
    (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (nD + 1)) ≤
      J * H ^ (-(((nD + 3 : ℕ) : ℝ) / 2)) →
    (∀ k j z y, q k j z y ≠ 0 → y ∈ annularBand H (K i) (C / 2)) →
    (∀ k j, (∫ z, E k j z ∂μ) ≤ L₀) → (∫ z, ‖m₀ z‖ ∂ν) ≤ L₁ →
    (∀ k j, Integrable (fun z ↦ ‖z‖ ^ n * E k j z) μ) →
    (∀ k j, (∫ z, ‖z‖ ^ n * E k j z ∂μ) ≤ D₀ * R) →
    (∫ z, ‖z‖ ^ n * ‖m₀ z‖ ∂ν) ≤ D₁ * R →
    weight * |inner ℝ z (levelGapWeylBlock Q u)| ≤ cost ∧
    weight * |inner ℝ u (levelGapWeylBlock Q z)| ≤ cost := by
  intro H levels Δ F n nD ρ R ν m₀ M N L D X Y Z₁ Z₂ z f u weight cost hDrift hband
    hL₀ hL₁ hnE hDE hDm
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hsmall : H ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff hH (Real.exp_pos _), Real.log_exp]
    rw [Real.log_inv] at hL
    linarith only [hL]
  have hC' : 1 ≤ C / 2 := by linarith
  have hK : 0 < K i := (mul_pos (by norm_num : (0 : ℝ) < 100)
    (by linarith : 0 < C)).trans ((annular_thresholds hC hp hK₀ hgap).1 i)
  have hρ : 0 < ρ := div_pos hK (by positivity)
  have hE₀ (k j z) : 0 ≤ E k j z := (norm_nonneg _).trans (hqa k j z 0)
  have hm₀ : Measurable m₀ :=
    measurable_const.ite (measurableSet_singleton 0) (𝓕 m : S).continuous.measurable
  have hmI : Integrable (fun z ↦ ‖m₀ z‖) ν := by
    simpa only [pow_zero, one_mul] using (level_gap_affine_shift_moment_le c m 0).1
  have hMom := level_gap_source_stage_coefficients_le hρ δ β n E (fun z ↦ ‖m₀ z‖)
    hEm hm₀.norm hE₀ (fun _ ↦ norm_nonneg _) hEi hmI hnE
    (level_gap_affine_shift_moment_le c m n).1 hL₀ hL₁ hDE hDm
  have hRaw := level_gap_lower_source_two_pairings_le hH hK hC' δ β c m Z₁ Z₂ s U
    q E hqm hEm hqa hband hEi Q hQ hsym n hnE hMom.1
  have hCosts := level_gap_lower_source_slice_cost ht hA hsched hC hp hK₀ hgap
    hh hh₁ hδ ha hL γ i hB hv b s st U hb hs hst hJ hDrift
  have hΔ (j : ℕ) := smoothStageIncrement_bounds (ht j) (hA j) hh hh₁ hδ ha
  have hF : γ * a ≤ F := by
    have hm := monotone_smoothLevel (γ := γ) (A := A) (show 0 ≤ δ / 32 by positivity) ht a (Nat.zero_le i)
    simpa only [smoothLevel_zero] using hm
  obtain ⟨hw, hwt, hU⟩ := level_gap_source_weighted_inputs_memLp (levels := levels) (K := K)
    (C := C) (F₀ := γ * a) hH hL (fun j ↦ (hΔ j).1)
    (memLp_bracket_fourier_toLp s) (Lp.memLp (T (st.toLp 2 volume))) (Lp.memLp (T (U.toLp 2 volume)))
  let G := enlargedThresholdProjection (C / 2) H (K i)
  let loc := ‖G (Z₁.toLp 2 volume)‖ + ‖G (Z₂.toLp 2 volume)‖ + ‖G (s.toLp 2 volume)‖ + ‖G (U.toLp 2 volume)‖
  let mass := ‖Z₁.toLp 2 volume‖ + ‖Z₂.toLp 2 volume‖ + ‖s.toLp 2 volume‖ + ‖U.toLp 2 volume‖
  let B₁ := ∑ j : Fin 2, ρ⁻¹ ^ n *
    (|δ| * (∫ p, ‖p‖ ^ n * E j 0 p ∂μ) +
      (2 * |β| + 1) * (∫ p, ‖p‖ ^ n * E j 1 p ∂μ) +
      ∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ n * (E j 1 p.1 * ‖m₀ p.2‖) ∂(μ.prod ν))
  have hB₁ : 0 ≤ B₁ := by
    dsimp only [B₁]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _) (add_nonneg
      (add_nonneg
        (mul_nonneg (abs_nonneg _) (integral_nonneg fun p ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (hE₀ j 0 p)))
        (mul_nonneg (by positivity) (integral_nonneg fun p ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (hE₀ j 1 p))))
      (integral_nonneg fun p ↦ mul_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
        (mul_nonneg (hE₀ j 1 p.1) (norm_nonneg _))))
  have hL' : 0 ≤ L := mul_nonneg two_pos.le (mul_nonneg
    (by have hl := (integral_nonneg fun z ↦ norm_nonneg (m₀ z)).trans hL₁; positivity)
    ((integral_nonneg (hE₀ 0 0)).trans (hL₀ 0 0)))
  have hD' : 0 ≤ D := by
    have h₀ := (integral_nonneg (hE₀ 0 0)).trans (hL₀ 0 0)
    have h₁ := (integral_nonneg fun z ↦ norm_nonneg (m₀ z)).trans hL₁
    dsimp only [D]
    positivity
  have hcost (e : ℝ) (he : |e| ≤ (∑ j : Fin 2, (|δ| * (∫ p, E j 0 p ∂μ) +
      (2 * |β| + 1 + ∫ p, ‖m₀ p‖ ∂ν) * (∫ p, E j 1 p ∂μ))) * loc ^ 2 +
      H ^ n * B₁ * mass ^ 2) : |e| ≤ L * loc ^ 2 + H ^ n * B₁ * mass ^ 2 :=
    he.trans (add_le_add_left (mul_le_mul_of_nonneg_right hMom.2.1 (sq_nonneg _)) _)
  have h₁ := hcost _ hRaw.1
  have h₂ := hcost _ hRaw.2
  have hf := level_gap_weighted_lower_source_pairings_le
    (C₀ := 192 * (1 + M ^ 2)) (C₁ := 96 * N ^ 2) hH hsmall hF
    (fun j _ ↦ (hΔ j).2.2) hw hwt hU (n := n) le_rfl hD' hB₁ hMom.2.2 hL'
    (show 0 ≤ mass by dsimp only [mass]; positivity) hCosts.2 h₁ h₂
  have he : weight * loc ^ 2 ≤ (192 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) +
      96 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := hCosts.1
  have hfin := hf he
  have hcostEq : (L * (192 * (1 + M ^ 2)) * H ^ (1 / 4 : ℝ) +
      (L * (96 * N ^ 2) + 8 * (D * (2 * (1 + M)) ^ 2)) * H ^ 2) * (X ^ 2 + Y ^ 2) = cost := by
    dsimp only [cost]
    ring
  let cost' := (L * (192 * (1 + M ^ 2)) * H ^ (1 / 4 : ℝ) +
      (L * (96 * N ^ 2) + 8 * (D * (2 * (1 + M)) ^ 2)) * H ^ 2) * (X ^ 2 + Y ^ 2)
  change weight * |inner ℝ z (levelGapWeylBlock Q u)| ≤ cost' ∧
    weight * |inner ℝ u (levelGapWeylBlock Q z)| ≤ cost' at hfin
  exact ⟨hfin.1.trans_eq hcostEq, hfin.2.trans_eq hcostEq⟩

/-- On a compact physical adjoint test, the inputs of the weighted source
estimate are the original displacement, its ordinary time derivative,
and the exact adjoint output. The source rows agree with the Hill
evolution residual for the actual quarter-divergence coefficient. -/
theorem exists_level_gap_physical_lower_source_slice
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {h : ℝ} (hh : 0 < h) (δ β a V₀ : ℝ)
    (hBc : ∀ j, HasCompactSupport (fun y ↦ B j (a, y)))
    (g₁ : Fin 3 → Fin 3 → S) (W : S)
    (hW : ∀ y, W y = (V (a, y) - (sourceScheduleScale h δ a)⁻¹ ^ 2 * V₀ : ℝ)) :
    let H := sourceScheduleScale h δ a
    let v := Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates
    let q (y : Space) := (annularPhysicalMetricCorrection g₁ y).re
    ∃ (b : Fin 3 → S) (s st U m : S),
      (∀ j y, b j y = (B j (a, y) : ℂ)) ∧
      (∀ y, s y = v (scalarSliceMap a y)) ∧
      (∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y)) ∧
      (∀ y, U y = (physicalLevelOperator B g V β w (a, y) : ℂ)) ∧
      (∀ y, m y = (-(V (a, y) - H⁻¹ ^ 2 * V₀ + q y) : ℝ)) ∧
      ∀ y, let Z := (H⁻¹ * w (a, y), scalarTransport (E := ℝ)
        (fun j ↦ B j ∘ levelPhysicalCoordinates) (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y))
      let f := levelGapLowerSourceSchwartz δ β (-(β ^ 2 : ℝ)) m
        (((H⁻¹ : ℝ) : ℂ) • s) (st + adjointSpatialDriftSlice b s) s U
      let r := annularPhysicalRemainder δ β H (V (a, y) - H⁻¹ ^ 2 * V₀) (q y) Z +
        (0, physicalLevelOperator B g V β w (a, y))
      f.1 y = (r.1 : ℂ) ∧ f.2 y = (r.2 : ℂ) := by
  intro H v q
  obtain ⟨_, b, s, st, U, hb, hs, hst, hU, hd⟩ :=
    exists_projectedTransport_compact_test_data hB hg hV hw hwc β a hBc
  let sq : S := ∑ j : Fin 3, ∑ k : Fin 3,
    (1 / 4 : ℂ) • metricCoordDeriv j (metricCoordDeriv k (g₁ j k))
  let m := -W - annularRealSchwartzPart sq
  have hq (y : Space) : sq y = annularPhysicalMetricCorrection g₁ y := by
    simp only [sq, annularPhysicalMetricCorrection, sum_apply, smul_apply, smul_eq_mul]
  have hm (y : Space) : m y = (-(V (a, y) - H⁻¹ ^ 2 * V₀ + q y) : ℝ) := by
    simp only [m, sub_apply, neg_apply, annularRealSchwartzPart_apply, hq, hW, q,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  refine ⟨b, s, st, U, m, hb, hs, hst, hU, hm, ?_⟩
  have hs' (y : Space) : s y = (w (a, y) : ℂ) := hs y
  have h₁ (y : Space) : ((((H⁻¹ : ℝ) : ℂ) • s : S) y) = (H⁻¹ * w (a, y) : ℝ) := by
    rw [smul_apply, smul_eq_mul, hs', Complex.ofReal_mul]
  have hm' (y : Space) : (-(β ^ 2 : ℝ) : ℂ) + m y =
      (-(β ^ 2 + (V (a, y) - H⁻¹ ^ 2 * V₀) + q y) : ℝ) := by
    rw [hm]
    push_cast
    ring
  intro y
  exact level_gap_lower_source_schwartz_apply h δ β a V₀ q _ m
    _ (st + adjointSpatialDriftSlice b s) s U hm' h₁ hd hs' hU y hh.ne'

end NLW
