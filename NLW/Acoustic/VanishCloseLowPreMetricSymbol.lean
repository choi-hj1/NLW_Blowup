module

public import NLW.Acoustic.VanishCloseLowPreMetric

import all NLW.Acoustic.VanishCloseLowPreMetric
import all NLW.Scalar.WeylPolynomialTests
import all NLW.Scalar.GraphScalarFaceExtraction
import all NLW.Scalar.WeylLpExtraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The low symbols in two metrics

Lemma 8.11, with the Weyl calculus of Appendix B.4. The symbol of the pairing in a metric of finite
regularity is compared with the symbol in a smooth comparison metric whose test is rescaled by the
quotient of the lengths.

* `lowPreSymbol`: the symbol of the evaluated pairing with a fast angle.
* `lowPreRescale`: the rescaling of the magnitude slots by the quotient of the two lengths.
* `exists_lowPre_rescaled_test`: smooth tests carrying the rescaling near the unit directions.
* `exists_lowPreSymbol_bound`, `exists_lowPreSymbol_sub_le`: uniform bounds at all frequencies, and
  uniform smallness of the difference at high frequencies.
-/

public section

noncomputable section

open Asymptotics Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

section Forms

variable {A E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Filter A} {m : ℕ} {e : A → E}

/-- Linear contractions preserve closeness of the jets. -/
theorem LowPreJetClose.clm_comp {f₁ f₂ : A → E → V} (hf : LowPreJetClose L m e f₁ f₂)
    {T : A → V →L[ℝ] W} (hT : ∀ a, ‖T a‖ ≤ 1) :
    LowPreJetClose L m e (fun a x ↦ T a (f₁ a x)) fun a x ↦ T a (f₂ a x) := by
  refine ⟨fun a ↦ (T a).contDiff.contDiffAt.comp _ (hf.left a),
    fun a ↦ (T a).contDiff.contDiffAt.comp _ (hf.right a), fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hkm : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
    refine (isBigO_of_le L fun a ↦ ?_).trans (hf.bounded k hk)
    exact ((T a).norm_iteratedFDeriv_comp_left (hf.right a) hkm).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hT a))
  · have hkm : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
    refine (isBigO_of_le L fun a ↦ ?_).trans_isLittleO (hf.close k hk)
    have h₁ : iteratedFDeriv ℝ k (fun x ↦ T a (f₁ a x)) (e a) =
      (T a).compContinuousMultilinearMap (iteratedFDeriv ℝ k (f₁ a) (e a)) :=
      (T a).iteratedFDeriv_comp_left (hf.left a) hkm
    have h₂ : iteratedFDeriv ℝ k (fun x ↦ T a (f₂ a x)) (e a) =
      (T a).compContinuousMultilinearMap (iteratedFDeriv ℝ k (f₂ a) (e a)) :=
      (T a).iteratedFDeriv_comp_left (hf.right a) hkm
    have he : (T a).compContinuousMultilinearMap (iteratedFDeriv ℝ k (f₁ a) (e a)) -
        (T a).compContinuousMultilinearMap (iteratedFDeriv ℝ k (f₂ a) (e a)) =
      (T a).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (f₁ a) (e a) - iteratedFDeriv ℝ k (f₂ a) (e a)) := by
      ext v
      exact (map_sub (T a) _ _).symm
    rw [h₁, h₂, he]
    exact ((T a).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hT a))

/-- The value of a quadratic form at a fixed vector, as a linear function of the form. -/
private def lowPreEval (d : Space) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (innerSL ℝ d).comp (ContinuousLinearMap.apply ℝ Space d)

private theorem norm_lowPreEval_le {d : Space} (hd : ‖d‖ ≤ 1) : ‖lowPreEval d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ ?_
  change ‖⟪d, M d⟫_ℝ‖ ≤ 1 * ‖M‖
  calc ‖⟪d, M d⟫_ℝ‖ ≤ ‖d‖ * ‖M d‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖M‖ * 1) := mul_le_mul hd ((M.le_opNorm d).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = 1 * ‖M‖ := by rw [mul_one]

private theorem abs_lowPre_form_le {d : Space} (hd : ‖d‖ ≤ 1) (M : Space →L[ℝ] Space) :
    ⟪d, M d⟫_ℝ ≤ ‖M‖ := by
  refine (le_abs_self _).trans (((lowPreEval d).le_opNorm M).trans ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_lowPreEval_le hd)

end Forms

local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

section Symbol

/-- The symbol of the evaluated pairing with a fast angle. -/
@[expose] def lowPreSymbol (B : Metric₃) (χ ρ : Space → ℝ) (q : FastWeylTestAmbient → ℝ)
    (z : Circle) (p : WeylPhaseAmbient) (H N : ℝ) (ξ y : Space) : ℂ :=
  (ρ ξ : ℂ) ^ 2 * ((χ y : ℂ) * (q (z, p, y, ‖ξ‖⁻¹ • ξ,
    twoScaleCoordinates (H * √(1 + ⟪ξ, B (p, y) ξ⟫_ℝ)) N) : ℂ))

/-- The magnitude slots multiplied by the quotient of the lengths in two metrics. -/
@[expose] def lowPreRescale (B B' : Metric₃) (x : WeylTestAmbient) : WeylTestAmbient :=
  lowPreMagnitude (x.1, x.2.1, x.2.2.1, x.2.2.2, (0, 1),
    (⟪x.2.2.1, B' (x.1, x.2.1) x.2.2.1⟫_ℝ, ⟪x.2.2.1, B (x.1, x.2.1) x.2.2.1⟫_ℝ))

theorem compactScaleMul_compactScaleMul {u r f : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : 0 < r)
    (hf : 0 < f) : compactScaleMul (compactScaleMul u r) f = compactScaleMul u (r * f) := by
  have h₁ := (compactScaleMul_pos_denominator hu hr).ne'
  have h₂ := (compactScaleMul_pos_denominator hu (mul_pos hr hf)).ne'
  have h₃ : 1 - u * r / (1 - u + u * r) + u * r / (1 - u + u * r) * f ≠ 0 := by
    have he : 1 - u * r / (1 - u + u * r) + u * r / (1 - u + u * r) * f =
        (1 - u + u * (r * f)) / (1 - u + u * r) := by
      field_simp
      ring
    rw [he]
    exact div_ne_zero h₂ h₁
  unfold compactScaleMul
  rw [div_eq_div_iff h₃ h₂]
  field_simp
  ring

/-- The square of the quotient of the frequency and its bracket. -/
private def lowPreRatio (ξ : Space) : ℝ := (‖ξ‖ * (japaneseBracket ξ)⁻¹) ^ 2

private theorem lowPre_bracket_sq (ξ : Space) : japaneseBracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem lowPreRatio_eq (ξ : Space) :
    1 - lowPreRatio ξ = (japaneseBracket ξ ^ 2)⁻¹ := by
  have hj := (japaneseBracket_pos ξ).ne'
  have h := lowPre_bracket_sq ξ
  rw [lowPreRatio, mul_pow, inv_pow, eq_comm, inv_eq_iff_eq_inv, eq_comm]
  rw [show 1 - ‖ξ‖ ^ 2 * (japaneseBracket ξ ^ 2)⁻¹ = (japaneseBracket ξ ^ 2)⁻¹ by
    field_simp
    linarith only [h], inv_inv]

private theorem lowPreRatio_mem (ξ : Space) : lowPreRatio ξ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, sub_nonneg.1 ?_⟩
  rw [lowPreRatio_eq]
  positivity

private theorem lowPreRatio_mul (M : Space →L[ℝ] Space) (ξ : Space) :
    japaneseBracket ξ ^ 2 * (1 - lowPreRatio ξ + lowPreRatio ξ *
      ⟪‖ξ‖⁻¹ • ξ, M (‖ξ‖⁻¹ • ξ)⟫_ℝ) = 1 + ⟪ξ, M ξ⟫_ℝ := by
  have hj := (japaneseBracket_pos ξ).ne'
  rw [lowPreRatio_eq, mul_add, mul_inv_cancel₀ (pow_ne_zero 2 hj), map_smul, inner_smul_left,
    inner_smul_right]
  congr 1
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hn := norm_ne_zero_iff.2 hξ
    simp only [lowPreRatio, RCLike.conj_to_real]
    field_simp

private theorem lowPre_direction_le (ξ : Space) : ‖‖ξ‖⁻¹ • ξ‖ ≤ 1 := norm_direction_le_one ξ

/-- The two scale coordinates before the metric is inserted. -/
private def lowPreScales (H N : ℝ) (ξ : Space) : ℝ × ℝ :=
  twoScaleCoordinates (H * japaneseBracket ξ) N

private theorem lowPreScales_mem {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N) (ξ : Space) :
    lowPreScales H N ξ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hs {k : ℝ} (hk : 0 ≤ k) : k / (1 + k) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith only)⟩
  have hk := mul_nonneg hH (japaneseBracket_pos ξ).le
  exact ⟨hs hk, hs (div_nonneg hk hN.le)⟩

/-- The carrier point of a frequency in one metric. -/
private theorem lowPre_carrier_eq {B : Metric₃} {p : WeylPhaseAmbient} {y ξ : Space} {H N : ℝ}
    (hH : 0 ≤ H) (hN : 0 < N) (hB : 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ) :
    ((p, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates (H * √(1 + ⟪ξ, B (p, y) ξ⟫_ℝ)) N) :
        WeylTestAmbient) =
      lowPreMagnitude (p, y, ‖ξ‖⁻¹ • ξ, lowPreScales H N ξ,
        (1 - lowPreRatio ξ, lowPreRatio ξ * ⟪‖ξ‖⁻¹ • ξ, B (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ), (1, 1)) := by
  have hj := japaneseBracket_pos ξ
  have hm := lowPreRatio_mul (B (p, y)) ξ
  set b := 1 - lowPreRatio ξ + lowPreRatio ξ * ⟪‖ξ‖⁻¹ • ξ, B (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ
  have hb : 0 < b := by
    refine pos_of_mul_pos_right (a := japaneseBracket ξ ^ 2) ?_ (sq_nonneg _)
    rw [hm]
    linarith only [hB]
  have hlen : √(1 + ⟪ξ, B (p, y) ξ⟫_ℝ) = japaneseBracket ξ * √b := by
    rw [← hm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hj.le]
  have hr : lowPreLength (p, y, ‖ξ‖⁻¹ • ξ, lowPreScales H N ξ,
      (1 - lowPreRatio ξ, lowPreRatio ξ * ⟪‖ξ‖⁻¹ • ξ, B (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ), (1, 1)) = √b := by
    change √b * √(1 / 1) = √b
    rw [div_one, Real.sqrt_one, mul_one]
  have hk := mul_nonneg hH hj.le
  rw [lowPreMagnitude, hr, hlen]
  simp only [lowPreScales, twoScaleCoordinates]
  rw [compactScaleMul_div_one_add hk (Real.sqrt_pos.2 hb),
    compactScaleMul_div_one_add (div_nonneg hk hN.le) (Real.sqrt_pos.2 hb)]
  have h₁ : H * (japaneseBracket ξ * √b) = H * japaneseBracket ξ * √b := by ring
  have h₂ : H * japaneseBracket ξ * √b / N = H * japaneseBracket ξ / N * √b := by ring
  rw [h₁, h₂]

/-- The rescaled carrier point of a frequency in the comparison metric. -/
private theorem lowPreRescale_carrier_eq {B B' : Metric₃} {p : WeylPhaseAmbient} {y ξ : Space}
    {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N)
    (hB : 0 < ⟪‖ξ‖⁻¹ • ξ, B (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ)
    (hB' : 0 < ⟪‖ξ‖⁻¹ • ξ, B' (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ) (hB₀ : 0 ≤ ⟪ξ, B' (p, y) ξ⟫_ℝ) :
    lowPreRescale B B' (p, y, ‖ξ‖⁻¹ • ξ,
        twoScaleCoordinates (H * √(1 + ⟪ξ, B' (p, y) ξ⟫_ℝ)) N) =
      lowPreMagnitude (p, y, ‖ξ‖⁻¹ • ξ, lowPreScales H N ξ,
        (1 - lowPreRatio ξ, lowPreRatio ξ * ⟪‖ξ‖⁻¹ • ξ, B' (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ),
        (⟪‖ξ‖⁻¹ • ξ, B' (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ, ⟪‖ξ‖⁻¹ • ξ, B (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ)) := by
  have hc := lowPreRatio_mem ξ
  have hs := lowPreScales_mem hH hN ξ
  rw [lowPre_carrier_eq hH hN hB₀]
  set a := ⟪‖ξ‖⁻¹ • ξ, B' (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ
  set b := ⟪‖ξ‖⁻¹ • ξ, B (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ
  have hsum : 0 < 1 - lowPreRatio ξ + lowPreRatio ξ * a := by
    rcases eq_or_lt_of_le hc.1 with h | h
    · rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hc.2) (mul_pos h hB')
  have hr : 0 < √(1 - lowPreRatio ξ + lowPreRatio ξ * a) := Real.sqrt_pos.2 hsum
  have hf : 0 < √(b / a) := Real.sqrt_pos.2 (div_pos hB hB')
  simp only [lowPreRescale, lowPreMagnitude, lowPreLength, zero_add, Real.sqrt_one, one_mul,
    div_one, mul_one]
  rw [compactScaleMul_compactScaleMul hs.1 hr hf, compactScaleMul_compactScaleMul hs.2 hr hf]

end Symbol

section Tests

variable {B B' : Metric₃} {r : ℝ}

/-- The points of the carrier over unit directions. -/
private def lowPreUnit (r : ℝ) : Set WeylTestAmbient :=
  weylPhaseTorus ×ˢ (closedBall (0 : Space) r ×ˢ (sphere (0 : Space) 1 ×ˢ
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))

private theorem isCompact_lowPreUnit : IsCompact (lowPreUnit r) :=
  isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod
    (isCompact_Icc.prod isCompact_Icc)))

/-- Near the unit directions the rescaling of the magnitude slots is a smooth map. -/
theorem exists_lowPre_rescaled_test {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hB' : ContDiff ℝ ∞ B') (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hEll' : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' (p, y) v⟫_ℝ) (r : ℝ) :
    ∃ Ψ : WeylTestAmbient → WeylTestAmbient, ContDiff ℝ ∞ Ψ ∧
      ∀ x : WeylTestAmbient, x.1 ∈ weylPhaseTorus → x.2.1 ∈ closedBall (0 : Space) r →
        ‖x.2.2.1‖ = 1 → x.2.2.2 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
          Ψ =ᶠ[𝓝 x] lowPreRescale B B' := by
  let g (x : WeylTestAmbient) : LowPreMagnitudeAmbient := (x.1, x.2.1, x.2.2.1, x.2.2.2, (0, 1),
    (⟪x.2.2.1, B' (x.1, x.2.1) x.2.2.1⟫_ℝ, ⟪x.2.2.1, B (x.1, x.2.1) x.2.2.1⟫_ℝ))
  have hform {M : Metric₃} (hM : ContDiff ℝ ∞ M) :
      ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ ⟪x.2.2.1, M (x.1, x.2.1) x.2.2.1⟫_ℝ := by
    have hd : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.2.1 := by fun_prop
    have hp : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ (x.1, x.2.1) := by fun_prop
    exact hd.inner ℝ ((hM.comp hp).clm_apply hd)
  have hg : ContDiff ℝ ∞ g := by
    have h₁ := hform hB
    have h₂ := hform hB'
    fun_prop
  have hU : IsOpen (g ⁻¹' lowPreRegion) := isOpen_lowPreRegion.preimage hg.continuous
  have hsub : lowPreUnit r ⊆ g ⁻¹' lowPreRegion := by
    rintro x ⟨hp, -, hd, hu, hl⟩
    have hpos {M : Metric₃} (hM : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ) :
        0 < ⟪x.2.2.1, M (x.1, x.2.1) x.2.2.1⟫_ℝ := by
      have h := hM x.1 hp x.2.1 x.2.2.1
      rw [mem_sphere_zero_iff_norm.1 hd, one_pow, mul_one] at h
      exact hc.trans_le h
    have h₀ : (0 : ℝ) < 0 + 1 := by norm_num
    have hr : 0 < lowPreLength (g x) :=
      mul_pos (Real.sqrt_pos.2 h₀) (Real.sqrt_pos.2 (div_pos (hpos hEll) (hpos hEll')))
    exact ⟨⟨h₀, hpos hEll', hpos hEll⟩, compactScaleMul_pos_denominator hu hr,
      compactScaleMul_pos_denominator hl hr⟩
  obtain ⟨Ψ, hΨ, he⟩ := exists_lowPre_contDiff_eventuallyEq hU isCompact_lowPreUnit hsub
    (Ψ := lowPreRescale B B') fun x hx ↦
      (contDiffAt_lowPreMagnitude (x := g x) hx).comp x hg.contDiffAt
  exact ⟨Ψ, hΨ, fun x h₁ h₂ h₃ h₄ ↦ he x ⟨h₁, h₂, mem_sphere_zero_iff_norm.2 h₃, h₄⟩⟩

end Tests

section Slices

variable {A : Type*} {L : Filter A} {r : ℝ}

private theorem contDiff_lowPre_slice {B : Metric₃} (hB : ContDiff ℝ 8 B) (p : WeylPhaseAmbient) :
    ContDiff ℝ (8 : ℕ) fun x ↦ B (p, x) :=
  hB.comp (contDiff_const.prodMk contDiff_id)

/-- The slices of a metric over the torus have bounded jets on a ball. -/
private theorem lowPreJetClose_slice {B : Metric₃} (hB : ContDiff ℝ 8 B)
    {p : A → WeylPhaseAmbient} {y : A → Space} (hp : ∀ a, p a ∈ weylPhaseTorus)
    (hy : ∀ a, y a ∈ closedBall (0 : Space) r) :
    LowPreJetClose L 8 y (fun a x ↦ B (p a, x)) fun a x ↦ B (p a, x) := by
  refine .refl (fun a ↦ (contDiff_lowPre_slice hB (p a)).contDiffAt) fun k hk ↦ ?_
  have hBk : ContDiff ℝ k B := hB.of_le (by exact_mod_cast hk)
  refine (isBigO_of_le L fun a ↦ norm_iteratedFDeriv_spatial_restriction_le hBk).trans
    (isBigO_lowPre_of_isCompact (hBk.continuous_iteratedFDeriv le_rfl)
      (isCompact_weylPhaseTorus.prod (isCompact_closedBall (0 : Space) r))
      (c := fun a ↦ (p a, y a)) fun a ↦ ⟨hp a, hy a⟩)

/-- Metrics converging in the spatial jets have close slices. -/
private theorem lowPreJetClose_slice_of_tendsto {B : Metric₃} {B' : ℕ → Metric₃}
    (hB : ContDiff ℝ 8 B) (hB' : ∀ i, ContDiff ℝ 8 (B' i))
    (hjet : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) r,
      ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y - iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    {i : A → ℕ} (hi : Tendsto i L atTop) {p : A → WeylPhaseAmbient} {y : A → Space}
    (hp : ∀ a, p a ∈ weylPhaseTorus) (hy : ∀ a, y a ∈ closedBall (0 : Space) r) :
    LowPreJetClose L 8 y (fun a x ↦ B' (i a) (p a, x)) fun a x ↦ B (p a, x) := by
  have h := lowPreJetClose_slice (L := L) hB hp hy
  refine ⟨fun a ↦ (contDiff_lowPre_slice (hB' _) (p a)).contDiffAt, h.right, h.bounded,
    fun k hk ↦ IsLittleO.of_bound fun ε hε ↦ ?_⟩
  filter_upwards [hi.eventually (hjet k hk ε hε)] with a ha
  simpa only [norm_one, mul_one] using ha _ (hp a) _ (hy a)

end Slices

section Uniform

/-- Products with a function of bounded jets have bounded jets. -/
private theorem isBigO_lowPre_jet_smul {A E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Filter A} {h : A → E → ℝ} {χ : E → V} {e : A → E}
    {m j : ℕ} (hj : j ≤ m) (hs : ∀ a, ContDiff ℝ m (h a)) (hχ : ContDiff ℝ m χ)
    (hχb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k χ (e a)) =O[L] fun _ ↦ (1 : ℝ))
    (hb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (h a) (e a)) =O[L] fun _ ↦ (1 : ℝ)) :
    (fun a ↦ iteratedFDeriv ℝ j (fun z ↦ h a z • χ z) (e a)) =O[L] fun _ ↦ (1 : ℝ) := by
  refine (IsBigO.of_norm_le fun a ↦
    norm_iteratedFDeriv_smul_le (hs a) hχ (e a) (by exact_mod_cast hj)).trans ?_
  refine IsBigO.fun_sum fun i hi ↦ ?_
  have hi' : i ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
  simpa only [mul_one] using ((hb i hi').norm_left.const_mul_left (j.choose i : ℝ)).mul
    (hχb (j - i) ((Nat.sub_le _ _).trans hj)).norm_left

/-- The test along the positions at a fixed frequency. -/
private def lowPreProbe (B : Metric₃) (q : FastWeylTestAmbient → ℝ) (z : Circle)
    (p : WeylPhaseAmbient) (H N : ℝ) (ξ y : Space) : ℝ :=
  q (z, p, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates (H * √(1 + ⟪ξ, B (p, y) ξ⟫_ℝ)) N)

variable {B Bc : Metric₃} {B' : ℕ → Metric₃} {q : FastWeylTestAmbient → ℝ} {χ ρ : Space → ℝ}
  {r c : ℝ}

private theorem contDiff_lowPreProbe (hB : ContDiff ℝ 8 B)
    (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x)) {z : Circle} {p : WeylPhaseAmbient} {H N : ℝ}
    {ξ : Space} (hH : 0 ≤ H) (hN : 0 < N) (hEll : ∀ y, 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ) :
    ContDiff ℝ (8 : ℕ) (lowPreProbe B q z p H N ξ) := by
  let k (y : Space) := H * √(1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
  have hb : ContDiff ℝ (8 : ℕ) (fun y ↦ B (p, y) ξ) :=
    (contDiff_lowPre_slice hB p).clm_apply contDiff_const
  have hlen := (contDiff_const.add (contDiff_const.inner ℝ hb)).sqrt
    (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hEll y)).ne')
  have hk : ContDiff ℝ (8 : ℕ) k := contDiff_const.mul hlen
  have hk0 (y : Space) : 0 ≤ k y := mul_nonneg hH (Real.sqrt_nonneg _)
  have hl := hk.div_const N
  have hl0 (y : Space) : 0 ≤ k y / N := div_nonneg (hk0 y) hN.le
  have h₁ := hk.div (contDiff_const.add hk) (fun y ↦ (by linarith only [hk0 y] : 1 + k y ≠ 0))
  have h₂ := hl.div (contDiff_const.add hl) (fun y ↦ (by linarith only [hl0 y] : 1 + k y / N ≠ 0))
  exact ((hq z).of_le (by simp)).comp (contDiff_const.prodMk
    (contDiff_id.prodMk (contDiff_const.prodMk (h₁.prodMk h₂))))

private theorem lowPreSymbol_eq_smul (B : Metric₃) (χ ρ : Space → ℝ) (q : FastWeylTestAmbient → ℝ)
    (z : Circle) (p : WeylPhaseAmbient) (H N : ℝ) (ξ : Space) :
    lowPreSymbol B χ ρ q z p H N ξ =
      (ρ ξ ^ 2) • fun y ↦ lowPreProbe B q z p H N ξ y • (χ y : ℂ) := by
  funext y
  simp only [lowPreSymbol, lowPreProbe, Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- The symbols are as regular as the metric. -/
theorem contDiff_lowPreSymbol (hc : 0 < c) (hB : ContDiff ℝ 8 B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x)) (hχ : ContDiff ℝ ∞ χ) {z : Circle}
    {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus) {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N)
    (ξ : Space) : ContDiff ℝ (8 : ℕ) (lowPreSymbol B χ ρ q z p H N ξ) := by
  rw [lowPreSymbol_eq_smul]
  have h : ContDiff ℝ (8 : ℕ) fun x ↦ lowPreProbe B q z p H N ξ x • (χ x : ℂ) :=
    (contDiff_lowPreProbe hB hq hH hN fun y ↦
      (mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp y ξ)).smul
        ((Complex.ofRealCLM.contDiff.comp hχ).of_le (by simp))
  exact h.const_smul (ρ ξ ^ 2)

/-- The symbols are supported in the support of the cutoff. -/
theorem tsupport_lowPreSymbol_subset (B : Metric₃) (χ ρ : Space → ℝ) (q : FastWeylTestAmbient → ℝ)
    (z : Circle) (p : WeylPhaseAmbient) (H N : ℝ) (ξ : Space) :
    tsupport (lowPreSymbol B χ ρ q z p H N ξ) ⊆ tsupport χ := by
  refine closure_mono fun y hy hz ↦ hy ?_
  simp only [lowPreSymbol, hz, Complex.ofReal_zero, zero_mul, mul_zero]

private theorem iteratedFDeriv_lowPreSymbol_eq_zero (hχr : tsupport χ ⊆ closedBall (0 : Space) r)
    {z : Circle} {p : WeylPhaseAmbient} {H N : ℝ} {ξ y : Space} (hy : y ∉ closedBall (0 : Space) r)
    (j : ℕ) : iteratedFDeriv ℝ j (lowPreSymbol B χ ρ q z p H N ξ) y = 0 := by
  by_contra h
  exact hy (hχr (tsupport_lowPreSymbol_subset B χ ρ q z p H N ξ
    (support_iteratedFDeriv_subset (𝕜 := ℝ) j h)))

private theorem norm_lowPre_rho_le (hρ : ∀ ξ, |ρ ξ| ≤ 1) (ξ : Space) : ‖ρ ξ ^ 2‖ ≤ 1 := by
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hρ ξ)

private theorem iteratedFDeriv_lowPreSymbol (hc : 0 < c) (hB : ContDiff ℝ 8 B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x)) (hχ : ContDiff ℝ ∞ χ) {z : Circle}
    {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus) {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N)
    {j : ℕ} (hj : j ≤ 8) (ξ y : Space) :
    iteratedFDeriv ℝ j (lowPreSymbol B χ ρ q z p H N ξ) y =
      ρ ξ ^ 2 • iteratedFDeriv ℝ j (fun x ↦ lowPreProbe B q z p H N ξ x • (χ x : ℂ)) y := by
  rw [lowPreSymbol_eq_smul]
  have h : ContDiff ℝ (8 : ℕ) fun x ↦ lowPreProbe B q z p H N ξ x • (χ x : ℂ) :=
    (contDiff_lowPreProbe hB hq hH hN fun y ↦
      (mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp y ξ)).smul
        ((Complex.ofRealCLM.contDiff.comp hχ).of_le (by simp))
  exact iteratedFDeriv_const_smul_apply (h.of_le (by exact_mod_cast hj)).contDiffAt

/-- Bounds of a metric on the compact part of the carrier. -/
private theorem exists_lowPre_metric_bound (hB : Continuous B) (r : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) r, ‖B (p, y)‖ ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_weylPhaseTorus.prod
    (isCompact_closedBall (0 : Space) r)).exists_bound_of_continuousOn hB.continuousOn
  exact ⟨max 1 D, le_max_left _ _, fun p hp y hy ↦ (hD (p, y) ⟨hp, hy⟩).trans (le_max_right _ _)⟩

/-- The jets of the symbols are bounded uniformly in the frequency, the scales and the angles. -/
theorem exists_lowPreSymbol_bound (hc : 0 < c) (hB : ContDiff ℝ 8 B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x))
    (hjet : ∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    (hχ : ContDiff ℝ ∞ χ) (hχr : tsupport χ ⊆ closedBall (0 : Space) r) (hρ : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : Circle), ∀ p ∈ weylPhaseTorus, ∀ H ≥ 0, ∀ N > 0, ∀ ξ : Space,
      ∀ j ≤ 8, ∀ y, ‖iteratedFDeriv ℝ j (lowPreSymbol B χ ρ q z p H N ξ) y‖ ≤ D := by
  suffices h : ∀ j ∈ Finset.range 9, ∀ᶠ k : ℕ in atTop, ∀ (z : Circle), ∀ p ∈ weylPhaseTorus,
      ∀ H ≥ 0, ∀ N > 0, ∀ ξ y : Space,
        ‖iteratedFDeriv ℝ j (lowPreSymbol B χ ρ q z p H N ξ) y‖ ≤ k by
    obtain ⟨k, hk⟩ := ((Finset.range 9).eventually_all.2 h).exists
    exact ⟨k, k.cast_nonneg, fun z p hp H hH N hN ξ j hj y ↦
      hk j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) z p hp H hH N hN ξ y⟩
  intro j hj'
  have hj : j ≤ 8 := Nat.le_of_lt_succ (Finset.mem_range.1 hj')
  by_contra hcon
  have hcon' := Filter.not_eventually.1 hcon
  push Not at hcon'
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon'
  choose z p hp H hH N hN ξ y hbig using hbad
  have hy (n : ℕ) : y n ∈ closedBall (0 : Space) r := by
    by_contra h
    have hb := hbig n
    rw [iteratedFDeriv_lowPreSymbol_eq_zero hχr h, norm_zero] at hb
    exact absurd hb (Nat.cast_nonneg _).not_gt
  obtain ⟨D, hD₁, hD⟩ := exists_lowPre_metric_bound hB.continuous r
  have hform (n : ℕ) (x : Space) : 0 ≤ ⟪ξ n, B (p n, x) (ξ n)⟫_ℝ :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hEll _ (hp n) x _)
  have hcoef (n : ℕ) : ‖lowPreRatio (ξ n) • lowPreEval (‖ξ n‖⁻¹ • ξ n)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (lowPreRatio_mem _).1]
    exact (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) (lowPreRatio_mem _).2).trans
      (norm_lowPreEval_le (lowPre_direction_le _))
  have hβ := (lowPreJetClose_slice (L := (atTop : Filter ℕ)) hB hp hy).clm_comp hcoef
  have hnonneg (n : ℕ) (x : Space) : 0 ≤ ⟪‖ξ n‖⁻¹ • ξ n, B (p n, x) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hEll _ (hp n) x _)
  have hlow (n : ℕ) : min 1 c ≤ 1 - lowPreRatio (ξ n) + lowPreRatio (ξ n) *
      ⟪‖ξ n‖⁻¹ • ξ n, B (p n, y n) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ := by
    have hr := lowPreRatio_mem (ξ n)
    rcases eq_or_ne (ξ n) 0 with h0 | h0
    · have hz : lowPreRatio (ξ n) = 0 := by simp [lowPreRatio, h0]
      rw [hz, zero_mul, sub_zero, add_zero]
      exact min_le_left _ _
    · have hell := hEll _ (hp n) (y n) (‖ξ n‖⁻¹ • ξ n)
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_pow,
        mul_one] at hell
      nlinarith only [mul_le_mul_of_nonneg_left ((min_le_right 1 c).trans hell) hr.1,
        mul_le_mul_of_nonneg_left (min_le_left 1 c) (sub_nonneg.2 hr.2)]
  have hprobe (k : ℕ) (hk : k ≤ 8) : (fun n ↦ iteratedFDeriv ℝ k
      (lowPreProbe B q (z n) (p n) (H n) (N n) (ξ n)) (y n)) =O[atTop] fun _ ↦ (1 : ℝ) := by
    refine (isBigO_lowPre_one_metric (L := (atTop : Filter ℕ)) (q := q) (s := z) hk
      (fun s ↦ (hq s).of_le (by simp)) hjet (lt_min one_pos hc) (min_le_left 1 c)
      hD₁ hp (fun n ↦ lowPre_direction_le (ξ n)) hy
      (fun n ↦ (lowPreScales_mem (hH n) (hN n) (ξ n)).1)
      (fun n ↦ (lowPreScales_mem (hH n) (hN n) (ξ n)).2) (fun n ↦ lowPreRatio_mem (ξ n))
      (β := fun n x ↦ ⟪‖ξ n‖⁻¹ • ξ n, B (p n, x) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ) hβ
      (fun n ↦ ⟨mul_nonneg (lowPreRatio_mem _).1 (hnonneg n _),
        (mul_le_of_le_one_left (hnonneg n _) (lowPreRatio_mem _).2).trans
          ((abs_lowPre_form_le (lowPre_direction_le _) _).trans (hD _ (hp n) _ (hy n)))⟩)
      hlow).congr_left fun n ↦ ?_
    refine congrArg (fun f ↦ iteratedFDeriv ℝ k f (y n)) (funext fun x ↦ ?_)
    exact congrArg (fun w ↦ q (z n, w)) (lowPre_carrier_eq (hH n) (hN n) (hform n x)).symm
  have hχc : ContDiff ℝ (8 : ℕ) fun x ↦ (χ x : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp hχ).of_le (by simp)
  have hprod := isBigO_lowPre_jet_smul (L := (atTop : Filter ℕ)) (e := y) hj
    (fun n ↦ contDiff_lowPreProbe hB hq (hH n) (hN n) (hform n)) hχc
    (lowPreJetClose_fixed (L := (atTop : Filter ℕ)) hχc (isCompact_closedBall _ _) hy).bounded hprobe
  obtain ⟨C, hC⟩ := hprod.bound
  obtain ⟨n, hn, hnC⟩ := (hC.and (eventually_ge_atTop ⌈C⌉₊)).exists
  have hb := hbig n
  rw [iteratedFDeriv_lowPreSymbol hc hB hEll hq hχ (hp n) (hH n) (hN n) hj, norm_smul] at hb
  rw [norm_one, mul_one] at hn
  have h₁ : (C : ℝ) ≤ φ n := (Nat.le_ceil C).trans (by exact_mod_cast hnC.trans hφ.le_apply)
  exact absurd (hb.trans_le ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_lowPre_rho_le hρ _)).trans (hn.trans h₁))) (lt_irrefl _)

/-- Lemma 8.11: at high frequency the symbol in the metric of finite regularity and the symbol in
the comparison metric with the rescaled test are uniformly close, in every spatial jet used by the
Weyl estimates. -/
theorem eventually_lowPreSymbol_sub_le (hc : 0 < c) (hB : ContDiff ℝ 8 B) (hBc : ContDiff ℝ 8 Bc)
    (hB' : ∀ i, ContDiff ℝ 8 (B' i))
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hEllc : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bc (p, y) v⟫_ℝ)
    (hEll' : ∀ i, ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' i (p, y) v⟫_ℝ)
    (hclose : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus,
      ∀ y ∈ closedBall (0 : Space) r, ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    {Ψ : ℕ → WeylTestAmbient → WeylTestAmbient} (hΨ : ∀ i, ContDiff ℝ ∞ (Ψ i))
    (hΨe : ∀ i, ∀ x : WeylTestAmbient, x.1 ∈ weylPhaseTorus → x.2.1 ∈ closedBall (0 : Space) r →
      ‖x.2.2.1‖ = 1 → x.2.2.2 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
        Ψ i =ᶠ[𝓝 x] lowPreRescale (B' i) Bc)
    (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x))
    (hjet : ∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    (hχ : ContDiff ℝ ∞ χ) (hχr : tsupport χ ⊆ closedBall (0 : Space) r) (hρ : ∀ ξ, |ρ ξ| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ j ≤ 8, ∀ i ≥ k, ∀ (z : Circle), ∀ p ∈ weylPhaseTorus, ∀ H ≥ 0, ∀ N > 0,
      ∀ ξ : Space, (k : ℝ) ≤ ‖ξ‖ → ∀ y,
        ‖iteratedFDeriv ℝ j (lowPreSymbol B χ ρ q z p H N ξ) y -
          iteratedFDeriv ℝ j (lowPreSymbol Bc χ ρ (fun w ↦ q (w.1, Ψ i w.2)) z p H N ξ) y‖ ≤ ε := by
  suffices h : ∀ j ∈ Finset.range 9, ∀ᶠ k : ℕ in atTop, ∀ i ≥ k, ∀ (z : Circle),
      ∀ p ∈ weylPhaseTorus, ∀ H ≥ 0, ∀ N > 0, ∀ ξ : Space, (k : ℝ) ≤ ‖ξ‖ → ∀ y,
        ‖iteratedFDeriv ℝ j (lowPreSymbol B χ ρ q z p H N ξ) y -
          iteratedFDeriv ℝ j (lowPreSymbol Bc χ ρ (fun w ↦ q (w.1, Ψ i w.2)) z p H N ξ) y‖ ≤ ε by
    filter_upwards [(Finset.range 9).eventually_all.2 h] with k hk j hj
    exact hk j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  intro j hj'
  have hj : j ≤ 8 := Nat.le_of_lt_succ (Finset.mem_range.1 hj')
  by_contra hcon
  have hcon' := (Filter.not_eventually.1 hcon).and_eventually
    ((eventually_ge_atTop 1).and (eventually_atTop.2 ((eventually_atTop.1
      (hclose 0 (Nat.zero_le _) 1 one_pos)).imp fun i₁ h i hi k hk ↦ h k (hi.trans hk))))
  push Not at hcon'
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon'
  have hbad₁ := fun n ↦ (hbad n).1
  choose i hi z p hp H hH N hN ξ hξ y hbig using hbad₁
  have hq' (i : ℕ) (z : Circle) : ContDiff ℝ ∞ fun x ↦ q (z, Ψ i x) := (hq z).comp (hΨ i)
  have hy (n : ℕ) : y n ∈ closedBall (0 : Space) r := by
    by_contra h
    have hb := hbig n
    rw [iteratedFDeriv_lowPreSymbol_eq_zero hχr h, iteratedFDeriv_lowPreSymbol_eq_zero hχr h,
      sub_zero, norm_zero] at hb
    exact absurd hb hε.not_gt
  have hφt : Tendsto (fun n ↦ (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hit : Tendsto i atTop atTop := tendsto_atTop_mono hi hφ.tendsto_atTop
  have hξt : Tendsto (fun n ↦ ‖ξ n‖) atTop atTop := tendsto_atTop_mono hξ hφt
  have hξ₀ (n : ℕ) : ξ n ≠ 0 := by
    have h : (1 : ℝ) ≤ ‖ξ n‖ := (by exact_mod_cast (hbad n).2.1 : (1 : ℝ) ≤ φ n).trans (hξ n)
    exact norm_pos_iff.1 (one_pos.trans_le h)
  have hdir (n : ℕ) : ‖‖ξ n‖⁻¹ • ξ n‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hξ₀ n))]
  have hratio : Tendsto (fun n ↦ lowPreRatio (ξ n)) atTop (𝓝 1) := by
    have h : Tendsto (fun n ↦ (japaneseBracket (ξ n) ^ 2)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ ?_) hξt)
      rw [lowPre_bracket_sq]
      nlinarith only [sq_nonneg (‖ξ n‖ - 1)]
    have h' := h.const_sub 1
    rw [sub_zero] at h'
    exact h'.congr fun n ↦ by rw [← lowPreRatio_eq, sub_sub_cancel]
  obtain ⟨D, hD₁, hD⟩ := exists_lowPre_metric_bound hB.continuous r
  obtain ⟨Dc, hDc₁, hDc⟩ := exists_lowPre_metric_bound hBc.continuous r
  have hD' (n : ℕ) : ‖B' (i n) (p n, y n)‖ ≤ D + 1 := by
    have h := (hbad n).2.2 (i n) (hi n) (p n) (hp n) (y n) (hy n)
    have h₀ : ‖B' (i n) (p n, y n) - B (p n, y n)‖ ≤ 1 := by
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
        LinearIsometryEquiv.norm_map] at h
      exact h
    have h₁ := norm_le_norm_sub_add (B' (i n) (p n, y n)) (B (p n, y n))
    linarith only [h₀, h₁, hD _ (hp n) _ (hy n)]
  let hi₀ := max (D + 1) Dc
  have hmem {M : Metric₃} (hM : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ)
      {n : ℕ} (hMb : ‖M (p n, y n)‖ ≤ hi₀) :
      ⟪‖ξ n‖⁻¹ • ξ n, M (p n, y n) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ ∈ Icc (min 1 c) hi₀ := by
    have h := hM _ (hp n) (y n) (‖ξ n‖⁻¹ • ξ n)
    rw [hdir n, one_pow, mul_one] at h
    exact ⟨(min_le_right _ _).trans h, (abs_lowPre_form_le (hdir n).le _).trans hMb⟩
  have hpos {M : Metric₃} (hM : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ)
      (n : ℕ) (x : Space) : 0 < ⟪‖ξ n‖⁻¹ • ξ n, M (p n, x) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ := by
    have h := hM _ (hp n) x (‖ξ n‖⁻¹ • ξ n)
    rw [hdir n, one_pow, mul_one] at h
    exact hc.trans_le h
  have hform {M : Metric₃} (hM : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ)
      (n : ℕ) (x : Space) : 0 ≤ ⟪ξ n, M (p n, x) (ξ n)⟫_ℝ :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hM _ (hp n) x _)
  have heval (n : ℕ) : ‖lowPreEval (‖ξ n‖⁻¹ • ξ n)‖ ≤ 1 := norm_lowPreEval_le (hdir n).le
  have hα := (lowPreJetClose_slice (L := (atTop : Filter ℕ)) hBc hp hy).clm_comp heval
  have hβ := (lowPreJetClose_slice_of_tendsto (L := (atTop : Filter ℕ)) hB hB' hclose hit
    hp hy).clm_comp heval
  have hprobe (k : ℕ) (hk : k ≤ 8) : (fun n ↦
      iteratedFDeriv ℝ k (lowPreProbe B q (z n) (p n) (H n) (N n) (ξ n)) (y n) -
        iteratedFDeriv ℝ k (lowPreProbe Bc (fun w ↦ q (w.1, Ψ (i n) w.2)) (z n) (p n) (H n) (N n)
          (ξ n)) (y n)) =o[atTop] fun _ ↦ (1 : ℝ) := by
    refine (isLittleO_lowPre_two_metrics (L := (atTop : Filter ℕ)) (q := q) (s := z) hk
      (fun s ↦ (hq s).of_le (by simp)) hjet (lt_min one_pos hc) (min_le_left 1 c)
      (hDc₁.trans (le_max_right (D + 1) Dc)) hp (fun n ↦ (hdir n).le) hy
      (fun n ↦ (lowPreScales_mem (hH n) (hN n) (ξ n)).1)
      (fun n ↦ (lowPreScales_mem (hH n) (hN n) (ξ n)).2) (fun n ↦ lowPreRatio_mem (ξ n)) hratio
      (α := fun n x ↦ ⟪‖ξ n‖⁻¹ • ξ n, Bc (p n, x) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ)
      (β := fun n x ↦ ⟪‖ξ n‖⁻¹ • ξ n, B (p n, x) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ)
      (β' := fun n x ↦ ⟪‖ξ n‖⁻¹ • ξ n, B' (i n) (p n, x) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ) hα hβ
      (fun n ↦ hmem hEllc ((hDc _ (hp n) _ (hy n)).trans (le_max_right _ _)))
      (fun n ↦ hmem hEll ((hD _ (hp n) _ (hy n)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))))
      (fun n ↦ hmem (hEll' (i n)) ((hD' n).trans (le_max_left _ _)))).congr_left fun n ↦ ?_
    congr 1
    · refine congrArg (fun f ↦ iteratedFDeriv ℝ k f (y n)) (funext fun x ↦ ?_)
      exact congrArg (fun w ↦ q (z n, w)) (lowPre_carrier_eq (hH n) (hN n) (hform hEll n x)).symm
    · refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ k)
      let g (x : Space) : WeylTestAmbient := (p n, x, ‖ξ n‖⁻¹ • ξ n,
        twoScaleCoordinates (H n * √(1 + ⟪ξ n, Bc (p n, x) (ξ n)⟫_ℝ)) (N n))
      have hg : Continuous g := by
        have hs : Continuous fun x ↦ H n * √(1 + ⟪ξ n, Bc (p n, x) (ξ n)⟫_ℝ) :=
          continuous_const.mul (continuous_const.add (continuous_const.inner
            ((contDiff_lowPre_slice hBc (p n)).continuous.clm_apply continuous_const))).sqrt
        have hs₀ (x : Space) : 0 ≤ H n * √(1 + ⟪ξ n, Bc (p n, x) (ξ n)⟫_ℝ) :=
          mul_nonneg (hH n) (Real.sqrt_nonneg _)
        refine continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk
          ((hs.div (continuous_const.add hs) fun x ↦ ?_).prodMk
            ((hs.div_const _).div (continuous_const.add (hs.div_const _)) fun x ↦ ?_))))
        · exact (add_pos_of_pos_of_nonneg one_pos (hs₀ x)).ne'
        · exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg (hs₀ x) (hN n).le)).ne'
      have hscale (k : ℝ) (hk : 0 ≤ k) : k / (1 + k) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by linarith only)⟩
      have hk₀ : 0 ≤ H n * √(1 + ⟪ξ n, Bc (p n, y n) (ξ n)⟫_ℝ) :=
        mul_nonneg (hH n) (Real.sqrt_nonneg _)
      filter_upwards [hg.continuousAt.eventually (hΨe (i n) (g (y n)) (hp n) (hy n) (hdir n)
        ⟨hscale _ hk₀, hscale _ (div_nonneg hk₀ (hN n).le)⟩)] with x hx
      exact congrArg (fun w ↦ q (z n, w)) ((hx.trans (lowPreRescale_carrier_eq (hH n) (hN n)
        (hpos (hEll' (i n)) n x) (hpos hEllc n x) (hform hEllc n x))).symm)
  have hχc : ContDiff ℝ (8 : ℕ) fun x ↦ (χ x : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp hχ).of_le (by simp)
  have hprod := isLittleO_lowPre_jet_smul (L := (atTop : Filter ℕ)) (e := y) hj
    (fun n ↦ contDiff_lowPreProbe hB hq (hH n) (hN n) (hform hEll n))
    (fun n ↦ contDiff_lowPreProbe hBc (q := fun w ↦ q (w.1, Ψ (i n) w.2)) (hq' (i n)) (hH n) (hN n)
      (hform hEllc n)) hχc
    (lowPreJetClose_fixed (L := (atTop : Filter ℕ)) hχc (isCompact_closedBall _ _) hy).bounded hprobe
  obtain ⟨n, hn⟩ := (hprod.bound hε).exists
  have hb := hbig n
  rw [iteratedFDeriv_lowPreSymbol hc hB hEll hq hχ (hp n) (hH n) (hN n) hj,
    iteratedFDeriv_lowPreSymbol (q := fun w ↦ q (w.1, Ψ (i n) w.2)) hc hBc hEllc (hq' (i n)) hχ
      (hp n) (hH n) (hN n) hj, ← smul_sub, norm_smul] at hb
  rw [norm_one, mul_one] at hn
  exact absurd (hb.trans_le ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_lowPre_rho_le hρ _)).trans hn)) (lt_irrefl _)

end Uniform

end NLW
