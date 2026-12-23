module

public import NLW.Acoustic.VanishCloseAssembleFaceDomination
public import NLW.Acoustic.VanishCloseMeasureTransportSigned
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limits of the basic pair along a sequence with a metric root

Lemma 8.10. For a sequence with a metric root the pairings of a test on the basic pair converge to
the integrals over the finite face against the measures of the pair with the root, with the weight
`ρ ^ (-2)` for the position and `ρ ^ (-1)` for the current, `ρ` the ratio of the limiting metric.
After the finite scale the smooth metric tends to the limiting one.

* `measureTransportIntegral_weight`: integrals against a measure with a density.
* `MeasureTransportRootData.tendsto_basic`: the limits.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A sequence converges if it is, for every accuracy, close to a convergent one with a close limit. -/
theorem tendsto_of_forall_measureTransport_approx {x : ℕ → ℝ} {ℓ : ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ (y : ℕ → ℝ) (ℓ' : ℝ), Tendsto y atTop (𝓝 ℓ') ∧ |ℓ' - ℓ| ≤ ε ∧
      ∀ᶠ n in atTop, |x n - y n| ≤ ε) : Tendsto x atTop (𝓝 ℓ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨y, ℓ', hy, hℓ, hxy⟩ := h (ε / 4) (by positivity)
  filter_upwards [hxy, Metric.tendsto_nhds.mp hy (ε / 4) (by positivity)] with n h₁ h₂
  rw [Real.dist_eq] at h₂ ⊢
  have h₃ := abs_sub_le (x n) (y n) ℓ
  have h₄ := abs_sub_le (y n) ℓ' ℓ
  linarith only [h₁, h₂, h₃, h₄, hℓ, hε]

section Weights

variable {outer : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- Integrals over the finite face against a measure with a continuous density. -/
theorem measureTransportIntegral_weight (μ : Measure (Carrier outer)) (w : C(Carrier outer, ℝ))
    (hw : ∀ x, 0 ≤ w x) (F : PS × Space → ℝ) :
    measureTransportIntegral B 0 F (assembleFaceWeighted μ w) =
      ∫ x in graphJoinFiniteLogFace outer, w x * F (measureTransportPoint B x.val) ∂μ := by
  have hm : Measurable fun x : Carrier outer ↦ (w x).toNNReal := w.continuous.measurable.real_toNNReal
  have hd : (assembleFaceWeighted μ w).restrict (graphJoinFiniteLogFace outer) =
      (μ.restrict (graphJoinFiniteLogFace outer)).withDensity fun x ↦ ((w x).toNNReal : ℝ≥0∞) :=
    restrict_withDensity measurableSet_graphJoinFiniteLogFace _
  unfold measureTransportIntegral
  rw [hd, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change (w x).toNNReal • measureTransportDensity B 0 F x.val = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hw x), smul_eq_mul, measureTransportDensity, pow_zero, div_one]

variable {κ r x₀ M : ℝ} {b b' : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- The ratio of the limiting metric on the carrier is bounded below. -/
theorem le_ratio_carrier (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hb : FixedRowsLimit κ r b) (x : Carrier outer) :
    κ ≤ √(vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1) := by
  have hx : x.val.1 ∈ weylPhaseTorus ∧ x.val.2.1 ∈ closedBall (0 : Space) (outer + 1) ∧
    x.val.2.2.1 ∈ closedBall (0 : Space) 1 ∧ x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 ∧
      x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 := x.property
  have hd : ‖x.val.2.2.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx.2.2.1)
  have h := hb.lower _ hx.1 x.val.2.1 x.val.2.2.1
  refine Real.le_sqrt_of_sq_le ?_
  unfold vanishCloseQuad
  have h₁ : κ ^ 2 ≤ κ := by nlinarith only [hκ, hκ₁]
  have h₂ := mul_nonneg (sub_nonneg.mpr hκ₁) (sub_nonneg.mpr hd)
  linarith only [h, h₁, h₂]

/-- At a unit direction of the carrier, the powers of the ratios of two close metrics are close. -/
theorem abs_twist_point_sub_le (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hb : FixedRowsLimit κ r b)
    (hb' : ∀ p ∈ weylPhaseTorus, ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b' (p, y) v, v⟫_ℝ)
    (hbb : ∀ p ∈ weylPhaseTorus, ∀ y, ‖b' (p, y) - b (p, y)‖ ≤ x₀) (hx₀ : 0 ≤ x₀) {F : PS × Space → ℝ}
    (hF₀ : ∀ x : PS × Space, x.1.2.2 = 0 → F x = 0) (hM : ∀ x, |F x| ≤ M) {m : ℕ} (hm : m ≤ 2)
    (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) :
    |measureTransportTwist κ b' m F (measureTransportPoint B x.val) -
      (√(vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1))⁻¹ ^ m * F (measureTransportPoint B x.val)| ≤
        20 / κ ^ 4 * x₀ * M := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmem : x.val.1 ∈ weylPhaseTorus ∧ x.val.2.1 ∈ closedBall (0 : Space) (outer + 1) ∧
    x.val.2.2.1 ∈ closedBall (0 : Space) 1 ∧ x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 ∧
      x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 := x.property
  let s := graphJoinCompactMagnitude x.val / √(vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1)
  have hs : 0 ≤ s := div_nonneg (div_nonneg hmem.2.2.2.1.1 (sub_nonneg.mpr hmem.2.2.2.1.2)) (Real.sqrt_nonneg _)
  have hz : measureTransportCovector B x.val = s • x.val.2.2.1 := rfl
  rcases hs.eq_or_lt with h₀ | h₀
  · have h : F (measureTransportPoint B x.val) = 0 := hF₀ _ (by
      change measureTransportCovector B x.val = 0
      rw [hz, ← h₀, zero_smul])
    unfold measureTransportTwist
    rw [h, mul_zero, mul_zero, sub_zero, abs_zero]
    positivity
  let ρ := √(vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1)
  let ρ' := fixedRowsRatio κ b' x.val
  have hR : measureTransportRatio κ b' (measureTransportPoint B x.val) = ρ' := by
    change fixedRowsRoot κ (fun y ↦ b' (x.val.1, y)) (‖measureTransportCovector B x.val‖⁻¹ •
      measureTransportCovector B x.val) x.val.2.1 = _
    rw [hz, norm_smul, hx, mul_one, Real.norm_of_nonneg hs, smul_smul, inv_mul_cancel₀ h₀.ne', one_smul]
    rfl
  have hρ : κ ≤ ρ := le_ratio_carrier hκ hκ₁ hb x
  have hρ₀ : 0 < ρ := hκ.trans_le hρ
  have hρ' : κ / 4 ≤ ρ' := by
    refine Real.le_sqrt_of_sq_le ((?_ : (κ / 4) ^ 2 ≤ κ / 4).trans (le_fixedRowsFloor hκ _))
    nlinarith only [hκ, hκ₁]
  have hρ'₀ : 0 < ρ' := (by positivity : 0 < κ / 4).trans_le hρ'
  have h₁ := abs_fixedRows_div_ratio_sub_one_le (b := b) (b' := b') hκ hκ₁ hx.le
    (hb.lower _ hmem.1 _ _) (hb' _ hmem.1 _ _) (hbb _ hmem.1 _) (s := ρ) (e := 0) (by
      rw [sub_self, abs_zero])
  rw [zero_add] at h₁
  have i₁ : ρ⁻¹ ≤ 1 / κ := by rw [one_div]; exact inv_anti₀ hκ hρ
  have i₂ : ρ'⁻¹ ≤ 4 / κ := by
    refine (inv_anti₀ (by positivity) hρ').trans_eq ?_
    rw [inv_div]
  have hd : |ρ'⁻¹ - ρ⁻¹| ≤ 4 / κ ^ 3 * x₀ := by
    have e : ρ'⁻¹ - ρ⁻¹ = ρ⁻¹ * (ρ / ρ' - 1) := by field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hρ₀)]
    refine (mul_le_mul i₁ h₁ (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hpow : |ρ'⁻¹ ^ m - ρ⁻¹ ^ m| ≤ 20 / κ ^ 4 * x₀ := by
    have hκ₃ : 4 / κ ^ 3 * x₀ ≤ 20 / κ ^ 4 * x₀ := by
      refine mul_le_mul_of_nonneg_right ?_ hx₀
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_left hκ₁ (pow_pos hκ 3).le
      have h' : 0 < κ ^ 3 := pow_pos hκ 3
      nlinarith only [h, h']
    interval_cases m
    · simp only [pow_zero, sub_self, abs_zero]
      positivity
    · simp only [pow_one]
      exact hd.trans hκ₃
    · have e : ρ'⁻¹ ^ 2 - ρ⁻¹ ^ 2 = (ρ'⁻¹ - ρ⁻¹) * (ρ'⁻¹ + ρ⁻¹) := by ring
      have hsum : 0 < ρ'⁻¹ + ρ⁻¹ := add_pos (inv_pos.mpr hρ'₀) (inv_pos.mpr hρ₀)
      rw [e, abs_mul, abs_of_pos hsum]
      refine (mul_le_mul hd (add_le_add i₂ i₁) hsum.le (by positivity)).trans_eq ?_
      field_simp
      ring
  have e : measureTransportTwist κ b' m F (measureTransportPoint B x.val) -
      ρ⁻¹ ^ m * F (measureTransportPoint B x.val) = (ρ'⁻¹ ^ m - ρ⁻¹ ^ m) * F (measureTransportPoint B x.val) := by
    unfold measureTransportTwist
    rw [hR]
    ring
  change |_ - ρ⁻¹ ^ m * _| ≤ _
  rw [e, abs_mul]
  exact mul_le_mul hpow (hM _) (abs_nonneg _) (by positivity)

end Weights

namespace MeasureTransportRootData

variable {outer κ β₀ r δ β K₀ K : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {h : ℕ → ℝ}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
  {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} {v : ℕ → CT → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
  (A : MeasureTransportRootData outer κ β₀ r δ B b h phase S D g v K₀ K μ)

include A

/-- Lemma 8.10: the limits of the pairings of a test on the basic pair, from the measures of the
pair with the metric root. Here `ρ` is the ratio of the limiting metric, and `p`, `m` are the sign
measures. -/
theorem tendsto_basic (ho : 0 < outer) (hβ : 0 < β) {F : PS × Space → ℝ} (hF : AssembleTest F)
    (hFr : tsupport F ⊆ measureTransportRegion ho β) (w : ℕ → C(Carrier outer, ℝ))
    (hw : ∀ m x, w m x = (√(vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1))⁻¹ ^ m)
    {p m : Measure (Carrier outer)} (hp : IsFiniteMeasure p) (hm : IsFiniteMeasure m)
    (hpd : ∀ᵐ x ∂p, ‖x.val.2.2.1‖ = 1) (hmd : ∀ᵐ x ∂m, ‖x.val.2.2.1‖ = 1)
    (hs : p + (1 / 2 : ℝ≥0) • (μ 0 + μ 1) = m + (1 / 2 : ℝ≥0) • μ 3) :
    Tendsto (fun n ↦ ∫ t, (measureTransportForm F (carrierScale (h n) δ) (phase n) (rowsBracketField (v n))
      (rowsBracketField (v n)) t).re) atTop
        (𝓝 (measureTransportIntegral B 0 F (assembleFaceWeighted (μ 0) (w 2)))) ∧
    ∃ η > (0 : ℝ), 4 * η ≤ β ∧ Tendsto (fun n ↦ ∫ t, (measureTransportForm F (carrierScale (h n) δ) (phase n)
      (rowsBracketField (v n)) (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) t).im) atTop
        (𝓝 (-(measureTransportIntegral B 0 F (assembleFaceWeighted p (w 1)) -
          measureTransportIntegral B 0 F (assembleFaceWeighted m (w 1))))) := by
  have hB := A.frame
  have hκ := hB.pos
  have hκ₁ := hB.le_one
  have hS := A.slow ho
  have hFs := hF.toAssembleSmooth
  obtain ⟨M, hM⟩ := hF.compact.exists_bound_of_continuous hF.smooth.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hw₀ (m : ℕ) (x : Carrier outer) : 0 ≤ w m x := by
    rw [hw]
    positivity
  have hF₀ (x : PS × Space) (hx : x.1.2.2 = 0) : F x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have h₁ := (hFr h).1
    rw [hx, norm_zero] at h₁
    exact h₁.not_gt hβ
  have hFβ (x : PS × Space) (hx : ‖x.1.2.2‖ ≤ β) : F x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hFr h).1.not_ge hx
  -- the integrals of the divided tests are close to those with the limiting weight
  have hclose {x₀ : ℝ} (hx₀ : 0 < x₀) {b' : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hbs : ContDiff ℝ ∞ b')
      (hb' : ∀ p ∈ weylPhaseTorus, ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b' (p, y) v, v⟫_ℝ)
      (hbb : ∀ p ∈ weylPhaseTorus, ∀ y, ‖b' (p, y) - b (p, y)‖ ≤ x₀) {j : ℕ} (hj : j ≤ 2)
      {ν : Measure (Carrier outer)} (hν : IsFiniteMeasure ν) (hνd : ∀ᵐ x ∂ν, ‖x.val.2.2.1‖ = 1) :
      |measureTransportIntegral B 0 (measureTransportTwist κ b' j F) ν -
        measureTransportIntegral B 0 F (assembleFaceWeighted ν (w j))| ≤ 20 / κ ^ 4 * x₀ * M * ν.real univ := by
    have hT := hF.twist hκ hbs j
    obtain ⟨M', hM'⟩ := hT.compact.exists_bound_of_continuous hT.smooth.continuous
    have i₁ := integrable_measureTransport_face hB.smooth.continuous hβ 0 (ν := ν) hT.smooth.continuous
      (fun x hx ↦ by rw [measureTransportTwist, hFβ x hx, mul_zero]) hM'
    have hmF : Measurable fun x : Carrier outer ↦ F (measureTransportPoint B x.val) :=
      (hF.smooth.continuous.measurable.comp (measurable_measureTransportPoint hB.smooth.continuous)).comp
        measurable_subtypeVal
    obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn (w j).continuous.continuousOn
    have i₂ : Integrable (fun x : Carrier outer ↦ w j x * F (measureTransportPoint B x.val))
        (ν.restrict (graphJoinFiniteLogFace outer)) :=
      Integrable.of_bound ((w j).continuous.measurable.mul hmF).aestronglyMeasurable (N * M)
        (.of_forall fun x ↦ (norm_mul_le _ _).trans (mul_le_mul (hN x (mem_univ x)) (hM _) (norm_nonneg _)
          ((norm_nonneg _).trans (hN x (mem_univ x)))))
    rw [measureTransportIntegral_weight ν (w j) (hw₀ j)]
    unfold measureTransportIntegral
    rw [← integral_sub i₁ i₂]
    have hbd : ∀ᵐ x ∂ν.restrict (graphJoinFiniteLogFace outer),
        ‖measureTransportDensity B 0 (measureTransportTwist κ b' j F) x.val -
          w j x * F (measureTransportPoint B x.val)‖ ≤ 20 / κ ^ 4 * x₀ * M := by
      filter_upwards [ae_restrict_of_ae hνd] with x hx
      rw [measureTransportDensity, pow_zero, div_one, hw]
      exact abs_twist_point_sub_le hκ hκ₁ A.limit hb' hbb hx₀.le hF₀ hM hj x hx
    refine (norm_integral_le_of_norm_le_const hbd).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ _)
  obtain ⟨η, hη, hηβ, happ⟩ := A.exists_approx ho hβ hF hFr
  have hfin := hS.finite 0
  let N := (μ 0).real univ + p.real univ + m.real univ
  have hN₀ : 0 ≤ (μ 0).real univ := measureReal_nonneg
  have hNp : 0 ≤ p.real univ := measureReal_nonneg
  have hNm : 0 ≤ m.real univ := measureReal_nonneg
  have hTr (b' : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (j : ℕ) :
      tsupport (measureTransportTwist κ b' j F) ⊆ measureTransportRegion ho β :=
    (tsupport_mul_subset_right (f := fun x ↦ (measureTransportRatio κ b' x)⁻¹ ^ j)).trans hFr
  -- the accuracy
  have hacc (ε : ℝ) (hε : 0 < ε) : ∃ ε' > (0 : ℝ), ε' ≤ ε ∧ 20 / κ ^ 4 * ε' * M * N ≤ ε := by
    have hP : 0 ≤ 20 / κ ^ 4 * M * N := by positivity
    refine ⟨min ε (ε / (20 / κ ^ 4 * M * N + 1)), lt_min hε (by positivity), min_le_left _ _, ?_⟩
    calc _ = 20 / κ ^ 4 * M * N * min ε (ε / (20 / κ ^ 4 * M * N + 1)) := by ring
      _ ≤ (20 / κ ^ 4 * M * N + 1) * (ε / (20 / κ ^ 4 * M * N + 1)) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) (by positivity) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hmono {ε ε' x₀ : ℝ} (hx : x₀ ≤ ε') (h : 20 / κ ^ 4 * ε' * M * N ≤ ε) :
      20 / κ ^ 4 * x₀ * M * N ≤ ε := by
    refine le_trans ?_ h
    gcongr
  have hHm (n : ℕ) := hS.scale_measurable n
  have hθm (n : ℕ) := hS.phase_measurable n
  have hZ (n : ℕ) : MeasureTransportField (rowsBracketField (v n)) := field_bracket (A.test n)
  have hY (n : ℕ) : MeasureTransportField (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) :=
    field_positiveTransport η (h n) δ (A.test n) (A.coefficients.drift_smooth n)
  -- a real part of a difference of forms
  have hpart (T : ℂ →L[ℝ] ℝ) (hT : ∀ z, |T z| ≤ ‖z‖) {f k : ℝ → ℂ} (hf : Integrable f) (hk : Integrable k)
      {ε : ℝ} (h : ∫ t, ‖f t - k t‖ ≤ ε) : |(∫ t, T (f t)) - ∫ t, T (k t)| ≤ ε := by
    rw [← integral_sub (T.integrable_comp hf) (T.integrable_comp hk)]
    have h₁ : ∫ t, ‖T (f t) - T (k t)‖ ≤ ∫ t, ‖f t - k t‖ :=
      integral_mono ((T.integrable_comp hf).sub (T.integrable_comp hk)).norm (hf.sub hk).norm fun t ↦ by
        change ‖T (f t) - T (k t)‖ ≤ ‖f t - k t‖
        rw [← map_sub]
        exact hT _
    exact ((norm_integral_le_integral_norm _).trans h₁).trans h
  refine ⟨tendsto_of_forall_measureTransport_approx fun ε hε ↦ ?_, η, hη, hηβ,
    tendsto_of_forall_measureTransport_approx fun ε hε ↦ ?_⟩
  · obtain ⟨ε', hε', hεε, hacc⟩ := hacc ε hε
    obtain ⟨x₀, b', hx₀, hx₀ε, hbs, hb', hbb, hev⟩ := happ ε' hε'
    refine ⟨_, _, (hS.tendsto_forms hκ hB.smooth hB.lower hβ (hF.twist hκ hbs 2) (hTr b' 2)).1, ?_, ?_⟩
    · refine (hclose hx₀ hbs hb' hbb le_rfl hfin (hS.direction 0)).trans (le_trans ?_ (hmono hx₀ε hacc))
      exact mul_le_mul_of_nonneg_left (by simp only [N]; linarith only [hNp, hNm]) (by positivity)
    · filter_upwards [hev] with n hn
      exact hpart Complex.reCLM (fun z ↦ Complex.abs_re_le_norm z)
        (integrable_form hFs (hHm n) (hθm n) (hZ n) (hZ n)).1
        (integrable_form (hF.twist hκ hbs 2).toAssembleSmooth (hHm n) (hθm n) (hS.first n) (hS.first n)).1
        (hn.1.trans hεε)
  · obtain ⟨ε', hε', hεε, hacc⟩ := hacc ε hε
    obtain ⟨x₀, b', hx₀, hx₀ε, hbs, hb', hbb, hev⟩ := happ ε' hε'
    have hl := (hS.tendsto_forms hκ hB.smooth hB.lower hβ (hF.twist hκ hbs 1) (hTr b' 1)).2
    rw [measureTransportIntegral_signs hB.smooth.continuous hβ 0 (hF.twist hκ hbs 1)
      (fun x hx ↦ (hTr b' 1 hx).1) hS.finite hs] at hl
    refine ⟨_, _, hl, ?_, ?_⟩
    · have h₁ := hclose hx₀ hbs hb' hbb (by norm_num : 1 ≤ 2) hp hpd
      have h₂ := hclose hx₀ hbs hb' hbb (by norm_num : 1 ≤ 2) hm hmd
      have e (a a' c c' : ℝ) : -(a - c) - -(a' - c') = -(a - a') + (c - c') := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      refine (add_le_add h₁ h₂).trans (le_trans ?_ (hmono hx₀ε hacc))
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by simp only [N]; linarith only [hN₀]) (by positivity)
    · filter_upwards [hev] with n hn
      exact hpart Complex.imCLM (fun z ↦ Complex.abs_im_le_norm z)
        (integrable_form hFs (hHm n) (hθm n) (hZ n) (hY n)).1
        (integrable_form (hF.twist hκ hbs 1).toAssembleSmooth (hHm n) (hθm n) (hS.first n) (hS.second n)).1
        (hn.2.trans hεε)

end MeasureTransportRootData

end NLW
