module

public import NLW.Angular.SphericalChartConjugation
public import NLW.Angular.SlowAmplitudeCancellation

import NLW.Angular.CommutatorEstimate
import Mathlib.Tactic.NoncommRing

/-! # Localized spherical wave commutators

The density-coordinate metric error is handled term by term. The commutator
identities count derivatives before taking norms, including those landing on
the radial and angular cutoffs.
-/

public section

open scoped ContDiff BigOperators InnerProductSpace

namespace NLW

section Algebra

variable {A : Type*} [Ring A]

/-- The spatial part of the wave commutator, before multiplication by `i/4`. -/
@[expose] def waveSpatialDifference (X M K : A) : A := X * M * K - K * M * X

/-- Moving the two cutoffs outside the spatial difference exposes the two
radial-cutoff terms and the two angular-cutoff terms. -/
theorem wave_spatial_difference_sandwich (X M K C : A) :
    waveSpatialDifference X (C * M * C) K =
      C * waveSpatialDifference X M K * C +
      (X * C - C * X) * M * K * C + X * C * M * (C * K - K * C) -
      (K * C - C * K) * M * X * C + K * C * M * (X * C - C * X) := by
  unfold waveSpatialDifference
  noncomm_ring

/-- The temporal part of the commutator after localization. The cutoff
commutes with the time derivative, and both radial Leibniz terms are explicit. -/
theorem wave_temporal_difference_sandwich (X M T C : A) (hCT : Commute C T) :
    X * (C * M * C * T - T * (C * M * C)) * X =
      C * (X * (M * T - T * M) * X) * C +
      (X * C - C * X) * (M * T - T * M) * X * C -
      X * C * (M * T - T * M) * (X * C - C * X) := by
  have hl : C * M * (C * T) = C * M * T * C := by
    simp only [hCT.eq, mul_assoc]
  have hr : (T * C) * M * C = C * T * M * C := by rw [hCT.eq]
  calc
    _ = X * (C * M * (C * T) - (T * C) * M * C) * X := by
      simp only [mul_assoc]
    _ = _ := by
      rw [hl, hr]
      noncomm_ring

/-- In a metric monomial the radial derivative commutes with the coefficient
and with the angular word. Only the coefficient commutator has three input
derivatives when the angular word has length two. -/
theorem wave_spatial_difference_metric_term {X B P : A} (M : A)
    (hXB : Commute X B) (hXP : Commute X P) :
    waveSpatialDifference X M (B * P) =
      (X * M - M * X) * B * P +
      (M * B - B * M) * P * X + B * (M * P - P * M) * X := by
  unfold waveSpatialDifference
  calc
    _ = X * M * (B * P) - B * P * M * X := by noncomm_ring
    _ = (X * M - M * X) * B * P + M * (X * B) * P - B * P * M * X := by
      noncomm_ring
    _ = (X * M - M * X) * B * P + M * B * (X * P) - B * P * M * X := by
      rw [hXB.eq, ← mul_assoc M B X, mul_assoc (M * B) X P]
    _ = _ := by
      rw [hXP.eq]
      noncomm_ring

/-- The derivative commutator with a second-order word has two terms,
each with one angular derivative outside the commutator with a first derivative. -/
theorem wave_commutator_second_order (M Y Z : A) :
    M * (Y * Z) - (Y * Z) * M = (M * Y - Y * M) * Z + Y * (M * Z - Z * M) := by
  noncomm_ring

end Algebra

section Scales

/-- At the packet scales the geometric error is bounded by a multiple of
`α L / ε²`. Here `a = α L` and the identity for `J²` comes from the
hyperbolic-radius formula. -/
theorem wave_chart_scale_le {ε J a : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1 / 2) (hJ : J ^ 2 = (1 - a) ^ 2 / (4 * a)) :
    ((J / ε) ^ 2)⁻¹ * (1 + ε ^ (-(1 / 256) : ℝ) / ε) ^ 2 ≤ 64 * (a / ε ^ 2) := by
  have hD : ε ^ (-(1 / 256) : ℝ) ≤ ε⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hinv₁ : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hd : 1 + ε ^ (-(1 / 256) : ℝ) / ε ≤ 2 * (ε⁻¹) ^ 2 := by
    have h := div_le_div_of_nonneg_right hD hε.le
    simp only [div_eq_mul_inv, ← pow_two] at h ⊢
    have hi := one_le_pow₀ hinv₁ (n := 2)
    linarith only [h, hi]
  have hs : 0 ≤ 1 + ε ^ (-(1 / 256) : ℝ) / ε := by positivity
  have hR : ((J / ε) ^ 2)⁻¹ = ε ^ 2 * (4 * a) / (1 - a) ^ 2 := by
    rw [div_pow, inv_div, hJ]
    have ha' : 1 - a ≠ 0 := by linarith
    field_simp
  have hden : (1 / 4 : ℝ) ≤ (1 - a) ^ 2 := by
    have hp : (1 / 2 : ℝ) ≤ 1 - a := by linarith
    simpa only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hp 2
  calc
    _ ≤ (ε ^ 2 * (4 * a) / (1 - a) ^ 2) * (2 * (ε⁻¹) ^ 2) ^ 2 := by
      rw [hR]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hd 2) (by positivity)
    _ ≤ (ε ^ 2 * (4 * a) / (1 / 4)) * (2 * (ε⁻¹) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by norm_num) hden) (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- Both inverse cutoff lengths at the packet scales are bounded by
`ε^(7/8)` for `0 < ε ≤ 1`. -/
theorem wave_packet_cutoff_scale_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ε / ε ^ (-(1 / 32) : ℝ) + ε / ε ^ (-(1 / 256) : ℝ) ≤
      2 * ε ^ (7 / 8 : ℝ) := by
  have hpow (q : ℝ) : ε / ε ^ q = ε ^ (1 - q) := by
    rw [Real.rpow_sub hε, Real.rpow_one]
  rw [hpow, hpow]
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hε hε₁
    (show (7 / 8 : ℝ) ≤ 1 - -(1 / 32) by norm_num)
  have h₂ := Real.rpow_le_rpow_of_exponent_ge hε hε₁
    (show (7 / 8 : ℝ) ≤ 1 - -(1 / 256) by norm_num)
  linarith only [h₁, h₂]

/-- The geometric error bound at the packet scales tends to zero when
`α L` is bounded by a constant times `exp(-1/ε)`. The parameter here is
the reciprocal of `ε`. -/
theorem tendsto_wave_chart_exponential_budget (C : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ C * (Real.exp (-t) * t ^ 2))
      Filter.atTop (nhds 0) := by
  simpa [mul_comm (Real.exp _) (_ ^ _)] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul C

/-- Uniform bounds for every positive derivative of a fixed rescaled
cutoff. A positive derivative uses at least one inverse length. -/
theorem exists_wave_cutoff_derivative_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → ℝ}
    (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y ↦ c (r⁻¹ • y)) x‖ ≤ B * r⁻¹ := by
  obtain ⟨B, hB, h⟩ := hs.exists_bound_iteratedFDeriv hc n
  refine ⟨B, hB, ?_⟩
  intro r hr j hj hjn x
  have hp : 0 < r := zero_lt_one.trans_le hr
  rw [iteratedFDeriv_comp_const_smul r⁻¹ (contDiff_infty.mp hc j), norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) j), mul_comm B]
  exact mul_le_mul (pow_le_of_le_one (inv_nonneg.mpr hp.le) ((inv_le_one₀ hp).2 hr)
    (Nat.ne_of_gt hj)) (h j hjn _) (norm_nonneg _) (inv_nonneg.mpr hp.le)

end Scales


section Chart

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "L²" => MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure Space)

open MeasureTheory
open scoped ENNReal FourierTransform

/-- Lift a coefficient from the angular plane to the spatial variables.
The linear map selects the angular coordinates in the chosen spatial frame. -/
@[expose] noncomputable def liftedWaveMetricCoefficient
    (P : Space →L[ℝ] Plane) (R d : ℝ) (term : ChartMetricTerm) : Space → ℂ :=
  Complex.ofReal ∘ extendedChartMetricCoefficient R d term ∘ P

/-- The lifted angular coefficients are smooth on the whole spatial chart. -/
theorem contDiff_liftedWaveMetricCoefficient (P : Space →L[ℝ] Plane)
    {R d : ℝ} (hd : 0 < d) (hR : 12 * d ≤ R) (term : ChartMetricTerm) :
    ContDiff ℝ ∞ (liftedWaveMetricCoefficient P R d term) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_extendedChartMetricCoefficient hd hR term).comp
    P.contDiff)

/-- An angular-coordinate projection of norm at most one preserves the
uniform metric derivative budget, in every derivative order under consideration. -/
theorem exists_lifted_wave_metric_derivative_le (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : Space →L[ℝ] Plane), ‖P‖ ≤ 1 →
      ∀ {R d : ℝ}, 1 ≤ d → 12 * d ≤ R →
      ∀ (term : ChartMetricTerm) (j : ℕ), j ≤ n → ∀ x,
        ‖iteratedFDeriv ℝ j (liftedWaveMetricCoefficient P R d term) x‖ ≤
          B * (R ^ 2)⁻¹ * (1 + d) ^ 2 := by
  obtain ⟨B, hB, h⟩ := norm_iteratedFDeriv_extendedChartMetricCoefficient_le n
  refine ⟨B, hB, ?_⟩
  intro P hP R d hd hR term j hj x
  let a := extendedChartMetricCoefficient R d term
  have ha : ContDiff ℝ ∞ a :=
    contDiff_extendedChartMetricCoefficient (zero_lt_one.trans_le hd) hR term
  change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ (a ∘ P)) x‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (ha.comp P.contDiff).contDiffAt (by simp),
    P.iteratedFDeriv_comp_right ha x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans
    (h hd hR term j hj (P x))

/-- Each lifted coefficient is globally bounded and thus defines a bounded
multiplier in physical space. -/
theorem lifted_wave_metric_bounded (P : Space →L[ℝ] Plane) (hP : ‖P‖ ≤ 1)
    {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R) (term : ChartMetricTerm) :
    ∃ K : ℝ, ∀ x, ‖liftedWaveMetricCoefficient P R d term x‖ ≤ K := by
  obtain ⟨K, _, hK⟩ := exists_lifted_wave_metric_derivative_le 0
  refine ⟨K * (R ^ 2)⁻¹ * (1 + d) ^ 2, fun x ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_zero] using hK P hP hd hR term 0 le_rfl x

/-- For the actual extended metric coefficients, a multiplier-coefficient
commutator gains three orders for an order-minus-two multiplier and one
order for an order-zero multiplier. The constant is uniform in chart and
radius and the small factor comes from the conjugated spherical metric. -/
theorem exists_wave_metric_multiplier_commutator_le
    {u q : ℤ} (hu : |u| ≤ 5) (hq : q = -2 ∨ q = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : Space →L[ℝ] Plane) (hP : ‖P‖ ≤ 1),
      ∀ {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R) (term : ChartMetricTerm)
      {A : Space → ℂ} (hA : ContDiff ℝ ∞ A) {C : ℝ} (hC : 0 ≤ C)
      (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
        C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((q : ℝ) - (j : ℝ))) (v : L²),
      let a := liftedWaveMetricCoefficient P R d term
      let ha := contDiff_liftedWaveMetricCoefficient P (zero_lt_one.trans_le hd) hR term
      let hq₀ : (q : ℝ) ≤ 0 := by rcases hq with rfl | rfl <;> norm_num
      let hsup := (lifted_wave_metric_bounded P hP hd hR term).choose_spec
      let M := boundedFourierMultiplierL2 A hA.continuous.measurable
        (norm_symbol_le_of_order hq₀ hC horder)
      eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ (u - q + 1)) •
          (𝓕 (coefficientCommutatorL2 M a ha.continuous.measurable hsup v)) ξ) 2 volume ≤
        ENNReal.ofReal (B * C * (R ^ 2)⁻¹ * (1 + d) ^ 2) *
          eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ u) • (𝓕 v) ξ) 2 volume := by
  obtain ⟨K, hK, hcom⟩ :=
    exists_weighted_fourier_eLpNorm_coefficientCommutatorL2_le_of_order hu hq
  obtain ⟨B, hB, hj⟩ := exists_lifted_wave_metric_derivative_le 10
  refine ⟨K * B, mul_nonneg hK hB, ?_⟩
  intro P hP R d hd hR term A hA C hC horder v
  dsimp only
  have hderiv (j : ℕ) (_ : 1 ≤ j) (hj₁₀ : j ≤ 10) (x : Space) :=
    hj P hP hd hR term j hj₁₀ x
  convert hcom hA (contDiff_liftedWaveMetricCoefficient P (zero_lt_one.trans_le hd) hR term)
    _ hC horder hderiv v using 2
  ring

end Chart


section SobolevBounds

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A bound between seminorms on a common operator domain. A gain of `g`
means that the output at level `s + g` is bounded by the input at level `s`. -/
@[expose] def WaveGain (p : ℤ → Seminorm ℂ V) (g : ℤ) (B : ℝ)
    (M : Module.End ℂ V) : Prop :=
  ∀ s v, p (s + g) (M v) ≤ B * p s v

namespace WaveGain

/-- Gains add under composition. -/
theorem comp {p : ℤ → Seminorm ℂ V} {g h : ℤ} {B C : ℝ}
    {M N : Module.End ℂ V} (hM : WaveGain p g B M) (hN : WaveGain p h C N)
    (hB : 0 ≤ B) : WaveGain p (g + h) (B * C) (M * N) := by
  intro s v
  rw [show s + (g + h) = s + h + g by omega]
  exact (hM (s + h) (N v)).trans
    ((mul_le_mul_of_nonneg_left (hN s v) hB).trans_eq (mul_assoc B C _).symm)

/-- Bounds with the same gain add under summation. -/
theorem add {p : ℤ → Seminorm ℂ V} {g : ℤ} {B C : ℝ}
    {M N : Module.End ℂ V} (hM : WaveGain p g B M) (hN : WaveGain p g C N) :
    WaveGain p g (B + C) (M + N) := by
  intro s v
  exact (map_add_le_add (p (s + g)) (M v) (N v)).trans
    ((add_le_add (hM s v) (hN s v)).trans_eq (add_mul B C _).symm)

/-- Bounds with the same gain add under subtraction. -/
theorem sub {p : ℤ → Seminorm ℂ V} {g : ℤ} {B C : ℝ}
    {M N : Module.End ℂ V} (hM : WaveGain p g B M) (hN : WaveGain p g C N) :
    WaveGain p g (B + C) (M - N) := by
  intro s v
  rw [LinearMap.sub_apply, sub_eq_add_neg]
  exact (map_add_le_add (p (s + g)) (M v) (-(N v))).trans
    (by rw [map_neg_eq_map]; exact
      (add_le_add (hM s v) (hN s v)).trans_eq (add_mul B C _).symm)

end WaveGain

/-- The commutator with two angular derivatives costs one order from the
two-order derivative-commutator gain. -/
theorem wave_gain_commutator_second_order {p : ℤ → Seminorm ℂ V}
    {M Y Z : Module.End ℂ V} {B : ℝ} (hB : 0 ≤ B)
    (hY : WaveGain p (-1) 1 Y) (hZ : WaveGain p (-1) 1 Z)
    (hMY : WaveGain p 2 B (M * Y - Y * M))
    (hMZ : WaveGain p 2 B (M * Z - Z * M)) :
    WaveGain p 1 (2 * B) (M * (Y * Z) - (Y * Z) * M) := by
  rw [wave_commutator_second_order]
  have h₁ := hMY.comp hZ hB
  have h₂ := hY.comp hMZ zero_le_one
  convert h₁.add h₂ using 1 <;> ring

/-- A metric monomial of differential order `m` contributes only a level-zero
error. The three factors use two orders from the radial commutator, three
from the coefficient commutator, and `3 - m` from the angular-word
commutator. For the leading, first and zeroth orders use `m = 2, 1, 0`. -/
theorem wave_gain_spatial_metric_term {p : ℤ → Seminorm ℂ V}
    {X M B P : Module.End ℂ V} {m : ℤ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hm : m ≤ 2) (hXB : Commute X B) (hXP : Commute X P)
    (hX : WaveGain p (-1) 1 X) (hP : WaveGain p (-m) 1 P)
    (hB : WaveGain p 0 δ B)
    (hXM : WaveGain p 2 C (X * M - M * X))
    (hMB : WaveGain p 3 (C * δ) (M * B - B * M))
    (hMP : WaveGain p (3 - m) (2 * C) (M * P - P * M))
    (hp : ∀ {r s : ℤ}, r ≤ s → ∀ v, p r v ≤ p s v) :
    WaveGain p 0 (4 * C * δ) (waveSpatialDifference X M (B * P)) := by
  rw [wave_spatial_difference_metric_term M hXB hXP]
  have h₁ := (hXM.comp hB hC).comp hP (mul_nonneg hC hδ)
  have h₂ := (hMB.comp hP (mul_nonneg hC hδ)).comp hX
    (mul_nonneg (mul_nonneg hC hδ) zero_le_one)
  have h₃ := (hB.comp hMP hδ).comp hX (mul_nonneg hδ (mul_nonneg zero_le_two hC))
  have hle (g : ℤ) (hg : 0 ≤ g) {D : ℝ} {T : Module.End ℂ V}
      (h : WaveGain p g D T) : WaveGain p 0 D T :=
    fun s v ↦ (hp (by omega) (T v)).trans (h s v)
  have h := ((hle _ (by omega) h₁).add (hle _ (by omega) h₂)).add (hle _ (by omega) h₃)
  convert h using 1
  ring

/-- Moving the cutoffs in the spatial commutator costs only the size of
one radial cutoff derivative or the first-order angular cutoff commutator. -/
theorem wave_gain_spatial_cutoff_error {p : ℤ → Seminorm ℂ V}
    {X M K C : Module.End ℂ V} {B α β c : ℝ}
    (hB : 0 ≤ B) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hX : WaveGain p (-1) 1 X) (hK : WaveGain p (-2) 1 K) (hC : WaveGain p 0 c C)
    (hM : WaveGain p 2 B M)
    (hXC : WaveGain p 0 α (X * C - C * X))
    (hKC : WaveGain p (-1) β (K * C - C * K)) :
    WaveGain p 0 (2 * B * c * (α + β))
      (waveSpatialDifference X (C * M * C) K - C * waveSpatialDifference X M K * C) := by
  rw [wave_spatial_difference_sandwich]
  have he : C * waveSpatialDifference X M K * C +
      (X * C - C * X) * M * K * C + X * C * M * (C * K - K * C) -
      (K * C - C * K) * M * X * C + K * C * M * (X * C - C * X) -
      C * waveSpatialDifference X M K * C =
      (X * C - C * X) * M * K * C - X * C * M * (K * C - C * K) -
      (K * C - C * K) * M * X * C + K * C * M * (X * C - C * X) := by noncomm_ring
  rw [he]
  have h₁ := ((hXC.comp hM hα).comp hK (by positivity)).comp hC (by positivity)
  have h₂ := ((hX.comp hC zero_le_one).comp hM (by positivity)).comp hKC (by positivity)
  have h₃ := ((hKC.comp hM hβ).comp hX (by positivity)).comp hC (by positivity)
  have h₄ := ((hK.comp hC zero_le_one).comp hM (by positivity)).comp hXC (by positivity)
  convert ((h₁.sub h₂).sub h₃).add h₄ using 1 <;> ring

end SobolevBounds


section CutoffLeibniz

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Only the radial derivative of the cutoff occurs in the radial
multiplication commutator. -/
theorem wave_radial_cutoff_commutator_apply (X : Derivation ℂ R R) (c u : R) :
    X (c * u) - c * X u = X c * u := by
  rw [X.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The angular cutoff commutator contains the two first-order terms and
the zeroth-order Laplacian of the cutoff. -/
theorem wave_angular_cutoff_commutator_apply (Y Z : Derivation ℂ R R) (c u : R) :
    shiftTransverseLaplacian Y Z (c * u) - c * shiftTransverseLaplacian Y Z u =
      shiftTransverseLaplacian Y Z c * u + 2 * (Y c * Y u + Z c * Z u) := by
  rw [shift_transverse_laplacian_mul]
  ring

end CutoffLeibniz

section Planar

open MeasureTheory
open scoped NNReal Topology FourierTransform SchwartzMap

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Harmonic" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)
local notation "⟪" ξ "⟫" => (1 + ‖ξ‖ ^ 2)

/-- Sandwiching a planar cancellation remainder by an (L^2) contraction
preserves its operator-norm budget. -/
theorem norm_wave_sandwich_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C M W : H →L[ℂ] H} {b : ℝ} (hC : ‖C‖ ≤ 1) (h : ‖M - W‖ ≤ b) :
    ‖C * M * C - C * W * C‖ ≤ b := by
  have he : C * M * C - C * W * C = C * (M - W) * C := by noncomm_ring
  rw [he]
  have h₁ : ‖C * (M - W)‖ ≤ ‖M - W‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hC)
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hC)).trans (h₁.trans h)

/-- The planar cancellation of the genuine harmonic operators survives
localizing the input and output by the same contractive cutoff. -/
theorem exists_norm_localized_wave_cancellation_le {ι : Type*} (S : Finset ι)
    (n s k₁ k₂ : ι → ℝ) (σ : ℝ)
    (J : ι → Space → ℝ) (hJ : ∀ i, ContDiff ℝ ∞ (J i))
    (hJb : ∀ i ξ, J i ξ ∈ Set.Icc (0 : ℝ) 1)
    (hJt : ∀ i, (Complex.ofReal ∘ J i).HasTemperateGrowth)
    (hJs : ∀ i (j : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ ξ,
      ‖iteratedFDeriv ℝ j (J i) ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(j : ℝ)))
    (hL : ∀ i, ContDiff ℝ ∞ (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)))
    (hLt : ∀ i, (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)).HasTemperateGrowth)
    (hs : ∀ i, s i ≠ 0) (hdisp : ∀ i, 4 * n i * s i = (k₁ i) ^ 2 + (k₂ i) ^ 2)
    (hline : ∀ i ξ, waveShiftDenominator (s i) (k₁ i) (k₂ i) ξ = 0 → J i ξ = 1)
    (CL : ι → ℝ) (hCL : ∀ i, 0 ≤ CL i)
    (hLo : ∀ i (j : ℕ), j ≤ 3 → ∀ ξ,
      ‖iteratedFDeriv ℝ j (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)) ξ‖ ≤
        CL i * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ))) :
    ∃ K : ι → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ {ε : ℝ} (hε : 0 ≤ ε)
        (a : ι → Harmonic → Space → ℂ)
        (ha : ∀ i l, ContDiff ℝ ∞ (a i l)) (hc : ∀ i l, HasCompactSupport (a i l))
        (Damp : ι → ℝ) (hD : ∀ i, 0 ≤ Damp i)
        (hd : ∀ i (l : Harmonic) (j : ℕ), 1 ≤ j → j ≤ 12 → ∀ y,
          ‖iteratedFDeriv ℝ j (a i l) y‖ ≤ (ε ^ (7 / 8 : ℝ) * Damp i) / ω[l.1] ^ 5)
        (b : ι → Harmonic → ℝ) (hb : ∀ i l y, ‖a i l y‖ ≤ b i l)
        (b' : ι → Harmonic → ℝ≥0)
        (hb' : ∀ i (l : Harmonic) y, ‖waveShiftRadialFactor l.1 (s i) * a i l y‖ ≤ b' i l)
        (hsb' : ∀ i ∈ S, Summable fun l ↦ (b' i l : ℝ)),
        let Q (i : ι) : Op := l2FourierCutoffCLM (J i) (hJ i).continuous.measurable (abs_wave_cutoff_le (hJb i))
        let W (i : ι) := ∑' l : Harmonic,
          modulatedCoefficientL2 (waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i))
            (fun y ↦ waveShiftRadialFactor l.1 (s i) * a i l y)
            (measurable_const.mul (ha i l).continuous.measurable) (hb' i l)
        let L (i : ι) := boundedFourierMultiplierL2 (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i))
          (hL i).continuous.measurable
          (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) (hCL i) (hLo i))
        let M (i : ι) := boundedFourierMultiplierL2 (fun ξ ↦ 1 + (J i ξ : ℂ))
          (measurable_of_temperate_symbol ((Function.HasTemperateGrowth.const (1 : ℂ)).add (hJt i)))
          (norm_wave_add_cutoff_le (hJb i))
        ∃ C : ι → Harmonic → Op,
          (∀ i ∈ S, Summable (C i)) ∧
          (∀ i (l : Harmonic) (u : 𝓢(Space, ℂ)), C i l (u.toLp 2) =
            waveCancellationHarmonicSchwartz l.1 (n i) (s i) (k₁ i) (k₂ i) σ
              (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
              (EuclideanSpace.basisFun (Fin 3) ℝ 2) (J i) (a i l) (ha i l).continuous.measurable (hb i l) (L i) (M i) u) ∧
          ∀ (cutoff : Op), ‖cutoff‖ ≤ 1 →
          ‖cutoff * (∑ i ∈ S, ∑' l, C i l) * cutoff - cutoff * (((-2 * σ : ℝ) : ℂ) •
            (∑ i ∈ S, (W i - Q i * W i * Q i))) * cutoff‖ ≤
            ε ^ (7 / 8 : ℝ) * (∑ i ∈ S, K i * Damp i) *
              ∑' l : Harmonic, 1 / ω[l.1] ^ 2 := by
  obtain ⟨K, hK, hplanar⟩ := exists_norm_sum_wave_cancellation_le S n s k₁ k₂ σ
    J hJ hJb hJt hJs hL hLt hs hdisp hline CL hCL hLo
  refine ⟨K, hK, ?_⟩
  intro ε hε a ha hc Damp hD hd b hb b' hb' hsb'
  obtain ⟨C, hsum, hschwartz, hbound⟩ := hplanar hε a ha hc Damp hD hd b hb b' hb' hsb'
  exact ⟨C, hsum, hschwartz, fun _ hcutoff ↦ norm_wave_sandwich_sub_le hcutoff hbound⟩

end Planar


section Form

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The sum of the temporal and angular pieces of the localized wave test,
with the spatial factor from the wave operator. -/
@[expose] noncomputable def waveTestCommutator
    (X M K T : Module.End ℂ V) : Module.End ℂ V :=
  X * (M * T - T * M) * X + (Complex.I / 4 : ℂ) • waveSpatialDifference X M K

/-- Both temporal cutoff terms cost one derivative of the radial cutoff. -/
theorem wave_gain_temporal_cutoff_error {p : ℤ → Seminorm ℂ V}
    {X M T C : Module.End ℂ V} {B α c : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) (hc : 0 ≤ c)
    (hp : ∀ {r s : ℤ}, r ≤ s → ∀ v, p r v ≤ p s v)
    (hCT : Commute C T) (hC : WaveGain p 0 c C) (hX : WaveGain p (-1) 1 X)
    (hMT : WaveGain p 2 B (M * T - T * M)) (hXC : WaveGain p 0 α (X * C - C * X)) :
    WaveGain p 0 (2 * B * c * α)
      (X * (C * M * C * T - T * (C * M * C)) * X -
        C * (X * (M * T - T * M) * X) * C) := by
  rw [wave_temporal_difference_sandwich X M T C hCT]
  have he : C * (X * (M * T - T * M) * X) * C +
      (X * C - C * X) * (M * T - T * M) * X * C -
      X * C * (M * T - T * M) * (X * C - C * X) -
      C * (X * (M * T - T * M) * X) * C =
      (X * C - C * X) * (M * T - T * M) * X * C -
      X * C * (M * T - T * M) * (X * C - C * X) := by noncomm_ring
  rw [he]
  have h₁ := ((hXC.comp hMT hα).comp hX (mul_nonneg hα hB)).comp hC
    (mul_nonneg (mul_nonneg hα hB) zero_le_one)
  have h₂ := ((hX.comp hC zero_le_one).comp hMT (by positivity)).comp hXC (by positivity)
  intro s v
  have h : WaveGain p 1 (2 * B * c * α)
      ((X * C - C * X) * (M * T - T * M) * X * C -
        X * C * (M * T - T * M) * (X * C - C * X)) := by
    convert h₁.sub h₂ using 1 <;> ring
  exact (hp (by omega) _).trans (h s v)

/-- Scaling an error in the operator scales its bound by the scalar norm. -/
theorem WaveGain.smul {p : ℤ → Seminorm ℂ V} {g : ℤ} {B : ℝ}
    {E : Module.End ℂ V} (hE : WaveGain p g B E) (c : ℂ) :
    WaveGain p g (‖c‖ * B) (c • E) := by
  intro s v
  rw [LinearMap.smul_apply, map_smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hE s v) (norm_nonneg c)

/-- The chart transfer error is the sum of the two cutoff errors and the
metric error for the localized multiplier. The planar test is evaluated on
the cutoff field. -/
theorem wave_gain_chart_transfer {p : ℤ → Seminorm ℂ V}
    {X M K T C E : Module.End ℂ V} {B α β δ c : ℝ}
    (hB : 0 ≤ B) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hp : ∀ {r s : ℤ}, r ≤ s → ∀ v, p r v ≤ p s v)
    (hCT : Commute C T) (hC : WaveGain p 0 c C)
    (hX : WaveGain p (-1) 1 X) (hK : WaveGain p (-2) 1 K)
    (hM : WaveGain p 2 B M) (hMT : WaveGain p 2 B (M * T - T * M))
    (hXC : WaveGain p 0 α (X * C - C * X))
    (hKC : WaveGain p (-1) β (K * C - C * K))
    (hE : WaveGain p 0 δ (waveSpatialDifference X (C * M * C) E)) :
    WaveGain p 0 (2 * B * c * α + (2 * B * c * (α + β) + δ) / 4)
      (waveTestCommutator X (C * M * C) (K + E) T -
        C * waveTestCommutator X M K T * C) := by
  have he : waveTestCommutator X (C * M * C) (K + E) T -
      C * waveTestCommutator X M K T * C =
      (X * (C * M * C * T - T * (C * M * C)) * X -
        C * (X * (M * T - T * M) * X) * C) +
      (Complex.I / 4 : ℂ) •
        (waveSpatialDifference X (C * M * C) K -
          C * waveSpatialDifference X M K * C + waveSpatialDifference X (C * M * C) E) := by
    ext v
    simp only [waveTestCommutator, waveSpatialDifference, LinearMap.add_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      map_add, map_sub, map_smul, smul_add, smul_sub]
    abel
  rw [he]
  have ht := wave_gain_temporal_cutoff_error hB hα hc hp hCT hC hX hMT hXC
  have hz := wave_gain_spatial_cutoff_error hB hα hβ hc hX hK hC hM hXC hKC
  have hi : ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  convert ht.add ((hz.add hE).smul (Complex.I / 4)) using 1
  rw [hi]
  ring

/-- A level-zero bound gives the real form bound on the common domain,
with its (L^2) norm measured by the embedding into the Hilbert space. -/
theorem abs_re_wave_form_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : ℤ → Seminorm ℂ V} {F : Module.End ℂ V} {B : ℝ}
    (j : V →ₗ[ℂ] H) (hj : ∀ v, p 0 v = ‖j v‖) (hF : WaveGain p 0 B F) (v : V) :
    |(⟪j v, j (F v)⟫_ℂ).re| ≤ B * ‖j v‖ ^ 2 := by
  have h := hF 0 v
  simp only [zero_add, hj] at h
  calc
    _ ≤ ‖⟪j v, j (F v)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖j v‖ * ‖j (F v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖j v‖ * (B * ‖j v‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

end Form


section PacketChart

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- On the packet chart the actual density-conjugated spherical operator
differs from the flat operator by a uniformly small linear combination
of the Hessian, gradient and undifferentiated field. The chart may have
any orthogonal frame. -/
theorem exists_abs_wave_chart_conjugated_error_packet_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε J a : ℝ}, 0 < ε → ε ≤ 1 →
      0 < a → a ≤ 1 / 2 → J ^ 2 = (1 - a) ^ 2 / (4 * a) →
      12 * ε ^ (-(1 / 256) : ℝ) ≤ J → ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (u : Space)
      {f : Plane → ℝ}, ContDiff ℝ 2 f →
      let R := J / ε
      let d := ε ^ (-(1 / 256) : ℝ) / ε
      let P := fun v => planeProjectionEuclidean (Q (R • v))
      let z := P u
      ‖z‖ ≤ 5 * d →
      |(chartInvHalfDensity R z)⁻¹ *
        (-((R ^ 2)⁻¹ * sphericalLaplaceAt
          (fun v => chartInvHalfDensity R (P v) * f (P v)) u)) +
        Laplacian.laplacian f z| ≤
      C * (a / ε ^ 2) *
        ((∑ i, ∑ j, |iteratedFDeriv ℝ 2 f z ![e i, e j]|) +
          (∑ i, |fderiv ℝ f z (e i)|) + |f z|) := by
  obtain ⟨B, hB, hb⟩ := norm_iteratedFDeriv_extendedChartMetricCoefficient_le 0
  refine ⟨64 * B, by positivity, ?_⟩
  intro ε J a hε hε₁ ha ha₁ hJ hfit Q u f hf R d P z hz
  have hD₁ : 1 ≤ ε ^ (-(1 / 256) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hd : 1 ≤ d := (one_le_div hε).2 (hε₁.trans hD₁)
  have hR : 12 * d ≤ R := by
    change 12 * (ε ^ (-(1 / 256) : ℝ) / ε) ≤ J / ε
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hfit hε.le
  have hpiece (t : ChartMetricTerm) (b : ℝ) :
      |extendedChartMetricCoefficient R d t z * b| ≤ (64 * B) * (a / ε ^ 2) * |b| := by
    have h₁ := hb hd hR t 0 le_rfl z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (wave_chart_scale_le hε hε₁ ha ha₁ hJ) hB
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg b)
    calc
      _ ≤ B * (((J / ε) ^ 2)⁻¹ * (1 + ε ^ (-(1 / 256) : ℝ) / ε) ^ 2) := by
        simpa only [R, d, mul_assoc] using h₁
      _ ≤ B * (64 * (a / ε ^ 2)) := h₂
      _ = _ := by ring
  have hexact := spherical_chart_conjugation_eq_extended Q (zero_lt_one.trans_le hd) hR u hf hz
  dsimp only at hexact
  rw [hexact]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  have h₂ : |∑ i, ∑ j, extendedChartMetricCoefficient R d (.second i j) z *
        iteratedFDeriv ℝ 2 f z ![e i, e j]| ≤
      (64 * B) * (a / ε ^ 2) * (∑ i, ∑ j, |iteratedFDeriv ℝ 2 f z ![e i, e j]|) := by
    simp only [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hpiece (.second i j) _))
  have h₁ : |∑ i, extendedChartMetricCoefficient R d (.first i) z * fderiv ℝ f z (e i)| ≤
      (64 * B) * (a / ε ^ 2) * (∑ i, |fderiv ℝ f z (e i)|) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpiece (.first i) _)
  simpa only [mul_add] using add_le_add (add_le_add h₂ h₁) (hpiece .zeroth (f z))

end PacketChart


/-- Translation in the radial direction leaves the lifted angular metric
coefficient constant. This includes the transition of its angular extension. -/
theorem hasDerivAt_liftedWaveMetricCoefficient_radial
    (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : Space) (hv : P v = 0)
    (R d : ℝ) (term : ChartMetricTerm) (x : Space) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ liftedWaveMetricCoefficient P R d term (x + t • v)) 0 s := by
  have he : (fun t : ℝ ↦ liftedWaveMetricCoefficient P R d term (x + t • v)) =
      fun _ ↦ liftedWaveMetricCoefficient P R d term x := by
    funext t
    simp only [liftedWaveMetricCoefficient, Function.comp_apply, map_add, map_smul,
      hv, smul_zero, add_zero]
  rw [he]
  exact hasDerivAt_const s _

/-- The differential-order estimate for the commutator with a metric
coefficient can be read from the two multiplier commutators. The spatial
wave coefficient is a multiplication and commutes with the metric coefficient. -/
theorem wave_ordered_multipliers_metric_commutator {A : Type*} [Ring A]
    {J L p b : A} (hpb : Commute p b) :
    (J * p * L + L * p * J) * b - b * (J * p * L + L * p * J) =
      J * p * (L * b - b * L) + (J * b - b * J) * p * L +
      L * p * (J * b - b * J) + (L * b - b * L) * p * J := by
  calc
    _ = J * p * (L * b - b * L) + (J * b - b * J) * p * L +
        L * p * (J * b - b * J) + (L * b - b * L) * p * J +
        J * (p * b - b * p) * L + L * (p * b - b * p) * J := by noncomm_ring
    _ = _ := by rw [hpb.eq, sub_self]; simp only [mul_zero, zero_mul, add_zero]


/-- The two orders of the Fourier multipliers both gain three derivatives
in the metric commutator. In each ordering this gain is the sum of the
gain of the multiplier commutator and the gain of the unaffected multiplier. -/
theorem wave_gain_ordered_multipliers_metric_commutator
    {V : Type*} [AddCommGroup V] [Module ℂ V] {p : ℤ → Seminorm ℂ V}
    {J L P B : Module.End ℂ V} {cJ cL cP bJ bL : ℝ}
    (hcJ : 0 ≤ cJ) (hcL : 0 ≤ cL) (hbJ : 0 ≤ bJ) (hbL : 0 ≤ bL) (hcP : 0 ≤ cP)
    (hPB : Commute P B) (hJ : WaveGain p 0 cJ J) (hL : WaveGain p 2 cL L)
    (hP : WaveGain p 0 cP P)
    (hJB : WaveGain p 1 bJ (J * B - B * J)) (hLB : WaveGain p 3 bL (L * B - B * L)) :
    WaveGain p 3 (2 * cP * (cJ * bL + cL * bJ))
      ((J * P * L + L * P * J) * B - B * (J * P * L + L * P * J)) := by
  rw [wave_ordered_multipliers_metric_commutator hPB]
  have h₁ := (hJ.comp hP hcJ).comp hLB (mul_nonneg hcJ hcP)
  have h₂ := (hJB.comp hP hbJ).comp hL (mul_nonneg hbJ hcP)
  have h₃ := (hL.comp hP hcL).comp hJB (mul_nonneg hcL hcP)
  have h₄ := (hLB.comp hP hbL).comp hJ (mul_nonneg hbL hcP)
  convert ((h₁.add h₂).add h₃).add h₄ using 1 <;> ring

/-- The combined cutoff and metric budget at the physical packet scales.
The constants bounding the operator factors and the cutoff profiles enter
independently of the sphere radius. -/
theorem wave_chart_transfer_packet_budget_le {ε J a B c I G α β δ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : 0 < a) (ha₁ : a ≤ 1 / 2)
    (hJ : J ^ 2 = (1 - a) ^ 2 / (4 * a))
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hI : 0 ≤ I) (hG : 0 ≤ G)
    (hα : α ≤ I * (ε / ε ^ (-(1 / 32) : ℝ)))
    (hβ : β ≤ I * (ε / ε ^ (-(1 / 256) : ℝ)))
    (hδ : δ ≤ G * (((J / ε) ^ 2)⁻¹ * (1 + ε ^ (-(1 / 256) : ℝ) / ε) ^ 2)) :
    2 * B * c * α + (2 * B * c * (α + β) + δ) / 4 ≤
      5 * B * c * I * ε ^ (7 / 8 : ℝ) + 16 * G * (a / ε ^ 2) := by
  have hαβ : α + β ≤ I * (2 * ε ^ (7 / 8 : ℝ)) :=
    (add_le_add hα hβ).trans ((mul_add I _ _).symm.le.trans
      (mul_le_mul_of_nonneg_left (wave_packet_cutoff_scale_le hε hε₁) hI))
  have hα' : α ≤ I * (2 * ε ^ (7 / 8 : ℝ)) := hα.trans
    (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity : 0 ≤ ε / ε ^ (-(1 / 256) : ℝ))).trans
        (wave_packet_cutoff_scale_le hε hε₁)) hI)
  have hδ' := hδ.trans (mul_le_mul_of_nonneg_left (wave_chart_scale_le hε hε₁ ha ha₁ hJ) hG)
  calc
    _ ≤ 2 * B * c * (I * (2 * ε ^ (7 / 8 : ℝ))) +
        (2 * B * c * (I * (2 * ε ^ (7 / 8 : ℝ))) + G * (64 * (a / ε ^ 2))) / 4 := by
      gcongr
    _ = _ := by ring


section LocalizedGains

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A derivative of the localized multiplier can land on either cutoff
or on the interior coefficient. Each term keeps the two-order gain. -/
theorem wave_gain_localized_derivative_commutator
    {p : ℤ → Seminorm ℂ V} {X M C : Module.End ℂ V} {c b d e : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hC : WaveGain p 0 c C) (hM : WaveGain p 2 b M)
    (hXC : WaveGain p 0 d (X * C - C * X))
    (hXM : WaveGain p 2 e (X * M - M * X)) :
    WaveGain p 2 (2 * c * b * d + c ^ 2 * e) (X * (C * M * C) - (C * M * C) * X) := by
  have hsplit : X * (C * M * C) - (C * M * C) * X =
      (X * C - C * X) * M * C + C * (X * M - M * X) * C + C * M * (X * C - C * X) := by
    noncomm_ring
  rw [hsplit]
  have h₁ := (hXC.comp hM hd).comp hC (mul_nonneg hd hb)
  have h₂ := (hC.comp hXM hc).comp hC (mul_nonneg hc he)
  have h₃ := (hC.comp hM hc).comp hXC (mul_nonneg hc hb)
  convert (h₁.add h₂).add h₃ using 1 <;> ring

/-- The two physical cutoffs commute with multiplication by the metric
coefficient, so the localized coefficient commutator retains the
three-order gain. -/
theorem wave_gain_localized_metric_commutator
    {p : ℤ → Seminorm ℂ V} {M C B : Module.End ℂ V} {c b : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hCB : Commute C B)
    (hC : WaveGain p 0 c C) (hMB : WaveGain p 3 b (M * B - B * M)) :
    WaveGain p 3 (c ^ 2 * b) ((C * M * C) * B - B * (C * M * C)) := by
  have he : (C * M * C) * B - B * (C * M * C) = C * (M * B - B * M) * C := by
    calc
      _ = C * M * (C * B) - (B * C) * M * C := by noncomm_ring
      _ = C * M * (B * C) - (B * C) * M * C := by rw [hCB.eq]
      _ = C * M * (B * C) - (C * B) * M * C := by rw [hCB.eq]
      _ = _ := by noncomm_ring
  rw [he]
  convert (hC.comp hMB hc).comp hC (mul_nonneg hc hb) using 1 <;> ring

end LocalizedGains

end NLW
