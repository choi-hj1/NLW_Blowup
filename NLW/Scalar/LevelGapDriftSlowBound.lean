module

public import NLW.Scalar.LevelGapPhysicalEnergyAssembly
public import NLW.Scalar.LevelGapPhysicalFactors

import NLW.Scalar.JoinTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slice estimates for the physical Hill drift and slow derivative -/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Sc" => 𝓢(Space, ℂ)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "sh" => (fun p : Space × Space ↦ ‖Prod.fst p‖ + ‖Prod.snd p‖)

/-- The Fourier density of the actual drift, including the conversion from
cycles to angular covectors. -/
@[expose] def levelGapDriftDensity (B : Fin 3 → ST → ℝ) (a : ℝ) (z : Space) : ℝ :=
  2 * Real.pi * ∑ i, ‖𝓕 (fun y ↦ (B i (a, y) : ℂ)) z‖

/-- The scaled half-density drift has the amplitude and increment bounds
needed for the annular midpoint product estimates. -/
theorem level_gap_scaled_drift_symbol_bounds (B : Fin 3 → ST → ℝ) (a : ℝ)
    {H : ℝ} (hH : 0 ≤ H) :
    let d := levelScaledGraphDriftAmplitude B a H
    let D := levelGapDriftDensity B a
    (∀ z x, ‖d z x‖ ≤ D z * (1 + H * ‖x‖) ^ 2) ∧
    (∀ z x y, ‖d z x - d z y‖ ≤ H * D z *
      (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) := by
  intro d D
  have hzero (z : Space) : d z 0 = 0 := by
    simp [d, levelScaledGraphDriftAmplitude, adjointGraphDriftAmplitude,
      adjointAngularFrequency_apply]
  have hD (z : Space) : 0 ≤ D z := by
    dsimp [D, levelGapDriftDensity]
    positivity
  constructor
  · intro z x
    have hb := norm_levelScaledGraphDriftAmplitude_sub_le B a hH z x 0
    change ‖d z x - d z 0‖ ≤ H * D z * ‖x - 0‖ at hb
    rw [hzero, sub_zero, sub_zero] at hb
    refine hb.trans ?_
    rw [mul_comm H (D z), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hD z)
    nlinarith only [mul_nonneg hH (norm_nonneg x), sq_nonneg (H * ‖x‖)]
  · intro z x y
    refine (norm_levelScaledGraphDriftAmplitude_sub_le B a hH z x y).trans ?_
    have hbase : 1 ≤ 1 + H * ‖x‖ + H * ‖y‖ :=
      (le_add_of_nonneg_right (mul_nonneg hH (norm_nonneg x))).trans
        (le_add_of_nonneg_right (mul_nonneg hH (norm_nonneg y)))
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg hH (hD z)) (one_le_pow₀ hbase))
      (norm_nonneg _)

/-- For the actual scaled drift, the common-midpoint scalar products are equal
after exchanging the two integration variables. This gives exact cancellation
before dividing by the scale. -/
theorem level_gap_scaled_drift_ordered_difference
    {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {A : Space → ℝ} {B : Fin 3 → ST → ℝ}
    {H a : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hqM : Measurable (Function.uncurry q))
    (hdM : Measurable (Function.uncurry (levelScaledGraphDriftAmplitude B a H)))
    (hA : ∀ z, 0 ≤ A z) (hq : ∀ z x, ‖q z x‖ ≤ A z)
    (hm : Integrable (fun p : Space × Space ↦
      A p.1 * levelGapDriftDensity B a p.2 * (1 + sh p) ^ 5) (μ.prod volume))
    {v : Space → ℂ} (hv : Measurable v) {U : ℝ} (hU : ∀ x, ‖v x‖ ≤ U) (x : Space) :
    let d := levelScaledGraphDriftAmplitude B a H
    weylFourierOp μ q (weylFourierOp volume d v) x -
      weylFourierOp volume d (weylFourierOp μ q v) x =
      weylPairIntegral μ volume
        (fun p y ↦ weylComposeAmplitude q d p.1 p.2 y - q p.1 y * d p.2 y) v x -
      weylPairIntegral volume μ
        (fun p y ↦ weylComposeAmplitude d q p.1 p.2 y - d p.1 y * q p.2 y) v x := by
  intro d
  have hD (z : Space) : 0 ≤ levelGapDriftDensity B a z := by
    unfold levelGapDriftDensity
    positivity
  have hdg := (level_gap_scaled_drift_symbol_bounds B a hH.le).1
  have hm' : Integrable (fun p : Space × Space ↦
      levelGapDriftDensity B a p.1 * A p.2 * (1 + sh p) ^ 5) (volume.prod μ) := by
    convert hm.swap using 1
    ext p
    simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm (A p.2), add_comm ‖p.2‖]
  have hqg' (z y : Space) : ‖q z y‖ ≤ A z * (1 + H * ‖y‖) ^ 2 :=
    (hq z y).trans (le_mul_of_one_le_right (hA z)
      (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hH.le (norm_nonneg y)))))
  have h₁ := weyl_fourier_comp_sub_midpoint_eq hH.le hH₁ hA hD hqM hdM hqg' hdg hm hv hU x
  have h₂ := weyl_fourier_comp_sub_midpoint_eq hH.le hH₁ hD hA hdM hqM hdg hqg' hm' hv hU x
  have hs : weylPairIntegral volume μ (fun p y ↦ d p.1 y * q p.2 y) v x =
      weylPairIntegral μ volume (fun p y ↦ q p.1 y * d p.2 y) v x := by
    unfold weylPairIntegral
    rw [← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, mul_comm (d p.2 _)]
  rw [hs] at h₂
  exact (sub_sub_sub_cancel_right _ _ _).symm.trans (congrArg₂ (· - ·) h₁ h₂)

private theorem norm_gap_inner_apply_le (A : L² →L[ℂ] L²) (u v : L²) :
    ‖inner ℂ v (A u)‖ ≤ ‖A‖ * (‖v‖ ^ 2 + ‖u‖ ^ 2) / 2 := by
  calc
    _ ≤ ‖v‖ * ‖A u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg _)
    _ ≤ _ := by
      rw [show ‖v‖ * (‖A‖ * ‖u‖) = ‖A‖ * (‖v‖ * ‖u‖) by ring, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖v‖ - ‖u‖)])
        (norm_nonneg _)

/-- An order-zero shift amplitude supported in the physical annulus has a
two-sided projected pairing and a separated error of arbitrary moment order. -/
theorem exists_level_gap_order_zero_annular_pairing
    {μ : Measure Space} [SFinite μ] {H K C : ℝ} (hH : 0 < H)
    (hK : 0 < K) (hC : 1 ≤ C) {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : Measurable A)
    (hi : Integrable A μ) (hb : ∀ z y, ‖q z y‖ ≤ A z)
    (hs : ∀ z y, q z y ≠ 0 → y ∈ annularBand H K C)
    (n : ℕ) (hn : Integrable (fun z ↦ ‖z‖ ^ n * A z) μ) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    ∃ Q : L² →L[ℂ] L²,
      (∀ u : L², Q u =ᵐ[volume] weylFourierOp μ q u) ∧
      ∀ u v : L², ‖inner ℂ v (Q u)‖ ≤
        (∫ z, A z ∂μ) * (‖P v‖ ^ 2 + ‖P u‖ ^ 2) / 2 +
        (K / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * A z ∂μ) *
          H ^ n * (‖v‖ ^ 2 + ‖u‖ ^ 2) / 2 := by
  intro P
  let a (p : Space × Space) (y : Space) := q p.1 y
  let B (p : Space × Space) := H⁻¹ * A p.1
  let ν := Measure.dirac (0 : Space)
  let e (z : Space) : Space × Space := (z, 0)
  have he : MeasurableEmbedding e := measurableEmbedding_prod_mk_right 0
  have hν : μ.prod ν = Measure.map e μ := Measure.prod_dirac _
  have ha : Measurable (Function.uncurry a) := hq.comp
    (show Measurable (fun p : (Space × Space) × Space ↦ (p.1.1, p.2)) by fun_prop)
  have hB : Measurable B := measurable_const.mul (hA.comp measurable_fst)
  have hiB : Integrable B (μ.prod ν) := by
    rw [hν, he.integrable_map_iff]
    exact hi.const_mul _
  have hnB : Integrable (fun p ↦ sh p ^ n * B p) (μ.prod ν) := by
    rw [hν, he.integrable_map_iff]
    simpa only [Function.comp_def, e, norm_zero, add_zero, B, mul_left_comm] using
      hn.const_mul (H⁻¹)
  have hb' (p : Space × Space) (y : Space) : ‖a p y‖ ≤ H * B p := by
    simpa only [a, B, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] using hb p.1 y
  obtain ⟨R, E, hRE, hP, hR, hE⟩ := exists_level_gap_annular_split
    hH hK hC ha hB hiB hb' (fun p y h ↦ Or.inl (hs p.1 y h))
  have hR' : ‖R‖ ≤ ∫ z, A z ∂μ := by
    simpa only [hν, he.integral_map, B, Function.comp_def, e, integral_const_mul,
      ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] using hR
  have hE' : ‖E‖ ≤ (K / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * A z ∂μ) * H ^ n := by
    convert hE n hnB using 1
    rw [hν, he.integral_map]
    simp only [e, B, norm_zero, add_zero, mul_left_comm (_ ^ n) (H⁻¹),
      integral_const_mul, div_eq_mul_inv, mul_pow]
    field_simp [hH.ne']
  refine ⟨R + E, fun u ↦ ?_, fun u v ↦ ?_⟩
  · filter_upwards [hRE u] with x hx
    change ((R u + E u : L²) : Space → ℂ) x = _
    rw [hx, weylPairIntegral, hν, he.integral_map, weylFourierOp]
    simp only [e, a, add_zero]
  · change ‖inner ℂ v (R u + E u)‖ ≤ _
    rw [inner_add_right, hP]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_gap_inner_apply_le R (P u) (P v)).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR' (by positivity)) (by norm_num))
    · exact (norm_gap_inner_apply_le E u v).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hE' (by positivity)) (by norm_num))

/-- The exact slow symbol entry used by the physical Hill Weyl blocks. The
derivative is at fixed covector, and acts only on the metric radius. -/
@[expose] def levelGapSlowEntry (S : ℝ → Mat) (χ : ℝ → ℝ)
    (g : ℝ × Space → LevelMetric) (H θ : ℝ → ℝ) (a : ℝ)
    (i j : Fin 2) (y ξ : Space) : ℂ :=
  let k := fun t ↦ levelGapAngularRadius (g (t, y)) (H t) ξ
  (2 * χ (k a) * deriv χ (k a) * deriv k a) • (S (θ a) i j : ℂ)

/-- The cutoff factor forces the exact slow symbol and its exterior value
to vanish outside the same covector window as the undifferentiated test. -/
theorem level_gap_slow_entry_shift_support
    {S : ℝ → Mat} {χ : ℝ → ℝ} {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    {a l u K C : ℝ} (hχ : ∀ k ∉ Icc l u, χ k = 0)
    (hband : ∀ y ξ, levelGapAngularRadius (g (a, y)) (H a) ξ ∈ Icc l u →
      ξ ∈ annularBand (H a) K C) (y₀ : Space) (i j : Fin 2) (z ξ : Space) :
    levelGapShiftAmplitude (levelGapSlowEntry S χ g H θ a i j)
      (levelGapSlowEntry S χ g H θ a i j y₀) z ξ ≠ 0 →
      ξ ∈ annularBand (H a) K C := by
  intro hq
  by_contra hx
  have hz (y : Space) : levelGapSlowEntry S χ g H θ a i j y ξ = 0 := by
    have hc := hχ _ (fun hm ↦ hx (hband y ξ hm))
    simp only [levelGapSlowEntry, hc, mul_zero, zero_mul, zero_smul]
  apply hq
  by_cases h : z = 0
  · simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, ite_eq_left h, hz]
  · simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, ite_eq_right h, hz,
      sub_zero, Real.fourier_eq, smul_zero, integral_zero]

/-- Each actual slow Weyl entry has an undivided local cost and a higher
shift moment on the separated part. The representation is the one from
the derivative of the physical block. -/
theorem level_gap_slow_entry_quadratic_bound
    {S : ℝ → Mat} {χ : ℝ → ℝ} {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    {a l u K C : ℝ} (hH : 0 < H a) (hK : 0 < K) (hC : 1 ≤ C)
    (hχ : ∀ k ∉ Icc l u, χ k = 0)
    (hband : ∀ y ξ, levelGapAngularRadius (g (a, y)) (H a) ξ ∈ Icc l u →
      ξ ∈ annularBand (H a) K C) (y₀ : Space) (i j : Fin 2)
    {A : Space → ℝ} (hA : Measurable A) (hi : Integrable A Σ)
    (n : ℕ) (hn : Integrable (fun z ↦ ‖z‖ ^ n * A z) Σ) :
    let f := levelGapSlowEntry S χ g H θ a i j
    let q := levelGapShiftAmplitude f (f y₀)
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) K C)
    Measurable (Function.uncurry q) →
    (∀ z y, ‖q z y‖ ≤ A z) →
    ∀ Q : L² →L[ℂ] L², (∀ u : L², Q u =ᵐ[volume] weylFourierOp Σ q u) →
      ∀ u v : L², ‖inner ℂ v (Q u)‖ ≤
        (∫ z, A z ∂Σ) * (‖P v‖ ^ 2 + ‖P u‖ ^ 2) / 2 +
        (K / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * A z ∂Σ) *
          (H a) ^ n * (‖v‖ ^ 2 + ‖u‖ ^ 2) / 2 := by
  intro f q P hqm hq Q hQ u v
  obtain ⟨R, hR, hbound⟩ := exists_level_gap_order_zero_annular_pairing
    hH hK hC hqm hA hi hq (level_gap_slow_entry_shift_support hχ hband y₀ i j) n hn
  have he : Q u = R u := Lp.ext ((hQ u).trans (hR u).symm)
  rw [he]
  exact hbound u v

/-- The two drift products have one common leading symbol. Their difference,
divided by the physical scale, acts on both projected rows up to the separated
shift moment. The ordered difference here uses the actual graph coefficient. -/
theorem exists_level_gap_physical_drift_quadratic_bound
    {μ : Measure Space} [SFinite μ] {H K C a : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hK : 0 < K) (hC : 1 ≤ C)
    {B : Fin 3 → ST → ℝ} {q : Space → Space → ℂ} {A : Space → ℝ}
    (hqM : Measurable (Function.uncurry q))
    (hdM : Measurable (Function.uncurry (levelScaledGraphDriftAmplitude B a H)))
    (hAM : Measurable A) (hDM : Measurable (levelGapDriftDensity B a))
    (hA : ∀ z, 0 ≤ A z) (hq : ∀ z x, ‖q z x‖ ≤ A z)
    (hqLip : ∀ z x y, ‖q z x - q z y‖ ≤ H * A z * ‖x - y‖)
    (hs : ∀ z x, q z x ≠ 0 → x ∈ annularBand H K C)
    (n : ℕ) :
    let d := levelScaledGraphDriftAmplitude B a H
    let D := levelGapDriftDensity B a
    let M := fun p : Space × Space ↦ A p.1 * D p.2 * (1 + sh p) ^ 5
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    Integrable M (μ.prod volume) →
    Integrable (fun p ↦ sh p ^ n * M p) (μ.prod volume) →
    ∃ L : L² →L[ℂ] L²,
      (∀ (u : L²) (v : 𝓢(Space, ℂ)), (u : Space → ℂ) =ᵐ[volume] v →
        L u =ᵐ[volume] fun x ↦ (H : ℂ)⁻¹ *
          (weylFourierOp μ q (weylFourierOp volume d v) x -
            weylFourierOp volume d (weylFourierOp μ q v) x)) ∧
      ∀ u v : L², ‖inner ℂ v (L u)‖ ≤
        ((2 + 2 * C * K) ^ 4 * ∫ p, M p ∂(μ.prod volume)) * (‖P v‖ ^ 2 + ‖P u‖ ^ 2) +
        ((K / (2 * C))⁻¹ ^ n * (2 + 2 * C * K) ^ 4 *
          ∫ p, sh p ^ n * M p ∂(μ.prod volume)) * H ^ n * (‖v‖ ^ 2 + ‖u‖ ^ 2) := by
  intro d D M P hm hn
  have hD (z : Space) : 0 ≤ D z := by
    dsimp [D, levelGapDriftDensity]
    positivity
  obtain ⟨hqg, hql⟩ := level_gap_bounded_symbol_bounds hH.le hA hq hqLip
  obtain ⟨hdg, hdl⟩ := level_gap_scaled_drift_symbol_bounds B a hH.le
  have hswap (p : Space × Space) : sh p.swap = sh p := add_comm _ _
  have hMₛ (p : Space × Space) :
      M p.swap = D p.1 * A p.2 * (1 + sh p) ^ 5 := by
    rw [show M p.swap = A p.2 * D p.1 * (1 + sh p.swap) ^ 5 from rfl, hswap, mul_comm (A p.2)]
  have hm' : Integrable (fun p : Space × Space ↦ D p.1 * A p.2 * (1 + sh p) ^ 5)
      (volume.prod μ) := by
    simpa only [Function.comp_def, hMₛ] using hm.swap
  have hn' : Integrable (fun p : Space × Space ↦
      sh p ^ n * (D p.1 * A p.2 * (1 + sh p) ^ 5)) (volume.prod μ) := by
    simpa only [Function.comp_def, hMₛ, hswap] using hn.swap
  obtain ⟨R₁, E₁, h₁, _, hb₁⟩ := level_gap_product_quadratic_bound hH hH₁ hK hC
    hAM hDM hA hD hqM hdM hqg hdg hql hdl (Or.inl hs) hm n hn
  obtain ⟨R₂, E₂, h₂, _, hb₂⟩ := level_gap_product_quadratic_bound hH hH₁ hK hC
    hDM hAM hD hA hdM hqM hdg hqg hdl hql (Or.inr hs) hm' n hn'
  let L : L² →L[ℂ] L² := (H : ℂ)⁻¹ • (R₁ + E₁ - (R₂ + E₂))
  refine ⟨L, ?_, ?_⟩
  · intro u v huv
    have he₁ := gap_ordered_defect_congr_ae (μ := μ) (ν := volume) q d huv
    have he₂ := gap_ordered_defect_congr_ae (μ := volume) (ν := μ) d q huv
    filter_upwards [h₁ u, h₂ u, he₁, he₂,
      Lp.coeFn_smul (H : ℂ)⁻¹ (R₁ u + E₁ u - (R₂ u + E₂ u)),
      Lp.coeFn_sub (R₁ u + E₁ u) (R₂ u + E₂ u)] with x hx₁ hx₂ he₁x he₂x hxsm hxsub
    change (((H : ℂ)⁻¹ • (R₁ u + E₁ u - (R₂ u + E₂ u)) : L²) : Space → ℂ) x = _
    rw [hxsm, Pi.smul_apply, hxsub, Pi.sub_apply, hx₁, hx₂]
    change (H : ℂ)⁻¹ * (gapOrderedDefect μ volume q d u x -
      gapOrderedDefect volume μ d q u x) = _
    rw [he₁x, he₂x]
    have hU := SchwartzMap.norm_le_seminorm ℝ v
    rw [level_gap_scaled_drift_ordered_difference hH hH₁ hqM hdM hA hq hm
      v.continuous.measurable hU x]
    rfl
  · intro u v
    let c := (2 + 2 * C * K) ^ 4
    have hlow (p : Space × Space) :
        A p.1 * D p.2 * c * (1 + sh p) ^ 5 = c * M p := by dsimp only [M]; ring
    have hlow' (p : Space × Space) :
        D p.1 * A p.2 * c * (1 + sh p) ^ 5 = c * M p.swap := by rw [hMₛ]; ring
    have b₁ := hb₁ u v
    have b₂ := hb₂ u v
    change ‖inner ℂ v (R₁ u + E₁ u)‖ ≤
      (∫ p, A p.1 * D p.2 * c * (1 + sh p) ^ 5 ∂(μ.prod volume)) * H *
        (‖P v‖ ^ 2 + ‖P u‖ ^ 2) / 2 +
      ((K / (2 * C))⁻¹ ^ n *
        ∫ p, sh p ^ n * (A p.1 * D p.2 * c * (1 + sh p) ^ 5) ∂(μ.prod volume)) *
        H ^ (n + 1) * (‖v‖ ^ 2 + ‖u‖ ^ 2) / 2 at b₁
    change ‖inner ℂ v (R₂ u + E₂ u)‖ ≤
      (∫ p, D p.1 * A p.2 * c * (1 + sh p) ^ 5 ∂(volume.prod μ)) * H *
        (‖P v‖ ^ 2 + ‖P u‖ ^ 2) / 2 +
      ((K / (2 * C))⁻¹ ^ n *
        ∫ p, sh p ^ n * (D p.1 * A p.2 * c * (1 + sh p) ^ 5) ∂(volume.prod μ)) *
        H ^ (n + 1) * (‖v‖ ^ 2 + ‖u‖ ^ 2) / 2 at b₂
    simp only [hlow, mul_left_comm (sh _ ^ n) c, integral_const_mul] at b₁
    simp only [hlow', mul_left_comm (sh _ ^ n) c, integral_const_mul] at b₂
    have hlowSwap :
        (∫ p : Space × Space, M p.swap ∂(volume.prod μ)) = ∫ p, M p ∂(μ.prod volume) :=
      integral_prod_swap M
    have hhighSwap :
        (∫ p : Space × Space, sh p ^ n * M p.swap ∂(volume.prod μ)) =
          ∫ p, sh p ^ n * M p ∂(μ.prod volume) := by
      simpa only [hswap] using integral_prod_swap (fun p ↦ sh p ^ n * M p)
    rw [hlowSwap, hhighSwap] at b₂
    change ‖inner ℂ v ((H : ℂ)⁻¹ • (R₁ u + E₁ u - (R₂ u + E₂ u)))‖ ≤ _
    rw [inner_smul_right, inner_sub_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hH.le]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add b₁ b₂))
      (inv_nonneg.mpr hH.le)).trans_eq ?_
    rw [pow_succ]
    dsimp only [c]
    field_simp [hH.ne']
    ring

/-- The physical compact-test drift uses the same density as the projected
transport estimate, so both errors can use the same coefficient moments. -/
theorem levelGapDriftDensity_eq_projectedTransportDensity
    {B : Fin 3 → ST → ℝ} {a : ℝ} (b : Fin 3 → Sc)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) :
    levelGapDriftDensity B a = projectedTransportDensity b := by
  have hf (i : Fin 3) : (fun y ↦ (B i (a, y) : ℂ)) = (b i : Space → ℂ) :=
    funext fun y ↦ (hb i y).symm
  funext z
  simp only [levelGapDriftDensity, projectedTransportDensity, hf, SchwartzMap.fourier_coe]

/-- Absolute drift moments on a compact physical test slice follow from
the Schwartz representatives of its actual coefficient. -/
theorem integrable_levelGapDriftDensity_moment
    {B : Fin 3 → ST → ℝ} {a : ℝ} (b : Fin 3 → Sc)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) (m : ℕ) :
    Integrable (fun z ↦ levelGapDriftDensity B a z * japaneseBracket z ^ m) := by
  rw [levelGapDriftDensity_eq_projectedTransportDensity b hb]
  have hi (i : Fin 3) :
      Integrable (fun z : Space ↦ ‖(𝓕 (b i) : Sc) z‖ * japaneseBracket z ^ m) := by
    apply integrable_norm_mul_japaneseBracket_pow (𝓕 (b i) : Sc).integrable
    simpa only [mul_comm] using SchwartzMap.integrable_pow_mul volume (𝓕 (b i) : Sc) m
  convert (integrable_finsetSum Finset.univ (fun i _ ↦ hi i)).const_mul
    (2 * Real.pi) using 1
  funext z
  simp only [projectedTransportDensity, mul_assoc, Finset.sum_mul]

/-- The undivided physical drift output on a Schwartz row has the exact
Fourier representation used in the ordered commutator. -/
theorem level_gap_scaled_drift_fourier_compact_row
    {B : Fin 3 → ST → ℝ} {a H : ℝ} (b : Fin 3 → Sc)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) (v : Sc) :
    ⇑(Lp.fourierTransformₗᵢ Space ℂ
        (((H : ℂ) • adjointSpatialDriftSlice b v).toLp 2)) =ᵐ[volume]
      weylFourierOp volume (levelScaledGraphDriftAmplitude B a H) (𝓕 v : Sc) := by
  have hf : Lp.fourierTransformₗᵢ Space ℂ
        (((H : ℂ) • adjointSpatialDriftSlice b v).toLp 2) =
      (𝓕 ((H : ℂ) • adjointSpatialDriftSlice b v) : Sc).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  rw [hf]
  filter_upwards [(𝓕 ((H : ℂ) • adjointSpatialDriftSlice b v) : Sc).coeFn_toLp
    two_ne_zero volume] with x hx
  rw [hx]
  rw [FourierTransform.fourier_smul]
  exact fourier_levelScaledGraphDriftAmplitude B a H b hb v x

private theorem level_gap_real_inner_eq_re (u v : L²) :
    inner ℝ u v = (inner ℂ u v).re := by
  rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℂ), ← RCLike.re_eq_complex_re,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u v)]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_eq_re_inner ℂ (u x) (v x))

/-- The physical block pairing is the real part of the sum of its Fourier
entry pairings, with precisely the two rows used in the energy identity. -/
theorem level_gap_weyl_block_pairing (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (z v : GapL²) :
    inner ℝ z (levelGapWeylBlock Q v) =
      (∑ i, ∑ j, inner ℂ (T (physicalGapRow z i)) (Q i j (T (physicalGapRow v j)))).re := by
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
    rw [hval, hi, level_gap_real_inner_eq_re]
    rw [← (Lp.fourierTransformₗᵢ Space ℂ).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  simp only [levelGapWeylBlock, Fin.sum_univ_two]
  change inner ℝ z
      (levelGapWeylBlockEntry 0 0 (Q 0 0) v + levelGapWeylBlockEntry 0 1 (Q 0 1) v +
        (levelGapWeylBlockEntry 1 0 (Q 1 0) v + levelGapWeylBlockEntry 1 1 (Q 1 1) v)) = _
  simp only [inner_add_right, hentry, Complex.add_re]

/-- Uniform entry bounds combine into the local and separated quadratic
terms of the physical block, with each projection on the original rows. -/
theorem level_gap_weyl_block_quadratic_bound
    {H K C B₀ B₁ : ℝ}
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²) (z : GapL²) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    let G := enlargedThresholdProjection C H K
    (∀ i j u v, ‖inner ℂ v (Q i j u)‖ ≤
      B₀ * (‖P v‖ ^ 2 + ‖P u‖ ^ 2) + B₁ * (‖v‖ ^ 2 + ‖u‖ ^ 2)) →
    |inner ℝ z (levelGapWeylBlock Q z)| ≤
      4 * B₀ * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) +
      4 * B₁ * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
  intro P G hb
  rw [level_gap_weyl_block_pairing]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  let b (i j : Fin 2) :=
    B₀ * (‖G (physicalGapRow z i)‖ ^ 2 + ‖G (physicalGapRow z j)‖ ^ 2) +
    B₁ * (‖physicalGapRow z i‖ ^ 2 + ‖physicalGapRow z j‖ ^ 2)
  have he (i j : Fin 2) :
      ‖inner ℂ (T (physicalGapRow z i)) (Q i j (T (physicalGapRow z j)))‖ ≤ b i j := by
    simpa only [P, b, G, levelGapFrequencyProjection_fourierTransform,
      LinearIsometryEquiv.norm_map] using hb i j (T (physicalGapRow z j)) (T (physicalGapRow z i))
  calc
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, b i j :=
      Finset.sum_le_sum fun i _ ↦
        (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ he i j)
    _ = _ := by
      simp only [Fin.sum_univ_two, b]
      dsimp [physicalGapRow]
      ring

/-- The slow derivative of the angular radius uses the scaled covector
and the physical metric time jet corrected by the rate of the scale. -/
theorem hasDerivAt_level_gap_angular_radius_slow
    {g : ℝ → LevelMetric} {g' : LevelMetric} {H : ℝ → ℝ} {a δ : ℝ}
    (hg : HasDerivAt g g' a) (hH : HasDerivAt H (-δ * H a) a) (ξ : Space)
    (hpos : 0 < levelMetricSq (g a) (H a • ξ)) :
    HasDerivAt (fun t ↦ levelGapAngularRadius (g t) (H t) ξ)
      ((2 * Real.pi) * (levelMetricSq (g' - (2 * δ) • g a) (H a • ξ) /
        (2 * Real.sqrt (levelMetricSq (g a) (H a • ξ))))) a := by
  have hq : HasDerivAt (fun t ↦ levelMetricSq (g t) ξ) (levelMetricSq g' ξ) a := by
    simpa only [levelMetricSq, inner_zero_left, inner_zero_right, zero_add,
      map_zero, add_zero] using
      (hasDerivAt_const a ξ).inner ℝ (hg.clm_apply (hasDerivAt_const a ξ))
  have hs (b : LevelMetric) (s : ℝ) :
      levelMetricSq b (s • ξ) = s ^ 2 * levelMetricSq b ξ := by
    simp only [levelMetricSq, map_smul, real_inner_smul_left, real_inner_smul_right,
      pow_two, mul_assoc]
  have hsq : HasDerivAt (fun t ↦ levelMetricSq (g t) (H t • ξ))
      (levelMetricSq (g' - (2 * δ) • g a) (H a • ξ)) a := by
    simp only [hs]
    convert (hH.pow 2).mul hq using 1
    change H a ^ 2 * inner ℝ ξ (g' ξ - (2 * δ) • g a ξ) =
      _ + H a ^ 2 * levelMetricSq g' ξ
    simp only [inner_sub_right, real_inner_smul_right, levelMetricSq]
    norm_num
    ring
  simpa only [levelGapAngularRadius, Function.comp_def, div_eq_mul_inv, one_mul, mul_comm
    ((2 * Real.sqrt (levelMetricSq (g a) (H a • ξ)))⁻¹)] using
    ((Real.hasDerivAt_sqrt hpos.ne').comp a hsq).const_mul (2 * Real.pi)

/-- The drift moments for the extended physical coefficient have constants
fixed on the full time tail. Low moments are uniformly bounded. Higher
moments have the scale loss from the graph jets. -/
theorem exists_graph_global_level_gap_drift_moments
    {t₀ η r R w d : ℝ} {H : ℝ → ℝ} {ψ : ST → ℝ} {N : WithTop ℕ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hH : ∀ a > t₀, H a ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    (hψ : GraphFixedJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ 4 ψ)
    (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    let B := fun i z ↦ graphGlobalDrift t₀ η hr hrR ψ z i
    ∃ C₀ C : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ (∀ n, 0 ≤ C n) ∧
      (∀ n : ℕ, ((n + 2 : ℕ) : WithTop ℕ) ≤ N → ∀ a > t₀ + 2 * η,
        (∫ z, japaneseBracket z ^ n * levelGapDriftDensity B a z) ≤ C₀ n) ∧
      ∀ a > t₀ + 2 * η, ∀ n : ℕ,
        Integrable (fun z ↦ japaneseBracket z ^ n * levelGapDriftDensity B a z) ∧
        (∫ z, japaneseBracket z ^ n * levelGapDriftDensity B a z) ≤
          C n * H a ^ (-(((n + 2 : ℕ) : ℝ) / 2)) := by
  intro B
  have hj (i : Fin 3) := graph_global_metric_level_shift_moments
    hη hr hrR hH hψ₀ hψ hw hd hwlo hdlo 0 (by decide) (Sum.inl i)
  simp only [Sum.elim_inl, graphAdjointTimeJet, ite_true, sub_zero] at hj
  choose C₀ C hC₀ hC hlo hhi _ using hj
  let f (a : ℝ) (n : ℕ) (i : Fin 3) (z : Space) :=
    japaneseBracket z ^ n * ‖𝓕 (fun y ↦ (B i (a, y) : ℂ)) z‖
  have hsum (a : ℝ) (n : ℕ) :
      (fun z ↦ japaneseBracket z ^ n * levelGapDriftDensity B a z) =
        fun z ↦ (2 * Real.pi) * ∑ i, f a n i z := by
    funext z
    simp only [levelGapDriftDensity, f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hfi {a : ℝ} (ha : t₀ + 2 * η < a) (n : ℕ) (i : Fin 3) :
      Integrable (f a n i) := (hhi i a ha n).1
  have hint {a : ℝ} (ha : t₀ + 2 * η < a) (n : ℕ) :
      (∫ z, japaneseBracket z ^ n * levelGapDriftDensity B a z) =
        (2 * Real.pi) * ∑ i, ∫ z, f a n i z := by
    rw [hsum, integral_const_mul, integral_finsetSum]
    exact fun i _ ↦ hfi ha n i
  refine ⟨fun n ↦ (2 * Real.pi) * ∑ i, C₀ i n,
    fun n ↦ (2 * Real.pi) * ∑ i, C i n, ?_, ?_, ?_, ?_⟩
  · intro n
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hC₀ i n)
  · intro n
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hC i n)
  · intro n hn a ha
    rw [hint ha n]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlo i n hn a ha) (by positivity)
  · intro a ha n
    constructor
    · rw [hsum]
      exact (integrable_finsetSum Finset.univ (fun i _ ↦ hfi ha n i)).const_mul _
    · rw [hint ha n]
      change (2 * Real.pi) * (∑ i, ∫ z, f a n i z) ≤
        ((2 * Real.pi) * ∑ i, C i n) * H a ^ (-(((n + 2 : ℕ) : ℝ) / 2))
      calc
        _ ≤ (2 * Real.pi) * ∑ i, C i n * H a ^ (-(((n + 2 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hhi i a ha n).2)
            (by positivity)
        _ = _ := by rw [← Finset.sum_mul]; ring

/-- The real slow-derivative pairing in the physical energy identity splits
into the projected row mass and a higher-order separated contribution. -/
theorem level_gap_slow_block_quadratic_bound
    {S : ℝ → Mat} {χ : ℝ → ℝ} {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    {a l u K C : ℝ} (hH : 0 < H a) (hK : 0 < K) (hC : 1 ≤ C)
    (hχ : ∀ k ∉ Icc l u, χ k = 0)
    (hband : ∀ y ξ, levelGapAngularRadius (g (a, y)) (H a) ξ ∈ Icc l u →
      ξ ∈ annularBand (H a) K C) (y₀ : Space)
    {A : Space → ℝ} (hA : Measurable A) (hi : Integrable A Σ)
    (n : ℕ) (hn : Integrable (fun z ↦ ‖z‖ ^ n * A z) Σ)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²) :
    let q i j := levelGapShiftAmplitude (levelGapSlowEntry S χ g H θ a i j)
      (levelGapSlowEntry S χ g H θ a i j y₀)
    let G := enlargedThresholdProjection C (H a) K
    (∀ i j, Measurable (Function.uncurry (q i j))) →
    (∀ i j z y, ‖q i j z y‖ ≤ A z) →
    (∀ i j v, Q i j v =ᵐ[volume] weylFourierOp Σ (q i j) v) →
    ∀ z : GapL², |inner ℝ z (levelGapWeylBlock Q z)| ≤
      2 * (∫ z, A z ∂Σ) * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) +
      2 * ((K / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * A z ∂Σ)) *
        (H a) ^ n * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
  intro q G hqm hq hQ z
  let D₀ := ∫ z, A z ∂Σ
  let D₁ := (K / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * A z ∂Σ) * (H a) ^ n
  have hb (i j : Fin 2) (v w : L²) :
      let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) K C)
      ‖inner ℂ w (Q i j v)‖ ≤
        (D₀ / 2) * (‖P w‖ ^ 2 + ‖P v‖ ^ 2) + (D₁ / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) := by
    simpa only [D₀, D₁, div_mul_eq_mul_div] using
      level_gap_slow_entry_quadratic_bound hH hK hC hχ hband y₀ i j hA hi n hn
        (hqm i j) (hq i j) (Q i j) (hQ i j) v w
  refine (level_gap_weyl_block_quadratic_bound Q z hb).trans_eq ?_
  dsimp only [D₀, D₁]
  ring

/-- Strict ellipticity bounds the slow logarithmic radial rate by the
corrected metric jet. The bound has no inverse power of the physical scale. -/
theorem abs_deriv_level_gap_angular_radius_slow_le
    {g : ℝ → LevelMetric} {g' : LevelMetric} {H : ℝ → ℝ} {a δ c : ℝ}
    (hg : HasDerivAt g g' a) (hH : HasDerivAt H (-δ * H a) a) (ξ : Space)
    (hc : 0 < c) (hpos : 0 < levelMetricSq (g a) (H a • ξ))
    (hell : c * ‖H a • ξ‖ ^ 2 ≤ levelMetricSq (g a) (H a • ξ)) :
    |deriv (fun t ↦ levelGapAngularRadius (g t) (H t) ξ) a| ≤
      (‖g' - (2 * δ) • g a‖ / (2 * c)) * levelGapAngularRadius (g a) (H a) ξ := by
  let z : Space := H a • ξ
  let b : LevelMetric := g' - (2 * δ) • g a
  let q := levelMetricSq (g a) z
  have hq : 0 < q := hpos
  have hs : 0 < Real.sqrt q := Real.sqrt_pos_of_pos hq
  have hb : |levelMetricSq b z| ≤ ‖b‖ * ‖z‖ ^ 2 := by
    change |inner ℝ z (b z)| ≤ _
    calc
      _ ≤ ‖z‖ * ‖b z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z‖ * (‖b‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (b.le_opNorm z) (norm_nonneg _)
      _ = _ := by ring
  have hz : ‖z‖ ^ 2 ≤ q / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact hell
  rw [(hasDerivAt_level_gap_angular_radius_slow hg hH ξ hpos).deriv]
  change |(2 * Real.pi) * (levelMetricSq b z / (2 * Real.sqrt q))| ≤
    (‖b‖ / (2 * c)) * ((2 * Real.pi) * Real.sqrt q)
  rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    abs_of_pos (mul_pos two_pos hs)]
  calc
    _ ≤ (2 * Real.pi) * ((‖b‖ * (q / c)) / (2 * Real.sqrt q)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (hb.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
        (mul_nonneg two_pos.le hs.le)) (by positivity)
    _ = _ := by
      field_simp [hc.ne', hs.ne']
      rw [Real.sq_sqrt hq.le]

/-- The separated transport row can use an arbitrarily high physical drift
moment. Squaring that moment doubles its loss, which is absorbed by choosing
the order from the active-level count before fixing time. -/
theorem level_gap_transport_moment_separated_sq_le
    {H F₀ F C M D : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {w dw U : Space → ℂ}
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hF : F₀ ≤ F)
    (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • w ξ)) 2 volume)
    (hdw : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    {m : ℕ} (hm : 2 * (levels.card + 3) + 3 ≤ m)
    (hM₀ : 0 ≤ M) (hM : M ≤ D * H ^ (-((m : ℝ) + 3) / 2)) :
    let X := annularTailX levels K Δ F₀ C H w dw
    let Y := annularTailY levels K Δ F₀ C H U
    Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * (H ^ m * M * annularTailMass w dw U) ^ 2 ≤
      8 * D ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) := by
  intro X Y
  have hs := pow_le_pow_left₀ hM₀ hM 2
  have he : (H ^ (-((m : ℝ) + 3) / 2)) ^ (2 : ℕ) =
      H ^ (-(((2 * m : ℕ) : ℝ) + (6 : ℕ)) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]
    congr 1
    push_cast
    ring
  rw [mul_pow, he] at hs
  have hb := level_gap_separated_moment_sq_le hH hsmall hF hΔ hw hdw hU
    (n := 2 * m) (l := 6) (by omega) (sq_nonneg D) hs
  convert hb using 1
  rw [pow_mul]
  ring

/-- Compact physical coefficient slices give measurable drift amplitudes and
the measurable density that bounds their fiberwise increments. -/
theorem measurable_level_gap_physical_drift
    {B : Fin 3 → ℝ × Space → ℝ} {a H : ℝ} (b : Fin 3 → 𝓢(Space, ℂ))
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) :
    Measurable (Function.uncurry (levelScaledGraphDriftAmplitude B a H)) ∧
      Measurable (levelGapDriftDensity B a) := by
  have hf (i : Fin 3) : (fun y ↦ (B i (a, y) : ℂ)) = (b i : Space → ℂ) :=
    funext fun y ↦ (hb i y).symm
  constructor
  · unfold levelScaledGraphDriftAmplitude adjointGraphDriftAmplitude
    simp only [Function.uncurry_def, MeasurableEquiv.symm_apply_apply, hf, ← SchwartzMap.fourier_coe]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact ((𝓕 (b i) : 𝓢(Space, ℂ)).continuous.measurable.comp measurable_fst).mul
      ((Complex.continuous_ofReal.measurable.comp
        ((EuclideanSpace.proj i).continuous.measurable.comp
          (adjointAngularFrequency.measurable.comp measurable_snd))).mul measurable_const)
  · rw [levelGapDriftDensity_eq_projectedTransportDensity b hb]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (𝓕 (b i) : 𝓢(Space, ℂ)).continuous.measurable.norm)

/-- The actual physical Weyl profile has a drift commutator on Schwartz
rows constructed from its two ordered products. Its physical block pairing
costs only projected row mass and the separated shift moment. -/
theorem exists_level_gap_actual_drift_block_quadratic_bound
    {V : ℝ → ℝ} {S₀ : ℝ → Mat} {χ : ℝ → ℝ}
    {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ} {a K C : ℝ}
    (hH : 0 < H a) (hH₁ : H a ≤ 1) (hK : 0 < K) (hC : 1 ≤ C)
    {B : Fin 3 → ℝ × Space → ℝ} (b : Fin 3 → Sc)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) (y₀ : Space)
    {A : Space → ℝ} (hAM : Measurable A) (hA : ∀ z, 0 ≤ A z) (n : ℕ) :
    let q := fun i j ↦ levelGapPhysicalAmplitude V S₀ χ 0 g H θ y₀ i j a
    let d := levelScaledGraphDriftAmplitude B a (H a)
    let M := fun p : Space × Space ↦ A p.1 * levelGapDriftDensity B a p.2 * (1 + sh p) ^ 5
    let G := enlargedThresholdProjection C (H a) K
    (∀ i j, Measurable (Function.uncurry (q i j))) →
    (∀ i j z x, ‖q i j z x‖ ≤ A z) →
    (∀ i j z x y, ‖q i j z x - q i j z y‖ ≤ H a * A z * ‖x - y‖) →
    (∀ i j z x, q i j z x ≠ 0 → x ∈ annularBand (H a) K C) →
    Integrable M (Σ.prod volume) →
    Integrable (fun p ↦ sh p ^ n * M p) (Σ.prod volume) →
    ∃ L : Fin 2 → Fin 2 → L² →L[ℂ] L²,
      (∀ i j (v : Sc), L i j (T (v.toLp 2)) =ᵐ[volume] fun x ↦ ((H a : ℝ) : ℂ)⁻¹ *
        (weylFourierOp Σ (q i j) (weylFourierOp volume d (𝓕 v : Sc)) x -
          weylFourierOp volume d (weylFourierOp Σ (q i j) (𝓕 v : Sc)) x)) ∧
      ∀ z : GapL², |inner ℝ z (levelGapWeylBlock L z)| ≤
        4 * ((2 + 2 * C * K) ^ 4 * ∫ p, M p ∂(Σ.prod volume)) *
          (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) +
        4 * ((K / (2 * C))⁻¹ ^ n * (2 + 2 * C * K) ^ 4 *
          ∫ p, sh p ^ n * M p ∂(Σ.prod volume)) * (H a) ^ n *
          (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
  intro q d M G hqm hq hlip hs hm hn
  obtain ⟨hdM, hDM⟩ := measurable_level_gap_physical_drift (H := H a) b hb
  choose L hL hbound using fun i j ↦ exists_level_gap_physical_drift_quadratic_bound
    hH hH₁ hK hC (hqm i j) hdM hAM hDM hA (hq i j) (hlip i j) (hs i j) n hm hn
  refine ⟨L, fun i j v ↦ ?_, fun z ↦ ?_⟩
  · have hf : T (v.toLp 2 volume) = (𝓕 v : Sc).toLp 2 volume := SchwartzMap.toLp_fourier_eq v
    have hprofile : (T (v.toLp 2 volume) : Space → ℂ) =ᵐ[volume] (𝓕 v : Sc) := by
      rw [hf]
      exact (𝓕 v : Sc).coeFn_toLp two_ne_zero volume
    exact hL i j _ _ hprofile
  · refine (level_gap_weyl_block_quadratic_bound L z hbound).trans_eq ?_
    ring

end NLW
