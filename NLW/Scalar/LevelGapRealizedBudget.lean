module

public import NLW.Scalar.LevelGapPoissonDrift

import all NLW.Scalar.LevelGapActualAnnulus
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelGapDriftSlowBound
import all NLW.Scalar.LevelGapRealizedRows
import all NLW.Scalar.LevelGapPoissonDrift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common budget for the realized lower Fourier rows -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

private theorem cutoff_jet_covector_increments
    {H : ℝ} {q : Space → ℂ} {A : ℝ}
    (hq : ContDiff ℝ 3 q)
    (hJ : ∀ ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j q ξ‖ ≤ A * H ^ j) :
    (∀ ξ, ‖q ξ‖ ≤ A) ∧ (∀ ξ, ‖fderiv ℝ q ξ‖ ≤ H * A) ∧
      (∀ ξ η, ‖q ξ - q η‖ ≤ H * A * ‖ξ - η‖) ∧
      (∀ ξ η, ‖fderiv ℝ q ξ - fderiv ℝ q η‖ ≤ H ^ 2 * A * ‖ξ - η‖) := by
  have h₀ (ξ : Space) : ‖q ξ‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hJ ξ 0 (by decide)
  have h₁ (ξ : Space) : ‖fderiv ℝ q ξ‖ ≤ H * A := by
    simpa only [norm_iteratedFDeriv_one, pow_one, mul_comm A H] using hJ ξ 1 (by decide)
  refine ⟨h₀, h₁, ?_, ?_⟩
  · intro ξ η
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ convex_univ (mem_univ η) (mem_univ ξ)
    · exact fun y _ ↦ hq.differentiable (by decide) y
    · exact fun y _ ↦ h₁ y
  · intro ξ η
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ convex_univ (mem_univ η) (mem_univ ξ)
    · exact fun y _ ↦ (hq.fderiv_right (m := 1) (by decide)).differentiable (by decide) y
    · intro y _
      simpa only [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, mul_comm A (H ^ 2)]
        using hJ y 2 (by decide)

private theorem integrable_smaller_realized_shift_moment
    {μ : Measure Space} {A : Space → ℝ} (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    {p q : ℕ} (hpq : p ≤ q) (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ q) μ) :
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ p) μ :=
  hAi.mono_nonneg (hAm.mul ((measurable_const.add continuous_norm.measurable).pow_const p)).aestronglyMeasurable
    (.of_forall fun z ↦ mul_nonneg (hA z) (by positivity))
    (.of_forall fun z ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) hpq) (hA z))

private theorem realized_gap_drift_covector_jet
    {B : Fin 3 → ST → ℝ} {a H : ℝ} (hH : 0 ≤ H)
    (b : Fin 3 → Sc) (hb : ∀ j y, b j y = (B j (a, y) : ℂ)) :
    let d := levelScaledGraphDriftAmplitude B a H
    let D := levelGapDriftDensity B a
    Measurable (fun p : Space × Space ↦ fderiv ℝ (d p.1) p.2) ∧
    (∀ z, ContDiff ℝ 3 (d z)) ∧
    (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (d z) ξ‖ ≤
      D z * H ^ j * (1 + H * ‖ξ‖ + H * ‖z‖)) := by
  intro d D
  let V (j : Fin 3) : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((EuclideanSpace.proj j).comp ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space))
  let L (z : Space) : Space →L[ℝ] ℂ :=
    ∑ j, (((H : ℂ) * (𝓕 (b j) : Sc) z) * Complex.I) • V j
  have hL (z : Space) : (L z : Space → ℂ) = d z := by
    funext ξ
    have hf (j : Fin 3) : (fun y ↦ (B j (a, y) : ℂ)) = (b j : Space → ℂ) :=
      funext fun y ↦ (hb j y).symm
    change (ContinuousLinearMap.apply ℝ ℂ ξ) (∑ j, (((H : ℂ) * (𝓕 (b j) : Sc) z) * Complex.I) • V j) =
      d z ξ
    rw [map_sum]
    simp only [d, levelScaledGraphDriftAmplitude_eq_sum, hf, ← SchwartzMap.fourier_coe,
      ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, V,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
      adjointAngularFrequency_apply]
    apply Finset.sum_congr rfl
    intro i _
    change _ * (↑(((2 * Real.pi : ℝ) • ξ) i) : ℂ) = _
    ring
  have hder (z ξ : Space) : fderiv ℝ (d z) ξ = L z := by rw [← hL z, (L z).fderiv]
  have hLmeas : Measurable L := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact (((measurable_const.mul (𝓕 (b j) : Sc).continuous.measurable).mul measurable_const).smul
      measurable_const)
  have hD (z : Space) : 0 ≤ D z := by dsimp only [D, levelGapDriftDensity]; positivity
  have hdz (z : Space) : d z 0 = 0 := by rw [← hL z, map_zero]
  have hl (z ξ : Space) : ‖L z ξ‖ ≤ (H * D z) * ‖ξ‖ := by
    rw [hL z]
    have hh : ‖d z ξ - d z 0‖ ≤ H * D z * ‖ξ - 0‖ :=
      norm_levelScaledGraphDriftAmplitude_sub_le B a hH z ξ 0
    simpa only [hdz, sub_zero] using hh
  refine ⟨?_, fun z ↦ hL z ▸ (L z).contDiff, ?_⟩
  · simp only [hder]
    exact hLmeas.comp measurable_fst
  · intro z ξ j hj
    have hr : 0 ≤ 1 + H * ‖ξ‖ + H * ‖z‖ := by positivity
    obtain rfl | j := j
    · rw [norm_iteratedFDeriv_zero, ← hL z, pow_zero, mul_one]
      refine (hl z ξ).trans ?_
      have h := mul_le_mul_of_nonneg_left
        (show H * ‖ξ‖ ≤ 1 + H * ‖ξ‖ + H * ‖z‖ by linarith [mul_nonneg hH (norm_nonneg z)]) (hD z)
      exact (le_of_eq (by ring)).trans h
    obtain rfl | j := j
    · rw [norm_iteratedFDeriv_one, hder, pow_one]
      exact ((L z).opNorm_le_bound (mul_nonneg hH (hD z)) (hl z)).trans
        ((le_of_eq (mul_comm _ _)).trans
          (le_mul_of_one_le_right (mul_nonneg (hD z) hH)
            (by linarith [mul_nonneg hH (norm_nonneg z), mul_nonneg hH (norm_nonneg ξ)])))
    rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ (d z) = fun _ : Space ↦ L z := funext fun x ↦ hder z x
    rw [he, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (hD z) (pow_nonneg hH _)) hr

private theorem level_gap_midpoint_product_swap
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] (q d : Space → Space → ℂ)
    (v : Space → ℂ) (ξ : Space) :
    weylPairIntegral μ ν (fun p x ↦ q p.1 x * d p.2 x) v ξ =
      weylPairIntegral ν μ (fun p x ↦ d p.1 x * q p.2 x) v ξ := by
  unfold weylPairIntegral
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, mul_comm (d _ _)]

/-- The five lower midpoint rows of the free graph commutator have a single
local norm budget and a single separated budget at each active count.
The budgets are fixed before choosing the time or the test slices. -/
theorem exists_realized_gap_five_row_budget
    {H : ℝ → ℝ} (hH : ∀ t, 0 < H t) (hHs : ContDiff ℝ ∞ H)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    {K widths : ℕ → ℝ} (i : ℕ) {c M C : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < widths i)
    (hEll : ∀ (a : ℝ) (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
      (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2)
    (x₀ : Space) {Lq Ld Lf : ℝ} (hLq : 0 ≤ Lq) (hLd : 0 ≤ Ld) (hLf : 0 ≤ Lf)
    (Uq Ud Uf : ℕ → ℝ) (hUq : ∀ n, 0 ≤ Uq n) (hUd : ∀ n, 0 ≤ Ud n) :
    ∃ L ≥ (0 : ℝ), ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
    ∀ a, H a ≤ 1 → ∀ {B : Fin 3 → ST → ℝ} (b : Fin 3 → Sc)
      (_hb : ∀ j y, b j y = (B j (a, y) : ℂ)) (s st : Sc)
      {ν : Measure Space} [SFinite ν] (f : Space → Space → ℂ) (A Af : Space → ℝ),
    let lo := levelTransitionLo K widths i
    let hi := levelTransitionHi K widths i
    let q := levelMetricComplementWeylAmplitude H g lo hi a x₀
    let q₁ := levelMetricComplementTimeJetAmplitude H g lo hi a x₀ 1
    let d := levelScaledGraphDriftAmplitude B a (H a)
    let Ad := levelGapDriftDensity B a
    Measurable A → Measurable Af → (∀ z, 0 ≤ A z) → (∀ z, 0 ≤ Af z) →
    Measurable (Function.uncurry q₁) → Measurable (Function.uncurry f) →
    Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2) →
    Measurable (fun p : Space × Space ↦ fderiv ℝ (f p.1) p.2) →
    (∀ z, ContDiff ℝ 3 (q z)) → (∀ z, ContDiff ℝ 3 (q₁ z)) → (∀ z, ContDiff ℝ 3 (f z)) →
    (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (q z) ξ‖ ≤ A z * H a ^ j) →
    (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (q₁ z) ξ‖ ≤ A z * H a ^ j) →
    (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (f z) ξ‖ ≤
      Af z * H a ^ j * (1 + H a * ‖ξ‖ + H a * ‖z‖) ^ 2) →
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
    Integrable (fun z ↦ Ad z * (1 + ‖z‖) ^ 5) volume →
    Integrable (fun z ↦ Af z * (1 + ‖z‖) ^ 5) ν →
    (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lq →
    (∫ z, Ad z * (1 + ‖z‖) ^ 5) ≤ Ld →
    (∫ z, Af z * (1 + ‖z‖) ^ 5 ∂ν) ≤ Lf →
    ∀ n : ℕ,
    let m := 2 * (2 * n + 25)
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (m + 5)) Σ →
    Integrable (fun z ↦ Ad z * (1 + ‖z‖) ^ (m + 5)) volume →
    Integrable (fun z ↦ Af z * (1 + ‖z‖) ^ (m + 5)) ν →
    (∫ z, A z * (1 + ‖z‖) ^ (m + 5) ∂Σ) ≤ Uq n * (H a)⁻¹ ^ (2 * n + 25 + 6) →
    (∫ z, Ad z * (1 + ‖z‖) ^ (m + 5)) ≤ Ud n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
    (∫ z, Af z * (1 + ‖z‖) ^ (m + 5) ∂ν) ≤ Uf n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
    let sd := adjointSpatialDriftSlice b s
    let s₁ : Sc := ((H a : ℂ)⁻¹) • s
    let s₂ := st + sd
    let w₁ : Sc := 𝓕 s₁
    let w₂ : Sc := 𝓕 s₂
    let Z : Fin 5 → L² := ![T (s₁.toLp 2 volume), T (sd.toLp 2 volume),
      T (s₁.toLp 2 volume), T (s₁.toLp 2 volume), T (s₂.toLp 2 volume)]
    let Qj := weylFourierOp Σ q₁
    let Dd := weylFourierOp volume d
    let pD := levelScaledWeylPoissonAmplitude (H a) q d
    let cj (μ : Measure Space) [SFinite μ] (p : Space → Space → ℂ) (u : Space → ℂ) :=
      fun ξ ↦ (H a : ℂ)⁻¹ * (weylFourierOp Σ q (weylFourierOp μ p u) ξ -
        weylFourierOp μ p (weylFourierOp Σ q u) ξ) -
          weylPairIntegral Σ μ (levelScaledWeylPoissonAmplitude (H a) q p) u ξ
    let jetDrift := weylPairIntegral Σ volume (fun p ξ ↦ q₁ p.1 ξ * d p.2 ξ) w₁
    let driftJet := weylPairIntegral volume Σ (fun p ξ ↦ d p.1 ξ * q₁ p.2 ξ) w₁
    let poissonDrift := levelMidpointShiftIntegral ((Σ.prod volume).prod volume)
      (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
      (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) w₁
    let e : Fin 5 → Space → ℂ := ![
      fun ξ ↦ 2 * (Qj (Dd w₁) ξ - weylPairIntegral Σ volume pD (Dd w₁) ξ) -
        2 * (jetDrift ξ - poissonDrift ξ),
      cj volume d (Dd w₁), fun ξ ↦ Dd (Qj w₁) ξ - driftJet ξ, cj ν f w₁, cj volume d w₂]
    ∃ R E : Fin 5 → L² →L[ℂ] L²,
      (∀ k, ‖R k‖ ≤ H a * L) ∧ (∀ k, ‖E k‖ ≤ D n * H a ^ (2 * n + 20)) ∧
      (∀ k, e k =ᵐ[volume] (R k (P (Z k)) + E k (Z k) : L²)) ∧
      ∀ {A' widths' : ℕ → ℝ} (_ht : ∀ k, 0 < widths' k) (_hA' : ∀ k, 0 ≤ A' k)
        (hs : Tendsto (fun k ↦ A' k - Real.sqrt (A' k)) atTop atTop)
        {h δ : ℝ} (_hC' : 1 ≤ C) (_hK' : ∀ k, 2 < K k / C)
        (_hsep : ∀ k l, k < l → 2 * C ^ 2 * K k < K l)
        (_hh : 0 < h) (_hh₁ : h ≤ 1) (_hδ : 0 ≤ δ) (_ha : 0 ≤ a)
        (_hlog : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
        (γ : ℝ) (j : ℕ) (_hij : i ≤ j) {v : ScalarCoordinates 3 → ℂ}
        (U : Sc) (_hB : ∀ k, ContDiff ℝ ∞ (B k)) (_hv : ContDiff ℝ ∞ v)
        (_hsv : ∀ y, s y = v (scalarSliceMap a y))
        (_hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y))
        {r : ℝ} (_hr : r ∈ Icc (0 : ℝ) 1),
        let J := sourceActiveLevels (fun k ↦ A' k - Real.sqrt (A' k)) hs a
        let F := smoothLevel γ (δ / 32) A' widths' j a
        let Δ := fun k ↦ smoothStageIncrement A' widths' δ k a
        let X := annularTailX J K Δ (γ * a) C (H a) (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
        let Y := annularTailY J K Δ (γ * a) C (H a) (T (U.toLp 2 volume))
        let ρ := H a ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
        let M' := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
        let m' := n + 5 + (n + 8)
        let N := (K i / (2 * C) / 2)⁻¹ ^ m' *
          (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m' + 1)) * H a ^ (n + 8)
        let Dproj := 48 * (1 + M' ^ 2) + 24 * N ^ 2
        let Dfar := 32 * (1 + M') ^ 2
        let error := fun ξ ↦ e 0 ξ - 2 * e 1 ξ - 2 * e 2 ξ + e 3 ξ + 2 * e 4 ξ
        sourceScheduleScale h δ a = H a → n = J.card →
        ∃ w : L², error =ᵐ[volume] w ∧ MemLp error 2 volume ∧
          ‖(r * Real.exp (-F)) • w‖ ^ 2 ≤
            (128 * (L ^ 2 * (10 * Dproj) + (D n) ^ 2 * Dfar)) * ρ := by
  obtain ⟨ρj, hρj, hjet⟩ := exists_realized_gap_time_jet_drift_remainder_rows
    hH hHs.continuous i hc hM hcM hC hK hw hEll
  obtain ⟨ρp, hρp, hpois⟩ := exists_realized_gap_poisson_drift_remainder_rows
    hH hHs hg i hc hM hcM hC hK hw hEll
  obtain ⟨ρc, hρc, hcubic⟩ := exists_realized_gap_differential_cubic_rows
    hHs hg i hc hM hcM hC hK hw x₀
  let k₀ := levelTransitionHi K widths i / Real.sqrt c
  obtain ⟨hlo₀, hlo₁, hhi, _, _⟩ := levelTransition_bounds (zero_lt_one.trans_le hK) hw
  have hk₀ : 0 ≤ k₀ := div_nonneg
    (((half_pos (zero_lt_one.trans_le hK)).le.trans hlo₀.le).trans (hlo₁.trans hhi).le) (Real.sqrt_nonneg _)
  let Lj := 2 * (1 + k₀) * Lq * Ld
  let Lp₀ := 3 * (2 + k₀) ^ 2 * Lq * Ld ^ 2
  let Lcd := 8 * (3 + k₀) ^ (1 : ℕ) * Lq * Ld
  let Lcf := 8 * (3 + k₀) ^ (2 : ℕ) * Lq * Lf
  let L := max (2 * (Lj + Lp₀)) (max Lj (max Lcd Lcf))
  let J (n : ℕ) := (2 : ℝ) ^ (2 * (2 * n + 25)) *
    ((1 + k₀) * (Uq n * Ld + Lq * Ud n)) * ρj⁻¹ ^ (2 * (2 * n + 25))
  let P₀ (n : ℕ) := (3 : ℝ) ^ (2 * (2 * n + 25)) *
    ((2 + k₀) ^ 2 * (Uq n * Ld ^ 2 + 2 * Lq * Ld * Ud n)) * ρp⁻¹ ^ (2 * (2 * n + 25))
  let Cd (n : ℕ) := (2 : ℝ) ^ (2 * (2 * n + 25)) *
    ((8 * (3 + k₀) ^ (1 : ℕ)) * (Uq n * Ld + Lq * Ud n)) * ρc⁻¹ ^ (2 * (2 * n + 25))
  let Cf (n : ℕ) := (2 : ℝ) ^ (2 * (2 * n + 25)) *
    ((8 * (3 + k₀) ^ (2 : ℕ)) * (Uq n * Lf + Lq * Uf n)) * ρc⁻¹ ^ (2 * (2 * n + 25))
  let D n := max (2 * (J n + P₀ n)) (max (J n) (max (Cd n) (Cf n)))
  have hLj : 0 ≤ Lj := by dsimp only [Lj]; positivity
  have hLp₀ : 0 ≤ Lp₀ := by dsimp only [Lp₀]; positivity
  have hLcd : 0 ≤ Lcd := by dsimp only [Lcd]; positivity
  have hLcf : 0 ≤ Lcf := by dsimp only [Lcf]; positivity
  have hD (n : ℕ) : 0 ≤ D n := by
    have huq := hUq n
    have hud := hUd n
    exact (show 0 ≤ 2 * (J n + P₀ n) by dsimp only [J, P₀]; positivity).trans (le_max_left _ _)
  have hL : 0 ≤ L :=
    (mul_nonneg (by norm_num) (add_nonneg hLj hLp₀)).trans (le_max_left _ _)
  refine ⟨L, hL, D, hD, ?_⟩
  intro a hHa B b hb s st ν hν f A Af lo hi q q₁ d Ad hAm hAfm hA hAf hq₁m hfm hqd hfd
    hq₃ hq₁₃ hf₃ hqJ hq₁J hfJ hAi hAdi hAfi hAlo hAdlo hAflo n m hAhi hAdhi hAfhi hAup hAdup
    hAfup P sd s₁ s₂ w₁ w₂ Z Qj Dd pD cj jetDrift driftJet poissonDrift e
  have hHp := hH a
  have hqm : Measurable (Function.uncurry q) := measurable_scheduled_metric_amplitude hHs hg lo hi a x₀
  have hAd (z : Space) : 0 ≤ Ad z := by dsimp only [Ad, levelGapDriftDensity]; positivity
  obtain ⟨hdm, hAdm⟩ := measurable_level_gap_physical_drift (H := H a) b hb
  obtain ⟨hdd, hd₃, hdJ⟩ := realized_gap_drift_covector_jet hHp.le b hb
  have hq₀ (z ξ : Space) := (cutoff_jet_covector_increments (hq₃ z) (hqJ z)).1 ξ
  have hqf (z ξ : Space) := (cutoff_jet_covector_increments (hq₃ z) (hqJ z)).2.1 ξ
  have hql (z ξ η : Space) := (cutoff_jet_covector_increments (hq₃ z) (hqJ z)).2.2.1 ξ η
  have hqfl (z ξ η : Space) := (cutoff_jet_covector_increments (hq₃ z) (hqJ z)).2.2.2 ξ η
  have hj₀ (z ξ : Space) := (cutoff_jet_covector_increments (hq₁₃ z) (hq₁J z)).1 ξ
  have hjl (z ξ η : Space) := (cutoff_jet_covector_increments (hq₁₃ z) (hq₁J z)).2.2.1 ξ η
  have hAdup' : (∫ z, Ad z * (1 + ‖z‖) ^ (m + 5)) ≤
      Ud n * (H a)⁻¹ ^ (2 * n + 25 + 6) := by
    refine hAdup.trans (mul_le_mul_of_nonneg_left ?_ (hUd n))
    exact pow_le_pow_right₀ (one_le_inv₀ hHp |>.2 hHa) (by omega)
  obtain ⟨Rr, Er, hRr, hEr, har, hlr⟩ := hjet a hHa x₀ hq₁m b hb A hAm hA hj₀ hjl
    hAi hAdi n hAhi hAdhi hAlo hAdlo hAup hAdup' (ε := 1) (by norm_num)
  obtain ⟨Rl, El, hRl, hEl, hal, hll⟩ := hjet a hHa x₀ hq₁m b hb A hAm hA hj₀ hjl
    hAi hAdi n hAhi hAdhi hAlo hAdlo hAup hAdup' (ε := -1) (by norm_num)
  obtain ⟨Rp, Ep, hRp, hEp, hlp, hap⟩ := hpois a hHa x₀ hqd b hb A hAm hA hq₀ hql hqf hqfl
    hAi hAdi n hAhi hAdhi hAlo hAdlo hAup hAdup'
  have hdJ' (z ξ : Space) (j : ℕ) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j (d z) ξ‖ ≤ Ad z * H a ^ j * (1 + H a * ‖ξ‖ + H a * ‖z‖) ^ (1 : ℕ) := by
    simpa only [pow_one] using hdJ z ξ j hj
  obtain ⟨Rd, Ed, hRd, hEd, had, hld⟩ := hcubic a hHp hHa (hEll a) (ν := volume) (f := d)
    (l := 1) (by decide) hdm hqd hdd hAm hAdm hA hAd hq₃ hd₃ hqJ hdJ'
    hAi hAdi n hAhi hAdhi hAlo hAdlo hAup hAdup
  obtain ⟨Rf, Ef, hRf, hEf, haf, hlf⟩ := hcubic a hHp hHa (hEll a) (ν := ν) (f := f)
    (l := 2) (by decide) hfm hqd hfd hAm hAfm hA hAf hq₃ hf₃ hqJ hfJ
    hAi hAfi n hAhi hAfhi hAlo hAflo hAup hAfup
  obtain ⟨hv₁, hvd, hv₂, hDd⟩ := realized_gap_ordered_schwartz_input_representatives B a (H a)
    hHp.ne' b hb s st
  let v₁ := T (s₁.toLp 2 volume)
  let vd := T (sd.toLp 2 volume)
  let v₂ := T (s₂.toLp 2 volume)
  let wd : Sc := 𝓕 sd
  have hPd (v : L²) : P v =ᵐ[volume]
      (enlargedAnnularBand (H a) (K i) (C / 2)).indicator (⇑v) :=
    levelGapFrequencyProjection_ae _ _
  let Rj (ε : ℝ) := if ε = 1 then Rr else Rl
  let Ej (ε : ℝ) := if ε = 1 then Er else El
  have hJrep := realized_gap_time_jet_schwartz_remainders hHp hHa b hb A hA w₁ v₁ hv₁ Rj Ej
    hq₁m hj₀
    (by simpa only [pow_one] using (integrable_smaller_realized_shift_moment hAm hA
      (by decide : 1 ≤ 5) hAi))
    (by simpa only [pow_one] using (integrable_smaller_realized_shift_moment hAdm hAd
      (by decide : 1 ≤ 5) hAdi))
    (by
      intro ε hε
      rcases (mem_insert_iff.mp hε) with h | h
      · subst ε
        simpa only [Rj, Ej, ite_eq_left rfl] using har v₁
      · have hh : ε = -1 := mem_singleton_iff.mp h
        subst ε
        have hneg : (-1 : ℝ) ≠ 1 := by norm_num
        simpa only [Rj, Ej, ite_eq_right hneg] using hal v₁)
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  have hjR := hJrep.1
  have hjL := hJrep.2
  simp only [Rj, Ej, ite_eq_left rfl] at hjR
  simp only [Rj, Ej, ite_eq_right hneg] at hjL
  obtain ⟨R₀, E₀, hR₀, hE₀, ha₀, _⟩ := realized_gap_first_free_row_remainder
    (H := H a) (K := K i) (C := C / 2) w₁ v₁ Rr Er Rp Ep hlr hlp hjR (hap w₁ v₁ hv₁)
  have ha₂ : e 2 =ᵐ[volume] (Rl (P v₁) + El v₁ : L²) := by
    rw [← hll v₁ (P v₁) (hPd v₁)]
    filter_upwards [hjL] with ξ hξ
    change Dd (Qj w₁) ξ - driftJet ξ = _
    change Dd (Qj w₁) ξ = jetDrift ξ + _ at hξ
    have hswap : jetDrift ξ = driftJet ξ := level_gap_midpoint_product_swap q₁ d w₁ ξ
    rw [hξ, hswap]
    ring
  have hflat (z ξ : Space) : ‖f z ξ‖ ≤ Af z * (1 + ‖ξ‖ + ‖z‖) ^ 2 := by
    have h := hfJ z ξ 0 (by decide)
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg ξ) hHa))
        (mul_le_of_le_one_left (norm_nonneg z) hHa)) _) (hAf z))
  have hflat₁ (z ξ : Space) : ‖fderiv ℝ (f z) ξ‖ ≤ Af z * (1 + ‖ξ‖ + ‖z‖) ^ 2 := by
    have h := hfJ z ξ 1 (by decide)
    simp only [norm_iteratedFDeriv_one, pow_one] at h
    exact h.trans (mul_le_mul (mul_le_of_le_one_right (hAf z) hHa)
      (pow_le_pow_left₀ (by positivity) (add_le_add
        (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg ξ) hHa))
        (mul_le_of_le_one_left (norm_nonneg z) hHa)) _) (by positivity) (hAf z))
  have hdflat (z ξ : Space) (j : ℕ) (hj : j ≤ 1) :
      ‖iteratedFDeriv ℝ j (d z) ξ‖ ≤ Ad z * (1 + ‖ξ‖ + ‖z‖) ^ 2 := by
    have hh : H a ^ j ≤ 1 := pow_le_one₀ hHp.le hHa
    have hR : 1 + H a * ‖ξ‖ + H a * ‖z‖ ≤ 1 + ‖ξ‖ + ‖z‖ :=
      add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg ξ) hHa))
        (mul_le_of_le_one_left (norm_nonneg z) hHa)
    exact (hdJ z ξ j (hj.trans (by decide))).trans
      (mul_le_mul (mul_le_of_le_one_right (hAd z) hh)
        (hR.trans (by nlinarith only [sq_nonneg (‖ξ‖ + ‖z‖), norm_nonneg ξ, norm_nonneg z]))
        (by positivity) (hAd z))
  have hd₀ (z ξ : Space) : ‖d z ξ‖ ≤ Ad z * (1 + ‖ξ‖ + ‖z‖) ^ 2 := by
    simpa only [norm_iteratedFDeriv_zero] using hdflat z ξ 0 (by decide)
  have hd₁ (z ξ : Space) : ‖fderiv ℝ (d z) ξ‖ ≤ Ad z * (1 + ‖ξ‖ + ‖z‖) ^ 2 := by
    simpa only [norm_iteratedFDeriv_one] using hdflat z ξ 1 le_rfl
  have hq₁' (z ξ : Space) : ‖fderiv ℝ (q z) ξ‖ ≤ A z :=
    (hqf z ξ).trans (mul_le_of_le_one_left (hA z) hHa)
  have hcD (v : Sc) (u : L²) (hu : u =ᵐ[volume] (v : Space → ℂ)) :
      cj volume d v =ᵐ[volume] (Rd (P u) + Ed u : L²) := by
    rw [← hld u (P u) (hPd u)]
    exact realized_gap_differential_cubic_schwartz_remainder d hA hAd v u hu Rd Ed
      hqm hdm hqd hdd hq₀ hq₁' hd₀ hd₁
      (integrable_smaller_realized_shift_moment hAm hA (by decide : 2 ≤ 5) hAi)
      (integrable_smaller_realized_shift_moment hAm hA (by decide : 3 ≤ 5) hAi)
      (integrable_smaller_realized_shift_moment hAdm hAd (by decide : 2 ≤ 5) hAdi)
      (integrable_smaller_realized_shift_moment hAdm hAd (by decide : 3 ≤ 5) hAdi) (had u)
  have hcF : cj ν f w₁ =ᵐ[volume] (Rf (P v₁) + Ef v₁ : L²) := by
    rw [← hlf v₁ (P v₁) (hPd v₁)]
    exact realized_gap_differential_cubic_schwartz_remainder f hA hAf w₁ v₁ hv₁ Rf Ef
      hqm hfm hqd hfd hq₀ hq₁' hflat hflat₁
      (integrable_smaller_realized_shift_moment hAm hA (by decide : 2 ≤ 5) hAi)
      (integrable_smaller_realized_shift_moment hAm hA (by decide : 3 ≤ 5) hAi)
      (integrable_smaller_realized_shift_moment hAfm hAf (by decide : 2 ≤ 5) hAfi)
      (integrable_smaller_realized_shift_moment hAfm hAf (by decide : 3 ≤ 5) hAfi) (haf v₁)
  have ha₁ : e 1 =ᵐ[volume] (Rd (P vd) + Ed vd : L²) := by
    change cj volume d (Dd w₁) =ᵐ[volume] _
    rw [show Dd w₁ = (wd : Space → ℂ) from hDd]
    exact hcD wd vd hvd
  have he₀' : ‖E₀‖ ≤ (2 * (J n + P₀ n)) * H a ^ (2 * n + 20) := by
    have h₁ : ‖Er‖ ≤ J n * H a ^ (2 * n + 20) := hEr
    have h₂ : ‖Ep‖ ≤ P₀ n * H a ^ (2 * n + 20) := hEp
    exact (hE₀.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))).trans_eq (by ring)
  have hr₀' : ‖R₀‖ ≤ H a * (2 * (Lj + Lp₀)) := by
    have h₁ : ‖Rr‖ ≤ H a * Lj := hRr
    have h₂ : ‖Rp‖ ≤ H a * Lp₀ := hRp
    exact (hR₀.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))).trans_eq (by ring)
  have hcsmall : H a ^ 2 / 3 ≤ H a :=
    (div_le_self (sq_nonneg _) (by norm_num)).trans (by rw [pow_two]; exact mul_le_of_le_one_right hHp.le hHa)
  have hrD : ‖Rd‖ ≤ H a * Lcd := hRd.trans (mul_le_mul_of_nonneg_right hcsmall hLcd)
  have hrF : ‖Rf‖ ≤ H a * Lcf := hRf.trans (mul_le_mul_of_nonneg_right hcsmall hLcf)
  let R : Fin 5 → L² →L[ℂ] L² := ![R₀, Rd, Rl, Rf, Rd]
  let E : Fin 5 → L² →L[ℂ] L² := ![E₀, Ed, El, Ef, Ed]
  have hRall (k : Fin 5) : ‖R k‖ ≤ H a * L := by
    have h₀ : 2 * (Lj + Lp₀) ≤ L := le_max_left _ _
    have hj : Lj ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hd : Lcd ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hf : Lcf ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    fin_cases k
    · exact hr₀'.trans (mul_le_mul_of_nonneg_left h₀ hHp.le)
    · exact hrD.trans (mul_le_mul_of_nonneg_left hd hHp.le)
    · exact hRl.trans (mul_le_mul_of_nonneg_left hj hHp.le)
    · exact hrF.trans (mul_le_mul_of_nonneg_left hf hHp.le)
    · exact hrD.trans (mul_le_mul_of_nonneg_left hd hHp.le)
  have hEall (k : Fin 5) : ‖E k‖ ≤ D n * H a ^ (2 * n + 20) := by
    have h₀ : 2 * (J n + P₀ n) ≤ D n := le_max_left _ _
    have hj : J n ≤ D n := (le_max_left _ _).trans (le_max_right _ _)
    have hd : Cd n ≤ D n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hf : Cf n ≤ D n := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hpow := pow_nonneg hHp.le (2 * n + 20)
    fin_cases k
    · exact he₀'.trans (mul_le_mul_of_nonneg_right h₀ hpow)
    · exact hEd.trans (mul_le_mul_of_nonneg_right hd hpow)
    · exact hEl.trans (mul_le_mul_of_nonneg_right hj hpow)
    · exact hEf.trans (mul_le_mul_of_nonneg_right hf hpow)
    · exact hEd.trans (mul_le_mul_of_nonneg_right hd hpow)
  have hAe (k : Fin 5) : e k =ᵐ[volume] (R k (P (Z k)) + E k (Z k) : L²) := by
    fin_cases k
    · exact ha₀
    · exact ha₁
    · exact ha₂
    · exact hcF
    · exact hcD w₂ v₂ hv₂
  refine ⟨R, E, hRall, hEall, hAe, ?_⟩
  intro A' widths' ht hA' hs h δ hC' hK' hsep hh hh₁ hδ ha hlog γ j hij v U hB hv hsv hst
    r hr J' F Δ X Y ρ M' m' N Dproj Dfar error hScale hn
  have hn' : n = (sourceActiveLevels (fun k ↦ A' k - Real.sqrt (A' k)) hs a).card := hn
  have hbound := scheduled_gap_lower_schwartz_rows_sq_le ht hA' hs hC' hK' hsep
    hh hh₁ hδ ha hlog γ i j hij b s st U hB hv hb hsv hst hr hL (hD n) R E e
  have h := hbound
    (by simpa only [hScale] using hRall)
    (by simpa only [hScale, ← hn'] using hEall)
    (by simpa only [hScale] using hAe)
  simpa only [hScale, ← hn', error, F, Dproj, Dfar, N, m', M', ρ, X, Y, Δ, J'] using h

/-- The annular mass of the three Schwartz slices equals the exact
scheduled source density. In particular the displacement term uses the
uncut physical test at index zero. -/
theorem realized_gap_schwartz_annular_density_eq
    {A widths K : ℕ → ℝ} (hs : Tendsto (fun k ↦ A k - Real.sqrt (A k)) atTop atTop)
    (ht : ∀ k, 0 < widths k) (hA : ∀ k, 0 ≤ A k)
    {h δ a γ C bphys : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (kernels : ℕ → ST × Space → ℝ) (s st U : Sc)
    (hs₁ : ∀ y, s y = (w (a, y) : ℂ))
    (hst : ∀ y, st y = (physicalLevelTimeDerivative w (a, y) : ℂ))
    (hU : ∀ y, U y = (physicalLevelOperator B g V bphys w (a, y) : ℂ)) :
    let H := sourceScheduleScale h δ a
    let J := sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs a
    let Δ := fun k ↦ smoothStageIncrement A widths δ k a
    let q := physicalLevelTestPairs (sourceScheduleScale h δ) A kernels w
    let X := lpNorm (levelWeightedOutput (levelDelayLog h δ a)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume
    let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs widths K γ h δ C (a, ξ))⁻¹ •
      weightedLevelTestFourier (physicalLevelOperator B g V bphys w) (a, ξ)) 2 volume
    X = annularTailX J K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume)) ∧
    Y = annularTailY J K Δ (γ * a) C H (T (U.toLp 2 volume)) := by
  intro H J Δ q X Y
  have hsF := ae_fourier_scheduled_schwartz_slice s hs₁
  have hstF := ae_fourier_scheduled_schwartz_slice st hst
  have hUF := ae_fourier_scheduled_schwartz_slice U hU
  have hsrc := (physical_gap_scheduled_source_slice_norms (K := K) (width := fun _ ↦ 1)
    (γ := γ) (C := C) (r := 1) (b := bphys) hs ht hA hh hh₁ hδ ha hB hg hV hw hwc).2.2.2
  constructor
  · have hq₀ : q 0 a = levelIdentityPair H
        (fun ξ ↦ weightedLevelTestFourier w (a, ξ))
        (fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)) :=
      physicalLevelTestPairs_zero_eq_identity (sourceScheduleScale h δ) A kernels w a
    have he := physicalLevelTestPairs_zero_eq_identity (sourceScheduleScale h δ) A
      (levelPhysicalCutoffKernels 1 (sourceScheduleScale h δ) g
        (levelTransitionLo K (fun _ ↦ 1)) (levelTransitionHi K (fun _ ↦ 1))) w a
    unfold X
    rw [hq₀, ← he, hsrc.1]
    unfold annularTailX
    have h₁ : (fun ξ ↦ annularTailPlus J K Δ (γ * a) C H ξ • (japaneseBracket ξ • T (s.toLp 2 volume) ξ))
        =ᵐ[volume] fun ξ ↦ annularTailPlus J K Δ (γ * a) C H ξ •
          (japaneseBracket ξ • weightedLevelTestFourier w (a, ξ)) := by
      filter_upwards [hsF] with ξ hξ
      rw [hξ]
    have h₂ : (fun ξ ↦ annularTailVelocity J K Δ (γ * a) C H ξ • T (st.toLp 2 volume) ξ)
        =ᵐ[volume] fun ξ ↦ annularTailVelocity J K Δ (γ * a) C H ξ •
          weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ) := by
      filter_upwards [hstF] with ξ hξ
      rw [hξ]
    have h₁N := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) h₁.symm)
    have h₂N := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) h₂.symm)
    change lpNorm _ 2 volume = lpNorm _ 2 volume at h₁N h₂N
    change Real.sqrt (lpNorm _ 2 volume ^ 2 + lpNorm _ 2 volume ^ 2) =
      Real.sqrt (lpNorm _ 2 volume ^ 2 + lpNorm _ 2 volume ^ 2)
    rw [h₁N, h₂N]
  · dsimp only [Y]
    rw [hsrc.2]
    unfold annularTailY
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [hUF] with ξ hξ
    rw [hξ]

/-- The source-density coefficient of the combined lower row is uniform
on the time tail. The two transport factors are controlled by the
actual coefficient slices under their graph-jet bounds. -/
theorem exists_realized_gap_lower_stage_coefficient
    {t₀ C : ℝ} {H : ℝ → ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ k t y, y ∉ S → B k (t, y) = 0)
    (hH : ∀ t > t₀, H t ∈ Ioc (0 : ℝ) 1)
    (hlow : ∀ k, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B k))
    (hhigh : ∀ k, GraphAdjointGlobalJets t₀ (fun t ↦ H t ^ (-(1 / 2) : ℝ)) ⊤ (B k))
    (K : ℕ → ℝ) (hK : ∀ k, 0 < K k) (hC : 0 < C)
    (L : ℕ → ℝ) (D : ℕ → ℕ → ℝ) :
    ∃ E : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ E i n) ∧
      ∀ t > t₀, ∀ (b : Fin 3 → Sc) (_hb : ∀ k y, b k y = (B k (t, y) : ℂ)) (i n : ℕ),
      let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
      let m := n + 5 + (n + 8)
      let N := (K i / (2 * C) / 2)⁻¹ ^ m *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) * H t ^ (n + 8)
      128 * (L i ^ 2 * (10 * (48 * (1 + M ^ 2) + 24 * N ^ 2)) +
        (D i n) ^ 2 * (32 * (1 + M) ^ 2)) ≤ E i n := by
  obtain ⟨M₀, N₀, hM₀, hN₀, hmoment⟩ :=
    exists_scheduled_gap_projected_transport_moment_budget hS hExt hH hlow hhigh K hK hC
  let E i n := 128 * (L i ^ 2 * (10 * (48 * (1 + M₀ ^ 2) + 24 * N₀ i n ^ 2)) +
    (D i n) ^ 2 * (32 * (1 + M₀) ^ 2))
  refine ⟨E, ?_, ?_⟩
  · intro i n
    dsimp only [E]
    positivity
  intro t ht b hb i n M m N
  obtain ⟨hM, hN⟩ := hmoment t ht b hb
  have hMp : 0 ≤ M := mul_nonneg two_pos.le
    (integral_nonneg fun z ↦ mul_nonneg (projectedTransportDensity_nonneg b z) (japaneseBracket_pos z).le)
  have hNp : 0 ≤ N := by
    have hρ := div_pos (div_pos (hK i) (mul_pos two_pos hC)) two_pos
    exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _)
      (mul_nonneg two_pos.le (integral_nonneg fun z ↦
        mul_nonneg (projectedTransportDensity_nonneg b z)
          (pow_nonneg (japaneseBracket_pos z).le _)))) (pow_nonneg (hH t ht).1.le _)
  have hNle : N ≤ N₀ i n := by
    dsimp only [N, m]
    rw [show n + 5 + (n + 8) = 2 * n + 13 by omega,
      show 2 * n + 13 + 1 = 2 * n + 14 by omega]
    exact hN i n
  dsimp only [E]
  have hM₂ := pow_le_pow_left₀ hMp hM 2
  have hN₂ := pow_le_pow_left₀ hNp hNle 2
  have hMp₂ := pow_le_pow_left₀ (add_nonneg zero_le_one hMp) (add_le_add le_rfl hM) 2
  gcongr

end NLW
