module

public import NLW.Scalar.WeylLpExtraction
public import NLW.Scalar.PositiveDisplacementLocalization
public import NLW.Scalar.WeylCompactLimit
public import NLW.Scalar.TrialPeriodic

import all NLW.Scalar.WeylPolynomialTests
import all NLW.Scalar.WeylCompactLimit
import all NLW.Scalar.WeylSmoothJetApproximation
import all NLW.Scalar.WeylLpExtraction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! # Scalar displacement measures on the compactified frequency faces -/

public section

namespace NLW

open Asymptotics Filter MeasureTheory Set FourierTransform
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace SchwartzMap Topology

/-- A finite measure represented by the scalar evaluated Weyl probes is carried by
the two closed frequency faces. Their common corner belongs to the allowed support. -/
theorem ae_two_scale_faces_of_evaluatedWeylPairing_limits
    {T : Type*} [MeasurableSpace T] {τ : Measure T} {r : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ} {u : ℕ → T × Space → ℂ}
    (μ : Measure (weylPolynomialTestSet r (Metric.closedBall 0 1))) [IsFiniteMeasure μ]
    (hH : ∀ n t, 0 ≤ H n t)
    (hN : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ t, R ≤ N n t)
    (hlim : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p n) (H n) (N n) (u n))
        atTop (𝓝 (∫ x, q x ∂μ))) :
    ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
  let q (x : weylPolynomialTestSet r (Metric.closedBall 0 1)) := x.val.2.2.2
  let C n (w : T × Space) := B (p n w.1, w.2)
  have hq : Measurable q :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_subtypeVal
  have hbox : ∀ᵐ x ∂μ, q x ∈ Icc 0 1 ×ˢ Icc 0 1 :=
    .of_forall fun x ↦ by
      have hx := x.property
      change x.val ∈ weylPhaseTorus ×ˢ
        (Metric.closedBall 0 r ×ˢ (Metric.closedBall 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1))) at hx
      exact hx.2.2.2
  refine ae_two_scale_faces_of_compactWeylTest_limits (τ := τ) (μ := μ) (B := C) (q := q)
    hH hN (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2) u hq hbox ?_
  intro j
  let Q (x : WeylTestAmbient) := twoScaleCutoffProduct j x.2.2.2
  have hQ : ContDiff ℝ ∞ Q :=
    (contDiff_twoScaleCutoffProduct j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  refine (hlim hQ).congr fun n ↦ ?_
  unfold evaluatedWeylPairing
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ mul_comm _ _

/-- Scalar extraction with a smooth metric gives the displacement measure and its
total mass on a single subsequence, with both compactified frequency faces retained. -/
theorem exists_subseq_scalar_faces_of_smooth_metric
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R c ε Rρ : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε) (hRρ : 0 ≤ Rρ)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (hNtop : ∀ R' : ℝ, ∀ᶠ n in atTop, ∀ t, R' ≤ N n t)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    {u : ℕ → T × Space → ℂ} (hum : ∀ n, Measurable (u n))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hloc : Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (u n) - u n)
        2 (τ.prod volume)) atTop (𝓝 0)) :
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    ∃ (σ : ℕ → ℕ) (μ : Measure X), StrictMono σ ∧ IsFiniteMeasure μ ∧ μ.Regular ∧
      Tendsto (fun n ↦ lpNorm (u (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 (μ.real univ)) ∧
      (∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (u (σ n))) atTop (𝓝 (∫ x : X, q x ∂μ))) ∧
      (∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := by
  intro X
  let v : ℕ → T × Space → ℂ := 0
  have hv : free_of_bounded_frequencies (τ.prod volume) v := by
    refine ⟨fun _ ↦ MemLp.zero, ⟨0, fun _ ↦ le_of_eq (lpNorm_zero _ _)⟩, ?_⟩
    intro R'
    have hz : {p : T × Space | japaneseBracket p.2 ≤ R'}.indicator (0 : T × Space → ℂ) = 0 := by
      funext x
      by_cases hx : japaneseBracket x.2 ≤ R'
      · exact indicator_of_mem hx _
      · exact indicator_of_notMem hx _
    simpa only [v, Pi.zero_apply, hz, lpNorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  have hloc₂ (j : Fin 2) :
      let f := (![u, v] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f n) - f n)
        2 (τ.prod volume)) atTop (𝓝 0) := by
    fin_cases j
    · exact hloc
    · have h : (![u, v] : Fin 2 → ℕ → T × Space → ℂ) (1 : Fin 2) = v := rfl
      change Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1)
        ((![u, v] : Fin 2 → ℕ → T × Space → ℂ) 1 n) -
        ((![u, v] : Fin 2 → ℕ → T × Space → ℂ) 1 n)) 2 (τ.prod volume)) atTop (𝓝 0)
      rw [h]
      have hz : timeWeylShiftIntegral volume
          (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) 0 = 0 := by
        funext x
        simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.zero_apply, mul_zero, integral_zero]
      simpa only [v, Pi.zero_apply, hz, sub_self, lpNorm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨σ, μ, E, hσ, _, hfin, hreg, _, hmass, henergy, hlim⟩ :=
    exists_subseq_weylLp_matrix_measure hXS hc hEll hB hχ hχ₀ hχK hρ hρb hε hRρ
      hlo hhi hp hpA hHm hH hNm hN κ hκ hum (fun _ ↦ measurable_zero) hu hv hloc₂
  let : ∀ j, IsFiniteMeasure (μ j) := hfin
  have hzero : (μ 1).real univ = 0 := by
    have h := hlim 1 (q := fun _ ↦ 1) contDiff_const
    have hv₁ (f : T × Space → ℂ) : weylLpPolarization f (0 : T × Space → ℂ) 1 = 0 := rfl
    simp only [hv₁, evaluatedWeylPairing, Pi.zero_apply, map_zero, mul_zero, integral_zero,
      Complex.zero_re, integral_const, smul_eq_mul, mul_one] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  rw [trace_re_weylMatrixMeasure, measureReal_add_apply, hzero, add_zero] at hmass
  rw [← hmass] at henergy
  have hp₀ {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p (σ n)) (H (σ n)) (N (σ n)) (u (σ n)))
        atTop (𝓝 (∫ x : X, q x ∂μ 0)) := hlim 0 hq
  refine ⟨σ, μ 0, hσ, hfin 0, hreg 0, ?_, hp₀, ?_⟩
  · simpa only [v, Pi.zero_apply, lpNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using henergy
  · exact ae_two_scale_faces_of_evaluatedWeylPairing_limits (μ 0) (fun n ↦ hH (σ n))
      (fun R' ↦ hσ.tendsto_atTop.eventually (hNtop R')) hp₀

section Smoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  [IsFiniteMeasureOnCompacts ν]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Translation smoothing by a nonnegative unit-mass kernel converges in each
available derivative on compact subsets. -/
theorem eventually_norm_iteratedFDeriv_trialSmooth_sub_le
    {K : E → ℝ} {f : E → F} {A : Set E} {j : ℕ}
    (hK : Continuous K) (hKc : HasCompactSupport K)
    (hK₀ : ∀ z, 0 ≤ K z) (hKm : (∫ z, K z ∂ν) = 1)
    (hKs : tsupport K ⊆ Metric.closedBall 0 1)
    (hA : IsCompact A) (hf : ContDiff ℝ j f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ A,
      ‖iteratedFDeriv ℝ j (trialSmooth ν K r f) x - iteratedFDeriv ℝ j f x‖ ≤ ε := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let g := iteratedFDeriv ℝ j f
  have hg : Continuous g := hf.continuous_iteratedFDeriv le_rfl
  let L := Metric.cthickening 1 A
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
    ((hA.cthickening (r := 1)).uniformContinuousOn_of_continuous hg.continuousOn) ε hε
  have hr : ∀ᶠ r : ℝ in 𝓝 0, ‖r‖ < min 1 δ := by
    exact (continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by simpa only [norm_zero] using lt_min zero_lt_one hδ))
  filter_upwards [hr] with r hr x hx
  have hKi := hK.integrable_of_hasCompactSupport hKc (μ := ν)
  rw [iteratedFDeriv_trialSmooth hKi hKc hf]
  change ‖(∫ z, K z • g (x - r • z) ∂ν) - g x‖ ≤ ε
  have hi : Integrable (fun z ↦ K z • g (x - r • z)) ν := by
    apply (hK.smul (hg.comp (continuous_const.sub (continuous_const.smul continuous_id)))).integrable_of_hasCompactSupport
    exact hKc.smul_right
  have hc : (∫ z, K z • g x ∂ν) = g x := by rw [integral_smul_const, hKm, one_smul]
  rw [← hc, ← integral_sub hi (hKi.smul_const (g x))]
  refine (norm_integral_le_of_norm_le (hKi.mul_const ε) (.of_forall fun z ↦ ?_)).trans_eq ?_
  · by_cases hz : z ∈ tsupport K
    · have hz₁ : ‖z‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hKs hz
      have hd : dist (x - r • z) x ≤ ‖r‖ := by
        rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) hz₁
      have hx' : x - r • z ∈ L := Metric.thickening_subset_cthickening 1 A
        (Metric.mem_thickening_iff.2 ⟨x, hx, hd.trans_lt (hr.trans_le (min_le_left _ _))⟩)
      have hxL : x ∈ L := Metric.self_subset_cthickening _ hx
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hK₀ z)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using
          (hδg _ hx' _ hxL (hd.trans_lt (hr.trans_le (min_le_right _ _)))).le) (hK₀ z)
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, zero_smul, sub_self, norm_zero, zero_mul]
  · rw [integral_mul_const, hKm, one_mul]

/-- A positive smoothing of a spatially constant exterior has the same exterior
value beyond the original radius enlarged by the smoothing radius. -/
theorem trialSmooth_eq_exterior
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] {ν : Measure (P × Space)}
    {K : P × Space → ℝ} {B : P × Space → F} {B₀ : F} {R r : ℝ}
    (hKm : (∫ z, K z ∂ν) = 1) (hKs : tsupport K ⊆ Metric.closedBall 0 1)
    (hB : ∀ p y, R ≤ ‖y‖ → B (p, y) = B₀)
    {p : P} {y : Space} (hy : R + ‖r‖ ≤ ‖y‖) :
    trialSmooth ν K r B (p, y) = B₀ := by
  have he : (fun z : P × Space ↦ K z • B ((p, y) - r • z)) = fun z ↦ K z • B₀ := by
    funext z
    by_cases hz : z ∈ tsupport K
    · have hz₁ : ‖z.2‖ ≤ 1 := (norm_snd_le z).trans (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hKs hz)
      have hdist : ‖r • z.2‖ ≤ ‖r‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) hz₁
      have htri : ‖y‖ ≤ ‖y - r • z.2‖ + ‖r • z.2‖ := norm_le_norm_sub_add _ _
      change K z • B (p - r • z.1, y - r • z.2) = K z • B₀
      rw [hB _ _ (by linarith only [hy, hdist, htri])]
    · simp only [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  unfold trialSmooth
  rw [he, integral_smul_const, hKm, one_smul]

end Smoothing

/-- The spatial plateau supplies the unit-test localization for the order-one
displacement of a sequence whose unweighted input norm tends to zero. -/
theorem tendsto_lpNorm_scalar_displacement_sub_spatial_plateau
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {a : ℕ → ℝ × Space × Space → ℂ} {W : Space → ℝ} {A D : ℝ}
    (ha : ∀ n, Measurable (a n)) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hWm : Measurable W) (hW₀ : ∀ z, 0 ≤ W z)
    (hW : Integrable (fun z ↦ W z * (1 + ‖z‖)) ν)
    (hW₂ : Integrable (fun z ↦ (W z * (1 + ‖z‖)) * (1 + ‖z‖)) ν)
    (haA : ∀ n t z x, ‖a n (t, z, x)‖ ≤ W z * A * japaneseBracket x)
    (haD : ∀ n t z x y, ‖a n (t, z, x) - a n (t, z, y)‖ ≤ W z * D * ‖x - y‖)
    (κ : 𝓢(Space, ℂ)) (w : ℕ → ℝ → 𝓢(Space, ℂ))
    (hκ : ∀ n t y, κ y * w n t y = w n t y)
    (hw : ∀ n, Measurable (fun p : ℝ × Space ↦ w n p.1 p.2)) :
    let u n := spatialFourierSlices (fun p : ℝ × Space ↦ w n p.1 p.2)
    let X n := timeWeylShiftIntegral ν (a n) (u n)
    (∀ n, MemLp (u n) 2 (τ.prod volume)) →
    Tendsto (fun n ↦ lpNorm (u n) 2 (τ.prod volume)) atTop (𝓝 0) →
    Tendsto (fun n ↦ lpNorm
      (timeWeylShiftIntegral volume (fun p : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) p.2.1)
        (X n) - X n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro u X hu hzero
  let M := D * ((∫ z, W z ∂ν) * (∫ z, ‖z‖ * ‖𝓕 (κ : Space → ℂ) z‖))
  have hb (n : ℕ) :
      lpNorm (X n - timeWeylShiftIntegral volume
        (fun p : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) p.2.1) (X n))
        2 (τ.prod volume) ≤ M * lpNorm (u n) 2 (τ.prod volume) := by
    exact (lpNorm_scalar_and_positive_displacement_sub_spatial_plateau
      (ha n) hA hD (b := 0) (χ := fun _ ↦ 1) (H := fun _ ↦ 0)
      le_rfl measurable_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
      (LipschitzWith.const (1 : ℝ))
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ ↦ rfl)
      hWm hW₀ hW (by simpa only [add_zero] using hW₂) (haA n) (haD n)
      κ (w n) (hκ n) (hw n) (hu n) 0).1.2
  have hlim := squeeze_zero (fun _ ↦ lpNorm_nonneg) hb
    (show Tendsto (fun n ↦ M * lpNorm (u n) 2 (τ.prod volume)) atTop (𝓝 0) by
      simpa only [mul_zero] using tendsto_const_nhds.mul hzero)
  refine hlim.congr fun n ↦ ?_
  exact lpNorm_sub_comm _ _ _ _

/-- Positive convolution of the ambient extension gives smooth elliptic metrics
with a common constant exterior and convergence of all eight jets on compact sets. -/
theorem exists_smooth_torus_metric_approximation
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {B₀ : Space →L[ℝ] Space}
    {R c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ 8 B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hExt : ∀ p y, R ≤ ‖y‖ → B (p, y) = B₀) :
    ∃ B' : ℕ → WeylPhaseAmbient × Space → Space →L[ℝ] Space,
      (∀ n, ContDiff ℝ ∞ (B' n)) ∧
      (∀ n p, p ∈ weylPhaseTorus → ∀ y v, (c / 2) * ‖v‖ ^ 2 ≤ ⟪v, B' n (p, y) v⟫_ℝ) ∧
      (∀ n p y, R + 1 ≤ ‖y‖ → B' n (p, y) = B₀) ∧
      ∀ (A : Set (WeylPhaseAmbient × Space)), IsCompact A → ∀ j ≤ 8, ∀ ε > 0,
        ∀ᶠ n in atTop, ∀ x ∈ A, ‖iteratedFDeriv ℝ j (B' n) x - iteratedFDeriv ℝ j B x‖ ≤ ε := by
  let E := WeylPhaseAmbient × Space
  let ν : Measure E := (Module.finBasis ℝ E).addHaar
  let : ν.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar _
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb0 : b (0 : E) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hbm : 0 < ∫ z, b z ∂ν :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport
      b.nonneg' (by rw [hb0]; exact one_ne_zero)
  let K (z : E) := b z / ∫ w, b w ∂ν
  have hK : ContDiff ℝ ∞ K := b.contDiff.div_const _
  have hsupport : Function.support K ⊆ Function.support b := by
    intro z hz h
    exact hz (by simp only [K, h, zero_div])
  have hKc : HasCompactSupport K :=
    b.hasCompactSupport.of_isClosed_subset isClosed_closure (closure_mono hsupport)
  have hK₀ (z : E) : 0 ≤ K z := div_nonneg b.nonneg hbm.le
  have hKm : (∫ z, K z ∂ν) = 1 := by
    simp only [K, integral_div, div_self hbm.ne']
  have hKs : tsupport K ⊆ Metric.closedBall 0 1 := by
    refine (closure_mono hsupport).trans ?_
    change tsupport (b : E → ℝ) ⊆ Metric.closedBall 0 1
    rw [b.tsupport_eq]
  let A : Set E := weylPhaseTorus ×ˢ Metric.closedBall 0 (R + 1)
  have hA : IsCompact A := isCompact_weylPhaseTorus.prod (isCompact_closedBall _ _)
  have hclose : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ A,
      ‖trialSmooth ν K t B x - B x‖ ≤ c / 2 := by
    filter_upwards [eventually_norm_iteratedFDeriv_trialSmooth_sub_le
      hK.continuous hKc hK₀ hKm hKs hA (hB.of_le (by norm_num) : ContDiff ℝ 0 B)
      (half_pos hc)] with t ht x hx
    have hh := ht x hx
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] using hh
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.1 hclose
  let t (n : ℕ) : ℝ := min δ 1 / (n + 2)
  have ht (n : ℕ) : 0 < t n := div_pos (lt_min hδ zero_lt_one) (by positivity)
  have htlt (n : ℕ) : t n < min δ 1 := by
    exact div_lt_self (lt_min hδ zero_lt_one) (by linarith only [Nat.cast_nonneg (α := ℝ) n] : 1 < (n : ℝ) + 2)
  let B' n := trialSmooth ν K (t n) B
  have hB' (n : ℕ) : ContDiff ℝ ∞ (B' n) :=
    contDiff_trialSmooth_of_pos (ht n) hK hKc hB.continuous
  have hext (n : ℕ) (p : WeylPhaseAmbient) (y : Space) (hy : R + 1 ≤ ‖y‖) :
      B' n (p, y) = B₀ :=
    trialSmooth_eq_exterior hKm hKs hExt (hy := by
      rw [Real.norm_of_nonneg (ht n).le]
      linarith only [(htlt n).trans_le (min_le_right _ _), hy])
  have hm (n : ℕ) (p : WeylPhaseAmbient) (hp : p ∈ weylPhaseTorus) (y : Space) :
      ‖B' n (p, y) - B (p, y)‖ ≤ c / 2 := by
    by_cases hy : ‖y‖ ≤ R + 1
    · exact hsmall
        (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (ht n).le]
          using (htlt n).trans_le (min_le_left _ _)) (p, y)
        ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hy⟩
    · have hy' := (lt_of_not_ge hy).le
      rw [hext n p y hy', hExt p y (by linarith only [hy']), sub_self, norm_zero]
      exact (half_pos hc).le
  refine ⟨B', hB', ?_, hext, ?_⟩
  · intro n p hp y v
    have h := real_inner_le_norm v ((B (p, y) - B' n (p, y)) v)
    have hnorm : ‖B (p, y) - B' n (p, y)‖ ≤ c / 2 := by
      rw [norm_sub_rev]
      exact hm n p hp y
    have ha := ContinuousLinearMap.le_opNorm (B (p, y) - B' n (p, y)) v
    have hl : ⟪v, B (p, y) v⟫_ℝ - ⟪v, B' n (p, y) v⟫_ℝ ≤ c / 2 * ‖v‖ ^ 2 := by
      rw [← inner_sub_right]
      exact h.trans ((mul_le_mul_of_nonneg_left
        (ha.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))) (norm_nonneg v)).trans_eq (by ring))
    linarith only [hEll p hp y v, hl]
  · intro S hS j hj ε hε
    have ht0 : Tendsto t atTop (𝓝 0) := by
      have hd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      simpa only [t, div_eq_mul_inv, Function.comp_apply, mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hd)
    exact ht0.eventually (eventually_norm_iteratedFDeriv_trialSmooth_sub_le
      hK.continuous hKc hK₀ hKm hKs hS (hB.of_le (by exact_mod_cast hj)) hε)

/-- Uniform convergence of compactly supported spatial jets through order eight
gives vanishing spatial Fourier shifts with an integrable order-zero envelope. -/
theorem eventually_norm_fourier_sub_le_of_spatial_jets
    {ι P : Type*} {F : Filter ι} {K : Set Space}
    {f : ι → P → Space → ℂ} {g : P → Space → ℂ}
    (hK : IsCompact K)
    (hf : ∀ i p, ContDiff ℝ 8 (f i p)) (hg : ∀ p, ContDiff ℝ 8 (g p))
    (hsf : ∀ i p, tsupport (f i p) ⊆ K) (hsg : ∀ p, tsupport (g p) ⊆ K)
    (hj : ∀ ε > 0, ∀ᶠ i in F, ∀ p j, j ≤ 8 → ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (f i p) y - iteratedFDeriv ℝ j (g p) y‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ p z, ‖𝓕 (f i p) z - 𝓕 (g p) z‖ ≤
      compactFourierDecayConstant 4 K * ε * japaneseBracket z ^ (-8 : ℤ) := by
  filter_upwards [hj ε hε] with i hi p z
  have hfi : Integrable (f i p) :=
    (hf i p).continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure (hsf i p))
  have hgi : Integrable (g p) :=
    (hg p).continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure (hsg p))
  have he : 𝓕 (f i p - g p) z = 𝓕 (f i p) z - 𝓕 (g p) z := by
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff z).2 hfi)
      ((Real.fourierIntegral_convergent_iff z).2 hgi)
  have hs : tsupport (f i p - g p) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra hyK
    have h₁ := image_eq_zero_of_notMem_tsupport (f := f i p) (fun h ↦ hyK (hsf i p h))
    have h₂ := image_eq_zero_of_notMem_tsupport (f := g p) (fun h ↦ hyK (hsg p h))
    exact hy (by simp only [Pi.sub_apply, h₁, h₂, sub_self])
  rw [← he]
  refine norm_fourier_le_compact_derivative_bound (n := 4) hK ((hf i p).sub (hg p)) hs
    (fun j hj' y ↦ ?_) z
  change ‖iteratedFDeriv ℝ j (f i p - g p) y‖ ≤ ε
  by_cases hy : y ∈ K
  · rw [iteratedFDeriv_sub_apply ((hf i p).of_le (by exact_mod_cast hj')).contDiffAt
      ((hg p).of_le (by exact_mod_cast hj')).contDiffAt]
    exact hi p j hj' y hy
  · have hz : iteratedFDeriv ℝ j (f i p - g p) y = 0 := by
      by_contra hne
      exact hy (hs (support_iteratedFDeriv_subset j hne))
    rw [hz, norm_zero]
    exact hε.le

/-- Composition by a smooth function preserves uniform convergence of spatial
jets when the inner maps stay in a common compact subset of its smooth domain. -/
theorem eventually_norm_iteratedFDeriv_comp_sub_le
    {ι P E G V : Type*} {F : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set (P × E)} {K : Set G} {f : ι → P → E → G} {g : P → E → G}
    {q : G → V} {m : ℕ} (hK : IsCompact K)
    (hq : ∀ x ∈ K, ContDiffAt ℝ ∞ q x)
    (hf : ∀ i w, w ∈ S → ContDiffAt ℝ m (f i w.1) w.2)
    (hg : ∀ w ∈ S, ContDiffAt ℝ m (g w.1) w.2)
    (hfK : ∀ᶠ i in F, ∀ w ∈ S, f i w.1 w.2 ∈ K)
    (hgK : ∀ w ∈ S, g w.1 w.2 ∈ K)
    (hb : ∀ j ≤ m, ∃ C : ℝ, ∀ w ∈ S, ‖iteratedFDeriv ℝ j (g w.1) w.2‖ ≤ C)
    (hj : ∀ j ≤ m, ∀ ε > 0, ∀ᶠ i in F, ∀ w ∈ S,
      ‖iteratedFDeriv ℝ j (f i w.1) w.2 - iteratedFDeriv ℝ j (g w.1) w.2‖ ≤ ε)
    {j : ℕ} (hj' : j ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ w ∈ S,
      ‖iteratedFDeriv ℝ j (q ∘ f i w.1) w.2 - iteratedFDeriv ℝ j (q ∘ g w.1) w.2‖ ≤ ε := by
  let L := F ×ˢ Filter.principal S
  let p₁ (a : ι × (P × E)) := ftaylorSeries ℝ q (f a.1 a.2.1 a.2.2)
  let p₂ (a : ι × (P × E)) := ftaylorSeries ℝ q (g a.2.1 a.2.2)
  let q₁ (a : ι × (P × E)) := ftaylorSeries ℝ (f a.1 a.2.1) a.2.2
  let q₂ (a : ι × (P × E)) := ftaylorSeries ℝ (g a.2.1) a.2.2
  have hpBound k (_ : k ≤ j) : L.IsBoundedUnder (· ≤ ·) (‖p₁ · k‖) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ k q)
      (fun x hx ↦ ((hq x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
    exact ⟨C, Filter.eventually_prod_principal_iff.2 (hfK.mono fun i hi w hw ↦ hC _ (hi w hw))⟩
  have hqBound₂ k (hk : k ≤ j) : L.IsBoundedUnder (· ≤ ·) (‖q₂ · k‖) := by
    obtain ⟨C, hC⟩ := hb k (hk.trans hj')
    exact ⟨C, Filter.eventually_prod_principal_iff.2 (.of_forall fun _ w hw ↦ hC w hw)⟩
  have hqBound₁ k (hk : k ≤ j) : L.IsBoundedUnder (· ≤ ·) (‖q₁ · k‖) := by
    obtain ⟨C, hC⟩ := hb k (hk.trans hj')
    refine ⟨1 + C, Filter.eventually_prod_principal_iff.2 ?_⟩
    filter_upwards [hj k (hk.trans hj') 1 zero_lt_one] with i hi w hw
    exact (norm_le_norm_sub_add (q₁ (i, w) k) (q₂ (i, w) k)).trans (add_le_add (hi w hw) (hC w hw))
  have hqDiff k (hk : k ≤ j) :
      (fun a ↦ q₁ a k - q₂ a k) =o[L] (fun _ ↦ (1 : ℝ)) := by
    apply Asymptotics.IsLittleO.of_bound
    intro d hd
    simpa only [norm_one, mul_one] using
      Filter.eventually_prod_principal_iff.2 (hj k (hk.trans hj') d hd)
  have hpDiff k (_ : k ≤ j) :
      (fun a ↦ p₁ a k - p₂ a k) =o[L] (fun _ ↦ (1 : ℝ)) := by
    apply Asymptotics.IsLittleO.of_bound
    intro d hd
    obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous
        (fun x hx ↦ ((hq x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)) d hd
    apply Filter.eventually_prod_principal_iff.2
    filter_upwards [hfK, hj 0 (Nat.zero_le _) (δ / 2) (half_pos hδ)] with i hi hij w hw
    have hd₀ := hij w hw
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] at hd₀
    have hd₁ : dist (f i w.1 w.2) (g w.1 w.2) < δ := by
      rw [dist_eq_norm]
      exact hd₀.trans_lt (half_lt_self hδ)
    simpa only [p₁, p₂, ftaylorSeries, norm_one, mul_one, ← dist_eq_norm] using
      (hcont _ (hi w hw) _ (hgK w hw) hd₁).le
  have h := FormalMultilinearSeries.taylorComp_sub_taylorComp_isLittleO
    hpBound hpDiff hqBound₁ hqBound₂ hqDiff
  have hclose := Filter.eventually_prod_principal_iff.1 (h.bound hε)
  filter_upwards [hclose, hfK] with i hi hiK w hw
  have hjm : (j : ℕ∞ω) ≤ m := by exact_mod_cast hj'
  rw [iteratedFDeriv_comp ((hq _ (hiK w hw)).of_le (by simp)) (hf i w hw) hjm,
    iteratedFDeriv_comp ((hq _ (hgK w hw)).of_le (by simp)) (hg w hw) hjm]
  simpa only [norm_one, mul_one] using hi w hw

private theorem norm_iteratedFDeriv_spatial_restriction_le
    {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : P × Space → V} {p : P} {y : Space} {j : ℕ}
    (hf : ContDiff ℝ j f) :
    ‖iteratedFDeriv ℝ j (fun x ↦ f (p, x)) y‖ ≤ ‖iteratedFDeriv ℝ j f (p, y)‖ := by
  let L := ContinuousLinearMap.inr ℝ P Space
  let g (w : P × Space) := f ((p, 0) + w)
  have hp : (p, 0) + L y = (p, y) := by simp [L]
  have hg : ContDiff ℝ j g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun x ↦ f (p, x)) = g ∘ L := by
    funext x
    simp [g, L]
  rw [he, L.iteratedFDeriv_comp_right hg y (i := j) le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, iteratedFDeriv_comp_add_left, hp]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ P Space))

private abbrev GraphProbeParam := WeylPhaseAmbient × Space × (ℝ × Space) × (ℝ × ℝ)
private abbrev GraphProbeInput := (GraphProbeParam × Space) × (Space →L[ℝ] Space)

private noncomputable def graphProbeFormula (χ : Space → ℂ) (q : WeylTestAmbient → ℂ)
    (x : GraphProbeInput) : ℂ :=
  let ((p, d, (s, v), u, l), y) := x.1
  let L := Real.sqrt (s ^ 2 + ⟪v, x.2 v⟫_ℝ)
  χ y * q (p, y, d, compactScaleMul u L, compactScaleMul l L)

private theorem contDiffAt_graphProbeFormula
    {χ : Space → ℂ} {q : WeylTestAmbient → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hq : ContDiff ℝ ∞ q) {x : GraphProbeInput}
    (hpos : 0 < x.1.1.2.2.1.1 ^ 2 + ⟪x.1.1.2.2.1.2, x.2 x.1.1.2.2.1.2⟫_ℝ)
    (hu : x.1.1.2.2.2.1 ∈ Icc 0 1) (hl : x.1.1.2.2.2.2 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (graphProbeFormula χ q) x := by
  let L (w : GraphProbeInput) := Real.sqrt (w.1.1.2.2.1.1 ^ 2 +
    ⟪w.1.1.2.2.1.2, w.2 w.1.1.2.2.1.2⟫_ℝ)
  have hv : ContDiff ℝ ∞ (fun w : GraphProbeInput ↦ w.1.1.2.2.1.2) := by fun_prop
  have hm : ContDiff ℝ ∞ (fun w : GraphProbeInput ↦ w.2 w.1.1.2.2.1.2) := by fun_prop
  have hs₀ : ContDiff ℝ ∞ (fun w : GraphProbeInput ↦ w.1.1.2.2.1.1 ^ 2) := by fun_prop
  have hL : ContDiffAt ℝ ∞ L x :=
    (Real.contDiffAt_sqrt hpos.ne').comp x (hs₀.add (hv.inner ℝ hm)).contDiffAt
  have hs {e : GraphProbeInput → ℝ} (he : ContDiff ℝ ∞ e) (hval : e x ∈ Icc 0 1) :
      ContDiffAt ℝ ∞ (fun w ↦ compactScaleMul (e w) (L w)) x := by
    unfold compactScaleMul
    exact (he.contDiffAt.mul hL).div
      ((contDiffAt_const.sub he.contDiffAt).add (he.contDiffAt.mul hL))
      (compactScaleMul_pos_denominator hval (Real.sqrt_pos.2 hpos)).ne'
  have h₁ := hs (e := fun w ↦ w.1.1.2.2.2.1) (by fun_prop) hu
  have h₂ := hs (e := fun w ↦ w.1.1.2.2.2.2) (by fun_prop) hl
  change ContDiffAt ℝ ∞ (fun w : GraphProbeInput ↦ χ w.1.2 *
    q (w.1.1.1, w.1.2, w.1.1.2.1, compactScaleMul w.1.1.2.2.2.1 (L w),
      compactScaleMul w.1.1.2.2.2.2 (L w))) x
  have hp : ContDiff ℝ ∞ (fun w : GraphProbeInput ↦ w.1.1.1) := by fun_prop
  have hy : ContDiff ℝ ∞ (fun w : GraphProbeInput ↦ w.1.2) := by fun_prop
  have hd : ContDiff ℝ ∞ (fun w : GraphProbeInput ↦ w.1.1.2.1) := by fun_prop
  exact (hχ.comp hy).contDiffAt.mul
    (hq.contDiffAt.comp x (hp.contDiffAt.prodMk (hy.contDiffAt.prodMk
      (hd.contDiffAt.prodMk (h₁.prodMk h₂)))))

private theorem compactified_probe_eq_graphProbeFormula
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ : Space → ℂ} {q : WeylTestAmbient → ℂ}
    {p : WeylPhaseAmbient} {H N : ℝ} {d y ξ : Space}
    (hH : 0 ≤ H) (hN : 0 < N) (hB : 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ) :
    compactWeylTest B χ q p H N d y ξ =
      graphProbeFormula χ q (((p, d, ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ),
        twoScaleCoordinates (H * japaneseBracket ξ) N), y), B (p, y)) := by
  exact compactWeylTest_eq_family hH hN hB

/-- Uniform convergence of the eight spatial metric jets implies uniform
convergence of the evaluated probe jets, including the two compactified scales. -/
theorem eventually_norm_spatial_jet_compactWeylTest_metric_sub_le
    {ι : Type*} {F : Filter ι} {K : Set Space} {c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {B' : ι → WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {χ : Space → ℂ} {q : WeylTestAmbient → ℂ}
    (hK : IsCompact K) (hc : 0 < c)
    (hB : ContDiff ℝ 8 B) (hB' : ∀ i, ContDiff ℝ 8 (B' i))
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hEll' : ∀ i p, p ∈ weylPhaseTorus → ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' i (p, y) v⟫_ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hq : ContDiff ℝ ∞ q)
    (hjet : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in F, ∀ p ∈ weylPhaseTorus, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ p ∈ weylPhaseTorus, ∀ H ≥ 0, ∀ N > 0, ∀ d : Space, ‖d‖ ≤ 1 →
      ∀ ξ j, j ≤ 8 → ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (fun x ↦ compactWeylTest (B' i) χ q p H N d x ξ) y -
          iteratedFDeriv ℝ j (fun x ↦ compactWeylTest B χ q p H N d x ξ) y‖ ≤ ε := by
  let U : Set GraphProbeParam := weylPhaseTorus ×ˢ (Metric.closedBall (0 : Space) 1 ×ˢ
    (normalizedCovectors ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
  let S := U ×ˢ K
  have hS : IsCompact S :=
    (isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod
      (isCompact_normalizedCovectors.prod (isCompact_Icc.prod isCompact_Icc)))).prod hK
  let b (a : GraphProbeParam × Space) := (a.1.1, a.2)
  let G (M : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
      (a : GraphProbeParam × Space) : GraphProbeInput := (a, M (b a))
  have hb : ContDiff ℝ 8 b := by fun_prop
  have hG {M : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hM : ContDiff ℝ 8 M) :
      ContDiff ℝ 8 (G M) := contDiff_id.prodMk (hM.comp hb)
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hB.continuous.comp hb.continuous).continuousOn
  let A : Set GraphProbeInput := (S ×ˢ Metric.closedBall 0 (D + 1)) ∩
    {x | min 1 c ≤ x.1.1.2.2.1.1 ^ 2 + ⟪x.1.1.2.2.1.2, x.2 x.1.1.2.2.1.2⟫_ℝ}
  let : ProperSpace (Space →L[ℝ] Space) := FiniteDimensional.proper ℝ _
  have hA : IsCompact A := by
    refine (hS.prod (isCompact_closedBall _ _)).inter_right ?_
    exact isClosed_le continuous_const (by fun_prop)
  have hpos {M : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
      (hM : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ)
      {a : GraphProbeParam × Space} (ha : a ∈ S) :
      min 1 c ≤ a.1.2.2.1.1 ^ 2 + ⟪a.1.2.2.1.2, M (b a) a.1.2.2.1.2⟫_ℝ := by
    have hn : a.1.2.2.1.1 ^ 2 + ‖a.1.2.2.1.2‖ ^ 2 = 1 := ha.1.2.2.1
    calc
      min 1 c = min 1 c * (a.1.2.2.1.1 ^ 2 + ‖a.1.2.2.1.2‖ ^ 2) := by rw [hn, mul_one]
      _ ≤ a.1.2.2.1.1 ^ 2 + c * ‖a.1.2.2.1.2‖ ^ 2 := by
        rw [mul_add]
        exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      _ ≤ _ := add_le_add_right (hM _ ha.1.1 _ _) _
  have hgA : ∀ a ∈ S, G B a ∈ A := by
    intro a ha
    refine ⟨⟨ha, ?_⟩, hpos hEll ha⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hD a ha).trans (le_add_of_nonneg_right zero_le_one)
  have hfA : ∀ᶠ i in F, ∀ a ∈ S, G (B' i) a ∈ A := by
    filter_upwards [hjet 0 (by decide) 1 zero_lt_one] with i hi a ha
    refine ⟨⟨ha, ?_⟩, hpos (hEll' i) ha⟩
    have ht := hi a.1.1 ha.1.1 a.2 ha.2
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] at ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add (B' i (b a)) (B (b a))).trans ((add_le_add ht (hD a ha)).trans_eq (add_comm _ _))
  have hchg k (hk : k ≤ 8) e (he : 0 < e) : ∀ᶠ i in F, ∀ a ∈ S,
      ‖iteratedFDeriv ℝ k (fun x ↦ G (B' i) (a.1, x)) a.2 -
        iteratedFDeriv ℝ k (fun x ↦ G B (a.1, x)) a.2‖ ≤ e := by
    filter_upwards [hjet k hk e he] with i hi a ha
    let L := ContinuousLinearMap.inr ℝ (GraphProbeParam × Space) (Space →L[ℝ] Space)
    have hd : (fun x ↦ G (B' i) (a.1, x)) - (fun x ↦ G B (a.1, x)) =
        L ∘ (fun x ↦ B' i (a.1.1, x) - B (a.1.1, x)) := by
      funext x
      change ((a.1, x) - (a.1, x), B' i (a.1.1, x) - B (a.1.1, x)) =
        (0, B' i (a.1.1, x) - B (a.1.1, x))
      rw [sub_self]
    have hslice {M : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hM : ContDiff ℝ 8 M) :
        ContDiff ℝ k (fun x ↦ M (a.1.1, x)) :=
      (hM.of_le (by exact_mod_cast hk)).comp (contDiff_const.prodMk contDiff_id)
    have hf' : ContDiff ℝ k (fun x ↦ G (B' i) (a.1, x)) :=
      ((hG (hB' i)).of_le (by exact_mod_cast hk)).comp (contDiff_const.prodMk contDiff_id)
    have hg' : ContDiff ℝ k (fun x ↦ G B (a.1, x)) :=
      ((hG hB).of_le (by exact_mod_cast hk)).comp (contDiff_const.prodMk contDiff_id)
    rw [← iteratedFDeriv_sub_apply hf'.contDiffAt hg'.contDiffAt, hd]
    refine (L.norm_iteratedFDeriv_comp_left ((hslice (hB' i)).sub (hslice hB)).contDiffAt (n := k) le_rfl).trans ?_
    change ‖L‖ * ‖iteratedFDeriv ℝ k
      ((fun x ↦ B' i (a.1.1, x)) - (fun x ↦ B (a.1.1, x))) a.2‖ ≤ e
    rw [iteratedFDeriv_sub_apply (hslice (hB' i)).contDiffAt (hslice hB).contDiffAt]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ _ _)).trans
      (hi a.1.1 ha.1.1 a.2 ha.2)
  have hbound k (hk : k ≤ 8) : ∃ C : ℝ, ∀ a ∈ S,
      ‖iteratedFDeriv ℝ k (fun x ↦ G B (a.1, x)) a.2‖ ≤ C := by
    have hd : ContDiff ℝ k (G B) := (hG hB).of_le (by exact_mod_cast hk)
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
      (hd.continuous_iteratedFDeriv le_rfl).continuousOn
    exact ⟨C, fun a ha ↦ (norm_iteratedFDeriv_spatial_restriction_le hd).trans (hC a ha)⟩
  have hqA (x : GraphProbeInput) (hx : x ∈ A) : ContDiffAt ℝ ∞ (graphProbeFormula χ q) x :=
    contDiffAt_graphProbeFormula hχ hq ((lt_min zero_lt_one hc).trans_le hx.2)
      hx.1.1.1.2.2.2.1 hx.1.1.1.2.2.2.2
  have hstep (j : Fin 9) := eventually_norm_iteratedFDeriv_comp_sub_le
    (S := S) (f := fun i a x ↦ G (B' i) (a, x)) (g := fun a x ↦ G B (a, x))
    (m := 8) hA hqA
    (fun i a _ ↦ ((hG (hB' i)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
    (fun a _ ↦ ((hG hB).comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
    hfA hgA hbound hchg (j := (j : ℕ)) (Nat.le_of_lt_succ j.isLt) hε
  filter_upwards [Filter.eventually_all.2 hstep] with i hi p hp H hH N hN d hd ξ j hj y hy
  let k := H * japaneseBracket ξ
  let a : GraphProbeParam := (p, d, ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ),
    twoScaleCoordinates k N)
  have hmem (s : ℝ) (hs : 0 ≤ s) : s / (1 + s) ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hk : 0 ≤ k := mul_nonneg hH (japaneseBracket_pos ξ).le
  have ha : a ∈ U :=
    ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hd,
      normalizedCovectors_mem ξ, hmem k hk, hmem (k / N) (div_nonneg hk hN.le)⟩
  have hEq {M : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
      (hM : ∀ z v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, z) v⟫_ℝ) :
      (fun z ↦ compactWeylTest M χ q p H N d z ξ) = graphProbeFormula χ q ∘ (fun z ↦ G M (a, z)) :=
    funext fun z ↦ compactified_probe_eq_graphProbeFormula hH hN
      ((mul_nonneg hc.le (sq_nonneg _)).trans (hM z ξ))
  rw [hEq (hEll' i p hp), hEq (hEll p hp)]
  exact hi ⟨j, Nat.lt_succ_of_le hj⟩ (a, y) ⟨ha, hy⟩

private theorem contDiff_compactWeylTestWithDirection_fin
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {q : WeylTestAmbient → ℂ} {j : ℕ}
    (hB : ContDiff ℝ j B) (hχ : ContDiff ℝ j χ) (hq : ContDiff ℝ j q)
    {p : WeylPhaseAmbient} {H N : ℝ} {ξ : Space} (hH : 0 ≤ H) (hN : 0 < N)
    (hEll : ∀ y, 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ) :
    ContDiff ℝ j (compactWeylTestWithDirection B χ ρ q p H N ξ) := by
  let k (y : Space) := H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
  have hb : ContDiff ℝ j (fun y ↦ B (p, y) ξ) :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hlen := (contDiff_const.add (contDiff_const.inner ℝ hb)).sqrt
    (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hEll y)).ne')
  have hk : ContDiff ℝ j k := contDiff_const.mul hlen
  have hk0 (y : Space) : 0 ≤ k y := mul_nonneg hH (Real.sqrt_nonneg _)
  have hl := hk.div_const N
  have hl0 (y : Space) : 0 ≤ k y / N := div_nonneg (hk0 y) hN.le
  have h₁ := hk.div (contDiff_const.add hk) (fun y ↦ (by linarith only [hk0 y] : 1 + k y ≠ 0))
  have h₂ := hl.div (contDiff_const.add hl) (fun y ↦ (by linarith only [hl0 y] : 1 + k y / N ≠ 0))
  exact contDiff_const.mul (hχ.mul (hq.comp (contDiff_const.prodMk
    (contDiff_id.prodMk (contDiff_const.prodMk (h₁.prodMk h₂))))))

/-- The spatial shift envelope of the difference of evaluated amplitudes tends
to zero with the spatial metric jets. The bound holds for all covectors and
both positive scales, with no upper bound on either scale. -/
theorem eventually_norm_fourier_compactWeylTestWithDirection_metric_sub_le
    {ι : Type*} {F : Filter ι} {K : Set Space} {c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {B' : ι → WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {q : WeylTestAmbient → ℂ}
    (hK : IsCompact K) (hc : 0 < c)
    (hB : ContDiff ℝ 8 B) (hB' : ∀ i, ContDiff ℝ 8 (B' i))
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hEll' : ∀ i p, p ∈ weylPhaseTorus → ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' i (p, y) v⟫_ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hq : ContDiff ℝ ∞ q)
    (hρ : ∀ ξ, ‖ρ ξ‖ ≤ 1)
    (hjet : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in F, ∀ p ∈ weylPhaseTorus, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ p ∈ weylPhaseTorus, ∀ H ≥ 0, ∀ N > 0, ∀ ξ z,
      ‖𝓕 (compactWeylTestWithDirection (B' i) χ ρ q p H N ξ) z -
        𝓕 (compactWeylTestWithDirection B χ ρ q p H N ξ) z‖ ≤
        compactFourierDecayConstant 4 K * ε * japaneseBracket z ^ (-8 : ℤ) := by
  let P := {w : WeylPhaseAmbient × ℝ × ℝ × Space | w.1 ∈ weylPhaseTorus ∧ 0 ≤ w.2.1 ∧ 0 < w.2.2.1}
  let f (M : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (a : P) :=
    compactWeylTestWithDirection M χ ρ q a.val.1 a.val.2.1 a.val.2.2.1 a.val.2.2.2
  have hs (M : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (a : P) : tsupport (f M a) ⊆ K :=
    tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχK)
  have hd {M : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
      (hM : ContDiff ℝ 8 M)
      (hE : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ)
      (a : P) : ContDiff ℝ 8 (f M a) :=
    contDiff_compactWeylTestWithDirection_fin hM (hχ.of_le (by simp)) (hq.of_le (by simp))
      a.property.2.1 a.property.2.2 fun y ↦
        (mul_nonneg hc.le (sq_nonneg _)).trans (hE _ a.property.1 y _)
  have hj e (he : 0 < e) : ∀ᶠ i in F, ∀ a : P, ∀ j ≤ 8, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (f (B' i) a) y - iteratedFDeriv ℝ j (f B a) y‖ ≤ e := by
    filter_upwards [eventually_norm_spatial_jet_compactWeylTest_metric_sub_le
      hK hc hB hB' hEll hEll' hχ hq hjet he] with i hi a j hj y hy
    let ξ := a.val.2.2.2
    let d := ‖ξ‖⁻¹ • ξ
    have h₁ := hd (hB' i) (hEll' i) a
    have h₂ := hd hB hEll a
    let F₀ := fun z ↦ compactWeylTest (B' i) χ q a.val.1 a.val.2.1 a.val.2.2.1 d z ξ
    let F₁ := fun z ↦ compactWeylTest B χ q a.val.1 a.val.2.1 a.val.2.2.1 d z ξ
    by_cases hz : ρ ξ = 0
    · change ‖iteratedFDeriv ℝ j (ρ ξ • F₀) y - iteratedFDeriv ℝ j (ρ ξ • F₁) y‖ ≤ e
      rw [hz, zero_smul, zero_smul, sub_self, norm_zero]
      exact he.le
    · have hreg {M : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
          (hm : ContDiff ℝ 8 (f M a)) :
          ContDiff ℝ 8 (fun z ↦ compactWeylTest M χ q a.val.1 a.val.2.1 a.val.2.2.1 d z ξ) := by
        have hh := hm.const_smul ((ρ ξ)⁻¹)
        change ContDiff ℝ 8 ((ρ ξ)⁻¹ • (ρ ξ •
          fun z ↦ compactWeylTest M χ q a.val.1 a.val.2.1 a.val.2.2.1 d z ξ)) at hh
        rwa [smul_smul, inv_mul_cancel₀ hz, one_smul] at hh
      change ‖iteratedFDeriv ℝ j (ρ ξ • F₀) y - iteratedFDeriv ℝ j (ρ ξ • F₁) y‖ ≤ e
      rw [iteratedFDeriv_const_smul_apply ((hreg h₁).of_le (by exact_mod_cast hj)).contDiffAt,
        iteratedFDeriv_const_smul_apply ((hreg h₂).of_le (by exact_mod_cast hj)).contDiffAt,
        ← smul_sub, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρ ξ)).trans
        (hi _ a.property.1 _ a.property.2.1 _ a.property.2.2 _ (norm_direction_le_one ξ) ξ j hj y hy)
  filter_upwards [eventually_norm_fourier_sub_le_of_spatial_jets hK
    (fun i ↦ hd (hB' i) (hEll' i)) (hd hB hEll) (fun i ↦ hs (B' i)) (hs B) hj hε]
    with i hi p hp H hH N hN ξ z
  exact hi ⟨(p, H, N, ξ), hp, hH, hN⟩ z

private theorem norm_sub_joint_weyl_pairing_le
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {a b : T × Space × Space → ℂ} {W Z : Space → ℝ} {u : T × Space → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hW : Integrable W) (hZ : Integrable Z) (hZ₀ : ∀ z, 0 ≤ Z z)
    (haW : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z)
    (hab : ∀ t z ξ, ‖(a - b) (t, z, ξ)‖ ≤ Z z) :
    ‖(∫ x, timeWeylShiftIntegral volume a u x * conj (u x) ∂(τ.prod volume)).re -
      (∫ x, timeWeylShiftIntegral volume b u x * conj (u x) ∂(τ.prod volume)).re‖ ≤
      (∫ z, Z z) * lpNorm u 2 (τ.prod volume) ^ 2 := by
  have hbW (t z ξ) : ‖b (t, z, ξ)‖ ≤ W z + Z z := by
    have h := norm_le_norm_sub_add (b (t, z, ξ)) (a (t, z, ξ))
    rw [norm_sub_rev, add_comm] at h
    exact h.trans (add_le_add (haW t z ξ) (hab t z ξ))
  have hia := ae_integrable_timeWeylShiftKernel ha hu hu₂ hW haW
  have hib := ae_integrable_timeWeylShiftKernel hb hu hu₂ (hW.add hZ) hbW
  have ha₂ := memLp_weyl_joint_order_zero ha hW haW hu hu₂
  have hb₂ := memLp_weyl_joint_order_zero hb (hW.add hZ) hbW hu hu₂
  have he : ∀ᵐ x ∂(τ.prod volume), timeWeylShiftIntegral volume (a - b) u x =
      timeWeylShiftIntegral volume a u x - timeWeylShiftIntegral volume b u x := by
    filter_upwards [hia, hib] with x hia hib
    simpa only [timeWeylShiftIntegral, weylShiftIntegral, Pi.sub_apply, sub_mul] using integral_sub hia hib
  have hcu : MemLp (fun x ↦ conj (u x)) 2 (τ.prod volume) :=
    hu₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      (.of_forall fun x ↦ (Complex.norm_conj (u x)).le)
  have heq :
      (∫ x, timeWeylShiftIntegral volume (a - b) u x * conj (u x) ∂(τ.prod volume)).re =
        (∫ x, timeWeylShiftIntegral volume a u x * conj (u x) ∂(τ.prod volume)).re -
        (∫ x, timeWeylShiftIntegral volume b u x * conj (u x) ∂(τ.prod volume)).re := by
    have hai : Integrable (fun x ↦ timeWeylShiftIntegral volume a u x * conj (u x))
        (τ.prod volume) := ha₂.integrable_mul hcu
    have hbi : Integrable (fun x ↦ timeWeylShiftIntegral volume b u x * conj (u x))
        (τ.prod volume) := hb₂.integrable_mul hcu
    rw [integral_congr_ae (he.mono fun x hx ↦ by rw [hx, sub_mul]),
      integral_sub hai hbi, Complex.sub_re]
  have hh := memLp_timeWeylShiftIntegral (ν := (volume : Measure Space)) (A := Z) 0 0
    (ha.sub hb) hu
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hab t z ξ)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hZ)
    (C := ∫ z, Z z) (integral_nonneg hZ₀)
    (by simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hu₂)
  rw [← heq, Real.norm_eq_abs]
  refine (abs_re_integral_mul_conj_le (by simpa only [sub_zero, spatialFourierWeight_zero] using hh.1)
    hu₂).trans ?_
  have hn : lpNorm (timeWeylShiftIntegral volume (a - b) u) 2 (τ.prod volume) ≤
      (∫ z, Z z) * lpNorm u 2 (τ.prod volume) := by
    simpa only [sub_zero, spatialFourierWeight_zero] using hh.2
  exact (mul_le_mul_of_nonneg_right hn lpNorm_nonneg).trans_eq (by ring)

private theorem measurable_evaluated_amplitude_of_continuous_metric
    {T : Type*} [MeasurableSpace T]
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {q : WeylTestAmbient → ℝ} {p : T → WeylPhaseAmbient} {H N : T → ℝ}
    (hB : Continuous B) (hχ : Measurable χ) (hρ : Measurable ρ) (hq : Measurable q)
    (hp : Measurable p) (hH : Measurable H) (hN : Measurable N) :
    Measurable (evaluatedWeylJointAmplitude B χ ρ q p H N) := by
  let f (t : T) (ξ : Space) := compactWeylTestWithDirection B
    (fun y ↦ (χ y : ℂ)) (fun z ↦ (ρ z : ℂ) ^ 2) (fun x ↦ (q x : ℂ)) (p t) (H t) (N t) ξ
  have hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2) := by
    have hχm := Complex.continuous_ofReal.measurable.comp hχ
    have hρm := (Complex.continuous_ofReal.measurable.comp hρ).pow_const 2
    have hqm := Complex.continuous_ofReal.measurable.comp hq
    have hbe : Continuous (fun w : (WeylPhaseAmbient × Space) × Space ↦ B w.1 w.2) :=
      (hB.comp continuous_fst).clm_apply continuous_snd
    have hb := hbe.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hlen : Measurable (fun w : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hb)))
    unfold f compactWeylTestWithDirection compactWeylTest twoScaleCoordinates
    fun_prop
  change Measurable ((spatialFourierSlices (fun w ↦ f w.1.1 w.1.2 w.2)) ∘
    (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)))
  exact (measurable_spatialFourierSlices (T := T × Space) hf).comp
    ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

/-- Evaluated pairings converge uniformly along the bounded Fourier sequence
when the smooth metrics converge in the spatial jets of the limiting metric. -/
theorem eventually_norm_evaluatedWeylPairing_metric_sub_le
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {K : Set Space} {c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {B' : ℕ → WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {q : WeylTestAmbient → ℝ}
    (hK : IsCompact K) (hc : 0 < c)
    (hB : ContDiff ℝ 8 B) (hB' : ∀ i, ContDiff ℝ ∞ (B' i))
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hEll' : ∀ i p, p ∈ weylPhaseTorus → ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' i (p, y) v⟫_ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hq : ContDiff ℝ ∞ q)
    (hρm : Measurable ρ) (hρ : ∀ ξ, |ρ ξ| ≤ 1)
    (hjet : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ} {u : ℕ → T × Space → ℂ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n t, p n t ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 ≤ H n t)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n t, 0 < N n t)
    (hu : ∀ n, Measurable (u n)) (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    {M : ℝ} (hM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n, ‖evaluatedWeylPairing τ (B' i) χ ρ q (p n) (H n) (N n) (u n) -
      evaluatedWeylPairing τ B χ ρ q (p n) (H n) (N n) (u n)‖ ≤ ε := by
  let χc (y : Space) := (χ y : ℂ)
  let ρc (ξ : Space) := (ρ ξ : ℂ) ^ 2
  let Q (x : WeylTestAmbient) := (q x : ℂ)
  have hχcK : tsupport χc ⊆ K := by
    refine (closure_mono (show Function.support χc ⊆ Function.support χ from ?_)).trans hχK
    intro y hy hz
    exact hy (by simp only [χc, hz, Complex.ofReal_zero])
  have hρc ξ : ‖ρc ξ‖ ≤ 1 := by
    simp only [ρc, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hρ ξ)
  let D := compactFourierDecayConstant 4 K
  let J := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
  have hD : 0 ≤ D := by unfold D compactFourierDecayConstant; positivity
  have hJ : 0 ≤ J := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  let e := ε / (1 + D * J * M ^ 2)
  have he : 0 < e := div_pos hε (by positivity)
  filter_upwards [eventually_norm_fourier_compactWeylTestWithDirection_metric_sub_le hK hc
    hB (fun i ↦ (hB' i).of_le (by simp)) hEll hEll'
    (Complex.ofRealCLM.contDiff.comp hχ) hχcK (Complex.ofRealCLM.contDiff.comp hq) hρc hjet he]
    with i hi n
  let a := evaluatedWeylJointAmplitude (B' i) χ ρ q (p n) (H n) (N n)
  let b := evaluatedWeylJointAmplitude B χ ρ q (p n) (H n) (N n)
  let Z (z : Space) := (D * e) * japaneseBracket z ^ (-4 : ℤ)
  obtain ⟨ha, W, hW, haW⟩ := exists_evaluatedWeylJointAmplitude_envelope
    isCompact_weylPhaseTorus hK hc (hEll' i) (hB' i) hχ hχK hq hρm hρ
    (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n)
  have hb := measurable_evaluated_amplitude_of_continuous_metric hB.continuous
    hχ.continuous.measurable hρm hq.continuous.measurable (hp n) (hHm n) (hNm n)
  have hZ : Integrable Z := integrable_japaneseBracket_neg_four.const_mul _
  have hZ₀ z : 0 ≤ Z z :=
    mul_nonneg (mul_nonneg hD he.le) (zpow_nonneg (japaneseBracket_pos z).le _)
  have hab (t z ξ) : ‖(a - b) (t, z, ξ)‖ ≤ Z z := by
    refine (hi (p n t) (hpA n t) (H n t) (hH n t) (N n t) (hN n t) ξ z).trans ?_
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide))
      (mul_nonneg hD he.le)
  change ‖(∫ x, timeWeylShiftIntegral volume a (u n) x * conj (u n x) ∂(τ.prod volume)).re -
    (∫ x, timeWeylShiftIntegral volume b (u n) x * conj (u n x) ∂(τ.prod volume)).re‖ ≤ ε
  refine (norm_sub_joint_weyl_pairing_le ha hb (hu n) (hu₂ n) hW hZ hZ₀ haW hab).trans ?_
  have hZeq : (∫ z, Z z) = (D * e) * J := integral_const_mul ..
  rw [hZeq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2) (by positivity)).trans ?_
  have hh : e * (1 + D * J * M ^ 2) = ε := div_mul_cancel₀ _ (by positivity)
  calc
    D * e * J * M ^ 2 = e * (D * J * M ^ 2) := by ring
    _ ≤ e * (1 + D * J * M ^ 2) := mul_le_mul_of_nonneg_left (by linarith) he.le
    _ = ε := hh

private theorem exists_measure_of_ultrafilter_integrals
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (U : Ultrafilter ℕ)
    (μ : ℕ → Measure X) (hfin : ∀ n, IsFiniteMeasure (μ n))
    {E : ℝ} (hE : ∀ n, (μ n).real univ = E) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.Regular ∧ ν.real univ = E ∧
      ∀ f : C(X, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂μ n) (U : Filter ℕ) (𝓝 (∫ x, f x ∂ν)) := by
  let := hfin
  have hi (f : C(X, ℝ)) (n : ℕ) : Integrable f (μ n) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlim (f : C(X, ℝ)) :
      ∃ a : ℝ, Tendsto (fun n ↦ ∫ x, f x ∂μ n) (U : Filter ℕ) (𝓝 a) := by
    have hmem : ∀ᶠ n in (U : Filter ℕ), (∫ x, f x ∂μ n) ∈ Icc (- (E * ‖f‖)) (E * ‖f‖) := by
      exact .of_forall fun n ↦ abs_le.mp (by
        rw [← Real.norm_eq_abs, ← hE n, mul_comm]
        exact norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm))
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (U.map (fun n ↦ ∫ x, f x ∂μ n)) (by
        rw [Ultrafilter.mem_map]
        exact hmem)
    exact ⟨a, ha⟩
  choose l hl using hlim
  let Λ : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun f g ↦ tendsto_nhds_unique (hl (f + g)) ((hl f).add (hl g) |>.congr fun n ↦ by
        simp only [add_apply]
        exact (integral_add (hi f n) (hi g n)).symm)
      map_smul' := fun r f ↦ tendsto_nhds_unique (hl (r • f)) (by
        simpa only [smul_apply, integral_smul, RingHom.id_apply] using
          tendsto_const_nhds.smul (hl f)) }
  have hΛ (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ Λ f :=
    ge_of_tendsto' (hl f) fun _ ↦ integral_nonneg hf
  obtain ⟨ν, hν, hreg, hrep, hmass⟩ := exists_measure_of_positive_linearMap
    (LinearMap.id : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) denseRange_id 1 rfl Λ hΛ
  have h1 : Λ 1 = E := by
    apply tendsto_nhds_unique (hl (1 : C(X, ℝ)))
    simpa only [one_apply, integral_const, smul_eq_mul, mul_one, hE] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ E) (U : Filter ℕ) (𝓝 E))
  refine ⟨ν, hν, hreg, hmass.trans h1, fun f ↦ ?_⟩
  rw [show (∫ x, f x ∂ν) = Λ f from hrep f]
  exact hl f

private theorem tendsto_of_uniform_sub_approximation
    {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {L : ℝ}
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hv : Tendsto v (U : Filter ℕ) (𝓝 L))
    (hb : ∀ i, Tendsto (b i) atTop (𝓝 (v i)))
    (ha : ∀ ε > 0, ∀ᶠ i in atTop, ∀ n, ‖b i n - a n‖ ≤ ε) :
    Tendsto a atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨i, hi, hv'⟩ := (((ha _ hε').filter_mono hU).and
    (Metric.tendsto_nhds.1 hv _ hε')).exists
  filter_upwards [Metric.tendsto_nhds.1 (hb i) _ hε'] with n hn
  have hh := dist_triangle4 (a n) (b i n) (v i) L
  have hs : dist (a n) (b i n) ≤ ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact hi n
  linarith only [hh, hs, hn, hv']

/-- A common displacement measure for the finite-regularity torus metric.
Its mass is the subsequential displacement energy. The same subsequence gives
all smooth probe limits and preserves the corner of the two frequency faces. -/
theorem exists_subseq_scalar_faces_of_finite_metric
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R c ε Rρ Rext : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {B₀ : Space →L[ℝ] Space}
    {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ 8 B) (hExt : ∀ p y, Rext ≤ ‖y‖ → B (p, y) = B₀)
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε) (hRρ : 0 ≤ Rρ)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (hNtop : ∀ R' : ℝ, ∀ᶠ n in atTop, ∀ t, R' ≤ N n t)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    {u : ℕ → T × Space → ℂ} (hum : ∀ n, Measurable (u n))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hloc : Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (u n) - u n)
        2 (τ.prod volume)) atTop (𝓝 0)) :
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    ∃ (σ : ℕ → ℕ) (μ : Measure X), StrictMono σ ∧ IsFiniteMeasure μ ∧ μ.Regular ∧
      Tendsto (fun n ↦ lpNorm (u (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 (μ.real univ)) ∧
      (∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (u (σ n))) atTop (𝓝 (∫ x : X, q x ∂μ))) ∧
      (∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := by
  intro X
  obtain ⟨B', hB', hEll', _, hjet⟩ := exists_smooth_torus_metric_approximation hc hB hEll hExt
  let P (i : ℕ) (σ : ℕ → ℕ) : Prop :=
    ∃ μ : Measure X, IsFiniteMeasure μ ∧
      Tendsto (fun n ↦ lpNorm (u (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 (μ.real univ)) ∧
      ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing τ (B' i) χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (u (σ n))) atTop (𝓝 (∫ x : X, q x ∂μ))
  have hsub i {σ ψ : ℕ → ℕ} (_ : StrictMono σ) (hψ : Tendsto ψ atTop atTop) (h : P i σ) :
      P i (σ ∘ ψ) := by
    obtain ⟨μ, hfin, hE, hq⟩ := h
    exact ⟨μ, hfin, hE.comp hψ, fun q h ↦ (hq q h).comp hψ⟩
  have hcongr i {σ ψ : ℕ → ℕ} (hψ : σ =ᶠ[atTop] ψ) (h : P i σ) : P i ψ := by
    obtain ⟨μ, hfin, hE, hq⟩ := h
    exact ⟨μ, hfin, hE.congr' (hψ.mono fun _ hx ↦ by rw [hx]),
      fun q h ↦ (hq q h).congr' (hψ.mono fun _ hx ↦ by rw [hx])⟩
  obtain ⟨M, hM⟩ := hu.2.1
  have hex i (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (σ ∘ ψ) := by
    have hf : free_of_bounded_frequencies (τ.prod volume) (u ∘ σ) :=
      ⟨fun n ↦ hu.1 (σ n), ⟨M, fun n ↦ hM (σ n)⟩,
        fun b ↦ (hu.2.2 b).comp hσ.tendsto_atTop⟩
    obtain ⟨ψ, μ, hψ, hfin, _, hE, hq, _⟩ :=
      exists_subseq_scalar_faces_of_smooth_metric hXS (half_pos hc) (hEll' i) (hB' i)
        hχ hχ₀ hχK hρ hρb hε hRρ hlo hhi (fun n ↦ hp (σ n)) (fun n ↦ hpA (σ n))
        (fun n ↦ hHm (σ n)) (fun n ↦ hH (σ n)) (fun n ↦ hNm (σ n)) (fun n ↦ hN (σ n))
        (fun R' ↦ hσ.tendsto_atTop.eventually (hNtop R')) κ hκ (fun n ↦ hum (σ n)) hf
        (hloc.comp hσ.tendsto_atTop)
    exact ⟨ψ, hψ, μ, hfin, hE, fun _ h ↦ hq h⟩
  obtain ⟨σ, hσ, hP⟩ := exists_strictMono_diagonal_subseq P hsub hcongr hex
  choose μ hfin hE hlim using hP
  let : CompactSpace X :=
    isCompact_iff_compactSpace.mp (isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _))
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hmass i : (μ i).real univ = (μ 0).real univ := tendsto_nhds_unique (hE i) (hE 0)
  obtain ⟨ν, hν, hreg, hνmass, hνlim⟩ := exists_measure_of_ultrafilter_integrals U μ hfin hmass
  let K := Metric.closedBall (0 : Space) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hslice j (hj : j ≤ 8) e (he : 0 < e) :
      ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
          iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ e := by
    filter_upwards [hjet _ (isCompact_weylPhaseTorus.prod hK) j hj e he] with i hi p hp y hy
    have hd : ContDiff ℝ j (B' i - B) :=
      ((hB' i).of_le (by simp)).sub (hB.of_le (by exact_mod_cast hj))
    have hf : ContDiff ℝ j (fun x ↦ B' i (p, x)) :=
      ((hB' i).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hg : ContDiff ℝ j (fun x ↦ B (p, x)) :=
      (hB.of_le (by exact_mod_cast hj)).comp (contDiff_const.prodMk contDiff_id)
    rw [← iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt]
    refine (norm_iteratedFDeriv_spatial_restriction_le (p := p) (y := y) hd).trans ?_
    rw [iteratedFDeriv_sub_apply ((hB' i).contDiffAt.of_le (by simp))
      ((hB.of_le (by exact_mod_cast hj)).contDiffAt)]
    exact hi _ ⟨hp, hy⟩
  have hqtrue {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p (σ n)) (H (σ n)) (N (σ n)) (u (σ n)))
        atTop (𝓝 (∫ x : X, q x ∂ν)) := by
    let Q : C(X, ℝ) := ⟨fun x ↦ q x, hq.continuous.comp continuous_subtypeVal⟩
    apply tendsto_of_uniform_sub_approximation U hU (hνlim Q) (fun i ↦ hlim i q hq)
    intro e he
    exact (eventually_norm_evaluatedWeylPairing_metric_sub_le hK (half_pos hc) hB hB'
      (fun p hp y v ↦ (mul_le_mul_of_nonneg_right (by linarith only [hc]) (sq_nonneg ‖v‖)).trans
        (hEll p hp y v))
      hEll' hχ hχK hq hρ.continuous.measurable hρb hslice hp hpA hHm hH hNm hN hum hu.1 hM he).mono
        (fun _ hi n ↦ hi (σ n))
  let := hν
  refine ⟨σ, ν, hσ, hν, hreg, hνmass ▸ hE 0, hqtrue, ?_⟩
  exact ae_two_scale_faces_of_evaluatedWeylPairing_limits ν (fun n ↦ hH (σ n))
    (fun R' ↦ hσ.tendsto_atTop.eventually (hNtop R')) hqtrue

/-- The scalar displacement of a vanishing unweighted input has a common
finite-metric measure whenever it escapes bounded frequencies. Its plateau
localization follows from the displacement commutator estimate. -/
theorem exists_subseq_graph_scalar_displacement_faces
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {r R c ε Rρ Rext : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {B₀ : Space →L[ℝ] Space}
    {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ 8 B) (hExt : ∀ p y, Rext ≤ ‖y‖ → B (p, y) = B₀)
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ y, 0 ≤ χ y) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε) (hRρ : 0 ≤ Rρ)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (hNtop : ∀ R' : ℝ, ∀ᶠ n in atTop, ∀ t, R' ≤ N n t)
    {a : ℕ → ℝ × Space × Space → ℂ} {W : Space → ℝ} {A D : ℝ}
    (ha : ∀ n, Measurable (a n)) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hWm : Measurable W) (hW₀ : ∀ z, 0 ≤ W z)
    (hW : Integrable (fun z ↦ W z * (1 + ‖z‖)) ν)
    (hW₂ : Integrable (fun z ↦ (W z * (1 + ‖z‖)) * (1 + ‖z‖)) ν)
    (haA : ∀ n t z x, ‖a n (t, z, x)‖ ≤ W z * A * japaneseBracket x)
    (haD : ∀ n t z x y, ‖a n (t, z, x) - a n (t, z, y)‖ ≤ W z * D * ‖x - y‖)
    (κ : 𝓢(Space, ℂ)) (hκχ : ∀ y, κ y = (χ y : ℂ))
    (w : ℕ → ℝ → 𝓢(Space, ℂ)) (hκ : ∀ n t y, κ y * w n t y = w n t y)
    (hw : ∀ n, Measurable (fun x : ℝ × Space ↦ w n x.1 x.2)) :
    let u n := spatialFourierSlices (fun x : ℝ × Space ↦ w n x.1 x.2)
    let v n := timeWeylShiftIntegral ν (a n) (u n)
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    (∀ n, MemLp (u n) 2 (τ.prod volume)) →
    Tendsto (fun n ↦ lpNorm (u n) 2 (τ.prod volume)) atTop (𝓝 0) →
    (∀ n, Measurable (v n)) → free_of_bounded_frequencies (τ.prod volume) v →
    ∃ (σ : ℕ → ℕ) (μ : Measure X), StrictMono σ ∧ IsFiniteMeasure μ ∧ μ.Regular ∧
      Tendsto (fun n ↦ lpNorm (v (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 (μ.real univ)) ∧
      (∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (v (σ n))) atTop (𝓝 (∫ x : X, q x ∂μ))) ∧
      (∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := by
  intro u v X hu hzero hv hfree
  exact exists_subseq_scalar_faces_of_finite_metric hXS hc hEll hB hExt hχ hχ₀ hχK hρ hρb
    hε hRρ hlo hhi hp hpA hHm hH hNm hN hNtop κ hκχ hv hfree
    (tendsto_lpNorm_scalar_displacement_sub_spatial_plateau ha hA hD hWm hW₀ hW hW₂
      haA haD κ w hκ hw hu hzero)

end NLW
