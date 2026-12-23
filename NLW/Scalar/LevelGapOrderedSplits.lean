module

public import NLW.Scalar.LevelGapRealizedRemainders
public import NLW.Scalar.LevelGapRealizedBudget

public import NLW.Scalar.LevelGapDisplacementEstimate

import all NLW.Scalar.LevelGapScheduledAction
import all NLW.Scalar.LevelGapDriftPairing
import NLW.Scalar.LevelGapUniformCosts
import all NLW.Scalar.LevelGapCommonPlateau
import all NLW.Scalar.LevelAdjointNormComparison
import all NLW.Scalar.LevelGapScheduledError
import all NLW.Scalar.LevelGapPhysicalAssembly
import all NLW.Scalar.LevelGapNeighborCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Ordered Fourier splits for the level-gap commutator -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

private theorem fourier_ordered_gap_inputs
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} {a H : ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w)
    (bs : Fin 3 → Sc) (s st : Sc) (hb : ∀ k y, bs k y = (B k (a, y) : ℂ))
    (hs : ∀ y, s y = (w (a, y) : ℂ))
    (hst : ∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates)
      (scalarSliceMap a y)) :
    let s₁ : Sc := ((H : ℂ)⁻¹) • s
    let s₂ : Sc := st + adjointSpatialDriftSlice bs s
    (⇑(𝓕 s₁ : Sc) = fun ξ ↦ weightedLevelTestFourier (fun z ↦ H⁻¹ * w z) (a, ξ)) ∧
    (⇑(𝓕 s₂ : Sc) = fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)) := by
  intro s₁ s₂
  have hf (v : Sc) (f : ST → ℝ) (hv : ∀ y, v y = (f (a, y) : ℂ)) :
      ⇑(𝓕 v : Sc) = fun ξ ↦ weightedLevelTestFourier f (a, ξ) := by
    rw [SchwartzMap.fourier_coe, funext hv]
    rfl
  constructor
  · apply hf
    intro y
    change (H : ℂ)⁻¹ * s y = (↑(H⁻¹ * w (a, y)) : ℂ)
    rw [hs, Complex.ofReal_mul, Complex.ofReal_inv]
  · apply hf
    intro y
    change st y + adjointSpatialDriftSlice bs s y =
      (↑(physicalLevelTimeDerivative w (a, y) + physicalLevelSpatialTransport B w (a, y)) : ℂ)
    have ht := (hst y).trans (congrFun (scalarTimeDeriv_levelCoordinateTest hw) (scalarSliceMap a y))
    change st y = (physicalLevelTimeDerivative w (a, y) : ℂ) at ht
    rw [adjointSpatialDriftSlice_eq_scheduled_spatialTransport a hB hw bs s hb hs,
      ht, Complex.ofReal_add]

/-- Section 9.2, Lemma 9.4: the midpoint jet/drift, Poisson/drift, and cubic differential estimates
supply the five ordered operator splits on the physical displacement and velocity. The hypotheses
concern the measurable symbol jets and their shift moments, not the resulting operator errors. -/
theorem exists_level_gap_ordered_splits_of_moments
    {H : ℝ → ℝ} (hH : ∀ a, 0 < H a) (hHs : ContDiff ℝ ∞ H)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    {K width : ℕ → ℝ} (i : ℕ) {c M C : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hwid : 0 < width i)
    (hEll : ∀ (a : ℝ) (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
      (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2)
    (y₀ : Space) {Lq Ld Lf : ℝ} (hLq : 0 ≤ Lq) (hLd : 0 ≤ Ld) (hLf : 0 ≤ Lf)
    (Uq Ud Uf : ℕ → ℝ) (hUq : ∀ n, 0 ≤ Uq n) (hUd : ∀ n, 0 ≤ Ud n) :
    ∃ L ≥ (0 : ℝ), ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
    ∀ a, H a ≤ 1 → ∀ {B : Fin 3 → ST → ℝ} {w : ST → ℝ},
    (∀ k, ContDiff ℝ ∞ (B k)) → ContDiff ℝ ∞ w →
    ∀ (b : ℝ) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
      (g₀ : Fin 3 → Fin 3 → ℝ) (bs : Fin 3 → Sc) (s st : Sc),
    (∀ k y, bs k y = (B k (a, y) : ℂ)) → (∀ y, s y = (w (a, y) : ℂ)) →
    (∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates)
      (scalarSliceMap a y)) →
    ∀ (A : Space → ℝ),
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let q := levelMetricComplementWeylAmplitude H g lo hi a y₀
    let qj := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 1
    let Ad := levelGapDriftDensity B a
    let Af := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
    Measurable A → (∀ z, 0 ≤ A z) →
    Measurable (Function.uncurry qj) →
    Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2) →
    (∀ z, ContDiff ℝ 3 (q z)) → (∀ z, ContDiff ℝ 3 (qj z)) →
    (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (q z) ξ‖ ≤ A z * H a ^ j) →
    (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (qj z) ξ‖ ≤ A z * H a ^ j) →
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
    (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lq →
    (∫ z, Ad z * (1 + ‖z‖) ^ 5) ≤ Ld →
    (∫ z, Af z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lf →
    ∀ n : ℕ,
    let m := 2 * (2 * n + 25)
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (m + 5)) Σ →
    (∫ z, A z * (1 + ‖z‖) ^ (m + 5) ∂Σ) ≤ Uq n * (H a)⁻¹ ^ (2 * n + 25 + 6) →
    (∫ z, Ad z * (1 + ‖z‖) ^ (m + 5)) ≤ Ud n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
    (∫ z, Af z * (1 + ‖z‖) ^ (m + 5) ∂Σ) ≤ Uf n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    let sd := adjointSpatialDriftSlice bs s
    let z₁ := T ((((H a : ℂ)⁻¹) • s : Sc).toLp 2 volume)
    let Z : Fin 5 → L² := ![z₁, T (sd.toLp 2 volume), z₁, z₁, T ((st + sd).toLp 2 volume)]
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
    ∃ R E : Fin 5 → L² →L[ℂ] L²,
      (∀ k, ‖R k‖ ≤ H a * L) ∧ (∀ k, ‖E k‖ ≤ D n * H a ^ (2 * n + 20)) ∧
      (∀ k, levelGapOrderedLowerErrors H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U₁ U₂ k =ᵐ[volume]
        (R k (P (Z k)) + E k (Z k) : L²)) := by
  obtain ⟨L, hL, D, hD, hsplit⟩ := exists_realized_gap_five_row_budget hH hHs hg i
    hc hM hcM hC hK hwid hEll y₀ hLq hLd hLf Uq Ud Uf hUq hUd
  refine ⟨L, hL, D, hD, ?_⟩
  intro a ha B w hB hw b q₂ q₁ q₀ g₀ bs s st hb hs hst A lo hi q qj Ad Af
    hAm hA hqjm hqd hq₃ hqj₃ hqJ hqjJ hAi hAL hAdL hAfL n m hAhi hAU hAdU hAfU U₁ U₂ sd z₁ Z P
  obtain ⟨hfm, hfd⟩ := measurable_level_gap_displacement_synthesis_covector q₂ q₁ q₀ g₀ b (H a)
  obtain ⟨hf₃, hfJ⟩ := level_gap_displacement_synthesis_covector_jets q₂ q₁ q₀ g₀ b (hH a).le ha
  obtain ⟨R, E, hR, hE, he, _⟩ := hsplit a ha bs hb s st (ν := Σ) _ A Af
    hAm (measurable_levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b) hA
    (levelGapDisplacementShiftDensity_nonneg q₂ q₁ q₀ g₀ b) hqjm hfm hqd hfd hq₃ hqj₃
    (fun z ↦ (hf₃ z).of_le (by simp)) hqJ hqjJ hfJ hAi
    (integrable_levelGapDriftDensity_one_add_pow bs hb 5)
    (integrable_levelGapDisplacementShiftDensity_moment q₂ q₁ q₀ g₀ b 5) hAL hAdL hAfL n hAhi
    (integrable_levelGapDriftDensity_one_add_pow bs hb (m + 5))
    (integrable_levelGapDisplacementShiftDensity_moment q₂ q₁ q₀ g₀ b (m + 5)) hAU hAdU hAfU
  obtain ⟨h₁, h₂⟩ := fourier_ordered_gap_inputs (H := H a) hB hw bs s st hb hs hst
  change _ = U₁ at h₁
  change _ = U₂ at h₂
  refine ⟨R, E, hR, hE, fun k ↦ ?_⟩
  rw [← h₁, ← h₂]
  unfold levelGapOrderedLowerErrors
  have hzero : levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 0 = q :=
    funext fun z ↦ funext fun ξ ↦ levelMetricComplementTimeJetAmplitude_zero H g lo hi a y₀ z ξ
  simp only [hzero]
  exact he k

private theorem sq_gap_truncation_le {H X Y E Z : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1)
    (hZ : 0 ≤ Z) (h : Z ≤ E * H ^ 3 * (X + Y)) :
    Z ^ 2 ≤ (2 * E ^ 2) * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  have hP : H ^ (6 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH.1 hH.2 (by norm_num)
  have hxy : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by nlinarith only [sq_nonneg (X - Y)]
  calc
    _ ≤ (E * H ^ 3 * (X + Y)) ^ 2 := pow_le_pow_left₀ hZ h 2
    _ = E ^ 2 * (H ^ (6 : ℕ) * (X + Y) ^ 2) := by ring
    _ ≤ E ^ 2 * (H ^ (1 / 4 : ℝ) * (2 * (X ^ 2 + Y ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hP hxy (sq_nonneg _) (Real.rpow_nonneg hH.1.le _))
        (sq_nonneg _)
    _ = _ := by ring

/-- Section 9.2, Lemma 9.4: the fourth (proper-kernel truncation) row has a budget fixed before the
scale, the graph coefficients and the delays. The time-only fast potential cancels in the truncation
but is retained in the source norm. -/
theorem exists_uniform_realized_level_gap_truncation_row
    {r c δ J : ℝ} (hr : 0 < r) (hc : 0 < c) (hδ : 0 < δ)
    {D K width : ℕ → ℝ} (hD : ∀ n, 1 ≤ D n)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i) (loss : ℕ) :
    ∃ Ctr : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ Ctr i n) ∧
    ∀ {h b : ℝ}, 0 < h → h ≤ 1 →
    ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {W : ST → ℝ} {V₀ : ℝ → ℝ},
    (∀ j k, ContDiff ℝ ∞ (g j k)) → (∀ j, ContDiff ℝ ∞ (B j)) →
    ContDiff ℝ ∞ W → ContDiff ℝ ∞ V₀ →
    (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g j k z * ξ j * ξ k) →
    (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
    ∀ {M : ℝ → ℝ}, (∀ s, 1 ≤ M s) →
    (∀ j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B j) (fun z ↦ M z.1)) →
    (∀ j k, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g j k) (fun z ↦ M z.1)) →
    (∀ z, ‖W z‖ ≤ M z.1) → (∀ s, ‖b‖ ≤ M s) →
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    ∀ {A t : ℕ → ℝ}, (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
    ∀ (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {a : ℝ}, 0 ≤ a → H a ≤ Real.exp (-1) → M a ≤ J * (H a ^ loss)⁻¹ →
    let n := delayedLevelCount A hs a
    let jet := fun (x : Space) (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
      (fun t ↦ levelScheduleMetric g t x) a
    ContDiff ℝ ∞ jet →
    (∀ k ≤ 2 * (n + loss + 8) + 2, ∀ x,
      ‖iteratedFDeriv ℝ k jet x‖ ≤ D n ^ k * D n / Real.sqrt (H a) ^ k) →
    ∀ {w : ST → ℝ}, ContDiff ℝ ∞ w → HasCompactSupport w →
    ∀ (γ C : ℝ) (i j : ℕ),
    let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
      (levelTransitionHi K width i)
    let P := physicalLevelOperator B g V b
    let Q := fun χ f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel χ p) f
    let comm := fun χ ↦ P (Q χ w) - Q χ (P w)
    let θ := levelRamp (A i) (Real.sqrt (A i))
    let E := fun z : ST ↦ θ z.1 * (comm (levelMidpointDiagonal r) z - comm (fun _ ↦ 1) z)
    let F := smoothLevel γ (δ / 32) A t j
    let f := fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F E) (a, ξ)
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let q := physicalLevelTestPairs H A kernels w
    let X := lpNorm (levelWeightedOutput (levelDelayLog h δ a)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume
    let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K γ h δ C (a, ξ))⁻¹ •
      weightedLevelTestFourier (P w) (a, ξ)) 2 volume
    ∃ e : L², f =ᵐ[volume] e ∧ ‖e‖ ^ 2 ≤ Ctr i n * (H a ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  choose Ttr hTtr hcost using fun i n ↦
    exists_scheduled_level_gap_truncation_error (J := J) hr hc (hD n)
      (K := K) (width := width) i n loss (hK i) (hwid i) δ hδ.le
  refine ⟨fun i n ↦ 2 * Ttr i n ^ 2, fun i n ↦ mul_nonneg two_pos.le (sq_nonneg _), ?_⟩
  intro h b hh hh₁ g B W V₀ hg hB hW hV₀ hell htime M hM hBs hgs hWs hbs H V
    A t ht hA hs a ha hsmall hMa n jet hj hjB w hw hwc γ C i j p P Q comm θ E F f kernels q X Y
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hV : ContDiff ℝ ∞ V :=
    ((((hHs.inv fun s ↦ (hHp s).ne').pow 2).mul
      (hV₀.comp (contDiff_levelGapFastPhase hh hδ))).comp contDiff_fst).add hW
  obtain ⟨hu, hud, hU, hX, hY⟩ := physical_gap_scheduled_source_slice_norms (K := K) (width := width)
    (γ := γ) (C := C) (r := r) (b := b) hs ht hA hh hh₁ hδ.le ha hB hg hV hw hwc
  let U := fun ξ ↦ weightedLevelTestFourier (P w) (a, ξ)
  obtain ⟨_, heL, heB⟩ := hcost i n hh ha hh₁ hsmall A t hs hA ht rfl
    hB hg hW hw hwc hell htime hj hjB hM hMa hBs hgs hWs hbs (U := U) hu hud hU j
  obtain ⟨hlo, hl, hi, _, _⟩ := levelTransition_bounds (hK i) (hwid i)
  have hsub := level_gap_free_and_proper_sub_fast_potential (b := b) (r := r)
    (V₀ := V₀) hh hδ hc ((half_pos (hK i)).le.trans hlo.le) (hl.trans hi) hB hg hW hV₀ hw hwc hell
  let ew (x : Space) : ℂ := (θ a *
    ((physicalLevelOperator B g W b (Q (levelMidpointDiagonal r) w) (a, x) -
        Q (levelMidpointDiagonal r) (physicalLevelOperator B g W b w) (a, x)) -
      (physicalLevelOperator B g W b (Q (fun _ ↦ 1) w) (a, x) -
        Q (fun _ ↦ 1) (physicalLevelOperator B g W b w) (a, x))) : ℝ)
  have heq : (fun x ↦ (E (a, x) : ℂ)) = ew := funext fun x ↦
    congrArg (fun v : ST → ℝ ↦ ((θ a * v (a, x) : ℝ) : ℂ)) hsub
  have hf : f = Real.exp (-F a) • 𝓕 ew := by
    rw [show f = Real.exp (-F a) • 𝓕 (fun x ↦ (E (a, x) : ℂ)) from
      fourier_gap_weighted_slice F E a, heq]
  have heL' : MemLp (𝓕 ew) 2 volume := heL
  have hfL : MemLp f 2 volume := hf ▸ (heL'.const_smul (Real.exp (-F a)))
  refine ⟨hfL.toLp f, hfL.coeFn_toLp.symm, ?_⟩
  rw [Lp.norm_toLp, toReal_eLpNorm, hf, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply sq_gap_truncation_le ⟨hHp a, hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))⟩
    (mul_nonneg (Real.exp_pos _).le lpNorm_nonneg)
  change X = _ at hX
  change Y = _ at hY
  rw [hX, hY]
  exact heB

/-- Compare (9.3), for Lemma 9.4: common normalized spatial drift jets give the two
projected-transport moments uniformly before the physical scale. The exponent `n + 8` cancels the
entire high-moment scale loss.
-/
theorem exists_uniform_gap_projected_transport_moments
    {S : Set Space} (hS : IsCompact S) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 < C)
    {J K : ℕ → ℝ} (hJ : ∀ n, 0 ≤ J n) (hK : ∀ i, 0 < K i) :
    ∃ (M : ℝ) (D : ℕ → ℕ → ℝ), 0 ≤ M ∧ (∀ i n, 0 ≤ D i n) ∧
    ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ bs : Fin 3 → Sc,
      (∀ i, tsupport (bs i : Space → ℂ) ⊆ S) →
      (∀ i x, ‖bs i x‖ ≤ L) →
      (∀ i x, ‖iteratedFDeriv ℝ 3 (bs i : Space → ℂ) x‖ ≤ L) →
      (∀ i n x, ‖iteratedFDeriv ℝ n (bs i : Space → ℂ) x‖ ≤ J n * H ^ (-(n : ℝ) / 2)) →
      (2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z) ≤ M ∧
      ∀ i n : ℕ,
        (K i / (2 * C) / 2)⁻¹ ^ (2 * n + 13) *
          (2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z ^ (2 * n + 14)) *
          H ^ (n + 8) ≤ D i n := by
  obtain ⟨M, U, hM, hU, hmoment⟩ := exists_uniform_level_gap_drift_moment_constants hS hL hJ
  let ρ (i : ℕ) := K i / (2 * C) / 2
  have hρ (i : ℕ) : 0 < ρ i := div_pos (div_pos (hK i) (mul_pos two_pos hC)) two_pos
  refine ⟨M, fun i n ↦ (ρ i)⁻¹ ^ (2 * n + 13) * U (2 * n + 13), hM,
    fun i n ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (hρ i).le) _) (hU _), ?_⟩
  intro H hH hH₁ bs hs hb h₃ hhi
  obtain ⟨hMb, hUb⟩ := hmoment hH hH₁ bs hs hb h₃ hhi
  refine ⟨hMb, fun i n ↦ ?_⟩
  have h := hUb (2 * n + 13)
  rw [show 2 * n + 13 + 1 = 2 * n + 14 by omega,
    show -(((2 * n + 13 + 3 : ℕ) : ℝ) / 2) = -((n + 8 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hH.le, Real.rpow_natCast] at h
  have hp := pow_pos hH (n + 8)
  have hpow := pow_nonneg (inv_nonneg.mpr (hρ i).le) (2 * n + 13)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hpow) hp.le).trans_eq ?_
  change (ρ i)⁻¹ ^ (2 * n + 13) * (U (2 * n + 13) * (H ^ (n + 8))⁻¹) * H ^ (n + 8) = _
  rw [mul_assoc ((ρ i)⁻¹ ^ (2 * n + 13)), mul_assoc (U _), inv_mul_cancel₀ hp.ne', mul_one]

/-- Section 9.2, Lemma 9.4: pay the ordered lower row in the exact scheduled density using common
upper bounds for the two transport moments. The displayed budget uses neither the reference scale
nor the delays. -/
theorem exists_scheduled_gap_ordered_lower_row_of_moment_bounds
    {K width : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ i j, i < j → 2 * C ^ 2 * K i < K j)
    (L M : ℕ → ℝ) (D N : ℕ → ℕ → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hD : ∀ i n, 0 ≤ D i n) :
    ∃ Low : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ Low i n) ∧
    ∀ {h δ : ℝ}, 0 < h → h ≤ 1 → 0 ≤ δ →
    ∀ {A t : ℕ → ℝ}, (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
    ∀ (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {a : ℝ}, 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
    ∀ (γ r b : ℝ) (i j : ℕ), i ≤ j →
    ∀ {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
    (∀ k, ContDiff ℝ ∞ (B k)) → (∀ k l, ContDiff ℝ ∞ (g k l)) →
    ContDiff ℝ ∞ V → ContDiff ℝ ∞ w → HasCompactSupport w →
    ∀ (y₀ : Space) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
      (g₀ : Fin 3 → Fin 3 → ℝ) (bs : Fin 3 → Sc) (s st U : Sc),
    (∀ k y, bs k y = (B k (a, y) : ℂ)) → (∀ y, s y = (w (a, y) : ℂ)) →
    (∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates)
      (scalarSliceMap a y)) →
    (∀ y, U y = (physicalLevelOperator B g V b w (a, y) : ℂ)) →
    let H := sourceScheduleScale h δ
    let n := delayedLevelCount A hs a
    let m := 2 * n + 13
    (2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z) ≤ M i →
    (K i / (2 * C) / 2)⁻¹ ^ m *
      (2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z ^ (m + 1)) * H a ^ (n + 8) ≤ N i n →
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let θ := levelRamp (A i) (Real.sqrt (A i))
    let F := smoothLevel γ (δ / 32) A t j
    let q := physicalLevelTestPairs H A
      (levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width)) w
    let X := lpNorm (levelWeightedOutput (levelDelayLog h δ a)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume
    let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K γ h δ C (a, ξ))⁻¹ •
      weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume
    let ρ := H a ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    let e := levelGapOrderedLowerErrors H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U₁ U₂
    let sd := adjointSpatialDriftSlice bs s
    let z₁ := T ((((H a : ℂ)⁻¹) • s : Sc).toLp 2 volume)
    let Z : Fin 5 → L² := ![z₁, T (sd.toLp 2 volume), z₁, z₁, T ((st + sd).toLp 2 volume)]
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
    ∀ (R E : Fin 5 → L² →L[ℂ] L²), (∀ k, ‖R k‖ ≤ H a * L i) →
      (∀ k, ‖E k‖ ≤ D i n * H a ^ (2 * n + 20)) →
      (∀ k, e k =ᵐ[volume] (R k (P (Z k)) + E k (Z k) : L²)) →
      ∃ low : L², (low : Space → ℂ) =ᵐ[volume] levelGapOrderedLowerRow H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U₁ U₂ ∧
        ‖((θ a * Real.exp (-F a)) • low : L²)‖ ^ 2 ≤ Low i n * ρ := by
  let Low i n := 128 * (L i ^ 2 * (10 * (48 * (1 + M i ^ 2) + 24 * N i n ^ 2)) +
    D i n ^ 2 * (32 * (1 + M i) ^ 2))
  refine ⟨Low, fun i n ↦ by dsimp only [Low]; positivity, ?_⟩
  intro h δ hh hh₁ hδ A t ht hA hs a ha hlog γ r b i j hij B g V w hB hg hV hw hwc
    y₀ q₂ q₁ q₀ g₀ bs s st U hb hs₀ hst hU H n m hM hN lo hi θ F q X Y ρ U₁ U₂ e sd z₁ Z P R E hR hE he
  have hHp : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hst' (y : Space) : st y = (physicalLevelTimeDerivative w (a, y) : ℂ) :=
    (hst y).trans (congrFun (scalarTimeDeriv_levelCoordinateTest hw) (scalarSliceMap a y))
  obtain ⟨hX, hY⟩ := realized_gap_schwartz_annular_density_eq (C := C) (γ := γ)
    hs ht hA hh hh₁ hδ ha hB hg hV hw hwc
    (levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width))
    s st U hs₀ hst' hU
  have hθ : θ a ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hv : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates) :=
    Complex.ofRealCLM.contDiff.comp (hw.comp levelPhysicalCoordinates.contDiff)
  obtain ⟨low, hlow, _, hl⟩ := scheduled_gap_lower_schwartz_rows_sq_le ht hA hs hC hK hsep
    hh hh₁ hδ ha hlog γ i j hij bs s st U hB hv hb hs₀ hst hθ (hL i) (hD i n) R E e hR hE he
  refine ⟨low, hlow.symm, ?_⟩
  let M' := 2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z
  let N' := (K i / (2 * C) / 2)⁻¹ ^ m *
      (2 * ∫ z, projectedTransportDensity bs z * japaneseBracket z ^ (m + 1)) * H a ^ (n + 8)
  have hM' : 0 ≤ M' := mul_nonneg two_pos.le
    (integral_nonneg fun z ↦ mul_nonneg (projectedTransportDensity_nonneg bs z) (japaneseBracket_pos z).le)
  have hN' : 0 ≤ N' := by
    have hCp := zero_lt_one.trans_le hC
    have hKp := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
    exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr
      (div_pos (div_pos hKp (mul_pos two_pos hCp)) two_pos).le) _)
      (mul_nonneg two_pos.le (integral_nonneg fun z ↦ mul_nonneg (projectedTransportDensity_nonneg bs z)
        (pow_nonneg (japaneseBracket_pos z).le _)))) (pow_nonneg hHp.le _)
  change X = _ at hX
  change Y = _ at hY
  dsimp only [ρ]
  rw [hX, hY]
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hHp.le _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  change 128 * (L i ^ 2 * (10 * (48 * (1 + M' ^ 2) + 24 * _ ^ 2)) +
    D i n ^ 2 * (32 * (1 + M') ^ 2)) ≤ Low i n
  have hnm : n + 5 + (n + 8) = m := by dsimp only [m]; omega
  have hnm' : (sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs a).card + 5 +
      ((sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs a).card + 8) = m := hnm
  rw [hnm']
  change 128 * (L i ^ 2 * (10 * (48 * (1 + M' ^ 2) + 24 * N' ^ 2)) +
    D i n ^ 2 * (32 * (1 + M') ^ 2)) ≤ Low i n
  have hm₂ := pow_le_pow_left₀ hM' (show M' ≤ M i from hM) 2
  have hn₂ := pow_le_pow_left₀ hN' (show N' ≤ N i n from hN) 2
  have hmf := pow_le_pow_left₀ (add_nonneg zero_le_one hM')
    (add_le_add_right (show M' ≤ M i from hM) 1) 2
  dsimp only [Low]
  gcongr

/-- Proof of Lemma 9.4: choose the bounded identity-square blocks simultaneously for all levels and
times, with no dependence on the ramp phase. This is the block realization required by the
integrated stage-remainder estimate. -/
theorem exists_scheduled_gap_identity_square_blocks
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hgout : ∀ t x, x ∉ S → ∀ i k, g i k (t, x) = g₀ i k)
    {c h δ : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    {K width : ℕ → ℝ} (hwid : ∀ i, 0 < width i) (hwK : ∀ i, width i < K i)
    (V₀ : ℝ → ℝ) (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ Q : ℕ → ℝ → Fin 2 → Fin 2 → L² →L[ℂ] L²,
    ∀ (Θ : ℕ → ℝ → ℝ) i a l k u,
      let W := levelGapPhysicalMatrixKernel
        (levelGapPhysicalProfile V₀ (Smat i)
          (levelGapRadialCutoff ((2 * Real.pi) * K i) ((2 * Real.pi) * width i)) 1
          (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ) (Θ i) a) y₀
      Q i a l k u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ l k) u := by
  let κ := 2 * Real.pi
  have hκ : 0 < κ := mul_pos two_pos Real.pi_pos
  choose Q hQ using fun i ↦ exists_level_gap_identity_square_block (δ := δ) hS hy₀ hg hgout
    hc hh (mul_pos hκ (hwid i)) (mul_lt_mul_of_pos_left (hwK i) hκ) hell V₀ (Smat i) (fun _ ↦ 0)
  refine ⟨Q, fun Θ i a l k u ↦ ?_⟩
  dsimp only
  rw [levelGapPhysicalProfile_one_phase_independent V₀ (Smat i) _ _ _ (Θ i) (fun _ ↦ 0) a]
  exact hQ i a l k u

end NLW
