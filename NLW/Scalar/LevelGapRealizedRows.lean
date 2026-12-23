module

public import NLW.Scalar.LevelGapSignedSpacetime

import all NLW.Scalar.LevelAdjointNormComparison
import all NLW.Scalar.AdjointPhysicalDouble
import all NLW.Scalar.LevelGapFreeInsertion
import all NLW.Scalar.LevelGapPrincipalMoments
import all NLW.Scalar.LevelGapHillMoments
import all NLW.Scalar.LevelGapPrincipalSynthesis
import all NLW.Scalar.LevelGapUniformSymbol
import all NLW.Scalar.LevelGapCommutator
import all NLW.Scalar.LevelGapCommutatorDecomposition
import all NLW.Scalar.LevelGapActualAnnulus
import all NLW.Scalar.LevelGapIntegratedSquares
import all NLW.Scalar.LevelGapPhysicalEnergyAssembly
import all NLW.Scalar.LevelGapPhysicalLowerBound
import all NLW.Scalar.LevelGapPhysicalAssembly
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelGapScheduledAction
import all NLW.Scalar.LevelGapScheduledError
import all NLW.Scalar.LevelGapNeighborSpacetime
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelGlobal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier remainders of the realized neighboring graph rows -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- Realize the fourth remainder as a Fourier L² row of the proper
kernel minus the free kernel, with the level ramp and the neighboring
weight both included. The stage budget is chosen before the schedule. -/
theorem exists_realized_level_gap_truncation_row
    {r c h δ b J : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    {D K width : ℕ → ℝ} (hD : ∀ n, 1 ≤ D n)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i) (loss : ℕ)
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {W : ST → ℝ} {V₀ : ℝ → ℝ}
    (hg : ∀ j k, ContDiff ℝ ∞ (g j k)) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hW : ContDiff ℝ ∞ W) (hV₀ : ContDiff ℝ ∞ V₀)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g j k z * ξ j * ξ k)
    (htime : ∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x))
    {M : ℝ → ℝ} (hM : ∀ s, 1 ≤ M s)
    (hBs : ∀ j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B j) (fun z ↦ M z.1))
    (hgs : ∀ j k, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g j k) (fun z ↦ M z.1))
    (hWs : ∀ z, ‖W z‖ ≤ M z.1) (hbs : ∀ s, ‖b‖ ≤ M s) :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    ∃ Ctr : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ Ctr i n) ∧
    ∀ {A t : ℕ → ℝ}, (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
      ∀ (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        {a : ℝ}, 0 ≤ a → H a ≤ Real.exp (-1) → M a ≤ J * ((H a) ^ loss)⁻¹ →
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
        (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (a, ξ))) (q 0 a))
        2 volume
      let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K γ h δ C (a, ξ))⁻¹ •
        weightedLevelTestFourier (P w) (a, ξ)) 2 volume
      Integrable (fun x ↦ (E (a, x) : ℂ)) ∧ MemLp f 2 volume ∧
        ∃ e : L², f =ᵐ[volume] e ∧
          ‖e‖ ^ 2 ≤ Ctr i n * (H a ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro H V
  obtain ⟨Ctr, hCtr, hcost⟩ := exists_scheduled_physical_gap_truncation_cost (J := J)
    hr hc hh hh₁ hδ hD hK hwid loss hg hB hW hV₀ hell htime hM hBs hgs hWs hbs
  refine ⟨Ctr, hCtr, ?_⟩
  intro A t ht hA hs a ha hsmall hMa n jet hjet hjetB w hw hwc γ C i j
    p P Q comm θ E F f kernels q X Y
  obtain ⟨heI, heL, heB⟩ := hcost ht hA hs ha hsmall hMa hjet hjetB hw hwc γ C i j
  change Integrable (fun x ↦ (E (a, x) : ℂ)) at heI
  change MemLp (𝓕 (fun x ↦ (E (a, x) : ℂ))) 2 volume at heL
  change (Real.exp (-F a) * lpNorm (𝓕 (fun x ↦ (E (a, x) : ℂ))) 2 volume) ^ 2 ≤ _ at heB
  have hf : f = Real.exp (-F a) • 𝓕 (fun x ↦ (E (a, x) : ℂ)) :=
    fourier_gap_weighted_slice F E a
  have hfL : MemLp f 2 volume := hf ▸ (heL.const_smul (Real.exp (-F a)))
  refine ⟨heI, hfL, hfL.toLp f, hfL.coeFn_toLp.symm, ?_⟩
  rw [Lp.norm_toLp, toReal_eLpNorm, hf, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact heB


private theorem ae_fourier_scheduled_schwartz_slice {f : ST → ℝ} {a : ℝ}
    (p : Sc) (hp : ∀ x, p x = (f (a, x) : ℂ)) :
    (T (p.toLp 2 volume) : L²) =ᵐ[volume] (fun ξ ↦ weightedLevelTestFourier f (a, ξ)) := by
  change ((𝓕 (p.toLp 2 volume) : L²) : Space → ℂ) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  refine ((𝓕 p : Sc).coeFn_toLp two_ne_zero volume).trans ?_
  refine .of_forall fun ξ ↦ ?_
  rw [SchwartzMap.fourier_coe, funext hp]
  rfl

private theorem level_gap_spacetime_schwartz_slice_eq {p : 𝓢(ST, ℂ)} {s : Sc} {a : ℝ}
    (hp : ∀ y, p (a, y) = s y) :
    spacetimeSchwartzSliceL2 p a = s.toLp 2 volume := by
  apply Lp.ext
  have h : (fun y ↦ p (a, y)) =ᵐ[volume] (s : Space → ℂ) := .of_forall hp
  exact (memLp_spacetimeSchwartz_slice p a).coeFn_toLp.trans
    (h.trans (s.coeFn_toLp two_ne_zero volume).symm)

/-- The projected remainder acts on the displacement and covariant
velocity of the same physical Hill pair used in the signed error.
The separated remainder pays the active-count reserve on those same
two rows. Both costs use the full adjoint source and either neighboring
exponent. -/
theorem exists_realized_level_gap_insertion_remainder_costs
    {t₀ C h δ : ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun t ↦ sourceScheduleScale h δ t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hH : ∀ t > t₀, sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {K : ℕ → ℝ} (hC : 1 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k) :
    ∃ (D : ℕ → ℕ → ℝ) (Dext : ℝ), (∀ i n, 0 ≤ D i n) ∧ 0 ≤ Dext ∧
      ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
        (a : ℝ), t₀ < a → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ c : ℝ) (i j : ℕ), i ≤ j → ∀ (kernels : ℕ → ST × Space → ℝ),
      ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
        (∀ y, p₁ (a, y) = ((sourceScheduleScale h δ a)⁻¹ * w (a, y) : ℝ)) →
        (∀ y, p₂ (a, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) →
        let H := sourceScheduleScale h δ a
        let F := smoothLevel γ (δ / 32) A widths j a
        let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
        let G := enlargedThresholdProjection (C / 2) H (K i)
        let q := physicalLevelTestPairs (sourceScheduleScale h δ) A kernels w
        let X := lpNorm (levelWeightedOutput (levelDelayLog h δ a)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume
        let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs widths K γ h δ C (a, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V c w) (a, ξ)) 2 volume
        let n := delayedLevelCount A hs a
        let ρ := H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
        Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (‖G z.fst‖ + ‖G z.snd‖) ^ 2 ≤ D i n * ρ ∧
          ∀ (θ : ℝ) (_hθ : θ ∈ Icc (0 : ℝ) 1) (E₁ E₂ : L² →L[ℂ] L²) {L : ℝ}, 0 ≤ L →
            ‖E₁‖ ≤ L * H ^ (2 * n + 20) → ‖E₂‖ ≤ L * H ^ (2 * n + 20) →
            ‖(θ * Real.exp (-F)) • (E₁ (T z.fst) - E₂ (T z.snd))‖ ^ 2 ≤ (Dext * L ^ 2) * ρ := by
  obtain ⟨D, hD, hcost⟩ := exists_scheduled_physical_gap_projection_cost hS hExt hlow hhigh hH
    hB hh hh₁ hδ hC hK hsep
  have hCp := zero_lt_one.trans_le hC
  have hKp (i : ℕ) : 0 < K i := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
  obtain ⟨M₀, _, hM₀, _, hM⟩ :=
    exists_scheduled_gap_projected_transport_moment_budget hS hExt hH hlow hhigh K hKp hCp
  refine ⟨D, 8 * (1 + M₀) ^ 2, hD, by positivity, ?_⟩
  intro A widths ht hA hs a ha ha₀ hlog γ c i j hij kernels g V w hg hV hw hwc p₁ p₂ hp₁ hp₂
    H F z G q X Y n ρ
  obtain ⟨b, s, st, U, hb, hs₁, hst, hU, hv, hbudget⟩ :=
    hcost ht hA hs a ha ha₀ hlog γ i hg hV hw hwc c
  let d := st + adjointSpatialDriftSlice b s
  let F₀ := smoothLevel γ (δ / 32) A widths i a
  have hHpos : 0 < H := (hH a ha).1
  have hcomp (y : Space) : st y = (physicalLevelTimeDerivative w (a, y) : ℂ) := by
    rw [hst y]
    have he := congrFun (scalarTimeDeriv_levelCoordinateTest hw) (scalarSliceMap a y)
    exact he
  have hsF := ae_fourier_scheduled_schwartz_slice s hs₁
  have hstF := ae_fourier_scheduled_schwartz_slice st hcomp
  have hUF := ae_fourier_scheduled_schwartz_slice U hU
  let J := sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs a
  let Δ := fun k ↦ smoothStageIncrement A widths δ k a
  have hXeq : X = annularTailX J K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume)) := by
    have hsrc := (physical_gap_scheduled_source_slice_norms (K := K) (width := fun _ ↦ 1)
      (γ := γ) (C := C) (r := 1) (b := c) hs ht hA hh hh₁ hδ ha₀ hB hg hV hw hwc).2.2.2.1
    have hq₀ : q 0 a = levelIdentityPair H
        (fun ξ ↦ weightedLevelTestFourier w (a, ξ))
        (fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)) :=
      physicalLevelTestPairs_zero_eq_identity (sourceScheduleScale h δ) A kernels w a
    have he := physicalLevelTestPairs_zero_eq_identity (sourceScheduleScale h δ) A
      (levelPhysicalCutoffKernels 1 (sourceScheduleScale h δ) g
        (levelTransitionLo K (fun _ ↦ 1)) (levelTransitionHi K (fun _ ↦ 1))) w a
    unfold X
    rw [hq₀, ← he, hsrc]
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
  have hYeq : Y = annularTailY J K Δ (γ * a) C H (T (U.toLp 2 volume)) := by
    have hsrc := (physical_gap_scheduled_source_slice_norms (K := K) (width := fun _ ↦ 1)
      (γ := γ) (C := C) (r := 1) (b := c) hs ht hA hh hh₁ hδ ha₀ hB hg hV hw hwc).2.2.2.2
    dsimp only [Y]
    rw [hsrc]
    unfold annularTailY
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [hUF] with ξ hξ
    rw [hξ]
  let s₁ := ((H⁻¹ : ℝ) : ℂ) • s
  have hz₁ : z.fst = s₁.toLp 2 volume := by
    exact level_gap_spacetime_schwartz_slice_eq fun y ↦ by
      rw [hp₁ y, show s₁ y = ((H⁻¹ : ℝ) : ℂ) * s y from rfl, hs₁ y, Complex.ofReal_mul]
  have hz₂ : z.snd = d.toLp 2 volume :=
    level_gap_spacetime_schwartz_slice_eq fun y ↦ (hp₂ y).trans (hv y).symm
  have hGn : ‖G z.fst‖ = H⁻¹ * ‖G (s.toLp 2 volume)‖ := by
    rw [hz₁, show s₁.toLp 2 volume = ((H⁻¹ : ℝ) : ℂ) • s.toLp 2 volume from
      map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _]
    dsimp only [G]
    rw [level_gap_projection_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hHpos.le)]
  have hb' : Real.exp (-F₀) ^ 2 * H ^ (1 / 2 : ℝ) *
      (‖G z.fst‖ + ‖G z.snd‖ + ‖G (U.toLp 2 volume)‖) ^ 2 ≤
        D i (delayedLevelCount A hs a) * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
    rw [hGn, hz₂, hXeq, hYeq]
    dsimp only [G]
    simp only [enlarged_threshold_projection_half_eq_annular]
    exact hbudget
  have hF : F₀ ≤ F := monotone_smoothLevel (show 0 ≤ δ / 32 by positivity) ht a hij
  have hExp : Real.exp (-F) ^ 2 ≤ Real.exp (-F₀) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hF)) 2
  have hRows : (‖G z.fst‖ + ‖G z.snd‖) ^ 2 ≤
      (‖G z.fst‖ + ‖G z.snd‖ + ‖G (U.toLp 2 volume)‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (norm_nonneg _)) 2
  constructor
  · exact (mul_le_mul (mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg hHpos.le _))
      hRows (sq_nonneg _) (by positivity)).trans hb'
  intro θ hθ E₁ E₂ L hL hE₁ hE₂
  obtain ⟨hws, hwds, hUs, _, _⟩ := physical_gap_scheduled_source_slice_norms
    (K := K) (width := fun _ ↦ 1) (γ := γ) (C := C) (r := 1) (b := c)
    hs ht hA hh hh₁ hδ ha₀ hB hg hV hw hwc
  have hws' : MemLp (fun ξ ↦ annularTailPlus J K Δ (γ * a) C H ξ •
        (japaneseBracket ξ • T (s.toLp 2 volume) ξ)) 2 volume := by
    apply hws.ae_eq
    filter_upwards [hsF] with ξ hξ
    rw [hξ]
  have hwds' : MemLp (fun ξ ↦ annularTailVelocity J K Δ (γ * a) C H ξ •
        T (st.toLp 2 volume) ξ) 2 volume := by
    apply hwds.ae_eq
    filter_upwards [hstF] with ξ hξ
    rw [hξ]
  have hUs' : MemLp (fun ξ ↦ annularTailMinus J K Δ (γ * a) C H ξ •
        T (U.toLp 2 volume) ξ) 2 volume := by
    apply hUs.ae_eq
    filter_upwards [hUF] with ξ hξ
    rw [hξ]
  have hsmall : H ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff hHpos (Real.exp_pos _), Real.log_exp]
    change 1 ≤ Real.log H⁻¹ at hlog
    rw [Real.log_inv] at hlog
    exact le_neg.mp hlog
  have hbase : γ * a ≤ F := by
    have hz := monotone_smoothLevel (γ := γ) (A := A) (show 0 ≤ δ / 32 by positivity) ht a (Nat.zero_le j)
    simpa only [F, smoothLevel_zero] using hz
  have hΔ (k : ℕ) (_ : k ∈ J) : Δ k ≤ Real.log H⁻¹ / 32 :=
    (smoothStageIncrement_bounds (ht k) (hA k) hh hh₁ hδ ha₀).2.2
  have hcard : J.card = n := rfl
  have hcost := (level_gap_inserted_row_exterior_sq hcard hHpos hsmall hbase hL
    hΔ b hb s st U E₁ E₂ hE₁ hE₂ hws' hwds' hUs').2
  let M := 2 * ∫ x, projectedTransportDensity b x * japaneseBracket x
  have hMpos : 0 ≤ M := mul_nonneg two_pos.le
    (integral_nonneg fun x ↦ mul_nonneg (projectedTransportDensity_nonneg b x)
      (japaneseBracket_pos x).le)
  have hMbound : M ≤ M₀ := (hM a ha b hb).1
  have hm : 8 * (L * (1 + M)) ^ 2 ≤ (8 * (1 + M₀) ^ 2) * L ^ 2 := by
    calc
      _ ≤ 8 * (L * (1 + M₀)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hMbound) hL) 2) (by norm_num)
      _ = _ := by ring
  have hf : z.fst = ((((H : ℂ)⁻¹) • s : Sc).toLp 2 volume) := by
    rw [hz₁]
    simp only [s₁, Complex.ofReal_inv]
  dsimp only [ρ]
  have heX := hXeq
  have heY := hYeq
  rw [hf, hz₂, heX, heY]
  refine (scheduled_gap_separated_insertion_row_sq_le hHpos (hH a ha).2 hθ _ hcost).trans ?_
  exact mul_le_mul_of_nonneg_right hm
    (mul_nonneg (Real.rpow_nonneg hHpos.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))


private theorem integrable_gap_min_moment {A B : Space → ℝ}
    (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z) (m : ℕ)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ m) Σ) :
    Integrable (fun z ↦ min (A z) (B z) * (1 + ‖z‖) ^ m) Σ ∧
    (∫ z, min (A z) (B z) * (1 + ‖z‖) ^ m ∂Σ) ≤ ∫ z, A z * (1 + ‖z‖) ^ m ∂Σ := by
  let w (z : Space) := (1 + ‖z‖) ^ m
  have h₀ (z : Space) : 0 ≤ min (A z) (B z) * w z :=
    mul_nonneg (le_min (hA z) (hB z)) (by dsimp only [w]; positivity)
  have hle (z : Space) : min (A z) (B z) * w z ≤ A z * w z :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by dsimp only [w]; positivity)
  have hm : Measurable (fun z ↦ min (A z) (B z) * w z) :=
    (hAm.min hBm).mul ((measurable_const.add continuous_norm.measurable).pow_const m)
  have hAi' : Integrable (fun z ↦ min (A z) (B z) * w z) Σ :=
    hAi.mono_nonneg hm.aestronglyMeasurable (.of_forall h₀) (.of_forall hle)
  exact ⟨hAi', integral_mono hAi' hAi hle⟩

/-- The principal Weyl row has one fixed operator budget on the entire
time tail. Higher moments can be chosen at the active count without
enlarging that budget. -/
theorem exists_realized_principal_row_fixed_local_moment
    {s₀ b h δ lo hi c : ℝ} (hh : 0 < h) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hBl : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (B i)))
    (hgl : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hWl : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 100 W)
    (hBh : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (B i)))
    (hgh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (hWh : GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ W)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S) {g₀ : Fin 3 → Fin 3 → ℝ}
    (hBo : ∀ a x, x ∉ S → ∀ i, B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ S → W (a, x) = 0)
    (isDisp : Bool) :
    ∃ (L : ℝ) (D : ℕ → ℝ), 0 ≤ L ∧ (∀ n, 0 ≤ D n) ∧ ∀ a > s₀, ∀ n : ℕ,
      let H := sourceScheduleScale h δ a
      let q (x ξ : Space) :=
        let row := levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (x, H • ξ)
        if isDisp then row.2 else row.1
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ z ξ, ‖levelGapShiftAmplitude q (q x₀) z ξ‖ ≤ A z) ∧
        (∀ z ξ η, ‖levelGapShiftAmplitude q (q x₀) z ξ - levelGapShiftAmplitude q (q x₀) z η‖ ≤
          H * A z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤
          D n * H⁻¹ ^ (2 * n + 25 + 6) := by
  have hm (m : ℕ) := exists_scheduled_free_principal_row_moments (b := b)
    hh hlo hhi hc hH hB hg hell hBl hgl hWl hBh hgh hWh hS hx₀ hBo hgo hWo isDisp m
  obtain ⟨L, _, hL, _, hlow⟩ := hm 0
  choose _ D _ hD hhigh using fun n : ℕ ↦ hm (2 * n + 25)
  refine ⟨L, D, hL, hD, ?_⟩
  intro a ha n H q
  obtain ⟨A, hAm, hA, hAb, hAL, hAi, hA₀, _, _⟩ := hlow a ha
  obtain ⟨B, hBm, hB, hBb, hBL, _, _, hBi, hB₁⟩ := hhigh n a ha
  let E (z : Space) := min (A z) (B z)
  have hEb (z ξ : Space) : ‖levelGapShiftAmplitude q (q x₀) z ξ‖ ≤ E z :=
    le_min (hAb z ξ) (hBb z ξ)
  have hEL (z ξ η : Space) :
      ‖levelGapShiftAmplitude q (q x₀) z ξ - levelGapShiftAmplitude q (q x₀) z η‖ ≤ H * E z * ‖ξ - η‖ := by
    by_cases hh : A z ≤ B z
    · simpa only [E, min_eq_left hh] using hAL z ξ η
    · simpa only [E, min_eq_right (le_of_not_ge hh)] using hBL z ξ η
  obtain ⟨hE₀i, hE₀⟩ := integrable_gap_min_moment hAm hBm hA hB 5 hAi
  obtain ⟨hE₁i, hE₁⟩ := integrable_gap_min_moment hBm hAm hB hA (2 * (2 * n + 25) + 5) hBi
  refine ⟨E, hAm.min hBm, fun z ↦ le_min (hA z) (hB z), hEb, hEL, hE₀i, hE₀.trans hA₀, ?_, ?_⟩
  · simpa only [E, min_comm] using hE₁i
  · simpa only [E, min_comm] using hE₁.trans hB₁


/-- Match a realized principal insertion with the physical Hill output
and the enlarged Fourier projection of its actual displacement or
velocity row. The square block is the scheduled radial cutoff. -/
theorem ae_realized_gap_principal_insertion_on_hill_rows
    (n w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (V : ℝ → ℝ) (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (H θ : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (x₀ : Space) (C : ℝ)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (z : GapL²) (f : Fin 2 → Sc)
    (hz : ∀ k, (T (physicalGapRow z k) : L²) =ᵐ[volume] f k)
    (principal : Fin 2 → Space → Space → ℂ) (P R E : Fin 2 → L² →L[ℂ] L²) :
    let K := n (σ i) / (2 * Real.pi)
    let p := levelGapPhysicalProfile V S (levelGapRadialCutoff (n (σ i)) (w (σ i))) 1
      (fun p ↦ levelScheduleMetric g p.1 p.2) H θ a
    let A := levelGapPhysicalMatrixKernel p x₀
    let χ := levelGapCommonCutoff n w σ i V S H θ g a
    let G := enlargedAnnularBand (H a) K C
    let proj := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) K C)
    (∀ j k u, Q j k u =ᵐ[volume]
      weylFourierOp A.measure (fun x ξ ↦ A.amplitude x ξ j k) u) →
    (∀ k (v : Sc) (u z p : L²), u =ᵐ[volume] (v : Space → ℂ) →
      z =ᵐ[volume] weylFourierOp Σ (levelGapShiftAmplitude χ (χ x₀)) v →
      p =ᵐ[volume] G.indicator (⇑u) →
      weylFourierOp Σ (principal k) v =ᵐ[volume] (P k z - (R k p + E k u) : L²)) →
    ∀ k, weylFourierOp Σ (principal k) (f k) =ᵐ[volume]
      (P k (T (physicalGapRow (levelGapWeylBlock Q z) k)) -
        (R k (proj (T (physicalGapRow z k))) + E k (T (physicalGapRow z k))) : L²) := by
  intro K p A χ G proj hQ hact k
  have hJ (x : Space) : 0 < (1 : ℝ) := one_pos
  have hh := fourier_scheduled_gap_identity_square_rows n w σ i V S H θ g a x₀
    (J := fun _ ↦ 1) measurable_const hJ Q z f hz hQ k
  have hco : (T (physicalGapRow (levelGapWeylBlock Q z) k) : L²) =ᵐ[volume]
      weylFourierOp Σ (levelGapShiftAmplitude χ (χ x₀)) (f k) := by
    simpa only [ENNReal.ofReal_one, withDensity_const, one_smul, Complex.ofReal_one, div_one] using hh
  exact hact k (f k) (T (physicalGapRow z k)) (T (physicalGapRow (levelGapWeylBlock Q z) k))
    (proj (T (physicalGapRow z k))) (hz k) hco
    (levelGapFrequencyProjection_ae (measurableSet_enlargedAnnularBand (H a) K C) _)


/-- Half the endpoint frequency parameter still leaves a strict
two-sided insertion margin. Its enlarged projection is the ordinary
annulus at the endpoint parameter. -/
theorem realized_gap_principal_annular_margins
    {K width : ℕ → ℝ} (i : ℕ) {c M C : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < width i) :
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    0 < 2 * (C / 2) * K i - 1 ∧
      M ^ 2 * (K i / (2 * (C / 2))) ^ 2 < lo ^ 2 ∧
      hi ^ 2 < c * (2 * (C / 2) * K i - 1) ^ 2 := by
  intro lo hi
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hKp : 0 < K i := zero_lt_one.trans_le hK
  have hCp : 0 < C := (mul_pos (by norm_num) hMp).trans_le hC
  obtain ⟨hlo₀, hlo₁, hmid, hhi₁, _⟩ := levelTransition_bounds hKp hw
  have hlo : K i / 2 < lo := hlo₀
  have hhi : hi ≤ 2 * K i := hhi₁.le
  have hzero : 0 ≤ lo := (half_pos hKp).le.trans hlo.le
  have hhi₀ : 0 ≤ hi := hzero.trans (hlo₁.trans hmid).le
  have hmC : 2 * M ≤ C := le_trans
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 100) hMp.le) hC
  have hlow : M * (K i / C) ≤ K i / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hCp]
    calc
      _ = (2 * M) * (K i / 2) := by ring
      _ ≤ C * (K i / 2) := mul_le_mul_of_nonneg_right hmC (half_pos hKp).le
      _ = _ := mul_comm _ _
  have hCK : C * K i - 1 > 0 := by
    have hK' := mul_le_mul_of_nonneg_left hK hCp.le
    have hC' : 100 ≤ C := (by nlinarith only [hM] : (100 : ℝ) ≤ 100 * M).trans hC
    linarith only [hC', hK']
  have hmHi : M * hi ≤ 2 * M * K i := by
    exact (mul_le_mul_of_nonneg_left hhi hMp.le).trans_eq (by ring)
  have hstrict : 2 * M * K i < C * K i - 1 := by
    have hm₀ : 1 ≤ M * K i := by
      simpa only [one_mul] using mul_le_mul hM hK zero_le_one hMp.le
    have hm₁ := mul_le_mul_of_nonneg_right hC hKp.le
    nlinarith only [hm₀, hm₁]
  have hroot := Real.sqrt_pos.mpr hc
  have hhi' : hi < Real.sqrt c * (C * K i - 1) := by
    calc
      _ ≤ (M * Real.sqrt c) * hi := le_mul_of_one_le_left hhi₀ hcM
      _ = Real.sqrt c * (M * hi) := by ring
      _ < _ := mul_lt_mul_of_pos_left (hmHi.trans_lt hstrict) hroot
  have hCeq : 2 * (C / 2) = C := by ring
  rw [hCeq]
  refine ⟨hCK, ?_, ?_⟩
  · rw [← mul_pow]
    exact pow_lt_pow_left₀ (hlow.trans_lt hlo) (mul_nonneg hMp.le (div_nonneg hKp.le hCp.le)) (by decide)
  · rw [← Real.sq_sqrt hc.le, ← mul_pow]
    exact pow_lt_pow_left₀ hhi' hhi₀ (by decide)


/-- The actual Hill entry has a fixed fifth-moment budget even when the
higher moment reserve is chosen from the active count. In particular,
this supplies the uniform low moment for the radial square block. -/
theorem exists_realized_hill_entry_fixed_local_moment
    {s₀ h δ l u c : ℝ} (hh : 0 < h) (hc : 0 < c) (hl : 0 < l) (hlu : l ≤ u)
    {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} (j : Fin 3)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V M χ j))
    (hper : ∀ v, Periodic (fun θ ↦ levelGapProfiles V M χ j (v, θ)) Real.pi)
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (i i' : Fin 2) :
    ∃ (L : ℝ) (D : ℕ → ℝ), 0 ≤ L ∧ (∀ n, 0 ≤ D n) ∧ ∀ a > s₀, ∀ n : ℕ,
      let H := sourceScheduleScale h δ a
      let q := levelGapPhysicalAmplitude V M χ j (fun z : ST ↦ levelScheduleMetric g z.1 z.2)
        (sourceScheduleScale h δ) (levelGapFastPhase h δ) x₀ i i' a
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ z ξ, ‖q z ξ‖ ≤ A z) ∧
        (∀ z ξ η, ‖q z ξ - q z η‖ ≤ H * A z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤
          D n * H⁻¹ ^ (2 * n + 25 + 5) := by
  have hm (m : ℕ) := exists_scheduled_physical_hill_amplitude_bounds hh hc hl hlu j
    hprof hper hs hS hx₀ hg hext hell hH hlow hhigh i i' m
  obtain ⟨L, _, hL, _, hl'⟩ := hm 0
  choose _ D _ hD hh' using fun n : ℕ ↦ hm (2 * n + 25)
  refine ⟨L, D, hL, hD, ?_⟩
  intro a ha n H q
  obtain ⟨A, hAm, hA, hAb, hAL, hAi, hA₀, _, _⟩ := hl' a ha
  obtain ⟨B, hBm, hB, hBb, hBL, _, _, hBi, hB₁⟩ := hh' n a ha
  let E (z : Space) := min (A z) (B z)
  have hEb (z ξ : Space) : ‖q z ξ‖ ≤ E z :=
    le_min (hAb z ξ) (hBb z ξ)
  have hEL (z ξ η : Space) : ‖q z ξ - q z η‖ ≤ H * E z * ‖ξ - η‖ := by
    by_cases hab : A z ≤ B z
    · simpa only [E, min_eq_left hab] using hAL z ξ η
    · simpa only [E, min_eq_right (le_of_not_ge hab)] using hBL z ξ η
  obtain ⟨hE₀i, hE₀⟩ := integrable_gap_min_moment hAm hBm hA hB 5 hAi
  obtain ⟨hE₁i, hE₁⟩ := integrable_gap_min_moment hBm hAm hB hA (2 * (2 * n + 25) + 5) hBi
  refine ⟨E, hAm.min hBm, fun z ↦ le_min (hA z) (hB z), hEb, hEL, hE₀i, hE₀.trans hA₀, ?_, ?_⟩
  · simpa only [E, min_comm] using hE₁i
  · simpa only [E, min_comm] using hE₁.trans hB₁


/-- The cubic defect of a cutoff against a differential factor uses its
actual cubic Taylor majorant at both low and high shift orders. The
higher moment depends on the selected active count in each factor. -/
theorem level_gap_cutoff_differential_cubic_high_moment
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {A B : Space → ℝ}
    (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    {K : ℝ} (hK : 0 ≤ K) {d : ℕ} (hd : d ≤ 2) (m : ℕ)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) μ)
    (hBi : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 5) ν)
    (hAm' : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (m + 5)) μ)
    (hBm' : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ (m + 5)) ν) :
    let size (p : Space × Space) := ‖p.1‖ + ‖p.2‖
    let M (p : Space × Space) := 8 * A p.1 * B p.2 * (1 + K + 2 * size p) ^ d * size p ^ 3
    Integrable (fun p ↦ M p * size p ^ m) (μ.prod ν) ∧
      (∫ p, M p * size p ^ m ∂(μ.prod ν)) ≤
        8 * (3 + K) ^ d * (2 : ℝ) ^ m *
          ((∫ z, A z * (1 + ‖z‖) ^ (m + 5) ∂μ) * (∫ z, B z * (1 + ‖z‖) ^ 5 ∂ν) +
           (∫ z, A z * (1 + ‖z‖) ^ 5 ∂μ) * (∫ z, B z * (1 + ‖z‖) ^ (m + 5) ∂ν)) := by
  intro size M
  let W (p : Space × Space) := size p ^ m * (A p.1 * B p.2 * (1 + size p) ^ 5)
  obtain ⟨hWi, hW⟩ := level_gap_composed_fifth_moment hAm hBm hA hB m hAi hBi hAm' hBm'
  let C := 8 * (3 + K) ^ d
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hs : Measurable size := measurable_fst.norm.add measurable_snd.norm
  have hMm : Measurable (fun p ↦ M p * size p ^ m) :=
    (((((measurable_const.mul (hAm.comp measurable_fst)).mul (hBm.comp measurable_snd)).mul
      ((measurable_const.add (measurable_const.mul hs)).pow_const d)).mul (hs.pow_const 3)).mul
      (hs.pow_const m))
  have hle (p : Space × Space) : M p * size p ^ m ≤ C * W p := by
    have ha := hA p.1
    have hb := hB p.2
    have hs₀ : 0 ≤ size p := by dsimp only [size]; positivity
    have hsp : 0 ≤ 1 + size p := by positivity
    have hbase : 1 + K + 2 * size p ≤ (3 + K) * (1 + size p) := by
      nlinarith only [hs₀, hK, mul_nonneg hK hs₀]
    have hp : (1 + K + 2 * size p) ^ d ≤ (3 + K) ^ d * (1 + size p) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase d
    have h₃ : size p ^ 3 ≤ (1 + size p) ^ 3 :=
      pow_le_pow_left₀ hs₀ (le_add_of_nonneg_left zero_le_one) _
    have h₅ : (1 + size p) ^ (d + 3) ≤ (1 + size p) ^ 5 :=
      pow_le_pow_right₀ (le_add_of_nonneg_right hs₀) (by omega)
    calc
      M p * size p ^ m ≤
          (8 * A p.1 * B p.2) * (((3 + K) ^ d * (1 + size p) ^ d) * (1 + size p) ^ 3) *
            size p ^ m := by
        dsimp only [M]
        rw [mul_assoc (8 * A p.1 * B p.2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hp h₃ (pow_nonneg hs₀ _) (by positivity))
            (by positivity)) (pow_nonneg hs₀ _)
      _ = C * size p ^ m * (A p.1 * B p.2) * (1 + size p) ^ (d + 3) := by
        dsimp only [C]
        rw [pow_add]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans_eq (by dsimp only [W]; ring)
  have hN (p : Space × Space) : 0 ≤ M p * size p ^ m := by
    have ha := hA p.1
    have hb := hB p.2
    dsimp only [M, size]
    positivity
  have hM : Integrable (fun p ↦ M p * size p ^ m) (μ.prod ν) :=
    (hWi.const_mul C).mono_nonneg hMm.aestronglyMeasurable (.of_forall hN) (.of_forall hle)
  refine ⟨hM, (integral_mono hM (hWi.const_mul C) hle).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hW hC).trans_eq (by dsimp only [C]; ring)


/-- Split the divided cubic error of the actual metric cutoff and a
differential Weyl row into the endpoint annulus and the separated
active-count tail. The differential factor may grow quadratically. -/
theorem exists_realized_gap_differential_cubic_rows
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    {K width : ℕ → ℝ} (i : ℕ) {c M C : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < width i) (x₀ : Space) :
    ∃ ρ > (0 : ℝ), ∀ a, 0 < H a → H a ≤ 1 →
      (∀ y ξ : Space, c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
        (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      let lo := levelTransitionLo K width i
      let hi := levelTransitionHi K width i
      let G := enlargedAnnularBand (H a) (K i) (C / 2)
      let q := levelMetricComplementWeylAmplitude H g lo hi a x₀
      let K₀ := hi / Real.sqrt c
      ∀ {ν : Measure Space} [SFinite ν] {f : Space → Space → ℂ} {A B : Space → ℝ} {l : ℕ},
        l ≤ 2 → Measurable (Function.uncurry f) →
        Measurable (fun z : Space × Space ↦ fderiv ℝ (q z.1) z.2) →
        Measurable (fun z : Space × Space ↦ fderiv ℝ (f z.1) z.2) →
        Measurable A → Measurable B → (∀ z, 0 ≤ A z) → (∀ z, 0 ≤ B z) →
        (∀ z, ContDiff ℝ 3 (q z)) → (∀ z, ContDiff ℝ 3 (f z)) →
        (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (q z) ξ‖ ≤ A z * H a ^ j) →
        (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (f z) ξ‖ ≤
          B z * H a ^ j * (1 + H a * ‖ξ‖ + H a * ‖z‖) ^ l) →
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
        Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 5) ν →
        ∀ n : ℕ,
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ →
        Integrable (fun z ↦ B z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) ν →
        ∀ {L₀ L₁ D₀ D₁ : ℝ},
          (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₀ →
          (∫ z, B z * (1 + ‖z‖) ^ 5 ∂ν) ≤ L₁ →
          (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤
            D₀ * (H a)⁻¹ ^ (2 * n + 25 + 6) →
          (∫ z, B z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂ν) ≤
            D₁ * (H a)⁻¹ ^ (2 * n + 25 + 5) →
        let d (p : Space × Space) (ξ : Space) := (H a : ℂ)⁻¹ *
          (weylPairCommutatorAmplitude q f p ξ - weylPairPoissonAmplitude q f p ξ / Complex.I)
        let m := 2 * (2 * n + 25)
        ∃ R E : L² →L[ℂ] L²,
          ‖R‖ ≤ H a ^ 2 / 3 * (8 * (3 + K₀) ^ l * L₀ * L₁) ∧
          ‖E‖ ≤ (2 : ℝ) ^ m * ((8 * (3 + K₀) ^ l) * (D₀ * L₁ + L₀ * D₁)) *
            ρ⁻¹ ^ m * H a ^ (2 * n + 20) ∧
          (∀ u : L², (R u + E u : L²) =ᵐ[volume] weylPairIntegral Σ ν d u) ∧
          (∀ u v : L², v =ᵐ[volume] G.indicator (⇑u) → R u = R v) := by
  obtain ⟨hout, hl, hu⟩ := realized_gap_principal_annular_margins i hc hM hcM hC hK hw
  have hKp := zero_lt_one.trans_le hK
  have hMp := zero_lt_one.trans_le hM
  have hCp : 0 < C := (mul_pos (by norm_num) hMp).trans_le hC
  obtain ⟨hlo₁, hlo₂, hhi₁, _, _⟩ := levelTransition_bounds hKp hw
  have hlo : 0 ≤ levelTransitionLo K width i := (half_pos hKp).le.trans hlo₁.le
  have hhi := hlo₂.trans hhi₁
  obtain ⟨lo₁, hi₁, ρ, hhi₀, hρ, hl₁, hu₁, hball⟩ :=
    exists_level_gap_uniform_principal_plateau hc (sq_pos_of_pos hMp) hlo hhi hKp
      (half_pos hCp) hout hl hu
  refine ⟨ρ, hρ, ?_⟩
  intro a hHa hH₁ hEll lo hi G q K₀ ν hν f A B l hl hfm hqd hfd hAm hBm hA hB hq₃ hf₃ hqJ hfJ
    hAi hBi n hAm' hBm' L₀ L₁ D₀ D₁ hL₀ hL₁ hD₀ hD₁ d m
  let size (p : Space × Space) := ‖p.1‖ + ‖p.2‖
  let W (p : Space × Space) := 8 * A p.1 * B p.2 * (1 + K₀ + 2 * size p) ^ l * size p ^ 3
  let C₀ := 8 * (3 + K₀) ^ l
  have hK₀ : 0 ≤ K₀ := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hsize : Measurable size := measurable_fst.norm.add measurable_snd.norm
  have hqm : Measurable (Function.uncurry q) := measurable_scheduled_metric_amplitude hH hg lo hi a x₀
  have hdm : Measurable (Function.uncurry d) := by
    have hargsQ : Measurable (fun z : (Space × Space) × Space ↦ (z.1.1, z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have hargsF : Measurable (fun z : (Space × Space) × Space ↦ (z.1.2, z.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have hap : Measurable (fun z : (Space →L[ℝ] ℂ) × Space ↦ z.1 z.2) :=
      (continuous_fst.clm_apply continuous_snd).measurable
    have hq' := hap.comp ((hqd.comp hargsQ).prodMk measurable_fst.snd)
    have hf' := hap.comp ((hfd.comp hargsF).prodMk measurable_fst.fst)
    have hp := ((hq'.mul (measurable_const (a := Complex.I) |>.mul (hfm.comp hargsF))).sub
      ((measurable_const (a := Complex.I) |>.mul (hqm.comp hargsQ)).mul hf')).div_const Complex.I
    exact (measurable_const (a := (H a : ℂ)⁻¹)).mul ((measurable_weyl_pair_commutator_amplitude hqm hfm).sub hp)
  have hWm : Measurable W :=
    ((((measurable_const.mul (hAm.comp measurable_fst)).mul (hBm.comp measurable_snd)).mul
      ((measurable_const.add (measurable_const.mul hsize)).pow_const l)).mul (hsize.pow_const 3))
  have hqS (z ξ : Space) (hξ : K₀ < H a * ‖ξ‖) : q z ξ = 0 :=
    scheduled_metric_amplitude_eq_zero hc hlo hhi (fun y υ ↦ (hEll y υ).1) x₀ z ξ hξ.le
  have hd (p : Space × Space) (ξ : Space) : ‖d p ξ‖ ≤ H a ^ 2 / 3 * W p := by
    let q' (z : Space) := if z = p.1 then q z else fun _ ↦ 0
    let f' (z : Space) := if z = p.2 then f z else fun _ ↦ 0
    have hq'₃ (z : Space) : ContDiff ℝ 3 (q' z) := by
      by_cases hz : z = p.1
      · simpa only [q', hz, ite_true] using hq₃ p.1
      · simpa only [q', hz, ite_false] using (contDiff_const : ContDiff ℝ 3 (fun _ : Space ↦ (0 : ℂ)))
    have hf'₃ (z : Space) : ContDiff ℝ 3 (f' z) := by
      by_cases hz : z = p.2
      · simpa only [f', hz, ite_true] using hf₃ p.2
      · simpa only [f', hz, ite_false] using (contDiff_const : ContDiff ℝ 3 (fun _ : Space ↦ (0 : ℂ)))
    have hq'S (z ξ : Space) (hξ : K₀ < H a * ‖ξ‖) : q' z ξ = 0 := by
      by_cases hz : z = p.1
      · simpa only [q', hz, ite_true] using hqS p.1 ξ hξ
      · simp only [q', hz, ite_false]
    have hq'J (z ξ : Space) (j : ℕ) (hj : j ≤ 3) :
        ‖iteratedFDeriv ℝ j (q' z) ξ‖ ≤ A p.1 * H a ^ j := by
      by_cases hz : z = p.1
      · simpa only [q', hz, ite_true] using hqJ p.1 ξ j hj
      · have hz' : q' z = 0 := by simp only [q', hz, ite_false, Pi.zero_def]
        rw [hz', iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        exact mul_nonneg (hA _) (pow_nonneg hHa.le _)
    have hf'J (z ξ : Space) (j : ℕ) (hj : j ≤ 3) :
        ‖iteratedFDeriv ℝ j (f' z) ξ‖ ≤ B p.2 * H a ^ j * (1 + H a * ‖ξ‖ + H a * ‖z‖) ^ l := by
      by_cases hz : z = p.2
      · simpa only [f', hz, ite_true] using hfJ p.2 ξ j hj
      · have hz' : f' z = 0 := by simp only [f', hz, ite_false, Pi.zero_def]
        rw [hz', iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        have hb := hB p.2
        positivity
    have ht (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :=
      norm_level_cutoff_differential_third_derivative_le
        hHa hH₁ hK₀ (hA p.1) (hB p.2) hq'₃ hf'₃ hq'S hq'J hf'J p ξ ht
    simp only [q', f', ite_true] at ht
    dsimp only [d]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hHa.le]
    refine (mul_le_mul_of_nonneg_left
      (norm_weyl_pair_commutator_sub_poisson_le_third p ξ (hq₃ _) (hf₃ _) ht)
      (inv_nonneg.mpr hHa.le)).trans_eq ?_
    change (H a)⁻¹ * (H a ^ 3 * W p / 3) = _
    field_simp
  have hb (x : Space) (hx : x ∉ G) : ∃ b : ℂ, ∀ z ξ, ‖ξ - x‖ ≤ ρ / H a →
      q z ξ = if z = 0 then b else 0 := by
    have hp : H a * ‖x‖ + ρ ≤ lo₁ ∨ hi₁ + ρ ≤ H a * ‖x‖ := by
      rcases hball (H a) hHa hH₁ x hx with hb | hb
      · exact Or.inl (by linarith only [hb, hρ])
      · exact Or.inr (by linarith only [hb, hρ])
    exact levelMetricComplementWeylAmplitude_plateau_ball hHa hlo hhi hc.le (sq_nonneg M)
      hhi₀ hEll hl₁ hu₁ x₀ hp
  have hzero (p : Space × Space) (ξ : Space) (hp : size p ≤ ρ / H a)
      (hξ : ξ - (1 / 2 : ℝ) • (p.1 + p.2) ∉ G ∨ ξ + (1 / 2 : ℝ) • (p.1 + p.2) ∉ G) :
      d p ξ = 0 := by
    apply scaled_weyl_commutator_cubic_defect_eq_zero_of_flat_endpoints (div_pos hρ hHa) hp
    rcases hξ with hξ | hξ
    · obtain ⟨b, hb⟩ := hb _ hξ
      exact ⟨_, b, Or.inl rfl, hb⟩
    · obtain ⟨b, hb⟩ := hb _ hξ
      exact ⟨_, b, Or.inr rfl, hb⟩
  obtain ⟨hWi, hW⟩ := level_gap_cutoff_differential_cubic_majorant hAm hBm hA hB hK₀ hl hAi hBi
  obtain ⟨hWmi, hWm'⟩ := level_gap_cutoff_differential_cubic_high_moment hAm hBm hA hB hK₀ hl m
    hAi hBi hAm' hBm'
  obtain ⟨R, E, hR, hE, hact, hlocal, _⟩ := exists_level_midpoint_annular_split hHa hρ
    (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
    (measurable_fst.add measurable_snd) hsize (fun p ↦ add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
    hdm (measurable_const.mul hWm) (hWi.const_mul (H a ^ 2 / 3)) hd hzero
  have hL₀p : 0 ≤ L₀ := (integral_nonneg fun x ↦ mul_nonneg (hA x) (by positivity)).trans hL₀
  have hL₁p : 0 ≤ L₁ := (integral_nonneg fun x ↦ mul_nonneg (hB x) (by positivity)).trans hL₁
  have hD₀p : 0 ≤ D₀ := nonneg_of_mul_nonneg_left
    ((integral_nonneg (μ := Σ) fun x ↦ mul_nonneg (hA x)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg x)) (m + 5))).trans hD₀)
    (pow_pos (inv_pos.mpr hHa) _)
  have hD₁p : 0 ≤ D₁ := nonneg_of_mul_nonneg_left
    ((integral_nonneg (μ := ν) fun x ↦ mul_nonneg (hB x)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg x)) (m + 5))).trans hD₁)
    (pow_pos (inv_pos.mpr hHa) _)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨R, E, ?_, ?_, hact, hlocal⟩
  · simp only [Pi.mul_apply, integral_const_mul] at hR
    refine hR.trans (mul_le_mul_of_nonneg_left (hW.trans ?_) (by positivity))
    change C₀ * (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) * (∫ z, B z * (1 + ‖z‖) ^ 5 ∂ν) ≤ C₀ * L₀ * L₁
    rw [mul_assoc C₀, mul_assoc C₀ L₀]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hL₀ hL₁
      (integral_nonneg fun x ↦ mul_nonneg (hB x) (by positivity)) hL₀p) hC₀
  · change Integrable (fun p ↦ W p * size p ^ m) (Σ.prod ν) at hWmi
    have hEi : Integrable (fun p ↦ (H a ^ 2 / 3 * W p) * size p ^ m) (Σ.prod ν) := by
      simpa only [Pi.mul_apply, mul_assoc] using hWmi.const_mul (H a ^ 2 / 3)
    have hE' := hE m hEi
    simp only [Pi.mul_apply, mul_assoc, integral_const_mul] at hE'
    have hW₀ : 0 ≤ ∫ p, W p * size p ^ m ∂(Σ.prod ν) :=
      integral_nonneg fun p ↦ by
        have ha := hA p.1
        have hb := hB p.2
        dsimp only [W, size]
        positivity
    have hH₂ : H a ^ 2 / 3 ≤ H a := by
      have hsq := mul_le_mul_of_nonneg_left hH₁ hHa.le
      rw [mul_one, ← pow_two] at hsq
      linarith only [hsq, hHa]
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hH₂ hW₀) (pow_nonneg (div_nonneg hHa.le hρ.le) m)
    have hInv : 1 ≤ (H a)⁻¹ := (one_le_inv₀ hHa).mpr hH₁
    have hpower : (H a)⁻¹ ^ (2 * n + 25 + 5) ≤ (H a)⁻¹ ^ (2 * n + 25 + 6) :=
      pow_le_pow_right₀ hInv (by omega)
    have hhigh :
        (∫ p, W p * size p ^ m ∂(Σ.prod ν)) ≤
          (2 : ℝ) ^ m * (C₀ * (D₀ * L₁ + L₀ * D₁)) * (H a)⁻¹ ^ (2 * n + 25 + 6) := by
      refine hWm'.trans ?_
      have hbound := add_le_add
        (mul_le_mul hD₀ hL₁ (integral_nonneg fun x ↦ mul_nonneg (hB x) (by positivity))
          (mul_nonneg hD₀p (pow_nonneg (inv_nonneg.mpr hHa.le) _)))
        (mul_le_mul hL₀ (hD₁.trans (mul_le_mul_of_nonneg_left hpower hD₁p))
          (integral_nonneg fun x ↦ mul_nonneg (hB x) (by positivity)) hL₀p)
      exact (mul_le_mul_of_nonneg_left hbound (mul_nonneg hC₀ (pow_nonneg two_pos.le _))).trans_eq (by ring)
    have hb := level_gap_principal_hill_active_exterior_power hHa hρ n
      (show (∫ p, W p * size p ^ m ∂(Σ.prod ν)) ≤
        (2 : ℝ) ^ (2 * (2 * n + 25)) * (C₀ * (D₀ * L₁ + L₀ * D₁)) *
          (H a)⁻¹ ^ (2 * n + 25 + 6) from hhigh)
    let I := ∫ p, W p * size p ^ m ∂(Σ.prod ν)
    calc
      _ ≤ (H a / ρ) ^ m * ((H a ^ 2 / 3) * I) := hE'
      _ = ((H a ^ 2 / 3) * I) * (H a / ρ) ^ m := mul_comm _ _
      _ ≤ (H a * I) * (H a / ρ) ^ m := he
      _ = H a * ((H a / ρ) ^ m * I) := by ring
      _ ≤ _ := hb


/-- Fubini identifies the split cubic action with the divided
commutator minus its Poisson row on the actual metric cutoff. The
two actions may have different shift measures. -/
theorem realized_gap_divided_commutator_sub_poisson_eq_cubic
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} (lo hi a : ℝ) (y₀ : Space)
    {ν : Measure Space} [SFinite ν] (f : Space → Space → ℂ) (v : Space → ℂ) (ξ : Space) :
    let q := levelMetricComplementWeylAmplitude H g lo hi a y₀
    let x (p : Space × Space) := ξ - (1 / 2 : ℝ) • (p.1 + p.2)
    let y (p : Space × Space) := ξ - (p.1 + p.2)
    let d (p : Space × Space) (x : Space) := (H a : ℂ)⁻¹ *
      (weylPairCommutatorAmplitude q f p x - weylPairPoissonAmplitude q f p x / Complex.I)
    Integrable (fun p ↦ weylComposeAmplitude q f p.1 p.2 (x p) * v (y p)) (Σ.prod ν) →
    Integrable (fun p ↦ weylComposeAmplitude f q p.1 p.2 (x p) * v (y p)) (ν.prod Σ) →
    Integrable (fun p ↦ (weylPairPoissonAmplitude q f p (x p) / Complex.I) * v (y p)) (Σ.prod ν) →
    (H a : ℂ)⁻¹ * (weylFourierOp Σ q (weylFourierOp ν f v) ξ -
      weylFourierOp ν f (weylFourierOp Σ q v) ξ) -
      weylPairIntegral Σ ν (levelScaledWeylPoissonAmplitude (H a) q f) v ξ =
        weylPairIntegral Σ ν d v ξ := by
  intro q x y d hqf hfq hp
  let F (p : Space × Space) := weylComposeAmplitude q f p.1 p.2 (x p) * v (y p)
  let G (p : Space × Space) := weylComposeAmplitude f q p.1 p.2 (x p) * v (y p)
  have hG : Integrable (fun p : Space × Space ↦ G p.swap) (Σ.prod ν) := hfq.swap
  rw [weyl_fourier_op_comp_of_integrable q f v ξ hqf,
    weyl_fourier_op_comp_of_integrable f q v ξ hfq]
  change (H a : ℂ)⁻¹ * ((∫ p, F p ∂(Σ.prod ν)) - ∫ p, G p ∂(ν.prod Σ)) -
    weylPairIntegral Σ ν (levelScaledWeylPoissonAmplitude (H a) q f) v ξ = _
  rw [← integral_prod_swap G, ← integral_sub hqf hG]
  have hP :
      weylPairIntegral Σ ν (levelScaledWeylPoissonAmplitude (H a) q f) v ξ =
        (H a : ℂ)⁻¹ * (∫ p, (weylPairPoissonAmplitude q f p (x p) / Complex.I) * v (y p) ∂(Σ.prod ν)) := by
    simp only [weylPairIntegral, levelScaledWeylPoissonAmplitude, x, y, mul_assoc, integral_const_mul]
  rw [hP, ← mul_sub]
  let P (p : Space × Space) := (weylPairPoissonAmplitude q f p (x p) / Complex.I) * v (y p)
  have hFi : Integrable F (Σ.prod ν) := hqf
  have hPi : Integrable P (Σ.prod ν) := hp
  change (H a : ℂ)⁻¹ * ((∫ p, (F - fun v : Space × Space ↦ G v.swap) p ∂(Σ.prod ν)) -
    ∫ p, P p ∂(Σ.prod ν)) = _
  rw [← integral_sub (hFi.sub hG) hPi, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  have hx : x p.swap = x p := by simp only [x, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
  have hy : y p.swap = y p := by simp only [y, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
  simp only [F, G, P, d, hx, hy, weylPairCommutatorAmplitude, Prod.fst_swap, Prod.snd_swap, Pi.sub_apply]
  ring

end NLW
