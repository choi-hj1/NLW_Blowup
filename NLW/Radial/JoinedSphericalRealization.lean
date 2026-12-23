module

public import NLW.Radial.JoinedSphericalCore
public import NLW.Radial.JoinedTransferredPrincipal

import all NLW.Angular.ChartOperators
import all NLW.Radial.JoinedActualWaveBudget

/-! # Spherical wave pairings for the transferred principal multiplier

Lemma 5.5, (5.37), (5.40). The angular metric discrepancy is controlled in the real wave pairing.
The phase integral uses a bound on that pairing together with the separated-cone bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NLW

local notation "SW" => 𝓢(Space, ℂ)
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => PlaneL2 →L[ℂ] PlaneL2
local notation "EndS" => Module.End ℂ SW
local notation "jw" => shellWaveEmbedding
local notation "Y" => OuterTorus × UnitSphere

variable {S : ℝ}

local notation "μ" => Measure.prod (physicalSphereArea S) (volume : Measure ℝ)
local notation "Shell" => Lp ℂ 2 μ

/-- Lemma 5.5: on a smooth chart field, a temperate extension of the chart profile realizes the
scaled transferred principal multiplier. Agreement of the coefficients is needed only where the
field is nonzero. -/
theorem joinedTransferredPrincipal_shellWaveEmbedding
    (hS : 0 < S) (y : UnitSphere) (χ : UnitSphere × ℝ → ℝ)
    (hχ : Measurable χ) (hχb : ∀ w, |χ w| ≤ 1)
    (hzero : ∀ w, w.1 ∉ frameChartUnitHemisphere y → χ w = 0)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q)
    {ε : ℝ} (hε : 0 < ε) (θ : OuterTorus) (w : Shell) (z : SW)
    {c : Space → ℂ} (hc : c.HasTemperateGrowth)
    (hprofile : ∀ x : Space, z x ≠ 0 → c x = joinedChartPhaseProfile S y q θ x)
    (hz : l2ChartMap (l2ShellWaveChart hS y) χ hχ hχb w = jw z) :
    (ε : ℂ) • joinedTransferredPrincipal hS y q hq hqc ε θ (jw z) =
      jw (SchwartzMap.smulLeftCLM ℂ c z) := by
  let wχ := l2ChartCutoff χ hχ hχb w
  have hs : ∀ᵐ x ∂μ, x.1 ∉ frameChartUnitHemisphere y → wχ x = 0 := by
    filter_upwards [l2ChartCutoff_coeFn χ hχ hχb w] with x hx hout
    exact hx.trans (by rw [hzero x hout, Complex.ofReal_zero, zero_smul])
  change l2ShellWaveChart hS y wχ = jw z at hz
  have hmul := joinedTransferredPrincipal_apply_ae hS y hq hqc hε.ne' θ wχ hs
  rw [hz] at hmul
  have hfield : (jw z : Space → ℂ) =ᵐ[volume] z :=
    z.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume
  have hproduct : (jw (SchwartzMap.smulLeftCLM ℂ c z) : Space → ℂ) =ᵐ[volume]
      SchwartzMap.smulLeftCLM ℂ c z :=
    (SchwartzMap.smulLeftCLM ℂ c z).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume
  apply Lp.ext
  filter_upwards [hmul, hfield, hproduct] with x hx hzx hcx
  rw [hx, hzx, hcx, SchwartzMap.smulLeftCLM_apply_apply hc, smul_eq_mul]
  by_cases h : z x = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hprofile x h]

/-- Lemma 5.5, step 4 of the proof. An order-zero gain of size `δ` for the metric commutator costs
`δ / 8` in the real pairing. The primitive relation is used on the support of the radial cutoff. -/
theorem abs_re_inner_joinedSphericalMetric_le
    {X M C E Y₀ Z : EndS} {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : WaveGainAt 0 0 δ (waveSpatialDifference X (C * M * C) E))
    (hX : ∀ v w, ⟪jw (X v), jw w⟫_ℂ = ⟪jw v, jw (X w)⟫_ℂ)
    (hC : ∀ v w, ⟪jw (C v), jw w⟫_ℂ = ⟪jw v, jw (C w)⟫_ℂ)
    (hM : ∀ v w, ⟪jw (M v), jw w⟫_ℂ = ⟪jw v, jw (M w)⟫_ℂ)
    (hE : ∀ v w, ⟪jw (E v), jw w⟫_ℂ = ⟪jw v, jw (E w)⟫_ℂ)
    (hXE : Commute X E) (hCZ : C = Y₀ * Z) (hZE : Commute Z E)
    {f u : SW} (hf : Z (X f + Complex.I • u) = 0) :
    |(⟪-(1 / 4 : ℂ) • jw (E f), jw ((X * (C * M * C) * X) u)⟫_ℂ).re| ≤
      (δ / 8) * ‖jw u‖ ^ 2 := by
  have hCM (v w : SW) :
      ⟪jw ((C * M * C) v), jw w⟫_ℂ = ⟪jw v, jw ((C * M * C) w)⟫_ℂ := by
    change ⟪jw (C (M (C v))), jw w⟫_ℂ = ⟪jw v, jw (C (M (C w)))⟫_ℂ
    rw [hC, hM, hC]
  have hcut : (C * M * C) (E (X f + Complex.I • u)) = 0 := by
    have hZE' : Z (E (X f + Complex.I • u)) = E (Z (X f + Complex.I • u)) :=
      LinearMap.congr_fun hZE.eq _
    have hc : C (E (X f + Complex.I • u)) = 0 := by
      rw [hCZ]
      change Y₀ (Z (E (X f + Complex.I • u))) = 0
      rw [hZE', hf, map_zero, map_zero]
    change C (M (C (E (X f + Complex.I • u)))) = 0
    rw [hc, map_zero, map_zero]
  let H : EndS := (Complex.I / 4 : ℂ) • waveSpatialDifference X (C * M * C) E
  have hpair :
      2 * (⟪-(1 / 4 : ℂ) • jw (E f), jw ((X * (C * M * C) * X) u)⟫_ℂ).re =
        (⟪jw (H u), jw u⟫_ℂ).re := by
    simpa only [H, LinearMap.zero_apply, zero_sub, map_neg, map_smul, neg_smul,
      waveTestCommutator, mul_zero, zero_mul, sub_zero, zero_add] using
      re_inner_waveTest_eq_commutator_of_cut jw X (C * M * C) E 0 hX hCM hE
        (fun v w => by simp only [LinearMap.zero_apply, map_zero, inner_zero_left,
          inner_zero_right, neg_zero])
        (Commute.zero_right X) hXE hcut
  have hi : ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  have hH (v : SW) :
      schwartzWaveSeminorm 0 (H v) ≤ (δ / 4) * schwartzWaveSeminorm 0 v := by
    simpa only [H, zero_add, hi, show (1 / 4 : ℝ) * δ = δ / 4 by ring] using
      (hgain.smul (Complex.I / 4 : ℂ)) v
  obtain ⟨R, hR, hRv⟩ := exists_wave_l2_extension H (div_nonneg hδ (by norm_num)) hH
  have hRu : R (jw u) = jw (H u) := hRv u
  rw [← hRu] at hpair
  have hbound : |(⟪R (jw u), jw u⟫_ℂ).re| ≤ (δ / 4) * ‖jw u‖ ^ 2 := calc
    _ ≤ ‖⟪R (jw u), jw u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖R (jw u)‖ * ‖jw u‖ := norm_inner_le_norm _ _
    _ ≤ ((δ / 4) * ‖jw u‖) * ‖jw u‖ :=
      mul_le_mul_of_nonneg_right (R.le_of_opNorm_le hR _) (norm_nonneg _)
    _ = _ := by ring
  have habs := congrArg (fun r : ℝ => |r|) hpair
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  linarith only [habs, hbound]

section Integrated

variable {a b τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.37), (5.40): integrate the transferred principal wave test with the load
discrepancy measured against the test field. The chart bound on that pairing and the cone bound
spend the same squared cutoff overlap. The signed phase flux integrates to zero.
-/
theorem abs_inner_joinedTransferredPrincipal_wave_of_paired_defect
    {ι : Type*} (I : Finset ι) (hS : 0 < S) (y : ι → UnitSphere)
    (χ : ι → UnitSphere × ℝ → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i w, |χ i w| ≤ 1)
    (hk : ∀ᵐ w ∂μ, ∑ i ∈ I, (χ i w) ^ 2 ≤ 1)
    {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q)
    (A D : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, PlaneL2))
    (L U : Hx) (load : OuterTorus → ι → PlaneL2) (Ω : ℝ × ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (D i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x w, ⟪A i θ x, w⟫_ℂ = ⟪x, A i θ w⟫_ℂ)
    {ε r d : ℝ} {j : ℕ} (hε : 0 < ε) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    let W := fun i => joinedTransferredPrincipal hS (y i) q hq hqc ε
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let avg := joinedShellAverage a b S τ
    let l := joinedNativePhaseSliceLine a b S (avg L)
    let u₀ := joinedNativePhaseSliceLine a b S (avg U)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let W₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪B i (l θ) - load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤ d * ‖B i (u₀ θ)‖ ^ 2) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re +
        ((j : ℝ) + 1 / 2) * (⟪W i θ (B i (u₀ θ)), B i (u₀ θ)⟫_ℂ).re -
        joinedWaveTransferFluxJet A D u v i θ / 2| ≤ r * ‖B i (u₀ θ)‖ ^ 2) →
    |⟪L, ε • joinedPairingMultiplier avg S₀ U⟫_ℝ +
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ| ≤
      ε * (r + d) * ‖U‖ ^ 2 := by
  intro W B avg l u₀ S₀ W₀ hdefect hcone
  let σ : ℝ := (j : ℝ) + 1 / 2
  let F := joinedActualWaveChartFamily I B A
  let G := joinedActualWaveChartFamily I B W
  let T := joinedActualWavePhaseLift F u₀
  let V := joinedActualWavePhaseLift G u₀
  let J : C(OuterTorus, ℝ) :=
    ⟨fun θ => ∑ i ∈ I, joinedWaveTransferFluxJet A D u v i θ,
      continuous_finsetSum _ fun i _ => (joinedWaveTransferFluxJet A D u v i).continuous⟩
  have hphase : ∀ᵐ θ ∂outerTorusMeasure,
      |(⟪l θ, T θ⟫_ℂ).re + σ * (⟪V θ, u₀ θ⟫_ℂ).re - J θ / 2| ≤
        (r + d) * ‖u₀ θ‖ ^ 2 := by
    filter_upwards [joinedActualWavePhaseLift_ae F u₀, joinedActualWavePhaseLift_ae G u₀,
      hdefect, hcone] with θ ht hv hdt hct
    change T θ = chartOperatorSum I B (fun i => A i θ) (u₀ θ) at ht
    change V θ = chartOperatorSum I B (fun i => W i θ) (u₀ θ) at hv
    have hsymm : (⟪l θ, T θ⟫_ℂ).re = (⟪T θ, l θ⟫_ℂ).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    have htest : (⟪l θ, T θ⟫_ℂ).re =
        ∑ i ∈ I, (⟪B i (l θ), A i θ (B i (u₀ θ))⟫_ℂ).re := by
      rw [hsymm, ht, inner_chartOperatorSum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => inner_re_symm (𝕜 := ℂ) _ _
    have hJ : J θ / 2 = ∑ i ∈ I, joinedWaveTransferFluxJet A D u v i θ / 2 := by
      change (∑ i ∈ I, joinedWaveTransferFluxJet A D u v i θ) / 2 = _
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [htest, hv, inner_chartOperatorSum, Complex.re_sum, hJ, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ I, (r + d) * ‖B i (u₀ θ)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        let w := B i (u₀ θ)
        let e := B i (l θ) - load θ i
        have he : load θ i + e = B i (l θ) := by
          dsimp only [e]
          abel
        have hsum : (⟪B i (l θ), A i θ w⟫_ℂ).re =
            (⟪load θ i, A i θ w⟫_ℂ).re + (⟪e, A i θ w⟫_ℂ).re := by
          rw [← Complex.add_re, ← inner_add_left, he]
        change |(⟪B i (l θ), A i θ w⟫_ℂ).re + σ * (⟪W i θ w, w⟫_ℂ).re -
          joinedWaveTransferFluxJet A D u v i θ / 2| ≤ (r + d) * ‖w‖ ^ 2
        rw [hsum, add_right_comm, add_sub_right_comm, add_mul r d (‖w‖ ^ 2)]
        exact (abs_add_le _ _).trans (add_le_add (hct i hi) (hdt i hi))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (add_nonneg hr hd)
        simpa only [one_mul] using sum_norm_sq_l2ShellWaveChart_le I hS y χ hχ hχb hk (u₀ θ)
  have hintegrated :=
    abs_re_inner_add_le_of_ae_outerPhase_sub_flux l T V u₀ Ω (joinedWaveChartFlux I A u) J
      (hasDerivAt_joinedWaveTransfer_chartFlux I Ω A D u v hA hu hs) hphase
  have hL : ⟪L, joinedPairingMultiplier avg S₀ U⟫_ℝ = (⟪l, T⟫_ℂ).re := by
    rw [← real_inner_comm L, joinedPairingMultiplier, ContinuousLinearMap.comp_apply,
      joinedShellAverage_symm a b S τ]
    exact (inner_joinedActualWaveCompression F (avg U) (avg L)).trans
      (inner_re_symm (𝕜 := ℂ) T l)
  have hW : ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ = (⟪V, u₀⟫_ℂ).re := by
    rw [joinedPairingMultiplier, ContinuousLinearMap.comp_apply, joinedShellAverage_symm a b S τ]
    exact inner_joinedActualWaveCompression G (avg U) (avg U)
  have hU : ‖u₀‖ ≤ ‖U‖ := by
    rw [show ‖u₀‖ = ‖avg U‖ from (joinedNativePhaseSliceLine a b S).norm_map _]
    simpa only [one_mul] using avg.le_of_opNorm_le (norm_joinedShellAverage_le a b S τ) U
  change |⟪L, ε • joinedPairingMultiplier avg S₀ U⟫_ℝ +
    ε * σ * ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ| ≤ _
  rw [real_inner_smul_right, hL, hW, mul_assoc ε, ← mul_add, abs_mul, abs_of_nonneg hε.le]
  calc
    _ ≤ ε * ((r + d) * ‖u₀‖ ^ 2) := mul_le_mul_of_nonneg_left hintegrated hε.le
    _ ≤ ε * ((r + d) * ‖U‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u₀) hU 2)
          (add_nonneg hr hd)) hε.le
    _ = _ := (mul_assoc ε (r + d) (‖U‖ ^ 2)).symm

end Integrated

end NLW
