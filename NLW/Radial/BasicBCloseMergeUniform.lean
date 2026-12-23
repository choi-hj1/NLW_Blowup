module

public import NLW.Radial.JoinedBasicBTransferred

import all NLW.Radial.JoinedPrincipalRealization

/-! # The transferred basic estimate, uniformly in the geometry

Section 5.4, (5.40). In the paper the constants and the cone count `N` are fixed first, then `ε` is
small, and only then come the rounded exponent parameter `α`, the angular radius `S = J / ε`, the
background profile `v₀` and the chart data. The estimate
`eventually_joined_basic_B_of_transferred_principal` fixes `S, α, v₀` and the charts before `ε`. Its
threshold does not depend on them, and here they are quantified after `ε`.

The contribution of the small perturbation `E` enters only through its pairings, in the form of
(5.38): at most `C ε^σ` times the combined energy, with `σ > 0`. No total mass of the shell or of
the ball occurs. This matters: the shell mass is proportional to `S²`, which is exponential in `1/ε`
for `S = J / ε`, so a polynomial bound for the embedding of bounded functions into the unweighted
shell space is not available.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "Y" => OuterTorus × UnitSphere
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => PlaneL2 →L[ℂ] PlaneL2
local notation "SW" => 𝓢(Space, ℂ)
local notation "EndS" => Module.End ℂ SW
local notation "jw" => shellWaveEmbedding

/-- Section 5.4, (5.38): a fixed multiple of a positive power of `ε` is eventually at most `1/64`.
-/
theorem eventually_const_mul_rpow_le_inv_sixtyFour (C : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), C * ε ^ σ ≤ 1 / 64 := by
  have h := ((Real.continuous_rpow_const hσ.le).tendsto 0).const_mul C
  rw [Real.zero_rpow hσ.ne', mul_zero] at h
  exact ((h.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).mono fun _ hx => hx.le

/-- Section 5.4, (5.40), (5.37), and Lemma 5.5, with the interior coefficient bounds of Section 6.1
((5.7); these motivate the assumed bounds on `P'`, and no identification with (5.7) is proved here),
uniformly in the geometry: the radius `S`, the parameters `ℓ, α`, the background profile `v₀` and
the chart data are quantified after `ε`. The small perturbation is measured by its two pairings as
in (5.38). -/
theorem eventually_joined_basic_B_uniform {ι : Type*} (m : ℕ)
    (x : Space) (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    {C Rc Δc Qc Dload Dnorm : ℝ}
    (hC : 0 ≤ C) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δc) (hQc : 0 ≤ Qc)
    (hDload : 0 ≤ Dload) (hDnorm₀ : 0 ≤ Dnorm) (hDnorm : 5 * (m : ℝ) * Dnorm ≤ C)
    (Cerr : ℝ) (hCerr : 0 ≤ Cerr) {σ : ℝ} (hσ : 0 < σ) :
    ∃ Nmin : ℕ, 56033280 ≤ Nmin ∧ ∀ N ≥ Nmin,
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε)
      (I : Finset ι) (S ℓ α : ℝ) (hS : 0 < S) (_ : 0 ≤ α) (_ : α ≤ 1 / 4) (v₀ : ℝ → ℝ)
      (y : ι → UnitSphere) (χ : ι → UnitSphere → ℝ)
      (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
      (_ : ∀ i z, z ∉ frameChartUnitHemisphere (y i) → χ i z = 0),
      let c := radialOuterCoefficients ε ℓ α v₀
      let a := -3 * radialCut ε / ε
      let b := c.xc
      let Hx := JoinedPhysicalShellScalarL2 a b S
      let χs := fun (i : ι) (z : UnitSphere × ℝ) => χ i z.1
      let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χs i)
        ((hχ i).comp measurable_fst) (fun z => hχb i z.1)
      ∀ (p : ℝ → C(Y, ℝ)) (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p),
      tsupport p ⊆ Ioc a b →
      (∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χs i z) ^ 2 ≤ 1) →
      (∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ),
        z.2 ∈ Ioc a b → ∑ i ∈ I, (χs i z) ^ 2 = 1) →
      ∀ (A Dφ : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, PlaneL2))
        (load : OuterTorus → ι → PlaneL2) (Ω : ℝ × ℝ)
        (cutoffs : OuterTorus → ι → AngularIndex N → Op),
      (∀ θ, ∀ i ∈ I, ∑ k, cutoffs θ i k = ContinuousLinearMap.id ℂ PlaneL2) →
      (∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (Dφ i θ) 0) →
      (∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0) →
      (∀ i ∈ I, ∀ θ s t, ⟪A i θ s, t⟫_ℂ = ⟪s, A i θ t⟫_ℂ) →
      ∀ (τ : ℝ) (_ : τ ≠ 0) (j : ℕ), j ≤ m →
      ∀ (U V F L Rx Ex hx : Hx) (A₀ Ib pb₀ pb Cb Sb : ℝ),
      0 ≤ Ib → 0 ≤ Cb → 0 ≤ Sb →
      let avg := joinedShellAverage a b S τ
      let avgD := joinedShellAverageDeriv a b S τ
      let P := joinedCoefficientMul a b S p hp.continuous hpc
      let P' := joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
      let W := fun i => joinedTransferredPrincipal hS (y i) (deriv p)
        (hp.continuous_deriv (by norm_num)) hpc.deriv ε
      let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
      let l := joinedNativePhaseSliceLine a b S (avg L)
      let u₀ := joinedNativePhaseSliceLine a b S (avg U)
      let MV := joinedShellEta a b S c V
      let M := U + (MV + (ε * c.lam) • F)
      let Ztest := joinedPairingMultiplier avg S₀ U
      let Q := avgD (P (avg U))
      let Jd := (j : ℝ) • joinedSmoothedDefect avg P' U
      let X := L + Rx + (-(ε * c.B)) • U
      let E₀ := Ib + ε * (‖U‖ ^ 2 + (c.lam / c.K) * ‖V‖ ^ 2 + c.lam * A₀ ^ 2)
      let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
      hx = X + (Q + Jd) + Ex →
      ‖F‖ ≤ (4 * c.K / ε) * ‖U‖ →
      ⟪X, M⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
        (c.lam / c.K / 5) * ‖V‖ ^ 2 + (c.lam / 8) * A₀ ^ 2) →
      ‖P‖ ≤ C * ε → ‖P'‖ ≤ Dnorm * ε →
      P (avgD F) = P (avg U) →
      |⟪Q, MV⟫_ℝ| ≤ C * ε * c.lam * ‖U‖ ^ 2 +
        C * ε * (ε * c.lam / c.K) * ‖U‖ * ‖V‖ →
      ‖S₀‖ ≤ C →
      |⟪Rx + (Q + Jd), ε • Ztest⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2 →
      |pb| ≤ Cb * Sb * ℬ →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
        |(⟪B i (l θ) - load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤
          (Dload * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖ ^ 2) →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
        let packets := fun k => W i θ ∘L cutoffs θ i k
        ∃ (M₀ K₀ M₁ G : EndS) (F₀ : Op) (project : AngularIndex N → Op)
          (z f : SW) (Frep Urep : UnitSphere × ℝ → ℂ) (ζ : Space → ℂ),
          let Xrad := joinedPacketMomentum x
          let Z := (SchwartzMap.smulLeftCLM ℂ ζ).toLinearMap
          let Mcut := Z * M₀ * Z
          ζ.HasTemperateGrowth ∧ (∀ w : Space, w 0 ∉ Ioo a b → ζ w = 0) ∧
          (∀ w, ∀ t ∈ Ioo a b, HasDerivAt (fun s => Frep (w, s)) (Urep (w, t)) t) ∧
          (∀ w, f w = joinedPacketChartFunction S (y i) (χs i) Frep w) ∧
          (∀ w, z w = joinedPacketChartFunction S (y i) (χs i) Urep w) ∧
          Commute Z K₀ ∧ Commute Xrad K₀ ∧
          (∀ w, Dφ i θ (jw w) = jw ((Xrad * M₁ * Xrad) w)) ∧
          (∀ w, F₀ (jw w) = jw (G w)) ∧
          WaveGainAt 0 0 (Δc * ε ^ (7 / 8 : ℝ))
            (waveTestCommutator Xrad Mcut K₀ 0 - Xrad * M₁ * Xrad - G) ∧
          ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) •
            (∑ k : AngularIndex N, (packets k - project k * packets k * project k))‖ ≤
              Rc * ε ^ (7 / 8 : ℝ) ∧
          JoinedConeProjectedBound project packets (joinedConeFormCost N Qc ε) ∧
          (∀ s t, ⟪jw (Mcut s), jw t⟫_ℂ = ⟪jw s, jw (Mcut t)⟫_ℂ) ∧
          (∀ s t, ⟪jw (K₀ s), jw t⟫_ℂ = ⟪jw s, jw (K₀ t)⟫_ℂ) ∧
          B i (u₀ θ) = jw z ∧ u i θ = jw z ∧
          A i θ (jw z) = jw ((Xrad * Mcut * Xrad) z) ∧
          load θ i = v i θ - (1 / 4 : ℂ) • jw (K₀ f)) →
      |⟪Ex, M⟫_ℝ - (pb - pb₀)| ≤ Cerr * ε ^ σ * E₀ →
      |⟪Ex, ε • Ztest⟫_ℝ| ≤ Cerr * ε ^ σ * E₀ →
      ε * ℬ ≤ ((1 + 5 * Real.sqrt (c.lam * c.K) + 4 * (c.lam * c.K) + ε * ‖S₀‖) *
        ‖hx‖ + Cb * Sb) / (1 / 32) := by
  obtain ⟨Nmin, hmin, hN⟩ := eventually_joinedConeRemainder_budgets m
  refine ⟨Nmin, hmin, fun N hlarge => ?_⟩
  filter_upwards [hN N hlarge C Rc Δc Qc 1 Dload 0 1 zero_lt_one hRc hΔ hQc zero_le_one hDload,
    eventually_const_mul_rpow_le_inv_sixtyFour Cerr hσ] with ε hsmall habs
  obtain ⟨_, he₁, hK, hbudget, hcost⟩ := hsmall
  intro he I S ℓ α hS hα hα₁ v₀ y χ hχ hχb hzero
    c a b Hx χs B p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs
    hA hu hs τ hτ j hj U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb hIb hCb hSb
    avg avgD P P' W S₀ l u₀ MV M Ztest Q Jd X E₀ ℬ
    heq hF hbase hPnorm hP'norm hprimitive hEta hS₀ hDiv hBall hdefect hcore hErrM hErrT
  have hlam : 0 < c.lam := Real.rpow_pos_of_pos he _
  have hKpos : 0 < radialCut ε := zero_lt_one.trans_le hK
  have hlen : c.eps * (c.xc - a) / c.K ≤ 4 := by
    change ε * ((radialCut ε - 1) / ε - (-3 * radialCut ε / ε)) / radialCut ε ≤ 4
    rw [← sub_div, mul_comm ε, div_mul_cancel₀ _ he.ne']
    apply (div_le_iff₀ hKpos).2
    calc
      radialCut ε - 1 - (-3 * radialCut ε) = 4 * radialCut ε - 1 := by ring
      _ ≤ 4 * radialCut ε := sub_le_self _ zero_le_one
  have hM := norm_joinedShellEta_radialOuterCoefficients_le (ℓ := ℓ) (α := α) v₀ he hK V
  have hMass := abs_inner_joinedShell_divergence_mass_le (τ := τ)
    (inner_joinedCoefficientMul_comm hp.continuous hpc) hprimitive he.le hlam.le hPnorm
  have hJ := abs_inner_joinedShell_defect_local_le (τ := τ) c he.le hKpos hlam.le hlen
    P' hP'norm hj hDnorm U V F
  have hDamp := (abs_radialOuterCoefficients_B_mul_norm_le ε ℓ hα hα₁ v₀ S₀).trans hS₀
  let W₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)
  have hsm : ∀ θ, ‖joinedPhaseShellMul S (deriv p) (hp.continuous_deriv (by norm_num))
      hpc.deriv θ - joinedActualWaveChartFamily I B (fun i => (ε : ℂ) • W i) θ‖ ≤ ε * 0 := by
    intro θ
    refine norm_joinedPhaseShellMul_sub_chartFamily_le I hS y χs
      (fun i => (hχ i).comp measurable_fst) (fun i z => hχb i z.1) hk
      (fun i z => hzero i z.1) _ _ W (mul_nonneg he.le le_rfl) θ ?_ ?_
    · filter_upwards [hcov] with z hz hne
      refine hz (hps (tsupport_deriv_subset (subset_tsupport _ fun h => hne ?_)))
      change ((deriv p z.2 (θ, z.1) : ℝ) : ℂ) = 0
      rw [h]
      rfl
    · exact fun i _ => norm_sub_smul_joinedTransferredPrincipal hS (y i) _ _ he.ne' θ
  have hRad := abs_inner_joinedCoefficientMul_radial_sub_chartCompression_le I hS y χs
    (fun i => (hχ i).comp measurable_fst) (fun i z => hχb i z.1) hk
    W hp hpc hps hτ he.le (r₂ := 0) le_rfl hj U hsm
  let r := joinedConeLocalCost ε j N Rc Δc Qc
  let d := Dload * ε ^ (7 / 8 : ℝ)
  let rWave := ((Rc + Δc) / 2 + ((m : ℝ) + 1) * Qc + 1 * Dload) * ε ^ (7 / 8 : ℝ)
  obtain ⟨hr, hrd⟩ := hcost j hj
  have hd : 0 ≤ d := mul_nonneg hDload (Real.rpow_nonneg he.le _)
  have hcone := ae_joinedConeRemainder_le_at (j := j) I A Dφ W u v
    (fun θ i => B i (u₀ θ)) load he.le hΔ
    (show joinedConeLocalCost ε j N Rc Δc Qc ≤ r from le_rfl) (by
      filter_upwards [hcore] with θ hθ i hi
      obtain ⟨M₀, K₀, M₁, G, F₀, project, z, f, Frep, Urep, ζ,
        hζ, hζ₀, hprim, hf, hz, hZK, hXK, hD, hG, hgain, hplanar, hproject,
        hMs, hKs, hw, huz, hAz, hload⟩ := hθ i hi
      let Z := (SchwartzMap.smulLeftCLM ℂ ζ).toLinearMap
      let packets : AngularIndex N → Op := fun k => W i θ ∘L cutoffs θ i k
      have hsum : W i θ = ∑ k, packets k := by
        symm
        calc
          (∑ k, packets k) = W i θ * (∑ k, cutoffs θ i k) := by
            rw [Finset.mul_sum]
            rfl
          _ = W i θ := by
            rw [hcutoffs θ i hi]
            exact ContinuousLinearMap.comp_id _
      have hcut := joinedPacketCore_cut_mismatch_eq_zero (y i) (χ i) hx₀ hx₁ hx₂
        hprim hf hz hζ hζ₀ K₀ M₀ hZK
      exact ⟨joinedPacketMomentum x, Z * M₀ * Z, K₀, M₁, G, F₀, project, packets, z, f,
        hD, hG, hgain, hplanar, hproject, hsum, inner_joinedPacketMomentum x,
        hMs, hKs, hXK, hcut, hw, huz, hAz, hload⟩)
  have hw := abs_inner_joinedTransferredPrincipal_wave_of_paired_defect (τ := τ) I hS y χs
    (fun i => (hχ i).comp measurable_fst) (fun i z => hχb i z.1) hk
    (hp.continuous_deriv (by norm_num)) hpc.deriv A Dφ u v L U load Ω hA hu hs
    (j := j) he hr hd hdefect hcone
  have hσj : (j : ℝ) + 1 / 2 ≤ (m : ℝ) + 1 := by
    linarith only [show (j : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hj]
  have hwcost : r + d ≤ joinedConeWaveConstant * ((m : ℝ) + 1) / Real.sqrt N + rWave := by
    change r + 1 * d ≤
      joinedConeWaveConstant * ((j : ℝ) + 1 / 2) / Real.sqrt N + rWave at hrd
    rw [one_mul d] at hrd
    have hquot : joinedConeWaveConstant * ((j : ℝ) + 1 / 2) / Real.sqrt N ≤
        joinedConeWaveConstant * ((m : ℝ) + 1) / Real.sqrt N :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hσj joinedConeWaveConstant_nonneg) (Real.sqrt_nonneg _)
    exact hrd.trans (add_le_add_left hquot rWave)
  have hWave := hw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hwcost he.le) (sq_nonneg ‖U‖))
  have hE : 0 ≤ E₀ :=
    add_nonneg hIb (mul_nonneg he.le
      (add_nonneg
        (add_nonneg (sq_nonneg ‖U‖)
          (mul_nonneg (div_nonneg hlam.le hKpos.le) (sq_nonneg ‖V‖)))
        (mul_nonneg hlam.le (sq_nonneg A₀))))
  have hsmallE : Cerr * ε ^ σ * E₀ ≤ 1 / 64 * E₀ := mul_le_mul_of_nonneg_right habs hE
  have hErr : ⟪Ex, M + ε • Ztest⟫_ℝ - (pb - pb₀) ≤ E₀ / 32 := by
    rw [inner_add_right]
    linarith only [(le_abs_self _).trans hErrM, (le_abs_self _).trans hErrT, hsmallE]
  have hb : outerZeroOrderBudget ε c.lam c.K C joinedConeWaveConstant 0 rWave m N ≤ 1 / 16 := by
    change outerZeroOrderBudget ε c.lam c.K C joinedConeWaveConstant
      (0 * ε ^ (1 : ℝ)) rWave m N ≤ 1 / 16 at hbudget
    rw [zero_mul] at hbudget
    exact hbudget
  have hrWave : 0 ≤ rWave := by
    dsimp only [rWave]
    positivity
  exact joined_basic_B_of_integrated_wave_test_of_combined_error (τ := τ) S₀ W₀
    he he₁ hlam hK hC joinedConeWaveConstant_nonneg le_rfl hrWave hIb hCb hSb
    hF hM rfl heq hbase hEta hMass hJ hDamp hb
    hWave (by simpa only [mul_zero] using hRad) hDiv hErr hBall

end NLW
