module

public import NLW.Radial.JoinedLinearBallBudget
public import NLW.Radial.JoinedLinearBallIntegrable

import all NLW.Radial.BasicBCloseConnectPairing
import all NLW.Radial.BasicBCloseConnectBall
import all NLW.Radial.JoinedPhysicalComparisons
import all NLW.Radial.JoinedPhysicalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted physical ball energy is controlled by the ball bulk

Section 5.2, (5.20). For the actual radial solution and all small `ε`, the physical energy of a
smooth conjugated ball field with the weight `ρ` is at most `ε ^ (-49)` times the ball bulk of the
multipliers with the same weight. The threshold for `ε` is uniform in the localization exponent `N ≥
5` and in the center, and the weight one is included. The exponent `49` does not depend on `N`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

variable {ε ℓ α a₀ Cρ rc δ : ℝ} {v ξ q ψ : ℝ → ℝ} {Ω : ℝ × ℝ} {N : ℕ}
  {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ}

/-- Section 5.2, (5.26): the lower density comparison for every center. -/
private theorem joinedLinear_density_le (hε : 0 ≤ ε) (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : ∀ x, 0 ≤ ψ x) (i : Option UnitSphere)
    (r : ℝ) (hr : r ∈ Ioc 0 rc) (y : UnitSphere) :
    joinedLinearBallRho ε N ψ ξ i r y ≤ Cρ / ε ^ (1 / 64 : ℝ) * (radialOuterRadius ε ℓ α ^ 2 *
      (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i y).w r * radialConjugationAmplitude α rc ξ r ^ 2 /
        Real.sinh (ξ r) ^ 2) := by
  rw [joinedLinearBallRho_eq, joinedLinearBallWeights_eq hε hψ]
  exact actualClock_density_le hε hv H hψ N (i.getD y) r hr y

private theorem loss_bounds (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha₀ : 0 < a₀) (hCρ : 0 < Cρ) :
    let M := (32 + Real.exp 2 + a₀⁻¹ + Cρ) / ε ^ 8
    32 ≤ M ∧ (32 + Real.exp 2) / ε ^ 8 ≤ M ∧ Cρ / ε ^ (1 / 64 : ℝ) ≤ M ∧
      ∀ A, a₀ * ε ^ 2 ≤ A → 1 ≤ M * A := by
  intro M
  have he := Real.exp_pos 2
  have hi := inv_pos.mpr ha₀
  have hpow : 0 < ε ^ 8 := pow_pos hε 8
  refine ⟨?_, ?_, ?_, fun A hA => ?_⟩
  · apply (le_div_iff₀ hpow).2
    have h := mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 32) (pow_le_one₀ hε.le hε₁ (n := 8))
    linarith only [h, he, hi, hCρ]
  · exact div_le_div_of_nonneg_right (by linarith only [hi, hCρ]) hpow.le
  · have hp : ε ^ (8 : ℕ) ≤ ε ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    exact (div_le_div_of_nonneg_left hCρ.le hpow hp).trans
      (div_le_div_of_nonneg_right (by linarith only [he, hi]) hpow.le)
  · have hC : a₀⁻¹ ≤ 32 + Real.exp 2 + a₀⁻¹ + Cρ := by linarith only [he, hCρ]
    have hh := mul_le_mul hC hA (by positivity) (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ ha₀.ne', one_mul] at hh
    dsimp only [M]
    rw [div_mul_eq_mul_div₀, le_div_iff₀ hpow, one_mul]
    exact (pow_le_pow_of_le_one hε.le hε₁ (by norm_num : (2 : ℕ) ≤ 8)).trans hh

/-- Section 5.2: the geometric bounds of the clock used in the energy comparison. -/
private theorem clock_geometry (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα : 0 < α) (hα₄ : α ≤ 1 / 4)
    (ha₀ : 0 < a₀) (hCρ : 0 < Cρ) (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : ∀ x, 0 ≤ ψ x) (i : Option UnitSphere)
    (hδ₁ : δ ≤ 1) (hξδ : ξ δ = 1 / 2)
    (hw : ∀ r ∈ Ioc 0 rc, ∀ y, 0 < (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i y).w r) (r : ℝ)
    (hr : r ∈ Ioc 0 rc) (y : UnitSphere) :
    let b := actualBallCoefficients α v ξ
    let A := radialA α (v (ξ r))
    let M := (32 + Real.exp 2 + a₀⁻¹ + Cρ) / ε ^ 8
    0 < ξ r ∧ 0 < A ∧ A ≤ 1 ∧ 1 ≤ M * A ∧
      joinedLinearBallRho ε N ψ ξ i r y ≤ M * (radialOuterRadius ε ℓ α ^ 2 *
        (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i y).w r *
          radialConjugationAmplitude α rc ξ r ^ 2 / Real.sinh (ξ r) ^ 2) ∧
      |b.s - b.s ^ 2 * v (ξ r)| ≤ M ∧
      (r ≤ δ → |r * (Real.coth (ξ r) - b.B)| ≤ M) ∧
      (δ < r → |Real.coth (ξ r) - b.B| ≤ M) ∧ b.C r = A / Real.sinh (ξ r) ^ 2 := by
  intro b A M
  obtain ⟨hlarge, -, hmeasure, hMA⟩ := loss_bounds hε hε₁ ha₀ hCρ
  have hξp := actualClock_pos H r hr
  have hB₀ := three_div_four_le_radialConjugationB hα.le hα₄
  have hB₁ := radialConjugationB_le_one hα.le hα₄
  have hBabs : |b.B| ≤ 1 := by
    change |radialConjugationB α| ≤ 1
    rw [abs_of_nonneg (by linarith only [hB₀])]
    exact hB₁
  have hv₁ : |v (ξ r)| ≤ 1 := by
    have h := hv.bounds _ hξp
    rw [abs_of_pos h.1]
    linarith only [h.2, hα]
  refine ⟨hξp, (H.coefficient (ξ r)).2.1, (H.coefficient (ξ r)).2.2, hMA _ (H.lower r hr),
    (joinedLinear_density_le hε.le hv H hψ i r hr y).trans
      (mul_le_mul_of_nonneg_right hmeasure (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (hw r hr y).le) (sq_nonneg _)) (sq_nonneg _))),
    (joinedComparison_ball_drift hα.le hα₄ hv₁).trans (by linarith only [hlarge]),
    fun hle => ?_, fun hlt => ?_, rfl⟩
  · have hb := ball_center_log_rate_le (B := b.B) hr.1 (by norm_num : (0 : ℝ) < 2) H.zero
      H.smooth.continuous.continuousOn (fun x _ => H.hasDerivAt x) (fun x hx => by
        have hxξ := (H.strictMono.monotone (hx.2.le.trans hle)).trans_eq hξδ
        have hh := H.center x hx.1 hxξ
        linarith only [hh])
    have hterm := mul_le_mul_of_nonneg_left (add_le_add_left hBabs 1) hr.1.le
    exact hb.trans (by linarith only [hterm, hle.trans hδ₁, hlarge])
  · exact (ball_far_log_rate_le (B := b.B)
      (hξδ.symm.trans_le (H.strictMono.monotone hlt.le))).trans (by linarith only [hBabs, hlarge])

/-- Section 5.2, (5.20): the weighted physical energy of a smooth conjugated ball field is finite.
-/
theorem integrable_joinedLinearBall_energy (hε : 0 < ε) (ha₀ : 0 < a₀)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (i : Option UnitSphere)
    (hball : IsSmoothBallField rc Ω Fb Ub Vb) (area : NNReal) :
    Integrable (fun z : ℝ × Z => joinedLinearBallRho ε N ψ ξ i z.1 z.2.2 *
        actualBallEnergyDensity ε ℓ α v ξ q rc (fun z => ballOrbitFields Ω Fb Ub Vb z.1 z.2) z)
      ((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure)) := by
  have hbase := integrable_actualBallEnergyDensity hε ha₀ hv H hball area
  refine hbase.norm.mono' ((continuous_joinedLinearBallRho hε.le hψ hψ₀ H.smooth.continuous
    i).aestronglyMeasurable.mul hbase.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (joinedLinearBallRho_pos hε.le hψ₀ i _ _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (joinedLinearBallRho_le_one hε.le hψ₀ i _ _)

/-- Section 5.2: the conjugated ball jets are the physical jets times the amplitude. -/
private theorem energy_fields (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (g : Z → BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3))) (r : ℝ) (hr : r ∈ Ioc 0 rc) (y : Z) :
    let d := joinedRegularAmplitude rc ξ q r
    let b := actualBallCoefficients α v ξ
    let A := radialA α (v (ξ r))
    let e := radialConjugationAmplitude α rc ξ r
    (g y).U r 0 = e * (A * (((g y).U r 0 / d - (b.s - b.s ^ 2 * v (ξ r)) * ((g y).V r 0 / d) -
        (Real.coth (ξ r) - b.B) * ((g y).F r 0 / d)) / A) +
          (b.s - b.s ^ 2 * v (ξ r)) * ((g y).V r 0 / d) +
            (Real.coth (ξ r) - b.B) * ((g y).F r 0 / d)) ∧
      (g y).V r 0 = e * ((g y).V r 0 / d) ∧ (g y).F r 0 = e * ((g y).F r 0 / d) ∧
      ‖(g y).G r 0‖ = |e| * Real.sinh (ξ r) * (‖(g y).G r 0‖ / (|d| * Real.sinh (ξ r))) := by
  intro d b A e
  have he : d = e := actualClock_amplitude_eq hv H hr
  have hd : d ≠ 0 := by
    rw [he]
    exact (Real.exp_pos _).ne'
  rw [← he]
  exact conjugated_jets (H.coefficient (ξ r)).2.1.ne' hd
    (Real.sinh_pos_iff.mpr (actualClock_pos H r hr))

/-- Section 5.2, (5.20) at a fixed small `ε`, for a center of the weight whose multipliers satisfy
the pointwise bounds. -/
private theorem energy_fixed {L : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlog : 0 < Real.log ε⁻¹)
    (hα : 0 < α) (hα₄ : α ≤ 1 / 4) (ha₀ : 0 < a₀) (hCρ : 0 < Cρ) (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : IsControlledBallCutoff ψ L)
    (i : Option UnitSphere) (hξδ : ξ δ = 1 / 2)
    (hbud : IsJoinedLinearBallBudget (actualBallCoefficients α v ξ)
      (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i) rc δ ((32 + Real.exp 2) / ε ^ 8))
    (hball : IsSmoothBallField rc Ω Fb Ub Vb) :
    let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
    let μ := joinedAngularArea (radialOuterRadius ε ℓ α) • outerTransverseMeasure
    let Ib := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierBulk (g z)
      (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2) r 0 ∂μ
    let M := (32 + Real.exp 2 + a₀⁻¹ + Cρ) / ε ^ 8
    (∫ z, joinedLinearBallRho ε N ψ ξ i z.1 z.2.2 * actualBallEnergyDensity ε ℓ α v ξ q rc g z
      ∂(volume.restrict (Ioc 0 rc)).prod μ) ≤ (32 * M ^ 3) ^ 2 * Ib := by
  intro g μ Ib M
  obtain ⟨hlarge, hM₀M, -, -⟩ := loss_bounds hε hε₁ ha₀ hCρ
  have hM₀ : 0 < (32 + Real.exp 2) / ε ^ 8 := zero_lt_one.trans_le hbud.one_le
  have hint := isJoinedLinearBallIntegrable (N := N) hε hlog ha₀ hv H hψ.toIsBallAngularCutoff i hball
  have hmem : ∀ᵐ z ∂(volume.restrict (Ioc 0 rc)).prod μ, z.1 ∈ Ioc 0 rc := joined_ae_radius _
  have hmeas {k : ℝ × Z → ℝ} (hk : ContinuousOn k (Icc 0 rc ×ˢ univ)) :
      AEMeasurable k ((volume.restrict (Ioc 0 rc)).prod μ) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := Icc 0 rc ×ˢ (univ : Set Z))
      (hmem.mono fun _ h => ⟨⟨h.1.le, h.2⟩, mem_univ _⟩)]
    exact hk.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hslice (z : Z) {k : ℝ × Z → ℝ} (hk : ContinuousOn k (Icc 0 rc ×ˢ univ)) :
      ContinuousOn (fun r => k (r, z)) (Icc 0 δ) :=
    (joined_radial_slice hk z).mono (Icc_subset_Icc_right hbud.radius_le)
  have hbulk : Integrable (Function.uncurry fun r z => (actualBallCoefficients α v ξ).multiplierBulk
      (g z) (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2) r 0)
        ((volume.restrict (Ioc 0 rc)).prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_smul_right]
    exact hint.bulk.smul_measure_nnreal
  have henergy := integrable_joinedLinearBall_energy (N := N) hε ha₀ hv H hψ.smooth.continuous
    hψ.nonneg i hball (joinedAngularArea (radialOuterRadius ε ℓ α))
  have heq : (fun z : ℝ × Z => joinedLinearBallRho ε N ψ ξ i z.1 z.2.2 *
      actualBallEnergyDensity ε ℓ α v ξ q rc g z) = fun z => ballPhysicalDensity
        (radialOuterRadius ε ℓ α) (joinedLinearBallRho ε N ψ ξ i z.1 z.2.2) (ξ z.1)
          (radialA α (v (ξ z.1))) * _ := funext fun z => by
    rw [actualBallEnergyDensity, ← mul_assoc]
    congr 1
    rw [ballPhysicalDensity, ballPhysicalDensity]
    ring
  rw [heq] at henergy ⊢
  exact integral_ball_physical_energy_le (μ := μ) (m := fun z : Z =>
      (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2).w 0) (actualBallCoefficients α v ξ) g
    (fun z => joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2)
    (d := fun z => radialConjugationAmplitude α rc ξ z.1) (v := fun z => v (ξ z.1)) (M := M)
    (div_pos (Real.sinh_pos_iff.mpr H.unit_radius_pos) hε).ne' hbud.radius_pos hbud.radius_le
    (by linarith only [hbud.radius_le_one, hlarge]) (by linarith only [hlarge]) hbud.damping_le
    hbud.le_speed
    (fun z => contDiffOn_one_of_interior hbud.radius_pos (hslice z hball.cont_F)
      (hslice z hball.cont_U) fun r hr => (hball.jet r ⟨hr.1, hr.2.trans hbud.radius_le⟩ z.1 z.2).Fr)
    hball.center_F (fun r hr z => (hball.jet r ⟨hr.1, hr.2.le.trans hbud.radius_le⟩ z.1 z.2).Fr)
    (fun z => hbud.center_cont z.2) (fun z => hbud.center_pos z.2)
    (fun r hr z => ⟨(hbud.center_le r hr z.2).1, (hbud.center_le r hr z.2).2.trans
      (mul_le_mul_of_nonneg_right hM₀M (hbud.center_pos z.2).le)⟩)
    (fun r hr z => by
      obtain ⟨ht, hC, hg, hgB, hgap, hW, hpot, hZ, ha, haC, haQ, hfar⟩ := hbud.bulk r hr z.2
      have hg₀ := (pos_of_mul_pos_right (zero_lt_one.trans_le hg) hM₀.le).le
      have hp₀ := (mul_nonneg zero_le_four (sq_nonneg _)).trans hpot
      exact ⟨ht, hC, hg.trans (mul_le_mul_of_nonneg_right hM₀M hg₀), hgB, hgap, hW,
        hpot, hZ, ha, haC, haQ, fun hr' => (hfar hr').trans
          (mul_le_mul_of_nonneg_right hM₀M hp₀)⟩)
    (hmem.mono fun z hz => clock_geometry hε hε₁ hα hα₄ ha₀ hCρ hv H hψ.nonneg i
      hbud.radius_le_one hξδ (fun r hr y => (hbud.bulk r hr y).1) z.1 hz z.2.2)
    (hmem.mono fun z hz => energy_fields hv H g z.1 hz z.2)
    henergy hbulk ((hmeas hint.w_cont).mul ((hmeas hball.cont_U).pow_const 2))
    (((hmeas hint.w_cont).mul (((hmeas hball.cont_F).div
      measurable_fst.aemeasurable).pow_const 2)).indicator (measurable_fst measurableSet_Iic))

/-- The physical energy density is nonnegative. -/
theorem actualBallEnergyDensity_nonneg (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (g : Z → BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3))) (z : ℝ × Z) :
    0 ≤ actualBallEnergyDensity ε ℓ α v ξ q rc g z :=
  mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_one (sq_nonneg _))
    (H.coefficient (ξ z.1)).2.1.le) (sq_nonneg _)) (by positivity)

/-- Section 5.2, (5.20), the ball energy in (5.40). For the actual radial solution, all small `ε`,
every localization exponent `N ≥ 5` and every center of the weight, the weight one included, the
physical energy with the weight `ρ` of a smooth conjugated ball field is at most `ε ^ (-49)` times
the ball bulk of the multipliers with the same weight. The threshold for `ε` depends only on `ℓ`,
the constants `a₀, Cρ` of the clock and the cutoff. -/
theorem eventually_joinedLinearBall_energy_le {ℓ a₀ Cρ L : ℝ} (hℓ : 0 < ℓ) (ha₀ : 0 < a₀)
    (hCρ : 0 < Cρ) {ψ : ℝ → ℝ} (hψ : IsControlledBallCutoff ψ L) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {rc : ℝ} {ξ q : ℝ → ℝ}, IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc →
      ∀ N : ℕ, 5 ≤ N → ∀ (i : Option UnitSphere) (Ω : ℝ × ℝ)
        {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ}, IsSmoothBallField rc Ω Fb Ub Vb →
      let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
      let μ := joinedAngularArea (radialOuterRadius ε ℓ α) • outerTransverseMeasure
      let Ib := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierBulk (g z)
        (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2) r 0 ∂μ
      0 ≤ Ib ∧ ε ^ 49 * (∫ z, joinedLinearBallRho ε N ψ ξ i z.1 z.2.2 *
        actualBallEnergyDensity ε ℓ α v ξ q rc g z ∂(volume.restrict (Ioc 0 rc)).prod μ) ≤ Ib := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_isJoinedLinearBallBudget hℓ hψ,
    eventually_mul_pow_le (A := 1024 * (32 + Real.exp 2 + a₀⁻¹ + Cρ) ^ 6) (B := 1) one_pos 1
      one_ne_zero] with ε hε hε₂ hbudget hsmall
  intro α hα hαsmall hround v hv rc ξ q H N hN i Ω Fb Ub Vb hball g μ Ib
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hα₄ : α ≤ 1 / 4 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
    linarith only [hαsmall, h5]
  have hlog : 0 < Real.log ε⁻¹ :=
    Real.log_pos ((one_lt_inv₀ hε).2 (hε₂.2.trans (by norm_num)))
  obtain ⟨δ, hξδ, hbud⟩ := hbudget α hα hαsmall hround v hv H
  have h := energy_fixed hε hε₁ hlog hα hα₄ ha₀ hCρ hv H hψ i hξδ (hbud N hN i) hball
  let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
  have hC : 0 < C := by positivity
  have hP : 0 < (32 * (C / ε ^ 8) ^ 3) ^ 2 := by positivity
  have hE : 0 ≤ ∫ z, joinedLinearBallRho ε N ψ ξ i z.1 z.2.2 *
      actualBallEnergyDensity ε ℓ α v ξ q rc g z ∂(volume.restrict (Ioc 0 rc)).prod μ :=
    integral_nonneg fun z => mul_nonneg (joinedLinearBallRho_pos hε.le hψ.nonneg i _ _).le
      (actualBallEnergyDensity_nonneg H g z)
  have hIb : 0 ≤ Ib := nonneg_of_mul_nonneg_right (hE.trans h) hP
  refine ⟨hIb, (mul_le_mul_of_nonneg_left h (pow_pos hε 49).le).trans ?_⟩
  have heq : ε ^ 49 * ((32 * (C / ε ^ 8) ^ 3) ^ 2 * Ib) = 1024 * C ^ 6 * ε ^ 1 * Ib := by
    field_simp
    ring
  exact heq.trans_le (mul_le_of_le_one_left hIb hsmall)

end NLW
