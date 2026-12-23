module

public import NLW.Radial.BasicBCloseConnectPairing

import all NLW.Radial.BasicBCloseConnectPairing
import all NLW.Radial.BasicBCloseConnectEnergy
import all NLW.Radial.JoinedPhysicalIntegral
import all NLW.Radial.UnweightedJoinedEnergy
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical ball energy is controlled by the ball bulk

Section 5.2, (5.20) and Section 5.4, (5.40). For the actual radial solution and all small `ε`, the
unweighted physical energy of a smooth conjugated ball field is at most `2 (32 M ^ 3) ^ 2` times the
ball bulk of the localized multipliers, where `M` is a fixed multiple of `ε ^ (-8)`. The
localization exponent is taken large after `ε` and the exponent parameter.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- Section 5.1, (5.11): an angular cutoff that is monotone and whose first two derivatives are at
most `L`. -/
structure IsControlledBallCutoff (ψ : ℝ → ℝ) (L : ℝ) : Prop extends IsBallAngularCutoff ψ where
  monotone : Monotone ψ
  two_le : 2 ≤ L
  deriv_le : ∀ x, |deriv ψ x| ≤ L
  deriv₂_le : ∀ x, |deriv (deriv ψ) x| ≤ L

/-- Section 5.1, (5.11): controlled angular cutoffs exist. -/
theorem exists_isControlledBallCutoff : ∃ (ψ : ℝ → ℝ) (L : ℝ), IsControlledBallCutoff ψ L := by
  obtain ⟨ψ, L, hL, hψ, hmono, hrange, hzero, hone, h₁, h₂⟩ := exists_basicBConnect_cutoff
  exact ⟨ψ, L, ⟨⟨hψ, fun t => (hrange t).1, hzero, hone⟩, hmono, hL, h₁, h₂⟩⟩

private theorem IsControlledBallCutoff.mem_Icc {ψ : ℝ → ℝ} {L : ℝ}
    (h : IsControlledBallCutoff ψ L) (x : ℝ) : ψ x ∈ Icc (0 : ℝ) 1 :=
  ⟨h.nonneg x, (h.monotone (le_max_left x 2)).trans_eq (h.one _ (le_max_right x 2))⟩

private theorem contDiffOn_one_of_interior {b : ℝ} (hb : 0 < b) {F U : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 b)) (hU : ContinuousOn U (Icc 0 b))
    (hd : ∀ r ∈ Ioc 0 b, HasDerivAt F (U r) r) : ContDiffOn ℝ 1 F (Icc 0 b) := by
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hs : Ioo 0 b ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hb
  have hUlim : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hb]
    exact Tendsto.mono_left (hU 0 h0) (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hlim : Tendsto (fun x => deriv F x) (𝓝[>] 0) (𝓝 (U 0)) := by
    refine hUlim.congr' ?_
    filter_upwards [hs] with x hx
    exact (hd x ⟨hx.1, hx.2.le⟩).deriv.symm
  have h0d : HasDerivWithinAt F (U 0) (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 b)
      (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt)
      ((hF 0 h0).mono Ioo_subset_Icc_self) hs hlim
  have hw : ∀ x ∈ Icc 0 b, HasDerivWithinAt F (U x) (Icc 0 b) x := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]
      exact h0d.mono Icc_subset_Ici_self
    · exact (hd x ⟨h, hx.2⟩).hasDerivWithinAt
  exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hb)).2
    ⟨fun x hx => (hw x hx).differentiableWithinAt,
      hU.congr fun x hx => (hw x hx).derivWithin (uniqueDiffOn_Icc hb x hx)⟩

/-- Section 5.1, (5.11): the localization density of the ball. -/
private noncomputable def ballLocalRho (ε : ℝ) (N : ℕ) (ψ ξ : ℝ → ℝ) (ystar : UnitSphere) (r : ℝ)
    (y : UnitSphere) : ℝ :=
  radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ) r

private theorem continuous_ballLocalRho {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) {ψ ξ : ℝ → ℝ}
    (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hξ : Continuous ξ) (ystar : UnitSphere) :
    Continuous (fun z : ℝ × Z => ballLocalRho ε N ψ ξ ystar z.1 z.2.2) := by
  unfold ballLocalRho radialWeightRho radialWeightCutoff
  have harg := hξ.comp (continuous_fst : Continuous (Prod.fst : ℝ × Z → ℝ))
  have hchord : Continuous (fun z : ℝ × Z => ‖(z.2.2 : Space) - ystar‖ ^ 2) :=
    (((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).sub
      continuous_const).norm.pow 2)
  refine (continuous_const.add ((continuous_const.mul hchord).mul
    ((hψ.comp harg).mul (Real.continuous_exp.comp (continuous_const.mul harg))))).inv₀ fun z => ?_
  have hz := hψ₀ (ξ z.1)
  change 1 + ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2 *
    (ψ (ξ z.1) * Real.exp ((2 - 2 * ε ^ 3) * ξ z.1)) ≠ 0
  positivity

private theorem actualClock_amplitude_eq {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ}
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) {r : ℝ}
    (hr : r ∈ Ioc 0 rc) :
    joinedRegularAmplitude rc ξ q r = radialConjugationAmplitude α rc ξ r :=
  joinedRegularAmplitude_eq_radialConjugationAmplitude hr.2
    (fun _ hu => H.zero ▸ H.strictMono (hr.1.trans_le hu.1))
    (H.contDiff_jacobian hv).continuous.continuousOn
    (fun u _ => H.hasDerivAt u) (fun u hu => H.remainder_eq u (hr.1.trans_le hu.1))

/-- Section 5.2, (5.20): the lower density comparison with the localized weight of the actual clock.
-/
private theorem actualClock_density_le {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} (hε : 0 ≤ ε)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : ∀ x, 0 ≤ ψ x) (N : ℕ) (ystar : UnitSphere) (r : ℝ) (hr : r ∈ Ioc 0 rc)
    (y : UnitSphere) :
    ballLocalRho ε N ψ ξ ystar r y ≤ Cρ / ε ^ (1 / 64 : ℝ) * (radialOuterRadius ε ℓ α ^ 2 *
      localizedBallWeight ε rc N ψ ξ (joinedClockRate ε (radialConjugationB α) ξ
        (fun s => radialA α (v (ξ s)))) ystar r y * radialConjugationAmplitude α rc ξ r ^ 2 /
          Real.sinh (ξ r) ^ 2) := by
  have hρ : 0 ≤ ballLocalRho ε N ψ ξ ystar r y := by
    unfold ballLocalRho radialWeightRho radialWeightCutoff
    have := hψ (ξ r)
    positivity
  have h := mul_le_mul_of_nonneg_left (H.weight r hr).1 hρ
  rw [mul_one, actualClock_amplitude_eq hv H hr] at h
  refine h.trans_eq ?_
  simp only [localizedBallWeight, radialWeight, ballLocalRho, radialWeightRho, add_zero, inv_one,
    mul_one]
  ring

private theorem integrable_density_of_base {μ : Measure (ℝ × Z)} {ρ base s density : ℝ × Z → ℝ}
    (hρ : Continuous ρ) (hρ₁ : ∀ᵐ z ∂μ, ρ z ∈ Icc (1 / 2 : ℝ) 1)
    (hd : ∀ z, density z = ρ z * base z) (hi : Integrable (fun z => base z * s z) μ) :
    Integrable (fun z => density z * s z) μ := by
  simp_rw [hd, mul_assoc]
  apply hi.norm.mono' (hρ.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [hρ₁] with z hz
  change ‖ρ z * (base z * s z)‖ ≤ ‖base z * s z‖
  rw [norm_mul, Real.norm_of_nonneg (by linarith only [hz.1])]
  exact mul_le_of_le_one_left (norm_nonneg _) hz.2

private theorem actualClock_lower {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ}
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (r : ℝ) (hr : r ∈ Ioc 0 rc) :
    a₀ * ε ^ 2 * r ≤ ξ r :=
  mul_le_ball_clock_of_hasDerivAt (v := v ∘ ξ) (α := α) H.zero H.smooth.continuous.continuousOn
    (fun r _ => H.hasDerivAt r) (fun r hr => H.lower r ⟨hr.1, hr.2.le⟩) r ⟨hr.1.le, hr.2⟩

/-- Section 5.2: the unweighted physical energy density of a conjugated ball field, after the
inverse conjugation by the regular amplitude. -/
@[expose] noncomputable def actualBallEnergyDensity (ε ℓ α : ℝ) (v ξ q : ℝ → ℝ) (rc : ℝ)
    (g : Z → BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3))) (z : ℝ × Z) : ℝ :=
  let b := actualBallCoefficients α v ξ
  let A := radialA α (v (ξ z.1))
  let d := joinedRegularAmplitude rc ξ q z.1
  let u := (g z.2).F z.1 0 / d
  let Df := (g z.2).V z.1 0 / d
  let fξ := ((g z.2).U z.1 0 / d - (b.s - b.s ^ 2 * v (ξ z.1)) * Df -
    (Real.coth (ξ z.1) - b.B) * u) / A
  let G := ‖(g z.2).G z.1 0‖ / (|d| * Real.sinh (ξ z.1))
  ballPhysicalDensity (radialOuterRadius ε ℓ α) 1 (ξ z.1) A * (fξ ^ 2 + Df ^ 2 + u ^ 2 + G ^ 2)

/-- Section 5.2: the unweighted physical energy of a smooth conjugated ball field is finite. -/
theorem integrable_actualBallEnergyDensity {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ} {Ω : ℝ × ℝ}
    {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ} (hε : 0 < ε) (ha₀ : 0 < a₀)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hball : IsSmoothBallField rc Ω Fb Ub Vb) (area : NNReal) :
    Integrable (actualBallEnergyDensity ε ℓ α v ξ q rc
        fun z => ballOrbitFields Ω Fb Ub Vb z.1 z.2)
      ((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure)) := by
  obtain ⟨M, -, haxis⟩ := hball.axis
  exact joined_physical_energy_integrable (R := radialOuterRadius ε ℓ α) (α := α)
    (A := fun s => radialA α (v (ξ s))) (v := v ∘ ξ) (area • outerTransverseMeasure)
    H.smooth.continuous (H.contDiff_jacobian hv).continuous H.remainder_smooth.continuous
    (hv.smooth.continuous.comp H.smooth.continuous) (actualClock_pos H)
    (actualClock_pos H rc ⟨H.time_pos, le_rfl⟩) (fun r _ => (H.coefficient (ξ r)).2.1.ne')
    (mul_pos ha₀ (pow_pos hε 2)) (actualClock_lower H)
    (fun z => ballOrbitFields Ω Fb Ub Vb z.1 z.2) hball.cont_F hball.cont_U hball.cont_V
    hball.cont_G fun r hr z => ⟨(haxis r hr z).1, (haxis r hr z).2.2.1⟩

/-- Section 5.2: the inverse conjugation expresses the conjugated jets through the physical ones.
-/
private theorem conjugated_jets {A d s B v X V F g S : ℝ} (hA : A ≠ 0) (hd : d ≠ 0) (hS : 0 < S) :
    X = d * (A * ((X / d - (s - s ^ 2 * v) * (V / d) - (B * (F / d))) / A) +
        (s - s ^ 2 * v) * (V / d) + B * (F / d)) ∧
      V = d * (V / d) ∧ F = d * (F / d) ∧ g = |d| * S * (g / (|d| * S)) := by
  have hdS : |d| * S ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hd) hS.ne'
  refine ⟨?_, (mul_div_cancel₀ _ hd).symm, (mul_div_cancel₀ _ hd).symm,
    (mul_div_cancel₀ _ hdS).symm⟩
  rw [mul_div_cancel₀ _ hA]
  field_simp
  ring

/-- Section 5.2, (5.20) for the actual radial solution: for all small `ε` and all large localization
exponents, the unweighted physical energy of every smooth conjugated ball field is at most `2 (32 M
^ 3) ^ 2` times its ball bulk, with `M = (32 + e² + a₀⁻¹ + Cρ) ε ^ (-8)`. -/
theorem eventually_smoothBall_energy_le {ℓ a₀ Cρ L : ℝ} (hℓ : 0 < ℓ) (ha₀ : 0 < a₀) (hCρ : 0 < Cρ)
    {ψ : ℝ → ℝ} (hψ : IsControlledBallCutoff ψ L) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {rc : ℝ} {ξ q : ℝ → ℝ}, IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc →
      ∀ ystar : UnitSphere, ∀ᶠ N : ℕ in atTop, ∀ (Ω : ℝ × ℝ)
        {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ}, IsSmoothBallField rc Ω Fb Ub Vb →
      let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
      let μ := joinedAngularArea (radialOuterRadius ε ℓ α) • outerTransverseMeasure
      let Ib := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierBulk (g z)
        (actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2) r 0 ∂μ
      let M := (32 + Real.exp 2 + a₀⁻¹ + Cρ) / ε ^ 8
      0 ≤ Ib ∧ (∫ z, actualBallEnergyDensity ε ℓ α v ξ q rc g z
        ∂(volume.restrict (Ioc 0 rc)).prod μ) ≤ 2 * ((32 * M ^ 3) ^ 2 * Ib) := by
  obtain ⟨D, hD, hlocal⟩ := exists_localized_ball_budget_cutoff_constant
  let c₀ := min 1 (ℓ / 16)
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  have hloglarge : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4 ≤ Real.log ε⁻¹ :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop 4
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_radialOuterCoefficients hℓ, hloglarge,
    eventually_mul_pow_le (A := 4 * (24 * Real.exp 1) ^ 2) (B := 1 / 32) (by norm_num) 2 two_ne_zero,
    eventually_mul_pow_le (A := (24 * Real.exp 1) * (2 * c₀)⁻¹) (B := 1 / 5) (by norm_num) 2
      two_ne_zero,
    eventually_mul_pow_le (A := D * (2 * c₀)⁻¹) (B := 1 / 20) (by norm_num) 1 one_ne_zero]
    with ε hε hε₂ houter hlog hpot hZ hDsmall
  intro α hα hαsmall hround v hv rc ξ q H ystar
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hεlt : ε < 1 := hε₂.2.trans (by norm_num)
  have hα₄ : α ≤ 1 / 4 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
    linarith only [hαsmall, h5]
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  obtain ⟨-, -, -, hK, -, -, -, -, -, -, -, -, hcoeff, -⟩ :=
    houter α hα (by linarith only [hα₄]) hround
      (abs_log_rounded_radial_scale_sub_inv_le hα (by linarith only [hα₄]) hL₀ hround)
      v hv.smooth hv.equation hv.compare
  replace hK : 1 ≤ radialCut ε := hK
  have hab : -3 * radialCut ε / ε < (radialOuterCoefficients ε ℓ α v).xc := by
    change -3 * radialCut ε / ε < (radialCut ε - 1) / ε
    exact div_lt_div_of_pos_right (by linarith only [hK]) hε
  have hPc := (hcoeff _ ⟨hab.le, le_rfl⟩).2.2.2.1
  have hlogpos : 0 < Real.log ε⁻¹ := by linarith only [hlog]
  have hAs := H.contDiff_jacobian hv
  have hγ := contDiff_joinedClockRate (ε := ε) (B := radialConjugationB α) H.smooth hAs
  have hSpos : 0 < radialOuterRadius ε ℓ α :=
    div_pos (Real.sinh_pos_iff.mpr H.unit_radius_pos) hε
  obtain ⟨δ, hδ, hδc, hδ₁, hξδ⟩ := exists_ball_center_radius H.time_pos.le H.zero
    ((by norm_num : (1 : ℝ) / 2 ≤ 2).trans H.two_le_seam) H.hasDerivAt
    (fun r _ => (H.coefficient (ξ r)).2.1) (fun r hr => H.center r hr.1)
  have hangLim : Tendsto (fun N : ℕ => 48 * Real.exp 4 * L ^ 2 * ε ^ (2 * N)) atTop (𝓝 0) := by
    simpa only [Nat.mul_comm 2, pow_mul, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hε.le hεlt).pow 2).const_mul
        (48 * Real.exp 4 * L ^ 2)
  filter_upwards [eventually_ge_atTop (5 : ℕ),
    hangLim.eventually (Iio_mem_nhds (by positivity : 0 < ε ^ 8 / 32)),
    eventually_radial_joined_weights_mem_Icc (rc := rc) hε.le hεlt H.strictMono.monotone
      hψ.mem_Icc ystar] with N hN hang hrange
  intro Ω Fb Ub Vb hball g μ Ib M
  obtain ⟨-, -, -, -, hwcont, hwpos, hwnear, hbudget⟩ :=
    hlocal (α := α) (c := c₀) (N := N) (ψ := ψ) (ξ := ξ) (rc := rc) (δ := δ) (L := L)
      (P := (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc)
      (A := fun s => radialA α (v (ξ s)))
      (γ₀ := joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s))))
      hε hε₂.2.le hlog hα.le hαsmall hc₀ hPc hN hδ hδc hδ₁ H.zero hξδ H.two_le_seam H.hasDerivAt
      (fun r => (H.coefficient (ξ r)).2.1) (hAs.differentiable (by simp))
      (fun r hr => ⟨(H.coefficient (ξ r)).2.2, (H.deriv_coefficient r hr.1).1,
        (H.deriv_coefficient r hr.1).2.trans hψ.two_le⟩)
      (hψ.smooth.differentiable (by simp))
      ((contDiff_infty_iff_deriv.mp hψ.smooth).2.differentiable (by simp)) hψ.monotone hψ.mem_Icc
      hψ.zero hψ.one (le_trans (by norm_num) hψ.two_le) hψ.deriv_le hψ.deriv₂_le
      (hγ.differentiable (by simp)) H.rate_antitone
      (joinedClockRate_of_le (by rw [H.zero]; norm_num)) (fun x hx => joinedClockRate_of_ge hx)
      H.strip (le_of_lt hang) hpot hZ (by rw [pow_one] at hDsmall; exact hDsmall) ystar
  have hB := smoothBall_integrability (N := N) (ystar := ystar) (ℓ := ℓ) hε hlogpos ha₀ hv H
    hψ.toIsBallAngularCutoff hball
  have hρc := continuous_ballLocalRho hε.le N hψ.smooth.continuous hψ.nonneg H.smooth.continuous ystar
  have hmem : ∀ᵐ z ∂(volume.restrict (Ioc 0 rc)).prod μ, z.1 ∈ Ioc 0 rc := joined_ae_radius _
  have hρae : ∀ᵐ z ∂(volume.restrict (Ioc 0 rc)).prod μ,
      ballLocalRho ε N ψ ξ ystar z.1 z.2.2 ∈ Icc (1 / 2 : ℝ) 1 :=
    hmem.mono fun z hz => hrange.2 z.1 hz.2 z.2.2
  have hstripMeasure : ((volume.restrict (Ioc 0 rc)).prod μ).restrict (Icc 0 rc ×ˢ (univ : Set Z)) =
      (volume.restrict (Ioc 0 rc)).prod μ :=
    Measure.restrict_eq_self_of_ae_mem (hmem.mono fun _ h => ⟨⟨h.1.le, h.2⟩, mem_univ _⟩)
  have hmeas {k : ℝ × Z → ℝ} (hk : ContinuousOn k (Icc 0 rc ×ˢ univ)) :
      AEMeasurable k ((volume.restrict (Ioc 0 rc)).prod μ) := by
    rw [← hstripMeasure]
    exact hk.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hbase := integrable_actualBallEnergyDensity hε ha₀ hv H hball
    (joinedAngularArea (radialOuterRadius ε ℓ α))
  let d := joinedRegularAmplitude rc ξ q
  let b := actualBallCoefficients α v ξ
  let u := fun z : ℝ × Z => (g z.2).F z.1 0 / d z.1
  let Df := fun z : ℝ × Z => (g z.2).V z.1 0 / d z.1
  let fξ := fun z : ℝ × Z => ((g z.2).U z.1 0 / d z.1 - (b.s - b.s ^ 2 * v (ξ z.1)) * Df z -
    (Real.coth (ξ z.1) - b.B) * u z) / radialA α (v (ξ z.1))
  let G := fun z : ℝ × Z => ‖(g z.2).G z.1 0‖ / (|d z.1| * Real.sinh (ξ z.1))
  let e := fun z => fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2
  have hwi := integrable_density_of_base (s := e)
    (density := fun z : ℝ × Z => ballPhysicalDensity (radialOuterRadius ε ℓ α)
      (ballLocalRho ε N ψ ξ ystar z.1 z.2.2) (ξ z.1) (radialA α (v (ξ z.1))))
    hρc hρae (fun z => by unfold ballPhysicalDensity; ring) hbase
  have hfields : ∀ᵐ z ∂(volume.restrict (Ioc 0 rc)).prod μ,
      (g z.2).U z.1 0 = radialConjugationAmplitude α rc ξ z.1 * (radialA α (v (ξ z.1)) * fξ z +
        (b.s - b.s ^ 2 * v (ξ z.1)) * Df z + (Real.coth (ξ z.1) - b.B) * u z) ∧
      (g z.2).V z.1 0 = radialConjugationAmplitude α rc ξ z.1 * Df z ∧
      (g z.2).F z.1 0 = radialConjugationAmplitude α rc ξ z.1 * u z ∧
      ‖(g z.2).G z.1 0‖ = |radialConjugationAmplitude α rc ξ z.1| * Real.sinh (ξ z.1) * G z := by
    filter_upwards [hmem] with z hz
    rw [← actualClock_amplitude_eq hv H hz]
    have hd : d z.1 ≠ 0 := fun h => by
      have h' := (H.weight z.1 hz).1
      rw [show joinedRegularAmplitude rc ξ q z.1 = 0 from h, zero_pow two_ne_zero, mul_zero,
        zero_div, mul_zero] at h'
      exact (not_le_of_gt zero_lt_one) h'
    exact conjugated_jets (H.coefficient (ξ z.1)).2.1.ne' hd
      (Real.sinh_pos_iff.mpr (actualClock_pos H z.1 hz))
  have hbulk : Integrable (Function.uncurry fun r z => b.multiplierBulk (g z)
      (actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2) r 0) ((volume.restrict (Ioc 0 rc)).prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_smul_right]
    exact hB.bulk.smul_measure_nnreal
  have hslice (z : Z) {k : ℝ × Z → ℝ} (hk : ContinuousOn k (Icc 0 rc ×ˢ univ)) :
      ContinuousOn (fun r => k (r, z)) (Icc 0 δ) :=
    (joined_radial_slice hk z).mono (Icc_subset_Icc_right hδc)
  have hmain := integral_joinedActual_ball_energy_le (N := N) (v := v) (ψ := ψ) (u := u) (fξ := fξ)
    (Df := Df) (G := G) ystar g hε hε₁ hα.le hα₄ hSpos.ne' ha₀ hCρ hδ hδc hδ₁ H.zero hξδ hψ.nonneg
    H.hasDerivAt (fun r => (H.coefficient (ξ r)).2.1)
    (fun r hr => ⟨(H.coefficient (ξ r)).2.2, H.lower r hr, by
      have h := hv.bounds _ (actualClock_pos H r hr)
      rw [abs_of_pos h.1]
      linarith only [h.2, hα]⟩)
    (fun r hr => H.center r hr.1)
    (fun r hr y => actualClock_density_le hε.le hv H hψ.nonneg N ystar r hr y)
    (fun z => contDiffOn_one_of_interior hδ (hslice z hball.cont_F) (hslice z hball.cont_U)
      fun r hr => (hball.jet r ⟨hr.1, hr.2.trans hδc⟩ z.1 z.2).Fr)
    hball.center_F (fun r hr z => (hball.jet r ⟨hr.1, hr.2.le.trans hδc⟩ z.1 z.2).Fr)
    hwcont hwpos hwnear (fun r hr z => hbudget r hr z.2) hfields hwi hbulk
    ((hmeas hB.w_cont).mul ((hmeas hball.cont_U).pow_const 2))
    (((hmeas hB.w_cont).mul (((hmeas hball.cont_F).div
      measurable_fst.aemeasurable).pow_const 2)).indicator (measurable_fst measurableSet_Iic))
  refine ⟨hmain.1, ?_⟩
  have hcomp := joined_ball_unweighted_integral_le (R := radialOuterRadius ε ℓ α)
    (ξ := ξ ∘ Prod.fst) (A := fun z : ℝ × Z => radialA α (v (ξ z.1))) (e := e)
    hρc.measurable.aemeasurable
    (hρae.mono fun z hz => ⟨hz, (H.coefficient (ξ z.1)).2.1.le, by dsimp only [e]; positivity⟩) hwi
  exact hcomp.2.1.trans (mul_le_mul_of_nonneg_left hmain.2 zero_le_two)

end NLW
