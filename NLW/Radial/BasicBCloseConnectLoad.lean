module

public import NLW.Radial.BasicBCloseConnectBall

import all NLW.Radial.BasicBCloseConnectPairing
import all NLW.Radial.BasicBCloseConnectBall
import all NLW.Radial.JoinedPhysicalIntegral
import all NLW.Radial.UnweightedJoinedEnergy
import NLW.Radial.JoinedPhysicalComparisons
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball source against the localized ball multiplier

Section 5.4, (5.40), the ball term. For the actual radial solution and every smooth conjugated ball
field, the pairing of the localized ball multiplier with a physical ball source is at most a
constant times `ε ^ (-817 / 32)`, the physical `L²` norm of the source and the square root of the
combined energy. The source is arbitrary, so the bound applies to the full source of the perturbed
equation.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- Section 5.2, (5.20): the upper density comparison with the localized weight of the actual clock.
-/
private theorem actualClock_density_upper {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} (hε : 0 ≤ ε)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : ∀ x, 0 ≤ ψ x) (N : ℕ) (ystar : UnitSphere) (r : ℝ) (hr : r ∈ Ioc 0 rc)
    (y : UnitSphere) :
    radialOuterRadius ε ℓ α ^ 2 *
      localizedBallWeight ε rc N ψ ξ (joinedClockRate ε (radialConjugationB α) ξ
        (fun s => radialA α (v (ξ s)))) ystar r y * radialConjugationAmplitude α rc ξ r ^ 2 /
          Real.sinh (ξ r) ^ 2 ≤ Cρ * ε ^ (1 / 64 : ℝ) * ballLocalRho ε N ψ ξ ystar r y := by
  have hρ : 0 ≤ ballLocalRho ε N ψ ξ ystar r y := by
    unfold ballLocalRho radialWeightRho radialWeightCutoff
    have := hψ (ξ r)
    positivity
  have h := mul_le_mul_of_nonneg_left (H.weight r hr).2 hρ
  rw [actualClock_amplitude_eq hv H hr] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (mul_comm _ _))
  simp only [localizedBallWeight, radialWeight, ballLocalRho, radialWeightRho, add_zero, inv_one,
    mul_one]
  ring

/-- Section 5.2: the conjugated ball jets are the physical jets times the actual conjugation
amplitude. -/
private theorem actualBall_fields {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ}
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (g : Z → BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3))) (area : NNReal) :
    let d := joinedRegularAmplitude rc ξ q
    let b := actualBallCoefficients α v ξ
    let u := fun z : ℝ × Z => (g z.2).F z.1 0 / d z.1
    let Df := fun z : ℝ × Z => (g z.2).V z.1 0 / d z.1
    let fξ := fun z : ℝ × Z => ((g z.2).U z.1 0 / d z.1 - (b.s - b.s ^ 2 * v (ξ z.1)) * Df z -
      (Real.coth (ξ z.1) - b.B) * u z) / radialA α (v (ξ z.1))
    ∀ᵐ z ∂(volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure),
      (g z.2).U z.1 0 = radialConjugationAmplitude α rc ξ z.1 * (radialA α (v (ξ z.1)) * fξ z +
        (b.s - b.s ^ 2 * v (ξ z.1)) * Df z + (Real.coth (ξ z.1) - b.B) * u z) ∧
      (g z.2).V z.1 0 = radialConjugationAmplitude α rc ξ z.1 * Df z ∧
      (g z.2).F z.1 0 = radialConjugationAmplitude α rc ξ z.1 * u z := by
  intro d b u Df fξ
  filter_upwards [joined_ae_radius (area • outerTransverseMeasure)] with z hz
  rw [← actualClock_amplitude_eq hv H hz]
  have hd : d z.1 ≠ 0 := fun h => by
    have h' := (H.weight z.1 hz).1
    rw [show joinedRegularAmplitude rc ξ q z.1 = 0 from h, zero_pow two_ne_zero, mul_zero,
      zero_div, mul_zero] at h'
    exact (not_le_of_gt zero_lt_one) h'
  have h := conjugated_jets (F := (g z.2).F z.1 0) (V := (g z.2).V z.1 0)
    (X := (g z.2).U z.1 0) (s := b.s) (v := v (ξ z.1)) (B := Real.coth (ξ z.1) - b.B) (g := 0)
    (H.coefficient (ξ z.1)).2.1.ne' hd (Real.sinh_pos_iff.mpr (actualClock_pos H z.1 hz))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Section 5.4: the enlarged constant absorbs the loss of the unweighted energy. -/
private theorem load_constant_le {C D ε Ib : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hD : 2 * C ≤ D)
    (hIb : 0 ≤ Ib) :
    2 * ((32 * (C / ε ^ 8) ^ 3) ^ 2 * Ib) ≤ (32 * (D / ε ^ 8) ^ 3) ^ 2 * Ib := by
  have h₁ : 2 * (C / ε ^ 8) ≤ D / ε ^ 8 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hD (pow_nonneg hε.le _)
  have h₀ : 0 ≤ C / ε ^ 8 := div_nonneg hC (pow_nonneg hε.le _)
  have h₂ : (32 * (2 * (C / ε ^ 8)) ^ 3) ^ 2 ≤ (32 * (D / ε ^ 8) ^ 3) ^ 2 := by gcongr
  have h₃ := mul_le_mul_of_nonneg_right h₂ hIb
  have h₄ : 0 ≤ (32 * (C / ε ^ 8) ^ 3) ^ 2 * Ib := mul_nonneg (sq_nonneg _) hIb
  have h₅ : (32 * (2 * (C / ε ^ 8)) ^ 3) ^ 2 * Ib = 64 * ((32 * (C / ε ^ 8) ^ 3) ^ 2 * Ib) := by
    ring
  linarith only [h₃, h₄, h₅]

/-- Section 5.4: passing from the unweighted to the localized density. -/
private theorem weighted_le_unweighted {ν : Measure (ℝ × Z)} {ρ density dens : ℝ × Z → ℝ}
    (hρ : Continuous ρ) (hρ₁ : ∀ᵐ z ∂ν, ρ z ∈ Icc (1 / 2 : ℝ) 1)
    (hd : ∀ z, dens z = ρ z * density z) (hd₀ : ∀ z, 0 ≤ density z) {s : ℝ × Z → ℝ}
    (hs : ∀ z, 0 ≤ s z) (hi : Integrable (fun z => density z * s z) ν) :
    Integrable (fun z => dens z * s z) ν ∧
      (∫ z, dens z * s z ∂ν) ≤ ∫ z, density z * s z ∂ν := by
  have hw := integrable_density_of_base hρ hρ₁ hd hi
  refine ⟨hw, integral_mono_ae hw hi ?_⟩
  filter_upwards [hρ₁] with z hz
  change dens z * s z ≤ density z * s z
  rw [hd, mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (hd₀ z) (hs z)) hz.2

private theorem aemeasurable_strip {rc : ℝ} {area : NNReal} {k : ℝ × Z → ℝ}
    (hk : ContinuousOn k (Icc 0 rc ×ˢ univ)) :
    AEMeasurable k ((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure)) := by
  have hmem := joined_ae_radius (rc := rc) (area • outerTransverseMeasure)
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Icc 0 rc ×ˢ (univ : Set Z))
    (hmem.mono fun _ h => ⟨⟨h.1.le, h.2⟩, mem_univ _⟩)]
  exact hk.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)

/-- The multiplier of continuous jets with continuous weights is measurable. -/
private theorem aemeasurable_multiplier {rc : ℝ} {area : NNReal}
    {f : Z → BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3))}
    {p : Z → BallWeights (EuclideanSpace ℝ (Fin 3 × Fin 3))}
    (ha : Continuous (fun z : ℝ × Z => (p z.2).a z.1))
    (hw : ContinuousOn (fun z : ℝ × Z => (p z.2).w z.1) (Icc 0 rc ×ˢ univ))
    (hF : ContinuousOn (fun z : ℝ × Z => (f z.2).F z.1 0) (Icc 0 rc ×ˢ univ))
    (hU : ContinuousOn (fun z : ℝ × Z => (f z.2).U z.1 0) (Icc 0 rc ×ˢ univ))
    (hV : ContinuousOn (fun z : ℝ × Z => (f z.2).V z.1 0) (Icc 0 rc ×ˢ univ)) :
    AEMeasurable (fun z : ℝ × Z => ballMultiplier (f z.2) (p z.2) z.1 0)
      ((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure)) := by
  unfold ballMultiplier
  exact aemeasurable_strip ((ha.continuousOn.mul hU).add (hw.mul (hV.sub hF)))

private theorem continuous_actualBallWeights_a (ε ℓ α : ℝ) (v ξ : ℝ → ℝ) (rc : ℝ) (N : ℕ)
    (ψ : ℝ → ℝ) (ystar : UnitSphere) :
    Continuous (fun z : ℝ × Z => (actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2.2).a z.1) := by
  have h : Continuous (fun z : ℝ × Space => localizedBallRadialWeight ε
      ((radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc) rc (ξ rc) N
      (ystar : Space) z.1 z.2) := (contDiff_localizedBallRadialWeight_joint _ _ _ _ _ _).continuous
  have h' : Continuous (fun z : ℝ × Z => (z.1, (z.2.2 : Space))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have h'' := h.comp h'
  simp only [Function.comp_def] at h''
  simp only [actualBallWeights, ballAngularWeights]
  exact h''

/-- Section 5.4: the measurability of the conjugation amplitude. -/
private theorem aemeasurable_amplitude {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ}
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (area : NNReal) :
    AEMeasurable (fun z : ℝ × Z => radialConjugationAmplitude α rc ξ z.1)
      ((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure)) := by
  have hd : Continuous (joinedRegularAmplitude rc ξ q) :=
    (contDiff_joinedRegularAmplitude H.smooth H.remainder_smooth).continuous
  have hdm : AEMeasurable (fun z : ℝ × Z => joinedRegularAmplitude rc ξ q z.1)
      ((volume.restrict (Ioc 0 rc)).prod (area • outerTransverseMeasure)) :=
    (hd.measurable.comp measurable_fst).aemeasurable
  refine hdm.congr ?_
  filter_upwards [joined_ae_radius (rc := rc) (area • outerTransverseMeasure)] with z hz
  exact actualClock_amplitude_eq hv H hz

/-- Section 5.4: the measurability of the localized physical density. -/
private theorem measurable_density {A ξ : ℝ → ℝ} {ρ : ℝ × Z → ℝ} (hρ : Continuous ρ)
    (hA : Continuous A) (hξ : Continuous ξ) (S : ℝ) :
    Measurable (fun z : ℝ × Z => ballPhysicalDensity S (ρ z) (ξ z.1) (A z.1)) := by
  have h₁ : Measurable (fun z : ℝ × Z => Real.sinh (ξ z.1) ^ 2) :=
    ((Real.continuous_sinh.comp hξ).measurable.comp measurable_fst).pow_const 2
  have h₂ : Measurable (fun z : ℝ × Z => A z.1) := hA.measurable.comp measurable_fst
  have h₃ : Measurable (fun z : ℝ × Z => ρ z * Real.sinh (ξ z.1) ^ 2 * A z.1 / S ^ 2) :=
    ((hρ.measurable.mul h₁).mul h₂).div_const _
  exact h₃

/-- Section 5.4, (5.40), the ball term at a fixed small `ε`, from the energy comparison and the
range of the localization density. -/
private theorem load_fixed {ε ℓ α a₀ Cρ rc c₀ D L Ib Ix : ℝ} {v ξ q ψ : ℝ → ℝ} {Ω : ℝ × ℝ}
    {N : ℕ} {ystar : UnitSphere} {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hlog : 0 < Real.log ε⁻¹) (hα : 0 < α) (hα₄ : α ≤ 1 / 4) (ha₀ : 0 < a₀)
    (hc₀ : 0 < c₀) (hD : 0 < D) (hCρD : Cρ ≤ D)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : IsControlledBallCutoff ψ L) (hball : IsSmoothBallField rc Ω Fb Ub Vb)
    (hPc : c₀ * ε ^ 2 ≤
      (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc) (hIx : 0 ≤ Ix) :
    let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
    let μ := joinedAngularArea (radialOuterRadius ε ℓ α) • outerTransverseMeasure
    let ν := (volume.restrict (Ioc 0 rc)).prod μ
    let p := fun z : Z => actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2
    let density := fun z : ℝ × Z => ballPhysicalDensity (radialOuterRadius ε ℓ α) 1 (ξ z.1)
      (radialA α (v (ξ z.1)))
    (∀ᵐ z ∂ν, ballLocalRho ε N ψ ξ ystar z.1 z.2.2 ∈ Icc (1 / 2 : ℝ) 1) →
    (∫ z, actualBallEnergyDensity ε ℓ α v ξ q rc g z ∂ν) ≤
      (32 * ((32 + Real.exp 2 + a₀⁻¹ + D) / ε ^ 8) ^ 3) ^ 2 * Ib →
    ∀ {source : ℝ × Z → ℝ}, AEMeasurable source ν →
      Integrable (fun z => density z * source z ^ 2) ν →
      Integrable (fun z => radialConjugationAmplitude α rc ξ z.1 * radialA α (v (ξ z.1)) *
          ballMultiplier (g z.2) (p z.2) z.1 0 * source z) ν ∧
      |∫ z, radialConjugationAmplitude α rc ξ z.1 * radialA α (v (ξ z.1)) *
          ballMultiplier (g z.2) (p z.2) z.1 0 * source z ∂ν| ≤
        32 * D * √3 * (9 * (2 * c₀)⁻¹ + 1) * (32 + Real.exp 2 + a₀⁻¹ + D) ^ 3 *
          ε ^ (-817 / 32 : ℝ) * √(∫ z, density z * source z ^ 2 ∂ν) *
            ((√ε)⁻¹ * √(Ib + Ix)) := by
  intro g μ ν p density hρae hE source hsource hsrc
  have hSpos : 0 < radialOuterRadius ε ℓ α :=
    div_pos (Real.sinh_pos_iff.mpr H.unit_radius_pos) hε
  have hγ := contDiff_joinedClockRate (ε := ε) (B := radialConjugationB α) H.smooth
    (H.contDiff_jacobian hv)
  have hA : Continuous (fun r => radialA α (v (ξ r))) := (H.contDiff_jacobian hv).continuous
  have hdm := aemeasurable_amplitude hv H (joinedAngularArea (radialOuterRadius ε ℓ α))
  have hAm : AEMeasurable (fun z : ℝ × Z => radialA α (v (ξ z.1))) ν :=
    (hA.measurable.comp measurable_fst).aemeasurable
  have hdensm := (measurable_density (continuous_ballLocalRho hε.le N hψ.smooth.continuous
    hψ.nonneg H.smooth.continuous ystar) hA H.smooth.continuous
      (radialOuterRadius ε ℓ α)).aemeasurable (μ := ν)
  have hm := aemeasurable_multiplier (area := joinedAngularArea (radialOuterRadius ε ℓ α))
    (f := g) (p := p) (continuous_actualBallWeights_a ε ℓ α v ξ rc N ψ ystar)
    (smoothBall_integrability (N := N) (ystar := ystar) (ℓ := ℓ) hε hlog ha₀ hv H
      hψ.toIsBallAngularCutoff hball).w_cont hball.cont_F hball.cont_U hball.cont_V
  have hle {s : ℝ × Z → ℝ} (hs : ∀ z, 0 ≤ s z) (hi : Integrable (fun z => density z * s z) ν) :=
    weighted_le_unweighted
      (dens := fun z : ℝ × Z => ballPhysicalDensity (radialOuterRadius ε ℓ α)
        (ballLocalRho ε N ψ ξ ystar z.1 z.2.2) (ξ z.1) (radialA α (v (ξ z.1))))
      (continuous_ballLocalRho hε.le N hψ.smooth.continuous hψ.nonneg H.smooth.continuous ystar)
      hρae (fun z => by unfold ballPhysicalDensity; ring)
      (fun z => div_nonneg (mul_nonneg (mul_nonneg zero_le_one (sq_nonneg _))
        (H.coefficient (ξ z.1)).2.1.le) (sq_nonneg _)) hs hi
  let d := joinedRegularAmplitude rc ξ q
  let b := actualBallCoefficients α v ξ
  let u := fun z : ℝ × Z => (g z.2).F z.1 0 / d z.1
  let Df := fun z : ℝ × Z => (g z.2).V z.1 0 / d z.1
  let fξ := fun z : ℝ × Z => ((g z.2).U z.1 0 / d z.1 - (b.s - b.s ^ 2 * v (ξ z.1)) * Df z -
    (Real.coth (ξ z.1) - b.B) * u z) / radialA α (v (ξ z.1))
  let G := fun z : ℝ × Z => ‖(g z.2).G z.1 0‖ / (|d z.1| * Real.sinh (ξ z.1))
  obtain ⟨hEi, hEle⟩ := hle (s := fun z => fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    (fun z => by positivity) (integrable_actualBallEnergyDensity hε ha₀ hv H hball _)
  obtain ⟨hSi, hSle⟩ := hle (s := fun z => source z ^ 2) (fun z => sq_nonneg _) hsrc
  have hload := (abs_integral_joinedActual_physical_ball_load_le (N := N) (v := v) (ξ := ξ)
    (ψ := ψ) (rc := rc) (c₀ := c₀) (Ib := Ib) (source := source) (u := u) (fξ := fξ) (Df := Df)
    (G := G) ystar g hε hε₁ hα.le hα₄ hSpos.ne' hD hc₀ ha₀ hIx hψ.nonneg
    (fun r hr => ⟨actualClock_pos H r hr, (H.coefficient (ξ r)).2.1, (H.coefficient (ξ r)).2.2, by
      have h := hv.bounds _ (actualClock_pos H r hr)
      rw [abs_of_pos h.1]
      linarith only [h.2, hα]⟩)
    (fun r hr y => (actualClock_density_upper hε.le hv H hψ.nonneg N ystar r hr y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCρD (Real.rpow_nonneg hε.le _))
        (inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg
          (mul_nonneg (pow_nonneg hε.le _) (sq_nonneg _))
          (mul_nonneg (hψ.nonneg _) (Real.exp_nonneg _)))))))
    (joinedActual_ball_cutoff_bounds (ℓ := ℓ) (v := v) (N := N) ystar hε hε₁ hα.le hα₄ hc₀
      H.strictMono.monotone hψ.monotone hψ.nonneg (hψ.one _ H.two_le_seam) hγ.continuous
      H.rate_antitone (joinedClockRate_of_le (by rw [H.zero]; norm_num)) (sq_pos_of_pos hlog)
      (fun r hr h => le_trans (by norm_num) (H.strip r hr h).1) hPc)
    (actualBall_fields hv H g _) hdensm hdm hAm hm hsource hSi hEi (hEle.trans hE))
  refine ⟨hload.1, ?_⟩
  exact hload.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hSle) (by positivity)) (by positivity))

/-- Section 5.4, (5.40), the ball term for the actual radial solution. There is a constant such that
for all small `ε` and all large localization exponents, the localized ball multiplier of a smooth
conjugated field is integrable against any square integrable physical source, and the pairing is
bounded by the unweighted physical norm of the source and the combined energy. -/
theorem exists_eventually_smoothBall_load_le {ℓ a₀ Cρ L : ℝ} (hℓ : 0 < ℓ) (ha₀ : 0 < a₀)
    (hCρ : 0 < Cρ) {ψ : ℝ → ℝ} (hψ : IsControlledBallCutoff ψ L) :
    ∃ Cball : ℝ, 0 ≤ Cball ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {rc : ℝ} {ξ q : ℝ → ℝ}, IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc →
      ∀ ystar : UnitSphere, ∀ᶠ N : ℕ in atTop, ∀ (Ω : ℝ × ℝ)
        {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ}, IsSmoothBallField rc Ω Fb Ub Vb →
      let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
      let μ := joinedAngularArea (radialOuterRadius ε ℓ α) • outerTransverseMeasure
      let ν := (volume.restrict (Ioc 0 rc)).prod μ
      let p := fun z : Z => actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2
      let Ib := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierBulk (g z) (p z) r 0 ∂μ
      let density := fun z : ℝ × Z => ballPhysicalDensity (radialOuterRadius ε ℓ α) 1 (ξ z.1)
        (radialA α (v (ξ z.1)))
      ∀ {source : ℝ × Z → ℝ}, AEMeasurable source ν →
        Integrable (fun z => density z * source z ^ 2) ν → ∀ {Ix : ℝ}, 0 ≤ Ix →
        Integrable (fun z => joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
            ballMultiplier (g z.2) (p z.2) z.1 0 * source z) ν ∧
        |∫ z, joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
            ballMultiplier (g z.2) (p z.2) z.1 0 * source z ∂ν| ≤
          Cball * ε ^ (-817 / 32 : ℝ) * √(∫ z, density z * source z ^ 2 ∂ν) *
            ((√ε)⁻¹ * √(Ib + Ix)) := by
  let c₀ := min 1 (ℓ / 16)
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
  have hC : 0 < C := by positivity
  let D := 2 * C
  have hCρD : Cρ ≤ D := by
    have h₁ := Real.exp_pos 2
    have h₂ := inv_pos.mpr ha₀
    dsimp only [D, C]
    linarith only [h₁, h₂, hCρ]
  have hD : 0 < D := by positivity
  refine ⟨32 * D * √3 * (9 * (2 * c₀)⁻¹ + 1) * (32 + Real.exp 2 + a₀⁻¹ + D) ^ 3,
    by positivity, ?_⟩
  have hloglarge : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4 ≤ Real.log ε⁻¹ :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop 4
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_radialOuterCoefficients hℓ, hloglarge, eventually_smoothBall_energy_le hℓ ha₀ hCρ hψ]
    with ε hε hε₂ houter hlog henergy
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
  filter_upwards [henergy α hα hαsmall hround v hv H ystar,
    eventually_radial_joined_weights_mem_Icc (rc := rc) hε.le hεlt H.strictMono.monotone
      hψ.mem_Icc ystar] with N hN hrange
  intro Ω Fb Ub Vb hball g μ ν p Ib density source hsource hsrc Ix hIx
  obtain ⟨hIb, hIbE⟩ := hN Ω hball
  have hmem : ∀ᵐ z ∂ν, z.1 ∈ Ioc 0 rc := joined_ae_radius _
  have hDC : 2 * C ≤ 32 + Real.exp 2 + a₀⁻¹ + D := by
    have h₁ := Real.exp_pos 2
    have h₂ := inv_pos.mpr ha₀
    dsimp only [D]
    linarith only [h₁, h₂]
  have hload := load_fixed (N := N) (ystar := ystar) (Ib := Ib) hε hε₁ hlogpos hα hα₄ ha₀ hc₀ hD
    hCρD hv H hψ hball hPc hIx (hmem.mono fun z hz => hrange.2 z.1 hz.2 z.2.2)
    (hIbE.trans (load_constant_le hε hC.le hDC hIb)) hsource hsrc
  have hae : (fun z : ℝ × Z => joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
      ballMultiplier (g z.2) (p z.2) z.1 0 * source z) =ᵐ[ν] fun z =>
        radialConjugationAmplitude α rc ξ z.1 * radialA α (v (ξ z.1)) *
          ballMultiplier (g z.2) (p z.2) z.1 0 * source z := by
    filter_upwards [hmem] with z hz
    rw [actualClock_amplitude_eq hv H hz]
  exact ⟨hload.1.congr hae.symm, (congrArg abs (integral_congr_ae hae)).trans_le hload.2⟩

end NLW
