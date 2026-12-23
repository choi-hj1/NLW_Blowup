module

public import NLW.Radial.WavePacketActualAtlas
public import NLW.Radial.WavePacketActualEnvelope
public import NLW.Radial.WavePacketActualSupport

import all NLW.Radial.JoinedIncidentTaper
import all NLW.Radial.JoinedConeRemainder
import NLW.Radial.JoinedWavePremise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The charts of the incident waves of Lemma 6.2

Lemma 6.2 (the large coefficient). The functions `χ(κ) χ_K(κ) κ² qᵢ(κ, ε z, ·)`, with the spatial
taper of the chart, give the charts, the amplitudes and the cutoffs which are used in the wave test,
under the hypotheses of `exists_wavePacketAtlas_incident` (envelopes, tapers and disjoint regions
are assumed). The constants depend on `N`, `Λ` and common bounds of the derivatives of the
envelopes, and not on `ε`, the number of the packets or the number of the charts.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- The slow coordinates `(κ, y) = (1 + ε x, ε z)` of a chart. -/
noncomputable def wavePacketSlowChart (ε : ℝ) : Space →ᴬ[ℝ] ProfilePoint :=
  joinedIncidentAffine ((ε • joinedIncidentCoordCLM 0).prod
    ((ε • joinedIncidentCoordCLM 1).prod (ε • joinedIncidentCoordCLM 2))) (1, (0, 0))

theorem wavePacketSlowChart_apply (ε : ℝ) (y : Space) :
    wavePacketSlowChart ε y = (1 + ε * y 0, (ε * y 1, ε * y 2)) := by
  simp only [wavePacketSlowChart, joinedIncidentAffine_apply, ContinuousLinearMap.prod_apply,
    smul_apply, smul_eq_mul, joinedIncidentCoordCLM_apply]
  exact Prod.ext (add_comm _ _) (Prod.ext (add_zero _) (add_zero _))

theorem norm_wavePacketSlowChart_contLinear_le {ε : ℝ} (hε : 0 ≤ ε) :
    ‖(wavePacketSlowChart ε).contLinear‖ ≤ ε := by
  rw [wavePacketSlowChart, joinedIncidentAffine_contLinear]
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun y => ?_
  have h (i : Fin 3) : ‖(ε • joinedIncidentCoordCLM i) y‖ ≤ ε * ‖y‖ := by
    rw [smul_apply, joinedIncidentCoordCLM_apply, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) hε
  exact max_le (h 0) (max_le (h 1) (h 2))

variable {N : ℕ} {Λ : ℝ}

/-- Lemma 6.2, (5.6) and (5.7): the tapered incident waves over charts form a `WavePacketAtlas`:
their amplitudes satisfy `IsWavePacketAmplitude`, the chart cutoffs satisfy `IsWavePacketCutoff` and
are one where an amplitude is nonzero, and the radial support of the cutoffs lies in `(-(3/4)/ε,
(3K/4 - 1)/ε)`. Assumed are `56033280 ≤ N`, `4 ≤ Λ`, envelopes with the bounds `B`, tapers with the
bound `A`, and disjointness of the regions of radius `6d`. The chart geometry needed later by the
wave test (`12 d ≤ R`, `1 ≤ d` and the metric smallness `(1 + d)² / R² ≤ ε^(7/8)`) is not assumed or
proved here. The constants `D` and `G` are chosen after `N`, `Λ`, the common bounds `B` of the
envelopes and `A` of the tapers, and before `ε`, `K`, the scaled chart radius `d`, the radius `R` of
the sphere, the charts, the envelopes and the tapers. The number `δ > 0` is a threshold for
`ε^(1/8)` depending on `N`, `Λ`; it is not the damping parameter. The remaining hypotheses are `0 <
ε ≤ 1`, `ε^(1/8) < δ`, `ε^(1/8) ≤ 1/2`, `1 ≤ K`, `0 < d` and `1 / d ≤ ε ^ (7/8)`. A taper is
provided by `exists_isWavePacketTaper`. -/
theorem exists_wavePacketAtlas_incident (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ B : ℕ → ℝ, (∀ m, 0 ≤ B m) → ∀ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∃ G ≥ (1 : ℝ),
      ∀ {ε K d R : ℝ}, ε ∈ Ioc (0 : ℝ) 1 → ε ^ (1 / 8 : ℝ) < δ → ε ^ (1 / 8 : ℝ) ≤ 1 / 2 → 1 ≤ K →
        0 < d → d⁻¹ ≤ ε ^ (7 / 8 : ℝ) → ∀ {ι : Type*} (center : ι → UnitSphere)
        (lam : ι → ℝ × ℝ → ℝ) (χ : ι → Space → ℝ), (Pairwise fun i j => Disjoint
          (wavePacketRegion (center i) R (6 * d)) (wavePacketRegion (center j) R (6 * d))) →
        (∀ i, IsWavePacketEnvelope B (lam i)) → (∀ i, IsWavePacketTaper A ε K d (χ i)) →
        ∃ X : WavePacketAtlas ι N Λ D joinedConePrincipalConstant G (ε ^ (7 / 8 : ℝ)) d R
          (Ioo (-(3 / 4) / ε) ((3 / 4 * K - 1) / ε)), X.center = center ∧
            X.amplitude = fun i =>
              joinedConeAmplitude N Λ (lam i) (wavePacketSlowChart ε) (χ i) 0 := by
  obtain ⟨δ, hδ, h⟩ := exists_isWavePacketAmplitude_cone hN hΛ
  obtain ⟨G, hG, hcut⟩ := exists_isWavePacketCutoff
  refine ⟨δ, hδ, fun B hB A hA => ?_⟩
  obtain ⟨D, hD, hamp⟩ := h B hB A hA
  refine ⟨D, hD, G, hG, ?_⟩
  intro ε K d R hε hεδ hε₂ hK hd hdη ι center lam χ hdis henv hχ
  have hK₀ := zero_lt_one.trans_le hK
  have hη : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε.1.le _
  have hη₁ : ε ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.1.le hε.2 (by norm_num)
  have hle : ε ≤ ε ^ (7 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num : (7 / 8 : ℝ) ≤ 1)
  refine ⟨{ center := center
            cutoff := fun _ => wavePacketChartCutoff ε K d
            amplitude := fun i =>
              joinedConeAmplitude N Λ (lam i) (wavePacketSlowChart ε) (χ i) 0
            disjoint := hdis
            isCutoff := fun _ => hcut hε hK hd hdη
            isAmplitude := fun i => hamp (lam i) (henv i) _ _ (hχ i).smooth
              ((hχ i).compact hε.1) (hχ i).bound (fun y hy => ?_) hη hη₁
              ((norm_wavePacketSlowChart_contLinear_le hε.1.le).trans hle) (hχ i).jets
            one := fun i j l y hy => ?_
            radial := fun _ y hy => ?_ }, rfl, rfl⟩
  · rw [wavePacketSlowChart_apply]
    change 1 - δ < 1 + ε * y 0
    linarith only [hεδ, ((hχ i).support y hy).1.1]
  · have hy₁ : y ∈ tsupport (χ i) := subset_tsupport _ fun h₀ => hy (by
      change _ * (((χ i y : ℝ) : ℂ) * _) = 0
      rw [h₀, Complex.ofReal_zero, zero_mul, mul_zero])
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (hχ i).support y hy₁
    exact wavePacketChartCutoff_eq_one hK₀ hd (by linarith only [h₁, hε₂]) h₂ h₃
  · obtain ⟨⟨h₁, h₂⟩, -⟩ := tsupport_wavePacketChartCutoff hK₀ hd y hy
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hε.1]
      linarith only [h₁, mul_comm ε (y 0)]
    · rw [lt_div_iff₀ hε.1]
      linarith only [h₂, hK₀, mul_comm ε (y 0)]

end NLW
