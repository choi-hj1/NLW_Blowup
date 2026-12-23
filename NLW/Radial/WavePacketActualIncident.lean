module

public import NLW.Radial.JoinedLinearDefsWave
public import NLW.Radial.WavePacketActualRegion
public import NLW.Radial.WavePacketActualSeed

import all NLW.Radial.JoinedConeRemainder
import NLW.Radial.JoinedWavePremise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The properties of the large coefficient from its first approximation

(5.5) and (5.7), for the large coefficient in Lemma 6.2. The wave of a chart is the derivative of
the tapered incident waves `χ κ² qᵢ(κ, ε z, mᵢ·Θ + kᵢ·z - sᵢ x + φᵢ)` in the fast variable times
`-sᵢ`. Therefore the properties of `P₁` used in Section 5 follow from the comparison of `∂ₓ P₁` with
this sum in supremum and from the bounds of the scaled derivatives of `P₁`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The sum over the directions of the derivatives in `x` of the tapered incident waves
`χ κ² qᵢ(κ, ε z, mᵢ·Θ + kᵢ·z - sᵢ x + φᵢ)` at `y = (x, z)`, without the derivatives of the slow
variables. The torus coordinates `Θ` have period one. -/
@[expose] noncomputable def wavePacketIncidentSlope (N : ℕ) (Λ ε : ℝ) (lam : ℝ × ℝ → ℝ)
    (χ : Space → ℝ) (Θ : ℝ × ℝ) (y : Space) : ℝ :=
  ∑ i : AngularIndex N, -angularRadial N Λ i * (χ y * ((1 + ε * y 0) ^ 2 *
    deriv (fun w => incidentWave N Λ lam i
      (1 + ε * y 0, (ε * y 1, ε * y 2), w + angularOffset N i))
      (((angularLabel N i).1 : ℝ) * (2 * Real.pi * Θ.1) + ((angularLabel N i).2 : ℝ) *
        (2 * Real.pi * Θ.2) + ⟪waveShiftVector (angularRadial N Λ i) (angularWaveVector N Λ i).1
          (angularWaveVector N Λ i).2, y⟫_ℝ)))

/-- (5.5): the wave of a chart is the fast derivative of the incident waves. -/
theorem exists_wavePacketWave_incident {N : ℕ} {Λ : ℝ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ {ε : ℝ} {χ : Space → ℝ}, (∀ y, χ y ≠ 0 → 1 - δ ≤ 1 + ε * y 0) →
      ∀ (Θ : ℝ × ℝ) (y : Space),
        wavePacketWave N Λ (joinedConeAmplitude N Λ lam (wavePacketSlowChart ε) χ 0)
          ((↑Θ.1 : UnitAddCircle), (↑Θ.2 : UnitAddCircle)) y =
            (wavePacketIncidentSlope N Λ ε lam χ Θ y : ℂ) := by
  obtain ⟨δ, hδ, h⟩ := exists_incident_wave_family hΛ hN
  refine ⟨δ, hδ, fun lam hlam hr ε χ hχ Θ y => ?_⟩
  rw [wavePacketWave, wavePacketIncidentSlope, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL := wavePacketSlowChart_apply ε y
  by_cases h₀ : χ y = 0
  · rw [h₀, zero_mul, mul_zero, Complex.ofReal_zero, wavePacketDirectionWave]
    refine (tsum_congr fun l => ?_).trans tsum_zero
    have h₁ : joinedConeAmplitude N Λ lam (wavePacketSlowChart ε) χ 0 i l y = 0 := by
      rw [joinedConeAmplitude, h₀, Complex.ofReal_zero, zero_mul, mul_zero]
    rw [wavePacketTwist, h₁, mul_zero, mul_zero, zero_mul]
  · have hp : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have h₁ := (h lam hlam hr i).tsum_joinedActualWave_chartPrincipal
      (z := wavePacketSlowChart ε y) (by rw [hL]; exact hχ y h₀) (χ y) (2 * Real.pi * Θ.1)
      (2 * Real.pi * Θ.2) y
    simp only [mul_div_cancel_left₀ _ hp] at h₁
    rw [hL] at h₁
    refine Eq.trans (tsum_congr fun l => ?_) h₁
    have h₂ : joinedConeAmplitude N Λ lam (wavePacketSlowChart ε) χ 0 i l y =
        ((χ y * (1 + ε * y 0) ^ 2 : ℝ) : ℂ) * joinedActualWaveIncidentHarmonic N Λ lam i l.1
          (1 + ε * y 0, (ε * y 1, ε * y 2)) := by
      have h₃ : ballTimeCharacter (l.1 • angularLabel N i) 0 = 1 := by
        simp [ballTimeCharacter_apply]
      rw [joinedConeAmplitude, h₃, one_mul, hL]
      push_cast
      ring
    rw [wavePacketTwist, h₂, wavePacketFrequency]
    ring

/-- (5.6) and (5.7), as in Lemma 6.2: the properties of the large coefficient used in the linear
theory. The constants `D` and `G` of the class depend on `N`, `Λ`, the common bounds `B` of the
derivatives of the envelopes and the common bound `A` of the tapers. The centers of the charts are
separated by `20 D / J`, and a chart may contain any number of packets. The hypotheses on `P₁` are
the bounds of its scaled derivatives with its support, and (5.7) for the undifferentiated function
`∂ₓ P₁` in supremum with the error `rest ε^(3/2)`. They are not proved here. -/
theorem exists_isWave_of_incident {N : ℕ} {Λ : ℝ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ B : ℕ → ℝ, (∀ m, 0 ≤ B m) → ∀ {A C₁ rest : ℝ}, 0 ≤ A → 0 ≤ C₁ → 0 ≤ rest →
      ∃ w : JoinedWaveClass N, w.C₁ = C₁ ∧ w.rest = rest ∧ ∀ (m : ℕ) (q : JoinedParams),
        q.ε ^ (1 / 8 : ℝ) < δ → q.ε ^ (1 / 8 : ℝ) ≤ 1 / 2 → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
        ∀ {n : ℕ} (center : Fin n → UnitSphere) (lam : Fin n → ℝ × ℝ → ℝ)
          (χ : Fin n → Space → ℝ),
        (Pairwise fun i j => 20 * (q.chartRadius / q.S) ≤ dist (center i) (center j)) →
        (∀ i, IsWavePacketEnvelope B (lam i)) →
        (∀ i, IsWavePacketTaper A q.ε q.K q.chartRadius (χ i)) →
        ∀ P₁ : Smooth, P₁ ∈ smallPeriodic →
        JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure none) P₁ →
        (∀ (x : ℝ) (Θ : ℝ × ℝ) (y : UnitSphere),
          |(joinedSmoothRadial P₁ : Outer → ℝ) (x, Θ, y) - q.ε * ∑ i,
            (wavePacketRegion (center i) q.S (6 * q.chartRadius)).indicator (fun y =>
              wavePacketIncidentSlope N Λ q.ε (lam i) (χ i) Θ
                (wavePacketCoordinates (center i) q.S (y, x))) y| ≤ rest * q.ε ^ (3 / 2 : ℝ)) →
        q.IsWave m joinedConePrincipalConstant w P₁ := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_wavePacketAtlas_incident hN hΛ
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_wavePacketWave_incident hN hΛ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun B hB A C₁ rest hA hC₁ hrest => ?_⟩
  obtain ⟨D, hD, G, hG, h⟩ := h₁ B hB A hA
  refine ⟨⟨Λ, D, G, C₁, rest, by linarith only [hΛ], hD, hG, hC₁, hrest⟩, rfl, rfl, ?_⟩
  intro m q hεδ hε₂ hΩ n center lam χ hsep henv hχ P₁ hper hlarge hP
  have hε := q.eps_pos
  have hd : 0 < q.chartRadius := Real.rpow_pos_of_pos hε _
  have hdη : q.chartRadius⁻¹ ≤ q.ε ^ (7 / 8 : ℝ) := by
    rw [JoinedParams.chartRadius, ← Real.rpow_neg hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε q.eps_lt_one.le (by norm_num)
  obtain ⟨X, hXc, hXa⟩ := h ⟨hε, q.eps_lt_one.le⟩ (hεδ.trans_le (min_le_left _ _)) hε₂
    q.one_le_K hd hdη center lam χ
    (fun i j hij => disjoint_wavePacketRegion q.S_pos hd (hsep hij)) henv hχ
  refine ⟨hΩ, hper, hlarge, n, X, fun x Θ y => ?_⟩
  refine le_trans (le_of_eq ?_) (hP x Θ y)
  refine congrArg (fun t => |_ - q.ε * t|) (Finset.sum_congr rfl fun i _ => ?_)
  rw [hXc]
  refine congrArg (fun f => (wavePacketRegion (center i) q.S (6 * q.chartRadius)).indicator f y)
    (funext fun y' => ?_)
  rw [hXa, h₂ (lam i) (henv i).smooth (henv i).mem_Icc (fun v hv => ?_),
    Complex.ofReal_re]
  have h₃ := ((hχ i).support v (subset_tsupport _ hv)).1.1
  linarith only [h₃, hεδ, min_le_right δ₁ δ₂]

end NLW
