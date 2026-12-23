module

public import NLW.Acoustic.VanishCloseMeasureTransportSignedLimit

import all NLW.Scalar.AdjointCoercivity
import NLW.Acoustic.VanishCloseFixedRowsFailure
import NLW.Acoustic.VanishCloseMeasureTransportCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two pairs along a sequence with a metric root

Section 8.11 and Lemma 8.10. The limits of the displacement and the velocity are determined by the
measures of the metric root at covectors above a bound `β`: the weights are the powers `ρ ^ (-2)`
and `ρ ^ (-1)` of the ratio of the limiting metric. The level of the cutoff of the velocity does not
enter if it is small against `β`.

* `exists_lowActual_scaled_test`: powers of the covector in the tests.
* `MeasureTransportRootData.lowActual_compare`: the comparison of the measures of the two pairs.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The factor `(2 π |ζ|) ^ (-k)` in the integrals can be absorbed in the test. -/
theorem exists_lowActual_scaled_test {outer : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (k : ℕ)
    {F : PS × Space → ℝ} (hF : AssembleTest F) :
    ∃ F' : PS × Space → ℝ, AssembleTest F' ∧ tsupport F' ⊆ tsupport F ∧
      ∀ ν : Measure (Carrier outer), measureTransportIntegral B k F' ν = measureTransportIntegral B 0 F ν := by
  let q (x : PS × Space) : ℝ := (2 * Real.pi * ‖x.1.2.2‖) ^ k
  refine ⟨fun x ↦ q x * F x, hF.mul fun x hx ↦ ?_, tsupport_mul_subset_right (f := q), fun ν ↦ ?_⟩
  · have h₁ : ContDiffAt ℝ ∞ (fun x : PS × Space ↦ ‖x.1.2.2‖) x :=
      (contDiffAt_norm ℝ (hF.away x hx)).comp x contDiff_fst.snd.snd.contDiffAt
    exact (contDiffAt_const.mul h₁).pow k
  · unfold measureTransportIntegral
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [measureTransportDensity, pow_zero, div_one]
    by_cases hz : measureTransportCovector B x.val = 0
    · have h₀ : F (measureTransportPoint B x.val) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hF.away _ h hz
      rw [h₀, mul_zero, zero_div]
    · have hq : q (measureTransportPoint B x.val) ≠ 0 :=
        pow_ne_zero k (mul_ne_zero Real.two_pi_pos.ne' (norm_ne_zero_iff.mpr hz))
      change q (measureTransportPoint B x.val) * F (measureTransportPoint B x.val) /
        q (measureTransportPoint B x.val) = _
      exact mul_div_cancel_left₀ _ hq

variable {outer κ β₀ r δ β K₀ K K' : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {h : ℕ → ℝ}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
  {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} {v : ℕ → CT → ℂ} {μ μ' : Fin 4 → Measure (Carrier outer)}

/-- Lemma 8.10: above the covectors of length `β` the measures `μ'` of the displacement and of the
velocity with a cutoff at the level `η ≤ β / 4` have the integrals of the measures of the pair with
the metric root, with the weight `ρ ^ (-2)` for the position and `ρ ^ (-1)` for the current. -/
theorem MeasureTransportRootData.lowActual_compare
    (A : MeasureTransportRootData outer κ β₀ r δ B b h phase S D g v K₀ K μ) (ho : 0 < outer) (hβ : 0 < β)
    {η : ℝ} (hη : 0 < η) (hηβ : 4 * η ≤ β) {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    (A' : MeasureTransportSlow ho B (fun n ↦ carrierScale (h (τ n)) δ) (fun n ↦ phase (τ n)) (fun n ↦ h (τ n)) K'
        (fun n ↦ rowsBracketField (v (τ n)))
        (fun n ↦ vanishClosePositiveTransport η (carrierScale (h (τ n)) δ) (D (τ n)) (v (τ n))) μ')
    (w : ℕ → C(Carrier outer, ℝ))
    (hw : ∀ m x, w m x = (√(vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1))⁻¹ ^ m)
    {p m : Measure (Carrier outer)} (hp : IsFiniteMeasure p) (hm : IsFiniteMeasure m)
    (hpd : ∀ᵐ x ∂p, ‖x.val.2.2.1‖ = 1) (hmd : ∀ᵐ x ∂m, ‖x.val.2.2.1‖ = 1)
    (hs : p + (1 / 2 : ℝ≥0) • (μ 0 + μ 1) = m + (1 / 2 : ℝ≥0) • μ 3) {F : PS × Space → ℝ}
    (hF : AssembleTest F) (hFr : tsupport F ⊆ measureTransportRegion ho β) :
    measureTransportIntegral B 0 F (μ' 0) = measureTransportIntegral B 0 F (assembleFaceWeighted (μ 0) (w 2)) ∧
    measureTransportIntegral B 0 F (assembleFaceWeighted p (w 1) + (1 / 2 : ℝ≥0) • (μ' 0 + μ' 1)) =
      measureTransportIntegral B 0 F (assembleFaceWeighted m (w 1) + (1 / 2 : ℝ≥0) • μ' 3) := by
  have hB := A.frame
  have hS := A.slow ho
  have hsat : ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ K₀ := fun n ↦
    (lpNorm_carrierR_velocity_le (fun t ↦ scale_pos (A.scale_mem n).1 δ t)
      (A.coefficients.drift_smooth n) (A.test n).1 (A.test n).2.1).trans (A.velocity_le n)
  have l₁ := measureTransportLimits_of_forms (ho := ho) (B := B) hβ A.damping.le A.scale_mem hS.small
    hS.phase_measurable A.test A.coefficients.drift_smooth (fun n ↦ (A.basic_le 1 n).1) ⟨K₀, hsat⟩
    (ν₀ := assembleFaceWeighted (μ 0) (w 2)) (νP := assembleFaceWeighted p (w 1))
    (νM := assembleFaceWeighted m (w 1)) fun {F} hF hFr ↦ A.tendsto_basic ho hβ hF hFr w hw hp hm hpd hmd hs
  have f₀ := A'.finite 0
  have f₁ := A'.finite 1
  have f₃ := A'.finite 3
  have l₂ := A'.transportLimits hB.pos hB.smooth hB.lower A.damping.le hη hηβ (fun n ↦ A.scale_mem (τ n))
    (fun n ↦ A.test (τ n)) (fun n ↦ A.coefficients.drift_smooth (τ n)) ⟨K₀, fun n ↦ hsat (τ n)⟩
    (p := (1 / 2 : ℝ≥0) • μ' 3) (m := (1 / 2 : ℝ≥0) • (μ' 0 + μ' 1)) inferInstance inferInstance (add_comm _ _)
  have g₁ := isFiniteMeasure_assembleFaceWeighted p (w 1)
  have g₂ := isFiniteMeasure_assembleFaceWeighted m (w 1)
  constructor
  · obtain ⟨F', hF', hFs, he⟩ := exists_lowActual_scaled_test (outer := outer) (B := B) 2 hF
    rw [← he, ← he]
    exact tendsto_nhds_unique (l₂.position hF' (hFs.trans hFr)) ((l₁.position hF' (hFs.trans hFr)).comp hτ)
  · obtain ⟨F', hF', hFs, he⟩ := exists_lowActual_scaled_test (outer := outer) (B := B) 1 hF
    have h₁ := tendsto_nhds_unique (l₂.current hF' (hFs.trans hFr)) ((l₁.current hF' (hFs.trans hFr)).comp hτ)
    rw [he, he, he, he] at h₁
    obtain ⟨M, hM⟩ := hF.compact.exists_bound_of_continuous hF.smooth.continuous
    have hi (ν : Measure (Carrier outer)) [IsFiniteMeasure ν] :
        Integrable (fun x : Carrier outer ↦ measureTransportDensity B 0 F x.val)
          (ν.restrict (graphJoinFiniteLogFace outer)) :=
      integrable_measureTransport_face hB.smooth.continuous hβ 0 hF.smooth.continuous
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ (hFr h).1.not_ge hx) hM
    have hadd (ν ν' : Measure (Carrier outer)) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] :
        measureTransportIntegral B 0 F (ν + ν') =
          measureTransportIntegral B 0 F ν + measureTransportIntegral B 0 F ν' := by
      unfold measureTransportIntegral
      rw [Measure.restrict_add]
      exact integral_add_measure (hi ν) (hi ν')
    rw [hadd (assembleFaceWeighted p (w 1)) ((1 / 2 : ℝ≥0) • (μ' 0 + μ' 1)),
      hadd (assembleFaceWeighted m (w 1)) ((1 / 2 : ℝ≥0) • μ' 3)]
    linarith only [h₁]

end NLW
