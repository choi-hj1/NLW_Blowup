module

public import NLW.Acoustic.VanishCloseOrderedLow
public import NLW.Acoustic.VanishCloseReadoutWindow
public import NLW.Acoustic.ConditionalFiniteTimeBlowup
public import NLW.Acoustic.GraphFullConeMargin
public import NLW.Acoustic.OddExponentParameter
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith

/-! # The limit-measure input from a face law

Proof of Proposition 8.1, for the sequences of Section 8.11, and Corollary 7.2.

* `graph_join_plateau_basic_false_of_supported_face`: basic normalized tests are impossible, for a
  face law which excludes sign measures with the support properties below.
* `graph_join_plateau_limit_measures_vanish_of_supported_face`: the limit-measure hypothesis from a
  face law which excludes sign measures carried by the faces and by unit directions over the
  closed ball of the tests. These three properties are proved for every extraction. The face law for
  the extractions and the exclusion are hypotheses.
* `three_quarters_le_graphTrialDensityRate_add`: the shift of the basic extraction is at least
  `3 / 4` if `0 ≤ δ` and `2 / (p - 1) ≤ 1 / 100`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

section Basic

/-- Step 1 of the proof of Theorem 5: basic normalized tests are impossible when every signed
extraction satisfies a face law which excludes sign measures with the proved support properties. -/
theorem graph_join_plateau_basic_false_of_supported_face
    {Face : (o d c : ℝ) → Measure (Carrier o) → Measure (Carrier o) → Prop}
    {outer δ c : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ)
    (hFace : ∀ p m : Measure (Carrier outer), IsFiniteMeasure p → IsFiniteMeasure m →
      (∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
      (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) → (∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ outer) →
      Face outer δ c p m → p = 0 ∧ m = 0)
    {h : ℕ → ℝ} (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (rate : Angles) (L₁ L₂ : ℝ)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ M)
    (htransport : GraphJoinPlateauBasicFaceLawInputs Face
      (δ := δ) (c := c) ho h v D rate L₁ L₂ Bcomp) :
    False := by
  have hlim := exists_graph_join_basic_signed_limit ho hδ hh hh₀ hv hb hz hD
    rate L₁ L₂ hκ hBcomp hell hsat
  have hzero (n : ℕ) (a : ℝ) (ha : a ≤ 0) (ξ : Space) :
      (scalarBracketFrequency ξ • scalarSpatialFourier (v n) (a, ξ) = 0) ∧
      (carrierP (fun t ↦ Real.smoothTransition (t - 1)) (carrierScale (h n) δ a) ξ •
        scalarSpatialFourier (scalarTransport (D n) (v n)) (a, ξ) = 0) :=
    graph_join_basic_signed_fields_zero_before (hv n) (hD n) (carrierScale (h n) δ) ha ξ
  obtain ⟨σ, μ, E, p, m, hσ, hE, hμ, _, _, _, hpair, hp, hm, hsplit, hmass, hd, _, hfaces⟩ :=
    GraphJoinMetricSignedLimit.exists_forward_two_scale_support hδ (fun n ↦ (hh n).1) hh₀
      (fun n a ha ξ ↦ (hzero n a ha ξ).1) (fun n a ha ξ ↦ (hzero n a ha ξ).2) hlim
  have hdirj (j : Fin 4) : ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1 := by
    let instVanishCloseOrderedEndpointFinite : IsFiniteMeasure (μ j) := hμ j
    exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (μ j)
      vanishClose_one_sub_sourceCutoff_zero (fun {_} hQ ↦ hpair j hQ)
  have hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1 := by
    rw [hsplit]
    exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hdirj 0, hdirj 1⟩) _
  have hball : ∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ outer :=
    ae_norm_le_of_basic_signed_limit ho hδ hh hh₀ hv hb hz hD rate L₁ L₂ Bcomp hsat hσ hμ hsplit
      (fun j {_} hf ↦ hpair j hf)
  obtain ⟨hp₀, hm₀⟩ := hFace p m hp hm hfaces hdir hball
    (htransport σ μ p m hσ hμ hp hm hsplit hd (fun j _ hf ↦ hpair j hf))
  rw [hp₀, hm₀, measureReal_zero_apply, add_zero] at hmass
  exact (ne_of_gt (half_pos hE)) hmass.symm

end Basic

section Endpoint

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Proof of Proposition 8.1, for the sequences of Section 8.11: the limit-measure hypothesis of the
enlarged plateau endpoint from a face law which excludes sign measures carried by the faces and by
unit directions over the closed ball of the tests, for shifts at least that of the basic extraction.
-/
theorem graph_join_plateau_limit_measures_vanish_of_supported_face
    {p : ℕ} (hp : 7 ≤ p) (ho : Odd p) {rate : Angles} {eG : G ≃L[ℝ] Slow}
    {eW : Y ≃L[ℝ] Wave} {L₁ L₂ δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 1 < r)
    {R ε : ℝ} (hε : 0 < ε) {base : Slow → ℝ} {η : ℝ} (hη : 0 < η)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    {Face : (o d c : ℝ) → Measure (Carrier o) → Measure (Carrier o) → Prop}
    (hFace : ∀ o c, graphTrialDensityRate p δ + 100 * δ ≤ c → ∀ p m : Measure (Carrier o),
      IsFiniteMeasure p → IsFiniteMeasure m →
      (∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) →
      (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) → (∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ o) →
      Face o δ c p m → p = 0 ∧ m = 0)
    (I : GraphJoinPlateauFaceLawVanishingInputs Face p rate eG eW L₁ L₂ δ hr R ε base η Bcomp) :
    GraphJoinPlateauLimitMeasuresVanish p rate eG eW L₁ L₂ δ hr R ε base η Bcomp := by
  intro M P g corr wave t₀ h₀ b μ hData ψ Φ q hq hqr B d W V F gm a outer houter c U residual
  have hI := I.trial M P g corr wave t₀ h₀ b μ hData
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hp' : 1 < p := by omega
  obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
    (c := c) (radius := r - (r - 1) / 8 + (r - 1) / 160) hp' ho rate eG eW base hData
    hδ hη hq hqr hw hε
  obtain ⟨J, _, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨κg, A, hκg, hA, hK, ⟨y₀, hy₀⟩, hmetric⟩ :=
    exists_graph_join_realized_rebased_metric_data rate eG eW base hData hη hq hqr hw hε
  have hcs := graph_join_basic_shift_sub_scale_pos hp hδ.le
  constructor
  · intro h u hs ht hres hz
    exfalso
    have hsmall := ht.eventually_lt_const (lt_min hcap (zero_lt_one : (0 : ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and (hres.eventually_lt_const zero_lt_one))
    let k (n : ℕ) := n + N
    have hk (n : ℕ) : N ≤ k n := Nat.le_add_left ..
    have hm (n : ℕ) : h (k n) ∈ Ioc (0 : ℝ) 1 :=
      ⟨(hs (k n)).1.1, ((hN (k n) (hk n)).1.trans_le (min_le_right _ _)).le⟩
    have ht' : Tendsto (h ∘ k) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N).mpr ht
    have hr' : Tendsto (fun n ↦ residual (h (k n)) (u (k n))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).mpr hres
    have hz' : Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u (k n)))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).mpr hz
    apply graph_join_plateau_basic_false_of_supported_face houter hδ.le (hFace outer c le_rfl)
      hm ht' (fun n ↦ (hs (k n)).2.2)
      (fun n ↦ (hs (k n)).2.1) hz' (D := fun n i ↦ B (h (k n)) i ∘ levelPhysicalCoordinates)
      (fun n i ↦ ((hcoeff (h (k n)) (hs (k n)).1).2.1 i).comp levelPhysicalCoordinates.contDiff)
      rate L₁ L₂ hκ hBcomp hell ?_ (hI.1 (h ∘ k) (u ∘ k) (fun n ↦ hs (k n)) ht' hr' hz')
    refine ⟨C * 2, fun n ↦ ?_⟩
    have hbound := (hsat (h (k n)) (hs (k n)).1
      ((hN (k n) (hk n)).1.trans_le (min_le_left _ _)) (u (k n))).1
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change adjointBracketNorm (levelCoordinateTest (u (k n))) + residual (h (k n)) (u (k n)) ≤ 2
    rw [(hs (k n)).2.1]
    linarith only [(hN (k n) (hk n)).2]
  · intro i S
    have hc₀ : 0 ≤ c := by linarith only [hcs, hδ]
    have hball := S.ae_norm_le_of_metric_bounds hδ hc₀ (fun h hh ↦ (hcoeff h hh).1)
      hK hy₀ hA hκg hmetric
    exact hFace outer S.cStar S.cStar_mem.1 S.μPlus S.μMinus S.isFiniteMeasure_plus
      S.isFiniteMeasure_minus S.ae_faces_sign S.vanishClose_ae_unit_direction hball (hI.2 i S)

/-- The shift of the basic extraction is at least `3 / 4` for exponents with small `2 / (p - 1)`. -/
theorem three_quarters_le_graphTrialDensityRate_add {p : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hα : 2 / ((p : ℝ) - 1) ≤ 1 / 100) :
    3 / 4 ≤ graphTrialDensityRate p δ + 100 * δ := by
  unfold graphTrialDensityRate
  have h := mul_le_mul_of_nonneg_right hα hδ
  linarith only [h, hα, hδ]

end Endpoint

end NLW
