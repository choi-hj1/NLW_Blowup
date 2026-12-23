module

public import NLW.Acoustic.VanishCloseSignGaps
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Change of the comparison metric in the magnitude slots

Lemma 8.5 and step 1 of the proof of Proposition 8.1. The limit measures are extracted with a smooth
comparison metric `Bcomp` chosen before the trial: their magnitude slots record `h √(1 + ⟨Bcomp ξ,
ξ⟩)`. The ray field on the logarithmic face uses the length of the frozen graph metric `b`. These
two magnitudes differ unless `Bcomp` is the frozen metric, which has only finite regularity and
depends on the trial. The direction `ξ / |ξ|` is a slot of the carrier, so the ratio of the two
lengths is a function on the carrier. This module rescales both magnitude slots by this ratio and
states the weak laws for the image measures.

* `vanishCloseRescale`: the rescaling of the carrier. It preserves phase, position and direction,
  the face `k = ∞` and the logarithmic face, and multiplies finite magnitudes by the ratio
  (`graphJoinCompactMagnitude_vanishCloseRescale`).
* `GraphJoinPlateauComparedFace`: gap-window face data for the rescaled sign measures.
* `graph_join_plateau_basic_false_of_compared_face`: with these data, basic normalized tests are
  impossible. No limit-measure endpoint is stated here: a use has to keep the parameter order
  (threshold `M` numerical and fixed before `ε`, rounded odd exponent `p`, then `δ`).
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

section Rescale

/-- The quadratic form of a metric, extended to the closed unit ball of directions so that it
stays positive at the zero direction. -/
@[expose] def vanishCloseQuad (A : Space →L[ℝ] Space) (d : Space) : ℝ :=
  ⟪A d, d⟫_ℝ + (1 - ‖d‖ ^ 2)

theorem vanishCloseQuad_of_unit (A : Space →L[ℝ] Space) {d : Space} (hd : ‖d‖ = 1) :
    vanishCloseQuad A d = ⟪A d, d⟫_ℝ := by
  rw [vanishCloseQuad, hd]
  ring

/-- The ratio of the frozen graph length to the comparison length of the direction slot. -/
@[expose] def vanishCloseRatio {Rad : ℝ} (L : GraphJoinPlateauLimitSymbols Rad)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (x : WeylTestAmbient) : ℝ :=
  Real.sqrt (vanishCloseQuad (L.b (L.p₀, graphJoinChartPhase x.1, x.2.1)) x.2.2.1 /
    vanishCloseQuad (Bcomp (x.1, x.2.1)) x.2.2.1)

/-- The factor used in the rescaling: the ratio where it is positive, and one elsewhere. -/
@[expose] def vanishCloseFactor {Rad : ℝ} (L : GraphJoinPlateauLimitSymbols Rad)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (x : WeylTestAmbient) : ℝ :=
  if 0 < vanishCloseRatio L Bcomp x then vanishCloseRatio L Bcomp x else 1

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space)

theorem vanishCloseFactor_pos (x : WeylTestAmbient) : 0 < vanishCloseFactor L Bcomp x := by
  unfold vanishCloseFactor
  split_ifs with h
  exacts [h, one_pos]

/-- At unit directions over the carrier the factor is the ratio of the two lengths. -/
theorem vanishCloseFactor_eq {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) :
    vanishCloseFactor L Bcomp x.val = Real.sqrt
      (⟪L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ /
        ⟪Bcomp (x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ) := by
  have hmem : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  have h₁ := L.metric_pos _ (vanishClose_chartPhase_mem x) _ hmem.2.1 _
    (mem_sphere_zero_iff_norm.mpr hx)
  have h₂ : 0 < ⟪Bcomp (x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ := by
    have h := hell x.val.1 hmem.1 x.val.2.1 x.val.2.2.1
    rw [hx, one_pow, mul_one, real_inner_comm] at h
    exact hκ.trans_le h
  have hr : vanishCloseRatio L Bcomp x.val = Real.sqrt
      (⟪L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ /
        ⟪Bcomp (x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ) := by
    simp only [vanishCloseRatio, vanishCloseQuad_of_unit _ hx]
  rw [vanishCloseFactor, hr, ite_eq_left (Real.sqrt_pos.mpr (div_pos h₁ h₂))]

private theorem compare_scaleMul_mem {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    compactScaleMul s r ∈ Icc (0 : ℝ) 1 := by
  have hd := compactScaleMul_pos_denominator hs hr
  exact ⟨div_nonneg (mul_nonneg hs.1 hr.le) hd.le, (div_le_one hd).2 (by linarith only [hs.2])⟩

/-- Rescaling of the two magnitude slots of the carrier from the comparison metric to the frozen
graph metric. -/
@[expose] def vanishCloseRescale (x : Carrier outer) : Carrier outer :=
  ⟨(x.val.1, x.val.2.1, x.val.2.2.1,
      compactScaleMul x.val.2.2.2.1 (vanishCloseFactor L Bcomp x.val),
      compactScaleMul x.val.2.2.2.2 (vanishCloseFactor L Bcomp x.val)), by
    have h : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
    have hf := vanishCloseFactor_pos L Bcomp x.val
    exact ⟨h.1, h.2.1, h.2.2.1, compare_scaleMul_mem h.2.2.2.1 hf,
      compare_scaleMul_mem h.2.2.2.2 hf⟩⟩

theorem vanishCloseRescale_direction (x : Carrier outer) :
    (vanishCloseRescale L Bcomp x).val.2.2.1 = x.val.2.2.1 := rfl

/-- The rescaling preserves the union of the finite-scale and the logarithmic face. -/
theorem vanishCloseRescale_faces {x : Carrier outer}
    (hx : x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) :
    (vanishCloseRescale L Bcomp x).val.2.2.2.2 = 0 ∨
      (vanishCloseRescale L Bcomp x).val.2.2.2.1 = 1 := by
  have hf := vanishCloseFactor_pos L Bcomp x.val
  rcases hx with h | h
  · left
    change compactScaleMul x.val.2.2.2.2 _ = 0
    rw [h, compactScaleMul, zero_mul, zero_div]
  · right
    change compactScaleMul x.val.2.2.2.1 _ = 1
    rw [h, compactScaleMul, one_mul, sub_self, zero_add, div_self hf.ne']

/-- At finite magnitude the rescaling multiplies the magnitude by the factor. -/
theorem graphJoinCompactMagnitude_vanishCloseRescale {x : Carrier outer}
    (hx : x.val.2.2.2.1 < 1) :
    graphJoinCompactMagnitude (vanishCloseRescale L Bcomp x).val =
      vanishCloseFactor L Bcomp x.val * graphJoinCompactMagnitude x.val := by
  have h : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  have hd := (compactScaleMul_pos_denominator h.2.2.2.1 (vanishCloseFactor_pos L Bcomp x.val)).ne'
  have hu : 1 - x.val.2.2.2.1 ≠ 0 := (sub_pos.mpr hx).ne'
  change compactScaleMul x.val.2.2.2.1 (vanishCloseFactor L Bcomp x.val) /
    (1 - compactScaleMul x.val.2.2.2.1 (vanishCloseFactor L Bcomp x.val)) =
      vanishCloseFactor L Bcomp x.val * (x.val.2.2.2.1 / (1 - x.val.2.2.2.1))
  generalize vanishCloseFactor L Bcomp x.val = r at *
  generalize x.val.2.2.2.1 = u at *
  have hs : 1 - compactScaleMul u r = (1 - u) / (1 - u + u * r) := by
    rw [compactScaleMul, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  rw [hs, compactScaleMul, div_div_div_cancel_right₀ hd]
  ring

variable {Bcomp}

theorem measurable_vanishCloseRescale (hB : Continuous Bcomp) :
    Measurable (vanishCloseRescale L Bcomp) := by
  have hθ : Continuous fun x : WeylTestAmbient ↦ graphJoinChartPhase x.1 :=
    graphJoinChartPhaseCLM.continuous.comp continuous_fst
  have hd : Continuous fun x : WeylTestAmbient ↦ x.2.2.1 := continuous_snd.snd.fst
  have hq {A : WeylTestAmbient → Space →L[ℝ] Space} (hA : Continuous A) :
      Continuous fun x ↦ vanishCloseQuad (A x) x.2.2.1 :=
    ((hA.clm_apply hd).inner hd).add (continuous_const.sub (hd.norm.pow 2))
  have hb := hq (A := fun x ↦ L.b (L.p₀, graphJoinChartPhase x.1, x.2.1))
    (L.smooth_metric.continuous.comp
      (continuous_const.prodMk (hθ.prodMk continuous_snd.fst)))
  have hc := hq (A := fun x ↦ Bcomp (x.1, x.2.1))
    (hB.comp (continuous_fst.prodMk continuous_snd.fst))
  have hr : Measurable (vanishCloseRatio L Bcomp) :=
    Real.continuous_sqrt.measurable.comp (hb.measurable.div hc.measurable)
  have hf : Measurable (vanishCloseFactor L Bcomp) :=
    Measurable.ite (measurableSet_lt measurable_const hr) hr measurable_const
  have hm {s : WeylTestAmbient → ℝ} (hs : Measurable s) :
      Measurable fun x ↦ compactScaleMul (s x) (vanishCloseFactor L Bcomp x) :=
    (hs.mul hf).div ((measurable_const.sub hs).add (hs.mul hf))
  have hu : Measurable fun x : WeylTestAmbient ↦ x.2.2.2.1 :=
    continuous_snd.snd.snd.fst.measurable
  have hl : Measurable fun x : WeylTestAmbient ↦ x.2.2.2.2 :=
    continuous_snd.snd.snd.snd.measurable
  refine Measurable.subtype_mk ?_
  exact (measurable_fst.prodMk (continuous_snd.fst.measurable.prodMk
    (hd.measurable.prodMk ((hm hu).prodMk (hm hl))))).comp measurable_subtypeVal

end Rescale

section Faces

/-- Gap-window face data for the sign measures rescaled to the frozen metric of the same limiting
symbols. -/
@[expose] def GraphJoinPlateauComparedFace
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (o d c : ℝ)
    (p m : Measure (Carrier o)) : Prop :=
  IsFiniteMeasure p → IsFiniteMeasure m → (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) →
    ∃ (L : GraphJoinPlateauLimitSymbols (o + 1))
      (D : GraphJoinPlateauSignGapFaceData o d c (p.map (vanishCloseRescale L Bcomp))
        (m.map (vanishCloseRescale L Bcomp))), D.symbols = L

/-- Rescaled face data exclude finite sign measures carried by the faces and unit directions. -/
theorem GraphJoinPlateauComparedFace.sign_measures_eq_zero
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous Bcomp)
    {outer δ c : ℝ} {p m : Measure (Carrier outer)} [hp : IsFiniteMeasure p]
    [hm : IsFiniteMeasure m] (hc : 0 < 2 * c - δ)
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1)
    (hF : GraphJoinPlateauComparedFace Bcomp outer δ c p m) : p = 0 ∧ m = 0 := by
  obtain ⟨L, D, -⟩ := hF hp hm hdir
  have hT := measurable_vanishCloseRescale L hB
  have hadd : p.map (vanishCloseRescale L Bcomp) + m.map (vanishCloseRescale L Bcomp) =
      (p + m).map (vanishCloseRescale L Bcomp) := (Measure.map_add _ _ hT).symm
  have hdir' : ∀ᵐ x ∂(p.map (vanishCloseRescale L Bcomp) + m.map (vanishCloseRescale L Bcomp)),
      ‖x.val.2.2.1‖ = 1 := by
    rw [hadd]
    refine (ae_map_iff hT.aemeasurable (measurableSet_eq_fun ?_ measurable_const)).mpr hdir
    exact (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable
  have hfaces' : ∀ᵐ x ∂(p.map (vanishCloseRescale L Bcomp) + m.map (vanishCloseRescale L Bcomp)),
      x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
    rw [hadd]
    refine (ae_map_iff hT.aemeasurable ?_).mpr
      (hfaces.mono fun x hx ↦ vanishCloseRescale_faces L Bcomp hx)
    exact (measurableSet_eq_fun measurable_carrier_l measurable_const).union
      (measurableSet_eq_fun measurable_carrier_u measurable_const)
  obtain ⟨A⟩ := D.nonempty_actual hdir'
  obtain ⟨U⟩ := A.nonempty_uniform
  obtain ⟨h₁, h₂⟩ := U.sign_measures_eq_zero hc hfaces'
  exact ⟨(Measure.map_eq_zero_iff hT.aemeasurable).mp h₁,
    (Measure.map_eq_zero_iff hT.aemeasurable).mp h₂⟩

/-- Step 1 of the proof of Theorem 5: basic normalized tests are impossible when every signed
extraction carries rescaled face data. The faces and the unit directions of the extraction are
proved, not assumed. -/
theorem graph_join_plateau_basic_false_of_compared_face
    {outer δ c : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ) (hc : 0 < 2 * c - δ)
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
    (htransport : GraphJoinPlateauBasicFaceLawInputs (GraphJoinPlateauComparedFace Bcomp)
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
    let instVanishCloseSymbolsCompareFinite : IsFiniteMeasure (μ j) := hμ j
    exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (μ j)
      vanishClose_one_sub_sourceCutoff_zero (fun {_} hQ ↦ hpair j hQ)
  have hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1 := by
    rw [hsplit]
    exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hdirj 0, hdirj 1⟩) _
  obtain ⟨hp₀, hm₀⟩ := GraphJoinPlateauComparedFace.sign_measures_eq_zero hBcomp.continuous
    hc hfaces hdir (htransport σ μ p m hσ hμ hp hm hsplit hd (fun j _ hf ↦ hpair j hf))
  rw [hp₀, hm₀, measureReal_zero_apply, add_zero] at hmass
  exact (ne_of_gt (half_pos hE)) hmass.symm

end Faces

end NLW
