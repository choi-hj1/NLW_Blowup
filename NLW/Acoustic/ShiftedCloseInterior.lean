module

public import NLW.Acoustic.ShiftedOrderChartActual

/-! # The interior hyperboloid graph of the actual base

Theorem 3(i) (interior part) and Lemma 5.1. The interior linearization uses hyperboloid coordinates
`x = y / √(1 - ‖y‖²)`. This module constructs the hyperboloid graph of a given base phase using the
inverse coordinate map `y = x / √(1 + ‖x‖²)` and the logarithmic normalization. The similarity
readout agrees with the base on the open unit ball.

The hyperboloid graph inherits the base's regularity and angle periods. The
base's slope bound and strict graph margin give positivity of the slope and
spacelike factor at every hyperboloid point. These properties allow the use of
the seed tensor regularity lemma. Callers can use the germ equality and
`graphTrialAcoustic_congr` to transport their assumed base equation.
-/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space

/-- The hyperboloid graph evaluates the base at the similarity point and adds
the normalization `log (1 + ‖x‖²) / 2 = - log (1 - ‖y‖²) / 2`. -/
@[expose] noncomputable def hyperboloidBaseGraph (base : Slow → ℝ) (z : Slow) : ℝ :=
  base (z.1, acousticHyperboloidToSimilarity z.2) + Real.log (1 + ‖z.2‖ ^ 2) / 2

theorem one_add_norm_sq_pos (x : Space) : 0 < 1 + ‖x‖ ^ 2 := by positivity

theorem one_sub_norm_acousticHyperboloidToSimilarity_sq (x : Space) :
    1 - ‖acousticHyperboloidToSimilarity x‖ ^ 2 = (1 + ‖x‖ ^ 2)⁻¹ := by
  have h := one_add_norm_sq_pos x
  have hs : Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt h.le
  have hs0 : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.2 h
  rw [acousticHyperboloidToSimilarity, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hs]
  field_simp
  ring

theorem norm_acousticHyperboloidToSimilarity_lt_one (x : Space) :
    ‖acousticHyperboloidToSimilarity x‖ < 1 := by
  have h := one_sub_norm_acousticHyperboloidToSimilarity_sq x
  have hp : 0 < (1 + ‖x‖ ^ 2)⁻¹ := inv_pos.2 (one_add_norm_sq_pos x)
  have hsq : ‖acousticHyperboloidToSimilarity x‖ ^ 2 < 1 := by linarith
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 hsq

theorem similarityToHyperboloid_acousticHyperboloidToSimilarity (x : Space) :
    similarityToHyperboloid (acousticHyperboloidToSimilarity x) = x := by
  have h := one_add_norm_sq_pos x
  have hs0 : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.2 h
  rw [similarityToHyperboloid, one_sub_norm_acousticHyperboloidToSimilarity_sq, Real.sqrt_inv,
    inv_inv, acousticHyperboloidToSimilarity, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]

theorem one_add_norm_similarityToHyperboloid_sq {y : Space} (hy : ‖y‖ < 1) :
    1 + ‖similarityToHyperboloid y‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ := by
  have hs : 0 < 1 - ‖y‖ ^ 2 := by
    have := (sq_lt_one_iff₀ (norm_nonneg y)).2 hy
    linarith
  have hq : Real.sqrt (1 - ‖y‖ ^ 2) ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt hs.le
  have hq0 : 0 < Real.sqrt (1 - ‖y‖ ^ 2) := Real.sqrt_pos.2 hs
  rw [similarityToHyperboloid, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hq]
  field_simp
  ring

/-- On the open unit ball the similarity graph of the hyperboloid graph is the
base slice. -/
theorem interiorSimilarityGraph_hyperboloidBaseGraph (base : Slow → ℝ) (rate η : Angles)
    {z : ST} (hz : ‖z.2‖ < 1) :
    interiorSimilarityGraph (graphTrialBallSlowSlice rate η (hyperboloidBaseGraph base)) z =
      graphTrialBallSlowSlice rate η base z := by
  simp only [interiorSimilarityGraph, graphTrialBallSlowSlice, hyperboloidBaseGraph,
    acousticHyperboloidToSimilarity_similarityToHyperboloid hz,
    one_add_norm_similarityToHyperboloid_sq hz, Real.log_inv]
  ring

/-- Theorem 3(i). At any point of the open unit ball the similarity readout and the base slice have
the same germ. -/
theorem interiorSimilarityGraph_hyperboloidBaseGraph_eventuallyEq (base : Slow → ℝ)
    (rate η : Angles) {z : ST} (hz : ‖z.2‖ < 1) :
    interiorSimilarityGraph (graphTrialBallSlowSlice rate η (hyperboloidBaseGraph base)) =ᶠ[𝓝 z]
      graphTrialBallSlowSlice rate η base := by
  have hopen : IsOpen {w : ST | ‖w.2‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact interiorSimilarityGraph_hyperboloidBaseGraph base rate η hw

/-- The hyperboloid graph has the regularity of the base. -/
theorem ContDiff.hyperboloidBaseGraph {n : WithTop ℕ∞} {base : Slow → ℝ}
    (h : ContDiff ℝ n base) : ContDiff ℝ n (hyperboloidBaseGraph base) := by
  have hq : ContDiff ℝ n (fun z : Slow ↦ 1 + ‖z.2‖ ^ 2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  exact (h.comp (contDiff_fst.prodMk (contDiff_acousticHyperboloidToSimilarity.comp contDiff_snd))).add
    ((hq.log (fun z ↦ (one_add_norm_sq_pos z.2).ne')).div_const 2)

/-- Angle periods of the base are periods of its hyperboloid graph. -/
theorem Function.Periodic.hyperboloidBaseGraph {base : Slow → ℝ} {a : Angles}
    (h : Periodic base (a, (0 : Space))) :
    Periodic (hyperboloidBaseGraph base) (a, (0 : Space)) := by
  intro z
  have hz := h (z.1, acousticHyperboloidToSimilarity z.2)
  simp only [Prod.mk_add_mk, add_zero] at hz
  simp only [NLW.hyperboloidBaseGraph, Prod.fst_add, Prod.snd_add, add_zero, hz]

/-- The physical radicand depends only on the germ of the graph. -/
theorem physicalGraphRadicand_congr {ψ φ : ST → ℝ} {z : ST} (h : ψ =ᶠ[𝓝 z] φ) :
    physicalGraphRadicand ψ z = physicalGraphRadicand φ z := by
  have ht : Tendsto (fun u : Space ↦ (z.1, u)) (𝓝 z.2) (𝓝 z) := by
    have := ((continuous_const (y := z.1)).prodMk continuous_id).tendsto z.2
    simpa using this
  have hs : (fun u ↦ ψ (z.1, u)) =ᶠ[𝓝 z.2] (fun u ↦ φ (z.1, u)) := h.comp_tendsto ht
  simp only [physicalGraphRadicand, gradient, hs.fderiv_eq]

/-- The graph slope depends only on the germ of the graph. -/
theorem phaseGraphSlope_congr {α : ℝ} {ψ φ : ST → ℝ} {z : ST} (h : ψ =ᶠ[𝓝 z] φ) :
    phaseGraphSlope α ψ z = phaseGraphSlope α φ z := by
  simp only [phaseGraphSlope, h.fderiv_eq]

theorem graphTrialBallSlowSlice_zero_slice (rate η : Angles) (f : Slow → ℝ) :
    (fun u ↦ graphTrialBallSlowSlice rate η f (0, u)) = fun u ↦ f (η, u) := by
  funext u
  simp [graphTrialBallSlowSlice]

/-- Lemma 5.1. Positivity of the slope of the hyperboloid graph at every hyperboloid point follows
from the base slope bound on a ball of radius `R > 1`. -/
theorem seedSlope_hyperboloidBaseGraph_pos (e : OrthonormalBasis (Fin 3) ℝ Space)
    {base : Slow → ℝ} (hb : ContDiff ℝ 1 base) {rate : Angles} {R : ℝ} (hR : 1 < R)
    (hslope : ∀ θ y, y ∈ ball (0 : Space) R →
      1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ base) (0, y))
    (η : Angles) (x : Space) :
    0 < seedSlope (acousticInteriorCartesianFirst e
      (graphTrialBallSlowSlice rate η (hyperboloidBaseGraph base)) (0, x)) := by
  set y := acousticHyperboloidToSimilarity x
  have hy : ‖y‖ < 1 := norm_acousticHyperboloidToSimilarity_lt_one x
  have hx : x = similarityToHyperboloid y :=
    (similarityToHyperboloid_acousticHyperboloidToSimilarity x).symm
  have hg : ContDiff ℝ 1 (graphTrialBallSlowSlice rate η (hyperboloidBaseGraph base)) :=
    contDiff_graphTrialBallSlowSlice (ContDiff.hyperboloidBaseGraph hb) rate η
  have hbase : ContDiff ℝ 1 (graphTrialBallSlowSlice rate η base) :=
    contDiff_graphTrialBallSlowSlice hb rate η
  have hgerm := interiorSimilarityGraph_hyperboloidBaseGraph_eventuallyEq base rate η
    (z := ((0 : ℝ), y)) hy
  have hψ : DifferentiableAt ℝ
      (interiorSimilarityGraph (graphTrialBallSlowSlice rate η (hyperboloidBaseGraph base)))
      ((0 : ℝ), y) :=
    hgerm.differentiableAt_iff.2 (hbase.differentiable one_ne_zero _)
  rw [hx, seedSlope_acousticInteriorCartesianFirst_eq_phaseGraphSlope e
    (hg.differentiable one_ne_zero _) hψ, phaseGraphSlope_congr hgerm]
  have := hslope η y (mem_ball_zero_iff.2 (hy.trans hR))
  linarith

/-- Lemma 5.1. Positivity of the spacelike factor of the hyperboloid graph at every hyperboloid
point follows from the strict graph margin of the base on a ball of radius `R > 1`. -/
theorem seedSpacelike_hyperboloidBaseGraph_pos (e : OrthonormalBasis (Fin 3) ℝ Space)
    {base : Slow → ℝ} (hb : ContDiff ℝ 1 base) {rate : Angles} {R εb : ℝ} (hR : 1 < R)
    (hεb : 0 < εb)
    (hmargin : ∀ θ y, y ∈ ball (0 : Space) R →
      let u := gradient (fun x ↦ base (θ, x)) y
      ‖u‖ + εb ≤ 1 - ⟪u, y⟫)
    (η : Angles) (x : Space) :
    0 < seedSpacelike (acousticInteriorCartesianFirst e
      (graphTrialBallSlowSlice rate η (hyperboloidBaseGraph base)) (0, x)) := by
  set y := acousticHyperboloidToSimilarity x
  have hy : ‖y‖ < 1 := norm_acousticHyperboloidToSimilarity_lt_one x
  have hx : x = similarityToHyperboloid y :=
    (similarityToHyperboloid_acousticHyperboloidToSimilarity x).symm
  have hs : 0 < 1 - ‖y‖ ^ 2 := by
    have := (sq_lt_one_iff₀ (norm_nonneg y)).2 hy
    linarith
  set g := graphTrialBallSlowSlice rate η (hyperboloidBaseGraph base)
  have hg : ContDiff ℝ 1 g := contDiff_graphTrialBallSlowSlice (ContDiff.hyperboloidBaseGraph hb) rate η
  have hgerm := interiorSimilarityGraph_hyperboloidBaseGraph_eventuallyEq base rate η
    (z := ((0 : ℝ), y)) hy
  have hgd : DifferentiableAt ℝ g ((0 : ℝ), similarityToHyperboloid y) :=
    hg.differentiable one_ne_zero _
  obtain ⟨-, hrad⟩ := interiorSimilarityGraph_numerator_radicand (a := 0) hy hgd
  rw [physicalGraphRadicand_congr hgerm] at hrad
  have hpos : 0 < physicalGraphRadicand (graphTrialBallSlowSlice rate η base) ((0 : ℝ), y) := by
    have hm := hmargin η y (mem_ball_zero_iff.2 (hy.trans hR))
    simp only at hm
    simp only [physicalGraphRadicand, graphTrialBallSlowSlice_zero_slice]
    have h1 : ‖gradient (fun x ↦ base (η, x)) y‖ <
        1 - ⟪gradient (fun x ↦ base (η, x)) y, y⟫ := by linarith
    have h0 := norm_nonneg (gradient (fun x ↦ base (η, x)) y)
    nlinarith
  rw [hx, seedSpacelike_acousticInteriorCartesianFirst_eq_dual e hgd]
  rw [hrad] at hpos
  exact (div_pos_iff_of_pos_right hs).1 hpos

/-- The seed tensor of a `C¹` first jet with nonvanishing slope and spacelike
factor is `C¹`. -/
theorem contDiff_seedTensor_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (α : ℝ) {J : X → SeedFirstJet n} (hJ : ContDiff ℝ 1 J)
    (hW : ∀ z, seedSpacelike (J z) ≠ 0) (hw : ∀ z, seedSlope (J z) ≠ 0) :
    ContDiff ℝ 1 (fun z ↦ seedTensor α (J z)) := by
  have h1 : ContDiff ℝ 1 fun z ↦ (J z).1 := contDiff_fst.comp hJ
  have h2 (i : Fin n) : ContDiff ℝ 1 fun z ↦ (J z).2 i :=
    contDiff_pi.1 (contDiff_snd.comp hJ) i
  have hWc : ContDiff ℝ 1 fun z ↦ seedSpacelike (J z) := by
    simp only [seedSpacelike]
    exact contDiff_const.sub (ContDiff.sum fun i _ ↦ (h2 i).pow 2)
  have hwc : ContDiff ℝ 1 fun z ↦ seedSlope (J z) := by
    simp only [seedSlope]
    exact contDiff_const.add h1
  simp only [seedTensor]
  refine (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_).prodMk
    ((contDiff_pi.2 fun i ↦ ?_).prodMk ?_)
  · exact contDiff_const.sub ((contDiff_const.mul ((h2 i).mul (h2 j))).div hWc hW)
  · exact (contDiff_const.mul (h2 i)).div hwc hw
  · exact (contDiff_const.mul hWc).div (hwc.pow 2) (fun z ↦ pow_ne_zero 2 (hw z))

end NLW
