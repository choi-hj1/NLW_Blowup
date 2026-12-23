module

public import NLW.Acoustic.JoinedLinearSeedSpaces
public import NLW.Acoustic.JoinedLinearShiftedSource
import NLW.Acoustic.JoinedLinearSeedLocalBall
import NLW.Acoustic.JoinedLinearShiftedCell
import NLW.Acoustic.JoinedLinearLineMulti
import NLW.Radial.JoinedLinearBaseInverse
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The sources of order zero in charts of the ball

Section 5.1, (5.2), and Section 6.5. A chart consists of the points with angles at distance less
than `1 / 2` from given angles and with `|Y| < b`. At fixed parameters the slots of order zero of
the sources have a bounded reading in the square integrable functions on each chart. On the jet of a
smooth joined source it is the function `readSource`, which is the component on the ball for `κ ≥ K`
and the outer component divided by `d_b ε² / (4 κ)` for `κ < K`. The bound depends on all parameters
and on `b`.
-/

public section

open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow

/-- The chart around the angles `θ`. -/
@[expose] noncomputable def seedResidualBox (θ : Angles) (b : ℝ) : Set Slow :=
    ball θ (1 / 2) ×ˢ ball (0 : Space) b

theorem isOpen_seedResidualBox (θ : Angles) (b : ℝ) : IsOpen (seedResidualBox θ b) :=
  isOpen_ball.prod isOpen_ball

/-- The Lebesgue measure on a chart. -/
@[expose] noncomputable def seedResidualMeasure (θ : Angles) (b : ℝ) : Measure
    (seedResidualBox θ b) :=
  (volume : Measure Slow).comap Subtype.val

instance SeedResidualFinalRead.isOpenPosMeasure (θ : Angles) (b : ℝ) :
    (seedResidualMeasure θ b).IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap _ (isOpen_seedResidualBox θ b).isOpenEmbedding_subtypeVal

theorem seedResidualMeasure_univ_lt_top (θ : Angles) (b : ℝ) : seedResidualMeasure θ b
    univ < ⊤ := by
  have h₁ : MeasurableSet (seedResidualBox θ b) := (isOpen_seedResidualBox θ b).measurableSet
  have h₂ : seedResidualMeasure θ b univ = volume (seedResidualBox θ b) := by
    rw [seedResidualMeasure, comap_subtypeVal_apply h₁, image_univ, Subtype.range_coe]
  rw [h₂]
  exact (Bornology.IsBounded.prod isBounded_ball isBounded_ball).measure_lt_top

instance SeedResidualFinalRead.isFiniteMeasure (θ : Angles) (b : ℝ) :
    IsFiniteMeasure (seedResidualMeasure θ b) := ⟨seedResidualMeasure_univ_lt_top θ b⟩

section Integral

/-- The integral of a periodic function over a chart is bounded by its integral over the period cell
and the ball. -/
private theorem lintegral_box_le {G : Slow → ℝ≥0∞} (hG : Measurable G)
    (hper : IsCellPeriodic fun Y Θ => G (Θ, Y)) (θ : Angles) (b : ℝ) :
    ∫⁻ y, G y ∂seedResidualMeasure θ b ≤ ∫⁻ y in cellBall b, G y ∂joinedCellVolume := by
  have h₁ : ∫⁻ y, G y ∂seedResidualMeasure θ b = ∫⁻ y in seedResidualBox θ b, G y :=
    lintegral_subtype_comap (isOpen_seedResidualBox θ b).measurableSet G
  have h₂ : cellBall b = (univ : Set Angles) ×ˢ closedBall (0 : Space) b := by
    ext y
    simp [cellBall]
  have h₃ : ∫⁻ y in cellBall b, G y ∂joinedCellVolume =
      ∫⁻ x in closedBall (0 : Space) b, ∫⁻ t, G (t, x) ∂smallTorusMeasure := by
    rw [h₂, joinedCellVolume, ← Measure.prod_restrict, Measure.restrict_univ]
    exact lintegral_prod_symm' _ hG
  rw [h₁, h₃]
  calc ∫⁻ y in seedResidualBox θ b, G y
      ≤ ∫⁻ y in closedBall θ (1 / 2) ×ˢ closedBall (0 : Space) b, G y :=
        lintegral_mono_set (prod_mono ball_subset_closedBall ball_subset_closedBall)
    _ = ∫⁻ x in closedBall (0 : Space) b, ∫⁻ t in closedBall θ (1 / 2), G (t, x) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod_symm' _ hG
    _ ≤ _ := lintegral_mono fun x => lintegral_closedBall_le_torus (hG.comp measurable_prodMk_right)
        (hper x) θ le_rfl

end Integral

namespace JoinedParams

variable (q : JoinedParams)

/-- A continuous function is square integrable on a chart. -/
private theorem memLp_box {f : Slow → ℝ} (hf : Continuous f) (θ : Angles) (b : ℝ) :
    MemLp (fun y : seedResidualBox θ b => f y) 2 (seedResidualMeasure θ b) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall θ (1 / 2)).prod
    (isCompact_closedBall (0 : Space) b)).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound (hf.comp continuous_subtypeVal).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun y => hC y ⟨ball_subset_closedBall y.2.1,
      ball_subset_closedBall y.2.2⟩)

/-- The class on a chart of the function of a smooth joined source. -/
private noncomputable def readChartSmooth (θ : Angles) (b : ℝ) :
    q.sourceSpace →ₗ[ℝ] Lp ℝ 2 (seedResidualMeasure θ b) where
  toFun h := (memLp_box (joinedSmoothAlgebra_contDiff (q.readSourceBall h.1)).continuous θ b).toLp _
  map_add' g h := by
    have hs : q.readSourceBall (g + h).1 = q.readSourceBall g.1 + q.readSourceBall h.1 :=
      map_add q.readSourceBall g.1 h.1
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z => ?_)
    change (q.readSourceBall (g + h).1 : Slow → ℝ) _ = _
    rw [hs]
    rfl
  map_smul' c h := by
    have hs : q.readSourceBall (c • h).1 = c • q.readSourceBall h.1 :=
      map_smul q.readSourceBall c h.1
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z => ?_)
    change (q.readSourceBall (c • h).1 : Slow → ℝ) _ = _
    rw [hs]
    rfl

variable (y₀ : UnitSphere)

/-- The reading on smooth joined sources is bounded by the norm of order zero. -/
private theorem exists_norm_readChartSmooth_le (θ : Angles) (b : ℝ) : ∃ C : ℝ,
    ∀ h : q.sourceSpace, ‖q.readChartSmooth θ b h‖ ≤ C * ‖q.smoothSourceJet 0 (some y₀) h‖ := by
  obtain ⟨C, hC, hread⟩ := q.exists_lintegral_readSource_le b
  obtain ⟨D, hD, hnorm⟩ := q.exists_slotNorm_le_uniform (JoinedLinearWord (Fin 2 ⊕ Fin 3) 0)
    (JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) 0) (some y₀)
  refine ⟨Real.sqrt C * D, fun h => ?_⟩
  have h₁ : ‖q.smoothSourceJet 0 none h‖ ≤ D * ‖q.smoothSourceJet 0 (some y₀) h‖ := by
    refine (q.norm_le_slotNorm _).trans ?_
    have h₂ : q.sourceNorm none (q.sourceJet 0 none h.1) =
        q.sourceNorm none (q.sourceJet 0 (some y₀) h.1) := by
      rw [q.sourceNorm_eq, q.sourceNorm_eq]
    exact h₂.le.trans (hnorm none _)
  have hc := (joinedSmoothAlgebra_contDiff (q.readSourceBall h.1)).continuous
  have hp := q.readSourceBall_mem_periodic h.2
  have hG : Measurable fun y : Slow => ENNReal.ofReal ((q.readSourceBall h.1 : Slow → ℝ) y ^ 2) :=
    (hc.pow 2).measurable.ennreal_ofReal
  have hper : IsCellPeriodic fun Y Θ =>
      ENNReal.ofReal ((q.readSourceBall h.1 : Slow → ℝ) (Θ, Y) ^ 2) := by
    obtain ⟨p₁, p₂⟩ := periodic_of_mem_ballPeriodic hp
    refine fun Y r s => ⟨?_, ?_⟩
    · have h := p₁ ((r, s), Y)
      rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero] at h
      exact congrArg (fun t : ℝ => ENNReal.ofReal (t ^ 2)) h
    · have h := p₂ ((r, s), Y)
      rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero] at h
      exact congrArg (fun t : ℝ => ENNReal.ofReal (t ^ 2)) h
  have h₃ : ∫⁻ y, ENNReal.ofReal ((q.readSourceBall h.1 : Slow → ℝ) y ^ 2)
      ∂seedResidualMeasure θ b ≤
      ENNReal.ofReal (C * ‖q.smoothSourceJet 0 none h‖ ^ 2) := by
    refine (lintegral_box_le hG hper θ b).trans ((le_of_eq ?_).trans (hread h))
    rw [q.readSource_eq_ball h.2]
  have h₄ : ‖q.readChartSmooth θ b h‖ ^ 2 ≤ C * ‖q.smoothSourceJet 0 none h‖ ^ 2 := by
    have h₅ : ENNReal.ofReal (‖q.readChartSmooth θ b h‖ ^ 2) =
        ∫⁻ y, ENNReal.ofReal ((q.readSourceBall h.1 : Slow → ℝ) y ^ 2) ∂seedResidualMeasure θ b :=
      line_ofReal_norm_toLp_sq (memLp_box hc θ b)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h₅.trans_le h₃)
  have h₇ : ‖q.readChartSmooth θ b h‖ ≤ Real.sqrt C * ‖q.smoothSourceJet 0 none h‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC]
    exact h₄
  rw [mul_assoc]
  exact h₇.trans (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _))

instance SeedResidualFinalRead.completeSpace_source (j : ℕ) (i₀ : Option UnitSphere) :
    CompleteSpace (q.Source j i₀) :=
  (Submodule.isClosed_topologicalClosure _ : IsClosed (q.Source j i₀ : Set (q.SourceSlots j i₀)))
    |>.completeSpace_coe

/-- The bounded reading of the slots of order zero on a chart. A slot which is not a joined source
is first projected orthogonally to the joined sources. -/
noncomputable def readChart (θ : Angles) (b : ℝ) :
    q.SupSourceSlots 0 y₀ →L[ℝ] Lp ℝ 2 (seedResidualMeasure θ b) :=
  (joinedLinearExtend (V := q.sourceSpace) (q.smoothSourceJet 0 (some y₀))
      (q.readChartSmooth θ b)).comp
    ((q.Source 0 (some y₀)).orthogonalProjectionOnto.comp (q.ofSup _ _ y₀))

/-- On the jet of a smooth joined source the reading is the function `readSource`, almost everywhere
on the chart. -/
theorem readChart_smooth (θ : Angles) (b : ℝ) {h : Ball × Smooth} (hh : h ∈ q.sourceSpace) :
    ∀ᵐ y ∂seedResidualMeasure θ b,
      q.readChart y₀ θ b (q.toSup _ _ y₀ (q.sourceJet 0 (some y₀) h)) y = q.readSource h y := by
  obtain ⟨C, hC⟩ := q.exists_norm_readChartSmooth_le y₀ θ b
  let s : q.sourceSpace := ⟨h, hh⟩
  have h₁ : (q.Source 0 (some y₀)).orthogonalProjectionOnto (q.sourceJet 0 (some y₀) h) =
      joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet 0 (some y₀)) s :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet 0 (some y₀)) s)
  have h₂ : q.readChart y₀ θ b (q.toSup _ _ y₀ (q.sourceJet 0 (some y₀) h)) =
      q.readChartSmooth θ b s := by
    change joinedLinearExtend (V := q.sourceSpace) _ _
      ((q.Source 0 (some y₀)).orthogonalProjectionOnto (q.sourceJet 0 (some y₀) h)) = _
    rw [h₁]
    exact joinedLinearExtend_jet (V := q.sourceSpace) hC s
  rw [h₂, q.readSource_eq_ball hh]
  exact (memLp_box (joinedSmoothAlgebra_contDiff (q.readSourceBall h)).continuous θ b).coeFn_toLp

end JoinedParams

end NLW
