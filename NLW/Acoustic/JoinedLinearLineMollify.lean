module

public import NLW.Acoustic.JoinedLinearLineChange
import all NLW.Acoustic.JoinedLinearLineAverage
import all NLW.Acoustic.JoinedLinearLineParts
import NLW.Radial.SmallProductTonelli
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Averages of square integrable functions on the torus

Proposition 5.3(ii). A square integrable function on the torus times space is averaged with a smooth
kernel in all variables. The average is a smooth function, it is bounded in `L²` by the function,
and its pairing with a test is the average of the pairings with the translated tests.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance joinedLinearLineMollify_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable
  joinedLinearLineParts_circle_isAddHaar joinedLinearLineAverage_isAddHaar₀
  joinedLinearLineAverage_isAddHaar

/-- The volume of the torus times space. -/
noncomputable abbrev lineTorusVolume : Measure (Circle₂ × Space) :=
  (volume : Measure Circle₂).prod (volume : Measure Space)

/-- The average of a function on the torus times space with a kernel on the cover. -/
@[expose] noncomputable def lineMollify (K : Cell → ℝ) (H : Circle₂ × Space → ℝ)
    (p : Circle₂ × Space) : ℝ := ∫ w, K w * H (p - lineTorusPoint w)

theorem lineTorusPoint_sub (y w : Cell) :
    lineTorusPoint (y - w) = lineTorusPoint y - lineTorusPoint w := by
  rw [eq_sub_iff_add_eq, ← lineTorusPoint_add, sub_add_cancel]

theorem lineMollify_point (K : Cell → ℝ) (H : Circle₂ × Space → ℝ) (y : Cell) :
    lineMollify K H (lineTorusPoint y) = lineAverage K (H ∘ lineTorusPoint) y := by
  unfold lineMollify lineAverage
  simp only [← lineTorusPoint_sub]
  rfl

theorem line_lintegral_sub (F : Circle₂ × Space → ℝ≥0∞) (a : Circle₂ × Space) :
    ∫⁻ p, F (p - a) ∂lineTorusVolume = ∫⁻ p, F p ∂lineTorusVolume := lintegral_sub_right_eq_self (μ := lineTorusVolume) F a

variable {K : Cell → ℝ} {r : ℝ} {H : Circle₂ × Space → ℝ}

/-- The pullback to the cover of a square integrable function is locally integrable. -/
theorem locallyIntegrable_lineTorus (hm : Measurable H) (hH : ∫⁻ p, ENNReal.ofReal (H p ^ 2) ∂lineTorusVolume ≠ ⊤) :
    LocallyIntegrable (H ∘ lineTorusPoint) volume := by
  intro y₀
  let Θ₀ : ℝ × ℝ := (y₀.1.1 - 1 / 2, y₀.1.2 - 1 / 2)
  let V : Set Space := Metric.ball y₀.2 1
  let U : Set Cell := ((fun Θ : ℝ × ℝ => Θ - Θ₀) ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ×ˢ V
  have hU : U ∈ 𝓝 y₀ := by
    refine prod_mem_nhds ?_ (Metric.ball_mem_nhds _ one_pos)
    refine (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (prod_mem_nhds (Icc_mem_nhds ?_ ?_) (Icc_mem_nhds ?_ ?_))
    · change 0 < y₀.1.1 - (y₀.1.1 - 1 / 2)
      linarith
    · change y₀.1.1 - (y₀.1.1 - 1 / 2) < 1
      linarith
    · change 0 < y₀.1.2 - (y₀.1.2 - 1 / 2)
      linarith
    · change y₀.1.2 - (y₀.1.2 - 1 / 2) < 1
      linarith
  refine ⟨U, hU, (hm.comp continuous_lineTorusPoint.measurable).aestronglyMeasurable, ?_⟩
  have hle (x : ℝ) : ‖x‖ₑ ≤ 1 + ENNReal.ofReal (x ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
      ← sq_abs, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  let G : Circle₂ × Space → ℝ≥0∞ := fun p => 1 + ENNReal.ofReal (H p ^ 2)
  have hG : Measurable G := measurable_const.add (hm.pow_const 2).ennreal_ofReal
  have h₁ : ∫⁻ y in U, G (lineTorusPoint y) =
      ∫⁻ y, G (lineTorusPoint y + lineTorusPoint (Θ₀, 0))
        ∂smallTorusMeasure.prod ((volume : Measure Space).restrict V) := by
    have hμ : smallTorusMeasure.prod ((volume : Measure Space).restrict V) =
        (volume : Measure Cell).restrict ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ V) := by
      rw [smallTorusMeasure, Measure.prod_restrict, Measure.prod_restrict]
      rfl
    have hmp := measurePreserving_sub_right (volume : Measure Cell) ((Θ₀, 0) : Cell)
    have hpre : U = (fun y : Cell => y - (Θ₀, 0)) ⁻¹' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ V) := by
      ext y
      change _ ∧ y.2 ∈ V ↔ _ ∧ y.2 - 0 ∈ V
      rw [sub_zero]
      rfl
    have hms : MeasurableSet ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ V) :=
      (measurableSet_Icc.prod measurableSet_Icc).prod Metric.isOpen_ball.measurableSet
    have hmG : Measurable fun y : Cell => G (lineTorusPoint y + lineTorusPoint (Θ₀, 0)) :=
      hG.comp (continuous_lineTorusPoint.measurable.add_const _)
    rw [hμ, ← hmp.setLIntegral_comp_preimage hms hmG, hpre]
    refine lintegral_congr fun y => ?_
    rw [← lineTorusPoint_add, sub_add_cancel]
  have h₂ : ∫⁻ y in U, G (lineTorusPoint y) < ⊤ := by
    rw [h₁, lintegral_lineTorusPoint _ (F := fun p => G (p + lineTorusPoint (Θ₀, 0)))
      (hG.comp (measurable_id.add_const _))]
    refine ENNReal.mul_lt_top lineTorusConstant_ne_top.lt_top ?_
    have hfin : IsFiniteMeasure ((volume : Measure Space).restrict V) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hmH : Measurable fun p : Circle₂ × Space =>
        ENNReal.ofReal (H (p + lineTorusPoint (Θ₀, 0)) ^ 2) :=
      ((hm.comp (measurable_id.add_const _)).pow_const 2).ennreal_ofReal
    rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
    refine ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono' (Measure.prod_mono le_rfl Measure.restrict_le_self) le_rfl) ?_
    rw [lintegral_add_right_eq_self (μ := lineTorusVolume) (fun p => ENNReal.ofReal (H p ^ 2))]
    exact hH.lt_top
  exact lt_of_le_of_lt (lintegral_mono fun y => hle _) h₂

/-- The smooth function on the cover of an average. -/
theorem exists_lineMollify_eq (hK : LineKernel K r) (hm : Measurable H)
    (hH : ∫⁻ p, ENNReal.ofReal (H p ^ 2) ∂lineTorusVolume ≠ ⊤) : ∃ g : Ball, g ∈ joinedLinearBallPeriodic ∧
      lineTorusFun g = lineMollify K H := by
  let g : Ball := ⟨lineAverage K (H ∘ lineTorusPoint), mem_joinedSmoothAlgebra
    (hK.contDiff_average (locallyIntegrable_lineTorus hm hH))⟩
  have hg (y : Cell) : (g : Cell → ℝ) y = lineMollify K H (lineTorusPoint y) :=
    (lineMollify_point K H y).symm
  refine ⟨g, fun n y => ?_, funext fun p => ?_⟩
  · rw [hg, hg, lineTorusPoint_add_unit]
  · exact (hg _).trans (congrArg _ (lineTorusPoint_rep p))

/-- The average is bounded in `L²` by the function. -/
theorem lintegral_lineMollify_sq_le (hK : LineKernel K r) (hm : Measurable H) :
    ∫⁻ p, ENNReal.ofReal (lineMollify K H p ^ 2) ∂lineTorusVolume ≤ ∫⁻ p, ENNReal.ofReal (H p ^ 2) ∂lineTorusVolume := by
  have hKm : Measurable fun w => ENNReal.ofReal (K w) :=
    hK.smooth.continuous.measurable.ennreal_ofReal
  let ν : Measure Cell := (volume : Measure Cell).withDensity fun w => ENNReal.ofReal (K w)
  have hν : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hK.integrable (Eventually.of_forall hK.nonneg),
      hK.integral, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure ν := ⟨hν⟩
  have hpt : Measurable fun z : (Circle₂ × Space) × Cell => z.1 - lineTorusPoint z.2 :=
    measurable_fst.sub (continuous_lineTorusPoint.measurable.comp measurable_snd)
  have h₁ (p : Circle₂ × Space) : ENNReal.ofReal (lineMollify K H p ^ 2) ≤
      ∫⁻ w, ENNReal.ofReal (H (p - lineTorusPoint w) ^ 2) ∂ν := by
    have hmp : Measurable fun w => H (p - lineTorusPoint w) :=
      hm.comp (measurable_const.sub continuous_lineTorusPoint.measurable)
    have h₂ : ‖lineMollify K H p‖ₑ ≤ ∫⁻ w, ‖H (p - lineTorusPoint w)‖ₑ ∂ν := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      rw [lintegral_withDensity_eq_lintegral_mul _ hKm hmp.eNorm]
      refine lintegral_congr fun w => ?_
      rw [eNorm_mul, Pi.mul_apply, ← ofReal_norm (K w), Real.norm_of_nonneg (hK.nonneg w)]
    have h₃ (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    have h₄ := lintegral_sq_le_of_measure_one hν.le hmp.eNorm.aemeasurable
    simp only [ENNReal.rpow_two] at h₄
    simp only [h₃]
    exact (pow_le_pow_left₀ zero_le h₂ 2).trans h₄
  refine (lintegral_mono h₁).trans ?_
  rw [lintegral_lintegral_swap ((hm.comp hpt).pow_const 2).ennreal_ofReal.aemeasurable]
  simp only [line_lintegral_sub (fun p => ENNReal.ofReal (H p ^ 2))]
  rw [lintegral_const, hν, mul_one]

/-- The pairing of an average with a square integrable function. -/
theorem integral_lineMollify_mul (hK : LineKernel K r) (hm : Measurable H)
    (hH : ∫⁻ p, ENNReal.ofReal (H p ^ 2) ∂lineTorusVolume ≠ ⊤) {f : Circle₂ × Space → ℝ} (hf : Measurable f)
    (hf₂ : ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂lineTorusVolume ≠ ⊤) :
    ∫ p, lineMollify K H p * f p ∂lineTorusVolume =
      ∫ w, K w * ∫ p, H p * f (p + lineTorusPoint w) ∂lineTorusVolume := by
  have hpt : Measurable fun z : (Circle₂ × Space) × Cell => z.1 - lineTorusPoint z.2 :=
    measurable_fst.sub (continuous_lineTorusPoint.measurable.comp measurable_snd)
  have hmeas : Measurable fun z : (Circle₂ × Space) × Cell =>
      K z.2 * H (z.1 - lineTorusPoint z.2) * f z.1 :=
    ((hK.smooth.continuous.measurable.comp measurable_snd).mul (hm.comp hpt)).mul
      (hf.comp measurable_fst)
  let M : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (H p ^ 2) ∂lineTorusVolume + ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂lineTorusVolume
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hH, hf₂⟩
  have hint : Integrable (uncurry fun (p : Circle₂ × Space) (w : Cell) =>
      K w * H (p - lineTorusPoint w) * f p) (lineTorusVolume.prod (volume : Measure Cell)) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have h₁ : ∫⁻ z, ‖K z.2 * H (z.1 - lineTorusPoint z.2) * f z.1‖ₑ
        ∂lineTorusVolume.prod (volume : Measure Cell) ≤ ∫⁻ w : Cell, ‖K w‖ₑ * M := by
      rw [lintegral_prod_symm' _ hmeas.eNorm]
      refine lintegral_mono fun w => ?_
      have h₂ (p : Circle₂ × Space) : ‖K w * H (p - lineTorusPoint w) * f p‖ₑ ≤ ‖K w‖ₑ *
          (ENNReal.ofReal (H (p - lineTorusPoint w) ^ 2) + ENNReal.ofReal (f p ^ 2)) := by
        rw [mul_assoc, eNorm_mul]
        refine mul_le_mul_right ?_ _
        rw [← ofReal_norm, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Real.norm_eq_abs,
          abs_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (H _), ← sq_abs (f p)]
        nlinarith [sq_nonneg (|H (p - lineTorusPoint w)| - |f p|), abs_nonneg (f p),
          abs_nonneg (H (p - lineTorusPoint w)), mul_nonneg (abs_nonneg (H (p - lineTorusPoint w)))
            (abs_nonneg (f p))]
      refine (lintegral_mono h₂).trans_eq ?_
      have hm₁ : Measurable fun p => ENNReal.ofReal (H (p - lineTorusPoint w) ^ 2) :=
        ((hm.comp (measurable_id.sub_const _)).pow_const 2).ennreal_ofReal
      rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_add_left hm₁,
        line_lintegral_sub (fun p => ENNReal.ofReal (H p ^ 2))]
    refine lt_of_le_of_lt h₁ ?_
    rw [lintegral_mul_const' _ _ hM]
    exact ENNReal.mul_lt_top hK.integrable.2 hM.lt_top
  have h₁ := integral_integral_swap hint
  have h₂ : ∫ p, lineMollify K H p * f p ∂lineTorusVolume =
      ∫ p, ∫ w, K w * H (p - lineTorusPoint w) * f p ∂volume ∂lineTorusVolume :=
    integral_congr_ae (Eventually.of_forall fun p => (integral_mul_const _ _).symm)
  rw [h₂, h₁]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change ∫ p, K w * H (p - lineTorusPoint w) * f p ∂lineTorusVolume = _
  simp only [mul_assoc]
  rw [integral_const_mul]
  refine congrArg (K w * ·) ?_
  have h₃ := integral_add_right_eq_self (μ := lineTorusVolume)
    (fun p => H (p - lineTorusPoint w) * f p) (lineTorusPoint w)
  rw [← h₃]
  simp only [add_sub_cancel_right]

end NLW
