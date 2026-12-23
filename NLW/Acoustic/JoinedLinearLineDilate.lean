module

public import NLW.Acoustic.JoinedLinearLineMollify
import all NLW.Acoustic.JoinedLinearLineAverage
import all NLW.Acoustic.JoinedLinearLineParts
import NLW.Acoustic.JoinedLinearLineReadback
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Weak derivatives of dilated averages

Proposition 5.3(ii). A function on the torus times the unit ball with weak derivatives in the four
physical directions is dilated in space, so that it is defined beyond the closed unit ball, and
averaged with a smooth kernel. In the unit ball the derivatives of the smooth function obtained are
the dilated averages of the weak derivatives, multiplied by the factor of the dilation in the
spatial directions.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance joinedLinearLineDilate_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable
  joinedLinearLineParts_circle_isAddHaar joinedLinearLineAverage_isAddHaar₀
  joinedLinearLineAverage_isAddHaar

/-- The dilation in space. -/
@[expose] noncomputable def lineDilate (t : ℝ) (p : Circle₂ × Space) : Circle₂ × Space :=
  (p.1, t • p.2)

theorem continuous_lineDilate (t : ℝ) : Continuous (lineDilate t) :=
  continuous_fst.prodMk (continuous_snd.const_smul t)

theorem map_lineDilate {t : ℝ} (ht : 0 < t) :
    lineTorusVolume.map (lineDilate t) = ENNReal.ofReal ((t ^ 3)⁻¹) • lineTorusVolume := by
  have h₁ : (volume : Measure Space).map (fun y => t • y) =
      ENNReal.ofReal ((t ^ 3)⁻¹) • (volume : Measure Space) := by
    have h := Measure.map_addHaar_smul (volume : Measure Space) ht.ne'
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos ht 3))] at h
    exact h
  have h₂ : lineDilate t = Prod.map id fun y : Space => t • y := rfl
  rw [h₂, ← Measure.map_prod_map _ _ measurable_id (measurable_const_smul t), h₁, Measure.map_id,
    Measure.prod_smul_right]

/-- The factor of a derivative under the dilation. -/
@[expose] noncomputable def lineFactor (t : ℝ) : Fin 4 → ℝ := Fin.cases 1 fun _ => t

theorem lineFactor_mem {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (i : Fin 4) :
    0 < lineFactor t i ∧ lineFactor t i ≤ 1 := by
  refine Fin.cases ⟨one_pos, le_rfl⟩ (fun j => ⟨h0, h1⟩) i

/-- The test function which corresponds to a translation and a dilation. -/
@[expose] noncomputable def lineShiftTest (t : ℝ) (w : Cell) (φ : Ball) : Ball :=
  ⟨fun y => (φ : Cell → ℝ) (y.1 + w.1, t⁻¹ • y.2 + w.2), mem_joinedSmoothAlgebra
    ((joinedSmoothAlgebra_contDiff φ).comp ((contDiff_fst.add contDiff_const).prodMk
      ((contDiff_snd.const_smul t⁻¹).add contDiff_const)))⟩

variable {t r : ℝ} {φ : Ball}

theorem lineShiftTest_periodic (hφ : φ ∈ joinedLinearBallPeriodic) (w : Cell) :
    lineShiftTest t w φ ∈ joinedLinearBallPeriodic := fun n y => by
  refine Eq.trans (congrArg (φ : Cell → ℝ) ?_) (hφ n (y.1 + w.1, t⁻¹ • y.2 + w.2))
  refine Prod.ext (add_right_comm _ _ _) ?_
  change t⁻¹ • (y.2 + 0) + w.2 = t⁻¹ • y.2 + w.2 + 0
  rw [add_zero, add_zero]

theorem lineTorusFun_shiftTest (hφ : φ ∈ joinedLinearBallPeriodic) (w : Cell) (p : Circle₂ × Space) :
    lineTorusFun (lineShiftTest t w φ) p = lineTorusFun φ (lineDilate t⁻¹ p + lineTorusPoint w) := by
  obtain ⟨y, rfl⟩ := surjective_lineTorusPoint p
  rw [lineTorusFun_point (lineShiftTest_periodic hφ w)]
  have h : lineDilate t⁻¹ (lineTorusPoint y) + lineTorusPoint w =
      lineTorusPoint (y.1 + w.1, t⁻¹ • y.2 + w.2) := by
    change lineTorusPoint (y.1, t⁻¹ • y.2) + lineTorusPoint w = _
    rw [← lineTorusPoint_add]
    rfl
  rw [h, lineTorusFun_point hφ]
  rfl

theorem linePhys_shiftTest (q : JoinedParams) (ht : 0 < t) (w : Cell) (i : Fin 4) (φ : Ball) :
    lineFactor t i • q.linePhys i (lineShiftTest t w φ) = lineShiftTest t w (q.linePhys i φ) := by
  refine Subtype.ext (funext fun y => ?_)
  let A : Cell → Cell := fun y => (y.1 + w.1, t⁻¹ • y.2 + w.2)
  let L : Cell →L[ℝ] Cell := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space).prod
    (t⁻¹ • ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space)
  have hA : HasFDerivAt A L y :=
    (hasFDerivAt_fst.add_const _).prodMk ((hasFDerivAt_snd.const_smul t⁻¹).add_const _)
  have h₁ : HasFDerivAt ((φ : Cell → ℝ) ∘ A) ((fderiv ℝ (φ : Cell → ℝ) (A y)).comp L) y :=
    ((joinedSmoothAlgebra_contDiff φ).differentiable (by simp) _).hasFDerivAt.comp y hA
  have h₂ : lineFactor t i • L (q.lineStep i) = q.lineStep i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · refine Prod.ext (one_smul ℝ _) ?_
      change (1 : ℝ) • t⁻¹ • (0 : Space) = 0
      rw [smul_zero, smul_zero]
    · refine Prod.ext ?_ (smul_inv_smul₀ ht.ne' _)
      change t • (0 : ℝ) • q.ε⁻¹ • q.Ω = (0 : ℝ) • q.ε⁻¹ • q.Ω
      rw [zero_smul, smul_zero]
  change lineFactor t i * (q.linePhys i (lineShiftTest t w φ) : Cell → ℝ) y =
    (q.linePhys i φ : Cell → ℝ) (A y)
  rw [linePhys_eq_fderiv, linePhys_eq_fderiv]
  change lineFactor t i * fderiv ℝ ((φ : Cell → ℝ) ∘ A) y (q.lineStep i) = _
  rw [h₁.fderiv, ← smul_eq_mul, ← map_smul]
  change fderiv ℝ (φ : Cell → ℝ) (A y) (L (lineFactor t i • q.lineStep i)) = _
  rw [map_smul, h₂]

/-- The function `v` on the torus times space is the weak derivative of `u` in the direction `i`,
tested with smooth periodic functions supported in `|y| < ρ`. -/
@[expose] def LineWeak (q : JoinedParams) (i : Fin 4) (u v : Circle₂ × Space → ℝ) (ρ : ℝ) : Prop :=
  ∀ φ : Ball, φ ∈ joinedLinearBallPeriodic → ∀ ρ' < ρ, (∀ y : Cell, ρ' ≤ ‖y.2‖ → (φ : Cell → ℝ) y = 0) →
    ∫ p, u p * lineTorusFun (q.linePhys i φ) p ∂lineTorusVolume =
      -∫ p, v p * lineTorusFun φ p ∂lineTorusVolume

section Support

/-- A function on the torus of a function with bounded support has compact support. -/
theorem hasCompactSupport_lineTorusFun {ρ : ℝ} (h : ∀ y : Cell, ρ ≤ ‖y.2‖ → (φ : Cell → ℝ) y = 0) :
    HasCompactSupport (lineTorusFun φ) :=
  HasCompactSupport.intro ((isCompact_univ (X := Circle₂)).prod (isCompact_closedBall (0 : Space) ρ))
    fun p hp => h _ (by
      rw [lineTorusRep_snd]
      exact (not_le.1 fun h => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩).le)

theorem lintegral_lineTorusFun_sq_ne_top {ρ : ℝ} (hφ : φ ∈ joinedLinearBallPeriodic)
    (h : ∀ y : Cell, ρ ≤ ‖y.2‖ → (φ : Cell → ℝ) y = 0) :
    ∫⁻ p, ENNReal.ofReal (lineTorusFun φ p ^ 2) ∂lineTorusVolume ≠ ⊤ := by
  have hm : MemLp (lineTorusFun φ) 2 lineTorusVolume :=
    (continuous_lineTorusFun hφ).memLp_of_hasCompactSupport (hasCompactSupport_lineTorusFun h)
  rw [← line_ofReal_norm_toLp_sq hm]
  exact ENNReal.ofReal_ne_top

theorem linePhys_eq_zero_of_support (q : JoinedParams) (i : Fin 4) {ρ : ℝ}
    (h : ∀ y : Cell, ρ ≤ ‖y.2‖ → (φ : Cell → ℝ) y = 0) {y : Cell} (hy : ρ < ‖y.2‖) :
    (q.linePhys i φ : Cell → ℝ) y = 0 := by
  have hc : Continuous fun y : Cell => ‖y.2‖ := continuous_norm.comp continuous_snd
  have h₁ : (φ : Cell → ℝ) =ᶠ[𝓝 y] fun _ => 0 :=
    (hc.continuousAt.eventually (lt_mem_nhds hy)).mono fun x hx => h x (le_of_lt hx)
  rw [linePhys_eq_fderiv, h₁.fderiv_eq, fderiv_const_apply]
  rfl

/-- An integral over the torus times the unit ball of a function which vanishes outside. -/
theorem integral_ball_eq {f : Circle₂ × Space → ℝ} (h : ∀ p : Circle₂ × Space, 1 ≤ ‖p.2‖ → f p = 0) :
    ∫ p, f p ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict (Metric.ball 0 1)) =
      ∫ p, f p ∂lineTorusVolume := by
  have h₁ : (volume : Measure Circle₂).prod ((volume : Measure Space).restrict (Metric.ball 0 1)) =
      lineTorusVolume.restrict ((univ : Set Circle₂) ×ˢ Metric.ball (0 : Space) 1) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h₁]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
    h p (not_lt.1 fun h => hp ⟨mem_univ _, mem_ball_zero_iff.2 h⟩)

end Support

/-- The pairing with a translated test after the dilation. -/
private theorem integral_dilate (ht : 0 < t) {u : Circle₂ × Space → ℝ} (hu : Measurable u)
    (hφ : φ ∈ joinedLinearBallPeriodic) (w : Cell) :
    ∫ p, u (lineDilate t p) * lineTorusFun φ (p + lineTorusPoint w) ∂lineTorusVolume =
      (t ^ 3)⁻¹ * ∫ p, u p * lineTorusFun (lineShiftTest t w φ) p ∂lineTorusVolume := by
  let F : Circle₂ × Space → ℝ := fun p => u p * lineTorusFun (lineShiftTest t w φ) p
  have hF : Measurable F :=
    hu.mul (continuous_lineTorusFun (lineShiftTest_periodic hφ w)).measurable
  have h₁ : ∫ p, u (lineDilate t p) * lineTorusFun φ (p + lineTorusPoint w) ∂lineTorusVolume =
      ∫ p, F (lineDilate t p) ∂lineTorusVolume := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change _ = u (lineDilate t p) * lineTorusFun (lineShiftTest t w φ) (lineDilate t p)
    have h : lineDilate t⁻¹ (lineDilate t p) = p := Prod.ext rfl (inv_smul_smul₀ ht.ne' _)
    rw [lineTorusFun_shiftTest hφ, h]
  rw [h₁, ← integral_map (continuous_lineDilate t).measurable.aemeasurable
    hF.aestronglyMeasurable, map_lineDilate ht, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg ht.le 3)), smul_eq_mul]

variable {q : JoinedParams} {i : Fin 4} {K : Cell → ℝ} {u v : Circle₂ × Space → ℝ}

theorem lintegral_dilate_sq (ht : 0 < t) (hu : Measurable u) :
    ∫⁻ p, ENNReal.ofReal (u (lineDilate t p) ^ 2) ∂lineTorusVolume =
      ENNReal.ofReal ((t ^ 3)⁻¹) * ∫⁻ p, ENNReal.ofReal (u p ^ 2) ∂lineTorusVolume := by
  rw [← lintegral_map (hu.pow_const 2).ennreal_ofReal (continuous_lineDilate t).measurable,
    map_lineDilate ht, lintegral_smul_measure, smul_eq_mul]

/-- The dilated averages of a function and of its weak derivative are related by the weak
derivative, with the factor of the dilation, on the unit ball. -/
theorem LineWeak.mollify (h : LineWeak q i u v 1) (hK : LineKernel K r) (ht : 0 < t)
    (htr : t * (1 + r) < 1) (hu : Measurable u) (hv : Measurable v)
    (hu₂ : ∫⁻ p, ENNReal.ofReal (u p ^ 2) ∂lineTorusVolume ≠ ⊤)
    (hv₂ : ∫⁻ p, ENNReal.ofReal (v p ^ 2) ∂lineTorusVolume ≠ ⊤) :
    LineWeak q i (lineMollify K (u ∘ lineDilate t))
      (fun p => lineFactor t i * lineMollify K (v ∘ lineDilate t) p) 1 := by
  intro φ hφ ρ hρ hz
  have hφ' := linePhys_mem_periodic q i hφ
  have hm := (continuous_lineDilate t).measurable
  have hfin {u : Circle₂ × Space → ℝ} (hu : Measurable u)
      (hu₂ : ∫⁻ p, ENNReal.ofReal (u p ^ 2) ∂lineTorusVolume ≠ ⊤) :
      ∫⁻ p, ENNReal.ofReal ((u ∘ lineDilate t) p ^ 2) ∂lineTorusVolume ≠ ⊤ :=
    (lintegral_dilate_sq ht hu).trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu₂)
  have hz' (y : Cell) (hy : 1 ≤ ‖y.2‖) : (q.linePhys i φ : Cell → ℝ) y = 0 :=
    linePhys_eq_zero_of_support q i hz (hρ.trans_le hy)
  rw [integral_lineMollify_mul hK (hu.comp hm) (hfin hu hu₂)
    (continuous_lineTorusFun hφ').measurable (lintegral_lineTorusFun_sq_ne_top hφ' hz')]
  have h₁ : ∫ p, lineFactor t i * lineMollify K (v ∘ lineDilate t) p * lineTorusFun φ p
      ∂lineTorusVolume = lineFactor t i * ∫ w, K w * ∫ p, (v ∘ lineDilate t) p *
        lineTorusFun φ (p + lineTorusPoint w) ∂lineTorusVolume := by
    rw [← integral_lineMollify_mul hK (hv.comp hm) (hfin hv hv₂)
      (continuous_lineTorusFun hφ).measurable (lintegral_lineTorusFun_sq_ne_top hφ hz),
      ← integral_const_mul]
    simp only [mul_assoc]
  rw [h₁, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change K w * ∫ p, u (lineDilate t p) * lineTorusFun (q.linePhys i φ) (p + lineTorusPoint w)
    ∂lineTorusVolume = -(lineFactor t i * (K w * ∫ p, v (lineDilate t p) *
      lineTorusFun φ (p + lineTorusPoint w) ∂lineTorusVolume))
  rcases le_or_gt r ‖w‖ with hw | hw
  · rw [hK.support w hw, zero_mul, zero_mul, mul_zero, neg_zero]
  · have hshift := h (lineShiftTest t w φ) (lineShiftTest_periodic hφ w) (t * (1 + r)) htr
      fun y hy => by
        refine hz _ (hρ.le.trans ?_)
        change 1 ≤ ‖t⁻¹ • y.2 + w.2‖
        have h₂ : 1 + r ≤ ‖t⁻¹ • y.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ht).le, le_inv_mul_iff₀ ht]
          exact hy
        have h₃ := norm_sub_norm_le (t⁻¹ • y.2) (-w.2)
        rw [sub_neg_eq_add, norm_neg] at h₃
        linarith [norm_snd_le w]
    have h₂ : ∫ p, u p * lineTorusFun (lineShiftTest t w (q.linePhys i φ)) p ∂lineTorusVolume =
        lineFactor t i * ∫ p, u p * lineTorusFun (q.linePhys i (lineShiftTest t w φ)) p
          ∂lineTorusVolume := by
      rw [← linePhys_shiftTest q ht w i φ, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change u p * (lineFactor t i * _) = lineFactor t i * (u p * _)
      exact mul_left_comm _ _ _
    rw [integral_dilate ht hu hφ', integral_dilate ht hv hφ, h₂, hshift]
    ring

/-- A smooth function whose weak derivative on the open unit ball is a smooth function has this
derivative at the points of the ball. -/
theorem LineWeak.eq_of_smooth {g h : Ball} (hg : g ∈ joinedLinearBallPeriodic)
    (hh : h ∈ joinedLinearBallPeriodic) (hw : LineWeak q i (lineTorusFun g) (lineTorusFun h) 1)
    {y : Cell} (hy : ‖y.2‖ < 1) : (q.linePhys i g : Cell → ℝ) y = (h : Cell → ℝ) y := by
  obtain ⟨b, hb₁, hb₂⟩ := exists_between (show ‖y.2‖ ^ 2 < 1 by nlinarith [norm_nonneg y.2])
  have hb₀ : 0 < b := (sq_nonneg _).trans_lt hb₁
  let a : ℝ := ‖y.2‖ ^ 2
  let χ : Ball := ⟨fun z => lineRadialCut a b z.2, mem_joinedSmoothAlgebra
    (contDiff_lineRadialCut.comp contDiff_snd)⟩
  have hχ : χ ∈ joinedLinearBallPeriodic := fun n z =>
    congrArg (lineRadialCut a b) (add_zero z.2)
  have hg' := linePhys_mem_periodic q i hg
  let d : Ball := q.linePhys i g - h
  have hd : d ∈ joinedLinearBallPeriodic := sub_mem hg' hh
  let φ : Ball := χ * d
  have hφ : φ ∈ joinedLinearBallPeriodic := mul_mem hχ hd
  have hφ' := linePhys_mem_periodic q i hφ
  have hρ : Real.sqrt b < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hb₀.le hb₂
  have hz (z : Cell) (hzb : Real.sqrt b ≤ ‖z.2‖) : (φ : Cell → ℝ) z = 0 := by
    refine mul_eq_zero_of_left (lineRadialCut_eq_zero hb₁ ?_) _
    exact (Real.sqrt_le_left (norm_nonneg _)).1 hzb
  have hz₁ (p : Circle₂ × Space) (hp : 1 ≤ ‖p.2‖) : lineTorusFun φ p = 0 :=
    hz _ (by rw [lineTorusRep_snd]; exact hρ.le.trans hp)
  have hz₂ (p : Circle₂ × Space) (hp : 1 ≤ ‖p.2‖) : lineTorusFun (q.linePhys i φ) p = 0 :=
    linePhys_eq_zero_of_support q i hz (by rw [lineTorusRep_snd]; exact hρ.trans_le hp)
  have hc := hasCompactSupport_lineTorusFun hz
  have hts : tsupport (lineTorusFun φ) ⊆ (univ : Set Circle₂) ×ˢ Metric.ball (0 : Space) 1 := by
    refine (closure_minimal (fun p hp => ?_) (isClosed_univ.prod
      Metric.isClosed_closedBall)).trans (prod_mono_right (Metric.closedBall_subset_ball hρ))
    refine ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 fun h' => hp (hz _ ?_))⟩
    rw [lineTorusRep_snd]
    exact h'.le
  have h₁ := hasPartialOn_linePhys (q := q) hg (Or.inl subset_rfl) i (contDiff_lineTorusFun hφ) hc hts
  rw [timeLineOutwardExtPartial_lineTorusFun q hφ hφ',
    integral_ball_eq fun p hp => mul_eq_zero_of_right _ (hz₂ p hp),
    integral_ball_eq fun p hp => mul_eq_zero_of_right _ (hz₁ p hp), hw φ hφ _ hρ hz, neg_inj] at h₁
  have hint {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) :
      Integrable (fun p => lineTorusFun u p * lineTorusFun φ p) lineTorusVolume :=
    ((continuous_lineTorusFun hu).mul (continuous_lineTorusFun hφ)).integrable_of_hasCompactSupport
      hc.mul_left
  have h₂ : ∫ p, lineTorusFun χ p * lineTorusFun d p ^ 2 ∂lineTorusVolume = 0 := by
    rw [← sub_eq_zero.2 h₁.symm, ← integral_sub (hint hg') (hint hh)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change lineTorusFun χ p * lineTorusFun d p ^ 2 =
      lineTorusFun (q.linePhys i g) p * (lineTorusFun χ p * lineTorusFun d p) -
        lineTorusFun h p * (lineTorusFun χ p * lineTorusFun d p)
    rw [← sub_mul]
    change _ = lineTorusFun d p * _
    ring
  have hcont : Continuous fun p => lineTorusFun χ p * lineTorusFun d p ^ 2 :=
    (continuous_lineTorusFun hχ).mul ((continuous_lineTorusFun hd).pow 2)
  have hsupp : HasCompactSupport fun p => lineTorusFun χ p * lineTorusFun d p ^ 2 := by
    refine HasCompactSupport.intro hc.isCompact fun p hp => ?_
    have h₃ : lineTorusFun φ p = 0 := image_eq_zero_of_notMem_tsupport hp
    change lineTorusFun χ p * lineTorusFun d p = 0 at h₃
    rw [pow_two, ← mul_assoc, h₃, zero_mul]
  have hnn : 0 ≤ fun p => lineTorusFun χ p * lineTorusFun d p ^ 2 := fun p =>
    mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)
  have h₃ := (integral_eq_zero_iff_of_nonneg hnn (hcont.integrable_of_hasCompactSupport hsupp)).1 h₂
  have h₄ := congrFun (Continuous.ae_eq_iff_eq lineTorusVolume hcont continuous_const |>.1 h₃)
    (lineTorusPoint y)
  simp only [lineTorusFun_point hχ, lineTorusFun_point hd] at h₄
  have h₅ : (χ : Cell → ℝ) y = 1 := lineRadialCut_eq_one hb₁ le_rfl
  rw [h₅, one_mul] at h₄
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₄)

end NLW
