module

public import NLW.Acoustic.JoinedLinearLineDilate
import all NLW.Acoustic.AcousticTubeLimit
import all NLW.Acoustic.GraphCarrierDensityBridge
import all NLW.Acoustic.JoinedLinearLineAverage
import all NLW.Acoustic.JoinedLinearLineParts
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth approximations of the sources

Proposition 5.3(ii). A source with `k` weak derivatives in the four physical directions on the torus
times the unit ball is the weak limit in `L²` of smooth periodic functions whose directional norms
are at most three times the norm of the source. This file contains only the estimates of the dilated
averages used for this; the statement is `exists_smooth_source` in `JoinedLinearLineLimit`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
local notation "τB" => Measure.prod (volume : Measure Circle₂)
  (Measure.restrict (volume : Measure Space) (Metric.ball 0 1))

local instance joinedLinearLineSmooth_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable
  joinedLinearLineParts_circle_isAddHaar joinedLinearLineAverage_isAddHaar₀
  joinedLinearLineAverage_isAddHaar

/-- The torus times the open unit ball. -/
private noncomputable def cyl : Set (Circle₂ × Space) := univ ×ˢ Metric.ball 0 1

private theorem measurableSet_cyl : MeasurableSet cyl :=
  MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet

private theorem restrict_cyl : lineTorusVolume.restrict cyl = τB := by
  rw [cyl, ← Measure.prod_restrict, Measure.restrict_univ]

variable {k : ℕ} (S : TimeLineOutwardExtTorusJet k (Metric.ball (0 : Space) 1))

/-- The extension by zero of a component of a jet. -/
private noncomputable def ext (a : AcousticMultiIndex k) : Circle₂ × Space → ℝ := cyl.indicator (S a)

private theorem measurable_ext (a : AcousticMultiIndex k) : Measurable (ext S a) :=
  (Lp.stronglyMeasurable (S a)).measurable.indicator measurableSet_cyl

private theorem lintegral_ext (a : AcousticMultiIndex k) :
    ∫⁻ p, ENNReal.ofReal (ext S a p ^ 2) ∂lineTorusVolume = ENNReal.ofReal (‖S a‖ ^ 2) := by
  have h₁ : (fun p => ENNReal.ofReal (ext S a p ^ 2)) =
      cyl.indicator fun p => ENNReal.ofReal (S a p ^ 2) := by
    funext p
    by_cases hp : p ∈ cyl
    · rw [ext, indicator_of_mem hp, indicator_of_mem hp]
    · rw [ext, indicator_of_notMem hp, indicator_of_notMem hp, zero_pow two_ne_zero,
        ENNReal.ofReal_zero]
  rw [h₁, lintegral_indicator measurableSet_cyl, restrict_cyl,
    ← line_ofReal_norm_toLp_sq (Lp.memLp (S a)), Lp.toLp_coeFn]

private theorem lintegral_ext_ne_top (a : AcousticMultiIndex k) :
    ∫⁻ p, ENNReal.ofReal (ext S a p ^ 2) ∂lineTorusVolume ≠ ⊤ := by
  rw [lintegral_ext]
  exact ENNReal.ofReal_ne_top

private theorem integral_ext (a : AcousticMultiIndex k) (f : Circle₂ × Space → ℝ) :
    ∫ p, ext S a p * f p ∂lineTorusVolume = ∫ p, S a p * f p ∂τB := by
  have h₁ : (fun p => ext S a p * f p) = cyl.indicator fun p => S a p * f p := by
    funext p
    by_cases hp : p ∈ cyl
    · rw [ext, indicator_of_mem hp, indicator_of_mem hp]
    · rw [ext, indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]
  rw [h₁, integral_indicator measurableSet_cyl, restrict_cyl]

variable {S} {q : JoinedParams}

/-- The relations of a jet in terms of the extensions by zero. -/
private theorem lineWeak_ext {a c : AcousticMultiIndex k} {i : Fin 4}
    (h : HasTimeLineOutwardExtPartialOn q.lineDirection (Metric.ball (0 : Space) 1) i (S a) (S c)) :
    LineWeak q i (ext S a) (ext S c) 1 := by
  intro φ hφ ρ hρ hz
  have hφ' := linePhys_mem_periodic q i hφ
  have hts : tsupport (lineTorusFun φ) ⊆ (univ : Set Circle₂) ×ˢ Metric.ball (0 : Space) 1 := by
    refine (closure_minimal (fun p hp => ?_) (isClosed_univ.prod
      Metric.isClosed_closedBall)).trans (prod_mono_right (Metric.closedBall_subset_ball hρ))
    refine ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 fun h' => hp (hz _ ?_))⟩
    rw [lineTorusRep_snd]
    exact h'.le
  have h₁ := h (lineTorusFun φ) (contDiff_lineTorusFun hφ) (hasCompactSupport_lineTorusFun hz) hts
  rw [timeLineOutwardExtPartial_lineTorusFun q hφ hφ'] at h₁
  rw [integral_ext, integral_ext]
  exact h₁

private theorem order_predecessor (c : AcousticMultiIndex k) :
    c = AcousticMultiIndex.zero k ∨ ∃ (a : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor c i ∧
      a.order < c.order := by
  rcases acoustic_predecessor c with h | ⟨a, i, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, i, h, by rw [acoustic_order_successor h]; exact Nat.lt_succ_self _⟩

/-- The derivatives of a dilated average of a source in the open unit ball. -/
private theorem exists_factor {K : Cell → ℝ} {r t : ℝ} (hK : LineKernel K r) (ht : 0 < t) (ht₁ : t ≤ 1)
    (htr : t * (1 + r) < 1)
    (hS : ∀ (a c : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor c i →
      HasTimeLineOutwardExtPartialOn q.lineDirection (Metric.ball (0 : Space) 1) i (S a) (S c))
    {g : AcousticMultiIndex k → Ball} (hg : ∀ a, g a ∈ joinedLinearBallPeriodic)
    (hgS : ∀ a, lineTorusFun (g a) = lineMollify K (ext S a ∘ lineDilate t))
    (c : AcousticMultiIndex k) : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ ∀ y : Cell, ‖y.2‖ < 1 →
      (lineMulti q (fun j => (c.1 j : ℕ)) (g (AcousticMultiIndex.zero k)) : Cell → ℝ) y =
        m * (g c : Cell → ℝ) y := by
  induction hn : c.order using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    rcases order_predecessor c with rfl | ⟨a, i, h, hlt⟩
    · refine ⟨1, zero_le_one, le_rfl, fun y _ => ?_⟩
      rw [one_mul]
      rfl
    · obtain ⟨m, hm₀, hm₁, hm⟩ := ih a.order (hn ▸ hlt) a rfl
      obtain ⟨hf₀, hf₁⟩ := lineFactor_mem ht ht₁ i
      refine ⟨m * lineFactor t i, mul_nonneg hm₀ hf₀.le, (mul_le_of_le_one_left hf₀.le hm₁).trans hf₁, fun y hy => ?_⟩
      have hw := (lineWeak_ext (hS a c i h)).mollify hK ht htr (measurable_ext S a)
        (measurable_ext S c) (lintegral_ext_ne_top S a) (lintegral_ext_ne_top S c)
      have hw' : LineWeak q i (lineTorusFun (g a)) (lineTorusFun (lineFactor t i • g c)) 1 := by
        have h₂ : lineTorusFun (lineFactor t i • g c) = fun p =>
            lineFactor t i * lineMollify K (ext S c ∘ lineDilate t) p := by
          funext p
          rw [← hgS]
          rfl
        rw [hgS, h₂]
        exact hw
      have h₁ := hw'.eq_of_smooth (hg a) (joinedLinearBallPeriodic.smul_mem (hg c) _) hy
      rw [lineMulti_successor h]
      have h₂ : (lineMulti q (fun j => (a.1 j : ℕ)) (g (AcousticMultiIndex.zero k)) : Cell → ℝ)
          =ᶠ[𝓝 y] ((m • g a : Ball) : Cell → ℝ) := by
        have hc : Continuous fun y : Cell => ‖y.2‖ := continuous_norm.comp continuous_snd
        exact (hc.continuousAt.eventually (gt_mem_nhds hy)).mono fun x hx => hm x hx
      rw [linePhys_eq_fderiv, h₂.fderiv_eq, ← linePhys_eq_fderiv, Derivation.map_smul]
      change m * (q.linePhys i (g a) : Cell → ℝ) y = _
      rw [h₁]
      change m * (lineFactor t i * (g c : Cell → ℝ) y) = _
      ring

/-- The norm of the jet of a dilated average of a source. -/
private theorem norm_smooth_le {K : Cell → ℝ} {r t : ℝ} (hK : LineKernel K r) (ht : 0 < t)
    (ht₁ : t ≤ 1) (ht₂ : 1 / 2 ≤ t) (htr : t * (1 + r) < 1)
    (hS : ∀ (a c : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor c i →
      HasTimeLineOutwardExtPartialOn q.lineDirection (Metric.ball (0 : Space) 1) i (S a) (S c))
    {g : AcousticMultiIndex k → Ball} (hg : ∀ a, g a ∈ joinedLinearBallPeriodic)
    (hgS : ∀ a, lineTorusFun (g a) = lineMollify K (ext S a ∘ lineDilate t)) :
    ‖lineTorusJet q k (hg (AcousticMultiIndex.zero k))‖ ≤ 3 * ‖S‖ := by
  have hone (a : AcousticMultiIndex k) :
      ‖lineTorusJet q k (hg (AcousticMultiIndex.zero k)) a‖ ^ 2 ≤ 9 * ‖S a‖ ^ 2 := by
    obtain ⟨m, hm₀, hm₁, hm⟩ := exists_factor hK ht ht₁ htr hS hg hgS a
    have h₁ : ENNReal.ofReal (‖lineTorusJet q k (hg (AcousticMultiIndex.zero k)) a‖ ^ 2) ≤
        ENNReal.ofReal (9 * ‖S a‖ ^ 2) := by
      refine (line_ofReal_norm_toLp_sq (memLp_lineTorus (continuous_lineTorusFun
        (lineMulti_mem_periodic q (fun j => (a.1 j : ℕ)) (hg _))))).trans_le ?_
      have hmem : ∀ᵐ p ∂τB, p.2 ∈ Metric.ball (0 : Space) 1 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
      have h₂ : ∫⁻ p, ENNReal.ofReal (lineTorusFun (lineMulti q (fun j => (a.1 j : ℕ))
          (g (AcousticMultiIndex.zero k))) p ^ 2) ∂τB ≤
            ∫⁻ p, ENNReal.ofReal (lineTorusFun (g a) p ^ 2) ∂τB := by
        refine lintegral_mono_ae (hmem.mono fun p hp => ENNReal.ofReal_le_ofReal ?_)
        have h₃ : lineTorusFun (lineMulti q (fun j => (a.1 j : ℕ)) (g (AcousticMultiIndex.zero k))) p =
            m * lineTorusFun (g a) p := hm _ (by
          rw [lineTorusRep_snd]
          exact mem_ball_zero_iff.1 hp)
        rw [h₃, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hm₀ hm₁)
      have h₄ : ∫⁻ p, ENNReal.ofReal (lineTorusFun (g a) p ^ 2) ∂τB ≤
          ∫⁻ p, ENNReal.ofReal (lineTorusFun (g a) p ^ 2) ∂lineTorusVolume := by
        rw [← restrict_cyl]
        exact setLIntegral_le_lintegral _ _
      refine h₂.trans (h₄.trans ?_)
      rw [hgS a]
      refine (lintegral_lineMollify_sq_le hK ((measurable_ext S a).comp
        (continuous_lineDilate t).measurable)).trans ?_
      refine (lintegral_dilate_sq ht (measurable_ext S a)).trans_le ?_
      rw [lintegral_ext, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg ht.le 3))]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [inv_le_comm₀ (pow_pos ht 3) (by norm_num)]
      have h₅ := pow_le_pow_left₀ (by norm_num) ht₂ 3
      norm_num at h₅ ⊢
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h₁
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (hone a).trans_eq ?_
  norm_num

end NLW
