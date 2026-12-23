module

public import NLW.Acoustic.JoinedLinearSeedLocalBall
public import NLW.Acoustic.JoinedLinearSeedLocalWord
import all NLW.Acoustic.JoinedLinearShiftedVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square integrals over a chart below the interface

Lemma 5.2(i). The integral of a periodic function of the outer variables, read in the ball
coordinates over a ball of angles of radius `r ≤ 1 / 2` and the part `0.85 < κ < K` of the
hyperbolic ball of radius `r` about `c`, is bounded by its integral in the localized measure of the
outer interval with center in the direction of `c`. The constant is numerical: the hyperbolic volume
is at most `R_*² dx dω` there. The conditions `JoinedLinearOrderRange` and `α L K ≤ 1 / 2` are
assumed.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell

private theorem time_eq (x : Space) : joinedHyperboloidTime x = √(1 + ‖x‖ ^ 2) := rfl

private theorem measurable_time : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ := by
  have h : Continuous joinedHyperboloidTime := by
    unfold joinedHyperboloidTime
    exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  exact h.measurable.inv.ennreal_ofReal

namespace JoinedParams

variable {q : JoinedParams}

/-- The Jacobian: the radial part of the hyperbolic volume is at most `R_*² dx`, for `κ > 0.85`. -/
private theorem volume_le_rate (hq : JoinedLinearOrderRange q) (hK : q.α * q.L * q.K ≤ 1 / 2) {s : ℝ}
    (hs : 0 < s) (hκ : 17 / 20 ≤ radialKappa q.α q.L (Real.arsinh s)) :
    s ^ 2 * (√(1 + s ^ 2))⁻¹ ≤ q.S ^ 2 * q.outerRate s := by
  set κ := radialKappa q.α q.L (Real.arsinh s) with hκ₀
  have hT : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hε := q.eps_pos
  have hαL := mul_pos q.alpha_pos q.L_pos
  -- the square of the radius in terms of `κ`
  have h₁ : s ^ 2 * (4 * (q.α * q.L) * κ) ≤ 1 := by
    have h₂ : q.α * q.L * κ = Real.exp (-2 * Real.arsinh s) :=
      mul_radial_kappa_eq_exp q.alpha_pos.ne' q.L_pos.ne'
    have h₃ : s = (Real.exp (Real.arsinh s) - Real.exp (-Real.arsinh s)) / 2 := by
      rw [← Real.sinh_eq, Real.sinh_arsinh]
    have h₄ := Real.exp_pos (-Real.arsinh s)
    have h₅ : Real.exp (Real.arsinh s) * Real.exp (-Real.arsinh s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h₆ : Real.exp (-2 * Real.arsinh s) = Real.exp (-Real.arsinh s) * Real.exp (-Real.arsinh s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h₇ : s * Real.exp (-Real.arsinh s) ≤ 1 / 2 := by
      have h₈ : s * Real.exp (-Real.arsinh s) = (Real.exp (Real.arsinh s) * Real.exp (-Real.arsinh s) -
          Real.exp (-Real.arsinh s) * Real.exp (-Real.arsinh s)) / 2 := by
        linear_combination Real.exp (-Real.arsinh s) * h₃
      linarith only [h₈, h₅, mul_pos h₄ h₄]
    have h₈ : 0 ≤ s * Real.exp (-Real.arsinh s) := (mul_pos hs h₄).le
    have h₉ : s ^ 2 * (4 * (q.α * q.L) * κ) = 4 * (s * Real.exp (-Real.arsinh s)) ^ 2 := by
      rw [mul_assoc 4, h₂, h₆]
      ring
    rw [h₉]
    nlinarith only [h₇, h₈]
  have h₂ : 1 ≤ 16 * (q.α * q.L) * (q.ε ^ 2 * q.S ^ 2) := by
    set r := radialXi q.α q.L 1 with hr
    have h₃ : q.ε * q.S = Real.sinh r := by
      change q.ε * (Real.sinh (radialXi q.α q.L 1) / q.ε) = _
      rw [mul_div_cancel₀ _ hε.ne']
    have h₄ : q.α * q.L = Real.exp (-r) * Real.exp (-r) := by
      have h := mul_radial_kappa_eq_exp (ξ := r) q.alpha_pos.ne' q.L_pos.ne'
      rw [hr, radialKappa_radialXi q.alpha_pos q.L_pos one_pos, mul_one] at h
      rw [h, ← Real.exp_add]
      congr 1
      ring
    have h₅ : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h₆ : Real.exp (-r) * Real.exp (-r) ≤ 1 / 2 := by
      rw [← h₄]
      nlinarith only [hK, hq.four_le_K, hαL]
    have h₇ : 1 / 4 ≤ Real.sinh r * Real.exp (-r) := by
      rw [Real.sinh_eq]
      nlinarith only [h₅, h₆]
    have h₈ : 16 * (q.α * q.L) * (q.ε ^ 2 * q.S ^ 2) = 16 * (Real.sinh r * Real.exp (-r)) ^ 2 := by
      rw [← mul_pow, h₃, h₄]
      ring
    rw [h₈]
    nlinarith only [h₇]
  have h₃ : s ^ 2 ≤ q.S ^ 2 * (2 * κ / q.ε) := by
    have hκ' : 0 < κ := by linarith only [hκ]
    have h₄ : s ^ 2 * (4 * (q.α * q.L) * κ) ≤ 16 * (q.α * q.L) * (q.ε ^ 2 * q.S ^ 2) := h₁.trans h₂
    have h₅ : s ^ 2 * κ ≤ 4 * (q.ε ^ 2 * q.S ^ 2) := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (q.α * q.L) by positivity)
      linarith only [h₄]
    have h₆ : 2 * q.ε ^ 3 ≤ κ ^ 2 := by
      have h₇ : q.ε ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hε.le hq.eps_le 3
      nlinarith only [h₇, hκ]
    rw [← mul_div_assoc, le_div_iff₀ hε]
    refine le_of_mul_le_mul_right ?_ hκ'
    have hS := sq_nonneg q.S
    calc
      s ^ 2 * q.ε * κ = q.ε * (s ^ 2 * κ) := by ring
      _ ≤ q.ε * (4 * (q.ε ^ 2 * q.S ^ 2)) := mul_le_mul_of_nonneg_left h₅ hε.le
      _ = 2 * q.S ^ 2 * (2 * q.ε ^ 3) := by ring
      _ ≤ 2 * q.S ^ 2 * κ ^ 2 := mul_le_mul_of_nonneg_left h₆ (by positivity)
      _ = _ := by ring
  have h₄ := mul_le_mul_of_nonneg_right h₃ (inv_pos.2 hT).le
  refine h₄.trans_eq ?_
  rw [outerRate]
  ring

/-- The integral of a periodic function of the outer variables over the shell `0.85 < κ < K` of the
ball, in the hyperbolic volume, is at most its integral over the outer interval with weight one. -/
private theorem lintegral_shell_le (hq : JoinedLinearOrderRange q) (hK : q.α * q.L * q.K ≤ 1 / 2)
    {b : ℝ} (hb : ∀ s ∈ Ioc q.interfaceRadius b, 17 / 20 ≤ radialKappa q.α q.L (Real.arsinh s))
    {h : Outer → ℝ≥0∞} (hm : Measurable h)
    (hper : IsCellPeriodic (fun (p : ℝ × Space) Θ => h (p.1, Θ, p.2))) :
    ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc q.interfaceRadius b},
      ENNReal.ofReal (joinedHyperboloidTime y.2)⁻¹ * h (q.readPoint y) ∂joinedCellVolume ≤
        ∫⁻ z, h z ∂q.outerMeasure none := by
  have ha := q.interfaceRadius_pos
  let I := q.outerOf '' Ioc q.interfaceRadius b
  let W := fun (x : ℝ) (w : UnitSphere) => ∫⁻ Θ, h (x, Θ, (w : Space)) ∂smallTorusMeasure
  have h₁ : ∫⁻ z in {z : Outer | z.1 ∈ I}, h z ∂q.outerMeasure none ≤ ∫⁻ z, h z ∂q.outerMeasure none :=
    setLIntegral_le_lintegral _ _
  refine le_trans ?_ h₁
  have hmr : Measurable fun y : Cell => h (q.readPoint y) := hm.comp q.measurable_readPoint
  refine (lintegral_cell_shell (b := b) ha.le ((measurable_time.comp measurable_snd).mul hmr)).trans_le ?_
  rw [q.lintegral_outerMeasure_none q.measurableSet_outerOf_image q.outerOf_image_subset hm]
  refine lintegral_mono fun w => ?_
  rw [q.lintegral_outerOf_image, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  have hs₀ : 0 < s := ha.trans hs.1
  have hn : ‖s • (w : Space)‖ = s := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one, Real.norm_of_nonneg hs₀.le]
  have hW : ∫⁻ Θ, h (q.readPoint (Θ, s • (w : Space))) ∂smallTorusMeasure = W (q.outerOf s) w := by
    simp only [q.readPoint_smul hs₀]
    exact lintegral_torus_translate (g := fun Θ => h (q.outerOf s, Θ, (w : Space)))
      (hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
        (fun r t => hper (q.outerOf s, (w : Space)) r t) _
  have hW' : ∫⁻ Θ, ENNReal.ofReal (joinedHyperboloidTime (s • (w : Space)))⁻¹ *
      h (q.readPoint (Θ, s • (w : Space))) ∂smallTorusMeasure =
        ENNReal.ofReal (√(1 + s ^ 2))⁻¹ * W (q.outerOf s) w := by
    refine (lintegral_const_mul (μ := smallTorusMeasure)
      (f := fun Θ : Angles => h (q.readPoint (Θ, s • (w : Space)))) _
        (hmr.comp measurable_prodMk_right)).trans ?_
    rw [hW, time_eq, hn]
  change ENNReal.ofReal (s ^ 2) * ∫⁻ Θ, ENNReal.ofReal (joinedHyperboloidTime (s • (w : Space)))⁻¹ *
      h (q.readPoint (Θ, s • (w : Space))) ∂smallTorusMeasure ≤ _ * (_ * W (q.outerOf s) w)
  rw [hW', ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (volume_le_rate hq hK hs₀ (hb s hs))) _

/-- The integral in the localized measure of the outer interval as the one with weight one. -/
private theorem lintegral_outerMeasure_eq (i : Option UnitSphere) {h : Outer → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ z, h z ∂q.outerMeasure i =
      ∫⁻ z, ENNReal.ofReal (q.outerWeight i z.2) * h z ∂q.outerMeasure none := by
  have hw : Measurable fun z : Outer => ENNReal.ofReal (q.outerWeight i z.2) :=
    ((q.continuous_outerWeight i).measurable.comp measurable_snd).ennreal_ofReal
  have h₁ : q.outerMeasure none = ((volume : Measure ℝ).prod (smallCellMeasure q.S)).restrict
      (Icc q.left q.right ×ˢ univ) := by
    change Measure.withDensity _ (fun _ => ENNReal.ofReal (1 : ℝ)) = _
    rw [ENNReal.ofReal_one]
    exact withDensity_one
  rw [h₁]
  exact lintegral_withDensity_eq_lintegral_mul _ hw hm

/-- Lemma 5.2(i): the integral of a periodic function of the outer variables, read over the part
`0.85 < κ < K` of a chart about `c`, is bounded by its integral in the localized measure with center
in the direction of `c`. -/
theorem lintegral_chart_outer_le (hq : JoinedLinearOrderRange q) (hK : q.α * q.L * q.K ≤ 1 / 2)
    (y₀ : UnitSphere) {H : Outer → ℝ≥0∞} (hH : Measurable H)
    (hper : IsCellPeriodic (fun (p : ℝ × Space) Θ => H (p.1, Θ, p.2))) (θ : Angles) (c : Space) {r : ℝ}
    (hr : r ≤ 1 / 2) :
    ∫⁻ t in closedBall θ r, ∫⁻ x in hyperbolicChartClosedBall c r ∩
        {x | 17 / 20 < q.ballKappa x ∧ q.ballKappa x < q.K}, H (q.readPoint (t, x)) ∂hyperbolicChartVolume ≤
      ENNReal.ofReal 3001 * ∫⁻ z, H z ∂q.outerMeasure (some (seedPole y₀ c)) := by
  set p := seedPole y₀ c with hp
  set A := hyperbolicChartClosedBall c r ∩ {x | 17 / 20 < q.ballKappa x ∧ q.ballKappa x < q.K} with hA
  have hκ := q.continuous_ballKappa.measurable
  have hmA : MeasurableSet A := (measurableSet_hyperbolicChartClosedBall _ _).inter
    ((measurableSet_lt measurable_const hκ).inter (measurableSet_lt hκ measurable_const))
  have hmr : Measurable fun y : Cell => H (q.readPoint y) := hH.comp q.measurable_readPoint
  -- the weighted function
  let h : Outer → ℝ≥0∞ := fun z => ENNReal.ofReal (q.outerWeight (some p) z.2) * H z
  have hw : Measurable fun z : Outer => ENNReal.ofReal (q.outerWeight (some p) z.2) :=
    ((q.continuous_outerWeight (some p)).measurable.comp measurable_snd).ennreal_ofReal
  have hm : Measurable h := hw.mul hH
  have hperh : IsCellPeriodic (fun (p : ℝ × Space) Θ => h (p.1, Θ, p.2)) := fun x r s =>
    ⟨congrArg (_ * ·) (hper x r s).1, congrArg (_ * ·) (hper x r s).2⟩
  have hshift : IsCellPeriodic fun (Y : Space) Θ => H (q.readPoint (Θ, Y)) := fun Y r s => by
    have h₁ (Θ : Angles) : q.readPoint (Θ, Y) =
        (q.ballOuter Y, (Θ.1 - (q.phaseAt (hyperbolicRadius Y) • q.Ω).1,
          Θ.2 - (q.phaseAt (hyperbolicRadius Y) • q.Ω).2), ‖Y‖⁻¹ • Y) := rfl
    have h₂ := hper (q.ballOuter Y, ‖Y‖⁻¹ • Y) (r - (q.phaseAt (hyperbolicRadius Y) • q.Ω).1)
      (s - (q.phaseAt (hyperbolicRadius Y) • q.Ω).2)
    constructor
    · change H (q.readPoint ((r + 1, s), Y)) = H (q.readPoint ((r, s), Y))
      rw [h₁, h₁]
      dsimp only
      rw [add_sub_right_comm]
      exact h₂.1
    · change H (q.readPoint ((r, s + 1), Y)) = H (q.readPoint ((r, s), Y))
      rw [h₁, h₁]
      dsimp only
      rw [add_sub_right_comm]
      exact h₂.2
  refine (lintegral_closedBall_prod_le hmr hshift θ hr A).trans ?_
  -- insert the weight
  have h₁ : ∫⁻ x in A, ∫⁻ t, H (q.readPoint (t, x)) ∂smallTorusMeasure ∂hyperbolicChartVolume ≤
      ENNReal.ofReal 3001 *
        ∫⁻ x in A, ∫⁻ t, h (q.readPoint (t, x)) ∂smallTorusMeasure ∂hyperbolicChartVolume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hmA fun x hx => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    have hd : hyperbolicChartDist x c ≤ 1 := le_trans hx.1 (hr.trans (by norm_num))
    change _ ≤ _ * (ENNReal.ofReal (q.outerWeight (some p) (q.readPoint (t, x)).2) * H (q.readPoint (t, x)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    refine le_mul_of_one_le_left bot_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (q.one_le_mul_outerWeight_seedPole y₀ _ hd
      (xiCut_le_of_ballKappa_le hx.2.2.le))
  refine h₁.trans (mul_le_mul_right ?_ _)
  rw [lintegral_outerMeasure_eq (some p) hH]
  -- the shell between the interface and the radius of `κ = 0.85`
  set b := Real.sinh (radialXi q.α q.L (17 / 20)) with hb
  have hαL := mul_pos q.alpha_pos q.L_pos
  have hle {s t : ℝ} : radialKappa q.α q.L s ≤ radialKappa q.α q.L t ↔ t ≤ s := by
    rw [radialKappa, radialKappa, div_le_div_iff_of_pos_right hαL, Real.exp_le_exp]
    constructor <;> intro h <;> linarith only [h]
  have hκb : radialKappa q.α q.L (Real.arsinh b) = 17 / 20 := by
    rw [hb, Real.arsinh_sinh, radialKappa_radialXi q.alpha_pos q.L_pos (by norm_num)]
  let B : Set Space := {x | ‖x‖ ∈ Ioc q.interfaceRadius b}
  have hmB : MeasurableSet B := measurable_norm measurableSet_Ioc
  have hsub : A ⊆ B := fun x hx => by
    refine ⟨(q.ballKappa_lt_iff x).1 hx.2.2, Real.arsinh_le_arsinh.1 (hle.1 ?_)⟩
    rw [hκb]
    exact hx.2.1.le
  have hmh : Measurable fun y : Cell => h (q.readPoint y) := hm.comp q.measurable_readPoint
  have hmG : Measurable fun x : Space => ∫⁻ t, h (q.readPoint (t, x)) ∂smallTorusMeasure :=
    hmh.lintegral_prod_left'
  have h₂ : ∫⁻ x in B, ∫⁻ t, h (q.readPoint (t, x)) ∂smallTorusMeasure ∂hyperbolicChartVolume =
      ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc q.interfaceRadius b},
        ENNReal.ofReal (joinedHyperboloidTime y.2)⁻¹ * h (q.readPoint y) ∂joinedCellVolume := by
    have hset : {y : Cell | ‖y.2‖ ∈ Ioc q.interfaceRadius b} = univ ×ˢ B := by
      ext y
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    have hmF : Measurable fun y : Cell =>
        ENNReal.ofReal (joinedHyperboloidTime y.2)⁻¹ * h (q.readPoint y) :=
      (measurable_time.comp measurable_snd).mul hmh
    rw [hset, joinedCellVolume, ← Measure.prod_restrict, Measure.restrict_univ,
      hyperbolicChartVolume, restrict_withDensity hmB,
      lintegral_withDensity_eq_lintegral_mul _ measurable_time hmG]
    refine Eq.trans (lintegral_congr fun x => ?_) (lintegral_prod_symm' _ hmF).symm
    exact (lintegral_const_mul (μ := smallTorusMeasure) (f := fun t : Angles => h (q.readPoint (t, x)))
      (ENNReal.ofReal (joinedHyperboloidTime x)⁻¹) (hmh.comp measurable_prodMk_right)).symm
  refine (lintegral_mono_set hsub).trans (h₂.trans_le ?_)
  refine lintegral_shell_le hq hK (fun s hs => ?_) hm hperh
  rw [← hκb]
  exact hle.2 (Real.arsinh_le_arsinh.2 hs.2)

end JoinedParams

end NLW
