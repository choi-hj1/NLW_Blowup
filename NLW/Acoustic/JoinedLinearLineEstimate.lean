module

public import NLW.Acoustic.JoinedLinearLineLimit
public import NLW.Acoustic.JoinedLinearLineStep
public import NLW.Acoustic.TimeLineOutwardExtClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional estimate on the torus from the joined solution operators

Proposition 5.3(ii), (5.13). Suppose that the coefficients `A` are continuous and represented by the
joined problem (`LineSeed`): for every `δ > 0` the coefficients of a smooth joined operator of size
`η` through order `44` are within `δ` of `M A` on the open unit ball (the second-order coefficients
after symmetrization), where the factor `M` is periodic, `M ≥ m₀ > 0`, and bounded by `Λ` with its
derivatives of order at most `44` along `∂_τ` and in space. Suppose also that the phase `P₁` is
periodic and vanishes for `κ > K / 2`, and that the joined problem has, with one constant,
directional solution operators of order `40` for all smooth operators of size `2 η`. Then the
operator with the coefficients `A` satisfies the directional estimate on the torus times the unit
ball, for changes of the coefficients supported in `|y| < r₂`, with `r₂` less than the radius of `κ
= 1/2`. The passage from smooth coefficients and sources to those of finite regularity is by weak
limits.
-/

public section

open Filter MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
local notation "τB" => Measure.prod (volume : Measure Circle₂)
  (Measure.restrict (volume : Measure Space) (Metric.ball 0 1))

local instance joinedLinearLineEstimate_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable

variable {q : JoinedParams}

/-- The sum of two small operators. -/
theorem JoinedSmallOperator.LineSmall.lineAdd {E E' : JoinedSmallOperator} {m : ℕ} {η η' : ℝ}
    (h : E.LineSmall q m η) (h' : E'.LineSmall q m η') : (E.lineAdd E').LineSmall q m (η + η') where
  outer_symm k n := congrArg₂ (· + ·) (h.outer_symm k n) (h'.outer_symm k n)
  ball_symm k n := congrArg₂ (· + ·) (h.ball_symm k n) (h'.ball_symm k n)
  outer_periodic := ⟨fun k n => add_mem (h.outer_periodic.1 k n) (h'.outer_periodic.1 k n),
    fun k => add_mem (h.outer_periodic.2.1 k) (h'.outer_periodic.2.1 k),
    add_mem h.outer_periodic.2.2 h'.outer_periodic.2.2⟩
  ball_periodic := ⟨fun k n => add_mem (h.ball_periodic.1 k n) (h'.ball_periodic.1 k n),
    fun k => add_mem (h.ball_periodic.2.1 k) (h'.ball_periodic.2.1 k),
    add_mem h.ball_periodic.2.2 h'.ball_periodic.2.2⟩
  support := by
    have key {e e' : Smooth} (he : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
        (he' : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e' : Outer → ℝ) z = 0) (z : Outer)
        (hz : 1 + q.ε * z.1 < 1 / 4) : ((e + e' : Smooth) : Outer → ℝ) z = 0 := by
      change (e : Outer → ℝ) z + (e' : Outer → ℝ) z = 0
      rw [he z hz, he' z hz, add_zero]
    exact ⟨fun k n => key (h.support.1 k n) (h'.support.1 k n),
      fun k => key (h.support.2.1 k) (h'.support.2.1 k), key h.support.2.2 h'.support.2.2⟩
  transition := JoinedSmallOperator.LineTransition.lineAdd (q := q) h.transition h'.transition
  outer_bound := by
    have key {e e' : Smooth} (he : ∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 →
        |(w.map q.outerField e : Outer → ℝ) z| ≤ η) (he' : ∀ (w : LineOuterWord m) (z : Outer),
        ‖z.2.2‖ = 1 → |(w.map q.outerField e' : Outer → ℝ) z| ≤ η') (w : LineOuterWord m) (z : Outer)
        (hz : ‖z.2.2‖ = 1) : |(w.map q.outerField (e + e') : Outer → ℝ) z| ≤ η + η' := by
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (he w z hz) (he' w z hz))
    exact ⟨fun k n => key (h.outer_bound.1 k n) (h'.outer_bound.1 k n),
      fun k => key (h.outer_bound.2.1 k) (h'.outer_bound.2.1 k),
      key h.outer_bound.2.2 h'.outer_bound.2.2⟩
  ball_bound := by
    have key {e e' : Ball} (he : ∀ (w : LineBallWord m) (y : Cell),
        |(w.map q.ballField e : Cell → ℝ) y| ≤ η) (he' : ∀ (w : LineBallWord m) (y : Cell),
        |(w.map q.ballField e' : Cell → ℝ) y| ≤ η') (w : LineBallWord m) (y : Cell) :
        |(w.map q.ballField (e + e') : Cell → ℝ) y| ≤ η + η' := by
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (he w y) (he' w y))
    exact ⟨fun k n => key (h.ball_bound.1 k n) (h'.ball_bound.1 k n),
      fun k => key (h.ball_bound.2.1 k) (h'.ball_bound.2.1 k),
      key h.ball_bound.2.2 h'.ball_bound.2.2⟩

theorem JoinedSmallOperator.LineSmall.mono {E : JoinedSmallOperator} {m : ℕ} {η η' : ℝ}
    (h : E.LineSmall q m η) (hη : η ≤ η') : E.LineSmall q m η' :=
  { h with
    outer_bound := ⟨fun k n w z hz => (h.outer_bound.1 k n w z hz).trans hη,
      fun k w z hz => (h.outer_bound.2.1 k w z hz).trans hη,
      fun w z hz => (h.outer_bound.2.2 w z hz).trans hη⟩
    ball_bound := ⟨fun k n w y => (h.ball_bound.1 k n w y).trans hη,
      fun k w y => (h.ball_bound.2.1 k w y).trans hη, fun w y => (h.ball_bound.2.2 w y).trans hη⟩ }

/-- Proposition 5.3(ii): the coefficients `A` on the torus times the unit ball are represented by
the joined problem. For every `δ > 0` there are a smooth operator `E`, small of size `η` in the
directional sense through order `44`, and a smooth factor `M` of the equation, bounded below by `m₀`
and bounded by `Λ` with its derivatives of order at most `44` along `∂_τ` and in space, such that
the coefficients of `L + ∂_x P₁ ∂_x + E` in the physical representation differ from those of `M A`
by at most `δ` at all points of the open unit ball. The second order parts are compared after
symmetrization. This is a definition; it is not asserted that it holds for the linearization at the
seed. -/
@[expose] def LineSeed (c : LineChart q) (P₁ : Smooth) (A : Q → Circle₂ × Space → ℝ) (η Λ m₀ : ℝ) :
    Prop :=
  ∀ δ > (0 : ℝ), ∃ (E : JoinedSmallOperator) (M : Ball), E.LineSmall q 44 η ∧
    M ∈ joinedLinearBallPeriodic ∧ (∀ y : Cell, m₀ ≤ (M : Cell → ℝ) y) ∧
      (∀ y : Cell, smallJet (joinedLinearPoint y) q.linePhys 44 M ≤ Λ) ∧
        ∀ y : Cell, ‖y.2‖ < 1 → LineCloseAt (c.physical P₁ E) M A δ y

/-- The zero jet has the Dirichlet condition. -/
private theorem isDirichletJet_zero (v : ℝ × ℝ) :
    IsTimeLineOutwardExtDirichletJet v (0 : TimeLineOutwardExtTorusJet 41 (Metric.ball (0 : Space) 1)) := by
  have h {O : Set Space} (i : Fin 4) (a b : AcousticMultiIndex 41) :
      HasTimeLineOutwardExtPartialOn v O i
        ((0 : TimeLineOutwardExtTorusJet 41 (Metric.ball (0 : Space) 1)) a)
        ((0 : TimeLineOutwardExtTorusJet 41 (Metric.ball (0 : Space) 1)) b) := by
    intro ψ _ _ _
    have h₀ : ∀ᵐ p ∂τB, ((0 : Lp ℝ 2 (τB)) : Circle₂ × Space → ℝ) p = 0 := Lp.coeFn_zero _ _ _
    have h₁ (f : Circle₂ × Space → ℝ) :
        ∫ p, ((0 : Lp ℝ 2 (τB)) : Circle₂ × Space → ℝ) p * f p ∂τB = 0 :=
      (integral_congr_ae (h₀.mono fun p hp => by
        change _ = (0 : ℝ)
        rw [hp, zero_mul])).trans (integral_zero _ _)
    refine (h₁ _).trans ?_
    rw [eq_comm, neg_eq_zero]
    exact h₁ ψ
  exact ⟨fun a b i _ => h i a b, fun b i _ _ => h i _ b⟩

/-- The operator with coefficients on the torus applied to the jet of a smooth periodic function. -/
private theorem sum_jet_eq {U : Ball} (hU : U ∈ joinedLinearBallPeriodic)
    (A : Q → Circle₂ × Space → ℝ) : ∀ᵐ p ∂τB,
      ∑ a, A a p * lineTorusJet q 41 hU (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) a) p =
        lineTorusOp q A U (lineTorusRep p) := by
  have h := ae_all_iff.2 fun a : Q => lineTorusJet_coe (q := q) 41 hU
    (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) a)
  filter_upwards [h] with p hp
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hp a, lineTorusPoint_rep, derivationWord_eq_lineMulti]
  rfl

/-- An error bounded on the period cell is bounded on the torus. -/
private theorem norm_error_le {F : Circle₂ × Space → ℝ} (hF : Continuous F) {G : Cell → ℝ}
    (hFG : ∀ y, F (lineTorusPoint y) = G y) {N : ℝ≥0∞} (hN : N ≠ ⊤) {a : ℝ} (ha : 0 ≤ a)
    (h : ∫⁻ y, ENNReal.ofReal (G y ^ 2)
      ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) ≤
        N * ENNReal.ofReal (a ^ 2)) :
    ‖(memLp_lineTorus hF).toLp F‖ ≤ Real.sqrt (lineTorusConstant⁻¹ * N).toReal * a := by
  refine line_le_of_sq_le (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 lineTorusConstant_ne_zero) hN)
    ha (line_le_inv_mul ?_)
  have hm : Measurable fun p => ENNReal.ofReal (F p ^ 2) := (hF.pow 2).measurable.ennreal_ofReal
  rw [line_ofReal_norm_toLp_sq, ← lintegral_lineTorusPoint _ hm]
  simpa only [hFG] using h

/-- Pairings with functions which tend to zero in `L²`. -/
private theorem tendsto_pairing_zero {F : ℕ → Circle₂ × Space → ℝ} (hF : ∀ n, Continuous (F n))
    (h : Tendsto (fun n => ‖(memLp_lineTorus (hF n)).toLp (F n)‖) atTop (𝓝 0))
    {f : Circle₂ × Space → ℝ} (hf : MemLp f 2 (τB)) :
    Tendsto (fun n => ∫ p, F n p * f p ∂τB) atTop (𝓝 0) := by
  have hpair (n : ℕ) : ∫ p, F n p * f p ∂τB = ⟪hf.toLp f, (memLp_lineTorus (hF n)).toLp (F n)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, (memLp_lineTorus (hF n)).coeFn_toLp] with p hp hp'
    simp only [hp, hp', RCLike.inner_apply, conj_trivial]
  have h₀ : Tendsto (fun n => ‖hf.toLp f‖ * ‖(memLp_lineTorus (hF n)).toLp (F n)‖) atTop (𝓝 0) := by
    have h₁ := h.const_mul ‖hf.toLp f‖
    rwa [mul_zero] at h₁
  refine squeeze_zero_norm (fun n => ?_) h₀
  rw [hpair]
  exact norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) ((memLp_lineTorus (hF n)).toLp (F n))

/-- The torus function of the operator with continuous coefficients. -/
private theorem continuous_torusOp {A : Q → Circle₂ × Space → ℝ} (hA : ∀ a, Continuous (A a))
    {U : Ball} (hU : U ∈ joinedLinearBallPeriodic) :
    Continuous fun p => lineTorusOp q A U (lineTorusRep p) := by
  have h : (fun p => lineTorusOp q A U (lineTorusRep p)) = fun p => ∑ a, A a p *
      lineTorusFun (derivationWord q.linePhys (acousticTubeWord a) U) p := by
    funext p
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lineTorusPoint_rep]
    rfl
  rw [h]
  refine continuous_finsetSum _ fun a _ => (hA a).mul (continuous_lineTorusFun ?_)
  rw [derivationWord_eq_lineMulti]
  exact lineMulti_mem_periodic q _ hU

private theorem torusOp_point {A : Q → Circle₂ × Space → ℝ} {U : Ball}
    (hU : U ∈ joinedLinearBallPeriodic) (y : Cell) :
    lineTorusOp q A U (lineTorusRep (lineTorusPoint y)) = lineTorusOp q A U y := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lineTorusPoint_rep]
  refine congrArg (A a (lineTorusPoint y) * ·) ?_
  have h : derivationWord q.linePhys (acousticTubeWord a) U ∈ joinedLinearBallPeriodic := by
    rw [derivationWord_eq_lineMulti]
    exact lineMulti_mem_periodic q _ hU
  exact lineTorusFun_point h y

/-- The solve on the torus from smooth approximate solutions. -/
private theorem torusSolve_of_approximation {A : Q → Circle₂ × Space → ℝ}
    (hA : ∀ a, Continuous (A a)) {B : ℝ} {N : ℝ≥0∞} (hB : 0 ≤ B) (hN : N ≠ ⊤)
    (h : ∀ δ > (0 : ℝ), ∀ (g : Ball) (hg : g ∈ joinedLinearBallPeriodic), ∀ ε > (0 : ℝ),
      ∃ (U : Ball) (hU : U ∈ joinedLinearBallPeriodic), (∀ y : Cell, ‖y.2‖ = 1 → (U : Cell → ℝ) y = 0) ∧
        ‖lineTorusJet q 41 hU‖ ≤ B * (‖lineTorusJet q 40 hg‖ + ε) ∧
          ∫⁻ y, ENNReal.ofReal ((lineTorusOp q A U y - (g : Cell → ℝ) y) ^ 2)
            ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) ≤
              N * (ENNReal.ofReal ((δ * ‖lineTorusJet q 41 hU‖) ^ 2) + ENNReal.ofReal (ε ^ 2))) :
    TimeLineOutwardExtTorusSolve q.lineDirection 1 A (B * 4) := by
  refine timeLineOutwardExtTorusSolve_of_weak_approximation hA fun S hS => ?_
  rcases (norm_nonneg S).eq_or_lt with hS₀ | hS₀
  · -- the source is zero
    have hS₁ : S = 0 := norm_eq_zero.1 hS₀.symm
    refine ⟨fun _ => 0, fun _ => isDirichletJet_zero _, fun _ => ?_, fun f _ => ?_⟩
    · rw [norm_zero]
      positivity
    · have h₁ : ∀ᵐ p ∂τB, ((0 : Lp ℝ 2 (τB)) : Circle₂ × Space → ℝ) p = 0 := Lp.coeFn_zero _ _ _
      have h₂ : ∫ p, S (AcousticMultiIndex.zero 40) p * f p ∂τB = 0 := by
        rw [hS₁]
        refine (integral_congr_ae (h₁.mono fun p hp => ?_)).trans (integral_zero _ _)
        change ((0 : Lp ℝ 2 (τB)) : Circle₂ × Space → ℝ) p * f p = 0
        rw [hp, zero_mul]
      rw [h₂]
      refine tendsto_const_nhds.congr fun n => ?_
      refine ((integral_congr_ae (h₁.mono fun p hp => ?_)).trans (integral_zero _ _)).symm
      change (∑ a, A a p * ((0 : Lp ℝ 2 (τB)) : Circle₂ × Space → ℝ) p) * f p = 0
      simp only [hp, mul_zero, Finset.sum_const_zero, zero_mul]
  · obtain ⟨g, hg, hgn, hlim⟩ := exists_smooth_source S hS
    let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have ha (n : ℕ) : 0 < a n := by positivity
    choose U hU hU0 hUn hUe using fun n : ℕ => h (a n) (ha n) (g n) (hg n) (min ‖S‖ (a n))
      (lt_min hS₀ (ha n))
    have hUS (n : ℕ) : ‖lineTorusJet q 41 (hU n)‖ ≤ B * 4 * ‖S‖ := by
      refine (hUn n).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB
      linarith [hgn n, min_le_left ‖S‖ (a n)]
    refine ⟨fun n => lineTorusJet q 41 (hU n), fun n => isDirichletJet_lineTorusJet 41 (hU n) (hU0 n),
      hUS, fun f hf => ?_⟩
    let F : ℕ → Circle₂ × Space → ℝ := fun n p =>
      lineTorusOp q A (U n) (lineTorusRep p) - lineTorusFun (g n) p
    have hF (n : ℕ) : Continuous (F n) :=
      (continuous_torusOp hA (hU n)).sub (continuous_lineTorusFun (hg n))
    have hnorm (n : ℕ) : ‖(memLp_lineTorus (hF n)).toLp (F n)‖ ≤
        Real.sqrt (lineTorusConstant⁻¹ * N).toReal * ((B * 4 * ‖S‖ + 1) * a n) := by
      refine norm_error_le (hF n) (G := fun y => lineTorusOp q A (U n) y - (g n : Cell → ℝ) y)
        (fun y => ?_) hN (by positivity) ((hUe n).trans (mul_le_mul_right ?_ _))
      · change lineTorusOp q A (U n) (lineTorusRep (lineTorusPoint y)) - _ = _
        rw [torusOp_point (hU n), lineTorusFun_point (hg n)]
      · rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h₁ : (a n * ‖lineTorusJet q 41 (hU n)‖) ^ 2 ≤ (a n * (B * 4 * ‖S‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hUS n) (ha n).le) 2
        have h₂ : (min ‖S‖ (a n)) ^ 2 ≤ a n ^ 2 :=
          pow_le_pow_left₀ (lt_min hS₀ (ha n)).le (min_le_right _ _) 2
        have h₃ : 0 ≤ B * 4 * ‖S‖ * a n ^ 2 := by positivity
        nlinarith
    have ha₀ : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha₁ : Tendsto (fun n => Real.sqrt (lineTorusConstant⁻¹ * N).toReal *
        ((B * 4 * ‖S‖ + 1) * a n)) atTop (𝓝 0) := by
      have h₁ := (ha₀.const_mul (B * 4 * ‖S‖ + 1)).const_mul
        (Real.sqrt (lineTorusConstant⁻¹ * N).toReal)
      rwa [mul_zero, mul_zero] at h₁
    have hzero := tendsto_pairing_zero hF (squeeze_zero (fun _ => norm_nonneg _) hnorm ha₁) hf
    have hsum := hzero.add (hlim f hf)
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    have hi₁ : Integrable (fun p => F n p * f p) (τB) := (memLp_lineTorus (hF n)).integrable_mul hf
    have hi₂ : Integrable (fun p => lineTorusFun (g n) p * f p) (τB) :=
      (memLp_lineTorus (continuous_lineTorusFun (hg n))).integrable_mul hf
    rw [← integral_add hi₁ hi₂]
    refine integral_congr_ae ((sum_jet_eq (q := q) (hU n) A).mono fun p hp => ?_)
    change (lineTorusOp q A (U n) (lineTorusRep p) - lineTorusFun (g n) p) * f p +
      lineTorusFun (g n) p * f p = _
    rw [← add_mul, sub_add_cancel]
    exact congrArg (· * f p) hp.symm

/-- Proposition 5.3(ii), (5.13). Let the coefficients `A` on the torus be continuous and represented
by the joined problem in the sense of `LineSeed`, with the size `η > 0` of the smooth small
operators, and let the joined problem have, with one constant `C`, directional solution operators of
order `40` for all smooth small operators of size `2 η` through order `44`. Then the operator with
the coefficients `A` satisfies the directional estimate on the torus times the unit ball, for the
changes of the coefficients supported in `|y| < r₂`, where `r₂` is less than the radius of `κ =
1/2`. The three hypotheses on the phase `P₁`, on the seed and on the solution operators are not
proved here. -/
theorem LineSeed.directionalEstimate {c : LineChart q} {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    {A : Q → Circle₂ × Space → ℝ} (hA : ∀ a, Continuous (A a)) {η Λ m₀ C : ℝ} (hη : 0 < η)
    (hm₀ : 0 < m₀) (hC : 0 ≤ C) (hseed : LineSeed c P₁ A η Λ m₀)
    (hsolve : ∀ E : JoinedSmallOperator, E.LineSmall q 44 (2 * η) →
      Nonempty (DirectionalJoinedLinear q P₁ E 40 C)) {r₂ : ℝ}
    (hr : r₂ < c.rad (-(1 / 2) / q.ε)) (e : ℝ × ℝ) :
    TimeLineOutwardExtDirectionalEstimate q.lineDirection e 1 r₂ A := by
  have hε := q.eps_pos
  have hK := q.one_le_K
  have hx₁ : -(1 / 2) / q.ε ≤ q.right := div_le_div_of_nonneg_right (by linarith) hε.le
  have hx₂ : q.left < -(1 / 2) / q.ε := div_lt_div_of_pos_right (by linarith) hε
  have hrad₀ : 0 < c.rad (-(1 / 2) / q.ε) :=
    (c.rad_mem q.right_mem_overlap).1.trans_le (c.strictAnti_rad.antitone hx₁)
  have hrad₁ : c.rad (-(1 / 2) / q.ε) < 1 := by
    have h := c.strictAnti_rad hx₂
    rwa [c.rad_left] at h
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_between (max_lt hr hrad₀)
  have hρ₀ : 0 < ρ := (le_max_right _ _).trans_lt hρ₁
  obtain ⟨C₁, hC₁, hsmall⟩ := c.exists_lineSmall_perturb hρ₀ (hρ₂.trans hrad₁) 44
  obtain ⟨B, N, hB, hN, happrox⟩ := c.exists_approximate_solution hP hP' (Λ := Λ) hC hm₀
  have hΛ : 0 ≤ Λ := by
    obtain ⟨E, M, -, -, -, hb, -⟩ := hseed 1 one_pos
    exact (smallJet_nonneg _ _ _ _).trans (hb 0)
  let W : ℝ := Fintype.card (JoinedLinearWord (Fin 4) 44)
  let T : ℝ := (1 + 2 * Fintype.card (Fin 4)) ^ 44
  have hW : 0 ≤ W := Nat.cast_nonneg _
  have hT : 0 ≤ T := by positivity
  let P : ℝ := C₁ * (T * (Λ * W))
  have hPn : 0 ≤ P := by positivity
  refine ⟨η / (P + 1), by positivity, B * 4, by positivity, fun D hD hD₁ hD₂ hD₃ _ =>
    torusSolve_of_approximation (fun a => (hA a).add (hD a)) hB hN fun δ hδ g hg ε hε => ?_⟩
  obtain ⟨E, M, hE, hM, hMl, hMb, hclose⟩ := hseed δ hδ
  obtain ⟨D', hD', hDa⟩ := exists_smooth_change q e ((le_max_left _ _).trans_lt hρ₁) 44 hD hD₁ hD₂ hD₃ hδ
  have hscale : LinePhysSmall q (D'.scale M) ρ 44 (T * (Λ * (W * (η / (P + 1))))) := by
    have hb {d : Ball} (hd : ∀ p : Cell, smallJet (joinedLinearPoint p) q.linePhys 44 d ≤
        W * (η / (P + 1))) (p : Cell) : smallJet (joinedLinearPoint p) q.linePhys 44 (M * d) ≤
          T * (Λ * (W * (η / (P + 1)))) :=
      (smallJet_mul_le_of_bound (joinedLinearPoint_mul_le p) (hMb p) d).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd p) hΛ) hT)
    exact ⟨fun i j => congrArg (M * ·) (hD'.symm i j), hD'.periodic.scale hM,
      ⟨fun i j p hp => mul_eq_zero_of_right _ (hD'.support.1 i j p hp),
        fun i p hp => mul_eq_zero_of_right _ (hD'.support.2.1 i p hp),
        fun p hp => mul_eq_zero_of_right _ (hD'.support.2.2 p hp)⟩,
      ⟨fun i j => hb (hD'.bound.1 i j), fun i => hb (hD'.bound.2.1 i), hb hD'.bound.2.2⟩⟩
  have hsize : C₁ * (T * (Λ * (W * (η / (P + 1))))) ≤ η := by
    have h₁ : C₁ * (T * (Λ * (W * (η / (P + 1))))) = P * η / (P + 1) := by
      simp only [P]
      ring
    rw [h₁, div_le_iff₀ (by positivity)]
    nlinarith
  have hE' : (E.lineAdd (c.perturb (D'.scale M))).LineSmall q 44 (2 * η) := by
    rw [two_mul]
    exact hE.lineAdd ((hsmall _ _ hscale).mono hsize)
  exact happrox hρ₂.le ⟨hE.transition, hM, hMl,
    fun y => (smallJet_mono (joinedLinearPoint y) q.linePhys (by norm_num) M).trans (hMb y),
    hD'.symm, hD'.support, hclose, hDa⟩ hE' (hsolve _ hE') g hg hε

end NLW
