module

public import NLW.Radial.SmallProductBallLocal
public import NLW.Radial.BallEllipticCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator on the ball in weighted norms

Proposition 5.8, (5.43). The norm of order `m` on the ball sums, at every point `x`, the derivatives
of order at most `m` of the field, of `Ω · ∂_Θ` of the field and of its space derivatives in the
hyperbolic chart centered at `x`. The commutators of the small operator with the words of order at
most `m` in the letters, and its derivatives of order at most `m - 1`, are bounded in the weighted
`L²` norm by the size of the coefficients and by this norm. The bounds over charts are summed with
bounded overlap, so the total volume of the ball does not enter. The operator is assumed to satisfy
`SmallBallOperator`.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

section Definitions

/-- The square of the weighted `L²` norm over the unit cell of the torus and the ball of
hyperbolic radius `R`. -/
@[expose] noncomputable def smallBallSq (w : Space → ℝ) (R : ℝ) (F : (ℝ × ℝ) → Space → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in hyperbolicChartClosedBall 0 R, ENNReal.ofReal (w x) *
    ∫⁻ q, F q x ∂smallTorusMeasure ∂hyperbolicChartVolume

variable {T : Type*} [Fintype T]

/-- The square of the norm of order `n` of the first derivatives of a field on the ball.
The derivatives at a point are those of the chart centered at it. -/
@[expose] noncomputable def smallBallEnergy (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (w : Space → ℝ) (R : ℝ)
    (n : ℕ) (g : Ball) : ℝ≥0∞ :=
  smallBallSq w R fun q x => smallFrameJetSq t Ω n (smallChart x g) (q, 0)

/-- The part of the small operator in the ball, for coefficients supported in the ball of
radius `R₁` about the origin. In each chart with center in this ball it is a second
order operator in the frame `1, Ω · ∂_Θ, ∂_w` with coefficients satisfying the product
estimate of order `m` with the bound `η` on charts of radius `r` and `2 r`. -/
structure SmallBallOperator (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (m : ℕ) (r R₁ η : ℝ)
    (E : Ball →ₗ[ℝ] Ball) : Prop where
  periodic : ∀ g ∈ smallBallPeriodic, E g ∈ smallBallPeriodic
  support : ∀ g z, R₁ < hyperbolicChartDist z.2 0 → (E g : Cell → ℝ) z = 0
  chart : ∀ c, hyperbolicChartDist c 0 ≤ R₁ → ∃ a : Frame → Frame → Ball,
    SmallChartRepresentation Ω E c (Real.sinh (2 * r)) a ∧
      SmallChartProduct t Ω m (Real.sinh r) (Real.sinh (2 * r)) η a

end Definitions

private theorem boost_zero (x : Space) : joinedHyperboloidBoost x 0 = x := by
  simp [joinedHyperboloidBoost]

theorem hyperbolicChartDist_zero (x : Space) : hyperbolicChartDist x 0 = Real.arsinh ‖x‖ := by
  rw [hyperbolicChartDist, boost_zero]

private theorem norm_center_le {R₁ S : ℝ} (hS : Real.sinh R₁ ≤ S) {c : Space}
    (hc : hyperbolicChartDist c 0 ≤ R₁) : ‖c‖ ≤ S := by
  rw [hyperbolicChartDist_zero] at hc
  have h := Real.sinh_le_sinh.2 hc
  rw [Real.sinh_arsinh] at h
  exact h.trans hS

section Sum

variable {T : Type*} [Fintype T]

/-- A bound over the charts for a function of the field gives the weighted bound on the
ball. The function `F` is the square of a quantity which vanishes outside the ball of
radius `R₁`. -/
private theorem exists_sum_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : T → ℝ × ℝ} {Ω : ℝ × ℝ}
    {r R₁ R W η : ℝ} (_ : 0 < r) (_ : r ≤ 1 / 2) (_ : R₁ + 2 * r < R) (_ : 0 ≤ W)
    {w : Space → ℝ} (_ : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x') {g : Ball}
    {F : (ℝ × ℝ) → Space → ℝ≥0∞} (_ : ∀ q x, R₁ < hyperbolicChartDist x 0 → F q x = 0)
    (_ : ∀ c, hyperbolicChartDist c 0 ≤ R₁ → ∫⁻ y in closedBall (0 : Space) (Real.sinh r),
      ∫⁻ q, F q (joinedHyperboloidBoost y (-c)) ∂smallTorusMeasure ≤ ENNReal.ofReal (η ^ 2) *
        ∫⁻ z, smallFrameJetSq t Ω m (smallChart c g) z ∂smallChartMeasure (Real.sinh (2 * r))),
    smallBallSq w R F ≤ ENNReal.ofReal ((C * W * η) ^ 2) * smallBallEnergy t Ω w R m g := by
  obtain ⟨N, hN₀, hN⟩ := exists_weighted_sum_over_charts
  obtain ⟨C, hC₀, hC⟩ := exists_frameJet_chart_le (T := T) m (Real.sinh 1)
  refine ⟨√(N * C ^ 2 * Real.cosh 1), Real.sqrt_nonneg _, fun {t Ω r R₁ R W η} hr hr₁ hR hW {w} hw
    {g F} hF hloc => ?_⟩
  let D (x : Space) : ℝ≥0∞ :=
    ∫⁻ q, smallFrameJetSq t Ω m (smallChart x g) (q, 0) ∂smallTorusMeasure
  let F' (x : Space) : ℝ≥0∞ := ∫⁻ q, F q x ∂smallTorusMeasure
  have hsinh : Real.sinh (2 * r) ≤ Real.sinh 1 := Real.sinh_le_sinh.2 (by linarith)
  have hpoint (c : Space) (z : Cell) (hz : ‖z.2‖ ≤ Real.sinh (2 * r)) :
      smallFrameJetSq t Ω m (smallChart c g) z ≤ ENNReal.ofReal (C ^ 2) *
        smallFrameJetSq t Ω m (smallChart (joinedHyperboloidBoost z.2 (-c)) g) (z.1, 0) := by
    unfold smallFrameJetSq
    rw [← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallFrameJet_nonneg _ _)
      (hC t Ω z.1 c z.2 (hz.trans hsinh) g) 2)
  have hchart (c : Space) (hc : hyperbolicChartDist c 0 ≤ R₁) :
      ∫⁻ x in hyperbolicChartClosedBall c r, F' x ∂hyperbolicChartVolume ≤
        ENNReal.ofReal (η ^ 2 * (C ^ 2 * Real.cosh 1)) *
          ∫⁻ x in hyperbolicChartClosedBall c (2 * r), D x ∂hyperbolicChartVolume := by
    have hpoint' : ∫⁻ z, smallFrameJetSq t Ω m (smallChart c g) z
        ∂smallChartMeasure (Real.sinh (2 * r)) ≤ ENNReal.ofReal (C ^ 2) *
          ∫⁻ y in closedBall (0 : Space) (Real.sinh (2 * r)), D (joinedHyperboloidBoost y (-c)) := by
      rw [lintegral_smallChartMeasure _ (measurable_smallFrameJetSq _ _ _ _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' isClosed_closedBall.measurableSet fun y hy => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun q => hpoint c (q, y) (mem_closedBall_zero_iff.1 hy)
    calc
      _ ≤ ∫⁻ y in closedBall (0 : Space) (Real.sinh r), F' (joinedHyperboloidBoost y (-c)) :=
        lintegral_hyperbolicChartClosedBall_le c r F'
      _ ≤ ENNReal.ofReal (η ^ 2) * (ENNReal.ofReal (C ^ 2) *
          (ENNReal.ofReal (Real.cosh (2 * r)) *
            ∫⁻ x in hyperbolicChartClosedBall c (2 * r), D x ∂hyperbolicChartVolume)) :=
        (hloc c hc).trans (mul_le_mul_right (hpoint'.trans (mul_le_mul_right
          (lintegral_chart_closedBall_le c (2 * r) D) _)) _)
      _ ≤ ENNReal.ofReal (η ^ 2) * (ENNReal.ofReal (C ^ 2) * (ENNReal.ofReal (Real.cosh 1) *
          ∫⁻ x in hyperbolicChartClosedBall c (2 * r), D x ∂hyperbolicChartVolume)) := by
        have h : Real.cosh (2 * r) ≤ Real.cosh 1 := Real.cosh_le_cosh.2 (by
          rw [abs_of_pos (by linarith), abs_one]
          linarith)
        exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _) _) _
      _ = _ := by
        rw [ENNReal.ofReal_mul (sq_nonneg η), ENNReal.ofReal_mul (sq_nonneg C)]
        ring
  have hsum := hN (F := F') (D := D) (w := w) hr hr₁ hR hW hw hchart
  have hzero (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 R₁) : F' x = 0 := by
    have hx' : R₁ < hyperbolicChartDist x 0 := lt_of_not_ge hx
    exact (lintegral_congr fun q => hF q x hx').trans lintegral_zero
  have hm := measurableSet_hyperbolicChartClosedBall (0 : Space) R₁
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (w x) * F' x ∂hyperbolicChartVolume := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in hyperbolicChartClosedBall 0 R₁, ENNReal.ofReal (w x) * F' x
        ∂hyperbolicChartVolume := by
      rw [← lintegral_indicator hm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ hyperbolicChartClosedBall 0 R₁
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hzero x hx, mul_zero]
    _ ≤ _ := hsum
    _ = _ := by
      change _ = _ * ∫⁻ x in hyperbolicChartClosedBall 0 R, ENNReal.ofReal (w x) * D x
        ∂hyperbolicChartVolume
      have hc : 0 ≤ Real.cosh 1 := (Real.cosh_pos 1).le
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

end Sum

section Operator

variable {T : Type*} [Fintype T]

omit [Fintype T] in
/-- The words of a function vanish outside its support. -/
theorem smallBallWord_eq_zero (t : T → ℝ × ℝ) (S : ℝ) {R₁ : ℝ} {F : Ball}
    (hF : ∀ z : Cell, R₁ < hyperbolicChartDist z.2 0 → (F : Cell → ℝ) z = 0)
    (b : List (T ⊕ Fin 3)) (z : Cell) (hz : R₁ < hyperbolicChartDist z.2 0) :
    (derivationWord (smallBallLetter t S) b F : Cell → ℝ) z = 0 := by
  have hopen (z : Cell) (hz : R₁ < hyperbolicChartDist z.2 0) :
      ∀ᶠ y : Cell in 𝓝 z, R₁ < hyperbolicChartDist y.2 0 := by
    simp only [hyperbolicChartDist_zero] at hz ⊢
    exact ((Real.continuous_arsinh.comp continuous_snd.norm).tendsto z).eventually (Ioi_mem_nhds hz)
  induction b generalizing z with
  | nil => exact hF z hz
  | cons j b ih =>
    have h : (derivationWord (smallBallLetter t S) b F : Cell → ℝ) =ᶠ[𝓝 z]
        ((0 : Ball) : Cell → ℝ) := (hopen z hz).mono fun y hy => ih y hy
    have h₁ (v : Cell) (L : Cell →L[ℝ] Cell) : (joinedAffineDerivation v L
        (derivationWord (smallBallLetter t S) b F) : Cell → ℝ) z = 0 := by
      rw [(affineDerivation_congr v L h).self_of_nhds, map_zero]
      rfl
    rcases j with i | i
    · exact h₁ _ _
    · exact h₁ _ _

/-- The derivatives in the chart centered at a point outside the support vanish. -/
theorem smallJetSq_center_eq_zero (t : T → ℝ × ℝ) (n : ℕ) {R₁ : ℝ} {F : Ball}
    (hF : ∀ z : Cell, R₁ < hyperbolicChartDist z.2 0 → (F : Cell → ℝ) z = 0) (q : ℝ × ℝ) {x : Space}
    (hx : R₁ < hyperbolicChartDist x 0) : smallJetSq t n (smallChart x F) (q, 0) = 0 := by
  have h : (smallChart x F : Cell → ℝ) =ᶠ[𝓝 ((q, 0) : Cell)] ((0 : Ball) : Cell → ℝ) := by
    have hcont : Continuous fun y : Cell =>
        hyperbolicChartDist (joinedHyperboloidBoost y.2 (-x)) 0 := by
      simp only [hyperbolicChartDist_zero]
      exact Real.continuous_arsinh.comp
        ((contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.comp continuous_snd).norm
    have h₀ : R₁ < hyperbolicChartDist (joinedHyperboloidBoost ((q, 0) : Cell).2 (-x)) 0 := by
      change R₁ < hyperbolicChartDist (joinedHyperboloidBoost 0 (-x)) 0
      rwa [seedLocal_boost_pole]
    exact ((hcont.tendsto _).eventually (Ioi_mem_nhds h₀)).mono fun y hy =>
      hF (y.1, joinedHyperboloidBoost y.2 (-x)) hy
  unfold smallJetSq
  rw [smallJet_congr t n h, smallJet_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]

/-- Proposition 5.8, (5.43), on the ball: the commutators of the small operator with the words of
order at most `m` in the letters, and its derivatives of order at most `m - 1`, in the weighted norm
on the ball of radius `R`. The weight is comparable at distance at most one with the factor `W`. The
constant depends only on `m`, on the number of torus directions and on the bound `Ω₀`. The radius
`S` of the sphere is at least `sinh R₁`. -/
theorem exists_smallBallOperator_le (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {t : T → ℝ × ℝ} {Ω : ℝ × ℝ} (_ : SmallDirections t Ω Ω₀) {S r R₁ R W η : ℝ} (_ : 1 ≤ S)
      (_ : Real.sinh R₁ ≤ S) (_ : 0 < r) (_ : r ≤ 1 / 2) (_ : R₁ + 2 * r < R) (_ : 0 ≤ W)
      {w : Space → ℝ} (_ : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x')
      {E : Ball →ₗ[ℝ] Ball} (_ : SmallBallOperator t Ω m r R₁ η E) {g : Ball}
      (_ : g ∈ smallBallPeriodic),
      (∀ b : List (T ⊕ Fin 3), b.length ≤ m →
        smallBallSq w R (fun q x => ENNReal.ofReal ((derivationWord (smallBallLetter t S) b (E g) -
          E (derivationWord (smallBallLetter t S) b g) : Ball).1 (q, x) ^ 2)) ≤
        ENNReal.ofReal ((C * W * η) ^ 2) * smallBallEnergy t Ω w R m g) ∧
      ∀ n, n + 1 ≤ m → smallBallSq w R (fun q x => smallJetSq t n (smallChart x (E g)) (q, 0)) ≤
        ENNReal.ofReal ((C * W * η) ^ 2) * smallBallEnergy t Ω w R m g := by
  obtain ⟨C₁, hC₁, hsum⟩ := exists_sum_le (T := T) m
  obtain ⟨C₂, hC₂, hloc⟩ := exists_smallChart_commutator_le (T := T) m (Real.sinh 1) hΩ₀
  choose C₃ hC₃ hjet using fun n => exists_jet_center_le (T := T) n (Real.sinh 1)
  set B := 1 + ∑ n ∈ range m, C₃ n
  have hB : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun n _ => hC₃ n)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨C₁ * (B * C₂), by positivity, fun {t Ω} hΩ {S r R₁ R W η} hS hSR hr hr₁ hR hW {w} hw {E} hE
    {g} hg => ?_⟩
  have hs : Real.sinh r < Real.sinh (2 * r) := Real.sinh_lt_sinh.2 (by linarith)
  have hs₁ : Real.sinh r ≤ Real.sinh 1 := Real.sinh_le_sinh.2 (by linarith)
  have hconst : (C₁ * (B * C₂) * W * η) ^ 2 = (C₁ * W * (B * C₂ * η)) ^ 2 := by ring
  have hmono (Y : ℝ≥0∞) : ENNReal.ofReal ((C₂ * η) ^ 2) * Y ≤
      ENNReal.ofReal ((B * C₂ * η) ^ 2) * Y := by
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_assoc, mul_pow B]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hB)
  refine ⟨fun b hb => ?_, fun n hn => ?_⟩
  · rw [hconst]
    refine hsum hr hr₁ hR hW hw (fun q x hx => ?_) fun c hc => ?_
    · have h₁ := smallBallWord_eq_zero t S (hE.support g) b (q, x) hx
      have h₂ := hE.support (derivationWord (smallBallLetter t S) b g) (q, x) hx
      change ENNReal.ofReal (((derivationWord (smallBallLetter t S) b (E g) : Cell → ℝ) (q, x) -
        (E (derivationWord (smallBallLetter t S) b g) : Cell → ℝ) (q, x)) ^ 2) = 0
      rw [h₁, h₂, sub_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    · obtain ⟨a, ha, hprod⟩ := hE.chart c hc
      have h := (hloc hΩ hS (norm_center_le hSR hc) hs hs₁ ha hprod hg).1 b hb
      refine le_trans (le_of_eq ?_) (h.trans (hmono _))
      set H := smallChart c (derivationWord (smallBallLetter t S) b (E g) -
        E (derivationWord (smallBallLetter t S) b g)) with hH
      have hm : Measurable fun z => ENNReal.ofReal ((H : Cell → ℝ) z ^ 2) :=
        (ENNReal.continuous_ofReal.comp ((joinedSmoothAlgebra_contDiff H).continuous.pow 2)).measurable
      rw [lintegral_smallChartMeasure _ hm]
      rfl
  · rw [hconst]
    refine hsum hr hr₁ hR hW hw (fun q x hx => ?_) fun c hc => ?_
    · exact smallJetSq_center_eq_zero t n (hE.support g) q hx
    · obtain ⟨a, ha, hprod⟩ := hE.chart c hc
      have h := (hloc hΩ hS (norm_center_le hSR hc) hs hs₁ ha hprod hg).2 n hn
      have hCB : C₃ n ≤ B := (single_le_sum (fun n _ => hC₃ n)
        (Finset.mem_range.2 (by omega : n < m))).trans (le_add_of_nonneg_left zero_le_one)
      calc
        _ ≤ ∫⁻ y in closedBall (0 : Space) (Real.sinh r), ∫⁻ q, ENNReal.ofReal (B ^ 2) *
            smallJetSq t n (smallChart c (E g)) (q, y) ∂smallTorusMeasure := by
          refine setLIntegral_mono' isClosed_closedBall.measurableSet fun y hy =>
            lintegral_mono fun q => ?_
          unfold smallJetSq
          rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _)
            ((hjet n t q c y ((mem_closedBall_zero_iff.1 hy).trans hs₁) (E g)).trans ?_) 2)
          exact mul_le_mul_of_nonneg_right hCB (smallJet_nonneg _ _ _ _)
        _ = ENNReal.ofReal (B ^ 2) * ∫⁻ z, smallJetSq t n (smallChart c (E g)) z
            ∂smallChartMeasure (Real.sinh r) := by
          rw [lintegral_smallChartMeasure _ (measurable_smallJetSq _ _ _)]
          simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
          refine (mul_le_mul_right h _).trans (le_of_eq ?_)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg B)]
          congr 2
          ring

end Operator

end NLW
