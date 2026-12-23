module

public import NLW.Radial.JoinedLinearOrderElliptic

import all NLW.Radial.BallEllipticJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball part of the recovery of all derivatives

Proposition 5.8, the elliptic part of (5.44). The elliptic estimate of the ball operator from `{κ ≥
0.95 K}` to `{κ ≥ K}` is combined with the reading of the collar in the outer representation. The
square integral of the words of length at most `m` in the torus derivatives and the frame of `f`,
`∂_τ f` and `E_i f` on `{κ ≥ K}` is bounded, with a polynomial loss, by the tangential words of
length at most `m` of the components in the two representations and by the derivatives of order at
most `m - 1` of the sources in the two representations. It is assumed that `f, h, g` are periodic
with `L_b f = h - g`, and `ε` is small.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The weighted norm of the ball for the center `i`. -/
@[expose] noncomputable def JoinedParams.orderBall (q : JoinedParams) (i : Option UnitSphere) :
    Seminorm ℝ Ball := joinedWeightedSeminorm (q.ballMeasure_memLp i)

theorem JoinedParams.ballJetIntegral_eq_orderBall (q : JoinedParams) (i : Option UnitSphere) (v : Ball) :
    ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut 0 v =
      ENNReal.ofReal (q.orderBall i v ^ 2) := by
  rw [← JoinedParams.enorm_toLp_sq, ENNReal.ofReal_pow (apply_nonneg _ _), ← ofReal_norm]
  rfl

private theorem word_count_le (m : ℕ) {t : ℝ} (ht : 4 ≤ t) : ((m : ℝ) + 1) * 5 ^ m ≤ (t ^ (2 * m)) ^ 2 := by
  have h₁ : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  calc
    _ ≤ (2 : ℝ) ^ m * 5 ^ m := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = 10 ^ m := by rw [← mul_pow]; norm_num
    _ ≤ (t ^ 4) ^ m := by
      refine pow_le_pow_left₀ (by norm_num) ?_ m
      exact (by norm_num : (10 : ℝ) ≤ 4 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
    _ = _ := by rw [← pow_mul, ← pow_mul]; ring_nf

/-- The sum over the words of length at most `m` of quantities with one bound. -/
private theorem word_sum_le {m : ℕ} {Φ : Ball → ℝ≥0∞} {f : Ball} {Y : Letters → Derivation ℝ Ball Ball}
    {t Z : ℝ} (ht : 4 ≤ t) (hZ : ∀ b : List Letters, b.length ≤ m →
      Φ (ballFieldWord Y b f) ≤ ENNReal.ofReal (Z ^ 2)) :
    ∑ k ∈ range (m + 1), ballWordSum Y Φ k f ≤ ENNReal.ofReal ((t ^ (2 * m) * Z) ^ 2) := by
  have h₁ : ∀ k ∈ range (m + 1), ballWordSum Y Φ k f ≤ (5 : ℝ≥0∞) ^ m * ENNReal.ofReal (Z ^ 2) := by
    intro k hk
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => hZ (List.ofFn w)
      (by rwa [List.length_ofFn])).trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have h₃ : Fintype.card Letters = 5 := by simp
    rw [h₃]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hk
  refine (Finset.sum_le_card_nsmul _ _ _ h₁).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  have h₄ : ((m + 1 : ℕ) : ℝ≥0∞) * 5 ^ m = ENNReal.ofReal ((m + 1 : ℝ) * 5 ^ m) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    congr 1
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  rw [h₄, ← ENNReal.ofReal_mul (by positivity), mul_pow (t ^ (2 * m))]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (word_count_le m ht) (sq_nonneg Z))

private theorem two_sq_le {t A : ℝ} {c : ℕ} (ht : 4 ≤ t) :
    A ^ 2 + (t ^ c * A) ^ 2 ≤ (t ^ (c + 1) * A) ^ 2 := by
  have h₁ : 1 ≤ t ^ c := one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans ht)
  have h₂ : 1 ≤ (t ^ c) ^ 2 := one_le_pow₀ h₁
  have h₃ : (2 : ℝ) ≤ t ^ 2 := by nlinarith only [ht]
  have h₄ : 1 + (t ^ c) ^ 2 ≤ (t ^ c) ^ 2 * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (t ^ c))
    linarith only [this, h₂]
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg A)
  rw [pow_succ t c, mul_pow, mul_pow, mul_pow]
  linarith only [h₅]

/-- Proposition 5.8, the elliptic part of (5.44). For every `m` there is an exponent `c` such that,
for all small `ε`, every odd exponent rounding the exponent parameter, all parameters with `|Ω₁| +
|Ω₂| ≤ Ω₀` and every center `i`, the following holds. Let `f, h, g` be periodic on the ball with
`L_b f = h - g`. Let `F, H, G` be functions on the outer interval which for `0.9 K < κ < 1.5 K` and
`|y| = 1` are the outer representations of the field `f` and of the sources `h, g`. Assume that the
components of the tangential words of length at most `m` of `f` on the ball and of `F` on the outer
interval are at most `A`, and that the derivatives of order at most `m - 1` of the two sources are
at most `X` and `Y` in the two representations. Then the square root of the square integral of the
words of length at most `m` in the torus derivatives and the frame of `f, ∂_τ f, E_i f` on `{κ ≥ K}`
is at most `ε ^ (-c) (A + X + Y)`. -/
theorem exists_eventually_order_elliptic (m : ℕ) : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ Ω₀ : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
      ∀ (i : Option UnitSphere) {f h g : Ball} {F H G : Smooth}, f ∈ joinedLinearBallPeriodic →
        h ∈ joinedLinearBallPeriodic → g ∈ joinedLinearBallPeriodic →
        (∀ z ∈ joinedLinearOrderLocus q.overlap, (F : Outer → ℝ) z = (q.transition f : Outer → ℝ) z) →
        (∀ z ∈ joinedLinearOrderLocus q.overlap,
          (H : Outer → ℝ) z = (q.sourceTransition h : Outer → ℝ) z) →
        (∀ z ∈ joinedLinearOrderLocus q.overlap,
          (G : Outer → ℝ) z = (q.sourceTransition g : Outer → ℝ) z) →
        q.ballOperator f = h - g → ∀ {A X Y : ℝ}, 0 ≤ A → 0 ≤ X → 0 ≤ Y →
        (∀ b : List Letters, b.length ≤ m → ∀ a,
          q.orderBall i (q.ballComponent a (ballFieldWord (joinedBallLetter q.S) b f)) ≤ A) →
        (∀ b : List Letters, b.length ≤ m → ∑ k, q.orderOuter i
          (q.outerComponent k (derivationWord (joinedSmoothLetter q.S) b F)) ≤ A) →
        ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate (m - 1) h ≤
          ENNReal.ofReal (X ^ 2) →
        smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) (m - 1) H ≤ X →
        ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate (m - 1) g ≤
          ENNReal.ofReal (Y ^ 2) →
        smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) (m - 1) G ≤ Y →
        ballFieldIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate
          (ballTimeField q.ε q.Ω) m f ≤ ENNReal.ofReal ((q.ε⁻¹ ^ c * (A + X + Y)) ^ 2) := by
  obtain ⟨c₀, hell⟩ := JoinedParams.eventually_ball_field_le m
  obtain ⟨c₁, hcomp⟩ := exists_component_collar
  obtain ⟨c₂, hsrc⟩ := exists_frame_collar_source (m - 1)
  obtain ⟨C, hC, htan⟩ := exists_ballTangentialIntegral_le
  refine ⟨c₀ + (2 * m + (c₁ + 1 + 2)) + (c₂ + 1) + 2, fun {ℓ} hℓ Ω₀ => ?_⟩
  filter_upwards [hell hℓ (a := 1) (b := 19 / 20) (by norm_num) (by norm_num) Ω₀,
    eventually_joinedLinearOrderSmall (m - 1 + 1) Ω₀ hℓ, eventually_joinedLinearOrderSmall 1 Ω₀ hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop C] with ε hε hsmall hsmall₁ hCε
  rintro pexp hodd hp q rfl hqℓ hα hΩ i f h g F H G hf hh hg hF hH hG heq A X Y hA hX hY hfA hFA
    hhX hHX hgY hGY
  have hS := hsmall pexp hodd hp q rfl hqℓ hα hΩ
  have hS₁ := hsmall₁ pexp hodd hp q rfl hqℓ hα hΩ
  have ht := hS.range.four_le_inv
  have ht₁ := hS.range.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  have hw := q.measurable_ballWeight i
  have hmain := hε pexp hodd hp q rfl hqℓ hα hΩ ballTorusMeasure i f
  have hR : radialXi q.α q.L (1 * q.K) = q.xiCut := by rw [one_mul]; rfl
  have hR' : radialXi q.α q.L (19 / 20 * q.K) = q.orderXi (19 / 20) := rfl
  rw [hR, hR', heq] at hmain
  -- the first-order terms of the tangential words on the larger ball
  have h₁ : ballTangentialIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi (19 / 20))
      (ballTimeField q.ε q.Ω) (joinedBallLetter q.S) m f ≤
        ENNReal.ofReal ((q.ε⁻¹ ^ (2 * m + (c₁ + 1 + 2)) * A) ^ 2) := by
    have hone (b : List Letters) (hb : b.length ≤ m) :
        ballJetIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi (19 / 20)) 0
            (ballFieldWord (joinedBallLetter q.S) b f) +
          ∑ l, ballJetIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi (19 / 20)) 0
            (joinedLinearFrame l (ballFieldWord (joinedBallLetter q.S) b f)) +
          ballJetIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi (19 / 20)) 0
            (ballTimeField q.ε q.Ω (ballFieldWord (joinedBallLetter q.S) b f)) ≤
              ENNReal.ofReal ((q.ε⁻¹ ^ (c₁ + 1 + 1) * A) ^ 2) := by
      have hstep (a : Option (Option (Fin 3))) : ballJetIntegral ballTorusMeasure (q.ballWeight i)
          (q.orderXi (19 / 20)) 0 (q.ballComponent a (ballFieldWord (joinedBallLetter q.S) b f)) ≤
            ENNReal.ofReal ((q.ε⁻¹ ^ (c₁ + 1) * A) ^ 2) := by
        refine (hcomp hS₁ (b := 19 / 20) (by norm_num) (by norm_num) i
          (joinedBallWord_mem_periodic q.S b hf) (joinedLinearOrder_word_transition q hF b) a).trans ?_
        rw [q.ballJetIntegral_eq_orderBall, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (le_trans (add_le_add ?_ ?_) (two_sq_le (c := c₁) ht))
        · exact pow_le_pow_left₀ (apply_nonneg _ _) (hfA b hb a) 2
        · exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht₀ _)
            (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
              (mul_le_mul_of_nonneg_left (hFA b hb) (pow_nonneg ht₀ _)) 2
      have hsum := add_le_add (add_le_add (hstep none) (Finset.sum_le_sum
        (s := (Finset.univ : Finset (Fin 3))) fun l _ => hstep (some (some l)))) (hstep (some none))
      refine hsum.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hE (E : ℝ≥0∞) : E + ((3 : ℕ) : ℝ≥0∞) * E + E = 5 * E := by
        push_cast
        ring
      rw [hE, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_succ q.ε⁻¹ (c₁ + 1), mul_right_comm, mul_pow _ q.ε⁻¹, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith only [ht]
    refine (htan hw _ _ _ m f).trans ?_
    refine (mul_le_mul_right (word_sum_le (Φ := fun u => ballJetIntegral ballTorusMeasure
      (q.ballWeight i) (q.orderXi (19 / 20)) 0 u + ∑ l, ballJetIntegral ballTorusMeasure
        (q.ballWeight i) (q.orderXi (19 / 20)) 0 (joinedLinearFrame l u) + ballJetIntegral
          ballTorusMeasure (q.ballWeight i) (q.orderXi (19 / 20)) 0 (ballTimeField q.ε q.Ω u))
      ht hone) _).trans ?_
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hC)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCt : C ≤ q.ε⁻¹ ^ 2 := hCε.trans (le_self_pow₀ ht₁ two_ne_zero)
    refine (mul_le_mul_of_nonneg_right hCt (sq_nonneg _)).trans_eq ?_
    ring
  -- the two sources on the larger ball
  have hsource {u : Ball} {U : Smooth} {Z : ℝ} (hu : u ∈ joinedLinearBallPeriodic)
      (hU : ∀ z ∈ joinedLinearOrderLocus q.overlap,
        (U : Outer → ℝ) z = (q.sourceTransition u : Outer → ℝ) z)
      (huZ : ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate (m - 1) u ≤
        ENNReal.ofReal (Z ^ 2))
      (hUZ : smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) (m - 1) U ≤ Z) :
      ballFrameIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi (19 / 20)) ballCoordinate (m - 1) u ≤
        ENNReal.ofReal ((q.ε⁻¹ ^ (c₂ + 1) * Z) ^ 2) := by
    refine (hsrc hS (b := 19 / 20) (by norm_num) (by norm_num) i hu
      fun z hz hy => hU z ⟨hz, hy⟩).trans ((add_le_add huZ le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (add_le_add le_rfl ?_) (two_sq_le (c := c₂) ht))
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht₀ _) (smallJet_nonneg _ _ _ _))
      (mul_le_mul_of_nonneg_left hUZ (pow_nonneg ht₀ _)) 2
  have h₂ : ballFrameIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi (19 / 20)) ballCoordinate
      (m - 1) (h - g) ≤ 2 * (ENNReal.ofReal ((q.ε⁻¹ ^ (c₂ + 1) * X) ^ 2) +
        ENNReal.ofReal ((q.ε⁻¹ ^ (c₂ + 1) * Y) ^ 2)) :=
    (ballFrameIntegral_sub_le hw _ _ _ h g).trans (mul_le_mul_right
      (add_le_add (hsource hh hH hhX hHX) (hsource hg hG hgY hGY)) _)
  refine (hmain.trans (mul_le_mul_right (add_le_add h₁ h₂) _)).trans ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ← ENNReal.ofReal_mul (pow_nonneg ht₀ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set P := q.ε⁻¹ ^ (2 * m + (c₁ + 1 + 2)) with hP
  set Q := q.ε⁻¹ ^ (c₂ + 1) with hQ
  have hP₁ : 1 ≤ P := one_le_pow₀ ht₁
  have hQ₁ : 1 ≤ Q := one_le_pow₀ ht₁
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ₁
  have h₃ : (P * A) ^ 2 + 2 * ((Q * X) ^ 2 + (Q * Y) ^ 2) ≤ 2 * (P * Q * (A + X + Y)) ^ 2 := by
    have h₄ : (P * A) ^ 2 ≤ (P * Q * A) ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg hP₀ hA) ?_ 2
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hP₀ hQ₁) hA
    have h₅ {Z : ℝ} (hZ : 0 ≤ Z) : (Q * Z) ^ 2 ≤ (P * Q * Z) ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg hQ₀ hZ) ?_ 2
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hQ₀ hP₁) hZ
    have h₆ := h₅ hX
    have h₇ := h₅ hY
    have h₈ : 0 ≤ (P * Q) ^ 2 * (A ^ 2 + 4 * (A * X) + 4 * (A * Y) + 4 * (X * Y)) := by positivity
    linarith only [h₄, h₆, h₇, h₈, show 2 * (P * Q * (A + X + Y)) ^ 2 = (P * Q * A) ^ 2 +
      2 * (P * Q * X) ^ 2 + 2 * (P * Q * Y) ^ 2 +
        (P * Q) ^ 2 * (A ^ 2 + 4 * (A * X) + 4 * (A * Y) + 4 * (X * Y)) by ring]
  have h₉ : q.ε⁻¹ ^ c₀ * 2 ≤ (q.ε⁻¹ ^ (c₀ + 2)) ^ 2 := by
    have h₁₀ : (2 : ℝ) ≤ q.ε⁻¹ ^ 4 :=
      (by norm_num : (2 : ℝ) ≤ 4 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
    calc
      _ ≤ q.ε⁻¹ ^ (2 * c₀) * q.ε⁻¹ ^ 4 := mul_le_mul (pow_le_pow_right₀ ht₁ (by omega)) h₁₀
        (by norm_num) (pow_nonneg ht₀ _)
      _ = _ := by ring
  calc
    _ ≤ q.ε⁻¹ ^ c₀ * (2 * (P * Q * (A + X + Y)) ^ 2) :=
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg ht₀ _)
    _ = q.ε⁻¹ ^ c₀ * 2 * (P * Q * (A + X + Y)) ^ 2 := by ring
    _ ≤ (q.ε⁻¹ ^ (c₀ + 2)) ^ 2 * (P * Q * (A + X + Y)) ^ 2 :=
      mul_le_mul_of_nonneg_right h₉ (sq_nonneg _)
    _ = _ := by rw [hP, hQ]; ring

end NLW
