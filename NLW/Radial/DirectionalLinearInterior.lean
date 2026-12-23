module

public import NLW.Radial.DirectionalLinearFrame
public import NLW.Radial.JoinedLinearOrderInterior

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The elliptic estimate for a joined field with directional derivatives

Proposition 5.3(ii) and Section 5.5. The spatial elliptic estimate uses only `∂_τ ∇ f, ∂_τ² f`, with
`∂_τ = ε⁻¹ Ω · ∂_Θ`, besides spatial terms. The elliptic estimate of the ball operator from `{κ ≥
0.95 K}` to `{κ ≥ K}` is combined with the reading of the collar in the outer representation. The
directional norm of order `m + 1` of a field on the ball is bounded, with a polynomial loss, by the
components of its tangential words of length at most `m` in `Ω · ∂_Θ` and the rotations, in the two
representations, and by the directional derivatives of order at most `m - 1` of the sources in the
two representations. The weight is one.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The sum over the words of length at most `m` of quantities with one bound. -/
private theorem line_word_sum_le {J : Type*} [Fintype J] {m : ℕ} {Φ : Ball → ℝ≥0∞} {f : Ball}
    {Y : J → Derivation ℝ Ball Ball} {E : ℝ≥0∞} (h : ∀ b : List J, b.length ≤ m →
      Φ (ballFieldWord Y b f) ≤ E) :
    ∑ k ∈ range (m + 1), ballWordSum Y Φ k f ≤ Fintype.card (JoinedLinearWord J m) * E := by
  have h₁ : ∑ k ∈ range (m + 1), ballWordSum Y Φ k f =
      ∑ w : JoinedLinearWord J m, Φ (ballFieldWord Y (List.ofFn w.2) f) := by
    rw [Fintype.sum_sigma, Finset.sum_range]
    rfl
  rw [h₁]
  refine (Finset.sum_le_card_nsmul _ _ E fun w _ => h (List.ofFn w.2) ?_).trans_eq ?_
  · rw [List.length_ofFn]
    exact Nat.lt_succ_iff.1 w.1.2
  · rw [Finset.card_univ, nsmul_eq_mul]

/-- The numerical constants are absorbed in one more power of `ε⁻¹`. -/
private theorem absorb_sq {C t A : ℝ} {c : ℕ} (hC : 1 ≤ C) (hCt : C ≤ t) :
    C * (t ^ c * A) ^ 2 ≤ (t ^ (c + 1) * A) ^ 2 := by
  have ht : 1 ≤ t := hC.trans hCt
  have h₁ : C ≤ t ^ 2 := hCt.trans (le_self_pow₀ ht two_ne_zero)
  calc
    _ ≤ t ^ 2 * (t ^ c * A) ^ 2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    _ = _ := by ring

/-- The elliptic part of (5.44) with directional derivatives, for Proposition 5.3(ii). For every `m`
there is an exponent `c` such that, for all small `ε`, every odd exponent rounding the exponent
parameter and all parameters with `|Ω₁| + |Ω₂| ≤ 1`, the following holds. Let `f, h, g` be periodic
on the ball with `L_b f = h - g`. Let `F, H, G` be functions on the outer interval which for `0.9 K
< κ < 1.5 K` and `|y| = 1` are the outer representations of the field `f` and of the sources `h, g`.
Assume that the components of the words of length at most `m` in `Ω · ∂_Θ` and the rotations of `f`
on `{κ ≥ K}` and of `F` on the outer interval are at most `A`, and that the directional derivatives
of order at most `m - 1` of the two sources are at most `X` and `Y` in the two representations. Then
the sum of the norms of the words of length at most `m + 1` in `∂_τ = ε⁻¹ Ω · ∂_Θ` and the frame of
`f` on `{κ ≥ K}` is at most `ε ^ (-c) (A + X + Y)`. -/
theorem exists_eventually_line_elliptic (m : ℕ) : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ 1 →
      ∀ {f h g : Ball} {F H G : Smooth}, f ∈ joinedLinearBallPeriodic →
        h ∈ joinedLinearBallPeriodic → g ∈ joinedLinearBallPeriodic →
        (∀ z ∈ joinedLinearOrderLocus q.overlap, (F : Outer → ℝ) z = (q.transition f : Outer → ℝ) z) →
        (∀ z ∈ joinedLinearOrderLocus q.overlap,
          (H : Outer → ℝ) z = (q.sourceTransition h : Outer → ℝ) z) →
        (∀ z ∈ joinedLinearOrderLocus q.overlap,
          (G : Outer → ℝ) z = (q.sourceTransition g : Outer → ℝ) z) →
        q.ballOperator f = h - g → ∀ {A X Y : ℝ}, 0 ≤ A → 0 ≤ X → 0 ≤ Y →
        (∀ b : List (Unit ⊕ Fin 3), b.length ≤ m → ∀ a,
          q.orderBall none (q.ballComponent a (derivationWord q.lineBallLetter b f)) ≤ A) →
        (∀ b : List (Unit ⊕ Fin 3), b.length ≤ m → ∑ k, q.orderOuter none
          (q.outerComponent k (derivationWord q.lineLetter b F)) ≤ A) →
        ballFrameIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω) (m - 1) h ≤
          ENNReal.ofReal (X ^ 2) → q.lineOuterNorm (m - 1) H ≤ X →
        ballFrameIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω) (m - 1) g ≤
          ENNReal.ofReal (Y ^ 2) → q.lineOuterNorm (m - 1) G ≤ Y →
        q.lineBallNorm (m + 1) f ≤ q.ε⁻¹ ^ c * (A + X + Y) := by
  obtain ⟨c₀, hell⟩ := JoinedParams.eventually_ball_field_time_le m
  obtain ⟨c₁, hcomp⟩ := exists_component_collar
  obtain ⟨c₂, C₂, hC₂, hsrc⟩ := exists_line_collar_source (m - 1)
  obtain ⟨C, hC, htan⟩ := exists_ballTangentialIntegral_le
  obtain ⟨C₃, hC₃, hword⟩ := exists_lineBallNorm_le m
  set M : ℝ := 1 + Fintype.card (JoinedLinearWord (Unit ⊕ Fin 3) m) with hM
  have hM₁ : 1 ≤ M := le_add_of_nonneg_right (Nat.cast_nonneg _)
  -- one numerical constant for all the steps
  set D : ℝ := 10 * (C * M) + 4 * C₂ ^ 2 + C₃ + 2 with hD
  have hCM : 1 ≤ C * M := one_le_mul_of_one_le_of_one_le hC hM₁
  refine ⟨m + 1 + (c₀ + (c₁ + 1) + (c₂ + 1) + 1), fun {ℓ} hℓ => ?_⟩
  filter_upwards [hell hℓ (a := 1) (b := 19 / 20) (by norm_num) (by norm_num),
    eventually_joinedLinearOrderSmall (m - 1 + 1) 1 hℓ, eventually_joinedLinearOrderSmall 1 1 hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop D] with ε hε hsmall hsmall₁ hDε
  rintro pexp hodd hp q rfl hqℓ hα hΩ f h g F H G hf hh hg hF hH hG heq A X Y hA hX hY hfA hFA
    hhX hHX hgY hGY
  have hS := hsmall pexp hodd hp q rfl hqℓ hα hΩ
  have hS₁ := hsmall₁ pexp hodd hp q rfl hqℓ hα hΩ
  have ht₁ := hS.range.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hC₃₀ : 0 ≤ C₃ := zero_le_one.trans hC₃
  have hw := q.measurable_ballWeight none
  have hmain := hε pexp hodd hp q rfl hqℓ hα ballTorusMeasure none f
  have hR : radialXi q.α q.L (1 * q.K) = q.xiCut := by rw [one_mul]; rfl
  have hR' : radialXi q.α q.L (19 / 20 * q.K) = q.orderXi (19 / 20) := rfl
  rw [hR, hR', heq, ← smallBallLetter_time] at hmain
  set S := A + X + Y with hSdef
  have hS₀ : 0 ≤ S := by positivity
  have hAS : A ≤ S := by linarith only [hX, hY, hSdef]
  have hXS : X ≤ S := by linarith only [hA, hY, hSdef]
  have hYS : Y ≤ S := by linarith only [hA, hX, hSdef]
  -- the first-order terms of the tangential words on the larger ball
  have h₁ : ballTangentialIntegral ballTorusMeasure (q.ballWeight none) (q.orderXi (19 / 20))
      (ballTimeField q.ε q.Ω) (smallBallLetter (fun _ : Unit => q.Ω) q.S) m f ≤
        ENNReal.ofReal (10 * (C * M) * (q.ε⁻¹ ^ c₁ * S) ^ 2) := by
    have hstep (b : List (Unit ⊕ Fin 3)) (hb : b.length ≤ m) (a : Option (Option (Fin 3))) :
        ballJetIntegral ballTorusMeasure (q.ballWeight none) (q.orderXi (19 / 20)) 0
          (q.ballComponent a (derivationWord q.lineBallLetter b f)) ≤
            ENNReal.ofReal (2 * (q.ε⁻¹ ^ c₁ * S) ^ 2) := by
      refine (hcomp hS₁ (b := 19 / 20) (by norm_num) (by norm_num) none
        (lineBallLetter_word_mem_periodic q b hf) (lineWord_transition q hF b) a).trans ?_
      rw [q.ballJetIntegral_eq_orderBall, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₂ : q.orderBall none (q.ballComponent a (derivationWord q.lineBallLetter b f)) ^ 2 ≤
          (q.ε⁻¹ ^ c₁ * S) ^ 2 := pow_le_pow_left₀ (apply_nonneg _ _) (((hfA b hb a).trans hAS).trans
            (le_mul_of_one_le_left hS₀ (one_le_pow₀ ht₁))) 2
      have h₃ : (q.ε⁻¹ ^ c₁ * ∑ k, q.orderOuter none (q.outerComponent k
          (derivationWord q.lineLetter b F))) ^ 2 ≤ (q.ε⁻¹ ^ c₁ * S) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht₀ _) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
          (mul_le_mul_of_nonneg_left ((hFA b hb).trans hAS) (pow_nonneg ht₀ _)) 2
      linarith only [h₂, h₃]
    have hone (b : List (Unit ⊕ Fin 3)) (hb : b.length ≤ m) :
        ballJetIntegral ballTorusMeasure (q.ballWeight none) (q.orderXi (19 / 20)) 0
            (ballFieldWord (smallBallLetter (fun _ : Unit => q.Ω) q.S) b f) +
          ∑ l, ballJetIntegral ballTorusMeasure (q.ballWeight none) (q.orderXi (19 / 20)) 0
            (joinedLinearFrame l (ballFieldWord (smallBallLetter (fun _ : Unit => q.Ω) q.S) b f)) +
          ballJetIntegral ballTorusMeasure (q.ballWeight none) (q.orderXi (19 / 20)) 0
            (ballTimeField q.ε q.Ω (ballFieldWord (smallBallLetter (fun _ : Unit => q.Ω) q.S) b f)) ≤
              ENNReal.ofReal (10 * (q.ε⁻¹ ^ c₁ * S) ^ 2) := by
      rw [ballFieldWord_eq_derivationWord]
      have hsum := add_le_add (add_le_add (hstep b hb none) (Finset.sum_le_sum
        (s := (Finset.univ : Finset (Fin 3))) fun l _ => hstep b hb (some (some l))))
          (hstep b hb (some none))
      refine hsum.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hE (E : ℝ≥0∞) : E + ((3 : ℕ) : ℝ≥0∞) * E + E = 5 * E := by
        push_cast
        ring
      rw [hE, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    refine (htan hw _ _ _ m f).trans ?_
    refine (mul_le_mul_right (line_word_sum_le (Φ := fun u => ballJetIntegral ballTorusMeasure
      (q.ballWeight none) (q.orderXi (19 / 20)) 0 u + ∑ l, ballJetIntegral ballTorusMeasure
        (q.ballWeight none) (q.orderXi (19 / 20)) 0 (joinedLinearFrame l u) + ballJetIntegral
          ballTorusMeasure (q.ballWeight none) (q.orderXi (19 / 20)) 0 (ballTimeField q.ε q.Ω u))
      hone) _).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hC₀]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₄ : (Fintype.card (JoinedLinearWord (Unit ⊕ Fin 3) m) : ℝ) ≤ M :=
      le_add_of_nonneg_left zero_le_one
    have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄
      (by positivity : 0 ≤ 10 * (q.ε⁻¹ ^ c₁ * S) ^ 2)) hC₀
    refine h₅.trans_eq ?_
    ring
  -- the two sources on the larger ball
  have hsource {u : Ball} {U : Smooth} {Z : ℝ} (hZ : 0 ≤ Z) (hZS : Z ≤ S)
      (hu : u ∈ joinedLinearBallPeriodic)
      (hU : ∀ z ∈ joinedLinearOrderLocus q.overlap,
        (U : Outer → ℝ) z = (q.sourceTransition u : Outer → ℝ) z)
      (huZ : ballFrameIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω)
        (m - 1) u ≤ ENNReal.ofReal (Z ^ 2)) (hUZ : q.lineOuterNorm (m - 1) U ≤ Z) :
      ballFrameIntegral ballTorusMeasure (q.ballWeight none) (q.orderXi (19 / 20))
        (fun _ : Unit => q.Ω) (m - 1) u ≤ ENNReal.ofReal ((1 + C₂ ^ 2) * (q.ε⁻¹ ^ c₂ * S) ^ 2) := by
    refine (hsrc hS (b := 19 / 20) (by norm_num) (by norm_num) hu hU).trans
      ((add_le_add huZ le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ : Z ^ 2 ≤ (q.ε⁻¹ ^ c₂ * S) ^ 2 := pow_le_pow_left₀ hZ
      (hZS.trans (le_mul_of_one_le_left hS₀ (one_le_pow₀ ht₁))) 2
    have h₃ : (C₂ * q.ε⁻¹ ^ c₂ * q.lineOuterNorm (m - 1) U) ^ 2 ≤ C₂ ^ 2 * (q.ε⁻¹ ^ c₂ * S) ^ 2 := by
      rw [mul_assoc, mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht₀ _)
        (q.lineOuterNorm_nonneg _ _)) (mul_le_mul_of_nonneg_left (hUZ.trans hZS)
          (pow_nonneg ht₀ _)) 2) (sq_nonneg _)
    linarith only [h₂, h₃]
  have h₂ : ballFrameIntegral ballTorusMeasure (q.ballWeight none) (q.orderXi (19 / 20))
      (fun _ : Unit => q.Ω) (m - 1) (h - g) ≤
        ENNReal.ofReal (4 * (1 + C₂ ^ 2) * (q.ε⁻¹ ^ c₂ * S) ^ 2) := by
    refine (ballFrameIntegral_sub_le hw _ _ _ h g).trans ((mul_le_mul_right
      (add_le_add (hsource hX hXS hh hH hhX hHX) (hsource hY hYS hg hG hgY hGY)) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- the elliptic estimate
  set e := c₀ + (c₁ + 1) + (c₂ + 1) + 1 with he
  have h₃ : ballFieldIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω)
      (ballTimeField q.ε q.Ω) m f ≤ ENNReal.ofReal ((q.ε⁻¹ ^ e * S) ^ 2) := by
    refine (hmain.trans (mul_le_mul_right (add_le_add h₁ h₂) _)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (pow_nonneg ht₀ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD₁ : 10 * (C * M) ≤ q.ε⁻¹ := by
      have : 0 ≤ 4 * C₂ ^ 2 := by positivity
      linarith only [hDε, hD, this, hC₃₀]
    have hD₂ : 4 * (1 + C₂ ^ 2) ≤ q.ε⁻¹ := by linarith only [hDε, hD, hCM, hC₃₀]
    have hD₃ : 2 ≤ q.ε⁻¹ := by
      have : 0 ≤ 4 * C₂ ^ 2 := by positivity
      linarith only [hDε, hD, hCM, hC₃₀, this]
    have i₁ := absorb_sq (A := S) (c := c₁) (by linarith only [hCM]) hD₁
    have i₂ := absorb_sq (A := S) (c := c₂) (by nlinarith only [sq_nonneg C₂]) hD₂
    set P := q.ε⁻¹ ^ (c₀ + (c₁ + 1) + (c₂ + 1)) with hP
    have hle {n : ℕ} (hn : c₀ + n ≤ c₀ + (c₁ + 1) + (c₂ + 1)) :
        q.ε⁻¹ ^ c₀ * (q.ε⁻¹ ^ n * S) ^ 2 ≤ (P * S) ^ 2 := by
      have k₁ : q.ε⁻¹ ^ c₀ * (q.ε⁻¹ ^ n) ^ 2 ≤ P ^ 2 := by
        rw [hP, ← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ ht₁ (by omega)
      calc
        _ = q.ε⁻¹ ^ c₀ * (q.ε⁻¹ ^ n) ^ 2 * S ^ 2 := by ring
        _ ≤ P ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right k₁ (sq_nonneg S)
        _ = _ := by ring
    have j₁ := hle (n := c₁ + 1) (by omega)
    have j₂ := hle (n := c₂ + 1) (by omega)
    have k := absorb_sq (A := S) (c := c₀ + (c₁ + 1) + (c₂ + 1)) one_le_two hD₃
    calc
      _ ≤ q.ε⁻¹ ^ c₀ * ((q.ε⁻¹ ^ (c₁ + 1) * S) ^ 2 + (q.ε⁻¹ ^ (c₂ + 1) * S) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add i₁ i₂) (pow_nonneg ht₀ _)
      _ ≤ 2 * (P * S) ^ 2 := by linarith only [j₁, j₂]
      _ ≤ _ := k
  refine (hword q f (mul_nonneg (pow_nonneg ht₀ e) hS₀) h₃).trans ?_
  have hD₄ : C₃ ≤ q.ε⁻¹ := by
    have : 0 ≤ 4 * C₂ ^ 2 := by positivity
    linarith only [hDε, hD, this, hCM]
  have hrest : 0 ≤ q.ε⁻¹ ^ m * (q.ε⁻¹ ^ e * S) := by positivity
  refine (mul_le_mul_of_nonneg_right hD₄ hrest).trans_eq ?_
  ring

end NLW
