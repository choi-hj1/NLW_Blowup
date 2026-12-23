module

public import NLW.Radial.SmallProductBallCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutators of the ball part of the small operator in a chart

Proposition 5.8, (5.43). In the ball the small operator is given in each hyperbolic chart with
center in the support of its coefficients by a second order operator in the frame `1, Ω · ∂_Θ, ∂_w`.
The module gives the bound over one chart of its commutators with words of order at most `m` in the
letters, and of its derivatives of order at most `m - 1`. The right side has at most `m` derivatives
of the values of the frame, so no derivative of order `m + 2` of the field occurs. The
representation `SmallChartRepresentation` and the estimate `SmallChartProduct` are hypotheses.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

section Germs

variable {T : Type*} [Fintype T] {f g : Ball} {z : Cell}

theorem affineDerivation_congr (v : Cell) (L : Cell →L[ℝ] Cell)
    (h : (f : Cell → ℝ) =ᶠ[𝓝 z] (g : Cell → ℝ)) :
    (joinedAffineDerivation v L f : Cell → ℝ) =ᶠ[𝓝 z] (joinedAffineDerivation v L g : Cell → ℝ) :=
  h.fderiv.mono fun y hy => by rw [joinedAffineDerivation_apply, joinedAffineDerivation_apply, hy]

omit [Fintype T] in
private theorem field_congr (t : T → ℝ × ℝ) (i : T ⊕ Fin 3)
    (h : (f : Cell → ℝ) =ᶠ[𝓝 z] (g : Cell → ℝ)) :
    (smallBallField t i f : Cell → ℝ) =ᶠ[𝓝 z] (smallBallField t i g : Cell → ℝ) := by
  rcases i with i | l
  · exact affineDerivation_congr _ _ h
  · exact affineDerivation_congr _ _ h

/-- The derivatives at a point depend only on the function near the point. -/
theorem smallJet_congr (t : T → ℝ × ℝ) (n : ℕ) (h : (f : Cell → ℝ) =ᶠ[𝓝 z] (g : Cell → ℝ)) :
    smallJet (smallPoint z) (smallBallField t) n f =
      smallJet (smallPoint z) (smallBallField t) n g := by
  induction n generalizing f g with
  | zero => exact congrArg abs h.self_of_nhds
  | succ n ih =>
    have h₁ : smallPoint z f = smallPoint z g := congrArg abs h.self_of_nhds
    rw [smallJet, smallJet, h₁]
    exact congrArg (smallPoint z g + ·) (sum_congr rfl fun i _ => ih (field_congr t i h))

omit [Fintype T] in
private theorem letter_congr (t : T → ℝ × ℝ) (S : ℝ) (c : Space) (j : T ⊕ Fin 3)
    (h : (f : Cell → ℝ) =ᶠ[𝓝 z] (g : Cell → ℝ)) :
    (smallChartLetter t S c j f : Cell → ℝ) =ᶠ[𝓝 z] (smallChartLetter t S c j g : Cell → ℝ) := by
  rcases j with i | i
  · exact affineDerivation_congr _ _ h
  · rw [smallChartLetter_rotation, smallChartLetter_rotation]
    have h₁ : ∀ᶠ y in 𝓝 z, ∀ l : Fin 3, (smallSpaceField (smallAxis l) f : Cell → ℝ) y =
        (smallSpaceField (smallAxis l) g : Cell → ℝ) y :=
      eventually_all.2 fun l => affineDerivation_congr _ _ h
    filter_upwards [h₁] with y hy
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Finset.sum_apply]
    exact sum_congr rfl fun l _ => congrArg
      ((smallRotationComponent S c i l : Cell → ℝ) y * ·) (hy l)

omit [Fintype T] in
private theorem word_congr (t : T → ℝ × ℝ) (S : ℝ) (c : Space) (b : List (T ⊕ Fin 3))
    (h : (f : Cell → ℝ) =ᶠ[𝓝 z] (g : Cell → ℝ)) :
    (derivationWord (smallChartLetter t S c) b f : Cell → ℝ) =ᶠ[𝓝 z]
      (derivationWord (smallChartLetter t S c) b g : Cell → ℝ) := by
  induction b with
  | nil => exact h
  | cons j b ih => exact letter_congr t S c j ih

end Germs

section Operator

variable {T : Type*}

/-- In the chart with center `c`, on `|w| < s`, the operator `E` is the second order
operator with the coefficients `a` in the frame `1, Ω · ∂_Θ, ∂_w`. -/
@[expose] def SmallChartRepresentation (Ω : ℝ × ℝ) (E : Ball →ₗ[ℝ] Ball) (c : Space) (s : ℝ)
    (a : Frame → Frame → Ball) : Prop :=
  ∀ g ∈ smallBallPeriodic, ∀ z : Cell, ‖z.2‖ < s → (smallChart c (E g) : Cell → ℝ) z =
    (smallChartOperator (smallBallFrame Ω) a (smallChart c g) : Cell → ℝ) z

theorem smallChart_mem_smallBallPeriodic (c : Space) {g : Ball} (hg : g ∈ smallBallPeriodic) :
    smallChart c g ∈ smallBallPeriodic := fun i z => by
  have h := hg i (z.1, joinedHyperboloidBoost z.2 (-c))
  have h₁ : ((z + (smallCoordinates i, 0)).1, joinedHyperboloidBoost (z + (smallCoordinates i, 0)).2
      (-c)) = ((z.1, joinedHyperboloidBoost z.2 (-c)) + (smallCoordinates i, 0) : Cell) := by
    simp
  rw [smallChart_apply, smallChart_apply, h₁, h]

theorem smallBallLetter_mem_smallBallPeriodic (t : T → ℝ × ℝ) (S : ℝ) (j : T ⊕ Fin 3) {g : Ball}
    (hg : g ∈ smallBallPeriodic) : smallBallLetter t S j g ∈ smallBallPeriodic := by
  rcases j with i | i
  · exact constant_mem_smallBallPeriodic hg _
  · intro k z
    have h : (fun y => (g : Cell → ℝ) (y + (smallCoordinates k, 0))) = (g : Cell → ℝ) :=
      funext (hg k)
    change fderiv ℝ (g : Cell → ℝ) (z + (smallCoordinates k, 0))
      (0 + joinedBallRotation S i (z + (smallCoordinates k, 0))) =
        fderiv ℝ (g : Cell → ℝ) z (0 + joinedBallRotation S i z)
    rw [← fderiv_comp_add_right, h, joinedBallRotation_apply, joinedBallRotation_apply]
    change fderiv ℝ (g : Cell → ℝ) z (0 + (0, S⁻¹ • joinedRotation i (z.2 + 0))) = _
    rw [add_zero]

theorem smallBallWord_mem_smallBallPeriodic (t : T → ℝ × ℝ) (S : ℝ) (b : List (T ⊕ Fin 3)) {g : Ball}
    (hg : g ∈ smallBallPeriodic) : derivationWord (smallBallLetter t S) b g ∈ smallBallPeriodic := by
  induction b with
  | nil => exact hg
  | cons j b ih => exact smallBallLetter_mem_smallBallPeriodic t S j ih

variable [Fintype T] {t : T → ℝ × ℝ} {Ω : ℝ × ℝ} {E : Ball →ₗ[ℝ] Ball} {S s : ℝ} {c : Space}
  {a : Frame → Frame → Ball} {m : ℕ} {Λ : ℝ}

private theorem representation_eventually (hE : SmallChartRepresentation Ω E c s a) {g : Ball}
    (hg : g ∈ smallBallPeriodic) {z : Cell} (hz : ‖z.2‖ < s) :
    (smallChart c (E g) : Cell → ℝ) =ᶠ[𝓝 z]
      (smallChartOperator (smallBallFrame Ω) a (smallChart c g) : Cell → ℝ) := by
  have h : ∀ᶠ y : Cell in 𝓝 z, ‖y.2‖ < s :=
    (continuous_snd.norm.tendsto z).eventually (Iio_mem_nhds hz)
  exact h.mono fun y hy => hE g hg y hy

/-- The commutator with a word at a point of a chart. -/
private theorem commutator_point_le (hE : SmallChartRepresentation Ω E c s a) {g : Ball}
    (hg : g ∈ smallBallPeriodic) {z : Cell} (hz : ‖z.2‖ < s) (hL : SmallChartLetters (smallPoint z)
      (smallBallField t) (smallBallFrame Ω) (smallChartLetter t S c) m Λ) {b : List (T ⊕ Fin 3)}
    (hb : b.length ≤ m) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : SmallPair (smallPoint z) (smallBallField t) (smallBallFrame Ω) a (smallChart c g) m M) :
    |(smallChart c (derivationWord (smallBallLetter t S) b (E g) -
      E (derivationWord (smallBallLetter t S) b g)) : Cell → ℝ) z| ≤
      SmallChartLetters.letterConstant (Fintype.card (T ⊕ Fin 3)) (Fintype.card (Frame)) m Λ ^
        b.length * M := by
  have h₁ := (word_congr t S c b (representation_eventually hE hg hz)).self_of_nhds
  have h₂ := hE _ (smallBallWord_mem_smallBallPeriodic t S b hg) z hz
  have h := hL.comm_word_le b (n := 0) (by omega) (a := a) (g := smallChart c g) hM₀
    (fun i j k l hi hj hij => hM i j k l (by omega) (by omega) (by omega))
  refine le_trans (le_of_eq ?_) h
  change _ = |(derivationWord (smallChartLetter t S c) b
    (smallChartOperator (smallBallFrame Ω) a (smallChart c g)) : Cell → ℝ) z -
    (smallChartOperator (smallBallFrame Ω) a
      (derivationWord (smallChartLetter t S c) b (smallChart c g)) : Cell → ℝ) z|
  rw [map_sub, smallChart_word]
  change |(derivationWord (smallChartLetter t S c) b (smallChart c (E g)) : Cell → ℝ) z -
    (smallChart c (E (derivationWord (smallBallLetter t S) b g)) : Cell → ℝ) z| = _
  rw [h₁, h₂, smallChart_word]

/-- The derivatives of the operator at a point of a chart. -/
private theorem operator_point_le (hE : SmallChartRepresentation Ω E c s a) {g : Ball}
    (hg : g ∈ smallBallPeriodic) {z : Cell} (hz : ‖z.2‖ < s) (hL : SmallChartLetters (smallPoint z)
      (smallBallField t) (smallBallFrame Ω) (smallChartLetter t S c) m Λ) {n : ℕ}
    (hn : n + 1 ≤ m) {M : ℝ}
    (hM : SmallPair (smallPoint z) (smallBallField t) (smallBallFrame Ω) a (smallChart c g) m M) :
    smallJet (smallPoint z) (smallBallField t) n (smallChart c (E g)) ≤
      Fintype.card (Frame) ^ 2 * ((1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ n * (Λ * M)) := by
  rw [smallJet_congr t n (representation_eventually hE hg hz)]
  exact hL.operator_le (by omega) fun i j k l hi hj hij => hM i j k l (by omega) (by omega) (by omega)

private theorem lintegral_sq_le {s₁ κ η : ℝ} {F : Cell → ℝ} {M : Cell → ℝ}
    {Y : ℝ≥0∞} (hF : ∀ z, ‖z.2‖ ≤ s₁ → |F z| ≤ κ * M z)
    (hM : ∫⁻ z, ENNReal.ofReal (M z ^ 2) ∂smallChartMeasure s₁ ≤ ENNReal.ofReal (η ^ 2) * Y) :
    ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂smallChartMeasure s₁ ≤ ENNReal.ofReal ((κ * η) ^ 2) * Y := by
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal (M z ^ 2) ∂smallChartMeasure s₁ := by
      refine lintegral_mono_ae ((ae_smallChartMeasure s₁).mono fun z hz => ?_)
      rw [← ENNReal.ofReal_mul (sq_nonneg κ), ← mul_pow, ← sq_abs]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hF z hz) 2)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_pow,
        ENNReal.ofReal_mul (sq_nonneg κ), mul_assoc]
      exact mul_le_mul_right hM _

/-- The commutators of the small operator with the words of order at most `m`, and its
derivatives of order at most `m - 1`, over one chart of the ball with center
`|c| ≤ S`, are bounded in `L²` by `C η` times the norm of order `m` of the frame values over
the larger chart, given `SmallChartRepresentation` and `SmallChartProduct`. The constant
depends only on `m`, on the set of torus directions, on the bound `s₀` of the radii and on
the bound of the coefficients of `Ω`. -/
theorem exists_smallChart_commutator_le (m : ℕ) (s₀ : ℝ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : T → ℝ × ℝ} {Ω : ℝ × ℝ} (_ : SmallDirections t Ω Ω₀) {S : ℝ}
      (_ : 1 ≤ S) {c : Space} (_ : ‖c‖ ≤ S) {s₁ s₂ η : ℝ} (_ : s₁ < s₂) (_ : s₁ ≤ s₀)
      {E : Ball →ₗ[ℝ] Ball} {a : Frame → Frame → Ball} (_ : SmallChartRepresentation Ω E c s₂ a)
      (_ : SmallChartProduct t Ω m s₁ s₂ η a) {g : Ball} (_ : g ∈ smallBallPeriodic),
      (∀ b : List (T ⊕ Fin 3), b.length ≤ m →
        ∫⁻ z, ENNReal.ofReal ((smallChart c (derivationWord (smallBallLetter t S) b (E g) -
          E (derivationWord (smallBallLetter t S) b g)) : Cell → ℝ) z ^ 2) ∂smallChartMeasure s₁ ≤
        ENNReal.ofReal ((C * η) ^ 2) *
          ∫⁻ z, smallFrameJetSq t Ω m (smallChart c g) z ∂smallChartMeasure s₂) ∧
      ∀ n, n + 1 ≤ m → ∫⁻ z, smallJetSq t n (smallChart c (E g)) z ∂smallChartMeasure s₁ ≤
        ENNReal.ofReal ((C * η) ^ 2) *
          ∫⁻ z, smallFrameJetSq t Ω m (smallChart c g) z ∂smallChartMeasure s₂ := by
  obtain ⟨Λ, hΛ, hL⟩ := exists_smallChartLetters (T := T) m s₀ hΩ₀
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  set κ := SmallChartLetters.letterConstant (Fintype.card (T ⊕ Fin 3)) (Fintype.card (Frame)) m Λ
  have hκ : 0 ≤ κ := SmallChartLetters.letterConstant_nonneg _ _ _ hΛ₀
  have hκ₁ : 1 ≤ 1 + κ := le_add_of_nonneg_right hκ
  set B : ℝ := Fintype.card (Frame) ^ 2 * ((1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ m * Λ)
  have hB : 0 ≤ B := by positivity
  have hone : (1 : ℝ) ≤ 1 + 2 * Fintype.card (T ⊕ Fin 3) := by
    have : (0 : ℝ) ≤ Fintype.card (T ⊕ Fin 3) := Nat.cast_nonneg _
    linarith
  refine ⟨(1 + κ) ^ m + B, by positivity, fun {t Ω} hΩ {S} hS {c} hc {s₁ s₂ η} hs hs₀ {E a} hE ha
    {g} hg => ?_⟩
  obtain ⟨M, -, hM₀, hM, hMint⟩ := ha _ (smallChart_mem_smallBallPeriodic c hg)
  have hlet (z : Cell) (hz : ‖z.2‖ ≤ s₁) := hL hΩ z.1 hS hc (hz.trans hs₀)
  refine ⟨fun b hb => lintegral_sq_le (fun z hz => ?_) hMint,
    fun n hn => lintegral_sq_le (fun z hz => ?_) hMint⟩
  · refine (commutator_point_le hE hg (hz.trans_lt hs) (hlet z hz) hb (hM₀ z) (hM z hz)).trans
      (mul_le_mul_of_nonneg_right ?_ (hM₀ z))
    calc
      κ ^ b.length ≤ (1 + κ) ^ b.length := pow_le_pow_left₀ hκ (by linarith) _
      _ ≤ (1 + κ) ^ m := pow_le_pow_right₀ hκ₁ hb
      _ ≤ _ := le_add_of_nonneg_right hB
  · rw [abs_of_nonneg (smallJet_nonneg _ _ _ _)]
    refine (operator_point_le hE hg (hz.trans_lt hs) (hlet z hz) hn (hM z hz)).trans ?_
    calc
      _ ≤ (Fintype.card (Frame) : ℝ) ^ 2 *
          ((1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ m * (Λ * M z)) := by
        have h₁ := pow_le_pow_right₀ hone (by omega : n ≤ m)
        have h₂ : 0 ≤ Λ * M z := mul_nonneg hΛ₀ (hM₀ z)
        gcongr
      _ = B * M z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (hM₀ z)

end Operator

end NLW
