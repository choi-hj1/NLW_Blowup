module

public import NLW.Radial.SmallProductBallSobolev
public import NLW.Radial.SmallProductBallRelations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product estimate in a chart of the ball

Proposition 5.8, (5.43). The coefficients of the small operator in a chart satisfy
`SmallChartProduct` if all products of a derivative of a coefficient and a derivative of a value of
the frame, with at most `m` derivatives on either factor and at most `m + 1` in total, are bounded
in `L²` over a chart by `η` times the norm of order `m` of the frame values over a larger chart. Two
classes of coefficients have this property: periodic ones with `H^m` norm at most `η` over the
larger chart, `m ≥ 10`, with the bound `C η`, and those with derivatives of order at most `m`
bounded by `η` in the maximum norm. For the first class the factor with fewer derivatives is bounded
by the local Sobolev bound. The second class uses only the derivatives along the given torus
directions and the space variables.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

/-- The unit cell of the torus times a ball of a chart, with Lebesgue measure. -/
@[expose] noncomputable def smallChartMeasure (s : ℝ) : Measure Cell :=
  smallTorusMeasure.prod (volume.restrict (closedBall (0 : Space) s))

theorem lintegral_smallChartMeasure (s : ℝ) {F : Cell → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂smallChartMeasure s =
      ∫⁻ x in closedBall (0 : Space) s, ∫⁻ q, F (q, x) ∂smallTorusMeasure :=
  lintegral_prod_symm _ hF.aemeasurable

theorem ae_smallChartMeasure (s : ℝ) : ∀ᵐ z ∂smallChartMeasure s, ‖z.2‖ ≤ s := by
  have h : ∀ᵐ x ∂(volume.restrict (closedBall (0 : Space) s)), ‖x‖ ≤ s :=
    (ae_restrict_mem isClosed_closedBall.measurableSet).mono fun x hx => mem_closedBall_zero_iff.1 hx
  exact (Measure.quasiMeasurePreserving_snd (μ := smallTorusMeasure)).ae h

theorem smallChartMeasure_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    smallChartMeasure s₁ ≤ smallChartMeasure s₂ :=
  Measure.prod_mono le_rfl (Measure.restrict_mono (closedBall_subset_closedBall h) le_rfl)

section Values

variable {T : Type*} [Fintype T]

/-- The square of the derivatives of order at most `n` of the values of the frame at a
point of a chart. -/
@[expose] noncomputable def smallFrameJetSq (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) (u : Ball)
    (z : Cell) : ℝ≥0∞ :=
  ENNReal.ofReal (smallFrameJet (smallPoint z) (smallBallField t) (smallBallFrame Ω) n u ^ 2)

theorem continuous_smallFrameJet (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) (u : Ball) :
    Continuous fun z => smallFrameJet (smallPoint z) (smallBallField t) (smallBallFrame Ω) n u :=
  continuous_finsetSum _ fun _ _ => continuous_smallJet t n _

theorem measurable_smallFrameJetSq (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) (u : Ball) :
    Measurable (smallFrameJetSq t Ω n u) :=
  (ENNReal.continuous_ofReal.comp ((continuous_smallFrameJet t Ω n u).pow 2)).measurable

theorem smallFrameJetSq_mono (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) {n k : ℕ} (h : n ≤ k) (u : Ball)
    (z : Cell) : smallFrameJetSq t Ω n u z ≤ smallFrameJetSq t Ω k u z :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallFrameJet_nonneg _ _) (smallFrameJet_mono h u) 2)

/-- A square of a sum over a finite type. -/
private theorem ofReal_sum_sq_le {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ENNReal.ofReal ((∑ i, f i) ^ 2) ≤ Fintype.card ι * ∑ i, ENNReal.ofReal (f i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]

theorem frame_mem_smallBallPeriodic (Ω : ℝ × ℝ) (l : Frame) {u : Ball}
    (hu : u ∈ smallBallPeriodic) : smallBallFrame Ω l u ∈ smallBallPeriodic := by
  rcases l with - | - | l
  · exact hu
  · exact constant_mem_smallBallPeriodic hu _
  · exact constant_mem_smallBallPeriodic hu _

/-- The local Sobolev bound for the values of the frame. -/
theorem exists_smallFrameJetSq_le_lintegral (n : ℕ) {s₁ s₂ : ℝ} (h : s₁ < s₂) : ∃ C : ℝ≥0,
    ∀ (Ω : ℝ × ℝ), ∀ u ∈ smallBallPeriodic, ∀ z : Cell, ‖z.2‖ ≤ s₁ →
      smallFrameJetSq smallCoordinates Ω n u z ≤
        C * ∫⁻ z, smallFrameJetSq smallCoordinates Ω (n + 5) u z ∂smallChartMeasure s₂ := by
  obtain ⟨C, hC⟩ := exists_smallJetSq_le_lintegral n h
  refine ⟨Fintype.card Frame * (Fintype.card Frame * C), fun Ω u hu z hz => ?_⟩
  set I := ∫⁻ z, smallFrameJetSq smallCoordinates Ω (n + 5) u z ∂smallChartMeasure s₂
  have h₁ (l : Frame) : smallJetSq smallCoordinates n (smallBallFrame Ω l u) z ≤ C * I := by
    refine (hC _ (frame_mem_smallBallPeriodic Ω l hu) z.1 z.2 hz).trans (mul_le_mul_right ?_ _)
    rw [← lintegral_smallChartMeasure _ (measurable_smallJetSq _ _ _)]
    exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) (smallJet_le_frame _ l u) 2)
  refine (ofReal_sum_sq_le _).trans ((mul_le_mul_right (sum_le_sum fun l _ => h₁ l) _).trans
    (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  push_cast
  ring

end Values

section Product

variable {T : Type*} [Fintype T]

/-- The estimate (5.43) of the products, in a chart. The function `M` bounds all products of a
derivative of a coefficient and a derivative of a value of the frame, with at most `m` derivatives
on either factor and at most `m + 1` in total. Its square integral over the chart of radius `s₁` is
at most `η²` times the one of the derivatives of order at most `m` of the values of the frame over
the radius `s₂`. -/
@[expose] def SmallChartProduct (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (m : ℕ) (s₁ s₂ η : ℝ)
    (a : Frame → Frame → Ball) : Prop :=
  ∀ h ∈ smallBallPeriodic, ∃ M : Cell → ℝ, Continuous M ∧ (∀ z, 0 ≤ M z) ∧
    (∀ z, ‖z.2‖ ≤ s₁ →
      SmallPair (smallPoint z) (smallBallField t) (smallBallFrame Ω) a h m (M z)) ∧
    ∫⁻ z, ENNReal.ofReal (M z ^ 2) ∂smallChartMeasure s₁ ≤
      ENNReal.ofReal (η ^ 2) * ∫⁻ z, smallFrameJetSq t Ω m h z ∂smallChartMeasure s₂

/-- Coefficients with derivatives of order at most `m` along the given torus directions
and the space variables bounded by `η` satisfy `SmallChartProduct` with the bound `η`. -/
theorem smallChartProduct_of_sup {t : T → ℝ × ℝ} {Ω : ℝ × ℝ} {m : ℕ} {s₁ s₂ η : ℝ} (h : s₁ ≤ s₂)
    (hη : 0 ≤ η) {a : Frame → Frame → Ball}
    (ha : ∀ k l z, ‖z.2‖ ≤ s₁ → smallJet (smallPoint z) (smallBallField t) m (a k l) ≤ η) :
    SmallChartProduct t Ω m s₁ s₂ η a := by
  intro u _
  refine ⟨fun z => η * smallFrameJet (smallPoint z) (smallBallField t) (smallBallFrame Ω) m u,
    continuous_const.mul (continuous_smallFrameJet t Ω m u),
    fun z => mul_nonneg hη (smallFrameJet_nonneg _ _), fun z hz i j k l hi hj _ => ?_, ?_⟩
  · exact mul_le_mul ((smallJet_mono _ _ hi _).trans (ha k l z hz)) (smallFrameJet_mono hj u)
      (smallFrameJet_nonneg _ _) hη
  · have he (z : Cell) : ENNReal.ofReal ((η * smallFrameJet (smallPoint z) (smallBallField t)
        (smallBallFrame Ω) m u) ^ 2) = ENNReal.ofReal (η ^ 2) * smallFrameJetSq t Ω m u z := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg η)]
      rfl
    simp only [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_mono' (smallChartMeasure_mono h) le_rfl) _

/-- Coefficients of period one in the torus variables with `H^m` norm at most `η` over the
chart of radius `s₂`, `m ≥ 10`, satisfy `SmallChartProduct` with the bound `C η`. Both torus
derivatives are included. -/
theorem exists_smallChartProduct_of_local {m : ℕ} (hm : 10 ≤ m) {s₁ s₂ : ℝ} (h : s₁ < s₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : ℝ × ℝ) {η : ℝ} (_ : 0 ≤ η) {a : Frame → Frame → Ball}
      (_ : ∀ k l, a k l ∈ smallBallPeriodic)
      (_ : ∀ k l, ∫⁻ z, smallJetSq smallCoordinates m (a k l) z ∂smallChartMeasure s₂ ≤
        ENNReal.ofReal (η ^ 2)), SmallChartProduct smallCoordinates Ω m s₁ s₂ (C * η) a := by
  obtain ⟨C₁, hC₁⟩ := exists_smallJetSq_le_lintegral (m - 5) h
  obtain ⟨C₂, hC₂⟩ := exists_smallFrameJetSq_le_lintegral 5 h
  set c : ℝ := (Fintype.card (Frame) : ℝ) with hc
  have hc₀ : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨√(2 * C₁ + 2 * C₂ * (c ^ 2) ^ 2), Real.sqrt_nonneg _, fun Ω {η} hη {a} hper ha u hu => ?_⟩
  let G (n : ℕ) (z : Cell) : ℝ :=
    smallFrameJet (smallPoint z) (smallBallField smallCoordinates) (smallBallFrame Ω) n u
  let J (n : ℕ) (k l : Frame) (z : Cell) : ℝ :=
    smallJet (smallPoint z) (smallBallField smallCoordinates) n (a k l)
  let A (z : Cell) : ℝ := ∑ p : Frame × Frame, J m p.1 p.2 z
  set α : ℝ := √C₁ * η with hα
  have hα₀ : 0 ≤ α := by positivity
  have hG₀ (n : ℕ) (z : Cell) : 0 ≤ G n z := smallFrameJet_nonneg _ _
  have hJ₀ (n : ℕ) (k l : Frame) (z : Cell) : 0 ≤ J n k l z := smallJet_nonneg _ _ _ _
  have hA₀ (z : Cell) : 0 ≤ A z := sum_nonneg fun p _ => hJ₀ _ _ _ _
  have hAc : Continuous A := continuous_finsetSum _ fun p _ => continuous_smallJet _ _ _
  have hJA (k l : Frame) (z : Cell) : J m k l z ≤ A z :=
    single_le_sum (f := fun p : Frame × Frame => J m p.1 p.2 z) (fun p _ => hJ₀ _ _ _ _)
      (Finset.mem_univ (k, l))
  have hlow (k l : Frame) (z : Cell) (hz : ‖z.2‖ ≤ s₁) : J (m - 5) k l z ≤ α := by
    have h₁ := hC₁ _ (hper k l) z.1 z.2 hz
    rw [show m - 5 + 5 = m by omega, ← lintegral_smallChartMeasure _
      (measurable_smallJetSq _ _ _)] at h₁
    have h₂ : ENNReal.ofReal (J (m - 5) k l z ^ 2) ≤ ENNReal.ofReal (C₁ * η ^ 2) := by
      rw [ENNReal.ofReal_mul C₁.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact h₁.trans (mul_le_mul_right (ha k l) _)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₂
    refine (pow_le_pow_iff_left₀ (hJ₀ _ _ _ _) hα₀ two_ne_zero).1 ?_
    rwa [hα, mul_pow, Real.sq_sqrt C₁.coe_nonneg]
  refine ⟨fun z => α * G m z + A z * G 5 z, (continuous_const.mul
    (continuous_smallFrameJet _ Ω m u)).add (hAc.mul (continuous_smallFrameJet _ Ω 5 u)),
    fun z => add_nonneg (mul_nonneg hα₀ (hG₀ _ _)) (mul_nonneg (hA₀ z) (hG₀ _ _)),
    fun z hz i j k l hi hj hij => ?_, ?_⟩
  · by_cases hi' : i ≤ m - 5
    · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (hA₀ z) (hG₀ _ _)))
      exact mul_le_mul ((smallJet_mono _ _ hi' _).trans (hlow k l z hz)) (smallFrameJet_mono hj u)
        (hG₀ _ _) hα₀
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hα₀ (hG₀ _ _)))
      exact mul_le_mul ((smallJet_mono _ _ hi _).trans (hJA k l z))
        (smallFrameJet_mono (by omega) u) (hG₀ _ _) (hA₀ z)
  · set Y := ∫⁻ z, smallFrameJetSq smallCoordinates Ω m u z ∂smallChartMeasure s₂ with hY
    have hsq (z : Cell) : ENNReal.ofReal ((α * G m z + A z * G 5 z) ^ 2) ≤
        ENNReal.ofReal (2 * α ^ 2) * smallFrameJetSq smallCoordinates Ω m u z +
          2 * (ENNReal.ofReal (A z ^ 2) * smallFrameJetSq smallCoordinates Ω 5 u z) := by
      have h₁ : (α * G m z + A z * G 5 z) ^ 2 ≤
          2 * α ^ 2 * G m z ^ 2 + 2 * (A z ^ 2 * G 5 z ^ 2) := by
        nlinarith only [sq_nonneg (α * G m z - A z * G 5 z)]
      refine (ENNReal.ofReal_le_ofReal h₁).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := 2 * α ^ 2) (by positivity),
        ENNReal.ofReal_mul (p := 2) (q := A z ^ 2 * G 5 z ^ 2) zero_le_two,
        ENNReal.ofReal_mul (p := A z ^ 2) (sq_nonneg _), ENNReal.ofReal_ofNat]
      rfl
    have hsup (z : Cell) (hz : ‖z.2‖ ≤ s₁) :
        smallFrameJetSq smallCoordinates Ω 5 u z ≤ C₂ * Y :=
      (hC₂ Ω u hu z hz).trans (mul_le_mul_right (lintegral_mono fun z =>
        smallFrameJetSq_mono _ Ω hm u z) _)
    have hAm : Measurable fun z => ENNReal.ofReal (A z ^ 2) :=
      (ENNReal.continuous_ofReal.comp (hAc.pow 2)).measurable
    have hcard : ENNReal.ofReal ((c ^ 2) ^ 2) = ((Fintype.card (Frame) : ℝ≥0∞) ^ 2) ^ 2 := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hc₀, hc, ENNReal.ofReal_natCast]
    have hAint : ∫⁻ z, ENNReal.ofReal (A z ^ 2) ∂smallChartMeasure s₁ ≤
        ENNReal.ofReal ((c ^ 2) ^ 2 * η ^ 2) := by
      have h₁ (z : Cell) : ENNReal.ofReal (A z ^ 2) ≤ Fintype.card (Frame × Frame) *
          ∑ p : Frame × Frame, smallJetSq smallCoordinates m (a p.1 p.2) z := ofReal_sum_sq_le _
      calc
        _ ≤ ∫⁻ z, Fintype.card (Frame × Frame) *
            ∑ p : Frame × Frame, smallJetSq smallCoordinates m (a p.1 p.2) z
              ∂smallChartMeasure s₂ :=
          lintegral_mono' (smallChartMeasure_mono h.le) h₁
        _ = Fintype.card (Frame × Frame) * ∑ p : Frame × Frame,
            ∫⁻ z, smallJetSq smallCoordinates m (a p.1 p.2) z ∂smallChartMeasure s₂ := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
            lintegral_finsetSum _ fun p _ => measurable_smallJetSq _ _ _]
        _ ≤ Fintype.card (Frame × Frame) * ∑ _p : Frame × Frame, ENNReal.ofReal (η ^ 2) :=
          mul_le_mul_right (sum_le_sum fun p _ => ha p.1 p.2) _
        _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (p := (c ^ 2) ^ 2) (by positivity), hcard, Fintype.card_prod]
          push_cast
          ring
    have hmF (n : ℕ) : Measurable (smallFrameJetSq smallCoordinates Ω n u) :=
      measurable_smallFrameJetSq _ Ω n u
    calc
      _ ≤ ∫⁻ z, (ENNReal.ofReal (2 * α ^ 2) * smallFrameJetSq smallCoordinates Ω m u z +
          2 * (ENNReal.ofReal (A z ^ 2) * smallFrameJetSq smallCoordinates Ω 5 u z))
            ∂smallChartMeasure s₁ := lintegral_mono hsq
      _ = ENNReal.ofReal (2 * α ^ 2) *
            ∫⁻ z, smallFrameJetSq smallCoordinates Ω m u z ∂smallChartMeasure s₁ +
          2 * ∫⁻ z, ENNReal.ofReal (A z ^ 2) * smallFrameJetSq smallCoordinates Ω 5 u z
            ∂smallChartMeasure s₁ := by
        rw [lintegral_add_left ((hmF m).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ ENNReal.ofReal (2 * α ^ 2) * Y +
          2 * (ENNReal.ofReal ((c ^ 2) ^ 2 * η ^ 2) * (C₂ * Y)) := by
        refine add_le_add (mul_le_mul_right
          (lintegral_mono' (smallChartMeasure_mono h.le) le_rfl) _) (mul_le_mul_right ?_ _)
        calc
          _ ≤ ∫⁻ z, ENNReal.ofReal (A z ^ 2) * (C₂ * Y) ∂smallChartMeasure s₁ :=
            lintegral_mono_ae ((ae_smallChartMeasure s₁).mono fun z hz =>
              mul_le_mul_right (hsup z hz) _)
          _ = (∫⁻ z, ENNReal.ofReal (A z ^ 2) ∂smallChartMeasure s₁) * (C₂ * Y) :=
            lintegral_mul_const _ hAm
          _ ≤ _ := mul_le_mul_left hAint _
      _ = _ := by
        have h₁ : (√(2 * C₁ + 2 * C₂ * (c ^ 2) ^ 2) * η) ^ 2 =
            2 * (C₁ * η ^ 2) + 2 * ((c ^ 2) ^ 2 * η ^ 2 * C₂) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have h₂ : 2 * α ^ 2 = 2 * (C₁ * η ^ 2) := by rw [hα, mul_pow, Real.sq_sqrt C₁.coe_nonneg]
        rw [h₁, h₂, ENNReal.ofReal_add (by positivity) (by positivity), add_mul,
          ENNReal.ofReal_mul (p := 2) (q := (c ^ 2) ^ 2 * η ^ 2 * C₂) zero_le_two,
          ENNReal.ofReal_mul (p := (c ^ 2) ^ 2 * η ^ 2) (by positivity), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_coe_nnreal]
        ring

end Product

end NLW
