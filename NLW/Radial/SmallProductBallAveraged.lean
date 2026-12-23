module

public import NLW.Radial.SmallProductBallAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged small operator on the ball

Proposition 5.8, (5.43), with averages next to `E`. The part of the small operator which is
supported inside the ball is averaged in the hyperbolic coordinates and in the torus variables, `A E
A`. The module bounds its commutators with the words of order at most `m` in the letters, and its
derivatives of order at most `m - 1`, by the size of the coefficients times the norm of order `m` of
the field on the same ball, for an operator `E` with `SmallBallOperator` and an average `A` with
`SmallBallAverage`. The averages commute with the letters. The support of the coefficients is at
positive distance from the boundary of the ball, so the averages of small width do not leave the
ball.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

variable {T : Type*} [Fintype T]

/-- An average on the ball of width `s`: it commutes with the letters and is bounded by
`C` in the weighted norms of the functions and of their derivatives of order at most
`m`, with an increase of the radius by `s`. -/
structure SmallBallAverage (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (S : ℝ) (w : Space → ℝ) (m : ℕ) (s C : ℝ)
    (A : Ball →ₗ[ℝ] Ball) : Prop where
  periodic : ∀ g ∈ smallBallPeriodic, A g ∈ smallBallPeriodic
  letter : ∀ j g, smallBallLetter t S j (A g) = A (smallBallLetter t S j g)
  sq_le : ∀ R, ∀ g ∈ smallBallPeriodic,
    smallBallSq w R (fun q x => ENNReal.ofReal ((A g : Cell → ℝ) (q, x) ^ 2)) ≤
      ENNReal.ofReal (C ^ 2) *
        smallBallSq w (R + s) (fun q x => ENNReal.ofReal ((g : Cell → ℝ) (q, x) ^ 2))
  jet_le : ∀ n ≤ m, ∀ R, ∀ g ∈ smallBallPeriodic,
    smallBallSq w R (fun q x => smallJetSq t n (smallChart x (A g)) (q, 0)) ≤
      ENNReal.ofReal (C ^ 2) *
        smallBallSq w (R + s) (fun q x => smallJetSq t n (smallChart x g) (q, 0))
  energy_le : ∀ R, ∀ g ∈ smallBallPeriodic, smallBallEnergy t Ω w R m (A g) ≤
    ENNReal.ofReal (C ^ 2) * smallBallEnergy t Ω w (R + s) m g

namespace SmallBallAverage

variable {t : T → ℝ × ℝ} {Ω : ℝ × ℝ} {S : ℝ} {w : Space → ℝ} {m : ℕ} {s s' C C' : ℝ}
  {A A' : Ball →ₗ[ℝ] Ball}

/-- The identity is an average of width zero. -/
theorem id : SmallBallAverage t Ω S w m 0 1 LinearMap.id where
  periodic _ hg := hg
  letter _ _ := rfl
  sq_le R g _ := by simp
  jet_le n _ R g _ := by simp
  energy_le R g _ := by simp

private theorem comp_const (a b : ℝ) (X : ℝ≥0∞) : ENNReal.ofReal (a ^ 2) *
    (ENNReal.ofReal (b ^ 2) * X) = ENNReal.ofReal ((a * b) ^ 2) * X := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg a), mul_pow]

/-- The composition of two averages. -/
theorem comp (h : SmallBallAverage t Ω S w m s C A) (h' : SmallBallAverage t Ω S w m s' C' A') :
    SmallBallAverage t Ω S w m (s + s') (C * C') (A ∘ₗ A') where
  periodic g hg := h.periodic _ (h'.periodic g hg)
  letter j g := (h.letter j (A' g)).trans (congrArg A (h'.letter j g))
  sq_le R g hg := by
    rw [← comp_const, ← add_assoc]
    exact (h.sq_le R _ (h'.periodic g hg)).trans (mul_le_mul_right (h'.sq_le _ g hg) _)
  jet_le n hn R g hg := by
    rw [← comp_const, ← add_assoc]
    exact (h.jet_le n hn R _ (h'.periodic g hg)).trans (mul_le_mul_right (h'.jet_le n hn _ g hg) _)
  energy_le R g hg := by
    rw [← comp_const, ← add_assoc]
    exact (h.energy_le R _ (h'.periodic g hg)).trans (mul_le_mul_right (h'.energy_le _ g hg) _)

theorem word (h : SmallBallAverage t Ω S w m s C A) (b : List (T ⊕ Fin 3)) (g : Ball) :
    derivationWord (smallBallLetter t S) b (A g) = A (derivationWord (smallBallLetter t S) b g) := by
  induction b with
  | nil => rfl
  | cons j b ih => rw [derivationWord_cons, ih, h.letter, derivationWord_cons]

end SmallBallAverage

/-- Periodicity of the derivatives in the torus variables. -/
private theorem jet_center_periodic (t : T → ℝ × ℝ) (n : ℕ) {g : Ball} (hg : g ∈ smallBallPeriodic)
    (i : Fin 2) (z : Cell) : smallJet (smallPoint ((z + (smallCoordinates i, 0)).1, 0))
      (smallBallField t) n (smallChart (z + (smallCoordinates i, 0)).2 g) =
        smallJet (smallPoint (z.1, 0)) (smallBallField t) n (smallChart z.2 g) := by
  have h₁ : ((z + (smallCoordinates i, 0)).1, (0 : Space)) =
      ((z.1, 0) + (smallCoordinates i, 0) : Cell) := by simp
  have h₂ : (z + (smallCoordinates i, 0)).2 = z.2 := by simp
  rw [h₁, h₂]
  exact (smallJet_shift t n (smallCoordinates i)
    (fun y => (smallChart_mem_smallBallPeriodic z.2 hg i y).symm) (z.1, 0)).symm

private theorem frameJet_center_periodic (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) {g : Ball}
    (hg : g ∈ smallBallPeriodic) (i : Fin 2) (z : Cell) :
    smallFrameJet (smallPoint ((z + (smallCoordinates i, 0)).1, 0)) (smallBallField t)
      (smallBallFrame Ω) n (smallChart (z + (smallCoordinates i, 0)).2 g) =
        smallFrameJet (smallPoint (z.1, 0)) (smallBallField t) (smallBallFrame Ω) n
          (smallChart z.2 g) := by
  have h₁ : ((z + (smallCoordinates i, 0)).1, (0 : Space)) =
      ((z.1, 0) + (smallCoordinates i, 0) : Cell) := by simp
  have h₂ : (z + (smallCoordinates i, 0)).2 = z.2 := by simp
  rw [h₁, h₂]
  exact (smallFrameJet_shift t Ω n (smallCoordinates i)
    (fun y => (smallChart_mem_smallBallPeriodic z.2 hg i y).symm) (z.1, 0)).symm

section Kernel

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] {κ : Measure K} [IsProbabilityMeasure κ]

/-- The average of a kernel of width at most one is bounded in the weighted norms by `C W`,
where `W` is the comparison constant of the weight and `C` depends only on `m`, on the set of
torus directions and on the kernel measure. -/
theorem exists_smallBallAverage (T : Type*) [Fintype T] (κ : Measure K) [IsProbabilityMeasure κ]
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (S : ℝ) {w : Space → ℝ}
      (_ : Continuous w) (_ : ∀ x, 0 ≤ w x) {W : ℝ} (_ : 1 ≤ W)
      (_ : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x') {U : K → ℝ × ℝ} {Y : K → Space}
      {s : ℝ} {A : Ball →ₗ[ℝ] Ball} (_ : SmallBallKernel κ U Y s) (_ : s ≤ 1)
      (_ : SmallKernelAverage κ U Y A), SmallBallAverage t Ω S w m s (C * W) A := by
  choose C₁ hC₁ h₁ using fun n => exists_smallJet_average_le (T := T) (κ := κ) n
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallFrameJet_average_le (T := T) (κ := κ) m
  set C := 1 + (∑ n ∈ range (m + 1), C₁ n + C₂) with hC
  have hsum : 0 ≤ ∑ n ∈ range (m + 1), C₁ n := sum_nonneg fun n _ => hC₁ n
  have hC₀ : 0 ≤ C := by positivity
  have hle₂ : C₂ ≤ C := by linarith
  have hle₁ (n : ℕ) (hn : n ≤ m) : C₁ n ≤ C := by
    have h := single_le_sum (f := C₁) (fun n _ => hC₁ n) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    linarith
  refine ⟨C, hC₀, fun t Ω S {w} hw hw₀ {W} hW₁ hW {U Y s A} hK hs hA => ?_⟩
  have hW₀ : 0 ≤ W := zero_le_one.trans hW₁
  have hconst (X : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C) : ENNReal.ofReal (c ^ 2 * W) * X ≤
      ENNReal.ofReal ((C * W) ^ 2) * X := by
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hc hcC 2) (le_self_pow₀ hW₁ two_ne_zero) hW₀ (sq_nonneg C)
  refine ⟨fun g hg => kernelAverage_periodic hA hg, kernelAverage_letter hK hA t S,
    fun R g hg => ?_, fun n hn R g hg => ?_, fun R g hg => ?_⟩
  · have h := smallBallSq_average_le hK hs hw hW le_rfl hW₀ (C := 1)
      (G := fun z => |(A g : Cell → ℝ) z|) (G' := fun z => |(g : Cell → ℝ) z|)
      (fun z => abs_nonneg _) (joinedSmoothAlgebra_contDiff g).continuous.abs hw₀
      (fun i z => congrArg abs (hg i z)) (fun z => by
        rw [one_mul, hA]
        exact abs_integral_le_integral_abs) R
    simp only [sq_abs] at h
    exact h.trans (hconst _ zero_le_one (le_add_of_nonneg_right (by positivity)))
  · exact (smallBallSq_average_le hK hs hw hW le_rfl hW₀
      (G := fun z => smallJet (smallPoint (z.1, 0)) (smallBallField t) n (smallChart z.2 (A g)))
      (G' := fun z => smallJet (smallPoint (z.1, 0)) (smallBallField t) n (smallChart z.2 g))
      (fun z => smallJet_nonneg _ _ _ _) (continuous_smallJet_center t n g) hw₀
      (jet_center_periodic t n hg) (h₁ n t hK hs hA g) R).trans (hconst _ (hC₁ n) (hle₁ n hn))
  · exact (smallBallSq_average_le hK hs hw hW le_rfl hW₀
      (G := fun z => smallFrameJet (smallPoint (z.1, 0)) (smallBallField t) (smallBallFrame Ω) m
        (smallChart z.2 (A g)))
      (G' := fun z => smallFrameJet (smallPoint (z.1, 0)) (smallBallField t) (smallBallFrame Ω) m
        (smallChart z.2 g))
      (fun z => smallFrameJet_nonneg _ _) (continuous_smallFrameJet_center t Ω m g) hw₀
      (frameJet_center_periodic t Ω m hg) (h₂ t Ω hK hs hA g) R).trans (hconst _ hC₂ hle₂)

end Kernel

/-- The weighted norm of a function supported in a smaller ball. -/
theorem smallBallSq_le_of_support {w : Space → ℝ} {R₁ R : ℝ} (hR : R₁ ≤ R)
    {F : (ℝ × ℝ) → Space → ℝ≥0∞} (hF : ∀ q x, R₁ < hyperbolicChartDist x 0 → F q x = 0) (R' : ℝ) :
    smallBallSq w R' F ≤ smallBallSq w R F := by
  have hm := measurableSet_hyperbolicChartClosedBall (0 : Space) R
  unfold smallBallSq
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (w x) * ∫⁻ q, F q x ∂smallTorusMeasure ∂hyperbolicChartVolume :=
      setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [← lintegral_indicator hm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ hyperbolicChartClosedBall 0 R
      · rw [indicator_of_mem hx]
      · have hx' : R₁ < hyperbolicChartDist x 0 := hR.trans_lt (lt_of_not_ge hx)
        rw [indicator_of_notMem hx, lintegral_congr fun q => hF q x hx', lintegral_zero, mul_zero]

/-- Proposition 5.8, (5.43), with averages next to `E`, on the ball: the commutators of the averaged
small operator `A E A` with the words of order at most `m` in the letters, and its derivatives of
order at most `m - 1`. The coefficients of `E` are supported in the ball of radius `R₁`, and `R₁ + 2
r + s < R` with the width `s` of the average. The constant depends only on `m`, on the number of
torus directions, on `Ω₀` and on the bound `C_A` of the average. -/
theorem exists_smallBallAveraged_le (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) (C_A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {t : T → ℝ × ℝ} {Ω : ℝ × ℝ} (_ : SmallDirections t Ω Ω₀) {S r R₁ R W η s : ℝ} (_ : 1 ≤ S)
      (_ : Real.sinh R₁ ≤ S) (_ : 0 < r) (_ : r ≤ 1 / 2) (_ : R₁ + 2 * r + s < R) (_ : 0 ≤ W)
      {w : Space → ℝ} (_ : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x')
      {E A : Ball →ₗ[ℝ] Ball} (_ : SmallBallOperator t Ω m r R₁ η E)
      (_ : SmallBallAverage t Ω S w m s C_A A) {g : Ball} (_ : g ∈ smallBallPeriodic),
      (∀ b : List (T ⊕ Fin 3), b.length ≤ m →
        smallBallSq w R (fun q x => ENNReal.ofReal (((derivationWord (smallBallLetter t S) b
          (A (E (A g))) - A (E (A (derivationWord (smallBallLetter t S) b g))) : Ball) :
            Cell → ℝ) (q, x) ^ 2)) ≤
        ENNReal.ofReal ((C * W * η) ^ 2) * smallBallEnergy t Ω w R m g) ∧
      ∀ n, n + 1 ≤ m →
        smallBallSq w R (fun q x => smallJetSq t n (smallChart x (A (E (A g)))) (q, 0)) ≤
          ENNReal.ofReal ((C * W * η) ^ 2) * smallBallEnergy t Ω w R m g := by
  obtain ⟨C, hC, h⟩ := exists_smallBallOperator_le (T := T) m hΩ₀
  refine ⟨C_A ^ 2 * C, by positivity, fun {t Ω} hΩ {S r R₁ R W η s} hS hSR hr hr₁ hR hW {w} hw {E A}
    hE hA {g} hg => ?_⟩
  have hAg := hA.periodic g hg
  obtain ⟨h₁, h₂⟩ := h hΩ hS hSR hr hr₁ (by linarith : R₁ + 2 * r < R - s) hW hw hE hAg
  have hen : smallBallEnergy t Ω w (R - s) m (A g) ≤
      ENNReal.ofReal (C_A ^ 2) * smallBallEnergy t Ω w R m g := by
    have h := hA.energy_le (R - s) g hg
    rwa [sub_add_cancel] at h
  have hconst : ENNReal.ofReal (C_A ^ 2) * (ENNReal.ofReal ((C * W * η) ^ 2) *
      (ENNReal.ofReal (C_A ^ 2) * smallBallEnergy t Ω w R m g)) =
        ENNReal.ofReal ((C_A ^ 2 * C * W * η) ^ 2) * smallBallEnergy t Ω w R m g := by
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul
      (by positivity)]
    congr 2
    ring
  have hR₁ : R₁ ≤ R - s := by linarith
  refine ⟨fun b hb => ?_, fun n hn => ?_⟩
  · set D := derivationWord (smallBallLetter t S) b (E (A g)) -
      E (derivationWord (smallBallLetter t S) b (A g)) with hD
    have hDper : D ∈ smallBallPeriodic :=
      sub_mem (smallBallWord_mem_smallBallPeriodic t S b (hE.periodic _ hAg))
        (hE.periodic _ (smallBallWord_mem_smallBallPeriodic t S b hAg))
    have he : derivationWord (smallBallLetter t S) b (A (E (A g))) -
        A (E (A (derivationWord (smallBallLetter t S) b g))) = A D := by
      rw [hA.word, ← hA.word b g, hD, map_sub]
    rw [he, ← hconst]
    refine (hA.sq_le R D hDper).trans (mul_le_mul_right ?_ _)
    refine (smallBallSq_le_of_support hR₁ (fun q x hx => ?_) _).trans
      ((h₁ b hb).trans (mul_le_mul_right hen _))
    have h₃ := smallBallWord_eq_zero t S (hE.support (A g)) b (q, x) hx
    have h₄ := hE.support (derivationWord (smallBallLetter t S) b (A g)) (q, x) hx
    change ENNReal.ofReal (((derivationWord (smallBallLetter t S) b (E (A g)) : Cell → ℝ) (q, x) -
      (E (derivationWord (smallBallLetter t S) b (A g)) : Cell → ℝ) (q, x)) ^ 2) = 0
    rw [h₃, h₄, sub_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  · rw [← hconst]
    refine (hA.jet_le n (by omega) R _ (hE.periodic _ hAg)).trans (mul_le_mul_right ?_ _)
    exact (smallBallSq_le_of_support hR₁ (fun q x hx =>
      smallJetSq_center_eq_zero t n (hE.support (A g)) q hx) _).trans
        ((h₂ n hn).trans (mul_le_mul_right hen _))

end NLW
