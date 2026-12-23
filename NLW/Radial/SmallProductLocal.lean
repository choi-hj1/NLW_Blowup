module

public import NLW.Radial.SmallProductBox
public import NLW.Radial.SmallProductOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product estimate for coefficients in a uniformly local Sobolev space

Proposition 5.8, (5.43). A coefficient is measured by the square integrals over unit boxes of its
derivatives through order `m` (`SmallLocalBound`), and a weight by its comparison at physical
distance one on the sphere (`SmallWeightBound`). If at least five orders are left on the
coefficient, its derivative is bounded pointwise. The file also bounds the integral of the density
of a derivative of a field. The product estimate for `m ≥ 10` is in `SmallProductEstimate`.
-/

public section

open MeasureTheory Set Finset
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The unit box with radial coordinates from `a` to `a + 1` over the arc ball
at the unit vector `y`. -/
@[expose] def smallBox (S a : ℝ) (y : Space₃) : Set Outer :=
  {z | z.1 ∈ Icc a (a + 1) ∧ z.2.2 ∈ smallArcBall S y}

/-- The uniformly local `H^m` bound: the square integrals over the unit boxes of
the derivatives through order `m` are at most `η ^ 2`. -/
@[expose] def SmallLocalBound (S : ℝ) (m : ℕ) (η : ℝ) (e : Smooth) : Prop :=
  ∀ i b, i + b.length ≤ m → ∀ a : ℝ, ∀ y ∈ Metric.sphere (0 : Space₃) 1,
    ∫⁻ z in smallBox S a y, ‖(derivationPower joinedSmoothRadial i
      (derivationWord (joinedSmoothLetter S) b e) : Outer → ℝ) z‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤ ENNReal.ofReal η ^ (2 : ℝ)

/-- The weight is comparable at physical distance less than one on the sphere. -/
@[expose] def SmallWeightBound (S c : ℝ) (ρ : Cell → ℝ) : Prop :=
  ∀ q ∈ smallCellSet, ∀ q' ∈ smallCellSet, q'.2 ∈ smallArcBall S q.2 → ρ q ≤ c * ρ q'

section Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {M : Measure E}

/-- The seminorm in terms of the square integral. -/
theorem joinedWeightedSeminorm_le_iff (hM : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M)
    {V : ℝ} (hV : 0 ≤ V) (f : joinedSmoothAlgebra E) :
    joinedWeightedSeminorm hM f ≤ V ↔
      ∫⁻ z, ‖(f : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M ≤ ENNReal.ofReal V ^ (2 : ℝ) := by
  have h : eLpNorm (f : E → ℝ) 2 M ^ (2 : ℝ) = ∫⁻ z, ‖(f : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (hM f).aestronglyMeasurable
  rw [← h, ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), joinedWeightedSeminorm_apply,
    Lp.norm_toLp, ← ENNReal.ofReal_le_ofReal_iff hV,
    ENNReal.ofReal_toReal (hM f).eLpNorm_ne_top]

/-- The seminorm is monotone in the measure. -/
theorem joinedWeightedSeminorm_mono {M' : Measure E}
    (hM : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M)
    (hM' : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M') (h : M ≤ M')
    (f : joinedSmoothAlgebra E) : joinedWeightedSeminorm hM f ≤ joinedWeightedSeminorm hM' f := by
  rw [joinedWeightedSeminorm_apply, joinedWeightedSeminorm_apply, Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono (hM' f).eLpNorm_ne_top (eLpNorm_mono_measure _ h)

end Seminorm

section Measure

variable {ν : Measure Cell} {w : Outer → ℝ}

theorem lintegral_joinedOuterMeasure (a b : ℝ) (hw : Measurable w) {φ : Outer → ℝ≥0∞}
    (hφ : Measurable φ) : ∫⁻ z, φ z ∂joinedOuterMeasure a b ν w =
      ∫⁻ z in Icc a b ×ˢ univ, ENNReal.ofReal (w z) * φ z ∂(volume : Measure ℝ).prod ν := by
  rw [joinedOuterMeasure, lintegral_withDensity_eq_lintegral_mul _ hw.ennreal_ofReal hφ]
  rfl

theorem joinedOuterMeasure_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    joinedOuterMeasure a b ν w ≤ joinedOuterMeasure a' b' ν w := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [joinedOuterMeasure, joinedOuterMeasure, withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono_measure (Measure.restrict_mono_set _
    (prod_mono (Icc_subset_Icc ha hb) subset_rfl)) _) le_rfl

end Measure

theorem derivation_word_word (S : ℝ) (i k : ℕ) (a b : List Letters) (f : Smooth) :
    derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) a
      (derivationPower joinedSmoothRadial k (derivationWord (joinedSmoothLetter S) b f))) =
      derivationPower joinedSmoothRadial (i + k)
        (derivationWord (joinedSmoothLetter S) (a ++ b) f) := by
  have h₁ (c : List Letters) (g : Smooth) : derivationWord (joinedSmoothLetter S) c
      (derivationPower joinedSmoothRadial k g) =
      derivationPower joinedSmoothRadial k (derivationWord (joinedSmoothLetter S) c g) :=
    derivationWord_comm (fun j a => (derivationPower_comm (f := (joinedSmoothLetter S j).toLinearMap)
      (joinedSmoothRadial_letter S j) k a).symm) c g
  have h₂ : derivationWord (joinedSmoothLetter S) a (derivationWord (joinedSmoothLetter S) b f) =
      derivationWord (joinedSmoothLetter S) (a ++ b) f := by
    induction a with
    | nil => rfl
    | cons j a ih => exact congrArg (joinedSmoothLetter S j) ih
  rw [h₁, h₂]
  induction i with
  | zero => rw [zero_add]; rfl
  | succ i ih =>
    rw [derivationPower_succ, ih, Nat.add_right_comm, derivationPower_succ]

/-- The integral of the density of a derivative from the integrals of the
derivatives of five more orders. The density has `1562` terms. -/
theorem lintegral_smallDensity_le (S : ℝ) {M : Measure Outer} {f : Smooth} {n : ℕ} {X : ℝ≥0∞}
    (h : ∀ i b, i + b.length ≤ n + 5 → ∫⁻ z, ‖(derivationPower joinedSmoothRadial i
      (derivationWord (joinedSmoothLetter S) b f) : Outer → ℝ) z‖ₑ ^ (2 : ℝ) ∂M ≤ X)
    {k : ℕ} {b : List Letters} (hk : k + b.length ≤ n) :
    ∫⁻ z, smallDensity S (derivationPower joinedSmoothRadial k
      (derivationWord (joinedSmoothLetter S) b f)) z ∂M ≤ 1562 * X := by
  have hterm (i : Fin 2) (l : Fin 5) (c : Fin l → Letters) :
      ∫⁻ z, ‖(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S)
        (List.ofFn c) (derivationPower joinedSmoothRadial k
          (derivationWord (joinedSmoothLetter S) b f))) : Outer → ℝ) z‖ₑ ^ (2 : ℝ) ∂M ≤ X := by
    rw [derivation_word_word]
    exact h _ _ (by rw [List.length_append, List.length_ofFn]; omega)
  unfold smallDensity
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun n _ =>
    Finset.measurable_sum _ fun b _ => measurable_smooth_sq _]
  calc
    _ ≤ ∑ _i : Fin 2, ∑ l : Fin 5, ∑ _c : Fin l → Letters, X := by
      refine sum_le_sum fun i _ => ?_
      rw [lintegral_finsetSum _ fun n _ => Finset.measurable_sum _ fun b _ => measurable_smooth_sq _]
      refine sum_le_sum fun l _ => ?_
      rw [lintegral_finsetSum _ fun b _ => measurable_smooth_sq _]
      exact sum_le_sum fun c _ => hterm i l c
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul, Fin.sum_univ_five]
      push_cast
      norm_num
      ring

/-- A coefficient with five spare orders is bounded pointwise. -/
theorem SmallLocalBound.enorm_sq_le {S η : ℝ} {m : ℕ} {e : Smooth} (hS : 4 ≤ S)
    (he : SmallLocalBound S m η e) {i : ℕ} {b : List Letters} (hi : i + b.length + 5 ≤ m)
    {z : Outer} (hz : z.2 ∈ smallCellSet) :
    ‖(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b e) :
      Outer → ℝ) z‖ₑ ^ (2 : ℝ) ≤ 7116521984 * ENNReal.ofReal η ^ (2 : ℝ) := by
  refine (enorm_sq_le_smallBox hS _ hz).trans ?_
  have hset : {y | (z, y) ∈ smallBoxRelation S} = smallBox S (z.1 - 1) z.2.2 := by
    ext y
    simp [smallBoxRelation, smallBox]
  rw [hset]
  refine (mul_le_mul_right (lintegral_smallDensity_le S (n := m - 5)
    (fun k c hk => he k c (by omega) (z.1 - 1) z.2.2 hz.2) (by omega)) _).trans (le_of_eq ?_)
  rw [← mul_assoc]
  norm_num

end NLW
