module

public import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer energy in the seminorms of the joined norms

(5.19) and (5.28). The outer energy is a sum, with coefficients `7 / 30`, `λ / (5 K)` and `λ / 8`,
of squares of the weighted `L²` seminorms of `F_x`, `∂_Ω F` and the scaled rotations of `F`, which
are the outer slots of order zero of the joined norms. For a field which vanishes at `x_-` the
multiplier `F_x + η ∂_Ω F + ε λ F` is bounded by the square root of the outer energy with a
numerical constant, if `λ K ≤ 1 / 250`. The bound of `F` by `F_x` is the integration from `x_-`. -/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

section Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
  (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)

private theorem inner_toLp (f g : joinedSmoothAlgebra E) :
    inner ℝ (joinedSmoothToLp hμ f) (joinedSmoothToLp hμ g) = ∫ x, (f : E → ℝ) x * (g : E → ℝ) x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hμ f).coeFn_toLp, (hμ g).coeFn_toLp] with x hf hg
  change inner ℝ ((hμ f).toLp (f : E → ℝ) x) ((hμ g).toLp (g : E → ℝ) x) = _
  rw [hf, hg, real_inner_comm]
  rfl

/-- The square of the weighted seminorm is the integral of the square. -/
theorem joinedWeightedSeminorm_sq (f : joinedSmoothAlgebra E) :
    joinedWeightedSeminorm hμ f ^ 2 = ∫ x, (f : E → ℝ) x ^ 2 ∂μ := by
  have h := inner_toLp hμ f f
  rw [real_inner_self_eq_norm_sq] at h
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  exact (sq _).symm

/-- The Cauchy--Schwarz inequality for the weighted seminorms. -/
theorem abs_integral_mul_le_joinedWeightedSeminorm (f g : joinedSmoothAlgebra E) :
    |∫ x, (f : E → ℝ) x * (g : E → ℝ) x ∂μ| ≤
      joinedWeightedSeminorm hμ f * joinedWeightedSeminorm hμ g := by
  rw [← inner_toLp hμ]
  exact abs_real_inner_le_norm _ _

include hμ in
theorem integrable_joinedSmooth_sq (f : joinedSmoothAlgebra E) :
    Integrable (fun x => (f : E → ℝ) x ^ 2) μ := (hμ f).integrable_sq

end Seminorm

namespace JoinedParams

variable (q : JoinedParams) (i : Option UnitSphere)

/-- (5.19): the outer energy as a sum of squares of outer slots of order zero. -/
theorem integral_outerDensity (F : Smooth) :
    ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i =
      7 / 30 * joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) ^ 2 +
        q.lam / q.K / 5 *
          joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerField (some none) F) ^ 2 +
        q.lam / 8 * ∑ k : Fin 3,
          joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerField (some (some k)) F) ^ 2 := by
  have hi (g : Smooth) := integrable_joinedSmooth_sq (q.outerMeasure_memLp i) g
  simp only [joinedWeightedSeminorm_sq]
  have h₁ := (hi (joinedSmoothRadial F)).const_mul (7 / 30)
  have h₂ := (hi (q.outerField (some none) F)).const_mul (q.lam / q.K / 5)
  have h₃ := (integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ =>
    hi (q.outerField (some (some k)) F)).const_mul (q.lam / 8)
  have h₄ := integral_add (h₁.add h₂) h₃
  have h₅ := integral_add h₁ h₂
  simp only [Pi.add_apply] at h₄ h₅
  rw [← integral_finsetSum _ fun k _ => hi _, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← h₅, ← h₄]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change 7 / 30 * _ ^ 2 + q.lam / q.K / 5 * _ ^ 2 + q.lam / 8 *
    ((∑ k : Fin 3, q.outerField (some (some k)) F ^ 2 : Smooth) : Outer → ℝ) w = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

theorem lam_pos : 0 < q.lam := Real.rpow_pos_of_pos q.eps_pos _

theorem lam_le_one : q.lam ≤ 1 :=
  Real.rpow_le_one q.eps_pos.le q.eps_lt_one.le (by norm_num)

/-- The length of the outer interval. -/
theorem eps_mul_length : q.ε * (q.right - q.left) = 4 * q.K - 1 := by
  have h := q.eps_pos.ne'
  rw [right, left]
  field_simp
  ring

/-- The absolute value of the coefficient `η` is at most `5 λ` on the outer interval. -/
theorem abs_eta_le {x : ℝ} (hx : x ∈ Icc q.left q.right) : |q.eta x| ≤ 5 * q.lam := by
  have hK := q.K_pos
  have h₀ : 0 ≤ q.ε * (q.right - x) / q.K :=
    div_nonneg (mul_nonneg q.eps_pos.le (sub_nonneg.2 hx.2)) hK.le
  have h₁ : q.ε * (q.right - x) / q.K ≤ 4 := by
    rw [div_le_iff₀ hK]
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 q.right) q.eps_pos.le
    rw [q.eps_mul_length] at h
    linarith
  rw [eta, abs_mul, abs_neg, abs_of_pos q.lam_pos, abs_of_nonneg (by linarith), mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) q.lam_pos.le

variable {q i}

/-- (5.28): integration from `x_-`. -/
theorem seminorm_le_radial {F : Smooth} (h₀ : ∀ y : Cell, (F : Outer → ℝ) (q.left, y) = 0) :
    joinedWeightedSeminorm (q.outerMeasure_memLp i) F ≤ (q.right - q.left) *
      joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) :=
  joinedWeightedSeminorm_le_radial q.left_lt_right.le (q.continuous_outerWeight i)
    (q.outerMeasure_memLp i) h₀

private theorem seminorm_eta_le (g : Smooth) : joinedWeightedSeminorm (q.outerMeasure_memLp i)
    (joinedSmoothRadialFunction q.eta q.contDiff_eta * g) ≤
      5 * q.lam * joinedWeightedSeminorm (q.outerMeasure_memLp i) g := by
  have hmem : ∀ᵐ z ∂q.outerMeasure i, z ∈ Icc q.left q.right ×ˢ smallCellSet :=
    joinedOuterMeasure_ae_mem (ae_smallCellMeasure q.S)
  exact joinedWeightedSeminorm_mul_le _ _ _ (hmem.mono fun z hz => q.abs_eta_le hz.1)

private theorem multiplier_scalar {a b X l K : ℝ} (hl : 0 < l) (hK : 1 ≤ K)
    (hlK : l * K ≤ 1 / 250) (h : 7 / 30 * a ^ 2 + l / K / 5 * b ^ 2 ≤ X) (ha : 0 ≤ a) :
    ((1 + 4 * (l * K)) * a + 5 * l * b) ^ 2 ≤ 16 * X := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have h₁ : ((1 + 4 * (l * K)) * a) ^ 2 ≤ (254 / 250 * a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) ha) 2
  have h₂ : (5 * l * b) ^ 2 ≤ 1 / 2 * (l / K / 5 * b ^ 2) := by
    have h₃ : (5 * l * b) ^ 2 = 125 * (l * K) * (l / K / 5 * b ^ 2) := by
      field_simp
      ring
    rw [h₃]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₄ : 0 ≤ l / K / 5 * b ^ 2 := by positivity
  nlinarith [sq_nonneg ((1 + 4 * (l * K)) * a - 5 * l * b), sq_nonneg a]

/-- (5.16): the multiplier of a field which vanishes at `x_-` is bounded by four times the square
root of the outer energy, if `λ K ≤ 1 / 250`. -/
theorem seminorm_outerMultiplier_sq_le (hlK : q.lam * q.K ≤ 1 / 250) {F : Smooth}
    (h₀ : ∀ y : Cell, (F : Outer → ℝ) (q.left, y) = 0) :
    joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerMultiplier F) ^ 2 ≤
      16 * ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i := by
  let N := joinedWeightedSeminorm (q.outerMeasure_memLp i)
  have hl := q.lam_pos
  have hN (g : Smooth) : 0 ≤ N g := apply_nonneg N g
  have h₁ : N (q.outerMultiplier F) ≤ (1 + 4 * (q.lam * q.K)) * N (joinedSmoothRadial F) +
      5 * q.lam * N (q.outerField (some none) F) := by
    have h₂ : N ((q.ε * q.lam) • F) ≤ 4 * (q.lam * q.K) * N (joinedSmoothRadial F) := by
      have h₃ : q.ε * q.lam * N F ≤ q.ε * q.lam * ((q.right - q.left) * N (joinedSmoothRadial F)) :=
        mul_le_mul_of_nonneg_left (seminorm_le_radial h₀) (mul_pos q.eps_pos hl).le
      rw [map_smul_eq_mul, Real.norm_of_nonneg (mul_pos q.eps_pos hl).le]
      refine h₃.trans ?_
      have h₄ : q.ε * q.lam * ((q.right - q.left) * N (joinedSmoothRadial F)) =
          q.lam * (4 * q.K - 1) * N (joinedSmoothRadial F) := by
        rw [← q.eps_mul_length]
        ring
      rw [h₄]
      exact mul_le_mul_of_nonneg_right (by linarith) (hN _)
    have h₅ := map_add_le_add N (joinedSmoothRadial F + joinedSmoothRadialFunction q.eta
      q.contDiff_eta * q.outerField (some none) F) ((q.ε * q.lam) • F)
    have h₆ := map_add_le_add N (joinedSmoothRadial F) (joinedSmoothRadialFunction q.eta
      q.contDiff_eta * q.outerField (some none) F)
    have h₇ : N (joinedSmoothRadialFunction q.eta q.contDiff_eta * q.outerField (some none) F) ≤
      5 * q.lam * N (q.outerField (some none) F) := seminorm_eta_le _
    refine h₅.trans ?_
    linarith
  refine (pow_le_pow_left₀ (hN _) h₁ 2).trans (multiplier_scalar hl q.one_le_K hlK ?_ (hN _))
  rw [q.integral_outerDensity i F]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end JoinedParams

end NLW
