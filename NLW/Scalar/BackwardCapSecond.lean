module

public import NLW.Scalar.BackwardCapCommutator
public import NLW.Scalar.BackwardCapSystem

import all NLW.Scalar.BackwardCapCommutator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Capped commutator bounds in the order-two chart

The chart ratio adds one shift moment per spatial order. The estimate keeps
the leading cap and the preceding cap separate at every nonnegative integer
order, in particular at both orders needed by the displacement and velocity
equations.
-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)

/-- The radius-independent multiplier in the capped coefficient commutator
bound at nonnegative chart order s and successor cap order k+1. -/
@[expose] noncomputable def backwardCapCoefficientFactor (s k : ℕ) : ℝ :=
  (2 : ℝ) ^ (s + 1) * ((k : ℝ) + 1) * 3 ^ k

private theorem cap_coefficient_factor_nonneg (s k : ℕ) :
    0 ≤ backwardCapCoefficientFactor s k := by
  unfold backwardCapCoefficientFactor
  positivity

private theorem cap_coefficient_factor_mono {s r : ℕ} (h : s ≤ r) (k : ℕ) :
    backwardCapCoefficientFactor s k ≤ backwardCapCoefficientFactor r k := by
  unfold backwardCapCoefficientFactor
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h 1)) (by positivity)) (by positivity)

private theorem backward_cap_tame_nonnegative_ratio {R : ℝ} (hR : 1 ≤ R)
    (s k : ℕ) (ξ η : Space) :
    (|backwardCap R (k + 1) ξ - backwardCap R (k + 1) η| * japaneseBracket η) *
        (japaneseBracket ξ ^ (s : ℤ) / japaneseBracket η ^ (s : ℤ)) ≤
      backwardCapCoefficientFactor s k *
        (japaneseBracket (ξ - η) ^ (s + 1) * backwardCap R (k + 1) η +
          japaneseBracket (ξ - η) ^ (k + 2 + s) * backwardCap R k η) := by
  let J := japaneseBracket (ξ - η)
  have hratio : japaneseBracket ξ / japaneseBracket η ≤ 2 * J :=
    (div_le_iff₀ (japaneseBracket_pos η)).2 (by
      simpa only [J, add_sub_cancel] using japaneseBracket_add_le_mul η (ξ - η))
  have hpos : 0 ≤ japaneseBracket ξ / japaneseBracket η :=
    div_nonneg (japaneseBracket_pos ξ).le (japaneseBracket_pos η).le
  rw [zpow_natCast, zpow_natCast, ← div_pow]
  have ht := backwardCap_tame hR k ξ η
  change _ ≤ (2 * ((k : ℝ) + 1) * 3 ^ k) *
        (J * backwardCap R (k + 1) η + J ^ (k + 2) * backwardCap R k η) at ht
  calc
    _ ≤ ((2 * ((k : ℝ) + 1) * 3 ^ k) *
        (J * backwardCap R (k + 1) η + J ^ (k + 2) * backwardCap R k η)) * (2 * J) ^ s :=
      mul_le_mul ht (pow_le_pow_left₀ hpos hratio _) (pow_nonneg hpos _)
        ((mul_nonneg (abs_nonneg _) (japaneseBracket_pos η).le).trans ht)
    _ = _ := by
      change _ = backwardCapCoefficientFactor s k *
        (J ^ (s + 1) * backwardCap R (k + 1) η + J ^ (k + 2 + s) * backwardCap R k η)
      rw [mul_pow, pow_succ J s, pow_add J (k + 2) s,
        backwardCapCoefficientFactor, pow_succ (2 : ℝ) s]
      ring

/-- A nonnegative chart order uses the degree-(s+1) moment on the leading
capped input and the degree-(k+2+s) moment on the preceding cap. -/
theorem norm_backwardCapMap_commutator_coefficient_nat_le {R : ℝ} (hR : 1 ≤ R)
    (s k : ℕ) (c : ℂ) (a : S) (u : L²) :
    ‖backwardCapMap R (k + 1) (backwardBesselCoefficient (s : ℤ) c a u) -
      backwardBesselCoefficient (s : ℤ) c a (backwardCapMap R (k + 1) u)‖ ≤
      (backwardCapCoefficientFactor s k * backwardBesselMoment ((s + 1 : ℕ) : ℤ) a) *
          ‖backwardCapMap R (k + 1) (backwardBesselLower 1 u)‖ +
        (backwardCapCoefficientFactor s k * backwardBesselMoment ((k + 2 + s : ℕ) : ℤ) a) *
          ‖backwardCapMap R k (backwardBesselLower 1 u)‖ := by
  refine norm_cap_commutator_of_symbol_bound hR k (s + 1) (k + 2 + s) (s : ℤ)
    (backwardCapCoefficientFactor s k) (cap_coefficient_factor_nonneg s k) ?_ c a u
  intro ξ z
  simpa only [sub_sub_cancel] using backward_cap_tame_nonnegative_ratio hR s k ξ (ξ - z)

/-- The order-two displacement commutator uses the degree-three moment on
the leading cap and degree k+4 on the preceding cap. -/
theorem norm_backwardCapMap_commutator_coefficient_two_le {R : ℝ} (hR : 1 ≤ R)
    (k : ℕ) (c : ℂ) (a : S) (u : L²) :
    ‖backwardCapMap R (k + 1) (backwardBesselCoefficient 2 c a u) -
      backwardBesselCoefficient 2 c a (backwardCapMap R (k + 1) u)‖ ≤
      (8 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment 3 a) *
          ‖backwardCapMap R (k + 1) (backwardBesselLower 1 u)‖ +
        (8 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment ((k + 4 : ℕ) : ℤ) a) *
          ‖backwardCapMap R k (backwardBesselLower 1 u)‖ := by
  simpa only [backwardCapCoefficientFactor, show (2 : ℝ) ^ (2 + 1 : ℕ) = 8 by norm_num,
    show (2 + 1 : ℕ) = 3 by decide, show k + 2 + 2 = k + 4 by omega, Nat.cast_ofNat] using
    norm_backwardCapMap_commutator_coefficient_nat_le hR 2 k c a u

private theorem cap_moment_nat_mono {s r : ℕ} (hs : s ≤ r) (a : S) :
    backwardBesselMoment (s : ℤ) a ≤ backwardBesselMoment (r : ℤ) a := by
  refine integral_mono (integrable_backwardBesselMoment_schwartz _ a)
    (integrable_backwardBesselMoment_schwartz _ a) fun ξ ↦ ?_
  simp only [Int.natAbs_natCast]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket ξ) hs) (norm_nonneg _)

private theorem cap_moment_nonneg (s : ℤ) (a : S) : 0 ≤ backwardBesselMoment s a :=
  integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) (norm_nonneg _)

/-- Uniform moment bounds at a maximal chart order control the coefficient
commutator in every smaller nonnegative integer chart. -/
theorem backwardCapCoefficient_commutator_le_moments {R : ℝ} (hR : 1 ≤ R)
    (k r : ℕ) {s : ℤ} (hs₀ : 0 ≤ s) (hsr : s ≤ (r : ℤ))
    (a : S) {M N : ℝ}
    (hM : backwardBesselMoment ((r + 1 : ℕ) : ℤ) a ≤ M)
    (hN : backwardBesselMoment ((k + 2 + r : ℕ) : ℤ) a ≤ N) (u : L²) :
    ‖backwardCapCommutator (backwardCapMap R (k + 1)) (backwardBesselCoefficient s 0 a) u‖ ≤
      backwardCapInputBound (backwardCapMap R (k + 1)) (backwardCapMap R k)
        (backwardCapCoefficientFactor r k * M) (backwardCapCoefficientFactor r k * N) u := by
  have hs : s.toNat ≤ r := by omega
  rw [← Int.toNat_of_nonneg hs₀, backwardCapCommutator_apply, norm_sub_rev]
  refine (norm_backwardCapMap_commutator_coefficient_nat_le hR s.toNat k 0 a u).trans ?_
  unfold backwardCapInputBound
  have hf := cap_coefficient_factor_mono hs k
  have hp := cap_coefficient_factor_nonneg r k
  have hM' := (cap_moment_nat_mono (Nat.add_le_add_right hs 1) a).trans hM
  have hN' := (cap_moment_nat_mono (Nat.add_le_add_left hs (k + 2)) a).trans hN
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul hf hM' (cap_moment_nonneg _ a) hp) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul hf hN' (cap_moment_nonneg _ a) hp) (norm_nonneg _))

/-- The drift and metric moments supply the concrete commutator inputs for
the capped wave system, with distinct leading and preceding-cap constants. -/
theorem backwardCapCoefficient_commutator_inputs {R : ℝ} (hR : 1 ≤ R)
    (k : ℕ) (a : Fin 3 → S) (f : Fin 3 → Fin 3 → S)
    {Mβ Nβ Mg Ng : ℝ}
    (hMβ : ∀ i, backwardBesselMoment 3 (a i) ≤ Mβ)
    (hNβ : ∀ i, backwardBesselMoment ((k + 4 : ℕ) : ℤ) (a i) ≤ Nβ)
    (hMg : ∀ i j, backwardBesselMoment 2 (f i j) ≤ Mg)
    (hNg : ∀ i j, backwardBesselMoment ((k + 3 : ℕ) : ℤ) (f i j) ≤ Ng) :
    (∀ s : ℤ, 0 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator (backwardCapMap R (k + 1)) (backwardBesselCoefficient s 0 (a i)) x‖ ≤
        backwardCapInputBound (backwardCapMap R (k + 1)) (backwardCapMap R k)
          (backwardCapCoefficientFactor 2 k * Mβ) (backwardCapCoefficientFactor 2 k * Nβ) x) ∧
    (∀ i j x, ‖backwardCapCommutator (backwardCapMap R (k + 1))
      (backwardBesselCoefficient 1 0 (f i j)) x‖ ≤
        backwardCapInputBound (backwardCapMap R (k + 1)) (backwardCapMap R k)
          (backwardCapCoefficientFactor 1 k * Mg) (backwardCapCoefficientFactor 1 k * Ng) x) := by
  exact ⟨fun s hs₀ hs₂ i x ↦ backwardCapCoefficient_commutator_le_moments hR k 2 hs₀ hs₂
    (a i) (hMβ i) (hNβ i) x, fun i j x ↦ backwardCapCoefficient_commutator_le_moments hR k 1
      (by norm_num) le_rfl (f i j) (hMg i j) (hNg i j) x⟩

/-- The concrete cap multipliers satisfy the two energy remainder bounds.
Only the degree-three drift and degree-two metric moments enter the leading
constant. The higher moments multiply only the preceding capped energy. -/
theorem norm_backwardCapEnergy_remainders_of_moments {R : ℝ} (hR : 1 ≤ R)
    (k : ℕ) (b : ℝ) (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (d : Fin 3 → Fin 3 → ℂ) (f : Fin 3 → Fin 3 → S)
    {Mβ Nβ Mg Ng : ℝ}
    (hMβ : ∀ i, backwardBesselMoment 3 (a i) ≤ Mβ)
    (hNβ : ∀ i, backwardBesselMoment ((k + 4 : ℕ) : ℤ) (a i) ≤ Nβ)
    (hMg : ∀ i j, backwardBesselMoment 2 (f i j) ≤ Mg)
    (hNg : ∀ i j, backwardBesselMoment ((k + 3 : ℕ) : ℤ) (f i j) ≤ Ng)
    (Z w : L²) :
    let P := backwardCapMap R (k + 1)
    let Q := backwardCapMap R k
    let E := ‖backwardBesselLower 1 (P Z)‖ + ‖backwardBesselLower 1 (P w)‖
    let Eprev := ‖backwardBesselLower 1 (Q Z)‖ + ‖backwardBesselLower 1 (Q w)‖
    let bound := backwardCapLeadingRemainderBound b
        (backwardCapCoefficientFactor 2 k * Mβ) (backwardCapCoefficientFactor 1 k * Mg) * E +
      backwardCapLowerRemainderBound
        (backwardCapCoefficientFactor 2 k * Nβ) (backwardCapCoefficientFactor 1 k * Ng) * Eprev
    ‖backwardCapDisplacementRemainder P b c a Z‖ ≤ bound ∧
      ‖backwardCapVelocityRemainder P b c a d f Z w‖ ≤ bound := by
  obtain ⟨hβ, hg⟩ := backwardCapCoefficient_commutator_inputs hR k a f hMβ hNβ hMg hNg
  exact norm_backwardCapEnergy_remainders (backwardCapMap R (k + 1)) (backwardCapMap R k)
    (backwardCapMap_commute_lower R (k + 1) 1) (backwardCapMap_commute_lower R k 1)
    (backwardCapMap_commute_deriv R (k + 1)) (backwardCapMap_commute_deriv R k) b c a d f
    (mul_nonneg (cap_coefficient_factor_nonneg 2 k) ((cap_moment_nonneg _ _).trans (hMβ 0)))
    (mul_nonneg (cap_coefficient_factor_nonneg 2 k) ((cap_moment_nonneg _ _).trans (hNβ 0)))
    (mul_nonneg (cap_coefficient_factor_nonneg 1 k) ((cap_moment_nonneg _ _).trans (hMg 0 0)))
    (mul_nonneg (cap_coefficient_factor_nonneg 1 k) ((cap_moment_nonneg _ _).trans (hNg 0 0)))
    hβ hg Z w

end NLW
