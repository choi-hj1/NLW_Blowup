module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Odd exponent rounding for the radial scale -/

public section

namespace NLW

/-- Rounding `x` by the natural floor of `x + 1/2` gives an odd exponent within one
of `1 + 2 * x`. Its scaling parameter has reciprocal within `1/2` of `x`. -/
theorem odd_rounding_spec {x : ℝ} (hx : 3 < x) :
    let n : ℕ := ⌊x + 1 / 2⌋₊
    let p : ℕ := 2 * n + 1
    let α : ℝ := 2 / ((p : ℝ) - 1)
    Odd p ∧ 5 < p ∧ |(p : ℝ) - (1 + 2 * x)| ≤ 1 ∧
      0 < α ∧ α < 1 / 2 ∧ |1 / α - x| ≤ 1 / 2 := by
  intro n p α
  have hfloor_le : (n : ℝ) ≤ x + 1 / 2 :=
    Nat.floor_le (by linarith only [hx])
  have hlt_floor : x + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn : 3 ≤ n := by
    apply Nat.le_floor
    norm_num
    linarith only [hx]
  have hp : 5 < p := by
    change 5 < 2 * n + 1
    omega
  have hp_real : (5 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_cast : (p : ℝ) = 2 * (n : ℝ) + 1 := by
    simp only [p, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hden : 0 < (p : ℝ) - 1 := by linarith only [hp_real]
  refine ⟨⟨n, rfl⟩, hp, ?_, div_pos (by norm_num) hden, ?_, ?_⟩
  · rw [hp_cast, abs_le]
    constructor
    · linarith only [hlt_floor]
    · linarith only [hfloor_le]
  · apply (div_lt_iff₀ hden).2
    linarith only [hp_real]
  · change |1 / (2 / ((p : ℝ) - 1)) - x| ≤ 1 / 2
    rw [one_div_div, hp_cast, abs_le]
    constructor
    · linarith only [hlt_floor]
    · linarith only [hfloor_le]

/-- The scale (2.5) admits an odd exponent greater than five with the stated rounding bounds. When
`ε < 1`, its scaling parameter also satisfies `0 < α * L < 1`. -/
theorem exists_odd_scale_exponent {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hscale : 3 < L * Real.exp (1 / ε)) :
    ∃ p : ℕ, Odd p ∧ 5 < p ∧ |(p : ℝ) - (1 + 2 * L * Real.exp (1 / ε))| ≤ 1 ∧
      let α : ℝ := 2 / ((p : ℝ) - 1)
      0 < α ∧ α < 1 / 2 ∧ |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 ∧
        (ε < 1 → 0 < α * L ∧ α * L < 1) := by
  let x : ℝ := L * Real.exp (1 / ε)
  let p : ℕ := 2 * ⌊x + 1 / 2⌋₊ + 1
  let α : ℝ := 2 / ((p : ℝ) - 1)
  obtain ⟨hodd, hp, hround, hα, hαhalf, hinv⟩ := odd_rounding_spec hscale
  rw [← mul_assoc] at hround
  refine ⟨p, hodd, hp, hround, hα, hαhalf, hinv, fun hεlt ↦ ⟨mul_pos hα hL, ?_⟩⟩
  have hparameter : (1 : ℝ) < 1 / ε :=
    (lt_div_iff₀ hε).2 (by rwa [one_mul])
  have hexp : (2 : ℝ) < Real.exp (1 / ε) :=
    lt_of_lt_of_le (by linarith only [hparameter]) (Real.add_one_le_exp (1 / ε))
  have htwice : 2 * L < L * Real.exp (1 / ε) := by
    rw [mul_comm 2 L]
    exact mul_lt_mul_of_pos_left hexp hL
  have hlower : -(1 / 2 : ℝ) ≤ 1 / α - L * Real.exp (1 / ε) := (abs_le.mp hinv).1
  apply (lt_div_iff₀' (show 0 < α from hα)).1
  linarith only [hscale, htwice, hlower]

end NLW
