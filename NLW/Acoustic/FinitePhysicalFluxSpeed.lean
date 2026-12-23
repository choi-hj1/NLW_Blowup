module

public import NLW.Angular.OutgoingReach
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace NLW

open Matrix

/-- The mixed term of a symmetric nonnegative matrix is controlled by its quadratic form. -/
theorem matrixMixedTermSqLe {ι : Type*} [Fintype ι]
    (N : Matrix ι ι ℝ) (x q : ι → ℝ) (r : ℝ)
    (hSymm : ∀ i j, N i j = N j i)
    (hNonneg : ∀ y : ι → ℝ, 0 ≤ dotProduct y (N.mulVec y))
    (hx : dotProduct x (N.mulVec x) ≤ 4 * r ^ 2) :
    (dotProduct x (N.mulVec q)) ^ 2 ≤
      4 * r ^ 2 * dotProduct q (N.mulVec q) := by
  classical
  let B (u v : ι → ℝ) : ℝ := ∑ i, ∑ j, u i * (N i j * v j)
  have hB (u v : ι → ℝ) : B u v = dotProduct u (N.mulVec v) := by
    simp only [B, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hswap : B q x = B x q := by
    dsimp only [B]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hSymm j i]
    ring
  have hform (a b : ℝ) :
      B (fun i => a * x i + b * q i) (fun i => a * x i + b * q i) =
        a ^ 2 * B x x + a * b * B x q + a * b * B q x + b ^ 2 * B q q := by
    simp only [B, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  let P := B x x
  let Q := B q q
  let L := B x q
  have hP : 0 ≤ P := by
    simpa only [P, hB] using hNonneg x
  have hQ : 0 ≤ Q := by
    simpa only [Q, hB] using hNonneg q
  have htest (a b : ℝ) : 0 ≤ a ^ 2 * P + 2 * a * b * L + b ^ 2 * Q := by
    have ht := hNonneg (fun i => a * x i + b * q i)
    rw [← hB, hform, hswap] at ht
    change 0 ≤ a ^ 2 * P + a * b * L + a * b * L + b ^ 2 * Q at ht
    nlinarith only [ht]
  have hdisc : L ^ 2 ≤ P * Q := by
    by_cases hzero : Q = 0
    · have ht := htest L (-(P + 1))
      rw [hzero, mul_zero, add_zero] at ht
      have hpL : 0 ≤ P * L ^ 2 := mul_nonneg hP (sq_nonneg L)
      rw [hzero, mul_zero]
      nlinarith only [ht, hpL]
    · have hpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hzero)
      have ht := htest Q (-L)
      have hprod : 0 ≤ Q * (P * Q - L ^ 2) := by
        nlinarith only [ht]
      by_contra! hlt
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt))
  have hbound : P ≤ 4 * r ^ 2 := by
    simpa only [P, hB] using hx
  have hfinal : L ^ 2 ≤ 4 * r ^ 2 * Q :=
    hdisc.trans (mul_le_mul_of_nonneg_right hbound hQ)
  simpa only [L, Q, hB] using hfinal

/-- The scalar normal flux is bounded by the outgoing speed times the energy. -/
theorem finitePhysicalFluxSpeed
    (s ε A Q C T r b L K v w : ℝ)
    (hs : 0 < s) (hε : 0 ≤ ε) (hA : s / 3 ≤ A)
    (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hT : |T| ≤ C * ε * r)
    (hr : 0 ≤ r) (hb : |b| ≤ 2) (hL : L ^ 2 ≤ 4 * r ^ 2 * Q)
    (hK : 16 ≤ K) (hKC : 3 * C ≤ K) :
    |T * v ^ 2 - 2 * b * v * L| ≤
      r * outgoingReachSpeed K ε s * (w ^ 2 + A * v ^ 2 + Q) := by
  let E := A * v ^ 2 + Q
  have hA0 : 0 ≤ A := le_trans (by positivity : 0 ≤ s / 3) hA
  have hAv0 : 0 ≤ A * v ^ 2 := mul_nonneg hA0 (sq_nonneg v)
  have hE : 0 ≤ E := add_nonneg hAv0 hQ
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hsqrt_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
  have hq_sq : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
  have hL' : |L| ≤ 2 * r * Real.sqrt Q := by
    have hright : 0 ≤ 2 * r * Real.sqrt Q := by positivity
    have hsq : |L| ^ 2 ≤ (2 * r * Real.sqrt Q) ^ 2 := by
      calc
        |L| ^ 2 = L ^ 2 := sq_abs L
        _ ≤ 4 * r ^ 2 * Q := hL
        _ = (2 * r * Real.sqrt Q) ^ 2 := by
          rw [mul_pow, hq_sq]
          ring
    by_contra! hlt
    have hsum : 0 < |L| + 2 * r * Real.sqrt Q :=
      add_pos_of_pos_of_nonneg (hright.trans_lt hlt) hright
    have hp := mul_pos (sub_pos.mpr hlt) hsum
    nlinarith only [hp, hsq]
  have hAv : s / 3 * v ^ 2 ≤ A * v ^ 2 :=
    mul_le_mul_of_nonneg_right hA (sq_nonneg v)
  have hmix : Real.sqrt s * |v| * Real.sqrt Q ≤ E := by
    have hexpand :
        (Real.sqrt s * |v| - 2 * Real.sqrt Q) ^ 2 =
          s * v ^ 2 - 4 * (Real.sqrt s * |v| * Real.sqrt Q) + 4 * Q := by
      calc
        _ = (Real.sqrt s) ^ 2 * |v| ^ 2 -
              4 * (Real.sqrt s * |v| * Real.sqrt Q) + 4 * (Real.sqrt Q) ^ 2 := by
          ring
        _ = _ := by rw [hsqrt_sq, sq_abs, hq_sq]
    have hsq := sq_nonneg (Real.sqrt s * |v| - 2 * Real.sqrt Q)
    rw [hexpand] at hsq
    have hsv : 0 ≤ s * v ^ 2 := mul_nonneg hs.le (sq_nonneg v)
    change Real.sqrt s * |v| * Real.sqrt Q ≤ A * v ^ 2 + Q
    nlinarith only [hsq, hAv, hsv]
  have hcross : 4 * Real.sqrt s * |v| * |L| ≤ 8 * r * E := by
    calc
      _ ≤ (4 * Real.sqrt s * |v|) * (2 * r * Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left hL' (by positivity)
      _ = (8 * r) * (Real.sqrt s * |v| * Real.sqrt Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmix (by positivity)
  have hcross' : 4 * |v| * |L| ≤ (r * K * E) / (2 * Real.sqrt s) := by
    apply (le_div_iff₀ (show 0 < 2 * Real.sqrt s by positivity)).2
    calc
      _ = 2 * (4 * Real.sqrt s * |v| * |L|) := by ring
      _ ≤ 2 * (8 * r * E) := mul_le_mul_of_nonneg_left hcross (by norm_num)
      _ = 16 * (r * E) := by ring
      _ ≤ K * (r * E) := mul_le_mul_of_nonneg_right hK (mul_nonneg hr hE)
      _ = _ := by ring
  have habsCross : |2 * b * v * L| ≤ 4 * |v| * |L| := by
    simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      _ ≤ (2 * 2) * |v| * |L| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb (by norm_num)) (abs_nonneg v))
          (abs_nonneg L)
      _ = _ := by ring
  have hCA : C * (s * v ^ 2) ≤ K * E := by
    have hAv' : s * v ^ 2 ≤ 3 * (A * v ^ 2) := by
      nlinarith only [hAv]
    calc
      _ ≤ C * (3 * (A * v ^ 2)) := mul_le_mul_of_nonneg_left hAv' hC
      _ = (3 * C) * (A * v ^ 2) := by ring
      _ ≤ K * (A * v ^ 2) := mul_le_mul_of_nonneg_right hKC hAv0
      _ ≤ K * E :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQ) hK0
  have htime : |T * v ^ 2| ≤ (r * K * E) * (ε / s) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    calc
      _ ≤ (C * ε * r) * v ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg v)
      _ = (r * (ε / s)) * (C * (s * v ^ 2)) := by
        field_simp [ne_of_gt hs] <;> ring
      _ ≤ (r * (ε / s)) * (K * E) := mul_le_mul_of_nonneg_left hCA (by positivity)
      _ = _ := by ring
  have hspeed : 0 ≤ r * outgoingReachSpeed K ε s := by
    unfold outgoingReachSpeed
    positivity
  calc
    |T * v ^ 2 - 2 * b * v * L| ≤ |T * v ^ 2| + |2 * b * v * L| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (T * v ^ 2) (-(2 * b * v * L)))
    _ ≤ (r * K * E) * (ε / s) + (r * K * E) / (2 * Real.sqrt s) :=
      add_le_add htime (habsCross.trans hcross')
    _ = r * outgoingReachSpeed K ε s * E := by
      unfold outgoingReachSpeed
      simp only [div_eq_mul_inv, one_mul]
      ring
    _ ≤ r * outgoingReachSpeed K ε s * (w ^ 2 + A * v ^ 2 + Q) := by
      apply mul_le_mul_of_nonneg_left _ hspeed
      change A * v ^ 2 + Q ≤ w ^ 2 + A * v ^ 2 + Q
      linarith only [sq_nonneg w]

end NLW
