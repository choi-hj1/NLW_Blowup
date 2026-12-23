module

public import NLW.Radial.CutScale
public import NLW.Radial.OuterTrace

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Zero-order absorption on the outer annulus

The numerical estimates in the proof of Proposition 5.7 use the interval length, the derivative
energy from outer coercivity, and separate bounds on the perturbing pairings. The wave count is
chosen before the constants and remainders that can depend on it.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NLW

/-- The weighted primitive costs at most `4 K / ε` in the outer annulus norm.
The weight is independent of the radial coordinate. -/
theorem weighted_outer_poincare_norm_le {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {a b ε K : ℝ} {F U : Y → ℝ → ℝ} {w : Y → ℝ}
    (hab : a ≤ b) (hlength : b - a ≤ 4 * K / ε)
    (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (hFm : Measurable (fun p : Y × ℝ => F p.1 p.2))
    (hzero : ∀ y, F y a = 0) (hF : ∀ y, ContinuousOn (F y) (Icc a b))
    (hderiv : ∀ y x, x ∈ Ioo a b → HasDerivAt (F y) (U y x) x)
    (hU : ∀ y, IntervalIntegrable (U y) volume a b)
    (hU2 : ∀ y, IntervalIntegrable (fun x => U y x ^ 2) volume a b)
    (hint : Integrable (fun y => w y * (∫ x in a..b, U y x ^ 2)) μ) :
    Real.sqrt (∫ y, w y * (∫ x in a..b, F y x ^ 2) ∂μ) ≤
      (4 * K / ε) * Real.sqrt (∫ y, w y * (∫ x in a..b, U y x ^ 2) ∂μ) := by
  have hlength0 := sub_nonneg.mpr hab
  have hp := (weighted_interval_poincare_and_trace μ hab hw hw0 hFm hzero hF hderiv hU hU2 hint).1
  refine (Real.sqrt_le_sqrt hp).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlength0]
  exact mul_le_mul_of_nonneg_right hlength (Real.sqrt_nonneg _)

/-- The scalar budget after the primitive and mixed-product losses in the outer
energy. The two remainder coefficients are those of the radial test and wave test. -/
@[expose] noncomputable def outerZeroOrderBudget
    (ε lam K C Cwave rRadial rWave : ℝ) (m N : ℕ) : ℝ :=
  C * (6 * (lam * K) + 2 * Real.sqrt (lam * K) + 2 * ε) +
    Cwave * (m + 1) / Real.sqrt N + rRadial + rWave

private theorem outer_mixed_norm_le {lam K U V : ℝ} (hlam : 0 < lam) (hK : 0 < K) :
    lam * U * V ≤ Real.sqrt (lam * K) * (U ^ 2 + (lam / K) * V ^ 2) := by
  have hq := Real.sq_sqrt (div_nonneg hlam.le hK.le)
  have hprod : Real.sqrt (lam * K) * Real.sqrt (lam / K) = lam := by
    rw [← Real.sqrt_mul (mul_nonneg hlam.le hK.le)]
    have heq : lam * K * (lam / K) = lam ^ 2 := by
      field_simp [hK.ne']
    rw [heq, Real.sqrt_sq hlam.le]
  have hyoung : Real.sqrt (lam / K) * U * V ≤ U ^ 2 + (lam / K) * V ^ 2 := by
    have h := sq_nonneg (U - Real.sqrt (lam / K) * V)
    rw [sub_sq, mul_pow, hq] at h
    nlinarith only [h, sq_nonneg U, mul_nonneg (div_nonneg hlam.le hK.le) (sq_nonneg V)]
  calc
    lam * U * V = Real.sqrt (lam * K) * (Real.sqrt (lam / K) * U * V) := by
      calc
        _ = (Real.sqrt (lam * K) * Real.sqrt (lam / K)) * U * V := by rw [hprod]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hyoung (Real.sqrt_nonneg _)

/-- Apply the wave test to the averaged field. Contraction replaces its radial
derivative norm by that of the original field, and `j + 1/2 ≤ m + 1` makes
the wave coefficient uniform in the differentiation order. -/
theorem outer_zero_order_wave_error_le
    {ε Cwave rWave U Uavg wavePair w : ℝ} {j m N : ℕ}
    (hε : 0 ≤ ε) (hCwave : 0 ≤ Cwave) (hrWave : 0 ≤ rWave)
    (hUavg : 0 ≤ Uavg) (havg : Uavg ≤ U) (hj : j ≤ m)
    (hWave : |wavePair + w| ≤
      ε * (Cwave * |(j : ℝ) + 1 / 2| / Real.sqrt N + rWave) * Uavg ^ 2) :
    |wavePair + w| ≤ ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * U ^ 2 := by
  have hj' : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  have hσ : |(j : ℝ) + 1 / 2| ≤ (m : ℝ) + 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hj']
  have hcoef := add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσ hCwave)
      (Real.sqrt_nonneg (N : ℝ))) rWave
  exact hWave.trans (mul_le_mul (mul_le_mul_of_nonneg_left hcoef hε)
    (pow_le_pow_left₀ hUavg havg 2) (sq_nonneg _) (by positivity))

/-- Sum the real pairings of the proof of Proposition 5.7 after cancellation of the common signed
wave form `w`. Here `U, V, G, F` stand for the four nonnegative norms and the derivative of the
temporal multiplier has size `ε * lam / K`. The last two inputs cover the damping test and the
radial divergence and differentiated terms tested with the correction. The constant `C` may depend
on the fixed directions. -/
theorem outer_zero_order_error_le
    {ε lam K C Cwave rRadial rWave U V G F w : ℝ} {m N : ℕ}
    {radialPair wavePair etaPair massPair jPair dampingPair divergencePair : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hrRadial : 0 ≤ rRadial) (hrWave : 0 ≤ rWave)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hF : F ≤ (4 * K / ε) * U)
    (hRadial : |radialPair - w| ≤ ε * rRadial * U ^ 2)
    (hWave : |wavePair + w| ≤ ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * U ^ 2)
    (hEta : |etaPair| ≤ C * ε * lam * U ^ 2 + C * ε * (ε * lam / K) * U * V)
    (hMass : |massPair| ≤ C * ε ^ 2 * lam * U ^ 2)
    (hJ : |jPair| ≤ C * ε * lam * U * V + C * ε ^ 2 * lam * U * F)
    (hDamp : |dampingPair| ≤ C * ε ^ 2 * U ^ 2)
    (hDiv : |divergencePair| ≤ C * ε ^ 2 * U ^ 2) :
    radialPair + wavePair + etaPair + massPair + jPair + dampingPair + divergencePair ≤
      outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N *
        (ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * G ^ 2)) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let E := U ^ 2 + (lam / K) * V ^ 2 + lam * G ^ 2
  have hV2 : 0 ≤ (lam / K) * V ^ 2 := by positivity
  have hG2 : 0 ≤ lam * G ^ 2 := by positivity
  have hUE : U ^ 2 ≤ E := by dsimp only [E]; linarith only [hV2, hG2]
  have hlamK := le_mul_of_one_le_right hlam.le hK
  have hεK : ε ≤ K := hε₁.trans hK
  have hεlam : ε * lam ≤ lam * K := by
    rw [mul_comm lam K]
    exact mul_le_mul_of_nonneg_right hεK hlam.le
  have hcoef : ε * lam / K ≤ lam := (div_le_iff₀ hKpos).2 hεlam
  have hFcost : C * ε ^ 2 * lam * U * F ≤ (C * ε * (4 * (lam * K))) * E := calc
    _ ≤ C * ε ^ 2 * lam * U * ((4 * K / ε) * U) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    _ = (C * ε * (4 * (lam * K))) * U ^ 2 := by field_simp [hε.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hUE (by positivity)
  have hmix : lam * U * V ≤ Real.sqrt (lam * K) * E :=
    (outer_mixed_norm_le hlam hKpos).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG2) (Real.sqrt_nonneg _))
  have hmix' : (ε * lam / K) * U * V ≤ Real.sqrt (lam * K) * E :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hU) hV).trans hmix
  have hEta' : etaPair ≤ (C * ε * (lam * K)) * E + (C * ε) * (Real.sqrt (lam * K) * E) := by
    apply ((le_abs_self _).trans hEta).trans
    refine add_le_add ?_ ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hlamK (by positivity)) hUE
        (sq_nonneg U) (by positivity)
    · calc
        _ = (C * ε) * ((ε * lam / K) * U * V) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmix' (by positivity)
  have hMass' : massPair ≤ (C * ε * (lam * K)) * E := calc
    _ ≤ C * ε ^ 2 * lam * U ^ 2 := (le_abs_self _).trans hMass
    _ = C * ε * (ε * lam) * U ^ 2 := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left hεlam (by positivity))
      hUE (sq_nonneg U) (by positivity)
  have hJ' : jPair ≤ (C * ε) * (Real.sqrt (lam * K) * E) + (C * ε * (4 * (lam * K))) * E := by
    refine ((le_abs_self _).trans hJ).trans (add_le_add ?_ hFcost)
    calc
      _ = (C * ε) * (lam * U * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmix (by positivity)
  have hRest : radialPair + wavePair + dampingPair + divergencePair ≤
      (ε * rRadial) * E + (ε * (Cwave * (m + 1) / Real.sqrt N + rWave)) * E +
        (C * ε ^ 2) * E + (C * ε ^ 2) * E := by
    have hr := ((le_abs_self _).trans hRadial).trans
      (mul_le_mul_of_nonneg_left hUE (by positivity))
    have hw := ((le_abs_self _).trans hWave).trans
      (mul_le_mul_of_nonneg_left hUE (by positivity))
    have hd := ((le_abs_self _).trans hDamp).trans
      (mul_le_mul_of_nonneg_left hUE (by positivity))
    have hv := ((le_abs_self _).trans hDiv).trans
      (mul_le_mul_of_nonneg_left hUE (by positivity))
    linarith only [hr, hw, hd, hv]
  change _ ≤ outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N * (ε * E)
  unfold outerZeroOrderBudget
  calc
    _ = (radialPair + wavePair + dampingPair + divergencePair) + etaPair + massPair + jPair := by
      ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add hRest hEta') hMass') hJ'
    _ = _ := by ring

/-- A perturbing contribution within half the positive energy margin leaves
half the original margin and preserves the boundary term. This applies with
`δ = 1/8` to the coefficients `7/30, 1/5, 1/8` in outer coercivity. -/
theorem outer_pairing_add_error_le {base boundary err energy budget δ : ℝ}
    (henergy : 0 ≤ energy) (hbase : base ≤ boundary - δ * energy)
    (herr : err ≤ budget * energy) (hbudget : budget ≤ δ / 2) :
    base + err ≤ boundary - (δ / 2) * energy := by
  have h := herr.trans (mul_le_mul_of_nonneg_right hbudget henergy)
  linarith only [hbase, h]

/-- The specific derivative weights supplied by outer coercivity dominate the
common margin `1/8` used in the absorption estimate. -/
theorem outer_coercivity_common_margin {ε lam K U V G : ℝ}
    (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hK : 0 < K) :
    (1 / 8 : ℝ) * (ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * G ^ 2)) ≤
      ε * (7 / 30 * U ^ 2 + (lam / K / 5) * V ^ 2 + (lam / 8) * G ^ 2) := by
  rw [← mul_assoc, mul_comm (1 / 8 : ℝ) ε, mul_assoc]
  apply mul_le_mul_of_nonneg_left ?_ hε
  have h := mul_nonneg (div_nonneg hlam hK.le) (sq_nonneg V)
  nlinarith only [h, sq_nonneg U]

/-- Absorb the zero-order errors against the exact three coefficients of
outer coercivity. A budget of `1/16` retains at least half of each term and
keeps the original boundary contribution. -/
theorem outer_coercive_pairing_add_zero_order_error_le
    {ε lam K U V G base boundary err budget : ℝ}
    (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hK : 0 < K)
    (hbase : base ≤ boundary -
      ε * (7 / 30 * U ^ 2 + (lam / K / 5) * V ^ 2 + (lam / 8) * G ^ 2))
    (herr : err ≤ budget * (ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * G ^ 2)))
    (hbudget : budget ≤ 1 / 16) :
    base + err ≤ boundary -
      ε / 2 * (7 / 30 * U ^ 2 + (lam / K / 5) * V ^ 2 + (lam / 8) * G ^ 2) := by
  have h := herr.trans (mul_le_mul_of_nonneg_right hbudget (by positivity))
  have hmargin := outer_coercivity_common_margin (U := U) (V := V) (G := G) hε hlam hK
  linarith only [hbase, h, hmargin]

/-- The exact small powers after substituting the scales `λ = ε^(3/64)` and `K = ε^(-1/32)` (`ε₁`
and `κ₊` in the paper). -/
theorem outer_zero_order_budget_at_radialCut {ε C Cwave rRadial rWave : ℝ}
    (hε : 0 < ε) (m N : ℕ) :
    outerZeroOrderBudget ε (ε ^ (3 / 64 : ℝ)) (radialCut ε) C Cwave rRadial rWave m N =
      C * (6 * ε ^ (1 / 64 : ℝ) + 2 * ε ^ (1 / 128 : ℝ) + 2 * ε) +
        Cwave * (m + 1) / Real.sqrt N + rRadial + rWave := by
  have hprod : ε ^ (3 / 64 : ℝ) * radialCut ε = ε ^ (1 / 64 : ℝ) := by
    rw [radialCut, ← Real.rpow_add hε]
    norm_num
  have hsqrt : Real.sqrt (ε ^ (1 / 64 : ℝ)) = ε ^ (1 / 128 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
    norm_num
  rw [outerZeroOrderBudget, hprod, hsqrt]

private theorem tendsto_outer_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

/-- Choose the wave count using only `m`, the positive margin and the constant
uniform in the number of directions. For each such count, the perturbation
constants and the two vanishing coefficient remainders can depend on the
directions. The half-margin condition then holds for small positive `ε`. -/
theorem eventually_outer_zero_order_half_margin (m : ℕ) {Cwave δ : ℝ}
    (hδ : 0 < δ) :
    ∃ Nmin : ℕ, 1 ≤ Nmin ∧ (8 * Cwave * (m + 1) / δ) ^ 2 ≤ (Nmin : ℝ) ∧
      ∀ N : ℕ, Nmin ≤ N → ∀ (C : ℝ) (rRadial rWave : ℝ → ℝ),
        Tendsto rRadial (𝓝[>] (0 : ℝ)) (𝓝 0) →
        Tendsto rWave (𝓝[>] (0 : ℝ)) (𝓝 0) →
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          0 < ε ∧ ε ≤ 1 ∧ 1 ≤ radialCut ε ∧
          outerZeroOrderBudget ε (ε ^ (3 / 64 : ℝ)) (radialCut ε)
            C Cwave (rRadial ε) (rWave ε) m N ≤ δ / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((8 * Cwave * (m + 1) / δ) ^ 2)
  let Nmin := max 1 n
  have hmin : 1 ≤ Nmin := le_max_left _ _
  have hmin' : (8 * Cwave * (m + 1) / δ) ^ 2 ≤ (Nmin : ℝ) :=
    hn.trans (Nat.cast_le.mpr (le_max_right 1 n))
  refine ⟨Nmin, hmin, hmin', ?_⟩
  intro N hN C rRadial rWave hRadial hWave
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hmin.trans hN))
  have hsqrt : 8 * Cwave * (m + 1) / δ ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (hmin'.trans (Nat.cast_le.mpr hN))
  have hcount : Cwave * (m + 1) / Real.sqrt (N : ℝ) ≤ δ / 8 := by
    have h := (div_le_iff₀ hδ).mp hsqrt
    apply (div_le_iff₀ (Real.sqrt_pos.2 hNpos)).2
    linarith only [h]
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h64 := tendsto_outer_rpow_zero (by norm_num : (0 : ℝ) < 1 / 64)
  have h128 := tendsto_outer_rpow_zero (by norm_num : (0 : ℝ) < 1 / 128)
  have hsmall : Tendsto (fun ε : ℝ =>
      C * (6 * ε ^ (1 / 64 : ℝ) + 2 * ε ^ (1 / 128 : ℝ) + 2 * ε) + rRadial ε + rWave ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((((h64.const_mul 6).add (h128.const_mul 2)).add (hε.const_mul 2)).const_mul C).add
        hRadial).add hWave
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hε.eventually (Iio_mem_nhds zero_lt_one),
    hsmall.eventually (Iio_mem_nhds (show 0 < 3 * δ / 8 by positivity))] with ε hεpos hεone hsmallε
  refine ⟨hεpos, hεone.le, ?_, ?_⟩
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hεpos hεone.le (by norm_num)
  · rw [outer_zero_order_budget_at_radialCut hεpos]
    linarith only [hcount, hsmallε]

end NLW
