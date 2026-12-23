module

public import NLW.Acoustic.BaseFamilySeedCoreAssembly
public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.CutScale
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The budgets of the trial segment from polynomial bounds

Lemma 6.2: the numerator `ℋ` (`Ŵ` in the paper) is bounded below by a multiple of `1/K` and the
slope `w` (`t̂_τ` in the paper) is close to one along the trial segment, since `R^app ≍ 1/κ` and the
scaled derivatives of `G^app` have polynomial bounds. The number `α` is smaller than every power of
`ε`, so the angular, time and quadratic terms are negligible for any polynomial bound. The
correction `(ε/2) f` is negligible since `ε K → 0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- Lemma 6.2, with (2.5): the time and numerator budgets of the trial segment for all small `ε` and
every odd exponent in the rounding interval. The radial derivative of the approximation is at least
`c / max 1 κ`, and its first jet is bounded by the polynomial `T / ε ^ N`. -/
theorem eventually_seedCore_segment_budget {ℓ c T Bo : ℝ} (N : ℕ) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hT : 0 ≤ T) (hBo : 0 ≤ Bo) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      α * (T / ε ^ N + ε / 2 * Bo) ≤ 1 / 2 ∧ ∀ κ ∈ Ioo 0 (3 / 2 * radialCut ε),
        α * κ * (T / ε ^ N + ε / 2 * Bo) ^ 2 + 2 * (α * ScaledAcousticJet.angularCoeff α L κ *
          (T / ε ^ N + ε / 2 * Bo) ^ 2) < 2 * (c / max 1 κ - ε / 2 * Bo) := by
  let Z : ℝ := T + Bo
  have hZ : 0 ≤ Z := add_nonneg hT hBo
  have he : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ ↦ (ε * radialCut ε) * (ε * radialCut ε) * (9 / 4 * Z ^ 2) +
      ε * (ε * radialCut ε) * (48 * Z ^ 2) + (ε * radialCut ε) * (3 / 2 * Bo))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (((tendsto_mul_radialCut_zero.mul tendsto_mul_radialCut_zero).mul_const
      (9 / 4 * Z ^ 2)).add ((he.mul tendsto_mul_radialCut_zero).mul_const (48 * Z ^ 2))).add
        (tendsto_mul_radialCut_zero.mul_const (3 / 2 * Bo))
    simpa only [mul_zero, zero_mul, add_zero] using h
  have hZlim : Tendsto (fun ε : ℝ ↦ ε * Z) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const Z
  filter_upwards [self_mem_nhdsWithin, eventually_three_lt_radial_scale hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ (2 * N + 2),
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
    tendsto_radialCut_atTop.eventually_ge_atTop 1,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hZlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * c))]
    with ε hε hlarge hpow hε₁ hK₁ hLK hεZ hsum
  intro p hp hround α L
  have hε' : 0 < ε := hε
  have hε₁' : ε < 1 := hε₁
  have hK₁' : 1 ≤ radialCut ε := hK₁
  have hround' := hround
  unfold oddExponentParameter at hround'
  have hp5 : (5 : ℝ) < p := by linarith only [(abs_le.mp hround').1, hlarge]
  have hα : 0 < α := div_pos two_pos (by linarith only [hp5])
  have hL : 0 < L := mul_pos (pow_pos hε' 2) hℓ
  have hαp : α ≤ ε ^ (2 * N + 2) := (hpow p hp hround).trans
    (div_le_self (pow_nonneg hε'.le _) (by norm_num))
  have hα₁ : α ≤ 1 := hαp.trans (pow_le_one₀ hε'.le hε₁'.le)
  have hN : 0 < ε ^ N := pow_pos hε' N
  have hN₁ : ε ^ N ≤ 1 := pow_le_one₀ hε'.le hε₁'.le
  let D := T / ε ^ N + ε / 2 * Bo
  have hD : 0 ≤ D := by positivity
  have hDZ : D * ε ^ N ≤ Z := by
    have h1 : D * ε ^ N = T + ε / 2 * Bo * ε ^ N := by
      simp only [D, add_mul, div_mul_cancel₀ _ hN.ne']
    have h2 : ε / 2 * Bo * ε ^ N ≤ Bo := by
      calc
        ε / 2 * Bo * ε ^ N ≤ 1 * Bo * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_right (by linarith only [hε₁']) hBo) hN₁ hN.le (by positivity)
        _ = Bo := by ring
    rw [h1]
    exact add_le_add_right h2 T
  have hquad : α * D ^ 2 ≤ ε ^ 2 * Z ^ 2 := by
    calc
      α * D ^ 2 ≤ ε ^ (2 * N + 2) * D ^ 2 := mul_le_mul_of_nonneg_right hαp (sq_nonneg D)
      _ = ε ^ 2 * (D * ε ^ N) ^ 2 := by ring
      _ ≤ ε ^ 2 * Z ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hDZ 2) (sq_nonneg ε)
  constructor
  · have hle : α ≤ ε * ε ^ N := by
      refine hαp.trans ?_
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hε'.le hε₁'.le (by omega)
    calc
      α * D ≤ ε * ε ^ N * D := mul_le_mul_of_nonneg_right hle hD
      _ = ε * (D * ε ^ N) := by ring
      _ ≤ ε * Z := mul_le_mul_of_nonneg_left hDZ hε'.le
      _ ≤ 1 / 2 := le_of_lt hεZ
  · intro κ hκ
    change α * κ * D ^ 2 + 2 * (α * ScaledAcousticJet.angularCoeff α L κ * D ^ 2) < _
    let K := radialCut ε
    have hK : 0 < K := radialCut_pos hε'
    have hκK : κ < 3 / 2 * K := hκ.2
    -- The angular coefficient is bounded.
    have hαLκ : α * L * κ ≤ 3 / 4 := by
      have h1 : L * κ ≤ 3 / 2 * (L * K) := by
        calc
          L * κ ≤ L * (3 / 2 * K) := mul_le_mul_of_nonneg_left hκK.le hL.le
          _ = _ := by ring
      have h2 : L * K < 1 / 2 := hLK
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (mul_pos hL hκ.1).le hα₁).trans (by linarith only [h1, h2])
    have hαL : α * L ≤ 1 := by
      have h1 : L ≤ L * K := le_mul_of_one_le_right hL.le hK₁'
      have h2 : L * K < 1 / 2 := hLK
      exact (mul_le_of_le_one_left hL.le hα₁).trans (by linarith only [h1, h2])
    have hang : ScaledAcousticJet.angularCoeff α L κ ≤ 16 := by
      have hden : 1 / 4 ≤ 1 - α * L * κ := by linarith only [hαLκ]
      have hq : (1 - α * L) / (1 - α * L * κ) ≤ 4 := by
        rw [div_le_iff₀ (by linarith only [hden])]
        have := (mul_pos hα hL).le
        linarith only [this, hden]
      have hq₀ : 0 ≤ (1 - α * L) / (1 - α * L * κ) :=
        div_nonneg (sub_nonneg.mpr hαL) (by linarith only [hden])
      change ((1 - α * L) / (1 - α * L * κ)) ^ 2 ≤ 16
      calc
        _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ hq₀ hq 2
        _ = 16 := by norm_num
    have hquad₀ : 0 ≤ α * D ^ 2 := by positivity
    have h1 : α * κ * D ^ 2 ≤ 3 / 2 * K * (ε ^ 2 * Z ^ 2) := by
      calc
        α * κ * D ^ 2 = κ * (α * D ^ 2) := by ring
        _ ≤ 3 / 2 * K * (ε ^ 2 * Z ^ 2) := mul_le_mul hκK.le hquad hquad₀ (by positivity)
    have h2 : α * ScaledAcousticJet.angularCoeff α L κ * D ^ 2 ≤ 16 * (ε ^ 2 * Z ^ 2) := by
      calc
        _ = ScaledAcousticJet.angularCoeff α L κ * (α * D ^ 2) := by ring
        _ ≤ 16 * (ε ^ 2 * Z ^ 2) := mul_le_mul hang hquad hquad₀ (by norm_num)
    -- The lower bound of the radial derivative at the outer end.
    have h3 : c / (3 / 2 * K) ≤ c / max 1 κ :=
      div_le_div_of_nonneg_left hc.le (by positivity)
        (max_le (by linarith only [hK₁']) hκK.le)
    have h4 : 3 / 2 * K * (ε ^ 2 * Z ^ 2) + 2 * (16 * (ε ^ 2 * Z ^ 2)) + ε * Bo <
        2 * (c / (3 / 2 * K)) := by
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
      refine lt_of_eq_of_lt ?_ hsum
      ring
    linarith only [h1, h2, h3, h4]

end NLW
