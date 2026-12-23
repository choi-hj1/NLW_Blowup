module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorption after averaging squared variable-shift localization estimates over centers.
The center integrals can use the normalized windows from `NLW.Scalar.ShiftWindow`.
-/

public section

namespace NLW

open MeasureTheory

/-- A sufficiently large window and a shift variation of at most `1 / (T * (T + 1))`
make the combined loss at most half the coercivity. -/
theorem shift_absorption_error_le {c C D K T τ : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hT : 1 + 2 * (C + 4 * K * D) / c ≤ T)
    (hτ : 0 ≤ τ) (hτT : τ ≤ 1 / (T * (T + 1))) :
    C / T ^ 2 + K * D * (1 / T + (T + 1) * τ) ^ 2 ≤ c / 2 := by
  have hratio_nonneg : 0 ≤ 2 * (C + 4 * K * D) / c := by positivity
  have hT_one : 1 ≤ T := by linarith only [hT, hratio_nonneg]
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_one
  have hT_succ : 0 < T + 1 := by positivity
  have hvariation : (T + 1) * τ ≤ 1 / T := by
    apply (le_div_iff₀ hT_pos).2
    have h := (le_div_iff₀ (mul_pos hT_pos hT_succ)).1 hτT
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h
  have hsq : (1 / T + (T + 1) * τ) ^ 2 ≤ (2 / T) ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).2
    calc
      1 / T + (T + 1) * τ ≤ 1 / T + 1 / T := add_le_add (le_refl _) hvariation
      _ = 2 / T := by ring
  have hscale : 2 * (C + 4 * K * D) ≤ T * c :=
    (div_le_iff₀ hc).1 (by linarith only [hT])
  have hT_sq : T ≤ T ^ 2 := by
    simpa only [pow_two] using le_mul_of_one_le_right hT_pos.le hT_one
  calc
    C / T ^ 2 + K * D * (1 / T + (T + 1) * τ) ^ 2
        ≤ C / T ^ 2 + K * D * (2 / T) ^ 2 :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsq (mul_nonneg hK hD))
    _ = (C + 4 * K * D) / T ^ 2 := by rw [div_pow]; ring
    _ ≤ c / 2 := (div_le_iff₀ (pow_pos hT_pos 2)).2 <| calc
      C + 4 * K * D ≤ c / 2 * T := by linarith only [hscale]
      _ ≤ c / 2 * T ^ 2 := mul_le_mul_of_nonneg_left hT_sq (by positivity)

/-- Integrating a centerwise squared estimate and absorbing the two averaged losses
gives the global squared estimate at any scale satisfying the displayed bounds. -/
theorem le_of_shift_localized_estimate {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {c C D K T τ X F : ℝ} {Xloc Floc Eloc : S → ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hT : 1 + 2 * (C + 4 * K * D) / c ≤ T)
    (hτ : 0 ≤ τ) (hτT : τ ≤ 1 / (T * (T + 1))) (hX : 0 ≤ X)
    (hXm : AEStronglyMeasurable Xloc μ) (hX₀ : ∀ s, 0 ≤ Xloc s)
    (hFi : Integrable Floc μ) (hEi : Integrable Eloc μ)
    (hlocal : ∀ s, Xloc s ≤ K * (Floc s + Eloc s))
    (hlower : c * X - C / T ^ 2 * X ≤ (∫ s, Xloc s ∂μ) / T)
    (hforcing : (∫ s, Floc s ∂μ) / T = F)
    (herror : (∫ s, Eloc s ∂μ) / T ≤ D * (1 / T + (T + 1) * τ) ^ 2 * X) :
    X ≤ (2 * K / c) * F := by
  have hratio_nonneg : 0 ≤ 2 * (C + 4 * K * D) / c := by positivity
  have hT_pos : 0 < T := by linarith only [hT, hratio_nonneg]
  have hmajorant : Integrable (fun s => K * (Floc s + Eloc s)) μ :=
    (hFi.add hEi).const_mul K
  have hXi : Integrable Xloc μ :=
    hmajorant.mono_nonneg hXm (ae_of_all μ hX₀) (ae_of_all μ hlocal)
  have haverage := div_le_div_of_nonneg_right (integral_mono hXi hmajorant hlocal) hT_pos.le
  rw [integral_const_mul, integral_add hFi hEi, mul_div_assoc, add_div, hforcing] at haverage
  have hsmall := shift_absorption_error_le hc hC hD hK hT hτ hτT
  have hhalf : c / 2 * X ≤ K * F := calc
    c / 2 * X ≤ c * X - (C / T ^ 2 + K * D * (1 / T + (T + 1) * τ) ^ 2) * X := by
      linarith only [mul_le_mul_of_nonneg_right hsmall hX]
    _ ≤ K * F := by
      linarith only [hlower, haverage, mul_le_mul_of_nonneg_left herror hK]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).2 (by linarith only [hhalf])

/-- The window scale and a positive upper bound on shift variation can be chosen
using only the four constants, before any localized test data are supplied. -/
theorem exists_shift_absorption_scales {c C D K : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ {S : Type*} [MeasurableSpace S] {μ : Measure S}
        {τ X F : ℝ} {Xloc Floc Eloc : S → ℝ},
        0 ≤ τ → τ ≤ τ₀ → 0 ≤ X →
        AEStronglyMeasurable Xloc μ → (∀ s, 0 ≤ Xloc s) →
        Integrable Floc μ → Integrable Eloc μ →
        (∀ s, Xloc s ≤ K * (Floc s + Eloc s)) →
        (c * X - C / T ^ 2 * X ≤ (∫ s, Xloc s ∂μ) / T) →
        ((∫ s, Floc s ∂μ) / T = F) →
        ((∫ s, Eloc s ∂μ) / T ≤ D * (1 / T + (T + 1) * τ) ^ 2 * X) →
        X ≤ (2 * K / c) * F := by
  let T : ℝ := 1 + 2 * (C + 4 * K * D) / c
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  refine ⟨T, hT, 1 / (T * (T + 1)), by positivity, ?_⟩
  intro S _ μ τ X F Xloc Floc Eloc hτ hτT hX hXm hX₀ hFi hEi hlocal hlower hforcing herror
  exact le_of_shift_localized_estimate hc hC hD hK (le_refl T) hτ hτT hX hXm hX₀
    hFi hEi hlocal hlower hforcing herror

end NLW
