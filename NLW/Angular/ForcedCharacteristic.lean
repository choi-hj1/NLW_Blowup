module

public import NLW.Angular.BurgersJacobian
public import NLW.Angular.DampedTransport

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The forced linearized Burgers equation along characteristics -/

public section

open Set

namespace NLW

/-- The forced solution with zero data at `κ₀`, obtained by integrating the
Jacobian-weighted source and dividing by the angular Jacobian. -/
@[expose] noncomputable def forcedBurgCharacteristic (b n a₀ κ₀ : ℝ) (v y₀ : ℝ × ℝ) (θ₀ : ℝ)
    (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) (κ : ℝ) : ℝ :=
  dampedIntegral b κ₀ (fun s =>
    burgJacobian b n a₀ θ₀ s * F (burgCharacteristic b n a₀ v y₀ θ₀ s)) κ /
      burgJacobian b n a₀ θ₀ κ

@[simp]
theorem forcedBurgCharacteristic_self (b n a₀ κ₀ : ℝ) (v y₀ : ℝ × ℝ) (θ₀ : ℝ)
    (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) :
    forcedBurgCharacteristic b n a₀ κ₀ v y₀ θ₀ F κ₀ = 0 := by
  simp only [forcedBurgCharacteristic, dampedIntegral_self, zero_div]

private theorem continuous_burgCharacteristic (b n a₀ : ℝ) (v y₀ : ℝ × ℝ) (θ₀ : ℝ) :
    Continuous (burgCharacteristic b n a₀ v y₀ θ₀) := by
  have hI := continuous_burgIntegral b
  unfold burgCharacteristic
  fun_prop

private theorem continuous_burgJacobian (b n a₀ θ₀ : ℝ) :
    Continuous (burgJacobian b n a₀ θ₀) := by
  have hI := continuous_burgIntegral b
  unfold burgJacobian
  fun_prop

/-- Before crossing, the integrating factor solves the linearized forced
Burgers equation along the characteristic. -/
theorem hasDerivAt_forcedBurgCharacteristic {b n κ₀ κ : ℝ} {v y₀ : ℝ × ℝ}
    {a : (ℝ × ℝ) → ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hb : 0 < b) (h : |n * a y₀ * burgIntegral b κ| < 1) (hF : Continuous F) (θ₀ : ℝ) :
    let p := burgCharacteristic b n (a y₀) v y₀ θ₀ κ
    let qθ := deriv (fun z => burgWave b n v a (p.1, p.2.1, z)) p.2.2
    let u := forcedBurgCharacteristic b n (a y₀) κ₀ v y₀ θ₀ F
    HasDerivAt u (F p - (b + n * b ^ 2 * κ ^ 2 * qθ) * u κ) κ := by
  intro p qθ u
  let J := burgJacobian b n (a y₀) θ₀
  let g := fun s => J s * F (burgCharacteristic b n (a y₀) v y₀ θ₀ s)
  let U := dampedIntegral b κ₀ g
  have hg : Continuous g := (continuous_burgJacobian b n (a y₀) θ₀).mul
    (hF.comp (continuous_burgCharacteristic b n (a y₀) v y₀ θ₀))
  have hJ : HasDerivAt J (n * b ^ 2 * κ ^ 2 * qθ * J κ) κ :=
    hasDerivAt_burgJacobian (v := v) hb h θ₀
  have hJ₀ : J κ ≠ 0 := (burgJacobian_pos h θ₀).ne'
  have hU : HasDerivAt U (g κ - b * U κ) κ := hasDerivAt_dampedIntegral b κ₀ hg κ
  refine (hU.fun_div hJ hJ₀).congr_deriv ?_
  change ((J κ * F p - b * U κ) * J κ - U κ * (n * b ^ 2 * κ ^ 2 * qθ * J κ)) / (J κ) ^ 2 =
    F p - (b + n * b ^ 2 * κ ^ 2 * qθ) * (U κ / J κ)
  field_simp [hJ₀]
  ring

/-- Characteristic displacement of magnitude at most one quarter keeps the
angular Jacobian between three quarters and five quarters. -/
theorem burgJacobian_bounds_of_quarter {b n a₀ κ : ℝ}
    (h : |n * a₀ * burgIntegral b κ| ≤ 1 / 4) (θ₀ : ℝ) :
    3 / 4 ≤ burgJacobian b n a₀ θ₀ κ ∧ burgJacobian b n a₀ θ₀ κ ≤ 5 / 4 := by
  have hs : |n * a₀ * burgIntegral b κ * Real.sin θ₀| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  unfold burgJacobian
  constructor <;> linarith

/-- The forced solution is bounded uniformly over the length of the
characteristic segment when the displacement has magnitude at most one quarter. -/
theorem abs_forcedBurgCharacteristic_le {b n a₀ κ₀ κ M : ℝ} {v y₀ : ℝ × ℝ} {θ₀ : ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hb : 0 < b) (hκ : κ₀ ≤ κ)
    (hquarter : ∀ s ∈ Icc κ₀ κ, |n * a₀ * burgIntegral b s| ≤ 1 / 4)
    (hF : ∀ s ∈ Icc κ₀ κ, |F (burgCharacteristic b n a₀ v y₀ θ₀ s)| ≤ M) :
    |forcedBurgCharacteristic b n a₀ κ₀ v y₀ θ₀ F κ| ≤ (5 / 3) * (M / b) := by
  let J := burgJacobian b n a₀ θ₀
  let g := fun s => J s * F (burgCharacteristic b n a₀ v y₀ θ₀ s)
  have hg (s : ℝ) (hs : s ∈ Icc κ₀ κ) : |g s| ≤ (5 / 4) * M := by
    obtain ⟨hJlo, hJhi⟩ := burgJacobian_bounds_of_quarter (hquarter s hs) θ₀
    dsimp only [g]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ J s from (by norm_num : (0 : ℝ) ≤ 3 / 4).trans hJlo)]
    exact mul_le_mul hJhi (hF s hs) (abs_nonneg _) (by norm_num)
  have hdamped := abs_dampedIntegral_le hb hκ hg
  have hJ := (burgJacobian_bounds_of_quarter (hquarter κ ⟨hκ, le_rfl⟩) θ₀).1
  have hJpos : 0 < J κ := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hJ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF κ ⟨hκ, le_rfl⟩)
  change |dampedIntegral b κ₀ g κ / J κ| ≤ _
  rw [abs_div, abs_of_pos hJpos]
  calc
    _ ≤ ((5 / 4) * M / b) / J κ := div_le_div_of_nonneg_right hdamped hJpos.le
    _ ≤ ((5 / 4) * M / b) / (3 / 4) :=
      div_le_div_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num) hM) hb.le) (by norm_num) hJ
    _ = _ := by ring

end NLW
