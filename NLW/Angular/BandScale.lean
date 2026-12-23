module

public import NLW.Angular.FiniteBand
public import NLW.Angular.SpectralBand
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic scale changes for zonal heat shells -/

public section

namespace NLW

/-- A finite zonal band with heat damping at the original spectral scale. -/
@[expose] noncomputable def heatShell (L : ℕ) (h t : ℝ) (j : ℕ)
    (f : UnitSphere → ℝ) (y : UnitSphere) : ℝ :=
  zonalApply (L * 2 ^ (j + 1))
    (fun l => Real.exp (-t * zonalEigen h l) *
      spectralBand (zonalEigen (h / (2 : ℝ) ^ (j + 1)) l)) f y

/-- The heat shell at time zero is the shell of the fixed spectral cutoff. -/
@[simp] theorem heatShell_zero (L : ℕ) (h : ℝ) (j : ℕ) (f : UnitSphere → ℝ)
    (y : UnitSphere) : heatShell L h 0 j f y = zonalShell L h spectralCutoff j f y := by
  simp only [heatShell, zonalShell, neg_zero, zero_mul, Real.exp_zero, one_mul, spectralBand]

/-- Dividing the spectral scale by `2 ^ n` divides its eigenvalues by `4 ^ n`. -/
theorem zonalEigen_eq_four_pow_mul (h : ℝ) (n l : ℕ) :
    zonalEigen h l = (4 : ℝ) ^ n * zonalEigen (h / (2 : ℝ) ^ n) l := by
  have hpow : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm n, pow_mul]
    norm_num
  rw [hpow, zonalEigen, zonalEigen, div_pow]
  field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]

/-- The heat shell samples the heat-weighted band at the finer scale with time
multiplied by `4 ^ (j + 1)`. -/
theorem heatShell_eq_zonalApply (L : ℕ) (h t : ℝ) (j : ℕ) (f : UnitSphere → ℝ)
    (y : UnitSphere) :
    heatShell L h t j f y = zonalApply (L * 2 ^ (j + 1))
      (fun l =>
        let x := zonalEigen (h / (2 : ℝ) ^ (j + 1)) l
        Real.exp (-((4 : ℝ) ^ (j + 1) * t) * x) * spectralBand x) f y := by
  unfold heatShell
  congr 1
  funext l
  dsimp only
  rw [zonalEigen_eq_four_pow_mul h (j + 1) l]
  congr 2
  ring

/-- Dyadic rescaling preserves the product of the degree cutoff and spectral scale. -/
theorem dyadic_degree_scale_product (L : ℕ) (h : ℝ) (n : ℕ) :
    ((L * 2 ^ n : ℕ) : ℝ) * (h / (2 : ℝ) ^ n) = (L : ℝ) * h := by
  push_cast
  field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]

/-- The scale and degree hypotheses of `compact_zonal_symbol_bounds` hold at each
finer dyadic level whenever they hold at the original level. -/
theorem dyadic_scale_conditions {L : ℕ} {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2)
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3) (n : ℕ) :
    0 < h / (2 : ℝ) ^ n ∧ h / (2 : ℝ) ^ n ≤ 1 / 2 ∧
      2 ≤ ((L * 2 ^ n : ℕ) : ℝ) * (h / (2 : ℝ) ^ n) ∧
      ((L * 2 ^ n : ℕ) : ℝ) * (h / (2 : ℝ) ^ n) ≤ 3 := by
  rw [dyadic_degree_scale_product]
  exact ⟨div_pos hh (by positivity),
    (div_le_self hh.le (one_le_pow₀ (by norm_num))).trans hh₂, hLlo, hLhi⟩

end NLW
