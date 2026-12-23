module

public import NLW.Angular.InverseEquation
import NLW.Angular.HeatIntegrals
import NLW.Angular.InverseInterchange

/-! # Uniform pointwise bounds for the spherical heat inverse -/

public section

open scoped ContDiff

namespace NLW

/-- Forcing with time decay at a scale `0 < c ≤ b` gives decay of the heat inverse
on scale `b`, with a prefactor proportional to `c`. The constant depends only on `j`. -/
theorem exists_abs_angularHeatInverse_le_of_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {A r b c a x M : ℝ} (y : UnitSphere),
      0 < r → 1 ≤ b → 0 < c → c ≤ b → 0 ≤ a → a ≤ x →
      Continuous (Function.uncurry f) → (∀ t, ContDiff ℝ ∞ (f t)) →
      0 ≤ A → HasHeatSourceDecay A a b f →
      (∀ t ≥ a, ∀ z : UnitSphere, |f t (z : Space)| ≤ M * ((1 + t / c) ^ (j + 2))⁻¹) →
      |angularHeatInverse r b a f x y| ≤ C * M * c * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_heat_source_integrals_le_of_time_decay j
  refine ⟨C, hC, ?_⟩
  intro f A r b c a x M y hr hb hc hcb ha hax hcont hf hA hdec hsize
  obtain ⟨hforward, hbackward, hinverse⟩ := angularHeatInverse_eq_integrals (r := r)
    hcont hf hA ha hb hax (fun t ht z => (hdec t ht z).1) (fun t ht z => (hdec t ht z).2) y
  rw [hinverse]
  exact hbound y hr hb hc hcb ha hax (fun t _ => (hf t).continuous) hsize hforward hbackward

/-- Unit-scale forcing yields a uniform inverse bound with prefactor `M`. -/
theorem exists_abs_angularHeatInverse_le_of_unit_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {A r b a x M : ℝ} (y : UnitSphere),
      0 < r → 1 ≤ b → 0 ≤ a → a ≤ x →
      Continuous (Function.uncurry f) → (∀ t, ContDiff ℝ ∞ (f t)) →
      0 ≤ A → HasHeatSourceDecay A a b f →
      (∀ t ≥ a, ∀ z : UnitSphere, |f t (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
      |angularHeatInverse r b a f x y| ≤ C * M * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_angularHeatInverse_le_of_time_decay j
  refine ⟨C, hC, ?_⟩
  intro f A r b a x M y hr hb ha hax hcont hf hA hdec hsize
  simpa only [mul_one] using
    hbound y hr hb zero_lt_one hb ha hax hcont hf hA hdec (by simpa only [div_one] using hsize)

/-- Forcing at the observation scale `b` yields a uniform inverse bound with
prefactor `M * b`. -/
theorem exists_abs_angularHeatInverse_le_of_scaled_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {A r b a x M : ℝ} (y : UnitSphere),
      0 < r → 1 ≤ b → 0 ≤ a → a ≤ x →
      Continuous (Function.uncurry f) → (∀ t, ContDiff ℝ ∞ (f t)) →
      0 ≤ A → HasHeatSourceDecay A a b f →
      (∀ t ≥ a, ∀ z : UnitSphere, |f t (z : Space)| ≤ M * ((1 + t / b) ^ (j + 2))⁻¹) →
      |angularHeatInverse r b a f x y| ≤ C * M * b * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_angularHeatInverse_le_of_time_decay j
  exact ⟨C, hC, fun y hr hb => hbound y hr hb (zero_lt_one.trans_le hb) le_rfl⟩

end NLW
