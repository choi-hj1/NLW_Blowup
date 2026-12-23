module

public import NLW.Angular.ForcedWave

import NLW.Angular.TransportDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Periodicity and decay of the forced Burgers wave -/

public section

namespace NLW

/-- Before crossing, shifting the target by an integer number of turns shifts the
inverse angle by the same amount. -/
theorem burg_inverse_add_int_mul_two_pi {t : ℝ} (ht : |t| < 1) (m : ℤ) (θ : ℝ) :
    burgInverse (t, θ + 2 * Real.pi * (m : ℝ)) =
      burgInverse (t, θ) + 2 * Real.pi * (m : ℝ) := by
  have hcos : Function.Periodic Real.cos (2 * Real.pi * (m : ℝ)) := by
    simpa only [mul_comm] using Real.cos_periodic.int_mul m
  have hangle :
      (burgInverse (t, θ) + 2 * Real.pi * (m : ℝ)) +
        t * Real.cos (burgInverse (t, θ) + 2 * Real.pi * (m : ℝ)) =
        θ + 2 * Real.pi * (m : ℝ) := by
    rw [hcos _, add_right_comm, burg_inverse_spec]
  rw [← hangle, burg_inverse_left ht]

/-- The forced integral along a characteristic inherits the source's angular period
when the period is an integer number of turns. -/
theorem periodic_forcedBurgCharacteristic {b n a₀ κ₀ κ : ℝ} {v y₀ : ℝ × ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {m : ℤ}
    (hF : ∀ s y, Function.Periodic (fun θ => F (s, y, θ)) (2 * Real.pi * (m : ℝ))) :
    Function.Periodic (fun θ => forcedBurgCharacteristic b n a₀ κ₀ v y₀ θ F κ)
      (2 * Real.pi * (m : ℝ)) := by
  let P : ℝ := 2 * Real.pi * (m : ℝ)
  have hcos : Function.Periodic Real.cos P := by
    simpa only [P, mul_comm] using Real.cos_periodic.int_mul m
  have hsin : Function.Periodic Real.sin P := by
    simpa only [P, mul_comm] using Real.sin_periodic.int_mul m
  intro θ
  change forcedBurgCharacteristic b n a₀ κ₀ v y₀ (θ + P) F κ =
    forcedBurgCharacteristic b n a₀ κ₀ v y₀ θ F κ
  have hJ (s : ℝ) : burgJacobian b n a₀ (θ + P) s = burgJacobian b n a₀ θ s := by
    unfold burgJacobian
    rw [hsin θ]
  have hsource (s : ℝ) :
      F (burgCharacteristic b n a₀ v y₀ (θ + P) s) =
        F (burgCharacteristic b n a₀ v y₀ θ s) := by
    unfold burgCharacteristic
    rw [hcos θ, add_right_comm θ P]
    exact hF s _ _
  simp only [forcedBurgCharacteristic, hJ, hsource]

/-- The Eulerian forced wave inherits the source's angular period at every
noncrossing spatial label. This includes every positive integer number of turns. -/
theorem periodic_forcedBurgWave {b n κ₀ κ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {m : ℤ}
    (hsmall : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1)
    (hF : ∀ s z, Function.Periodic (fun θ => F (s, z, θ)) (2 * Real.pi * (m : ℝ))) :
    Function.Periodic (fun θ => forcedBurgWave b n κ₀ v a F (κ, y, θ))
      (2 * Real.pi * (m : ℝ)) := by
  intro θ
  simp only [forcedBurgWave, burgCharacteristicLabel, burg_inverse_add_int_mul_two_pi hsmall]
  exact periodic_forcedBurgCharacteristic hF _

/-- The forced characteristic solution preserves a polynomial decay weight.
The constant depends only on the damping lower bound and the power. -/
theorem exists_nonneg_abs_forcedBurgCharacteristic_mul_pow_le {B : ℝ} (hB : 0 < B) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b n a₀ κ₀ κ M θ₀ : ℝ} {v y₀ : ℝ × ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ},
        0 ≤ κ₀ → κ₀ ≤ κ → B ≤ b → Continuous F →
        (∀ s ∈ Set.Icc κ₀ κ, |n * a₀ * burgIntegral b s| ≤ 1 / 4) →
        (∀ s ∈ Set.Icc κ₀ κ, |F (burgCharacteristic b n a₀ v y₀ θ₀ s)| * (1 + s) ^ j ≤ M) →
        |forcedBurgCharacteristic b n a₀ κ₀ v y₀ θ₀ F κ| * (1 + κ) ^ j ≤ C * M := by
  obtain ⟨D, hD, hdecay⟩ := exists_nonneg_abs_dampedIntegral_mul_pow_le hB j
  refine ⟨(5 / 3) * D, mul_nonneg (by norm_num) hD, ?_⟩
  intro b n a₀ κ₀ κ M θ₀ v y₀ F hκ₀ hκ hb hF hquarter hsource
  let J := burgJacobian b n a₀ θ₀
  let path := burgCharacteristic b n a₀ v y₀ θ₀
  let g := fun s => J s * F (path s)
  have hI := continuous_burgIntegral b
  have hJcont : Continuous J := by
    unfold J burgJacobian
    fun_prop
  have hpath : Continuous path := by
    unfold path burgCharacteristic
    fun_prop
  have hg : Continuous g := hJcont.mul (hF.comp hpath)
  have hκmem : κ ∈ Set.Icc κ₀ κ := ⟨hκ, le_rfl⟩
  have hκnonneg : 0 ≤ κ := hκ₀.trans hκ
  have hM : 0 ≤ M :=
    (mul_nonneg (abs_nonneg _) (by positivity)).trans (hsource κ hκmem)
  have hgsource (s : ℝ) (hs : s ∈ Set.Icc κ₀ κ) :
      |g s| * (1 + s) ^ j ≤ (5 / 4) * M := by
    obtain ⟨hlo, hhi⟩ := burgJacobian_bounds_of_quarter (hquarter s hs) θ₀
    have hJnonneg : 0 ≤ J s := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans hlo
    have hsnonneg : 0 ≤ s := hκ₀.trans hs.1
    change |J s * F (path s)| * (1 + s) ^ j ≤ _
    rw [abs_mul, abs_of_nonneg hJnonneg, mul_assoc]
    exact mul_le_mul hhi (hsource s hs) (by positivity) (by norm_num)
  have hJlo : 3 / 4 ≤ J κ := (burgJacobian_bounds_of_quarter (hquarter κ hκmem) θ₀).1
  have hJpos : 0 < J κ := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hJlo
  have hdamped := hdecay hκ₀ hκ hb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) hM) hg hgsource
  change |dampedIntegral b κ₀ g κ / J κ| * (1 + κ) ^ j ≤ _
  rw [abs_div, abs_of_pos hJpos, div_mul_eq_mul_div]
  calc
    _ ≤ (D * ((5 / 4) * M)) / J κ := div_le_div_of_nonneg_right hdamped hJpos.le
    _ ≤ (D * ((5 / 4) * M)) / (3 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hJlo
    _ = _ := by ring

/-- A continuous source with pointwise inverse polynomial decay gives the same
weighted bound at Eulerian points. The quarter-displacement condition is imposed
along the times of the characteristic ending at the evaluation point. -/
theorem exists_nonneg_abs_forcedBurgWave_mul_pow_le {B : ℝ} (hB : 0 < B) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b n κ₀ κ M θ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
        {F : ℝ × (ℝ × ℝ) × ℝ → ℝ},
        0 ≤ κ₀ → κ₀ ≤ κ → B ≤ b → Continuous F →
        (∀ s ∈ Set.Icc κ₀ κ, |n * a (y - (κ - 1) • v) * burgIntegral b s| ≤ 1 / 4) →
        (∀ s ∈ Set.Icc κ₀ κ, ∀ z φ, |F (s, z, φ)| ≤ M * ((1 + s) ^ j)⁻¹) →
        |forcedBurgWave b n κ₀ v a F (κ, y, θ)| * (1 + κ) ^ j ≤ C * M := by
  obtain ⟨C, hC, hdecay⟩ := exists_nonneg_abs_forcedBurgCharacteristic_mul_pow_le hB j
  refine ⟨C, hC, ?_⟩
  intro b n κ₀ κ M θ v y a F hκ₀ hκ hb hF hquarter hsource
  let z := burgCharacteristicLabel b n v a (κ, y, θ)
  change |forcedBurgCharacteristic b n (a z.1) κ₀ v z.1 z.2 F κ| * (1 + κ) ^ j ≤ C * M
  apply hdecay hκ₀ hκ hb hF hquarter
  intro s hs
  have hsnonneg : 0 ≤ s := hκ₀.trans hs.1
  have hpow : 0 < (1 + s) ^ j := by positivity
  change |F (s, _, _)| * (1 + s) ^ j ≤ M
  calc
    _ ≤ (M * ((1 + s) ^ j)⁻¹) * (1 + s) ^ j :=
      mul_le_mul_of_nonneg_right (hsource s hs _ _) hpow.le
    _ = M := by rw [mul_assoc, inv_mul_cancel₀ hpow.ne', mul_one]

end NLW
