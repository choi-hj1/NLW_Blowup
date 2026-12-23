module

public import NLW.Oscillator.HillFundamental
public import NLW.Oscillator.PulseTheorem
public import NLW.Oscillator.ZeroTransfer

import NLW.Oscillator.LinearEvolution
import NLW.Oscillator.Symmetry
import NLW.Oscillator.Zero
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp

/-! # The closed oscillator pulse and its normalized translation mode -/

public section

open Set

namespace NLW

variable {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}

/-- Truncation at symmetric endpoints preserves evenness of the oscillator potential. -/
theorem even_truncatedScaledPotential (hP : Function.Even P) :
    Function.Even (truncatedScaledPotential p P η) := by
  intro T
  simp only [truncatedScaledPotential, abs_neg, neg_div, hP (T / η)]

variable (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
  (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
  (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
  (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))

include hp hp₁ hη hscale hP hv hP₀ hv₀ hleast in
/-- The zero extension agrees with the scaled linearized potential on the
entire closed pulse, since the untruncated potential vanishes at the endpoints. -/
theorem eqOn_truncatedScaledPotential_oscillatorZeroPotential :
    EqOn (truncatedScaledPotential p P η) (oscillatorZeroPotential p P η)
      (Icc (-(Real.pi * η / 2)) (Real.pi * η / 2)) := by
  intro T hT
  have hle := abs_le.mpr hT
  rcases hle.lt_or_eq with hlt | heq
  · exact truncatedScaledPotential_eq_of_abs_lt hlt
  · rw [truncatedScaledPotential_eq_zero heq.ge, oscillatorZeroPotential,
      oscillator_eq_zero_at_scaled_endpoint hp hp₁ hη hscale hP hv hP₀ hv₀ hleast heq,
      zero_pow (Nat.sub_ne_zero_of_lt hp₁), mul_zero, zero_div]

include hP hv hv₀ in
/-- The truncated potential of a centered power oscillator is even. -/
theorem even_truncatedScaledPotential_of_oscillator :
    Function.Even (truncatedScaledPotential p P η) :=
  even_truncatedScaledPotential (oscillator_even hP hv hv₀)

include hp hp₁ hη hscale hP hv hP₀ hv₀ hleast in
private theorem oscillator_quarter_velocity_data :
    P (Real.pi / 2) = 0 ∧ P (-(Real.pi / 2)) = 0 ∧
      v (-(Real.pi / 2)) = -v (Real.pi / 2) ∧ v (Real.pi / 2) < 0 := by
  have hfirst := oscillator_first_zero_at_pulseEnd hp₁.le hη hscale hP hv hP₀ hv₀
  have hangle : pulseEnd (pulseExponent p) / η = Real.pi / 2 := by
    rw [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    field_simp [hη.ne']
  rw [hangle] at hfirst
  obtain ⟨hright, hzero, hpos⟩ := hfirst
  obtain ⟨hleft, hvel⟩ := oscillator_zero_transfer_endpoints_of_centered hp hP hv hv₀ hzero
  have hanti := oscillator_velocity_strictAntiOn hv
    (fun t (ht : t ∈ Ioo 0 (Real.pi / 2)) => hpos t ⟨ht.1.le, ht.2⟩)
  have hneg := hanti (show (0 : ℝ) ∈ Icc 0 (Real.pi / 2) from ⟨le_rfl, hright.le⟩)
    (show Real.pi / 2 ∈ Icc 0 (Real.pi / 2) from ⟨hright.le, le_rfl⟩) hright
  exact ⟨hzero, hleft, hvel, hv₀ ▸ hneg⟩

include hp hp₁ hη hscale hP hv hP₀ hv₀ hleast in
/-- On the closed pulse, the zero-frequency Hill trajectory launched from (1, 0)
is the translation mode normalized by the magnitude of the quarter-period velocity. -/
theorem eqOn_hillSolution_zero_truncatedScaledPotential_translation :
    let L := Real.pi * η / 2
    let d := |v (Real.pi / 2)|
    EqOn
      (hillSolution 0 (continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast)
        (-L) (1, 0))
      (fun T => (v (T / η) / d, -(P (T / η) ^ p) / (η * d)))
      (Icc (-L) L) := by
  dsimp only
  let L := Real.pi * η / 2
  let d := |v (Real.pi / 2)|
  let W := truncatedScaledPotential p P η
  have hW : Continuous W :=
    continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  let Y := hillSolution 0 hW (-L) (1, 0)
  let Z := fun T : ℝ => (v (T / η) / d, -(P (T / η) ^ p) / (η * d))
  change EqOn Y Z (Icc (-L) L)
  have hL : 0 < L := div_pos (mul_pos Real.pi_pos hη) zero_lt_two
  obtain ⟨_, hPleft, hvel, hneg⟩ :=
    oscillator_quarter_velocity_data hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hd : d = -v (Real.pi / 2) := abs_of_neg hneg
  have hd₀ : d ≠ 0 := hd ▸ neg_ne_zero.mpr hneg.ne
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hright : L / η = Real.pi / 2 := by
    dsimp only [L]
    field_simp [hη.ne']
  have hleft : -L / η = -(Real.pi / 2) := by rw [neg_div, hright]
  have hZleft : Z (-L) = (1, 0) := by
    dsimp only [Z]
    rw [hleft, hvel, ← hd, div_self hd₀, hPleft, zero_pow hp₀, neg_zero, zero_div]
  have heq := eqOn_truncatedScaledPotential_oscillatorZeroPotential hp hp₁ hη hscale
    hP hv hP₀ hv₀ hleast
  refine eqOn_of_hasDerivWithinAt_affine_ode
    (L := fun T => hillGenerator 0 (W T)) (g := fun _ => 0)
    (continuous_hill_generator 0 hW).continuousOn
    (show -L ∈ Icc (-L) L from ⟨le_rfl, (neg_nonpos.mpr hL.le).trans hL.le⟩)
    ?_ ?_ ((hill_solution_initial hW (1, 0)).trans hZleft.symm)
  · intro T _
    simpa only [add_zero] using (hasDerivAt_hillSolution hW (1, 0) T
      (u := 0) (a := -L)).hasDerivWithinAt (s := Icc (-L) L)
  · intro T hT
    rw [add_zero, hill_generator_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    change HasDerivWithinAt Z ((Z T).2, -(W T * (Z T).1)) _ T
    have hw : W T = oscillatorZeroPotential p P η T := heq hT
    have hinner : HasDerivAt (fun t : ℝ => t / η) (1 / η) T :=
      (hasDerivAt_id' T).div_const η
    have hpos := ((hv (T / η)).comp T hinner).div_const d
    have hvel' := ((hasDerivAt_oscillator_translation_velocity (p := p)
      (hP (T / η))).comp T hinner).div_const (η * d)
    apply HasDerivAt.hasDerivWithinAt
    refine (hpos.prodMk hvel').congr_deriv ?_
    apply Prod.ext
    · change -(P (T / η) ^ p) * (1 / η) / d = -(P (T / η) ^ p) / (η * d)
      rw [mul_one_div, div_div]
    · change (-((p : ℝ) * P (T / η) ^ (p - 1) * v (T / η))) * (1 / η) / (η * d) =
        -(W T * (v (T / η) / d))
      rw [hw, oscillatorZeroPotential]
      field_simp [hη.ne', hd₀]

include hp hp₁ hη hscale hP hv hP₀ hv₀ hleast in
/-- The normalized zero-frequency trajectory has state (1, 0) at the left endpoint
and (-1, 0) at the right endpoint of the actual oscillator pulse. -/
theorem hillSolution_zero_truncatedScaledPotential_endpoints :
    let L := Real.pi * η / 2
    let Y := hillSolution 0
      (continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast) (-L) (1, 0)
    Y (-L) = (1, 0) ∧ Y L = (-1, 0) := by
  dsimp only
  let L := Real.pi * η / 2
  have hL : 0 < L := div_pos (mul_pos Real.pi_pos hη) zero_lt_two
  have hmem : L ∈ Icc (-L) L := ⟨(neg_nonpos.mpr hL.le).trans hL.le, le_rfl⟩
  have hright : L / η = Real.pi / 2 := by
    dsimp only [L]
    field_simp [hη.ne']
  obtain ⟨hzero, _, _, hneg⟩ :=
    oscillator_quarter_velocity_data hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  refine ⟨hill_solution_initial _ _, ?_⟩
  rw [eqOn_hillSolution_zero_truncatedScaledPotential_translation hp hp₁ hη hscale
    hP hv hP₀ hv₀ hleast hmem]
  dsimp only
  rw [hright, hzero, zero_pow (zero_lt_one.trans hp₁).ne',
    neg_zero, zero_div, abs_of_neg hneg, div_neg, div_self hneg.ne]

end NLW
