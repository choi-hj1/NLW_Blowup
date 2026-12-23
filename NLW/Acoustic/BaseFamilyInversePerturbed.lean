module

public import NLW.Acoustic.SeedUniformCompactInverse

import all NLW.Acoustic.SeedUniformCompactInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The perturbed inverse of the joined seed for any compatible pairing

Section 5.6. The base inverse with polynomial loss absorbs a compact correction of norm at most `ε ^
(m + 1)`, and the perturbed equation then has a unique bounded solution operator. The source pairing
is arbitrary, so the value test of the actual shoots applies.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

section Absorption

variable {R a b S₀ ε α : ℝ} {Ω : ℝ × ℝ} (hR : 0 < R) (hab : a < b)
variable (v : ℝ → ℝ) (c : OuterCoefficients)
variable (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
variable (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
variable (hq : ContinuousOn c.q (Icc a b))

local notation "Src" => JoinedL2Source R a b S₀ 1 1
local notation "U" => (joinedCompatibleSpace ε Ω S₀ hR hab)
local notation "Base" =>
  (joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S₀) hR hab α v c hv hden hP hb hq)

/-- Section 5.6. Let `G` be the inverse of the base equation with loss `ε ^ m` and let `K` be a
compact correction of norm at most `ε ^ (m + 1)`. For `ε < 1 / (2 * (M + 1))` the perturbed equation
has a solution operator with norm at most `2 * M / ε ^ m`, and it gives the only weak solution. -/
theorem exists_baseFamilyPerturbedInverse_of_norm_le
    (hpos : 0 < ε) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) (hε : ε < 1 / (2 * (M + 1)))
    (rhs : Src →L[ℝ] U →L[ℝ] ℝ) (G : Src →L[ℝ] U) (hG : ε ^ m * ‖G‖ ≤ M)
    (hweak : ∀ f, Base (G f) = rhs f) (huniq : ∀ f u, Base u = rhs f → G f = u)
    (K : U →L[ℝ] Src) (hcompact : IsCompactOperator K) (hK : ‖K‖ ≤ ε ^ (m + 1)) :
    ∃ H : Src →L[ℝ] U, ‖H‖ ≤ 2 * (M / ε ^ m) ∧
      (∀ f, (Base + rhs.comp K) (H f) = rhs f) ∧
      (∀ f u, (Base + rhs.comp K) u = rhs f → H f = u) := by
  have hpow : 0 < ε ^ m := pow_pos hpos _
  have hhalf : (M / ε ^ m) * ‖K‖ ≤ 1 / 2 := by
    have hcut := (lt_div_iff₀ (show (0 : ℝ) < 2 * (M + 1) by linarith only [hM])).1 hε
    calc
      _ ≤ (M / ε ^ m) * ε ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hK (div_nonneg hM hpow.le)
      _ = M * ε := by
        rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ hpow.ne']
      _ ≤ 1 / 2 := by nlinarith only [hcut, hpos]
  have hGnorm : ‖G‖ ≤ M / ε ^ m :=
    (le_div_iff₀ hpow).2 (by simpa only [mul_comm] using hG)
  have hbase (f : Src) : ‖G f‖ ≤ (M / ε ^ m) * ‖f‖ :=
    (G.le_opNorm f).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg f))
  have hbasicB (f : Src) (u : U) (hu : (Base + rhs.comp K) u = rhs f) :
      ‖u‖ ≤ (2 * (M / ε ^ m)) * ‖f‖ :=
    seedUniformCompactInverse_absorb Base rhs G K
      (div_nonneg hM hpow.le) hbase huniq hhalf f u hu
  exact exists_joinedCompatibleCompactInverse_of_basicB hR hab α v c hv hden hP hb hq
    rhs (LinearMap.id : Src →ₗ[ℝ] Src) G.toLinearMap
    (Function.surjective_id : Function.Surjective (LinearMap.id : Src →ₗ[ℝ] Src)).denseRange
    hbase hweak K hcompact
    (mul_nonneg (by norm_num) (div_nonneg hM hpow.le)) hbasicB

end Absorption

end NLW
