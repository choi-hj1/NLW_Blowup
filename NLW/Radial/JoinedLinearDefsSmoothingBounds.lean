module

public import NLW.Radial.JoinedLinearDefsSmoothing
import Mathlib.Tactic.Linarith

/-! # The derivatives of the large coefficient vanish outside its radial support

Proposition 5.3, step 2 of the proof. Let the large coefficient `P₁` satisfy `JoinedParams.IsWave`,
which assumes the support of (5.7). Then every finite composition of affine derivatives of `P₁`, and
in particular the radial derivative `∂ₓ P₁`, vanishes for `κ < 1/2` and for `κ > K/2`. No estimate
of the perturbation is proved in this file.
-/

public section

namespace NLW

local notation "Outer" => ℝ × ((ℝ × ℝ) × Space)
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams} {m N : ℕ} {cW : ℝ} {w : JoinedWaveClass N} {P₁ : Smooth}

/-- A large coefficient of the wave class vanishes for `κ < 1/2` and for `κ > K/2`. -/
theorem IsWave.eq_zero (hP : q.IsWave m cW w P₁) (z : Outer)
    (hz : 1 + q.ε * z.1 < 1 / 2 ∨ 1 / 2 * q.K < 1 + q.ε * z.1) : (P₁ : Outer → ℝ) z = 0 :=
  hP.large.support z fun h => by
    have h₁ := (div_le_iff₀ q.eps_pos).1 h.1
    have h₂ : z.1 * q.ε ≤ q.K / 2 - 1 := (le_div_iff₀ q.eps_pos).1 h.2
    rcases hz with hz | hz <;> linarith

/-- Every finite composition of affine derivatives of a large coefficient of the wave class
vanishes for `κ < 1/2` and for `κ > K/2`. -/
theorem IsWave.affineDerivation_eq_zero (hP : q.IsWave m cW w P₁)
    (l : List (Outer × (Outer →L[ℝ] Outer))) (z : Outer)
    (hz : 1 + q.ε * z.1 < 1 / 2 ∨ 1 / 2 * q.K < 1 + q.ε * z.1) :
    ((l.foldr (fun v f => joinedAffineDerivation v.1 v.2 f) P₁ : Smooth) :
      Outer → ℝ) z = 0 := by
  have h : JoinedRadialSupport (Set.Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε))
      (l.foldr (fun v f => joinedAffineDerivation v.1 v.2 f) P₁) := by
    induction l with
    | nil => exact hP.large.support
    | cons v l ih => exact ih.affineDerivation isClosed_Icc v.1 v.2
  refine h z fun hmem => ?_
  have h₁ := (div_le_iff₀ q.eps_pos).1 hmem.1
  have h₂ : z.1 * q.ε ≤ q.K / 2 - 1 := (le_div_iff₀ q.eps_pos).1 hmem.2
  rcases hz with hz | hz <;> linarith

/-- The radial derivative `∂ₓ P₁` of a large coefficient of the wave class vanishes for
`κ < 1/2` and for `κ > K/2`. -/
theorem IsWave.radial_eq_zero (hP : q.IsWave m cW w P₁) (z : Outer)
    (hz : 1 + q.ε * z.1 < 1 / 2 ∨ 1 / 2 * q.K < 1 + q.ε * z.1) :
    (joinedSmoothRadial P₁ : Outer → ℝ) z = 0 :=
  hP.affineDerivation_eq_zero [((1, 0, 0), 0)] z hz

end JoinedParams

end NLW
