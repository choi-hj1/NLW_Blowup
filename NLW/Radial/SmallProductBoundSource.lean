module

public import NLW.Radial.SmallProductTransferWindow

import NLW.Radial.SmallProductBallAverage
import NLW.Radial.JoinedLinearDefsPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outer sources near the interface as sources on the ball

Proposition 5.8, step 2 of the proof (the two representations on the overlap). A source on the ball
which vanishes for `κ > κ(b)`, and whose outer representation on `[x_c, b]` is `u`, has a weighted
`L²` norm on the ball `κ ≥ K` at most `16 ε⁻³` times the weighted `L²` norm of `u` on `[x_c, b]`.
The change of representation of the sources commutes with the letters (given `SmallJoinedLetters`),
and the source on the ball of an outer source which vanishes for `x ≥ b` vanishes for `κ > κ(b)`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

variable {T : Type*} [Fintype T]

namespace SmallJoinedLetters

variable {q : JoinedParams} {t : T → ℝ × ℝ} {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}
  (hd : SmallJoinedLetters q t d)

include hd

theorem letter_sourceTransition (j : T ⊕ Fin 3) (f : Ball) :
    d.Y j (q.sourceTransition f) = q.sourceTransition (smallBallLetter t q.S j f) := by
  have h (k : Fin 2 ⊕ Fin 3) : joinedSmoothLetter q.S k (q.sourceTransition f) =
      q.sourceTransition (joinedBallLetter q.S k f) := joinedSmoothLetter_transition _ _ _ _ _ _ _
  rcases j with i | r
  · rw [hd.torus, h, h, ← map_smul q.sourceTransition, ← map_smul q.sourceTransition, ← map_add]
    exact congrArg _ (smallTorusField_eq q.S (t i) f).symm
  · rw [hd.rotation, h]
    rfl

theorem word_sourceTransition (b : List (T ⊕ Fin 3)) (f : Ball) :
    d.W b (q.sourceTransition f) =
      q.sourceTransition (derivationWord (smallBallLetter t q.S) b f) := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    change d.Y j (d.W b (q.sourceTransition f)) = _
    rw [ih, hd.letter_sourceTransition]
    rfl

end SmallJoinedLetters

omit [Fintype T] in
/-- The words of a function which vanishes near the origin of the ball vanish there. -/
theorem smallBallWord_eq_zero_inside (t : T → ℝ × ℝ) (S : ℝ) {r : ℝ} {F : Ball}
    (hF : ∀ y : Cell, ‖y.2‖ < r → (F : Cell → ℝ) y = 0) (b : List (T ⊕ Fin 3)) (y : Cell)
    (hy : ‖y.2‖ < r) : (derivationWord (smallBallLetter t S) b F : Cell → ℝ) y = 0 := by
  induction b generalizing y with
  | nil => exact hF y hy
  | cons j b ih =>
    have hopen : ∀ᶠ w : Cell in 𝓝 y, ‖w.2‖ < r :=
      (continuous_snd.norm.tendsto y).eventually (Iio_mem_nhds hy)
    have h : (derivationWord (smallBallLetter t S) b F : Cell → ℝ) =ᶠ[𝓝 y]
        ((0 : Ball) : Cell → ℝ) := hopen.mono fun w hw => ih w hw
    have h₁ (v : Cell) (L : Cell →L[ℝ] Cell) : (joinedAffineDerivation v L
        (derivationWord (smallBallLetter t S) b F) : Cell → ℝ) y = 0 := by
      rw [(affineDerivation_congr v L h).self_of_nhds, map_zero]
      rfl
    rcases j with i | i
    · exact h₁ _ _
    · exact h₁ _ _

namespace JoinedParams

variable {q : JoinedParams} {b : ℝ}

/-- The source on the ball of an outer source which vanishes for `x ≥ b`. -/
theorem sourceToBall_eq_zero (hb : b ∈ q.clampInterval) {g : Smooth}
    (hg : ∀ z : Outer, b ≤ z.1 → (g : Outer → ℝ) z = 0) {y : Cell} (hy : ‖y.2‖ < q.radius b) :
    (q.sourceToBall g : Cell → ℝ) y = 0 := by
  have h₁ : Real.arsinh ‖y.2‖ < q.xi b := by
    rw [← Real.arsinh_sinh (q.xi b)]
    exact Real.arsinh_lt_arsinh.2 hy
  have h₂ : q.kappa b < q.ballKappa y.2 := by
    have h₃ : radialKappa q.α q.L (q.xi b) = q.kappa b :=
      radialKappa_radialXi q.alpha_pos q.L_pos (q.kappa_pos b)
    rw [← h₃, ballKappa, radialKappa, radialKappa]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 (by linarith only [h₁]))
      (mul_pos q.alpha_pos q.L_pos)
  rw [sourceToBall_apply, hg _ ?_, mul_zero]
  change b ≤ (q.ballKappa y.2 - 1) / q.ε
  rw [kappa_eq_of_mem hb] at h₂
  rw [le_div_iff₀ q.eps_pos]
  linarith only [h₂, mul_comm b q.ε]

end JoinedParams

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). The weighted `L²`
norm on the ball `κ ≥ K` of a source `f` of period one, which vanishes for `κ > κ(b)` and whose
outer representation on `[x_c, b]` and the unit sphere is `u`, is at most `16 ε⁻³ V` if `V` bounds
the weighted `L²` norm of `u` on `[x_c, b]`. -/
theorem smallBallSq_source_le {m : ℕ} {q : JoinedParams} (hq : SmallTransferRange m q) {b : ℝ}
    (hb : q.right ≤ b) (hsub : Icc q.right b ⊆ q.clampInterval) (i : Option UnitSphere)
    {f : Ball} (hf : f ∈ smallBallPeriodic) {u : Smooth}
    (hu : ∀ z : Outer, z.1 ∈ Icc q.right b → ‖z.2.2‖ = 1 →
      (q.sourceTransition f : Outer → ℝ) z = (u : Outer → ℝ) z)
    (h₀ : ∀ y : Cell, ‖y.2‖ < q.radius b → (f : Cell → ℝ) y = 0) {V : ℝ} (hV : 0 ≤ V)
    (h : smallSeminorm q.S q.right b (q.continuous_outerWeight i) u ≤ V) :
    smallBallSq (q.ballWeight i) q.xiCut (fun Θ Y => ENNReal.ofReal ((f : Cell → ℝ) (Θ, Y) ^ 2)) ≤
      ENNReal.ofReal ((16 * q.ε⁻¹ ^ 3 * V) ^ 2) := by
  have ht₀ : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  let H : Cell → ℝ≥0∞ := fun y => ENNReal.ofReal ((f : Cell → ℝ) y ^ 2)
  have hH : Measurable H :=
    ((joinedSmoothAlgebra_contDiff f).continuous.pow 2).measurable.ennreal_ofReal
  have hper (k : Fin 2) (Θ : ℝ × ℝ) (Y : Space) : H (Θ + smallCoordinates k, Y) = H (Θ, Y) := by
    have h₁ := hf k (Θ, Y)
    rw [show ((Θ, Y) : Cell) + (smallCoordinates k, 0) = (Θ + smallCoordinates k, Y) from
      Prod.ext rfl (add_zero _)] at h₁
    exact congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) h₁
  have h₁ (r s : ℝ) (Y : Space) : H ((r + 1, s), Y) = H ((r, s), Y) := by
    have h := hper 0 (r, s) Y
    rwa [show ((r, s) : ℝ × ℝ) + smallCoordinates 0 = (r + 1, s) from
      Prod.ext rfl (add_zero _)] at h
  have h₂ (r s : ℝ) (Y : Space) : H ((r, s + 1), Y) = H ((r, s), Y) := by
    have h := hper 1 (r, s) Y
    rwa [show ((r, s) : ℝ × ℝ) + smallCoordinates 1 = (r, s + 1) from
      Prod.ext (add_zero _) rfl] at h
  have hae : ∀ᵐ z : Outer ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), z.2 ∈ smallCellSet :=
    Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S)
  have hpoint (z : Outer) (hz : z.1 ∈ Icc q.right b) (hy : ‖z.2.2‖ = 1) :
      H (q.outerPoint z) ≤ ENNReal.ofReal ((8 * q.ε⁻¹ ^ 3) ^ 2) *
        ‖(u : Outer → ℝ) z‖ₑ ^ (2 : ℝ) := by
    have hx := hsub hz
    have ha := (JoinedParams.amplitude_mem hq hx hz.1 (hsub (left_mem_Icc.2 hb))).1
    have hκ := (hq.good z.1 hx).kappa_bounds.2.trans (hq.good z.1 hx).two_K_le
    have hs : q.sourceFactor z.1 * (f : Cell → ℝ) (q.outerPoint z) = (u : Outer → ℝ) z := hu z hz hy
    have hκ₀ := q.kappa_pos z.1
    have hε := q.eps_pos
    -- the reciprocal of the factor is at most `8 ε⁻³`
    have hone : 1 ≤ 8 * q.ε⁻¹ ^ 3 * q.sourceFactor z.1 := by
      have h₃ : 1 / 2 * (q.ε ^ 2 / (4 * q.ε⁻¹)) ≤ q.sourceFactor z.1 :=
        mul_le_mul ha (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith only [hκ])) (by positivity) (q.amplitude_pos _).le
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ (by positivity))
      have := hε.ne'
      field_simp
      norm_num
    have habs : |(f : Cell → ℝ) (q.outerPoint z)| ≤ 8 * q.ε⁻¹ ^ 3 * |(u : Outer → ℝ) z| := by
      rw [← hs, abs_mul, abs_of_pos (q.sourceFactor_pos _), ← mul_assoc]
      exact le_mul_of_one_le_left (abs_nonneg _) hone
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hint := (smallSeminorm_le_iff (q.continuous_outerWeight i) hV u).1 h
  refine (smallBallSq_le_window hq hb hsub i hH h₁ h₂ fun Θ Y hY => ?_).trans ?_
  · change ENNReal.ofReal ((f : Cell → ℝ) (Θ, Y) ^ 2) = 0
    rw [h₀ (Θ, Y) hY, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  calc
    _ ≤ 4 * ∫⁻ z in Icc q.right b ×ˢ univ, ENNReal.ofReal ((8 * q.ε⁻¹ ^ 3) ^ 2) *
        (ENNReal.ofReal (q.outerWeight i z.2) * ‖(u : Outer → ℝ) z‖ₑ ^ (2 : ℝ))
          ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) := by
      refine mul_le_mul_right (lintegral_mono_ae ?_) _
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ),
        ae_restrict_of_ae hae] with z hz hz'
      refine (mul_le_mul_right (hpoint z hz.1 (mem_sphere_zero_iff_norm.1 hz'.2)) _).trans
        (le_of_eq ?_)
      exact mul_left_comm _ _ _
    _ ≤ 4 * (ENNReal.ofReal ((8 * q.ε⁻¹ ^ 3) ^ 2) * ENNReal.ofReal V ^ (2 : ℝ)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (mul_le_mul_right hint _) _
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hV zero_le_two, Real.rpow_two,
        ← ENNReal.ofReal_mul (sq_nonneg _), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end NLW
