module

public import NLW.Radial.PrincipalSmallActual
public import NLW.Radial.JoinedLinearOrderAverage

import all NLW.Radial.Asymptotic
import NLW.Scalar.SmoothRamp
import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pointwise bounds for the coefficients of the small operator

Proposition 5.7, step 4 of the proof, and (5.38). The hypotheses on the small operator bound its
coefficients in uniformly local norms of order `m`. For `m ≥ 6` this gives a pointwise bound for the
coefficients and their first derivatives. The cutoff of the outer interval has a bounded derivative.
Hence the products of the cutoff with the coefficients, and the derivatives of the principal ones
along `∂ₓ`, `∂_Ω` and the scaled rotations, are at most a constant times `(1 + |Ω₁| + |Ω₂|) η`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- A coefficient with five spare orders in the uniformly local norms is bounded at all points with
`|y| = 1`, if it is periodic in the angles. -/
theorem small_abs_le_of_local {S η : ℝ} {m : ℕ} {e : Smooth} (hS : 4 ≤ S) (hη : 0 ≤ η)
    (he : SmallLocalBound S m η e) {i : ℕ} {b : List (Fin 2 ⊕ Fin 3)} (hi : i + b.length + 5 ≤ m)
    (hper : derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b e) ∈
      smallPeriodic) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b e) :
      Outer → ℝ) z| ≤ 84360 * η := by
  set u := derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b e)
  let w : Outer := (z.1, joinedLinearTorusRep (joinedLinearTorusMk z.2.1), z.2.2)
  have hw : (u : Outer → ℝ) z = (u : Outer → ℝ) w :=
    smallPeriodic_eq_of_mk_eq hper z.1 z.2.2 (joinedLinearTorusMk_rep _).symm
  have hmem : w.2 ∈ smallCellSet :=
    ⟨joinedLinearTorusRep_mem _, mem_sphere_zero_iff_norm.2 hz⟩
  have h := he.enorm_sq_le hS hi hmem
  rw [hw]
  have h₁ : ENNReal.ofReal (|(u : Outer → ℝ) w| ^ 2) ≤ ENNReal.ofReal ((84360 * η) ^ 2) := by
    calc
      _ = ‖(u : Outer → ℝ) w‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
        norm_cast
      _ ≤ 7116521984 * ENNReal.ofReal η ^ (2 : ℝ) := h
      _ ≤ ENNReal.ofReal (84360 ^ 2) * ENNReal.ofReal η ^ (2 : ℝ) := by
        refine mul_le_mul_left ?_ _
        rw [show (7116521984 : ℝ≥0∞) = ENNReal.ofReal 7116521984 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = _ := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hη]
        norm_cast
  exact abs_le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h₁) (by positivity)
    |> le_trans (le_of_eq (abs_abs _).symm)

namespace JoinedParams

variable {q : JoinedParams}

theorem small_abs_innerCutoff_le (z : Outer) : |(q.innerCutoff : Outer → ℝ) z| ≤ 1 := by
  have h₁ := Real.smoothTransition.nonneg ((1 + q.ε * z.1 - 11 * q.K / 10) / (q.K / 5))
  have h₂ := Real.smoothTransition.le_one ((1 + q.ε * z.1 - 11 * q.K / 10) / (q.K / 5))
  change |1 - Real.smoothTransition ((1 + q.ε * z.1 - 11 * q.K / 10) / (q.K / 5))| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.2 h₂)]
  linarith

/-- The derivatives of the cutoff of the outer interval along the fields of the joined norms. -/
theorem small_abs_outerField_innerCutoff_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (k : SmallDirection) (z : Outer) :
    |(q.outerField k q.innerCutoff : Outer → ℝ) z| ≤ 5 * M := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hl (j : Fin 2 ⊕ Fin 3) : joinedSmoothLetter q.S j q.innerCutoff = 0 :=
    joinedSmoothLetter_radialFunction _ _ _ _
  rcases k with _ | _ | i
  · have h₁ := hasDerivAt_joinedLinearRadial q.innerCutoff z.1 z.2
    have hd : DifferentiableAt ℝ Real.smoothTransition
        ((1 + q.ε * z.1 - 11 * q.K / 10) / (q.K / 5)) :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
    have h₂ : HasDerivAt (fun x => (1 + q.ε * x - 11 * q.K / 10) / (q.K / 5))
        (q.ε / (q.K / 5)) z.1 := by
      have h := ((((hasDerivAt_id' z.1).const_mul q.ε).const_add 1).sub_const
        (11 * q.K / 10)).div_const (q.K / 5)
      rwa [mul_one] at h
    have h₇ := hd.hasDerivAt
    have h₆ := h₇.comp z.1 h₂
    have h₅ : HasDerivAt (fun s => (q.innerCutoff : Outer → ℝ) (s, z.2))
        (-(deriv Real.smoothTransition ((1 + q.ε * z.1 - 11 * q.K / 10) / (q.K / 5)) *
          (q.ε / (q.K / 5)))) z.1 := h₆.const_sub 1
    have h₃ := h₁.unique h₅
    change |(joinedSmoothRadial q.innerCutoff : Outer → ℝ) z| ≤ _
    rw [show z = (z.1, z.2) from rfl, h₃, abs_neg, abs_mul, mul_comm]
    have hK := q.K_pos
    have h₄ : |q.ε / (q.K / 5)| ≤ 5 := by
      rw [abs_of_nonneg (div_nonneg q.eps_pos.le (by positivity)), div_le_iff₀ (by positivity)]
      linarith [q.one_le_K, q.eps_lt_one]
    exact mul_le_mul h₄ (hM _) (abs_nonneg _) (by norm_num)
  · change |((q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) q.innerCutoff +
      q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) q.innerCutoff : Smooth) : Outer → ℝ) z| ≤ _
    rw [hl, hl, smul_zero, smul_zero, add_zero]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change |(joinedSmoothLetter q.S (Sum.inr i) q.innerCutoff : Outer → ℝ) z| ≤ _
    rw [hl]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity

/-- One derivative of a coefficient along the fields of the joined norms. -/
theorem small_abs_outerField_le {η : ℝ} {m : ℕ} {e : Smooth} (hS : 4 ≤ q.S) (hη : 0 ≤ η)
    (hm : 6 ≤ m) (he : SmallLocalBound q.S m η e) (hper : e ∈ smallPeriodic) (k : SmallDirection)
    {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(q.outerField k e : Outer → ℝ) z| ≤ (1 + |q.Ω.1| + |q.Ω.2|) * (84360 * η) := by
  have hA : 0 ≤ 84360 * η := by positivity
  have hl (j : Fin 2 ⊕ Fin 3) : |(joinedSmoothLetter q.S j e : Outer → ℝ) z| ≤ 84360 * η :=
    small_abs_le_of_local (i := 0) (b := [j]) hS hη he (by simpa using hm)
      (letter_mem_smallPeriodic q.S j hper) hz
  have hle : 84360 * η ≤ (1 + |q.Ω.1| + |q.Ω.2|) * (84360 * η) :=
    le_mul_of_one_le_left hA (by linarith [abs_nonneg q.Ω.1, abs_nonneg q.Ω.2])
  rcases k with _ | _ | i
  · exact (small_abs_le_of_local (i := 1) (b := []) hS hη he (by simpa using hm)
      (radial_mem_smallPeriodic hper) hz).trans hle
  · change |q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) e : Outer → ℝ) z +
      q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) e : Outer → ℝ) z| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul_of_nonneg_left (hl (Sum.inl 0)) (abs_nonneg q.Ω.1)
    have h₂ := mul_le_mul_of_nonneg_left (hl (Sum.inl 1)) (abs_nonneg q.Ω.2)
    linarith
  · exact (hl (Sum.inr i)).trans hle

/-- The constant in the pointwise bounds of the coefficients, for a bound `M` of the derivative of
the smooth transition. -/
@[expose] noncomputable def smallActualConstant (q : JoinedParams) (M : ℝ) : ℝ :=
  84360 * (1 + 5 * M) * (1 + |q.Ω.1| + |q.Ω.2|)

/-- Proposition 5.7, step 4 of the proof: the hypotheses on the small operator in the uniformly
local norms of order `m ≥ 6` give the pointwise bounds of the coefficients with the cutoff, and of
one derivative of the principal ones, by `C (1 + |Ω₁| + |Ω₂|) η`. The radius of the sphere of the
outer variables is at least four. -/
theorem _root_.NLW.JoinedSmallOperator.Small.smallOuterBound {E : JoinedSmallOperator} {m : ℕ}
    {η M : ℝ} (h : E.Small q m η) (hS : 4 ≤ q.S) (hη : 0 ≤ η) (hm : 6 ≤ m)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) :
    q.SmallOuterBound E (q.smallActualConstant M * η) := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hΩ : 1 ≤ 1 + |q.Ω.1| + |q.Ω.2| := by linarith [abs_nonneg q.Ω.1, abs_nonneg q.Ω.2]
  have hA : 0 ≤ 84360 * η := by positivity
  have hC : 84360 * η ≤ q.smallActualConstant M * η := by
    have h₁ : 1 ≤ (1 + 5 * M) * (1 + |q.Ω.1| + |q.Ω.2|) :=
      one_le_mul_of_one_le_of_one_le (by linarith) hΩ
    have h₂ := le_mul_of_one_le_left hA h₁
    refine h₂.trans_eq ?_
    rw [smallActualConstant]
    ring
  have hval {e : Smooth} (he : SmallLocalBound q.S m η e) (hper : e ∈ smallPeriodic) (z : Outer)
      (hz : ‖z.2.2‖ = 1) : |(q.innerCutoff * e : Outer → ℝ) z| ≤ q.smallActualConstant M * η := by
    refine le_trans ?_ hC
    have h₁ : |(e : Outer → ℝ) z| ≤ 84360 * η :=
      small_abs_le_of_local (i := 0) (b := []) hS hη he
        (le_trans (by norm_num) hm) hper hz
    change |(q.innerCutoff : Outer → ℝ) z * (e : Outer → ℝ) z| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (small_abs_innerCutoff_le z) h₁ (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  refine ⟨fun i j => hval (h.outer_bound.1 i j) (h.outer_periodic.1 i j), fun k i j z hz => ?_,
    fun i => hval (h.outer_bound.2.1 i) (h.outer_periodic.2.1 i),
    hval h.outer_bound.2.2 h.outer_periodic.2.2⟩
  let e := E.outer₂ i j
  have he := h.outer_bound.1 i j
  have hper := h.outer_periodic.1 i j
  have h₁ : |(e : Outer → ℝ) z| ≤ 84360 * η :=
    small_abs_le_of_local (i := 0) (b := []) hS hη he (le_trans (by norm_num) hm) hper hz
  have h₂ := small_abs_outerField_le hS hη hm he hper k hz
  have h₃ := small_abs_outerField_innerCutoff_le (q := q) hM k z
  have h₄ : (q.outerField k (q.innerCutoff * e) : Outer → ℝ) z =
      (q.innerCutoff : Outer → ℝ) z * (q.outerField k e : Outer → ℝ) z +
        (e : Outer → ℝ) z * (q.outerField k q.innerCutoff : Outer → ℝ) z := by
    rw [Derivation.leibniz]
    rfl
  change |(q.outerField k (q.innerCutoff * e) : Outer → ℝ) z| ≤ _
  rw [h₄]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₅ := mul_le_mul (small_abs_innerCutoff_le (q := q) z) h₂ (abs_nonneg _) zero_le_one
  have h₆ := mul_le_mul h₁ h₃ (abs_nonneg _) hA
  have h₇ : 84360 * η * (5 * M) ≤ (1 + |q.Ω.1| + |q.Ω.2|) * (84360 * η * (5 * M)) :=
    le_mul_of_one_le_left (by positivity) hΩ
  have h₈ : q.smallActualConstant M * η = (1 + |q.Ω.1| + |q.Ω.2|) * (84360 * η) +
      (1 + |q.Ω.1| + |q.Ω.2|) * (84360 * η * (5 * M)) := by
    rw [smallActualConstant]
    ring
  linarith

end JoinedParams

/-- For `ε ≤ 1/16` the radius of the sphere of the outer variables is at least four. -/
theorem JoinedLinearOrderRange.small_four_le_S {q : JoinedParams} (h : JoinedLinearOrderRange q)
    (hε : q.ε ≤ 1 / 16) : 4 ≤ q.S := by
  have h₁ : 16 ≤ 1 / q.ε := by
    rw [le_div_iff₀ q.eps_pos]
    linarith
  have h₂ := (abs_le.mp h.log_le).1
  have h₃ := q.alpha_lt
  have h₄ : 7 ≤ radialXi q.α q.L 1 := by
    change 7 ≤ Real.log (1 / (q.α * (q.ε ^ 2 * q.ℓ) * 1)) / 2
    rw [mul_one]
    linarith only [h₁, h₂, h₃]
  have h₅ := Real.add_one_le_exp (radialXi q.α q.L 1)
  linarith [h.exp_radialXi_le le_rfl]

end NLW
