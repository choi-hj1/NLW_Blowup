module

public import NLW.Radial.JoinedLinearBasicRadial
public import NLW.Radial.JoinedLinearBasicTest

import NLW.Radial.PrincipalSmallExp
import NLW.Radial.PrincipalSmallLocal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The additional test of the outer interval and the large term

Lemma 5.5, (5.41) and (5.36). The properties of the operator `S₀` of Lemma 5.5 (`𝒬` in the paper)
which are used at order zero are collected in a structure: its size, its commutators with the flows
of the outer interval, its commutators with smooth coefficients after one derivative `∂ₓ`, and its
support away from the radial ends. The averaged test is `S_τ = Π_τ S₀ Π_τ`. The averaged large term,
paired with `S_τ u`, is of the size of the large coefficient times the size of `S₀`, without a
derivative of `u`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

/-- The derivatives of order at most `20` of a periodic coefficient along `∂ₓ`, the torus and the
scaled rotations are at most `b`. -/
@[expose] def BasicTame (c : Smooth) (b : ℝ) : Prop :=
  c ∈ smallPeriodic ∧ ∀ (a : List (Fin 2 ⊕ Fin 3)) (n : ℕ), a.length + n ≤ 20 → ∀ z : Outer,
    ‖z.2.2‖ = 1 → |(derivationPower joinedSmoothRadial n
      (derivationWord (joinedSmoothLetter q.S) a c) : Outer → ℝ) z| ≤ b

/-- Lemma 5.5, the properties of the operator `S₀` (`𝒬` in the lemma) other than the form bound:
`S₀` is symmetric of size `s`, its commutators with the flows of `∂ₓ`, `∂_Ω`, the torus and the
rotations divided by `J / ε` are at most `s |t|`, the operator `[S₀, c] ∂ₓ` is at most `s` times the
bound of the derivatives of a smooth coefficient `c`, and `S₀` vanishes on functions which vanish
for `1/4 ≤ κ ≤ 3 K / 4`. The number `s` may depend on the number of directions. -/
structure BasicWaveOperator (s : ℝ)
    (S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)) : Prop where
  test : SmallTestOperator (joinedBasicGeometry q.S q.Ω).frame
    (fun j => (smallUnitFlow q.S j).lpFlow) S₀ s
  gain : ∀ ⦃c : Smooth⦄ ⦃C b : ℝ⦄ (hc : SmallBounded (smallLineFun c) C), q.BasicTame c b →
    SmallGain (flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0) S₀
      (smallMul (smallLineMeasure q.S) hc) (s * b)
  off : ∀ ⦃g : Smooth⦄ (hg : SmallInside g),
    (∀ z : Outer, z.1 ∈ Icc (-(3 / 4) / q.ε) ((3 / 4 * q.K - 1) / q.ε) → (g : Outer → ℝ) z = 0) →
      S₀ (q.lineVec none hg) = 0

variable {q} {c : Smooth} {b : ℝ}

theorem BasicTame.nonneg (h : q.BasicTame c b) : 0 ≤ b := by
  obtain ⟨y⟩ : Nonempty UnitSphere :=
    (NormedSpace.sphere_nonempty (E := Space) (x := 0).2 zero_le_one).to_subtype
  exact (abs_nonneg _).trans (h.2 [] 0 (by norm_num) (0, 0, (y : Space))
    (mem_sphere_zero_iff_norm.1 y.2))

theorem BasicTame.value (h : q.BasicTame c b) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(c : Outer → ℝ) z| ≤ b := h.2 [] 0 (by norm_num) z hz

theorem BasicTame.radial (h : q.BasicTame c b) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(joinedSmoothRadial c : Outer → ℝ) z| ≤ b := h.2 [] 1 (by norm_num) z hz

theorem BasicTame.letter (h : q.BasicTame c b) (l : Fin 2 ⊕ Fin 3) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(joinedSmoothLetter q.S l c : Outer → ℝ) z| ≤ b := h.2 [l] 0 (by norm_num) z hz

theorem BasicTame.time (h : q.BasicTame c b) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(q.outerField (some none) c : Outer → ℝ) z| ≤ (|q.Ω.1| + |q.Ω.2|) * b := by
  change |q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) c : Outer → ℝ) z +
    q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) c : Outer → ℝ) z| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.letter _ hz) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h.letter _ hz) (abs_nonneg _))

/-- The size of a coefficient with its derivatives along the flows used by the averages. -/
@[expose] noncomputable def basicFlowSize (q : JoinedParams) : ℝ := 3 + |q.Ω.1| + |q.Ω.2|

theorem one_le_basicFlowSize : 1 ≤ q.basicFlowSize := by
  unfold basicFlowSize
  linarith [abs_nonneg q.Ω.1, abs_nonneg q.Ω.2]

/-- The derivative along a unit direction of the torus is a letter of the joined norms. -/
private theorem phase_unit (l : Fin 2) (S : ℝ) (c : Smooth) :
    joinedLinearPhase (smallTorusVelocity l) c = joinedSmoothLetter S (Sum.inl l) c := by
  have h : smallTorusVelocity l = if l = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1) := by
    fin_cases l <;> rfl
  rw [joinedLinearPhase, h]
  rfl

/-- A function with a derivative bounded by `C` is Lipschitz. -/
private theorem lipschitz_of_deriv {g g' : ℝ → ℝ} {C : ℝ} (hd : ∀ s, HasDerivAt g (g' s) s)
    (hg : ∀ s, |g' s| ≤ C) (t : ℝ) : |g t - g 0| ≤ C * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hg s) convex_univ (mem_univ 0) (mem_univ t)
  rwa [sub_zero] at h

private theorem lipschitz_torus (h : q.BasicTame c b) (l : Fin 2) (t : ℝ) (z : SmallLine) :
    |smallLineFun c ((smallUnitFlow q.S (Sum.inl l)).map t z) - smallLineFun c z| ≤ b * |t| := by
  have hd := hasDerivAt_joinedLinearDescent_phase h.1 (smallTorusVelocity l) z.1
  have h₁ := lipschitz_of_deriv (g := fun s => joinedLinearDescent c z.1
    (z.2.1 + outerPhaseShift (smallTorusVelocity l) s) z.2.2) (fun s => hd s z.2.1 z.2.2) (C := b)
      (fun s => by
        rw [phase_unit l q.S]
        exact h.letter (Sum.inl l) (z := (_, _, (z.2.2 : Space))) (mem_sphere_zero_iff_norm.1 z.2.2.2)) t
  have h₂ : z.2.1 + outerPhaseShift (smallTorusVelocity l) 0 = z.2.1 := by simp [outerPhaseShift]
  simp only [h₂] at h₁
  exact h₁

private theorem lipschitz_rotation (h : q.BasicTame c b) (v : SmallVector) (t : ℝ) (z : SmallLine) :
    |smallLineFun c ((smallUnitFlow q.S (Sum.inr v)).map t z) - smallLineFun c z| ≤
      3 * b * |t| := by
  have hd := hasDerivAt_smallExpFlow q.S (contDiff_joinedLinearDescent c z.1 z.2.1) v z.2.2
  have h₁ := lipschitz_of_deriv hd (C := 3 * b) (fun s => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_)
      ((Finset.sum_const (s := (Finset.univ : Finset (Fin 3))) b).trans_le ?_))
    · rw [scaledAngularWord_joinedLinearDescent, joinedLinearAngular_succ, abs_mul]
      have h₅ : |(v : Space) (k + 2)| ≤ 1 := (Real.norm_eq_abs _ ▸
        PiLp.norm_apply_le (v : Space) (k + 2)).trans (mem_closedBall_zero_iff.1 v.2)
      exact (mul_le_mul h₅ (h.letter (Sum.inr k) (z := (_, _, (_ : Space)))
        (mem_sphere_zero_iff_norm.1 (Subtype.property _))) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul b)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num) t
  rw [(smallExpFlow q.S v).map_zero] at h₁
  exact h₁

/-- A coefficient with bounded derivatives is a test operator for the averages. -/
theorem BasicTame.smallTestOperator (h : q.BasicTame c b)
    (hc : SmallBounded (smallLineFun c) (q.basicFlowSize * b)) :
    SmallTestOperator (joinedBasicGeometry q.S q.Ω).frame (fun j => (smallUnitFlow q.S j).lpFlow)
      (smallMul (smallLineMeasure q.S) hc) (q.basicFlowSize * b) := by
  have hb := h.nonneg
  have hΩ : 0 ≤ |q.Ω.1| + |q.Ω.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h₁ : b ≤ q.basicFlowSize * b := le_mul_of_one_le_left hb one_le_basicFlowSize
  have h₂ : (|q.Ω.1| + |q.Ω.2|) * b ≤ q.basicFlowSize * b :=
    mul_le_mul_of_nonneg_right (by unfold basicFlowSize; linarith) hb
  have h₃ : 3 * b ≤ q.basicFlowSize * b :=
    mul_le_mul_of_nonneg_right (by unfold basicFlowSize; linarith) hb
  refine smallTestOperator_smallMul (joinedBasicGeometry q.S q.Ω) (smallUnitFlow q.S)
    (hb.trans h₁) hc (fun l t z => ?_) fun l t z => ?_
  · refine q.small_lipschitz h.1 l (fun w hw => ?_) t z
    rcases l with _ | _ | l
    · exact (h.radial hw).trans h₁
    · exact (h.time hw).trans h₂
    · exact (h.letter (Sum.inr l) hw).trans h₁
  · rcases l with l | v
    · exact (lipschitz_torus h l t z).trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg t))
    · exact (lipschitz_rotation h v t z).trans (mul_le_mul_of_nonneg_right h₃ (abs_nonneg t))

end JoinedParams

end NLW
