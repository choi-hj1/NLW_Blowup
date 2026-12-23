module

public import NLW.Radial.SmallProductLetters
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual letters and the two classes of coefficients

Proposition 5.8, (5.43). The actual calculus with the torus derivatives and the rotations, and the
calculus with `∂_Ω` and the rotations only, satisfy the assumptions of the averaged estimate on the
outer interval. Two classes of coefficients satisfy the product estimate: those with small uniformly
local `H^m` norm, for all the letters, and those whose derivatives of order at most `m` along `∂_x`
and the letters are small in the maximum norm. The second class allows coefficients which are not
small in the derivatives transverse to `∂_Ω`. In both classes the coefficients are of period one and
supported away from the left endpoint.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The actual calculus of the commuted equations. -/
theorem smallOuterCalculus_actual {ε ℓ α : ℝ} {v : ℝ → ℝ}
    {hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)} {hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α)}
    {hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)} {S Ω₀ : ℝ} {Ω : ℝ × ℝ} {P₁ : Smooth} {τ : ℝ}
    (hS : 1 ≤ S) (hΩ : |Ω.1| + |Ω.2| ≤ Ω₀) :
    SmallOuterCalculus S ε Ω₀ (joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ) where
  dx := rfl
  letter j := ⟨Pi.single j 1, fun u => by
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_smul]
    rfl⟩
  theta := rfl
  relations := joinedActualCalculus_letterRelations hS
  time := joinedActualCalculus_sum_time.trans_le hΩ

/-- A calculus on the outer interval whose letters are `∂_Ω = Ω · ∂_Θ` and the three scaled
rotations. -/
structure SmallDirectionalCalculus (S ε : ℝ) (Ω : ℝ × ℝ)
    (d : JoinedOuterCalculus (Unit ⊕ Fin 3) Smooth) : Prop where
  dx : d.dx = joinedSmoothRadial
  phase : ∀ u, d.Y (Sum.inl ()) u = Ω.1 • joinedSmoothLetter S (Sum.inl 0) u +
    Ω.2 • joinedSmoothLetter S (Sum.inl 1) u
  rotation : ∀ r, d.Y (Sum.inr r) = joinedSmoothLetter S (Sum.inr r)
  theta : d.θ = joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε)
  time_phase : d.time (Sum.inl ()) = 1
  time_rotation : ∀ r, d.time (Sum.inr r) = 0
  rot : ∀ r, d.rot (Sum.inr r) = 1

theorem SmallDirectionalCalculus.letter_apply {S ε : ℝ} {Ω : ℝ × ℝ}
    {d : JoinedOuterCalculus (Unit ⊕ Fin 3) Smooth} (h : SmallDirectionalCalculus S ε Ω d)
    (j : Unit ⊕ Fin 3) : ∃ c : Letters → ℝ, ∀ u, d.Y j u = ∑ i, c i • joinedSmoothLetter S i u := by
  rcases j with i | r
  · refine ⟨Sum.elim (fun i => if i = 0 then Ω.1 else Ω.2) fun _ => 0, fun u => ?_⟩
    rw [h.phase]
    simp [Fintype.sum_sum_type, Fin.sum_univ_two]
  · refine ⟨Pi.single (Sum.inr r) 1, fun u => ?_⟩
    rw [Finset.sum_eq_single (Sum.inr r) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul, h.rotation]

/-- The calculus with `∂_Ω` and the rotations, written with five letters. -/
theorem smallOuterCalculus_directional {S ε : ℝ} {Ω : ℝ × ℝ}
    {d : JoinedOuterCalculus (Unit ⊕ Fin 3) Smooth} (hS : 1 ≤ S)
    (h : SmallDirectionalCalculus S ε Ω d) : SmallOuterCalculus S ε 1 d.widen where
  dx := h.dx
  letter j := by
    rcases j with i | r
    · fin_cases i
      · exact h.letter_apply (Sum.inl ())
      · exact ⟨0, fun u => by simp [JoinedOuterCalculus.widen]⟩
    · exact h.letter_apply (Sum.inr r)
  theta := h.theta
  relations := by
    have hactual (i k : Fin 3) : ∃ (c : ℝ) (s : Fin 3), |c| ≤ 1 ∧ ∀ a : Smooth,
        joinedSmoothLetter S (Sum.inr i) (joinedSmoothLetter S (Sum.inr k) a) =
          joinedSmoothLetter S (Sum.inr k) (joinedSmoothLetter S (Sum.inr i) a) +
            c • joinedSmoothLetter S (Sum.inr s) a := by
      have hS₀ : 0 < S := zero_lt_one.trans_le hS
      have hc : |S⁻¹| ≤ 1 := by
        rw [abs_of_pos (inv_pos.2 hS₀)]
        exact inv_le_one_of_one_le₀ hS
      have h : k = i ∨ k = i + 1 ∨ i = k + 1 := by
        revert i k
        decide
      rcases h with rfl | rfl | rfl
      · exact ⟨0, k, by simp, fun a => by rw [zero_smul, add_zero]⟩
      · exact ⟨-S⁻¹, i + 2, by rwa [abs_neg], fun a =>
          sub_eq_iff_eq_add'.1 (joinedSmoothLetter_rotation_comm S i a)⟩
      · refine ⟨S⁻¹, k + 2, hc, fun a => ?_⟩
        rw [sub_eq_iff_eq_add'.1 (joinedSmoothLetter_rotation_comm S k a)]
        module
    refine ⟨fun i j a => ?_, fun i k => ?_, fun r => h.rot r⟩
    · fin_cases i
      · change d.widen.Y j (d.Y (Sum.inl ()) a) = d.Y (Sum.inl ()) (d.widen.Y j a)
        rcases j with j | r
        · fin_cases j
          · rfl
          · change (0 : Derivation ℝ Smooth Smooth) _ = d.Y (Sum.inl ()) ((0 : Derivation ℝ Smooth Smooth) a)
            simp
        · change d.Y (Sum.inr r) _ = d.Y (Sum.inl ()) (d.Y (Sum.inr r) a)
          rw [h.phase, h.phase, h.rotation, map_add, Derivation.map_smul, Derivation.map_smul,
            joinedSmoothLetter_torus, joinedSmoothLetter_torus]
      · change d.widen.Y j ((0 : Derivation ℝ Smooth Smooth) a) = (0 : Derivation ℝ Smooth Smooth) _
        simp
    · obtain ⟨c, s, hc, hcs⟩ := hactual i k
      refine ⟨c, s, hc, fun a => ?_⟩
      change d.Y (Sum.inr i) (d.Y (Sum.inr k) a) = d.Y (Sum.inr k) (d.Y (Sum.inr i) a) +
        c • d.Y (Sum.inr s) a
      rw [h.rotation, h.rotation, h.rotation]
      exact hcs a
  time := by
    simp [JoinedOuterCalculus.widen, Fintype.sum_sum_type, h.time_phase, h.time_rotation]

section Coefficients

variable {d : JoinedOuterCalculus Letters Smooth} {S : ℝ} {ρ : Cell → ℝ} (hρ : Continuous ρ)

/-- Periodic coefficients supported away from the left endpoint, of uniformly local `H^m` norm
at most `η`, `m ≥ 10`, satisfy the product estimate with all the letters, with the bound
`7116521984 c η`, for `S ≥ 4` and a weight comparable with the constant `c`. -/
theorem smallOuterCoefficient_of_local {m : ℕ} (hm : 10 ≤ m) {c η a b : ℝ} (hS : 4 ≤ S)
    (hη : 0 ≤ η) (hc : 1 ≤ c) (hw : SmallWeightBound S c ρ) (hdx : d.dx = joinedSmoothRadial)
    (hY : d.Y = joinedSmoothLetter S) {e : Smooth} (he : SmallLocalBound S m η e)
    (hper : e ∈ smallPeriodic) (hsupp : e ∈ smallRadialIdeal (a + 2)) :
    SmallOuterCoefficient d S hρ m (7116521984 * c * η) a b e where
  product := by
    have hc₀ : 0 ≤ c := zero_le_one.trans hc
    exact he.productCoefficient hρ hm hS hη (by positivity) hc
      (le_self_pow₀ (by linarith) two_ne_zero) hw (by linarith) le_rfl hdx hY
  periodic := hper
  support := hsupp

/-- Periodic coefficients supported away from the left endpoint whose derivatives
`∂_x^i Y^w e`, `i + |w| ≤ m`, `m ≥ 1`, along the letters of the calculus are at most `η`
satisfy the product estimate with the bound `η`. No derivative in another direction is
involved. -/
theorem smallOuterCoefficient_of_sup {m : ℕ} (hm : 1 ≤ m) {η a b : ℝ} (hη : 0 ≤ η) {e : Smooth}
    (he : ∀ (i : ℕ) (w : List Letters), i + w.length ≤ m → ∀ z : Outer, z.2 ∈ smallCellSet →
      |(d.D i (d.W w e) : Outer → ℝ) z| ≤ η)
    (hper : e ∈ smallPeriodic) (hsupp : e ∈ smallRadialIdeal (a + 2)) :
    SmallOuterCoefficient d S hρ m η a b e := by
  have hae (a b : ℝ) : ∀ᵐ z ∂joinedOuterMeasure a b (smallCellMeasure S) (fun z => ρ z.2),
      z.2 ∈ smallCellSet := by
    have h := joinedOuterMeasure_ae_mem (a := a) (b := b) (w := fun z : Outer => ρ z.2)
      (ae_smallCellMeasure S)
    exact h.mono fun z hz => hz.2
  have hmul (i : ℕ) (w : List Letters) (hi : i + w.length ≤ m) (u : Smooth) :
      smallSeminorm S (a + 2) b hρ (d.D i (d.W w e) * u) ≤
        η * smallSeminorm S (a + 1) b hρ u :=
    (joinedWeightedSeminorm_mul_le _ _ u ((hae _ _).mono fun z hz => he i w hi z hz)).trans
      (mul_le_mul_of_nonneg_left (smallSeminorm_mono hρ (by linarith) le_rfl u) hη)
  refine ⟨⟨fun u => hmul 0 [] (Nat.zero_le _) u, fun v V hv i w k n h₁ h₂ => ?_⟩, hper, hsupp⟩
  exact (hmul i w (by omega) _).trans (mul_le_mul_of_nonneg_left (hv k n (by omega)) hη)

end Coefficients

end NLW
