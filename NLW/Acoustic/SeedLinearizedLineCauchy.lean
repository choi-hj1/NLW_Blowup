module

public import NLW.Acoustic.JoinedLinearLineSeed
import NLW.Acoustic.SeedLinearizedLineFactor
import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical coefficients depend continuously on the small operator

Section 6.5. At fixed parameters the symmetrized coefficients of a joined operator in the physical
representation, on the closed unit ball, are Lipschitz functions of the coefficients of the small
part, in the supremum norm.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Near

variable {A I K : Type*} [CommRing A] [Algebra ℝ A] [Fintype I] [Fintype K]

/-- The values of two families of coefficients differ by at most `Λ`. -/
private structure Near (ev : A →ₐ[ℝ] ℝ) (e e' : LineCoefficients I A) (Λ : ℝ) : Prop where
  two : ∀ i j, |ev (e.two i j) - ev (e'.two i j)| ≤ Λ
  one : ∀ i, |ev (e.one i) - ev (e'.one i)| ≤ Λ
  zero : |ev e.zero - ev e'.zero| ≤ Λ

variable {ev : A →ₐ[ℝ] ℝ} {e e' : LineCoefficients I A} {Λ B : ℝ}

private theorem abs_sum_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ Fintype.card ι * C :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C fun i _ => h i).trans_eq (by
    rw [card_univ, nsmul_eq_mul]))

private theorem abs_mul_le_of {x y : ℝ} (hx : |x| ≤ Λ) (hy : |y| ≤ B) : |x * y| ≤ Λ * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

omit [Fintype I] in
private theorem Near.add_left (e₀ : LineCoefficients I A) (h : Near ev e e' Λ) :
    Near ev (e₀.add e) (e₀.add e') Λ := by
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩ <;>
  · simp only [LineCoefficients.add, map_add, add_sub_add_left_eq_sub]
    first
      | exact h.two _ _
      | exact h.one _
      | exact h.zero

private theorem Near.conj {X : I → Derivation ℝ A A} {a : A} (h : Near ev e e' Λ) (hB : 0 ≤ B)
    (h₀ : |ev a| ≤ B) (h₁ : ∀ i, |ev (X i a)| ≤ B) (h₂ : ∀ i j, |ev (X i (X j a))| ≤ B) :
    Near ev (e.conj X a) (e'.conj X a) (3 * (1 + Fintype.card I) ^ 2 * (Λ * B)) := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans h.zero
  set c : ℝ := ((Fintype.card I : ℕ) : ℝ) with hc
  have hc₀ : 0 ≤ c := Nat.cast_nonneg _
  have hP : 0 ≤ Λ * B := mul_nonneg hΛ hB
  have hle {t : ℝ} (ht : t ≤ 1 + 2 * c + c * c) : t * (Λ * B) ≤ 3 * (1 + c) ^ 2 * (Λ * B) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [ht, hc₀, mul_nonneg hc₀ hc₀]) hP
  refine ⟨fun i j => ?_, fun j => ?_, ?_⟩
  · simp only [LineCoefficients.conj, map_mul]
    rw [← mul_sub, mul_comm]
    exact (abs_mul_le_of (h.two i j) h₀).trans ((one_mul _).symm.le.trans (hle (by nlinarith only [hc₀])))
  · simp only [LineCoefficients.conj, map_add, map_mul, map_sum]
    have h₃ : ev a * ev (e.one j) + ∑ i, (ev (e.two i j) + ev (e.two j i)) * ev (X i a) -
        (ev a * ev (e'.one j) + ∑ i, (ev (e'.two i j) + ev (e'.two j i)) * ev (X i a)) =
        (ev (e.one j) - ev (e'.one j)) * ev a + (∑ i, (ev (e.two i j) - ev (e'.two i j)) * ev (X i a) +
          ∑ i, (ev (e.two j i) - ev (e'.two j i)) * ev (X i a)) := by
      simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
      ring
    rw [h₃]
    refine (abs_add_le _ _).trans ((add_le_add (abs_mul_le_of (h.one j) h₀) ((abs_add_le _ _).trans
      (add_le_add (abs_sum_le fun i => abs_mul_le_of (h.two i j) (h₁ i))
        (abs_sum_le fun i => abs_mul_le_of (h.two j i) (h₁ i))))).trans ?_)
    refine le_trans (le_of_eq ?_) (hle (t := 1 + 2 * c) (by nlinarith only [hc₀]))
    ring
  · simp only [LineCoefficients.conj, LineCoefficients.apply, map_add, map_mul, map_sum]
    have h₃ : ∑ i, ∑ j, ev (e.two i j) * ev (X i (X j a)) + ∑ i, ev (e.one i) * ev (X i a) +
          ev e.zero * ev a - (∑ i, ∑ j, ev (e'.two i j) * ev (X i (X j a)) +
            ∑ i, ev (e'.one i) * ev (X i a) + ev e'.zero * ev a) =
        ∑ i, ∑ j, (ev (e.two i j) - ev (e'.two i j)) * ev (X i (X j a)) +
          ∑ i, (ev (e.one i) - ev (e'.one i)) * ev (X i a) + (ev e.zero - ev e'.zero) * ev a := by
      simp only [sub_mul, sum_sub_distrib]
      ring
    rw [h₃]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      (abs_sum_le fun i => abs_sum_le fun j => abs_mul_le_of (h.two i j) (h₂ i j))
      (abs_sum_le fun i => abs_mul_le_of (h.one i) (h₁ i)))) (abs_mul_le_of h.zero h₀)).trans ?_)
    refine le_trans (le_of_eq ?_) (hle (t := c * c + c + 1) (by nlinarith only [hc₀]))
    ring

omit [Fintype K] in
private theorem Near.pull {X : I → Derivation ℝ A A} {n : I → K → A} (h : Near ev e e' Λ) (hB : 1 ≤ B)
    (h₀ : ∀ i k, |ev (n i k)| ≤ B) (h₁ : ∀ i j k, |ev (X i (n j k))| ≤ B) :
    Near ev (e.pull n X) (e'.pull n X) (3 * (1 + Fintype.card I) ^ 2 * (Λ * (B * B))) := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans h.zero
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  set c : ℝ := ((Fintype.card I : ℕ) : ℝ) with hc
  have hc₀ : 0 ≤ c := Nat.cast_nonneg _
  have hP : 0 ≤ Λ * (B * B) := by positivity
  have hBB : B ≤ B * B := le_mul_of_one_le_left hB₀ hB
  have hle {t : ℝ} (ht : t ≤ 1 + 2 * c + c * c) : t * (Λ * (B * B)) ≤ 3 * (1 + c) ^ 2 * (Λ * (B * B)) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [ht, hc₀, mul_nonneg hc₀ hc₀]) hP
  refine ⟨fun k l => ?_, fun l => ?_, ?_⟩
  · simp only [LineCoefficients.pull, map_mul, map_sum]
    rw [← sum_sub_distrib]
    simp only [← sum_sub_distrib, ← sub_mul]
    refine (abs_sum_le fun i => abs_sum_le fun j => abs_mul_le_of (h.two i j)
      (abs_mul_le_of (h₀ i k) (h₀ j l))).trans ?_
    refine le_trans (le_of_eq ?_) (hle (t := c * c) (by nlinarith only [hc₀]))
    ring
  · simp only [LineCoefficients.pull, map_add, map_mul, map_sum]
    have h₃ : ∑ i, ∑ j, ev (e.two i j) * ev (X i (n j l)) + ∑ i, ev (e.one i) * ev (n i l) -
          (∑ i, ∑ j, ev (e'.two i j) * ev (X i (n j l)) + ∑ i, ev (e'.one i) * ev (n i l)) =
        ∑ i, ∑ j, (ev (e.two i j) - ev (e'.two i j)) * ev (X i (n j l)) +
          ∑ i, (ev (e.one i) - ev (e'.one i)) * ev (n i l) := by
      simp only [sub_mul, sum_sub_distrib]
      ring
    rw [h₃]
    refine (abs_add_le _ _).trans ((add_le_add
      (abs_sum_le fun i => abs_sum_le fun j => abs_mul_le_of (h.two i j) ((h₁ i j l).trans hBB))
      (abs_sum_le fun i => abs_mul_le_of (h.one i) ((h₀ i l).trans hBB))).trans ?_)
    refine le_trans (le_of_eq ?_) (hle (t := c * c + c) (by nlinarith only [hc₀]))
    ring
  · refine h.zero.trans ?_
    have h₃ : Λ ≤ Λ * (B * B) := le_mul_of_one_le_right hΛ (hB.trans hBB)
    exact h₃.trans ((one_mul _).symm.le.trans (hle (by nlinarith only [hc₀])))

end Near

/-- Finitely many smooth functions are bounded on a compact set. -/
private theorem exists_common_bound {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {S : Set E} (hS : IsCompact S) (f : ι → joinedSmoothAlgebra E) : ∃ B : ℝ, 1 ≤ B ∧
      ∀ i, ∀ x ∈ S, |(f i : E → ℝ) x| ≤ B := by
  have hc (i : ι) : Continuous fun x => |(f i : E → ℝ) x| := (joinedSmoothAlgebra_contDiff (f i)).continuous.abs
  have h (i : ι) := hS.bddAbove_image (hc i).continuousOn
  choose B hB using h
  have h₁ (i : ι) : 0 ≤ |B i| := abs_nonneg _
  refine ⟨1 + ∑ i, |B i|, le_add_of_nonneg_right (sum_nonneg fun i _ => h₁ i), fun i x hx => ?_⟩
  refine (hB i (mem_image_of_mem _ hx)).trans ((le_abs_self _).trans ?_)
  exact (single_le_sum (fun i _ => h₁ i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

/-- Every point of the cover is equivalent to a point with angles in the unit cell, for all functions of period
one in both angles. -/
theorem seedLinearized_exists_unit_cell (p : Cell) : ∃ p' : Cell, p'.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ p'.2 = p.2 ∧
    ∀ h : Cell → ℝ, (∀ i y, h (y + joinedLinearTorusUnit i) = h y) → h p = h p' := by
  refine ⟨((Int.fract p.1.1, Int.fract p.1.2), p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl, fun h hh => ?_⟩
  have h₁ (s : ℝ) : Function.Periodic (fun r => h ((r, s), p.2)) 1 := fun r => by
    have h₃ := hh 0 ((r, s), p.2)
    simpa [joinedLinearTorusUnit] using h₃
  have h₂ (r : ℝ) : Function.Periodic (fun s => h ((r, s), p.2)) 1 := fun s => by
    have h₃ := hh 1 ((r, s), p.2)
    simpa [joinedLinearTorusUnit] using h₃
  have e₁ := (h₁ p.1.2).sub_int_mul_eq (x := p.1.1) ⌊p.1.1⌋
  have e₂ := (h₂ (Int.fract p.1.1)).sub_int_mul_eq (x := p.1.2) ⌊p.1.2⌋
  rw [mul_one] at e₁ e₂
  exact (e₂.trans e₁).symm

/-- The difference of the symmetrized coefficients. -/
private theorem abs_lineSym_sub_le {e e' : LineCoefficients (Fin 4) (Cell → ℝ)} {p : Cell} {Λ : ℝ}
    (h₂ : ∀ i j, |e.two i j p - e'.two i j p| ≤ Λ) (h₁ : ∀ i, |e.one i p - e'.one i p| ≤ Λ)
    (h₀ : |e.zero p - e'.zero p| ≤ Λ) (a : Q) : |lineSym e a p - lineSym e' a p| ≤ Λ := by
  rcases a with _ | i | ⟨i, j⟩
  · exact h₀
  · exact h₁ i
  · change |(e.two i j p + e.two j i p) / 2 - (e'.two i j p + e'.two j i p) / 2| ≤ Λ
    rw [show (e.two i j p + e.two j i p) / 2 - (e'.two i j p + e'.two j i p) / 2 =
      ((e.two i j p - e'.two i j p) + (e.two j i p - e'.two j i p)) / 2 by ring, abs_div, abs_two,
      div_le_iff₀ two_pos]
    linarith only [abs_add_le (e.two i j p - e'.two i j p) (e.two j i p - e'.two j i p), h₂ i j, h₂ j i]

/-- The values of two small operators differ by at most `Λ` on the ball and at the points of the unit sphere of
the outer interval. -/
structure SeedLinearizedNear (E E' : JoinedSmallOperator) (Λ : ℝ) : Prop where
  ball₂ : ∀ k n (y : Cell), |(E.ball₂ k n : Cell → ℝ) y - (E'.ball₂ k n : Cell → ℝ) y| ≤ Λ
  ball₁ : ∀ k (y : Cell), |(E.ball₁ k : Cell → ℝ) y - (E'.ball₁ k : Cell → ℝ) y| ≤ Λ
  ball₀ : ∀ y : Cell, |(E.ball₀ : Cell → ℝ) y - (E'.ball₀ : Cell → ℝ) y| ≤ Λ
  outer₂ : ∀ k n (z : Outer), ‖z.2.2‖ = 1 → |(E.outer₂ k n : Outer → ℝ) z - (E'.outer₂ k n : Outer → ℝ) z| ≤ Λ
  outer₁ : ∀ k (z : Outer), ‖z.2.2‖ = 1 → |(E.outer₁ k : Outer → ℝ) z - (E'.outer₁ k : Outer → ℝ) z| ≤ Λ
  outer₀ : ∀ z : Outer, ‖z.2.2‖ = 1 → |(E.outer₀ : Outer → ℝ) z - (E'.outer₀ : Outer → ℝ) z| ≤ Λ

section Chart

variable {q : JoinedParams} (c : LineChart q)

/-- The bound for `|y|` at most the radius of the interface. -/
private theorem exists_inner_le (P₁ : Smooth) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {E E' : JoinedSmallOperator} {Λ : ℝ},
    SeedLinearizedNear E E' Λ → ∀ (a : Q) (p : Cell), p.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      ‖p.2‖ ≤ c.rad q.right → |lineSym (c.physical P₁ E) a p - lineSym (c.physical P₁ E') a p| ≤ C * Λ := by
  set b := c.rad q.right ^ 2 with hb
  have hb₁ : b < 1 := LineChart.sq_rad_right_lt c
  have hS := isCompact_seedLinearizedCompact b
  obtain ⟨B₁, hB₁, h₁⟩ := exists_common_bound hS fun i : Option (Fin 3) × Fin 4 => lineBallDown i.1 i.2
  obtain ⟨B₂, hB₂, h₂⟩ := exists_common_bound hS fun i : Option (Fin 3) × Option (Fin 3) × Fin 4 =>
    q.ballField i.1 (lineBallDown i.2.1 i.2.2)
  set B := max B₁ B₂ with hB
  refine ⟨3 * (1 + Fintype.card (Option (Fin 3))) ^ 2 * (B * B), by positivity, fun {E E' Λ} h a p hp₁ hp => ?_⟩
  have hY : lineBallInverse p ∈ seedLinearizedCompact b := by
    refine lineBallInverse_mem_seedLinearizedCompact hb₁ hp₁ ?_
    have h₃ : ‖p.2‖ ^ 2 ≤ b := pow_le_pow_left₀ (norm_nonneg _) hp 2
    linarith only [h₃, hb₁]
  let ev : Ball →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Cell => ℝ) (lineBallInverse p)).comp (joinedSmoothAlgebra Cell).val
  have hnear : Near ev E.lineBall E'.lineBall Λ :=
    ⟨fun k n => h.ball₂ k n _, fun k => h.ball₁ k _, h.ball₀ _⟩
  have hpull : Near ev (q.linePhysBall E) (q.linePhysBall E')
      (3 * (1 + Fintype.card (Option (Fin 3))) ^ 2 * (Λ * (B * B))) :=
    (hnear.add_left q.lineBallBase).pull (hB₁.trans (le_max_left _ _))
      (fun i k => (h₁ (i, k) _ hY).trans (le_max_left _ _))
      fun i j k => (h₂ (i, j, k) _ hY).trans (le_max_right _ _)
  have heq (E : JoinedSmallOperator) : (∀ k l, (c.physical P₁ E).two k l p = ev ((q.linePhysBall E).two k l)) ∧
      (∀ k, (c.physical P₁ E).one k p = ev ((q.linePhysBall E).one k)) ∧
        (c.physical P₁ E).zero p = ev (q.linePhysBall E).zero :=
    ⟨fun _ _ => ite_eq_left hp, fun _ => ite_eq_left hp, ite_eq_left hp⟩
  obtain ⟨a₂, a₁, a₀⟩ := heq E
  obtain ⟨b₂, b₁, b₀⟩ := heq E'
  refine (abs_lineSym_sub_le (Λ := 3 * (1 + Fintype.card (Option (Fin 3))) ^ 2 * (Λ * (B * B)))
    (fun i j => ?_) (fun i => ?_) ?_ a).trans_eq (by ring)
  · rw [a₂, b₂]
    exact hpull.two i j
  · rw [a₁, b₁]
    exact hpull.one i
  · rw [a₀, b₀]
    exact hpull.zero

/-- The bound between the radius of the interface and the unit sphere. -/
private theorem exists_outer_le (P₁ : Smooth) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {E E' : JoinedSmallOperator} {Λ : ℝ},
    SeedLinearizedNear E E' Λ → ∀ (a : Q) (p : Cell), p.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      ¬‖p.2‖ ≤ c.rad q.right → ‖p.2‖ ≤ 1 →
        |lineSym (c.physical P₁ E) a p - lineSym (c.physical P₁ E') a p| ≤ C * Λ := by
  have hr₀ := (c.rad_mem q.right_mem_overlap).1
  let S₀ : Set Cell := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Metric.closedBall 0 1 ∩ {y | c.rad q.right ≤ ‖y‖})
  have hS₀ : IsCompact S₀ := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hne {p : Cell} (hp : p ∈ S₀) : p.2 ≠ 0 := norm_pos_iff.1 (hr₀.trans_le hp.2.2)
  have hS : IsCompact (c.outerInverse '' S₀) :=
    hS₀.image_of_continuousOn fun p hp => (c.contDiffAt_outerInverse (hne hp)).continuousAt.continuousWithinAt
  obtain ⟨B₀, hB₀, h₀⟩ := exists_common_bound hS fun _ : Unit => c.amplitudeFn
  obtain ⟨B₁, hB₁, h₁⟩ := exists_common_bound hS fun i : Option (Option (Fin 3)) => q.outerField i c.amplitudeFn
  obtain ⟨B₂, hB₂, h₂⟩ := exists_common_bound hS fun i : Option (Option (Fin 3)) × Option (Option (Fin 3)) =>
    q.outerField i.1 (q.outerField i.2 c.amplitudeFn)
  obtain ⟨B₃, hB₃, h₃⟩ := exists_common_bound hS fun i : Option (Option (Fin 3)) × Fin 4 => c.outerDown i.1 i.2
  obtain ⟨B₄, hB₄, h₄⟩ := exists_common_bound hS fun i : Option (Option (Fin 3)) ×
    Option (Option (Fin 3)) × Fin 4 => q.outerField i.1 (c.outerDown i.2.1 i.2.2)
  have hsc : ContinuousOn (fun p : Cell => (c.sourceFactor (c.inv ‖p.2‖))⁻¹) S₀ :=
    (((c.contDiff_sourceFactor.continuous.comp (c.contDiff_inv.continuous.comp
      (continuous_norm.comp continuous_snd))).inv₀ fun p => (c.sourceFactor_pos _).ne')).continuousOn
  obtain ⟨B₅, hB₅⟩ := hS₀.bddAbove_image hsc
  set B := B₀ + B₁ + B₂ + B₃ + B₄ with hB
  have hBpos : 1 ≤ B := by linarith only [hB₀, hB₁, hB₂, hB₃, hB₄, hB]
  set N : ℝ := 3 * (1 + Fintype.card (Option (Option (Fin 3)))) ^ 2 with hN
  have hN₀ : 0 ≤ N := by positivity
  refine ⟨max B₅ 0 * (N * (N * B * (B * B))), by positivity, fun {E E' Λ} h a p hp₁ hp hp₂ => ?_⟩
  have hpS : p ∈ S₀ := ⟨hp₁, mem_closedBall_zero_iff.2 hp₂, (not_le.1 hp).le⟩
  set w := c.outerInverse p with hw
  have hwS : w ∈ c.outerInverse '' S₀ := mem_image_of_mem _ hpS
  have hn : ‖w.2.2‖ = 1 := by
    change ‖‖p.2‖⁻¹ • p.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne hpS))]
  let ev : Smooth →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) w).comp (joinedSmoothAlgebra Outer).val
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (h.outer₀ w hn)
  have hnear : Near ev E.lineOuter E'.lineOuter Λ :=
    ⟨fun k n => h.outer₂ k n w hn, fun k => h.outer₁ k w hn, h.outer₀ w hn⟩
  have hconj := (hnear.add_left (q.lineOuterBase P₁)).conj (X := q.outerField) (a := c.amplitudeFn)
    (zero_le_one.trans hBpos) ((h₀ () w hwS).trans (by linarith only [hB₁, hB₂, hB₃, hB₄, hB]))
    (fun i => (h₁ i w hwS).trans (by linarith only [hB₀, hB₂, hB₃, hB₄, hB]))
    fun i j => (h₂ (i, j) w hwS).trans (by linarith only [hB₀, hB₁, hB₃, hB₄, hB])
  have hpull : Near ev (c.physOuter P₁ E) (c.physOuter P₁ E') (N * (N * (Λ * B) * (B * B))) :=
    hconj.pull hBpos (fun i k => (h₃ (i, k) w hwS).trans (by linarith only [hB₀, hB₁, hB₂, hB₄, hB]))
      fun i j k => (h₄ (i, j, k) w hwS).trans (by linarith only [hB₀, hB₁, hB₂, hB₃, hB])
  set s := (c.sourceFactor (c.inv ‖p.2‖))⁻¹ with hs
  have hs₀ : 0 < s := inv_pos.2 (c.sourceFactor_pos _)
  have hs₁ : s ≤ max B₅ 0 := (hB₅ (mem_image_of_mem _ hpS)).trans (le_max_left _ _)
  have heq (E : JoinedSmallOperator) :
      (∀ k l, (c.physical P₁ E).two k l p = s * ev ((c.physOuter P₁ E).two k l)) ∧
      (∀ k, (c.physical P₁ E).one k p = s * ev ((c.physOuter P₁ E).one k)) ∧
        (c.physical P₁ E).zero p = s * ev (c.physOuter P₁ E).zero :=
    ⟨fun _ _ => ite_eq_right hp, fun _ => ite_eq_right hp, ite_eq_right hp⟩
  obtain ⟨a₂, a₁, a₀⟩ := heq E
  obtain ⟨b₂, b₁, b₀⟩ := heq E'
  have hmul {x y : ℝ} (hxy : |x - y| ≤ N * (N * (Λ * B) * (B * B))) : |s * x - s * y| ≤
      max B₅ 0 * (N * (N * B * (B * B))) * Λ := by
    rw [← mul_sub, abs_mul, abs_of_pos hs₀]
    refine (mul_le_mul hs₁ hxy (abs_nonneg _) (le_max_right _ _)).trans_eq ?_
    ring
  refine abs_lineSym_sub_le (fun i j => ?_) (fun i => ?_) ?_ a
  · rw [a₂, b₂]
    exact hmul (hpull.two i j)
  · rw [a₁, b₁]
    exact hmul (hpull.one i)
  · rw [a₀, b₀]
    exact hmul hpull.zero

/-- Section 6.5: at fixed parameters the symmetrized physical coefficients of two joined operators
with the same large coefficient `P₁` differ on the closed unit ball by at most a constant times the
difference of the values of the small parts. The coefficients are periodic. -/
theorem exists_seedLinearized_lineSym_sub_le {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E E' : JoinedSmallOperator} {Λ : ℝ}, E.OuterForall (· ∈ smallPeriodic) →
      E.BallForall (· ∈ joinedLinearBallPeriodic) → E'.OuterForall (· ∈ smallPeriodic) →
        E'.BallForall (· ∈ joinedLinearBallPeriodic) → SeedLinearizedNear E E' Λ →
          ∀ (a : Q) (p : Cell), ‖p.2‖ ≤ 1 →
            |lineSym (c.physical P₁ E) a p - lineSym (c.physical P₁ E') a p| ≤ C * Λ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_inner_le c P₁
  obtain ⟨C₂, hC₂, h₂⟩ := exists_outer_le c P₁
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {E E' Λ} hE hE' hF hF' h a p hp => ?_⟩
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (h.ball₀ 0)
  obtain ⟨p', hp', hp₂, hper⟩ := seedLinearized_exists_unit_cell p
  rw [hper _ fun i y => lineSym_physical_periodic c hP hE hE' a i y,
    hper _ fun i y => lineSym_physical_periodic c hP hF hF' a i y]
  by_cases hr : ‖p'.2‖ ≤ c.rad q.right
  · exact (h₁ h a p' hp' hr).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hΛ)
  · exact (h₂ h a p' hp' hr (hp₂ ▸ hp)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hΛ)

end Chart

end NLW
