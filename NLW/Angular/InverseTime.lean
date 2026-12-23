module

public import NLW.Angular.InverseBounds

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Higher time derivatives of the inhomogeneous spherical heat inverse -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

/-- Apply the ambient spherical Laplacian to each time slice of a source. -/
@[expose] noncomputable def heatSourceLaplaceIterate (k : ℕ)
    (f : ℝ → Space → ℝ) (t : ℝ) : Space → ℝ :=
  (sphericalLaplaceAt^[k]) (f t)

private theorem heatSourceLaplaceIterate_succ (k : ℕ)
    (f : ℝ → Space → ℝ) (t : ℝ) :
    sphericalLaplaceAt (heatSourceLaplaceIterate k f t) =
      heatSourceLaplaceIterate (k + 1) f t := by
  simp only [heatSourceLaplaceIterate, Function.iterate_succ_apply']

private theorem hasDerivWithinAt_angularHeatInverse_laplaceIterate
    {f : ℝ → Space → ℝ} {r b a x A : ℝ} {k : ℕ}
    (hf : ContDiff ℝ ∞ (Function.uncurry (heatSourceLaplaceIterate k f)))
    (hA : 0 ≤ A) (hdec : HasHeatSourceDecay A a b (heatSourceLaplaceIterate k f))
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x) (y : UnitSphere) :
    HasDerivWithinAt (fun t => angularHeatInverse r b a (heatSourceLaplaceIterate k f) t y)
      (heatSourceLaplaceIterate k f x (y : Space) +
        r ^ 2 * angularHeatInverse r b a (heatSourceLaplaceIterate (k + 1) f) x y) (Ici a) x := by
  have hslice (t : ℝ) : ContDiff ℝ ∞ (heatSourceLaplaceIterate k f t) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have h := ((angularHeatInverse_solves_on_Ici (r := r) hf.continuous hslice hA ha hb
    (fun t ht z => (hdec t ht z).1) (fun t ht z => (hdec t ht z).2) y).2 x hx).2.2.2
  simpa only [heatSourceLaplaceIterate_succ] using h

/-- Repeated time differentiation of the forced equation gives one inverse
term and a finite sum of source derivatives. All time derivatives are taken
within the closed time half-line. -/
theorem iteratedDerivWithin_angularHeatInverse
    {f : ℝ → Space → ℝ} {r b a x : ℝ} {A : ℕ → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (Function.uncurry (heatSourceLaplaceIterate k f)))
    (hA : ∀ k, 0 ≤ A k) (hdec : ∀ k, HasHeatSourceDecay (A k) a b (heatSourceLaplaceIterate k f))
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x) (y : UnitSphere) (n : ℕ) :
    iteratedDerivWithin n (fun t => angularHeatInverse r b a f t y) (Ici a) x =
      (∑ k ∈ Finset.range n, (r ^ 2) ^ k *
        iteratedDerivWithin (n - 1 - k) (fun t => heatSourceLaplaceIterate k f t (y : Space)) (Ici a) x) +
      (r ^ 2) ^ n * angularHeatInverse r b a (heatSourceLaplaceIterate n f) x y := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedDerivWithin_zero, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
    rfl
  | succ n ih =>
    let G (k : ℕ) := fun t => heatSourceLaplaceIterate k f t (y : Space)
    let U (k : ℕ) := fun t => angularHeatInverse r b a (heatSourceLaplaceIterate k f) t y
    let S := fun t => ∑ k ∈ Finset.range n, (r ^ 2) ^ k *
      iteratedDerivWithin (n - 1 - k) (G k) (Ici a) t
    have hG (k : ℕ) : ContDiff ℝ ∞ (G k) :=
      (hf k).comp (contDiff_id.prodMk contDiff_const)
    have heq : EqOn (iteratedDerivWithin n (fun t => angularHeatInverse r b a f t y) (Ici a))
        (fun t => S t + (r ^ 2) ^ n * U n t) (Ici a) := fun _ ht => ih ht
    have hS : HasDerivWithinAt S
        (∑ k ∈ Finset.range n, (r ^ 2) ^ k * iteratedDerivWithin (n - k) (G k) (Ici a) x)
        (Ici a) x := by
      apply HasDerivWithinAt.fun_sum
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      have hd := ((hG k).contDiffOn.differentiableOn_iteratedDerivWithin
        (m := n - 1 - k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
        (uniqueDiffOn_Ici a) x hx).hasDerivWithinAt
      have hindex : n - k = n - 1 - k + 1 := by omega
      rw [hindex, iteratedDerivWithin_succ]
      exact hd.const_mul _
    have hU : HasDerivWithinAt (U n) (G n x + r ^ 2 * U (n + 1) x) (Ici a) x :=
      hasDerivWithinAt_angularHeatInverse_laplaceIterate (hf n) (hA n) (hdec n) ha hb hx y
    have hSU : HasDerivWithinAt (fun t => S t + (r ^ 2) ^ n * U n t)
        ((∑ k ∈ Finset.range n, (r ^ 2) ^ k * iteratedDerivWithin (n - k) (G k) (Ici a) x) +
          (r ^ 2) ^ n * (G n x + r ^ 2 * U (n + 1) x)) (Ici a) x :=
      hS.add (hU.const_mul ((r ^ 2) ^ n))
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hx),
      hSU.derivWithin (uniqueDiffOn_Ici a x hx),
      Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, iteratedDerivWithin_zero, pow_succ]
    change _ +
        (r ^ 2) ^ n * (G n x + r ^ 2 * U (n + 1) x) =
      _ + (r ^ 2) ^ n * G n x + ((r ^ 2) ^ n * r ^ 2) * U (n + 1) x
    ring

/-- The higher time-derivative bound takes a finite sum of forcing jet bounds
and uses the same inverse multiplier constant as at order zero. The forcing
decay scale may be any positive scale up to the observation scale. -/
theorem exists_abs_iteratedDerivWithin_angularHeatInverse_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {r b c a x : ℝ} {A M : ℕ → ℝ},
      0 < r → 1 ≤ b → 0 < c → c ≤ b → 0 ≤ a → a ≤ x →
      (∀ k, ContDiff ℝ ∞ (Function.uncurry (heatSourceLaplaceIterate k f))) →
      (∀ k, 0 ≤ A k) → (∀ k, HasHeatSourceDecay (A k) a b (heatSourceLaplaceIterate k f)) →
      ∀ (n : ℕ) (y : UnitSphere),
        (∀ k < n, |iteratedDerivWithin (n - 1 - k)
          (fun t => heatSourceLaplaceIterate k f t (y : Space)) (Ici a) x| ≤
            M k * ((1 + x / b) ^ j)⁻¹) →
        (∀ t ≥ a, ∀ z : UnitSphere, |heatSourceLaplaceIterate n f t (z : Space)| ≤
          M n * ((1 + t / c) ^ (j + 2))⁻¹) →
        |iteratedDerivWithin n (fun t => angularHeatInverse r b a f t y) (Ici a) x| ≤
          ((∑ k ∈ Finset.range n, (r ^ 2) ^ k * M k) + C * (r ^ 2) ^ n * M n * c) *
            ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_angularHeatInverse_le_of_time_decay j
  refine ⟨C, hC, ?_⟩
  intro f r b c a x A M hr hb hc hcb ha hx hf hA hdec n y hjet hsize
  have hs (t : ℝ) : ContDiff ℝ ∞ (heatSourceLaplaceIterate n f t) :=
    (hf n).comp (contDiff_const.prodMk contDiff_id)
  have hU := hbound y hr hb hc hcb ha hx (hf n).continuous hs (hA n) (hdec n) hsize
  rw [iteratedDerivWithin_angularHeatInverse hf hA hdec ha hb hx y n]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  apply add_le_add
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r ^ 2) ^ k), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hjet k (Finset.mem_range.mp hk)) (by positivity)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r ^ 2) ^ n)]
    exact (mul_le_mul_of_nonneg_left hU (by positivity)).trans_eq (by ring)

end NLW
