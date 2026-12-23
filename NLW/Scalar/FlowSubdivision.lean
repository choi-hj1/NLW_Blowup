module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Joint regularity of flows by time subdivision

At a given time, choose a fixed subdivision count and let each increment vary with
the time parameter. Joint regularity near zero then propagates by composition.
-/

public section

open scoped ContDiff
open Function

namespace NLW

/-- Repeating a fixed time step at a point on a trajectory adds that step to the
trajectory time once for each iteration. -/
theorem iterate_flow_apply {E : Type*} {Φ : ℝ → E → E}
    (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (t s : ℝ) (x : E) (k : ℕ) :
    (Φ t)^[k] (Φ s x) = Φ ((k : ℝ) * t + s) x := by
  induction k with
  | zero => simp only [iterate_zero_apply, Nat.cast_zero, zero_mul, zero_add]
  | succ k ih =>
    rw [iterate_succ_apply', ih, Nat.cast_succ, add_comm (k : ℝ) 1, add_mul, one_mul,
      add_assoc, hΦ_add t ((k : ℝ) * t + s) x]

/-- Joint regularity of an additive flow on a fixed time interval about zero extends
to all times, at the same differentiability order. -/
theorem contDiff_flow_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {Φ : ℝ → E → E} {δ : ℝ} (hδ : 0 < δ)
    (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (hΦ_local : ∀ t x, |t| < δ → ContDiffAt ℝ r (uncurry Φ) (t, x)) :
    ContDiff ℝ r (uncurry Φ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨n, hn_large⟩ := exists_nat_gt (|p.1| / δ)
  have hn : 0 < (n : ℝ) := (div_nonneg (abs_nonneg _) hδ.le).trans_lt hn_large
  have hsmall : |p.1 / (n : ℝ)| < δ := by
    rw [abs_div, abs_of_pos hn, div_lt_iff₀ hn, mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hn_large
  have hstep : ContDiffAt ℝ r (fun q : ℝ × E ↦ q.1 / (n : ℝ)) p :=
    (contDiff_fst.div_const _).contDiffAt
  have hiter (k : ℕ) : ContDiffAt ℝ r
      (fun q : ℝ × E ↦ (Φ (q.1 / (n : ℝ)))^[k] (Φ 0 q.2)) p := by
    induction k with
    | zero =>
      simp only [iterate_zero_apply]
      have hzero : |(0 : ℝ)| < δ := by simpa only [abs_zero] using hδ
      have hbase : ContDiffAt ℝ r (fun q : ℝ × E ↦ ((0 : ℝ), q.2)) p :=
        contDiffAt_const.prodMk contDiff_snd.contDiffAt
      exact ContDiffAt.comp (g := uncurry Φ) p (hΦ_local 0 p.2 hzero) hbase
    | succ k ih =>
      simp only [iterate_succ_apply']
      exact (hΦ_local _ _ hsmall).comp p (hstep.prodMk ih)
  simpa only [iterate_flow_apply hΦ_add, mul_div_cancel₀ _ hn.ne', add_zero, uncurry_def] using
    hiter n

end NLW
