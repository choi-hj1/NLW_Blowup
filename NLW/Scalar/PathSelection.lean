module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous bounds for random actions at signed integer times -/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An exponential moment bound controls the mass of a logarithmic upper tail. -/
theorem measure_log_lt_le_inv_of_integral_exp_le_one [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Integrable (fun ω => Real.exp (f ω)) μ)
    (hmoment : (∫ ω, Real.exp (f ω) ∂μ) ≤ 1) {a : ℝ} (ha : 0 < a) :
    μ {ω | Real.log a < f ω} ≤ ENNReal.ofReal (1 / a) := by
  let s : Set Ω := {ω | a ≤ Real.exp (f ω)}
  have hmarkov : a * μ.real s ≤ 1 :=
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω => (Real.exp_pos (f ω)).le) hf a).trans hmoment
  have hreal : μ.real s ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    simpa only [mul_comm] using hmarkov
  calc
    μ {ω | Real.log a < f ω} ≤ μ s := by
      apply measure_mono
      intro ω hω
      have hexp := Real.exp_lt_exp.mpr hω
      rw [Real.exp_log ha] at hexp
      exact hexp.le
    _ = ENNReal.ofReal (μ.real s) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm
    _ ≤ ENNReal.ofReal (1 / a) := ENNReal.ofReal_le_ofReal hreal

private theorem tsum_nat_le_eighth_of_le_inv_sq {f : ℕ → ℝ≥0∞}
    (hf : ∀ n, f n ≤ ENNReal.ofReal (1 / (16 * (1 + (n : ℝ)) ^ 2))) :
    ∑' n, f n ≤ ENNReal.ofReal (1 / 8) := by
  let q (n : ℕ) : ℝ := 1 / (8 * (1 + (n : ℝ)))
  have hstep (n : ℕ) : 1 / (16 * (1 + (n : ℝ)) ^ 2) ≤ q n - q (n + 1) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hfirst : 0 < 1 + (n : ℝ) := by positivity
    have hnext : 0 < 1 + (n : ℝ) + 1 := by positivity
    calc
      1 / (16 * (1 + (n : ℝ)) ^ 2) ≤ 1 / (8 * (1 + (n : ℝ)) * (1 + (n : ℝ) + 1)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [sq_nonneg (n : ℝ)]
      _ = q n - q (n + 1) := by
        dsimp only [q]
        rw [Nat.cast_add, Nat.cast_one]
        rw [← add_assoc (1 : ℝ)]
        field_simp
        ring
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  calc
    (∑ n ∈ Finset.range N, f n) ≤
        ∑ n ∈ Finset.range N, ENNReal.ofReal (q n - q (n + 1)) :=
      Finset.sum_le_sum fun n _ => (hf n).trans (ENNReal.ofReal_le_ofReal (hstep n))
    _ = ENNReal.ofReal (q 0 - q N) := by
      have hnonneg (n : ℕ) : 0 ≤ q n - q (n + 1) :=
        (by positivity : 0 ≤ 1 / (16 * (1 + (n : ℝ)) ^ 2)).trans (hstep n)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hnonneg n)]
      congr 1
      calc
        (∑ n ∈ Finset.range N, (q n - q (n + 1))) =
            -(∑ n ∈ Finset.range N, (q (n + 1) - q n)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun n _ => (neg_sub (q (n + 1)) (q n)).symm
        _ = q 0 - q N := by rw [Finset.sum_range_sub, neg_sub]
    _ ≤ ENNReal.ofReal (1 / 8) := by
      apply ENNReal.ofReal_le_ofReal
      have hq : 0 ≤ q N := by dsimp only [q]; positivity
      have hzero : q 0 = 1 / 8 := by norm_num [q]
      rw [← hzero]
      exact sub_le_self _ hq

/-- The union of the exceptional events at signed integer times has mass at most one quarter. -/
theorem measure_exists_int_log_bound_failure_le [IsFiniteMeasure μ] (I : ℤ → Ω → ℝ)
    (hI : ∀ n, Integrable (fun ω => Real.exp (I n ω)) μ)
    (hmoment : ∀ n, (∫ ω, Real.exp (I n ω) ∂μ) ≤ 1) :
    μ {ω | ∃ n : ℤ, Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2) < I n ω} ≤
      ENNReal.ofReal (1 / 4) := by
  let E (n : ℤ) : Set Ω := {ω | Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2) < I n ω}
  have htail (n : ℤ) : μ (E n) ≤ ENNReal.ofReal (1 / (16 * (1 + (n.natAbs : ℝ)) ^ 2)) :=
    measure_log_lt_le_inv_of_integral_exp_le_one (hI n) (hmoment n) (by positivity)
  have hpos : (∑' n : ℕ, μ (E n)) ≤ ENNReal.ofReal (1 / 8) :=
    tsum_nat_le_eighth_of_le_inv_sq fun n => by simpa only [Int.natAbs_natCast] using htail n
  have hneg : (∑' n : ℕ, μ (E (-(n + 1)))) ≤ ENNReal.ofReal (1 / 8) := by
    apply tsum_nat_le_eighth_of_le_inv_sq
    intro n
    change μ (E (Int.negSucc n)) ≤ _
    apply (htail (Int.negSucc n)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [Int.natAbs_negSucc, Nat.cast_succ]
    apply one_div_le_one_div_of_le (by positivity)
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  change μ {ω | ∃ n, ω ∈ E n} ≤ _
  rw [Set.ofPred_exists]
  calc
    μ (⋃ n, E n) ≤ ∑' n, μ (E n) := measure_iUnion_le E
    _ = (∑' n : ℕ, μ (E n)) + ∑' n : ℕ, μ (E (-(n + 1))) :=
      tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable
    _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add hpos hneg
    _ = ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

/-- A random action with exponential moment at most one at each signed integer time has a
sample outside any fixed set of mass less than one half that satisfies every logarithmic bound. -/
theorem exists_sample_forall_int_action_le_log [IsProbabilityMeasure μ]
    (I : ℝ → Ω → ℝ) (hI : ∀ n : ℤ, Integrable (fun ω => Real.exp (I n ω)) μ)
    (hmoment : ∀ n : ℤ, (∫ ω, Real.exp (I n ω) ∂μ) ≤ 1)
    {bad : Set Ω} (hbad : μ bad < ENNReal.ofReal (1 / 2)) :
    ∃ ω ∉ bad, ∀ n : ℤ, I n ω ≤ Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2) := by
  let E : Set Ω := {ω | ∃ n : ℤ, Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2) < I n ω}
  have hE : μ E ≤ ENNReal.ofReal (1 / 4) :=
    measure_exists_int_log_bound_failure_le (fun n => I n) hI hmoment
  have hunion : μ (bad ∪ E) < 1 := calc
    μ (bad ∪ E) ≤ μ bad + μ E := measure_union_le bad E
    _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) := add_le_add hbad.le hE
    _ < 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hproper : bad ∪ E ≠ Set.univ := by
    intro heq
    rw [heq, measure_univ] at hunion
    exact (lt_irrefl _ hunion)
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hproper
  refine ⟨ω, fun hb => hω (Or.inl hb), fun n => le_of_not_gt ?_⟩
  exact fun hn => hω (Or.inr ⟨n, hn⟩)

end NLW
