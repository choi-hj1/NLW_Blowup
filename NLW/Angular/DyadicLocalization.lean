module

public import NLW.Angular.DyadicSeparation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Sharp dyadic localization of Fourier-side Sobolev energy -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NLW

private theorem disjoint_dyadicShell_of_lt {m n : ℕ} (hmn : m < n) :
    Disjoint (dyadicShell m) (dyadicShell n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hmn)
  refine Set.disjoint_left.mpr fun ξ hξm hξn => ?_
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge (mem_dyadicShell_succ.mp hξn).1)
    ((norm_lt_dyadicShell hξm).trans_le hpow)

/-- Distinct sharp shells are disjoint as sets. -/
theorem pairwise_disjoint_dyadicShell :
    Pairwise fun m n => Disjoint (dyadicShell m) (dyadicShell n) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact disjoint_dyadicShell_of_lt h
  · exact (disjoint_dyadicShell_of_lt h).symm

/-- Every frequency is in a shell, including those exactly on a dyadic boundary. -/
theorem iUnion_dyadicShell : (⋃ m, dyadicShell m) = univ := by
  classical
  apply Set.eq_univ_of_forall
  intro ξ
  have h : ∃ m : ℕ, ‖ξ‖ < (2 : ℝ) ^ m := pow_unbounded_of_one_lt _ (by norm_num)
  have hup := Nat.find_spec h
  apply Set.mem_iUnion.mpr
  match hm : Nat.find h with
  | 0 => exact ⟨0, mem_dyadicShell_zero.mpr (by simpa only [hm, pow_zero] using hup)⟩
  | n + 1 =>
      refine ⟨n + 1, mem_dyadicShell_succ.mpr ⟨?_, ?_⟩⟩
      · exact le_of_not_gt (Nat.find_min h (by omega : n < Nat.find h))
      · simpa only [hm] using hup

/-- The nonnegative integral is exactly the sum of its shell restrictions. -/
theorem lintegral_eq_tsum_dyadicShell (g : Space → ℝ≥0∞) (μ : Measure Space) :
    (∫⁻ ξ, g ξ ∂μ) = ∑' m, ∫⁻ ξ in dyadicShell m, g ξ ∂μ := by
  simpa only [iUnion_dyadicShell, Measure.restrict_univ] using
    (lintegral_iUnion (μ := μ) measurableSet_dyadicShell
      pairwise_disjoint_dyadicShell g)

/-- The partial sums of the shell integrals converge to the full nonnegative integral. -/
theorem tendsto_sum_dyadicShell (g : Space → ℝ≥0∞) (μ : Measure Space) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, ∫⁻ ξ in dyadicShell m, g ξ ∂μ)
      atTop (𝓝 (∫⁻ ξ, g ξ ∂μ)) := by
  rw [lintegral_eq_tsum_dyadicShell g μ]
  exact ENNReal.tendsto_nat_tsum _

/-- The unweighted squared Fourier-side mass on a sharp shell, with Lebesgue measure. -/
@[expose] noncomputable def dyadicShellMass (f : Space → ℂ) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ in dyadicShell m, ENNReal.ofReal (‖f ξ‖ ^ 2)

/-- The shell mass is the squared mass of the sharp frequency restriction. -/
theorem dyadicShellMass_eq_lintegral_indicator (f : Space → ℂ) (m : ℕ) :
    dyadicShellMass f m =
      ∫⁻ ξ, ENNReal.ofReal (‖(dyadicShell m).indicator f ξ‖ ^ 2) := by
  rw [dyadicShellMass, ← lintegral_indicator (measurableSet_dyadicShell m)]
  apply congrArg (lintegral volume)
  funext ξ
  by_cases h : ξ ∈ dyadicShell m
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp

/-- The squared Sobolev norm of a Fourier-side function, expressed as a nonnegative integral. -/
@[expose] noncomputable def fourierSobolevEnergy (s : ℤ) (f : Space → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ENNReal.ofReal (‖f ξ‖ ^ 2)

/-- The discrete squared Sobolev norm, using the dyadic weights at each outer shell radius. -/
@[expose] noncomputable def dyadicSobolevEnergy (s : ℤ) (f : Space → ℂ) : ℝ≥0∞ :=
  ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 * s)) * dyadicShellMass f m

private theorem sq_eLpNorm_eq_lintegral {g : Space → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume ^ (2 : ℕ) = ∫⁻ ξ, ENNReal.ofReal (‖g ξ‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two,
    ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)] using h

/-- The mass of a sharp shell is the square of the Mathlib extended `L²` norm
of the function restricted to that shell by its indicator. -/
theorem dyadicShellMass_eq_sq_eLpNorm_indicator {f : Space → ℂ} (hf : Measurable f) (m : ℕ) :
    dyadicShellMass f m = eLpNorm ((dyadicShell m).indicator f) 2 volume ^ (2 : ℕ) := by
  rw [dyadicShellMass_eq_lintegral_indicator,
    sq_eLpNorm_eq_lintegral (hf.indicator (measurableSet_dyadicShell m)).aestronglyMeasurable]

/-- The Fourier-side Sobolev energy is the square of the Mathlib extended `L²`
norm after multiplication by the square root of the energy weight. -/
theorem fourierSobolevEnergy_eq_sq_eLpNorm (s : ℤ) {f : Space → ℂ} (hf : Measurable f) :
    fourierSobolevEnergy s f =
      eLpNorm (fun ξ => Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s) • f ξ) 2 volume ^ (2 : ℕ) := by
  have hbase : Continuous (fun ξ : Space => (1 : ℝ) + ‖ξ‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  have hw := hbase.zpow₀ s (fun ξ => Or.inl (ne_of_gt (by positivity)))
  have hg : AEStronglyMeasurable (fun ξ => Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s) • f ξ) volume :=
    (hw.sqrt.measurable.smul hf).aestronglyMeasurable
  rw [fourierSobolevEnergy, sq_eLpNorm_eq_lintegral hg]
  apply congrArg (lintegral volume)
  funext ξ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity)]

private theorem dyadic_square_bounds {m : ℕ} {ξ : Space} (hξ : ξ ∈ dyadicShell m) :
    ((2 : ℝ) ^ m) ^ 2 ≤ 4 * (1 + ‖ξ‖ ^ 2) ∧
      1 + ‖ξ‖ ^ 2 ≤ 4 * ((2 : ℝ) ^ m) ^ 2 := by
  have hhigh := pow_le_pow_left₀ (norm_nonneg _) (norm_lt_dyadicShell hξ).le 2
  have hone : 1 ≤ ((2 : ℝ) ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine ⟨?_, by linarith only [hhigh, hone]⟩
  cases m with
  | zero =>
      simp only [pow_zero, one_pow]
      nlinarith only [sq_nonneg ‖ξ‖]
  | succ n =>
      have hlo := pow_le_pow_left₀ (by positivity)
        (mem_dyadicShell_succ.mp hξ).1 2
      rw [pow_succ (2 : ℝ) n, mul_pow]
      norm_num
      linarith only [hlo]

private theorem zpow_le_four_pow_natAbs_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ 4 * b) (hba : b ≤ 4 * a) (s : ℤ) :
    a ^ s ≤ (4 : ℝ) ^ s.natAbs * b ^ s := by
  cases s with
  | ofNat n =>
      change a ^ (n : ℤ) ≤ (4 : ℝ) ^ n * b ^ (n : ℤ)
      rw [zpow_natCast, zpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ ha.le hab n
  | negSucc n =>
      simp only [Int.natAbs_negSucc, zpow_negSucc]
      rw [← one_div, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (pow_pos ha _) (pow_pos hb _)).2
      rw [one_mul, ← mul_pow]
      exact pow_le_pow_left₀ hb.le hba _

/-- The Sobolev weight and the discrete weight bound each other on every shell,
with uniform constant four to the absolute value of the order. -/
theorem dyadic_sobolev_weight_comparable (s : ℤ) {m : ℕ} {ξ : Space}
    (hξ : ξ ∈ dyadicShell m) :
    ((2 : ℝ) ^ m) ^ (2 * s) ≤ (4 : ℝ) ^ s.natAbs * (1 + ‖ξ‖ ^ 2) ^ s ∧
      (1 + ‖ξ‖ ^ 2) ^ s ≤ (4 : ℝ) ^ s.natAbs * ((2 : ℝ) ^ m) ^ (2 * s) := by
  obtain ⟨hlo, hhi⟩ := dyadic_square_bounds hξ
  rw [zpow_mul, show ((2 : ℝ) ^ m) ^ (2 : ℤ) = ((2 : ℝ) ^ m) ^ (2 : ℕ) from
    zpow_natCast _ 2]
  exact ⟨zpow_le_four_pow_natAbs_mul (by positivity) (by positivity) hlo hhi s,
    zpow_le_four_pow_natAbs_mul (by positivity) (by positivity) hhi hlo s⟩

private theorem dyadic_sobolev_energy_bounds (s : ℤ) (f : Space → ℂ) :
    dyadicSobolevEnergy s f ≤ ENNReal.ofReal ((4 : ℝ) ^ s.natAbs) * fourierSobolevEnergy s f ∧
      fourierSobolevEnergy s f ≤ ENNReal.ofReal ((4 : ℝ) ^ s.natAbs) * dyadicSobolevEnergy s f := by
  let w (ξ : Space) := ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)
  let v (m : ℕ) := ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 * s))
  let g (ξ : Space) := ENNReal.ofReal (‖f ξ‖ ^ 2)
  let C := ENNReal.ofReal ((4 : ℝ) ^ s.natAbs)
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hv (m : ℕ) : v m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hweight (m : ℕ) (ξ : Space) (hξ : ξ ∈ dyadicShell m) :
      v m ≤ C * w ξ ∧ w ξ ≤ C * v m := by
    obtain ⟨hlo, hhi⟩ := dyadic_sobolev_weight_comparable s hξ
    dsimp only [v, C, w]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ⟨ENNReal.ofReal_le_ofReal hlo, ENNReal.ofReal_le_ofReal hhi⟩
  change (∑' m, v m * ∫⁻ ξ in dyadicShell m, g ξ) ≤
      C * ∫⁻ ξ, w ξ * g ξ ∧
    (∫⁻ ξ, w ξ * g ξ) ≤ C * ∑' m, v m * ∫⁻ ξ in dyadicShell m, g ξ
  rw [lintegral_eq_tsum_dyadicShell (fun ξ => w ξ * g ξ) volume]
  simp only [← ENNReal.tsum_mul_left]
  constructor <;> apply tsum_le_tsum <;> intro m
  · change v m * (∫⁻ ξ in dyadicShell m, g ξ) ≤ C * ∫⁻ ξ in dyadicShell m, w ξ * g ξ
    rw [← lintegral_const_mul' (v m) g (hv m),
      ← lintegral_const_mul' C (fun ξ => w ξ * g ξ) hC]
    exact setLIntegral_mono' (measurableSet_dyadicShell m) fun ξ hξ => by
      rw [← mul_assoc]
      exact mul_le_mul_left (hweight m ξ hξ).1 _
  · change (∫⁻ ξ in dyadicShell m, w ξ * g ξ) ≤ C * (v m * ∫⁻ ξ in dyadicShell m, g ξ)
    rw [← lintegral_const_mul' (v m) g (hv m),
      ← lintegral_const_mul' C (fun ξ => v m * g ξ) hC]
    exact setLIntegral_mono' (measurableSet_dyadicShell m) fun ξ hξ => by
      rw [← mul_assoc]
      exact mul_le_mul_left (hweight m ξ hξ).2 _

/-- The Fourier-side Sobolev energy lies between the discrete energy times
the reciprocal of the comparison constant and the discrete energy times that constant. -/
theorem fourierSobolevEnergy_comparable (s : ℤ) (f : Space → ℂ) :
    (ENNReal.ofReal ((4 : ℝ) ^ s.natAbs))⁻¹ * dyadicSobolevEnergy s f ≤
      fourierSobolevEnergy s f ∧
    fourierSobolevEnergy s f ≤ ENNReal.ofReal ((4 : ℝ) ^ s.natAbs) * dyadicSobolevEnergy s f := by
  obtain ⟨hlo, hhi⟩ := dyadic_sobolev_energy_bounds s f
  exact ⟨(ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top).2 hlo, hhi⟩

/-- The continuous and dyadic energies are finite for exactly the same Fourier-side functions. -/
theorem fourierSobolevEnergy_lt_top_iff (s : ℤ) (f : Space → ℂ) :
    fourierSobolevEnergy s f < ⊤ ↔ dyadicSobolevEnergy s f < ⊤ := by
  obtain ⟨hlo, hhi⟩ := dyadic_sobolev_energy_bounds s f
  exact ⟨fun h => hlo.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h => hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

/-- Finite sums of the dyadically weighted shell masses converge to the discrete energy,
with the limit taken in the extended nonnegative reals. -/
theorem tendsto_sum_dyadicSobolevEnergy (s : ℤ) (f : Space → ℂ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N,
      ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 * s)) * dyadicShellMass f m)
      atTop (𝓝 (dyadicSobolevEnergy s f)) :=
  ENNReal.tendsto_nat_tsum _

/-- At finite Sobolev energy, the weighted shell masses also sum in the real numbers. -/
theorem hasSum_toReal_dyadicSobolevEnergy (s : ℤ) (f : Space → ℂ)
    (h : fourierSobolevEnergy s f < ⊤) :
    HasSum (fun m : ℕ => (ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 * s)) * dyadicShellMass f m).toReal)
      (dyadicSobolevEnergy s f).toReal := by
  have hfinite := ((fourierSobolevEnergy_lt_top_iff s f).mp h).ne
  rw [dyadicSobolevEnergy, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfinite)]
  exact ENNReal.hasSum_toReal hfinite

end NLW
