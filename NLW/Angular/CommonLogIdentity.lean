module

public import NLW.Angular.RadialLogPolynomial

import NLW.Radial.BranchDefect
import NLW.Radial.CoefficientWitness
import NLW.Radial.DefectPolynomial

/-! # Stationary logarithm of the common radial expansion

The uniform radial estimates and the stationary logarithm recurrence hold for
the same coefficient sequence. Coefficient extraction stabilizes in both the
radial polynomial and the finite logarithm.
-/

public section

open Filter Finset Polynomial Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- The Taylor truncation of the radial product in the scalar variable `L * κ`. -/
@[expose] noncomputable def radialSeriesPolynomial (c : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  ∑ i ∈ range (N + 1), monomial i (c i)

/-- Evaluating the scalar radial polynomial gives the truncation in the uniform estimates. -/
theorem eval_radialSeriesPolynomial (c : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    (radialSeriesPolynomial c N).eval t = radialTaylorValue c N t := by
  simp only [radialSeriesPolynomial, eval_finsetSum, eval_monomial, radialTaylorValue]

/-- Each coefficient through the truncation degree is the input coefficient. -/
theorem coeff_radialSeriesPolynomial (c : ℕ → ℝ) {N n : ℕ} (hn : n ≤ N) :
    (radialSeriesPolynomial c N).coeff n = c n := by
  rw [radialSeriesPolynomial, finsetSum_coeff,
    sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn))]
  · exact coeff_monomial_same n (c n)
  · intro i _ hi
    exact coeff_monomial_of_ne _ (Ne.symm hi)

/-- The stationary logarithm coefficient, extracted from the actual radial polynomial
through degree `n` and the finite logarithm through power `n + 1`. -/
@[expose] noncomputable def radialStationaryLogCoeff (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (profileLogPolynomial (n + 1) (radialSeriesPolynomial c n - 1)).coeff n

private theorem coeff_radial_log_eq_logCoeff {c : ℕ → ℝ} (hc : c 0 = 1)
    {N M n : ℕ} (hN : n ≤ N) (hM : n ≤ M) :
    (profileLogPolynomial M (radialSeriesPolynomial c N - 1)).coeff n =
      logCoeff (1 : ℝ) (fun j => if j = 0 then 0 else c j) n := by
  apply coeff_profileLogPolynomial hM (1 : ℝ) _ (ite_eq_left rfl)
  intro j hj
  rw [coeff_sub, coeff_radialSeriesPolynomial c (hj.trans hN), coeff_one, one_mul]
  by_cases hj₀ : j = 0
  · subst j
    rw [hc, ite_eq_left rfl, sub_self, ite_eq_left rfl]
  · rw [ite_eq_right hj₀, ite_eq_right hj₀, sub_zero]

/-- The scalar logarithm coefficient agrees with extraction at any radial polynomial
and logarithm cutoffs at least as large as the degree being extracted. -/
theorem coeff_profileLogPolynomial_radialSeriesPolynomial {c : ℕ → ℝ} (hc : c 0 = 1)
    {N M n : ℕ} (hN : n ≤ N) (hM : n ≤ M) :
    (profileLogPolynomial M (radialSeriesPolynomial c N - 1)).coeff n =
      radialStationaryLogCoeff c n :=
  (coeff_radial_log_eq_logCoeff hc hN hM).trans
    (coeff_radial_log_eq_logCoeff hc le_rfl (Nat.le_succ n)).symm

/-- The stationary logarithm has zero constant and linear coefficients. -/
theorem radialStationaryLogCoeff_eq_zero_of_lt_two {c : ℕ → ℝ} (hc : c 0 = 1)
    {n : ℕ} (hn : n < 2) : radialStationaryLogCoeff c n = 0 :=
  (coeff_radial_log_eq_logCoeff hc le_rfl (Nat.le_succ n)).trans
    (logCoeff_eq_zero_of_lt_two (1 : ℝ) _ hn)

/-- A single radial coefficient sequence gives all the uniform differentiated
and undifferentiated estimates and satisfies the stationary logarithm recurrence. -/
theorem exists_common_radial_series_with_log_identity :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ c 1 = 2 ∧
      (∀ m j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ℓ k₀ : ℝ, 0 < ℓ → 0 < k₀ →
          ∀ᶠ ε : ℝ in 𝓝[>] 0,
            let L := ε ^ 2 * ℓ
            ∀ α : ℝ, 0 < α → α < 1 / 2 →
              |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
              |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
              ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
                (∀ t : ℝ, 0 < t →
                  DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
                    ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                      2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
                (∀ t : ℝ, 0 < t →
                  (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
                ∀ κ ∈ Icc k₀ (8 * radialCut ε),
                  let f := fun k => k * radialRatio α L v (radialXi α L k) -
                    radialTaylorValue c j (L * k)
                  |radialLogDeriv m f κ| ≤ C * (L * κ) ^ (j + 1) ∧
                    |f κ| ≤ C * (L * κ) ^ (j + 1)) ∧
      ∀ n : ℕ, 0 < n →
        (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0) := by
  obtain ⟨c, hc₀, hc₁, hest, hbranch⟩ := exists_common_radial_series_with_taylor_coefficients
  refine ⟨c, hc₀, hc₁, hest, ?_⟩
  intro n hn
  obtain ⟨r, hr, z, hz₀, hz, hfix, hcoeff⟩ := hbranch n
  have hmem : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hzn : ContDiffAt ℝ ((n : ℕ∞ω) + 1) z 0 := by
    simpa only [Nat.cast_succ] using
      contDiffAt_infty.mp (hz.contDiffAt (isOpen_Ioo.mem_nhds hmem)) (n + 1)
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℝ), z t = radialSeries n t (z t) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun _ ht =>
      (hfix _ (abs_lt.mpr ht)).2.1
  have hP : radialSeriesPolynomial c n = radialDefectTaylorPolynomial n z := by
    rw [radialSeriesPolynomial, radialDefectTaylorPolynomial]
    apply sum_congr rfl
    intro i hi
    rw [hcoeff i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hE : ∀ i ≤ n,
      ((radialSeriesPolynomial c n - 1) *
        (radialSeriesPolynomial c n - X * (radialSeriesPolynomial c n).derivative) -
        2 * X * radialSeriesPolynomial c n).coeff i = 0 := by
    rw [hP]
    intro i hi
    exact coeff_radialDefectTaylorPolynomial_defect_eq_zero hzn
      (fun _ hm => iteratedDeriv_radialSeries_branch_defect_eq_zero n hz₀ hzn hlocal hm) hi
  have hP₀ : (radialSeriesPolynomial c n).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_radialSeriesPolynomial c (Nat.zero_le n), hc₀]
  simpa only [radialStationaryLogCoeff, coeff_radialSeriesPolynomial c le_rfl] using
    mul_coeff_radialLogPolynomial hP₀ hE hn le_rfl

end NLW
