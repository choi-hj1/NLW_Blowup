module

public import NLW.Acoustic.VanishCloseBandSumEquipartition
public import NLW.Acoustic.VanishCloseHighFaceLimits

import all NLW.Acoustic.VanishCloseHighFaceLimits
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Equality of the two diagonal measures on `k = ∞`

(8.23) on the face `k = ∞`: the two diagonal measures of `Σ_𝐰`, averaged over the fast angle, are
equal there. The statement is proved here for all smooth functions on the face `k = ∞` of the
carrier, with the relative frequency `k̂` as a variable. No band sums are needed for it, because the
derivative of the pairing with `h Op_h(Q / k)` gains a power of the scale for a fixed smooth symbol.

* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.infiniteApprox_diagonal`: the field
  `diagonal` of `VanishCloseInfiniteBalances`, from the hypotheses on the coefficients and on the
  comparison metric.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.diagonal_measures_eq`: the two diagonal
  limit measures agree on the face `k = ∞`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)

include hS hc hB hEll

/-- The pairing of the extraction with `q diag (1, -1)` is the difference of the two diagonal
pairings of the probe `q`. -/
theorem re_vanishClosePairing_diagonal {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) (m : ℕ) :
    (S.vanishClosePairing (fun x ↦ ((q x : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1]) m).re =
      (Pair (S.bandSumProbe q m) (S.bandSumState m 0) (S.bandSumState m 0)).re -
        (Pair (S.bandSumProbe q m) (S.bandSumState m 1) (S.bandSumState m 1)).re := by
  let r : Fin 4 → WeylTestAmbient → ℝ := ![q, fun x ↦ -1 * q x, fun _ ↦ 0, fun _ ↦ 0]
  have hr (j : Fin 4) : ContDiff ℝ ∞ (r j) := by
    fin_cases j
    exacts [hq, contDiff_const.mul hq, contDiff_const, contDiff_const]
  have htr (x : WeylTestAmbient) (j : Fin 4) :
      Matrix.trace ((((q x : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1]) *
        weylPolarizationMatrix (Pi.single j 1)) = (r j x : ℂ) := by
    rw [trace_diagonal]
    fin_cases j
    · rfl
    · exact congrArg Complex.ofReal (neg_one_mul _).symm
    · rfl
    · rfl
  rw [VanishCloseBandSumCoefficients.re_vanishClosePairing_eq S hc hB hEll hS hr htr m,
    Fin.sum_univ_four]
  have hzero : S.bandSumProbe (fun _ ↦ 0) m = fun p ↦ 0 * S.bandSumProbe q m p := by
    funext p
    rw [S.bandSumProbe_eq, zero_mul, mul_zero, mul_zero]
  have hneg : S.bandSumProbe (fun x ↦ -1 * q x) m = fun p ↦ -1 * S.bandSumProbe q m p := by
    funext p
    rw [S.bandSumProbe_eq, S.bandSumProbe_eq q]
    ring
  have h₂ : S.bandSumProbe (r 2) m = fun p ↦ 0 * S.bandSumProbe q m p := hzero
  have h₃ : S.bandSumProbe (r 3) m = fun p ↦ 0 * S.bandSumProbe q m p := hzero
  have h₁ : S.bandSumProbe (r 1) m = fun p ↦ -1 * S.bandSumProbe q m p := hneg
  rw [h₁, h₂, h₃, vanishCloseBandSumPairing_symbol_const_mul (-1),
    vanishCloseBandSumPairing_symbol_const_mul 0, vanishCloseBandSumPairing_symbol_const_mul 0,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, zero_mul, zero_mul,
    add_zero, add_zero, neg_one_mul, ← sub_eq_add_neg]
  rfl

/-- (8.23) on the face `k = ∞`: the finite-scale statement behind the equality of the two diagonal
measures, the field `diagonal` of `VanishCloseInfiniteBalances`. It holds for every smooth function
on the carrier. The hypotheses concern the coefficients and the comparison metric. -/
theorem infiniteApprox_diagonal {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    S.VanishCloseInfiniteApprox fun x ↦
      ((q x.val : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1] := by
  obtain ⟨A₀, hA₀⟩ := (isCompact_weylPolynomialTestSet (outer + 1)
    (isCompact_closedBall (0 : Space) 1)).exists_bound_of_continuousOn hq.continuous.continuousOn
  let A := max A₀ 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  have hqA (x : WeylTestAmbient) (hx : x ∈ (Carrier outer)) : |q x| ≤ A :=
    (hA₀ x hx).trans (le_max_left _ _)
  obtain ⟨N, hN⟩ := hS.eventually_equipartition hc hB hEll
  refine ⟨A, fun η hη T ↦ ?_⟩
  -- the lower end of the magnitudes
  obtain ⟨R, hR₀, hRT, hRN⟩ : ∃ R > (0 : ℝ), T ≤ R ∧ N * (A / R ^ 2) ≤ η / 2 := by
    have h : Tendsto (fun R : ℝ ↦ N * (A / R ^ 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_pow_atTop (two_ne_zero (α := ℕ))).const_div_atTop A).const_mul N
    obtain ⟨R, h₁, h₂, h₃⟩ := ((h.eventually_le_const (half_pos hη)).and
      ((eventually_ge_atTop T).and (eventually_gt_atTop 0))).exists
    exact ⟨R, h₃, h₂, h₁⟩
  let u₀ := R / (1 + R)
  have hu₀ : u₀ < 1 := (div_lt_one (by linarith only [hR₀])).mpr (by linarith only)
  let θ (x : WeylTestAmbient) : ℝ := Real.smoothTransition ((x.2.2.2.1 - u₀) / (1 - u₀))
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp
    ((contDiff_snd.snd.snd.fst.sub contDiff_const).div_const _)
  have hθ₀ (x : WeylTestAmbient) (hx : x.2.2.2.1 ≤ u₀) : θ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith only [hx]) (by linarith only [hu₀]))
  have hθ₁ (x : WeylTestAmbient) (hx : x.2.2.2.1 = 1) : θ x = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [hx, div_self (by linarith only [hu₀] : (1 : ℝ) - u₀ ≠ 0)])
  let r (x : WeylTestAmbient) : ℝ := θ x * q x
  have hr : ContDiff ℝ ∞ r := hθ.mul hq
  have hrA (x : WeylTestAmbient) (hx : x ∈ (Carrier outer)) : |r x| ≤ A := by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hqA x hx)
  have hentry (z : ℝ) (i j : Fin 2) :
      ‖(((z : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1]) i j‖ ≤ |z| := by
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun x ↦ ((r x : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1], fun i j ↦ ?_,
    fun x _ hxf i j ↦ ?_, fun x _ hxf i j ↦ ⟨(hentry _ i j).trans (hrA _ x.property), fun hT ↦ ?_⟩, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const
  · have h : r x.val = q x.val := by
      have h₁ : x.val.2.2.2.1 = 1 := hxf
      simp only [r, hθ₁ _ h₁, one_mul]
    change ‖(((r x.val : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1]) i j -
      (((q x.val : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1]) i j‖ ≤ η
    rw [h, sub_self, norm_zero]
    exact hη.le
  · have hu : x.val.2.2.2.1 < 1 := hxf.2
    have hle : x.val.2.2.2.1 ≤ u₀ := by
      have h₁ : x.val.2.2.2.1 / (1 - x.val.2.2.2.1) ≤ R := hT.trans hRT
      rw [div_le_iff₀ (by linarith only [hu])] at h₁
      rw [le_div_iff₀ (by linarith only [hR₀])]
      linarith only [h₁]
    have hz : r x.val = 0 := by simp only [r, hθ₀ _ hle, zero_mul]
    simp only [hz, Complex.ofReal_zero, zero_smul, Matrix.zero_apply]
  · filter_upwards [hN hr hA hR₀ hrA (fun x hx ↦ by simp only [r, hθ₀ x hx, zero_mul]) (η / 2)
      (half_pos hη)] with m hm
    rw [hS.re_vanishClosePairing_diagonal hc hB hEll hr m]
    linarith only [hm, hRN]

/-- (8.23): the two diagonal limit measures of the failure sequence agree on the face `k = ∞`. -/
theorem diagonal_measures_eq :
    (S.μ 0).restrict (graphJoinInfiniteFrequencyFace outer) =
      (S.μ 1).restrict (graphJoinInfiniteFrequencyFace outer) :=
  S.diagonal_measures_eq_on_infiniteFace fun _ hq ↦ hS.infiniteApprox_diagonal hc hB hEll hq

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
