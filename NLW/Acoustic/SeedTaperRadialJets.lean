module

public import NLW.Acoustic.SeedTaperHistory
import all NLW.Acoustic.OddExponentParameter
import all NLW.Radial.Asymptotic
import NLW.Acoustic.SeedWaveCoefficient
import NLW.Angular.InwardRadialReplacement
import NLW.Radial.LogDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial background near `κ = 1`

Section 3.2, (3.10). On `1/2 ≤ κ ≤ 2` the function `κ R_b - 1` is, for `L₀ > 0`, `O(ε²)` with every
fixed number of derivatives, with constants for the whole range of `ε` of a history and for every
odd exponent in the window. For small `ε` this is the expansion. For the other values of `ε` there
are finitely many exponents, and compactness applies.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The radial velocity `R_b` of a history as a function of `κ`. -/
@[expose] def SeedTaperHistory.radialVelocity {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ}
    {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) (κ : ℝ) : ℝ :=
  radialRatio u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) (H.slope u)
    (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) κ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The relative deviation of the radial slope from the light cone. -/
private def slopeDefect (α : ℝ) (ξ : ℝ) : ℝ := (1 - H.radialSlope α ξ) / α - 1

private theorem ratio_eq (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) {κ : ℝ} (hκ : 0 < κ) :
    κ * H.radialVelocity u κ - 1 =
      H.slopeDefect u.alpha (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) κ) := by
  have hα := (H.scales u).alpha_pos
  have hL : 0 < u.eps ^ 2 * seedTaperEll N Λ aStar := mul_pos (pow_pos u.eps_pos 2) hℓ
  unfold radialVelocity radialRatio slopeDefect slope
  rw [radialKappa_radialXi hα hL hκ]
  field_simp

private theorem logDeriv_eq (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) (j : ℕ) {κ : ℝ}
    (hκ : 0 < κ) : radialLogDeriv j (fun k ↦ k * H.radialVelocity u k - 1) κ =
      (-1 / 2 : ℝ) ^ j * iteratedDeriv j (H.slopeDefect u.alpha)
        (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) κ) := by
  have hα := (H.scales u).alpha_pos
  have hL : 0 < u.eps ^ 2 * seedTaperEll N Λ aStar := mul_pos (pow_pos u.eps_pos 2) hℓ
  have hg : ContDiff ℝ ∞ (H.slopeDefect u.alpha) :=
    ((contDiff_const.sub (H.slope_smooth u).1).div_const _).sub contDiff_const
  rw [← radial_log_deriv_comp_radial_xi j hα hL hg hκ]
  -- The scaled derivatives depend on the germ.
  have key : ∀ j, ∀ x > 0, radialLogDeriv j (fun k ↦ k * H.radialVelocity u k - 1) x =
      radialLogDeriv j (fun k ↦ H.slopeDefect u.alpha
        (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) k)) x := by
    intro j
    induction j with
    | zero => exact fun x hx ↦ H.ratio_eq hℓ u hx
    | succ j ih =>
      intro x hx
      rw [radial_log_deriv_succ, radial_log_deriv_succ]
      have h1 : radialLogDeriv j (fun k ↦ k * H.radialVelocity u k - 1) =ᶠ[𝓝 x]
          radialLogDeriv j (fun k ↦ H.slopeDefect u.alpha
            (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) k)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using ih y hy
      rw [h1.deriv_eq]
  exact key j κ hκ

/-- Compactness: the bounds away from `ε = 0`. -/
private theorem exists_bound_away (hℓ : 0 < seedTaperEll N Λ aStar) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ u : H.Index, δ ≤ u.eps → ∀ κ ∈ Icc (1 / 2 : ℝ) 2,
      |radialLogDeriv j (fun k ↦ k * H.radialVelocity u k - 1) κ| ≤ C := by
  let ℓ := seedTaperEll N Λ aStar
  obtain ⟨M, hM⟩ := exists_nat_ge (2 + 2 * ℓ * Real.exp (1 / δ))
  have hexp (u : H.Index) (hu : δ ≤ u.eps) : u.exponent ≤ M := by
    have h1 := (abs_le.mp u.abs_exponent_sub_le).2
    have h2 : oddExponentParameter ℓ u.eps ≤ 1 + 2 * ℓ * Real.exp (1 / δ) := by
      unfold oddExponentParameter
      have h3 : Real.exp (1 / u.eps) ≤ Real.exp (1 / δ) :=
        Real.exp_le_exp.mpr (one_div_le_one_div_of_le hδ hu)
      have h4 : u.eps ^ 2 ≤ 1 := pow_le_one₀ u.eps_pos.le (H.scales u).eps_le_one
      have h5 : u.eps ^ 2 * ℓ * Real.exp (1 / u.eps) ≤ 1 * ℓ * Real.exp (1 / δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h4 hℓ.le) h3 (Real.exp_pos _).le (by positivity)
      linarith only [h5]
    exact Nat.cast_le.mp ((show (u.exponent : ℝ) ≤ _ by linarith only [h1, h2]).trans hM)
  -- The range of the logarithmic radius.
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  let X := (|Real.log ℓ| + |Real.log (δ ^ 2 * ℓ / M)|) / 2
  have hξ (u : H.Index) (hu : δ ≤ u.eps) (κ : ℝ) (hκ : κ ∈ Icc (1 / 2 : ℝ) 2) :
      radialXi u.alpha (u.eps ^ 2 * ℓ) κ ∈ Icc (-X) X := by
    have hα := (H.scales u).alpha_pos
    have hκ0 : 0 < κ := lt_of_lt_of_le (by norm_num) hκ.1
    have hp : (5 : ℝ) < u.exponent := Nat.cast_lt.mpr (H.scales u).five_lt
    have hαlow : 2 / (M : ℝ) ≤ u.alpha := by
      refine div_le_div_of_nonneg_left two_pos.le (by linarith only [hp]) ?_
      have h1 : (u.exponent : ℝ) ≤ M := Nat.cast_le.mpr (hexp u hu)
      linarith only [h1]
    have hs : 0 < u.alpha * (u.eps ^ 2 * ℓ) * κ := by
      have := u.eps_pos
      positivity
    have hup : u.alpha * (u.eps ^ 2 * ℓ) * κ ≤ ℓ := by
      have h1 : u.eps ^ 2 ≤ 1 := pow_le_one₀ u.eps_pos.le (H.scales u).eps_le_one
      have h2 : u.alpha * (u.eps ^ 2 * ℓ) ≤ 1 / 2 * (1 * ℓ) :=
        mul_le_mul (H.scales u).alpha_lt.le (mul_le_mul_of_nonneg_right h1 hℓ.le)
          (by positivity) (by norm_num)
      calc _ ≤ 1 / 2 * (1 * ℓ) * 2 := mul_le_mul h2 hκ.2 hκ0.le (by positivity)
        _ = ℓ := by ring
    have hlow : δ ^ 2 * ℓ / M ≤ u.alpha * (u.eps ^ 2 * ℓ) * κ := by
      have h1 : δ ^ 2 ≤ u.eps ^ 2 := pow_le_pow_left₀ hδ.le hu 2
      calc δ ^ 2 * ℓ / M = 2 / M * (δ ^ 2 * ℓ) * (1 / 2) := by ring
        _ ≤ u.alpha * (u.eps ^ 2 * ℓ) * κ :=
          mul_le_mul (mul_le_mul hαlow (mul_le_mul_of_nonneg_right h1 hℓ.le) (by positivity)
            hα.le) hκ.1 (by norm_num) (by positivity)
    have h1 := Real.log_le_log hs hup
    have h2 := Real.log_le_log (div_pos (mul_pos (pow_pos hδ 2) hℓ) hM0) hlow
    have h3 := le_abs_self (Real.log ℓ)
    have h4 := neg_abs_le (Real.log (δ ^ 2 * ℓ / M))
    have h5 := abs_nonneg (Real.log ℓ)
    have h6 := abs_nonneg (Real.log (δ ^ 2 * ℓ / M))
    unfold radialXi
    rw [one_div, Real.log_inv]
    constructor
    · change -((|Real.log ℓ| + |Real.log (δ ^ 2 * ℓ / M)|) / 2) ≤ _
      linarith only [h1, h3, h6]
    · change _ ≤ (|Real.log ℓ| + |Real.log (δ ^ 2 * ℓ / M)|) / 2
      linarith only [h2, h4, h5]
  -- One bound for each exponent.
  have hone (p : ℕ) : ∃ B ≥ (0 : ℝ), ∀ u : H.Index, u.exponent = p → ∀ ξ ∈ Icc (-X) X,
      |iteratedDeriv j (H.slopeDefect u.alpha) ξ| ≤ B := by
    by_cases h : ∃ u : H.Index, u.exponent = p
    · obtain ⟨u₀, hu₀⟩ := h
      have hg : ContDiff ℝ ∞ (H.slopeDefect u₀.alpha) :=
        ((contDiff_const.sub (H.slope_smooth u₀).1).div_const _).sub contDiff_const
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := -X) (b := X)).exists_bound_of_continuousOn
        (hg.continuous_iteratedDeriv j (by simp)).continuousOn
      refine ⟨max B 0, le_max_right _ _, fun u hu ξ hξ ↦ ?_⟩
      have h1 : u.alpha = u₀.alpha := by
        unfold SeedTaperIndex.alpha
        rw [hu, hu₀]
      rw [h1]
      exact (hB ξ hξ).trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun u hu ↦ (h ⟨u, hu⟩).elim⟩
  choose B hB hb using hone
  refine ⟨∑ p ∈ Finset.range (M + 1), B p, Finset.sum_nonneg fun p _ ↦ hB p,
    fun u hu κ hκ ↦ ?_⟩
  rw [H.logDeriv_eq hℓ u j (lt_of_lt_of_le (by norm_num) hκ.1), abs_mul, abs_pow]
  have h1 : |(-1 / 2 : ℝ)| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) (by norm_num [abs_of_neg])
  refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((hb _ u rfl _ (hξ u hu κ hκ)).trans ?_)
  exact Finset.single_le_sum (f := B) (fun p _ ↦ hB p)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hexp u hu)))

/-- The logarithmic derivatives of `κ R_b - 1` on `1/2 ≤ κ ≤ 2`. -/
private theorem exists_logDeriv_le (hℓ : 0 < seedTaperEll N Λ aStar) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u : H.Index, ∀ κ ∈ Icc (1 / 2 : ℝ) 2,
      |radialLogDeriv j (fun k ↦ k * H.radialVelocity u k - 1) κ| ≤ C * u.eps ^ 2 := by
  obtain ⟨C, hC, hev⟩ := exists_eventually_seed_wave_radial_log_jet j hℓ
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hev.and (tendsto_radialCut_atTop.eventually (eventually_ge_atTop 1)))
  obtain ⟨B, hB, hb⟩ := H.exists_bound_away hℓ j hδ
  have hδ0 : (0 : ℝ) < δ := hδ
  refine ⟨C * seedTaperEll N Λ aStar * 2 + B / δ ^ 2, by positivity, fun u κ hκ ↦ ?_⟩
  have he := u.eps_pos
  rcases lt_or_ge u.eps δ with hu | hu
  · obtain ⟨h1, hcut⟩ := hs ⟨he, hu⟩
    have h2 := h1 u.alpha (H.scales u).alpha_pos (H.scales u).alpha_lt (H.scales u).round
      (H.scales u).log_round (H.slope u) (H.slope_smooth u).1 (H.slope_ode u) (H.slope_compare u)
      κ ⟨hκ.1, by
        have h3 : 1 ≤ radialCut u.eps := hcut
        linarith only [hκ.2, h3]⟩
    refine h2.trans ?_
    have h3 : C * (u.eps ^ 2 * seedTaperEll N Λ aStar * κ) ≤
        C * (u.eps ^ 2 * seedTaperEll N Λ aStar * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ.2 (by positivity)) hC
    have h4 : 0 ≤ B / δ ^ 2 * u.eps ^ 2 := by positivity
    linarith only [h3, h4]
  · refine (hb u hu κ hκ).trans ?_
    have h1 : 1 ≤ u.eps ^ 2 / δ ^ 2 := by
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ hδ.le hu 2
    have h2 : B ≤ B * (u.eps ^ 2 / δ ^ 2) := le_mul_of_one_le_right hB h1
    have h3 : 0 ≤ C * seedTaperEll N Λ aStar * 2 * u.eps ^ 2 := by positivity
    calc B ≤ B * (u.eps ^ 2 / δ ^ 2) := h2
      _ = B / δ ^ 2 * u.eps ^ 2 := by ring
      _ ≤ _ := by linarith only [h3]

/-- Smoothness of `κ R_b - 1` on the positive half line. -/
theorem contDiffOn_radialVelocity (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) :
    ContDiffOn ℝ ∞ (H.radialVelocity u) (Ioi 0) := by
  have hα := (H.scales u).alpha_pos
  have hL : 0 < u.eps ^ 2 * seedTaperEll N Λ aStar := mul_pos (pow_pos u.eps_pos 2) hℓ
  have h1 := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1
    (contDiffOn_inwardRadialPotential hα hL (H.slope_smooth u).1)
  refine (h1.2.const_smul (2 : ℝ)).congr fun κ hκ ↦ ?_
  change H.radialVelocity u κ = 2 * deriv _ κ
  rw [(hasDerivAt_inwardRadialPotential hα hL (H.slope_smooth u).1 hκ).deriv]
  change _ = 2 * (H.radialVelocity u κ / 2)
  ring

/-- (3.10) near `κ = 1`: all derivatives of `κ R_b - 1` on `1/2 ≤ κ ≤ 2` are `O(ε²)`, uniformly over
the history. -/
theorem exists_radialVelocity_jet_le (hℓ : 0 < seedTaperEll N Λ aStar) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u : H.Index, ∀ κ ∈ Icc (1 / 2 : ℝ) 2,
      |iteratedDeriv n (fun k ↦ k * H.radialVelocity u k - 1) κ| ≤ C * u.eps ^ 2 := by
  choose B hB hb using H.exists_logDeriv_le hℓ
  obtain ⟨C, hC, hconv⟩ := exists_abs_iteratedDeriv_seed_le_of_log_jets n
  let S := ∑ j ∈ Finset.range (n + 1), B j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hB j
  refine ⟨2 ^ n * (C * S), by positivity, fun u κ hκ ↦ ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (by norm_num) hκ.1
  have he := u.eps_pos
  have h1 := hconv (f := fun k ↦ k * H.radialVelocity u k - 1) (κ := κ) (ε := κ)
    (B := S * u.eps ^ 2) ((contDiffOn_id.mul (H.contDiffOn_radialVelocity hℓ u)).sub
      contDiffOn_const) hκ0 hκ0.le le_rfl (by positivity) fun j hj ↦
        (hb j u κ hκ).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := B)
          (fun j _ ↦ hB j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (by positivity))
  rw [abs_mul, abs_of_pos (pow_pos hκ0 n)] at h1
  have h2 : 1 ≤ (2 * κ) ^ n := one_le_pow₀ (by linarith only [hκ.1])
  calc _ ≤ (2 * κ) ^ n * |iteratedDeriv n (fun k ↦ k * H.radialVelocity u k - 1) κ| :=
        le_mul_of_one_le_left (abs_nonneg _) h2
    _ = 2 ^ n * (κ ^ n * |iteratedDeriv n (fun k ↦ k * H.radialVelocity u k - 1) κ|) := by
        rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ n * (C * (S * u.eps ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ n * (C * S) * u.eps ^ 2 := by ring

end SeedTaperHistory

end NLW
