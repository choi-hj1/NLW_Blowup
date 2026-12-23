module

public import NLW.Oscillator.GapLowWidth

import NLW.Oscillator.HighScatter
import NLW.Oscillator.HillComplex
import NLW.Oscillator.PulseUniform
import NLW.Oscillator.TransferLemma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform localization of the oscillator gap centers

At high frequency the transmitted coefficient approaches one. Together with
the phase derivative estimate this bounds the continuous phase on the entire
positive axis and localizes every gap center relative to its integer phase label.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace NLW

/-- Comparison with the free wave bounds the distance of the actual transmitted
coefficient from one by an absolute constant divided by the scaled frequency. -/
theorem exists_norm_pulse_transferA_sub_one_le :
    ∃ D > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
      let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
        hP hv hP₀ hv₀ hleast
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
      ∀ u ≥ 1, ‖transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2) - 1‖ ≤ D / u := by
  obtain ⟨M, hM, hmass⟩ := exists_integral_weighted_abs_truncatedScaledPotential_le 0
  refine ⟨M * Real.exp M, mul_pos hM (Real.exp_pos _), ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc u hu
  let L := Real.pi * η / 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hLR : -L ≤ L := by linarith only [hL]
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  let W := truncatedScaledPotential p P η
  let hW : Continuous W :=
    continuous_truncatedScaledPotential_of_endpoint_zeros hp₁ hη hPc hends.1 hends.2
  let Y := hillComplexCoeffs u hW (-L)
  obtain ⟨hi, hm, _⟩ := hmass hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hmass' : (∫ t in -L..L, |W t|) ≤ M := by
    rw [intervalIntegral.integral_of_le hLR]
    exact (setIntegral_le_integral
      (by simpa only [pow_zero, one_mul] using hi : Integrable fun t => |W t|)
      (ae_of_all _ fun t => abs_nonneg (W t))).trans
      (by simpa only [pow_zero, one_mul] using hm)
  have hY (t : ℝ) : HasDerivAt Y (freeCoeffGenerator W u t (Y t)) t :=
    hasDerivAt_hillComplexCoeffs hW hu₀.ne'
  have hfree (t : ℝ) : HasDerivAt (fun _ : ℝ => ((1, 0) : ℂ × ℂ))
      (freeCoeffGenerator 0 u t (1, 0)) t := by
    rw [freeCoeffGenerator_apply]

    simpa only [Pi.zero_apply, Complex.ofReal_zero, zero_div,
      zero_mul, neg_zero, Prod.mk_zero_zero] using (hasDerivAt_const t ((1, 0) : ℂ × ℂ))
  have hcomp := norm_sub_le_mul_exp_integral_of_hasDerivAt_freeCoeffGenerator
    (W := W) (Z := 0) hu₀ hW.continuousOn continuous_zero.continuousOn
    (continuous_iff_continuousAt.mpr fun t => (hY t).continuousAt).continuousOn
    continuous_const.continuousOn (fun t _ => hY t) (fun t _ => hfree t)
    (show L ∈ Icc (-L) L from ⟨hLR, le_rfl⟩)
  have hin : Y (-L) = (1, 0) := hill_complex_coeffs_initial hW hu₀.ne'
  simp only [hin, sub_self, norm_zero, Prod.norm_def, norm_one, max_eq_left zero_le_one,
    Pi.zero_apply, abs_zero, intervalIntegral.integral_zero, zero_div, Real.exp_zero, mul_one,
    sub_zero, zero_add, one_mul] at hcomp
  have hout : (Y L).1 = transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2) :=
    congrArg Prod.fst (hill_complex_coeffs_eq_transfer hW hu₀.ne')
  have hA : 0 ≤ M / u :=
    div_nonneg hM.le hu₀.le
  rw [← hout]
  calc
    ‖(Y L).1 - 1‖ ≤ ‖Y L - ((1, 0) : ℂ × ℂ)‖ := norm_fst_le (Y L - ((1, 0) : ℂ × ℂ))
    _ ≤ ((∫ t in -L..L, |W t|) / u) * Real.exp ((∫ t in -L..L, |W t|) / u) := hcomp
    _ ≤ (M / u) * Real.exp M := mul_le_mul (div_le_div_of_nonneg_right hmass' hu₀.le)
      (Real.exp_le_exp.mpr ((div_le_self hM.le hu).trans' (div_le_div_of_nonneg_right hmass' hu₀.le)))
      (Real.exp_pos _).le hA
    _ = M * Real.exp M / u := by ring

private theorem abs_phaseArgument_sub_pi_le {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0)
    {C : ℝ} (hamp : ∀ u ≥ 0, 1 ≤ ‖A u‖) (hbound : ∀ u ≥ 0, ‖deriv A u‖ ≤ C)
    {u : ℝ} (hu : 0 ≤ u) :
    |phaseArgument A u - Real.pi| ≤ C * u := by
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hasDerivAt_phaseArgument hA hnz t).differentiableAt)
    (fun t ht => (abs_deriv_phaseArgument_le hA hnz (hamp t ht)).trans (hbound t ht))
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu
  simpa only [phaseArgument_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu] using h

private theorem abs_sub_lt_pi_of_cos_pos {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hpos : ∀ x ∈ Icc a b, 0 < Real.cos (f x)) :
    |f b - f a| < Real.pi := by
  rw [abs_lt]
  constructor
  · by_contra! h
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf.continuousOn
      (show f a - Real.pi ∈ Icc (f b) (f a) from
        ⟨by linarith only [h], sub_le_self _ Real.pi_pos.le⟩)
    have hc := hpos x hx
    rw [hfx, sub_eq_add_neg, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi,
      Real.sin_pi, neg_zero, mul_zero, sub_zero, mul_neg, mul_one] at hc
    linarith only [hc, hpos a ⟨le_rfl, hab⟩]
  · by_contra! h
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf.continuousOn
      (show f a + Real.pi ∈ Icc (f a) (f b) from
        ⟨le_add_of_nonneg_right Real.pi_pos.le, by linarith only [h]⟩)
    have hc := hpos x hx
    rw [hfx, Real.cos_add_pi] at hc
    linarith only [hc, hpos a ⟨le_rfl, hab⟩]

private theorem abs_phaseArgument_sub_pi_le_of_near_one {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) (hzero : A 0 = -1)
    {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hamp : ∀ u ≥ 0, 1 ≤ ‖A u‖) (hbound : ∀ u ≥ 0, ‖deriv A u‖ ≤ C)
    (hnear : ∀ u ≥ U, ‖A u - 1‖ < 1) {u : ℝ} (hu : 0 ≤ u) :
    |phaseArgument A u - Real.pi| ≤ C * U + Real.pi := by
  by_cases h : u ≤ U
  · exact (abs_phaseArgument_sub_pi_le hA hnz hamp hbound hu).trans
      ((mul_le_mul_of_nonneg_left h hC).trans (le_add_of_nonneg_right Real.pi_pos.le))
  have hUU := le_of_lt (lt_of_not_ge h)
  have hcos (x : ℝ) (hx : x ∈ Icc U u) : 0 < Real.cos (phaseArgument A x) := by
    have hre := (Complex.abs_re_le_norm (A x - 1)).trans_lt (hnear x hx.1)
    rw [Complex.sub_re, Complex.one_re] at hre
    have hre' : 0 < (A x).re := by linarith only [(abs_lt.mp hre).1]
    rw [← Complex.exp_ofReal_mul_I_re, exp_phaseArgument_eq_div_norm hA hnz hzero,
      Complex.div_ofReal_re]
    exact div_pos hre' (zero_lt_one.trans_le (hamp x (hU.trans hx.1)))
  have htail := abs_sub_lt_pi_of_cos_pos hUU
    (contDiff_phaseArgument hA hnz).continuous hcos
  calc
    |phaseArgument A u - Real.pi| ≤
        |phaseArgument A u - phaseArgument A U| + |phaseArgument A U - Real.pi| :=
      abs_sub_le _ _ _
    _ ≤ C * U + Real.pi := by
      linarith only [htail, abs_phaseArgument_sub_pi_le hA hnz hamp hbound hU]

/-- Every nonnegative frequency of the normalized oscillator lies within a
uniform distance of its phase index minus one. On a fixed scaled band
`k ≤ L * η`, the bound improves to `C * L / π`. Neither bound requires a
lower threshold on the scale. -/
theorem exists_pulse_gap_index_localization :
    ∃ C > (0 : ℝ), ∃ U ≥ (1 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
      let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
        hP hv hP₀ hv₀ hleast
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
      let A := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
      let F := fun k => k + phaseArgument A (k / η) / Real.pi
      ∀ k ≥ 0, |F k - (k + 1)| ≤ min (C * (k / η) / Real.pi) (C * U / Real.pi + 1) := by
  obtain ⟨C, _, _, hC, _, _, htransfer⟩ := exists_pulse_hill_transfer_bounds
  obtain ⟨D, hD, hhigh⟩ := exists_norm_pulse_transferA_sub_one_le
  let U := max 1 (2 * D)
  have hU : 1 ≤ U := le_max_left _ _
  refine ⟨C, hC, U, hU, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc A F k hk
  obtain ⟨hA, hzero, hamp⟩ :=
    contDiff_one_pulse_transferA_and_one_le_norm hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hnz (u : ℝ) : A u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hamp u))
  have hbound (u : ℝ) (hu : 0 ≤ u) : ‖deriv A u‖ ≤ C :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((htransfer hp hp₃ hη hscale hP hv hP₀ hv₀ hleast).2.2.2.2.1 u hu)
  have hnear (u : ℝ) (hu : U ≤ u) : ‖A u - 1‖ < 1 := by
    have hDu : 2 * D ≤ u := (le_max_right _ _).trans hu
    have hu₀ := zero_lt_one.trans_le (hU.trans hu)
    have hhalf : D / u ≤ 1 / 2 := (div_le_iff₀ hu₀).2 (by linarith only [hDu])
    exact (hhigh hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u (hU.trans hu)).trans_lt
      (hhalf.trans_lt (by norm_num))
  have heq : F k - (k + 1) = (phaseArgument A (k / η) - Real.pi) / Real.pi := by
    change k + phaseArgument A (k / η) / Real.pi - (k + 1) = _
    field_simp [Real.pi_ne_zero]
    ring
  have hu := div_nonneg hk hη.le
  rw [heq, abs_div, abs_of_pos Real.pi_pos, le_min_iff]
  refine ⟨div_le_div_of_nonneg_right
    (abs_phaseArgument_sub_pi_le hA hnz (fun u _ => hamp u) hbound hu) Real.pi_pos.le, ?_⟩
  have h := abs_phaseArgument_sub_pi_le_of_near_one hA hnz hzero hC.le
    (zero_le_one.trans hU) (fun u _ => hamp u) hbound hnear hu
  rw [← div_self Real.pi_ne_zero, ← add_div]
  exact div_le_div_of_nonneg_right h Real.pi_pos.le

/-- For the actual normalized oscillator at sufficiently large odd degree,
the retained centers increase strictly, have first center in `[2/3, 2]` and
spacing at least `2/3`, and the ratios are uniformly bounded and tend to one.
The single jump across the omitted band has size between `η * (u₁ - u₀)`
and that quantity plus four. Each center differs from its original integer
phase label minus one by at most a numerical constant. -/
theorem exists_pulse_retained_gap_center_geometry :
    ∃ D > (0 : ℝ), ∀ {u₀ u₁ : ℝ} (hu₀ : 0 < u₀) (h₀₁ : u₀ < u₁),
      ∃ N > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
        (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η) (hlarge : N ≤ (p : ℝ) + 1)
        (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
        (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
        (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let A := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
        let F := fun k => k + phaseArgument A (k / η) / Real.pi
        ∃ (hF : Continuous F) (hzero : F 0 = 1)
          (hderiv : ∀ k > 0, 1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2),
        let low := Nat.floor (F (η * u₀))
        let high := Nat.ceil (F (η * u₁))
        let k := retainedGapCenter hF hzero hderiv hη hu₀ h₀₁
        (2 / 3 ≤ k 0 ∧ k 0 ≤ 2) ∧ StrictMono k ∧
        (∀ j, 2 / 3 ≤ k j ∧ 2 / 3 ≤ k (j + 1) - k j ∧
          k (j + 1) / k j ≤ max 4 (2 * (u₁ / u₀))) ∧
        (∀ j, j + 2 ≠ low → k (j + 1) - k j ≤ 2) ∧
        (∀ j, j + 2 = low →
          η * (u₁ - u₀) ≤ k (j + 1) - k j ∧ k (j + 1) - k j < η * (u₁ - u₀) + 4) ∧
        Tendsto k atTop atTop ∧ Tendsto (fun j : ℕ => k (j + 1) / k j) atTop (𝓝 1) ∧
        (∀ j, |k j - ((retainedGapLabel low high j : ℝ) - 1)| ≤ D) ∧
        ∀ j, low ≤ j + 1 → η * (u₁ - u₀) / 2 - D ≤ k j - (j : ℝ) := by
  obtain ⟨C, hC, U, hU, hloc⟩ := exists_pulse_gap_index_localization
  obtain ⟨_, _, η₀, hη₀, hlift⟩ := exists_pulse_gap_lift
  let D := C * U / Real.pi + 1
  have hD : 0 < D := by
    dsimp only [D]
    have := zero_lt_one.trans_le hU
    positivity
  refine ⟨D, hD, ?_⟩
  intro u₀ u₁ hu₀ h₀₁
  refine ⟨max (Real.pi * η₀) (8 * Real.pi / u₀),
    (mul_pos Real.pi_pos hη₀).trans_le (le_max_left _ _), ?_⟩
  intro p P v η hp hp₃ hη hlarge hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc A F
  have hηpow : ((p : ℝ) + 1) / Real.pi ≤ η := by
    rw [oscillator_scale_eq_pulseScale hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    have hs : 0 < pulseExponent p := by unfold pulseExponent; positivity
    convert inv_pi_mul_le_pulseScale hs using 1
    unfold pulseExponent
    field_simp [Real.pi_ne_zero, show (p : ℝ) + 1 ≠ 0 by positivity]
  have hη₀' : η₀ ≤ η := by
    apply le_trans _ hηpow
    exact (le_div_iff₀ Real.pi_pos).2 (by
      rw [mul_comm]
      exact (le_max_left _ _).trans hlarge)
  have hmesh : 8 ≤ η * u₀ := by
    have hcut : 8 * Real.pi / u₀ ≤ (p : ℝ) + 1 := (le_max_right _ _).trans hlarge
    have h := (div_le_iff₀ hu₀).1 hcut
    have h' : (p : ℝ) + 1 ≤ Real.pi * η :=
      ((div_le_iff₀ Real.pi_pos).1 hηpow).trans_eq (mul_comm _ _)
    have h'' := mul_le_mul_of_nonneg_right h' hu₀.le
    apply (le_of_mul_le_mul_left _ Real.pi_pos)
    rw [mul_comm Real.pi 8, ← mul_assoc]
    exact h.trans h''
  obtain ⟨_, _, _, hF, hzero, _, hderiv, hsec, _, _⟩ :=
    hlift hp hp₃ hη hη₀' hscale hP hv hP₀ hv₀ hleast
  have hd (x : ℝ) (hx : 0 < x) := hderiv x hx.le
  let k := retainedGapCenter hF hzero hd hη hu₀ h₀₁
  let low := Nat.floor (F (η * u₀))
  let high := Nat.ceil (F (η * u₁))
  let label := retainedGapLabel low high
  have hspec (j : ℕ) : 0 < k j ∧ F (k j) = label j :=
    retained_gap_center_spec hF hzero hd hη hu₀ h₀₁ j
  have hspacing (j : ℕ) : 2 / 3 ≤ k (j + 1) - k j :=
    retained_gap_center_spacing hF hzero hd hη hu₀ h₀₁ j
  have hlocal (j : ℕ) : |k j - ((label j : ℝ) - 1)| ≤ D := by
    have h := (hloc hp hp₃ hη hscale hP hv hP₀ hv₀ hleast (k j) (hspec j).1.le).trans
      (min_le_right _ _)
    change |F (k j) - (k j + 1)| ≤ D at h
    rw [(hspec j).2, abs_sub_comm] at h
    convert h using 2
    ring
  refine ⟨hF, hzero, hd, retained_gap_center_first_bounds hF hzero hd hη hu₀ h₀₁ hmesh,
    strictMono_nat_of_lt_succ (fun j => by linarith only [hspacing j]),
    (fun j => ⟨two_div_three_le_retained_gap_center hF hzero hd hη hu₀ h₀₁ j,
      hspacing j, retained_gap_center_ratio_le hF hzero hd hη hu₀ h₀₁ hmesh j⟩),
    ?_, ?_, tendsto_retained_gap_center_atTop hF hzero hd hη hu₀ h₀₁,
    tendsto_retained_gap_center_ratio hF hzero hd hη hu₀ h₀₁, hlocal, ?_⟩
  · intro j hj
    have hstep : label (j + 1) = label j + 1 := by
      dsimp only [label, retainedGapLabel]
      split <;> split <;> omega
    have horder : k j ≤ k (j + 1) := by linarith only [hspacing j]
    have h := (hsec (k j) (k (j + 1)) (hspec j).1.le horder).1
    change (k (j + 1) - k j) / 2 ≤ F (k (j + 1)) - F (k j) at h
    rw [(hspec (j + 1)).2, (hspec j).2, hstep, Nat.cast_add, Nat.cast_one] at h
    linarith only [h]
  · intro j hj
    change j + 2 = low at hj
    have hleft : label j = low := by
      dsimp only [label, retainedGapLabel]
      rw [ite_eq_left hj.le, hj]
    have hright : label (j + 1) = high := by
      dsimp only [label, retainedGapLabel]
      have hs : j + 1 + 2 = low + 1 := by omega
      rw [hs, ite_eq_right (Nat.not_succ_le_self low), Nat.sub_self, Nat.add_zero]
    have hx : 0 ≤ η * u₀ := mul_nonneg hη.le hu₀.le
    have hy : 0 ≤ η * u₁ := mul_nonneg hη.le (hu₀.trans h₀₁).le
    have hpositive (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x := by
      have h := (hsec 0 x le_rfl hx).1
      change (x - 0) / 2 ≤ F x - F 0 at h
      rw [show F 0 = 1 from hzero] at h
      linarith only [h, hx]
    have hl : F (k j) = (low : ℝ) := (hspec j).2.trans (congrArg Nat.cast hleft)
    have hh : F (k (j + 1)) = (high : ℝ) :=
      (hspec (j + 1)).2.trans (congrArg Nat.cast hright)
    have hm := gap_phase_strictMonoOn hF hd
    have hkl : k j ≤ η * u₀ := (hm.le_iff_le (hspec j).1.le hx).1
      (hl.trans_le (Nat.floor_le (hpositive _ hx)))
    have hkh : η * u₁ ≤ k (j + 1) := (hm.le_iff_le hy (hspec (j + 1)).1.le).1
      ((Nat.le_ceil _).trans_eq hh.symm)
    have hs₀ := (hsec (k j) (η * u₀) (hspec j).1.le hkl).1
    have hs₁ := (hsec (η * u₁) (k (j + 1)) hy hkh).1
    change (η * u₀ - k j) / 2 ≤ F (η * u₀) - F (k j) at hs₀
    change (k (j + 1) - η * u₁) / 2 ≤ F (k (j + 1)) - F (η * u₁) at hs₁
    rw [hl] at hs₀
    rw [hh] at hs₁
    have hfloor : F (η * u₀) < (low : ℝ) + 1 := Nat.lt_floor_add_one _
    have hceil : (high : ℝ) < F (η * u₁) + 1 := Nat.ceil_lt_add_one (hpositive _ hy)
    change η * (u₁ - u₀) ≤ k (j + 1) - k j ∧
      k (j + 1) - k j < η * (u₁ - u₀) + 4
    rw [mul_sub]
    exact ⟨by linarith only [hkl, hkh], by linarith only [hs₀, hs₁, hfloor, hceil]⟩
  · intro j hj
    have hlabel : label j + low = high + j + 1 := by
      dsimp only [label, retainedGapLabel]
      rw [ite_eq_right (by omega)]
      omega
    have hcast : (label j : ℝ) + low = (high : ℝ) + j + 1 := by exact_mod_cast hlabel
    have hx : 0 ≤ η * u₀ := mul_nonneg hη.le hu₀.le
    have hxy := mul_le_mul_of_nonneg_left h₀₁.le hη.le
    have hFlo : 0 ≤ F (η * u₀) := by
      have h := (hsec 0 (η * u₀) le_rfl hx).1
      change (η * u₀ - 0) / 2 ≤ F (η * u₀) - F 0 at h
      rw [show F 0 = 1 from hzero] at h
      linarith only [h, hx]
    have hl : (low : ℝ) ≤ F (η * u₀) := Nat.floor_le hFlo
    have hh : F (η * u₁) ≤ (high : ℝ) := Nat.le_ceil _
    have hs := (hsec (η * u₀) (η * u₁) hx hxy).1
    change (η * u₁ - η * u₀) / 2 ≤ F (η * u₁) - F (η * u₀) at hs
    change η * (u₁ - u₀) / 2 - D ≤ k j - (j : ℝ)
    rw [mul_sub]
    linarith only [hl, hh, hs, hcast, (abs_le.mp (hlocal j)).1]

end NLW
