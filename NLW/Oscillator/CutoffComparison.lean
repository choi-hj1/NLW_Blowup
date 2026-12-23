module

public import NLW.Oscillator.ComplexPotentialComparison
public import NLW.Oscillator.CutoffSolution

import NLW.Oscillator.IntegralGrowth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Comparison with a cutoff potential

The free amplitudes are compared on the closed middle interval and the
closed tails. The equations enter only in the interiors of these pieces.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem cutoff_comparison_step {P Q X U Y S : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (hQ : Continuous Q)
    (hU : Continuous U) (hX : ∀ s, HasDerivAt X (U s) s)
    (hU' : ∀ s ∈ Ioo a b, HasDerivAt U (-((1 + P s) * X s)) s)
    (hY : ∀ s, HasDerivAt Y (S s) s) (hS : ∀ s, HasDerivAt S (-((1 + Q s) * Y s)) s)
    (hM : ∀ s, ‖freeCoeffPair 1 Y S s‖ ≤ M) :
    ‖freeCoeffPair 1 X U b - freeCoeffPair 1 Y S b‖ ≤
      (‖freeCoeffPair 1 X U a - freeCoeffPair 1 Y S a‖ +
        M * (∫ s in a..b, ‖P s - Q s‖)) * Real.exp (∫ s in a..b, ‖P s‖) := by
  let F := freeCoeffPair 1 X U
  let G := freeCoeffPair 1 Y S
  let L := complexFreeCoeffGenerator P
  let K := complexFreeCoeffGenerator Q
  let f (s : ℝ) := (L s - K s) (G s)
  have hF : ContinuousOn F (Icc a b) := continuousOn_freeCoeffPair
    (fun s _ => (hX s).continuousAt.continuousWithinAt) hU.continuousOn 1
  have hG : ContinuousOn G (Icc a b) := continuousOn_freeCoeffPair
    (fun s _ => (hY s).continuousAt.continuousWithinAt)
    (fun s _ => (hS s).continuousAt.continuousWithinAt) 1
  have hL : ContinuousOn L (Icc a b) := continuousOn_complexFreeCoeffGenerator hP
  have hK : ContinuousOn K (Icc a b) := continuousOn_complexFreeCoeffGenerator hQ.continuousOn
  have hf : ContinuousOn f (Icc a b) := (hL.sub hK).clm_apply hG
  have hderiv (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (F - G) (L s ((F - G) s) + f s) s := by
    have h := (hasDerivAt_freeCoeffPair_complex (hX s) (hU' s hs)).sub
      (hasDerivAt_freeCoeffPair_complex (hY s) (hS s))
    change HasDerivAt (F - G) (L s (F s) - K s (G s)) s at h
    change HasDerivAt (F - G) (L s (F s - G s) + (L s - K s) (G s)) s
    rw [map_sub]
    change HasDerivAt (F - G) (L s (F s) - L s (G s) + (L s (G s) - K s (G s))) s
    convert h using 1
    abel
  have hb := norm_le_mul_exp_integral_of_hasDerivAt_linear
    (hF.sub hG) hL hf hderiv b ⟨hab, le_rfl⟩
  have hforce : (∫ s in a..b, ‖f s‖) ≤ M * (∫ s in a..b, ‖P s - Q s‖) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hf.norm.intervalIntegrable_of_Icc hab)
      (((hP.sub hQ.continuousOn).norm.const_mul M).intervalIntegrable_of_Icc hab)
    intro s _
    change ‖(L s - K s) (G s)‖ ≤ M * ‖P s - Q s‖
    rw [show L s - K s = complexFreeCoeffGenerator (P - Q) s from
      complexFreeCoeffGenerator_sub P Q s, mul_comm M]
    exact ((complexFreeCoeffGenerator (P - Q) s).le_opNorm (G s)).trans
      (mul_le_mul (norm_complexFreeCoeffGenerator_le (P - Q) s) (hM s)
        (norm_nonneg _) (norm_nonneg _))
  have hcoef : (∫ s in a..b, ‖L s‖) ≤ ∫ s in a..b, ‖P s‖ :=
    intervalIntegral.integral_mono_on hab (hL.norm.intervalIntegrable_of_Icc hab)
      (hP.norm.intervalIntegrable_of_Icc hab) (fun s _ => norm_complexFreeCoeffGenerator_le P s)
  exact hb.trans (mul_le_mul (add_le_add_right hforce _) (Real.exp_le_exp.mpr hcoef)
    (Real.exp_pos _).le
    (add_nonneg (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hM a))
      (intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)))))

private theorem cutoff_comparison_join {P Q : ℝ → ℂ} {d : ℝ → ℝ} {a b c M : ℝ}
    (hiP : Integrable P) (hiD : Integrable (P - Q)) (hM : 0 ≤ M)
    (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : d b ≤ (d a + M * (∫ s in a..b, ‖P s - Q s‖)) *
      Real.exp (∫ s in a..b, ‖P s‖))
    (h₂ : d c ≤ (d b + M * (∫ s in b..c, ‖P s - Q s‖)) *
      Real.exp (∫ s in b..c, ‖P s‖)) :
    d c ≤ (d a + M * (∫ s in a..c, ‖P s - Q s‖)) * Real.exp (∫ s in a..c, ‖P s‖) := by
  have hE : 1 ≤ Real.exp (∫ s in a..b, ‖P s‖) :=
    Real.one_le_exp (intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _))
  have hf : 0 ≤ M * (∫ s in b..c, ‖P s - Q s‖) :=
    mul_nonneg hM (intervalIntegral.integral_nonneg_of_forall hbc (fun _ => norm_nonneg _))
  have hd : (∫ s in a..b, ‖P s - Q s‖) + (∫ s in b..c, ‖P s - Q s‖) =
      (∫ s in a..c, ‖P s - Q s‖) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hiD.norm.intervalIntegrable (a := a) (b := b)) (hiD.norm.intervalIntegrable (a := b) (b := c))
  have hp := intervalIntegral.integral_add_adjacent_intervals
    (hiP.norm.intervalIntegrable (a := a) (b := b)) (hiP.norm.intervalIntegrable (a := b) (b := c))
  calc
    d c ≤ (d b + M * (∫ s in b..c, ‖P s - Q s‖)) * Real.exp (∫ s in b..c, ‖P s‖) := h₂
    _ ≤ (((d a + M * (∫ s in a..b, ‖P s - Q s‖)) * Real.exp (∫ s in a..b, ‖P s‖)) +
          (M * (∫ s in b..c, ‖P s - Q s‖)) * Real.exp (∫ s in a..b, ‖P s‖)) *
          Real.exp (∫ s in b..c, ‖P s‖) :=
      mul_le_mul_of_nonneg_right (add_le_add h₁ (le_mul_of_one_le_right hf hE)) (Real.exp_pos _).le
    _ = _ := by
      rw [← hd, ← hp, Real.exp_add]
      ring

private theorem cutoff_integral_norm_le {F : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : Integrable F) : (∫ s in a..b, ‖F s‖) ≤ ∫ s, ‖F s‖ := by
  rw [intervalIntegral.integral_of_le hab]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (fun _ => norm_nonneg _)) hF.norm

/-- A cutoff solution and a continuous-potential solution with incoming free
amplitudes (1, 0) have a uniform free-amplitude discrepancy. The cutoff potential
is continuous on the closed middle interval and zero off it. -/
theorem norm_freeCoeffPair_sub_le_of_cutoff_potential
    {P Q X U Y S : ℝ → ℂ} {l r : ℝ} (hlr : l ≤ r)
    (hP : ContinuousOn P (Icc l r)) (hzero : ∀ s ∉ Icc l r, P s = 0)
    (hQ : Continuous Q) (hiQ : Integrable Q)
    (hU : Continuous U) (hX : ∀ s, HasDerivAt X (U s) s)
    (hmid : ∀ s ∈ Ioo l r, HasDerivAt U (-((1 + P s) * X s)) s)
    (htail : ∀ s, s < l ∨ r < s → HasDerivAt U (-X s) s)
    (hY : ∀ s, HasDerivAt Y (S s) s) (hS : ∀ s, HasDerivAt S (-((1 + Q s) * Y s)) s)
    (hinX : ∀ s ≤ l, freeCoeffPair 1 X U s = (1, 0))
    (hinY : Tendsto (freeCoeffPair 1 Y S) atBot (𝓝 (1, 0))) (t : ℝ) :
    ‖freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t‖ ≤
      Real.exp ((∫ s, ‖P s‖) + (∫ s, ‖Q s‖)) * (∫ s, ‖P s - Q s‖) := by
  have hiP : Integrable P := by
    have heq : (Icc l r).indicator P = P := by
      funext s
      by_cases hs : s ∈ Icc l r
      · exact indicator_of_mem hs P
      · rw [indicator_of_notMem hs, hzero s hs]
    rw [← heq]
    exact hP.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hiD : Integrable (P - Q) := hiP.sub hiQ
  let M := Real.exp (∫ s, ‖Q s‖)
  let d (s : ℝ) := ‖freeCoeffPair 1 X U s - freeCoeffPair 1 Y S s‖
  have hM : ∀ s, ‖freeCoeffPair 1 Y S s‖ ≤ M :=
    norm_freeCoeffPair_le_of_complex_potential_tendsto_atBot hQ hiQ hY hS hinY
  have htail_step {a b : ℝ} (hab : a ≤ b) (hside : b ≤ l ∨ r ≤ a) :
      d b ≤ (d a + M * (∫ s in a..b, ‖P s - Q s‖)) * Real.exp (∫ s in a..b, ‖P s‖) := by
    have hout (s : ℝ) (hs : s ∈ Ioo a b) : s < l ∨ r < s :=
      hside.imp (hs.2.trans_le) (fun h => h.trans_lt hs.1)
    have hz (s : ℝ) (hs : s ∈ Ioo a b) : P s = 0 :=
      hzero s (fun hm => (hout s hs).elim (fun h => h.not_ge hm.1) (fun h => h.not_ge hm.2))
    have h := cutoff_comparison_step (P := fun _ => 0) hab continuousOn_const hQ hU hX
      (fun s hs => by simpa only [add_zero, one_mul] using htail s (hout s hs)) hY hS hM
    have hdiff : (∫ s in a..b, ‖(0 : ℂ) - Q s‖) = ∫ s in a..b, ‖P s - Q s‖ :=
      intervalIntegral.integral_congr_Ioo_of_le hab (fun s hs => by simp only [hz s hs])
    have hcoef : (∫ _ in a..b, ‖(0 : ℂ)‖) = ∫ s in a..b, ‖P s‖ :=
      intervalIntegral.integral_congr_Ioo_of_le hab (fun s hs => by simp only [hz s hs])
    rw [hdiff, hcoef] at h
    exact h
  have hmid_step {b : ℝ} (hl : l ≤ b) (hr : b ≤ r) :
      d b ≤ (d l + M * (∫ s in l..b, ‖P s - Q s‖)) * Real.exp (∫ s in l..b, ‖P s‖) :=
    cutoff_comparison_step hl (hP.mono (Icc_subset_Icc_right hr)) hQ hU hX
      (fun s hs => hmid s ⟨hs.1, hs.2.trans_le hr⟩) hY hS hM
  have hfinite (a : ℝ) (hal : a ≤ l) (hat : a ≤ t) :
      d t ≤ (d a + M * (∫ s in a..t, ‖P s - Q s‖)) * Real.exp (∫ s in a..t, ‖P s‖) := by
    by_cases htl : t ≤ l
    · exact htail_step hat (Or.inl htl)
    have hleft := htail_step hal (Or.inl (le_rfl : l ≤ l))
    let hjoin {a b c : ℝ} := cutoff_comparison_join (d := d) (M := M)
      (a := a) (b := b) (c := c) hiP hiD (Real.exp_pos _).le
    by_cases htr : t ≤ r
    · exact hjoin hal (le_of_not_ge htl) hleft (hmid_step (le_of_not_ge htl) htr)
    · exact hjoin (hal.trans hlr) (le_of_not_ge htr)
        (hjoin hal hlr hleft (hmid_step hlr le_rfl))
        (htail_step (le_of_not_ge htr) (Or.inr le_rfl))
  have hx : Tendsto (freeCoeffPair 1 X U) atBot (𝓝 (1, 0)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot l] with a ha
      exact (hinX a ha).symm)
  have hd : Tendsto d atBot (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hx.sub hinY).norm
  have hlim := (hd.add_const (M * (∫ s, ‖P s - Q s‖))).mul_const (Real.exp (∫ s, ‖P s‖))
  simp only [zero_add] at hlim
  calc
    d t ≤ (M * (∫ s, ‖P s - Q s‖)) * Real.exp (∫ s, ‖P s‖) := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_le_atBot l, eventually_le_atBot t] with a hal hat
      refine (hfinite a hal hat).trans (mul_le_mul ?_
        (Real.exp_le_exp.mpr (cutoff_integral_norm_le hat hiP)) (Real.exp_pos _).le ?_)
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (cutoff_integral_norm_le hat hiD)
          (Real.exp_pos _).le) _
      · exact add_nonneg (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun _ => norm_nonneg _)))
    _ = _ := by
      dsimp only [M]
      rw [Real.exp_add]
      ring

/-- At unit frequency, the position and velocity together are bounded in the
product maximum norm by twice the norm of the free-amplitude discrepancy. -/
theorem norm_phase_sub_le_two_mul_norm_freeCoeffPair_sub (X U Y S : ℝ → ℂ) (t : ℝ) :
    ‖(X t, U t) - (Y t, S t)‖ ≤ 2 * ‖freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t‖ := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨norm_position_sub_le_two_mul_norm_freeCoeffPair_sub X U Y S t, ?_⟩
  have he : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I t
  have hn : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
    rw [Complex.exp_neg, norm_inv, he, inv_one]
  have hx := (freeCoeff_reconstruct one_ne_zero X U t).2
  have hy := (freeCoeff_reconstruct one_ne_zero Y S t).2
  simp only [Complex.ofReal_one, one_mul] at hx hy
  change ‖U t - S t‖ ≤ _
  rw [← hx, ← hy]
  have hsub :
      Complex.I * (freeCoeffA 1 X U t * Complex.exp (Complex.I * t) -
        freeCoeffB 1 X U t * Complex.exp (-(Complex.I * t))) -
      Complex.I * (freeCoeffA 1 Y S t * Complex.exp (Complex.I * t) -
        freeCoeffB 1 Y S t * Complex.exp (-(Complex.I * t))) =
      Complex.I * ((freeCoeffA 1 X U t - freeCoeffA 1 Y S t) * Complex.exp (Complex.I * t) -
        (freeCoeffB 1 X U t - freeCoeffB 1 Y S t) * Complex.exp (-(Complex.I * t))) := by ring
  rw [hsub, norm_mul, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, he, hn, mul_one, two_mul]
  exact add_le_add (norm_fst_le (freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t))
    (norm_snd_le (freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t))

/-- The position and velocity of incoming-normalized solutions for a cutoff
potential and a continuous integrable potential satisfy a uniform comparison. -/
theorem norm_phase_sub_le_of_cutoff_potential
    {P Q X U Y S : ℝ → ℂ} {l r : ℝ} (hlr : l ≤ r)
    (hP : ContinuousOn P (Icc l r)) (hzero : ∀ s ∉ Icc l r, P s = 0)
    (hQ : Continuous Q) (hiQ : Integrable Q)
    (hU : Continuous U) (hX : ∀ s, HasDerivAt X (U s) s)
    (hmid : ∀ s ∈ Ioo l r, HasDerivAt U (-((1 + P s) * X s)) s)
    (htail : ∀ s, s < l ∨ r < s → HasDerivAt U (-X s) s)
    (hY : ∀ s, HasDerivAt Y (S s) s) (hS : ∀ s, HasDerivAt S (-((1 + Q s) * Y s)) s)
    (hinX : ∀ s ≤ l, freeCoeffPair 1 X U s = (1, 0))
    (hinY : Tendsto (freeCoeffPair 1 Y S) atBot (𝓝 (1, 0))) (t : ℝ) :
    ‖(X t, U t) - (Y t, S t)‖ ≤
      2 * (Real.exp ((∫ s, ‖P s‖) + (∫ s, ‖Q s‖)) * (∫ s, ‖P s - Q s‖)) :=
  (norm_phase_sub_le_two_mul_norm_freeCoeffPair_sub X U Y S t).trans
    (mul_le_mul_of_nonneg_left
      (norm_freeCoeffPair_sub_le_of_cutoff_potential
        hlr hP hzero hQ hiQ hU hX hmid htail hY hS hinX hinY t) zero_le_two)

/-- The normalized cutoff construction on a closed interval gives a global
trajectory with the uniform phase comparison against a normalized solution
for a continuous integrable potential. -/
theorem exists_cutoff_oscillator_solution_with_comparison
    {V Q Y S : ℝ → ℂ} {l r : ℝ} (hlr : l ≤ r)
    (hV : ContinuousOn V (Icc l r)) (hQ : Continuous Q) (hiQ : Integrable Q)
    (hY : ∀ s, HasDerivAt Y (S s) s) (hS : ∀ s, HasDerivAt S (-((1 + Q s) * Y s)) s)
    (hinY : Tendsto (freeCoeffPair 1 Y S) atBot (𝓝 (1, 0))) :
    ∃ (X U : ℝ → ℂ) (c : ℂ × ℂ),
      Continuous U ∧
      (∀ s, HasDerivAt X (U s) s) ∧
      (∀ s ∈ Ioo l r, HasDerivAt U (-((1 + V s) * X s)) s) ∧
      (∀ s, s < l ∨ r < s → HasDerivAt U (-X s) s) ∧
      (∀ s ≤ l, freeCoeffPair 1 X U s = (1, 0)) ∧
      (∀ s ≥ r, freeCoeffPair 1 X U s = c) ∧
      (∀ t, ‖(X t, U t) - (Y t, S t)‖ ≤
        2 * (Real.exp ((∫ s, ‖(Icc l r).indicator V s‖) + (∫ s, ‖Q s‖)) *
          (∫ s, ‖(Icc l r).indicator V s - Q s‖))) := by
  obtain ⟨X, U, c, hU, hX, hmid, htail, hin, hout⟩ :=
    exists_cutoff_oscillator_solution hlr hV (1, 0)
  refine ⟨X, U, c, hU, hX, hmid, htail, hin, hout, ?_⟩
  have hP : ContinuousOn ((Icc l r).indicator V) (Icc l r) :=
    hV.congr (fun _ hs => indicator_of_mem hs V)
  exact norm_phase_sub_le_of_cutoff_potential hlr hP
    (fun _ hs => indicator_of_notMem hs V) hQ hiQ hU hX
    (fun s hs => by rw [indicator_of_mem (Ioo_subset_Icc_self hs)]; exact hmid s hs)
    htail hY hS hin hinY

end NLW
