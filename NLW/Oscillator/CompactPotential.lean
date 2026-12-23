module

public import NLW.Oscillator.PulseInverseCompact
public import NLW.Oscillator.PulseTheorem

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The complex pulse potential near compact subsets of the slit strip -/

public section

open Set Metric

namespace NLW

/-- The principal-branch pulse potential in the hyperbolic coordinate (z), before
changing to pulse time (F_s(z)). -/
@[expose] noncomputable def complexPulseProfilePotential (s : ℝ) (z : ℂ) : ℂ :=
  2 * (1 - (s : ℂ)) * Complex.exp ((-2 + 4 * (s : ℂ)) * Complex.log (Complex.cosh z))

/-- The potential in the hyperbolic coordinate is holomorphic throughout the slit strip. -/
theorem analyticOnNhd_complexPulseProfilePotential (s : ℝ) :
    AnalyticOnNhd ℂ (complexPulseProfilePotential s) slitPulseStrip := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_slitPulseStrip
  intro z hz
  have hlog := (Complex.hasDerivAt_log (cosh_mem_slitPlane_of_mem_slitPulseStrip hz)).comp z
    (Complex.hasDerivAt_cosh z)
  exact (((hlog.const_mul (-2 + 4 * (s : ℂ))).cexp).const_mul
    (2 * (1 - (s : ℂ)))).differentiableAt.differentiableWithinAt

/-- At zero parameter the pulse potential is twice the squared hyperbolic secant. -/
theorem complexPulseProfilePotential_zero {z : ℂ} (hz : z ∈ slitPulseStrip) :
    complexPulseProfilePotential 0 z = 2 / Complex.cosh z ^ 2 := by
  have hc := Complex.slitPlane_ne_zero (cosh_mem_slitPlane_of_mem_slitPulseStrip hz)
  simp only [complexPulseProfilePotential, Complex.ofReal_zero, sub_zero, mul_one, mul_zero,
    add_zero, neg_mul, Complex.exp_neg]
  rw [two_mul (Complex.log (Complex.cosh z)), Complex.exp_add, Complex.exp_log hc,
    pow_two, div_eq_mul_inv]

/-- The principal-branch expression restricts to the positive real power on the real axis. -/
theorem complexPulseProfilePotential_ofReal (s x : ℝ) :
    complexPulseProfilePotential s (x : ℂ) =
      (↑(2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s)) : ℂ) := by
  rw [complexPulseProfilePotential, ← Complex.ofReal_cosh,
    ← Complex.ofReal_log (Real.cosh_pos x).le, Real.rpow_def_of_pos (Real.cosh_pos x),
    mul_comm (-2 + 4 * (s : ℂ))]
  push_cast [Complex.ofReal_exp]
  rfl

private theorem exists_parameter_bound {L : Set ℂ} (hL : IsCompact L)
    (hLS : L ⊆ slitPulseStrip) :
    ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ L,
      ‖complexPulseProfilePotential s z - complexPulseProfilePotential 0 z‖ ≤ B * s := by
  let D (p : ℝ × ℂ) : ℂ :=
    (-2 : ℂ) * Complex.exp ((-2 + 4 * (p.1 : ℂ)) * Complex.log (Complex.cosh p.2)) +
      2 * (1 - (p.1 : ℂ)) *
        (Complex.exp ((-2 + 4 * (p.1 : ℂ)) * Complex.log (Complex.cosh p.2)) *
          (4 * Complex.log (Complex.cosh p.2)))
  have hlog : ContinuousOn (fun p : ℝ × ℂ => Complex.log (Complex.cosh p.2))
      (Icc (0 : ℝ) 1 ×ˢ L) := by
    intro p hp
    have hc : Continuous (fun q : ℝ × ℂ => Complex.cosh q.2) :=
      Complex.continuous_cosh.comp continuous_snd
    exact ((continuousAt_clog (cosh_mem_slitPlane_of_mem_slitPulseStrip (hLS hp.2))).comp_of_eq
      (hc.continuousAt (x := p)) rfl).continuousWithinAt
  have ht : ContinuousOn (fun p : ℝ × ℂ => (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ L) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  have he : ContinuousOn (fun p : ℝ × ℂ =>
      Complex.exp ((-2 + 4 * (p.1 : ℂ)) * Complex.log (Complex.cosh p.2)))
      (Icc (0 : ℝ) 1 ×ˢ L) :=
    Complex.continuous_exp.comp_continuousOn'
      ((continuousOn_const.add (ht.const_mul 4)).mul hlog)
  have hD : ContinuousOn D (Icc (0 : ℝ) 1 ×ˢ L) :=
    (he.const_mul (-2)).add (((continuousOn_const.sub ht).const_mul 2).mul
      (he.mul (hlog.const_mul 4)))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hL).exists_bound_of_continuousOn hD
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro s hs z hz
  have hderiv (t : ℝ) : HasDerivAt (fun a => complexPulseProfilePotential a z) (D (t, z)) t := by
    have hid := hasDerivAt_id' (𝕜 := ℂ) (x := (t : ℂ))
    have hc := ((hid.const_sub 1).const_mul (2 : ℂ))
    have hexp := (((hid.const_mul (4 : ℂ)).const_add (-2)).mul_const
      (Complex.log (Complex.cosh z))).cexp
    convert (hc.fun_mul hexp).comp_ofReal using 1
    · rfl
    · dsimp [D]
      ring
  simpa only [sub_zero, Real.norm_of_nonneg hs.1] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hderiv t).hasDerivWithinAt)
      (fun t ht => (hB (t, z) ⟨ht, hz⟩).trans (le_max_right 0 B))
      (left_mem_Icc.mpr zero_le_one) hs

/-- At every finite real pulse coordinate the principal-branch potential equals the
truncated scaled potential of the normalized odd-power oscillator. -/
theorem complexPulseProfilePotential_eq_truncatedScaledPotential_at_pulseMap
    {p : ℕ} {P v : ℝ → ℝ} {η : ℝ} (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) (x : ℝ) :
    complexPulseProfilePotential (pulseExponent p) (x : ℂ) =
      (truncatedScaledPotential p P η (pulseMap (pulseExponent p) x) : ℂ) := by
  rw [complexPulseProfilePotential_ofReal,
    truncatedScaledPotential_at_pulseMap hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]

/-- On a common neighborhood of a compact subset of the slit strip, the pulse-time
potential is the principal-branch profile composed with the holomorphic pulse inverse.
At upward strip-width translates of points of the compact set its difference from
(2/cosh^2) at the original points is bounded by (C s), uniformly for small (s).
At real points of the compact set the chosen inverse is the real pulse inverse. -/
theorem exists_analyticOnNhd_complexPulsePotential_of_isCompact {K : Set ℂ}
    (hK : IsCompact K) (hKS : K ⊆ slitPulseStrip) :
    ∃ (U : Set ℂ) (r C ε : ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ slitPulseStrip ∧
      0 < r ∧ 0 < C ∧ 0 < ε ∧
      ∀ s ∈ Icc (0 : ℝ) ε, ∃ g W : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ AnalyticOnNhd ℂ W U ∧
        W = complexPulseProfilePotential s ∘ g ∧
        (∀ w ∈ U, g w ∈ closedBall w r ∧ g w ∈ slitPulseStrip ∧
          complexPulseMap s (g w) = w ∧
          (∀ z ∈ closedBall w r, complexPulseMap s z = w → z = g w)) ∧
        (∀ T ∈ K,
          T + ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I ∈ U ∧
          ‖W (T + ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I) -
            2 / Complex.cosh T ^ 2‖ ≤ C * s) ∧
        (∀ T : ℝ, (T : ℂ) ∈ K → ∃ x : ℝ, pulseMap s x = T ∧ g T = (x : ℂ)) := by
  obtain ⟨U, r, A, ε, hU, hKU, hUS, hr, hA, hε, hinverse⟩ :=
    exists_analyticOnNhd_complexPulseMap_inverse_of_isCompact hK hKS
  obtain ⟨R, hR, hRS⟩ := hK.exists_cthickening_subset_open isOpen_slitPulseStrip hKS
  let L := cthickening R K
  have hL : IsCompact L := hK.cthickening
  obtain ⟨B, hB, hparam⟩ := exists_parameter_bound hL hRS
  have hderiv := (analyticOnNhd_complexPulseProfilePotential 0).deriv
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn (hderiv.continuousOn.mono hRS)
  obtain ⟨D, hD, hmap⟩ := exists_complexPulseMap_deviation_bound_of_subset_slitPulseStrip hL hRS
  let d := min R r
  have hd : 0 < d := lt_min hR hr
  let δ := min ε (min (1 / 4) (min (R / A) (d / (D + 1))))
  have hδ : 0 < δ := lt_min hε (lt_min (by norm_num)
    (lt_min (div_pos hR hA) (div_pos hd (by linarith only [hD]))))
  let C := B + max 0 M * A + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith only [hB, mul_nonneg (le_max_left 0 M) hA.le]
  refine ⟨U, r, C, δ, hU, hKU, hUS, hr, hC, hδ, ?_⟩
  intro s hs
  obtain ⟨g, hg, hroot, hshift⟩ := hinverse s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hs' : s ≤ 1 / 4 := (hs.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hs'' : s ≤ min (R / A) (d / (D + 1)) :=
    (hs.2.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hAs : A * s ≤ R := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (hs''.trans (min_le_left _ _))
  have hDs : D * s ≤ d := by
    have h := (le_div_iff₀ (show 0 < D + 1 by linarith only [hD])).mp
      (hs''.trans (min_le_right _ _))
    linarith only [h, hs.1]
  refine ⟨g, complexPulseProfilePotential s ∘ g, hg, ?_, rfl, ?_, ?_, ?_⟩
  · intro w hw
    exact (analyticOnNhd_complexPulseProfilePotential s _ (hroot w hw).2.1).comp (hg w hw)
  · intro w hw
    obtain ⟨hball, hslit, hfg, huniq, _⟩ := hroot w hw
    exact ⟨hball, hslit, hfg, huniq⟩
  · intro T hT
    let w := T + ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I
    obtain ⟨hw, hdev⟩ := hshift T hT
    have hball : closedBall T R ⊆ L := fun z hz =>
      mem_cthickening_of_dist_le z T R K hT (mem_closedBall.mp hz)
    have hgball : g w ∈ closedBall T R := mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact hdev.trans hAs)
    have hspace := (convex_closedBall T R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => by
        have h := analyticOnNhd_complexPulseProfilePotential 0 z (hRS (hball hz))
        exact h.differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun z hz => (hM z (hball hz)).trans (le_max_right 0 M))
      (mem_closedBall_self hR.le) hgball
    refine ⟨hw, ?_⟩
    change ‖complexPulseProfilePotential s (g w) - 2 / Complex.cosh T ^ 2‖ ≤ C * s
    rw [← complexPulseProfilePotential_zero (hKS hT)]
    calc
      _ ≤ ‖complexPulseProfilePotential s (g w) - complexPulseProfilePotential 0 (g w)‖ +
          ‖complexPulseProfilePotential 0 (g w) - complexPulseProfilePotential 0 T‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B * s + max 0 M * (A * s) :=
        add_le_add (hparam s ⟨hs.1, hs'.trans (by norm_num)⟩ _ (hball hgball))
          (hspace.trans (mul_le_mul_of_nonneg_left hdev (le_max_left _ _)))
      _ ≤ C * s := by dsimp [C]; linarith only [hs.1]
  · intro T hT
    have hnear (x : ℝ) (hx : |x - T| ≤ d) : (x : ℂ) ∈ L := by
      apply mem_cthickening_of_dist_le _ (T : ℂ) R K hT
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hx.trans (min_le_left _ _)
    have hdev (x : ℝ) (hx : |x - T| ≤ d) : |pulseMap s x - x| ≤ d := by
      have h := (hmap s ⟨hs.1, hs'⟩ (x : ℂ) (hnear x hx)).1
      rw [complexPulseMap_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      exact h.trans hDs
    have hlo := hdev (T - d) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd])
    have hhi := hdev (T + d) (by rw [add_sub_cancel_left, abs_of_pos hd])
    have hT' : T ∈ Icc (pulseMap s (T - d)) (pulseMap s (T + d)) :=
      ⟨by linarith only [(abs_le.mp hlo).2], by linarith only [(abs_le.mp hhi).1]⟩
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc (show T - d ≤ T + d by linarith only [hd])
      (contDiff_pulseMap s).continuous.continuousOn hT'
    have hxball : (x : ℂ) ∈ closedBall (T : ℂ) r := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩).trans
        (min_le_right _ _)
    have heq := (hroot (T : ℂ) (hKU hT)).2.2.2.1 (x : ℂ) hxball (by
      rw [complexPulseMap_ofReal, hFx])
    exact ⟨x, hFx, heq.symm⟩

end NLW
