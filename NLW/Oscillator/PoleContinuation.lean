module

public import NLW.Oscillator.CompactPotential
public import NLW.Oscillator.PoleChart
public import NLW.Oscillator.PoleInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Holomorphic pulse inversion at the upper pole -/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

/-- On the slit strip the pulse profile potential is a principal complex power of the
hyperbolic cosine. -/
theorem complexPulseProfilePotential_eq_cpow (s : ℝ) {z : ℂ} (hz : z ∈ slitPulseStrip) :
    complexPulseProfilePotential s z =
      2 * (1 - (s : ℂ)) * Complex.cosh z ^ (-2 + 4 * (s : ℂ)) := by
  rw [complexPulseProfilePotential, Complex.cpow_def_of_ne_zero
    (Complex.slitPlane_ne_zero (cosh_mem_slitPlane_of_mem_slitPulseStrip hz)),
    mul_comm (Complex.log (Complex.cosh z))]

/-- The pole equation turns the pulse profile potential into an exact inverse-square
expression with numerator given by the square of the regular pole factor. -/
theorem complexPulseProfilePotential_eq_poleA_div_sq {s : ℝ} {z w : ℂ}
    (hz : z ∈ slitPulseStrip) (hw : ((1 - 2 * s : ℝ) : ℂ) * w ≠ 0)
    (h : Complex.cosh z ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s (Complex.cosh z) =
      ((1 - 2 * s : ℝ) : ℂ) * w) :
    complexPulseProfilePotential s z =
      2 * (1 - (s : ℂ)) *
        (poleA s (Complex.cosh z) / (((1 - 2 * s : ℝ) : ℂ) * w)) ^ 2 := by
  have hne := Complex.slitPlane_ne_zero (cosh_mem_slitPlane_of_mem_slitPulseStrip hz)
  have hpow : Complex.cosh z ^ ((1 - 2 * s : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  have hinv : (Complex.cosh z ^ ((1 - 2 * s : ℝ) : ℂ))⁻¹ =
      poleA s (Complex.cosh z) / (((1 - 2 * s : ℝ) : ℂ) * w) := by
    apply (eq_div_iff hw).mpr
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
  rw [complexPulseProfilePotential_eq_cpow s hz,
    show (-2 + 4 * (s : ℂ)) = -(((1 - 2 * s : ℝ) : ℂ) * 2) by
      push_cast
      ring,
    Complex.cpow_neg, Complex.cpow_mul_ofNat, ← inv_pow, hinv]

/-- A common right half-disk in the coordinate `w` supports a holomorphic inverse of
the pulse map at `I * stripWidth s - I * w`. The inverse takes values in the slit
strip and tends to the upper pole at `w = 0`. Its hyperbolic cosine is the small
principal pole preimage, which supplies the regular factor of the potential. -/
theorem exists_analyticOnNhd_complexPulseMap_pole_inverse :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < C ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 16), ∃ q x : ℂ → ℂ,
        AnalyticOnNhd ℂ q {w : ℂ | 0 < w.re ∧ ‖w‖ < r / 2} ∧
        AnalyticOnNhd ℂ x {w : ℂ | 0 < w.re ∧ ‖w‖ < r / 2} ∧
        AnalyticOnNhd ℂ (complexPulseProfilePotential s ∘ x)
          {w : ℂ | 0 < w.re ∧ ‖w‖ < r / 2} ∧
        Tendsto x (𝓝[{w : ℂ | 0 < w.re ∧ ‖w‖ < r / 2}] 0)
          (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) ∧
        ∀ w : ℂ, 0 < w.re → ‖w‖ < r / 2 →
          x w ∈ slitPulseStrip ∧ Complex.cosh (x w) = q w ∧
          Complex.I * Complex.sinh (x w - (Real.pi / 2 : ℂ) * Complex.I) = q w ∧
          complexPulseMap s (x w) = Complex.I * (stripWidth s : ℂ) - Complex.I * w ∧
          HasDerivAt x (-Complex.I * (q w) ^ (2 * (s : ℂ))) w ∧
          q w ≠ 0 ∧ |(q w).arg| < 3 * Real.pi / 4 ∧
          ‖q w‖ ≤ 2 * ‖w‖ ∧ ‖q w - polePower s w‖ ≤ C * ‖polePower s w‖ ^ 3 ∧
          poleH s (q w) = polePower s w ∧
          (q w) ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s (q w) = ((1 - 2 * s : ℝ) : ℂ) * w ∧
          complexPulseProfilePotential s (x w) =
            2 * (1 - (s : ℂ)) * (poleA s (q w) / (((1 - 2 * s : ℝ) : ℂ) * w)) ^ 2 := by
  obtain ⟨ρ, hρ, hρ₄, chart, hchart, hchart₀, hcosh, _, hslit, hpulse⟩ :=
    exists_analyticOnNhd_poleChart
  obtain ⟨R, C, hR, _, hC, hinverse⟩ := exists_analyticOnNhd_pole_inverse
  let r := min ρ R
  have hr : 0 < r := lt_min hρ hR
  refine ⟨r, C, hr, (min_le_left _ _).trans hρ₄, hC, ?_⟩
  intro s hs
  obtain ⟨_, q, hq, hqdata⟩ := hinverse s hs
  let U := {w : ℂ | 0 < w.re ∧ ‖w‖ < r / 2}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsmall {w : ℂ} (hw : w ∈ U) : ‖w‖ < R / 2 :=
    hw.2.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hqmem {w : ℂ} (hw : w ∈ U) : q w ∈ ball (0 : ℂ) ρ ∩ Complex.slitPlane := by
    obtain ⟨_, _, _, hsize, _, hne, harg, _, _⟩ := hqdata w hw.1 (hsmall hw)
    refine ⟨?_, Complex.mem_slitPlane_iff_arg.mpr ⟨?_, hne⟩⟩
    · rw [mem_ball, dist_zero_right]
      linarith only [hsize, hw.2, min_le_left ρ R]
    · exact ne_of_lt ((abs_lt.mp harg).2.trans (by linarith only [Real.pi_pos]))
  let x := chart ∘ q
  have hx : AnalyticOnNhd ℂ x U :=
    fun w hw => (hchart _ (hqmem hw).1).comp (hq w ⟨hw.1, hsmall hw⟩)
  have hxslit : MapsTo x U slitPulseStrip := fun _ hw => hslit (hqmem hw)
  have ha : ((1 - 2 * s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith only [hs.2])
  have hmap (w : ℂ) (hw : w ∈ U) :
      complexPulseMap s (x w) = Complex.I * (stripWidth s : ℂ) - Complex.I * w := by
    obtain ⟨_, _, _, _, _, _, _, he, _⟩ := hqdata w hw.1 (hsmall hw)
    have hid := hpulse s hs.1 (by linarith only [hs.2]) (q w) (hqmem hw)
    rw [he, mul_div_cancel_left₀ _ ha] at hid
    change Complex.I * (complexPulseMap s (x w) - Complex.I * (stripWidth s : ℂ)) = w at hid
    have heq := congrArg (fun z : ℂ => -Complex.I * z) hid
    change -Complex.I * (Complex.I * (complexPulseMap s (x w) -
      Complex.I * (stripWidth s : ℂ))) = -Complex.I * w at heq
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at heq
    simpa only [sub_eq_add_neg, neg_mul, add_comm] using sub_eq_iff_eq_add.mp heq
  refine ⟨q, x, fun w hw => hq w ⟨hw.1, hsmall hw⟩, hx, ?_, ?_, ?_⟩
  · intro w hw
    exact (analyticOnNhd_complexPulseProfilePotential s _ (hxslit hw)).comp (hx w hw)
  · have hbound : Tendsto (fun w : ℂ => 2 * ‖w‖) (𝓝[U] 0) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using
        ((continuous_norm (E := ℂ)).const_mul 2).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := U) (a := (0 : ℂ)))
    have hq₀ : Tendsto q (𝓝[U] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono ?_) hbound
      intro w hw
      obtain ⟨_, _, _, hsize, _, _, _, _, _⟩ := hqdata w hw.1 (hsmall hw)
      exact hsize
    rw [← hchart₀]
    exact (hchart _ (mem_ball_self hρ)).continuousAt.tendsto.comp hq₀
  · intro w hre hrw
    have hw : w ∈ U := ⟨hre, hrw⟩
    obtain ⟨hc, hsin⟩ := hcosh (q w) (hqmem hw).1
    change Complex.cosh (x w) = q w at hc
    obtain ⟨_, he, _, hsize, hdev, hne, harg, hpower, _⟩ := hqdata w hre (hsmall hw)
    have hw₀ : w ≠ 0 := by
      rintro rfl
      exact lt_irrefl 0 hre
    have hpotential := complexPulseProfilePotential_eq_poleA_div_sq (hxslit hw)
      (mul_ne_zero ha hw₀) (by rw [hc]; exact hpower)
    rw [hc] at hpotential
    refine ⟨hxslit hw, hc, hsin, hmap w hw, ?_, hne, harg, hsize, hdev, he, hpower,
      hpotential⟩
    have hd := (hx w hw).differentiableAt.hasDerivAt
    have hf := hasDerivAt_complexPulseMap_of_mem_slitPulseStrip s (hxslit hw)
    rw [complexPulseIntegrand_eq_cpow s (hxslit hw), hc] at hf
    have hcomp := hf.comp w hd
    have haff : HasDerivAt (fun v : ℂ => Complex.I * (stripWidth s : ℂ) - Complex.I * v)
        (-Complex.I) w := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id w).const_mul Complex.I).const_sub (Complex.I * (stripWidth s : ℂ))
    have hmem : ∀ᶠ v in 𝓝 w, v ∈ U := hU.mem_nhds hw
    have heq := hcomp.unique (haff.congr_of_eventuallyEq (hmem.mono (fun v hv => hmap v hv)))
    have hneg : (q w) ^ (-2 * (s : ℂ)) = ((q w) ^ (2 * (s : ℂ)))⁻¹ := by
      rw [neg_mul, Complex.cpow_neg]
    rw [hneg, inv_mul_eq_div] at heq
    exact hd.congr_deriv ((div_eq_iff (Complex.cpow_ne_zero_iff.mpr (Or.inl hne))).mp heq)

end NLW
