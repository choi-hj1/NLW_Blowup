module

public import NLW.Oscillator.PoleContinuation
public import NLW.Oscillator.PoleRemainder

import NLW.Oscillator.PoleError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Uniform pulse continuations and comparison at the upper poles -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The complex pulse coordinate is the identity at zero parameter. -/
@[simp] theorem complexPulseMap_zero_apply (z : ℂ) : complexPulseMap 0 z = z := by
  rw [complexPulseMap, Complex.wedgeIntegral]
  simp only [complexPulseIntegrand, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, intervalIntegral.integral_const, Complex.zero_re, Complex.zero_im,
    sub_zero, Complex.real_smul, smul_eq_mul, mul_one]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- A horizontal slice of depth `d` lies in the lower half-disk wherever
the horizontal offset and depth together fit inside its radius. -/
theorem mem_pole_half_disk_of_abs_add_lt {ρ t d : ℝ} (hd : 0 < d) (h : |t| + d < ρ) :
    (t : ℂ) - Complex.I * (d : ℂ) ∈ {z : ℂ | z.im < 0 ∧ ‖z‖ < ρ} := by
  refine ⟨?_, (norm_sub_le _ _).trans_lt ?_⟩
  · simpa [Complex.sub_im, Complex.mul_im] using (neg_lt_zero.mpr hd)
  · simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd] using h

/-- A common lower half-disk in the translated coordinate supports the actual local
pulse potentials for all parameters in `[0, 1/16]`. The inverse `g` and its
hyperbolic cosine `q` retain the pole preimage equations. The potential `W` is in
pulse time, while its regular remainder `E` is in the translated coordinate.
The remainders are uniformly bounded and satisfy the logarithmic comparison
between any pair of parameters, including comparison with the limiting potential. -/
theorem exists_analyticOnNhd_pulse_pole_pair :
    ∃ ρ A C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < A ∧ 0 < C ∧
      let U := {z : ℂ | z.im < 0 ∧ ‖z‖ < ρ}
      let S := ↥(Icc (0 : ℝ) (1 / 16))
      let s₀ : S := ⟨0, le_rfl, by norm_num⟩
      ∃ g q W E : S → ℂ → ℂ,
        (∀ s : S,
          let p := Complex.I * (stripWidth s : ℂ)
          AnalyticOnNhd ℂ (g s) U ∧ AnalyticOnNhd ℂ (q s) U ∧
          AnalyticOnNhd ℂ (W s) {T : ℂ | T - p ∈ U} ∧
          AnalyticOnNhd ℂ (E s) U ∧
          Tendsto (g s) (𝓝[U] 0) (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) ∧
          ∀ z ∈ U,
            g s z ∈ slitPulseStrip ∧ complexPulseMap s (g s z) = p + z ∧
            Complex.cosh (g s z) = q s z ∧
            Complex.I * Complex.sinh (g s z - (Real.pi / 2 : ℂ) * Complex.I) = q s z ∧
            HasDerivAt (g s) ((q s z) ^ (2 * (s : ℂ))) z ∧
            q s z ≠ 0 ∧ |(q s z).arg| < 3 * Real.pi / 4 ∧
            ‖q s z‖ ≤ 2 * ‖z‖ ∧ ‖q s z‖ ≤ 1 / 4 ∧
            ‖q s z - polePower s (Complex.I * z)‖ ≤ C * ‖polePower s (Complex.I * z)‖ ^ 3 ∧
            poleH s (q s z) = polePower s (Complex.I * z) ∧
            (q s z) ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s (q s z) =
              ((1 - 2 * s : ℝ) : ℂ) * (Complex.I * z) ∧
            W s (p + z) = complexPulseProfilePotential s (g s z) ∧
            W s (p + z) = -(stripPoleCoefficient s : ℂ) / z ^ 2 + E s z ∧
            E s z = (stripPoleCoefficient s : ℂ) * (q s z / (Complex.I * z)) ^ 2 *
              poleD s (q s z) * (poleA s (q s z) + 1) ∧
            ‖E s z‖ ≤ A) ∧
        (∀ T : ℂ, T - Complex.I * (stripWidth 0 : ℂ) ∈ U →
          W s₀ T = 2 / Complex.cosh T ^ 2) ∧
        ∀ (s t : S), ∀ z ∈ U,
          ‖E s z - E t z‖ ≤ A * |(s : ℝ) - (t : ℝ)| * (1 + |Real.log ‖z‖|) := by
  obtain ⟨r, C, hr, hr₄, hC, hinv⟩ := exists_analyticOnNhd_complexPulseMap_pole_inverse
  obtain ⟨R, B, hR, _, _, herror⟩ := exists_pole_error_variation_bound
  obtain ⟨M, hM, hbound⟩ := exists_norm_pole_remainder_factor_le
  let ρ := min (r / 2) (R / 2)
  let U := {z : ℂ | z.im < 0 ∧ ‖z‖ < ρ}
  let p (s : ℝ) := Complex.I * (stripWidth s : ℂ)
  let A := max M B
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hR)
  have hρ₈ : ρ ≤ 1 / 8 := (min_le_left _ _).trans (by linarith only [hr₄])
  have hA : 0 < A := hM.trans_le (le_max_left _ _)
  classical
  let S := ↥(Icc (0 : ℝ) (1 / 16))
  choose Q X hX using (fun s : S => hinv s.1 s.2)
  let rot (z : ℂ) := Complex.I * z
  let g (s : S) (z : ℂ) := X s (rot z)
  let q (s : S) (z : ℂ) := Q s (rot z)
  let W (s : S) (T : ℂ) := complexPulseProfilePotential s (g s (T - p s))
  let E (s : S) (z : ℂ) :=
    complexPulseProfilePotential s (g s z) - (-(stripPoleCoefficient s : ℂ) / z ^ 2)
  have hrotNorm (z : ℂ) : ‖rot z‖ = ‖z‖ := by
    change ‖Complex.I * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_I, one_mul]
  have hrotMem {z : ℂ} (hz : z ∈ U) : 0 < (rot z).re ∧ ‖rot z‖ < r / 2 := by
    refine ⟨?_, (hrotNorm z).trans_lt (hz.2.trans_le (min_le_left _ _))⟩
    simpa [rot, Complex.mul_re] using (neg_pos.mpr hz.1)
  have hrotAt (z : ℂ) : AnalyticAt ℂ rot z := analyticAt_const.mul analyticAt_id
  have hfactor {s : S} {z : ℂ} (hz : z ∈ U) :
      E s z = (stripPoleCoefficient s : ℂ) * (q s z / rot z) ^ 2 *
        poleD s (q s z) * (poleA s (q s z) + 1) := by
    obtain ⟨_, _, _, _, hdata⟩ := hX s
    obtain ⟨_, hc, _, _, _, hn, _, _, _, _, hpow, _⟩ :=
      hdata (rot z) (hrotMem hz).1 (hrotMem hz).2
    have hn' : rot z ≠ 0 := fun h => (hrotMem hz).1.ne' (by rw [h, Complex.zero_re])
    exact complexPulseProfilePotential_sub_pole (s.2.2.trans_lt (by norm_num))
      hn hn' hc hpow rfl
  refine ⟨ρ, A, C, hρ, hρ₈, hA, hC, g, q, W, E, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨hq, hg, hp, hlim, hdata⟩ := hX s
    have hprof (z : ℂ) (hz : z ∈ U) :
        AnalyticAt ℂ (complexPulseProfilePotential s ∘ g s) z :=
      (hp _ (hrotMem hz)).comp (hrotAt z)
    refine ⟨fun z hz => (hg _ (hrotMem hz)).comp (hrotAt z),
      fun z hz => (hq _ (hrotMem hz)).comp (hrotAt z), ?_, ?_, ?_, ?_⟩
    · intro T hT
      have hshift : AnalyticAt ℂ (fun y : ℂ => y - p s) T :=
        analyticAt_id.sub analyticAt_const
      exact (hprof _ hT).comp (f := fun y : ℂ => y - p s) hshift
    · intro z hz
      have hz₀ : z ≠ 0 := fun h => hz.1.ne (by rw [h, Complex.zero_im])
      exact (hprof z hz).sub (analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hz₀))
    · apply hlim.comp
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rot
      · simpa only [rot, mul_zero] using
          (hrotAt 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := U) (a := (0 : ℂ)))
      · exact eventually_mem_nhdsWithin.mono fun _ hz => hrotMem hz
    · intro z hz
      obtain ⟨hslit, hc, hsin, htime, hd, hn, ha, hsize, hdev, hH, hpow, _⟩ :=
        hdata (rot z) (hrotMem hz).1 (hrotMem hz).2
      have hsize' : ‖q s z‖ ≤ 2 * ‖z‖ := by simpa only [q, hrotNorm] using hsize
      have hsmall : ‖q s z‖ ≤ 1 / 4 := by
        linarith only [hsize', hz.2, hρ₈]
      have htime' : complexPulseMap s (g s z) = p s + z := by
        simpa only [g, rot, ← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add] using htime
      have hd' : HasDerivAt (g s) ((q s z) ^ (2 * (s : ℂ))) z := by
        have hrotDeriv : HasDerivAt rot Complex.I z := by
          simpa only [rot, id_eq, mul_one] using (hasDerivAt_id z).const_mul Complex.I
        apply (hd.comp z hrotDeriv).congr_deriv
        change (-Complex.I * (q s z) ^ (2 * (s : ℂ))) * Complex.I =
          (q s z) ^ (2 * (s : ℂ))
        rw [mul_comm _ Complex.I, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      have hW : W s (p s + z) = complexPulseProfilePotential s (g s z) := by
        simp only [W, add_sub_cancel_left]
      refine ⟨hslit, htime', hc, hsin, hd', hn, ha, hsize', hsmall, hdev, hH, hpow,
        hW, ?_, hfactor hz, ?_⟩
      · rw [hW]
        exact (eq_add_of_sub_eq (rfl : _ = E s z)).trans (add_comm _ _)
      · rw [hfactor hz]
        exact (hbound s s.2 _ _ hsmall hsize).trans (le_max_left _ _)
  · intro T hT
    let s₀ : S := ⟨0, le_rfl, by norm_num⟩
    obtain ⟨_, _, _, _, hdata⟩ := hX s₀
    obtain ⟨hslit, _, _, htime, _⟩ :=
      hdata _ (hrotMem hT).1 (hrotMem hT).2
    have hg₀ : g s₀ (T - p 0) = T := by
      change complexPulseMap 0 (g s₀ (T - p 0)) =
        p 0 - Complex.I * (Complex.I * (T - p 0)) at htime
      rw [complexPulseMap_zero_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
        sub_neg_eq_add, add_comm (p 0), sub_add_cancel] at htime
      exact htime
    exact (complexPulseProfilePotential_zero hslit).trans
      (congrArg (fun x : ℂ => 2 / Complex.cosh x ^ 2) hg₀)
  · intro s t z hz
    obtain ⟨_, _, _, _, hdata⟩ := hX s
    obtain ⟨_, _, _, _, hdata'⟩ := hX t
    obtain ⟨_, _, _, _, _, _, _, hsize, _, hH, _, _⟩ :=
      hdata _ (hrotMem hz).1 (hrotMem hz).2
    obtain ⟨_, _, _, _, _, _, _, hsize', _, hH', _, _⟩ :=
      hdata' _ (hrotMem hz).1 (hrotMem hz).2
    have hRz : ‖rot z‖ < R / 2 := (hrotNorm z).trans_lt (hz.2.trans_le (min_le_right _ _))
    rw [hfactor (s := s) hz, hfactor (s := t) hz]
    have hd := herror s.2 t.2 (hrotMem hz).1 hRz hsize hsize' hH hH'
    rw [hrotNorm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      (add_nonneg zero_le_one (abs_nonneg _)))

end NLW
