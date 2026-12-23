module

public import NLW.Angular.ProfileLine

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth extension of profiles across the lower time boundary

A smooth change of the time coordinate extends a locally smooth profile to the ambient
space while preserving the angle slices and joint jets near the closed time half-space.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

/-- A profile smooth at every point with time greater than `a` has a globally smooth
extension agreeing on the open region with time greater than `(a + b) / 2`, where `a < b`.
All joint derivatives agree there. Any angle period valid for all times greater than `a`
is an angle period of the extension everywhere. -/
theorem exists_smooth_profile_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {F : ProfilePoint × ℝ → E}
    (hF : ∀ p, a < p.1.1 → ContDiffAt ℝ ∞ F p) :
    ∃ G : ProfilePoint × ℝ → E, ContDiff ℝ ∞ G ∧
      EqOn G F {p | (a + b) / 2 < p.1.1} ∧
      (∀ p, (a + b) / 2 < p.1.1 → ∀ n : ℕ,
        iteratedFDeriv ℝ n G p = iteratedFDeriv ℝ n F p) ∧
      (∀ T : ℝ, (∀ z : ProfilePoint, a < z.1 →
        Function.Periodic (fun θ ↦ F (z, θ)) T) →
        ∀ z : ProfilePoint, Function.Periodic (fun θ ↦ G (z, θ)) T) := by
  let c := (3 * a + b) / 4
  let d := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith only [hab]
  have hcd : c < d := by dsimp [c, d]; linarith only [hab]
  let r (t : ℝ) := c + Real.smoothTransition ((t - c) / (d - c)) * (t - c)
  have hr_smooth : ContDiff ℝ ∞ r := by
    have hsub : ContDiff ℝ ∞ (fun t : ℝ ↦ t - c) := contDiff_id.sub contDiff_const
    exact contDiff_const.add
      ((Real.smoothTransition.contDiff.comp (hsub.div_const (d - c))).mul hsub)
  have hr_gt (t : ℝ) : a < r t := by
    refine hac.trans_le ?_
    by_cases h : t ≤ c
    · have harg : (t - c) / (d - c) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hcd.le)
      simp only [r, Real.smoothTransition.zero_of_nonpos harg, zero_mul, add_zero, le_rfl]
    · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.mpr (le_of_not_ge h)))
  have hr_eq {t : ℝ} (ht : d ≤ t) : r t = t := by
    have harg : 1 ≤ (t - c) / (d - c) :=
      (le_div_iff₀ (sub_pos.mpr hcd)).2 (by simpa only [one_mul] using sub_le_sub_right ht c)
    simp only [r, Real.smoothTransition.one_of_one_le harg, one_mul, add_sub_cancel]
  let R (p : ProfilePoint × ℝ) : ProfilePoint × ℝ := ((r p.1.1, p.1.2), p.2)
  have hR : ContDiff ℝ ∞ R :=
    ((hr_smooth.comp (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  have hEq : EqOn (F ∘ R) F {p | d < p.1.1} := by
    rintro ⟨⟨t, x⟩, θ⟩ ht
    change F ((r t, x), θ) = F ((t, x), θ)
    rw [hr_eq (le_of_lt ht)]
  refine ⟨F ∘ R, contDiff_iff_contDiffAt.mpr fun p ↦
    (hF (R p) (hr_gt p.1.1)).comp p hR.contDiffAt, hEq, ?_, ?_⟩
  · intro p hp n
    have hopen : IsOpen {y : ProfilePoint × ℝ | d < y.1.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
    have h : F ∘ R =ᶠ[𝓝 p] F :=
      Filter.mem_of_superset (hopen.mem_nhds hp) fun _ hy ↦ hEq hy
    exact (h.iteratedFDeriv ℝ n).eq_of_nhds
  · intro T hp z θ
    exact hp (r z.1, z.2) (hr_gt z.1) θ

/-- The real line-wave Fourier coefficients form a rapid profile on the closed time
half-space at `b` if the joint profile is smooth locally for times greater than `a < b`.
Periodicity and the weighted joint derivative bounds are needed only on the closed
half-space at `b`, with derivative bounds over one angle period. -/
theorem rapid_profile_line_wave_coefficients_real_of_contDiffAt
    {a b : ℝ} (hab : a < b) {S : Set (ℝ × ℝ)} {q : WaveLattice} (hq : q.1 ≠ 0)
    {F : ProfilePoint × ℝ → ℝ}
    (hF : ∀ p, a < p.1.1 → ContDiffAt ℝ ∞ F p)
    (hp : ∀ z ∈ profileDomain b, Function.Periodic (fun θ ↦ F (z, θ)) (2 * Real.pi))
    (hbound : ∀ n j k : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain b, ∀ θ ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S j k z * ‖iteratedFDeriv ℝ n F (z, θ)‖ ≤ C) :
    RapidProfile b S (fun z ↦ lineWaveCoefficients q (fun θ ↦ (F (z, θ) : ℂ))) := by
  obtain ⟨G, hG, heq, hjet, _⟩ := exists_smooth_profile_extension hab hF
  have htime {z : ProfilePoint} (hz : z ∈ profileDomain b) : (a + b) / 2 < z.1 := by
    have hbz : b ≤ z.1 := hz.1
    linarith only [hab, hbz]
  have hslice {z : ProfilePoint} (hz : z ∈ profileDomain b) (θ : ℝ) :
      G (z, θ) = F (z, θ) := heq (htime hz)
  have hperiod : ∀ z ∈ profileDomain b,
      Function.Periodic (fun θ ↦ G (z, θ)) (2 * Real.pi) := by
    intro z hz θ
    change G (z, θ + 2 * Real.pi) = G (z, θ)
    rw [hslice hz, hslice hz]
    exact hp z hz θ
  have hboundG (n j k : ℕ) : ∃ C : ℝ, ∀ z ∈ profileDomain b, ∀ θ ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S j k z * ‖iteratedFDeriv ℝ n G (z, θ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound n j k
    refine ⟨C, fun z hz θ hθ ↦ ?_⟩
    rw [hjet (z, θ) (htime hz) n]
    exact hC z hz θ hθ
  refine (rapid_profile_line_wave_coefficients_real hq hG hperiod hboundG).congr ?_
  intro z hz
  exact congrArg (lineWaveCoefficients q) (funext fun θ ↦ congrArg Complex.ofReal (hslice hz θ).symm)

end NLW
