module

public import NLW.Oscillator.RectangleAnalytic
public import NLW.Oscillator.HighScatter

import NLW.Oscillator.ContourEstimate
import NLW.Oscillator.CutoffSolution
import NLW.Oscillator.MonodromyBound
import NLW.Oscillator.RectangleTop

/-! # Reflection at a shifted cutoff from a real-axis estimate -/

public section

open Complex Set

namespace NLW

/-- A relative signed mismatch bound on the real edge controls reflection at the
shifted cutoff. The top solution starts in the unit forward mode and is matched
to the holomorphic rectangle solution using its closed-interval phase data. -/
theorem norm_shifted_cutoff_reflection_le {T h u C D : ℝ} {n : ℕ}
    {V : ℂ → ℂ} {g dg : ℝ → ℂ} {A B : ℂ}
    (hT : 0 < T) (hh : 0 < h) (hh₂ : h ≤ 2) (hu : 1 ≤ u)
    (hV : AnalyticOnNhd ℂ V (Icc (-T) T ×ℂ Icc 0 h))
    (hmatch : ∀ y ∈ Icc 0 h,
      V ((T : ℂ) + (y : ℂ) * I) = V (((-T : ℝ) : ℂ) + (y : ℂ) * I))
    (hbound : ∀ y ∈ Icc 0 h, ‖V (((-T : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ C)
    (hg : ContinuousOn g (Icc (-(u * T)) (u * T)))
    (hdg : ContinuousOn dg (Icc (-(u * T)) (u * T)))
    (hcut : ∀ x ∈ Ioo (-(u * T)) (u * T), HasDerivAt g (dg x) x ∧
      HasDerivAt dg (-((1 + V ((x : ℂ) / (u : ℂ) + (h : ℂ) * I) / (u : ℂ) ^ 2) * g x)) x)
    (hin : freeCoeffPair 1 g dg (-(u * T)) = (1, 0))
    (hout : freeCoeffPair 1 g dg (u * T) = (A, B))
    (hbottom : ∀ Y : ℂ → ℂ × ℂ,
      AnalyticOnNhd ℂ Y (Complex.ofReal '' Icc (-T) T) →
      (∀ x ∈ Icc (-T) T, HasDerivAt Y (rectangleGenerator u (V (x : ℂ)) (Y (x : ℂ))) (x : ℂ)) →
      ‖Y (T : ℂ) - (-1 : ℂ) ^ n • Y ((-T : ℝ) : ℂ)‖ ≤ D * ‖Y ((-T : ℝ) : ℂ)‖) :
    ‖B‖ ≤ Real.exp (2 * u * h + 4 * C) * D := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hT' : -T ≤ T := neg_le_self hT.le
  let a := Complex.exp (-((u * T : ℝ) : ℂ) * I)
  have hin_phase : (g (-(u * T)), dg (-(u * T))) = (a, I * a) := by
    have hrec := cutoff_free_wave_reconstruct g dg (-(u * T))
    change cutoffFreeWave (freeCoeffPair 1 g dg (-(u * T))) (-(u * T)) = _ at hrec
    rw [hin] at hrec
    simpa only [cutoffFreeWave, a, Prod.fst, Prod.snd, one_mul, zero_mul, add_zero, sub_zero,
      ofReal_neg, mul_neg, neg_mul, mul_comm I] using hrec.symm
  obtain ⟨ε, Y, hε, hYleft, hYa, hYode⟩ :=
    exists_holomorphic_rectangle_ode_top_left hT hh u hV (a, I * a)
  have hsub : (Icc (-T) T ×ℂ Icc 0 h) ⊆
      Ioo (-T - ε) (T + ε) ×ℂ Ioo (-ε) (h + ε) := by
    intro z hz
    rw [mem_reProdIm] at hz ⊢
    exact ⟨Icc_subset_Ioo (sub_lt_self _ hε) (lt_add_of_pos_right _ hε) hz.1,
      Icc_subset_Ioo (neg_lt_zero.mpr hε) (lt_add_of_pos_right _ hε) hz.2⟩
  have hmem (x y : ℝ) (hx : x ∈ Icc (-T) T) (hy : y ∈ Icc 0 h) :
      (x : ℂ) + (y : ℂ) * I ∈ Icc (-T) T ×ℂ Icc 0 h := by
    simpa only [mem_reProdIm, add_re, add_im, ofReal_re, ofReal_im, mul_I_re, mul_I_im,
      neg_zero, add_zero, zero_add] using And.intro hx hy
  have hreal : MapsTo Complex.ofReal (Icc (-T) T) (Icc (-T) T ×ℂ Icc 0 h) := by
    intro x hx
    exact mem_reProdIm.mpr ⟨by simpa only [ofReal_re] using hx,
      by simpa only [ofReal_im] using (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, hh.le⟩)⟩
  have hinit := hbottom Y (hYa.mono fun _ hz => hsub ((mapsTo_iff_image_subset.mp hreal) hz))
    (fun x hx => hYode _ (hsub (hreal hx)))
  have htop := rectangle_side_mismatch_le hu hh.le hh₂ hmatch hbound
    (fun y hy => hYode _ (hsub (hmem (-T) y ⟨le_rfl, hT'⟩ hy)))
    (fun y hy => hYode _ (hsub (hmem T y ⟨hT', le_rfl⟩ hy))) hinit
  have htop_mem : MapsTo (fun x : ℝ => (x : ℂ) / (u : ℂ) + (h : ℂ) * I)
      (Icc (-(u * T)) (u * T)) (Icc (-T) T ×ℂ Icc 0 h) := by
    intro x hx
    have hxu : x / u ∈ Icc (-T) T := by
      refine ⟨(le_div_iff₀ hu₀).2 ?_, (div_le_iff₀ hu₀).2 ?_⟩
      · simpa only [neg_mul, mul_comm T u] using hx.1
      · simpa only [mul_comm T u] using hx.2
    simpa only [ofReal_div] using hmem (x / u) h hxu ⟨hh.le, le_rfl⟩
  have hpath : Continuous (fun x : ℝ => (x : ℂ) / (u : ℂ) + (h : ℂ) * I) :=
    (continuous_ofReal.div_const _).add continuous_const
  have htop_eq := eqOn_rectangle_rescaled_top_of_eq_left hu₀ hT.le
    (hV.continuousOn.comp hpath.continuousOn htop_mem)
    (fun x hx => hYode _ (hsub (htop_mem hx))) hg hdg hcut (hYleft.trans hin_phase.symm)
  have hut : 0 ≤ u * T := mul_nonneg hu₀.le hT.le
  have hYright : Y ((T : ℂ) + (h : ℂ) * I) = (g (u * T), dg (u * T)) := by
    have heq := htop_eq (show u * T ∈ Icc (-(u * T)) (u * T) from ⟨neg_le_self hut, le_rfl⟩)
    simpa only [ofReal_mul, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hu₀.ne')] using heq
  have hnorm : ‖(a, I * a)‖ = 1 := norm_forward_left_data u T
  have hclose : ‖(g (u * T), dg (u * T)) - (-1 : ℂ) ^ n • (a, I * a)‖ ≤
      Real.exp (2 * u * h + 4 * C) * D := by
    simpa only [ofReal_neg, hYleft, hYright, hnorm, mul_one] using htop
  have hB := norm_freeCoeffB_le_of_close_to_signed_left_data (u := 1) (T := u * T) n
    (X := g) (V := dg) (t := u * T) (by simpa only [one_mul, ofReal_one, div_one, a] using hclose)
  have houtB := congrArg Prod.snd hout
  change freeCoeffB 1 g dg (u * T) = B at houtB
  exact houtB ▸ hB

end NLW
