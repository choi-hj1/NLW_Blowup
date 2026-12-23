module

public import NLW.Oscillator.ComplexPulseMap
public import NLW.Oscillator.StripWidth
public import Mathlib.Analysis.Analytic.Basic
import NLW.Oscillator.StripInverse
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! # Holomorphic inversion of the pulse coordinate near compact sets -/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

private theorem norm_inv_sub_one_le_two_mul {a : ℂ} {b : ℝ}
    (h : ‖a - 1‖ ≤ b) (hb : b ≤ 1 / 2) : ‖a⁻¹ - 1‖ ≤ 2 * b := by
  have hlower : 1 / 2 ≤ ‖a‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) a
    rw [norm_one, norm_sub_rev] at htri
    linarith only [htri, h, hb]
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, norm_zero] at hlower
    norm_num at hlower
  have hinv : ‖a‖⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hlower)).2
    linarith only [hlower]
  have he : a⁻¹ - 1 = a⁻¹ * (1 - a) := by
    simpa only [inv_one, mul_one] using (inv_sub_inv' ha (one_ne_zero (α := ℂ)))
  rw [he, norm_mul, norm_inv, norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hinv ((norm_nonneg _).trans h))

/-- A compact subset of the slit strip has a common open neighborhood on which the
pulse coordinate has a holomorphic inverse for all sufficiently small nonnegative
parameters. Each inverse value is the unique root in a disk of uniform radius about
its input. The inverse and its derivative have uniform linear bounds in the parameter.
The neighborhood also contains the upward strip-width translate of the compact set,
and the inverse on those inputs remains within the same linear bound of the
untranslated points. -/
theorem exists_analyticOnNhd_complexPulseMap_inverse_of_isCompact {K : Set ℂ}
    (hK : IsCompact K) (hKS : K ⊆ slitPulseStrip) :
    ∃ (U : Set ℂ) (r C ε : ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ slitPulseStrip ∧
      0 < r ∧ 0 < C ∧ 0 < ε ∧
      ∀ s ∈ Icc (0 : ℝ) ε, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
        (∀ w ∈ U, g w ∈ closedBall w r ∧ g w ∈ slitPulseStrip ∧
          complexPulseMap s (g w) = w ∧
          (∀ z ∈ closedBall w r, complexPulseMap s z = w → z = g w) ∧
          HasDerivAt g (deriv (complexPulseMap s) (g w))⁻¹ w ∧
          ‖g w - w‖ ≤ C * s ∧ ‖deriv g w - 1‖ ≤ C * s) ∧
        (∀ T ∈ K,
          T + ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I ∈ U ∧
          ‖g (T + ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I) - T‖ ≤ C * s) := by
  classical
  obtain ⟨R, hR, hRS⟩ := hK.exists_cthickening_subset_open isOpen_slitPulseStrip hKS
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let U := thickening r K
  have hU : IsOpen U := isOpen_thickening
  have hKU : K ⊆ U := self_subset_thickening hr _
  have hdisks : ∀ w ∈ U, closedBall w r ⊆ cthickening R K := by
    intro w hw z hz
    obtain ⟨T, hT, hwT⟩ := mem_thickening_iff.mp hw
    apply mem_cthickening_of_dist_le z T R K hT
    have hz' := mem_closedBall.mp hz
    have htri := dist_triangle z w T
    linarith only [htri, hz', hwT, show r = R / 2 from rfl]
  have hUS : U ⊆ slitPulseStrip :=
    fun w hw => hRS (hdisks w hw (mem_closedBall_self hr.le))
  obtain ⟨A, hA, hbound⟩ :=
    exists_complexPulseMap_deviation_bound_of_subset_slitPulseStrip (hK.cthickening) hRS
  let C := 2 * A + 16 * Real.pi
  let ε := min (1 / 4) (min r 1 / (8 * (A + 16 * Real.pi + 1)))
  have hC : 0 < C := by dsimp [C]; positivity
  have hden : 0 < 8 * (A + 16 * Real.pi + 1) := by positivity
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (lt_min hr zero_lt_one) hden)
  refine ⟨U, r, C, ε, hU, hKU, hUS, hr, hC, hε, ?_⟩
  intro s hs
  have hs₀ : 0 ≤ s := hs.1
  have hsmax : s ≤ 1 / 4 := hs.2.trans (min_le_left _ _)
  have hsmall : s * (8 * (A + 16 * Real.pi + 1)) ≤ min r 1 :=
    (le_div_iff₀ hden).mp (hs.2.trans (min_le_right _ _))
  have hsum : A * s + 16 * Real.pi * s ≤ min r 1 / 8 := by
    linarith only [hsmall, hs₀]
  have hAs₀ : 0 ≤ A * s := mul_nonneg hA hs₀
  have hpis₀ : 0 ≤ 16 * Real.pi * s := by positivity
  have hAsr : A * s ≤ r / 8 := by linarith only [hsum, hpis₀, min_le_left r 1]
  have hAs₁ : A * s ≤ 1 / 2 := by linarith only [hsum, hpis₀, min_le_right r 1]
  have hshift : 16 * Real.pi * s < r := by
    linarith only [hsum, hAs₀, hr, min_le_left r 1]
  let f := complexPulseMap s
  have hd (w : ℂ) (hw : w ∈ U) (z : ℂ) (hz : z ∈ closedBall w r) :
      DifferentiableAt ℂ f z :=
    (hasDerivAt_complexPulseMap_of_mem_slitPulseStrip s (hRS (hdisks w hw hz))).differentiableAt
  have hb (w : ℂ) (hw : w ∈ U) (z : ℂ) (hz : z ∈ closedBall w r) :
      ‖f z - z‖ ≤ A * s ∧ ‖deriv f z - 1‖ ≤ 1 / 2 :=
    let h := hbound s ⟨hs₀, hsmax⟩ z (hdisks w hw hz)
    ⟨h.1, h.2.trans hAs₁⟩
  have htarget (w : ℂ) (hw : w ∈ U) : w ∈ ball (f w) ((1 - 1 / 2) * r) := by
    have hcenter := (hb w hw w (mem_closedBall_self hr.le)).1
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    linarith only [hcenter, hAsr, hr]
  have hex (w : ℂ) (hw : w ∈ U) : ∃! z, z ∈ closedBall w r ∧ f z = w :=
    existsUnique_preimage_closedBall_of_norm_deriv_sub_one_le hr (by norm_num)
      (hd w hw) (fun z hz => (hb w hw z hz).2) (htarget w hw)
  let g (w : ℂ) : ℂ := if hw : w ∈ U then (hex w hw).exists.choose else w
  have hg (w : ℂ) (hw : w ∈ U) : g w ∈ closedBall w r ∧ f (g w) = w := by
    simpa only [g, dite_eq_left hw] using (hex w hw).exists.choose_spec
  have huniq (w : ℂ) (hw : w ∈ U) (z : ℂ) (hz : z ∈ closedBall w r) (hfz : f z = w) :
      z = g w :=
    (hex w hw).unique ⟨hz, hfz⟩ (hg w hw)
  have hdev (w : ℂ) (hw : w ∈ U) : ‖g w - w‖ ≤ A * s := by
    simpa only [(hg w hw).2, norm_sub_rev w (g w)] using (hb w hw (g w) (hg w hw).1).1
  have hlocal (w : ℂ) (hw : w ∈ U) :
      AnalyticAt ℂ g w ∧ HasDerivAt g (deriv f (g w))⁻¹ w := by
    obtain ⟨k, hk, hkinv⟩ := exists_analyticOnNhd_inverse_ball_of_norm_deriv_sub_one_le
      hr (by norm_num) (hd w hw) (fun z hz => (hb w hw z hz).2)
    have hagree : g =ᶠ[𝓝 w] k := by
      filter_upwards [hU.mem_nhds hw, isOpen_ball.mem_nhds (htarget w hw),
        isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))] with v hv hvt hvw
      have hvwr := mem_ball.mp hvw
      have hgv : g v ∈ closedBall w r := by
        rw [mem_closedBall]
        have hgv' : dist (g v) v ≤ A * s := by
          rw [dist_eq_norm]
          exact hdev v hv
        linarith only [dist_triangle (g v) v w, hgv', hvwr, hAsr, hr]
      have hkv := hkinv v hvt
      have hsingle := existsUnique_preimage_closedBall_of_norm_deriv_sub_one_le
        hr (by norm_num : (1 / 2 : ℝ) < 1) (hd w hw) (fun z hz => (hb w hw z hz).2) hvt
      exact hsingle.unique ⟨hgv, (hg v hv).2⟩ ⟨ball_subset_closedBall hkv.1, hkv.2.1⟩
    have heq := hagree.eq_of_nhds
    refine ⟨(hk w (htarget w hw)).congr hagree.symm, ?_⟩
    rw [heq]
    exact (hkinv w (htarget w hw)).2.2.1.congr_of_eventuallyEq hagree
  refine ⟨g, fun w hw => (hlocal w hw).1, ?_, ?_⟩
  · intro w hw
    have hwg := hg w hw
    have hderiv := (hlocal w hw).2
    refine ⟨hwg.1, hRS (hdisks w hw hwg.1), hwg.2, huniq w hw, hderiv, ?_, ?_⟩
    · exact (hdev w hw).trans (by dsimp [C]; linarith only [hAs₀, hpis₀])
    · rw [hderiv.deriv]
      have h := (hbound s ⟨hs₀, hsmax⟩ (g w) (hdisks w hw hwg.1)).2
      exact (norm_inv_sub_one_le_two_mul h hAs₁).trans (by dsimp [C]; linarith only [hpis₀])
  · intro T hT
    let d : ℂ := ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hd₀ := sub_nonneg.mpr (pi_div_two_le_stripWidth hs₀ (hsmax.trans_lt (by norm_num)))
    have hdn : ‖d‖ ≤ 16 * Real.pi * s := by
      dsimp [d]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hd₀]
      exact stripWidth_sub_pi_div_two_le hs₀ hsmax
    have hdist : dist (T + d) T = ‖d‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have hw : T + d ∈ U :=
      mem_thickening_iff.mpr ⟨T, hT, hdist ▸ hdn.trans_lt hshift⟩
    refine ⟨hw, ?_⟩
    rw [← dist_eq_norm]
    have hdev' : dist (g (T + d)) (T + d) ≤ A * s := by
      rw [dist_eq_norm]
      exact hdev _ hw
    linarith only [dist_triangle (g (T + d)) (T + d) T, hdev', hdist, hdn, hAs₀,
      show C = 2 * A + 16 * Real.pi from rfl]

end NLW
