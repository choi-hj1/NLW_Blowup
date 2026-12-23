module

public import NLW.Oscillator.TailEstimate
public import NLW.Oscillator.TailGluing

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Oscillator tail rectangles and analytic uniqueness on overlaps -/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

/-- The closed rectangle with real bounds `a, b` and imaginary bounds `c, d`. -/
@[expose] def complexRectangle (a b c d : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d}

/-- Membership in a closed complex rectangle is coordinatewise. -/
theorem mem_complexRectangle {a b c d : ℝ} {z : ℂ} :
    z ∈ complexRectangle a b c d ↔ z.re ∈ Icc a b ∧ z.im ∈ Icc c d :=
  Iff.rfl

/-- Complex rectangles are convex over the real scalars. -/
theorem convex_complexRectangle (a b c d : ℝ) : Convex ℝ (complexRectangle a b c d) :=
  ((convex_Icc a b).linear_preimage Complex.reLm).inter
    ((convex_Icc c d).linear_preimage Complex.imLm)

/-- A rectangle extending by `e` past the last real center is covered by the
radius-`r` disks when the far corner has squared distance less than `r ^ 2`. -/
theorem complexRectangle_subset_iUnion_ball {a b e H r : ℝ} (hab : a ≤ b)
    (he : 0 ≤ e) (hr : 0 < r) (hcorner : e ^ 2 + H ^ 2 < r ^ 2) :
    complexRectangle a (b + e) (-H) H ⊆ ⋃ x : Icc a b, ball (x.val : ℂ) r := by
  intro z hz
  obtain ⟨⟨hleft, hright⟩, ⟨hbottom, htop⟩⟩ := mem_complexRectangle.mp hz
  let x : Icc a b := ⟨min z.re b, le_min hleft hab, min_le_right _ _⟩
  have hx₀ : 0 ≤ z.re - x.val := sub_nonneg.mpr (min_le_left _ _)
  have hx₁ : z.re - x.val ≤ e := by
    change z.re - min z.re b ≤ e
    rcases le_total z.re b with h | h
    · rwa [min_eq_left h, sub_self]
    · rw [min_eq_right h]
      exact sub_le_iff_le_add'.mpr hright
  have hxSq := pow_le_pow_left₀ hx₀ hx₁ 2
  have hySq : z.im ^ 2 ≤ H ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg z.im) (abs_le.mpr ⟨hbottom, htop⟩) 2
  refine mem_iUnion.mpr ⟨x, ?_⟩
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, ← sq, ← sq]
  exact (add_le_add hxSq hySq).trans_lt hcorner

private theorem stripWidth_le_fifteen_div_eight {s : ℝ} (hs : 0 ≤ s)
    (hsmax : s ≤ 1 / 1024) : stripWidth s ≤ 15 / 8 := by
  have hsin := Real.sin_gt_sub_cube (x := 7 / 8) (by norm_num)
  norm_num at hsin
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (show (3 : ℝ) / 4 ≤ Real.sin (7 / 8) by linarith only [hsin]) 2
  have hcos : Real.cos (7 / 4) < 0 := by
    rw [show (7 / 4 : ℝ) = 2 * (7 / 8) by norm_num, Real.cos_two_mul_eq_one_sub]
    norm_num at hsq
    linarith only [hsq]
  have hpi : Real.pi / 2 < 7 / 4 := by
    by_contra! h
    exact hcos.not_ge (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h⟩)
  have hupper := (stripWidth_tail_bounds hs (by linarith only [hsmax])).2.1
  linarith only [hupper, hpi, hsmax]

/-- For a positive tail parameter at most `1/1024`, the radius-two disks
centered on `[64, T_s]` cover the closed rectangle through `T_s + 1/4`
at every height between `-K_s` and `K_s`. -/
theorem tailRectangle_subset_iUnion_ball {s : ℝ} (hs : 0 < s) (hsmax : s ≤ 1 / 1024) :
    complexRectangle 64 (pulseEnd s + 1 / 4) (-stripWidth s) (stripWidth s) ⊆
      ⋃ x : Icc (64 : ℝ) (pulseEnd s), ball (x.val : ℂ) 2 := by
  have hend : (64 : ℝ) ≤ pulseEnd s :=
    ((le_div_iff₀ (mul_pos zero_lt_two hs)).mpr (by linarith only [hsmax])).trans
      (inv_two_mul_le_pulseEnd hs)
  have hwidth₀ : 0 ≤ stripWidth s :=
    Real.pi_div_two_pos.le.trans (pi_div_two_le_stripWidth hs.le (by linarith only [hsmax]))
  have hwidthSq := pow_le_pow_left₀ hwidth₀ (stripWidth_le_fifteen_div_eight hs.le hsmax) 2
  apply complexRectangle_subset_iUnion_ball hend (by norm_num) (by norm_num)
  norm_num at hwidthSq ⊢
  linarith only [hwidthSq]

/-- Two functions analytic on neighborhoods of a preconnected domain agree
throughout it if they agree along a nonempty open real subinterval it contains. -/
theorem eqOn_of_analyticOnNhd_of_eqOn_real_Ioo
    {U : Set ℂ} {F G : ℂ → ℂ} {p q : ℝ}
    (hU : IsPreconnected U) (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    (hpq : p < q) (hreal : MapsTo Complex.ofReal (Ioo p q) U)
    (heq : EqOn (fun t : ℝ => F (t : ℂ)) (fun t : ℝ => G (t : ℂ)) (Ioo p q)) :
    EqOn F G U := by
  obtain ⟨m, hpm, hmq⟩ := exists_between hpq
  apply hF.eqOn_of_preconnected_of_mem_closure hG hU (hreal ⟨hpm, hmq⟩)
  have hm : m ∈ closure (Ioo m q) := by
    rw [closure_Ioo hmq.ne]
    exact ⟨le_rfl, hmq.le⟩
  have himage : (m : ℂ) ∈ closure (Complex.ofReal '' Ioo m q) :=
    image_closure_subset_closure_image Complex.isometry_ofReal.continuous ⟨m, hm, rfl⟩
  refine closure_mono ?_ himage
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨heq ⟨hpm.trans ht.1, ht.2⟩,
    fun h => ht.1.ne (Complex.isometry_ofReal.injective (mem_singleton_iff.mp h)).symm⟩

/-- Analytic functions on two rectangles agree on their entire intersection if
they agree along any nonempty open real subinterval of the intersection. The
real and imaginary bounds of the rectangles may be chosen independently. -/
theorem eqOn_complexRectangle_inter_of_eqOn_real_Ioo
    {a b c d a' b' c' d' p q : ℝ} {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (complexRectangle a b c d))
    (hG : AnalyticOnNhd ℂ G (complexRectangle a' b' c' d'))
    (hpq : p < q)
    (hreal : MapsTo Complex.ofReal (Ioo p q)
      (complexRectangle a b c d ∩ complexRectangle a' b' c' d'))
    (heq : EqOn (fun t : ℝ => F (t : ℂ)) (fun t : ℝ => G (t : ℂ)) (Ioo p q)) :
    EqOn F G (complexRectangle a b c d ∩ complexRectangle a' b' c' d') :=
  eqOn_of_analyticOnNhd_of_eqOn_real_Ioo
    (((convex_complexRectangle a b c d).inter
      (convex_complexRectangle a' b' c' d')).isPreconnected)
    (hF.mono inter_subset_left) (hG.mono inter_subset_right) hpq hreal heq

/-- The translated comparison from each tail disk holds for a single analytic
potential on the enlarged rectangle, with the original potential as its real
trace through the pulse endpoint. -/
theorem exists_analyticOnNhd_oscillator_tailRectangle
    {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hmax : pulseExponent p ≤ 1 / 1024) :
    let s := pulseExponent p
    let f := fun t : ℝ => (p : ℝ) * P (t / η) ^ (p - 1) / η ^ 2
    ∃ W : ℂ → ℂ,
      AnalyticOnNhd ℂ W (complexRectangle 64 (pulseEnd s + 1 / 4)
        (-stripWidth s) (stripWidth s)) ∧
      (∀ t ∈ Icc 64 (pulseEnd s), W (t : ℂ) = (f t : ℂ)) ∧
      ∀ t ∈ Icc 64 (pulseEnd s), ∀ y ∈ Icc 0 (stripWidth s),
        ‖W ((t : ℂ) + (y : ℂ) * Complex.I) - 2 / Complex.cosh
          ((t : ℂ) + ((y - (stripWidth s - Real.pi / 2) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤
          800 * s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
  dsimp only
  let s := pulseExponent p
  let f := fun t : ℝ => (p : ℝ) * P (t / η) ^ (p - 1) / η ^ 2
  have hs : 0 < s := by
    change 0 < pulseExponent p
    unfold pulseExponent
    positivity
  have hmax' : s ≤ 1 / 16 := by linarith only [hmax]
  have hdisks (x : Icc (64 : ℝ) (pulseEnd s)) :=
    exists_oscillator_tail_potential_disk hp hη hscale hP hv hP₀ hv₀ hmax'
      x.property.1 x.property.2
  choose F hF hlocal _ hcomparison using hdisks
  have hf : AnalyticOnNhd ℝ f (Icc 64 (pulseEnd s)) := by
    intro t ht
    let x : Icc (64 : ℝ) (pulseEnd s) := ⟨t, ht⟩
    have hcomplex := hF x (x.val : ℂ) (mem_ball_self (by norm_num : (0 : ℝ) < 2))
    have htrace : AnalyticAt ℝ (fun u : ℝ => F x (u : ℂ)) t :=
      hcomplex.restrictScalars.compContinuousLinearMap (u := Complex.ofRealCLM)
    have hre : AnalyticAt ℝ (fun u : ℝ => (F x (u : ℂ)).re) t :=
      (Complex.reCLM.analyticAt (F x (t : ℂ))).comp
        (f := fun u : ℝ => F x (u : ℂ)) htrace
    apply hre.congr
    filter_upwards [hlocal x] with u hu
    rw [hu, Complex.ofReal_re]
  obtain ⟨W, hW, hWdisk, hWreal⟩ :=
    exists_analyticOnNhd_tail_ball_union hf F hF
      (fun x => (hlocal x).filter_mono nhdsWithin_le_nhds)
  refine ⟨W, hW.mono (tailRectangle_subset_iUnion_ball hs hmax), hWreal, ?_⟩
  intro t ht y hy
  let x : Icc (64 : ℝ) (pulseEnd s) := ⟨t, ht⟩
  obtain ⟨hz, hbound⟩ := hcomparison x y hy
  rw [hWdisk x hz]
  exact hbound

end NLW
