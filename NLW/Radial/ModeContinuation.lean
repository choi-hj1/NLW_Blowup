module

public import NLW.Radial.CenterEven
public import NLW.Radial.ModeBoundary

import NLW.Oscillator.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Continuation of real regular radial modes -/

public section

open Set
open ContinuousLinearMap (fst snd)
open scoped ContDiff Topology

namespace NLW

private noncomputable def modeLinear (l : ℕ) (c₁ c₀ : ℝ → ℝ) (x : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (snd ℝ ℝ ℝ).prod
    (c₀ x • fst ℝ ℝ ℝ + (c₁ x - (↑(2 * l + 2 : ℕ) : ℝ) / x) • snd ℝ ℝ ℝ)

private theorem modeLinear_continuousOn {l : ℕ} {c₁ c₀ : ℝ → ℝ} {J : Set ℝ}
    (h₁ : ContinuousOn c₁ J) (h₀ : ContinuousOn c₀ J) (hJ : ∀ x ∈ J, x ≠ 0) :
    ContinuousOn (modeLinear l c₁ c₀) J := by
  have hb := h₁.sub (continuousOn_const.div continuousOn_id hJ :
    ContinuousOn (fun x : ℝ => (↑(2 * l + 2 : ℕ) : ℝ) / x) J)
  exact (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (G := ℝ) ℝ).continuous.comp_continuousOn
    (continuousOn_const.prodMk
      ((h₀.smul continuousOn_const).add (hb.smul continuousOn_const)))

private theorem modeLinear_apply (l : ℕ) (h c₁ c₀ : ℝ → ℝ) (x u v : ℝ) :
    modeLinear l c₁ c₀ x (u, v) + (0, h x) =
      (v, h x + c₁ x * v + c₀ x * u - (↑(2 * l + 2 : ℕ) : ℝ) / x * v) := by
  change (v + 0, c₀ x * u + (c₁ x - (↑(2 * l + 2 : ℕ) : ℝ) / x) * v + h x) = _
  simp only [add_zero, Prod.mk.injEq, true_and]
  ring

private theorem exists_mode_continuation_on_Icc
    {l : ℕ} {r a p q t : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hs : IsRegularCenterSolution l r a h c₁ c₀ u v)
    (hh : ContinuousOn h (Icc p q)) (h₁ : ContinuousOn c₁ (Icc p q))
    (h₀ : ContinuousOn c₀ (Icc p q)) (hpq : ∀ x ∈ Icc p q, x ≠ 0)
    {b d : ℝ} (ht : t ∈ Icc b d)
    (hover : Icc b d ⊆ Icc p q) (hcenter : Icc b d ⊆ Icc (-r) r) :
    ∃ U V : ℝ → ℝ, EqOn U u (Icc b d) ∧ EqOn V v (Icc b d) ∧
      ∀ x ∈ Icc p q, HasDerivAt U (V x) x ∧
        HasDerivAt V
          (regularCenterSource h c₁ c₀ U V x - (↑(2 * l + 2 : ℕ) : ℝ) / x * V x) x := by
  have hL := modeLinear_continuousOn (l := l) h₁ h₀ hpq
  obtain ⟨w, hw, hw'⟩ := exists_hasDerivAt_affine_ode_on_Icc hL
    (continuousOn_const.prodMk hh : ContinuousOn (fun x => ((0 : ℝ), h x)) (Icc p q))
    (hover ht) (u t, v t)
  have hmatch : EqOn w (fun x => (u x, v x)) (Icc b d) := by
    apply eqOn_of_hasDerivWithinAt_affine_ode (hL.mono hover) ht
      (fun x hx => (hw' x (hover hx)).hasDerivWithinAt) _ hw
    intro x hx
    rw [modeLinear_apply]
    exact ((hs.hasDerivWithinAt_position x (hcenter hx)).prodMk
      (hs.hasDerivWithinAt_velocity x (hcenter hx) (hpq x (hover hx)))).mono hcenter
  refine ⟨fun x => (w x).1, fun x => (w x).2,
    fun x hx => congrArg Prod.fst (hmatch hx), fun x hx => congrArg Prod.snd (hmatch hx), ?_⟩
  intro x hx
  have hd := hw' x hx
  change HasDerivAt w (modeLinear l c₁ c₀ x ((w x).1, (w x).2) + (0, h x)) x at hd
  rw [modeLinear_apply] at hd
  refine ⟨?_, ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_fst', Prod.fst] using hd.hasFDerivAt.fst.hasDerivAt
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_snd', Prod.snd, regularCenterSource] using hd.hasFDerivAt.snd.hasDerivAt

namespace IsRegularCenterSolution

/-- Continue a real regular center solution to a larger closed symmetric interval.
The two ordinary evolutions agree with the original solution in both position and velocity
on their overlaps with the center interval. -/
theorem exists_continuation
    {l : ℕ} {r R a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) (hr : 0 < r) (hrR : r ≤ R)
    (hh : ContinuousOn h (Icc (-R) R)) (h₁ : ContinuousOn c₁ (Icc (-R) R))
    (h₀ : ContinuousOn c₀ (Icc (-R) R)) :
    ∃ U V : ℝ → ℝ, IsRegularCenterSolution l R a h c₁ c₀ U V ∧
      EqOn U u (Icc (-r) r) ∧ EqOn V v (Icc (-r) r) := by
  let s := r / 2
  have hs0 : 0 < s := half_pos hr
  have hsr : s < r := half_lt_self hr
  have hR : 0 < R := hr.trans_le hrR
  have hp : Icc s R ⊆ Icc (-R) R := Icc_subset_Icc_left (by linarith)
  have hn : Icc (-R) (-s) ⊆ Icc (-R) R := Icc_subset_Icc_right (by linarith)
  obtain ⟨up, vp, eup, evp, hdp⟩ :=
    exists_mode_continuation_on_Icc hs (hh.mono hp) (h₁.mono hp) (h₀.mono hp)
      (fun x hx => (hs0.trans_le hx.1).ne') (t := s) (b := s) (d := r) ⟨le_rfl, hsr.le⟩
      (Icc_subset_Icc_right hrR) (Icc_subset_Icc_left (by linarith))
  obtain ⟨un, vn, eun, evn, hdn⟩ :=
    exists_mode_continuation_on_Icc hs (hh.mono hn) (h₁.mono hn) (h₀.mono hn)
      (fun x hx => (hx.2.trans_lt (neg_lt_zero.mpr hs0)).ne) (t := -s) (b := -r) (d := -s)
      ⟨neg_le_neg hsr.le, le_rfl⟩ (Icc_subset_Icc_left (neg_le_neg hrR))
      (Icc_subset_Icc_right (by linarith))
  let patch (f fn fp : ℝ → ℝ) (x : ℝ) := if x < -s then fn x else if s < x then fp x else f x
  let U := patch u un up
  let V := patch v vn vp
  have agree (f fn fp : ℝ → ℝ) (en : EqOn fn f (Icc (-r) (-s)))
      (ep : EqOn fp f (Icc s r)) :
      EqOn (patch f fn fp) f (Icc (-r) r) ∧
      EqOn (patch f fn fp) fn (Icc (-R) (-s)) ∧
      EqOn (patch f fn fp) fp (Icc s R) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      by_cases hxn : x < -s
      · simpa only [patch, ite_eq_left hxn] using en ⟨hx.1, hxn.le⟩
      by_cases hxp : s < x
      · simpa only [patch, ite_eq_right hxn, ite_eq_left hxp] using ep ⟨hxp.le, hx.2⟩
      · simp only [patch, ite_eq_right hxn, ite_eq_right hxp]
    · intro x hx
      rcases hx.2.lt_or_eq with hxn | rfl
      · simp only [patch, ite_eq_left hxn]
      · have hns : -s ≤ s := neg_le_self hs0.le
        simpa only [patch, lt_irrefl, ite_false, not_lt_of_ge hns] using
          (en ⟨neg_le_neg hsr.le, le_rfl⟩).symm
    · intro x hx
      rcases hx.1.lt_or_eq with hxp | he
      · have hxn : ¬ x < -s := by linarith
        simp only [patch, ite_eq_right hxn, ite_eq_left hxp]
      · subst x
        have hns : -s ≤ s := neg_le_self hs0.le
        simpa only [patch, not_lt_of_ge hns, lt_irrefl, ite_false] using
          (ep ⟨le_rfl, hsr.le⟩).symm
  obtain ⟨eu, eUn, eUp⟩ := agree u un up eun eup
  obtain ⟨ev, eVn, eVp⟩ := agree v vn vp evn evp
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have local_data (x : ℝ) (hx : x ∈ Icc (-R) R) :
      ∃ (J : Set ℝ) (f g : ℝ → ℝ), x ∈ J ∧ J ∈ 𝓝[Icc (-R) R] x ∧
        EqOn U f J ∧ EqOn V g J ∧ ContinuousWithinAt g J x ∧
        HasDerivWithinAt f (g x) J x ∧
        (x ≠ 0 → HasDerivWithinAt g
          (regularCenterSource h c₁ c₀ f g x - (↑(2 * l + 2 : ℕ) : ℝ) / x * g x) J x) := by
    by_cases hxn : x < -s
    · have hxJ : x ∈ Icc (-R) (-s) := ⟨hx.1, hxn.le⟩
      obtain ⟨hu, hv⟩ := hdn x hxJ
      refine ⟨_, _, _, hxJ, ?_, eUn, eVn, hv.continuousAt.continuousWithinAt,
        hu.hasDerivWithinAt, fun _ => hv.hasDerivWithinAt⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hxn))
        (fun _ hy => ⟨hy.1.1, hy.2.le⟩)
    by_cases hxp : s < x
    · have hxJ : x ∈ Icc s R := ⟨hxp.le, hx.2⟩
      obtain ⟨hu, hv⟩ := hdp x hxJ
      refine ⟨_, _, _, hxJ, ?_, eUp, eVp, hv.continuousAt.continuousWithinAt,
        hu.hasDerivWithinAt, fun _ => hv.hasDerivWithinAt⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hxp))
        (fun _ hy => ⟨hy.2.le, hy.1.2⟩)
    · have hxJ : x ∈ Ioo (-r) r :=
        ⟨(neg_lt_neg hsr).trans_le (le_of_not_gt hxn), (le_of_not_gt hxp).trans_lt hsr⟩
      have hxJ' := Ioo_subset_Icc_self hxJ
      exact ⟨_, _, _, hxJ', mem_nhdsWithin_of_mem_nhds
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxJ) Ioo_subset_Icc_self),
        eu, ev, hs.continuous_velocity x hxJ', hs.hasDerivWithinAt_position x hxJ',
        hs.hasDerivWithinAt_velocity x hxJ'⟩
  refine ⟨U, V, ⟨(eu hzero).trans hs.value_zero, (ev hzero).trans hs.velocity_zero, ?_, ?_, ?_⟩,
    eu, ev⟩
  · intro x hx
    obtain ⟨J, f, g, hxJ, hJ, eU, eV, hc, _, _⟩ := local_data x hx
    exact (hc.congr_of_mem eV hxJ).mono_of_mem_nhdsWithin hJ
  · intro x hx
    obtain ⟨J, f, g, hxJ, hJ, eU, eV, _, hd, _⟩ := local_data x hx
    rw [eV hxJ]
    exact (hd.congr_of_mem eU hxJ).mono_of_mem_nhdsWithin hJ
  · intro x hx hx0
    obtain ⟨J, f, g, hxJ, hJ, eU, eV, _, _, hd⟩ := local_data x hx
    simp only [regularCenterSource, eU hxJ, eV hxJ]
    exact ((hd hx0).congr_of_mem eV hxJ).mono_of_mem_nhdsWithin hJ

/-- With smooth coefficients, continuation gives smooth position and velocity on the
entire closed interval, including the center and the two gluing radii. -/
theorem exists_smooth_continuation
    {l : ℕ} {r R a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) (hr : 0 < r) (hrR : r ≤ R)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-R) R))
    (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-R) R)) :
    ∃ U V : ℝ → ℝ, IsRegularCenterSolution l R a h c₁ c₀ U V ∧
      EqOn U u (Icc (-r) r) ∧ EqOn V v (Icc (-r) r) ∧
      ContDiffOn ℝ ∞ U (Icc (-R) R) ∧ ContDiffOn ℝ ∞ V (Icc (-R) R) := by
  obtain ⟨U, V, hUV, hu, hv⟩ := hs.exists_continuation hr hrR
    hh.continuousOn h₁.continuousOn h₀.continuousOn
  exact ⟨U, V, hUV, hu, hv, hUV.contDiffOn (hr.trans_le hrR) hh h₁ h₀⟩

/-- With even forcing and zeroth-order coefficient and odd first-order coefficient,
the real center solution is a smooth regular mode with the same quotient at zero. -/
theorem regularModeSolution
    {l : ℕ} {R a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hs : IsRegularCenterSolution l R a h c₁ c₀ u v) (hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-R) R))
    (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-R) R))
    (eh : ∀ x ∈ Icc (-R) R, h (-x) = h x)
    (e₁ : ∀ x ∈ Icc (-R) R, c₁ (-x) = -c₁ x)
    (e₀ : ∀ x ∈ Icc (-R) R, c₀ (-x) = c₀ x) :
    RegularModeSolution l R c₀ c₁ h u := by
  have hsub : Icc 0 R ⊆ Icc (-R) R := Icc_subset_Icc_left (neg_nonpos.mpr hR.le)
  have hpar := hs.parity hR hh.continuousOn h₁.continuousOn h₀.continuousOn eh e₁ e₀
  refine ⟨(hs.contDiffOn hR hh h₁ h₀).1, fun x hx => (hpar x (hsub hx)).1,
    ⟨v, fun x hx => (hs.hasDerivWithinAt_position x (hsub hx)).mono hsub, ?_⟩⟩
  intro x hx
  refine ((hs.hasDerivWithinAt_velocity x (hsub (Ioc_subset_Icc_self hx)) hx.1.ne').mono
    hsub).congr_deriv ?_
  simp only [regularCenterSource, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

end IsRegularCenterSolution

/-- Continuous coefficients on a closed symmetric interval give a unique regular
real solution there for each prescribed central value. -/
theorem exists_regularCenterSolution_on_Icc (l : ℕ) {R : ℝ} (hR : 0 < R) (a : ℝ)
    {h c₁ c₀ : ℝ → ℝ} (hh : ContinuousOn h (Icc (-R) R))
    (h₁ : ContinuousOn c₁ (Icc (-R) R)) (h₀ : ContinuousOn c₀ (Icc (-R) R)) :
    ∃ U V, IsRegularCenterSolution l R a h c₁ c₀ U V ∧
      ∀ u v, IsRegularCenterSolution l R a h c₁ c₀ u v →
        EqOn u U (Icc (-R) R) ∧ EqOn v V (Icc (-R) R) := by
  obtain ⟨r, hr, hrR, u, v, hs, _⟩ := exists_regularCenterSolution l hR a hh h₁ h₀
  obtain ⟨U, V, hUV, _, _⟩ := hs.exists_continuation hr hrR hh h₁ h₀
  exact ⟨U, V, hUV, fun _ _ huv => huv.eqOn hUV hR hh h₁ h₀⟩

/-- At every positive outer radius, smooth coefficients with the center parities
give a smooth even real radial quotient with any prescribed center value. -/
theorem exists_regularModeSolution (l : ℕ) {R : ℝ} (hR : 0 < R) (a : ℝ)
    {h c₁ c₀ : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Icc (-R) R))
    (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-R) R)) (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-R) R))
    (eh : ∀ x ∈ Icc (-R) R, h (-x) = h x)
    (e₁ : ∀ x ∈ Icc (-R) R, c₁ (-x) = -c₁ x)
    (e₀ : ∀ x ∈ Icc (-R) R, c₀ (-x) = c₀ x) :
    ∃ u, RegularModeSolution l R c₀ c₁ h u ∧ u 0 = a := by
  obtain ⟨u, v, hs, _⟩ := exists_regularCenterSolution_on_Icc l hR a
    hh.continuousOn h₁.continuousOn h₀.continuousOn
  exact ⟨u, hs.regularModeSolution hR hh h₁ h₀ eh e₁ e₀, hs.value_zero⟩

end NLW
