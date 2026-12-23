module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Balance laws on shrinking chart disks

Section 4.4, Domains: a balance law in the independent variables `Θ, y` is integrated over a
shrinking disk times the torus. The product is treated as a topological group with an invariant
measure, and the coordinate derivatives are derivatives along one-parameter curves. A smooth inward
cutoff replaces the indicator of the disk, so no boundary trace of the derivatives is needed.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped BigOperators Topology ContDiff

variable {G J : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
private theorem boot_integrable_of_zero_off {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {f : G → ℝ} (hf : Continuous f) {K : Set G} (hK : IsCompact K) (hz : ∀ x ∉ K, f x = 0) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)

/-- Integration by parts in one chart variable: the derivative along a
one-parameter curve of a function vanishing off a compact set has zero
integral for an invariant measure. -/
theorem integral_translation_deriv_eq_zero (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsAddLeftInvariant] {γ : ℝ → G} (hγ : Continuous γ) (hγ₀ : γ 0 = 0)
    {f q : G → ℝ} (hf : Continuous f) (hq : Continuous q)
    {K : Set G} (hK : IsCompact K) (hfK : ∀ x ∉ K, f x = 0) (hqK : ∀ x ∉ K, q x = 0)
    (hd : ∀ s x, HasDerivAt (fun r ↦ f (x + γ r)) (q (x + γ s)) s) :
    (∫ x, q x ∂μ) = 0 := by
  let K' : Set G := (fun p : G × ℝ ↦ p.1 - γ p.2) '' (K ×ˢ Icc (-1 : ℝ) 1)
  have hK' : IsCompact K' := (hK.prod isCompact_Icc).image
    (continuous_fst.sub (hγ.comp continuous_snd))
  obtain ⟨M, hM⟩ := hK.bddAbove_image hq.norm.continuousOn
  let bound : G → ℝ := K'.indicator fun _ ↦ max M 0
  have hbound : Integrable bound μ :=
    (integrable_indicator_iff hK'.measurableSet).mpr
      (integrableOn_const hK'.measure_lt_top.ne)
  have hle (x : G) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) : ‖q (x + γ s)‖ ≤ bound x := by
    by_cases hx : x + γ s ∈ K
    · have hx' : x ∈ K' := ⟨(x + γ s, s), ⟨hx, Ioo_subset_Icc_self hs⟩, add_sub_cancel_right _ _⟩
      rw [show bound x = max M 0 from indicator_of_mem hx' _]
      exact (hM ⟨x + γ s, hx, rfl⟩).trans (le_max_left _ _)
    · rw [hqK _ hx, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) x
  have hi : Integrable (fun x ↦ f (x + γ 0)) μ := by
    simpa only [hγ₀, add_zero] using boot_integrable_of_zero_off (μ := μ) hf hK hfK
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x ↦ f (x + γ s)) (F' := fun s x ↦ q (x + γ s)) (x₀ := (0 : ℝ)) (bound := bound)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun s ↦ (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    hi (hq.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ hle x s hs) hbound
    (Eventually.of_forall fun x s _ ↦ hd s x)).2
  have he : (fun s ↦ ∫ x, f (x + γ s) ∂μ) = fun _ ↦ ∫ x, f x ∂μ := by
    funext s
    exact integral_add_right_eq_self f (γ s)
  rw [he] at h
  simpa only [hγ₀, add_zero] using h.unique (hasDerivAt_const (0 : ℝ) (∫ x, f x ∂μ))

private theorem boot_hasDerivAt_integral {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {a b t : ℝ} {f q : ℝ → G → ℝ} (ht : t ∈ Ioo a b) {K : Set G} (hK : IsCompact K)
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ (univ : Set G)))
    (hq : ContinuousOn (uncurry q) (Icc a b ×ˢ (univ : Set G)))
    (hfK : ∀ s ∈ Icc a b, ∀ x ∉ K, f s x = 0) (hqK : ∀ s ∈ Icc a b, ∀ x ∉ K, q s x = 0)
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (f · x) (q s x) s) :
    HasDerivAt (fun s ↦ ∫ x, f s x ∂μ) (∫ x, q t x ∂μ) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).bddAbove_image
    (hq.norm.mono (prod_mono_right (subset_univ K)))
  let bound : G → ℝ := K.indicator fun _ ↦ max M 0
  have hbound : Integrable bound μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hfc (s : ℝ) (hs : s ∈ Icc a b) : Continuous (f s) := continuousOn_univ.mp (hf.uncurry_left s hs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
    (Ioo_mem_nhds ht.1 ht.2) (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun s hs ↦ (hfc s (Ioo_subset_Icc_self hs)).aestronglyMeasurable)
    (boot_integrable_of_zero_off (hfc t (Ioo_subset_Icc_self ht)) hK
      (hfK t (Ioo_subset_Icc_self ht)))
    (continuousOn_univ.mp (hq.uncurry_left t (Ioo_subset_Icc_self ht))).aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ ?_) hbound
    (Eventually.of_forall fun x s hs ↦ hd s hs x)).2
  by_cases hx : x ∈ K
  · rw [show bound x = max M 0 from indicator_of_mem hx _]
    exact (hM ⟨(s, x), ⟨Ioo_subset_Icc_self hs, hx⟩, rfl⟩).trans (le_max_left _ _)
  · rw [hqK s (Ioo_subset_Icc_self hs) x hx, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) x

/-- Smooth inward cutoff of the chart disk `H(t) < height`. -/
@[expose] noncomputable def bootCutoff (n : ℕ) (H : ℝ → ℝ) (height : G → ℝ) (t : ℝ) (x : G) : ℝ :=
  Real.smoothTransition ((n : ℝ) * (height x - H t))

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The cutoff takes values in the unit interval. -/
theorem bootCutoff_mem (n : ℕ) (H : ℝ → ℝ) (height : G → ℝ) (t : ℝ) (x : G) :
    0 ≤ bootCutoff n H height t x ∧ bootCutoff n H height t x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The cutoff vanishes outside the disk. -/
theorem bootCutoff_eq_zero (n : ℕ) {H : ℝ → ℝ} {height : G → ℝ} {t : ℝ} {x : G}
    (h : height x ≤ H t) : bootCutoff n H height t x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr h))

private noncomputable def bootCutFactor (n : ℕ) (H : ℝ → ℝ) (height : G → ℝ) (t : ℝ) (x : G) : ℝ :=
  (n : ℝ) * deriv Real.smoothTransition ((n : ℝ) * (height x - H t))

private theorem boot_transition_deriv_zero {z : ℝ} (hz : z ≤ 0) :
    deriv Real.smoothTransition z = 0 := by
  have hc : Real.smoothTransition =ᶠ[𝓝[≤] z] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Real.smoothTransition.zero_of_nonpos (hy.trans hz)
  have hd := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) z).hasDerivAt
  rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
    Filter.EventuallyEq.derivWithin_eq hc (Real.smoothTransition.zero_of_nonpos hz)]
  exact congrFun (derivWithin_zero (𝕜 := ℝ) (F := ℝ) _) _

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem bootCutFactor_eq_zero (n : ℕ) {H : ℝ → ℝ} {height : G → ℝ} {t : ℝ} {x : G}
    (h : height x ≤ H t) : bootCutFactor n H height t x = 0 := by
  rw [bootCutFactor, boot_transition_deriv_zero
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr h)), mul_zero]

private theorem bootCut_hasDerivAt {n : ℕ} {g : ℝ → ℝ} {u t : ℝ} (hg : HasDerivAt g u t) :
    HasDerivAt (fun s ↦ Real.smoothTransition ((n : ℝ) * g s))
      (((n : ℝ) * deriv Real.smoothTransition ((n : ℝ) * g t)) * u) t := by
  have hd : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((n : ℝ) * g t)) ((n : ℝ) * g t) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      ((n : ℝ) * g t)).hasDerivAt
  have hc := hd.comp t (hg.const_mul (n : ℝ))
  exact hc.congr_deriv (by ring)

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The disk cutoff is jointly continuous on the closed time interval. -/
theorem continuousOn_bootCutoff (n : ℕ) {H : ℝ → ℝ} {height : G → ℝ} {a b : ℝ}
    (hH : ContinuousOn H (Icc a b)) (hh : Continuous height) :
    ContinuousOn (uncurry (bootCutoff n H height)) (Icc a b ×ˢ (univ : Set G)) :=
  Real.smoothTransition.continuous.comp_continuousOn (continuousOn_const.mul
    ((hh.comp continuous_snd).continuousOn.sub (hH.comp continuousOn_fst fun _ h ↦ h.1)))

variable [Fintype J]

/-- Section 4.4, Domains: a balance law `∂ₛ e + ∑ⱼ Xⱼ pⱼ ≤ B` inside the moving disk integrates to
`E' ≤ ∫ χ B` for every smooth inward cutoff `χ`, provided the normal flux is at most the boundary
speed times the energy. The disks stay in one compact set of the chart, and the bulk inequality is
used only inside the disk. -/
theorem bootCutoff_energy {μ : Measure G} [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant]
    {γ : J → ℝ → G} (hγ : ∀ j, Continuous (γ j)) (hγ₀ : ∀ j, γ j 0 = 0)
    {a b : ℝ} {H H' : ℝ → ℝ} (hHd : ∀ t ∈ Icc a b, HasDerivAt H (H' t) t)
    (hHc : ContinuousOn H' (Icc a b))
    {height : G → ℝ} (hh : Continuous height) {hx : J → G → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r ↦ height (x + γ j r)) (hx j (x + γ j s)) s)
    {K : Set G} (hK : IsCompact K) (hKH : ∀ t ∈ Icc a b, ∀ x ∉ K, height x ≤ H t)
    {e q B : ℝ → G → ℝ} {p d : J → ℝ → G → ℝ}
    (he : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set G)))
    (hq : ContinuousOn (uncurry q) (Icc a b ×ˢ (univ : Set G)))
    (htime : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (e · x) (q t x) t)
    (hp : ∀ t ∈ Ioo a b, ∀ j, Continuous (p j t))
    (hd : ∀ t ∈ Ioo a b, ∀ j, Continuous (d j t))
    (hspace : ∀ t ∈ Ioo a b, ∀ j s x,
      HasDerivAt (fun r ↦ p j t (x + γ j r)) (d j t (x + γ j s)) s)
    (hB : ∀ t ∈ Ioo a b, Continuous (B t))
    (hbulk : ∀ t ∈ Ioo a b, ∀ x, H t < height x → q t x + ∑ j, d j t x ≤ B t x)
    (hspeed : ∀ t ∈ Ioo a b, ∀ x, H t < height x →
      ∑ j, hx j x * p j t x ≤ H' t * e t x)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ E' : ℝ, HasDerivAt (fun s ↦ ∫ x, bootCutoff n H height s x * e s x ∂μ) E' t ∧
      E' ≤ ∫ x, bootCutoff n H height t x * B t x ∂μ := by
  have ht' := Ioo_subset_Icc_self ht
  let χ := bootCutoff n H height
  let ψ := bootCutFactor n H height
  let Q (s : ℝ) (x : G) := -(ψ s x * H' s) * e s x + χ s x * q s x
  let D (j : J) (x : G) := (ψ t x * hx j x) * p j t x + χ t x * d j t x
  have hHcont : ContinuousOn H (Icc a b) := fun s hs ↦ (hHd s hs).continuousAt.continuousWithinAt
  have harg : ContinuousOn (fun z : ℝ × G ↦ (n : ℝ) * (height z.2 - H z.1))
      (Icc a b ×ˢ (univ : Set G)) := continuousOn_const.mul
    ((hh.comp continuous_snd).continuousOn.sub (hHcont.comp continuousOn_fst fun _ h ↦ h.1))
  have hχ : ContinuousOn (uncurry χ) (Icc a b ×ˢ (univ : Set G)) :=
    continuousOn_bootCutoff n hHcont hh
  have hψ : ContinuousOn (uncurry ψ) (Icc a b ×ˢ (univ : Set G)) := continuousOn_const.mul
    (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).comp_continuousOn harg)
  have hχt : Continuous (χ t) := continuousOn_univ.mp (hχ.uncurry_left t ht')
  have hψt : Continuous (ψ t) := continuousOn_univ.mp (hψ.uncurry_left t ht')
  have hχ₀ (s : ℝ) (hs : s ∈ Icc a b) (x : G) (hx' : x ∉ K) : χ s x = 0 :=
    bootCutoff_eq_zero n (hKH s hs x hx')
  have hψ₀ (s : ℝ) (hs : s ∈ Icc a b) (x : G) (hx' : x ∉ K) : ψ s x = 0 :=
    bootCutFactor_eq_zero n (hKH s hs x hx')
  have hQ : ContinuousOn (uncurry Q) (Icc a b ×ˢ (univ : Set G)) :=
    ((hψ.mul (hHc.comp continuousOn_fst fun _ h ↦ h.1)).neg.mul he).add (hχ.mul hq)
  have hQ₀ (s : ℝ) (hs : s ∈ Icc a b) (x : G) (hx' : x ∉ K) : Q s x = 0 := by
    simp only [Q, hχ₀ s hs x hx', hψ₀ s hs x hx', zero_mul, neg_zero, add_zero]
  have hQa := boot_hasDerivAt_integral (μ := μ) (f := fun s x ↦ χ s x * e s x) (q := Q) ht hK
    (hχ.mul he) hQ (fun s hs x hx' ↦ by simp only [hχ₀ s hs x hx', zero_mul]) hQ₀
    (fun s hs x ↦ by
      have h := bootCut_hasDerivAt (n := n)
        ((hasDerivAt_const s (height x)).sub (hHd s (Ioo_subset_Icc_self hs)))
      simpa only [Q, χ, ψ, bootCutoff, bootCutFactor, Pi.sub_apply, zero_sub, mul_neg, neg_mul]
        using h.fun_mul (htime s hs x))
  have hDc (j : J) : Continuous (D j) :=
    ((hψt.mul (hhx j)).mul (hp t ht j)).add (hχt.mul (hd t ht j))
  have hD₀ (j : J) (x : G) (hx' : x ∉ K) : D j x = 0 := by
    simp only [D, hχ₀ t ht' x hx', hψ₀ t ht' x hx', zero_mul, add_zero]
  have hDz (j : J) : (∫ x, D j x ∂μ) = 0 := by
    refine integral_translation_deriv_eq_zero μ (hγ j) (hγ₀ j) (hχt.mul (hp t ht j)) (hDc j) hK
      (fun x hx' ↦ mul_eq_zero_of_left (hχ₀ t ht' x hx') _) (hD₀ j) fun s x ↦ ?_
    exact (bootCut_hasDerivAt (n := n) ((hflow j s x).sub_const (H t))).mul (hspace t ht j s x)
  have hiD (j : J) : Integrable (D j) μ := boot_integrable_of_zero_off (hDc j) hK (hD₀ j)
  have hsum : (∫ x, ∑ j, D j x ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun j _ ↦ hiD j)]
    simp only [hDz, Finset.sum_const_zero]
  have hiQ : Integrable (Q t) μ := boot_integrable_of_zero_off
    (continuousOn_univ.mp (hQ.uncurry_left t ht')) hK (hQ₀ t ht')
  have hiS : Integrable (fun x ↦ ∑ j, D j x) μ := integrable_finsetSum _ (fun j _ ↦ hiD j)
  have hiB : Integrable (fun x ↦ χ t x * B t x) μ := boot_integrable_of_zero_off
    (hχt.mul (hB t ht)) hK (fun x hx' ↦ by simp only [hχ₀ t ht' x hx', zero_mul])
  refine ⟨_, hQa, ?_⟩
  rw [← add_zero (∫ x, Q t x ∂μ), ← hsum, ← integral_add hiQ hiS]
  apply integral_mono (hiQ.add hiS) hiB
  intro x
  change Q t x + (∑ j, D j x) ≤ χ t x * B t x
  have hsplit : (∑ j, D j x) = ψ t x * (∑ j, hx j x * p j t x) + χ t x * ∑ j, d j t x := by
    simp only [D, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases h : H t < height x
  · have hψn : 0 ≤ ψ t x :=
      mul_nonneg (Nat.cast_nonneg _) Real.smoothTransition.monotone.deriv_nonneg
    have h1 := mul_le_mul_of_nonneg_left (hbulk t ht x h) (bootCutoff_mem n H height t x).1
    have h2 := mul_le_mul_of_nonneg_left (hspeed t ht x h) hψn
    rw [hsplit]
    change χ t x * _ ≤ χ t x * _ at h1
    dsimp only [Q]
    linarith only [h1, h2]
  · have hz : χ t x = 0 := bootCutoff_eq_zero n (not_lt.mp h)
    have hz' : ψ t x = 0 := bootCutFactor_eq_zero n (not_lt.mp h)
    rw [hsplit]
    simp only [Q, hz, hz', zero_mul, neg_zero, add_zero, le_refl]

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] in
/-- The cutoff energy is continuous up to the endpoints of the interval. -/
theorem continuousOn_bootCutoff_integral {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {a b : ℝ} {H : ℝ → ℝ} (hH : ContinuousOn H (Icc a b)) {height : G → ℝ}
    (hh : Continuous height) {K : Set G} (hK : IsCompact K)
    (hKH : ∀ t ∈ Icc a b, ∀ x ∉ K, height x ≤ H t) {e : ℝ → G → ℝ}
    (he : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set G))) (n : ℕ) :
    ContinuousOn (fun s ↦ ∫ x, bootCutoff n H height s x * e s x ∂μ) (Icc a b) :=
  continuousOn_integral_of_compact_support hK ((continuousOn_bootCutoff n hH hh).mul he)
    (fun s x hs hx ↦ by
      change bootCutoff n H height s x * e s x = 0
      rw [bootCutoff_eq_zero n (hKH s hs x hx), zero_mul])

end NLW
