module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform estimates for spatial derivatives at small parameter -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {E F D P : Type*}
variable [NormedAddCommGroup E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A compact zero slice in an open set has a compact thickening in the real direction. -/
private theorem exists_Icc_prod_subset {K : Set E} {U : Set (ℝ × E)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : ∀ x ∈ K, (0, x) ∈ U) :
    ∃ δ > 0, Icc (-δ) δ ×ˢ K ⊆ U := by
  have hnear : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ K, (a, x) ∈ U :=
    hK.eventually_forall_of_forall_eventually
      (P := fun a x => (a, x) ∈ U) fun x hx => hU.mem_nhds (hKU x hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r / 2, half_pos hr, ?_⟩
  rintro ⟨a, x⟩ ⟨ha, hx⟩
  have hmem : a ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr ha).trans_lt (half_lt_self hr)
  exact hball hmem x hx

variable [NormedSpace ℝ E]

/-- A continuously differentiable map has a uniform linear increment bound in the
real parameter along a compact zero slice. -/
private theorem exists_norm_sub_le_mul_abs {K : Set E} {U : Set (ℝ × E)}
    {g : ℝ × E → F} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : ∀ x ∈ K, (0, x) ∈ U) (hg : ContDiffOn ℝ 1 g U) :
    ∃ C > 0, ∃ δ > 0, ∀ a : ℝ, |a| ≤ δ → ∀ x ∈ K,
      (a, x) ∈ U ∧ ‖g (a, x) - g (0, x)‖ ≤ C * |a| := by
  obtain ⟨δ, hδ, htube⟩ := exists_Icc_prod_subset hK hU hKU
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono htube)
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), δ, hδ, ?_⟩
  intro a ha x hx
  have hzero : (0 : ℝ) ∈ Icc (-δ) δ := ⟨neg_nonpos.mpr hδ.le, hδ.le⟩
  have ha' : a ∈ Icc (-δ) δ := abs_le.mp ha
  have hderiv (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      HasDerivWithinAt (fun s => g (s, x)) (fderiv ℝ g (t, x) (1, 0)) (Icc (-δ) δ) t := by
    have ht' : (t, x) ∈ Icc (-δ) δ ×ˢ K := ⟨ht, hx⟩
    have hd := (hg.contDiffAt (hU.mem_nhds (htube ht'))).differentiableAt_one
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
      (hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt.hasDerivWithinAt
  have hpartial (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      ‖fderiv ℝ g (t, x) (1, 0)‖ ≤ max B 1 := by
    have hnorm : ‖((1, 0) : ℝ × E)‖ = 1 := by simp [Prod.norm_def]
    calc
      _ ≤ ‖fderiv ℝ g (t, x)‖ * ‖((1, 0) : ℝ × E)‖ := (fderiv ℝ g (t, x)).le_opNorm _
      _ ≤ max B 1 := by
        rw [hnorm, mul_one]
        exact (hB (t, x) ⟨ht, hx⟩).trans (le_max_left B 1)
  refine ⟨htube ⟨ha', hx⟩, ?_⟩
  simpa only [sub_zero, Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hpartial
      (convex_Icc (-δ) δ) hzero ha'

/-- Restricting an iterated derivative to linear directions through a base point
gives the iterated derivative of the corresponding affine slice. -/
private theorem iteratedFDeriv_affine_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set G} {f : G → F} {p : G} {m : ℕ∞ω}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ m f U)
    (L : D →L[ℝ] G) (n : ℕ) (hn : n ≤ m) :
    iteratedFDeriv ℝ n (fun y => f (p + L y)) 0 =
      (iteratedFDeriv ℝ n f p).compContinuousLinearMap (fun _ => L) := by
  let V : Set G := (fun z : G => p + z) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have h0 : (0 : G) ∈ V := by simpa only [V, mem_preimage, add_zero] using hp
  have hs : ContDiffOn ℝ m (fun z : G => f (p + z)) V :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have hL : L (0 : D) ∈ V := by rwa [map_zero]
  have heq := L.iteratedFDerivWithin_comp_right hs hV.uniqueDiffOn
    (hV.preimage L.continuous).uniqueDiffOn hL hn
  rw [iteratedFDerivWithin_of_isOpen n (hV.preimage L.continuous) hL,
    iteratedFDerivWithin_of_isOpen n hV hL, map_zero,
    iteratedFDeriv_comp_add_left, add_zero] at heq
  exact heq

/-- On a compact zero slice, the iterated derivatives of affine spatial slices
that vanish locally at zero parameter are uniformly bounded by a constant times the parameter magnitude. -/
private theorem exists_norm_iteratedFDeriv_affine_slice_le_mul_abs
    {K : Set E} {U : Set (ℝ × E)} {f : ℝ × E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : ∀ x ∈ K, (0, x) ∈ U)
    (n : ℕ) (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f U) (L : D →L[ℝ] E)
    (hzero : ∀ x ∈ K, ∀ᶠ y in 𝓝 (0 : D), f (0, x + L y) = 0) :
    ∃ C > 0, ∃ δ > 0, ∀ a : ℝ, |a| ≤ δ → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (fun y => f (a, x + L y)) 0‖ ≤ C * |a| := by
  let L' := (ContinuousLinearMap.inr ℝ ℝ E).comp L
  let R : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × E) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n => D) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L')
  let g := fun z => R (iteratedFDeriv ℝ n f z)
  have hg : ContDiffOn ℝ 1 g U := by
    intro z hz
    exact (((hf.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right
      (m := 1) (by rw [add_comm])).continuousLinearMap_comp R).contDiffWithinAt
  have hslice (a : ℝ) (x : E) (hx : (a, x) ∈ U) :
      iteratedFDeriv ℝ n (fun y => f (a, x + L y)) 0 = g (a, x) := by
    simpa only [g, R, ContinuousMultilinearMap.compContinuousLinearMapL_apply, L',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero] using
      iteratedFDeriv_affine_slice hU hx hf L' n (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C, hC, δ, hδ, hbound⟩ := exists_norm_sub_le_mul_abs hK hU hKU hg
  refine ⟨C, hC, δ, hδ, fun a ha x hx => ?_⟩
  obtain ⟨hax, hdiff⟩ := hbound a ha x hx
  have hz : g (0, x) = 0 := by
    rw [← hslice 0 x (hKU x hx)]
    have heq : (fun y => f (0, x + L y)) =ᶠ[𝓝 0] (fun _ => 0) := hzero x hx
    rw [(heq.iteratedFDeriv ℝ n).self_of_nhds]
    exact congrFun iteratedFDeriv_zero 0
  rw [hz, sub_zero] at hdiff
  rw [hslice a x hax]
  exact hdiff

/-- If the zero slice vanishes near a compact set, every fixed spatial iterated
derivative is bounded there by a constant times the parameter magnitude for sufficiently
small parameters. Joint regularity of order n + 1 on an open neighborhood suffices. -/
theorem exists_norm_iteratedFDeriv_slice_le_mul_abs
    {K : Set E} {U : Set (ℝ × E)} {f : ℝ × E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : ∀ x ∈ K, (0, x) ∈ U)
    (n : ℕ) (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f U)
    (hzero : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (0, y) = 0) :
    ∃ C > 0, ∃ δ > 0, ∀ a : ℝ, |a| ≤ δ → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (fun y => f (a, y)) x‖ ≤ C * |a| := by
  have hz (x : E) (hx : x ∈ K) :
      ∀ᶠ y in 𝓝 (0 : E), f (0, x + ContinuousLinearMap.id ℝ E y) = 0 := by
    have hcont : ContinuousAt (fun y : E => x + y) 0 :=
      (continuous_const.add continuous_id).continuousAt
    change ∀ᶠ y in 𝓝 (0 : E), f (0, x + y) = 0
    exact hcont.eventually (by simpa only [add_zero] using hzero x hx)
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    exists_norm_iteratedFDeriv_affine_slice_le_mul_abs hK hU hKU n hf
      (ContinuousLinearMap.id ℝ E) hz
  refine ⟨C, hC, δ, hδ, fun a ha x hx => ?_⟩
  have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun y => f (a, y)) n x 0
  rw [add_zero] at hshift
  rw [← hshift]
  exact hbound a ha x hx

/-- The same uniform bound in supremum form, including when the compact set is empty. -/
theorem exists_sSup_norm_iteratedFDeriv_slice_le_mul_abs
    {K : Set E} {U : Set (ℝ × E)} {f : ℝ × E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : ∀ x ∈ K, (0, x) ∈ U)
    (n : ℕ) (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f U)
    (hzero : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (0, y) = 0) :
    ∃ C > 0, ∃ δ > 0, ∀ a : ℝ, |a| ≤ δ →
      sSup ((fun x => ‖iteratedFDeriv ℝ n (fun y => f (a, y)) x‖) '' K) ≤ C * |a| := by
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    exists_norm_iteratedFDeriv_slice_le_mul_abs hK hU hKU n hf hzero
  refine ⟨C, hC, δ, hδ, fun a ha => Real.sSup_le ?_ (mul_nonneg hC.le (abs_nonneg a))⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hbound a ha x hx

/-- Spatial iterated derivatives at fixed normalized parameters have one common
constant and radius on the product of the compact parameter and spatial sets.
The zero slice need only vanish locally in the spatial variable at each fixed parameter. -/
theorem exists_norm_iteratedFDeriv_slice_le_mul_abs_uniform
    {S : Set P} {K : Set E} {U : Set (ℝ × (P × E))} {f : ℝ × (P × E) → F}
    (hS : IsCompact S) (hK : IsCompact K) (hU : IsOpen U)
    (hSKU : ∀ p ∈ S, ∀ x ∈ K, (0, (p, x)) ∈ U)
    (n : ℕ) (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f U)
    (hzero : ∀ p ∈ S, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (0, (p, y)) = 0) :
    ∃ C > 0, ∃ δ > 0, ∀ a : ℝ, |a| ≤ δ → ∀ p ∈ S, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (fun y => f (a, (p, y))) x‖ ≤ C * |a| := by
  have hz (z : P × E) (hz : z ∈ S ×ˢ K) :
      ∀ᶠ y in 𝓝 (0 : E), f (0, z + ContinuousLinearMap.inr ℝ P E y) = 0 := by
    rcases z with ⟨p, x⟩
    have hcont : ContinuousAt (fun y : E => x + y) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero]
    exact hcont.eventually (by simpa only [add_zero] using hzero p hz.1 x hz.2)
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    exists_norm_iteratedFDeriv_affine_slice_le_mul_abs (hS.prod hK) hU
      (fun z hz => hSKU z.1 hz.1 z.2 hz.2) n hf (ContinuousLinearMap.inr ℝ P E) hz
  refine ⟨C, hC, δ, hδ, fun a ha p hp x hx => ?_⟩
  have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun y => f (a, (p, y))) n x 0
  rw [add_zero] at hshift
  rw [← hshift]
  simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero]
    using hbound a ha (p, x) ⟨hp, hx⟩

end NLW
