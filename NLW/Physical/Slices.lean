module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Time derivatives and spatial gradients on a forward time interval -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The time derivative within a half-open interval of a jointly smooth field is jointly
smooth on the same cylinder, including at its left endpoint. -/
theorem contDiffOn_time_derivWithin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {u : ℝ → E → F}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t x => derivWithin (u · x) (Ico a b) t)
      (Ico a b ×ˢ univ) := by
  have hdiff := uniqueDiffOn_Ico a b
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry u) (Ico a b ×ˢ univ))
      (Ico a b ×ˢ univ) :=
    (contDiffOn_infty_iff_fderivWithin (hdiff.prod uniqueDiffOn_univ)).mp hu |>.2
  refine (hD.clm_apply (g := fun _ => (1, 0)) contDiffOn_const).congr ?_
  rintro ⟨t, x⟩ ht
  have hslice : HasDerivWithinAt (fun s : ℝ => (s, x)) (1, 0) (Ico a b) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ x)
  have hmap : MapsTo (fun s : ℝ => (s, x)) (Ico a b) (Ico a b ×ˢ univ) :=
    fun _ hs => ⟨hs, mem_univ x⟩
  have h := ((hu.differentiableOn (by simp)) (t, x) ht).hasFDerivWithinAt
  exact (h.comp_hasDerivWithinAt t hslice hmap).derivWithin (hdiff t ht.1)

/-- The spatial gradient of a jointly smooth real scalar field is jointly smooth on the
forward cylinder, including at its left endpoint. -/
theorem contDiffOn_spatial_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {u : ℝ → E → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t x => gradient (u t) x) (Ico a b ×ˢ univ) := by
  let incl := ContinuousLinearMap.inr ℝ ℝ E
  let restrict : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip incl
  let riesz := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry u) (Ico a b ×ˢ univ))
      (Ico a b ×ˢ univ) :=
    (contDiffOn_infty_iff_fderivWithin
      ((uniqueDiffOn_Ico a b).prod uniqueDiffOn_univ)).mp hu |>.2
  refine ((riesz.comp restrict).contDiff.comp_contDiffOn hD).congr ?_
  rintro ⟨t, x⟩ ht
  have hslice : HasFDerivAt (fun y : E => (t, y)) incl x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hmap : ∀ y : E, (t, y) ∈ Ico a b ×ˢ univ := fun y => ⟨ht.1, mem_univ y⟩
  have h := ((hu.differentiableOn (by simp)) (t, x) ht).hasFDerivWithinAt
  have hx : HasFDerivAt (u t)
      ((fderivWithin ℝ (Function.uncurry u) (Ico a b ×ˢ univ) (t, x)).comp incl) x :=
    h.comp_hasFDerivAt x hslice (Eventually.of_forall hmap)
  rw [Function.uncurry_apply_pair, gradient, hx.fderiv]
  rfl

/-- The second within-time derivative is jointly continuous up to the initial slice. -/
theorem continuousOn_time_derivWithin_time_derivWithin {T : ℝ} {u : ℝ → Space → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ univ)) :
    ContinuousOn
      (Function.uncurry fun t x =>
        derivWithin (fun s => derivWithin (u · x) (Ico 0 T) s) (Ico 0 T) t)
      (Ico 0 T ×ˢ univ) :=
  (contDiffOn_time_derivWithin (contDiffOn_time_derivWithin hu)).continuousOn

/-- The spatial gradient of the within-time velocity is jointly continuous up to the
initial slice. -/
theorem continuousOn_spatial_gradient_time_derivWithin {T : ℝ} {u : ℝ → Space → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ univ)) :
    ContinuousOn
      (Function.uncurry fun t x => gradient (fun y => derivWithin (u · y) (Ico 0 T) t) x)
      (Ico 0 T ×ˢ univ) :=
  (contDiffOn_spatial_gradient (contDiffOn_time_derivWithin hu)).continuousOn

/-- At an interior time both within-time derivatives agree with ordinary derivatives. -/
theorem derivWithin_derivWithin_Ico_eq_deriv_deriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {a b t : ℝ}
    (ht : t ∈ Ioo a b) :
    derivWithin (derivWithin f (Ico a b)) (Ico a b) t = deriv (deriv f) t := by
  rw [derivWithin_of_mem_nhds (Ico_mem_nhds_iff.mpr ht)]
  have hEq : derivWithin f (Ico a b) =ᶠ[𝓝 t] deriv f :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ hs =>
      derivWithin_of_mem_nhds (Ico_mem_nhds_iff.mpr hs)
  exact hEq.deriv_eq

/-- In the interior of its time interval, a forward solution satisfies the wave equation
with the ordinary second time derivative. -/
theorem IsForwardSolution.interior_equation {p : ℕ} {u₀ u₁ : Space → ℝ}
    {T : ℝ} {u : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Space) :
    deriv (deriv (u · x)) t - Laplacian.laplacian (u t) x + u t x ^ p = 0 := by
  have h := hu.2.2.2 t (Ioo_subset_Ico_self ht) x
  change derivWithin (derivWithin (u · x) (Ico 0 T)) (Ico 0 T) t -
    Laplacian.laplacian (u t) x + u t x ^ p = 0 at h
  rwa [derivWithin_derivWithin_Ico_eq_deriv_deriv ht] at h

end NLW

end
