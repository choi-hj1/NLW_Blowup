module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Order.DenselyOrdered

/-! # Gluing covariance corrections and transferring positivity

A partition of unity combines local constant corrections into a continuous correction.
Positivity then passes to any linear functional that vanishes on the pointwise action.
-/

public section

open Set Filter
open scoped Topology

namespace NLW

variable {K E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A jointly continuous field of linear operators acts pointwise on continuous maps. -/
def covarianceAction [TopologicalSpace K] (S : K → E →L[ℝ] F)
    (hS : Continuous (fun p : K × E ↦ S p.1 p.2)) :
    C(K, E) →ₗ[ℝ] C(K, F) where
  toFun H := ⟨fun x ↦ S x (H x), hS.comp (continuous_id.prodMk H.continuous)⟩
  map_add' H J := by
    ext x
    exact (S x).map_add (H x) (J x)
  map_smul' c H := by
    ext x
    exact (S x).map_smul c (H x)

/-- Evaluation of the pointwise action applies the operator at the given point. -/
@[simp] theorem covarianceAction_apply [TopologicalSpace K] (S : K → E →L[ℝ] F)
    (hS : Continuous (fun p : K × E ↦ S p.1 p.2)) (H : C(K, E)) (x : K) :
    covarianceAction S hS H x = S x (H x) := by
  unfold covarianceAction
  rfl

variable [MetricSpace K] [CompactSpace K]

/-- Strict pointwise feasibility at a fixed shift gives a continuous correction.
The local constant corrections are glued by a partition of unity on the compact base. -/
theorem exists_continuous_covariance_correction {P : Set F} (hP : Convex ℝ P)
    (g : C(K, F)) (S : K → E →L[ℝ] F)
    (hS : Continuous (fun p : K × E ↦ S p.1 p.2)) (I : F) (ε : ℝ)
    (hloc : ∀ x, ∃ h : E, g x + ε • I - S x h ∈ interior P) :
    ∃ H : C(K, E), ∀ x, g x + ε • I - S x (H x) ∈ P := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun x ↦ {h : E | g x + ε • I - S x h ∈ P}) ?_ ?_
  · intro x
    simpa only [preimage, mem_ofPred_eq, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      sub_eq_add_neg] using
      (hP.translate_preimage_right (g x + ε • I)).linear_preimage (-(S x).toLinearMap)
  · intro x
    obtain ⟨h, hh⟩ := hloc x
    refine ⟨h, ?_⟩
    have hc : Continuous (fun y : K ↦ g y + ε • I - S y h) :=
      (g.continuous.add continuous_const).sub
        (hS.comp (continuous_id.prodMk continuous_const))
    have hnear : ∀ᶠ y in 𝓝 x, g y + ε • I - S y h ∈ interior P :=
      (isOpen_interior.preimage hc).mem_nhds hh
    exact hnear.mono fun _ hy ↦ interior_subset (s := P) hy

/-- A real linear functional positive on maps with values in the cone is nonnegative
on a locally correctable map when it annihilates the pointwise action. The shift is
removed by a right limit of real numbers. -/
theorem covariance_price_nonneg {P : Set F} (hP : Convex ℝ P)
    (g : C(K, F)) (S : K → E →L[ℝ] F)
    (hS : Continuous (fun p : K × E ↦ S p.1 p.2)) (I : F)
    (hloc : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ h : E, g x + ε • I - S x h ∈ interior P)
    (Λ : C(K, F) →ₗ[ℝ] ℝ) (hpos : ∀ f : C(K, F), (∀ x, f x ∈ P) → 0 ≤ Λ f)
    (hzero : ∀ H : C(K, E), Λ (covarianceAction S hS H) = 0) :
    0 ≤ Λ g := by
  have hshift (ε : ℝ) (hε : 0 < ε) :
      0 ≤ Λ g + ε * Λ (ContinuousMap.const K I) := by
    obtain ⟨H, hH⟩ := exists_continuous_covariance_correction hP g S hS I ε
      (fun x ↦ hloc x ε hε)
    have hp := hpos (g + ε • ContinuousMap.const K I - covarianceAction S hS H) (by
      intro x
      simpa only [sub_apply, add_apply, smul_apply,
        ContinuousMap.const_apply, covarianceAction_apply] using hH x)
    rwa [map_sub, map_add, map_smul, smul_eq_mul, hzero H, sub_zero] at hp
  have hlim : Tendsto (fun ε : ℝ ↦ Λ g + ε * Λ (ContinuousMap.const K I))
      (𝓝[>] 0) (𝓝 (Λ g)) := by
    have hc : Continuous (fun ε : ℝ ↦ Λ g + ε * Λ (ContinuousMap.const K I)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have ht := hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    change Tendsto (fun ε : ℝ ↦ Λ g + ε * Λ (ContinuousMap.const K I))
      (𝓝[>] 0) (𝓝 (Λ g + 0 * Λ (ContinuousMap.const K I))) at ht
    simpa only [zero_mul, add_zero] using ht
  exact ge_of_tendsto hlim
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ hshift ε hε)

end NLW
