module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Spatial localization of smooth Cauchy data -/

public section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_cutoff_mul {s : Set E} {χ f : E → ℝ}
    (hs : IsOpen s) (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ s)
    (hf : ContDiffOn ℝ ∞ f s) : ContDiff ℝ ∞ fun x => χ x * f x := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ s
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hs.mem_nhds hx))
  · have hneigh : (tsupport χ)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport χ).isOpen_compl.mem_nhds fun hx' => hx (hsupp hx')
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hneigh] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- A single smooth cutoff localizes both the initial position and the physical time
derivative. The resulting data agree with the original pair on the entire smaller
closed ball and have compact topological supports inside the larger open ball. -/
theorem exists_smooth_compactly_supported_cauchy_data [FiniteDimensional ℝ E]
    {c : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R) {u v : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u (ball c R)) (hv : ContDiffOn ℝ ∞ v (ball c R)) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball c R ∧
      EqOn χ (fun _ => 1) (closedBall c r) ∧
      ∃ u₀ v₀ : E → ℝ,
        u₀ = (fun x => χ x * u x) ∧ v₀ = (fun x => χ x * v x) ∧
        ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ v₀ ∧
        HasCompactSupport u₀ ∧ HasCompactSupport v₀ ∧
        tsupport u₀ ⊆ ball c R ∧ tsupport v₀ ⊆ ball c R ∧
        EqOn u₀ u (closedBall c r) ∧ EqOn v₀ v (closedBall c r) := by
  obtain ⟨rOut, hinner, houter⟩ := exists_between hrR
  let χ : ContDiffBump c := ⟨r, rOut, hr, hinner⟩
  have hsupp : tsupport (χ : E → ℝ) ⊆ ball c R :=
    χ.tsupport_eq ▸ closedBall_subset_ball houter
  have hone : EqOn (χ : E → ℝ) (fun _ => 1) (closedBall c r) :=
    fun _ hx => χ.one_of_mem_closedBall hx
  have localized (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f (ball c R)) :
      ContDiff ℝ ∞ (fun x => χ x * f x) ∧ HasCompactSupport (fun x => χ x * f x) ∧
      tsupport (fun x => χ x * f x) ⊆ ball c R ∧
      EqOn (fun x => χ x * f x) f (closedBall c r) := by
    have hsub : tsupport (fun x => χ x * f x) ⊆ tsupport (χ : E → ℝ) :=
      tsupport_mul_subset_left
    refine ⟨contDiff_cutoff_mul isOpen_ball χ.contDiff hsupp hf,
      χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans hsupp, ?_⟩
    intro x hx
    change χ x * f x = f x
    rw [hone hx, one_mul]
  obtain ⟨hu₀, huc, hus, hue⟩ := localized u hu
  obtain ⟨hv₀, hvc, hvs, hve⟩ := localized v hv
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, hsupp, hone,
    _, _, rfl, rfl, hu₀, hv₀, huc, hvc, hus, hvs, hue, hve⟩

end NLW
