module

public import NLW.Acoustic.OuterPhaseAdd
public import NLW.Acoustic.OuterPhaseWords
import NLW.Acoustic.OuterPhaseExpandTwo
import NLW.Acoustic.OuterSlowGlue
import NLW.Angular.InverseWords
import Mathlib.Tactic.Linarith

/-! # Profiles with the same values on the unit sphere

Theorem 2. The description of the first two derivatives of a profile by waves uses covariant
derivatives on the sphere, so it is the same for two profiles which agree at the unit directions
near the point.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε κ : ℝ} {n : UnitSphere}

/-- A function which vanishes along a line has no derivative in its direction. -/
private theorem fderiv_eq_zero_of_line {f : Profile → ℝ} {q e : Profile}
    (h : ∀ᶠ s : ℝ in 𝓝 0, f (q + s • e) = 0) : fderiv ℝ f q e = 0 := by
  by_cases hf : DifferentiableAt ℝ f q
  · have h₁ : HasDerivAt (fun s : ℝ ↦ q + s • e) e 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add q
    have h₂ : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact hf.hasFDerivAt
    have h₃ : HasDerivAt (fun s : ℝ ↦ f (q + s • e)) (fderiv ℝ f q e) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := f) (0 : ℝ) h₂ h₁
    exact h₃.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h)
  · rw [fderiv_zero_of_not_differentiableAt hf, zero_apply]

/-- A twice differentiable profile which vanishes at the unit directions near a point has the
description without waves and with error zero there. -/
theorem outerPhaseLeading_of_sphere_zero (w : ι → OuterPhaseWave) {D : Profile → ℝ}
    (hD : ContDiffAt ℝ 2 D (0, κ, (n : Space)))
    (hz : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → D q = 0) :
    OuterPhaseLeading J ε 0 0 0 ∅ w D κ n := by
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.mp hz
  have hn : ‖(n : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  -- The derivatives in `a` and `κ` of a function which vanishes on the sphere vanish there.
  have key {f : Profile → ℝ} (hf : ∀ q ∈ V, ‖q.2.2‖ = 1 → f q = 0) {e : Profile} (he : e.2.2 = 0) :
      ∀ q ∈ V, ‖q.2.2‖ = 1 → fderiv ℝ f q e = 0 := by
    intro q hq hq₁
    refine fderiv_eq_zero_of_line ?_
    have hc : ContinuousAt (fun s : ℝ ↦ q + s • e) 0 := by fun_prop
    have hmem : ∀ᶠ s : ℝ in 𝓝 0, q + s • e ∈ V := by
      refine hc.eventually (hVo.mem_nhds ?_)
      simpa using hq
    filter_upwards [hmem] with s hs
    refine hf _ hs ?_
    change ‖q.2.2 + s • e.2.2‖ = 1
    rw [he, smul_zero, add_zero, hq₁]
  let a : Profile := (1, 0, 0)
  let k : Profile := (0, 1, 0)
  have ha := key hV (e := a) rfl
  have hk := key hV (e := k) rfl
  have hsec (e e' : Profile) : outerPhaseSecond D (0, κ, (n : Space)) e e' =
      fderiv ℝ (fun q ↦ fderiv ℝ D q e') (0, κ, (n : Space)) e := by
    have h : HasFDerivAt (fun q ↦ fderiv ℝ D q e') ((ContinuousLinearMap.apply ℝ ℝ e').comp
        (fderiv ℝ (fderiv ℝ D) (0, κ, (n : Space)))) (0, κ, (n : Space)) :=
      (ContinuousLinearMap.apply ℝ ℝ e').hasFDerivAt.comp _
        (OuterPhaseExpandTwo.diff_fderiv hD).hasFDerivAt
    rw [h.fderiv]
    rfl
  -- The rotations of a function which vanishes near the point.
  have hsphere : ∀ᶠ z : UnitSphere in 𝓝 n, ((0, κ, (z : Space)) : Profile) ∈ V := by
    have hc : Continuous fun z : UnitSphere ↦ ((0, κ, (z : Space)) : Profile) := by fun_prop
    exact hc.continuousAt.eventually (hVo.mem_nhds hpV)
  have hword {f : Profile → ℝ} (hf : ∀ q ∈ V, ‖q.2.2‖ = 1 → f q = 0) (v : List (Fin 3 × Fin 3)) :
      scaledSphereWord J v (fun z ↦ f (0, κ, (z : Space))) n = 0 := by
    have h : (fun z : UnitSphere ↦ f (0, κ, (z : Space))) =ᶠ[𝓝 n] fun _ ↦ (0 : ℝ) * 0 := by
      filter_upwards [hsphere] with z hz
      rw [hf _ hz (mem_sphere_zero_iff_norm.mp z.2), mul_zero]
    rw [(scaledSphereWord_congr_nhds h J v).eq_of_nhds, scaledSphereWord_const_mul]
    exact zero_mul _
  have hz₀ : |(0 : ℝ)| ≤ 0 := abs_zero.le
  refine outerPhaseLeading_of_words hD ?_ ?_ (fun i ↦ ?_) ?_ ?_ ?_ (fun i ↦ ?_) (fun i ↦ ?_) fun i j ↦ ?_
  · rw [hk _ hpV hn, sub_zero, abs_zero]
  · rw [ha _ hpV hn, abs_zero, mul_zero]
  · rw [hword hV, abs_zero, mul_zero, zero_div]
  · rw [hsec, key ha (e := a) rfl _ hpV hn, abs_zero]
  · rw [hsec, key hk (e := a) rfl _ hpV hn, abs_zero]
  · rw [hsec, key hk (e := k) rfl _ hpV hn, sub_zero, abs_zero]
  · rw [hword ha, abs_zero, zero_div]
  · rw [hword hk, abs_zero, zero_div]
  · rw [hword hV, abs_zero, zero_div]

/-- The description depends only on the values at the unit directions: if `E` has it at the point,
`F` is twice differentiable there and `F = E` at the points with a unit direction near the point,
then `F` has it. -/
theorem OuterPhaseLeading.congr_sphere {η g₁ g₂ : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave}
    {E F : Profile → ℝ} (h : OuterPhaseLeading J ε η g₁ g₂ s w E κ n)
    (hF : ContDiffAt ℝ 2 F (0, κ, (n : Space)))
    (he : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → F q = E q) :
    OuterPhaseLeading J ε η g₁ g₂ s w F κ n := by
  have h₁ := h.add (outerPhaseLeading_of_sphere_zero (J := J) (ε := ε) w (D := fun q ↦ F q - E q)
    (hF.sub h.regular) (he.mono fun q hq hq₁ ↦ sub_eq_zero.mpr (hq hq₁)))
  rw [add_zero, add_zero, add_zero] at h₁
  exact h₁.congr (Filter.Eventually.of_forall fun q ↦ (add_sub_cancel _ _).symm)

end NLW
