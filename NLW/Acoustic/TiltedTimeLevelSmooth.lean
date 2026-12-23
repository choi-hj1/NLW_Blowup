module

public import NLW.Acoustic.TiltedTimeLevel
import NLW.Angular.PolarCalculus
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Smoothness of the parameter of the tilted graphs

Section 4.1, (4.8). The parameter `s(z)` of the graph `κ = B(s)` through `z` is smooth on the open
set of points through which a graph with parameter in `(s₁, 3 / 2)` passes, and its differential is
computed from the equation of the graph. In particular `s` increases strictly along the rays.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The implicit function theorem for a scalar equation solved for a real
unknown, with the formula for the differential of the solution. -/
theorem exists_tilted_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ × E → ℝ} {t₀ : ℝ} {x₀ : E} (hF : ContDiffAt ℝ ∞ F (t₀, x₀))
    (h₀ : F (t₀, x₀) = 0) (hd : fderiv ℝ F (t₀, x₀) (1, 0) ≠ 0) :
    ∃ φ : E → ℝ, φ x₀ = t₀ ∧ ContDiffAt ℝ ∞ φ x₀ ∧ (∀ᶠ x in 𝓝 x₀, F (φ x, x) = 0) ∧
      ∀ v, fderiv ℝ F (t₀, x₀) (1, 0) * fderiv ℝ φ x₀ v = -fderiv ℝ F (t₀, x₀) (0, v) := by
  let H : E × ℝ → ℝ := fun q ↦ F (q.2, q.1)
  let c := fderiv ℝ F (t₀, x₀) (1, 0)
  have hH : ContDiffAt ℝ ∞ H (x₀, t₀) :=
    ContDiffAt.comp (x₀, t₀) (f := fun q : E × ℝ ↦ (q.2, q.1)) hF
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have hH' : HasFDerivAt H ((fderiv ℝ F (t₀, x₀)).comp
      ((ContinuousLinearMap.snd ℝ E ℝ).prod (ContinuousLinearMap.fst ℝ E ℝ))) (x₀, t₀) :=
    HasFDerivAt.comp (x₀, t₀) (f := fun q : E × ℝ ↦ (q.2, q.1))
      (hF.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
  have hpartial : fderiv ℝ H (x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    rw [hH'.fderiv]
    apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ F (t₀, x₀) (t, 0) = c * t
    rw [show ((t, 0) : ℝ × E) = t • (1, 0) by simp, map_smul, smul_eq_mul, mul_comm]
  have hinv : (fderiv ℝ H (x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro t
      change c * (c⁻¹ * t) = t
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    · apply ContinuousLinearMap.ext
      intro t
      change c⁻¹ * (c * t) = t
      rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let φ := hH.implicitFunction hn hinv
  have hφ₀ : φ x₀ = t₀ := hH.implicitFunction_apply_self hn hinv
  have hφ : ContDiffAt ℝ ∞ φ x₀ := hH.contDiffAt_implicitFunction hn hinv
  have hφe : ∀ᶠ x in 𝓝 x₀, F (φ x, x) = 0 := by
    filter_upwards [hH.eventually_apply_implicitFunction hn hinv] with x hx
    exact hx.trans h₀
  refine ⟨φ, hφ₀, hφ, hφe, fun v ↦ ?_⟩
  have hF' : HasFDerivAt F (fderiv ℝ F (t₀, x₀)) (φ x₀, x₀) := by
    rw [hφ₀]
    exact (hF.differentiableAt (by simp)).hasFDerivAt
  have hc := HasFDerivAt.comp x₀ (f := fun x ↦ (φ x, x)) hF'
    ((hφ.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id x₀))
  have hz : HasFDerivAt (F ∘ fun x ↦ (φ x, x)) (0 : E →L[ℝ] ℝ) x₀ :=
    (hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq hφe
  have h := DFunLike.congr_fun (hc.unique hz) v
  change fderiv ℝ F (t₀, x₀) (fderiv ℝ φ x₀ v, v) = 0 at h
  rw [show ((fderiv ℝ φ x₀ v, v) : ℝ × E) = fderiv ℝ φ x₀ v • (1, 0) + (0, v) by simp,
    map_add, map_smul, smul_eq_mul] at h
  linear_combination h

variable {height : Phys → ℝ} {l s₁ : ℝ} {z : Slow}

theorem isOpen_tiltedLevelDomain (hsm : ContDiff ℝ ∞ height) (hl : 0 < l) :
    IsOpen (tiltedLevelDomain height l s₁) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hang : ContinuousAt (fun x : Slow ↦ (sphereNormalize x.2 : Space)) z :=
    (contDiffAt_sphereNormalize hz.1).continuousAt.comp continuousAt_snd
  have hh (t : ℝ) : ContinuousAt
      (fun x : Slow ↦ height (t, x.1, (sphereNormalize x.2 : Space))) z :=
    hsm.continuous.continuousAt.comp (continuousAt_const.prodMk (continuousAt_fst.prodMk hang))
  have hN : ContinuousAt (fun x : Slow ↦ tiltedNullHeight l x.2) z :=
    ((continuous_tiltedNullHeight hl).comp continuous_snd).continuousAt
  filter_upwards [continuousAt_snd.eventually_ne hz.1, (hh _).eventually_lt hN hz.2.1,
    hN.eventually_lt (hh _) hz.2.2] with x h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

section Smooth

variable (hsm : ContDiff ℝ ∞ height)
  (hsp : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) < 0)

include hsm hsp in
/-- Section 4.1, (4.8): the parameter of the graph through a point is smooth, and its differential
is given by the equation of the graph. -/
theorem contDiffAt_tiltedLevel (hl : 0 < l) (hs₁ : s₁ ≤ 3 / 2)
    (hz : z ∈ tiltedLevelDomain height l s₁) :
    ContDiffAt ℝ ∞ (tiltedLevel height l s₁) z ∧
      let p : Phys := (tiltedLevel height l s₁ z, z.1, (sphereNormalize z.2 : Space))
      ∀ v : Slow, fderiv ℝ height p (1, (0, 0), 0) * fderiv ℝ (tiltedLevel height l s₁) z v =
        fderiv ℝ (tiltedNullHeight l) z.2 v.2 - fderiv ℝ height p (0, v.1,
          fderiv ℝ (fun y : Space ↦ (sphereNormalize y : Space)) z.2 v.2) := by
  obtain ⟨ht, he⟩ := tiltedLevel_spec hsm hs₁ hz
  set t₀ := tiltedLevel height l s₁ z with ht₀
  let P : ℝ × Slow → Phys := fun q ↦ (q.1, q.2.1, (sphereNormalize q.2.2 : Space))
  let F : ℝ × Slow → ℝ := fun q ↦ height (P q) - tiltedNullHeight l q.2.2
  have hang := contDiffAt_sphereNormalize hz.1
  have hsnd : ContDiffAt ℝ ∞ (fun q : ℝ × Slow ↦ q.2.2) (t₀, z) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  have hP : ContDiffAt ℝ ∞ P (t₀, z) :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
      (ContDiffAt.comp (t₀, z) (g := fun y : Space ↦ (sphereNormalize y : Space))
        (f := fun q : ℝ × Slow ↦ q.2.2) hang hsnd))
  have hN := contDiffAt_tiltedNullHeight hl hz.1
  have hF : ContDiffAt ℝ ∞ F (t₀, z) :=
    (hsm.contDiffAt.comp (t₀, z) hP).sub
      (ContDiffAt.comp (t₀, z) (g := tiltedNullHeight l) (f := fun q : ℝ × Slow ↦ q.2.2) hN hsnd)
  have hsnd' : HasFDerivAt (fun q : ℝ × Slow ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ Slow))
      (t₀, z) := hasFDerivAt_snd.comp _ hasFDerivAt_snd
  have hfst' : HasFDerivAt (fun q : ℝ × Slow ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ Slow))
      (t₀, z) := hasFDerivAt_fst.comp _ hasFDerivAt_snd
  have hP' : HasFDerivAt P _ (t₀, z) := hasFDerivAt_fst.prodMk (hfst'.prodMk
    (HasFDerivAt.comp (t₀, z) (g := fun y : Space ↦ (sphereNormalize y : Space))
      (f := fun q : ℝ × Slow ↦ q.2.2) (hang.differentiableAt (by simp)).hasFDerivAt hsnd'))
  have hF' : ∀ u : ℝ, ∀ v : Slow, fderiv ℝ F (t₀, z) (u, v) =
      fderiv ℝ height (t₀, z.1, (sphereNormalize z.2 : Space)) (u, v.1,
        fderiv ℝ (fun y : Space ↦ (sphereNormalize y : Space)) z.2 v.2) -
          fderiv ℝ (tiltedNullHeight l) z.2 v.2 := fun u v ↦ by
    have h : HasFDerivAt F _ (t₀, z) :=
      ((hsm.differentiable (by simp) (P (t₀, z))).hasFDerivAt.comp (t₀, z) hP').sub
        (HasFDerivAt.comp (t₀, z) (g := tiltedNullHeight l) (f := fun q : ℝ × Slow ↦ q.2.2)
          (hN.differentiableAt (by simp)).hasFDerivAt hsnd')
    rw [h.fderiv]
    rfl
  have hF1 : fderiv ℝ F (t₀, z) (1, 0) =
      fderiv ℝ height (t₀, z.1, (sphereNormalize z.2 : Space)) (1, (0, 0), 0) := by
    rw [hF' 1 0]
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, sub_zero]
    rfl
  have hneg := hsp t₀ (Ioo_subset_Icc_self ht) z.1 (sphereNormalize z.2)
  obtain ⟨φ, hφ₀, hφ, hφe, hφd⟩ := exists_tilted_implicit hF (sub_eq_zero.2 he)
    (hF1.trans_ne hneg.ne)
  have hev : tiltedLevel height l s₁ =ᶠ[𝓝 z] φ := by
    have hmem : ∀ᶠ x in 𝓝 z, φ x ∈ Ioo s₁ (3 / 2) :=
      hφ.continuousAt.eventually_mem (hφ₀.symm ▸ isOpen_Ioo.mem_nhds ht)
    filter_upwards [hmem, hφe] with x hx hxe
    exact tiltedLevel_eq hsm hsp hx (sub_eq_zero.1 hxe)
  refine ⟨hφ.congr_of_eventuallyEq hev, fun v ↦ ?_⟩
  have h := hφd v
  rw [hF1, hF' 0 v] at h
  rw [hev.fderiv_eq, h, neg_sub]

include hsm hsp in
/-- The parameter of the graph increases strictly along the rays. -/
theorem fderiv_tiltedLevel_radial_pos (hl : 0 < l) (hs₁ : s₁ ≤ 3 / 2)
    (hz : z ∈ tiltedLevelDomain height l s₁) :
    0 < fderiv ℝ (tiltedLevel height l s₁) z (0, z.2) := by
  have hd := (contDiffAt_tiltedLevel hsm hsp hl hs₁ hz).2 (0, z.2)
  have ht := (tiltedLevel_spec hsm hs₁ hz).1
  have hneg := hsp _ (Ioo_subset_Icc_self ht) z.1 (sphereNormalize z.2)
  have hrad : fderiv ℝ (fun y : Space ↦ (sphereNormalize y : Space)) z.2 z.2 = 0 := by
    rw [(hasFDerivAt_sphereNormalize hz.1).fderiv]
    have h₁ : ⟪(sphereNormalize z.2 : Space), z.2⟫_ℝ • (sphereNormalize z.2 : Space) = z.2 := by
      have hn := norm_ne_zero_iff.2 hz.1
      rw [coe_sphereNormalize_of_ne_zero hz.1, real_inner_smul_left, real_inner_self_eq_norm_sq,
        smul_smul]
      rw [show ‖z.2‖⁻¹ * ‖z.2‖ ^ 2 * ‖z.2‖⁻¹ = 1 by field_simp, one_smul]
    change ‖z.2‖⁻¹ • (z.2 - ⟪(sphereNormalize z.2 : Space), z.2⟫_ℝ •
      (sphereNormalize z.2 : Space)) = 0
    rw [h₁, sub_self, smul_zero]
  dsimp only at hd
  rw [hrad, show ((0, (0 : Angles), (0 : Space)) : Phys) = 0 from rfl, map_zero, sub_zero] at hd
  have hN := fderiv_tiltedNullHeight_radial_neg hl hz.1
  rw [← hd] at hN
  exact pos_of_mul_neg_right hN hneg.le

end Smooth

end NLW
