module

public import NLW.Acoustic.RayPhasePassageSphere

import NLW.Acoustic.OuterPhaseJet
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closeness of two profiles at unit directions

Corollary 6.4, the limit `δ → 0`, and Theorem 2. The profiles of the damping family are compared at
unit directions only: near every point with a unit direction each of them agrees, at unit
directions, with a function which is regular there, and the derivatives of order one and two of
these functions are close. If the two profiles are themselves `C²` at these points, this gives the
closeness `RayPhaseClose` of all quantities of the phase bounds, with a constant which depends on
the radius `J` and on the velocity of the time angles (`RayPhaseNear.close`).
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The profiles `G` and `G₀` are `τ`-close at unit directions for `-1/4 ≤ κ ≤ K`. At every such
point they agree, near the point and at unit directions, with functions `F` and `F₀` which are `C²`
at the point and whose first and second derivatives there differ by at most `τ`. -/
@[expose] def RayPhaseNear (K τ : ℝ) (G G₀ : Seed → ℝ) : Prop :=
  ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere, ∃ F F₀ : Seed → ℝ,
    let p : Seed := (θ, κ, (n : Space))
    ContDiffAt ℝ 2 F p ∧ ContDiffAt ℝ 2 F₀ p ∧
      (∀ᶠ q : Seed in 𝓝 p, ‖q.2.2‖ = 1 → G q = F q ∧ G₀ q = F₀ q) ∧
      ‖fderiv ℝ F p - fderiv ℝ F₀ p‖ ≤ τ ∧
      ‖fderiv ℝ (fderiv ℝ F) p - fderiv ℝ (fderiv ℝ F₀) p‖ ≤ τ

/-- The linear part of the slice. -/
private def sliceLinear (rate : Angles) : Profile →L[ℝ] Seed :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight rate).prod
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))

private theorem hasFDerivAt_slice (rate θ : Angles) (q : Profile) :
    HasFDerivAt (fun q : Profile ↦ ((q.1 • rate + θ, q.2) : Seed)) (sliceLinear rate) q :=
  (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight rate).hasFDerivAt.add_const θ).prodMk
    hasFDerivAt_snd

variable {rate θ : Angles} {κ J : ℝ} {n : UnitSphere}

private theorem slice_point (rate θ : Angles) (κ : ℝ) (n : UnitSphere) :
    (((0 : ℝ) • rate + θ, κ, (n : Space)) : Seed) = (θ, κ, (n : Space)) := by
  rw [zero_smul, zero_add]

/-- The slice of a function which is `C²` at a point is `C²` at the corresponding point. -/
theorem contDiffAt_rayPhasePassage_slice {F : Seed → ℝ}
    (hF : ContDiffAt ℝ 2 F (θ, κ, (n : Space))) :
    ContDiffAt ℝ 2 (rayGeomSlice rate θ F) (0, κ, (n : Space)) := by
  have hi : ContDiffAt ℝ 2 (fun q : Profile ↦ ((q.1 • rate + θ, q.2) : Seed)) (0, κ, (n : Space)) :=
    ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd
  refine ContDiffAt.comp (g := F) (0, κ, (n : Space)) ?_ hi
  rwa [slice_point]

/-- The derivatives of order one and two of the slice. -/
private theorem slice_jet {F : Seed → ℝ} (hF : ContDiffAt ℝ 2 F (θ, κ, (n : Space)))
    (v w : Profile) :
    let p : Seed := (θ, κ, (n : Space))
    let q : Profile := (0, κ, (n : Space))
    fderiv ℝ (rayGeomSlice rate θ F) q v = fderiv ℝ F p (sliceLinear rate v) ∧
      outerPhaseSecond (rayGeomSlice rate θ F) q v w =
        fderiv ℝ (fderiv ℝ F) p (sliceLinear rate v) (sliceLinear rate w) := by
  intro p q
  let A : Profile → Seed := fun q ↦ (q.1 • rate + θ, q.2)
  have hA (z : Profile) : HasFDerivAt A (sliceLinear rate) z := hasFDerivAt_slice rate θ z
  have hAq : A q = p := slice_point rate θ κ n
  have hF' : ContDiffAt ℝ 2 F (A q) := hAq.symm ▸ hF
  have h₁ : fderiv ℝ (rayGeomSlice rate θ F) =ᶠ[𝓝 q]
      fun z ↦ (fderiv ℝ F (A z)).comp (sliceLinear rate) := by
    filter_upwards [(hA q).continuousAt.eventually (hF'.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (hA z)).fderiv
  have h₂ : HasFDerivAt (fun z ↦ fderiv ℝ F (A z))
      ((fderiv ℝ (fderiv ℝ F) (A q)).comp (sliceLinear rate)) q :=
    ((hF'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp q (hA q)
  constructor
  · rw [h₁.eq_of_nhds, hAq]
    rfl
  · have h₃ : HasFDerivAt (fun z ↦ (fderiv ℝ F (A z)).comp (sliceLinear rate))
        (((ContinuousLinearMap.compL ℝ Profile Seed ℝ).flip (sliceLinear rate)).comp
          ((fderiv ℝ (fderiv ℝ F) (A q)).comp (sliceLinear rate))) q :=
      ((ContinuousLinearMap.compL ℝ Profile Seed ℝ).flip (sliceLinear rate)).hasFDerivAt.comp q h₂
    rw [outerPhaseSecond, h₁.fderiv_eq, h₃.fderiv, hAq]
    rfl

/-- The derivative `R_κ` of the radial coefficient of a slice is twice the second derivative of the
profile in `κ`. -/
theorem rayPhasePassage_radial_deriv {F : Seed → ℝ} (hF : ContDiffAt ℝ 2 F (θ, κ, (n : Space))) :
    fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ F)) (0, κ, (n : Space)) (0, 1, 0) =
      2 * fderiv ℝ (fderiv ℝ F) (θ, κ, (n : Space)) (0, 1, 0) (0, 1, 0) := by
  have hA : sliceLinear rate (0, 1, 0) = (0, 1, 0) := by
    change (((0 : ℝ) • rate, ((1 : ℝ), (0 : Space))) : Seed) = (0, 1, 0)
    rw [zero_smul]
  rw [fderiv_outerPhase_radial (contDiffAt_rayPhasePassage_slice hF), (slice_jet hF _ _).2, hA]

/-- A vector whose pairings are small is small. -/
private theorem norm_le_of_inner {x : Space} {A : ℝ} (h : ∀ v : Space, |⟪x, v⟫_ℝ| ≤ A * ‖v‖) :
    ‖x‖ ≤ A := by
  rcases eq_or_ne x 0 with rfl | hx
  · have := h (EuclideanSpace.single 0 1)
    simpa using this
  · have h₁ := h x
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at h₁
    exact le_of_mul_le_mul_right h₁ (norm_pos_iff.mpr hx)

/-- The angular gradients of two functions with close derivatives are close. -/
private theorem angularGradient_sub_le {F G : Profile → ℝ} {A : ℝ}
    (hF : DifferentiableAt ℝ F (0, κ, (n : Space))) (hG : DifferentiableAt ℝ G (0, κ, (n : Space)))
    (h : ∀ v : Profile, |fderiv ℝ F (0, κ, (n : Space)) v - fderiv ℝ G (0, κ, (n : Space)) v| ≤
      A * ‖v‖) :
    ‖phaseGraphAngularGradient J F 0 κ n - phaseGraphAngularGradient J G 0 κ n‖ ≤
      |J⁻¹| * (2 * A) := by
  have hn : ‖(n : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (h (1, 0, 0))
    have h₁ : ‖((1, 0, 0) : Profile)‖ = 1 := by simp [Prod.norm_def]
    rwa [h₁, mul_one] at this
  refine norm_le_of_inner fun v ↦ ?_
  rw [inner_sub_left, rayPhasePassage_inner_angularGradient hF,
    rayPhasePassage_inner_angularGradient hG, ← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((h _).trans ?_) (abs_nonneg _)
  have h₂ : ‖((0, 0, v - ⟪(n : Space), v⟫_ℝ • (n : Space)) : Profile)‖ ≤ 2 * ‖v‖ := by
    have h₃ : ‖((0, 0, v - ⟪(n : Space), v⟫_ℝ • (n : Space)) : Profile)‖ =
        ‖v - ⟪(n : Space), v⟫_ℝ • (n : Space)‖ := by simp [Prod.norm_def]
    rw [h₃]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
    have := abs_real_inner_le_norm (n : Space) v
    rw [hn, one_mul] at this
    linarith only [this]
  calc A * _ ≤ A * (2 * ‖v‖) := mul_le_mul_of_nonneg_left h₂ hA
    _ = 2 * A * ‖v‖ := by ring

/-- The constant in the passage from `RayPhaseNear` to `RayPhaseClose`. It depends on the radius `J`
and on the velocity `rate` of the time angles. -/
def rayPhaseNearConstant (J : ℝ) (rate : Angles) : ℝ :=
  4 * (‖sliceLinear rate‖ + 1) ^ 2 * (1 + |J⁻¹|) ^ 2

theorem rayPhaseNearConstant_pos (J : ℝ) (rate : Angles) : 0 < rayPhaseNearConstant J rate := by
  unfold rayPhaseNearConstant
  positivity

/-- The quantities of two functions which are `C²` at a point with close derivatives. -/
private theorem quantities_sub_le {F F₀ : Seed → ℝ} {τ : ℝ}
    (hF : ContDiffAt ℝ 2 F (θ, κ, (n : Space))) (hF₀ : ContDiffAt ℝ 2 F₀ (θ, κ, (n : Space)))
    (h₁ : ‖fderiv ℝ F (θ, κ, (n : Space)) - fderiv ℝ F₀ (θ, κ, (n : Space))‖ ≤ τ)
    (h₂ : ‖fderiv ℝ (fderiv ℝ F) (θ, κ, (n : Space)) -
      fderiv ℝ (fderiv ℝ F₀) (θ, κ, (n : Space))‖ ≤ τ) :
    let g := rayGeomSlice rate θ F
    let g₀ := rayGeomSlice rate θ F₀
    let q : Profile := (0, κ, (n : Space))
    let ga := fun q ↦ fderiv ℝ g q (1, 0, 0)
    let ga₀ := fun q ↦ fderiv ℝ g₀ q (1, 0, 0)
    let ρ := rayPhaseNearConstant J rate * τ
    (|phaseGraphRadial g q - phaseGraphRadial g₀ q| ≤ ρ ∧
      |fderiv ℝ (phaseGraphRadial g) q (0, 1, 0) - fderiv ℝ (phaseGraphRadial g₀) q (0, 1, 0)| ≤ ρ ∧
      |fderiv ℝ (phaseGraphRadial g) q (1, 0, 0) - fderiv ℝ (phaseGraphRadial g₀) q (1, 0, 0)| ≤ ρ ∧
      ‖phaseGraphAngularGradient J (phaseGraphRadial g) 0 κ n -
        phaseGraphAngularGradient J (phaseGraphRadial g₀) 0 κ n‖ ≤ ρ) ∧
    |ga q - ga₀ q| ≤ ρ ∧
      ‖phaseGraphAngularGradient J g 0 κ n - phaseGraphAngularGradient J g₀ 0 κ n‖ ≤ ρ ∧
      |fderiv ℝ ga q (1, 0, 0) - fderiv ℝ ga₀ q (1, 0, 0)| ≤ ρ ∧
      ‖phaseGraphAngularGradient J ga 0 κ n - phaseGraphAngularGradient J ga₀ 0 κ n‖ ≤ ρ ∧
      ∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
        |⟪rayGeomHess J g 0 κ n Y, e⟫_ℝ - ⟪rayGeomHess J g₀ 0 κ n Y, e⟫_ℝ| ≤ ρ * ‖Y‖ * ‖e‖ := by
  intro g g₀ q ga ga₀ ρ
  set a := ‖sliceLinear rate‖ + 1 with ha
  set j := |J⁻¹| with hj
  have hτ : 0 ≤ τ := (norm_nonneg _).trans h₁
  have ha₁ : 1 ≤ a := by linarith only [norm_nonneg (sliceLinear rate), ha]
  have ha₀ : 0 < a := one_pos.trans_le ha₁
  have hj₀ : 0 ≤ j := abs_nonneg _
  have haa : a ≤ a ^ 2 := by
    have := mul_le_mul_of_nonneg_left ha₁ ha₀.le
    linarith only [this]
  have hjj : 1 + 2 * j ≤ (1 + j) ^ 2 := by linarith only [sq_nonneg j]
  have hρ : ρ = 4 * a ^ 2 * (1 + j) ^ 2 * τ := rfl
  have haτ : 0 ≤ a ^ 2 * τ := by positivity
  have hρ₁ : 4 * (a ^ 2 * τ) * (1 + 2 * j) ≤ ρ := by
    rw [hρ]
    calc _ ≤ 4 * (a ^ 2 * τ) * (1 + j) ^ 2 := by gcongr
      _ = _ := by ring
  have hρ₂ : 0 ≤ (a ^ 2 * τ) * j := mul_nonneg haτ hj₀
  have haτ₁ : a * τ ≤ a ^ 2 * τ := mul_le_mul_of_nonneg_right haa hτ
  have hAv (v : Profile) : ‖sliceLinear rate v‖ ≤ a * ‖v‖ :=
    ((sliceLinear rate).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ha]) (norm_nonneg v))
  -- The derivatives of the slices.
  have k₁ (v : Profile) : |fderiv ℝ g q v - fderiv ℝ g₀ q v| ≤ a * τ * ‖v‖ := by
    rw [(slice_jet hF v 0).1, (slice_jet hF₀ v 0).1, ← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ τ * (a * ‖v‖) := mul_le_mul h₁ (hAv v) (norm_nonneg _) hτ
      _ = a * τ * ‖v‖ := by ring
  have k₂ (v w : Profile) :
      |outerPhaseSecond g q v w - outerPhaseSecond g₀ q v w| ≤ a ^ 2 * τ * ‖v‖ * ‖w‖ := by
    rw [(slice_jet hF v w).2, (slice_jet hF₀ v w).2]
    refine (ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ F) (θ, κ, (n : Space)) -
      fderiv ℝ (fderiv ℝ F₀) (θ, κ, (n : Space))) _ _).trans ?_
    calc _ ≤ τ * (a * ‖v‖) * (a * ‖w‖) := by
          gcongr
          · exact hAv v
          · exact hAv w
      _ = a ^ 2 * τ * ‖v‖ * ‖w‖ := by ring
  have hg : ContDiffAt ℝ 2 g q := contDiffAt_rayPhasePassage_slice hF
  have hg₀ : ContDiffAt ℝ 2 g₀ q := contDiffAt_rayPhasePassage_slice hF₀
  obtain ⟨d₁, d₂⟩ := differentiableAt_profile_first hg
  obtain ⟨d₃, d₄⟩ := differentiableAt_profile_first hg₀
  have u₁ : ‖((0, 1, 0) : Profile)‖ = 1 := by simp [Prod.norm_def]
  have u₂ : ‖((1, 0, 0) : Profile)‖ = 1 := by simp [Prod.norm_def]
  have r₁ (v : Profile) : |fderiv ℝ (phaseGraphRadial g) q v - fderiv ℝ (phaseGraphRadial g₀) q v| ≤
      2 * (a ^ 2 * τ) * ‖v‖ := by
    rw [fderiv_outerPhase_radial hg, fderiv_outerPhase_radial hg₀, ← mul_sub, abs_mul, abs_two,
      mul_assoc]
    have := k₂ v (0, 1, 0)
    rw [u₁, mul_one] at this
    exact mul_le_mul_of_nonneg_left this two_pos.le
  have r₂ (v : Profile) : |fderiv ℝ ga q v - fderiv ℝ ga₀ q v| ≤ a ^ 2 * τ * ‖v‖ := by
    have e₁ : fderiv ℝ ga q v = outerPhaseSecond g q v (1, 0, 0) := fderiv_outerPhase_first hg _ v
    have e₂ : fderiv ℝ ga₀ q v = outerPhaseSecond g₀ q v (1, 0, 0) :=
      fderiv_outerPhase_first hg₀ _ v
    have := k₂ v (1, 0, 0)
    rwa [u₂, mul_one, ← e₁, ← e₂] at this
  have hbig {x : ℝ} (hx : x ≤ 4 * (a ^ 2 * τ) * (1 + 2 * j)) : x ≤ ρ := hx.trans hρ₁
  refine ⟨⟨hbig ?_, hbig ?_, hbig ?_, hbig ?_⟩, hbig ?_, hbig ?_, hbig ?_, hbig ?_,
    fun Y e hY he ↦ ?_⟩
  · have := k₁ (0, 1, 0)
    rw [u₁, mul_one] at this
    rw [phaseGraphRadial, phaseGraphRadial, ← mul_sub, abs_mul, abs_two]
    linarith only [this, haτ₁, hρ₂, haτ]
  · have := r₁ (0, 1, 0)
    rw [u₁, mul_one] at this
    linarith only [this, hρ₂, haτ]
  · have := r₁ (1, 0, 0)
    rw [u₂, mul_one] at this
    linarith only [this, hρ₂, haτ]
  · have := angularGradient_sub_le (J := J) d₂ d₄ r₁
    linarith only [this, hρ₂, haτ]
  · have := k₁ (1, 0, 0)
    rw [u₂, mul_one] at this
    linarith only [this, haτ₁, hρ₂, haτ]
  · have := angularGradient_sub_le (J := J) (hg.differentiableAt (by simp))
      (hg₀.differentiableAt (by simp)) k₁
    have h₃ := mul_le_mul_of_nonneg_left haτ₁ hj₀
    linarith only [this, hρ₂, haτ, h₃]
  · have := r₂ (1, 0, 0)
    rw [u₂, mul_one] at this
    linarith only [this, hρ₂, haτ]
  · have := angularGradient_sub_le (J := J) d₁ d₃ r₂
    linarith only [this, hρ₂, haτ]
  · have hn : ‖(n : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    have v₁ (x : Space) : ‖((0, 0, x) : Profile)‖ = ‖x‖ := by simp [Prod.norm_def]
    have s₁ := k₂ (0, 0, J⁻¹ • Y) (0, 0, J⁻¹ • e)
    have s₂ := k₁ (0, 0, (n : Space))
    rw [v₁, v₁, norm_smul, norm_smul, Real.norm_eq_abs, ← hj] at s₁
    rw [v₁, hn, mul_one] at s₂
    have s₃ : |J⁻¹ ^ 2 * ⟪Y, e⟫_ℝ * (fderiv ℝ g q (0, 0, (n : Space)) -
        fderiv ℝ g₀ q (0, 0, (n : Space)))| ≤ j ^ 2 * (‖Y‖ * ‖e‖) * (a * τ) := by
      rw [abs_mul, abs_mul, abs_pow, ← hj]
      gcongr
      exact abs_real_inner_le_norm Y e
    have hYe : 0 ≤ ‖Y‖ * ‖e‖ := by positivity
    rw [inner_outerPhase_hessian hg hY he, inner_outerPhase_hessian hg₀ hY he]
    have hsplit : ∀ x x₀ m y y₀ : ℝ, x - m * y - (x₀ - m * y₀) = x - x₀ - m * (y - y₀) := by
      intro x x₀ m y y₀
      ring
    rw [hsplit]
    refine (abs_sub _ _).trans ((add_le_add s₁ s₃).trans ?_)
    have t₁ : a ^ 2 * τ * (j * ‖Y‖) * (j * ‖e‖) + j ^ 2 * (‖Y‖ * ‖e‖) * (a * τ) ≤
        2 * (a ^ 2 * τ) * j ^ 2 * (‖Y‖ * ‖e‖) := by
      have := mul_le_mul_of_nonneg_left haτ₁ (mul_nonneg (sq_nonneg j) hYe)
      linarith only [this]
    have t₂ : 2 * (a ^ 2 * τ) * j ^ 2 ≤ ρ := by
      rw [hρ]
      have h₃ : j ^ 2 ≤ (1 + j) ^ 2 := by gcongr; linarith only
      have h₄ := mul_le_mul_of_nonneg_left h₃ haτ
      have h₅ : 0 ≤ a ^ 2 * τ * (1 + j) ^ 2 := by positivity
      linarith only [h₄, h₅]
    exact t₁.trans ((mul_le_mul_of_nonneg_right t₂ hYe).trans_eq (mul_assoc _ _ _).symm)

/-- **Closeness at unit directions gives closeness of the quantities of the phase bounds.** Let the
profiles `G` and `G₀` be `C²` at the points with `-1/4 ≤ κ ≤ K` and unit direction, and `τ`-close at
unit directions in the sense of `RayPhaseNear`. Then they are close in the sense of `RayPhaseClose`,
with the number `rayPhaseNearConstant J rate * τ`. -/
theorem RayPhaseNear.close {K τ : ℝ} {G G₀ : Seed → ℝ} (h : RayPhaseNear K τ G G₀)
    (hG : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 G (θ, κ, (n : Space)))
    (hG₀ : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 G₀ (θ, κ, (n : Space))) :
    RayPhaseClose J K (rayPhaseNearConstant J rate * τ) rate G G₀ := by
  have key (θ : Angles) (κ : ℝ) (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) :
      ∃ F F₀ : Seed → ℝ, ContDiffAt ℝ 2 F (θ, κ, (n : Space)) ∧
        ContDiffAt ℝ 2 F₀ (θ, κ, (n : Space)) ∧
        ‖fderiv ℝ F (θ, κ, (n : Space)) - fderiv ℝ F₀ (θ, κ, (n : Space))‖ ≤ τ ∧
        ‖fderiv ℝ (fderiv ℝ F) (θ, κ, (n : Space)) -
          fderiv ℝ (fderiv ℝ F₀) (θ, κ, (n : Space))‖ ≤ τ ∧
        (∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
          rayGeomSlice rate θ G q = rayGeomSlice rate θ F q) ∧
        ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
          rayGeomSlice rate θ G₀ q = rayGeomSlice rate θ F₀ q := by
    obtain ⟨F, F₀, h₁, h₂, h₃, h₄, h₅⟩ := h θ κ hκ n
    have ht : Tendsto (fun q : Profile ↦ ((q.1 • rate + θ, q.2) : Seed)) (𝓝 (0, κ, (n : Space)))
        (𝓝 (θ, κ, (n : Space))) := by
      have := (hasFDerivAt_slice rate θ (0, κ, (n : Space))).continuousAt.tendsto
      rwa [slice_point] at this
    exact ⟨F, F₀, h₁, h₂, h₄, h₅, (ht.eventually h₃).mono fun q hq hn ↦ (hq hn).1,
      (ht.eventually h₃).mono fun q hq hn ↦ (hq hn).2⟩
  constructor
  · intro θ κ hκ n
    obtain ⟨F, F₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := key θ κ hκ n
    obtain ⟨⟨a₁, a₂, a₃, a₄⟩, -⟩ := rayPhasePassage_quantities_eq (J := J)
      (contDiffAt_rayPhasePassage_slice (rate := rate) (hG θ κ hκ n))
      (contDiffAt_rayPhasePassage_slice h₁) h₅
    obtain ⟨⟨b₁, b₂, b₃, b₄⟩, -⟩ := rayPhasePassage_quantities_eq (J := J)
      (contDiffAt_rayPhasePassage_slice (rate := rate) (hG₀ θ κ hκ n))
      (contDiffAt_rayPhasePassage_slice h₂) h₆
    dsimp only
    rw [a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄]
    exact (quantities_sub_le h₁ h₂ h₃ h₄).1
  · intro θ κ hκ n
    obtain ⟨F, F₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := key θ κ hκ n
    obtain ⟨-, a₁, a₂, a₃, a₄, a₅⟩ := rayPhasePassage_quantities_eq (J := J)
      (contDiffAt_rayPhasePassage_slice (rate := rate) (hG θ κ hκ n))
      (contDiffAt_rayPhasePassage_slice h₁) h₅
    obtain ⟨-, b₁, b₂, b₃, b₄, b₅⟩ := rayPhasePassage_quantities_eq (J := J)
      (contDiffAt_rayPhasePassage_slice (rate := rate) (hG₀ θ κ hκ n))
      (contDiffAt_rayPhasePassage_slice h₂) h₆
    dsimp only at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ⊢
    rw [a₁, a₂, a₃, a₄, a₅, b₁, b₂, b₃, b₄, b₅]
    exact (quantities_sub_le h₁ h₂ h₃ h₄).2

end NLW
