module

public import NLW.Acoustic.SeedLinearizedLetter
public import NLW.Acoustic.SeedTrialOpHat
public import NLW.Acoustic.JoinedLinearShiftedMap
import NLW.Acoustic.SeedLinearizedRadial
import all NLW.Radial.JoinedLinearOrderTangent
import NLW.Acoustic.BaseFamilySeedInputsPointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions of the outer variables in the null chart

(2.6), (5.2) and Section 6.1. A function of the variables `(x, Θ, ω)` is read in the chart `(a, κ,
ω)` on the clock orbit through `θ`, where `a` is the slow time (`τ` in the paper), with `x = (κ - 1)
/ ε` and `Θ = θ + ε⁻¹ a Ω + Ω H_b / ε`. The derivatives of the correction along `∂_κ`, `∂_a` and the
rotations divided by `J` are expressed by the fields `seedTrialOpHatApply` in
`SeedResidualFinalPull` (`seedResidual_field_jets`). This file proves that the iterated derivative
is the derivative of the first derivative, and that at a point of the unit sphere both derivatives
of a `C²` function depend only on the values on the unit sphere (`seedLinearized_congr_sphere`).
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Chart" => ℝ × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

section Iterated

variable {J : ℝ} {G : Chart → ℝ}

/-- The direction of a field as a function of the point, with its derivative. -/
private theorem hasFDerivAt_direction (J : ℝ) (k : Frame) (p : Chart) :
    ∃ M : Chart →L[ℝ] Chart, HasFDerivAt (fun p : Chart => seedLinearizedDirection J p.2.2 k) M p ∧
      ∀ l, M (seedLinearizedDirection J p.2.2 l) = match l, k with
        | some (some i), some (some j) =>
            (0, 0, J⁻¹ • joinedRotation j (J⁻¹ • joinedRotation i p.2.2))
        | _, _ => 0 := by
  match k with
  | none => exact ⟨0, hasFDerivAt_const _ _, fun l => by rcases l with _ | _ | l <;> rfl⟩
  | some none => exact ⟨0, hasFDerivAt_const _ _, fun l => by rcases l with _ | _ | l <;> rfl⟩
  | some (some j) =>
    let M : Chart →L[ℝ] Chart := (ContinuousLinearMap.inr ℝ ℝ (ℝ × Space)).comp
      ((ContinuousLinearMap.inr ℝ ℝ Space).comp ((J⁻¹ • joinedRotation j).comp
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))))
    refine ⟨M, M.hasFDerivAt, fun l => ?_⟩
    rcases l with _ | _ | l
    · change ((0 : ℝ), (0 : ℝ), J⁻¹ • joinedRotation j (0 : Space)) = 0
      rw [map_zero, smul_zero]
      rfl
    · change ((0 : ℝ), (0 : ℝ), J⁻¹ • joinedRotation j (0 : Space)) = 0
      rw [map_zero, smul_zero]
      rfl
    · rfl

/-- The iterated derivative is the derivative of the first derivative. -/
theorem fderiv_seedLinearizedFirst {p : Chart} (hG : ContDiffAt ℝ 2 G p) (k l : Frame) :
    fderiv ℝ (fun p : Chart => seedLinearizedFirst J G p.1 p.2.1 p.2.2 l) p
        (seedLinearizedDirection J p.2.2 k) =
      seedLinearizedIterated J G p.1 p.2.1 p.2.2 k l := by
  obtain ⟨M, hM, hMv⟩ := hasFDerivAt_direction J l p
  have h₁ : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
    ((hG.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h₂ := (h₁.clm_apply hM).fderiv
  change fderiv ℝ (fun p : Chart => fderiv ℝ G p (seedLinearizedDirection J p.2.2 l)) p _ = _
  rw [h₂]
  change fderiv ℝ G p (M (seedLinearizedDirection J p.2.2 k)) +
    fderiv ℝ (fderiv ℝ G) p (seedLinearizedDirection J p.2.2 k)
        (seedLinearizedDirection J p.2.2 l) = _
  rw [hMv k, add_comm]
  unfold seedLinearizedIterated
  refine congrArg₂ (· + ·) rfl ?_
  have h₀ : fderiv ℝ G p 0 = 0 := (fderiv ℝ G p).map_zero
  match k, l with
  | none, none => exact h₀
  | none, some none => exact h₀
  | none, some (some _) => exact h₀
  | some none, none => exact h₀
  | some none, some none => exact h₀
  | some none, some (some _) => exact h₀
  | some (some _), none => exact h₀
  | some (some _), some none => exact h₀
  | some (some _), some (some _) => rfl

end Iterated

section Sphere

variable {J : ℝ} {G G' : Chart → ℝ}

/-- A function which vanishes on the unit sphere near a point of it has vanishing derivatives along
the fields. -/
private theorem first_eq_zero {p : Chart} (hy : ‖p.2.2‖ = 1) (hG : DifferentiableAt ℝ G p)
    (h : ∀ᶠ p' in 𝓝 p, ‖p'.2.2‖ = 1 → G p' = 0) (k : Frame) :
    seedLinearizedFirst J G p.1 p.2.1 p.2.2 k = 0 := by
  have key {γ : ℝ → Chart} (hγ : HasDerivAt γ (seedLinearizedDirection J p.2.2 k) 0) (h₀ : γ 0 = p)
      (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(γ t).2.2‖ = 1) :
      fderiv ℝ G p (seedLinearizedDirection J p.2.2 k) = 0 := by
    have hG' : HasFDerivAt G (fderiv ℝ G p) (γ 0) := by rw [h₀]; exact hG.hasFDerivAt
    have h₁ := hG'.comp_hasDerivAt (0 : ℝ) hγ
    have hc : Tendsto γ (𝓝 0) (𝓝 p) := by
      have := hγ.continuousAt
      rwa [ContinuousAt, h₀] at this
    have h₂ : G ∘ γ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hc.eventually h, hs] with t h₃ h₄
      exact h₃ h₄
    exact h₁.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h₂)
  change fderiv ℝ G p (seedLinearizedDirection J p.2.2 k) = 0
  obtain ⟨a, κ, y⟩ := p
  match k with
  | none =>
    exact key (γ := fun t => (a, κ + t, y)) ((hasDerivAt_const _ _).prodMk
      (((hasDerivAt_id' (0 : ℝ)).const_add κ).prodMk (hasDerivAt_const _ _))) (by simp)
        (Eventually.of_forall fun _ => hy)
  | some none =>
    exact key (γ := fun t => (a + t, κ, y)) (((hasDerivAt_id' (0 : ℝ)).const_add a).prodMk
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))) (by simp)
          (Eventually.of_forall fun _ => hy)
  | some (some i) =>
    have hw : ⟪y, J⁻¹ • joinedRotation i y⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_rotation, mul_zero]
    refine key (γ := fun t => (a, κ, ‖y + t • J⁻¹ • joinedRotation i y‖⁻¹ •
      (y + t • J⁻¹ • joinedRotation i y))) ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_curve hy hw))) ?_
            (Eventually.of_forall fun t => ?_)
    · have hy' : ‖y‖ = 1 := hy
      simp [hy']
    · have h₃ : y + t • J⁻¹ • joinedRotation i y ≠ 0 := by
        intro h₃
        have h₄ : ⟪y, y + t • J⁻¹ • joinedRotation i y⟫_ℝ = 1 := by
          rw [inner_add_right, real_inner_smul_right, hw, mul_zero, add_zero,
            real_inner_self_eq_norm_sq, show ‖y‖ = 1 from hy, one_pow]
        rw [h₃, inner_zero_right] at h₄
        exact zero_ne_one h₄
      exact norm_smul_inv_norm (𝕜 := ℝ) h₃

/-- The first and the iterated derivatives along the fields at a point of the unit sphere depend
only on the values on the unit sphere. -/
theorem seedLinearized_congr_sphere {p : Chart} (hy : ‖p.2.2‖ = 1) (hG : ContDiffAt ℝ 2 G p)
    (hG' : ContDiffAt ℝ 2 G' p) (h : ∀ᶠ p' in 𝓝 p, ‖p'.2.2‖ = 1 → G p' = G' p') :
    seedLinearizedFirst J G p.1 p.2.1 p.2.2 = seedLinearizedFirst J G' p.1 p.2.1 p.2.2 ∧
      seedLinearizedIterated J G p.1 p.2.1 p.2.2 = seedLinearizedIterated J G' p.1 p.2.1 p.2.2 := by
  let D : Chart → ℝ := fun p => G p - G' p
  have hD : ContDiffAt ℝ 2 D p := hG.sub hG'
  have h₀ : ∀ᶠ p' in 𝓝 p, ‖p'.2.2‖ = 1 → D p' = 0 := h.mono fun p' h' hn => sub_eq_zero.2 (h' hn)
  have hreg : ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 G p' ∧ ContDiffAt ℝ 2 G' p' ∧ ContDiffAt ℝ 2 D p' :=
    (hG.eventually (by simp)).and ((hG'.eventually (by simp)).and (hD.eventually (by simp)))
  -- the first derivatives vanish at the points of the sphere near `p`
  have h₁ (l : Frame) : ∀ᶠ p' in 𝓝 p, ‖p'.2.2‖ = 1 →
      seedLinearizedFirst J D p'.1 p'.2.1 p'.2.2 l = 0 := by
    filter_upwards [h₀.eventually_nhds, hreg] with p' h' hr hn
    exact first_eq_zero hn (hr.2.2.differentiableAt (by simp)) h' l
  have hsub {p' : Chart} (h₂ : ContDiffAt ℝ 2 G p') (h₃ : ContDiffAt ℝ 2 G' p') (l : Frame) :
      seedLinearizedFirst J D p'.1 p'.2.1 p'.2.2 l =
        seedLinearizedFirst J G p'.1 p'.2.1 p'.2.2 l -
            seedLinearizedFirst J G' p'.1 p'.2.1 p'.2.2 l := by
    have h₄ := ((h₂.differentiableAt (by simp)).hasFDerivAt.sub
      (h₃.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun p => G p - G' p) p' _ = _
    rw [show fderiv ℝ (fun p => G p - G' p) p' = _ from h₄]
    rfl
  refine ⟨funext fun l => ?_, funext fun k => funext fun l => ?_⟩
  · have h₂ := (h₁ l).self_of_nhds hy
    rw [hsub hG hG'] at h₂
    exact sub_eq_zero.1 h₂
  · have hd {G₀ : Chart → ℝ} (h₃ : ContDiffAt ℝ 2 G₀ p) : DifferentiableAt ℝ
        (fun p : Chart => seedLinearizedFirst J G₀ p.1 p.2.1 p.2.2 l) p := by
      obtain ⟨M, hM, -⟩ := hasFDerivAt_direction J l p
      exact ((((h₃.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt).clm_apply
        hM).differentiableAt
    have h₂ := first_eq_zero (J := J) (G := fun p => seedLinearizedFirst J D p.1 p.2.1 p.2.2 l) hy
      (hd hD) (h₁ l) k
    have h₃ : (fun p : Chart => seedLinearizedFirst J D p.1 p.2.1 p.2.2 l) =ᶠ[𝓝 p] fun p =>
        seedLinearizedFirst J G p.1 p.2.1 p.2.2 l - seedLinearizedFirst J G' p.1 p.2.1 p.2.2 l :=
      hreg.mono fun p' hr => hsub hr.1 hr.2.1 l
    change fderiv ℝ (fun p : Chart => seedLinearizedFirst J D p.1 p.2.1 p.2.2 l) p _ = 0 at h₂
    rw [h₃.fderiv_eq, ((hd hG).hasFDerivAt.fun_sub (hd hG').hasFDerivAt).fderiv] at h₂
    have h₄ : fderiv ℝ (fun p : Chart => seedLinearizedFirst J G p.1 p.2.1 p.2.2 l) p
        (seedLinearizedDirection J p.2.2 k) = fderiv ℝ (fun p : Chart =>
          seedLinearizedFirst J G' p.1 p.2.1 p.2.2 l) p (seedLinearizedDirection J p.2.2 k) :=
      sub_eq_zero.1 h₂
    rwa [fderiv_seedLinearizedFirst hG, fderiv_seedLinearizedFirst hG'] at h₄

end Sphere

end NLW
