module

public import NLW.Acoustic.VanishCloseRayGeomExitState
public import NLW.Acoustic.VanishCloseRayGeomExitStop
public import NLW.Acoustic.VanishCloseRayGeomMotion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Rays near a direction copy leave the region

Lemma 7.5 for class (ii) with `k(0) < c₅`. A complete ray over the ball, whose control is `-1 +
O(α)` as long as `k < 1/8`, cannot satisfy `κ ≤ 2`, `|n| ≤ 1/8` and `k ≤ c₅` at a parameter: it
would leave the ball through `κ < -1/4` over a parameter length `A₅ α`.

* `RayGeomMotion.kappa_ac`: absolute continuity of `κ`.
* `RayGeomMotion.false_of_small`: the contradiction.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

private theorem hasDerivAt_of_shift {g : ℝ → ℝ} {g' t : ℝ}
    (h : HasDerivAt (fun s ↦ g (s + t)) g' 0) : HasDerivAt g g' t := by
  rw [← sub_self t] at h
  have h₁ := h.comp_sub_const t t
  simpa only [sub_add_cancel] using h₁

variable {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ}
  {q α L K ε Λ d C c δ V : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}
  {γ : ℝ → RayT} {v : ℝ → ℝ}

namespace RayGeomMotion

/-- The coordinate `κ` is absolutely continuous along the ray. -/
theorem kappa_ac (h : RayGeomMotion S δ V γ v) (hαL : α * L ≠ 0) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ rayGeomKappa α L (γ t).2.1) a b := by
  let D : RayT →L[ℝ] Space := (ContinuousLinearMap.fst ℝ Space Space).comp
    (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space))
  have h₁ : AbsolutelyContinuousOnInterval (fun t ↦ ‖(γ t).2.1‖) a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
      (D.lipschitzWith.comp_absolutelyContinuousOnInterval (h.ac a b))
  refine absolutelyContinuousOnInterval_comp_of_contDiffAt
    (P := fun r : ℝ ↦ (1 - r) / (α * L * (1 + r))) h₁ fun t _ ↦ ?_
  have h₂ : α * L * (1 + ‖(γ t).2.1‖) ≠ 0 := mul_ne_zero hαL (by positivity)
  exact (contDiffAt_const.sub contDiffAt_id).div
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)) h₂

/-- Lemma 7.5 for small magnitudes. The control is close to `-1` on the initial intervals where the
magnitude is below the threshold `1/8`. The conditions at the parameter `0` are contradictory when
`k ≤ c₅ = exitSmall Q`, under `RayGeomRange` and the smallness `hsmall` of `α`; here `Q =
rayExitConst V C 3`. -/
theorem false_of_small (h : RayGeomMotion S δ V γ v)
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (hr : RayGeomRange α L K ε Λ C c 3) (hδ : |δ| ≤ 1) (hV : 0 ≤ V)
    (hsmall : let Q := rayExitConst V C 3
      (Q / exitFloor Q + Q ^ 3) * exitTime Q * √α ≤ 1 / 4)
    (hκ₀ : rayGeomKappa α L (γ 0).2.1 ≤ 2)
    (hn : |S.pathCosine (pathOuterCoordinate f) (γ 0)| ≤ 1 / 8)
    (hk₀ : S.k (γ 0) ≤ exitSmall (rayExitConst V C 3))
    (hv : ∀ s, 0 ≤ s → (∀ t ∈ Icc 0 s, S.k (γ t) < 1 / 8) →
      ∀ᵐ t ∂volume.restrict (Icc 0 s), |v t + 1| ≤ V * α) : False := by
  have hα := hr.α_pos
  have hαL : α * L ≠ 0 := (mul_pos hα hr.L_pos).ne'
  have hkc : Continuous fun t ↦ S.k (γ t) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have h₁ := (h.magnitude_ac (t - 1) (t + 1)).continuousOn
    rw [uIcc_of_le (by linarith only)] at h₁
    exact h₁.continuousAt (Icc_mem_nhds (by linarith only) (by linarith only))
  refine false_of_exit_rates (κ := fun t ↦ rayGeomKappa α L (γ t).2.1)
    (u := fun t ↦ 1 + S.pathCosine (pathOuterCoordinate f) (γ t)) (k := fun t ↦ S.k (γ t))
    hα (one_le_rayExitConst hV hr.one_le_C hr.two_le) hsmall
    (hr.continuous_kappa.comp h.continuous.snd.fst) hkc h.magnitude_pos
    (fun s _ ↦ h.kappa_ac hαL 0 s) (fun s _ ↦ h.magnitude_ac 0 s) (fun s hs hκ ↦ ?_) hκ₀
    (by linarith only [(abs_le.mp hn).1]) hk₀
    (fun t _ ↦ hd.kappa_ge hα hr.L_pos hr.αL_lt (h.position t)) fun s hs hin ↦ ?_
  · have h₁ : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 s :=
      LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) (by simp [LipschitzOnWith])
    refine h₁.add (h.cosine_ac hd.symbols hd.radius_lt.le fun t ht ↦ ?_)
    rw [uIcc_of_le hs] at ht
    exact hr.ne_zero (hκ t ht)
  · filter_upwards [hv s hs fun t ht ↦ (hin t ht).2, ae_restrict_of_ae h.motion,
      ae_restrict_of_ae h.control, ae_restrict_mem measurableSet_Icc] with t h₁ h₂ h₃ ht
    have dΓ : HasDerivAt (fun s ↦ γ (s + t))
        (torusRayVelocity S.k S.mom S.Ω δ (γ (0 + t)) (v t)) 0 := by
      rw [zero_add]
      refine HasDerivAt.comp_add_const (0 : ℝ) t ?_
      rwa [zero_add]
    have hκt : rayGeomKappa α L (γ (0 + t)).2.1 ≤ 3 := by
      rw [zero_add]
      exact (hin t ht).1
    obtain ⟨-, k', n', κ', d₁, e₁, d₂, e₂, d₃, e₃⟩ := hd.exit_rates hr hδ h₃ h₁
      (fun s ↦ h.phase (s + t)) dΓ (h.position (0 + t)) hκt (h.magnitude_pos (0 + t))
    rw [zero_add] at e₁ e₂ e₃
    exact ⟨k', n', κ', hasDerivAt_of_shift d₁, e₁,
      (hasDerivAt_of_shift d₂).const_add 1, e₂, hasDerivAt_of_shift d₃, e₃⟩

end RayGeomMotion

end NLW
