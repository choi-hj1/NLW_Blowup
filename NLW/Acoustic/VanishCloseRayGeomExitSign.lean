module

public import NLW.Acoustic.VanishCloseRayGeomExitPath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Small magnitudes for both copies

Lemma 7.5 for class (ii) with `k < c₅` at some parameter. On the interval around this parameter
where `k < 1/8` the control is close to one of the values `±1`. For the value `-1` the ray is
followed forward; for the value `+1` the reversed ray is followed.

* `RayGeomMotion.eighth_lt_abs_cosine_of_small`: `|n| > 1/8` where `κ ≤ 2` and `k ≤ c₅`.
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

/-- One of two alternatives on intervals holds to the right of a point, or the other one holds
to the left. -/
private theorem forward_or_backward {P N Q : ℝ → Prop} {t₀ : ℝ}
    (h : ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, Q t) →
      (∀ᵐ t ∂volume.restrict I, N t) ∨ ∀ᵐ t ∂volume.restrict I, P t) :
    (∀ s, 0 ≤ s → (∀ t ∈ Icc t₀ (t₀ + s), Q t) → ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + s)), N t) ∨
      ∀ s, 0 ≤ s → (∀ t ∈ Icc (t₀ - s) t₀, Q t) →
        ∀ᵐ t ∂volume.restrict (Icc (t₀ - s) t₀), P t := by
  by_contra! hc
  obtain ⟨⟨s₁, hs₁, hQ₁, h₁⟩, s₂, hs₂, hQ₂, h₂⟩ := hc
  rcases h (Icc (t₀ - s₂) (t₀ + s₁)) isPreconnected_Icc (fun t ht ↦ by
    rcases le_total t₀ t with g | g
    · exact hQ₁ t ⟨g, ht.2⟩
    · exact hQ₂ t ⟨ht.1, g⟩) with g | g
  · have g' : ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + s₁)), N t :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc (by linarith only [hs₂]) le_rfl) le_rfl) g
    exact h₁ (g'.mono fun _ a b ↦ b a)
  · have g' : ∀ᵐ t ∂volume.restrict (Icc (t₀ - s₂) t₀), P t :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl (by linarith only [hs₁])) le_rfl) g
    exact h₂ (g'.mono fun _ a b ↦ b a)

variable {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ}
  {q α L K ε Λ d C c δ V : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}
  {γ : ℝ → RayT} {v : ℝ → ℝ}

/-- Lemma 7.5 for small magnitudes and both copies: on the intervals where `k < 1/8` the control is
within `V α` of `-1` or of `1`. Then `|n| > 1/8` at the parameters where `κ ≤ 2` and `k ≤ c₅`, with
`c₅ = exitSmall Q` depending on `V` and `C` only. This assumes `RayGeomRange` and the smallness
`hsmall` of `α`. -/
theorem RayGeomMotion.eighth_lt_abs_cosine_of_small (h : RayGeomMotion S δ V γ v)
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (hr : RayGeomRange α L K ε Λ C c 3) (hδ : |δ| ≤ 1) (hV : 0 ≤ V)
    (hsmall : let Q := rayExitConst V C 3
      (Q / exitFloor Q + Q ^ 3) * exitTime Q * √α ≤ 1 / 4)
    (hsign : ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, S.k (γ t) < 1 / 8) →
      (∀ᵐ t ∂volume.restrict I, |v t + 1| ≤ V * α) ∨
        ∀ᵐ t ∂volume.restrict I, |v t - 1| ≤ V * α) {t₀ : ℝ}
    (hκ₀ : rayGeomKappa α L (γ t₀).2.1 ≤ 2)
    (hk₀ : S.k (γ t₀) ≤ exitSmall (rayExitConst V C 3)) :
    1 / 8 < |S.pathCosine (pathOuterCoordinate f) (γ t₀)| := by
  by_contra! hn
  rcases forward_or_backward (t₀ := t₀) hsign with hN | hP
  · have h₁ := h.shift t₀
    refine h₁.false_of_small hd hr hδ hV hsmall (by simpa only [zero_add] using hκ₀)
      (by simpa only [zero_add] using hn) (by simpa only [zero_add] using hk₀) fun s hs hin ↦ ?_
    have h₂ := hN s hs fun t ht ↦ by
      have := hin (t - t₀) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      rwa [sub_add_cancel] at this
    rw [ae_restrict_iff' measurableSet_Icc] at h₂ ⊢
    have hqmp := (measurePreserving_add_right (volume : Measure ℝ) t₀).quasiMeasurePreserving
    filter_upwards [hqmp.ae h₂] with t ht hts
    exact ht ⟨by linarith only [hts.1], by linarith only [hts.2]⟩
  · have h₁ := (h.shift t₀).reverse
    have e : -(0 : ℝ) + t₀ = t₀ := by rw [neg_zero, zero_add]
    refine h₁.false_of_small hd hr hδ hV hsmall (by
        change rayGeomKappa α L (γ (-0 + t₀)).2.1 ≤ 2
        rwa [e]) (by rwa [RayGeomMotion.cosine_fiber_neg, abs_neg, e])
      (by rwa [RayGeomMotion.magnitude_fiber_neg, e]) fun s hs hin ↦ ?_
    have h₂ := hP s hs fun t ht ↦ by
      have := hin (t₀ - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      rwa [RayGeomMotion.magnitude_fiber_neg, neg_sub, sub_add_cancel] at this
    rw [ae_restrict_iff' measurableSet_Icc] at h₂ ⊢
    have hqmp := (measurePreserving_add_right (volume : Measure ℝ) t₀).quasiMeasurePreserving.comp
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [hqmp.ae h₂] with t ht hts
    have h₃ : |v (-t + t₀) - 1| ≤ V * α :=
      ht ⟨by change t₀ - s ≤ -t + t₀; linarith only [hts.2],
        by change -t + t₀ ≤ t₀; linarith only [hts.1]⟩
    have e₁ : -v (-t + t₀) + 1 = -(v (-t + t₀) - 1) := by ring
    rw [e₁, abs_neg]
    exact h₃

end NLW
