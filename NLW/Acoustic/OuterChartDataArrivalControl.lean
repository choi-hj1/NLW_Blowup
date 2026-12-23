module

public import NLW.Acoustic.OuterChartDataLayerMatch
public import NLW.Acoustic.OuterChartDataActualControl

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unknowns at the initial section in terms of the exact solution

Section 4.4. Assume the arrival data, the bounds of the transition layer and that the graphs of the
outgoing problem agree with those of the layer near the initial sections. Then on these graphs the
unknown `w₁` minus the difference of the layer velocity and the outgoing velocity is the exact
velocity minus the layer velocity, and the outgoing potential is the layer potential minus the
potential gap. The identity for the scaled gradients is `gradient_difference` in
`OuterChartDataMatchedControl`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat Γ : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ ℓ : ℝ} {X : OuterChartTransition P} {e : ℕ → ℝ}
  {g : OuterChartIndexed e ε → OuterChartShift}

/-- The graphs of the outgoing problem agree with the graphs of the transition layers
near the initial sections, over the slow positions `Y i`. -/
@[expose] def OuterChartGraphsAgree (N Λ : ℕ) (ε : P → ℝ) (Y : P → Set (ℝ × ℝ))
    (X : OuterChartTransition P) (e : ℕ → ℝ) (I : OuterChartIndexed e ε → OuterChartInput)
    (g : OuterChartIndexed e ε → OuterChartShift) : Prop :=
  ∀ p : OuterChartIndexed e ε, ∀ q ∈ outerChartBand (outerChartStart p.1.1) (Y p.1.2),
    X.graph p.1.1 p.1.2 q = -q.1 +
      outerChartRise N Λ (ε p.1.2) (I p) (g p) (ε p.1.2 ^ 2 * q.1, q.2)

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X) (he : ∀ n, e n ≤ X.threshold n)
  (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
    (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e))
  (hG : OuterChartGraphsAgree N Λ ε Y₁ X e (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e) g)
include H hX he hG

/-- The point of the graph in the scaled radius near an initial section. -/
theorem unscale_graphPoint (χ' : ℝ → ℝ) (p : OuterChartIndexed e ε) {q : OuterChartPoint}
    (hq : ((q.1 / ε p.1.2 ^ 2, q.2) : OuterChartPoint) ∈
      outerChartBand (outerChartStart p.1.1) (Y₁ p.1.2)) :
    outerChartUnscale (ε p.1.2) ((outerChartActual N Λ (ε p.1.2)
        (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ').graphPoint (ε p.1.2) q) =
      (ε p.1.2 * X.graph p.1.1 p.1.2 (q.1 / ε p.1.2 ^ 2, q.2), q.2) ∧
    ((outerChartActual N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p)
      χ').graphPoint (ε p.1.2) q) ∈ outerChartPhysicalDomain := by
  have hε := (H.entry.small p.1.2).1.ne'
  have h₁ := hG p _ hq
  have h₂ : ε p.1.2 ^ 2 * (q.1 / ε p.1.2 ^ 2) = q.1 :=
    mul_div_cancel₀ _ (pow_ne_zero 2 hε)
  dsimp only at h₁
  rw [h₂] at h₁
  have h₃ : outerChartUnscale (ε p.1.2) ((outerChartActual N Λ (ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ').graphPoint (ε p.1.2) q) =
        (ε p.1.2 * X.graph p.1.1 p.1.2 (q.1 / ε p.1.2 ^ 2, q.2), q.2) := by
    refine Prod.ext ?_ rfl
    change (1 - q.1 + ε p.1.2 ^ 2 * outerChartRise N Λ (ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) (q.1, q.2) - 1) / ε p.1.2 = _
    rw [h₁]
    field_simp
    ring
  refine ⟨h₃, ?_⟩
  let v : {i // ε i ≤ X.threshold p.1.1} → P := Subtype.val
  have hj := (H.reindex v).entry.stretch_jet (fun i ↦ hX.small p.1.1 i.1 i.2)
    ⟨p.1.2, p.2.trans (he _)⟩ (x := (X.graph p.1.1 p.1.2 (q.1 / ε p.1.2 ^ 2, q.2), q.2))
      ⟨(hX.moving p.1.1).graph_mem ⟨p.1.2, p.2.trans (he _)⟩ _
        ⟨hq.1, H.subset _ hq.2⟩, H.subset _ hq.2⟩
  have h₄ : outerChartUnscale (ε p.1.2) ((outerChartActual N Λ (ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ').graphPoint (ε p.1.2) q) ∈
        outerChartJetDomain (ε p.1.2) := by
    rw [h₃]
    exact hj
  have h₅ : 1 + ε p.1.2 * (outerChartUnscale (ε p.1.2) ((outerChartActual N Λ (ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ').graphPoint (ε p.1.2) q)).1 ∈
        Ioo (-1 : ℝ) 1 := h₄
  rwa [outerChartUnscale_one hε] at h₅

include hN hΛ hI

/-- The unknown `w₁` minus the velocity gap of the layer is the exact velocity minus
the velocity of the layer. -/
theorem velocity_difference (χ' : ℝ → ℝ) (p : OuterChartIndexed e ε) {q : OuterChartPoint}
    (hq : ((q.1 / ε p.1.2 ^ 2, q.2) : OuterChartPoint) ∈
      outerChartBand (outerChartStart p.1.1) (Y₁ p.1.2)) (G : OuterChartPoint → ℝ) :
    (outerChartActual N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p)
        χ').graphDifference (ε p.1.2) (OuterProfile.radialVelocity G)
          (OuterProfile.radialVelocity (outerChartPhysical N Λ (ε p.1.2)
            (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p))) q -
      outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ X e p (q.1 / ε p.1.2 ^ 2, q.2) =
    OuterProfile.radialVelocity G ((outerChartActual N Λ (ε p.1.2)
        (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ').graphPoint (ε p.1.2) q) -
      outerChartLayerVelocity ε E X (fun i z ↦ Γ i z.1) p.1.1 p.1.2
        (q.1 / ε p.1.2 ^ 2, q.2) := by
  obtain ⟨h₁, h₂⟩ := H.unscale_graphPoint hX he hG χ' p hq
  have h₃ := outerChartPhysical_velocity hI hN hΛ p h₂
  rw [h₁] at h₃
  unfold OuterProfile.graphDifference outerChartVelocityGap
  rw [h₃]
  ring

omit hN hΛ hI in
/-- The outgoing potential on the graphs near an initial section. -/
theorem physical_graphPoint (χ' : ℝ → ℝ) (p : OuterChartIndexed e ε) {q : OuterChartPoint}
    (hq : ((q.1 / ε p.1.2 ^ 2, q.2) : OuterChartPoint) ∈
      outerChartBand (outerChartStart p.1.1) (Y₁ p.1.2)) :
    outerChartPhysical N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p)
        ((outerChartActual N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p)
          χ').graphPoint (ε p.1.2) q) =
      outerChartLayerPotential ε E X p.1.1 p.1.2 (q.1 / ε p.1.2 ^ 2, q.2) -
        outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p (q.1 / ε p.1.2 ^ 2, q.2) := by
  obtain ⟨h₁, -⟩ := H.unscale_graphPoint hX he hG χ' p hq
  rw [outerChartPhysical_eq (H.entry.small p.1.2).1.ne']
  dsimp only
  rw [h₁]
  unfold outerChartPotentialGap
  ring

end OuterChartArrival

end NLW
