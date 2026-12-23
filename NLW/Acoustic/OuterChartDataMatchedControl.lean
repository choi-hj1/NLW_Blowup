module

public import NLW.Acoustic.OuterChartDataArrivalControl

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing bounds for exact solutions close to the transition layer

Section 4.4, (4.23). `OuterChartCloseAt` states that an exact flat solution agrees with the
transition layer at the initial section up to `O(ε³)` for the velocity and `O(ε⁴)` for the scaled
gradients of the potential. The theorem of this file writes the scaled gradients of the unknown
minus those of the potential gap in terms of the exact solution and the layer. The bootstrap bounds
are in `OuterChartDataFinal`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₂ Y₁ Y : P → Set (ℝ × ℝ)} {χ χ₂ heat Γ : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ γ₀ Γmax ℓ : ℝ} {X : OuterChartTransition P}
  {e : ℕ → ℝ} {g : OuterChartIndexed e ε → OuterChartShift}

/-- An exact solution `G` agrees with the transition layer at the slow position and the
angles `x` of the initial section through order `m`: the words of length at most `m` in
`ε² ∂ₛ` and the coordinate derivatives of the velocity difference are at most `T₀ ε³`, and
those in the coordinate derivatives of the scaled gradients of the potential
difference are at most `T₀ ε⁴`. Both differences are taken on the graphs of `O`. -/
structure OuterChartCloseAt (N Λ : ℕ) (ε : P → ℝ) (E : OuterChartEntry P)
    (X : OuterChartTransition P) (Γ : P → ℝ × ℝ → ℝ) (O : OuterProfile)
    (G : OuterChartPoint → ℝ) (m : ℕ) (T₀ : ℝ) (n : ℕ) (i : P) (x : InwardTraceParameters) :
    Prop where
  velocity : ∀ u : List (Option BootLetter), u.length ≤ m →
    |outerChartWord (outerChartLetter (ε i)) u (fun q ↦
      OuterProfile.radialVelocity G (O.graphPoint (ε i) q) -
        outerChartLayerVelocity ε E X (fun i z ↦ Γ i z.1) n i (q.1 / ε i ^ 2, q.2))
          (ε i ^ 2 * outerChartStart n, x)| ≤ T₀ * ε i ^ 3
  gradient : ∀ v, ∀ u : List BootLetter, u.length ≤ m →
    |outerChartWord (outerChartLetter (ε i)) (u.map some) (fun q ↦ (ε i)⁻¹ *
      outerDir ((outerChartActualFrame N Λ).Y (ε i) v) (fun q ↦ G (O.graphPoint (ε i) q) -
        outerChartLayerPotential ε E X n i (q.1 / ε i ^ 2, q.2)) q)
          (ε i ^ 2 * outerChartStart n, x)| ≤ T₀ * ε i ^ 4

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X) (he : ∀ n, e n ≤ X.threshold n)
  (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
    (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e))
  (hG : OuterChartGraphsAgree N Λ ε Y₁ X e (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e) g)
include H hN hΛ hX he hI hG

/-- The scaled gradients of the unknown minus those of the potential gap. -/
theorem gradient_difference (χ' : ℝ → ℝ) (p : OuterChartIndexed e ε)
    {O : Set OuterChartPoint} (hO : IsOpen O) (hOb : ∀ q ∈ O,
      ((q.1 / ε p.1.2 ^ 2, q.2) : OuterChartPoint) ∈
        outerChartBand (outerChartStart p.1.1) (Y₁ p.1.2))
    {W : Set OuterChartPoint} (hW : IsOpen W) {G : OuterChartPoint → ℝ}
    (hGs : ContDiffOn ℝ ∞ G W) (hQs : ContDiff ℝ ∞ (outerChartActual N Λ (ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ').Q)
    (hGm : ∀ q ∈ O, (outerChartActual N Λ (ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ').graphPoint (ε p.1.2) q ∈ W)
    (V : InwardTraceParameters) {q : OuterChartPoint} (hq : q ∈ O) :
    outerDir V ((outerChartActual N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p)
        (g p) χ').graphDifference (ε p.1.2) G (outerChartPhysical N Λ (ε p.1.2)
          (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p))) q / ε p.1.2 -
      (ε p.1.2)⁻¹ * outerDir V (fun q ↦ outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p
        (q.1 / ε p.1.2 ^ 2, q.2)) q =
    (ε p.1.2)⁻¹ * outerDir V (fun q ↦ G ((outerChartActual N Λ (ε p.1.2)
        (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ').graphPoint (ε p.1.2) q) -
      outerChartLayerPotential ε E X p.1.1 p.1.2 (q.1 / ε p.1.2 ^ 2, q.2)) q := by
  let I := outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e
  let A := outerChartActual N Λ (ε p.1.2) (I p) (g p) χ'
  let D₁ : OuterChartPoint → ℝ := A.graphDifference (ε p.1.2) G
    (outerChartPhysical N Λ (ε p.1.2) (I p))
  let D₂ : OuterChartPoint → ℝ := fun q ↦
    outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p (q.1 / ε p.1.2 ^ 2, q.2)
  have hgp := OuterProfile.contDiff_graphPoint (O := A) (ε := ε p.1.2) hQs
  have h₁ : DifferentiableAt ℝ D₁ q := by
    have h₂ := (hGs.contDiffAt (hW.mem_nhds (hGm q hq))).comp q hgp.contDiffAt
    have h₃ := ((outerChartPhysical_smooth hI hN hΛ p).contDiffAt
      (isOpen_outerChartPhysicalDomain.mem_nhds (H.unscale_graphPoint hX he hG χ' p
        (hOb q hq)).2)).comp q hgp.contDiffAt
    exact (h₂.sub h₃).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ D₂ q := by
    have hm : ContDiff ℝ ∞ fun q : OuterChartPoint ↦
        ((q.1 / ε p.1.2 ^ 2, q.2) : OuterChartPoint) :=
      (contDiff_fst.div_const _).prodMk contDiff_snd
    exact (ContDiffAt.comp (g := outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p) q
      ((H.contDiffOn_potentialGap hN hΛ hX he hI p).contDiffAt
        ((isOpen_outerChartBand (H.entry.isOpen _)).mem_nhds
          ⟨(hOb q hq).1, H.subset _ (hOb q hq).2⟩))
          hm.contDiffAt).differentiableAt (by simp)
  have h₃ : (fun q ↦ G (A.graphPoint (ε p.1.2) q) -
      outerChartLayerPotential ε E X p.1.1 p.1.2 (q.1 / ε p.1.2 ^ 2, q.2)) =ᶠ[𝓝 q]
        fun q ↦ D₁ q - D₂ q := by
    filter_upwards [hO.mem_nhds hq] with z hz
    have h₄ := H.physical_graphPoint hX he hG χ' p (hOb z hz)
    change _ = G (A.graphPoint (ε p.1.2) z) - outerChartPhysical N Λ (ε p.1.2) (I p)
      (A.graphPoint (ε p.1.2) z) - D₂ z
    rw [h₄]
    change _ = _ - (_ - D₂ z) - D₂ z
    ring
  have h₅ : outerDir V (fun q ↦ G (A.graphPoint (ε p.1.2) q) -
      outerChartLayerPotential ε E X p.1.1 p.1.2 (q.1 / ε p.1.2 ^ 2, q.2)) q =
        outerDir V D₁ q - outerDir V D₂ q := by
    unfold outerDir inwardTraceDirectional
    rw [h₃.fderiv_eq, fderiv_fun_sub h₁ h₂]
    rfl
  rw [h₅]
  change outerDir V D₁ q / ε p.1.2 - (ε p.1.2)⁻¹ * outerDir V D₂ q = _
  ring

end OuterChartArrival

end NLW
