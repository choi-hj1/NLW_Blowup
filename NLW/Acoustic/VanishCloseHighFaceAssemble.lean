module

public import NLW.Acoustic.VanishCloseBandSumDiagonal
public import NLW.Acoustic.VanishCloseHighFaceTrial

/-! # The finite-scale statements on `k = ∞`

Proposition 8.6: the finite-scale statements which give the identities on the face `k = ∞` for the
failure sequence. All of them except the transport on the bands between the gaps are proved from the
hypotheses on the coefficients, the symbols of the graph, the comparison metric, the support of the
sign measures and the potential.

* `VanishCloseBandSumCoefficients.infiniteBalances_of_band`: the statements, given the one on the bands.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace GraphJoinFailureSequence.VanishCloseBandSumCoefficients

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)}
  {K : Set Space} {D κ K₀ : ℝ}

/-- Proposition 8.6 on the face `k = ∞`: the finite-scale statements `VanishCloseInfiniteBalances`
for `τ = 2 π a`, the damping `δ` and the shift `cStar`. The transport on the bands between the gaps,
`hband`, is a hypothesis here; the other four statements are proved.
-/
theorem infiniteBalances_of_band (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
    (hL : S.VanishCloseHighSymbols L) {κc : ℝ} (hκc : 0 < κc) (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) {V : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (θ₀ : ℕ → ℝ)
    (hθ : ∀ m t, S.rapidPotential (S.σ m) t = (V (S.bandSumAngle θ₀ m t)).re)
    (hband : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → S.VanishCloseInfiniteApprox fun x ↦
      ((vanishCloseStripCutoff (2 * Real.pi * a) (vanishCloseRescale L Bcomp x).val.2.2.2.2 : ℝ) : ℂ) •
        L.readout δ S.cStar f (graphJoinRayCoordinates (fun _ ↦ 1) (vanishCloseRescale L Bcomp x).val)) :
    S.VanishCloseInfiniteBalances L (2 * Real.pi * a) δ S.cStar where
  diagonal _ hq := hS.infiniteApprox_diagonal hκc hB hell hq
  band := hband
  high _ hf hfc hfs :=
    hS.infiniteApprox_high hL hκc hB hell hball (mul_pos Real.two_pi_pos ha) hf hfc hfs
  plus _ hf hfc hfs := hS.infiniteApprox_plus hL hκc hB hell hball ha hV hper hreal θ₀ hθ hf hfc hfs
  minus _ hf hfc hfs := hS.infiniteApprox_minus hL hκc hB hell hball ha hV hper hreal θ₀ hθ hf hfc hfs

end GraphJoinFailureSequence.VanishCloseBandSumCoefficients

end NLW
