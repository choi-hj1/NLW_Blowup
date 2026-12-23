module

public import NLW.Acoustic.GraphJoinSignedChartTransport
public import NLW.Acoustic.VanishCloseAssembleFaceSymbols
public import NLW.Acoustic.VanishCloseSignedSlices
public import NLW.Acoustic.VanishCloseSlotCovPhase
public import NLW.Scalar.AdjointPair

/-! # The transport identity at finite scale

(8.13), before the passage to the limit. For a test `G(θ, y, ζ)` with compact support away from `ζ =
0`, the displacement `U = H⁻¹ ŵ` and the velocity `Y = (D w)^`, the integrated derivative of `H⁻¹ Im
⟨Op(G) ŵ, Y⟩` is the sum of a pairing of `U` with `Y`, with the symbol `𝒯 G + (δ - 2 c) G`, and of a
pairing of `U` with itself, with the symbol `H_{|ζ|²/2} G`. The fields `𝒯` and `H_{|ζ|²/2}` are
those of coefficients close to the limiting ones. Here `H_F G` is the bracket `{F, G}`.

This module contains definitions only; it fixes the statement which connects the finite-scale calculation with
the passage to the limit measures.

* `assembleTimeSymbol`: the derivative of a test in time.
* `AssembleApprox`: smooth coefficients close to the limiting symbols.
* `assembleBalance`: the sum of the two pairings.
* `VanishCloseAssembleBalances`: the sum is small for the late members of a sequence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- The derivative of `t ↦ G(H, θ, H ξ, y)` for `H' = -δ H` and a phase with the rates `Ω`. -/
@[expose] def assembleTimeSymbol (δ : ℝ) (Ω : ℝ × ℝ) (G : PS × Space → ℝ) (x : PS × Space) : ℝ :=
  fderiv ℝ G x ((-δ * x.1.1, slotCovPhaseField Ω x.1.2.1, (-δ) • x.1.2.2), 0)

theorem AssembleTest.timeSymbol {G : PS × Space → ℝ} (hG : AssembleTest G) (δ : ℝ) (Ω : ℝ × ℝ) :
    AssembleTest (assembleTimeSymbol δ Ω G) := by
  refine hG.deriv (X := fun x ↦ ((-δ * x.1.1, slotCovPhaseField Ω x.1.2.1, (-δ) • x.1.2.2), 0)) ?_
  exact ((contDiff_const.mul contDiff_fst.fst).prodMk (((contDiff_slotCovPhaseField Ω).comp
    contDiff_fst.snd.fst).prodMk (contDiff_fst.snd.snd.const_smul (-δ)))).prodMk contDiff_const

/-- Smooth coefficients `P` of a drift and `g` of a metric perturbation which are within `x₀` of the limiting symbols
`B` and `b - 1` over the torus of phases, with eight position derivatives, and vanish for positions outside the
ball of radius `r`. -/
structure AssembleApprox {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (r : ℝ)
    (P : Fin 3 → WeylPhaseAmbient × Space → ℝ) (g : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ) (x₀ : ℝ) :
    Prop where
  drift_smooth : ∀ i, AssembleSmooth (P i)
  metric_smooth : ∀ i j, AssembleSmooth (g i j)
  drift_exterior : ∀ i p y, r ≤ ‖y‖ → P i (p, y) = 0
  metric_exterior : ∀ i j p y, r ≤ ‖y‖ → g i j (p, y) = 0
  drift_close : ∀ p ∈ weylPhaseTorus, ∀ i, ∀ m ≤ 8, ∀ y,
    ‖iteratedFDeriv ℝ m (fun y ↦ P i (p, y) - L.B (L.p₀, graphJoinChartPhase p, y) i) y‖ ≤ x₀
  metric_close : ∀ p ∈ weylPhaseTorus, ∀ i j, ∀ m ≤ 8, ∀ y,
    ‖iteratedFDeriv ℝ m (fun y ↦ g i j (p, y) - (L.b (L.p₀, graphJoinChartPhase p, y)
      (EuclideanSpace.single j 1) i - if i = j then 1 else 0)) y‖ ≤ x₀

/-- The finite-scale sum of (8.13) for the test `G` and the coefficients `P`, `g`: the pairing of
`U` and `Y` with the symbol `𝒯 G + (δ - 2 c) G`, where `𝒯 = ∂_t + H_{P·ζ}`, and `2 π` times the
pairing of `U` with itself with the symbol `H_{|ζ|²/2} G` of the metric `1 + g`. Here `H_F G` is the
bracket `{F, G}`. -/
@[expose] def assembleBalance (δ c : ℝ) (Ω : ℝ × ℝ) (P : Fin 3 → WeylPhaseAmbient × Space → ℝ)
    (g : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ) (G : PS × Space → ℝ) (H : ℝ → ℝ)
    (θ : ℝ → WeylPhaseAmbient) (U Y : ST → ℂ) : ℝ :=
  ∫ t, ((∫ x, assembleOp (fun x ↦ assembleTimeSymbol δ Ω G x + assembleDriftSymbol P G x + (δ - 2 * c) * G x)
      (H t) (θ t) (fun ξ ↦ U (t, ξ)) x * conj (Y (t, x))).im +
    2 * Real.pi * (∫ x, assembleOp (assembleMetricSymbol g G) (H t) (θ t) (fun ξ ↦ U (t, ξ)) x *
      conj (U (t, x))).re)

/-- The rescaled displacement `H⁻¹ ŵ`. -/
@[expose] def assembleDisplacement (H : ℝ → ℝ) (v : CT → ℂ) (z : ST) : ℂ :=
  ((H z.1)⁻¹ : ℝ) * scalarSpatialFourier v z

/-- (8.13), at finite scale, for a sequence with the scales `H n`, the phases `θ n`, the tests `v n`
and the drifts `D n`, the damping `δ` and the shift `c`: for every test `G` there is a constant such
that for all smooth coefficients within `x₀` of the limiting symbols, supported in the ball of
radius `r`, the sum `assembleBalance` is at most this constant times `x₀`, for all large `n`. The
constant depends on `G` and `r`, but not on the smooth coefficients. -/
@[expose] def VanishCloseAssembleBalances {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (r δ c : ℝ)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → WeylPhaseAmbient) (v : ℕ → CT → ℂ) (D : ℕ → Fin 3 → CT → ℝ) : Prop :=
  ∀ {G : PS × Space → ℝ}, AssembleTest G → ∃ C : ℝ, 0 ≤ C ∧ ∀ {x₀ : ℝ}, 0 < x₀ → x₀ ≤ 1 →
    ∀ {P : Fin 3 → WeylPhaseAmbient × Space → ℝ} {g : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ},
      AssembleApprox L r P g x₀ → ∀ᶠ n in atTop, |assembleBalance δ c L.Ω P g G (H n) (θ n)
        (assembleDisplacement (H n) (v n)) (scalarSpatialFourier (scalarTransport (D n) (v n)))| ≤ C * x₀

/-- The identity passes to subsequences. -/
theorem VanishCloseAssembleBalances.comp {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {r δ c : ℝ}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → WeylPhaseAmbient} {v : ℕ → CT → ℂ} {D : ℕ → Fin 3 → CT → ℝ}
    (h : VanishCloseAssembleBalances L r δ c H θ v D) {ϑ : ℕ → ℕ} (hϑ : Tendsto ϑ atTop atTop) :
    VanishCloseAssembleBalances L r δ c (H ∘ ϑ) (θ ∘ ϑ) (v ∘ ϑ) (D ∘ ϑ) := fun {_} hG ↦ by
  obtain ⟨C, hC, hb⟩ := h hG
  exact ⟨C, hC, fun {_} h₀ h₁ {_ _} hP ↦ hϑ.eventually (hb h₀ h₁ hP)⟩

end NLW
