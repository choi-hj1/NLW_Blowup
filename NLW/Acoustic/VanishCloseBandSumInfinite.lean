module

public import NLW.Acoustic.VanishCloseBandSumField
public import NLW.Acoustic.VanishCloseBandSumGapForms
public import NLW.Acoustic.VanishCloseHighFaceAssemble
public import NLW.Oscillator.MaximalWidth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The finite-scale statements on `k = ∞` for the oscillator

Proposition 8.6 on the face `k = ∞`: the five finite-scale statements `VanishCloseInfiniteBalances`
for the failure sequence, with the strip factor `τ = 2 π a`. The transport on the bands is the one
of `VanishCloseBandSumField`, and the other statements are those of `VanishCloseHighFaceAssemble`.
For the oscillator of every sufficiently large odd power the potential is analytic in the strip and
has the forms on its gaps. The hypotheses which remain are on the coefficients of the members and
their description by the symbols of the graph, the comparison metric, the support of the limit
measures, and that the rapid potential of the members is this potential.

* `VanishCloseBandSumCoefficients.infiniteBalances`.
* `exists_infiniteBalances_oscillator`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Proposition 8.6 on the face `k = ∞`: the five finite-scale statements for `τ = 2 π a`, the
damping `δ` and the shift `cStar`. The potential `V` is analytic in the strip of half-width `a`,
real on the real axis and of period `π`, and its real part has the forms on the gaps with the same
`a`. The other hypotheses are those on the coefficients and symbols, the comparison metric, the sign
measures and the rapid potential of the members. -/
theorem GraphJoinFailureSequence.VanishCloseBandSumCoefficients.infiniteBalances
    {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
    {L : GraphJoinPlateauLimitSymbols (outer + 1)} {K : Set Space} {D κ K₀ : ℝ}
    (hS : S.VanishCloseBandSumCoefficients K D κ K₀) (hL : S.VanishCloseHighSymbols L) {κc : ℝ}
    (hκc : 0 < κc) (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) {V : ℂ → ℂ} {a : ℝ}
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
    (hA : VanishCloseBandSumForms (fun θ ↦ (V θ).re) n w A₀ a c J₀ c' C') (θ₀ : ℕ → ℝ)
    (hθ : ∀ m t, S.rapidPotential (S.σ m) t = (V (S.bandSumAngle θ₀ m t)).re) :
    S.VanishCloseInfiniteBalances L (2 * Real.pi * a) δ S.cStar :=
  hS.infiniteBalances_of_band hL hκc hB hell hball hA.strip_pos hV hper hreal θ₀ hθ fun _ hf ↦
    hS.infiniteApprox_band hL hκc hB hell hball hA hθ hf

/-- Proposition 8.6 on the face `k = ∞`: for every sufficiently large odd power the five
finite-scale statements hold for every failure sequence whose potential is `p P^(p - 1)` of the
rapid angle, where `P` is the oscillator of period `2 π`. The strip factor is `2 π a` with the
half-width `a` of the maximal strip of the potential. The remaining hypotheses are the uniform
bounds on the coefficients, their description by the symbols of the graph, the smoothness and
ellipticity of the comparison metric, and the support of the sign measures in the ball of the tests.
-/
theorem exists_infiniteBalances_oscillator :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧ ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
      let a := stripWidth (pulseExponent p) / √(((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      0 < a ∧ ∀ {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
        {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
        {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
        {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
        {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
        {L : GraphJoinPlateauLimitSymbols (outer + 1)} {K : Set Space} {D κ K₀ κc : ℝ} (θ₀ : ℕ → ℝ),
        S.VanishCloseBandSumCoefficients K D κ K₀ → S.VanishCloseHighSymbols L →
        0 < κc → ContDiff ℝ ∞ Bcomp →
        (∀ q ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
        (∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) →
        (∀ m t, S.rapidPotential (S.σ m) t = (p : ℝ) * P (S.bandSumAngle θ₀ m t) ^ (p - 1)) →
        S.VanishCloseInfiniteBalances L (2 * Real.pi * a) δ S.cStar := by
  obtain ⟨p₁, hp₁, hforms⟩ := exists_vanishCloseBandSumForms
  obtain ⟨p₂, hstrip⟩ := exists_oscillator_potential_maximal_strip
  refine ⟨max p₁ p₂, hp₁.trans (le_max_left _ _), ?_⟩
  intro p P v hp hp₀ hP hv hP₀ hv₀ hleast a
  have hη : 0 < √(((p : ℝ) + 1) / 2 * P 0 ^ (p - 1)) := Real.sqrt_pos_of_pos (by positivity)
  obtain ⟨ha, n, w, A₀, c, J₀, c', C', hA⟩ := hforms hp ((le_max_left _ _).trans hp₀) hP hv hP₀ hv₀ hleast
  obtain ⟨-, -, -, V, hV, hVr, hper, -⟩ := hstrip ((le_max_right _ _).trans hp₀) hp hη
    (Real.sq_sqrt (by positivity)) hP hv hP₀ hv₀ hleast
  refine ⟨ha, ?_⟩
  intro δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g S L K D κ K₀ κc θ₀ hS hL hκc hB hell hball hθ
  have hre (θ : ℝ) : (V θ).re = (p : ℝ) * P θ ^ (p - 1) := by
    rw [hVr, Complex.ofReal_re]
  have hA' : VanishCloseBandSumForms (fun θ ↦ (V θ).re) n w A₀ a c J₀ c' C' := by
    have he : (fun θ : ℝ ↦ (V θ).re) = fun θ ↦ (p : ℝ) * P θ ^ (p - 1) := funext hre
    rw [he]
    exact hA
  exact hS.infiniteBalances hL hκc hB hell hball hV hper (fun θ ↦ by rw [hVr, Complex.ofReal_im]) hA' θ₀
    fun m t ↦ (hθ m t).trans (hre _).symm

end NLW
