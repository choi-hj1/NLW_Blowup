module

public import NLW.Radial.JoinedLinearBasicWave
public import NLW.Radial.WavePacketActualJoined
public import NLW.Radial.WavePacketActualRange

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operator of the additional test

Lemma 5.5, for Proposition 5.7. The operator `S₀` used in the basic estimate (`𝒬` in the lemma) is
constructed for every coefficient `P₁` with the properties `JoinedParams.IsWave`, which are assumed,
under the hypotheses of `exists_basicWaveOperator`. It is symmetric and bounded, its commutators
with the flows and, after one derivative `∂ₓ`, with smooth coefficients are bounded, and it vanishes
on functions which vanish over `1/4 ≤ κ ≤ 3 K / 4`. Its pairing with `∂_Ω ∂ₓ F + ¼ Δ_* F` replaces
the form of `∂ₓ P₁ / ε`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Line[" J "]" => Lp ℝ 2 (smallLineMeasure J)

variable {ι : Type*} [Fintype ι] {N : ℕ} {Λ σ D cW G η d κ P : ℝ} {q : JoinedParams}
  {X : WavePacketAtlas ι N Λ D cW G η d q.S q.waveInterval} {S₀ : Line[q.S] →L[ℝ] Line[q.S]}

/-- The derivatives of order at most twenty bound those which are used in the charts. -/
theorem JoinedParams.BasicTame.wordBound {c : Smooth} {b : ℝ} (h : q.BasicTame c b) :
    WavePacketWordBound q.S 10 b c := fun a _ ha z hz =>
  h.2 (a.2.map Sum.inr) a.1 (by
    rw [List.length_map, add_comm]
    exact ha.trans (by norm_num)) z hz

/-- The operator of the wave test has the properties which are used in the basic estimate. -/
theorem IsWavePacketOperator.basicWaveOperator (h : IsWavePacketOperator X σ P κ S₀) (hP : 0 ≤ P)
    {A s : ℝ} (hA : ∀ {p : UnitSphere} {R δ : ℝ} {K : Set Space} {e : Smooth}, 1 ≤ R → 0 ≤ δ →
      IsCompact K → (∀ y ∈ K, 2 * ‖wavePacketAngular y‖ ≤ R) → WavePacketWordBound R 10 δ e →
      ∀ θ : OuterTorus, ∃ g, IsWavePacketExtension p R (A * δ) K
        (fun z => smallLineFun e (wavePacketLinePoint θ z)) g) (hA₀ : 0 ≤ A) (hd : 1 ≤ d)
    (hdS : 12 * d ≤ q.S) (hs₁ : P * (2 + |q.Ω.1| + |q.Ω.2|) ≤ s) (hs₂ : P * A ≤ s) :
    q.BasicWaveOperator s S₀ where
  test :=
    { norm_le := h.norm_le.trans (le_trans (le_mul_of_one_le_right hP
        (by linarith only [abs_nonneg q.Ω.1, abs_nonneg q.Ω.2])) hs₁)
      symm := h.symm
      lip := fun i => (h.lip_outer hP q.Ω i).mono (le_trans (mul_le_mul_of_nonneg_left
        (by linarith only [abs_nonneg q.Ω.1]) hP) hs₁)
      lip_aux := fun j => (h.lip_unit hP j).mono (le_trans (mul_le_mul_of_nonneg_left
        (by linarith only [abs_nonneg q.Ω.1, abs_nonneg q.Ω.2]) hP) hs₁) }
  gain _ _ _ hc hcb _ _ hu := (h.gain_outer hA hA₀ hd hdS q.Ω hc hcb.nonneg hcb.wordBound hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs₂ hcb.nonneg) (norm_nonneg _))
  off g hg hz := by
    refine h.off _ ?_
    filter_upwards [JoinedParams.lineVec_ae (q := q) (i := none) hg] with z h₁ h₂
    have h₃ : (z.1 : ℝ) ∈ Icc (-(3 / 4) / q.ε) ((3 / 4 * q.K - 1) / q.ε) :=
      ⟨h₂.1.le, h₂.2.le⟩
    rw [h₁, smallLineFun_apply, hz (z.1, joinedLinearTorusRep z.2.1, (z.2.2 : Space)) h₃, mul_zero]

/-- Lemma 5.5, for the joined operator in the form of the basic estimate. The numbers `s` and `R₁`
are chosen after `N`, the order `m`, `cW` and the class `w`, so the statement allows them to depend
on these four; they are chosen before `q` and `P₁`. Assume that `JoinedLinearOrderRange q` holds,
that `q.ε ≤ 1 / 73728`, and `q.IsWave m cW w P₁`: the velocity is that of the angular construction,
`P₁` is periodic, `JoinedLargeCoefficient` bounds it through order `m + 1`, and for some wave atlas
`X` the supremum of `|∂ₓ P₁ - ε X.wave|` is at most `w.rest * ε ^ (3/2)`. Of (5.7) only these
properties are used. Then there is an operator `S₀` with the bounds `q.BasicWaveOperator s`, which
are those of the lemma for the commutators, such that for every smooth periodic `F`, with `u = ∂ₓ F`
and `l = ∂_Ω ∂ₓ F + ¼ Δ_* F` over the interval `1/4 < κ < 3 K / 4`, `|ε (l, S₀ u) + ∫ (∂ₓ P₁) u²| ≤
ε (5 cW / √N + R₁ √ε) ‖u‖²`. -/
theorem exists_basicWaveOperator (hN : 1 ≤ N) (m : ℕ) {cW : ℝ} (hcW : 0 ≤ cW)
    (w : JoinedWaveClass N) : ∃ s ≥ (0 : ℝ), ∃ R₁ ≥ (0 : ℝ), ∀ (q : JoinedParams) {P₁ : Smooth},
      JoinedLinearOrderRange q → q.ε ≤ 1 / 73728 → q.IsWave m cW w P₁ →
      ∃ S₀ : Line[q.S] →L[ℝ] Line[q.S], q.BasicWaveOperator s S₀ ∧
        ∀ {F : Smooth}, F ∈ smallPeriodic → ∀ u l : Line[q.S],
          (∀ᵐ z ∂smallLineMeasure q.S, z.1 ∈ q.waveInterval →
            u z = smallLineFun (joinedSmoothRadial F) z) →
          (∀ᵐ z ∂smallLineMeasure q.S, z.1 ∈ q.waveInterval →
            l z = smallLineFun (wavePacketOuterLoad q.Ω q.S F) z) →
          |q.ε * ⟪l, S₀ u⟫_ℝ +
              ∫ z, smallLineFun (joinedSmoothRadial P₁) z * u z ^ 2 ∂smallLineMeasure q.S| ≤
            q.ε * (5 * cW / Real.sqrt N + R₁ * q.ε ^ (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
  obtain ⟨A, hA₁, hext⟩ := exists_wavePacketExtension
  obtain ⟨P, hP, R₁, hR₁, hop⟩ := exists_joinedWaveOperator hN m hcW w
  let Ω : ℝ × ℝ := (2 * Real.pi)⁻¹ • angularTime N
  have hA₀ : 0 ≤ A := zero_le_one.trans hA₁
  have h₁ : 0 ≤ P * (2 + |Ω.1| + |Ω.2|) := by positivity
  have h₂ : 0 ≤ P * A := by positivity
  refine ⟨P * (2 + |Ω.1| + |Ω.2|) + P * A, by positivity, R₁, hR₁, fun q P₁ hq hε hw => ?_⟩
  have hd := q.one_le_chartRadius
  have hdS := hq.chart_le_S hε
  obtain ⟨n, X, κ, S₀, hS, hform⟩ := hop q hw hd hdS (hq.chart_metric_le hε)
  refine ⟨S₀, hS.basicWaveOperator hP (fun hR hδ hK hKR he θ =>
    hext (Θ := joinedLinearTorusRep θ) hR hδ hK hKR he fun _ => rfl) hA₀ hd hdS ?_
    (le_add_of_nonneg_left h₁), hform⟩
  rw [hw.velocity]
  exact le_add_of_nonneg_right h₂

end NLW
