module

public import NLW.Acoustic.FinalPhasePrimitiveRegion
public import NLW.Acoustic.FinalPhasePrimitiveInward
public import NLW.Acoustic.OuterPhasePrimitiveSeedMain
import NLW.Acoustic.FinalPhasePrimitiveChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # (2.11) for a function close to the references of Section 6.3

Theorem 2, (2.11) (Section 6.4). A function which in every region is close to its reference has the
property `RayPhasePrimitive`. The constants are chosen before the history. The closeness and the
properties of the references are hypotheses.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- The error which is allowed in the descriptions of the phase for a given number `η_*`. -/
@[expose] def finalPhaseError (ηs : ℝ) : ℝ := ηs / (1000 * outerPhaseExpandConst ^ 2)

/-- The constant `a` of the first derivatives in `κ`: `BB` and `c` bound the traces at `κ = 1`, `hi` is the
right end of the logarithmic interval and `Cs` the constant of the slow solution. -/
@[expose] def finalPhaseSlope (N Λ : ℕ) (BB : ℕ → ℝ) (c hi Cs : ℝ) : ℝ :=
  8 * outerPhaseExpandConst + 12 * outerPhaseLayerConst BB c hi * outerPhaseLayerMapConst N Λ ^ 2 + 3 * Cs + 48

/-- The constant of (2.11) in terms of the numerical factor `A` of the joining and of the slope `a`.
-/
@[expose] def finalPhaseConst (Λ : ℕ) (A a : ℝ) : ℝ :=
  A * (32 * outerPhaseExpandConst ^ 4 * (Λ : ℝ) ^ 2 + 32 * outerPhaseExpandConst + 9 * a + 24)

namespace SeedTaperHistory

/-- **(2.11) for a function close to the references of Section 6.3.** There is a numerical `A ≥ 1`
such that the following holds for `N ≥ 56033280`, `Λ ≥ 23` and `0 < η_* ≤ 1 / 2`; put `τ =
finalPhaseError η_*`. Fix the order `j ≥ 6` and the constants `Q, D ≥ 0` of the matched outgoing
solutions; then there is `Rmin ≥ 1`. Fix `R₀ ≥ Rmin`, the constants `Cs ≥ 0`, `Rs ≥ 1` and `Γ₀ > 0`
of the slow solution, the bounds `BB` and `c > 0` of the traces at `κ = 1` and the right end `hi`.
None of these depends on a history. For every history with `d ≥ 60`, `ℓ > 0` and traces with these
bounds, with the smallness `hs` and `w` in the algebra, every family `I` of outgoing data with
`OuterChartInputBounds` on charts about its packets, every family `μ` of smooth functions with
uniformly bounded derivatives, and all small `ε` depending on them, let `U` be a function of the
height, of angles of the period one and of the position. Hypotheses: `U` is twice differentiable at
the unit directions for `-1/4 ≤ κ ≤ K`; for `1 + ε^(1/8) ≤ κ ≤ K` it is close to the tapered inward
potential; and at every point with `-1/4 ≤ κ < 1 + ε^(1/8)` it is close to a reference with
`FinalPhaseRegionAt` for `ρ = τ / 4`. Then `U`, with angles of the period `2 π`, satisfies
`RayPhasePrimitive` with the function joined from the primitives of the history, with `η_*`, the
numerical constant `16 c'³`, `c' = 491520³`, and `finalPhaseConst Λ A a` for `a = finalPhaseSlope N
Λ BB c hi Cs`. -/
theorem exists_finalPhasePrimitive : ∃ A ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}, 56033280 ≤ N → 23 ≤ Λ →
    ∀ ηs > (0 : ℝ), ηs ≤ 1 / 2 → ∀ {j : ℕ} {Q D : ℝ}, 6 ≤ j → 0 ≤ Q → 0 ≤ D →
      ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ {Cs Rs Γ₀ : ℝ}, 0 ≤ Cs → 1 ≤ Rs → 0 < Γ₀ →
        ∀ {BB : ℕ → ℝ} {c hi : ℝ}, 0 < c → ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 60 ≤ d →
          0 < seedTaperEll N Λ aStar → ∀ {T : SeedTaperTraces H.family.atlas} {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
            {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀)
            {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
            (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w), T.SeedInnerBounds BB c →
            ∀ {P : Type*} {I : P → OuterChartInput} (g : P → H.OuterChartPackets) {μ : P → ℝ × ℝ → ℝ},
              OuterChartInputBounds (fun i ↦ (g i).1.eps) I → (∀ i, ContDiff ℝ ∞ (μ i)) →
              (∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) → ∃ δ₀ > (0 : ℝ), ∀ (u : H.Index)
                (hu : H.family.atlas.eps u ≤ ε₀), u.eps < δ₀ → ∀ U : Phys → ℝ,
                (∀ (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                  ContDiffAt ℝ 2 U (κ, (θ, (n : Space)))) →
                (∀ (θ : Angles), ∀ κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                  OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) →
                (∀ (θ : Angles), ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
                  ∃ ref : Phys → ℝ,
                    OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
                      H.FinalPhaseRegionAt hs hw BB I g μ j Q D R₀ Cs Rs Γ₀ (finalPhaseError ηs / 4) u hu ref θ κ n) →
                RayPhasePrimitive u.radius (radialCut u.eps) u.eps ηs (16 * outerPhaseExpandConst ^ 3)
                  (finalPhaseConst Λ A (finalPhaseSlope N Λ BB c hi Cs)) (2 * Real.pi) (2 * Real.pi)
                    (u.eps⁻¹ • seedTaperRates N) (outerPhaseExpandSeed U)
                      (outerPhaseJoin u.eps (H.outerPhaseInwardPrimitive u) (H.outerPhaseOutgoingPrimitive u)) := by
  obtain ⟨A, hA, hmain⟩ := exists_rayPhasePrimitive_of_histories
  refine ⟨A, hA, ?_⟩
  intro N Λ hN hΛ hN' hΛ' ηs hηs hηs' j Q D hj hQ hD
  have hN₂ : 2457600 ≤ N := (by norm_num : 2457600 ≤ 56033280).trans hN'
  have hc' : 1 ≤ outerPhaseExpandConst := one_le_outerPhaseExpandConst
  set τ := finalPhaseError ηs with hτdef
  have hτ : 0 < τ := by
    rw [hτdef, finalPhaseError]
    positivity
  have hτ₁ : τ ≤ 1 := by
    rw [hτdef, finalPhaseError, div_le_one (by positivity)]
    have h₁ : 1 ≤ outerPhaseExpandConst ^ 2 := one_le_pow₀ hc'
    linarith only [h₁, hηs']
  obtain ⟨Rmin, hRmin, hchart⟩ := exists_outerPhaseOutgoingCloseAt_chart hN₂ (hN := hN) (hΛ := hΛ) hj hQ hD hτ
  refine ⟨Rmin, hRmin, ?_⟩
  intro R₀ hR₀ Cs Rs Γ₀ hCs hRs hΓ₀ BB c hi hc aStar d r H hd hℓ T M ε₀ hM hhi hε₀ hs w hw hT P I g μ hI hμ hμb
  obtain ⟨δ₁, hδ₁, h₁⟩ := hmain H hN' hΛ' hℓ ηs hηs hηs'
  obtain ⟨δ₂, hδ₂, h₂⟩ := H.exists_outerPhaseCloseAt_transition hs hw hN' hℓ hc hT hτ hτ₁
  obtain ⟨δ₃, hδ₃, h₃⟩ := H.exists_outerPhaseOutgoingCloseAt_slow hN₂ hd hCs hRs hΓ₀ hτ
  obtain ⟨δ₄, hδ₄, h₄⟩ := hchart H g hI hμ hμb
  refine ⟨min (min δ₁ δ₂) (min (min δ₃ δ₄) (τ / 48)), by positivity, ?_⟩
  intro u hu hue U hU hupper hlower
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hu₁ := hue.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ := (hue.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hu₃ := hue.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu₄ := hue.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₅ : 48 * u.eps ≤ τ := by
    have h := (hue.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    linarith only [h]
  have hL : 0 ≤ outerPhaseLayerConst BB c hi * outerPhaseLayerMapConst N Λ ^ 2 :=
    mul_nonneg (outerPhaseLayerConst_nonneg BB c hi) (sq_nonneg _)
  have ha₁ : 48 ≤ finalPhaseSlope N Λ BB c hi Cs := by
    unfold finalPhaseSlope
    linarith only [hL, hc', hCs]
  have ha₂ : 8 * outerPhaseExpandConst + 12 * outerPhaseLayerConst BB c hi * outerPhaseLayerMapConst N Λ ^ 2 + 22 ≤
      finalPhaseSlope N Λ BB c hi Cs := by
    unfold finalPhaseSlope
    linarith only [hCs]
  have ha₃ : 3 * Cs + 1 ≤ finalPhaseSlope N Λ BB c hi Cs := by
    unfold finalPhaseSlope
    linarith only [hL, hc']
  have hK : 1 ≤ radialCut u.eps := by
    unfold radialCut
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hp₀ : 0 < u.eps ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
  have hsq : 0 < u.eps ^ 2 := pow_pos hε 2
  have hsq₁ : u.eps ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  refine h₁ u hu₁ (outerPhaseExpandSeed U) _ (by linarith only [ha₁]) (fun θ κ hκ n ↦ ?_) (fun θ κ hκ n ↦ ?_)
  · have hκ₀ : 0 ≤ κ := by linarith only [hκ.1, hsq₁]
    have hUp := hU ((2 * Real.pi)⁻¹ • θ) κ ⟨by linarith only [hκ₀], hκ.2⟩ n
    rcases le_or_gt (1 + u.eps ^ (1 / 8 : ℝ)) κ with hκ₁ | hκ₁
    · exact (H.outerPhaseInwardCloseAt_of_tapered hu₅ (by linarith only [hκ₁, hp₀]) hκ.2 hUp
        (hupper _ κ ⟨hκ₁, hκ.2⟩ n)).mono ha₁
    · obtain ⟨ref, hclose, ⟨hκ₂, rfl⟩ | ⟨rfl, hl, hr⟩ | ⟨hκ₂, -⟩ | ⟨hκ₂, -⟩⟩ :=
        hlower θ κ ⟨by linarith only [hκ₀], hκ₁⟩ n
      · exact (H.outerPhaseInwardCloseAt_of_tapered hu₅ (one_pos.trans hκ₂) hκ.2 hUp hclose).mono ha₁
      · exact ((h₂ u hu hu₂ U θ κ n hl hr hUp hclose).1 hκ.1).mono ha₂
      · exact absurd hκ.1 (not_le.mpr hκ₂)
      · exact absurd hκ.1 (not_le.mpr hκ₂)
  · have hUp := hU ((2 * Real.pi)⁻¹ • θ) κ ⟨hκ.1, hκ.2.trans hK⟩ n
    have hκ' : κ ∈ Icc (-(1 / 2) : ℝ) 1 := ⟨by linarith only [hκ.1], hκ.2⟩
    obtain ⟨ref, hclose, ⟨hκ₂, -⟩ | ⟨rfl, hl, hr⟩ | ⟨-, hn, hslow⟩ | ⟨hκ₂, hch⟩⟩ :=
      hlower θ κ ⟨hκ.1, by linarith only [hκ.2, hp₀]⟩ n
    · exact absurd hκ.2 (not_le.mpr hκ₂)
    · exact ((h₂ u hu hu₂ U θ κ n hl hr hUp hclose).2 hκ.2).mono ha₂
    · exact (h₃ u hu₃ le_rfl hκ' hn hUp hclose hslow).mono ha₃
    · exact (h₄ R₀ hR₀ u hu₄ ⟨hκ'.1, by linarith only [hκ₂, hsq]⟩ hUp hclose hch).mono
        (by linarith only [ha₁])

end SeedTaperHistory

end NLW
