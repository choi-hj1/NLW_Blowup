module

public import NLW.Acoustic.FinalPhasePrimitiveMain
public import NLW.Acoustic.SeedSourceActualMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # (2.11) in the form of the final composition

Theorem 2, (2.11). The third property in `FinalAssemblyPhaseFacts`, the existence of a function with
`RayPhasePrimitive` and a number `η < η_*`, for the parameters of the joined problem which belong to
an index of the history, and for graphs which are close to the references of Section 6.3. The
closeness is a hypothesis.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "Seed" => Angles × ℝ × Space

/-- The properties `RayPhasePrimitive` hold with larger constants, for `ε ≥ 0`. -/
theorem RayPhasePrimitive.mono {J K ε η η' C C' C₁ C₁' L₁ L₂ : ℝ} {rate : Angles} {G Zs : Seed → ℝ}
    (h : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate G Zs) (hε : 0 ≤ ε) (hη : η ≤ η') (hC : C ≤ C') (hC₁ : C₁ ≤ C₁') :
    RayPhasePrimitive J K ε η' C' C₁' L₁ L₂ rate G Zs where
  regular := h.regular
  periodic_fst := h.periodic_fst
  periodic_snd := h.periodic_snd
  vanish := h.vanish
  defect θ κ hκ n := (h.defect θ κ hκ n).trans (mul_le_mul_of_nonneg_right hC₁ hε)
  expansion θ κ hκ n := (sub_le_sub_left hη _).trans (h.expansion θ κ hκ n)
  size θ κ hκ n := (h.size θ κ hκ n).trans (mul_le_mul_of_nonneg_right hC hε)
  gradient θ κ hκ n := (h.gradient θ κ hκ n).trans hC₁

namespace SeedTaperHistory

/-- **(2.11) in the form of `FinalAssemblyPhaseFacts`.** There is a numerical `A ≥ 1` such that the
following holds for `N ≥ 56033280` and `Λ ≥ 23`. The order of the constants is: `0 < η_* ≤ 1`; the
order `j ≥ 6` and the constants `Q, D ≥ 0` of the matched outgoing solutions; then there is `Rmin ≥
1`; `R₀ ≥ Rmin`; the constants `Cs ≥ 0`, `Rs ≥ 1`, `Γ₀ > 0` of the slow solution, the bounds `BB`
and `c > 0` of the traces and the right end `hi`; and a number `Cz` which is at least
`finalPhaseConst Λ A a + 1` for `a = finalPhaseSlope N Λ BB c hi Cs`. None of them depends on a
history. Let the history, its traces, the layer and the families of chart data be as in
`exists_finalPhasePrimitive`. For all small `ε`, depending on them, for parameters `q` of the joined
problem which belong to `u` and for `C ≥ 16 · 491520⁹`, let `graph` be a function which satisfies
the hypotheses of `exists_finalPhasePrimitive` with `η_* / 2` in place of `η_*`: it is twice
differentiable, it is close to the tapered inward potential for `1 + ε^(1/8) ≤ κ ≤ K`, and close to
a reference with `FinalPhaseRegionAt` at every point below. Then there are `η < η_*` and a function
with `RayPhasePrimitive` for `graph` in the units of the angles of the period `2 π`, with the
constants `C` and `Cz - 1`. -/
theorem exists_finalPhasePrimitive_facts : ∃ A ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}, 56033280 ≤ N → 23 ≤ Λ →
    ∀ {ηs : ℝ}, 0 < ηs → ηs ≤ 1 → ∀ {j : ℕ} {Q D : ℝ}, 6 ≤ j → 0 ≤ Q → 0 ≤ D →
      ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ {Cs Rs Γ₀ : ℝ}, 0 ≤ Cs → 1 ≤ Rs → 0 < Γ₀ →
        ∀ {BB : ℕ → ℝ} {c hi Cz : ℝ}, 0 < c → finalPhaseConst Λ A (finalPhaseSlope N Λ BB c hi Cs) + 1 ≤ Cz →
        ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 60 ≤ d →
          0 < seedTaperEll N Λ aStar → ∀ {T : SeedTaperTraces H.family.atlas} {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
            {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀)
            {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
            (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w), T.SeedInnerBounds BB c →
            ∀ {P : Type*} {I : P → OuterChartInput} (g : P → H.OuterChartPackets) {μ : P → ℝ × ℝ → ℝ},
              OuterChartInputBounds (fun i ↦ (g i).1.eps) I → (∀ i, ContDiff ℝ ∞ (μ i)) →
              (∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) → ∃ δ₀ > (0 : ℝ), ∀ (u : H.Index)
                (hu : H.family.atlas.eps u ≤ ε₀), u.eps < δ₀ → ∀ q : JoinedParams, H.SeedSourceMatch u q →
                ∀ C ≥ 16 * outerPhaseExpandConst ^ 3, ∀ graph : Phys → ℝ,
                (∀ (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                  ContDiffAt ℝ 2 graph (κ, (θ, (n : Space)))) →
                (∀ (θ : Angles), ∀ κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                  OuterPhaseExpandClose u.radius u.eps graph (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) →
                (∀ (θ : Angles), ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
                  ∃ ref : Phys → ℝ,
                    OuterPhaseExpandClose u.radius u.eps graph ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
                      H.FinalPhaseRegionAt hs hw BB I g μ j Q D R₀ Cs Rs Γ₀ (finalPhaseError (ηs / 2) / 4) u hu
                        ref θ κ n) →
                ∃ η < ηs, ∃ Zs : Seed → ℝ,
                  RayPhasePrimitive (nullSphereRadius (q.α * q.L)) q.K q.ε η C (Cz - 1) (2 * Real.pi) (2 * Real.pi)
                    (q.ε⁻¹ • angularTime N)
                      (rayPhaseScaleAngles (2 * Real.pi)⁻¹ fun x : Seed ↦ graph (x.2.1, x.1, x.2.2)) Zs := by
  obtain ⟨A, hA, hmain⟩ := exists_finalPhasePrimitive
  refine ⟨A, hA, ?_⟩
  intro N Λ hN hΛ hN' hΛ' ηs hk hk₁ j Q D hj hQ hD
  obtain ⟨Rmin, hRmin, hmain⟩ := hmain hN' hΛ' (hN := hN) (hΛ := hΛ) (ηs / 2) (half_pos hk)
    (by linarith only [hk₁]) hj hQ hD
  refine ⟨Rmin, hRmin, ?_⟩
  intro R₀ hR₀ Cs Rs Γ₀ hCs hRs hΓ₀ BB c hi Cz hc hCz aStar d r H hd hℓ T M ε₀ hM hhi hε₀ hs w hw hT P I g μ hI hμ hμb
  obtain ⟨δ₀, hδ₀, hmain⟩ := hmain R₀ hR₀ hCs hRs hΓ₀ hc H hd hℓ hs hw hT g hI hμ hμb
  refine ⟨δ₀, hδ₀, ?_⟩
  intro u hu hue q hm C hC graph h₁ h₂ h₃
  have h := (hmain u hu hue graph h₁ h₂ h₃).mono u.eps_pos.le le_rfl hC
    (show finalPhaseConst Λ A (finalPhaseSlope N Λ BB c hi Cs) ≤ Cz - 1 by linarith only [hCz])
  refine ⟨ηs / 2, half_lt_self hk,
    outerPhaseJoin u.eps (H.outerPhaseInwardPrimitive u) (H.outerPhaseOutgoingPrimitive u), ?_⟩
  rw [hm.radius, hm.cut, hm.eps, ← seedTaperRates_eq_angularTime]
  exact h

end SeedTaperHistory

end NLW
