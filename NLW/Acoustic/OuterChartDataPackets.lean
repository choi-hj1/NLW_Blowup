module

public import NLW.Acoustic.OuterChartDataEnvelope
public import NLW.Angular.InwardSelectedHeatTrace

/-! # Packets with uniform derivative bounds of the envelopes

Section 3.3, Lemma 3.7: all fixed derivatives of the envelopes and of `Λ² N F` are bounded
independently of `ε`, `Λ` and `N`. The packet data contain only smoothness and the range of the
envelopes, so these bounds are stated as a separate structure. The construction of the packets
provides it. The envelopes of all charts of all packet families with common bounds form one family
with the uniform bounds used for the outgoing data.
-/

public section

namespace NLW

open Set
open scoped ContDiff

/-- The derivative bounds of Lemma 3.7 for given packet data. The bounds `C m` are for the envelopes
in the chart coordinates. The bounds `B m` are for `Λ² N F` in the coordinates of the ambient space
of the unit sphere, where `d / J` is the distance of the packets. -/
structure InwardPacketData.OuterChartBounds {N Λ : ℕ} {aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (B C : ℕ → ℝ) : Prop where
  envelope : ∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m
  correction : ∀ m x, ‖iteratedFDeriv ℝ m (fun z : Space ↦
    ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B m * ((d / J)⁻¹) ^ m

/-- The construction of Lemma 3.7 provides packets with these derivative bounds. The constant
`aStar`, the bounds `B` and `C` and the threshold for `Λ` are chosen before `N`, `Λ`, the radius `J`
and the packet scales `D` and `d`. -/
theorem exists_outerChartPacketBounds : ∃ (aStar : ℝ) (B C : ℕ → ℝ) (Λ₀ : ℕ), 0 < aStar ∧
    aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧ (∀ m, 0 ≤ B m ∧ 0 ≤ C m) ∧ ∀ {N Λ : ℕ}, 1 ≤ N → Λ₀ ≤ Λ →
      ∀ {J D d : ℝ}, 1 ≤ d → d ≤ D → 120 * D ≤ J →
        ∃ P : InwardPacketData N Λ aStar J D d, P.OuterChartBounds B C := by
  obtain ⟨aStar, B, C, Λ₀, h₁, h₂, h₃, h₄, h⟩ := exists_inward_packets_with_uniform_leading_margin
  refine ⟨aStar, B, C, Λ₀, h₁, h₂, h₃, h₄, fun hN hΛ _ _ _ hd hdD hDJ ↦ ?_⟩
  obtain ⟨P, henv, hcor, -⟩ := h hN hΛ hd hdD hDJ
  exact ⟨P, henv, hcor⟩

/-- The envelopes of all charts of a family of packets with common derivative bounds
satisfy the uniform bounds of the outgoing data. The number of charts may be
different for each member and does not enter the bounds. -/
theorem outerChartEnvelopes_of_packets {ι : Type*} {N Λ : ℕ} {aStar : ℝ} {J D d : ι → ℝ}
    (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) (d i)) {B C : ℕ → ℝ}
    (h : ∀ i, (P i).OuterChartBounds B C) :
    OuterChartEnvelopes fun k : Σ i, Fin (P i).count ↦ (P k.1).envelope k.2 where
  smooth k := (P k.1).envelope_smooth k.2
  range k := (P k.1).envelope_range k.2
  jets m := ⟨C m, fun k y ↦ (h k.1).envelope k.2 m y⟩

end NLW
