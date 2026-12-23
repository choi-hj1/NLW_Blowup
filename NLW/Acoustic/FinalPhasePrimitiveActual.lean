module

public import NLW.Acoustic.FinalPhaseBoundsRegion
public import NLW.Acoustic.FinalPhasePrimitiveFacts
import NLW.Acoustic.SeedTaperTraces
import NLW.Radial.CutScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # (2.11) for the exact phase with the references of the final composition

Theorem 2, (2.11) (Section 6.4). For a graph which is close to the actual references of the outgoing
interval and of the transition, and above a height `low₁` to the tapered inward potential, the third
property in `FinalAssemblyPhaseFacts` holds. The references and the closeness are hypotheses.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "Seed" => Angles × ℝ × Space

/-- For small `ε` the heights with `(κ - 1) / ε² ≤ M₁ log (1/ε) + Cg` are below `1 + ε^(1/8)`, and
`1 + ε^(1/8) ≤ K`. -/
private theorem exists_heights (M₁ Cg : ℝ) : ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
    1 + ε ^ (1 / 8 : ℝ) ≤ radialCut ε ∧ ∀ κ : ℝ, (ε ^ 2)⁻¹ * (κ - 1) ≤ M₁ * Real.log ε⁻¹ + Cg →
      κ < 1 + ε ^ (1 / 8 : ℝ) := by
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 ≤ radialCut ε := tendsto_radialCut_atTop.eventually (eventually_ge_atTop 2)
  obtain ⟨ε₀, hε₀, hε₀₁, h₂⟩ := exists_seedTaper_eps_mul_log_le M₁ Cg
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₁
  have hδ₀ : (0 : ℝ) < δ := hδ
  refine ⟨min δ ε₀, lt_min hδ₀ hε₀, fun ε hε hεδ ↦ ?_⟩
  have h₃ : 2 ≤ radialCut ε := h ⟨hε, hεδ.trans_le (min_le_left _ _)⟩
  have h₄ := h₂ ε hε (hεδ.trans_le (min_le_right _ _)).le
  have hε₁ : ε < 1 := (hεδ.trans_le (min_le_right _ _)).trans hε₀₁
  have h₅ : ε ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁.le (by norm_num)
  refine ⟨by linarith only [h₃, h₅], fun κ hκ ↦ ?_⟩
  have hsq : 0 < ε ^ 2 := pow_pos hε 2
  have h₆ := mul_le_mul_of_nonneg_left hκ hsq.le
  rw [mul_inv_cancel_left₀ hsq.ne'] at h₆
  have h₇ : ε ^ 2 * (M₁ * Real.log ε⁻¹ + Cg) < ε := by
    calc _ = ε * (ε * (M₁ * Real.log ε⁻¹ + Cg)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left (by linarith only [h₄]) hε
      _ = ε := mul_one ε
  have h₈ : ε ≤ ε ^ (1 / 8 : ℝ) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num)
  linarith only [h₆, h₇, h₈]

namespace SeedTaperHistory

/-- **(2.11) for a graph close to the references of the final composition.** There is a numerical `A
≥ 1` such that the following holds for `N ≥ 56033280` and `Λ ≥ 23`. The order of the constants is:
`0 < η_* ≤ 1`; the order `m ≥ 6` and the constant `K ≥ 0` of the outgoing solutions; then there is
`Rmin ≥ 1`; `n₀` with `R₀ = n₀ + 2 ≥ Rmin` and `R₀ ≥ K + 1`; the constants `C₀ ≥ 0`, `Rs ≥ 1`, `Γ`
of the slow solution with `Rs + 1 ≤ R₀`, `0 < Γ₀ ≤ Γ` and `9 Γ ≤ 8 ρ Rs` for `ρ = finalPhaseError
(η_* / 2) / 4`; the bounds `BB` and `c > 0` of the traces with `|BB 0| + 2 ≤ R₀`; the right end `hi
≥ R₀ + 2 X + 3`, `X = 2 |BB 0| + 1`, of the logarithmic interval; and a number `Cz` which is at
least `finalPhaseConst Λ A a + 1` for `a = finalPhaseSlope N Λ BB c hi C₀`. None of these depends on
a history.

Then let a history with `d ≥ 85` and `ℓ > 0`, its traces `T` with these bounds and with the outgoing
primitive of the history, and a transition layer `D` with the right end `hi` be given; let `I` be the
outgoing data on the packet charts, with `OuterChartLayerInput` and `OuterChartInputBounds` for the scales
at most `t₁`, and `μ` the functions of the correction of their mean, smooth with uniformly bounded
derivatives; and let `M₁ < D.M` and `Cg` be real numbers. For all small `ε`, depending on these data, for
parameters `q` of the joined problem which belong to `u` and for `C ≥ 16 · 491520⁹`, let `graph` be a
function with `OuterFinalClose` for references with `OuterFinalRefs`. Let `low₁ > 1` be a height with
`(low₁ - 1) / ε² ≤ M₁ log (1/ε) + Cg` which is not above the first graph `s₀`. Suppose that `graph` is twice
differentiable at the unit directions for `-1/4 ≤ κ ≤ K_ε`, `K_ε = radialCut ε`, and that it is close to the
tapered inward potential for `low₁ < κ ≤ K_ε`. Then there are `η < η_*` and a function with
`RayPhasePrimitive` for `graph` in the units of the angles of the period `2 π`, with the constants `C` and
`Cz - 1`. -/
theorem exists_finalPhasePrimitive_of_refs : ∃ A ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ},
    56033280 ≤ N → 23 ≤ Λ →
    ∀ {ηs : ℝ}, 0 < ηs → ηs ≤ 1 → ∀ {m : ℕ} {K : ℝ}, 6 ≤ m → 0 ≤ K →
      ∃ Rmin ≥ (1 : ℝ), ∀ n₀ : ℕ, Rmin ≤ outerChartStart n₀ → K + 1 ≤ outerChartStart n₀ →
        ∀ {C₀ Rs Γ₀ Γ : ℝ}, 0 ≤ C₀ → 1 ≤ Rs → 0 < Γ₀ → Rs + 1 ≤ outerChartStart n₀ → Γ₀ ≤ Γ →
        9 * Γ ≤ 8 * (finalPhaseError (ηs / 2) / 4) * Rs →
        ∀ {BB : ℕ → ℝ} {c hi Cz : ℝ}, 0 < c → |BB 0| + 2 ≤ outerChartStart n₀ →
        outerChartStart n₀ + 2 * (2 * |BB 0| + 1) + 3 ≤ hi →
        finalPhaseConst Λ A (finalPhaseSlope N Λ BB c hi C₀) + 1 ≤ Cz →
        ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 85 ≤ d → 0 < seedTaperEll N Λ aStar →
        ∀ {T : SeedTaperTraces H.family.atlas}, T.outgoing = H.family.outgoing → T.SeedInnerBounds BB c →
        ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n₀), D.hi = hi →
        ∀ {ℓ t₁ : ℝ}, 0 < t₁ → ∀ {I : H.OuterChartPackets → OuterChartInput} {μ : H.OuterChartPackets → ℝ × ℝ → ℝ},
        OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
          H.outerChartRadiusOf ℓ t₁ I →
        (∀ i, outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁ →
          ∀ y ∈ outerChartInner (3 / 4) H.outerChartRadiusOf i, (I i).mean y =
            H.outerChartMean (H.outerChartIndex i) y +
              outerChartScale H.family.atlas (H.outerChartIndex i) ^ 3 * μ i y) →
        OuterChartInputBounds (fun i : {i // outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁} ↦ i.1.1.eps)
          (fun i ↦ I i.1) →
        (∀ i, ContDiff ℝ ∞ (μ i)) → (∀ j : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ j (μ i) y‖ ≤ C) →
        ∀ {M₁ : ℝ}, M₁ < D.M → ∀ Cg : ℝ, ∃ δ₀ > (0 : ℝ),
        ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps < δ₀ →
        ∀ q : JoinedParams, H.SeedSourceMatch u q → ∀ C ≥ 16 * outerPhaseExpandConst ^ 3,
        ∀ {C₁ J s₀ low₁ : ℝ} {M q₁ : ℕ} {height Gs : Phys → ℝ} {Gl : Fin (H.packet u).count → Phys → ℝ}
          {graph : Phys → ℝ},
        H.OuterFinalRefs D I ℓ K C₁ Rs C₀ Γ m M q₁ u J height Gs Gl → H.OuterFinalClose D u hu s₀ height Gs Gl graph →
        1 < low₁ → (u.eps ^ 2)⁻¹ * (low₁ - 1) ≤ M₁ * Real.log u.eps⁻¹ + Cg →
        (∀ (θ : Angles) (n : UnitSphere), low₁ ≤ height (s₀, (θ, (n : Space)))) →
        (∀ (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
          ContDiffAt ℝ 2 graph (κ, (θ, (n : Space)))) →
        (∀ (θ : Angles) (κ : ℝ), low₁ < κ → κ ≤ radialCut u.eps → ∀ n : UnitSphere,
          OuterPhaseExpandClose u.radius u.eps graph (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) →
        ∃ η < ηs, ∃ Zs : Seed → ℝ,
          RayPhasePrimitive (nullSphereRadius (q.α * q.L)) q.K q.ε η C (Cz - 1) (2 * Real.pi) (2 * Real.pi)
            (q.ε⁻¹ • angularTime N)
              (rayPhaseScaleAngles (2 * Real.pi)⁻¹ fun x : Seed ↦ graph (x.2.1, x.1, x.2.2)) Zs := by
  obtain ⟨A, hA, h⟩ := exists_finalPhasePrimitive_facts
  refine ⟨A, hA, ?_⟩
  intro N Λ hN hΛ hN' hΛ' ηs hk hk₁ m K hm hK
  obtain ⟨Rmin, hRmin, h⟩ := h hN' hΛ' (hN := hN) (hΛ := hΛ) hk hk₁ hm hK (show 0 ≤ 1 + K by linarith only [hK])
  refine ⟨Rmin, hRmin, ?_⟩
  intro n₀ hn₀ hKR C₀ Rs Γ₀ Γ hC₀ hRs hΓ₀ hRsR hΓ hΓR BB c hi Cz hc hBR hhi hCz aStar d r H hd hℓ T hTo hB J₀ D hDhi ℓ t₁
    ht₁ I μ hI hμm hIb hμ hμb M₁ hM₁ Cg
  subst hDhi
  obtain ⟨δ₁, hδ₁, h₁⟩ := h _ hn₀ hC₀ hRs hΓ₀ hc hCz H (by linarith only [hd]) hℓ D.small D.good hB
    (g := (Subtype.val : {i : H.OuterChartPackets //
      outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁} → _))
    (I := fun i ↦ I i.1) (μ := fun i ↦ μ i.1) hIb (fun i ↦ hμ i.1) (fun j ↦ (hμb j).imp fun C hC i y ↦ hC i.1 y)
  obtain ⟨δ₂, hδ₂, h₂⟩ := H.exists_finalPhaseBounds_region (by omega) hd hTo D hB hhi ht₁ hI hμm hK hKR hBR hRsR hΓ hΓR
    hM₁ Cg
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_heights M₁ Cg
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro u hu hue q hmatch C hC C₁ J s₀ low₁ M q₁ height Gs Gl graph hrefs hclose hlow hlowu hheight hreg hup
  obtain ⟨hcut, hlow'⟩ := h₃ u.eps u.eps_pos (hue.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine h₁ u hu (hue.trans_le (min_le_left _ _)) q hmatch C hC graph hreg
    (fun θ κ hκ n ↦ hup θ κ ((hlow' low₁ hlowu).trans_le hκ.1) hκ.2 n) (fun θ κ hκ n ↦ ?_)
  rcases le_or_gt κ low₁ with h₄ | h₄
  · refine h₂ u hu (hue.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hrefs hclose θ κ n hκ.1
      (h₄.trans (hheight _ n)) (le_trans ?_ hlowu)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right h₄ 1) (inv_nonneg.mpr (sq_nonneg _))
  · exact ⟨H.outerPhaseExpandTapered u, hup _ κ h₄ (hκ.2.le.trans hcut) n, Or.inl ⟨hlow.trans h₄, rfl⟩⟩

end SeedTaperHistory

end NLW
