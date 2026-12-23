module

public import NLW.Acoustic.FinalPhaseBoundsActual
public import NLW.Acoustic.FinalPhasePrimitiveActual
public import NLW.Acoustic.RaySeedLayerGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The phase facts of the exact graphs which continue the seed

Theorem 2 and (2.11) in the form of `FinalAssemblyPhaseFacts`, for every exact undamped outer
solution which continues the seed of a trial field and whose graph is close to the references of the
final composition.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- The number which bounds the quotient of the constants of the slow solution is at most one, for `ηs ≤ 1`. -/
private theorem finalPhaseBounds_error_le {ηs : ℝ} (h : ηs ≤ 1) : finalPhaseError (ηs / 2) / 4 ≤ 1 := by
  have hc : 1 ≤ outerPhaseExpandConst ^ 2 := one_le_pow₀ one_le_outerPhaseExpandConst
  have h₁ : finalPhaseError (ηs / 2) ≤ 1 := by
    unfold finalPhaseError
    rw [div_le_one (by positivity)]
    linarith only [hc, h]
  linarith only [h₁]

namespace SeedTaperHistory

open JoinedParams in
/-- **`FinalAssemblyPhaseFacts` for the exact graphs.** There are a numerical exponent `cB` and a numerical `Λ₀` such that the following
holds for `N ≥ 56033280` and `Λ ≥ Λ₀`. The order of the constants is: `0 < η_* ≤ 1`; the order `m₁ ≥ 6` and the constant `K ≥ 0` of the outgoing
solutions; then `Rmin ≥ 1`; `R₀ = n₀ + 2 ≥ Rmin` with `R₀ ≥ K + 1`; the constants `C₀ ≥ 0`, `Rs ≥ 1`, `0 < Γ₀ ≤ Γ` of the slow solution
with `Rs + 1 ≤ R₀` and `9 Γ ≤ 8 ϱ Rs`, `ϱ = finalPhaseError (η_* / 2) / 4`; the bounds `BB` and `c > 0` of the traces with `|BB 0| + 2 ≤ R₀`; the
right end `hi ≥ R₀ + 2 X + 3`, `X = 2 |BB 0| + 1`; then `c₀ > 0` and `Cz₀`; and constants `kc` with `kc.ηs = η_*`, `2 kc.cs ≤ c₀` and
`Cz₀ ≤ kc.Cz`. None of these depends on a history.

Let a history with `d ≥ 85` and `ℓ > 0` be given; traces with its outgoing primitive, with the bounds `BB` and `c` and with a gap at most
`Dg`; a transition layer `D` with the right end `hi`; a depth `Ms` with `9 < Ms / Dg`; and outgoing data `I` with `OuterChartLayerInput`
for the scales at most `t₁`, whose correction of the mean is given by smooth functions `μ` with uniformly bounded derivatives. Let
`M₁ < D.M` and `Cg` be real numbers. For all small `ε`, depending on all of these, let `q` be parameters of the joined problem which belong to `u`,
let `g` be a normalized radial background, let `SeedTheory` hold for the radius `ε ^ Br` of the trial ball, `cB + 5 ≤ Br`, and an order `m ≥ 5`,
let `rd` be a readout with `RaySeedReadout` for a height `low ≥ 1`, and let `S` be the seed with the layer `D` of depth `Ms` and a field `φ` of the
trial ball. Let `v` be an exact undamped outer solution with at least two derivatives which continues `S` above a height `low₁ ≥ low`,
`low₁ > 1`, and whose graph has the property `OuterFinalClose` for references with `OuterFinalRefs`. Let `low₁` be at most the height of the first
graph `s₀` at every direction and `(low₁ - 1) / ε² ≤ M₁ log (1/ε) + Cg`. Then for every `C ≥ 80 · 491520⁹` the graph of `v` satisfies
`FinalAssemblyPhaseFacts` with the constants `kc` and the packet centers of the history. The closeness to the references is a
hypothesis. -/
theorem exists_finalPhaseBounds_assembly : ∃ cB : ℕ, ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ},
    56033280 ≤ N → Λ₀ ≤ Λ → ∀ {ηs : ℝ}, 0 < ηs → ηs ≤ 1 → ∀ {m₁ : ℕ} {K : ℝ}, 6 ≤ m₁ → 0 ≤ K →
      ∃ Rmin ≥ (1 : ℝ), ∀ n₀ : ℕ, Rmin ≤ outerChartStart n₀ → K + 1 ≤ outerChartStart n₀ →
        ∀ {C₀ Rs Γ₀ Γ : ℝ}, 0 ≤ C₀ → 1 ≤ Rs → 0 < Γ₀ → Rs + 1 ≤ outerChartStart n₀ → Γ₀ ≤ Γ →
        9 * Γ ≤ 8 * (finalPhaseError (ηs / 2) / 4) * Rs →
        ∀ {BB : ℕ → ℝ} {c hi : ℝ}, 0 < c → |BB 0| + 2 ≤ outerChartStart n₀ →
        outerChartStart n₀ + 2 * (2 * |BB 0| + 1) + 3 ≤ hi → ∃ c₀ > (0 : ℝ), ∃ Cz₀ : ℝ,
        ∀ kc : FinalAssemblyConstants, kc.ηs = ηs → 2 * kc.cs ≤ c₀ → Cz₀ ≤ kc.Cz →
        ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 85 ≤ d → 0 < seedTaperEll N Λ aStar →
        ∀ {T : SeedTaperTraces H.family.atlas}, T.outgoing = H.family.outgoing → T.SeedInnerBounds BB c →
        ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n₀), D.hi = hi →
        ∀ {Dg Ms : ℝ}, 0 < Dg → 0 < Ms → (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ Dg) → 9 < Ms / Dg →
        ∀ {ℓ t₁ : ℝ}, 0 < t₁ → ∀ {I : H.OuterChartPackets → OuterChartInput} {μ : H.OuterChartPackets → ℝ × ℝ → ℝ},
        OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
          H.outerChartRadiusOf ℓ t₁ I →
        (∀ i, outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁ →
          ∀ y ∈ outerChartInner (3 / 4) H.outerChartRadiusOf i, (I i).mean y =
            H.outerChartMean (H.outerChartIndex i) y +
              outerChartScale H.family.atlas (H.outerChartIndex i) ^ 3 * μ i y) →
        (∀ i, ContDiff ℝ ∞ (μ i)) → (∀ j : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ j (μ i) y‖ ≤ C) →
        ∀ {M₁ : ℝ}, M₁ < D.M → ∀ Cg : ℝ, ∃ δ₀ > (0 : ℝ),
        ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps < δ₀ →
        ∀ {q : JoinedParams} (hm : H.SeedSourceMatch u q), ∀ C ≥ 80 * outerPhaseExpandConst ^ 3,
        ∀ {g : ℝ → ℝ}, FinalAssemblyRadial q.α q.L q.K g → ∀ {Br : ℕ}, cB + 5 ≤ Br →
        ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
          {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
          {src chirp : q.SupSource m y₀} {cap t t' d' b : ℝ}
          (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d' b), 5 ≤ m →
        ∀ {low : ℝ}, 1 ≤ low →
        ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}, RaySeedReadout h low rd →
        ∀ φ ∈ dampingTrialFields h.solver rd,
        let S : Cover → ℝ := dampingSeed q.α q.L q.K q.ε (seedRadialPotential q.α q.L g)
          (seedSourceCover (H.seedSourceSum u (D.small.seedSourceLayer D.good Ms u))) φ
        ∀ {k : ℕ} {Jv a Dv low₁ cb Cb A₀ ς : ℝ} {v : OuterDampingUndamped k q.ε q.α q.L Jv a Dv q.Ω},
        2 ≤ k → low ≤ low₁ → OuterDampingContinues v q.K low₁ cb Cb A₀ ς S →
        ∀ {C₁ J s₀ : ℝ} {M q₁ : ℕ} {height Gs : Phys → ℝ} {Gl : Fin (H.packet u).count → Phys → ℝ},
        H.OuterFinalRefs D I ℓ K C₁ Rs C₀ Γ m₁ M q₁ u J height Gs Gl →
        H.OuterFinalClose D u hu s₀ height Gs Gl v.graph →
        1 < low₁ → (u.eps ^ 2)⁻¹ * (low₁ - 1) ≤ M₁ * Real.log u.eps⁻¹ + Cg →
        (∀ (θ : Angles) (n : UnitSphere), low₁ ≤ height (s₀, (θ, (n : Space)))) →
        FinalAssemblyPhaseFacts q N kc Λ d C (finalAssemblyCenter hm.radius.symm (H.packet u)) v.graph := by
  obtain ⟨cB, habove⟩ := exists_raySeedLayer_graph
  obtain ⟨Λ₁, hΛ₁, hbounds⟩ := exists_finalPhaseBounds_of_refs
  obtain ⟨A, hA, hprim⟩ := exists_finalPhasePrimitive_of_refs
  refine ⟨cB, max Λ₁ 23, hΛ₁.trans (le_max_left _ _), ?_⟩
  intro N Λ hN hΛ hN' hΛ' ηs hηs hηs₁ m₁ K hm₁ hK
  have hΛ₂₃ : 23 ≤ Λ := by exact_mod_cast (le_max_right Λ₁ 23).trans hΛ'
  obtain ⟨R₁, hR₁, hbounds⟩ := hbounds (hN := hN) (hΛ := hΛ) hN' ((le_max_left _ _).trans hΛ') hm₁ hK
  obtain ⟨R₂, hR₂, hprim⟩ := hprim (hN := hN) (hΛ := hΛ) hN' hΛ₂₃ hηs hηs₁ hm₁ hK
  refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), ?_⟩
  intro n₀ hn₀ hKR C₀ Rs Γ₀ Γ hC₀ hRs hΓ₀ hRsR hΓ hΓR BB c hi hc hBR hhi
  obtain ⟨c₀, hc₀, hbounds⟩ := hbounds n₀ ((le_max_left _ _).trans hn₀) hKR hC₀ hRs hΓ₀ hRsR hΓ
    (finalPhaseBounds_error_le hηs₁) hΓR hc hBR hhi
  refine ⟨c₀, hc₀, finalPhaseConst Λ A (finalPhaseSlope N Λ BB c hi C₀) + 1, ?_⟩
  intro kc hkη hkc hkz aStar d r H hd hℓ T hTo hT J₀ D hDhi Dg Ms hDg hMs hgap hdepth ℓ t₁ ht₁ I μ hI hμ hμs hμb M₁ hM₁ Cg
  obtain ⟨δ₁, hδ₁, hbounds⟩ := hbounds H hd hℓ hTo hT D hDhi ht₁ hI hμ hμs hμb hM₁ Cg
  obtain ⟨δ₂, hδ₂, hprim⟩ := hprim n₀ ((le_max_right _ _).trans hn₀) hKR hC₀ hRs hΓ₀ hRsR hΓ hΓR hc hBR hhi hkz H hd hℓ hTo
    hT D hDhi ht₁ hI hμ hI.bounds hμs hμb hM₁ Cg
  have hhi₃ : 3 < D.hi := by
    have h₁ := abs_nonneg (BB 0)
    have h₂ := two_le_outerChartStart n₀
    rw [hDhi]
    linarith only [hhi, h₁, h₂]
  obtain ⟨δ₃, hδ₃, habove⟩ := habove H D.small D.good hℓ hDg hMs hgap hhi₃ D.pos hdepth ℝ
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro u hu huδ q hm C hC g hg Br hBr P₁ m mid c' y₀ Ev Ed src chirp cap t t' d' b h hm₅ low hlow rd hrd φ hφ S k Jv a Dv low₁
    cb Cb A₀ ς v hk hlow₁ hv C₁ J s₀ M q₁ height Gs Gl hrefs hclose hone hlog hs₀
  have hK' : q.K = radialCut u.eps := hm.cut
  have hreg (θ : Angles) (κ : ℝ) (_ : κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps)) (n : UnitSphere) :
      ContDiffAt ℝ 2 v.graph (κ, (θ, (n : Space))) :=
    (v.graph_smooth.of_le (by exact_mod_cast hk)).contDiffAt
  have hup := (((habove u (huδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hm hg hBr h hm₅ hlow hrd φ hφ).2 hk
    hlow₁ hv).1)
  rw [hK'] at hup
  have hC₁₆ : C ≥ 16 * outerPhaseExpandConst ^ 3 := by
    have : 0 ≤ outerPhaseExpandConst ^ 3 := pow_nonneg (zero_le_one.trans one_le_outerPhaseExpandConst) 3
    linarith only [hC, this]
  obtain ⟨h₁, h₂⟩ := hbounds u hu (huδ.trans_le (min_le_left _ _)) q hm C hC kc.cs kc.cs_pos hkc hrefs hclose hone.le hlog hs₀
    hreg hup
  refine ⟨h₁, h₂, ?_⟩
  rw [hkη]
  exact hprim u hu (huδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))) q hm C hC₁₆ hrefs hclose hone hlog hs₀ hreg
    fun θ κ h₃ h₄ n ↦ hup θ κ ⟨h₃, h₄⟩ n

end SeedTaperHistory

end NLW
