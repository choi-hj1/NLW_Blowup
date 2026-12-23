module

public import NLW.Acoustic.FinalPhaseBoundsRegion
import NLW.Radial.CutScale
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The references of an exact graph at all heights

Section 6.4 and Theorem 2. Above a height `low₁` close to one an exact undamped graph which
continues the seed is close to the inward potential with its radial cutoff. Below the first graph it
is close to the references of the final composition. The two ranges overlap, so at every height
between `-1/4` and the radial cutoff the graph is close to a known reference.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The square of `ε` times a logarithm is less than `ε^(1/8)`, for small `ε`. -/
private theorem exists_sq_log_lt (M C : ℝ) : ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
    ε ^ 2 * (M * Real.log ε⁻¹ + C) < ε ^ (1 / 8 : ℝ) := by
  have h₁ : Tendsto (fun ε : ℝ ↦ ε * (M * Real.log ε⁻¹ + C)) (𝓝[>] 0) (𝓝 0) := by
    have h₂ : Tendsto (fun ε : ℝ ↦ -M * (ε * Real.log ε) + C * ε) (𝓝 0) (𝓝 (-M * (0 * Real.log 0) + C * 0)) :=
      ((continuous_const.mul Real.continuous_mul_log).add (continuous_const.mul continuous_id)).tendsto 0
    rw [zero_mul, mul_zero, mul_zero, add_zero] at h₂
    refine (h₂.mono_left nhdsWithin_le_nhds).congr fun ε ↦ ?_
    rw [Real.log_inv]
    ring
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₁.eventually (gt_mem_nhds one_pos))
  refine ⟨min δ 1, lt_min hδ one_pos, fun ε hε hεδ ↦ ?_⟩
  have h₂ : ε * (M * Real.log ε⁻¹ + C) < 1 := h ⟨hε, hεδ.trans_le (min_le_left _ _)⟩
  have hε₁ : ε ≤ 1 := (hεδ.trans_le (min_le_right _ _)).le
  calc ε ^ 2 * (M * Real.log ε⁻¹ + C) = ε * (ε * (M * Real.log ε⁻¹ + C)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left h₂ hε
    _ = ε ^ (1 : ℝ) := by rw [mul_one, Real.rpow_one]
    _ ≤ ε ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
  {T : SeedTaperTraces H.family.atlas}

/-- **The references of an exact graph.** The history, the traces, the layer `D`, the family `I` of outgoing data with the functions
`μ` and the constants are those of `exists_finalPhaseBounds_region`. For all small `ε` depending on these data let `U` be a function of
the height, of angles of the period one and of the position, and let `low₁ ≥ 1` be a height which is at most the height of the first
graph `s₀` at every direction, with `(low₁ - 1) / ε² ≤ M₁ log (1/ε) + Cg`. Assume that `U` is close to the tapered inward potential for
`low₁ < κ ≤ K`, and that it has the property `OuterFinalClose` for references with `OuterFinalRefs`. Then `U` is close to the tapered
inward potential for `1 + ε^(1/8) ≤ κ ≤ K`, and at every point with `-1/4 ≤ κ < 1 + ε^(1/8)` it is close to a function which satisfies
`FinalPhaseRegionAt` there. -/
theorem exists_finalPhaseBounds_graph (hN' : 2457600 ≤ N) (hd : 85 ≤ d) (hTo : T.outgoing = H.family.outgoing) {J₀ n₀ : ℕ}
    (D : OuterChartLayer T J₀ n₀) {BB : ℕ → ℝ} {c : ℝ} (hB : T.SeedInnerBounds BB c)
    (hhi : outerChartStart n₀ + 2 * (2 * |BB 0| + 1) + 3 ≤ D.hi) {ℓ t₁ : ℝ} (ht₁ : 0 < t₁)
    {I : H.OuterChartPackets → OuterChartInput} {μ : H.OuterChartPackets → ℝ × ℝ → ℝ}
    (hI : OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
      H.outerChartRadiusOf ℓ t₁ I)
    (hμ : ∀ i, outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁ →
      ∀ y ∈ outerChartInner (3 / 4) H.outerChartRadiusOf i, (I i).mean y =
        H.outerChartMean (H.outerChartIndex i) y + outerChartScale H.family.atlas (H.outerChartIndex i) ^ 3 * μ i y)
    {K Rs C₀ Γ Γ₀ ρ : ℝ} (hK : 0 ≤ K) (hKR : K + 1 ≤ outerChartStart n₀) (hBR : |BB 0| + 2 ≤ outerChartStart n₀)
    (hRs : Rs + 1 ≤ outerChartStart n₀) (hΓ : Γ₀ ≤ Γ) (hΓR : 9 * Γ ≤ 8 * ρ * Rs) {M₁ : ℝ} (hM₁ : M₁ < D.M) (Cg : ℝ) :
    ∃ δ₀ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps < δ₀ →
      ∀ {C₁ J s₀ low₁ : ℝ} {m M q : ℕ} {height Gs : Phys → ℝ} {Gl : Fin (H.packet u).count → Phys → ℝ} {U : Phys → ℝ},
        H.OuterFinalRefs D I ℓ K C₁ Rs C₀ Γ m M q u J height Gs Gl → H.OuterFinalClose D u hu s₀ height Gs Gl U →
        1 ≤ low₁ → (∀ (θ : Angles) (y : UnitSphere), low₁ ≤ height (s₀, (θ, (y : Space)))) →
        (u.eps ^ 2)⁻¹ * (low₁ - 1) ≤ M₁ * Real.log u.eps⁻¹ + Cg →
        (∀ (θ : Angles), ∀ κ ∈ Ioc low₁ (radialCut u.eps), ∀ n : UnitSphere,
          OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) →
        (∀ (θ : Angles), ∀ κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
          OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) ∧
        ∀ (θ : Angles), ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
          ∃ ref : Phys → ℝ, OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
            H.FinalPhaseRegionAt D.small D.good BB
              (P := {i : H.OuterChartPackets // outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁})
              (fun i ↦ I i.1) Subtype.val (fun i ↦ μ i.1) m K (1 + K) (outerChartStart n₀) C₀ Rs Γ₀ ρ u hu ref θ κ n := by
  obtain ⟨δ₁, hδ₁, hregion⟩ := H.exists_finalPhaseBounds_region hN' hd hTo D hB hhi ht₁ hI hμ hK hKR hBR hRs hΓ hΓR hM₁ Cg
  obtain ⟨δ₂, hδ₂, hlog⟩ := exists_sq_log_lt M₁ Cg
  obtain ⟨δ₃, hδ₃, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro u hu huδ C₁ J s₀ low₁ m M q height Gs Gl U hrefs hclose hlow hs₀ hlow₁ habove
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hε₂ : 0 < u.eps ^ 2 := pow_pos hε 2
  have hK₂ : 2 ≤ radialCut u.eps := hcut ⟨hε, huδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hp₁ : u.eps ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  -- The height `low₁` is below `1 + ε^(1/8)`.
  have hlow₂ : low₁ < 1 + u.eps ^ (1 / 8 : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hlow₁ hε₂.le
    rw [mul_inv_cancel_left₀ hε₂.ne'] at h₁
    have h₂ := hlog u.eps hε (huδ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h₁, h₂]
  refine ⟨fun θ κ hκ n ↦ habove θ κ ⟨hlow₂.trans_le hκ.1, hκ.2⟩ n, fun θ κ hκ n ↦ ?_⟩
  rcases lt_or_ge low₁ κ with h | h
  · exact ⟨H.outerPhaseExpandTapered u, habove _ κ ⟨h, by linarith only [hκ.2, hp₁, hK₂]⟩ n,
      Or.inl ⟨hlow.trans_lt h, rfl⟩⟩
  · refine hregion u hu (huδ.trans_le (min_le_left _ _)) hrefs hclose θ κ n hκ.1 (h.trans (hs₀ _ n)) ?_
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (inv_nonneg.mpr hε₂.le)).trans hlow₁

end SeedTaperHistory

end NLW
