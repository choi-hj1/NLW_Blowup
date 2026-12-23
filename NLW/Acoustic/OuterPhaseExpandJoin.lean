module

public import NLW.Acoustic.OuterPhaseExpandAssemble
public import NLW.Acoustic.OuterPhaseExpandJoinChart
public import NLW.Acoustic.OuterPhaseExpandJoinLayer
public import NLW.Acoustic.OuterPhaseExpandJoinSlow
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase bounds of the exact phase from its references

Theorem 2, (2.7), (2.8) and (2.9), for a function which is close to a reference in each region: the
tapered inward potential for `1 + ε^(1/8) ≤ κ ≤ K`, and for `-1/4 ≤ κ < 1 + ε^(1/8)` the inward
potential plus the layer potential, a slow solution, or a matched outgoing solution on a chart about
a packet.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- The reference is a slow solution near the point: a solution with `OuterSlowBounds` with the
constants `C` and `R₀` on an open set of directions which contains `n`, with `Γ ≥ Γ₀` and
`9 Γ / (8 R₀) ≤ c`, at a slow time inside of its interval and at most `3/2`. The equality is
required at unit directions. -/
@[expose] def OuterPhaseExpandSlowAt (ε J C R₀ Γ₀ : ℝ) (ref : Phys → ℝ) (θ : Angles) (κ : ℝ) (n : UnitSphere) :
    Prop :=
  ∃ (c₀ ℓ b Γ : ℝ) (k m : ℕ) (D : Set UnitSphere) (Ri Gi : Space → ℝ) (V P : ℝ × Space → ℝ),
    OuterSlowSolution ε c₀ ℓ J (ε ^ 2 * R₀) b k D Ri Gi V P ∧
      OuterSlowBounds ε Γ c₀ C R₀ J (ε ^ 2 * R₀) b m D V P ∧ 1 ≤ k ∧ 2 ≤ m ∧ IsOpen D ∧ n ∈ D ∧ Γ₀ ≤ Γ ∧
      9 * Γ / (8 * R₀) ≤ outerPhaseExpandConst ∧ roundSlowPacketTime ε c₀ κ ∈ Ioo (ε ^ 2 * R₀) b ∧
      roundSlowPacketTime ε c₀ κ ≤ 3 / 2 ∧
      ∀ᶠ z in 𝓝 ((κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) : Phys), ‖z.2.2‖ = 1 →
        ref z = P (roundSlowPacketTime ε c₀ z.1, z.2.2)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The reference is, on the orbit of the clock and at the unit directions near the point, the
tapered inward potential plus a layer potential `ε⁴ h(ε⁻² κ + b₀, M q + e)`, for `start < κ`. Here
`h` is a function on the product of the line with a normed space `W`, and `M` is linear with
`‖M (t, s, J⁻¹ v)‖ ≤ c₁ ε⁻¹ (|t| + |s| + ‖v‖)`. The first two derivatives of `h` at the image of the
point are at most `A`, its second derivative `b` in the first variable satisfies `|b| ≤ 1`, and at a
point of `𝒪` it satisfies `2 b ≤ u₀ / (Γ + u₀) + τ / 16` for some `Γ ≥ Γ₀` and `0 ≤ u₀ ≤ Υ`, where
`τ = Γ₀ / (Γ₀ + Υ)`. -/
@[expose] def OuterPhaseExpandLayerAt (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (A c₁ Γ₀ Υ : ℝ)
    (u : H.Index) (ref : Phys → ℝ) (θ : Angles) (κ : ℝ) (n : UnitSphere) : Prop :=
  u.start < κ ∧ ∃ (h : ℝ × W → ℝ) (M : Profile →L[ℝ] W) (b₀ : ℝ) (e : W),
    let z : ℝ × W := ((u.eps ^ 2)⁻¹ * κ + b₀, M (0, κ, (n : Space)) + e)
    let b := fderiv ℝ (fderiv ℝ h) z (1, 0) (1, 0)
    OuterPhaseExpandTwo A h z ∧
      (∀ (t s : ℝ) (v : Space), ‖M (t, s, u.radius⁻¹ • v)‖ ≤ c₁ * u.eps⁻¹ * (|t| + |s| + ‖v‖)) ∧ |b| ≤ 1 ∧
      (∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
        rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q =
          rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q + outerPhaseExpandLayer u.eps h M b₀ e q) ∧
      (n ∈ outerSlowCenters (H.packet u) → ∃ Γ u₀ : ℝ, Γ₀ ≤ Γ ∧ 0 ≤ u₀ ∧ u₀ ≤ Υ ∧
        2 * b ≤ u₀ / (Γ + u₀) + Γ₀ / (Γ₀ + Υ) / 16)

/-- The reference is, on the orbit of the clock and at the unit directions near the point, an exact
solution with `OuterPhaseExpandMatched` on the chart about a packet of `u`, at the graph with a time
`ε² R₀ ≤ t ≤ 3/2`. The data at `ε² R₀` are at most `σ ε`, the position of `n` is in the shrinking
disk and `J n` in the open hemisphere of the chart, and the mean of the outgoing data is twice
differentiable there and equal to the mean of the history near the position. The point is not in
`𝒪`. -/
@[expose] def OuterPhaseExpandChartAt {P : Type*} (I : P → OuterChartInput) (g : P → H.OuterChartPackets) (j : ℕ)
    (C Q D σ R₀ : ℝ) (u : H.Index) (ref : Phys → ℝ) (θ : Angles) (κ : ℝ) (n : UnitSphere) : Prop :=
  n ∉ outerSlowCenters (H.packet u) ∧ ∃ i : P, (g i).1 = u ∧
    let v := (g i).1
    let c₀ := (H.packet v).centers (g i).2
    let z := outerPhaseExpandOutPoint N Λ v.radius v.eps c₀ θ
    ∃ (O : OuterProfile) (ρ X₀ : ℝ) (o : ℝ × ℝ) (J : ℕ) (G w : OuterChartPoint → ℝ)
      (p : Fin 2 → OuterChartPoint → ℝ) (Ω : Set OuterChartPoint) (t : ℝ), 0 ≤ X₀ ∧ X₀ ≤ σ * v.eps ∧
      OuterPhaseExpandMatched O (outerChartActualFrame N Λ) v.eps ((Λ : ℝ) / ((10 * N : ℕ) : ℝ)) C R₀ ρ Q D
        X₀ o j J G (outerChartPhysical N Λ v.eps (I i)) w p Ω ∧
      t ∈ Icc (v.eps ^ 2 * R₀) (3 / 2) ∧
      frameProjection c₀ (v.radius • (n : Space)) ∈ slowDisk C v.eps R₀ ρ o t ∧
      v.radius • (n : Space) ∈ frameChartHemisphere c₀ v.radius ∧
      ContDiffAt ℝ 2 (I i).mean (frameProjection c₀ (v.radius • (n : Space))) ∧
      (I i).mean =ᶠ[𝓝 (frameProjection c₀ (v.radius • (n : Space)))]
        H.outerChartMean (H.outerChartIndex (g i)) ∧
      κ = O.height v.eps (z (0, t, (n : Space))) ∧
      ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
        rayGeomSlice (v.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q = G (z q)

end SeedTaperHistory

/-- **The bounds `RayPhaseBounds` of Theorem 2 for a function close to its references.** The
closeness and the properties of the references are hypotheses, and (2.11) is not part of the
statement. Let `W` be the normed space of the tangential variables of the layer. There is `Λ₀` such
that the following holds for `N ≥ 56033280` and `Λ ≥ Λ₀`. Fix the order `j ≥ 6` and nonnegative
constants `C`, `Q`, `D` of the matched outgoing solutions; then there are `Rmin ≥ 1` and `σ > 0`.
Fix `R₀ ≥ Rmin`, the constant `Cs ≥ 0` of the slow solutions and the constants `A ≥ 0`, `c₁ ≥ 1`,
`Γ₀ > 0`, `Υ ≥ 0` of the layer; then there is `c' > 0`. None of these depends on a history. For
every history with `d ≥ 60` and `ℓ > 0`, every family of outgoing data with `OuterChartInputBounds`
on charts about its packets, and all small `ε` depending on them, let `U` be a function of the
height, of angles of the period one and of the position. Hypotheses: `U` is twice differentiable at
the unit directions for `-1/4 ≤ κ ≤ K`; for `1 + ε^(1/8) ≤ κ ≤ K` it is close to the tapered inward
potential; and at every point with `-1/4 ≤ κ < 1 + ε^(1/8)` it is close to a reference which there
is the inward potential plus the layer (`OuterPhaseExpandLayerAt`), a slow solution
(`OuterPhaseExpandSlowAt`), or a matched solution on a chart (`OuterPhaseExpandChartAt`), the last
only outside of `𝒪`. Then `U`, with angles of the period `2 π`, satisfies `RayPhaseBounds` with the
numerical constant `40 c³`, `c = 491520³`, and the constant `c'` in the sign of `R_κ` on `𝒪`. -/
theorem exists_outerPhaseExpand_rayPhaseBounds (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}, 56033280 ≤ N → Λ₀ ≤ Λ →
      ∀ {j : ℕ} {C Q D : ℝ}, 6 ≤ j → 0 ≤ C → 0 ≤ Q → 0 ≤ D → ∃ Rmin ≥ (1 : ℝ), ∃ σ > (0 : ℝ), ∀ R₀ ≥ Rmin,
        ∀ {Cs A c₁ Γ₀ Υ : ℝ}, 0 ≤ Cs → 0 ≤ A → 1 ≤ c₁ → 0 < Γ₀ → 0 ≤ Υ → ∃ c' > (0 : ℝ),
          ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 60 ≤ d → 0 < seedTaperEll N Λ aStar →
            ∀ {P : Type*} {I : P → OuterChartInput} (g : P → H.OuterChartPackets),
              OuterChartInputBounds (fun i ↦ (g i).1.eps) I → ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ →
                ∀ U : Phys → ℝ,
                  (∀ (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                    ContDiffAt ℝ 2 U (κ, (θ, (n : Space)))) →
                  (∀ (θ : Angles), ∀ κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                    OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) →
                  (∀ (θ : Angles), ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
                    ∃ ref : Phys → ℝ,
                      OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
                        (H.OuterPhaseExpandLayerAt W A c₁ Γ₀ Υ u ref θ κ n ∨
                          OuterPhaseExpandSlowAt u.eps u.radius Cs R₀ Γ₀ ref θ κ n ∨
                          H.OuterPhaseExpandChartAt I g j C Q D σ R₀ u ref θ κ n)) →
                  RayPhaseBounds u.radius (radialCut u.eps) u.eps Λ d (outerPhaseConstant outerPhaseExpandConst) c'
                    (u.eps⁻¹ • seedTaperRates N) (raySeedCenter (H.packet u)) (outerPhaseExpandSeed U) := by
  obtain ⟨Λ₀, hΛ₀, hregions⟩ := exists_rayPhaseBounds_of_regions
  refine ⟨Λ₀, hΛ₀, ?_⟩
  intro N Λ hN hΛ hN' hΛ' j C Q D hj hC hQ hD
  obtain ⟨R₁, hR₁, σ, hσ, hchart⟩ := SeedTaperHistory.exists_outerPhaseExpand_chartRegion (hN := hN) (hΛ := hΛ)
    ((by norm_num : 2457600 ≤ 56033280).trans hN') hj hC hQ hD
  refine ⟨max R₁ (D + 1), hR₁.trans (le_max_left _ _), σ, hσ, ?_⟩
  intro R₀ hR₀' Cs A c₁ Γ₀ Υ hCs hA hc₁ hΓ₀ hΥ
  have hR₀ : R₁ ≤ R₀ := (le_max_left _ _).trans hR₀'
  have hRD : D + 1 ≤ R₀ := (le_max_right _ _).trans hR₀'
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛR _
  have hc : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  set τ := Γ₀ / (Γ₀ + Υ) with hτ
  have hτ₀ : 0 < τ := by positivity
  set c' := min (1 / 16) (min (Γ₀ / 12) (τ / 2)) with hc'
  have hc'₀ : 0 < c' := by positivity
  refine ⟨c', hc'₀, ?_⟩
  intro aStar d r H hd hℓ P I g hI
  obtain ⟨δ₁, hδ₁, h₁⟩ := hregions H hN' hΛ' hd hℓ
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_outerPhaseExpand_slowRegion hN (by omega : 1 ≤ Λ) hCs (hR₁.trans hR₀) hΓ₀
  obtain ⟨δ₃, hδ₃, h₃⟩ := H.exists_outerPhaseExpand_layerRegion (Υ := Υ) hN' hd hℓ hA hc₁ hΓ₀ hΥ
  obtain ⟨δ₄, hδ₄, h₄⟩ := hchart H g hI
  set T := 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  set T' := 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT'
  have hT'₀ : 0 < T' := by positivity
  obtain ⟨δ₅, hδ₅, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨min (min δ₁ δ₂) (min (min δ₃ δ₄) (min (min (T / 48) (T' / 48)) δ₅)), lt_min (lt_min hδ₁ hδ₂)
    (lt_min (lt_min hδ₃ hδ₄) (lt_min (by positivity) hδ₅)), ?_⟩
  intro u hu U hU hupper hlower
  have hu₁ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu₃ := hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu₄ := hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₅ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have huT := hu₅.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have huT' := hu₅.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε := u.eps_pos
  have hK₂ : 2 ≤ radialCut u.eps := hcut ⟨hε, hu₅.trans_le (min_le_right _ _)⟩
  have hε₁ := (H.scales u).eps_le_one
  have hsq : u.eps ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hreg (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps)) (n : UnitSphere) :=
    hU ((2 * Real.pi)⁻¹ • θ) κ hκ n
  have hp₁ : u.eps ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hp₀ : 0 ≤ u.eps ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε.le _
  have hε₃ : u.eps ^ 3 ≤ u.eps := by
    calc u.eps ^ 3 = u.eps ^ 2 * u.eps := by ring
      _ ≤ 1 * u.eps := mul_le_mul_of_nonneg_right hsq hε.le
      _ = u.eps := one_mul _
  let w' : AngularIndex N → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  -- The three signs against the constant `c'`.
  have hsign {a : ℝ} (ha : c' ≤ a) : -(a * u.eps ^ 2) ≤ -(c' * u.eps ^ 2) :=
    neg_le_neg (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  refine h₁ u hu₁ (outerPhaseExpandSeed U) c' hc'₀ (min_le_left _ _)
    (fun θ κ hκ n ↦ contDiffAt_outerPhaseExpandSeed (hreg θ hκ n)) (fun θ κ hκ n ↦ ?_) (fun θ κ hκ n ↦ ?_)
  · have hκ' : κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps) := ⟨by linarith only [hκ.1, hp₀], hκ.2⟩
    have hl := (hupper ((2 * Real.pi)⁻¹ • θ) κ hκ n).leading w' hN hε hε₁ (hreg θ hκ' n)
    rw [H.rayGeomSlice_outerPhaseExpandTapered] at hl
    refine ⟨_, 48 * u.eps ^ 3, w', by positivity, by linarith only [hε₃, huT], fun hκ₂ ↦ ?_, hl,
      Filter.Eventually.of_forall fun q ↦ (add_sub_cancel _ _).symm⟩
    have hκ₀ : 0 < κ := two_pos.trans_le hκ₂
    -- `ε K ≤ 1`.
    have hεK : u.eps * radialCut u.eps ≤ 1 := by
      unfold radialCut
      calc _ = u.eps ^ (1 : ℝ) * u.eps ^ (-(1 : ℝ) / 32) := by rw [Real.rpow_one]
        _ = u.eps ^ (1 + -(1 : ℝ) / 32) := (Real.rpow_add hε _ _).symm
        _ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
    have hεκ : (u.eps * κ) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_left hκ.2 hε.le).trans hεK)
    have h₅ : 48 * u.eps ^ 3 * κ ^ 2 ≤ T' := by
      calc _ = 48 * u.eps * (u.eps * κ) ^ 2 := by ring
        _ ≤ 48 * u.eps * 1 := mul_le_mul_of_nonneg_left hεκ (by positivity)
        _ ≤ T' := by linarith only [huT']
    have h₆ : 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) = T' / κ ^ 2 := by
      rw [hT', div_div]
    rw [h₆, le_div_iff₀ (by positivity)]
    exact h₅
  · have hκ' : κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps) := ⟨hκ.1, by linarith only [hκ.2, hp₁, hK₂]⟩
    obtain ⟨ref, hclose, hlay | hslow | hch⟩ := hlower θ κ hκ n
    · obtain ⟨hs, h, M, b₀, e, hh, hM, hb, href, hcenter⟩ := hlay
      have h₅ := h₃ u hu₃ hs hκ.2 (hreg θ hκ' n) hclose hh hM hb href
      refine ⟨h₅.1, fun hn ↦ ?_⟩
      obtain ⟨Γ, u₀, hΓ, hu₀, hu₀', hb₂⟩ := hcenter hn
      refine (h₅.2 hn hΓ hu₀ hu₀' hb₂).trans (neg_le_neg ?_)
      have h₆ : c' ≤ τ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      calc c' * u.eps ^ 2 ≤ c' * 1 := mul_le_mul_of_nonneg_left hsq hc'₀.le
        _ ≤ 1 / 2 * τ := by linarith only [h₆]
    · obtain ⟨c₀, ℓ, b, Γ, k, m, D', Ri, Gi, V, P', hsol, hbd, hk, hm, hD', hn, hΓ, hcΓ, ht, ht', href⟩ := hslow
      have h₅ := h₂ hε hu₂ (hreg θ hκ' n) hclose hsol hbd hk hm hD' hn hΓ hcΓ ht ht' href
      exact ⟨h₅.1, fun _ ↦ h₅.2.trans (hsign ((min_le_right _ _).trans (min_le_left _ _)))⟩
    · obtain ⟨hnot, i, rfl, O, ρ, X₀, o, J, G, w, p, Ω, t, hX₀, hX₁, hm, ht, hn, hhem, hμ, hμe, rfl, href⟩ := hch
      have hκ₁ := h₄ R₀ hR₀ i hu₄ hX₀ hX₁ hm t ht hn hhem hμ hμe ?_ (hreg θ hκ' n) hclose href
      · exact ⟨hκ₁, fun h ↦ absurd h hnot⟩
      · -- The graphs stay below `κ = 1`, since `t ≥ ε² R₀` and `Q ≤ D < R₀`.
        refine ⟨by linarith only [hκ.1], ?_⟩
        set z := outerPhaseExpandOutPoint N Λ (g i).1.radius (g i).1.eps
          ((H.packet (g i).1).centers (g i).2) θ (0, t, (n : Space)) with hz
        have h₅ : |O.Q z| ≤ D := ((hm.height t ht z.2 hn).2 [] (Nat.zero_le _)).1
        have h₆ : (g i).1.eps ^ 2 * O.Q z ≤ (g i).1.eps ^ 2 * D :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₅) (sq_nonneg _)
        have h₇ : (g i).1.eps ^ 2 * (D + 1) ≤ (g i).1.eps ^ 2 * R₀ :=
          mul_le_mul_of_nonneg_left hRD (sq_nonneg _)
        have h₈ : 0 < (g i).1.eps ^ 2 := pow_pos hε 2
        have h₉ : O.height (g i).1.eps z = 1 - t + (g i).1.eps ^ 2 * O.Q z := rfl
        rw [h₉]
        linarith only [h₆, h₇, h₈, ht.1]

end NLW
