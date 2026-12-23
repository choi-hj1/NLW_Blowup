module

public import NLW.Acoustic.FinalPhaseBoundsChart
public import NLW.Acoustic.OuterPhaseExpandStrict
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase bounds of the exact phase from its references

Theorem 2, (2.7), (2.8) and (2.9), for a function which is close to a reference in each region. The
chart references are those of the actual histories: their reach constant may depend on the history,
and the mean of their data differs from the mean of the inward potential by a term of size `ε³`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- **The bounds `RayPhaseBounds` and the strict far bounds for a function close to its
references.** The closeness and the properties of the references are hypotheses, and (2.11) is not
part of the statement. Let `W` be the normed space of the tangential variables of the layer. There
is a numerical `Λ₀` such that the following holds for `N ≥ 56033280` and `Λ ≥ Λ₀`. Fix the order `j
≥ 6` and nonnegative constants `Q`, `D` of the matched outgoing solutions; then there is `Rmin ≥ 1`.
Fix `R₀ ≥ Rmin`, the start `Rs ≥ 1` and the constants `Cs ≥ 0`, `Γ₁ > 0` of the slow solutions and
the constants `A ≥ 0`, `c₁ ≥ 1`, `Γ₀ > 0`, `Υ ≥ 0` of the layer; then there is `c₀ > 0`, and `0 < c'
≤ c₀` is arbitrary. None of these depends on a history. For every history with `d ≥ 60` and `ℓ > 0`,
every family `I` of outgoing data with `OuterChartInputBounds` on charts about its packets, every
family `μ` of smooth functions with uniformly bounded derivatives, and all small `ε` depending on
them, let `U` be a function of the height, of angles of the period one and of the position.
Hypotheses: `U` is twice differentiable at the unit directions for `-1/4 ≤ κ ≤ K`; for `1 + ε^(1/8)
≤ κ ≤ K` it is close to the tapered inward potential; and at every point with `-1/4 ≤ κ < 1 +
ε^(1/8)` it is close to a reference which there satisfies `OuterPhaseExpandLayerAt`,
`OuterPhaseExpandSlowAt` or `FinalPhaseBoundsChartAt`. Then `U`, with angles of the period `2 π`,
satisfies `RayPhaseBounds` with the numerical constant `40 c³`, `c = 491520³`, and the constant `c'`
in the sign of `R_κ` on `𝒪`, and for `2 ≤ κ ≤ K` the strict inequalities `-2 / κ² < R_κ < -1 / (2
κ²)` hold. -/
theorem exists_finalPhaseBounds_of_references (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}, 56033280 ≤ N → Λ₀ ≤ Λ →
      ∀ {j : ℕ} {Q D : ℝ}, 6 ≤ j → 0 ≤ Q → 0 ≤ D → ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin,
        ∀ {Cs Rs Γ₁ A c₁ Γ₀ Υ : ℝ}, 0 ≤ Cs → 1 ≤ Rs → 0 < Γ₁ → 0 ≤ A → 1 ≤ c₁ → 0 < Γ₀ → 0 ≤ Υ →
          ∃ c₀ > (0 : ℝ),
          ∀ c' > (0 : ℝ), c' ≤ c₀ →
          ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 60 ≤ d → 0 < seedTaperEll N Λ aStar →
            ∀ {P : Type*} {I : P → OuterChartInput} (g : P → H.OuterChartPackets) {μ : P → ℝ × ℝ → ℝ},
              OuterChartInputBounds (fun i ↦ (g i).1.eps) I → (∀ i, ContDiff ℝ ∞ (μ i)) →
              (∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) →
              ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ → ∀ U : Phys → ℝ,
                (∀ (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                  ContDiffAt ℝ 2 U (κ, (θ, (n : Space)))) →
                (∀ (θ : Angles), ∀ κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                  OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) →
                (∀ (θ : Angles), ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
                  ∃ ref : Phys → ℝ,
                    OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
                      (H.OuterPhaseExpandLayerAt W A c₁ Γ₀ Υ u ref θ κ n ∨
                        OuterPhaseExpandSlowAt u.eps u.radius Cs Rs Γ₁ ref θ κ n ∨
                        H.FinalPhaseBoundsChartAt I g μ j Q D R₀ u ref θ κ n)) →
                let rate := u.eps⁻¹ • seedTaperRates N
                RayPhaseBounds u.radius (radialCut u.eps) u.eps Λ d (outerPhaseConstant outerPhaseExpandConst) c'
                    rate (raySeedCenter (H.packet u)) (outerPhaseExpandSeed U) ∧
                  ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) (radialCut u.eps), ∀ n : UnitSphere,
                    let R := phaseGraphRadial (rayGeomSlice rate θ (outerPhaseExpandSeed U))
                    (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R (0, κ, (n : Space)) (0, 1, 0) ∧
                      fderiv ℝ R (0, κ, (n : Space)) (0, 1, 0) < -(1 / (2 * κ ^ 2)) := by
  obtain ⟨Λ₁, hΛ₁, hregions⟩ := exists_rayPhaseBounds_of_regions
  obtain ⟨Λ₂, hΛ₂, hfar⟩ := exists_outerPhaseExpand_far_strict
  refine ⟨max Λ₁ Λ₂, hΛ₁.trans (le_max_left _ _), ?_⟩
  intro N Λ hN hΛ hN' hΛ' j Q D hj hQ hD
  obtain ⟨R₁, hR₁, hchart⟩ := exists_finalPhaseBounds_chartData (hN := hN) (hΛ := hΛ)
    ((by norm_num : 2457600 ≤ 56033280).trans hN') hj hQ hD
  refine ⟨max R₁ (D + 1), hR₁.trans (le_max_left _ _), ?_⟩
  intro R₀ hR₀' Cs Rs Γ₁ A c₁ Γ₀ Υ hCs hRs hΓ₁ hA hc₁ hΓ₀ hΥ
  have hR₀ : R₁ ≤ R₀ := (le_max_left _ _).trans hR₀'
  have hRD : D + 1 ≤ R₀ := (le_max_right _ _).trans hR₀'
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛR _
  have hc : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  set τ := Γ₀ / (Γ₀ + Υ) with hτ
  have hτ₀ : 0 < τ := by positivity
  refine ⟨min (1 / 16) (min (Γ₁ / 12) (τ / 2)), by positivity, ?_⟩
  intro c' hc'₀ hc' aStar d r H hd hℓ P I g μ hI hμ hμb
  have hc₁₆ : c' ≤ 1 / 16 := hc'.trans (min_le_left _ _)
  have hcΓ : c' ≤ Γ₁ / 12 := hc'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcτ : c' ≤ τ / 2 := hc'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ₁, hδ₁, h₁⟩ := hregions H hN' ((le_max_left _ _).trans hΛ') hd hℓ
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_outerPhaseExpand_slowRegion hN (by omega : 1 ≤ Λ) hCs hRs hΓ₁
  obtain ⟨δ₃, hδ₃, h₃⟩ := H.exists_outerPhaseExpand_layerRegion (Υ := Υ) hN' hd hℓ hA hc₁ hΓ₀ hΥ
  obtain ⟨δ₄, hδ₄, h₄⟩ := hchart H g hI hμ hμb
  obtain ⟨δ₆, hδ₆, h₆⟩ := hfar H hN' ((le_max_right _ _).trans hΛ') hd hℓ
  set T := 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  set T' := 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT'
  have hT'₀ : 0 < T' := by positivity
  obtain ⟨δ₅, hδ₅, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨min (min (min δ₁ δ₂) δ₆) (min (min δ₃ δ₄) (min (min (T / 48) (T' / 48)) δ₅)),
    lt_min (lt_min (lt_min hδ₁ hδ₂) hδ₆) (lt_min (lt_min hδ₃ hδ₄) (lt_min (by positivity) hδ₅)), ?_⟩
  intro u hu U hU hupper hlower rate
  have hu₁ := hu.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu₂ := hu.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₆ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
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
  have hsign {a : ℝ} (ha : c' ≤ a) : -(a * u.eps ^ 2) ≤ -(c' * u.eps ^ 2) :=
    neg_le_neg (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  -- Above the layer: the error is `48 ε³`, also relative to `κ⁻²`.
  have hup (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps)) (n : UnitSphere) :
      OuterPhaseLeading u.radius u.eps (48 * u.eps ^ 3) 0 0 ∅ w'
        (fun q ↦ rayGeomSlice rate θ (outerPhaseExpandSeed U) q - rayGeomSlice rate θ (H.tapered u) q) κ n := by
    have hκ' : κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps) := ⟨by linarith only [hκ.1, hp₀], hκ.2⟩
    have hl := (hupper ((2 * Real.pi)⁻¹ • θ) κ hκ n).leading w' hN hε hε₁ (hreg θ hκ' n)
    rwa [H.rayGeomSlice_outerPhaseExpandTapered] at hl
  have hfarη {κ : ℝ} (hκ₂ : 2 ≤ κ) (hκK : κ ≤ radialCut u.eps) :
      48 * u.eps ^ 3 ≤ 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) := by
    have hκ₀ : 0 < κ := two_pos.trans_le hκ₂
    have hεK : u.eps * radialCut u.eps ≤ 1 := by
      unfold radialCut
      calc _ = u.eps ^ (1 : ℝ) * u.eps ^ (-(1 : ℝ) / 32) := by rw [Real.rpow_one]
        _ = u.eps ^ (1 + -(1 : ℝ) / 32) := (Real.rpow_add hε _ _).symm
        _ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
    have hεκ : (u.eps * κ) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_left hκK hε.le).trans hεK)
    have h₅ : 48 * u.eps ^ 3 * κ ^ 2 ≤ T' := by
      calc _ = 48 * u.eps * (u.eps * κ) ^ 2 := by ring
        _ ≤ 48 * u.eps * 1 := mul_le_mul_of_nonneg_left hεκ (by positivity)
        _ ≤ T' := by linarith only [huT']
    have h₆ : 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) = T' / κ ^ 2 := by
      rw [hT', div_div]
    rw [h₆, le_div_iff₀ (by positivity)]
    exact h₅
  constructor
  · refine h₁ u hu₁ (outerPhaseExpandSeed U) c' hc'₀ hc₁₆
      (fun θ κ hκ n ↦ contDiffAt_outerPhaseExpandSeed (hreg θ hκ n)) (fun θ κ hκ n ↦ ?_) (fun θ κ hκ n ↦ ?_)
    · exact ⟨_, 48 * u.eps ^ 3, w', by positivity, by linarith only [hε₃, huT], fun hκ₂ ↦ hfarη hκ₂ hκ.2,
        hup θ hκ n, Filter.Eventually.of_forall fun q ↦ (add_sub_cancel _ _).symm⟩
    · have hκ' : κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps) := ⟨hκ.1, by linarith only [hκ.2, hp₁, hK₂]⟩
      obtain ⟨ref, hclose, hlay | hslow | ⟨hnot, hch⟩⟩ := hlower θ κ hκ n
      · obtain ⟨hs, h, M, b₀, e, hh, hM, hb, href, hcenter⟩ := hlay
        have h₅ := h₃ u hu₃ hs hκ.2 (hreg θ hκ' n) hclose hh hM hb href
        refine ⟨h₅.1, fun hn ↦ ?_⟩
        obtain ⟨Γ, u₀, hΓ, hu₀, hu₀', hb₂⟩ := hcenter hn
        refine (h₅.2 hn hΓ hu₀ hu₀' hb₂).trans (neg_le_neg ?_)
        calc c' * u.eps ^ 2 ≤ c' * 1 := mul_le_mul_of_nonneg_left hsq hc'₀.le
          _ ≤ 1 / 2 * τ := by linarith only [hcτ]
      · obtain ⟨a₀, ℓ, b, Γ, k, m, D', Ri, Gi, V, P', hsol, hbd, hk, hm, hD', hn, hΓ, hcΓ', ht, ht', href⟩ := hslow
        have h₅ := h₂ hε hu₂ (hreg θ hκ' n) hclose hsol hbd hk hm hD' hn hΓ hcΓ' ht ht' href
        exact ⟨h₅.1, fun _ ↦ h₅.2.trans (hsign hcΓ)⟩
      · -- The graphs of the chart stay below `κ = 1`, since `t ≥ ε² R₀` and `Q ≤ D < R₀`.
        have hκ₁ : κ < 1 := by
          obtain ⟨i, rfl, -, -, -, -, -, O, C, ρ, o, J, G, w, p, Ω, t, -, hm, ht, hn, rfl, -⟩ := id hch
          set z := outerPhaseExpandOutPoint N Λ (g i).1.radius (g i).1.eps
            ((H.packet (g i).1).centers (g i).2) θ (0, t, (n : Space)) with hz
          have h₅ : |O.Q z| ≤ D := ((hm.height t ht z.2 hn).2 [] (Nat.zero_le _)).1
          have h₇ : (g i).1.eps ^ 2 * O.Q z ≤ (g i).1.eps ^ 2 * D :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₅) (sq_nonneg _)
          have h₈ : (g i).1.eps ^ 2 * (D + 1) ≤ (g i).1.eps ^ 2 * R₀ :=
            mul_le_mul_of_nonneg_left hRD (sq_nonneg _)
          have h₉ : 0 < (g i).1.eps ^ 2 := pow_pos hε 2
          have h₁₀ : O.height (g i).1.eps z = 1 - t + (g i).1.eps ^ 2 * O.Q z := rfl
          rw [h₁₀]
          linarith only [h₇, h₈, h₉, ht.1]
        exact ⟨h₄ R₀ hR₀ u hu₄ ⟨by linarith only [hκ.1], hκ₁⟩ (hreg θ hκ' n) hclose hch, fun h ↦ absurd h hnot⟩
  · refine h₆ u hu₆ (outerPhaseExpandSeed U) fun θ κ hκ n ↦ ?_
    have hκ' : κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps) := ⟨by linarith only [hκ.1, hp₁], hκ.2⟩
    exact ⟨_, 48 * u.eps ^ 3, w', by positivity, hfarη hκ.1 hκ.2, hup θ hκ' n,
      Filter.Eventually.of_forall fun q ↦ (add_sub_cancel _ _).symm⟩

end NLW
