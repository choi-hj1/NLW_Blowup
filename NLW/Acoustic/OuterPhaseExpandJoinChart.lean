module

public import NLW.Acoustic.OuterPhaseExpandClose
public import NLW.Acoustic.OuterPhaseExpandMean
public import NLW.Acoustic.OuterPhaseExpandOutMatched
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact phase on the outgoing charts

Theorem 2. On the charts about the packets the reference of the exact phase for `κ < 1` is a matched
exact outgoing solution, and the mean of the outgoing data is the mean of the inward potential of
the history at `κ = 1`. The theorem assumes both.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

namespace SeedTaperHistory

/-- **The outgoing charts of Theorem 2 for a history.** Let `N ≥ 2457600`, `Λ ≥ 4`, and fix the
order `j ≥ 6` of the control and nonnegative constants `C`, `Q`, `D`. There are `Rmin ≥ 1` and `σ >
0`, which depend on these data only, such that the following holds for every history, every family
of outgoing data `I` with `OuterChartInputBounds` whose index `i` stands for the chart about the
packet `g i`, for all small `ε` depending on the history and the family, and for `R₀ ≥ Rmin`. Let
`G` be an exact solution with `OuterPhaseExpandMatched` whose data at `ε² R₀` are at most `X₀ ≤ σ
ε`; let the chart position of `n` be in the shrinking disk at a time `ε² R₀ ≤ t ≤ 3/2`, with `J n`
in the open hemisphere of the chart and the height `κ` of the graph there in `[-1/2, 1)`; and let
the mean of `I i` be twice differentiable at this position and equal to the mean of the history near
it. Let `U` be twice differentiable at the point and close to `ref`, where `ref`, on the orbit of
the clock and at the unit directions near the point, is `G` at the chart point. Then `U` satisfies
`OuterPhaseNear` on the orbit with `c = 491520³` and `M = N`. -/
theorem exists_outerPhaseExpand_chartRegion {N Λ : ℕ} (hN' : 2457600 ≤ N) {hN : 0 < N} {hΛ : 4 ≤ Λ} {j : ℕ}
    (hj : 6 ≤ j) {C Q D : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    ∃ Rmin ≥ (1 : ℝ), ∃ σ > (0 : ℝ), ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
      {P : Type*} {I : P → OuterChartInput} (g : P → H.OuterChartPackets),
      OuterChartInputBounds (fun i ↦ (g i).1.eps) I → ∃ δ₀ > (0 : ℝ), ∀ R₀ ≥ Rmin, ∀ i : P, (g i).1.eps < δ₀ →
        let u := (g i).1
        let c₀ := (H.packet u).centers (g i).2
        ∀ {O : OuterProfile} {ρ X₀ : ℝ} {o : ℝ × ℝ} {J : ℕ} {G w : OuterChartPoint → ℝ}
          {p : Fin 2 → OuterChartPoint → ℝ} {Ω : Set OuterChartPoint}, 0 ≤ X₀ → X₀ ≤ σ * u.eps →
          OuterPhaseExpandMatched O (outerChartActualFrame N Λ) u.eps ((Λ : ℝ) / ((10 * N : ℕ) : ℝ)) C R₀ ρ Q D
            X₀ o j J G (outerChartPhysical N Λ u.eps (I i)) w p Ω →
          ∀ {n : UnitSphere} {θ : Angles}, ∀ t ∈ Icc (u.eps ^ 2 * R₀) (3 / 2),
            frameProjection c₀ (u.radius • (n : Space)) ∈ slowDisk C u.eps R₀ ρ o t →
            u.radius • (n : Space) ∈ frameChartHemisphere c₀ u.radius →
            ContDiffAt ℝ 2 (I i).mean (frameProjection c₀ (u.radius • (n : Space))) →
            (I i).mean =ᶠ[𝓝 (frameProjection c₀ (u.radius • (n : Space)))]
              H.outerChartMean (H.outerChartIndex (g i)) →
            let z := outerPhaseExpandOutPoint N Λ u.radius u.eps c₀ θ
            let κ := O.height u.eps (z (0, t, (n : Space)))
            κ ∈ Ico (-(1 / 2) : ℝ) 1 → ∀ {U ref : Phys → ℝ},
              ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
              OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
              (∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
                rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q = G (z q)) →
              OuterPhaseNear (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N
                (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U)) κ n := by
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛR _
  have hc : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  obtain ⟨Rmin, hRmin, σ, hσ, hmatched⟩ := exists_outerPhaseExpand_outgoing_matched hN' hΛ hj hC hQ hD
  refine ⟨Rmin, hRmin, σ, hσ, ?_⟩
  intro aStar d r H P I g hI
  obtain ⟨δ₁, hδ₁, hreg⟩ := hmatched hI
  obtain ⟨B, hB, δ₂, hδ₂, hmean⟩ := H.exists_outerPhaseExpand_mean_leading (ι := AngularIndex N)
  set T := 1 / (16 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  set q₀ := T / (B + 48) with hq₀
  have hq : 0 < q₀ := by positivity
  refine ⟨min δ₁ (min δ₂ (q₀ ^ 2)), by positivity, ?_⟩
  intro R₀ hR₀ i hi u c₀ O ρ X₀ o J G w p Ω hX₀ hX₁ hm n θ t ht hn hhem hμ hμe z κ hκ U ref hU hclose href
  have hε : 0 < u.eps := u.eps_pos
  have hε₁ : u.eps ≤ 1 := (H.scales u).eps_le_one
  have hroot : u.eps ^ (1 / 2 : ℝ) ≤ q₀ := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr
      ⟨hq.le, (hi.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le⟩
  have hroot₀ : 0 ≤ u.eps ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε.le _
  have hε₃ : u.eps ^ 3 ≤ u.eps ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  let w' : AngularIndex N → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  have hlead := hclose.leading (ι := AngularIndex N) (N := N) w' hN hε hε₁ hU
  have hsum := (hmean (g i) (hi.trans_le ((min_le_right _ _).trans (min_le_left _ _))) n (I i).mean hhem hμ hμe κ
    w').add hlead
  rw [add_zero] at hsum
  have hη : B * u.eps ^ (1 / 2 : ℝ) + 48 * u.eps ^ 3 ≤ T := by
    calc _ ≤ B * u.eps ^ (1 / 2 : ℝ) + 48 * u.eps ^ (1 / 2 : ℝ) := by gcongr
      _ = (B + 48) * u.eps ^ (1 / 2 : ℝ) := by ring
      _ ≤ (B + 48) * q₀ := by gcongr
      _ = T := by
        rw [hq₀]
        field_simp
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hnear := hreg R₀ hR₀ i (hi.trans_le (min_le_left _ _)) hX₀ hX₁ hm hJ c₀ n θ t ht hn hκ
    (fun q ↦ G (z q) + (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U) q -
      rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q)) _ _ w' (by positivity) hη hsum
    (Filter.Eventually.of_forall fun q ↦ rfl)
  exact (hnear.outerPhaseExpand_transfer hU href).1

end SeedTaperHistory

end NLW
