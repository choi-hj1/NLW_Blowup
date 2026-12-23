module

public import NLW.Acoustic.FinalPhaseBoundsMean
public import NLW.Acoustic.OuterPhaseExpandJoin
import all NLW.Acoustic.OuterPhaseExpandOutMatched
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing charts with a reach constant chosen after the history

Theorem 2 on the charts about the packets. The reach constant of the shrinking disks of a matched
solution may depend on the history and on the chart: the choice of `R₀` and the bounds for `ε` do
not involve it. The mean of the outgoing data is the mean of the inward potential up to a correction
of size `ε³`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- **Matched exact solutions, for every reach constant.** Let `N ≥ 2457600`, `Λ ≥ 4`, and fix the order `j ≥ 6` of
the control and nonnegative constants `Q`, `D`. There are `Rmin ≥ 1` and `σ > 0`, which depend on these data only,
such that for every family of outgoing data with `OuterChartInputBounds`, for all small `ε` depending on the
family, for `R₀ ≥ Rmin` and for every reach constant `C ≥ 0`, the following holds for every solution `G` with
`OuterPhaseExpandMatched` whose data at `ε² R₀` are at most `X₀ ≤ σ ε`. Let `R ≥ 1`, let the point `n` of the sphere
have its chart position in the shrinking disk at a time `ε² R₀ ≤ t ≤ 3/2`, and let the height `κ` of the graph
there be in `[-1/2, 1)`. If the profile `F` agrees near `(0, κ, n)` with `G` at the chart point plus a function `E`,
and if the mean of the outgoing data `I i` plus `E` has a description without waves with an error at most
`1 / (16 c Λ^(7/2))`, then `F` satisfies `OuterPhaseNear` at `(κ, n)` with `c = 491520³` and `M = N`. -/
theorem exists_finalPhaseBounds_matched {N Λ : ℕ} (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {j : ℕ} (hj : 6 ≤ j)
    {Q D : ℝ} (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    ∃ Rmin ≥ (1 : ℝ), ∃ σ > (0 : ℝ), ∀ {P : Type*} {ε : P → ℝ} {I : P → OuterChartInput},
      OuterChartInputBounds ε I → ∃ δ₀ > (0 : ℝ), ∀ R₀ ≥ Rmin, ∀ i : P, ε i < δ₀ → ∀ {C : ℝ}, 0 ≤ C →
      ∀ {O : OuterProfile} {r X₀ : ℝ} {o : ℝ × ℝ} {J : ℕ} {G w : OuterChartPoint → ℝ}
        {p : Fin 2 → OuterChartPoint → ℝ} {Ω : Set OuterChartPoint}, 0 ≤ X₀ → X₀ ≤ σ * ε i →
        OuterPhaseExpandMatched O (outerChartActualFrame N Λ) (ε i) ((Λ : ℝ) / ((10 * N : ℕ) : ℝ)) C R₀ r Q D
          X₀ o j J G (outerChartPhysical N Λ (ε i) (I i)) w p Ω →
        ∀ {R : ℝ}, 1 ≤ R → ∀ (c₀ n : UnitSphere) (θ : Angles), ∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
          frameProjection c₀ (R • (n : Space)) ∈ slowDisk C (ε i) R₀ r o t →
          let z := outerPhaseExpandOutPoint N Λ R (ε i) c₀ θ
          let κ := O.height (ε i) (z (0, t, (n : Space)))
          κ ∈ Ico (-(1 / 2) : ℝ) 1 → ∀ (F E : Profile → ℝ) (η : ℝ) (w' : AngularIndex N → OuterPhaseWave),
            0 ≤ η → η ≤ 1 / (16 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) →
            OuterPhaseLeading R (ε i) η 0 0 ∅ w'
              (fun q ↦ (I i).mean (frameProjection c₀ (R • q.2.2)) + E q) κ n →
            (F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ G (z q) + E q) →
            OuterPhaseNear (AngularIndex N) R (ε i) outerPhaseExpandConst Λ N F κ n := by
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hc₀ : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  set T := 1 / (16 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  obtain ⟨Rmin, hRmin, σ, hσ, hsmall⟩ := exists_diffConst_le N Λ j hQ hD (half_pos hT₀)
  refine ⟨Rmin, hRmin, σ, hσ, ?_⟩
  intro P ε I h
  obtain ⟨δ₀, hδ₀, hreg⟩ := exists_outerPhaseExpand_outgoing_profile h hN hΛ
  refine ⟨δ₀, hδ₀, ?_⟩
  intro R₀ hR₀ i hi C hC O r X₀ o J G w p Ω hX₀ hXσ hm R hR c₀ n θ t ht hn z κ hκ F E η w' hη hη₁ hE hF
  obtain ⟨hε, hε₁⟩ := h.small i
  have hjet := hm.jet hj (by omega) (by omega) hR hε hε₁ (hRmin.trans hR₀) hC hQ hD hX₀ c₀ n θ ht hn
  have hK := hsmall R₀ hR₀ (ε i) X₀ ((div_le_iff₀ hε).mpr hXσ)
  set K := outerPhaseExpandDiffConst N Λ j Q D R₀ (ε i) X₀
  have hlead := (hjet.mono (c₁ := ε i * (T / 2)) (c₂ := T / 2) (mul_le_mul_of_nonneg_left hK hε.le)
    hK).leading (w := w') hR hε.le hε₁ hT₀.le
  have hsum := hE.add hlead
  rw [add_zero] at hsum
  refine hreg i hi hR c₀ θ κ hκ n F (fun q ↦ E q + (G (z q) - outerChartPhysical N Λ (ε i) (I i) (z q)))
    (η + T) w' (add_nonneg hη hT₀.le) ?_ (hsum.congr (Filter.Eventually.of_forall fun q ↦ ?_))
      (hF.trans (Filter.Eventually.of_forall fun q ↦ ?_))
  · have h₁ : T + T = 1 / (8 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
      rw [hT]
      field_simp
      norm_num
    exact (add_le_add hη₁ le_rfl).trans_eq h₁
  · exact (add_assoc _ _ _).symm
  · change G (z q) + E q = outerChartPhysical N Λ (ε i) (I i) (z q) +
      (E q + (G (z q) - outerChartPhysical N Λ (ε i) (I i) (z q)))
    ring

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- The reference at the point `(κ, θ, n)`, for angles `θ` of the period `2 π`, is an exact outgoing solution on the chart
about a packet `g i` of `u`. The conditions are:

* the distance of `n` to the center of the chart is at most `4 D / J`, and `J n` is in the open hemisphere of the chart;
* the envelope of the outgoing data `I i` is the one of the packet; their mean is twice differentiable at the position of
  `n` and near it equal to the mean of the history plus `ε³ μ i`;
* a solution `G` satisfies `OuterPhaseExpandMatched` for some reach constant `C ≥ 0`, with the order `j` and the constant `Q` of
  the control, the bound `D` of the graphs and data at `ε² R₀` at most `ε³`;
* the position of `n` is in the shrinking disk at a time `ε² R₀ ≤ t ≤ 3/2`, and `κ` is the height of the graph there;
* on the orbit of the clock and at the unit directions near the point, the reference is `G` at the chart point.

This is a definition, not an assertion. -/
@[expose] def FinalPhaseBoundsChartData {P : Type*} (I : P → OuterChartInput) (g : P → H.OuterChartPackets)
    (μ : P → ℝ × ℝ → ℝ) (j : ℕ) (Q D R₀ : ℝ) (u : H.Index) (ref : Phys → ℝ) (θ : Angles) (κ : ℝ) (n : UnitSphere) :
    Prop :=
  ∃ i : P, (g i).1 = u ∧
    let v := (g i).1
    let c₀ := (H.packet v).centers (g i).2
    let y₀ := frameProjection c₀ (v.radius • (n : Space))
    let z := outerPhaseExpandOutPoint N Λ v.radius v.eps c₀ θ
    dist (n : Space) (c₀ : Space) ≤ 4 * v.packetScale / v.radius ∧
    v.radius • (n : Space) ∈ frameChartHemisphere c₀ v.radius ∧
    (I i).lam = (H.packet v).envelope (g i).2 ∧ ContDiffAt ℝ 2 (I i).mean y₀ ∧
    ((I i).mean =ᶠ[𝓝 y₀] fun y ↦ H.outerChartMean (H.outerChartIndex (g i)) y + v.eps ^ 3 * μ i y) ∧
    ∃ (O : OuterProfile) (C ρ : ℝ) (o : ℝ × ℝ) (J : ℕ) (G w : OuterChartPoint → ℝ)
      (p : Fin 2 → OuterChartPoint → ℝ) (Ω : Set OuterChartPoint) (t : ℝ), 0 ≤ C ∧
      OuterPhaseExpandMatched O (outerChartActualFrame N Λ) v.eps ((Λ : ℝ) / ((10 * N : ℕ) : ℝ)) C R₀ ρ Q D
        (v.eps ^ 3) o j J G (outerChartPhysical N Λ v.eps (I i)) w p Ω ∧
      t ∈ Icc (v.eps ^ 2 * R₀) (3 / 2) ∧ y₀ ∈ slowDisk C v.eps R₀ ρ o t ∧
      κ = O.height v.eps (z (0, t, (n : Space))) ∧
      ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
        rayGeomSlice (v.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q = G (z q)

/-- The conditions `FinalPhaseBoundsChartData` at a point whose direction is not in the set `𝒪`. This is a definition,
not an assertion. -/
@[expose] def FinalPhaseBoundsChartAt {P : Type*} (I : P → OuterChartInput) (g : P → H.OuterChartPackets)
    (μ : P → ℝ × ℝ → ℝ) (j : ℕ) (Q D R₀ : ℝ) (u : H.Index) (ref : Phys → ℝ) (θ : Angles) (κ : ℝ) (n : UnitSphere) :
    Prop :=
  n ∉ outerSlowCenters (H.packet u) ∧ H.FinalPhaseBoundsChartData I g μ j Q D R₀ u ref θ κ n

end SeedTaperHistory

/-- **The chart region for a history.** Let `N ≥ 2457600`, `Λ ≥ 4`, and fix the order `j ≥ 6` of the control and
nonnegative constants `Q`, `D`. There is `Rmin ≥ 1`, which depends on these data only, such that the following holds for
every history, every family `I` of outgoing data with `OuterChartInputBounds` whose index `i` stands for the chart about
the packet `g i`, every family `μ` of smooth functions with uniformly bounded derivatives, for all small `ε` depending on
the history and the families, and for `R₀ ≥ Rmin`. Let `U` be twice differentiable at the point and close to a
reference which satisfies `FinalPhaseBoundsChartData` there, with a height `κ` in `[-1/2, 1)`. Then `U`, with angles of
the period `2 π`, satisfies `OuterPhaseNear` on the orbit of the clock with `c = 491520³` and `M = N`. -/
theorem exists_finalPhaseBounds_chartData {N Λ : ℕ} (hN' : 2457600 ≤ N) {hN : 0 < N} {hΛ : 4 ≤ Λ} {j : ℕ}
    (hj : 6 ≤ j) {Q D : ℝ} (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    ∃ Rmin ≥ (1 : ℝ), ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
      {P : Type*} {I : P → OuterChartInput} (g : P → H.OuterChartPackets) {μ : P → ℝ × ℝ → ℝ},
      OuterChartInputBounds (fun i ↦ (g i).1.eps) I → (∀ i, ContDiff ℝ ∞ (μ i)) →
      (∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) →
      ∃ δ₀ > (0 : ℝ), ∀ R₀ ≥ Rmin, ∀ u : H.Index, u.eps < δ₀ →
        ∀ {U ref : Phys → ℝ} {θ : Angles} {κ : ℝ} {n : UnitSphere}, κ ∈ Ico (-(1 / 2) : ℝ) 1 →
          ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
          OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
          H.FinalPhaseBoundsChartData I g μ j Q D R₀ u ref θ κ n →
          OuterPhaseNear (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N
            (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U)) κ n := by
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛR _
  have hc : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  obtain ⟨Rmin, hRmin, σ, hσ, hmatched⟩ := exists_finalPhaseBounds_matched hN' hΛ hj hQ hD
  refine ⟨Rmin, hRmin, ?_⟩
  intro aStar d r H P I g μ hI hμ hμb
  obtain ⟨δ₁, hδ₁, hreg⟩ := hmatched hI
  obtain ⟨B, hB, δ₂, hδ₂, hmean⟩ := H.exists_finalPhaseBounds_mean_leading (ι := AngularIndex N) g hμ hμb
  set T := 1 / (16 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  set q₀ := T / (B + 48) with hq₀
  have hq : 0 < q₀ := by positivity
  refine ⟨min (min δ₁ σ) (min δ₂ (q₀ ^ 2)), by positivity, ?_⟩
  intro R₀ hR₀ u hu U ref θ κ n hκ hU hclose hchart
  obtain ⟨i, rfl, -, hhem, -, hm₂, hme, O, C, ρ, o, J, G, w, p, Ω, t, hC, hm, ht, hn, rfl, href⟩ := hchart
  have hε : 0 < (g i).1.eps := (g i).1.eps_pos
  have hε₁ : (g i).1.eps ≤ 1 := (H.scales (g i).1).eps_le_one
  have hroot : (g i).1.eps ^ (1 / 2 : ℝ) ≤ q₀ := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨hq.le, (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le⟩
  have hroot₀ : 0 ≤ (g i).1.eps ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε.le _
  have hε₃ : (g i).1.eps ^ 3 ≤ (g i).1.eps ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  -- The data at `ε² R₀` are at most `σ ε`.
  have hdata : (g i).1.eps ^ 3 ≤ σ * (g i).1.eps := by
    have h₁ : (g i).1.eps ≤ σ := (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    calc (g i).1.eps ^ 3 = (g i).1.eps * (g i).1.eps * (g i).1.eps := by ring
      _ ≤ 1 * σ * (g i).1.eps := by gcongr
      _ = _ := by ring
  let w' : AngularIndex N → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  have hlead := hclose.leading (ι := AngularIndex N) (N := N) w' hN hε hε₁ hU
  have hsum := (hmean i (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))) n (I i).mean hhem hm₂ hme _
    w').add hlead
  rw [add_zero] at hsum
  have hη : B * (g i).1.eps ^ (1 / 2 : ℝ) + 48 * (g i).1.eps ^ 3 ≤ T := by
    calc _ ≤ B * (g i).1.eps ^ (1 / 2 : ℝ) + 48 * (g i).1.eps ^ (1 / 2 : ℝ) := by gcongr
      _ = (B + 48) * (g i).1.eps ^ (1 / 2 : ℝ) := by ring
      _ ≤ (B + 48) * q₀ := by gcongr
      _ = T := by
        rw [hq₀]
        field_simp
  have hJ : 1 ≤ (g i).1.radius := (H.packet (g i).1).radius_ge_one
  have hnear := hreg R₀ hR₀ i (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hC (by positivity) hdata hm hJ _
    n θ t ht hn hκ
    (fun q ↦ G (outerPhaseExpandOutPoint N Λ (g i).1.radius (g i).1.eps ((H.packet (g i).1).centers (g i).2) θ q) +
      (rayGeomSlice ((g i).1.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U) q -
        rayGeomSlice ((g i).1.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q)) _ _ w' (by positivity) hη hsum
    (Filter.Eventually.of_forall fun q ↦ rfl)
  exact (hnear.outerPhaseExpand_transfer hU href).1

end NLW
