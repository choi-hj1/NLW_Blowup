module

public import NLW.Acoustic.OuterChartRefComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The comparison functions about all packets of a history

Section 4.4, Proposition 4.6 and Section 6.3, (6.9). Exact outgoing solutions which start from a
transition layer on the charts about the packets, in the sense of `OuterChartLayerMatched`, give the
comparison functions on the sphere over the disks of radius `D = ε ^ (-1 / 256)` about the centers
of the packets, and over smaller disks about the points of the packets. The room between the disk of
radius `2 D` and the disk of radius `5 D / 2`, where the solutions start, is used for the reach. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The scale `D` of the packets is large for small `ε`, and it is at most `ε⁻¹`. -/
private theorem scale_bounds {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    {H : SeedTaperHistory hN hΛ aStar d r} (u : H.Index) {K : ℝ} (hK : 0 < K) (hu : u.eps ≤ (K ^ 256)⁻¹) :
    K ≤ u.packetScale ∧ u.packetScale ≤ u.eps⁻¹ := by
  have hε := u.eps_pos
  have hD : 1 ≤ u.packetScale := le_trans (by norm_num) (H.scales u).twenty_le
  have h₁ : u.packetScale ^ 256 = u.eps⁻¹ := by
    rw [SeedTaperIndex.packetScale, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_neg_one]
    norm_num
  constructor
  · refine le_of_pow_le_pow_left₀ (by norm_num : 256 ≠ 0) (by linarith only [hD]) ?_
    rw [h₁]
    exact (le_inv_comm₀ hε (pow_pos hK _)).mp hu
  · rw [← h₁]
    exact le_self_pow₀ hD (by norm_num)

/-- Section 4.4 and Section 6.3, for the charts about all packets of a history and a given exact
outgoing solution on a chart. The order of the constants is that of
`exists_outerChartRef_comparison`: `Rm`, `Cc`, `Cr`, `C₁`, `q`, `p₀` and `Nj` do not depend on the
history. For a transition layer `D` there is `ε₁` such that the following holds for all pairs `u`
with `ε ≤ ε₁` and every packet `l`. Let a solution from `D` on the chart about `l` be given in the
sense of `OuterChartLayerSolution`, with height formula over the disk of radius `15 D / 4`, initial
radius `5 D / 2 - 2` and constants `4 ≤ C ≤ B`, `Q ≤ B`. Then there is a smooth periodic function
`g` on the chart which is equal to this solution near its graph over the disk of radius coordinate
`1 + 2 D`, and which satisfies the bounds of the field `chart_bounds` of `OuterExactOutgoingPieces`
for every disk of a family with radius `R` such that `2 R` plus the slow distance of its center to
the center of the packet `l` is at most `2 D`. The hypotheses on `J`, `α`, `ℓ` and on the height are
those of `exists_outerChartRef_comparison`. -/
theorem exists_outerChartRef_of_solution {N Λ : ℕ} (hNl : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {n₀ : ℕ} {pole : Fin n₀ → UnitSphere}
    {ρ : Fin n₀ → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {M m : ℕ} (hM : M + 7 ≤ m) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∃ Cc ≥ (0 : ℝ), ∃ Cr ≥ (1 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ q p₀ : ℕ,
      ∀ P ≥ p₀, ∀ A : ℕ, ∃ Nj : ℕ,
      ∀ {hN : 0 < N} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas},
      T.inward = H.potential → T.outgoing = H.family.outgoing → H.OuterChartShiftLE T.shift →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n) {ℓ : ℝ}, ∃ ε₁ > (0 : ℝ), ∀ u : H.Index, u.eps ≤ ε₁ →
      ∀ {α J s₀ η : ℝ} {Hs : Angles × Space → ℝ} (hη : 0 < η) {e height : Phys → ℝ},
      u.eps * J = u.radius → (u.eps ^ Nj)⁻¹ ≤ J → |α| ≤ u.eps ^ Nj → |u.eps ^ 2 * ℓ| ≤ 1 →
      s₀ ≤ u.eps ^ 2 * outerChartStart n / 2 → SeedTaperHistory.OuterExactQuietLink T u Hs →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
      (∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps T.shift
          (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∀ (l : Fin (H.packet u).count) {C Q : ℝ} {O : OuterProfile} {Gout G : OuterChartPoint → ℝ}
        {w₀ g₀ : InwardTraceParameters → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
        {p : Fin 2 → OuterChartPoint → ℝ}, 4 ≤ C → C ≤ B → Q ≤ B →
        OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩ (15 / 4 * u.packetScale) B C Q
          (5 / 2 * u.packetScale - 2) 0 O Gout G w₀ g₀ W w p → ∃ g : OuterChartPoint → ℝ,
        ContDiff ℝ ∞ g ∧ OuterChartPeriodic g ∧
        (∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) →
          bootRadius 0 ζ.2.1 ≤ 1 + 2 * u.packetScale → g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G ∧
            OuterChartRefSolution u.eps C₁ (2 / 3 * ζ.1) M q O (outerChartActualFrame N Λ) g w p ζ) ∧
        let Gc : Phys → ℝ := fun z ↦ g (outerChartRefMap u.eps (u.eps * J)
          (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) z)
        ContDiff ℝ ∞ Gc ∧ AcousticPhysicalPeriodic Gc ∧
        ∀ {κ : Type} [Fintype κ] {R : ℝ} {cen : κ → UnitSphere} {k : κ}, 0 < R →
          u.radius * ‖(cen k : Space) - (H.packet u).centers l‖ + 2 * R ≤ 2 * u.packetScale →
        ∀ i, ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
          (ρ i y : Space) ∈ tsupport (outerExactPartition (u.eps * J) R cen (some k)) →
            OuterExactPointBounds .outgoing M Cc (1 / 12 * t) (u.eps ^ P)⁻¹ (u.eps ^ (1 / 2 : ℝ))
              (u.eps ^ (9 / 4 : ℝ)) u.eps (u.eps ^ P) (u.eps ^ A) s₀ Cr u.eps α (u.eps ^ 2 * ℓ) J (outerGlobalClock N)
                (outerExactCapWord .outgoing u.eps J (outerGlobalClock N) height Gc (pole i) (ρ i)
                  (t, (θ, (y : Space)))) := by
  obtain ⟨Rm, hRm, hmain⟩ := exists_outerChartRef_comparison hNl hΛ hnet hM hB
  refine ⟨Rm, hRm, fun n hn ↦ ?_⟩
  obtain ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q, p₀, hmain⟩ := hmain n hn
  refine ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q, p₀, fun P hP A ↦ ?_⟩
  obtain ⟨Nj, hmain⟩ := hmain P hP A
  refine ⟨Nj, fun {hN aStar d r H T} hin hout hshift {J₀} D {ℓ} ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hmain⟩ := hmain hin hout hshift D
  have hK : 0 < 8 * B + 7 := by linarith only [hB]
  refine ⟨min ε₁ ((8 * B + 7) ^ 256)⁻¹, by positivity, ?_⟩
  intro u hu α J s₀ η Hs hη e height hJ hJN hα hL hs₀ hHs hh hhp hrate hheight l C Q O Gout G w₀ g₀ W w p hC hCB hQB hsol
  obtain ⟨hD, hD'⟩ := scale_bounds u hK (hu.trans (min_le_right _ _))
  have hD₀ : 0 < u.packetScale := hK.trans_le hD
  exact hmain u l (hu.trans (min_le_left _ _)) (R := u.packetScale) hη
    hJ hJN hα hL hD₀ hD' (by linarith only [hD, hC, hCB]) (by linarith only [hD₀]) (by linarith only [hD, hC, hCB])
      (by linarith only [hC]) hQB hs₀ hsol hHs hh hhp hrate hheight

/-- The disk of radius coordinate `5 D / 2` about the center of a packet is admissible for the statements `OuterChartLayerMatched` and
`OuterChartLayerMatchedInput` with a constant at most `B ≥ 0`, for `ε ≤ (8 B + 7) ^ (-256)`. -/
theorem outerChartRef_matched_disk {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    {H : SeedTaperHistory hN hΛ aStar d r} (u : H.Index) (l : Fin (H.packet u).count) {B C : ℝ} (hB : 0 ≤ B) (hCB : C ≤ B)
    (hu : u.eps ≤ ((8 * B + 7) ^ 256)⁻¹) : 5 + 4 * C ≤ 5 / 2 * u.packetScale ∧
      ∀ y, bootRadius 0 y < 5 / 2 * u.packetScale → y ∈ outerChartInner (1 / 2) H.outerChartRadiusOf ⟨u, l⟩ := by
  obtain ⟨hD, -⟩ := scale_bounds u (by linarith only [hB] : 0 < 8 * B + 7) hu
  refine ⟨by linarith only [hD, hB, hCB], fun y hy ↦ ?_⟩
  change y.1 ^ 2 + y.2 ^ 2 < (1 / 2 * (5 * u.packetScale)) ^ 2
  have h₀ : 0 ≤ bootRadius 0 y := zero_le_one.trans (one_le_bootRadius 0 y)
  have h₁ : bootRadius 0 y ^ 2 = 1 + (y.1 ^ 2 + y.2 ^ 2) := by
    unfold bootRadius
    rw [Real.sq_sqrt (by unfold planarNormSq; positivity), sub_zero]
    rfl
  have h₂ := pow_lt_pow_left₀ hy h₀ two_ne_zero
  linarith only [h₁, h₂]

/-- Section 4.4 and Section 6.3, for the charts about all packets of a history. The order of the
constants is that of `exists_outerChartRef_comparison`: `Rm`, `Cc`, `Cr`, `C₁`, `q`, `p₀` and `Nj`
do not depend on the history. For a transition layer `D` with exact solutions in the sense of
`OuterChartLayerMatched` with the constant `B`, there is `ε₁` such that for all pairs `u` with `ε ≤
ε₁` and every packet `l` there are a solution from `D` on the chart about `l`, with constants `C`
and `Q` between `0` and `B` and height formula over the disk of radius `15 D / 4`, and a smooth
periodic function `g` on the chart which is equal to this solution near its graph over the disk of
radius coordinate `1 + 2 D`, and which satisfies the bounds of the field `chart_bounds` of
`OuterExactOutgoingPieces` for every disk of a family with radius `R` such that `2 R` plus the slow
distance of its center to the center of the packet `l` is at most `2 D`. This includes the disks of
radius `D` about the centers of the packets and, for `R ≤ D / 2`, those about the points of the
finite set `packets l`, see `SeedTaperHistory.outerChartRef_packet_disk`. The hypotheses on `J`,
`α`, `ℓ` and on the height are those of `exists_outerChartRef_comparison`. -/
theorem exists_outerChartRef_matched {N Λ : ℕ} (hNl : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {n₀ : ℕ} {pole : Fin n₀ → UnitSphere}
    {ρ : Fin n₀ → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {M m : ℕ} (hM : M + 7 ≤ m) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∃ Cc ≥ (0 : ℝ), ∃ Cr ≥ (1 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ q p₀ : ℕ,
      ∀ P ≥ p₀, ∀ A : ℕ, ∃ Nj : ℕ,
      ∀ {hN : 0 < N} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas},
      T.inward = H.potential → T.outgoing = H.family.outgoing → H.OuterChartShiftLE T.shift →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n) {ℓ : ℝ}, OuterChartLayerMatched N Λ (outerChartPacketEnvelope H.family)
        H.outerChartIndex H.outerChartRadiusOf ℓ m B D → ∃ ε₁ > (0 : ℝ), ∀ u : H.Index, u.eps ≤ ε₁ →
      ∀ {α J s₀ η : ℝ} {Hs : Angles × Space → ℝ} (hη : 0 < η) {e height : Phys → ℝ},
      u.eps * J = u.radius → (u.eps ^ Nj)⁻¹ ≤ J → |α| ≤ u.eps ^ Nj → |u.eps ^ 2 * ℓ| ≤ 1 →
      s₀ ≤ u.eps ^ 2 * outerChartStart n / 2 → SeedTaperHistory.OuterExactQuietLink T u Hs →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
      (∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps T.shift
          (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∀ l : Fin (H.packet u).count, ∃ (C Q : ℝ) (O : OuterProfile) (Gout G : OuterChartPoint → ℝ)
        (w₀ g₀ : InwardTraceParameters → ℝ) (W : Set OuterChartPoint) (w : OuterChartPoint → ℝ)
        (p : Fin 2 → OuterChartPoint → ℝ) (g : OuterChartPoint → ℝ),
        (0 ≤ C ∧ C ≤ B ∧ 0 ≤ Q ∧ Q ≤ B) ∧
        OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩ (15 / 4 * u.packetScale) B C Q
          (5 / 2 * u.packetScale - 2) 0 O Gout G w₀ g₀ W w p ∧ ContDiff ℝ ∞ g ∧ OuterChartPeriodic g ∧
        (∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) →
          bootRadius 0 ζ.2.1 ≤ 1 + 2 * u.packetScale → g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G ∧
            OuterChartRefSolution u.eps C₁ (2 / 3 * ζ.1) M q O (outerChartActualFrame N Λ) g w p ζ) ∧
        let Gc : Phys → ℝ := fun z ↦ g (outerChartRefMap u.eps (u.eps * J)
          (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) z)
        ContDiff ℝ ∞ Gc ∧ AcousticPhysicalPeriodic Gc ∧
        ∀ {κ : Type} [Fintype κ] {R : ℝ} {cen : κ → UnitSphere} {k : κ}, 0 < R →
          u.radius * ‖(cen k : Space) - (H.packet u).centers l‖ + 2 * R ≤ 2 * u.packetScale →
        ∀ i, ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
          (ρ i y : Space) ∈ tsupport (outerExactPartition (u.eps * J) R cen (some k)) →
            OuterExactPointBounds .outgoing M Cc (1 / 12 * t) (u.eps ^ P)⁻¹ (u.eps ^ (1 / 2 : ℝ))
              (u.eps ^ (9 / 4 : ℝ)) u.eps (u.eps ^ P) (u.eps ^ A) s₀ Cr u.eps α (u.eps ^ 2 * ℓ) J (outerGlobalClock N)
                (outerExactCapWord .outgoing u.eps J (outerGlobalClock N) height Gc (pole i) (ρ i)
                  (t, (θ, (y : Space)))) := by
  obtain ⟨Rm, hRm, hmain⟩ := exists_outerChartRef_of_solution hNl hΛ hnet hM hB
  refine ⟨Rm, hRm, fun n hn ↦ ?_⟩
  obtain ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q, p₀, hmain⟩ := hmain n hn
  refine ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q, p₀, fun P hP A ↦ ?_⟩
  obtain ⟨Nj, hmain⟩ := hmain P hP A
  refine ⟨Nj, fun {hN aStar d r H T} hin hout hshift {J₀} D {ℓ} hmatch ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hmain⟩ := hmain hin hout hshift D (ℓ := ℓ)
  obtain ⟨C, hC, hCB, ε₂, hε₂, hmatch⟩ := hmatch
  refine ⟨min ε₁ (min ε₂ ((8 * B + 7) ^ 256)⁻¹), by positivity, ?_⟩
  intro u hu α J s₀ η Hs hη e height hJ hJN hα hL hs₀ hHs hh hhp hrate hheight l
  obtain ⟨hρ, hdisk⟩ := outerChartRef_matched_disk u l hB hCB (hu.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Q, hQ, hQB, O, Gout, G, w₀, g₀, W, w, p, hsol⟩ := hmatch ⟨u, l⟩
    (hu.trans ((min_le_right _ _).trans (min_le_left _ _))) (ρ := 5 / 2 * u.packetScale) (o := 0) hρ hdisk
  have hb : 3 / 4 * H.outerChartRadiusOf ⟨u, l⟩ = 15 / 4 * u.packetScale := by
    change 3 / 4 * (5 * u.packetScale) = _
    ring
  rw [hb] at hsol
  obtain ⟨g, h₁⟩ := hmain u (hu.trans (min_le_left _ _)) hη hJ hJN hα hL hs₀ hHs hh hhp hrate hheight l hC hCB hQB hsol
  exact ⟨C, Q, O, Gout, G, w₀, g₀, W, w, p, g, ⟨by linarith only [hC], hCB, hQ, hQB⟩, hsol, h₁⟩

/-- The disks of radius `R ≤ D / 2` about the points of the packets satisfy the condition on the
disks in `exists_outerChartRef_matched`, with the chart of the packet which contains the center. -/
theorem SeedTaperHistory.outerChartRef_packet_disk {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) (l : Fin (H.packet u).count) {x : UnitSphere}
    (hx : x ∈ (H.packet u).packets l) {R : ℝ} (hR : R ≤ u.packetScale / 2) :
    u.radius * ‖(x : Space) - (H.packet u).centers l‖ + 2 * R ≤ 2 * u.packetScale := by
  have hr : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have h₁ : dist x ((H.packet u).centers l) < u.packetScale / u.radius :=
    (H.packet u).geometry.inner_subset l (Finset.mem_coe.mpr hx)
  have h₂ : u.radius * ‖(x : Space) - (H.packet u).centers l‖ < u.packetScale := by
    rw [← dist_eq_norm, mul_comm]
    exact (lt_div_iff₀ hr).mp h₁
  linarith only [h₂, hR]

end NLW
