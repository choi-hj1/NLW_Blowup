module

public import NLW.Acoustic.OuterChartRefActual
public import NLW.Acoustic.OuterChartRefLayer
public import NLW.Acoustic.OuterChartRefMean
public import NLW.Acoustic.OuterChartRefPieces
public import NLW.Acoustic.OuterChartDataHistoryExact
import NLW.Acoustic.OuterChartBootMatched
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart solutions of a history as references of the comparison

Section 4.4, Proposition 4.6 and Section 6.3, (6.9). For an actual inward history, the exact
outgoing solution about a packet, started from a transition layer, gives the smooth comparison
function of this chart on the sphere, with the bounds of the field `chart_bounds` of
`OuterExactOutgoingPieces`, under the hypotheses of `exists_outerChartRef_comparison`. -/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The slow coordinates of a direction with chord at most `2 R` have radius coordinate at most
`1 + 2 R`. -/
private theorem radius_le {R : ℝ} (hR : 0 ≤ R) {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ (2 * R) ^ 2) :
    bootRadius 0 z ≤ 1 + 2 * R := by
  unfold bootRadius
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [sub_zero]
  change 1 + (z.1 ^ 2 + z.2 ^ 2) ≤ _
  linarith only [hz, hR]

/-- A point with radius coordinate at most `r'` about the origin is in the disk of every larger
radius. -/
private theorem mem_disk_of_radius {r' b : ℝ} (hb : r' ≤ b) {z : ℝ × ℝ} (hz : bootRadius 0 z ≤ r') :
    z ∈ outerChartDisk b := by
  have h₀ : 0 ≤ bootRadius 0 z := zero_le_one.trans (one_le_bootRadius 0 z)
  have h₁ : bootRadius 0 z ^ 2 = 1 + (z.1 ^ 2 + z.2 ^ 2) := by
    unfold bootRadius
    rw [Real.sq_sqrt (by unfold planarNormSq; positivity), sub_zero]
    rfl
  have h₂ := pow_le_pow_left₀ h₀ (hz.trans hb) 2
  change z.1 ^ 2 + z.2 ^ 2 < b ^ 2
  linarith only [h₁, h₂]

/-- Section 4.4 and Section 6.3, Proposition 4.6 and (6.9), for the actual inward histories. The
order of the constants: the numbers `N`, `Λ`; the net of caps; the order `M` of the comparison and
the order `m ≥ M + 7` of the control; the constant `B` of the solutions; the lower bound `Rm` for
the initial radius `R₀ = n + 2`; the constants `Cc` and `Cr`, and `C₁`, `q`, `p₀`; the radius `ε ^
P` and the residual `ε ^ A`; `Nj`. These do not depend on the history, in particular not on its
stage. Then come the history `H`, the traces `T` with its inward potential, the outgoing primitive
of the packets and a constant `c₀` as in (4.8), the transition layer `D`, and the bound `ε₁`.

For the packet `l` of the pair `u`, let an exact outgoing solution start from `D` on the disks about
the center of the packet with initial radius `ρ₀`, `1 + 2 R + 4 C < ρ₀`, with the constant `B` for
its profile and `Q ≤ B`. Its height formula holds over the disk of radius `b`, where `1 + 2 R ≤ b ≤
5 D` with the scale `D = ε ^ (-1 / 256)` of the packets. Let `height` be a smooth periodic function
with nonzero derivative in `s` which is the height of (4.8) for `ε² R₀ < t < 3 / 2` on the sphere,
with the correction `Hs` of `T`. It is assumed that `J ≥ ε ^ (-Nj)`, `|α| ≤ ε ^ Nj`, `|ε² ℓ| ≤ 1`,
`0 < R ≤ ε⁻¹` and `s₀ ≤ ε² R₀ / 2`.

Then there is a smooth periodic function `g` on the chart, equal to the solution `G` near its graph
with the bounds `OuterChartRefSolution`, for `ε² R₀ ≤ t ≤ 3 / 2` and slow positions with radius
coordinate at most `1 + 2 R`. Read on the section, `g` satisfies the bounds `OuterExactPointBounds`
with the lower bound `t / 12` of the time matrix, for all these `t` and in every cap of the net,
over the support of the cutoff of every disk of a family with radius `R'` such that `2 R'` plus the
slow distance of its center to the center of the packet is at most `2 R`. So one `g` serves the disk
about the center of the chart and smaller disks about other points of the chart. -/
theorem exists_outerChartRef_comparison {N Λ : ℕ} (hNl : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {n₀ : ℕ} {pole : Fin n₀ → UnitSphere}
    {ρ : Fin n₀ → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {M m : ℕ} (hM : M + 7 ≤ m) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∃ Cc ≥ (0 : ℝ), ∃ Cr ≥ (1 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ q p₀ : ℕ,
      ∀ P ≥ p₀, ∀ A : ℕ, ∃ Nj : ℕ,
      ∀ {hN : 0 < N} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas},
      T.inward = H.potential → T.outgoing = H.family.outgoing → H.OuterChartShiftLE T.shift →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n), ∃ ε₁ > (0 : ℝ),
      ∀ (u : H.Index) (l : Fin (H.packet u).count), u.eps ≤ ε₁ →
      ∀ {α ℓ J R b C Q ρ₀ s₀ η : ℝ} {O : OuterProfile}
        {Gout G : OuterChartPoint → ℝ} {w₀ g₀ : InwardTraceParameters → ℝ} {W : Set OuterChartPoint}
        {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} {Hs : Angles × Space → ℝ} (hη : 0 < η)
        {e height : Phys → ℝ},
      u.eps * J = u.radius → (u.eps ^ Nj)⁻¹ ≤ J → |α| ≤ u.eps ^ Nj →
      |u.eps ^ 2 * ℓ| ≤ 1 → 0 < R → R ≤ u.eps⁻¹ → 1 + 2 * R ≤ b → b ≤ 5 * u.packetScale →
      1 + 2 * R + 4 * C < ρ₀ → 0 ≤ C → Q ≤ B → s₀ ≤ u.eps ^ 2 * outerChartStart n / 2 →
      OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩ b B C Q ρ₀ 0 O Gout G
        w₀ g₀ W w p →
      SeedTaperHistory.OuterExactQuietLink T u Hs →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
      (∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps T.shift
          (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∃ g : OuterChartPoint → ℝ, ContDiff ℝ ∞ g ∧ OuterChartPeriodic g ∧
        (∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) → bootRadius 0 ζ.2.1 ≤ 1 + 2 * R →
          g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G ∧
            OuterChartRefSolution u.eps C₁ (2 / 3 * ζ.1) M q O (outerChartActualFrame N Λ) g w p ζ) ∧
        let Gc : Phys → ℝ := fun z ↦ g (outerChartRefMap u.eps (u.eps * J)
          (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) z)
        ContDiff ℝ ∞ Gc ∧ AcousticPhysicalPeriodic Gc ∧
        ∀ {κ : Type} [Fintype κ] {R' : ℝ} {cen : κ → UnitSphere} {k : κ}, 0 < R' →
          u.radius * ‖(cen k : Space) - (H.packet u).centers l‖ + 2 * R' ≤ 2 * R →
        ∀ i, ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
          (ρ i y : Space) ∈ tsupport (outerExactPartition (u.eps * J) R' cen (some k)) →
            OuterExactPointBounds .outgoing M Cc (1 / 12 * t) (u.eps ^ P)⁻¹ (u.eps ^ (1 / 2 : ℝ))
              (u.eps ^ (9 / 4 : ℝ)) u.eps (u.eps ^ P) (u.eps ^ A) s₀ Cr u.eps α (u.eps ^ 2 * ℓ) J (outerGlobalClock N)
                (outerExactCapWord .outgoing u.eps J (outerGlobalClock N) height Gc (pole i) (ρ i)
                  (t, (θ, (y : Space)))) := by
  obtain ⟨Rm, hRm, hlayer⟩ := exists_outerChartRef_layer hM hNl hΛ hB 1
  obtain ⟨p₀, hpieces⟩ := eventually_outerChartRef_chart_bounds hnet (outerGlobalClock N) M
  refine ⟨Rm, hRm, fun n hn ↦ ?_⟩
  obtain ⟨C₁, hC₁, q, hlayer⟩ := hlayer n hn
  obtain ⟨Cc, hCc, Cr, hCr, hpieces⟩ := hpieces C₁ hC₁
  refine ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q, p₀ q, fun P hP A ↦ ?_⟩
  obtain ⟨Nj, hpieces⟩ := hpieces q P hP A
  refine ⟨Nj, fun {hN aStar d r H T} hin hout hshift {J₀} D ↦ ?_⟩
  have hmean := H.outerChartRef_mean_bounded (M + 2)
  obtain ⟨ε₁, hε₁, hlayer⟩ := hlayer (H.outerChart_seedLink hin hout hshift hNl) (j := H.outerChartIndex)
    ⟨fun i ↦ hmean.1 _, hmean.2.imp fun _ hC m hm i ↦ hC m hm _⟩ D
  obtain ⟨δ, hδ, hpieces⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpieces
  have hδ₀ : (0 : ℝ) < δ := hδ
  have hR₂ := two_le_outerChartStart n
  have hR₀ : 0 < outerChartStart n := by linarith only [hR₂]
  refine ⟨min ε₁ (min (δ / 2) (1 / outerChartStart n)), by positivity, ?_⟩
  intro u l hu α ℓ J R b C Q ρ₀ s₀ η O Gout G w₀ g₀ W w p Hs hη e height hJ hJN hα hL hR hRε hRb hb hρ hC
    hQ hs₀ hsol hHs hh hhp hrate hheight
  have hε := u.eps_pos
  have hεle := (H.scales u).eps_le_one
  have hr : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hsmall : u.eps * outerChartStart n ≤ 1 :=
    (le_div_iff₀ hR₀).mp (hu.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs₁ : u.eps ^ 2 * outerChartStart n ≤ 1 := by
    calc _ = u.eps * (u.eps * outerChartStart n) := by ring
      _ ≤ 1 * 1 := mul_le_mul hεle hsmall (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hJ₁ : 1 ≤ J := by
    have h₁ : 0 < J := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hε.le h
      linarith only [this, hJ, hr]
    have h₂ : u.eps * J ≤ J := mul_le_of_le_one_left h₁.le hεle
    linarith only [h₂, hJ, hr]
  let c := (H.packet u).centers l
  let F := outerChartActualFrame N Λ
  let Ψ := outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame c) F
  obtain ⟨g, hg, hgp, hmain⟩ := hlayer ⟨u, l⟩ (hu.trans (min_le_left _ _)) (r' := 1 + 2 * R) hsol hC hQ
    (by linarith only [hρ, hC]) (fun z hz ↦ by
      rw [H.outerChart_disk_eq ⟨u, l⟩]
      exact mem_disk_of_radius (hRb.trans hb) hz)
  have hdisk {t : ℝ} (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2)) {z : ℝ × ℝ}
      (hz : bootRadius 0 z ≤ 1 + 2 * R) : z ∈ slowDisk C u.eps (outerChartStart n) ρ₀ 0 t := by
    have h₃ := outgoingReach_le hC hε (by linarith only [hR₂] : 1 ≤ outerChartStart n) ht.1 ht.2
    change bootRadius 0 _ < ρ₀ - outgoingReach C u.eps (outerChartStart n) t
    linarith only [hz, h₃, hρ]
  -- The chart coordinates of the directions in the disk of radius `2 R`.
  have hcoord {t : ℝ} (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2)) (θ : Angles) {y : UnitSphere}
      (hy : u.eps * J * ‖(y : Space) - c‖ ≤ 2 * R) :
      (Ψ (t, (θ, (y : Space)))).2.1 ∈ slowDisk C u.eps (outerChartStart n) ρ₀ 0 t ∧
        bootRadius 0 (Ψ (t, (θ, (y : Space)))).2.1 ≤ 1 + 2 * R := by
    have h₁ : (Ψ (t, (θ, (y : Space)))).2.1 = frameProjection c ((u.eps * J) • (y : Space)) := by
      change (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame c) F (t, (θ, (y : Space)))).2.1 = _
      rw [outerChartRefMap_packet]
    have h₂ : bootRadius 0 (Ψ (t, (θ, (y : Space)))).2.1 ≤ 1 + 2 * R := by
      rw [h₁]
      refine radius_le hR.le ((outerChartRef_planarNorm_le (u.eps * J) c y).trans ?_)
      exact pow_le_pow_left₀ (mul_nonneg (by rw [hJ]; linarith only [hr]) (norm_nonneg _)) hy 2
    exact ⟨hdisk ht h₂, h₂⟩
  have hS := outerChartRef_setting_packet hε hεle hJ₁ N Λ c
  refine ⟨g, hg, hgp, fun ζ hζ hζr ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := hmain ζ hζ (hdisk hζ hζr) hζr
    exact ⟨h₁, h₂⟩
  refine ⟨hg.comp Ψ.contDiff, outerChartRef_map_periodic hgp _ _ _ _, fun {κ _ R' cen k} hR' hRR ↦ ?_⟩
  refine hpieces ⟨hε, (hu.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδ₀)⟩
    (α := α) (ℓ := ℓ) (R := R') (R' := R) (c := c) (cen := cen) (k := k) (O := O) (g := g) (w := w) (p := p) hS
    (outerChartRefFrame_center c)
    hR' (by rw [hJ]; exact hRR) hRε hα hL hJN ?_
    (by linarith only [hs₁]) le_rfl hs₀ hh hhp hrate (fun t ht y hy θ ↦ ?_) fun t ht y hy ↦ ⟨?_, fun θ ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_left hR₂ (sq_nonneg u.eps)
    linarith only [this]
  · obtain ⟨h₁, h₂⟩ := hcoord ht θ hy
    exact (hmain (Ψ (t, (θ, (y : Space)))) ht h₁ h₂).2.1
  · have hε2 : u.eps ^ 2 ≤ u.eps ^ 2 * outerChartStart n :=
      le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hR₂])
    have h₁ := H.outerChartRef_graph hNl hHs l (O := O) hJ hb hsol.height hη e (t := t) (y := y)
      ⟨hε2.trans_lt ht.1, ht.2⟩ (by
        rw [hJ] at hy
        linarith only [hy, hRb])
    have h₂ : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (t, y), p.1 ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2) :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)
    filter_upwards [h₁, h₂] with p hp hp' θ
    exact (hheight p.1 hp' θ p.2).trans (hp θ)
  · have ht' : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) := Ioo_subset_Icc_self ht
    obtain ⟨h₁, h₂⟩ := hcoord ht' θ hy
    exact (hmain (Ψ (t, (θ, (y : Space)))) ht' h₁ h₂).2.2 ht

end NLW
