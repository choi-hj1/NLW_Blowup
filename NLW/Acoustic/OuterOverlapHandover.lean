module

public import NLW.Acoustic.OuterOverlapShort
public import NLW.Acoustic.OuterOverlapPacket
public import NLW.Acoustic.OuterOverlapStart
public import NLW.Acoustic.OuterChartRefGlobal
import all NLW.Acoustic.OuterExactModelCurrent
import NLW.Acoustic.OuterExactModelClose
import NLW.Acoustic.OuterExactOutgoing
import NLW.Acoustic.OuterChartDataHistoryScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The handover from the transition to the chart solutions

Section 4.4 and Section 6.3. On the graph `s = ε² R₀` the exact outgoing solution on the chart about
a packet has the potential and the velocity of the transition layer. Both the solution and the
comparison potential of the transition satisfy the leading equation up to a high power of `ε`. So
their derivatives of every fixed order, at fixed height, agree up to a prescribed power of `ε` on
the graphs `ε² R₀ ≤ s ≤ ε² (R₀ + 1)`, under the hypotheses of `exists_outerOverlap_handover`.
-/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- A periodic function which vanishes on one graph over the sphere near a direction, for all angles, together with
its height derivative at a point of the graph, has vanishing words of order at most one at this point. -/
theorem outerOverlap_first_words_zero {J a : ℝ} {d h : Phys → ℝ} (hd : ContDiff ℝ 1 d) (hh : ContDiff ℝ 1 h)
    (hdp : DampingPeriodic d) (hhp : DampingPeriodic h) {θ : Angles} {y : UnitSphere}
    (hzero : ∀ᶠ y' : UnitSphere in 𝓝 y, ∀ θ' : Angles, d (outerExactLift h (a, (θ', (y' : Space)))) = 0)
    (hrate : dampingAmbientWord J d [none] (outerExactLift h (a, (θ, (y : Space)))) = 0) {w : List MixedLetter}
    (hw : w.length ≤ 1) : dampingAmbientWord J d w (outerExactLift h (a, (θ, (y : Space)))) = 0 := by
  match w with
  | [] => exact hzero.self_of_nhds θ
  | [none] => exact hrate
  | [some l] =>
    -- The function on the graph at the fixed time.
    let h' : Phys → ℝ := fun z ↦ h (a, z.2)
    have hh' : ContDiff ℝ 1 h' := hh.comp (contDiff_const.prodMk contDiff_snd)
    let v : Phys → ℝ := fun z ↦ d (outerExactLift h' z)
    have hv : ContDiff ℝ 1 v := hd.comp (hh'.prodMk contDiff_snd)
    have hvp : DampingPeriodic v := by
      intro t θ y
      constructor
      · change d (h (a, ((θ.1 + 1, θ.2), y)), ((θ.1 + 1, θ.2), y)) = d (h (a, (θ, y)), (θ, y))
        rw [(hhp a θ y).1]
        exact (hdp _ θ y).1
      · change d (h (a, ((θ.1, θ.2 + 1), y)), ((θ.1, θ.2 + 1), y)) = d (h (a, (θ, y)), (θ, y))
        rw [(hhp a θ y).2]
        exact (hdp _ θ y).2
    have h₁ : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (a, y), ∀ θ' : Angles, v (p.1, (θ', (p.2 : Space))) = 0 :=
      ((continuous_snd (X := ℝ) (Y := UnitSphere)).tendsto (a, y)).eventually hzero
    have h₂ := (outerExactWord_eq_zero_of_sphere (J := J) (n := 1) hv hvp h₁ [some l] le_rfl).self_of_nhds θ
    have h₃ : dampingAmbientWord J v [some l] (a, (θ, (y : Space))) =
        dampingAmbientWord J d [some l] (outerExactLift h (a, (θ, (y : Space)))) +
          dampingAmbientWord J h' [some l] (a, (θ, (y : Space))) *
            dampingAmbientWord J d [none] (outerExactLift h (a, (θ, (y : Space)))) :=
      lift_letter hh' hd l (a, (θ, (y : Space)))
    rw [h₃, hrate, mul_zero, add_zero] at h₂
    exact h₂
  | _ :: _ :: _ => simp at hw

/-- The chart point of a direction with slow distance less than `2 D` to the center of the packet is in the disk of
the chart and in the initial disk of the solution. -/
private theorem slow_mem {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) (l : Fin (H.packet u).count) (hD9 : 9 ≤ u.packetScale)
    {z : UnitSphere} (hz : u.radius * ‖(z : Space) - (H.packet u).centers l‖ < 2 * u.packetScale) :
    frameProjection ((H.packet u).centers l) (u.radius • (z : Space)) ∈ H.family.atlas.disk ⟨u, .inl l⟩ ∧
      bootRadius 0 (frameProjection ((H.packet u).centers l) (u.radius • (z : Space))) <
        5 / 2 * u.packetScale - 2 := by
  have hr : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have h₀ := mul_nonneg (zero_le_one.trans hr) (norm_nonneg ((z : Space) - (H.packet u).centers l))
  have h₄ := outerChartRef_planarNorm_le u.radius ((H.packet u).centers l) z
  have h₆ := h₄.trans_lt (pow_lt_pow_left₀ hz h₀ two_ne_zero)
  constructor
  · have h₃ := H.outerChart_disk_eq ⟨u, l⟩
    change H.family.atlas.disk ⟨u, .inl l⟩ = outerChartDisk (5 * u.packetScale) at h₃
    rw [h₃]
    change _ < (5 * u.packetScale) ^ 2
    exact h₆.trans_le (pow_le_pow_left₀ (by linarith only [hD9]) (by linarith only [hD9]) 2)
  · unfold bootRadius
    refine (Real.sqrt_lt' (by linarith only [hD9])).mpr ?_
    rw [sub_zero]
    change 1 + ((frameProjection _ (u.radius • (z : Space))).1 ^ 2 +
      (frameProjection _ (u.radius • (z : Space))).2 ^ 2) < _
    nlinarith only [h₆, hD9]

/-- Section 4.4 and Section 6.3: the handover from the transition to the chart solutions, for the
histories of the layer construction. The order of the constants: the orders `M`, `m` and the
constant `K` of the solutions; the lower bound `Rm` for `R₀ = n + 2`; the bounds `B`, `c > 0` of the
traces and the right end `hi ≥ R₀ + 4` of the logarithmic interval; the constant `C₁` of the chart
bounds; the exponent `q` of the polynomial bounds and the accuracy `A` wanted; then `Nj` and the
order `A₁` of the residuals. Then follow a history `H` with `ℓ > 0`; traces `T` with the inward and
the outgoing potential of `H`, the bounds `B`, `c` and an inward residual of order `m' ≥ A₁`; a
transition layer `D` with right end `hi` and residual of order `J₀ ≥ m' - 2`; and a threshold for
`ε`, which may depend on all of these.

Below it, let `J ≥ ε ^ (-Nj)`, and let the height be smooth and periodic with nonzero height derivative in `t`, with
words of positive order through `M + 2` at most `ε ^ (-(q + 1))` for `ε² R₀ ≤ t ≤ 3 / 2` and for directions with slow
distance less than `2 D` to the center of the packet, and over the sphere for
`0 < t < 3 / 2` equal to the graph height with some correction `e`. Let `G` be an exact solution from the layer `D` on
the chart about the packet `l`, in the sense of `OuterChartLayerSolution` with initial radius `5 D / 2 - 2` and a
reach constant between `0` and `K`, and let `g` be a smooth periodic function on the chart which for radius coordinates
at most `1 + 2 D` is equal to `G` near the graphs and satisfies `OuterChartRefSolution` with `C₁`, `M` and `q`. Then
for all directions `y` with slow distance at most `2 D - 17` to the center of the packet and for
`ε² R₀ ≤ t ≤ ε² (R₀ + 1)` the words through order `M` of the difference of the comparison potential of the transition
and of `g`, read on the section, are at most `ε ^ A` on the graph. Here `D` in `5 D / 2`, `2 D` is the packet scale. -/
theorem exists_outerOverlap_handover {N Λ : ℕ} (hNl : 2457600 ≤ N) {hΛ : 4 ≤ Λ} (M m : ℕ) (K : ℝ) :
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∀ hi, outerChartStart n + 4 ≤ hi →
      ∀ {C₁ : ℝ}, 0 ≤ C₁ → ∀ q A : ℕ, ∃ Nj A₁ : ℕ,
      ∀ {hN : 0 < N} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r}, 0 < seedTaperEll N Λ aStar →
      ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential → T.outgoing = H.family.outgoing →
      T.SeedInnerBounds B c → ∀ {m' : ℕ}, A₁ ≤ m' → OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n), D.hi = hi → m' ≤ J₀ + 2 → ∀ {η : ℝ} (hη : 0 < η), ∃ ε₀ > (0 : ℝ),
      ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀) (l : Fin (H.packet u).count), u.eps < ε₀ →
      ∀ {J C Q : ℝ} {O : OuterProfile} {Gout G : OuterChartPoint → ℝ} {w₀ g₀ : InwardTraceParameters → ℝ}
        {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
        {g : OuterChartPoint → ℝ} {Hs : Angles × Space → ℝ} {e height : Phys → ℝ}, u.eps * J = u.radius →
      (u.eps ^ Nj)⁻¹ ≤ J → SeedTaperHistory.OuterExactQuietLink T u Hs → ContDiff ℝ ∞ height →
      AcousticPhysicalPeriodic height → (∀ z, dampingAmbientWord J height [none] z ≠ 0) →
      (∀ v : List MixedLetter, 0 < v.length → v.length ≤ M + 2 →
        ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
          u.radius * ‖(y : Space) - (H.packet u).centers l‖ < 2 * u.packetScale →
            ‖dampingAmbientWord J height v (t, (θ, (y : Space)))‖ ≤ (u.eps ^ (q + 1))⁻¹) →
      (∀ t ∈ Ioo 0 (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps T.shift
          (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      0 ≤ C → C ≤ K → OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) (seedTaperEll N Λ aStar) m D
        ⟨u, .inl l⟩ (15 / 4 * u.packetScale) K C Q (5 / 2 * u.packetScale - 2) 0 O Gout G w₀ g₀ W w p →
      ContDiff ℝ ∞ g → OuterChartPeriodic g →
      (∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) →
        bootRadius 0 ζ.2.1 ≤ 1 + 2 * u.packetScale → g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G ∧
          OuterChartRefSolution u.eps C₁ (2 / 3 * ζ.1) M q O (outerChartActualFrame N Λ) g w p ζ) →
      ∀ y : UnitSphere, u.radius * ‖(y : Space) - (H.packet u).centers l‖ + 17 ≤ 2 * u.packetScale →
      ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (u.eps ^ 2 * (outerChartStart n + 1)), ∀ (θ : Angles)
        (v : List MixedLetter), v.length ≤ M →
        ‖dampingAmbientWord J (fun x ↦ H.seedInnerReference D.small D.good ⟨u, hu⟩ x -
          g (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l))
            (outerChartActualFrame N Λ) x)) v (outerExactLift height (t, (θ, (y : Space))))‖ ≤ u.eps ^ A := by
  obtain ⟨Rm, hRm, hpacket⟩ := exists_outerOverlap_packet (hΛ := hΛ) hNl M m K
  refine ⟨Rm, hRm, fun n hn B c hc hi hhi C₁ hC₁ q A ↦ ?_⟩
  have hR₂ := two_le_outerChartStart n
  have hR₀ : 0 < outerChartStart n := by linarith only [hR₂]
  obtain ⟨Λ₁, hΛ₁, hlayer⟩ := exists_outerOverlap_layer B hc hi
  let Λ' := max (9 / 2 * C₁) Λ₁
  have hΛ' : 0 ≤ Λ' := hΛ₁.trans (le_max_right _ _)
  let q' := max (q + 1) (2 * (M + 2) + 2)
  obtain ⟨A₀, ε₁, hε₁, hdiff⟩ := exists_outerOverlap_difference M q' Λ' hΛ' A
  obtain ⟨Nj, ε₂, hε₂, hpacket⟩ := hpacket n hn hC₁ q A₀
  refine ⟨Nj, A₀ + 1, ?_⟩
  intro hN aStar d r H hℓ T hT hTo hB m' hm' hin J₀ D hDhi hJ₀ η hη
  subst hDhi
  obtain ⟨ε₃, hε₃, hlayer⟩ := hlayer A₀ (M + 2) H hℓ hT hTo hB hm' hin D.small D.good hJ₀ D.residual hη
  obtain ⟨ε₄, hε₄, hstart⟩ := H.exists_outerOverlap_start hℓ hT hTo D hη
  have hhi₀ := D.hi_pos
  refine ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (min (1 / (2 * D.hi)) ((9 : ℝ) ^ 256)⁻¹)),
    lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hε₃ hε₄) (lt_min (by positivity) (by positivity))), ?_⟩
  intro u hu l hu' J C Q O Gout G w₀ g₀ W w p g Hs e height hJ hJN hHs hh hhp hrate hhw hheight hC hCK hsol hg hgp hgs
    y hy t ht θ v hv
  have hu₁ := hu'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ := hu'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu₃ := hu'.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu₄ := hu'.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₅ := hu'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu₆ := hu'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε := u.eps_pos
  have hεle := (H.scales u).eps_le_one
  have hε2 : 0 < u.eps ^ 2 := pow_pos hε 2
  have hr : 9 ≤ u.radius := by
    linarith only [(H.scales u).loss_le, (H.scales u).packet_le, (H.scales u).twenty_le]
  obtain ⟨hD9, -⟩ := SeedTaperHistory.outerOverlap_scale u (by norm_num : (0 : ℝ) < 9) hu₆.le
  -- The interval is short.
  have hεhi : u.eps ^ 2 * D.hi ≤ 1 / 2 := by
    have h₁ := (lt_div_iff₀ (by positivity)).mp hu₅
    calc _ = u.eps * (u.eps * D.hi) := by ring
      _ ≤ 1 * (1 / 2) := mul_le_mul hεle (by linarith only [h₁]) (mul_nonneg hε.le hhi₀.le) zero_le_one
      _ = _ := one_mul _
  have hle (ρ : ℝ) (h : ρ ≤ D.hi) : u.eps ^ 2 * ρ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left h hε2.le).trans hεhi
  have hJ₁ : 0 < J := (inv_pos.mpr (pow_pos hε _)).trans_le hJN
  let c₀ := (H.packet u).centers l
  let Ψ := outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame c₀) (outerChartActualFrame N Λ)
  let Gc : Phys → ℝ := fun z ↦ g (Ψ z)
  let ref := H.seedInnerReference D.small D.good ⟨u, hu⟩
  have hGc : ContDiff ℝ ∞ Gc := hg.comp Ψ.contDiff
  have href : ContDiff ℝ ∞ ref := H.contDiff_seedInnerReference D.small D.good hℓ _
  have hGcp : DampingPeriodic Gc := outerExact_dampingPeriodic (outerChartRef_map_periodic hgp _ _ _ _)
  have hrefp : DampingPeriodic ref := outerExact_dampingPeriodic (H.seedInnerReference_periodic D.small D.good _)
  have hhp' : DampingPeriodic height := outerExact_dampingPeriodic hhp
  -- The points of the disk of radius `17`.
  have hball (z : UnitSphere) (hz : u.eps * J * ‖(z : Space) - y‖ < 17) :
      u.radius * ‖(z : Space) - c₀‖ < 2 * u.packetScale := by
    have h₁ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (z : Space) y c₀)
      (by linarith only [hr] : 0 ≤ u.radius)
    rw [hJ] at hz
    linarith only [h₁, hz, hy]
  have hP (t : ℝ) (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2)) (θ : Angles) (z : UnitSphere)
      (hz : u.radius * ‖(z : Space) - c₀‖ < 2 * u.packetScale) := hpacket D u l hu₂ hη (e := e) hJ hJN hHs hh hhp
    (fun t ht ↦ hheight t ⟨(mul_pos hε2 hR₀).trans ht.1, ht.2⟩) hC hCK hsol hgs t ht θ z hz
  have hheight' : ∀ r ∈ Ioo 0 (D.hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere),
      height (u.eps ^ 2 * r, θ, (y : Space)) = outerExactGraphHeight u.eps T.shift
        (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (u.eps ^ 2 * r, θ, (y : Space)) := fun r hr θ y ↦
    hheight _ ⟨mul_pos hε2 hr.1, by linarith only [hle r (by linarith only [hr.2])]⟩ θ y
  have hL (t : ℝ) (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (u.eps ^ 2 * (outerChartStart n + 1))) (θ : Angles)
      (z : UnitSphere) : OuterOverlapSide (u.eps * J) (u.eps ^ 2 * seedTaperEll N Λ aStar)
        (u.eps⁻¹ • outerGlobalClock N) Λ₁ (u.eps ^ A₀) height ref (t, (θ, (z : Space))) ∧
          ∀ v : List MixedLetter, v.length ≤ M + 2 →
            ‖dampingAmbientWord J ref v (outerExactLift height (t, (θ, (z : Space))))‖ ≤
              (u.eps ^ (2 * (M + 2) + 2))⁻¹ := by
    have h₁ : u.eps ^ 2 * (t / u.eps ^ 2) = t := mul_div_cancel₀ t hε2.ne'
    have h₂ : t / u.eps ^ 2 ∈ Ioo 0 (D.hi - 5 / 2) := by
      constructor
      · exact div_pos ((mul_pos hε2 hR₀).trans_le ht.1) hε2
      · rw [div_lt_iff₀ hε2]
        refine ht.2.trans_lt ?_
        rw [mul_comm]
        exact mul_lt_mul_of_pos_right (by linarith only [hhi]) hε2
    have h₃ := hlayer ⟨u, hu⟩ hu₃.le hHs hJ hh hhp hheight' _ h₂ θ z
    rw [h₁] at h₃
    exact h₃
  have hsub : Icc (u.eps ^ 2 * outerChartStart n) (u.eps ^ 2 * (outerChartStart n + 1)) ⊆
      Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) := fun t ht ↦
    ⟨ht.1, ht.2.trans (by linarith only [hle (outerChartStart n + 1) (by linarith only [hhi])])⟩
  have hqi {a b : ℕ} (hab : a ≤ b) : (u.eps ^ a)⁻¹ ≤ (u.eps ^ b)⁻¹ :=
    inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hεle hab)
  have hn' (k : ℕ) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ k f := hf.of_le (by exact_mod_cast le_top)
  -- The tube.
  have htube : OuterExactModelTube (u.eps * J) (u.eps ^ 2 * seedTaperEll N Λ aStar) (u.eps⁻¹ • outerGlobalClock N)
      (u.eps ^ 2 * outerChartStart n) (u.eps ^ 2 * (outerChartStart n + 1)) 17 Λ' (u.eps ^ A₀) y height Gc ref :=
    OuterExactModelTube.of_sides (fun t ht θ z hz ↦ (hP t (hsub ht) θ z (hball z hz)).2.1)
      (fun t ht θ z hz ↦ (hP t (hsub ht) θ z (hball z hz)).1.mono (le_max_left _ _) le_rfl)
      fun t ht θ z _ ↦ (hL t ht θ z).1.mono (le_max_right _ _) le_rfl
  -- The data on the first graph.
  have hs₀ : u.eps ^ 2 * outerChartStart n ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) :=
    ⟨le_rfl, by linarith only [hle (outerChartStart n) (by linarith only [hhi])]⟩
  have hdata (z : UnitSphere) (hz : u.radius * ‖(z : Space) - c₀‖ < 2 * u.packetScale) (θ : Angles) :
      Gc (outerExactLift height (u.eps ^ 2 * outerChartStart n, (θ, (z : Space)))) =
        ref (outerExactLift height (u.eps ^ 2 * outerChartStart n, (θ, (z : Space)))) ∧
      outerExactModelRate (u.eps * J) height Gc (u.eps ^ 2 * outerChartStart n, (θ, (z : Space))) =
        outerExactModelRate (u.eps * J) height ref (u.eps ^ 2 * outerChartStart n, (θ, (z : Space))) := by
    obtain ⟨-, -, -, h₁, h₂⟩ := hP _ hs₀ θ z hz
    obtain ⟨hdisk, hrad⟩ := slow_mem H u l hD9 hz
    have hY (t : ℝ) : (Ψ (t, (θ, (z : Space)))).2.1 = frameProjection c₀ (u.radius • (z : Space)) := by
      change (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame c₀) (outerChartActualFrame N Λ) _).2.1 = _
      rw [outerChartRefMap_packet, hJ]
    have hpt (t : ℝ) : Ψ (t, (θ, (z : Space))) = (t, (Ψ (0, (θ, (z : Space)))).2) := by
      change outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame c₀) (outerChartActualFrame N Λ) _ =
        (t, (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame c₀) (outerChartActualFrame N Λ) _).2)
      rw [outerChartRefMap_packet, outerChartRefMap_packet]
    have hrad' : bootRadius 0 (Ψ (0, (θ, (z : Space)))).2.1 < 5 / 2 * u.packetScale - 2 := by
      rw [hY]
      exact hrad
    obtain ⟨h₃, h₄⟩ := hstart u hu hu₄.le hHs hJ hh hhp hheight' l θ z
      (outerChartRef_mem_hemisphere (H.packet u) l (by linarith only [hz, hD9])) hdisk (outerChartStart n)
        ⟨hR₀, by linarith only [hhi]⟩
    have h₅ := hsol.potential _ hrad'
    have h₆ := hsol.velocity _ hrad'
    change _ = G (O.graphPoint u.eps (Ψ _)) at h₁
    change _ = OuterProfile.radialVelocity G (O.graphPoint u.eps (Ψ _)) at h₂
    change _ = D.potential _ (Ψ _) at h₃
    change _ = D.velocity _ (Ψ _) at h₄
    rw [hpt] at h₁ h₂ h₃ h₄
    exact ⟨h₁.trans (h₅.trans h₃.symm), h₂.trans (h₆.trans h₄.symm)⟩
  have hinit (w : List MixedLetter) (hw : w.length ≤ 1) (θ : Angles) (z : UnitSphere)
      (hz : u.eps * J * ‖(z : Space) - y‖ < 17) : ‖dampingAmbientWord J (fun x ↦ Gc x - ref x) w
        (outerExactLift height (u.eps ^ 2 * outerChartStart n, (θ, (z : Space))))‖ ≤ u.eps ^ A₀ := by
    have hz' := hball z hz
    have hopen : ∀ᶠ z' : UnitSphere in 𝓝 z, u.radius * ‖(z' : Space) - c₀‖ < 2 * u.packetScale := by
      have hc : Continuous fun z' : UnitSphere ↦ u.radius * ‖(z' : Space) - c₀‖ :=
        continuous_const.mul ((continuous_subtypeVal.sub continuous_const).norm)
      exact hc.continuousAt.eventually (gt_mem_nhds hz')
    have h₀ := outerOverlap_first_words_zero (J := J) (a := u.eps ^ 2 * outerChartStart n)
      (hn' 1 (hGc.sub href)) (hn' 1 hh) (fun t θ y ↦ ⟨congrArg₂ (· - ·) (hGcp t θ y).1 (hrefp t θ y).1,
        congrArg₂ (· - ·) (hGcp t θ y).2 (hrefp t θ y).2⟩) hhp' (θ := θ) (y := z)
      (hopen.mono fun z' hz' θ' ↦ sub_eq_zero.mpr (hdata z' hz' θ').1) (by
        have h₁ : 2 * dampingAmbientWord J Gc [none] _ = 2 * dampingAmbientWord J ref [none] _ := (hdata z hz' θ).2
        refine (congrFun (dampingAmbientWord_sub J (k := 1) (hn' 1 hGc) (hn' 1 href) [none] le_rfl) _).trans ?_
        exact sub_eq_zero.mpr (mul_left_cancel₀ two_ne_zero h₁)) hw
    rw [h₀, norm_zero]
    exact pow_nonneg hε.le _
  have hmain := hdiff (h := height) (G₁ := Gc) (G₂ := ref) (p := y) hε hu₁ (by rw [hJ]; exact hr) hJ₁
    (le_mul_of_one_le_right hε2.le (by linarith only [hR₂])) (le_of_eq (by ring))
    (hsub (right_mem_Icc.mpr (mul_le_mul_of_nonneg_left (by linarith only) hε2.le))).2 htube hh
    hrate (hn' _ hGc) (hn' _ href) hhp' hGcp hrefp
    (fun w h₀ h₁ t ht θ z hz ↦ (hhw w h₀ h₁ t (hsub ht) θ z (hball z hz)).trans (hqi (le_max_left _ _)))
    (fun w hw t ht θ z hz ↦ ⟨((hP t (hsub ht) θ z (hball z hz)).2.2.1 w hw).trans (hqi (le_max_left _ _)),
      ((hL t ht θ z).2 w hw).trans (hqi (le_max_right _ _))⟩) hinit v hv t ht θ
  have h₁ := congrFun (dampingAmbientWord_sub J (k := v.length) (hn' _ hGc) (hn' _ href) v le_rfl)
    (outerExactLift height (t, (θ, (y : Space))))
  have h₂ := congrFun (dampingAmbientWord_sub J (k := v.length) (hn' _ href) (hn' _ hGc) v le_rfl)
    (outerExactLift height (t, (θ, (y : Space))))
  change ‖dampingAmbientWord J (fun x ↦ ref x - Gc x) v (outerExactLift height (t, (θ, (y : Space))))‖ ≤ _
  rw [h₂, norm_sub_rev, ← h₁]
  exact hmain

end NLW
