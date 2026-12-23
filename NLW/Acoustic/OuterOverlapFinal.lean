module

public import NLW.Acoustic.OuterOverlapHandover
public import NLW.Acoustic.OuterFinalRefs
public import NLW.Acoustic.OuterExactPieces
import NLW.Acoustic.OuterOverlapSlow
import NLW.Acoustic.OuterFinalHeight
import NLW.Acoustic.OuterChartRefMatched
import NLW.Acoustic.OuterExactQuietHeight
import NLW.Acoustic.OuterSlowPieces
import all NLW.Acoustic.OuterFinalPieces
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactGraph
import all NLW.Acoustic.OuterExactPartition
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The overlaps of the slow solution and the chart solutions

Section 6.3, the outgoing comparison, for the actual histories. Over the points where the support of
the cutoff about a packet meets the support of the slow cutoff, the slow reference and the chart
reference are approximate solutions of the leading equation with the bounds of the energy estimate,
their words are at most a fixed power of `ε⁻¹`, and their data on the graph `s = ε² R₀` agree up to
a prescribed power of `ε`, under the hypotheses of `exists_outerFinal_overlap`. For the last
statement both are compared with the comparison potential of the transition. Its closeness to the
chart reference is `exists_outerOverlap_handover`; its closeness to the slow reference is a
hypothesis, which `OuterSlowStartHandover` (`exists_outerSlowStart_handover`) proves.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- For `0 < s < 3 / 2` the graph height depends neither on the extension of the outgoing profile nor on
the correction. -/
private theorem graphHeight_congr {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d) {ε c₀ η η' : ℝ}
    (hε : ε ≠ 0) (hη : 0 < η) (hη' : 0 < η') (Hs : Angles × Space → ℝ) (e e' : Phys → ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (3 / 2)) (θ : Angles) (x : Space) :
    outerExactGraphHeight ε c₀ (outerGlobalPrimitive P ε η hη) Hs e (t, (θ, x)) =
      outerExactGraphHeight ε c₀ (outerGlobalPrimitive P ε η' hη') Hs e' (t, (θ, x)) := by
  rw [outerExactGraphHeight_eq ht.1.le, outerExactGraphHeight_eq ht.1.le]
  have h₁ := seedInner_globalPrimitive_eq P hη hε (s := t) ⟨by linarith only [ht.1, hη], ht.2.le⟩ θ x
  have h₂ := seedInner_globalPrimitive_eq P hη' hε (s := t) ⟨by linarith only [ht.1, hη'], ht.2.le⟩ θ x
  unfold baseFamilyOuterHeight
  rw [h₁, h₂]

/-- The positions of the points of an overlap: the disk of slow radius `17` about such a point is in the
wide set of the slow reference, and its distance to the center of the chart leaves a margin. -/
private theorem overlap_position {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    (H : SeedTaperHistory hN hΛ aStar d r) (hd : 600 ≤ d) (u : H.Index) {i : (H.packet u).OuterFinalIndex} {y : UnitSphere}
    (h₁ : (y : Space) ∈ tsupport (outerExactPartition u.radius (d / 6) (H.packet u).outerFinalCenter (some i)))
    (h₂ : (y : Space) ∈ tsupport (outerExactPartition u.radius (d / 6) (H.packet u).outerFinalCenter none)) :
    (∀ z : UnitSphere, u.radius * ‖(z : Space) - y‖ < 17 → z ∈ (H.packet u).outerFinalWide) ∧
      u.radius * ‖(y : Space) - (H.packet u).centers i.1‖ + 34 ≤ 2 * u.packetScale := by
  have hfar := (H.packet u).outerFinal_slowSet_subset (by linarith only [hd]) h₂
  refine ⟨fun z hz ↦ ⟨y, hfar, by
    change u.radius * ‖(z : Space) - y‖ ≤ 17
    exact hz.le⟩, ?_⟩
  have hr : 0 ≤ u.radius := zero_le_one.trans (H.packet u).radius_ge_one
  have h₃ : u.radius * ‖(y : Space) - (H.packet u).outerFinalCenter i‖ ≤ 2 * (d / 6) :=
    outerExactDisk_support (by linarith only [hd]) h₁
  have h₄ := H.outerChartRef_packet_disk u i.1 i.2.2 (R := d / 6 + 17) (by linarith only [(H.scales u).d_le, hd])
  have h₅ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (y : Space)
    ((H.packet u).outerFinalCenter i : Space) ((H.packet u).centers i.1)) hr
  change u.radius * ‖((H.packet u).outerFinalCenter i : Space) - (H.packet u).centers i.1‖ + 2 * (d / 6 + 17) ≤ _ at h₄
  linarith only [h₃, h₄, h₅]

/-- Section 6.3, the overlaps of the outgoing comparison for the actual histories. The order of the
constants: `N ≥ 56033280`, `Λ ≥ 4`, the orders `M`, `m` and the constant `K` of the outgoing
solutions; the lower bound `Rm` for `R₀ = n + 2`; the constant `C₁` of the chart bounds, the
constant `C₀` and the start `1 ≤ Rs < R₀` of the slow solution, the constant `c₀` of the graphs and
the exponents `q ≥ q₁ + 1`, `q ≥ 3 (M + 2) + 7` of the polynomial bounds; the bounds `B`, `c > 0` of
the traces, the right end `hi ≥ R₀ + 4` of the logarithmic interval and the accuracy `A₀`; then `Nj`
and the order `A₁` of the residuals. Then follow a history `H` with `d ≥ 600` and `ℓ > 0`; its
traces `T` with constant `c₀`, bounds `B`, `c` and inward residual of order `m' ≥ A₁`; a transition
layer `D` with right end `hi` and residual of order `J₀ ≥ m' - 2`; and a bound for `ε`, which may
depend on all of these.

Below it, let `J ≥ ε ^ (-Nj)` and let `height`, `Gs`, `Gl` be references `OuterFinalRefs` of order `M + 2`
and exponent `q₁`. The hypothesis on the slow reference is that on the graph `s = ε² R₀`, over the
directions `outerFinalWide`, the words of length at most one of the comparison potential of the
transition minus `Gs` are at most `ε ^ (A₀ + 1)`. Then at all points where the support of the cutoff about
the packet `i` meets the support of the slow cutoff, `Gs` and `Gl i.1` have the properties
`OuterExactOverlapData` on `[ε² R₀, 3 / 2]` with `Λ = max (9 C₁ / 2) C₀`, the accuracy `ε ^ A₀`, the exponent
`q` and the order `M + 4`. -/
theorem exists_outerFinal_overlap {N Λ : ℕ} (hN' : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M m : ℕ) (K : ℝ) :
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n →
      ∀ {C₁ C₀ Rs : ℝ}, 0 ≤ C₁ → 0 ≤ C₀ → 1 ≤ Rs → Rs < outerChartStart n →
      ∀ (c₀ : ℝ) (q₁ q : ℕ), q₁ + 1 ≤ q → 3 * (M + 2) + 7 ≤ q →
      ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∀ hi, outerChartStart n + 4 ≤ hi → ∀ A₀ : ℕ, ∃ Nj A₁ : ℕ,
      ∀ {hN : 0 < N} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas},
      600 ≤ d → 0 < seedTaperEll N Λ aStar → T.inward = H.potential → T.outgoing = H.family.outgoing → T.shift = c₀ →
      H.OuterExactQuietTraces T 0 → T.SeedInnerBounds B c →
      ∀ {m' : ℕ}, A₁ ≤ m' → OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n), D.hi = hi → m' ≤ J₀ + 2 → ∃ ε₁ > (0 : ℝ),
      ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps ≤ ε₁ →
      ∀ {I : H.OuterChartPackets → OuterChartInput} {Γ J : ℝ} {height Gs : Phys → ℝ}
        {Gl : Fin (H.packet u).count → Phys → ℝ}, (u.eps ^ Nj)⁻¹ ≤ J →
      H.OuterFinalRefs D I (seedTaperEll N Λ aStar) K C₁ Rs C₀ Γ m (M + 2) q₁ u J height Gs Gl →
      (∀ w : List MixedLetter, w.length ≤ 1 → ∀ (θ : Angles), ∀ y ∈ (H.packet u).outerFinalWide,
        ‖dampingAmbientWord J (fun x ↦ H.seedInnerReference D.small D.good ⟨u, hu⟩ x - Gs x) w
          (height (u.eps ^ 2 * outerChartStart n, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ u.eps ^ (A₀ + 1)) →
      ∀ (i : (H.packet u).OuterFinalIndex) (y : UnitSphere),
        (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter (some i)) →
        (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter none) →
          OuterExactOverlapData u.eps J (u.eps ^ 2 * seedTaperEll N Λ aStar) (max (9 / 2 * C₁) C₀)
            (u.eps ^ 2 * outerChartStart n) (3 / 2) (u.eps ^ A₀) q (M + 4) (outerGlobalClock N) height Gs (Gl i.1) y := by
  have hNl : 2457600 ≤ N := by omega
  obtain ⟨η₂, hη₂, hquiet⟩ := exists_outerExactQuiet_flatHeight (N := N) (Λ := Λ) (by omega) hΛ
  obtain ⟨η₁, hη₁, hadm₁⟩ := exists_outerGlobalCapAdmissible hNl (by omega : 0 < Λ)
  obtain ⟨Rm₁, hRm₁, hpacket⟩ := exists_outerOverlap_packet (hΛ := hΛ) hNl (M + 2) m K
  obtain ⟨Rm₂, -, hhand⟩ := exists_outerOverlap_handover (hΛ := hΛ) hNl (M + 2) m K
  refine ⟨max Rm₁ Rm₂, hRm₁.le.trans (le_max_left _ _),
    fun n hn {C₁ C₀ Rs} hC₁ hC₀ hRs hRsn c₀ q₁ q hq₁ hq₂ B c hc hi hhi A₀ ↦ ?_⟩
  obtain ⟨N₁, e₁, he₁, hpacket⟩ := hpacket n ((le_max_left _ _).trans hn) hC₁ q₁ A₀
  obtain ⟨N₂, A₁, hhand⟩ := hhand n ((le_max_right _ _).trans hn) B hc hi hhi hC₁ q₁ (A₀ + 1)
  obtain ⟨e₂, he₂, hslow⟩ := exists_outerOverlap_slow (outerGlobalClock N) (M + 2) q hq₂ hC₀ hRs hRsn c₀
  obtain ⟨Kw, hKw, hword⟩ := SeedTaperHistory.exists_outerFinal_height_word hNl (M + 2) C₁
  refine ⟨max N₁ N₂, A₁, ?_⟩
  intro hN aStar d r H T hd hℓ hT hTo hc₀ hTr hB m' hm' hin J₀ D hDhi hJ₀
  subst hc₀
  let η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨e₃, he₃, hhand⟩ := hhand hℓ hT hTo hB hm' hin D hDhi hJ₀ hη
  obtain ⟨e₄, he₄, hquiet⟩ := hquiet H (by linarith only [hd]) 0 T hTr 1 4
  have hR₂ := two_le_outerChartStart n
  have hR₀ : 0 < outerChartStart n := by linarith only [hR₂]
  have hKw₀ : 0 < Kw := zero_lt_one.trans_le hKw
  refine ⟨min (min (e₁ / 2) (e₂ / 2)) (min (min (e₃ / 2) e₄) (min (outerChartStart n)⁻¹ (min Kw⁻¹ (1 / 2)))),
    by positivity, ?_⟩
  intro u hu hu' I Γ J height Gs Gl hJN href hsh i y hy₁ hy₂
  have hu₁ := hu'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ := hu'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu₃ := hu'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu₄ := hu'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₅ := hu'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu₆ := hu'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hu₇ := hu'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hε := u.eps_pos
  have hεle : u.eps ≤ 1 := (H.scales u).eps_le_one
  have hε2 : 0 < u.eps ^ 2 := pow_pos hε 2
  have hJ := href.radius
  have hh := href.height_smooth
  have hhp := href.height_periodic
  have hpow {a b : ℕ} (hab : a ≤ b) : (u.eps ^ a)⁻¹ ≤ (u.eps ^ b)⁻¹ :=
    inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hεle hab)
  have hJ₁ : 1 ≤ J := ((one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hεle)).trans hJN
  have hJ₂ : 0 < J := zero_lt_one.trans_le hJ₁
  have hs₀ : u.eps ^ 2 * outerChartStart n ≤ 1 / 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hu₅ hR₀.le
    rw [inv_mul_cancel₀ hR₀.ne'] at h₁
    calc _ = u.eps * (u.eps * outerChartStart n) := by ring
      _ ≤ 1 / 2 * 1 := mul_le_mul hu₇ h₁ (mul_nonneg hε.le hR₀.le) (by norm_num)
      _ = _ := mul_one _
  have hstart : 0 < u.eps ^ 2 * outerChartStart n := mul_pos hε2 hR₀
  -- The height with the fixed extension of the outgoing profile and without the correction.
  obtain ⟨η', hη', Hs, e, hHs, hHp, hlink, -, heq'⟩ := href.height_eq
  have heq : ∀ t ∈ Ioo (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) =
      outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs (fun _ ↦ 0)
        (t, (θ, (y : Space))) :=
    fun t ht θ y ↦ (heq' t ht θ y).trans (graphHeight_congr (H.packet u) hε.ne' hη' hη Hs e _ ht θ y)
  have hadm : OuterGlobalCapAdmissible N Λ η := fun lam hlam hr i κ hκ y φ ↦ hadm₁ lam hlam hr i κ
    (hκ.trans_le (by linarith only [min_le_left η₁ η₂])) y φ
  obtain ⟨hgh, hghp⟩ := graphHeight_regular u.eps T.shift
    (contDiff_outerGlobalPrimitive (H.packet u) hη hadm (by omega) (by omega) u.eps)
    (acousticPhysicalPeriodic_outerGlobalPrimitive (H.packet u) hη hadm (by omega) (by omega) u.eps) hHs hHp
    (contDiff_const (c := (0 : ℝ))) fun _ _ ↦ rfl
  have hflat (t : ℝ) (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2)) (θ : Angles) (z : UnitSphere)
      (hz : z ∈ (H.packet u).outerFinalWide) : OuterChartRefFlatHeight u.eps T.shift J 1 4 height t θ z :=
    flat_of_sphere hh hhp hgh hghp heq (fun s hs ↦ hquiet u J hu₄ hJ hη (min_le_right _ _) T.shift hHs hHp hlink
      contDiff_const z ((H.packet u).outerFinal_wide_dist (by linarith only [hd]) hz) s θ (Or.inl hs.1))
        (hstart.trans_le ht.1) ht.2
  -- The positions.
  rw [hJ] at hy₁ hy₂
  obtain ⟨hwide, hmargin⟩ := overlap_position H hd u hy₁ hy₂
  have hnear (z : UnitSphere) (hz : u.eps * J * ‖(z : Space) - y‖ < 17) :
      u.radius * ‖(z : Space) - (H.packet u).centers i.1‖ + 17 ≤ 2 * u.packetScale := by
    have h₁ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (z : Space) y ((H.packet u).centers i.1))
      (zero_le_one.trans (H.packet u).radius_ge_one)
    rw [hJ] at hz
    linarith only [h₁, hz, hmargin]
  have hwide' (z : UnitSphere) (hz : u.eps * J * ‖(z : Space) - y‖ < 17) : z ∈ (H.packet u).outerFinalWide :=
    hwide z (by rwa [hJ] at hz)
  -- The slow reference.
  have hslow' : OuterFinalSlow u.eps T.shift (seedTaperEll N Λ aStar) (u.eps * J) Rs C₀ Γ (M + 2)
      (H.packet u).outerFinalWide Gs := by
    have h := href.slow
    generalize (H.packet u).outerFinalWide = Kw at h ⊢
    rwa [hJ]
  have hS (t : ℝ) (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2)) (θ : Angles) (z : UnitSphere)
      (hz : u.eps * J * ‖(z : Space) - y‖ < 17) := hslow hε (by linarith only [hu₂, he₂]) hJ₂ hslow' hh t ht θ z
        (hwide' z hz) (hflat t ht θ z (hwide' z hz))
  -- The chart reference.
  obtain ⟨C, Q, O, G, w₀, g₀, W, w, p, g, hCQ, hsol, -, hg, hgp, hgs, hGl⟩ := href.chart i.1
  have hP (t : ℝ) (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2)) (θ : Angles) (z : UnitSphere)
      (hz : u.eps * J * ‖(z : Space) - y‖ < 17) := hpacket D u i.1 (by linarith only [hu₁, he₁]) hη (e := fun _ ↦ 0) hJ
        ((hpow (le_max_left _ _)).trans hJN) hlink hh hhp (fun t ht ↦ heq t ⟨hstart.trans ht.1, ht.2⟩) hCQ.1 hCQ.2.1
          hsol hgs t ht θ z (by linarith only [hnear z hz])
  have hH := hhand u hu i.1 (by linarith only [hu₃, he₃]) (e := fun _ ↦ 0) hJ ((hpow (le_max_right _ _)).trans hJN)
    hlink hh hhp (fun z ↦ (href.height_rate z).ne) (fun v _ hv t ht θ z hz ↦ by
      rw [Real.norm_eq_abs]
      refine (hword H D (href.chart i.1) hJ hJ₁ (hs₀.trans_lt (by norm_num)) hh hhp hη hlink heq t ht θ z hz.le v hv).trans ?_
      rw [pow_succ, mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_inv_comm₀ hKw₀ hε).mpr hu₆) (inv_pos.mpr (pow_pos hε _)).le) heq hCQ.1 hCQ.2.1
        hsol hg hgp hgs
  rw [hGl]
  refine ⟨OuterExactModelTube.of_sides (fun t ht θ z hz ↦ (hS t ht θ z hz).2.1)
    (fun t ht θ z hz ↦ (hS t ht θ z hz).1.mono (le_max_right _ _) (pow_nonneg hε.le _))
    fun t ht θ z hz ↦ (hP t ht θ z hz).1.mono (le_max_left _ _) le_rfl, fun v hv t ht θ z hz ↦
      ⟨(hS t ht θ z hz).2.2 v (by omega), ((hP t ht θ z hz).2.2.1 v (by omega)).trans (hpow hq₁)⟩, fun v hv θ z hz ↦ ?_⟩
  -- The data on the initial graph.
  let Gc : Phys → ℝ := fun z ↦ g (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers i.1))
    (outerChartActualFrame N Λ) z)
  let ref := H.seedInnerReference D.small D.good ⟨u, hu⟩
  have hGc : ContDiff ℝ (1 : ℕ) Gc := (hg.comp (outerChartRefMap u.eps (u.eps * J)
    (outerChartRefFrame ((H.packet u).centers i.1)) (outerChartActualFrame N Λ)).contDiff).of_le (by exact_mod_cast le_top)
  have href' : ContDiff ℝ (1 : ℕ) ref := (H.contDiff_seedInnerReference D.small D.good hℓ _).of_le (by exact_mod_cast le_top)
  have hGs : ContDiff ℝ (1 : ℕ) Gs := href.slow.smooth.of_le (by exact_mod_cast (by omega : 1 ≤ M + 2 + 4))
  set x : Phys := (height (u.eps ^ 2 * outerChartStart n, (θ, (z : Space))), (θ, (z : Space)))
  have h₁ := hsh v hv θ z (hwide' z hz)
  have h₂ : ‖dampingAmbientWord J (fun x ↦ ref x - Gc x) v x‖ ≤ u.eps ^ (A₀ + 1) :=
    hH z (hnear z hz) (u.eps ^ 2 * outerChartStart n) ⟨le_rfl, mul_le_mul_of_nonneg_left (by linarith only) hε2.le⟩ θ v
      (by omega)
  have h₁' : ‖dampingAmbientWord J ref v x - dampingAmbientWord J Gs v x‖ ≤ u.eps ^ (A₀ + 1) := by
    rwa [congrFun (dampingAmbientWord_sub J (k := 1) href' hGs v hv) x] at h₁
  rw [congrFun (dampingAmbientWord_sub J (k := 1) href' hGc v hv) x] at h₂
  change ‖dampingAmbientWord J (fun x ↦ Gs x - Gc x) v x‖ ≤ _
  rw [congrFun (dampingAmbientWord_sub J (k := 1) hGs hGc v hv) x]
  have h₃ : dampingAmbientWord J Gs v x - dampingAmbientWord J Gc v x =
      (dampingAmbientWord J ref v x - dampingAmbientWord J Gc v x) -
        (dampingAmbientWord J ref v x - dampingAmbientWord J Gs v x) := by ring
  rw [h₃]
  refine (norm_sub_le _ _).trans ((add_le_add h₂ h₁').trans ?_)
  calc u.eps ^ (A₀ + 1) + u.eps ^ (A₀ + 1) = (2 * u.eps) * u.eps ^ A₀ := by ring
    _ ≤ 1 * u.eps ^ A₀ := mul_le_mul_of_nonneg_right (by linarith only [hu₇]) (pow_nonneg hε.le _)
    _ = _ := one_mul _

end NLW
