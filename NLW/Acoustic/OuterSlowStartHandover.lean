module

public import NLW.Acoustic.OuterSlowStartRead
public import NLW.Acoustic.OuterFinalRefs
public import NLW.Acoustic.OuterChartDataSeedApprox
import NLW.Acoustic.OuterSlowStartCore
import NLW.Acoustic.OuterSlowStartSolution
import NLW.Acoustic.OuterOverlapQuiet
import NLW.Acoustic.OuterExactQuietHeight
import NLW.Acoustic.OuterFinalPrimitive
import all NLW.Acoustic.OuterFinalPieces
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactModelCurrent
import NLW.Acoustic.OuterSlowProfile
import NLW.Acoustic.OuterExactOutgoing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The handover from the actual transition to the slow solution

Section 6.3 (the comparison on overlaps). The slow solution of
`SeedTaperHistory.exists_outerSlowStart_solution` starts on the graph `s = ε² Rs` from the means
over the angles of the comparison potential of the transition. On the graph `s = ε² R₀`, `Rs < R₀`,
the slow potential and the comparison potential are equal up to a prescribed power of `ε` in all
words of a fixed order, at the directions of the set `outerFinalWide`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- A profile of the slow solution near a closed disk of directions, with the germ of the slow potential. -/
private theorem exists_disk_profile {ε c₀ ℓ J a b : ℝ} {k n : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ}
    (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P) (hab : a < b) (hD : IsOpen D) {p : UnitSphere} {ρ : ℝ}
    (hK : ∀ y : UnitSphere, J * ‖(y : Space) - p‖ ≤ ρ → y ∈ D) (hn : n ≤ k + 1) :
    ∃ G : Phys → ℝ, ContDiff ℝ n G ∧ AcousticPhysicalPeriodic G ∧ (∀ (κ : ℝ) (θ θ' : Angles) (x : Space), G (κ, (θ, x)) = G (κ, (θ', x))) ∧
      ∀ κ, roundSlowPacketTime ε c₀ κ ∈ Ioo a b → ∀ (θ : Angles) (y : UnitSphere), J * ‖(y : Space) - p‖ ≤ ρ →
        ∀ᶠ q : Phys in 𝓝 (κ, (θ, (y : Space))), G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2) := by
  have hcl : IsClosed {y : UnitSphere | J * ‖(y : Space) - p‖ ≤ ρ} := isClosed_le (by fun_prop) continuous_const
  obtain ⟨G, hG, hGp, hGa, O, hO, hKO, hGO⟩ := h.exists_profile hab hD hcl hK
  refine ⟨G, hG.of_le (by exact_mod_cast hn), hGp, hGa, fun κ hκ θ y hy ↦ ?_⟩
  have hc : ContinuousAt (fun x : Phys ↦ roundSlowPacketTime ε c₀ x.1) (κ, (θ, (y : Space))) := by
    unfold roundSlowPacketTime
    fun_prop
  have hc' : ContinuousAt (fun x : Phys ↦ x.2.2) (κ, (θ, (y : Space))) := by fun_prop
  filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hκ), hc'.eventually (hO.mem_nhds (hKO y hy))] with z hz hz'
  exact hGO z.1 (Ioo_subset_Icc_self hz) z.2.1 z.2.2 hz'

/-- **The handover from the transition to the slow solution.** The order of the constants: `N ≥ 56033280`,
`Λ ≥ 4`; the bound `η₀` for the extension `η` of the outgoing profile; the order `m` and the accuracy `A`; the bounds `B`, `c > 0` of the traces; the right end
`hi ≥ R₀ + 4` of the logarithmic interval and `1 ≤ Rs < R₀`; the constants `C₀ ≥ 0`, `Γ ≥ 0` of the slow solution and the
constant `c₀` of the graphs; the order `A₁` of the residuals. Then follow a history with `ℓ > 0` and `d ≥ 488`; traces
`T` with its potentials, velocity and charge, the constant `c₀`, the bounds `B`, `c` and an inward residual of order
`m' ≥ A₁`; a transition layer `D` with right end `hi` and residual of order `J₀ ≥ m' - 2`; `η ≤ η₀`; and a threshold for
`ε`, which may depend on all of these.

Below it, let the height be smooth and periodic with negative derivative in `s`, and over the sphere for
`0 < s < 3 / 2` equal to the graph height with a smooth periodic correction `Hs` of the traces and some smooth periodic
`e`. Let `V`, `P` be a slow solution on `[ε² Rs, 3 / 2 + ε²]`, over the directions at slow distance less than `18` from
`outerFinalWide`, which starts from the means over the angles of the comparison potential `ref` of the transition on the
graph `s = ε² Rs`, with at least `m + 3` derivatives of the velocity and with its bounds through order `m + 2`, and let
the trace of the potential be at most `1` there. Let `Gs` be independent of the angles and equal to `P` at the slow time
near the directions of `outerFinalWide`. Then at these directions the words of `ref - Gs` through order `m` are at most
`ε ^ A` on the graph `s = ε² R₀`. -/
theorem SeedTaperHistory.exists_outerSlowStart_handover {N Λ : ℕ} (hN' : 56033280 ≤ N) (hΛ : 4 ≤ Λ) : ∃ η₀ > (0 : ℝ),
    ∀ (m A : ℕ) (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∀ {hi Rs R₀ : ℝ}, 1 ≤ Rs → Rs < R₀ → R₀ + 4 ≤ hi → ∀ {C₀ Γ : ℝ}, 0 ≤ C₀ → 0 ≤ Γ → ∀ c₀ : ℝ,
    ∃ A₁ : ℕ, ∀ {hN : 0 < N} {aStar d : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d r₀), 488 ≤ d → 0 < seedTaperEll N Λ aStar →
      ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential → H.OuterExactQuietTraces T 0 → T.shift = c₀ →
      T.SeedInnerBounds B c → ∀ {m' : ℕ}, A₁ ≤ m' → OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' →
      ∀ {J₀ n : ℕ} (D : OuterChartLayer T J₀ n), D.hi = hi → m' ≤ J₀ + 2 → ∀ {η : ℝ} (hη : 0 < η), η ≤ η₀ → ∃ ε₁ > (0 : ℝ),
      ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps ≤ ε₁ →
      ∀ {J : ℝ} {Hs : Angles × Space → ℝ} {e height : Phys → ℝ}, u.eps * J = u.radius → ContDiff ℝ ∞ Hs →
      AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) → OuterExactQuietLink T u Hs → ContDiff ℝ ∞ e → AcousticPhysicalPeriodic e →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) →
      (∀ t ∈ Ioo (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) =
        outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      let ref := H.seedInnerReference D.small D.good ⟨u, hu⟩
      ∀ {k : ℕ} {V P : ℝ × Space → ℝ},
      OuterSlowSolution u.eps T.shift (seedTaperEll N Λ aStar) u.radius (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) k
        (outerSlowNear u.radius 18 (H.packet u).outerFinalWide) (outerSlowStartVelocity (u.eps ^ 2 * Rs) height ref)
          (outerSlowStartPotential (u.eps ^ 2 * Rs) height ref) V P →
      OuterSlowBounds u.eps Γ T.shift C₀ Rs u.radius (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) (m + 2)
        (outerSlowNear u.radius 18 (H.packet u).outerFinalWide) V P → m + 3 ≤ k →
      (∀ y ∈ outerSlowNear u.radius 18 (H.packet u).outerFinalWide,
        |outerSlowStartPotential (u.eps ^ 2 * Rs) height ref (y : Space)| ≤ 1) →
      ∀ {Gs : Phys → ℝ}, (∀ (κ : ℝ) (θ θ' : Angles) (x : Space), Gs (κ, (θ, x)) = Gs (κ, (θ', x))) →
      (∀ κ, roundSlowPacketTime u.eps T.shift κ ∈ Ioo (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) → ∀ y ∈ (H.packet u).outerFinalWide,
        ∀ᶠ x : ℝ × Space in 𝓝 (κ, (y : Space)), Gs (x.1, (0, x.2)) = P (roundSlowPacketTime u.eps T.shift x.1, x.2)) →
      ∀ y ∈ (H.packet u).outerFinalWide, ∀ (θ : Angles) (w : List MixedLetter), w.length ≤ m →
        ‖dampingAmbientWord J (fun z ↦ ref z - Gs z) w (height (u.eps ^ 2 * R₀, θ, (y : Space)), (θ, (y : Space)))‖ ≤ u.eps ^ A := by
  have hN₀ : 0 < N := by omega
  have hNl : 2457600 ≤ N := by omega
  obtain ⟨η₂, hη₂, hquietH⟩ := exists_outerExactQuiet_flatHeight (N := N) (Λ := Λ) hN₀ hΛ
  obtain ⟨η₁, hη₁, hadm₁⟩ := exists_outerGlobalCapAdmissible hNl (by omega : 0 < Λ)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro m A B c hc hi Rs R₀ hRs hR hhi C₀ Γ hC₀ hΓ c₀
  obtain ⟨Λ₁, hΛ₁, hlayer⟩ := exists_outerOverlap_layer B hc hi
  let q := 3 * (m + 2) + 3
  obtain ⟨N₁, hcore⟩ := exists_outerSlowStart_core m q A (by simp only [q]; omega) hΛ₁ hC₀ hΓ hRs hR (outerGlobalClock N)
  obtain ⟨e₁, he₁, hcore⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hcore
  have he₁ : (0 : ℝ) < e₁ := he₁
  refine ⟨N₁ + 3, ?_⟩
  intro hN aStar d r₀ H hd hℓ T hT hTr hc₀ hB m' hm' hin J₀ n D hDhi hJ₀ η hη hηη₀
  have hhi₀ : 0 < hi := by linarith only [hRs, hR, hhi]
  subst hDhi
  obtain ⟨e₂, he₂, hlayer⟩ := hlayer N₁ (m + 2) H hℓ hT hTr.outgoing_eq hB (by omega) hin D.small D.good hJ₀ D.residual hη
  obtain ⟨e₃, he₃, hquiet⟩ := H.exists_outerOverlap_quiet (by linarith only [hd]) hℓ hT hTr D.small D.good (n := N₁) (J := J₀)
    (by omega) D.residual hη (r := Rs) ⟨by linarith only [hRs], by linarith only [hR, hhi]⟩
  obtain ⟨e₄, he₄, hflat⟩ := hquietH H (by linarith only [hd]) 0 T hTr (m + 2) (N₁ + 3)
  refine ⟨min (min (e₁ / 2) e₂) (min (min e₃ e₄) (min (1 / D.hi) ((R₀ - Rs) / 2))), by
    have : 0 < R₀ - Rs := sub_pos.mpr hR
    positivity, ?_⟩
  intro u hu hu' J Hs e height hJ hHs hHp hlink he hep hh hhp hrate heq ref k V P hsol hbd hk hGi Gs hGsa hGse y hy θ w hw
  have hi₁ := hu'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hi₂ := hu'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hi₃ := hu'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hi₄ := hu'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hi₅ := hu'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hi₆ := hu'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε := u.eps_pos
  have hε₁ : u.eps ≤ 1 := (H.scales u).eps_le_one
  have hε2 : 0 < u.eps ^ 2 := pow_pos hε 2
  have hr₁ : 9 ≤ u.radius := by
    linarith only [(H.scales u).loss_le, (H.scales u).packet_le, (H.scales u).twenty_le]
  have hr₀ : 0 < u.radius := by linarith only [hr₁]
  have hJ₁ : 0 < J := by
    by_contra h
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hε.le (not_lt.mp h)
    linarith only [h₁, hJ, hr₀]
  have hεhi : u.eps ^ 2 * D.hi ≤ 1 := by
    have h₁ := (le_div_iff₀ hhi₀).mp hi₅
    calc _ = u.eps * (u.eps * D.hi) := by ring
      _ ≤ 1 * 1 := mul_le_mul hε₁ h₁ (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hRs₀ : 0 < Rs := by linarith only [hRs]
  -- The height for the parameters of the layer.
  have heq' : ∀ r ∈ Ioo 0 (D.hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (u.eps ^ 2 * r, θ, (y : Space)) =
      outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (u.eps ^ 2 * r, θ, (y : Space)) :=
    fun r hr θ y ↦ heq _ ⟨mul_pos hε2 hr.1, by
      have h₁ := mul_le_mul_of_nonneg_left (hr.2.le.trans (by linarith only : D.hi - 5 / 2 ≤ D.hi)) hε2.le
      linarith only [h₁, hεhi]⟩ θ y
  -- The disk about the direction.
  have hdist {z : UnitSphere} (hz : u.eps * J * ‖(z : Space) - y‖ < 35 / 2) :
      ∀ c q, q ∈ (H.packet u).packets c → (d / 10 + 3) / u.radius ≤ dist z q := by
    rw [hJ] at hz
    exact (H.packet u).outerSlowStart_dist hd hy (by
      change u.radius * ‖(z : Space) - y‖ ≤ 45
      linarith only [hz])
  have hnear {z : UnitSphere} (hz : u.radius * ‖(z : Space) - y‖ ≤ 35 / 2) :
      z ∈ outerSlowNear u.radius 18 (H.packet u).outerFinalWide := ⟨y, hy, by linarith only [hz]⟩
  -- The graphs are simple over the disk.
  have hadm : OuterGlobalCapAdmissible N Λ η := fun lam hlam hr i κ hκ y φ ↦ hadm₁ lam hlam hr i κ
    (hκ.trans_le (by linarith only [hηη₀.trans (min_le_left η₁ η₂)])) y φ
  obtain ⟨hgh, hghp⟩ := graphHeight_regular u.eps T.shift (contDiff_outerGlobalPrimitive (H.packet u) hη hadm (by omega) (by omega) u.eps)
    (acousticPhysicalPeriodic_outerGlobalPrimitive (H.packet u) hη hadm (by omega) (by omega) u.eps) hHs hHp he hep
  have hfl {t : ℝ} (ht₀ : 0 < t) (ht : t ≤ 3 / 2) (θ : Angles) {z : UnitSphere} (hz : u.eps * J * ‖(z : Space) - y‖ < 35 / 2) :
      OuterChartRefFlatHeight u.eps T.shift J (m + 2) (N₁ + 3) height t θ z :=
    flat_of_sphere hh hhp hgh hghp heq (fun s hs ↦ hflat u J hi₄ hJ hη (hηη₀.trans (min_le_right _ _)) T.shift hHs hHp hlink he z
      (hdist hz) s θ (Or.inl hs.1)) ht₀ ht
  -- The parameter of a graph.
  have hpar {t : ℝ} (ht : t ∈ Icc (u.eps ^ 2 * Rs) (u.eps ^ 2 * (R₀ + 1))) :
      t = u.eps ^ 2 * (t / u.eps ^ 2) ∧ t / u.eps ^ 2 ∈ Ioo 0 (D.hi - 5 / 2) ∧ 0 < t ∧ t ≤ 3 / 2 := by
    have ht₀ : 0 < t := (mul_pos hε2 hRs₀).trans_le ht.1
    have h₁ : t / u.eps ^ 2 ≤ R₀ + 1 := by
      rw [div_le_iff₀ hε2, mul_comm]
      exact ht.2
    have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hhi] : R₀ + 1 ≤ D.hi) hε2.le
    exact ⟨(mul_div_cancel₀ t hε2.ne').symm, ⟨div_pos ht₀ hε2, by linarith only [h₁, hhi]⟩, ht₀, by linarith only [ht.2, h₂, hεhi]⟩
  have hL : OuterSlowStartLayer u.eps J T.shift (seedTaperEll N Λ aStar) Λ₁ Rs (R₀ + 1) (m + 2) q N₁ (outerGlobalClock N) height ref
      (outerSlowStartVelocity (u.eps ^ 2 * Rs) height ref) (outerSlowStartPotential (u.eps ^ 2 * Rs) height ref) y := by
    refine ⟨fun t ht θ z hz ↦ (hfl (hpar ht).2.2.1 (hpar ht).2.2.2 θ hz).mono hε.le hε₁ le_rfl (Nat.le_add_right _ _), fun t ht θ z hz ↦ ?_, fun t ht θ z hz v hv ↦ ?_,
      fun θ z hz ↦ (hquiet ⟨u, hu⟩ hi₃ hlink hh hhp heq' z (hdist hz) θ).1,
      fun θ z hz ↦ (hquiet ⟨u, hu⟩ hi₃ hlink hh hhp heq' z (hdist hz) θ).2⟩
    · obtain ⟨h₁, h₂, -, -⟩ := hpar ht
      rw [h₁]
      exact (hlayer ⟨u, hu⟩ hi₂ hlink hJ hh hhp heq' _ h₂ θ z).1
    · obtain ⟨h₁, h₂, -, -⟩ := hpar ht
      rw [h₁]
      refine ((hlayer ⟨u, hu⟩ hi₂ hlink hJ hh hhp heq' _ h₂ θ z).2 v hv).trans ?_
      exact inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε₁ (by simp only [q]; omega))
  -- A profile of the slow solution over the disk.
  have hab : u.eps ^ 2 * Rs < 3 / 2 + u.eps ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left (by linarith only [hR, hhi] : Rs ≤ D.hi) hε2.le
    linarith only [h₁, hεhi, hε2]
  have hDo := isOpen_outerSlowNear u.radius 18 (H.packet u).outerFinalWide
  obtain ⟨G, hG, hGp, hGa, hGe⟩ := exists_disk_profile hsol hab hDo (p := y) (ρ := 35 / 2) (n := m + 2 + 1) (fun z hz ↦ hnear hz) (by omega)
  have hGe' (κ : ℝ) (hκ : roundSlowPacketTime u.eps T.shift κ ∈ Ioo (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2)) (θ : Angles) (z : UnitSphere)
      (hz : u.eps * J * ‖(z : Space) - y‖ < 35 / 2) : OuterSlowStartNear u.eps T.shift P G κ θ z := by
    rw [hJ] at hz
    exact (hGe κ hκ θ z hz.le).mono fun q hq _ ↦ hq
  have href := H.contDiff_seedInnerReference D.small D.good hℓ ⟨u, hu⟩
  have hsol' : OuterSlowSolution u.eps T.shift (seedTaperEll N Λ aStar) (u.eps * J) (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) k
      (outerSlowNear u.radius 18 (H.packet u).outerFinalWide) (outerSlowStartVelocity (u.eps ^ 2 * Rs) height ref)
        (outerSlowStartPotential (u.eps ^ 2 * Rs) height ref) V P := by
    rw [hJ]
    exact hsol
  have hbd' : OuterSlowBounds u.eps Γ T.shift C₀ Rs (u.eps * J) (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) (m + 2)
      (outerSlowNear u.radius 18 (H.packet u).outerFinalWide) V P := by
    rw [hJ]
    exact hbd
  have hmain := hcore (show u.eps ∈ Ioo 0 e₁ from ⟨hε, by linarith only [hi₁, he₁]⟩) (J := J) (p := y) (ref := ref) (Gs := G) hJ₁
    (by rw [hJ]; exact hr₁) hh (fun z ↦ (hrate z).ne) href hG (outerExact_dampingPeriodic hhp)
    (outerExact_dampingPeriodic (H.seedInnerReference_periodic D.small D.good ⟨u, hu⟩)) (outerExact_dampingPeriodic hGp) hsol' hbd'
    (by omega) hDo (fun z hz ↦ by
      rw [hJ] at hz
      exact ⟨hnear hz.le, hGi z (hnear hz.le)⟩) hGa hGe' hL w hw θ
  -- The two profiles are equal near the point.
  have hyy : u.eps * J * ‖(y : Space) - y‖ < 35 / 2 := by
    rw [sub_self, norm_zero, mul_zero]
    norm_num
  set κ := height (u.eps ^ 2 * R₀, θ, (y : Space)) with hκ
  have hκm : roundSlowPacketTime u.eps T.shift κ ∈ Ioo (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) := by
    have ht : u.eps ^ 2 * R₀ ∈ Icc (u.eps ^ 2 * Rs) (u.eps ^ 2 * (R₀ + 1)) :=
      ⟨mul_le_mul_of_nonneg_left hR.le hε2.le, mul_le_mul_of_nonneg_left (by linarith only) hε2.le⟩
    have h₁ := hfl (hpar ht).2.2.1 (hpar ht).2.2.2 θ hyy [] (Nat.zero_le _)
    change |κ - (1 - u.eps ^ 2 * R₀ + u.eps ^ 2 * T.shift)| ≤ u.eps ^ (N₁ + 3) at h₁
    have h₂ : u.eps ^ (N₁ + 3) ≤ u.eps ^ 2 * u.eps := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hε.le hε₁ (by omega)
    have h₃ : u.eps ^ 2 * u.eps ≤ u.eps ^ 2 * ((R₀ - Rs) / 2) := mul_le_mul_of_nonneg_left hi₆ hε2.le
    have h₄ : 0 < u.eps ^ 2 * (R₀ - Rs) := mul_pos hε2 (sub_pos.mpr hR)
    have h₅ : u.eps ^ 2 * u.eps ≤ u.eps ^ 2 := mul_le_of_le_one_right hε2.le hε₁
    have h₆ := mul_le_mul_of_nonneg_left (by linarith only [hhi] : R₀ ≤ D.hi) hε2.le
    have h₇ := abs_le.mp h₁
    unfold roundSlowPacketTime
    exact ⟨by linarith only [h₇.2, h₂, h₃, h₄], by linarith only [h₇.1, h₂, h₅, h₆, hεhi]⟩
  have hGG : (fun z ↦ ref z - Gs z) =ᶠ[𝓝 ((κ, (θ, (y : Space))) : Phys)] fun z ↦ ref z - G z := by
    have hc : ContinuousAt (fun q : Phys ↦ ((q.1, q.2.2) : ℝ × Space)) (κ, (θ, (y : Space))) := by fun_prop
    filter_upwards [hGe κ hκm θ y (by rw [sub_self, norm_zero, mul_zero]; norm_num), hc.eventually (hGse κ hκm y hy)] with z hz hz'
    rw [hz, show Gs z = Gs (z.1, (0, z.2.2)) from hGsa z.1 z.2.1 0 z.2.2, hz']
  rw [(outerExactWord_congr hGG w).eq_of_nhds]
  exact hmain

end NLW
