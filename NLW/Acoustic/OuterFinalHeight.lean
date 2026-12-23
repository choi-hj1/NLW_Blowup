module

public import NLW.Acoustic.OuterFinalRefs
import NLW.Acoustic.OuterFinalWords
import NLW.Acoustic.OuterChartRefActual
import NLW.Acoustic.SeedTaperFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the height over the charts of the actual histories

Section 6.3. For the chart references of a history the height of the graphs has words of polynomial
size at the directions with slow distance at most twice the scale of the packets to the center of
the chart, for `ε² R₀ ≤ t ≤ 3 / 2`.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

private theorem radius_le {R : ℝ} (hR : 0 ≤ R) {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ (2 * R) ^ 2) :
    bootRadius 0 z ≤ 1 + 2 * R := by
  unfold bootRadius
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [sub_zero]
  change 1 + (z.1 ^ 2 + z.2 ^ 2) ≤ _
  linarith only [hz, hR]

private theorem norm_frame (c : UnitSphere) (v : Fin 2) : ‖outerChartRefFrame c v‖ ≤ 1 := by
  have h : ‖outerChartRefFrame c v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, outerChartRefFrame_orthonormal, ite_eq_left rfl]
  nlinarith only [h, norm_nonneg (outerChartRefFrame c v)]

/-- The words of the height through order `M + 2` over the chart `l`, for a chart reference with the bounds of order `M` and the exponent `q`. The constant depends on `M`
and on the constant `C₁` of the chart bounds only. -/
theorem SeedTaperHistory.exists_outerFinal_height_word {N Λ : ℕ} (hNl : 2457600 ≤ N) (M : ℕ) (C₁ : ℝ) : ∃ Kw ≥ (1 : ℝ),
    ∀ {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r) {T : SeedTaperTraces H.family.atlas}
      {J₀ n : ℕ} (D : OuterChartLayer T J₀ n) {I : H.OuterChartPackets → OuterChartInput} {ℓ K J : ℝ} {m q : ℕ} {u : H.Index} {l : Fin (H.packet u).count} {Gl : Phys → ℝ},
      H.OuterFinalChart D I ℓ K C₁ J m M q u l Gl → u.eps * J = u.radius → 1 ≤ J → u.eps ^ 2 * outerChartStart n < 3 / 2 →
      ∀ {height : Phys → ℝ}, ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
      ∀ {η : ℝ} (hη : 0 < η) {Hs : Angles × Space → ℝ} {e : Phys → ℝ}, OuterExactQuietLink T u Hs →
      (∀ t ∈ Ioo (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) =
        outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        u.radius * ‖(y : Space) - (H.packet u).centers l‖ ≤ 2 * u.packetScale → ∀ v : List MixedLetter, v.length ≤ M + 2 →
          |dampingAmbientWord J height v (t, (θ, (y : Space)))| ≤ Kw * (u.eps ^ q)⁻¹ := by
  obtain ⟨Kw, hKw, h⟩ := exists_outerFinal_height_word_chart M C₁
  refine ⟨Kw, hKw, ?_⟩
  intro hN hΛ aStar d r H T J₀ n D I ℓ K J m q u l Gl hchart hJ hJ₁ hstart height hh hhp η hη Hs e hlink heq t ht θ y hy v hv
  obtain ⟨C, Q, O, G, w₀, g₀, W, w, p, g, -, hsol, -, hg, hgp, hnear, -⟩ := hchart
  have hε := u.eps_pos
  have hR₂ := two_le_outerChartStart n
  have hD : 1 ≤ u.packetScale := le_trans (by norm_num) (H.scales u).twenty_le
  have hr : 0 ≤ u.radius := zero_le_one.trans (H.packet u).radius_ge_one
  have hε2 : u.eps ^ 2 ≤ u.eps ^ 2 * outerChartStart n :=
    le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hR₂])
  refine h (s := fun t ↦ 2 / 3 * t) (F := outerChartActualFrame N Λ) (O := O) (g := g) (w := w) (p := p) hε.ne' hJ₁
    (norm_frame ((H.packet u).centers l)) hstart hh hhp (fun t ht ↦ ?_) (fun t ht ↦ ?_) t ht v hv
  · have h₁ := H.outerChartRef_graph hNl hlink l (O := O) hJ (by linarith only [hD] : 15 / 4 * u.packetScale ≤ 5 * u.packetScale)
      hsol.height hη e (t := t) (y := y) ⟨hε2.trans_lt ht.1, ht.2⟩ (by linarith only [hy, hD])
    have h₂ : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (t, y), p.1 ∈ Ioo (0 : ℝ) (3 / 2) :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds ((pow_pos hε 2).trans (hε2.trans_lt ht.1)) ht.2)
    filter_upwards [h₁, h₂] with p hp hp' θ
    exact (heq p.1 hp' θ p.2).trans (hp θ)
  · refine (hnear (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ)
      (t, (θ, (y : Space)))) ht ?_).2
    have h₁ : (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ)
        (t, (θ, (y : Space)))).2.1 = frameProjection ((H.packet u).centers l) ((u.eps * J) • (y : Space)) := by
      rw [outerChartRefMap_packet]
    rw [h₁]
    refine radius_le (by linarith only [hD]) ((outerChartRef_planarNorm_le (u.eps * J) _ y).trans ?_)
    refine pow_le_pow_left₀ (mul_nonneg (by rwa [hJ]) (norm_nonneg _)) ?_ 2
    rwa [hJ]

end NLW
