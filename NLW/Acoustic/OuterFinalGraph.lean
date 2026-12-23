module

public import NLW.Acoustic.OuterFinalPrimitive
public import NLW.Acoustic.OuterExactPlacement
public import NLW.Acoustic.OuterExactQuietCubic
public import NLW.Acoustic.SeedInnerBounds
public import NLW.Acoustic.SeedFixedPointLow
public import NLW.Acoustic.SeedTaperActual
import NLW.Acoustic.SeedTaperFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The graphs of the actual histories

Section 4.1, (4.6), (4.8). For the traces of an inward history the graph data have the bounds of
`OuterExactGraphData` with a constant which depends on the angular parameters, the extension `η` of
the outgoing profile, the bounds of the envelopes and those of the traces, but not on the stage of
the history. So the positions of the graphs in `OuterExactGraphPlacement` are fixed before the
accuracies.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

namespace SeedTaperHistory

variable {N Λ : ℕ}

/-- The correction of the graphs on the sphere is bounded by the bound of the traces, for small `ε`. -/
theorem exists_outerFinal_correction_le {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas} {B : ℕ → ℝ} {c : ℝ}
    (hB : T.SeedInnerBounds B c) : ∃ ε₁ > (0 : ℝ), ∀ u : H.Index, u.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ},
      OuterExactQuietLink T u Hs → ∀ (θ : Angles) (y : UnitSphere), |Hs (θ, (y : Space))| ≤ B 0 := by
  obtain ⟨ε₁, hε₁, h⟩ := hB.correction 0
  refine ⟨ε₁, hε₁, fun u hu Hs hlink θ y ↦ ?_⟩
  obtain ⟨k, hk, hfront, hv⟩ := H.family.atlas.cover u y
  change k.1 = u at hk
  subst hk
  have h₁ := hlink k rfl _ hv θ
  have h₂ : H.family.atlas.point k (frameProjection (H.family.atlas.center k)
      (H.family.atlas.radius k.1 • (y : Space))) = y := H.family.atlas.point_projection (k := k) hfront
  rw [h₂] at h₁
  rw [h₁]
  exact h k hu _ hv _ [] le_rfl

/-- Section 4.1, (4.8), for the actual histories, with the order of the constants of the final
comparison. For the angular parameters, an admissible extension `η` of the outgoing profile, the
bounds `Be` of the envelopes and `B` of the traces there is a constant `Mg`. For all numbers `R₀`,
`C₀`, `0 < M₁ < M₁'` and `hi > 3` the following holds for every history with these bounds, a
logarithmic interval of length `M > M₁'` with the right end `hi`, corrections `e` for `r < 0` with
bounds `ε⁻¹`, and all small `ε`: there is a smooth periodic height with nonzero rate, equal to the
graph height of the history for `ε² (left + 5 / 2) ≤ s ≤ 3 / 2`, and the positions of the graphs are
those of `OuterExactGraphPlacement` with the first graph at `a = -M₁' log (1 / ε)`, above the lower
end `seedFixedPointLow M₁ C₀ ε` of the exact region. -/
theorem exists_outerFinal_placement (hN₁ : 1 ≤ N) (hΛ₁ : 0 < Λ) {η : ℝ} (hη : 0 < η)
    (hadm : OuterGlobalCapAdmissible N Λ η) {Be : ℕ → ℝ} (hBe : ∀ j, 0 ≤ Be j) (B : ℕ → ℝ) : ∃ Mg ≥ (0 : ℝ),
      ∀ (R₀ C₀ : ℝ) {M₁ M₁' : ℝ}, 0 < M₁ → M₁ < M₁' → ∀ {hi : ℝ}, 3 < hi →
      ∀ {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), H.HasTraces Be →
      ∀ {T : SeedTaperTraces H.family.atlas} {c : ℝ}, T.SeedInnerBounds B c →
      ∀ {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}, M₁' < M →
      let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
      ∀ {e : {u : H.Index // H.family.atlas.eps u ≤ ε₀} → Phys → ℝ},
      (∀ i, ContDiff ℝ ∞ (e i) ∧ AcousticPhysicalPeriodic (e i)) →
      (∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ r ∈ Ioo (A.left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
        |e i (i.1.eps ^ 2 * r, θ, (y : Space))| ≤ (i.1.eps)⁻¹ ∧
          |i.1.eps ^ 2 * fderiv ℝ (e i) (i.1.eps ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0)| ≤ (i.1.eps)⁻¹) →
      ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ}, ContDiff ℝ ∞ Hs →
        AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) → OuterExactQuietLink T i.1 Hs →
        let ε := i.1.eps
        let a := -(M₁' * Real.log (1 / ε))
        ∃ height : Phys → ℝ, ContDiff ℝ ∞ height ∧ AcousticPhysicalPeriodic height ∧
          (∀ t ∈ Icc (ε ^ 2 * (A.left i + 5 / 2)) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
            height (t, θ, (y : Space)) = outerExactGraphHeight ε T.shift
              (outerGlobalPrimitive (H.packet i.1) ε η hη) Hs (e i) (t, θ, (y : Space))) ∧
          OuterExactGraphPlacement ε (radialCut ε) (seedFixedPointLow M₁ C₀ ε) R₀ height a (a + 8 * Mg + 8) (ε ^ 2 * a)
            (ε ^ 2 * (a + 1)) (ε ^ 2 * (a + 2)) (ε ^ 2 * (a + 4 * Mg + 5))
              (1 + ε ^ 2 * (T.shift - a - 6 * Mg - 7)) (1 + ε ^ 2 * (T.shift - a - 2 * Mg - 4)) := by
  obtain ⟨Mq, hMq, hprim⟩ := exists_outerFinal_primitive_bound hη hadm hN₁ hΛ₁ (hBe 1)
  let Mg := max Mq (B 0)
  have hMg : 0 ≤ Mg := hMq.trans (le_max_left _ _)
  refine ⟨Mg, hMg, ?_⟩
  intro R₀ C₀ M₁ M₁' hM₁ hM₁' hi hhi₃ hN hΛ aStar d r H hBeH T c hT M ε₀ hM hhi hε₀ hMM A e he heb
  obtain ⟨ε₁, hε₁, heb⟩ := heb
  obtain ⟨ε₂, hε₂, hcorr⟩ := exists_outerFinal_correction_le hT
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hδ : 0 < M₁' - M₁ := sub_pos.mpr hM₁'
  have hδ' : 0 < M - M₁' := sub_pos.mpr hMM
  have hsm : Tendsto (fun ε : ℝ ↦ ε ^ 2 * (hi + 5)) (𝓝[>] 0) (𝓝 (0 ^ 2 * (hi + 5))) :=
    ((continuous_id.pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev := (((eventually_exists_outerExact_placement hMg M₁' R₀).and
    (hlog.eventually (eventually_ge_atTop ((8 * Mg + 8 + |R₀|) / M₁')))).and
      ((hlog.eventually (eventually_ge_atTop ((B 0 + 10 * Mg + 9 + |C₀| + 2) / (M₁' - M₁)))).and
        (hlog.eventually (eventually_ge_atTop (4 / (M - M₁')))))).and
          (hlog.eventually (eventually_ge_atTop (2 / M)))
  obtain ⟨ε₃, hε₃, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hε₃ : (0 : ℝ) < ε₃ := hε₃
  refine ⟨min (min ε₁ ε₂) (ε₃ / 2), by positivity, fun i hi' Hs hHs hHp hlink ↦ ?_⟩
  intro ε a
  have hi₁ : i.1.eps ≤ ε₁ := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hi₂ : i.1.eps ≤ ε₂ := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hi₃ : i.1.eps ≤ ε₃ / 2 := hi'.trans (min_le_right _ _)
  have hε : 0 < ε := i.1.eps_pos
  have hεle : ε ≤ 1 := (H.scales i.1).eps_le_one
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  obtain ⟨⟨⟨hplace, hl₁⟩, hl₂, hl₃⟩, hl₄⟩ := hev ⟨hε, by linarith only [hi₃, hε₃]⟩
  have hl₁ : 8 * Mg + 8 + |R₀| ≤ M₁' * Real.log (1 / ε) := by
    have := (div_le_iff₀ (hM₁.trans hM₁')).mp hl₁
    linarith only [this]
  have hl₂ : B 0 + 10 * Mg + 9 + |C₀| + 2 ≤ (M₁' - M₁) * Real.log (1 / ε) := by
    have := (div_le_iff₀ hδ).mp hl₂
    linarith only [this]
  have hl₃ : 4 ≤ (M - M₁') * Real.log (1 / ε) := by
    have := (div_le_iff₀ hδ').mp hl₃
    linarith only [this]
  have hleft : A.left i = -(M * Real.log (1 / ε)) - 1 := by
    change -M * Real.log ε⁻¹ - 1 = _
    rw [one_div]
    ring
  have hla : A.left i + 5 / 2 ≤ a := by
    rw [hleft]
    linarith only [hl₃]
  have ha₀ : a ≤ 0 := by linarith only [hl₁, abs_nonneg R₀, hMg]
  have hc₀ : |T.shift| ≤ B 0 := hT.shift
  have hdata : OuterExactGraphData Mg ε⁻¹ ε T.shift (ε ^ 2 * (A.left i + 5 / 2) - ε ^ 2) (3 / 2 + ε ^ 2)
      (outerGlobalPrimitive (H.packet i.1) ε η hη) Hs (e i) := by
    have henv (k y) : ‖fderiv ℝ ((H.packet i.1).envelope k) y‖ ≤ Be 1 := by
      have h := hBeH.envelope i.1 k 1 y
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h
    have hQ := fun x ↦ hprim (H.packet i.1) henv ε hε hεle x
    have hr {s : ℝ} (hs : s ∈ Icc (ε ^ 2 * (A.left i + 5 / 2) - ε ^ 2) (3 / 2 + ε ^ 2)) (hs₁ : s ≤ ε ^ 2) :
        s / ε ^ 2 ∈ Ioo (A.left i + 1) (hi - 1) ∧ ε ^ 2 * (s / ε ^ 2) = s := by
      refine ⟨⟨?_, ?_⟩, mul_div_cancel₀ _ hε2.ne'⟩
      · rw [lt_div_iff₀ hε2]
        linarith only [hs.1, hε2]
      · rw [div_lt_iff₀ hε2]
        have := mul_lt_mul_of_pos_right (show 1 < hi - 1 by linarith only [hhi₃]) hε2
        linarith only [hs₁, this]
    exact
      { Q_smooth := contDiff_outerGlobalPrimitive _ hη hadm hN₁ hΛ₁ ε
        H_smooth := hHs
        e_smooth := (he i).1
        Q_periodic := acousticPhysicalPeriodic_outerGlobalPrimitive _ hη hadm hN₁ hΛ₁ ε
        H_periodic := hHp
        e_periodic := (he i).2
        size_nonneg := (inv_pos.mpr hε).le
        c₀_bound := hc₀.trans (le_max_right _ _)
        Q_bound := fun s _ θ y ↦ (hQ _).1.trans (le_max_left _ _)
        H_bound := fun θ y ↦ (hcorr i.1 hi₂ hlink θ y).trans (le_max_right _ _)
        Q_time := fun s _ θ y ↦ (hQ _).2.trans (le_max_left _ _)
        e_bound := fun s hs hs₁ θ y ↦ by
          obtain ⟨h₁, h₂⟩ := hr hs hs₁
          have h := (heb i hi₁ _ h₁ θ y).1
          rwa [show i.1.eps ^ 2 * (s / ε ^ 2) = s from h₂] at h
        e_time := fun s hs hs₁ θ y ↦ by
          obtain ⟨h₁, h₂⟩ := hr hs hs₁
          have h := (heb i hi₁ _ h₁ θ y).2
          rwa [show i.1.eps ^ 2 * (s / ε ^ 2) = s from h₂] at h }
  refine hplace (mul_inv_cancel₀ hε.ne').le ?_ le_rfl (mul_le_mul_of_nonneg_left hla hε2.le) le_rfl ?_ ?_ hdata
  · exact mul_nonpos_of_nonneg_of_nonpos hε2.le (hla.trans ha₀)
  · linarith only [hl₁, neg_abs_le R₀]
  · unfold seedFixedPointLow
    have h₁ : M₁ * Real.log ε⁻¹ + C₀ + 1 < T.shift - a - 10 * Mg - 9 := by
      rw [← one_div]
      linarith only [hl₂, le_abs_self C₀, neg_le_of_abs_le hc₀]
    have h₂ := mul_lt_mul_of_pos_left h₁ hε2
    linarith only [h₂]

end SeedTaperHistory

end NLW
