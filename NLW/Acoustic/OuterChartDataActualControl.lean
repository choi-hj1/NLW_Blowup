module

public import NLW.Acoustic.OuterChartDataActualSystem
public import NLW.Acoustic.OuterChartBootMatched

import Mathlib.Tactic.Linarith

/-! # The bootstrap bounds for the leading outgoing problem

Section 4.4, (4.23): the closed bootstrap for the difference system, applied to the system of the
potential `G^out` of (4.15), for a family satisfying `OuterChartInputBounds` whose graphs satisfy
`OuterChartShiftBounds`. The existence of the exact solution and the matching with the transition
approximation at the initial time are hypotheses.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε a : P → ℝ} {I : P → OuterChartInput} {g : P → OuterChartShift}

/-- For any functions `w`, `p` and any comparison data there is an `OuterInitialLayer`
with these unknowns and these data. No smoothness or matching is asserted. -/
theorem exists_outerChartInitialLayer {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} (F : OuterFrame) (e : ℝ)
    (Γ C₂ rest : InwardTraceParameters → ℝ) (layer gap : OuterChartPoint → ℝ)
    (mean : ℝ × ℝ → ℝ) : ∃ L : OuterInitialLayer, L.w = w ∧ L.p F e = p ∧ L.Γ = Γ ∧
      L.C₂ = C₂ ∧ L.layer = layer ∧ L.gap = gap ∧ L.mean = mean ∧ L.rest = rest :=
  ⟨⟨Γ, C₂, fun z ↦ w z - layer z, layer, fun v z ↦ p v z - e⁻¹ * outerDir (F.Y e v) gap z, gap,
    mean, rest⟩, funext fun _ ↦ sub_add_cancel _ _, funext fun _ ↦ funext fun _ ↦
      sub_add_cancel _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Section 4.4, (4.23), for the leading outgoing problem. The order of the constants is: the clamp
and the transport bound `κ`; the reach constant `C`; `Q` and `Rmin`; `R₀`; `T`; and then `ε₁`. The
member `i`, that is the chart, the envelope and the scale, comes last. For an exact solution `G`
over an open region which contains the closure of the shrinking disks up to `s ≤ 3 / 2`, the
unknowns of the difference system satisfy the bounds on these disks as soon as they match the
transition approximation at `s₀ = ε² R₀`. The existence of `G` and the matching are hypotheses.
-/
theorem exists_outerChartActual_control (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N)
    (hΛ : 4 ≤ Λ) (hg : OuterChartShiftBounds N Λ ε a I g) (j : ℕ) (hj : 8 ≤ j) : ∃ χ : ℝ → ℝ, ∃ κ : ℝ, ∀ C, 4 ≤ C → 3 * κ ≤ C → ∀ {Γmax D : ℝ}, 0 < Γmax →
      0 ≤ D → ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ T ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ),
      ∀ i, ε i ≤ ε₁ → ∀ {U : Set (ℝ × (ℝ × ℝ))} {W : Set OuterChartPoint}
        {G : OuterChartPoint → ℝ} {r s : ℝ} {o : ℝ × ℝ}, IsOpen U →
        (∀ x ∈ U, x.1 ∈ Ioo (a i) (13 / 8) ∧ x.2 ∈ (I i).disk) →
        OuterChartExact (outerChartActual N Λ (ε i) (I i) (g i) χ) (outerChartActualFrame N Λ)
          (ε i) (ε i ^ 2 * (I i).source) U W G →
        ε i ^ 2 * R₀ < s → s ≤ 3 / 2 → 3 + 4 * C ≤ r →
        closure {x : ℝ × (ℝ × ℝ) | x.1 ∈ Icc (ε i ^ 2 * R₀) s ∧
          bootLevel C (ε i) R₀ r x.1 < -bootRadius o x.2} ⊆ U →
        ∃ (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) (V : Set (ℝ × (ℝ × ℝ))),
          ContDiff ℝ ∞ w ∧ (∀ v, ContDiff ℝ ∞ (p v)) ∧
          IsOpen V ∧ (∀ t ∈ Icc (ε i ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
            (t, x.2) ∈ V) ∧
          (∀ z, outerChartSlowPoint z ∈ V →
            w z = (outerChartActual N Λ (ε i) (I i) (g i) χ).graphDifference (ε i)
              (OuterProfile.radialVelocity G)
              (OuterProfile.radialVelocity (outerChartPhysical N Λ (ε i) (I i))) z ∧
            ∀ v, p v z = outerDir ((outerChartActualFrame N Λ).Y (ε i) v)
              ((outerChartActual N Λ (ε i) (I i) (g i) χ).graphDifference (ε i) G
                (outerChartPhysical N Λ (ε i) (I i))) z / ε i) ∧
          ∀ L : OuterInitialLayer, L.w = w → L.p (outerChartActualFrame N Λ) (ε i) = p →
            (∀ x ∈ bootSlabDisk C (ε i) R₀ r o (ε i ^ 2 * R₀),
              L.Matches (j + 1) (ε i) R₀ T Γmax D (outerChartSection x)) →
            ∀ t ∈ Icc (ε i ^ 2 * R₀) s,
              ((outerChartActual N Λ (ε i) (I i) (g i) χ).jetSystem (outerChartActualFrame N Λ)
                (ε i) (10 * N) w p).IsOutControl Q (ε i) C R₀ r o j t := by
  obtain ⟨χ, ε₀, hε₀, hb, hm, hex⟩ := exists_outerChartActual_unknowns h hN hΛ hg
  obtain ⟨B, hB⟩ := (hb 0).frame
  choose A hA₀ hA using fun v : Fin 2 ↦ ((hb 0).Q.dir (V := fun i ↦
    (outerChartActualFrame N Λ).Y (ε i.1) v) (C := B) fun i j ↦ (hB i j).2 v).bound
  refine ⟨χ, 2 * (A 0 + A 1), fun C hC hCκ Γmax D hmax hD ↦ ?_⟩
  have hκ (i : {i // ε i ≤ ε₀}) (v) (z) (hz : z ∈ outerChartGraphRegion (a i.1)) :
      |outerDir ((outerChartActualFrame N Λ).Y (ε i.1) v)
        (outerChartActual N Λ (ε i.1) (I i.1) (g i.1) χ).Q z| ≤ 2 * (A 0 + A 1) / 2 := by
    refine (hA v i z hz).trans ?_
    fin_cases v
    · change A 0 ≤ _
      linarith [hA₀ 1]
    · change A 1 ≤ _
      linarith [hA₀ 0]
  obtain ⟨Q, hQ, Rmin, hRmin, hR⟩ := (hb _).exists_out_control_of_matches (J := 10 * N)
    (by omega) j hj (hm _) (fun _ ↦ rfl) hC hCκ hκ hmax hD
  refine ⟨Q, hQ, Rmin, hRmin, fun R₀ hR₀ T hT ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hc⟩ := hR R₀ hR₀ T hT
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun i hi U W G r s o hU hUa E hs hs' hr hKU ↦ ?_⟩
  have hi₀ := hi.trans (min_le_left _ _)
  obtain ⟨w, p, V, hw, hwp, hp, hpp, hne, hV, hKV, hVU, hag, hsol⟩ :=
    hex i hi₀ hU isClosed_closure hKU hUa E
  have hin (t) (ht : t ∈ Icc (ε i ^ 2 * R₀) s) (x) (hx : x ∈ bootSlabDisk C (ε i) R₀ r o t) :
      (t, x.2) ∈ V := hKV (subset_closure ⟨ht, hx⟩)
  refine ⟨w, p, V, hw, hp, hV, hin, hag, fun L hLw hLp hL ↦ ?_⟩
  subst hLw hLp
  refine hc ⟨i, hi₀⟩ (hi.trans (min_le_right _ _)) (hV.preimage
    contDiff_outerChartSlowPoint.continuous) hw hwp hp hpp hne hsol hs hs' hr
    (fun t ht x hx ↦ (hUa _ (hVU (hin t ht x hx))).1)
    (fun t ht x hx ↦ hin t (Ioo_subset_Icc_self ht) x hx) hL

end NLW
