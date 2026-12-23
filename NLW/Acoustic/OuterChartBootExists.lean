module

public import NLW.Acoustic.OuterChartBootMatched

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outgoing solution up to `s = 3 / 2` from local continuation

Section 4.4, Proposition 4.6, for the difference system (4.19) of actual outgoing profiles on the
shrinking disks. The local Cauchy theory of Appendix B.2 at fixed parameters is a hypothesis; the
estimates which allow finitely many continuation steps are proved.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology ContDiff

/-- The points over the shrinking disks at times strictly between `s₀ = ε² R₀`
and `s`, on the chart with real angles. -/
@[expose] def outerChartRegion (C ε R₀ r : ℝ) (o : ℝ × ℝ) (s : ℝ) : Set OuterChartPoint :=
  {z | z.1 ∈ Ioo (ε ^ 2 * R₀) s ∧ bootRadius o z.2.1 < ChartSystem.chartRadius C ε R₀ r z.1}

theorem section_mem_region {C ε R₀ r s t : ℝ} {o : ℝ × ℝ} (ht : t ∈ Ioo (ε ^ 2 * R₀) s)
    {x : BootPlane} (hx : x ∈ bootSlabDisk C ε R₀ r o t) :
    (t, outerChartSection x) ∈ outerChartRegion C ε R₀ r o s := by
  rw [bootSlabDisk_eq] at hx
  exact ⟨ht, mem_chartDisk.mp hx⟩

/-- A smooth periodic solution `(w₁, p₁)` of (4.19) over the shrinking disks up to time `s`, with `R
≠ 0` and with the initial bounds (4.24). No bound at later times is included.
-/
structure IsOuterSolution (O : OuterProfile) (F : OuterFrame) (ε : ℝ) (J : ℕ)
    (C R₀ r : ℝ) (o : ℝ × ℝ) (j : ℕ) (c₀ c₁ s : ℝ) (w : OuterChartPoint → ℝ)
    (p : Fin 2 → OuterChartPoint → ℝ) : Prop where
  smooth_w : ContDiff ℝ ∞ w
  periodic_w : OuterChartPeriodic w
  smooth_p : ∀ v, ContDiff ℝ ∞ (p v)
  periodic_p : ∀ v, OuterChartPeriodic (p v)
  ne_zero : ∀ z, O.speed F ε z + w z ≠ 0
  start : ε ^ 2 * R₀ < s
  stop : s ≤ 3 / 2
  solves : (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j)
    (outerChartRegion C ε R₀ r o s)
  initial : (O.jetSystem F ε J w p).IsInitialPointwise ε C R₀ r o j c₀ c₁

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

/-- Section 4.4, Proposition 4.6, given the local Cauchy theory. The hypotheses `hstart` and `hext`
are at fixed parameters `i`, `R₀`: there is a solution on a short interval, and every solution up to
`s < 3 / 2` which satisfies (4.23) up to `s` gives a solution up to `s + δ`, or up to `3 / 2`, where
`δ > 0` may depend on all parameters, but not on `s` or on the solution. Then there is a solution up
to `s = 3 / 2`, and it satisfies (4.23). -/
theorem exists_solution_three_halves {J : ℕ} (hJ : 0 < J) (j : ℕ) (hj : 8 ≤ j)
    (h : OuterProfileBounds (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O)
    (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) {κ C : ℝ} (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C)
    (hκ : ∀ i v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ c₁ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ →
      ∀ {r : ℝ} {o : ℝ × ℝ}, 3 + 4 * C ≤ r →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω i) →
      (∃ s w p, IsOuterSolution (O i) (F i) (ε i) J C R₀ r o j c₀ c₁ s w p) →
      (∃ δ > (0 : ℝ), ∀ s < 3 / 2, ∀ w p,
        IsOuterSolution (O i) (F i) (ε i) J C R₀ r o j c₀ c₁ s w p →
        (∀ t ∈ Icc (ε i ^ 2 * R₀) s,
          ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ r o j t) →
        ∃ w' p', IsOuterSolution (O i) (F i) (ε i) J C R₀ r o j c₀ c₁
          (min (s + δ) (3 / 2)) w' p') →
      ∃ w p, IsOuterSolution (O i) (F i) (ε i) J C R₀ r o j c₀ c₁ (3 / 2) w p ∧
        ∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
          ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ r o j t := by
  obtain ⟨Q, hQ, Rmin, hRmin, hcontrol⟩ := h.exists_out_control hJ j hj hm hF hC hCκ hκ hc₀
  refine ⟨Q, hQ, Rmin, hRmin, fun R₀ hR c₁ hc₁ ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hb⟩ := hcontrol R₀ hR c₁ hc₁
  refine ⟨ε₁, hε₁, ?_⟩
  rintro i hi r o hr hΩ ⟨s₁, w₀, p₀, hsol⟩ ⟨δ, hδ, hext⟩
  have hR1 : 1 ≤ R₀ := hRmin.trans hR
  have bounds {s : ℝ} {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
      (hs : IsOuterSolution (O i) (F i) (ε i) J C R₀ r o j c₀ c₁ s w p) :
      ∀ t ∈ Icc (ε i ^ 2 * R₀) s,
        ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ r o j t := by
    refine hb i hi hs.smooth_w hs.periodic_w hs.smooth_p hs.periodic_p hs.ne_zero hs.solves
      hs.start hs.stop (fun t ht ↦ ?_) (fun t ht ↦ hΩ t ⟨ht.1, ht.2.trans hs.stop⟩)
      (fun t ht x hx ↦ section_mem_region ht hx) hs.initial
    have h₁ := outgoingReach_le (by linarith only [hC] : 0 ≤ C) (h.small i).1 hR1 ht.1
      (ht.2.trans hs.stop)
    unfold ChartSystem.chartRadius
    linarith only [h₁, hr]
  obtain ⟨⟨w, p⟩, hwp⟩ := exists_of_steps (T := 3 / 2)
    (P := fun s (q : (OuterChartPoint → ℝ) × (Fin 2 → OuterChartPoint → ℝ)) ↦
      IsOuterSolution (O i) (F i) (ε i) J C R₀ r o j c₀ c₁ s q.1 q.2) hsol.stop hδ
    ⟨(w₀, p₀), hsol⟩ fun q s hs hq ↦ by
      obtain ⟨w', p', h'⟩ := hext s hs q.1 q.2 hq (bounds hq)
      exact ⟨(w', p'), h'⟩
  exact ⟨w, p, hwp, bounds hwp⟩

end OuterProfileBounds

end NLW
