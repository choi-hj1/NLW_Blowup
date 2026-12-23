module

public import NLW.Acoustic.OuterChartDataExact
public import NLW.Acoustic.OuterChartDataPhysical
public import NLW.Acoustic.OuterChartDataBridge

import Mathlib.Tactic.Linarith

/-! # The difference system of the leading outgoing problem

Section 4.4, (4.19) and (4.20), for the potential `G^out` of (4.15) and the graphs `B = 1 - s + ε²
(Q^out + c₀) + ε³ B₁`. Assuming the uniform bounds of the data and of the graphs, an exact solution
of the flat equation near a graph, for small `ε`, gives smooth periodic unknowns which solve the
difference system near a given closed set. The existence of the solution is a hypothesis. The
passage to a system of jets is `exists_isSystem` in `OuterChartDataBridge`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε a : P → ℝ} {I : P → OuterChartInput} {g : P → OuterChartShift}

/-- The outgoing potential is periodic in the angles for radii in `(-1, 1)`. -/
theorem outerChartPhysical_turn (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartPhysicalDomain) (k : Fin 2) :
    outerChartPhysical N Λ (ε i) (I i) (q + outerChartTurn k) =
      outerChartPhysical N Λ (ε i) (I i) q := by
  have hε := (h.small i).1.ne'
  have h₁ : outerChartUnscale (ε i) (q + outerChartTurn k) =
      outerChartUnscale (ε i) q + outerChartTurn k := by
    refine Prod.ext ?_ rfl
    change (q.1 + 0 - 1) / ε i = (q.1 - 1) / ε i + 0
    rw [add_zero, add_zero]
  rw [outerChartPhysical_eq hε]
  dsimp only
  rw [h₁]
  exact h.potential_torus hN hΛ i _ (outerChartUnscale_mem hε hq) k

/-- Section 4.4, (4.19), for the leading outgoing problem. The hypotheses are the uniform bounds for
the outgoing data and for the graphs. There are a clamp and a threshold `ε₀`, chosen before the
member `i` of the family, so before the chart, the envelope and the scale, such that the profiles
satisfy the bounds of every order for the members with `ε ≤ ε₀`. For each of them and each exact
solution `G` of the flat equation near its graph over an open region `U` of `(a, 13 / 8)` times the
set `disk` of slow positions, there are smooth periodic unknowns which near a given closed set `K ⊆
U` are the differences to the outgoing velocity and the scaled gradients of the differences to the
outgoing potential, and solve the difference system there. The existence of `G` is a hypothesis. -/
theorem exists_outerChartActual_unknowns (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N)
    (hΛ : 4 ≤ Λ) (hg : OuterChartShiftBounds N Λ ε a I g) : ∃ χ : ℝ → ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ n, OuterProfileBounds n (fun i : {i // ε i ≤ ε₀} ↦ ε i.1)
        (fun i ↦ outerChartGraphRegion (a i.1))
        (fun i ↦ outerChartActual N Λ (ε i.1) (I i.1) (g i.1) χ)
        fun _ ↦ outerChartActualFrame N Λ) ∧
      (∀ n, OuterProfileSlow n (fun i : {i // ε i ≤ ε₀} ↦ ε i.1)
        (fun i ↦ outerChartGraphRegion (a i.1))
        fun i ↦ outerChartActual N Λ (ε i.1) (I i.1) (g i.1) χ) ∧
      ∀ i, ε i ≤ ε₀ → ∀ {U K : Set (ℝ × (ℝ × ℝ))} {W : Set OuterChartPoint}
        {G : OuterChartPoint → ℝ}, IsOpen U → IsClosed K → K ⊆ U →
        (∀ x ∈ U, x.1 ∈ Ioo (a i) (13 / 8) ∧ x.2 ∈ (I i).disk) →
        OuterChartExact (outerChartActual N Λ (ε i) (I i) (g i) χ) (outerChartActualFrame N Λ)
          (ε i) (ε i ^ 2 * (I i).source) U W G →
        ∃ (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) (V : Set (ℝ × (ℝ × ℝ))),
          ContDiff ℝ ∞ w ∧ OuterChartPeriodic w ∧ (∀ v, ContDiff ℝ ∞ (p v)) ∧
          (∀ v, OuterChartPeriodic (p v)) ∧
          (∀ z, (outerChartActual N Λ (ε i) (I i) (g i) χ).speed (outerChartActualFrame N Λ)
            (ε i) z + w z ≠ 0) ∧
          IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
          (∀ z, outerChartSlowPoint z ∈ V →
            w z = (outerChartActual N Λ (ε i) (I i) (g i) χ).graphDifference (ε i)
              (OuterProfile.radialVelocity G)
              (OuterProfile.radialVelocity (outerChartPhysical N Λ (ε i) (I i))) z ∧
            ∀ v, p v z = outerDir ((outerChartActualFrame N Λ).Y (ε i) v)
              ((outerChartActual N Λ (ε i) (I i) (g i) χ).graphDifference (ε i) G
                (outerChartPhysical N Λ (ε i) (I i))) z / ε i) ∧
          ((outerChartActual N Λ (ε i) (I i) (g i) χ).system (outerChartActualFrame N Λ)
            (ε i) w p).Solves (ε i)
              (fun j v ↦ outerCoeff ((outerChartActualFrame N Λ).Y (ε i) v) j)
              (outerChartSlowPoint ⁻¹' V) := by
  obtain ⟨χ, ε₀, hε₀, hb, hm, h34, hr⟩ := exists_outerChartActual h hN hΛ hg
  refine ⟨χ, ε₀, hε₀, hb, hm, fun i hi U K W G hU hK hKU hUa E ↦ ?_⟩
  have hε := (h.small i).1.ne'
  let O := outerChartActual N Λ (ε i) (I i) (g i) χ
  let F := outerChartActualFrame N Λ
  have hQ : OuterChartPeriodic O.Q := (hm 0).Q ⟨i, hi⟩
  have hS : OuterChartPeriodic (O.speed F (ε i)) :=
    (hQ.directional (0, F.D)).map₂ ((hm 0).r ⟨i, hi⟩) fun u v ↦ 1 + ε i * u + ε i ^ 2 * v
  have hx (z : OuterChartPoint) (hz : outerChartSlowPoint z ∈ U) :=
    hr i hi z (hUa _ hz).1 (outerChartUnscale (ε i) (O.graphPoint (ε i) z)) rfl
  have hd (z : OuterChartPoint) (hz : outerChartSlowPoint z ∈ U) :
      O.graphPoint (ε i) z ∈ outerChartPhysicalDomain := by
    have h₄ : 1 + ε i * (outerChartUnscale (ε i) (O.graphPoint (ε i) z)).1 ∈ Ioo (-1 : ℝ) 1 :=
      (hx z hz).1
    rwa [outerChartUnscale_one hε] at h₄
  exact E.exists_unknowns hε ((hb 0).smooth ⟨i, hi⟩) hQ hS (h34 i hi) hU hK hKU
    isOpen_outerChartPhysicalDomain (outerChartPhysical_smooth h hN hΛ i) hd
    (fun z hz k ↦ outerChartPhysical_turn h hN hΛ i (hd z hz) k)
    (fun z hz ↦ (outerChartPhysical_velocity h hN hΛ i (hd z hz)).trans (hx z hz).2.2.1.symm)
    fun z hz ↦ by
      have hv : outerChartVelocity N Λ (ε i) (I i)
          (outerChartUnscale (ε i) (O.graphPoint (ε i) z)) ≠ 0 :=
        ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hx z hz).2.1.1).ne'
      rw [outerChartPhysical_residual h hN hΛ i (hd z hz) (hUa _ hz).2 hv, (hx z hz).2.2.2]

end NLW
