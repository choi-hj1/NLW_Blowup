module

public import NLW.Scalar.BackwardCapGain
public import NLW.Scalar.BackwardCapTestBound

import NLW.Scalar.BackwardSmoothWeight

/-! # All-order estimates on the physical backward inverse graph -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "κ" => (2 * Real.pi)
local notation "Lp[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)

/-- On the inverse tail the schedule scale is at most one. -/
theorem sourceScheduleScale_le_one_of_tail {h δ a : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ha : Real.log h / δ < a) : ∀ t ∈ Ioi a, sourceScheduleScale h δ t ≤ 1 := by
  intro t ht
  have hp : 0 < sourceScheduleScale h δ t := mul_pos hh (Real.exp_pos _)
  have hl := (log_inv_sourceScheduleScale_pos_iff hh hδ).2 (ha.trans ht)
  rw [Real.log_inv, Left.neg_pos_iff] at hl
  exact ((Real.log_neg_iff hp).mp hl).le

/-- For each spatial order and fixed output exponent, a single source exponent
suffices for the field and its physical time derivative on the inverse graph. -/
theorem backwardWavePhysicalOutputs_all_order_gain
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i l, ContDiff ℝ ∞ (d i l))
    {h δ γ a : ℝ} {S t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) (b : ℝ)
    (G : Lp[a] →L[ℝ] (Lp[a] × Lp[a]))
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hS ha z,
        (backwardWaveEncodedField (γ := γ) hh hδ ht hS ha z,
          backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hS ha z)))) =
      (fun y ↦ G y).graph)
    (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {c R ell : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hell : 0 < ell)
    (hcoerc : 1 ≤ c ^ 2 * min 1 (ell * κ ^ 2))
    (hβ : ∀ t ∈ Ioi a, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 2 ((β i).profile t) ≤ R)
    (hg : ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constant t‖ ≤ R ∧ backwardBesselMoment 1 ((g i j).profile t) ≤ R)
    (hgt : ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constantDeriv t‖ ≤ R ∧
      backwardBesselMoment 0 ((g i j).profileDeriv t) ≤ R)
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((β i).constantDeriv t) ((β i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hmetric : ∀ t i l x, backwardBesselPhysicalCoefficient ((g i l).constant t) ((g i l).profile t) x =
      (d i l (t, x) : ℂ))
    (hsymm : ∀ t ∈ Ioi a, ∀ x i l, d i l (t, x) = d l i (t, x))
    (helliptic : ∀ t ∈ Ioi a, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ l, d i l (t, x) * (η i * η l))
    (Lβ Hβ Lg Hg K : ℕ → ℝ)
    (hLβ : ∀ i, 0 ≤ Lβ i) (hHβ : ∀ i, 0 ≤ Hβ i)
    (hLg : ∀ i, 0 ≤ Lg i) (hHg : ∀ i, 0 ≤ Hg i)
    (hβcomm : ∀ ρ ≥ 1, ∀ j : ℕ, ∀ t ∈ Ioi a, ∀ s : ℤ, 0 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator (backwardCapMap ρ (j + 1)) (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap ρ (j + 1)) (backwardCapMap ρ j)
          (Lβ j) (Hβ j * sourceScheduleScale h δ t ^ (-K j)) x)
    (hgcomm : ∀ ρ ≥ 1, ∀ j : ℕ, ∀ t ∈ Ioi a, ∀ i l x,
      ‖backwardCapCommutator (backwardCapMap ρ (j + 1)) (backwardBesselCoefficient 1 0 ((g i l).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap ρ (j + 1)) (backwardCapMap ρ j)
          (Lg j) (Hg j * sourceScheduleScale h δ t ^ (-K j)) x) :
    ∀ (k : ℕ) (A : ℝ), ∃ D : ℝ, A ≤ D ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : Lp[a],
        let W := backwardWaveWeight h δ γ S t
        let U (p s : ℝ) := sourceScheduleScale h δ s ^ (-p)
        let μ := backwardSourceMeasure a
        let F := fun q ↦ backwardBracketWeight (U D) (k : ℤ) q • backwardDecode W 1 y q
        let Z := fun q ↦ backwardBracketWeight (U A) ((k : ℤ) + 1) q • backwardDecode W 0 (G y).1 q
        let T := fun q ↦ backwardBracketWeight (U A) (k : ℤ) q • backwardDecode W 1 (G y).2 q
        MemLp F 2 μ →
          (MemLp Z 2 μ ∧ lpNorm Z 2 μ ≤ C * lpNorm F 2 μ) ∧
          (MemLp T 2 μ ∧ lpNorm T 2 μ ≤ C * lpNorm F 2 μ) := by
  intro k A
  obtain ⟨D, hD, C, hC, hbound⟩ := exists_weighted_backwardCapWaveTest_le
    hB hd hh hδ (sourceScheduleScale_le_one_of_tail hh hδ ha) k A b β g hc hR hell hcoerc
    hβ hg hgt hmatch hmatchDeriv hmetric hsymm helliptic Lβ Hβ Lg Hg K hLβ hHβ hLg hHg
    (fun ρ hρ j _ ↦ hβcomm ρ hρ j) (fun ρ hρ j _ ↦ hgcomm ρ hρ j)
  refine ⟨D, hD, C * (k + 1 : ℝ), mul_nonneg hC (by positivity), ?_⟩
  intro y
  dsimp only
  intro hy
  refine backwardWavePhysicalOutputs_capped_gain (γ := γ) hh hδ ht hS ha b hB hd G hgraph
    k A D C hC (fun _ ↦ D) (fun _ _ ↦ le_rfl) ?_ y hy
  intro ρ hρ z
  refine (hbound ρ hρ z).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact Finset.single_le_sum (f := fun i ↦ lpNorm (fun q ↦
    backwardCappedWeight (fun s ↦ sourceScheduleScale h δ s ^ (-D)) 0 i ρ q •
      backwardWaveSpatialFourier (backwardTestWave B (backwardHalfDivergenceShift B b) d z) q)
      2 (backwardSourceMeasure a)) (fun _ _ ↦ lpNorm_nonneg) (Finset.mem_range.mpr (Nat.lt_succ_self k))

end NLW
