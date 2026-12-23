module

public import NLW.Acoustic.OuterDampingFamily
public import NLW.Acoustic.OuterDampingSphere

import NLW.Acoustic.OuterDampingLater
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Damped profiles which converge to the exact undamped graph

Corollary 6.4, the limit `δ → 0`. The construction of `OuterDampingInterior.exists_profiles` gives,
for every accuracy, profiles at all small dampings which are that close to the exact undamped graph.
The accuracy is chosen in dependence on the damping `δ` and tends to zero with it, and the profile
at `δ = 0` is the exact undamped graph, read at unit directions. The family obtained in this way has
the properties recorded in `OuterDampingProfiles`, and its members converge to the undamped graph
with a prescribed number of derivatives at the heights from `-1/4`, included, to the first graph.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

section Selection

variable {c : ℕ → ℝ} {δ : ℝ}

/-- The index of the profile which is used at the damping `δ`: the largest `n ≤ ⌈1 / δ⌉` with
`δ ≤ c n`, and zero if there is none. Here `c n` is the largest damping of the family with the
accuracy of index `n`. -/
private def selectIndex (c : ℕ → ℝ) (δ : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n ↦ δ ≤ c n) ⌈δ⁻¹⌉₊

private theorem le_select (h : δ ≤ c 0) : δ ≤ c (selectIndex c δ) := by
  classical
  exact Nat.findGreatest_spec (P := fun n ↦ δ ≤ c n) (Nat.zero_le _) h

private theorem le_selectIndex {m : ℕ} (hδ : 0 < δ) (h : δ ≤ c m) (h₁ : δ ≤ ((m : ℝ) + 1)⁻¹) :
    m ≤ selectIndex c δ := by
  classical
  refine Nat.le_findGreatest ?_ h
  have h₂ : (m : ℝ) + 1 ≤ δ⁻¹ := (le_inv_comm₀ hδ (by positivity)).mp h₁
  have h₃ := h₂.trans (Nat.le_ceil δ⁻¹)
  exact_mod_cast (by linarith only [h₃] : (m : ℝ) ≤ (⌈δ⁻¹⌉₊ : ℕ))

end Selection

local notation "Angles" => ℝ × ℝ
local notation "P" => AcousticPhysicalSectionPoint

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : Angles}

/-- The exact undamped graph, read at unit directions. -/
def OuterDampingUndamped.unitGraph (u : OuterDampingUndamped k ε α ℓ J a D Ω) (q : P) : ℝ :=
  u.graph (dampingUnitMap q)

namespace OuterDampingUndamped

variable (u : OuterDampingUndamped k ε α ℓ J a D Ω)

theorem unitGraph_eq {q : P} (hq : ‖q.2.2‖ = 1) : u.unitGraph q = u.graph q :=
  congrArg u.graph (dampingUnitMap_of_norm hq)

theorem contDiffAt_unitGraph {q : P} (hq : q.2.2 ≠ 0) : ContDiffAt ℝ k u.unitGraph q :=
  u.graph_smooth.contDiffAt.comp q ((contDiffAt_dampingUnitMap hq).of_le (by simp))

theorem unitGraph_periodic : AcousticPhysicalPeriodic u.unitGraph := fun i q ↦ by
  change u.graph (dampingUnitMap (q + acousticPhysicalAnglePeriod i)) = u.graph (dampingUnitMap q)
  rw [DampingPieces.dampingUnitMap_add_period]
  exact u.graph_periodic i _

private theorem unit_ne_zero (y : UnitSphere) : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
  rw [mem_sphere_zero_iff_norm.mp y.property]
  exact one_ne_zero)

/-- On the orbit of the time angles the two forms of the undamped graph agree at unit directions. -/
private theorem unitGraph_orbit (θ : Angles) (κ : ℝ) (y : UnitSphere) :
    ∀ᶠ q : ℝ × ℝ × Space in 𝓝 (0, κ, (y : Space)), ‖q.2.2‖ = 1 →
      u.unitGraph (dampingOrbit ε Ω θ q) = u.graph (dampingOrbit ε Ω θ q) :=
  Eventually.of_forall fun _ hq ↦ u.unitGraph_eq hq

private theorem contDiffAt_orbit (hk : 2 ≤ k) (θ : Angles) (κ : ℝ) (y : UnitSphere) :
    ContDiffAt ℝ 2 (fun s ↦ u.unitGraph (dampingOrbit ε Ω θ s)) (0, κ, (y : Space)) ∧
      ContDiffAt ℝ 2 (fun s ↦ u.graph (dampingOrbit ε Ω θ s)) (0, κ, (y : Space)) :=
  ⟨contDiffAt_dampingOrbit_comp ((u.contDiffAt_unitGraph (unit_ne_zero y)).of_le
      (by exact_mod_cast hk)) (by simp),
    contDiffAt_dampingOrbit_comp (u.graph_smooth.of_le (by exact_mod_cast hk)).contDiffAt (by simp)⟩

/-- The exact undamped graph, read at unit directions, solves the scaled equation at zero damping at
the heights between `-1/4` and the first graph of the slab. The last graph is assumed to lie below
`-1/4`, and `chartDenom` and the slope are assumed not to vanish. -/
theorem unitGraph_equation (hk : 2 ≤ k)
    (hstop : ∀ (θ : Angles) (y : UnitSphere), u.height (D, θ, (y : Space)) < -(1 / 4))
    {θ : Angles} {y : UnitSphere} {κ : ℝ} (hκ : κ ∈ Ioo (-(1 / 4)) (u.height (a, θ, (y : Space))))
    (hd : ScaledAcousticJet.chartDenom α ℓ κ ≠ 0)
    (hw : phaseGraphSlope α (fun s ↦ u.graph (dampingOrbit ε Ω θ s)) (0, κ, (y : Space)) ≠ 0) :
    scaledAcousticGraphRhs α ℓ 0 (fun s ↦ u.unitGraph (dampingOrbit ε Ω θ s)) 0 κ y = 0 := by
  have hc : Continuous fun t : ℝ ↦ u.height (t, θ, (y : Space)) :=
    u.height_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' u.start_lt.le hc.continuousOn
    ⟨((hstop θ y).trans hκ.1).le, hκ.2.le⟩
  obtain ⟨e, he0⟩ := exists_acoustic_orthonormalBasis_radial y
  obtain ⟨h₁, h₂⟩ := u.contDiffAt_orbit hk θ κ y
  rw [← scaledAcousticGraphRhs_congr_sphere (δ := 0) h₂ h₁
    ((u.unitGraph_orbit θ κ y).mono fun q hq hn ↦ (hq hn).symm) e he0 hd hw]
  have he' : u.height (t, θ, (y : Space)) = κ := he
  rw [← he']
  exact u.equation t ht θ y

/-- Section 6.2, (6.6): the time coefficient along the exact undamped graph, read at unit
directions, is at least the lower bound of the time matrix. -/
private theorem unitGraph_time_lower (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Icc a D) (θ : Angles)
    (pole y : UnitSphere) (hy : (y : Space) ∈ acousticSphericalCap pole (1 / 4)) :
    let x : P := (t, θ, (y : Space))
    let jet := scaledAcousticGraphJet (nullSphereRadius (α * ℓ))
      (fun s ↦ u.unitGraph (dampingOrbit ε Ω θ s)) 0 (u.height x) y (acousticCapBasis pole y hy)
    u.mass ≤ (acousticOuterPhysicalSignedPrincipal .outgoing ε
      (acousticPhysicalHeightSpeed .outgoing ε u.height x) α ℓ (u.height x)
      (acousticOuterFirst jet) (acousticPhysicalSectionGradient J Ω u.height x)
      (acousticCapRotationCoordinates pole y)).1 := by
  intro x jet
  obtain ⟨h₁, h₂⟩ := u.contDiffAt_orbit hk θ (u.height x) y
  have he : jet = scaledAcousticGraphJet (nullSphereRadius (α * ℓ))
      (fun s ↦ u.graph (dampingOrbit ε Ω θ s)) 0 (u.height x) y (acousticCapBasis pole y hy) :=
    scaledAcousticGraphJet_congr_sphere h₁ h₂ (u.unitGraph_orbit θ _ y) _
      (acousticCapBasis_apply pole y hy 0)
  rw [he]
  exact u.time_lower_graph hk ht θ pole y hy

end OuterDampingUndamped

/-- **Profiles which converge to the exact undamped graph.** Let `u` be an exact undamped outer
solution whose last graph lies below `-1/4`, and let the interior phases `base δ` converge near the
first graph in the sense of `OuterDampingInterior`, with `base 0` equal to the undamped graph and
with `0 ≤ low`. Assume that `chartDenom` and the slope of the undamped graph do not vanish at the
heights between `-1/4` and the first graph. Then for every `ϱ > 0` and all orders `n₀ ≤ N` with
`2 ≤ N` and `N + 2 n₀ + 36 ≤ k` there is a family with the properties `OuterDampingProfiles` at the
dampings `0 ≤ δ ≤ cap'`, whose member at `δ = 0` is the undamped graph read at unit directions. The
derivatives of order at most `n₀` of its members converge to those of the undamped graph as `δ → 0`,
uniformly at the unit directions, for all angles and for the heights from `-1/4` to the first graph.
-/
theorem OuterDampingInterior.exists_rayPhasePassage_profiles
    {u : OuterDampingUndamped k ε α ℓ J a D Ω}
    {low high cap : ℝ} {base : ℝ → P → ℝ} (I : OuterDampingInterior u low high cap base)
    (hlow : 0 ≤ low) (hzero : base 0 = u.graph)
    (hstop : ∀ (θ : Angles) (y : UnitSphere), u.height (D, θ, (y : Space)) < -(1 / 4))
    (hreg : ∀ (θ : Angles) (y : UnitSphere), ∀ κ ∈ Ioo (-(1 / 4)) (u.height (a, θ, (y : Space))),
      ScaledAcousticJet.chartDenom α ℓ κ ≠ 0 ∧
        phaseGraphSlope α (fun s ↦ u.graph (dampingOrbit ε Ω θ s)) (0, κ, (y : Space)) ≠ 0)
    {n₀ N : ℕ} (hN : 2 ≤ N) (hN' : n₀ ≤ N) (hk : N + 2 * n₀ + 36 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ cap' > (0 : ℝ), cap' ≤ cap ∧ ∃ V : ℝ → P → ℝ, OuterDampingProfiles u base cap' ϱ n₀ N V ∧
      V 0 = u.unitGraph ∧
      ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ cap'), ∀ (θ : Angles) (y : UnitSphere),
        ∀ κ ∈ Ico (-(1 / 4)) (u.height (a, θ, (y : Space))), ∀ i ≤ n₀,
          ‖iteratedFDeriv ℝ i (fun q ↦ V δ q - u.unitGraph q) (κ, θ, (y : Space))‖ ≤ τ := by
  have hk₂ : 2 ≤ k := by omega
  have hacc (n : ℕ) : 0 < ϱ / ((n : ℝ) + 1) := by positivity
  choose c hc hcle W hW using fun n : ℕ ↦ I.exists_profiles hlow hstop hN hN' hk (hacc n)
  let V : ℝ → P → ℝ := fun δ ↦ if δ = 0 then u.unitGraph else W (selectIndex c δ) δ
  have hV0 : V 0 = u.unitGraph := ite_eq_left rfl
  have hV {δ : ℝ} (hδ : δ ≠ 0) : V δ = W (selectIndex c δ) δ := ite_eq_right hδ
  have hsel {δ : ℝ} (hδ : δ ∈ Icc 0 (c 0)) : δ ∈ Icc 0 (c (selectIndex c δ)) :=
    ⟨hδ.1, le_select hδ.2⟩
  have hzeroD (i : ℕ) (x : P) :
      ‖iteratedFDeriv ℝ i (fun q ↦ u.unitGraph q - u.unitGraph q) x‖ = 0 := by
    simp only [sub_self]
    rw [show (fun _ : P ↦ (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero]
    exact norm_zero
  have hacc₁ (n : ℕ) : ϱ / ((n : ℝ) + 1) ≤ ϱ := div_le_self hϱ.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [this])
  have hconv : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ (c 0)), ∀ (θ : Angles)
      (y : UnitSphere), ∀ κ ∈ Ico (-(1 / 4)) (u.height (a, θ, (y : Space))), ∀ i ≤ n₀,
        ‖iteratedFDeriv ℝ i (fun q ↦ V δ q - u.unitGraph q) (κ, θ, (y : Space))‖ ≤ τ := by
    intro τ hτ
    obtain ⟨m, hm⟩ := exists_nat_gt (ϱ / τ)
    refine ⟨min (c m) ((m : ℝ) + 1)⁻¹, lt_min (hc m) (by positivity), fun δ hδ θ y κ hκ i hi ↦ ?_⟩
    rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [hV0]
      exact (hzeroD i _).trans_le hτ.le
    · have hδ₁ : 0 < δ := lt_of_le_of_ne hδ.1 hδ0.symm
      have h₁ := hδ.2.trans (min_le_left _ _)
      have h₂ : m ≤ selectIndex c δ :=
        le_selectIndex hδ₁ (h₁.trans (min_le_left _ _)) (h₁.trans (min_le_right _ _))
      have h₃ := (hW (selectIndex c δ)).close δ (hsel ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩) θ y κ
        hκ i hi
      rw [hV hδ0]
      refine h₃.trans ?_
      have h₄ : (m : ℝ) ≤ selectIndex c δ := by exact_mod_cast h₂
      rw [div_lt_iff₀ hτ] at hm
      rw [div_le_iff₀ (by positivity)]
      have h₅ := mul_le_mul_of_nonneg_right h₄ hτ.le
      linarith only [hm, h₅, hτ]
  refine ⟨c 0, hc 0, hcle 0, V, ?_, hV0, hconv⟩
  refine
    { regular := fun δ hδ q hq ↦ ?_
      periodic := fun δ hδ ↦ ?_
      interior := fun δ hδ θ y κ hκ ↦ ?_
      equation := fun δ hδ θ y κ hκ ↦ ?_
      close := fun δ hδ θ y κ hκ i hi ↦ ?_
      limit := fun τ hτ ↦ ?_
      time_lower := fun δ hδ t ht θ pole y hy ↦ ?_ }
  · rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [hV0]
      exact (u.contDiffAt_unitGraph hq).of_le (by exact_mod_cast (by omega : N ≤ k))
    · rw [hV hδ0]
      exact (hW _).regular δ (hsel hδ) q hq
  · rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [hV0]
      exact u.unitGraph_periodic
    · rw [hV hδ0]
      exact (hW _).periodic δ (hsel hδ)
  · rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [hV0, hzero]
      exact EventuallyEq.rfl
    · rw [hV hδ0]
      exact (hW _).interior δ (hsel hδ) θ y κ hκ
  · rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [hV0]
      exact u.unitGraph_equation hk₂ hstop hκ (hreg θ y κ hκ).1 (hreg θ y κ hκ).2
    · rw [hV hδ0]
      exact (hW _).equation δ (hsel hδ) θ y κ hκ
  · rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [hV0]
      exact (hzeroD i _).trans_le hϱ.le
    · rw [hV hδ0]
      exact ((hW _).close δ (hsel hδ) θ y κ hκ i hi).trans (hacc₁ _)
  · obtain ⟨δ₀, hδ₀, h⟩ := hconv τ hτ
    refine ⟨δ₀, hδ₀, fun δ hδ θ y κ hκ ↦ ?_⟩
    have h₁ := h δ ⟨hδ.1.le, hδ.2⟩ θ y κ hκ 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
    rw [hV0]
    exact h₁
  · intro x hκ
    rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [hV0]
      have h₁ := u.unitGraph_time_lower hk₂ (Ioo_subset_Icc_self ht) θ pole y hy
      exact (half_le_self u.mass_pos.le).trans h₁
    · rw [hV hδ0]
      exact (hW _).time_lower δ (hsel hδ) t ht θ pole y hy hκ

end NLW
