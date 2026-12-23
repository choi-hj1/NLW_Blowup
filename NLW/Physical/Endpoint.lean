module

public import NLW.Statement
public import NLW.Physical.Axis
import Mathlib.Tactic.Linarith

/-! # Nonextension at an endpoint reached by the oscillating axis -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Axis unboundedness implies the spatial supremum limsup clause of Theorem 1. -/
theorem spatial_limsup_of_unbounded_axis {T : ℝ} {u : ℝ → Space → ℝ}
    (hunbounded : ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ M < |u t 0|) :
    ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x| := by
  intro M δ hδ
  obtain ⟨t, ht, htnear, hlarge⟩ := hunbounded M δ hδ
  exact ⟨t, ht, htnear, 0, hlarge⟩

/-- Continuity of any longer smooth solution at the endpoint bounds its axis values
on a neighborhood, contradicting axis unboundedness of its restriction. -/
theorem no_forward_extension_of_unbounded_axis {p : ℕ} {u₀ u₁ : Space → ℝ}
    {T : ℝ} {u : ℝ → Space → ℝ} (hT : 0 < T)
    (hunbounded : ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ M < |u t 0|) :
    ¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
      T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x := by
  rintro ⟨S, v, hTS, hv, hagree⟩
  have hnear : (Set.Ico (0 : ℝ) S ×ˢ (Set.univ : Set Space)) ∈ 𝓝 (T, (0 : Space)) :=
    prod_mem_nhds (Ico_mem_nhds_iff.mpr ⟨hT, hTS⟩) univ_mem
  have hcont : ContinuousAt (fun t => v t 0) T :=
    (hv.2.1.continuousOn.continuousAt hnear).comp'
      (f := fun t : ℝ => (t, (0 : Space))) (x := T)
      (Continuous.prodMk_left (0 : Space)).continuousAt
  have hbound : ∀ᶠ t in 𝓝 T, |v t 0| < |v T 0| + 1 :=
    hcont.abs.eventually_lt continuousAt_const (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hbound
  obtain ⟨t, ht, htnear, hlarge⟩ := hunbounded (|v T 0| + 1) δ hδ
  have hdist : dist t T < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    linarith only [htnear]
  have hsmall := hδbound hdist
  rw [hagree t ht 0] at hsmall
  exact (not_lt_of_ge hsmall.le) hlarge

/-- If the oscillation is realized on the axis of the forward solution through its
endpoint `T`, that endpoint admits no smooth forward extension and has infinite
spatial supremum limsup. -/
theorem no_forward_extension_and_spatial_limsup_of_axis_oscillation
    {p : ℕ} {u₀ u₁ : Space → ℝ} {T : ℝ} {u : ℝ → Space → ℝ}
    {δ h α c τ C : ℝ} {P m error s : ℝ → ℝ}
    (hu : IsForwardSolution p u₀ u₁ T u)
    (hδ : 0 < δ) (hh : 0 < h) (hα : 0 < α) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Function.Periodic P τ) (hP : 0 < P 0)
    (hm : ∀ᶠ a in atTop, c * Real.exp a ≤ m a)
    (herror : Tendsto error atTop (𝓝 0))
    (hs : ∀ᶠ a in atTop, a - C ≤ s a)
    (hrealized : ∀ᶠ a in atTop, u (T - Real.exp (-s a)) 0 =
      (m a / (h * Real.exp (-δ * a))) ^ α *
        (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a)) :
    (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
      T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
    (∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  have hT : 0 < T := hu.1
  let profile := fun a : ℝ => (m a / (h * Real.exp (-δ * a))) ^ α *
    (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a)
  have hprofile : ∀ A M : ℝ, ∃ a, A < a ∧ M < profile a :=
    exists_late_large_axis_value hδ hh hα hc hτ hperiod hP hm herror
  have htranslated : ∀ᶠ a in atTop, u (T + -Real.exp (-s a)) 0 = profile a := by
    simpa only [sub_eq_add_neg, profile] using hrealized
  have hunbounded : ∀ M η : ℝ, 0 < η →
      ∃ t ∈ Set.Ico 0 T, T - η < t ∧ M < |u t 0| := by
    intro M η hη
    obtain ⟨r, hrnear, hrneg, hlarge⟩ := exists_large_value_near_physical_endpoint
      (u := fun r => u (T + r) 0) hs htranslated hprofile M (min η T) (lt_min hη hT)
    have hrT : -T < r := (neg_le_neg (min_le_right η T)).trans_lt hrnear
    have hrη : -η < r := (neg_le_neg (min_le_left η T)).trans_lt hrnear
    refine ⟨T + r, ⟨?_, ?_⟩, ?_, hlarge.trans_le (le_abs_self _)⟩
    · linarith only [hrT]
    · linarith only [hrneg]
    · linarith only [hrη]
  exact ⟨no_forward_extension_of_unbounded_axis hT hunbounded,
    spatial_limsup_of_unbounded_axis hunbounded⟩

end NLW

end
