module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! # Copy signs along lifted rays

A continuous lift distinguishes the two copies on each separated interval. Almost-everywhere control
conditions then give the corresponding interval and zero-magnitude tail bounds in Section 7.8.
-/

public section

open Filter MeasureTheory Set Topology

namespace NLW

/-- On a preconnected set of times where the two copies are separated, a continuous
lift lies entirely on one copy. -/
theorem copy_eq_on_or_eq_on_neg {k z g : ℝ → ℝ} {I R : Set ℝ}
    (hI : IsPreconnected I) (hz : ContinuousOn z I) (hk : MapsTo k I R)
    (hg : ∀ r ∈ R, 0 < g r)
    (hcopy : ∀ t ∈ I, z t = g (k t) ∨ z t = -g (k t)) :
    EqOn z (fun t ↦ g (k t)) I ∨ EqOn z (fun t ↦ -g (k t)) I := by
  have hne (t : ℝ) (ht : t ∈ I) : z t ≠ 0 := by
    rcases hcopy t ht with h | h
    · exact h ▸ (hg (k t) (hk ht)).ne'
    · exact h ▸ (neg_neg_of_pos (hg (k t) (hk ht))).ne
  rcases hI.mapsTo_Ioi_or_Iio hz hne with hpos | hneg
  · refine Or.inl (fun t ht ↦ (hcopy t ht).resolve_right ?_)
    intro heq
    have hzt : 0 < z t := hpos ht
    rw [heq] at hzt
    exact (not_lt_of_ge (neg_nonpos.mpr (hg (k t) (hk ht)).le)) hzt
  · refine Or.inr (fun t ht ↦ (hcopy t ht).resolve_left ?_)
    intro heq
    have hzt : z t < 0 := hneg ht
    rw [heq] at hzt
    exact (not_lt_of_ge (hg (k t) (hk ht)).le) hzt

/-- An almost-everywhere control condition with centers indexed by the two copies has
one fixed center on the whole separated interval, up to a null set of times.
The predicate `P` can impose equality to the center or bounds on deviations from it. -/
theorem exists_ae_control_of_copy {k z g : ℝ → ℝ} {I R : Set ℝ}
    {μ : Measure ℝ} {vStar : ℝ} {P : ℝ → ℝ → Prop}
    (hI : IsPreconnected I)
    (hz : ContinuousOn z I) (hk : MapsTo k I R) (hg : ∀ r ∈ R, 0 < g r)
    (hcopy : ∀ t ∈ I, z t = g (k t) ∨ z t = -g (k t))
    (hcontrol : ∀ᵐ t ∂μ.restrict (k ⁻¹' R), P t (if 0 < z t then vStar else -vStar)) :
    ∃ w, (w = vStar ∨ w = -vStar) ∧
      EqOn (fun t ↦ if 0 < z t then vStar else -vStar) (fun _ ↦ w) I ∧
      ∀ᵐ t ∂μ.restrict I, P t w := by
  have hrestrict := ae_restrict_of_ae_restrict_of_subset hk hcontrol
  suffices ∃ w, (w = vStar ∨ w = -vStar) ∧
      EqOn (fun t ↦ if 0 < z t then vStar else -vStar) (fun _ ↦ w) I by
    obtain ⟨w, hw, hcenter⟩ := this
    refine ⟨w, hw, hcenter, ?_⟩
    filter_upwards [hrestrict, hcenter.aeEq_restrict (μ := μ) hI.measurableSet] with t ht heq
    exact heq ▸ ht
  rcases copy_eq_on_or_eq_on_neg hI hz hk hg hcopy with hpos | hneg
  · refine ⟨vStar, Or.inl rfl, fun t ht ↦ ite_eq_left ?_⟩
    rw [hpos ht]
    exact hg (k t) (hk ht)
  · refine ⟨-vStar, Or.inr rfl, fun t ht ↦ ite_eq_right ?_⟩
    rw [hneg ht]
    exact not_lt_of_ge (neg_nonpos.mpr (hg (k t) (hk ht)).le)

/-- In class (i), exact signed controls on the separated region are almost everywhere
equal to one of the two constants on each connected interval in that region. -/
theorem ae_eq_signed_one_of_copy {k z g v : ℝ → ℝ} {I R : Set ℝ}
    (hI : IsPreconnected I)
    (hz : ContinuousOn z I) (hk : MapsTo k I R) (hg : ∀ r ∈ R, 0 < g r)
    (hcopy : ∀ t ∈ I, z t = g (k t) ∨ z t = -g (k t))
    (hv : ∀ᵐ t ∂volume.restrict (k ⁻¹' R), v t = if 0 < z t then 1 else -1) :
    (∀ᵐ t ∂volume.restrict I, v t = 1) ∨ (∀ᵐ t ∂volume.restrict I, v t = -1) := by
  obtain ⟨w, hw, _, hvw⟩ :=
    exists_ae_control_of_copy (P := fun t w ↦ v t = w) hI hz hk hg hcopy hv
  rcases hw with rfl | rfl
  · exact Or.inl hvw
  · exact Or.inr hvw

/-- In class (ii), as the magnitude tends to zero, the lift has one fixed signed
center on a tail. The deviation bound and the exact control at zero hold almost
everywhere on that tail. The control approaches the center in the almost-everywhere
tail sense and eventually has its strict sign almost everywhere. -/
theorem ae_tail_control_of_copy_tendsto_zero {k z g v ρ : ℝ → ℝ} {ks vStar : ℝ}
    (hks : 0 < ks) (hStar : 0 < vStar)
    (hk : Tendsto k atTop (𝓝 0)) (hk₀ : ∀ᶠ t in atTop, 0 ≤ k t)
    (hz : Continuous z) (hg : ∀ r ∈ Ico 0 ks, 0 < g r)
    (hcopy : ∀ t, k t ∈ Ico 0 ks → z t = g (k t) ∨ z t = -g (k t))
    (hρ : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ρ r ≤ ε)
    (hv : ∀ᵐ t ∂volume.restrict (k ⁻¹' Ico 0 ks),
      |v t - (if 0 < z t then vStar else -vStar)| ≤ ρ (k t) ∧
        (k t = 0 → v t = if 0 < z t then vStar else -vStar)) :
    ∃ w, (w = vStar ∨ w = -vStar) ∧
      (∃ T, EqOn (fun t ↦ if 0 < z t then vStar else -vStar) (fun _ ↦ w) (Ici T) ∧
        ∀ᵐ t ∂volume.restrict (Ici T), |v t - w| ≤ ρ (k t) ∧ (k t = 0 → v t = w)) ∧
      (∀ ε > 0, ∃ T, ∀ᵐ t ∂volume.restrict (Ici T), |v t - w| ≤ ε) ∧
      ∃ T, ∀ᵐ t ∂volume.restrict (Ici T), 0 < w * v t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hk₀.and ((tendsto_order.1 hk).2 ks hks))
  have hsmall : MapsTo k (Ici T) (Ico 0 ks) := fun t ht ↦ hT t ht
  obtain ⟨w, hw, hcenter, hdev⟩ :=
    exists_ae_control_of_copy
      (P := fun t w ↦ |v t - w| ≤ ρ (k t) ∧ (k t = 0 → v t = w))
      isPreconnected_Ici hz.continuousOn hsmall hg
      (fun t ht ↦ hcopy t (hsmall ht)) hv
  have hclose : ∀ ε > 0, ∃ A, ∀ᵐ t ∂volume.restrict (Ici A), |v t - w| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := hρ ε hε
    obtain ⟨B, hB⟩ := eventually_atTop.1 ((tendsto_order.1 hk).2 δ hδ)
    refine ⟨max T B, ?_⟩
    have hsub : Ici (max T B) ⊆ Ici T := fun t ht ↦ (le_max_left T B).trans ht
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hdev,
      ae_restrict_mem (μ := volume) (measurableSet_Ici (a := max T B))] with t ht hmem
    exact ht.1.trans (hmod (k t) ⟨(hsmall (hsub hmem)).1, hB t ((le_max_right T B).trans hmem)⟩)
  refine ⟨w, hw, ⟨T, hcenter, hdev⟩, hclose, ?_⟩
  obtain ⟨A, hA⟩ := hclose (vStar / 2) (half_pos hStar)
  refine ⟨A, hA.mono fun t ht ↦ ?_⟩
  rcases hw with rfl | rfl
  · exact mul_pos hStar (by linarith only [(abs_le.mp ht).1, hStar])
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hStar)
      (by linarith only [(abs_le.mp ht).2, hStar])

end NLW
