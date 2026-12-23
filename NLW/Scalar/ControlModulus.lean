module

public import NLW.Scalar.ClosedControls
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Uniform control near zero on the separated copies

For class (ii) of Corollary 7.2, a uniform small-magnitude bound on the original controls passes to
the closed and filled graph. A supremum over the filled fibers then gives a modulus as the function
`ι(k)` in the proof.
-/

public section

open Filter MeasureTheory Set

namespace NLW

variable {X : Type*} [TopologicalSpace X]
variable {S : Set (X × ℝ)} {k z : X → ℝ} {ks w C : ℝ}

/-- Uniform small-magnitude deviation bounds survive closure and filling on each
separated copy, using the exact signed control at zero on the original graph. -/
theorem uniform_signed_deviation_of_controlInterval_closure
    (hk : Continuous k) (hz : Continuous z)
    (hmag : ∀ ⦃y u⦄, (y, u) ∈ S → 0 ≤ k y)
    (hzero : ∀ ⦃y u⦄, (y, u) ∈ S → k y = 0 → z y ≠ 0 →
      u = if 0 < z y then w else -w)
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ ⦃y u⦄, (y, u) ∈ S →
      k y ∈ Ioo 0 (min δ ks) → z y ≠ 0 → |u - (if 0 < z y then w else -w)| ≤ ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃y u⦄, u ∈ controlInterval (closure S) y →
      k y ∈ Ico 0 (min δ ks) → z y ≠ 0 → |u - (if 0 < z y then w else -w)| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hsmall ε hε
  refine ⟨δ, hδ, fun y u hu hy hn ↦
    signed_abs_sub_le_of_mem_controlInterval_closure hk hz ?_ hy.2 hn hu⟩
  intro x v hv hx hzn
  rcases (hmag hv).eq_or_lt with h | h
  · rw [hzero hv h.symm hzn, sub_self, abs_zero]
    exact hε.le
  · exact hbound hv ⟨h, hx⟩ hzn

/-- For bounded controls on the separated copies, the filled graph has a nonnegative,
monotone deviation modulus that vanishes at zero and tends uniformly to zero there.
In particular, every filled control at zero magnitude equals its signed center. -/
theorem exists_control_modulus_of_controlInterval_closure
    (hk : Continuous k) (hz : Continuous z)
    (hbounded : ∀ ⦃y u⦄, (y, u) ∈ S → |u| ≤ C)
    (hmag : ∀ ⦃y u⦄, (y, u) ∈ S → 0 ≤ k y)
    (hzero : ∀ ⦃y u⦄, (y, u) ∈ S → k y = 0 → z y ≠ 0 →
      u = if 0 < z y then w else -w)
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ ⦃y u⦄, (y, u) ∈ S →
      k y ∈ Ioo 0 (min δ ks) → z y ≠ 0 → |u - (if 0 < z y then w else -w)| ≤ ε) :
    ∃ ρ : ℝ → ℝ, Monotone ρ ∧ (∀ r, 0 ≤ ρ r) ∧ ρ 0 = 0 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ρ r ≤ ε) ∧
      ∀ ⦃y u⦄, u ∈ controlInterval (closure S) y → k y ∈ Ico 0 ks → z y ≠ 0 →
        |u - (if 0 < z y then w else -w)| ≤ ρ (k y) ∧
          (k y = 0 → u = if 0 < z y then w else -w) := by
  have hfixed : ∀ ⦃y u⦄, u ∈ controlInterval (closure S) y → k y < ks → z y ≠ 0 →
      |u - (if 0 < z y then w else -w)| ≤ C + |w| := by
    refine fun y u hu hy hn ↦
      signed_abs_sub_le_of_mem_controlInterval_closure hk hz ?_ hy hn hu
    intro x v hv _ _
    refine (abs_sub _ _).trans ?_
    have hc : |(if 0 < z x then w else -w)| = |w| := by
      split <;> simp only [abs_neg]
    rw [hc]
    exact add_le_add (hbounded hv) le_rfl
  let D (r : ℝ) : Set ℝ := {0} ∪ {d | ∃ y u, u ∈ controlInterval (closure S) y ∧
    k y ∈ Ico 0 ks ∧ k y ≤ r ∧ z y ≠ 0 ∧ d = |u - (if 0 < z y then w else -w)|}
  have hD₀ (r : ℝ) : 0 ∈ D r := Or.inl rfl
  have hD (r : ℝ) : BddAbove (D r) := by
    refine ⟨max 0 (C + |w|), ?_⟩
    rintro d (h | ⟨y, u, hu, hy, _, hn, rfl⟩)
    · exact (mem_singleton_iff.mp h).trans_le (le_max_left _ _)
    · exact (hfixed hu hy.2 hn).trans (le_max_right _ _)
  let ρ (r : ℝ) : ℝ := sSup (D r)
  have hρnonneg (r : ℝ) : 0 ≤ ρ r := le_csSup (hD r) (hD₀ r)
  have hρsmall : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ρ r ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hdev⟩ :=
      uniform_signed_deviation_of_controlInterval_closure hk hz hmag hzero hsmall ε hε
    refine ⟨δ, hδ, fun r hr ↦ csSup_le ⟨0, hD₀ r⟩ ?_⟩
    rintro d (h | ⟨y, u, hu, hy, hyr, hn, rfl⟩)
    · exact (mem_singleton_iff.mp h).trans_le hε.le
    · exact hdev hu ⟨hy.1, lt_min (hyr.trans_lt hr.2) hy.2⟩ hn
  have hρzero : ρ 0 = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (hρnonneg 0)
    intro hp
    obtain ⟨δ, hδ, hdev⟩ := hρsmall (ρ 0 / 2) (half_pos hp)
    exact (not_le_of_gt (half_lt_self hp)) (hdev 0 ⟨le_rfl, hδ⟩)
  refine ⟨ρ, ?_, hρnonneg, hρzero, hρsmall, ?_⟩
  · intro r s hrs
    apply csSup_le_csSup (hD s) ⟨0, hD₀ r⟩
    rintro d (h | ⟨y, u, hu, hy, hyr, hn, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, u, hu, hy, hyr.trans hrs, hn, rfl⟩
  · intro y u hu hy hn
    have hdev : |u - (if 0 < z y then w else -w)| ≤ ρ (k y) :=
      le_csSup (hD _) (Or.inr ⟨y, u, hu, hy, le_rfl, hn, rfl⟩)
    refine ⟨hdev, fun h ↦ sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
    rw [h, hρzero] at hdev
    exact le_antisymm hdev (abs_nonneg _)

/-- A path controlled almost everywhere by the filled graph has the modulus and
exact-value premises of ae_tail_control_of_copy_tendsto_zero. -/
theorem exists_ae_control_modulus_of_controlInterval_closure
    {x : ℝ → X} {g v : ℝ → ℝ} {μ : Measure ℝ}
    (hk : Continuous k) (hz : Continuous z) (hx : Continuous x)
    (hbounded : ∀ ⦃y u⦄, (y, u) ∈ S → |u| ≤ C)
    (hmag : ∀ ⦃y u⦄, (y, u) ∈ S → 0 ≤ k y)
    (hzero : ∀ ⦃y u⦄, (y, u) ∈ S → k y = 0 → z y ≠ 0 →
      u = if 0 < z y then w else -w)
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ ⦃y u⦄, (y, u) ∈ S →
      k y ∈ Ioo 0 (min δ ks) → z y ≠ 0 → |u - (if 0 < z y then w else -w)| ≤ ε)
    (hg : ∀ r ∈ Ico 0 ks, 0 < g r)
    (hcopy : ∀ t, k (x t) ∈ Ico 0 ks →
      z (x t) = g (k (x t)) ∨ z (x t) = -g (k (x t)))
    (hv : ∀ᵐ t ∂μ, v t ∈ controlInterval (closure S) (x t)) :
    ∃ ρ : ℝ → ℝ, (∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ρ r ≤ ε) ∧
      ∀ᵐ t ∂μ.restrict ((k ∘ x) ⁻¹' Ico 0 ks),
        |v t - (if 0 < z (x t) then w else -w)| ≤ ρ (k (x t)) ∧
          (k (x t) = 0 → v t = if 0 < z (x t) then w else -w) := by
  obtain ⟨ρ, _, _, _, hρsmall, hdev⟩ :=
    exists_control_modulus_of_controlInterval_closure hk hz hbounded hmag hzero hsmall
  refine ⟨ρ, hρsmall, ?_⟩
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem
    ((hk.comp hx).measurable measurableSet_Ico)] with t ht hm
  change k (x t) ∈ Ico 0 ks at hm
  have hn : z (x t) ≠ 0 := by
    rcases hcopy t hm with h | h
    · rw [h]
      exact (hg _ hm).ne'
    · rw [h]
      exact neg_ne_zero.mpr (hg _ hm).ne'
  exact hdev ht hm hn

end NLW
