module

public import NLW.Acoustic.VanishCloseHighFaceJets
public import NLW.Acoustic.VanishCloseHighFaceSlices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Slice symbols from charts

Section 8.7, for (8.13) on the face `k = ∞`: a measurable symbol which vanishes for positions
outside `K` and which near each point is either zero or a fixed smooth function of parameters, times
a number of size at most one, has order zero. The parameters have uniformly bounded jets and lie in
a compact set.

* `VanishCloseHighSlices.of_charts`: the criterion.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

/-- Near each point the symbol, in the dilated covector at that point, is zero or `c Ψ (f a)` for one of
the charts `a`. The parameters of all charts have bounded jets and lie in a compact set, and `|c| ≤ 1`.
The symbol is also assumed measurable and zero for positions outside `K`. Then it has order zero. -/
theorem VanishCloseHighSlices.of_charts {K : Set Space} {s : ℕ → PT → ℝ}
    (hsm : ∀ n, Measurable (s n)) (hext : ∀ n t y ξ, y ∉ K → s n (t, y, ξ) = 0)
    {A G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {U Q : Set G} (hU : IsOpen U) (hQ : IsCompact Q) (hQU : Q ⊆ U) {Ψ : G → ℝ}
    (hΨ : ∀ x ∈ U, ContDiffAt ℝ ∞ Ψ x) {y ξ : A → Space} {f : A → Space × Space → G}
    (hf : LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ) f f)
    (hf' : ∀ a, ContDiffAt ℝ ∞ (f a) (highDilatedPoint y ξ a))
    (hmem : ∀ a, f a (highDilatedPoint y ξ a) ∈ Q) {c : A → ℝ} (hc : ∀ a, |c a| ≤ 1)
    (hs : ∀ n t y' ξ', (∃ a, y a = y' ∧ ξ a = ξ' ∧
        (fun x : Space × Space ↦ s n (t, x.1, J ξ' • x.2)) =ᶠ[𝓝 (y', (J ξ')⁻¹ • ξ')]
          fun x ↦ c a * Ψ (f a x)) ∨
      (fun x : Space × Space ↦ s n (t, x.1, J ξ' • x.2)) =ᶠ[𝓝 (y', (J ξ')⁻¹ • ξ')] fun _ ↦ 0) :
    VanishCloseHighSlices K s := by
  obtain ⟨C, hC, hj⟩ := exists_region_jet_bound hU hQ hQU hΨ hf hmem
  have hcomp (a : A) : ContDiffAt ℝ ∞ (fun x ↦ Ψ (f a x)) (highDilatedPoint y ξ a) :=
    (hΨ _ (hQU (hmem a))).comp _ (hf' a)
  refine ⟨hsm, fun n t ↦ contDiff_iff_contDiffAt.mpr fun w ↦ ?_, hext, C, hC,
    fun n t m hm y' ξ' ↦ ?_⟩
  · have hp := japaneseBracket_pos w.2
    have hd : ContDiffAt ℝ ∞ (fun x : Space × Space ↦ s n (t, x.1, J w.2 • x.2))
        (w.1, (J w.2)⁻¹ • w.2) := by
      rcases hs n t w.1 w.2 with ⟨a, hy, hξ, he⟩ | he
      · have h := (contDiffAt_const (c := c a)).mul (hcomp a)
        rw [highDilatedPoint, hy, hξ] at h
        exact h.congr_of_eventuallyEq he
      · exact contDiffAt_const.congr_of_eventuallyEq he
    have hD : ContDiffAt ℝ ∞ (fun x : Space × Space ↦ (x.1, (J w.2)⁻¹ • x.2)) w :=
      contDiffAt_fst.prodMk (contDiffAt_snd.const_smul _)
    have h := hd.comp w hD
    refine h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    change s n (t, x) = s n (t, x.1, J w.2 • (J w.2)⁻¹ • x.2)
    rw [smul_inv_smul₀ hp.ne']
  · rcases hs n t y' ξ' with ⟨a, hy, hξ, he⟩ | he
    · rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
      have hd := (hcomp a).of_le (m := m) (by simp)
      have h := hj a m hm
      rw [highDilatedPoint, hy, hξ] at h hd
      have he' : iteratedFDeriv ℝ m (fun x ↦ c a * Ψ (f a x)) (y', (J ξ')⁻¹ • ξ') =
          c a • iteratedFDeriv ℝ m (fun x ↦ Ψ (f a x)) (y', (J ξ')⁻¹ • ξ') :=
        iteratedFDeriv_const_smul_apply (a := c a) hd
      rw [he', norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc a)).trans h
    · rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
      have hz : iteratedFDeriv ℝ m (fun _ : Space × Space ↦ (0 : ℝ)) (y', (J ξ')⁻¹ • ξ') = 0 := by
        simp
      rw [hz, norm_zero]
      exact hC

end NLW
