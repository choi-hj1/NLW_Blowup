module

public import NLW.Physical.ConeCutoff
import NLW.Physical.ConeEstimate
import NLW.Physical.PowerBound
import NLW.Physical.WaveDifference
import Mathlib.Tactic.Ring

/-! # Finite propagation for the scalar defocusing wave equation -/

public section

open Function Metric Set
open scoped ContDiff

namespace NLW

private theorem difference_reaction_bound {p : ℕ} {T b : ℝ} {u g : ℝ → Space → ℝ}
    (hu : ContinuousOn (uncurry u) (closedTruncatedCone T b))
    (hg : ContinuousOn (uncurry g) (closedTruncatedCone T b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 b, ∀ x, ‖x‖ < T - t → ∀ d : ℝ,
      d * (u t x - g t x - (u t x ^ p - g t x ^ p)) ≤
        C * ((u t x - g t x) ^ 2 + d ^ 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_reaction_mul_le_of_isCompact p (isCompact_closedTruncatedCone T b) hu hg
  refine ⟨C, hC, fun t ht x hx d ↦ ?_⟩
  have hp : (t, x) ∈ closedTruncatedCone T b := ⟨Ioo_subset_Icc_self ht, hx.le⟩
  have h := hbound (t, x) hp d
  rw [mul_comm] at h
  exact h

/-- A forward solution and a locally smooth solution of the same equation agree
inside a truncated shrinking cone when their Cauchy data agree on its initial ball. -/
theorem finite_propagation {p : ℕ} {u₀ u₁ : Space → ℝ} {S T b : ℝ}
    {u f : ℝ → Space → ℝ} {U : Set (ℝ × Space)}
    (hu : IsForwardSolution p u₀ u₁ S u) (hb : 0 < b) (hbT : b < T) (hbS : b < S)
    (hU : IsOpen U) (hcone : closedTruncatedCone T b ⊆ U)
    (hf : ContDiffOn ℝ ∞ (uncurry f) U)
    (hfPDE : ∀ t ∈ Ioo 0 b, ∀ x, ‖x‖ < T - t →
      deriv (fun s ↦ deriv (f · x) s) t - Laplacian.laplacian (f t) x + f t x ^ p = 0)
    (hf0 : ∀ x, ‖x‖ < T → f 0 x = u₀ x)
    (hft0 : ∀ x, ‖x‖ < T → deriv (f · x) 0 = u₁ x) :
    ∀ t ∈ Icc 0 b, ∀ x, ‖x‖ < T - t → u t x = f t x := by
  obtain ⟨g, hg, _, hgf⟩ := exists_smooth_extension_near_closedTruncatedCone hU hcone hf
  have htime : Icc (0 : ℝ) b ⊆ Ico 0 S := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hbS⟩
  have hUcont : ContinuousOn (uncurry u) (closedTruncatedCone T b) :=
    hu.2.1.continuousOn.mono fun _ ht ↦ ⟨htime ht.1, mem_univ _⟩
  obtain ⟨C, hC, hbound⟩ := difference_reaction_bound (p := p) hUcont hg.continuous.continuousOn
  let z : ℝ → Space → ℝ := fun t x ↦ u t x - g t x
  let v : ℝ → Space → ℝ := fun t x ↦ derivWithin (z · x) (Ico 0 S) t
  let a : ℝ → Space → ℝ := fun t x ↦ derivWithin (v · x) (Ico 0 S) t
  have hzs : ContDiffOn ℝ ∞ (uncurry z) (Ico 0 S ×ˢ (Set.univ : Set Space)) :=
    contDiffOn_wave_difference hu hg
  obtain ⟨hzc, hvc, hac, hgzc, hgvc, hzslice, hvslice, hzt, hvt, hgzt⟩ :=
    wave_difference_regular_on_closed_interval hzs hbS
  have hzero (x : Space) (hx : ‖x‖ < T) : z 0 x = 0 ∧ v 0 x = 0 := by
    have hpt : (0, x) ∈ closedTruncatedCone T b :=
      ⟨⟨le_rfl, hb.le⟩, by simpa only [sub_zero] using hx.le⟩
    obtain ⟨hg0, hgt0, _, _⟩ := wave_derivatives_eq_of_eventuallyEq (hgf _ hpt)
    have hvt0 : v 0 x = derivWithin (u · x) (Ico 0 S) 0 - deriv (g · x) 0 :=
      wave_difference_velocity hu hg ⟨le_rfl, hu.1⟩ x
    refine ⟨?_, ?_⟩
    · change u 0 x - g 0 x = 0
      rw [hg0, hf0 x hx, (hu.2.2.1 x).1, sub_self]
    · rw [hvt0, hgt0, hft0 x hx]
      exact sub_eq_zero.mpr (hu.2.2.1 x).2
  have hreact (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Space) (hx : ‖x‖ < T - t) :
      v t x * (a t x - Laplacian.laplacian (z t) x + z t x) ≤
        C * (z t x ^ 2 + v t x ^ 2) := by
    have hpt : (t, x) ∈ closedTruncatedCone T b := ⟨Ioo_subset_Icc_self ht, hx.le⟩
    have hgPDE := wave_eq_of_eventuallyEq (hgf _ hpt) (hfPDE t ht x hx)
    have heq : a t x - Laplacian.laplacian (z t) x = g t x ^ p - u t x ^ p :=
      wave_difference_equation hu hg ⟨ht.1, ht.2.trans hbS⟩ x hgPDE
    rw [heq]
    have hbalance : g t x ^ p - u t x ^ p + z t x =
        u t x - g t x - (u t x ^ p - g t x ^ p) := by
      dsimp only [z]
      ring
    rw [hbalance]
    exact hbound t ht x hx (v t x)
  intro t ht x hx
  have hz0 := eq_zero_of_wave_difference_on_cone z v a hb hbT hC
    hzc hvc hac hgzc hgvc hzslice hvslice hzt hvt hgzt
    (fun x hx ↦ (hzero x hx).1) (fun x hx ↦ (hzero x hx).2) hreact t ht x hx
  have hpt : (t, x) ∈ closedTruncatedCone T b := ⟨ht, hx.le⟩
  exact (sub_eq_zero.mp hz0).trans (wave_derivatives_eq_of_eventuallyEq (hgf _ hpt)).1

/-- Agreement extends to every pre-vertex time if the forward solution exists up
to the cone height and the other solution is smooth near the punctured cone. -/
theorem finite_propagation_on_punctured_cone {p : ℕ} {u₀ u₁ : Space → ℝ} {S T : ℝ}
    {u f : ℝ → Space → ℝ} {U : Set (ℝ × Space)}
    (hu : IsForwardSolution p u₀ u₁ S u) (hTS : T ≤ S) (hU : IsOpen U)
    (hcone : {y : ℝ × Space | y.1 ∈ Ico 0 T ∧ ‖y.2‖ ≤ T - y.1} ⊆ U)
    (hf : ContDiffOn ℝ ∞ (uncurry f) U)
    (hfPDE : ∀ t ∈ Ioo 0 T, ∀ x, ‖x‖ < T - t →
      deriv (fun s ↦ deriv (f · x) s) t - Laplacian.laplacian (f t) x + f t x ^ p = 0)
    (hf0 : ∀ x, ‖x‖ < T → f 0 x = u₀ x)
    (hft0 : ∀ x, ‖x‖ < T → deriv (f · x) 0 = u₁ x) :
    ∀ t ∈ Ico 0 T, ∀ x, ‖x‖ < T - t → u t x = f t x := by
  intro t ht x hx
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  exact finite_propagation hu (ht.1.trans_lt htb) hbT (hbT.trans_le hTS) hU
    (fun y hy ↦ hcone ⟨⟨hy.1.1, hy.1.2.trans_lt hbT⟩, hy.2⟩) hf
    (fun s hs ↦ hfPDE s ⟨hs.1, hs.2.trans hbT⟩) hf0 hft0 t ⟨ht.1, htb.le⟩ x hx

end NLW
