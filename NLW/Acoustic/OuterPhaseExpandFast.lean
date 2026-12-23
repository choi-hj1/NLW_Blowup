module

public import NLW.Acoustic.OuterPhaseExpandTwo
public import NLW.Acoustic.SeedTaperFamily
import all NLW.Angular.InwardSpherePatch
import NLW.Acoustic.SeedTaperSlab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The higher fast coefficients in the phase expansion

Section 3.4, (3.30) and the proof of Theorem 2 (Section 6.4). The real reconstruction of the fast
coefficient of order `m`, as a function of the independent variables `κ`, `x = (κ - 1) / ε`, `y` and
`Θ`, is bounded with its first two derivatives by `C d₁^(16 m)` on the whole slab `κ > 1 - ε^(1/8)`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

open InwardSequenceStage

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The coefficients of order `m ≤ r + 2` and their first two derivatives in the independent variables,
at the points with `κ > 1 - ε^(1/8)`. The constant depends only on the history. -/
theorem exists_outerPhaseExpand_fast_two : ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (k : Fin (H.packet u).count),
    ∀ m ≤ r + 2, ∀ z : (ℝ × ℝ) × InwardTraceParameters, u.start < z.1.1 →
      |fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m z| ≤
          C * u.lossScale ^ (8 * m) ∧
        OuterPhaseExpandTwo (C * u.lossScale ^ (8 * m))
          (fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m) z := by
  obtain ⟨C, hC, hfast, -⟩ := H.weighted 2 2 0 0
  let A : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 ^ (n - i)
  have hA (n : ℕ) : 0 ≤ A n := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨(A 0 + A 1 + A 2) * C, by have := hA 0; have := hA 1; have := hA 2; positivity,
    fun u k m hm z hz ↦ ?_⟩
  set F := fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m
  set s := (Ici u.start ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters)
  have hs : s ∈ 𝓝 z :=
    prod_mem_nhds (prod_mem_nhds (Ici_mem_nhds hz) univ_mem) univ_mem
  have hD : 0 ≤ C * u.lossScale ^ (8 * m) := by
    have h₁ : 0 ≤ u.lossScale := Real.rpow_nonneg u.eps_pos.le _
    positivity
  obtain ⟨hsm, hjet⟩ :=
    (H.rapid_fast u k hm).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct_patch
      (incidentLabels hN hΛ).d
  have hF : ContDiffAt ℝ ∞ F z := (hsm z (mem_of_mem_nhds hs)).contDiffAt hs
  have hbound (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n F z‖ ≤ A n * (C * u.lossScale ^ (8 * m)) := by
    have h₁ : ‖iteratedFDerivWithin ℝ n F s z‖ ≤ _ := hjet n z (mem_of_mem_nhds hs)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv
      (((uniqueDiffOn_Ici u.start).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ)
      (hF.of_le (by simp)) (mem_of_mem_nhds hs)] at h₁
    refine h₁.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h₂ := hfast r le_rfl u k m hm i (hi'.trans hn) (n - i) ((Nat.sub_le n i).trans hn)
      ⟨(z.1.1, z.2.1), hz.le, mem_univ _⟩
    have h₃ : ((H.stage u r).fast () k m).jetSeminorm i (n - i) ⟨(z.1.1, z.2.1), hz.le, mem_univ _⟩ ≤
        C * u.lossScale ^ (8 * m) := by
      simpa only [profileSlowWeight, pow_zero, one_mul] using h₂
    exact h₃
  have hle (n : ℕ) (hn : n ≤ 2) : A n * (C * u.lossScale ^ (8 * m)) ≤
      (A 0 + A 1 + A 2) * C * u.lossScale ^ (8 * m) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hD
    have h₀ := hA 0
    have h₁ := hA 1
    have h₂ := hA 2
    interval_cases n <;> linarith only [h₀, h₁, h₂]
  refine ⟨?_, .of_iterated ((mul_nonneg (hA 0) hD).trans (hle 0 (by norm_num)))
    (hF.of_le (by simp)) ((hbound 1 (by norm_num)).trans (hle 1 (by norm_num)))
      ((hbound 2 le_rfl).trans (hle 2 le_rfl))⟩
  have h₁ := (hbound 0 (by norm_num)).trans (hle 0 (by norm_num))
  rwa [norm_iteratedFDeriv_zero] at h₁

end SeedTaperHistory

end NLW
