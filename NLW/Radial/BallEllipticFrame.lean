module

public import NLW.Acoustic.BaseFamilySeedEstLocal
public import NLW.Radial.BallEllipticCalculus

import all NLW.Radial.BallEllipticEven
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Intrinsic spatial derivatives on the ball and in the boosted charts

Section 5.1. The derivatives of a function on the ball at a point `z` are those in the chart
recentered at `z`. In a chart whose center is at distance at most one from `z` in the chart
coordinates, for every `i ≤ n` the jets through order `i`, including all lower orders, are
comparable with the intrinsic ones, with constants independent of both centers. No comparison of a
single derivative order is claimed.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Nat RealInnerProductSpace Topology

namespace NLW

/-- A function on the ball in the chart recentered at `c`. -/
@[expose] noncomputable def ballBoost (c : Space) (g : Space → ℝ) (w : Space) : ℝ :=
  g (joinedHyperboloidBoost w (-c))

theorem contDiff_ballBoost (c : Space) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (ballBoost c g) := hg.comp (contDiff_joinedHyperboloidBoost_fixed (-c))

/-- The derivative of order `k` at `z` in the chart recentered at `z`. -/
@[expose] noncomputable def ballIntrinsicJet (k : ℕ) (g : Space → ℝ) (z : Space) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Space) ℝ :=
  iteratedFDeriv ℝ k (ballBoost z g) 0

/-- The sum of the squares of the intrinsic derivatives of order at most `j`. -/
@[expose] noncomputable def ballJetSq (j : ℕ) (g : Space → ℝ) (z : Space) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (j + 1), ‖ballIntrinsicJet k g z‖ₑ ^ 2

/-- The sum of the squares of the derivatives of order at most `j` in fixed
coordinates. -/
@[expose] noncomputable def chartJetSq (j : ℕ) (G : Space → ℝ) (y : Space) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ k G y‖ₑ ^ 2

private theorem boost_self' (x : Space) : joinedHyperboloidBoost x x = 0 := by
  have h := hyperbolicChartDist_self x
  unfold hyperbolicChartDist at h
  exact norm_eq_zero.mp (Real.arsinh_eq_zero_iff.mp h)

private theorem exists_boost_jets_self (n : ℕ) : ∃ D ≥ (1 : ℝ), ∀ y : Space, ‖y‖ ≤ 1 → ∀ i, 1 ≤ i → i ≤ n →
    ‖iteratedFDeriv ℝ i (fun w => joinedHyperboloidBoost w y) y‖ ≤ D ^ i ∧
      ‖iteratedFDeriv ℝ i (fun w => joinedHyperboloidBoost w (-y)) 0‖ ≤ D ^ i := by
  obtain ⟨D, hD, h⟩ := exists_boost_jets n 1
  exact ⟨D, hD, fun y hy i hi hin => ⟨h y y hy hy i hi hin,
    h 0 (-y) (by rw [norm_zero]; exact zero_le_one) (by rwa [norm_neg]) i hi hin⟩⟩

private theorem jets_comp_isometry {n : ℕ} {D σ : ℝ} (hD : 1 ≤ D) {G : Space → ℝ}
    (hG : ContDiff ℝ ∞ G) {B : Space → Space} (hB : ContDiff ℝ ∞ B) (y : Space)
    (hBj : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i B y‖ ≤ D ^ i) {i : ℕ} (hi : i ≤ n)
    (hσ : BallPointJetLe i G (B y) σ) : BallPointJetLe i (G ∘ B) y (n ! * D ^ n * σ) := by
  intro k hk
  refine (norm_iteratedFDeriv_comp_le hG hB (n := k) (by simp) y (C := σ) (D := D)
    (fun j hj => hσ j (hj.trans hk)) (fun j hj hjk => hBj j hj (hjk.trans (hk.trans hi)))).trans ?_
  have h₁ : ((k ! : ℕ) : ℝ) ≤ (n ! : ℕ) := by exact_mod_cast Nat.factorial_le (hk.trans hi)
  have h₂ : D ^ k ≤ D ^ n := pow_le_pow_right₀ hD (hk.trans hi)
  have h₃ := hσ.nonneg
  have h₄ : 0 ≤ D := zero_le_one.trans hD
  calc
    _ ≤ (n ! : ℕ) * σ * D ^ n := by gcongr
    _ = _ := by ring

/-- The derivatives in the chart at `c` and the intrinsic derivatives at the same
point bound each other: a bound on the jets through each order `i ≤ n`, including all
lower orders, in one gives such a bound in the other. -/
theorem exists_ballBoost_jets_comparable (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ g : Space → ℝ, ContDiff ℝ ∞ g →
    ∀ c y : Space, ‖y‖ ≤ 1 → ∀ i ≤ n, ∀ σ : ℝ,
      (BallPointJetLe i (ballBoost (joinedHyperboloidBoost y (-c)) g) 0 σ →
        BallPointJetLe i (ballBoost c g) y (C * σ)) ∧
      (BallPointJetLe i (ballBoost c g) y σ →
        BallPointJetLe i (ballBoost (joinedHyperboloidBoost y (-c)) g) 0 (C * σ)) := by
  obtain ⟨D, hD, hDb⟩ := exists_boost_jets_self n
  refine ⟨n ! * D ^ n, one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
    (one_le_pow₀ hD), fun g hg c y hy i hi σ => ?_⟩
  obtain ⟨R, hR⟩ := exists_rotation_boost_comp c y
  let z := joinedHyperboloidBoost y (-c)
  let E : Space ≃ₗᵢ[ℝ] Space := R.toLinearIsometryEquiv rfl
  have hE (w : Space) : E w = R w := rfl
  have he : ballBoost c g = (ballBoost z g ∘ E) ∘ fun w => joinedHyperboloidBoost w y := by
    funext w
    change g (joinedHyperboloidBoost w (-c)) =
      g (joinedHyperboloidBoost (R (joinedHyperboloidBoost w y)) (-z))
    rw [← hR, joinedHyperboloidBoost_neg_inverse]
  have he' : ballBoost z g ∘ E = ballBoost c g ∘ fun w => joinedHyperboloidBoost w (-y) := by
    funext w
    rw [he]
    change _ = (ballBoost z g ∘ E) (joinedHyperboloidBoost (joinedHyperboloidBoost w (-y)) y)
    have := joinedHyperboloidBoost_neg_inverse w (-y)
    rw [neg_neg] at this
    rw [this]
  have hz := contDiff_ballBoost z hg
  have hiso (k : ℕ) (w : Space) : ‖iteratedFDeriv ℝ k (ballBoost z g ∘ E) w‖ =
      ‖iteratedFDeriv ℝ k (ballBoost z g) (E w)‖ := E.norm_iteratedFDeriv_comp_right _ w k
  constructor
  · intro h
    rw [he]
    have hEs : ContDiff ℝ ∞ (ballBoost z g ∘ E) := hz.comp E.toContinuousLinearEquiv.contDiff
    refine jets_comp_isometry hD hEs
      (contDiff_joinedHyperboloidBoost_fixed y) y (fun i h₁ h₂ => (hDb y hy i h₁ h₂).1) hi ?_
    intro k hk
    rw [hiso, boost_self', map_zero]
    exact h k hk
  · intro h
    have hp : joinedHyperboloidBoost 0 (-y) = y := seedLocal_boost_pole y
    have h₁ := jets_comp_isometry hD (contDiff_ballBoost c hg)
      (contDiff_joinedHyperboloidBoost_fixed (-y)) 0 (fun i h₁ h₂ => (hDb y hy i h₁ h₂).2) hi
      (σ := σ) (by rw [hp]; exact h)
    rw [← he'] at h₁
    intro k hk
    have h₂ := h₁ k hk
    rwa [hiso, map_zero] at h₂

/-- A comparison of jets through order `i` gives a comparison of the sums of squares. -/
private theorem sum_sq_le_of_jets {i : ℕ} {F G : Space → ℝ} {x y : Space} {C : ℝ}
    (h : ∀ σ : ℝ, BallPointJetLe i F x σ → BallPointJetLe i G y (C * σ)) :
    ∑ k ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ k G y‖ₑ ^ 2 ≤
      ENNReal.ofReal ((i + 1) * C ^ 2) *
        ∑ k ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ k F x‖ₑ ^ 2 := by
  let s : ℝ := ∑ k ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ k F x‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF : BallPointJetLe i F x (√s) := fun k hk => by
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k F x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hG := h _ hF
  have hcast (H : Space → ℝ) (w : Space) (k : ℕ) : ‖iteratedFDeriv ℝ k H w‖ₑ ^ 2 =
      ENNReal.ofReal (‖iteratedFDeriv ℝ k H w‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [hcast]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range (i + 1), (C * √s) ^ 2 := Finset.sum_le_sum fun k hk =>
      pow_le_pow_left₀ (norm_nonneg _) (hG k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) 2
    _ = (i + 1) * C ^ 2 * s := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hs]
      push_cast
      ring

/-- The square sums of the derivatives in the chart at `c` and of the intrinsic derivatives are
comparable (Section 5.1): for each `i ≤ n`, the sums over all orders through `i`. -/
theorem exists_chartJetSq_comparable (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ g : Space → ℝ, ContDiff ℝ ∞ g →
    ∀ c y : Space, ‖y‖ ≤ 1 → ∀ i ≤ n,
      chartJetSq i (ballBoost c g) y ≤
        ENNReal.ofReal C * ballJetSq i g (joinedHyperboloidBoost y (-c)) ∧
      ballJetSq i g (joinedHyperboloidBoost y (-c)) ≤
        ENNReal.ofReal C * chartJetSq i (ballBoost c g) y := by
  obtain ⟨C, hC, h⟩ := exists_ballBoost_jets_comparable n
  have h₁ : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  refine ⟨(n + 1) * C ^ 2, one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hC),
    fun g hg c y hy i hi => ?_⟩
  have hle : ENNReal.ofReal ((i + 1) * C ^ 2) ≤ ENNReal.ofReal ((n + 1) * C ^ 2) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast Nat.succ_le_succ hi
  exact ⟨(sum_sq_le_of_jets fun σ => (h g hg c y hy i hi σ).1).trans (mul_le_mul_left hle _),
    (sum_sq_le_of_jets fun σ => (h g hg c y hy i hi σ).2).trans (mul_le_mul_left hle _)⟩

end NLW
