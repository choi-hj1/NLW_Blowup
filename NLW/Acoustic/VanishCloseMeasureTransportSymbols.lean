module

public import NLW.Acoustic.VanishCloseAssembleFaceBalance
public import NLW.Acoustic.VanishCloseFixedRowsSmoothing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Hamiltonian symbols of the limiting coefficients

(8.13). The finite-scale identity is stated for smooth coefficients close to the limiting ones,
which have finite regularity. The Hamiltonian symbols of a test depend on the coefficients and on
their first position derivatives only, so they converge uniformly.

* `measureTransportDrift`, `measureTransportMetric`: the limiting coefficients.
* `VanishCloseMeasureTransportSymbols`: their regularity, with eight derivatives, and their flat exterior.
* `exists_assembleApprox`: smooth coefficients of any accuracy.
* `abs_driftSymbol_sub_le`, `abs_metricSymbol_sub_le`: the dependence of the symbols on the coefficients.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "WS" => WeylPhaseAmbient × Space

variable {R : ℝ}

/-- The components of the limiting drift. -/
@[expose] def measureTransportDrift (L : GraphJoinPlateauLimitSymbols R) (i : Fin 3) (x : WS) : ℝ :=
  L.B (L.p₀, graphJoinChartPhase x.1, x.2) i

/-- The entries of the limiting metric minus the identity. -/
@[expose] def measureTransportMetric (L : GraphJoinPlateauLimitSymbols R) (i j : Fin 3) (x : WS) : ℝ :=
  L.b (L.p₀, graphJoinChartPhase x.1, x.2) (EuclideanSpace.single j 1) i - if i = j then 1 else 0

/-- The limiting coefficients have eight derivatives in the phase and the position, and are those of the flat
metric without drift for positions outside the ball of radius `r`. The frozen parameter is zero, and the
metric is symmetric. -/
structure VanishCloseMeasureTransportSymbols (L : GraphJoinPlateauLimitSymbols R) (r : ℝ) : Prop where
  frozen : L.p₀ = 0
  metric_symm : ∀ p y i j, measureTransportMetric L i j (p, y) = measureTransportMetric L j i (p, y)
  drift_smooth : ContDiff ℝ 8 fun x : WS ↦ L.B (L.p₀, graphJoinChartPhase x.1, x.2)
  metric_smooth : ContDiff ℝ 8 fun x : WS ↦ L.b (L.p₀, graphJoinChartPhase x.1, x.2)
  drift_exterior : ∀ p y, r ≤ ‖y‖ → L.B (L.p₀, graphJoinChartPhase p, y) = 0
  metric_exterior : ∀ p y, r ≤ ‖y‖ → L.b (L.p₀, graphJoinChartPhase p, y) = ContinuousLinearMap.id ℝ Space

namespace VanishCloseMeasureTransportSymbols

variable {L : GraphJoinPlateauLimitSymbols R} {r : ℝ} (hL : VanishCloseMeasureTransportSymbols L r)

include hL

theorem drift (i : Fin 3) : ContDiff ℝ 8 (measureTransportDrift L i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hL.drift_smooth

theorem metric (i j : Fin 3) : ContDiff ℝ 8 (measureTransportMetric L i j) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hL.metric_smooth.clm_apply contDiff_const)).sub
    contDiff_const

theorem drift_zero (i : Fin 3) (p : WeylPhaseAmbient) (y : Space) (hy : r ≤ ‖y‖) :
    measureTransportDrift L i (p, y) = 0 := by
  unfold measureTransportDrift
  rw [hL.drift_exterior p y hy, PiLp.zero_apply]

theorem metric_zero (i j : Fin 3) (p : WeylPhaseAmbient) (y : Space) (hy : r ≤ ‖y‖) :
    measureTransportMetric L i j (p, y) = 0 := by
  unfold measureTransportMetric
  rw [hL.metric_exterior p y hy, ContinuousLinearMap.id_apply, PiLp.single_apply, sub_self]

/-- (8.13): smooth coefficients of any accuracy, of the drift and of the metric. -/
theorem exists_assembleApprox {r' : ℝ} (hr' : r + 1 ≤ r') {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ (P : Fin 3 → WS → ℝ) (g : Fin 3 → Fin 3 → WS → ℝ), AssembleApprox L r' P g x₀ := by
  -- a cutoff in the phase
  obtain ⟨ρ, hρ⟩ := isCompact_weylPhaseTorus.isBounded.subset_closedBall (0 : WeylPhaseAmbient)
  let ρ' := max ρ 0 + 1
  have hρ' : 0 < ρ' := by positivity
  let χ : ContDiffBump (0 : WeylPhaseAmbient) := ⟨ρ', ρ' + 1, hρ', lt_add_one _⟩
  have hχ₁ (p : WeylPhaseAmbient) (hp : p ∈ weylPhaseTorus) : χ p = 1 := by
    refine χ.one_of_mem_closedBall (closedBall_subset_closedBall ?_ (hρ hp))
    exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have key {f : WS → ℝ} (hf : ContDiff ℝ 8 f) (hz : ∀ p y, r ≤ ‖y‖ → f (p, y) = 0) :
      ∃ f' : WS → ℝ, AssembleSmooth f' ∧ (∀ p y, r' ≤ ‖y‖ → f' (p, y) = 0) ∧
        ∀ p ∈ weylPhaseTorus, ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun y ↦ f' (p, y) - f (p, y)) y‖ ≤ x₀ := by
    obtain ⟨f₁, h₁, h₂, h₃⟩ := exists_fixedRows_smoothing (k := 8) (by exact_mod_cast hf) hz hx₀
    refine ⟨fun x ↦ χ x.1 * f₁ x, ⟨((χ.contDiff (n := ⊤)).comp contDiff_fst).mul h₁, ?_⟩, fun p y hy ↦ ?_,
      fun p hp m hm y ↦ ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact ((isCompact_closedBall (0 : WeylPhaseAmbient)
        (ρ' + 1)).prod (isCompact_closedBall (0 : Space) (r + 1))) fun x hx ↦ ⟨?_, ?_⟩
      · have h : x.1 ∈ support χ := left_ne_zero_of_mul hx
        rw [χ.support_eq] at h
        exact ball_subset_closedBall h
      · rw [mem_closedBall_zero_iff]
        by_contra! h
        exact right_ne_zero_of_mul hx (h₂ x.1 x.2 h.le)
    · change χ p * f₁ (p, y) = 0
      rw [h₂ p y (hr'.trans hy), mul_zero]
    · have he : (fun y ↦ χ p * f₁ (p, y) - f (p, y)) = fun y ↦ f₁ (p, y) - f (p, y) := by
        funext y
        rw [hχ₁ p hp, one_mul]
      change ‖iteratedFDeriv ℝ m (fun y ↦ χ p * f₁ (p, y) - f (p, y)) y‖ ≤ x₀
      rw [he]
      exact h₃ p hp y m hm
  choose P hP₁ hP₂ hP₃ using fun i ↦ key (hL.drift i) (hL.drift_zero i)
  choose g hg₁ hg₂ hg₃ using fun i j ↦ key (hL.metric i j) (hL.metric_zero i j)
  exact ⟨P, g, hP₁, hg₁, hP₂, hg₂, fun p hp i m hm y ↦ hP₃ i p hp m hm y,
    fun p hp i j m hm y ↦ hg₃ i j p hp m hm y⟩

end VanishCloseMeasureTransportSymbols

section Stability

variable {G : PS × Space → ℝ} {x : PS × Space} {ε M ρ : ℝ}

theorem norm_covector_direction (k : Fin 3) :
    ‖(((0 : ℝ), (0 : WeylPhaseAmbient), (EuclideanSpace.single k (1 : ℝ) : Space)), (0 : Space))‖ = 1 := by
  simp [Prod.norm_def]

theorem norm_position_direction (k : Fin 3) :
    ‖((0 : PS), (EuclideanSpace.single k (1 : ℝ) : Space))‖ = 1 := by
  simp [Prod.norm_def]

theorem abs_assembleCov_le (k : Fin 3) : |assembleCov G k x| ≤ ‖fderiv ℝ G x‖ := by
  have h := (fderiv ℝ G x).le_opNorm ((0, 0, EuclideanSpace.single k 1), 0)
  rwa [norm_covector_direction, mul_one] at h

theorem abs_assemblePos_le (k : Fin 3) : |assemblePos G k x| ≤ ‖fderiv ℝ G x‖ := by
  have h := (fderiv ℝ G x).le_opNorm (0, EuclideanSpace.single k 1)
  rwa [norm_position_direction, mul_one] at h

private theorem abs_sum_three {f : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ 3 * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The drift symbol depends on the coefficients and their gradients at the point. -/
theorem abs_driftSymbol_sub_le {P P' : Fin 3 → WS → ℝ} (hε : 0 ≤ ε) (hM : ‖fderiv ℝ G x‖ ≤ M)
    (hζ : ‖x.1.2.2‖ ≤ ρ) (h₀ : ∀ i, |P i (x.1.2.1, x.2) - P' i (x.1.2.1, x.2)| ≤ ε)
    (h₁ : ∀ i k, |assembleGrad (P i) k (x.1.2.1, x.2) - assembleGrad (P' i) k (x.1.2.1, x.2)| ≤ ε) :
    |assembleDriftSymbol P G x - assembleDriftSymbol P' G x| ≤ ε * M * (3 + 9 * ρ) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hζ
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have he : assembleDriftSymbol P G x - assembleDriftSymbol P' G x =
      ∑ i, (P i (x.1.2.1, x.2) - P' i (x.1.2.1, x.2)) * assemblePos G i x -
        ∑ i, ∑ k, x.1.2.2 i * ((assembleGrad (P i) k (x.1.2.1, x.2) -
          assembleGrad (P' i) k (x.1.2.1, x.2)) * assembleCov G k x) := by
    simp only [assembleDriftSymbol, assembleProduct, assembleZeta, Fin.sum_univ_three]
    ring
  rw [he]
  have e₁ : |∑ i, (P i (x.1.2.1, x.2) - P' i (x.1.2.1, x.2)) * assemblePos G i x| ≤ 3 * (ε * M) :=
    abs_sum_three fun i ↦ by
      rw [abs_mul]
      exact mul_le_mul (h₀ i) ((abs_assemblePos_le i).trans hM) (abs_nonneg _) hε
  have e₂ : |∑ i, ∑ k, x.1.2.2 i * ((assembleGrad (P i) k (x.1.2.1, x.2) -
      assembleGrad (P' i) k (x.1.2.1, x.2)) * assembleCov G k x)| ≤ 3 * (3 * (ρ * (ε * M))) :=
    abs_sum_three fun i ↦ abs_sum_three fun k ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul ((PiLp.norm_apply_le _ i).trans hζ) (mul_le_mul (h₁ i k)
        ((abs_assembleCov_le k).trans hM) (abs_nonneg _) hε) (by positivity) hρ
  have h := abs_sub (∑ i, (P i (x.1.2.1, x.2) - P' i (x.1.2.1, x.2)) * assemblePos G i x)
    (∑ i, ∑ k, x.1.2.2 i * ((assembleGrad (P i) k (x.1.2.1, x.2) -
      assembleGrad (P' i) k (x.1.2.1, x.2)) * assembleCov G k x))
  linarith only [h, e₁, e₂]

/-- The metric symbol depends on the coefficients and their gradients at the point. -/
theorem abs_metricSymbol_sub_le {g g' : Fin 3 → Fin 3 → WS → ℝ} (hε : 0 ≤ ε) (hM : ‖fderiv ℝ G x‖ ≤ M)
    (hζ : ‖x.1.2.2‖ ≤ ρ) (h₀ : ∀ i j, |g i j (x.1.2.1, x.2) - g' i j (x.1.2.1, x.2)| ≤ ε)
    (h₁ : ∀ i j k, |assembleGrad (g i j) k (x.1.2.1, x.2) - assembleGrad (g' i j) k (x.1.2.1, x.2)| ≤ ε) :
    |assembleMetricSymbol g G x - assembleMetricSymbol g' G x| ≤ ε * M * (9 * ρ + 14 * ρ ^ 2) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hζ
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hc (i : Fin 3) : |x.1.2.2 i| ≤ ρ := (PiLp.norm_apply_le _ i).trans hζ
  have he : assembleMetricSymbol g G x - assembleMetricSymbol g' G x =
      ∑ i, ∑ j, x.1.2.2 j * ((g i j (x.1.2.1, x.2) - g' i j (x.1.2.1, x.2)) * assemblePos G i x) -
        1 / 2 * ∑ i, ∑ j, ∑ k, x.1.2.2 j * (x.1.2.2 i * ((assembleGrad (g i j) k (x.1.2.1, x.2) -
          assembleGrad (g' i j) k (x.1.2.1, x.2)) * assembleCov G k x)) := by
    simp only [assembleMetricSymbol, assembleProduct, assembleZeta, Fin.sum_univ_three]
    ring
  rw [he]
  have e₁ : |∑ i, ∑ j, x.1.2.2 j * ((g i j (x.1.2.1, x.2) - g' i j (x.1.2.1, x.2)) *
      assemblePos G i x)| ≤ 3 * (3 * (ρ * (ε * M))) :=
    abs_sum_three fun i ↦ abs_sum_three fun j ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hc j) (mul_le_mul (h₀ i j) ((abs_assemblePos_le i).trans hM) (abs_nonneg _) hε)
        (by positivity) hρ
  have e₂ : |∑ i, ∑ j, ∑ k, x.1.2.2 j * (x.1.2.2 i * ((assembleGrad (g i j) k (x.1.2.1, x.2) -
      assembleGrad (g' i j) k (x.1.2.1, x.2)) * assembleCov G k x))| ≤ 3 * (3 * (3 * (ρ * (ρ * (ε * M))))) :=
    abs_sum_three fun i ↦ abs_sum_three fun j ↦ abs_sum_three fun k ↦ by
      rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (hc j) (mul_le_mul (hc i) (mul_le_mul (h₁ i j k) ((abs_assembleCov_le k).trans hM)
        (abs_nonneg _) hε) (by positivity) hρ) (by positivity) hρ
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h : 0 ≤ ρ * (ρ * (ε * M)) := by positivity
  linarith only [e₁, e₂, h]

end Stability

end NLW
