module

public import NLW.Acoustic.VanishCloseBandSumEdge
public import NLW.Acoustic.VanishCloseBandSumWindow

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import all NLW.Acoustic.VanishCloseBandSumRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the band sum

Section 8.9, proof of (8.14): the derivative of the test `Q_J` along the field of the root is the
sum over the bands of the derivatives of the tests on the bands, because the magnitude is constant
along this field. The derivative along the slow flow has in addition the term of the cutoff in `n_j
/ N`, with a factor `1 / N`, and the terms on the gaps. Here `Q_J` is the function (8.33) with `m =
J`, the `n_j` are the centers `k_j`, and `N` stands for `|log h| / a_p`.

* `GraphJoinFailureSequence.bandSumTest`: the test `Q_J`.
* `VanishCloseBandSumCoefficients.rootD_test`, `VanishCloseBandSumCoefficients.slowD_test`.
* `GraphJoinFailureSequence.abs_series_le`, `GraphJoinFailureSequence.series_high`: size and
support.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "F₀" => graphJoinBandStep
local notation "φb" => graphJoinBandTopCutoff

/-- The derivative of the cutoff in `n_j / N` is an admissible cutoff. -/
theorem VanishCloseBandSumTop.deriv_mul {Φ : ℝ → ℝ} {CΦ : ℝ} (hΦ : VanishCloseBandSumTop Φ CΦ) (c : ℝ) :
    ∃ C : ℝ, VanishCloseBandSumTop (fun u ↦ c * (u * deriv Φ u)) C := by
  have hs : ContDiff ℝ ∞ (fun u ↦ c * (u * deriv Φ u)) :=
    contDiff_const.mul (contDiff_id.mul (contDiff_infty_iff_deriv.mp hΦ.smooth).2)
  have hz (u : ℝ) (hu : u ≥ narrowWindowB / 5) : c * (u * deriv Φ u) = 0 := by
    rw [deriv_eq_zero_of_eq_zero_Ici hΦ.smooth hΦ.zero hu, mul_zero, mul_zero]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := narrowWindowB / 5)).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  refine ⟨max C 0, hs, hz, fun u hu ↦ ?_⟩
  by_cases h : u ≤ narrowWindowB / 5
  · exact (hC u ⟨hu, h⟩).trans (le_max_left _ _)
  · rw [hz u (not_le.mp h).le, abs_zero]
    exact le_max_right _ _

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- (8.33): the test `Q_J`, the sum over the bands `j ≥ J` of `χ₀ (n_j / N) ω_j (k)` times the test
`f` at the relative magnitude `k / n_j`. -/
@[expose] def bandSumTest {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) (w : ℕ → ℝ) {α : ℝ} (hα : 0 < α)
    (J : ℕ) (f : RayR → ℝ) (N : ℕ → ℝ) : ℕ → PT → ℝ :=
  S.bandSumSeries hn hα J (S.bandSumWeight n α φb 0 (logBandWeight F₀ n w)) (S.bandSumLocal f N)

variable {S}

section Forms

variable {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c J₀ c' C')

include hA

/-- The sums over the bands with the weights `Φ (n_j / N) N^(-r) ω_j (k)` are bounded by the symbols on
the bands. -/
theorem abs_series_le {Φ : ℝ → ℝ} {CΦ : ℝ} (hΦ : VanishCloseBandSumTop Φ CΦ) (r : ℕ) {J : ℕ}
    {A : ℝ → ℕ → PT → ℝ} {C : ℝ} (hC : 0 ≤ C) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1))
    {x : Space × Space} (h : ∀ j ≥ J, |A (n j) m (t, x)| ≤ C) :
    |S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α Φ r (logBandWeight F₀ n w)) A m
      (t, x)| ≤ CΦ * (S.bandSumLength α m t)⁻¹ ^ r * C := by
  have hN := (bandSumLength_inv_lt hA.strip_pos ht).1
  have hCΦ : 0 ≤ CΦ := (abs_nonneg _).trans (hΦ.bound 0 le_rfl)
  have hNr : 0 ≤ (S.bandSumLength α m t)⁻¹ ^ r := pow_nonneg (inv_nonneg.mpr hN.le) r
  let s := scaledNarrowWindowActive n hA.tendsto hA.strip_pos J (S.bandScale m t)
  let k := S.bandSumMagnitude m (t, x)
  have hterm (j : ℕ) (hj : j ∈ s) :
      |S.bandSumWeight n α Φ r (logBandWeight F₀ n w) j m (t, x) * A (n j) m (t, x)| ≤
        CΦ * (S.bandSumLength α m t)⁻¹ ^ r * C * logBandWeight F₀ n w j k := by
    have h₁ := h j (mem_scaledNarrowWindowActive.mp hj).1
    have h₂ := (hA.weight_mem j k).1.1
    have h₃ := hΦ.bound _ (div_nonneg (hA.center_nonneg j) hN.le)
    change |Φ (n j / S.bandSumLength α m t) * (S.bandSumLength α m t)⁻¹ ^ r *
      logBandWeight F₀ n w j k * A (n j) m (t, x)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hNr, abs_of_nonneg h₂]
    calc
      _ ≤ CΦ * (S.bandSumLength α m t)⁻¹ ^ r * logBandWeight F₀ n w j k * C := by gcongr
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (hA.sum_weight_le s k)

/-- The sums over the bands `j ≥ J` live at magnitudes above `n_J - 1`, at all times. -/
theorem series_high {Φ : ℝ → ℝ} {r J : ℕ} (hJ : J₀ ≤ J) {A : ℝ → ℕ → PT → ℝ} {m : ℕ} {p : PT}
    (h : S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α Φ r (logBandWeight F₀ n w))
      A m p ≠ 0) : n J - 1 < S.bandSumMagnitude m p := by
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hj' := (mem_scaledNarrowWindowActive.mp hj).1
  have h₁ := ((hA.weight_mem j _).2 (right_ne_zero_of_mul (left_ne_zero_of_mul hne))).1
  have h₂ := hA.width_le j (hJ.trans hj')
  have h₃ := hA.center_strictMono.monotone hj'
  linarith only [h₁, h₂, h₃]

/-- The band sum vanishes for positions outside the ball of `f`. -/
theorem bandSumTest_eq_zero {f : RayR → ℝ} {R₁ : ℝ}
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) (J : ℕ) (N : ℕ → ℝ) (m : ℕ)
    (t : ℝ) {y : Space} (ξ : Space) (hy : y ∉ closedBall (0 : Space) R₁) :
    S.bandSumTest hA.tendsto w hA.strip_pos J f N m (t, y, ξ) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ (bandSumLocal_eq_zero hfy N (n j) m t ξ hy)

end Forms

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c J₀ c' C') {J : ℕ}

include hS hA

/-- The weights of the steps are admissible. -/
theorem weights_step (hJ : J₀ ≤ J) (hratio : ∀ j ≥ J, n (j + 1) ≤ 2 * n j) {Φ : ℝ → ℝ} {CΦ : ℝ}
    (hΦ : VanishCloseBandSumTop Φ CΦ) (r : ℕ) :
    S.VanishCloseBandSumWeights n α J (S.bandSumWeight n α Φ r (logBandWeight F₀ n w)) := by
  obtain ⟨E, hE⟩ := hA.pair_step
  have h := hS.weights_of_pair hA hJ hratio hΦ r (hE.mono hJ)
  have he : vanishCloseStepPair n w (fun _ ↦ 1) (fun _ ↦ 1) F₀ = logBandWeight F₀ n w := by
    funext j k
    simp only [vanishCloseStepPair, one_mul, logBandWeight]
  rwa [he] at h

variable {f : RayR → ℝ} {N : ℕ → ℝ} (hU : S.VanishCloseBandSumUniform n J (S.bandSumLocal f N))

include hU

/-- Proof of (8.14): the derivative of the band sum along the field of the root. -/
theorem rootD_test {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :
    S.bandSumRootD (S.bandSumTest hA.tendsto w hA.strip_pos J f N) m (t, x) =
      S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α φb 0 (logBandWeight F₀ n w))
        (S.bandSumRootSymbol f N) m (t, x) := by
  have h := hS.fderiv_series hA vanishCloseBandSumTop_band hU ht x (S.bandSumRootField m (t, x))
  have h₀ := (hS.magnitude_flow m (t, x)).1
  refine h.trans ?_
  rw [h₀, zero_div, zero_mul, add_zero]
  change _ + 0 * _ = _
  rw [zero_mul, add_zero]
  rfl

/-- Proof of (8.14): the derivative of the band sum along the slow flow, with the damping. -/
theorem slowD_test {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :
    S.bandSumSlowD (S.bandSumTest hA.tendsto w hA.strip_pos J f N) m (t, x) =
      S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α φb 0 (logBandWeight F₀ n w))
          (S.bandSumSlowSymbol f N) m (t, x) +
        (S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α
            (fun u ↦ -(δ / α) * (u * deriv φb u)) 1 (logBandWeight F₀ n w)) (S.bandSumLocal f N) m
              (t, x) +
          S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α φb 0
            (vanishCloseBandSumEdge n w)) (S.bandSumRateSymbol f N) m (t, x)) := by
  have h := hS.fderiv_series hA vanishCloseBandSumTop_band hU ht x (S.bandSumSlowField m (t, x))
  have h₀ := (hS.magnitude_flow m (t, x)).2
  have hk := (hS.magnitude_pos m (t, x)).ne'
  dsimp only at h
  have h' : fderiv ℝ (S.bandSumTest hA.tendsto w hA.strip_pos J f N m) (t, x)
      (S.bandSumSlowField m (t, x)) = _ := h
  unfold bandSumSlowD
  rw [h', h₀, mul_div_cancel_left₀ _ hk]
  change _ + 1 * _ + _ + _ = _
  rw [one_mul]
  simp only [bandSumTest, bandSumSeries, bandSumSlowSymbol, bandSumRateSymbol, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  have h₁ : ∀ j, S.bandSumDamping m (t, x) * (S.bandSumWeight n α φb 0 (logBandWeight F₀ n w) j m (t, x) *
      S.bandSumLocal f N (n j) m (t, x)) = S.bandSumWeight n α φb 0 (logBandWeight F₀ n w) j m (t, x) *
        (S.bandSumDamping m (t, x) * S.bandSumLocal f N (n j) m (t, x)) := fun j ↦ by ring
  have h₂ : ∀ j, (S.bandSumDamping m (t, x) + 2 * S.cStar - δ) * (S.bandSumWeight n α φb 0
      (vanishCloseBandSumEdge n w) j m (t, x) * S.bandSumLocal f N (n j) m (t, x)) =
        S.bandSumWeight n α φb 0 (vanishCloseBandSumEdge n w) j m (t, x) *
          ((S.bandSumDamping m (t, x) + 2 * S.cStar - δ) * S.bandSumLocal f N (n j) m (t, x)) :=
    fun j ↦ by ring
  simp only [h₁, h₂]
  ring

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
