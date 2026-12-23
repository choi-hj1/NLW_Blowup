module

public import NLW.Acoustic.VanishCloseBandSumBound
public import NLW.Acoustic.VanishCloseBandSumDerivative
public import NLW.Acoustic.VanishCloseBandSumEquipartition

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumChart
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Preparations for the transport balance of the band sum

Section 8.9, (8.14): the quantities in the balance and the errors which tend to zero with their
supremum, such as the derivative of the cutoff `χ₀` in `k_j / N`, which costs `1 / N`.

* `GraphJoinFailureSequence.bandSumBalance`: the balance of a pair of symbols.
* `VanishCloseBandSumCoefficients.tendsto_pairing_of_sup`: symbols with supremum tending to zero.
* `VanishCloseBandSumCoefficients.exists_length_bound`: `1 / N` tends to zero at the times of the members.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "J" => japaneseBracket
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Pair" => vanishCloseBandSumPairing
local notation "F₀" => graphJoinBandStep
local notation "φb" => graphJoinBandTopCutoff

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The balance of a pair of symbols: minus the imaginary part of the pairing of the current with
`s`, minus half of the sum of the real parts of the diagonal pairings with `r`. -/
@[expose] def bandSumBalance (m : ℕ) (r s : PT → ℝ) : ℝ :=
  -(Pair s (S.bandSumState m 0) (S.bandSumState m 1)).im -
    ((Pair r (S.bandSumState m 0) (S.bandSumState m 0)).re +
      (Pair r (S.bandSumState m 1) (S.bandSumState m 1)).re) / 2

variable {S}

/-- Truncated tests depend on the values at small scales only. -/
theorem bandSumCut_congr (hδ : 0 < δ) {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) {G G' : ℕ → PT → ℝ}
    (h : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, G m (t, x) = G' m (t, x)) (m : ℕ) :
    S.bandSumCut χ ζ ρ G m = S.bandSumCut χ ζ ρ G' m := by
  classical
  funext p
  by_cases hm : S.k (S.σ m) < Real.exp (-1)
  swap
  · simp only [bandSumCut, hm, ite_false]
  simp only [bandSumCut, hm, ite_true]
  by_cases ht : p.1 ∈ tsupport (χ m)
  · rw [show G m p = G' m p from h m p.1 (S.bandScale_lt_of_pos hδ hm ((hχ.time m).2.2.1 ht)) p.2]
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, zero_mul, zero_mul]

/-- The symbols on the bands vanish for positions outside the ball of `f`. -/
theorem bandSumLocal_fderiv_eq_zero {f : RayR → ℝ} {R₁ : ℝ}
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) (N : ℕ → ℝ) (ν : ℝ) (m : ℕ)
    (t : ℝ) {y : Space} (ξ : Space) (hy : y ∉ closedBall (0 : Space) R₁) :
    S.bandSumRootSymbol f N ν m (t, y, ξ) = 0 ∧ S.bandSumSlowSymbol f N ν m (t, y, ξ) = 0 := by
  have h₀ : S.bandSumLocal f N ν m =ᶠ[𝓝 (t, y, ξ)] fun _ ↦ 0 := by
    filter_upwards [((continuous_fst.comp continuous_snd).continuousAt (x := ((t, y, ξ) : PT))
      ).eventually (isClosed_closedBall.isOpen_compl.mem_nhds hy)] with p hp
    exact bandSumLocal_eq_zero hfy N ν m p.1 p.2.2 hp
  have h₁ : fderiv ℝ (S.bandSumLocal f N ν m) (t, y, ξ) = 0 :=
    h₀.fderiv_eq.trans (fderiv_const_apply 0)
  constructor
  · rw [bandSumRootSymbol, h₁]
    rfl
  · rw [bandSumSlowSymbol, h₁, bandSumLocal_eq_zero hfy N ν m t ξ hy, mul_zero, add_zero]
    rfl

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- Pairings of the state with symbols of small order whose supremum tends to zero tend to zero. -/
theorem tendsto_pairing_of_sup {f : ℕ → PT → ℝ} {s : ℝ} (hf : VanishCloseBandSumSymbol K s f)
    (hs : 0 ≤ s) (hs₁ : 28 * s < 1) {A : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 0))
    (hfA : ∀ᶠ m in atTop, ∀ p, |f m p| ≤ A m) (i j : Fin 2) :
    Tendsto (fun m ↦ Pair (f m) (S.bandSumState m i) (S.bandSumState m j)) atTop (𝓝 0) := by
  classical
  obtain ⟨B, hB, hBb⟩ := hS.exists_state_bound
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let ε' := ε / (4 * B ^ 2)
  have hε' : 0 < ε' := by positivity
  let P (m : ℕ) : Prop := ∀ p, |f m p| ≤ ε'
  let f' (m : ℕ) : PT → ℝ := if P m then f m else fun _ ↦ 0
  have hcase (m : ℕ) : f' m = f m ∨ f' m = fun _ ↦ 0 := by
    by_cases h : P m
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hf' : VanishCloseBandSumSymbol K s f' := by
    refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m t y ξ hy ↦ ?_, C, hC, fun m t r hr y ξ ↦ ?_⟩
    · rcases hcase m with h | h
      · rw [h]
        exact hf.smooth m
      · rw [h]
        exact contDiff_const
    · rcases hcase m with h | h
      · rw [h]
        exact hf.compact m
      · rw [h]
        exact HasCompactSupport.zero
    · rcases hcase m with h | h
      · rw [h]
        exact hf.exterior m t y ξ hy
      · rw [h]
    · rcases hcase m with h | h
      · rw [h]
        exact hj m t r hr y ξ
      · rw [h]
        have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (J ξ)⁻¹ • ξ) = 0 := by simp
        rw [hz, norm_zero]
        exact mul_nonneg hC (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
  have hfA' (m : ℕ) (p : PT) : |f' m p| ≤ ε' := by
    by_cases h : P m
    · rw [show f' m = f m from ite_eq_left h]
      exact h p
    · rw [show f' m = fun _ ↦ 0 from ite_eq_right h, abs_zero]
      exact hε'.le
  have hi := hS.state_free i
  have hj' := hS.state_free j
  have h := eventually_norm_bandSumPairing_le hS.isCompact hf' hs hs₁ hi.1 hi.2 hj'.1 hj'.2.1 hε' hfA' hB
    (hBb i) (hBb j) (ε := ε / 4) (by positivity)
  have hall : ∀ᶠ m in atTop, dist (Pair (f m) (S.bandSumState m i) (S.bandSumState m j)) 0 < ε := by
    filter_upwards [h, hfA, hA.eventually (gt_mem_nhds hε')] with m h₁ h₂ h₃
    have hP : P m := fun p ↦ (h₂ p).trans h₃.le
    rw [show f' m = f m from ite_eq_left hP] at h₁
    rw [dist_zero_right]
    have h₄ : 2 * ε' * B ^ 2 = ε / 2 := by
      simp only [ε']
      field_simp
      norm_num
    linarith only [h₁, h₄, hε]
  exact eventually_atTop.mp hall

/-- Late members have large logarithms at positive times. -/
theorem exists_length_bound {α : ℝ} (hα : 0 < α) : ∃ A : ℕ → ℝ, Tendsto A atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, 0 ≤ A m ∧ ∀ t > 0, (S.bandSumLength α m t)⁻¹ ≤ A m := by
  have hk : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨S.tendsto_k.comp S.strictMono.tendsto_atTop, .of_forall fun m ↦ S.k_pos _⟩
  have hl : Tendsto (fun m ↦ Real.log (1 / S.k (S.σ m))) atTop atTop := by
    have h := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hk)
    refine h.congr fun m ↦ ?_
    rw [one_div]
    rfl
  refine ⟨fun m ↦ (Real.log (1 / S.k (S.σ m)) / α)⁻¹,
    (hl.atTop_div_const hα).inv_tendsto_atTop, ?_⟩
  filter_upwards [hl.eventually_gt_atTop 0] with m hm
  refine ⟨inv_nonneg.mpr (div_nonneg hm.le hα.le), fun t ht ↦ ?_⟩
  refine inv_anti₀ (div_pos hm hα) (div_le_div_of_nonneg_right ?_ hα.le)
  have h₁ := (carrierScale_mem_Icc (S.k_pos (S.σ m)).le hS.damping_pos.le ht.le).2
  exact Real.log_le_log (one_div_pos.mpr (S.k_pos _)) (one_div_le_one_div_of_le (S.bandScale_pos m t) h₁)

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
