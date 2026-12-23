module

public import NLW.Acoustic.VanishCloseBandSumGapRate
public import NLW.Acoustic.VanishCloseBandSumSeries

import all NLW.Acoustic.LogBandQuotientJets
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivative of a sum over the bands

Section 8.9, proof of (8.14): a derivative of the test function (8.33) in time, position and
covector consists of the sum of the derivatives of the tests on the bands, of the derivative of the
cutoff in `n_j / N`, which costs `1 / N`, and of the derivatives of the steps, which live on the
gaps and are multiplied by the derivative of the magnitude.

* `VanishCloseBandSumForms.pair_step`, `pair_edge`, `pair_edge'`: the three pairs of profiles.
* `VanishCloseBandSumCoefficients.weights_of_pair`: they give admissible weights.
* `VanishCloseBandSumCoefficients.fderiv_series`: the derivative.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "F₀" => graphJoinBandStep

/-- The derivative of the step, and its product with the variable, are supported in `[-1, 1]`. -/
private theorem step_deriv_zero {u : ℝ} (hu : 1 ≤ |u|) : deriv F₀ u = 0 := by
  obtain ⟨hs, -, hl, hr, -⟩ := graph_join_band_step_spec
  rcases le_abs.mp hu with h | h
  · have h₁ : ContDiff ℝ ∞ (fun v ↦ F₀ v - 1) := hs.sub contDiff_const
    have h₂ := deriv_eq_zero_of_eq_zero_Ici h₁ (B := 1) (fun v hv ↦ by rw [hr v hv, sub_self]) h
    rwa [deriv_sub_const] at h₂
  · have h₁ : ContDiff ℝ ∞ (fun v ↦ F₀ (-v)) := hs.comp contDiff_neg
    have h₂ := deriv_eq_zero_of_eq_zero_Ici h₁ (B := 1) (fun v hv ↦ hl _ (by
      linarith only [hv])) h
    rw [deriv_comp_neg, neg_neg, neg_eq_zero] at h₂
    exact h₂

/-- The magnitude times the derivative of the weight `ω_j`, as two pairs of profiles. -/
@[expose] def vanishCloseBandSumEdge (n w : ℕ → ℝ) (j : ℕ) (k : ℝ) : ℝ :=
  vanishCloseStepPair n w (fun j ↦ n j / w j) (fun j ↦ n (j + 1) / w (j + 1)) (deriv F₀) j k +
    vanishCloseStepPair n w (fun _ ↦ 1) (fun _ ↦ 1) (fun u ↦ u * deriv F₀ u) j k

namespace VanishCloseBandSumForms

variable {V : ℝ → ℝ} {n w : ℕ → ℝ} {A : ℕ → ℝ → ℝ → Mat} {a c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A a c J₀ c' C')

include hA

theorem hasDerivAt_weight (j : ℕ) {k : ℝ} (hk : k ≠ 0) :
    HasDerivAt (logBandWeight F₀ n w j) (vanishCloseBandSumEdge n w j k / k) k := by
  have hs := graph_join_band_step_spec.1
  have h (i : ℕ) : HasDerivAt (fun k ↦ F₀ ((k - n i) / w i)) (deriv F₀ ((k - n i) / w i) * (1 / w i))
      k := (hs.differentiable (by simp) _).hasDerivAt.comp k
        (((hasDerivAt_id k).sub_const (n i)).div_const (w i))
  refine ((h j).sub (h (j + 1))).congr_deriv ?_
  have h₁ := (hA.width_pos j).ne'
  have h₂ := (hA.width_pos (j + 1)).ne'
  simp only [vanishCloseBandSumEdge, vanishCloseStepPair]
  field_simp
  ring

/-- Profiles supported in `[-1, 1]` give pairs supported on the band. -/
private theorem support_of_zero {p q : ℕ → ℝ} {G : ℝ → ℝ} (hG : ∀ u, 1 ≤ |u| → G u = 0) (j : ℕ) (k : ℝ)
    (h : vanishCloseStepPair n w p q G j k ≠ 0) : n j - w j < k ∧ k < n (j + 1) + w (j + 1) := by
  have h₁ := hA.width_pos j
  have h₂ := hA.width_pos (j + 1)
  have ho := hA.gap_order j
  have hz (i : ℕ) (hi : G ((k - n i) / w i) ≠ 0) : |k - n i| < w i := by
    by_contra! hle
    refine hi (hG _ ?_)
    rw [abs_div, abs_of_pos (hA.width_pos i), le_div_iff₀ (hA.width_pos i), one_mul]
    exact hle
  by_cases h₃ : G ((k - n j) / w j) = 0
  · have h₄ : G ((k - n (j + 1)) / w (j + 1)) ≠ 0 := fun h₄ ↦ h (by
      simp only [vanishCloseStepPair, h₃, h₄, mul_zero, sub_self])
    obtain ⟨l, r⟩ := abs_lt.mp (hz _ h₄)
    exact ⟨by linarith only [l, ho, h₁, h₂], by linarith only [r]⟩
  · obtain ⟨l, r⟩ := abs_lt.mp (hz _ h₃)
    exact ⟨by linarith only [l], by linarith only [r, ho, h₁, h₂]⟩

omit hA in
private theorem one_le_quotient (hW : VanishCloseBandSumWindows n w a c J₀) {j : ℕ} (hj : j ≥ J₀) :
    1 ≤ (1 + n j) * (w j)⁻¹ := by
  have hw := hW.width_pos j
  rw [← div_eq_mul_inv, one_le_div hw]
  linarith only [hW.width_le j hj, hW.center_nonneg j]

omit hA in
private theorem center_le_quotient (hW : VanishCloseBandSumWindows n w a c J₀) (j : ℕ) :
    |n j / w j| ≤ (1 + n j) * (w j)⁻¹ := by
  have hw := hW.width_pos j
  rw [abs_of_nonneg (div_nonneg (hW.center_nonneg j) hw.le), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith only) hw.le

/-- The step gives an admissible pair. -/
theorem pair_step : ∃ E, VanishCloseBandSumPair n w (fun _ ↦ 1) (fun _ ↦ 1) J₀ F₀ E := by
  obtain ⟨hs, -, -, -, E, hE, hj⟩ := graph_join_band_step_spec
  have hone {j : ℕ} (hj : j ≥ J₀) : |(1 : ℝ)| ≤ (E + 1) * ((1 + n j) * (w j)⁻¹) := by
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hE)
      (one_le_quotient hA.toVanishCloseBandSumWindows hj)
  refine ⟨E + 1, hs, by positivity, fun r hr u ↦ (hj r hr u).trans (by linarith only),
    fun j hj ↦ hone hj, fun j hj ↦ hone (hj.trans (Nat.le_succ j)), fun j _ k h ↦ ?_⟩
  refine (hA.weight_mem j k).2 ?_
  simpa only [vanishCloseStepPair, one_mul, logBandWeight] using h

/-- The derivative of the step with the coefficients `n / w` gives an admissible pair. -/
theorem pair_edge : ∃ E, VanishCloseBandSumPair n w (fun j ↦ n j / w j)
    (fun j ↦ n (j + 1) / w (j + 1)) J₀ (deriv F₀) E := by
  have hs : ContDiff ℝ ∞ (deriv F₀) := (contDiff_infty_iff_deriv.mp graph_join_band_step_spec.1).2
  obtain ⟨E, hE, hj⟩ := exists_iteratedDeriv_bound hs
    (fun u hu ↦ step_deriv_zero ((by norm_num : (1 : ℝ) ≤ 3).trans hu)) 30
  have hq (j : ℕ) : |n j / w j| ≤ (E + 1) * ((1 + n j) * (w j)⁻¹) :=
    (center_le_quotient hA.toVanishCloseBandSumWindows j).trans (le_mul_of_one_le_left
      (mul_nonneg (add_nonneg zero_le_one (hA.center_nonneg j)) (inv_nonneg.mpr (hA.width_pos j).le))
        (le_add_of_nonneg_left hE.le))
  exact ⟨E + 1, hs, by positivity, fun r hr u ↦ (hj r hr u).trans (by linarith only),
    fun j _ ↦ hq j, fun j _ ↦ hq (j + 1), fun j _ k h ↦
      hA.support_of_zero (fun u hu ↦ step_deriv_zero hu) j k h⟩

/-- The product of the variable and the derivative of the step gives an admissible pair. -/
theorem pair_edge' : ∃ E, VanishCloseBandSumPair n w (fun _ ↦ 1) (fun _ ↦ 1) J₀
    (fun u ↦ u * deriv F₀ u) E := by
  have hs : ContDiff ℝ ∞ (fun u ↦ u * deriv F₀ u) :=
    contDiff_id.mul (contDiff_infty_iff_deriv.mp graph_join_band_step_spec.1).2
  have hz (u : ℝ) (hu : 1 ≤ |u|) : u * deriv F₀ u = 0 := by rw [step_deriv_zero hu, mul_zero]
  obtain ⟨E, hE, hj⟩ := exists_iteratedDeriv_bound hs
    (fun u hu ↦ hz u ((by norm_num : (1 : ℝ) ≤ 3).trans hu)) 30
  have hone {j : ℕ} (hj : j ≥ J₀) : |(1 : ℝ)| ≤ (E + 1) * ((1 + n j) * (w j)⁻¹) := by
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hE.le)
      (one_le_quotient hA.toVanishCloseBandSumWindows hj)
  exact ⟨E + 1, hs, by positivity, fun r hr u ↦ (hj r hr u).trans (by linarith only),
    fun j hj ↦ hone hj, fun j hj ↦ hone (hj.trans (Nat.le_succ j)), fun j _ k h ↦
      hA.support_of_zero hz j k h⟩

end VanishCloseBandSumForms

/-- Later bands keep the admissibility of a pair. -/
theorem VanishCloseBandSumPair.mono {n w a b : ℕ → ℝ} {J₀ J : ℕ} {G : ℝ → ℝ} {E : ℝ}
    (h : VanishCloseBandSumPair n w a b J₀ G E) (hJ : J₀ ≤ J) :
    VanishCloseBandSumPair n w a b J G E :=
  ⟨h.smooth, h.nonneg, h.jets, fun j hj ↦ h.left j (hJ.trans hj), fun j hj ↦ h.right j (hJ.trans hj),
    fun j hj ↦ h.support j (hJ.trans hj)⟩

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c J₀ c' C') {J : ℕ} (hJ : J₀ ≤ J)
  (hratio : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)

include hS hA hJ hratio

/-- Admissible pairs of profiles give admissible weights. -/
theorem weights_of_pair {Φ : ℝ → ℝ} {CΦ : ℝ} (hΦ : VanishCloseBandSumTop Φ CΦ) (r : ℕ)
    {p q : ℕ → ℝ} {G : ℝ → ℝ} {E : ℝ} (hP : VanishCloseBandSumPair n w p q J G E) :
    S.VanishCloseBandSumWeights n α J
      (S.bandSumWeight n α Φ r (vanishCloseStepPair n w p q G)) := by
  obtain ⟨L, hL, h⟩ := hS.weight_raw hA hΦ r hJ hratio hP
  refine ⟨⟨L, hL, fun j hj ↦ (h j hj).1⟩, fun j _ m t ht x ↦ ?_, fun j hj ↦ (h j hj).2,
    fun j _ m t ht x hx ↦ ?_⟩
  · have hN := (bandSumLength_inv_lt hA.strip_pos ht).1
    have hL : ContDiffAt ℝ ∞ (fun p : PT ↦ S.bandSumLength α m p.1) (t, x) :=
      ContDiffAt.comp (t, x) (contDiffAt_bandSumLength α m t) contDiffAt_fst
    have hk := (hS.contDiff_magnitude m).contDiffAt (x := (t, x))
    have hG (i : ℕ) : ContDiffAt ℝ ∞ (fun p : PT ↦ G ((S.bandSumMagnitude m p - n i) / w i)) (t, x) :=
      hP.smooth.contDiffAt.comp (t, x) ((hk.sub contDiffAt_const).div_const _)
    exact ((hΦ.smooth.contDiffAt.comp (t, x) (contDiffAt_const.div hL hN.ne')).mul
      ((hL.inv hN.ne').pow r)).mul ((contDiffAt_const.mul (hG j)).sub
        (contDiffAt_const.mul (hG (j + 1))))
  · have hN := (bandSumLength_inv_lt hA.strip_pos ht).1
    have hz : Φ (n j / S.bandSumLength α m t) = 0 := by
      refine hΦ.zero _ (((le_div_iff₀ hN).mpr ?_))
      have hb : 0 ≤ narrowWindowB * S.bandSumLength α m t :=
        mul_nonneg (by norm_num [narrowWindowB]) hN.le
      linarith only [hx, hb]
    change Φ (n j / S.bandSumLength α m t) * _ * _ = 0
    rw [hz, zero_mul, zero_mul]

omit hJ hratio in
/-- Proof of (8.14): the derivative of a sum over the bands with the weights `Φ (n_j / N) ω_j (k)`
in a direction `v` of the time, the position and the covector: the sum of the derivatives, the
derivative of the cutoff in `n_j / N`, and the terms on the gaps, which are multiplied by the
logarithmic derivative of the magnitude. -/
theorem fderiv_series {Φ : ℝ → ℝ} {CΦ : ℝ} (hΦ : VanishCloseBandSumTop Φ CΦ) {A : ℝ → ℕ → PT → ℝ}
    (hU : S.VanishCloseBandSumUniform n J A) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1))
    (x : Space × Space) (v : PT) :
    let ψ := logBandWeight F₀ n w
    let B := fun W A ↦ S.bandSumSeries hA.tendsto hA.strip_pos J W A m (t, x)
    fderiv ℝ (S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α Φ 0 ψ) A m) (t, x) v =
      B (S.bandSumWeight n α Φ 0 ψ) (fun ν m p ↦ fderiv ℝ (A ν m) p v) +
        v.1 * B (S.bandSumWeight n α (fun u ↦ -(δ / α) * (u * deriv Φ u)) 1 ψ) A +
          fderiv ℝ (S.bandSumMagnitude m) (t, x) v / S.bandSumMagnitude m (t, x) *
            B (S.bandSumWeight n α Φ 0 (vanishCloseBandSumEdge n w)) A := by
  intro ψ B
  have hα := hA.strip_pos
  have hH := S.bandScale_pos m t
  have hN := (bandSumLength_inv_lt hα ht).1
  let N := S.bandSumLength α m
  let k := S.bandSumMagnitude m
  have hk₀ := (hS.magnitude_pos m (t, x)).ne'
  let s₁ := scaledNarrowWindowActive n hA.tendsto hα J (S.bandScale m t / 2)
  let s := scaledNarrowWindowActive n hA.tendsto hα J (S.bandScale m t)
  have hb : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
  -- the sum may be taken over a fixed set near the point
  have hev : S.bandSumSeries hA.tendsto hα J (S.bandSumWeight n α Φ 0 ψ) A m =ᶠ[𝓝 (t, x)] fun p ↦
      ∑ j ∈ s₁, S.bandSumWeight n α Φ 0 ψ j m p * A (n j) m p := by
    have hc : Continuous fun p : PT ↦ S.bandScale m p.1 :=
      (contDiff_bandScale m).continuous.comp continuous_fst
    filter_upwards [eventually_bandScale_lt ht x,
      continuousAt_const.eventually_lt hc.continuousAt (half_lt_self hH)] with p hp hp'
    refine Finset.sum_subset (scaledNarrowWindowActive_subset_of_le (half_pos hH) hp'.le)
      fun j hj hj' ↦ ?_
    have hNp := (bandSumLength_inv_lt hα hp).1
    have hlt : narrowWindowB * S.bandSumLength α m p.1 < n j := lt_of_not_ge fun h ↦
      hj' (mem_scaledNarrowWindowActive.mpr ⟨(mem_scaledNarrowWindowActive.mp hj).1, h⟩)
    have hz : Φ (n j / S.bandSumLength α m p.1) = 0 := hΦ.zero _ ((le_div_iff₀ hNp).mpr (by
      have := mul_nonneg hb hNp.le
      linarith only [hlt, this]))
    change Φ (n j / S.bandSumLength α m p.1) * _ * _ * _ = 0
    rw [hz, zero_mul, zero_mul, zero_mul]
  -- the derivative of one weight
  have hweight (j : ℕ) : HasFDerivAt (S.bandSumWeight n α Φ 0 ψ j m)
      (Φ (n j / N t) • ((vanishCloseBandSumEdge n w j (k (t, x)) / k (t, x)) • fderiv ℝ k (t, x)) +
        ψ j (k (t, x)) • ((deriv Φ (n j / N t) * (-(n j * (δ / α)) / N t ^ 2)) •
          ContinuousLinearMap.fst ℝ ℝ (Space × Space))) (t, x) := by
    have h₁ : HasDerivAt (fun r ↦ Φ (n j / N r)) (deriv Φ (n j / N t) *
        (-(n j * (δ / α)) / N t ^ 2)) t := by
      have h := (hΦ.smooth.differentiable (by simp) (n j / N t)).hasDerivAt.comp t
        ((hasDerivAt_const t (n j)).div (hasDerivAt_bandSumLength (S := S) α m t) hN.ne')
      exact h.congr_deriv (by rw [zero_mul, zero_sub])
    have h₂ : HasFDerivAt (fun p : PT ↦ Φ (n j / N p.1)) ((deriv Φ (n j / N t) *
        (-(n j * (δ / α)) / N t ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (Space × Space)) (t, x) :=
      HasDerivAt.comp_hasFDerivAt (t, x) (h₂ := fun r ↦ Φ (n j / N r)) h₁ hasFDerivAt_fst
    have h₃ : HasFDerivAt (fun p : PT ↦ ψ j (k p))
        ((vanishCloseBandSumEdge n w j (k (t, x)) / k (t, x)) • fderiv ℝ k (t, x)) (t, x) :=
      HasDerivAt.comp_hasFDerivAt (t, x) (hA.hasDerivAt_weight j hk₀)
        ((hS.contDiff_magnitude m).differentiable (by simp) (t, x)).hasFDerivAt
    refine (h₂.mul h₃).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
    change Φ (n j / N p.1) * (N p.1)⁻¹ ^ 0 * _ = Φ (n j / N p.1) * _
    rw [pow_zero, mul_one]
  have hsum : HasFDerivAt (fun p ↦ ∑ j ∈ s₁, S.bandSumWeight n α Φ 0 ψ j m p * A (n j) m p) _ (t, x) :=
    HasFDerivAt.fun_sum fun j hj ↦ (hweight j).mul ((hU.smooth j
      (mem_scaledNarrowWindowActive.mp hj).1 m t ht x).differentiableAt (by simp)).hasFDerivAt
  rw [(hsum.congr_of_eventuallyEq hev).fderiv]
  have hterm (j : ℕ) : (S.bandSumWeight n α Φ 0 ψ j m (t, x) • fderiv ℝ (A (n j) m) (t, x) +
      A (n j) m (t, x) • (Φ (n j / N t) • ((vanishCloseBandSumEdge n w j (k (t, x)) / k (t, x)) •
        fderiv ℝ k (t, x)) + ψ j (k (t, x)) • ((deriv Φ (n j / N t) *
          (-(n j * (δ / α)) / N t ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (Space × Space)))) v =
      Φ (n j / N t) * (N t)⁻¹ ^ 0 * ψ j (k (t, x)) * fderiv ℝ (A (n j) m) (t, x) v +
        v.1 * (-(δ / α) * (n j / N t * deriv Φ (n j / N t)) * (N t)⁻¹ ^ 1 * ψ j (k (t, x)) *
          A (n j) m (t, x)) + fderiv ℝ k (t, x) v / k (t, x) *
            (Φ (n j / N t) * (N t)⁻¹ ^ 0 * vanishCloseBandSumEdge n w j (k (t, x)) *
              A (n j) m (t, x)) := by
    change Φ (n j / N t) * (N t)⁻¹ ^ 0 * ψ j (k (t, x)) * fderiv ℝ (A (n j) m) (t, x) v +
      A (n j) m (t, x) * (Φ (n j / N t) * (vanishCloseBandSumEdge n w j (k (t, x)) / k (t, x) *
        fderiv ℝ k (t, x) v) + ψ j (k (t, x)) * (deriv Φ (n j / N t) *
          (-(n j * (δ / α)) / N t ^ 2) * v.1)) = _
    have hN' : N t ≠ 0 := hN.ne'
    have hk' : k (t, x) ≠ 0 := hk₀
    have hα' := hα.ne'
    rw [pow_zero, pow_one]
    field_simp
    ring
  have hoff (j : ℕ) (hj : j ∈ s₁) (hj' : j ∉ s) :
      Φ (n j / N t) = 0 ∧ deriv Φ (n j / N t) = 0 := by
    have hlt : narrowWindowB * N t < n j := lt_of_not_ge fun h ↦
      hj' (mem_scaledNarrowWindowActive.mpr ⟨(mem_scaledNarrowWindowActive.mp hj).1, h⟩)
    have hle : narrowWindowB / 5 ≤ n j / N t := (le_div_iff₀ hN).mpr (by
      have := mul_nonneg hb hN.le
      linarith only [hlt, this])
    exact ⟨hΦ.zero _ hle, deriv_eq_zero_of_eq_zero_Ici hΦ.smooth hΦ.zero hle⟩
  have hsub : s ⊆ s₁ := scaledNarrowWindowActive_subset_of_le (half_pos hH) (half_le_self hH.le)
  have happ : (∑ j ∈ s₁, (S.bandSumWeight n α Φ 0 ψ j m (t, x) • fderiv ℝ (A (n j) m) (t, x) +
      A (n j) m (t, x) • (Φ (n j / N t) • ((vanishCloseBandSumEdge n w j (k (t, x)) / k (t, x)) •
        fderiv ℝ k (t, x)) + ψ j (k (t, x)) • ((deriv Φ (n j / N t) *
          (-(n j * (δ / α)) / N t ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (Space × Space))))) v =
      ∑ j ∈ s₁, (S.bandSumWeight n α Φ 0 ψ j m (t, x) • fderiv ℝ (A (n j) m) (t, x) +
        A (n j) m (t, x) • (Φ (n j / N t) • ((vanishCloseBandSumEdge n w j (k (t, x)) / k (t, x)) •
          fderiv ℝ k (t, x)) + ψ j (k (t, x)) • ((deriv Φ (n j / N t) *
            (-(n j * (δ / α)) / N t ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (Space × Space)))) v := by
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ v) _ _
  refine happ.trans ?_
  simp only [hterm]
  rw [← Finset.sum_subset hsub fun j hj hj' ↦ by
    obtain ⟨h₁, h₂⟩ := hoff j hj hj'
    rw [h₁, h₂]
    ring]
  simp only [B, bandSumSeries, bandSumWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
