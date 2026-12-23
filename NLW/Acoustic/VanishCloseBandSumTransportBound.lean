module

public import NLW.Acoustic.VanishCloseBandSumTransport

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumChart
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport balance of the band sum

Section 8.9, (8.14): the pairings of the state with the derivatives of the test function (8.33) on
the bands balance up to a multiple of `1 / n_J ^ 2`, as `h → 0`. The derivative of the cutoff in
`n_j / N` costs `1 / N`, the transition terms are killed by the simultaneous test on the gaps, and
the rapid potential costs `1 / k ^ 2`. This holds under the hypotheses of `eventually_balance_le`.

* `VanishCloseBandSumCoefficients.test_low`, `VanishCloseBandSumCoefficients.rootD_low`,
  `VanishCloseBandSumCoefficients.abs_rapidD_le`.
* `VanishCloseBandSumCoefficients.eventually_balance_le`: the estimate.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Jb" => japaneseBracket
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
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c J₀ c' C') {J : ℕ} (hJ : J₀ ≤ J)
  (hhigh : 4 + 3 * √(1 + 3 * D) ≤ n J) {f : RayR → ℝ} {N : ℕ → ℝ} {R₁ : ℝ}
  (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0)

include hS hA hJ hhigh

/-- The band sum vanishes where `H ⟨ξ⟩ < 3`, at all times. -/
theorem test_low (m : ℕ) (t : ℝ) (y ξ : Space) (h : S.bandScale m t * Jb ξ < 3) :
    S.bandSumTest hA.tendsto w hA.strip_pos J f N m (t, y, ξ) = 0 := by
  by_contra hne
  have h₁ : n J - 1 < S.bandSumMagnitude m (t, y, ξ) := series_high hA hJ hne
  rw [bandSumMagnitude_eq_highRoot] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hS.highRoot_le m t (y, ξ)) (S.bandScale_pos m t).le
  have h₃ := mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg (1 + 3 * D))
  have h₄ : S.bandScale m t * (√(1 + 3 * D) * Jb ξ) = √(1 + 3 * D) * (S.bandScale m t * Jb ξ) := by ring
  change S.bandScale m t * _ ≤ S.bandScale m t * (√(1 + 3 * D) * Jb ξ) at h₂
  linarith only [h₁, h₂, h₃, h₄, hhigh]

/-- The derivative of the band sum along the field of the root vanishes where `H ⟨ξ⟩ < 3`. -/
theorem rootD_low (m : ℕ) (t : ℝ) (y ξ : Space) (h : S.bandScale m t * Jb ξ < 3) :
    S.bandSumRootD (S.bandSumTest hA.tendsto w hA.strip_pos J f N) m (t, y, ξ) = 0 := by
  have hc : Continuous fun p : PT ↦ S.bandScale m p.1 * Jb p.2.2 :=
    ((contDiff_bandScale m).continuous.comp continuous_fst).mul
      (contDiff_japaneseBracket.continuous.comp (continuous_snd.comp continuous_snd))
  have h₀ : S.bandSumTest hA.tendsto w hA.strip_pos J f N m =ᶠ[𝓝 (t, y, ξ)] fun _ ↦ 0 := by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with p hp
    exact hS.test_low hA hJ hhigh m p.1 p.2.1 p.2.2 hp
  have h₁ : fderiv ℝ (S.bandSumTest hA.tendsto w hA.strip_pos J f N m) (t, y, ξ) = 0 :=
    h₀.fderiv_eq.trans (fderiv_const_apply 0)
  rw [bandSumRootD, h₁]
  rfl

variable (hU₀ : S.VanishCloseBandSumUniform n J (S.bandSumLocal f N)) {C : ℝ}
  (hC : ∀ j ≥ J, ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x,
    |S.bandSumRootSymbol f N (n j) m (t, x)| ≤ C)

include hU₀ hC

/-- Section 8.9: the rapid potential costs `1 / k ^ 2`, at most a multiple of `1 / n_J ^ 2` on the
bands `j ≥ J`. -/
theorem abs_rapidD_le {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :
    |S.bandSumRapidD (S.bandSumTest hA.tendsto w hA.strip_pos J f N) m (t, x)| ≤
      2 * (K₀ + 1) * (max C 0 + 1) / n J ^ 2 := by
  have hK₀ : 0 ≤ K₀ := (hS.energy _ (S.mem 0).1).nonneg
  have hs := Real.sqrt_nonneg (1 + 3 * D)
  have hn : 4 ≤ n J := by linarith only [hhigh, hs]
  have hrhs : 0 ≤ 2 * (K₀ + 1) * (max C 0 + 1) / n J ^ 2 := by positivity
  let r := S.bandSumRootD (S.bandSumTest hA.tendsto w hA.strip_pos J f N) m (t, x)
  have hr : r = S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α φb 0
      (logBandWeight F₀ n w)) (S.bandSumRootSymbol f N) m (t, x) := hS.rootD_test hA hU₀ ht x
  by_cases h₀ : r = 0
  · unfold bandSumRapidD
    rw [show S.bandSumRootD _ m (t, x) = 0 from h₀, mul_zero, mul_zero, abs_zero]
    exact hrhs
  have hk : n J - 1 < S.bandSumMagnitude m (t, x) := series_high hA hJ (by rwa [hr] at h₀)
  have hrC : |r| ≤ max C 0 := by
    have h := abs_series_le hA vanishCloseBandSumTop_band 0 (A := S.bandSumRootSymbol f N)
      (le_max_right C 0) ht (x := x) fun j hj ↦ (hC j hj m t ht x).trans (le_max_left _ _)
    rw [hr]
    simpa only [pow_zero, one_mul] using h
  have hH := S.bandScale_pos m t
  have hΛ := hS.root_pos m (t, x)
  have hkeq : S.bandSumMagnitude m (t, x) = S.bandScale m t * S.bandSumRoot m (t, x) :=
    S.bandSumMagnitude_eq m (t, x)
  let k := S.bandScale m t * S.bandSumRoot m (t, x)
  have hk₀ : 0 < k := mul_pos hH hΛ
  have hk₁ : n J / 2 ≤ k := by
    rw [hkeq] at hk
    change n J - 1 < k at hk
    linarith only [hk, hn]
  have hV := hS.abs_rapid_factor_le m t
  have he : |S.bandSumRapidD (S.bandSumTest hA.tendsto w hA.strip_pos J f N) m (t, x)| =
      |S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)| *
        ((S.bandSumRoot m (t, x))⁻¹ * (S.bandSumRoot m (t, x))⁻¹ * |r|) := by
    unfold bandSumRapidD
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hΛ)]
  rw [he]
  have hsq : (n J / 2) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hk₁ 2
  calc
    _ ≤ K₀ / (2 * S.bandScale m t ^ 2) * ((S.bandSumRoot m (t, x))⁻¹ * (S.bandSumRoot m (t, x))⁻¹ *
        max C 0) := by gcongr
    _ = K₀ * max C 0 / (2 * k ^ 2) := by
      simp only [k]
      field_simp
    _ ≤ K₀ * max C 0 / (2 * (n J / 2) ^ 2) := by gcongr
    _ = 2 * K₀ * max C 0 / n J ^ 2 := by
      field_simp
    _ ≤ _ := by
      gcongr
      · linarith only
      · linarith only

variable (hratio : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
  (hU₁ : S.VanishCloseBandSumUniform n J (S.bandSumRootSymbol f N))
  (hU₂ : S.VanishCloseBandSumUniform n J (S.bandSumSlowSymbol f N))
  (hU₃ : S.VanishCloseBandSumUniform n J (S.bandSumRateSymbol f N))
  (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hR₁ : 0 < R₁)
  (hKR : closedBall (0 : Space) R₁ ⊆ K) {θ₀ : ℕ → ℝ}
  (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t))
  {B : ℝ} (hB : 0 < B) (hBb : ∀ i m, lpNorm (S.bandSumState m i) 2 MFT ≤ B)

include hfy hratio hU₁ hU₂ hU₃ hKo hR₁ hKR hθ hB hBb

/-- Section 8.9, (8.14): as `h → 0` the balance of the derivatives of the tests on the bands, summed
over the bands `j ≥ J` with the weights `χ₀ (n_j / N) ω_j (k)`, is eventually at most a multiple of
`1 / n_J ^ 2` plus any given `ε > 0`. The constant does not depend on `J` and on the cutoffs in
frequency. -/
theorem eventually_balance_le {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) (hfull : S.VanishCloseBandSumFull α χ ζ ρ) {ε : ℝ}
    (hε : 0 < ε) :
    let W := S.bandSumWeight n α φb 0 (logBandWeight F₀ n w)
    ∀ᶠ m in atTop, |S.bandSumBalance m
      (S.bandSumCut χ ζ ρ (S.bandSumSeries hA.tendsto hA.strip_pos J W (S.bandSumRootSymbol f N)) m)
      (S.bandSumCut χ ζ ρ (S.bandSumSeries hA.tendsto hA.strip_pos J W (S.bandSumSlowSymbol f N)) m)| ≤
        2 * (2 * (K₀ + 1) * (max C 0 + 1) / n J ^ 2) * B ^ 2 + ε := by
  classical
  intro W
  have hδ := hS.damping_pos
  have hα := hA.strip_pos
  have hK := hS.isCompact
  have hK₀ : 0 ≤ K₀ := (hS.energy _ (S.mem 0).1).nonneg
  have hn₀ : 0 < n J := by
    have hs := Real.sqrt_nonneg (1 + 3 * D)
    linarith only [hhigh, hs]
  let ser := fun W A ↦ S.bandSumSeries hA.tendsto hα J W A
  let b := S.bandSumTest hA.tendsto w hα J f N
  obtain ⟨Ct, hT⟩ := vanishCloseBandSumTop_band.deriv_mul (-(δ / α))
  let WT := S.bandSumWeight n α (fun u ↦ -(δ / α) * (u * deriv φb u)) 1 (logBandWeight F₀ n w)
  let WE := S.bandSumWeight n α φb 0 (vanishCloseBandSumEdge n w)
  have hW : S.VanishCloseBandSumWeights n α J W :=
    hS.weights_step hA hJ hratio vanishCloseBandSumTop_band 0
  have hWT : S.VanishCloseBandSumWeights n α J WT := hS.weights_step hA hJ hratio hT 1
  have hWE : S.VanishCloseBandSumWeights n α J WE :=
    hS.weights_edge hA hJ hratio vanishCloseBandSumTop_band
  have g₀ : S.VanishCloseBandSumRegular (1 / 50) b := hS.regular_series hA hW hU₀
  have g₁ : S.VanishCloseBandSumRegular (1 / 50) (ser W (S.bandSumRootSymbol f N)) :=
    hS.regular_series hA hW hU₁
  have g₂ : S.VanishCloseBandSumRegular (1 / 50) (ser W (S.bandSumSlowSymbol f N)) :=
    hS.regular_series hA hW hU₂
  have gT : S.VanishCloseBandSumRegular (1 / 50) (ser WT (S.bandSumLocal f N)) :=
    hS.regular_series hA hWT hU₀
  have gE : S.VanishCloseBandSumRegular (1 / 50) (ser WE (S.bandSumRateSymbol f N)) :=
    hS.regular_series hA hWE hU₃
  -- the derivatives of the band sum
  have e₁ (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :
      S.bandSumRootD b m (t, x) = ser W (S.bandSumRootSymbol f N) m (t, x) := hS.rootD_test hA hU₀ ht x
  have e₂ (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :
      S.bandSumSlowD b m (t, x) = ser W (S.bandSumSlowSymbol f N) m (t, x) +
        (ser WT (S.bandSumLocal f N) m (t, x) + ser WE (S.bandSumRateSymbol f N) m (t, x)) :=
    hS.slowD_test hA hU₀ ht x
  have d₁ : S.VanishCloseBandSumRegular (1 / 50) (S.bandSumRootD b) := g₁.congr e₁
  have d₂ : S.VanishCloseBandSumRegular (1 / 50) (S.bandSumSlowD b) := (g₂.add (gT.add gE)).congr e₂
  -- the supports
  have hz {A : ℝ → ℕ → PT → ℝ} (hA' : ∀ ν m t y ξ, y ∉ closedBall (0 : Space) R₁ → A ν m (t, y, ξ) = 0)
      (W : ℕ → ℕ → PT → ℝ) (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : ser W A m (t, y, ξ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ (hA' (n j) m t y ξ fun h ↦ hy (hKR h))
  have k₀ := hz fun ν m t y ξ hy ↦ bandSumLocal_eq_zero (S := S) hfy N ν m t ξ hy
  have k₁ := hz fun ν m t y ξ hy ↦ (bandSumLocal_fderiv_eq_zero (S := S) hfy N ν m t ξ hy).1
  have k₂ := hz fun ν m t y ξ hy ↦ (bandSumLocal_fderiv_eq_zero (S := S) hfy N ν m t ξ hy).2
  have k₃ := hz fun ν m t y ξ hy ↦ bandSumRateSymbol_eq_zero (S := S) hfy N ν m t ξ hy
  have hgerm (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) :
      b m (t, y, ξ) = 0 ∧ fderiv ℝ (b m) (t, y, ξ) = 0 := by
    have h₀ : b m =ᶠ[𝓝 (t, y, ξ)] fun _ ↦ 0 := by
      filter_upwards [((continuous_fst.comp continuous_snd).continuousAt (x := ((t, y, ξ) : PT))
        ).eventually (hK.isClosed.isOpen_compl.mem_nhds hy)] with p hp
      exact k₀ W m p.1 p.2.1 p.2.2 hp
    exact ⟨h₀.eq_of_nhds, h₀.fderiv_eq.trans (fderiv_const_apply 0)⟩
  have kr (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : S.bandSumRootD b m (t, y, ξ) = 0 := by
    rw [bandSumRootD, (hgerm m t y ξ hy).2]
    rfl
  have ks (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : S.bandSumSlowD b m (t, y, ξ) = 0 := by
    rw [bandSumSlowD, (hgerm m t y ξ hy).1, (hgerm m t y ξ hy).2, mul_zero, add_zero]
    rfl
  -- the magnitudes
  have r₀ : S.VanishCloseBandSumRegion α b := fun m t ht x hx ↦ (hW.series_region _ ht hx).2
  have r₁ : S.VanishCloseBandSumRegion α (S.bandSumRootD b) := fun m t ht x hx ↦ by
    rw [e₁ m t ht x] at hx
    exact (hW.series_region _ ht hx).2
  have r₂ : S.VanishCloseBandSumRegion α (S.bandSumSlowD b) := fun m t ht x hx ↦ by
    rw [e₂ m t ht x] at hx
    by_cases h₁ : ser W (S.bandSumSlowSymbol f N) m (t, x) = 0
    · by_cases h₂ : ser WT (S.bandSumLocal f N) m (t, x) = 0
      · rw [h₁, h₂, zero_add, zero_add] at hx
        exact (hWE.series_region _ ht hx).2
      · exact (hWT.series_region _ ht h₂).2
    · exact (hW.series_region _ ht h₁).2
  -- the size of the test and of the rapid term
  obtain ⟨Cb, hCb⟩ := hU₀.jets
  have hloc (j : ℕ) (hj : j ≥ J) (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1))
      (x : Space × Space) : |S.bandSumLocal f N (n j) m (t, x)| ≤ max Cb 0 := by
    have h := (hCb j hj m t ht).abs_le x.1 x.2
    rw [Real.rpow_zero, mul_one] at h
    exact h.trans (le_max_left _ _)
  have hbA (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :
      |b m (t, x)| ≤ max Cb 0 := by
    have h := abs_series_le hA vanishCloseBandSumTop_band 0 (A := S.bandSumLocal f N)
      (le_max_right Cb 0) ht (x := x) fun j hj ↦ hloc j hj m t ht x
    refine h.trans_eq ?_
    rw [pow_zero, one_mul, one_mul]
  have hbal := hS.tendsto_cut_balance hKo g₀ (by norm_num) (by norm_num) (k₀ W)
    (fun m t y ξ h ↦ hS.test_low hA hJ hhigh m t y ξ h) hbA r₀ hχ hfull d₂ d₁ ks kr r₂ r₁
  have hedge := hS.tendsto_edge hA hJ hratio hR₁ hfy hU₃ hθ hχ hfull
  have htop : Tendsto (fun m ↦ (Pair (S.bandSumCut χ ζ ρ (ser WT (S.bandSumLocal f N)) m)
      (S.bandSumState m 0) (S.bandSumState m 1)).im) atTop (𝓝 0) := by
    obtain ⟨A, hA₁, hA₂⟩ := hS.exists_length_bound hα
    have hlim : Tendsto (fun m ↦ max Ct 0 * A m * max Cb 0) atTop (𝓝 0) := by
      have h := (hA₁.const_mul (max Ct 0)).mul_const (max Cb 0)
      rwa [mul_zero, zero_mul] at h
    have h := hS.tendsto_pairing_of_sup (gT.symbol_cut hδ hK (k₀ WT) hχ) (by norm_num) (by norm_num)
      hlim (by
        filter_upwards [hA₂] with m hm
        refine abs_cut_le hδ hχ (mul_nonneg (mul_nonneg (le_max_right _ _) hm.1) (le_max_right _ _))
          fun t ht ht₀ x ↦ ?_
        have h := abs_series_le hA hT 1 (A := S.bandSumLocal f N) (le_max_right Cb 0) ht (x := x)
          fun j hj ↦ hloc j hj m t ht x
        rw [pow_one] at h
        have hN := inv_nonneg.mpr (bandSumLength_inv_lt (S := S) hα ht).1.le
        exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (hm.2 t ht₀) hN
          (le_max_right _ _)) (le_max_right _ _))) 0 1
    have h' := (Complex.continuous_im.tendsto 0).comp h
    rwa [Complex.zero_im] at h'
  have d₃ : S.VanishCloseBandSumRegular (1 / 50) (S.bandSumRapidD b) := by
    have h := ((hS.regular_inv.mul hS.regular_inv).mul d₁).rapid hS (b₀ := 3) (by norm_num)
      fun m t y ξ h ↦ by
        rw [show S.bandSumRootD b m (t, y, ξ) = 0 from hS.rootD_low hA hJ hhigh m t y ξ h, mul_zero]
    rw [show (-1 + -1 + 1 / 50 + 2 : ℝ) = 1 / 50 by norm_num] at h
    exact h
  have kp (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : S.bandSumRapidD b m (t, y, ξ) = 0 := by
    rw [bandSumRapidD, kr m t y ξ hy, mul_zero, mul_zero]
  let A := 2 * (K₀ + 1) * (max C 0 + 1) / n J ^ 2
  have hA₀ : 0 < A := by positivity
  have hU := hS.state_free 0
  have hrap := eventually_norm_bandSumPairing_le hK (d₃.symbol_cut hδ hK kp hχ) (by norm_num)
    (by norm_num) hU.1 hU.2 hU.1 hU.2.1 hA₀ (fun m ↦ abs_cut_le hδ hχ hA₀.le fun t ht _ x ↦
      hS.abs_rapidD_le hA hJ hhigh hU₀ hC ht x) hB (hBb 0) (hBb 0) (ε := ε / 4) (by positivity)
  have hε₄ : 0 < ε / 4 := by positivity
  have hsmall {q : ℕ → ℝ} (h : Tendsto q atTop (𝓝 0)) : ∀ᶠ m in atTop, |q m| < ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp h _ hε₄] with m hm
    rwa [Real.dist_eq, sub_zero] at hm
  filter_upwards [hsmall hbal, hsmall hedge, hsmall htop, hrap] with m q₁ q₂ q₃ q₄
  have c₁' : S.bandSumCut χ ζ ρ (S.bandSumRootD b) m =
      S.bandSumCut χ ζ ρ (ser W (S.bandSumRootSymbol f N)) m := bandSumCut_congr hδ hχ e₁ m
  have c₂ : Pair (S.bandSumCut χ ζ ρ (S.bandSumSlowD b) m) (S.bandSumState m 0) (S.bandSumState m 1) =
      Pair (S.bandSumCut χ ζ ρ (ser W (S.bandSumSlowSymbol f N)) m) (S.bandSumState m 0)
          (S.bandSumState m 1) +
        (Pair (S.bandSumCut χ ζ ρ (ser WT (S.bandSumLocal f N)) m) (S.bandSumState m 0)
            (S.bandSumState m 1) +
          Pair (S.bandSumCut χ ζ ρ (ser WE (S.bandSumRateSymbol f N)) m) (S.bandSumState m 0)
            (S.bandSumState m 1)) := by
    have e₂' := bandSumCut_congr hδ hχ (G' := fun m p ↦ ser W (S.bandSumSlowSymbol f N) m p +
      (ser WT (S.bandSumLocal f N) m p + ser WE (S.bandSumRateSymbol f N) m p)) e₂ m
    rw [e₂', hS.pairing_cut_add g₂ (gT.add gE) (k₂ W) (fun m t y ξ hy ↦ by
      rw [k₀ WT m t y ξ hy, k₃ WE m t y ξ hy, add_zero]) hχ m 0 1,
      hS.pairing_cut_add gT gE (k₀ WT) (k₃ WE) hχ m 0 1]
  rw [c₁', c₂, Complex.add_im, Complex.add_im] at q₁
  have q₅ := (Complex.abs_re_le_norm _).trans q₄
  unfold bandSumBalance
  obtain ⟨a₁, b₁⟩ := abs_lt.mp q₁
  obtain ⟨a₂, b₂⟩ := abs_lt.mp q₂
  obtain ⟨a₃, b₃⟩ := abs_lt.mp q₃
  obtain ⟨a₅, b₅⟩ := abs_le.mp q₅
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [a₁, a₂, a₃, b₅, b₂, b₃, a₅]
  · linarith only [b₁, a₂, a₃, b₅, b₂, b₃, a₅]

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
