module

public import NLW.Acoustic.VanishCloseBandSumGenerators
public import NLW.Acoustic.VanishCloseBandSumBound

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equality of the two diagonals at large magnitudes

(8.23) for large `k`: pairing the state with `H Op_h(Q / k)` times the off-diagonal matrix, the
leading products give `Q diag (-1 - 𝒱 / k², 1)`, and all other terms gain a power of the scale (`H`
is the scale `h` of the paper). So for a probe `Q` which vanishes for magnitudes below `R` the real
parts of the two diagonal pairings differ by at most a multiple of `R⁻²` times the bound of `Q` in
the limit.

* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.eventually_equipartition`: the estimate.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The two components of the state have a common bound in `L²`. -/
theorem exists_state_bound : ∃ B > (0 : ℝ), ∀ i m, lpNorm (S.bandSumState m i) 2 MFT ≤ B := by
  obtain ⟨B₀, h₀⟩ := (hS.state_free 0).2.2.1
  obtain ⟨B₁, h₁⟩ := (hS.state_free 1).2.2.1
  refine ⟨max 1 (max B₀ B₁), zero_lt_one.trans_le (le_max_left _ _), fun i m ↦ ?_⟩
  fin_cases i
  · exact (h₀ m).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₁ m).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The quotient of a probe by the root, with its time derivative. -/
private theorem regular_quotient {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    let G := fun m p ↦ S.bandSumProbe q m p * (S.bandSumRoot m p)⁻¹
    S.VanishCloseBandSumRegular (-1) G ∧
      S.VanishCloseBandSumRegular (-1) (fun m ↦ vanishCloseBandSumTime (G m)) := by
  intro G
  have hP := S.regular_probe hc hB hEll hq
  have h₁ := hP.mul hS.regular_inv
  have h₂ := ((S.regular_probe_time hc hB hEll hq).mul hS.regular_inv).add
    (hP.mul hS.regular_inv_time)
  rw [zero_add] at h₁ h₂
  exact ⟨h₁, h₂.congr fun m t ht w ↦ hP.time_mul hS.regular_inv ht w⟩

/-- The rapid potential against a probe which vanishes at small magnitudes: the symbol `(𝒱 / k²) Q`
has order zero and size `O(R⁻²)`. -/
private theorem rapid_quotient {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) {A b₀ : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ m p, |S.bandSumProbe q m p| ≤ A) (hb₀ : 0 < b₀)
    (hlow : ∀ m t y ξ, S.bandScale m t * J ξ < b₀ → S.bandSumProbe q m (t, y, ξ) = 0) :
    let G := fun m (p : PT) ↦ 2 * (S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
      (S.bandSumProbe q m p * ((S.bandSumRoot m p)⁻¹ * (S.bandSumRoot m p)⁻¹)))
    S.VanishCloseBandSumRegular 0 G ∧ ∀ m p, |G m p| ≤ K₀ * A / (min 1 κ * b₀ ^ 2) := by
  intro G
  have hK₀ := (hS.energy _ (S.mem 0).1).nonneg
  have hκ : 0 < min 1 κ := lt_min zero_lt_one hS.elliptic_pos
  have h := (S.regular_probe hc hB hEll hq).mul (hS.regular_inv.mul hS.regular_inv)
  have h' := (h.rapid hS hb₀ fun m t y ξ hξ ↦ by rw [hlow m t y ξ hξ, zero_mul]).const_mul 2
  rw [show (0 : ℝ) + (-1 + -1) + 2 = 0 by norm_num] at h'
  refine ⟨h', fun m p ↦ ?_⟩
  obtain ⟨t, y, ξ⟩ := p
  have hbound : 0 ≤ K₀ * A / (min 1 κ * b₀ ^ 2) := by positivity
  by_cases hξ : S.bandScale m t * J ξ < b₀
  · simp only [G, hlow m t y ξ hξ, zero_mul, mul_zero, abs_zero]
    exact hbound
  · have hH := S.bandScale_pos m t
    have hl := hS.root_pos m (t, y, ξ)
    have hJ := japaneseBracket_pos ξ
    have hroot := hS.root_lower m t y ξ
    have hk : min 1 κ * b₀ ^ 2 ≤ S.bandScale m t ^ 2 * S.bandSumRoot m (t, y, ξ) ^ 2 := by
      have h₁ : √(min 1 κ) * b₀ ≤ S.bandScale m t * S.bandSumRoot m (t, y, ξ) := by
        refine (mul_le_mul_of_nonneg_left (not_lt.mp hξ) (Real.sqrt_nonneg _)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hroot hH.le
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
      rwa [mul_pow, mul_pow, Real.sq_sqrt hκ.le] at h₂
    have he : G m (t, y, ξ) = S.rapidPotential (S.σ m) t * S.bandSumProbe q m (t, y, ξ) /
        (S.bandScale m t ^ 2 * S.bandSumRoot m (t, y, ξ) ^ 2) := by
      simp only [G]
      field_simp
    rw [he, abs_div, abs_mul, abs_of_pos (by positivity : 0 < S.bandScale m t ^ 2 *
      S.bandSumRoot m (t, y, ξ) ^ 2)]
    refine div_le_div₀ (by positivity) (mul_le_mul ?_ (hA m _) (abs_nonneg _) hK₀) (by positivity) hk
    exact (hS.energy _ (S.mem (S.σ m)).1).rapid_bound _

/-- (8.23) on the face `k = ∞`, equality of the diagonal measures, at finite scale: there is a
constant such that for every smooth `q`, at most `A` on the carrier and vanishing for compactified
magnitudes up to `R / (1 + R)`, the two diagonal pairings of the late members with the probe `q`
differ by at most the constant times `A R⁻²`, up to any positive error. -/
theorem eventually_equipartition {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ) :
    ∃ N : ℝ, ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q → ∀ {A R : ℝ}, 0 < A → 0 < R →
      (∀ x ∈ weylPolynomialTestSet (outer + 1) (Metric.closedBall (0 : Space) 1), |q x| ≤ A) →
      (∀ x : WeylTestAmbient, x.2.2.2.1 ≤ R / (1 + R) → q x = 0) → ∀ ε > (0 : ℝ), ∀ᶠ m in atTop,
        |(Pair (S.bandSumProbe q m) (S.bandSumState m 0) (S.bandSumState m 0)).re -
          (Pair (S.bandSumProbe q m) (S.bandSumState m 1) (S.bandSumState m 1)).re| ≤
            N * (A / R ^ 2) + ε := by
  classical
  obtain ⟨M, hM, hlow⟩ := S.exists_probe_low hB
  obtain ⟨B, hB₀, hBU⟩ := hS.exists_state_bound
  have hK₀ := (hS.energy _ (S.mem 0).1).nonneg
  have hκ : 0 < min 1 κ := lt_min zero_lt_one hS.elliptic_pos
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  refine ⟨2 * ((K₀ + 1) * M ^ 2 / min 1 κ) * B ^ 2, fun {q} hq {A R} hA₀ hR hqA hqR ε hε ↦ ?_⟩
  let P := S.bandSumProbe q
  have hPA (m : ℕ) (p : PT) : |P m p| ≤ A := S.abs_bandSumProbe_le hqA hA₀.le m p
  let b₀ := R / M
  have hb₀ : 0 < b₀ := div_pos hR hM₀
  have hPl (m : ℕ) (t : ℝ) (y ξ : Space) (h : S.bandScale m t * J ξ < b₀) : P m (t, y, ξ) = 0 :=
    hlow q R hR.le hqR m t y ξ h
  let K' := Metric.closedBall (0 : Space) (outer + 1)
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hS' := hS.mono (hS.isCompact.union hK') subset_union_left
  have hKK : IsCompact (K ∪ K') := hS.isCompact.union hK'
  have hP₀ (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K ∪ K') : P m (t, y, ξ) = 0 :=
    S.bandSumProbe_eq_zero q m t y ξ fun h ↦ hy (Or.inr h)
  obtain ⟨χ, ζ, ρ, hχ, hζ, hζc, hζ₁, hρ, htr⟩ := hS.exists_truncation (fun _ : Unit ↦ P)
    fun _ m ↦ S.bandSumProbe_bounded hc hB hEll hq m
  have hcut : S.VanishCloseBandSumCutoffs χ ζ ρ := ⟨hχ, hζ, hζc, hζ₁, hρ⟩
  -- the test `H Q / k`
  let G (m : ℕ) (p : PT) : ℝ := P m p * (S.bandSumRoot m p)⁻¹
  obtain ⟨hG', hGt'⟩ := hS.regular_quotient hc hB hEll hq
  have hG : S.VanishCloseBandSumRegular (-1) G := hG'
  have hGt : S.VanishCloseBandSumRegular (-1) (fun m ↦ vanishCloseBandSumTime (G m)) := hGt'
  have hG₀ (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K ∪ K') : G m (t, y, ξ) = 0 := by
    simp only [G, hP₀ m t y ξ hy, zero_mul]
  have hf := hG.symbol_cut hS.damping_pos hKK hG₀ hcut
  have hfl (m : ℕ) (t : ℝ) (y ξ : Space) (h : S.bandScale m t * J ξ < b₀) :
      S.bandSumCut χ ζ ρ G m (t, y, ξ) = 0 := by
    simp only [bandSumCut, G, hPl m t y ξ h, zero_mul, mul_zero, ite_self]
  have hbal := hS'.tendsto_state_balance hf (by norm_num) hb₀ hfl 0 1
  -- the time derivative gains a power of the scale
  have hft := hGt.symbol_cut hS.damping_pos hKK (fun m t y ξ hy ↦ vanishCloseBandSumTime_eq_zero (by
    filter_upwards [((continuous_fst.comp continuous_snd).continuousAt (x := ((t, y, ξ) : PT))).eventually
      (hKK.isClosed.isOpen_compl.mem_nhds hy)] with p hp
    exact hG₀ m p.1 p.2.1 p.2.2 hp)) hcut
  have hT := (tendsto_bandSumPairing_of_neg hKK hft (by norm_num) (hS.state_free 0).1
    (hS.state_free 0).2 (hS.state_free 1).1 (hS.state_free 1).2.1 (hS.state_free 1).2.2.1).1
  have hT' := hT.congr fun m ↦ (hG.pairing_time_cut hS.damping_pos hcut m 0 1).symm
  -- the rapid potential
  let E (m : ℕ) (p : PT) : ℝ := 2 * (S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
    (P m p * ((S.bandSumRoot m p)⁻¹ * (S.bandSumRoot m p)⁻¹)))
  obtain ⟨hE', hEb'⟩ := hS.rapid_quotient hc hB hEll hq hA₀.le hPA hb₀ hPl
  have hE : S.VanishCloseBandSumRegular 0 E := hE'
  have hEb (m : ℕ) (p : PT) : |E m p| ≤ K₀ * A / (min 1 κ * b₀ ^ 2) := hEb' m p
  have hEs := hE.symbol_cut hS.damping_pos hKK
    (fun m t y ξ hy ↦ by simp only [E, hP₀ m t y ξ hy, zero_mul, mul_zero]) hcut
  let A' := (K₀ + 1) * M ^ 2 / min 1 κ * (A / R ^ 2)
  have hA' : 0 < A' := by positivity
  have hEA (m : ℕ) (p : PT) : |S.bandSumCut χ ζ ρ E m p| ≤ A' := by
    have hle : K₀ * A / (min 1 κ * b₀ ^ 2) ≤ A' := by
      have h₁ : A' = (K₀ + 1) * A / (min 1 κ * b₀ ^ 2) := by
        simp only [A', b₀]
        field_simp
      rw [h₁]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only) hA₀.le)
        (by positivity)
    by_cases hm : S.k (S.σ m) < Real.exp (-1)
    · have h₁ := (hχ m).2.2.2.1 ⟨p.1, rfl⟩
      have h₂ := hζ₁ (ρ m • p.2.2)
      have h₃ : |χ m p.1 * ζ (ρ m • p.2.2)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
        exact (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2
      simp only [bandSumCut, hm, ite_true]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h₃).trans ((hEb m p).trans hle)
    · simp only [bandSumCut, hm, ite_false, abs_zero]
      exact hA'.le
  have hEp := eventually_norm_bandSumPairing_le hKK hEs le_rfl (by norm_num) (hS.state_free 0).1
    (hS.state_free 0).2 (hS.state_free 0).1 (hS.state_free 0).2.1 hA' hEA hB₀ (hBU 0) (hBU 0)
    (half_pos hε)
  -- collect the terms
  have hre {z : ℕ → ℂ} (h : Tendsto z atTop (𝓝 0)) : Tendsto (fun m ↦ (z m).re) atTop (𝓝 0) := by
    have h' := (Complex.continuous_re.tendsto (0 : ℂ)).comp h
    rwa [Complex.zero_re] at h'
  have hsum := (((hre hbal).sub (hre hT')).add (hre (htr () 0 0))).sub (hre (htr () 1 1))
  simp only [sub_zero, add_zero] at hsum
  filter_upwards [hEp, S.eventually_scale_lt, (Metric.tendsto_nhds.mp hsum) (ε / 2) (half_pos hε)]
    with m h₁ hm h₂
  have hroot (p : PT) : S.bandSumRoot m p ≠ 0 := (hS.root_pos m p).ne'
  have hcutP : S.bandSumCut χ ζ ρ P m = fun p ↦ χ m p.1 * ζ (ρ m • p.2.2) * P m p := by
    funext p
    simp only [bandSumCut, hm, ite_true]
  have e₁ : (fun p ↦ S.bandSumRoot m p * S.bandSumCut χ ζ ρ G m p) = S.bandSumCut χ ζ ρ P m := by
    funext p
    have := hroot p
    simp only [bandSumCut, hm, ite_true, G]
    field_simp
  have hH (p : PT) : S.bandScale m p.1 ≠ 0 := (S.bandScale_pos m p.1).ne'
  have e₂ : (fun p ↦ S.bandSumFrequency m p * S.bandSumCut χ ζ ρ G m p) =
      fun p ↦ S.bandSumCut χ ζ ρ P m p + S.bandSumCut χ ζ ρ E m p := by
    funext p
    have := hroot p
    have := hH p
    simp only [bandSumCut, hm, ite_true, G, E, bandSumFrequency]
    field_simp
  have hPs := (S.regular_probe hc hB hEll hq).symbol_cut hS.damping_pos hKK hP₀ hcut
  have hadd := vanishCloseBandSumPairing_symbol_add (hPs.smooth m) (hPs.compact m) (hEs.smooth m)
    (hEs.compact m) ((hS.state_free 0).1 m) ((hS.state_free 0).1 m) ((hS.state_free 0).2.1 m)
    ((hS.state_free 0).2.1 m)
  have hL₀ : S.bandSumLeading m (S.bandSumCut χ ζ ρ G m) 0 (S.bandSumState m 1) =
      Pair (S.bandSumCut χ ζ ρ P m) (S.bandSumState m 1) (S.bandSumState m 1) := by
    change Pair (fun p ↦ S.bandSumRoot m p * S.bandSumCut χ ζ ρ G m p) _ _ = _
    rw [e₁]
  have hL₁ : S.bandSumLeading m (S.bandSumCut χ ζ ρ G m) 1 (S.bandSumState m 0) =
      -(Pair (S.bandSumCut χ ζ ρ P m) (S.bandSumState m 0) (S.bandSumState m 0) +
        Pair (S.bandSumCut χ ζ ρ E m) (S.bandSumState m 0) (S.bandSumState m 0)) := by
    change -Pair (fun p ↦ S.bandSumFrequency m p * S.bandSumCut χ ζ ρ G m p) _ _ = _
    rw [e₂, hadd]
  rw [Real.dist_eq, sub_zero] at h₂
  simp only [hL₀, hL₁, hcutP, Complex.add_re, Complex.sub_re, Complex.conj_re,
    Complex.neg_re] at h₂
  have h₃ := (Complex.abs_re_le_norm _).trans h₁
  rw [abs_le] at h₃ ⊢
  rw [abs_lt] at h₂
  have hN : 2 * ((K₀ + 1) * M ^ 2 / min 1 κ) * B ^ 2 * (A / R ^ 2) = 2 * A' * B ^ 2 := by
    simp only [A']
    ring
  rw [hN]
  constructor
  · linarith only [h₂.1, h₂.2, h₃.1, h₃.2]
  · linarith only [h₂.1, h₂.2, h₃.1, h₃.2]

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
