module

public import NLW.Acoustic.VanishCloseBandSumFrozen
public import NLW.Acoustic.VanishCloseBandSumMeasure
public import NLW.Acoustic.VanishCloseSymbolsCompare

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumFrozen
import all NLW.Acoustic.VanishCloseHighFaceConverge
import all NLW.Acoustic.VanishCloseSymbolsCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The magnitudes in the metric of a member and in the comparison metric

Section 8.9, (8.34): the limit measures are extracted with the magnitude of the comparison metric.
At large covectors the magnitude of a late member is `2 π` times that magnitude times the ratio of
the two lengths of the direction, up to a factor close to one. The library slots are normalized
without the factor `2 π`.

* `GraphJoinFailureSequence.bandSumCompare`, `GraphJoinFailureSequence.bandSumPoint`: the comparison
  magnitude and the point of the carrier.
* `VanishCloseBandSumCoefficients.exists_ratio_close`: the uniform closeness.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

/-- The brackets with and without the length of the direction. -/
private theorem abs_bracket_ratio_sub_one {j n k K κ : ℝ} (hj : 0 < j) (hn : 0 < n)
    (hjn : j ^ 2 = 1 + n ^ 2) (hK : 0 < K) (hKn : K ^ 2 = 1 + n ^ 2 * k ^ 2) (hκ : 0 < κ) (hκk : κ ≤ k) :
    |j * k / K - 1| ≤ (1 + (κ ^ 2)⁻¹) / n ^ 2 := by
  have hk : 0 < k := hκ.trans_le hκk
  have hjk : 0 < j * k := mul_pos hj hk
  have hd : 0 < K * (j * k + K) := by positivity
  have he : j * k / K - 1 = (k ^ 2 - 1) / (K * (j * k + K)) := by
    rw [div_sub_one hK.ne', div_eq_div_iff hK.ne' hd.ne']
    have h : (j * k) ^ 2 - K ^ 2 = k ^ 2 - 1 := by
      rw [mul_pow, hjn, hKn]
      ring
    calc _ = K * ((j * k) ^ 2 - K ^ 2) := by ring
      _ = _ := by rw [h]; ring
  have hlow : n ^ 2 * k ^ 2 ≤ K * (j * k + K) := by
    have h : K * (j * k + K) = K * (j * k) + K ^ 2 := by ring
    rw [h, hKn]
    have : 0 < K * (j * k) := mul_pos hK hjk
    linarith only [this]
  have habs : |k ^ 2 - 1| ≤ k ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg k]
  have hκ₂ : (k ^ 2)⁻¹ ≤ (κ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hκ.le hκk 2)
  rw [he, abs_div, abs_of_pos hd]
  calc _ ≤ (k ^ 2 + 1) / (n ^ 2 * k ^ 2) := div_le_div₀ (by positivity) habs (by positivity) hlow
    _ = (1 + (k ^ 2)⁻¹) / n ^ 2 := by field_simp
    _ ≤ _ := by gcongr

private theorem abs_mul_sub_one {a b ε : ℝ} (ha : |a - 1| ≤ ε) (hb : |b - 1| ≤ ε) (hε : ε ≤ 1) :
    |a * b - 1| ≤ 3 * ε := by
  have h₀ : 0 ≤ ε := (abs_nonneg _).trans ha
  have hb' : |b| ≤ 2 := by
    have h := abs_add_le (b - 1) 1
    rw [sub_add_cancel, abs_one] at h
    linarith only [h, hb, hε]
  have he : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul ha hb' (abs_nonneg _) h₀
  linarith only [h, hb]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The magnitude of a covector in the comparison metric, in the normalization of the extraction. -/
@[expose] def bandSumCompare (m : ℕ) (p : PT) : ℝ :=
  S.bandScale m p.1 * √(1 + ⟪p.2.2, lowPreRadianMetric Bcomp ((S.bandPhase m p.1).1, p.2.1) p.2.2⟫_ℝ)

/-- The point of the carrier at which the probes of a member are evaluated. -/
@[expose] def bandSumPoint (m : ℕ) (p : PT) : WeylTestAmbient :=
  ((S.bandPhase m p.1).1, p.2.1, ‖p.2.2‖⁻¹ • p.2.2,
    twoScaleCoordinates (S.bandSumCompare m p) (S.bandSumLog m p.1))

/-- A probe is the value at the point of the carrier, times the cutoffs of the extraction. -/
theorem bandSumProbe_eq_point (q : WeylTestAmbient → ℝ) (m : ℕ) (p : PT) :
    S.bandSumProbe q m p =
      (1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • p.2.2)) ^ 2 *
        (graphSourceCutoff houter (lt_add_one outer) p.2.1 * q (S.bandSumPoint m p)) :=
  S.bandSumProbe_eq q m p.1 p.2.1 p.2.2

theorem bandSumCompare_nonneg (m : ℕ) (p : PT) : 0 ≤ S.bandSumCompare m p :=
  mul_nonneg (S.bandScale_pos m p.1).le (Real.sqrt_nonneg _)

/-- The points of nonzero covectors, with position in the ball of radius `outer + 1`, lie in the
unit carrier. -/
theorem bandSumPoint_mem (m : ℕ) {p : PT} (hy : p.2.1 ∈ closedBall (0 : Space) (outer + 1))
    (hξ : p.2.2 ≠ 0) : S.bandSumPoint m p ∈ highUnitCarrier (outer + 1) := by
  have h₁ := S.bandSumCompare_nonneg m p
  have h₂ : 0 ≤ S.bandSumCompare m p / S.bandSumLog m p.1 :=
    div_nonneg h₁ (zero_le_one.trans (S.one_le_bandSumLog m p.1))
  have hc {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith only)⟩
  exact ⟨graph_join_large_rebased_phase_mem rate L₁ L₂ _ p.1, hy,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hξ), hc h₁, hc h₂⟩

/-- Points of the unit carrier are points of the carrier. -/
theorem highUnitCarrier_subset : highUnitCarrier (outer + 1) ⊆
    weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1) := fun _ hx ↦
  ⟨hx.1, hx.2.1, sphere_subset_closedBall hx.2.2.1, hx.2.2.2⟩

variable {S}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {c : ℝ} (hc : 0 < c)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)

include hS hc hEll

/-- Section 8.9, (8.34): at large covectors the magnitude of a late member is `2 π` times the
comparison magnitude times the ratio of the lengths, up to a factor close to one. -/
theorem exists_ratio_close {L : GraphJoinPlateauLimitSymbols (outer + 1)}
    (hL : S.VanishCloseHighSymbols L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ᶠ m in atTop, ∀ p : PT, p.1 ∈ S.highTimes m →
      p.2.1 ∈ closedBall (0 : Space) (outer + 1) → ρ⁻¹ ≤ ‖p.2.2‖ →
        0 < S.bandSumCompare m p ∧ |S.bandSumMagnitude m p / (2 * Real.pi * (S.bandSumCompare m p *
          vanishCloseFactor L Bcomp (S.bandSumPoint m p))) - 1| ≤ ε := by
  let ε' := min 1 (ε / 3)
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  have h3 : 3 * ε' ≤ ε := by
    have := min_le_right 1 (ε / 3)
    linarith only [this]
  obtain ⟨M₁, hM₁, κ₁, hκ₁, hfr⟩ := exists_vanishCloseBandSumFrozen_mem L hL.frozen δ
  let c₂ := (2 * Real.pi)⁻¹ * √c
  have hc₂ : 0 < c₂ := mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.sqrt_pos.mpr hc)
  have hs₁ : 0 < √κ₁ := Real.sqrt_pos.mpr hκ₁
  obtain ⟨ρ, hρ, hclose⟩ := hS.exists_frozen_close hL (Ψ := HighChart.length)
    (fun x _ ↦ continuous_highChart_length.continuousAt) (mul_pos hε' hs₁)
  let q := 1 + (c₂ ^ 2)⁻¹
  have hq : 0 < q := by positivity
  let ρ' := min (min 1 ρ) (ε' / q)
  have hρ' : 0 < ρ' := lt_min (lt_min one_pos hρ) (div_pos hε' hq)
  refine ⟨ρ', hρ', ?_⟩
  filter_upwards [hclose] with m hm p ht hy hξ
  have hξρ : ρ⁻¹ ≤ ‖p.2.2‖ :=
    (inv_anti₀ hρ' ((min_le_left _ _).trans (min_le_right _ _))).trans hξ
  have hξ₁ : 1 ≤ ‖p.2.2‖ :=
    ((one_le_inv₀ hρ').mpr ((min_le_left _ _).trans (min_le_left _ _))).trans hξ
  have hn : 0 < ‖p.2.2‖ := one_pos.trans_le hξ₁
  have hξ₀ : p.2.2 ≠ 0 := norm_pos_iff.mp hn
  let d := ‖p.2.2‖⁻¹ • p.2.2
  have hd : ‖d‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hξ₀
  have hH := S.bandScale_pos m p.1
  have hJ := japaneseBracket_pos p.2.2
  have hw := S.bandSumPoint_mem m hy hξ₀
  let x : weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1) :=
    ⟨S.bandSumPoint m p, highUnitCarrier_subset hw⟩
  let θ := S.highPhase m p.1
  let l₀ := (vanishCloseBandSumFrozen L δ θ p.2.1 d).length
  let l := (S.bandSumRadialPoint (1 / 2) m p).length
  let A := ⟪L.b (L.p₀, (θ, p.2.1)) d, d⟫_ℝ
  let B := ⟪Bcomp ((S.bandPhase m p.1).1, p.2.1) d, d⟫_ℝ
  have hA : 0 < A := L.metric_pos _ (S.highPhase_mem m p.1) _ hy _ (mem_sphere_zero_iff_norm.mpr hd)
  have hB : 0 < B := by
    have h := hEll _ hw.1 p.2.1 d
    rw [hd, one_pow, mul_one, real_inner_comm] at h
    exact hc.trans_le h
  have hl₀ : l₀ = √A := by
    change √((0 : ℝ) ^ 2 + HighChart.quad (fun i j ↦ highEntry i j (L.b (0, (θ, p.2.1)))) d) = _
    rw [quad_highEntry, zero_pow two_ne_zero, zero_add, real_inner_comm, ← hL.frozen]
  have hl₀κ : √κ₁ ≤ l₀ := by
    have h := (hfr θ (S.highPhase_mem m p.1) p.2.1 hy d hd).2.1 d
    rw [hd, one_pow, mul_one] at h
    refine Real.sqrt_le_sqrt (h.trans ?_)
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hl₀' : 0 < l₀ := hs₁.trans_le hl₀κ
  have hF : vanishCloseFactor L Bcomp (S.bandSumPoint m p) = √(A / B) :=
    vanishCloseFactor_eq L Bcomp hc hEll x hd
  let kB := highCompareLength Bcomp (S.bandSumPoint m p)
  have hπ : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have hkB : kB = (2 * Real.pi)⁻¹ * √B := by
    simp only [kB]
    unfold highCompareLength
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hπ.le, real_inner_comm]
    rfl
  have hkBc : c₂ ≤ kB := highCompareLength_ge hc hEll hw
  have hkB₀ : 0 < kB := hc₂.trans_le hkBc
  let I := ⟪p.2.2, lowPreRadianMetric Bcomp ((S.bandPhase m p.1).1, p.2.1) p.2.2⟫_ℝ
  have hI : I = ‖p.2.2‖ ^ 2 * kB ^ 2 := by
    have hx : p.2.2 = ‖p.2.2‖ • d := (smul_inv_smul₀ hn.ne' _).symm
    have h₁ : I = (2 * Real.pi)⁻¹ ^ 2 * ⟪p.2.2, Bcomp ((S.bandPhase m p.1).1, p.2.1) p.2.2⟫_ℝ := by
      change ⟪p.2.2, ((2 * Real.pi)⁻¹ ^ 2) • Bcomp ((S.bandPhase m p.1).1, p.2.1) p.2.2⟫_ℝ = _
      rw [real_inner_smul_right]
    have h₂ : ⟪p.2.2, Bcomp ((S.bandPhase m p.1).1, p.2.1) p.2.2⟫_ℝ = ‖p.2.2‖ ^ 2 * B := by
      conv_lhs => rw [hx]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
      simp only [B]
      ring
    rw [h₁, h₂, hkB, mul_pow, Real.sq_sqrt hB.le]
    ring
  let Kb := √(1 + I)
  have hI₀ : 0 ≤ I := by rw [hI]; positivity
  have hKb : 0 < Kb := Real.sqrt_pos.mpr (by linarith only [hI₀])
  have hKsq : Kb ^ 2 = 1 + ‖p.2.2‖ ^ 2 * kB ^ 2 := by
    rw [Real.sq_sqrt (by linarith only [hI₀]), hI]
  have hJsq : J p.2.2 ^ 2 = 1 + ‖p.2.2‖ ^ 2 := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  have hcomp : S.bandSumCompare m p = S.bandScale m p.1 * Kb := rfl
  refine ⟨by rw [hcomp]; positivity, ?_⟩
  -- the two factors
  have e₁ : |J p.2.2 * kB / Kb - 1| ≤ ε' := by
    refine (abs_bracket_ratio_sub_one hJ hn hJsq hKb hKsq hc₂ hkBc).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h₁ : q / ε' ≤ ‖p.2.2‖ := by
      refine le_trans ?_ hξ
      rw [← inv_div]
      exact inv_anti₀ hρ' (min_le_right _ _)
    rw [div_le_iff₀ hε'] at h₁
    have h₂ : ‖p.2.2‖ ≤ ‖p.2.2‖ ^ 2 := le_self_pow₀ hξ₁ two_ne_zero
    have h₃ := mul_le_mul_of_nonneg_right h₂ hε'.le
    change q ≤ ε' * ‖p.2.2‖ ^ 2
    linarith only [h₁, h₃]
  have e₂ : |l / l₀ - 1| ≤ ε' := by
    have h : |l - l₀| < ε' * √κ₁ := hm p ht hy hξρ (1 / 2) ⟨one_half_pos.le, one_half_lt_one.le⟩ (by
      rw [sub_self, abs_zero]
      exact hρ)
    rw [div_sub_one hl₀'.ne', abs_div, abs_of_pos hl₀', div_le_iff₀ hl₀']
    exact h.le.trans (mul_le_mul_of_nonneg_left hl₀κ hε'.le)
  have he : S.bandSumMagnitude m p / (2 * Real.pi * (S.bandSumCompare m p *
      vanishCloseFactor L Bcomp (S.bandSumPoint m p))) = J p.2.2 * kB / Kb * (l / l₀) := by
    have hsB := Real.sqrt_pos.mpr hB
    have hsA := Real.sqrt_pos.mpr hA
    rw [bandSumMagnitude_eq_length (1 / 2), hcomp, hF, Real.sqrt_div hA.le, hkB]
    change S.bandScale m p.1 * J p.2.2 * l / _ = _
    rw [hl₀]
    have := Real.pi_pos.ne'
    field_simp
  rw [he]
  exact (abs_mul_sub_one e₁ e₂ (min_le_left _ _)).trans h3

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
