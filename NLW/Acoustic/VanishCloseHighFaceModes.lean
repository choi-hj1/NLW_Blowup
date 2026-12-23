module

public import NLW.Acoustic.GraphJoinCurrentReadout
public import NLW.Acoustic.VanishCloseHighFaceSlices
public import NLW.Acoustic.VanishCloseHighFaceWeyl

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.LogFaceActualBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The sign measures of the failure sequence as limits of midpoint pairings

(8.10) and Lemma 8.13: the pairings of the two signed modes of the failure sequence with the
compactified symbol of a smooth test converge to the integrals of the test against the two sign
measures.

* `GraphJoinFailureSequence.tendsto_bandMode_compactTest`: the limits, for a symbol which is the
  compactified test at the times of the member.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The compactified symbol of a test of the extraction in the radian covector. -/
@[expose] def highCompactTest (Q : WeylTestAmbient → ℝ) (m : ℕ) (p : PT) : ℝ :=
  graphSourceCutoff ho (lt_add_one outer) p.2.1 *
    ((1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • p.2.2)) ^ 2 *
      Q ((S.bandPhase m p.1).1, p.2.1, ‖p.2.2‖⁻¹ • p.2.2,
        twoScaleCoordinates (S.bandScale m p.1 * √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
          Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ))
          (max 1 (Real.log (1 / S.bandScale m p.1)))))

private theorem highCompactTest_eq (Q : WeylTestAmbient → ℝ) (m : ℕ) (t : ℝ) (y ξ : Space) :
    compactWeylTestWithDirection Bcomp
        (fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ))
        (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2)
        (fun x ↦ (Q x : ℂ)) (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ m)) t)
        (carrierScale (carrierScale (S.h (S.σ m)) δ (S.s (S.σ m))) δ t)
        (max 1 (Real.log (1 / carrierScale (carrierScale (S.h (S.σ m)) δ (S.s (S.σ m))) δ t)))
        ((2 * Real.pi)⁻¹ • ξ) y = ((S.highCompactTest Q m (t, y, ξ) : ℝ) : ℂ) := by
  have hc : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have hn : ‖(2 * Real.pi)⁻¹ • ξ‖⁻¹ • ((2 * Real.pi)⁻¹ • ξ) = ‖ξ‖⁻¹ • ξ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hc.ne', one_mul]
  unfold compactWeylTestWithDirection compactWeylTest highCompactTest
  rw [hn]
  push_cast
  rw [mul_left_comm]
  rfl

/-- (8.8): the pairings of the signed modes with a symbol which is the compactified test at the
times of the member converge to the integral of the test against the sign measure. The symbol is
assumed of order zero. The metric of the extraction is assumed smooth and elliptic, and the two
fields of each member and its signed mode measurable and square integrable. -/
theorem tendsto_bandMode_compactTest {κ : ℝ} (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hZ : ∀ m, let l := S.σ m
      let X := (graphJoinMetricSignedPair (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)).1
      let Y := (graphJoinSignedBracketPair (F (S.h l)) δ (S.k l) (S.v l)).2
      (Measurable X ∧ MemLp X 2 MFT) ∧ (Measurable Y ∧ MemLp Y 2 MFT))
    (plus : Bool)
    (hZ' : ∀ m, Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT)
    {Q : WeylTestAmbient → ℝ} (hQ : ContDiff ℝ ∞ Q) {K : Set Space} (hK : IsCompact K)
    {w : ℕ → PT → ℝ} (hw : VanishCloseHighSlices K w)
    (hwQ : ∀ᶠ m in atTop, ∀ t ∈ S.bandTimeSupport m, ∀ y ξ,
      w m (t, y, ξ) = S.highCompactTest Q m (t, y, ξ)) :
    Tendsto (fun m ↦ (graphJoinMidpointPairing νs (vanishCloseHighAmp (w m)) (S.bandMode m plus)
      (S.bandMode m plus)).re) atTop
      (𝓝 (∫ x : Carrier outer, Q x ∂(if plus then S.μPlus else S.μMinus))) := by
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  let p (m : ℕ) := graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ m))
  let H (m : ℕ) := carrierScale (carrierScale (S.h (S.σ m)) δ (S.s (S.σ m))) δ
  let N (m : ℕ) (a : ℝ) := max 1 (Real.log (1 / H m a))
  let X (m : ℕ) := (graphJoinMetricSignedPair (g (S.h (S.σ m)) (S.s (S.σ m))) (F (S.h (S.σ m))) δ
    (S.k (S.σ m)) (S.v (S.σ m))).1
  let Y (m : ℕ) := (graphJoinSignedBracketPair (F (S.h (S.σ m))) δ (S.k (S.σ m)) (S.v (S.σ m))).2
  let sg (m : ℕ) (x : FT) : ℂ := (if plus then highSignPlus else highSignMinus) (X m x) (Y m x)
  obtain ⟨hχ, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρ, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hρm : Measurable ρ := measurable_const.sub hρ.continuous.measurable
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    rw [show ρ x = 1 - graphSourceCutoff zero_lt_one one_lt_two x from rfl,
      abs_of_nonneg (sub_nonneg.mpr (hρb x).2)]
    exact sub_le_self 1 (hρb x).1
  have hHc (m : ℕ) : Continuous (H m) := by
    unfold H carrierScale
    fun_prop
  have hH₀ (m : ℕ) (t : ℝ) : 0 < H m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hpm (m : ℕ) : Measurable (p m) := by
    unfold p graphJoinLargeRebasedPhase
    fun_prop
  have hlim := tendsto_graph_join_signed_diagonal_evaluated hκ hell hB hχ
    (fun x hx ↦ ball_subset_closedBall (hχK hx)) hQ hρm hρb' hpm
    (fun m t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ _ t) (fun m ↦ (hHc m).measurable)
    (fun m t ↦ (hH₀ m t).le) (N := N)
    (fun m ↦ measurable_const.max ((measurable_const.div (hHc m).measurable).log))
    (fun m t ↦ zero_lt_one.trans_le (le_max_left _ _))
    (X := X) (Y := Y) (fun m ↦ (hZ m).1.1) (fun m ↦ (hZ m).2.1) (fun m ↦ (hZ m).1.2)
    (fun m ↦ (hZ m).2.2)
    (isCompact_weylPolynomialTestSet (outer + 1) (isCompact_closedBall (0 : Space) 1))
    S.μ S.μPlus S.μMinus S.plus_eq S.plus_add_minus (fun j ↦ S.tendsto_pairing j hQ)
  have hlim' : Tendsto (fun m ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp χ ρ Q (p m) (H m)
      (N m) (sg m)) atTop
      (𝓝 (∫ x : Carrier outer, Q x ∂(if plus then S.μPlus else S.μMinus))) := by
    cases plus
    · exact hlim.2
    · exact hlim.1
  refine hlim'.congr' ?_
  filter_upwards [hwQ] with m hm
  let c : ℝ := 2 * Real.pi
  let v : FT → ℂ := fun x ↦ Real.sqrt ((c ^ (3 : ℕ))⁻¹) • sg m (x.1, c⁻¹ • x.2)
  have hv : v = S.bandMode m plus := by
    funext x
    rw [S.bandMode_eq_radianState m plus x]
    simp only [v, sg, X, Y, graphJoinRadianState, graphJoinMetricSignedPair,
      graphJoinSignedBracketPair, c]
    cases plus
    · simp only [Bool.false_eq_true, ite_false, highSignMinus, smul_eq_mul, Complex.real_smul]
      ring
    · simp only [ite_true, highSignPlus, smul_eq_mul, Complex.real_smul]
      ring
  let q : ℝ → Space → Space → ℂ := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
    compactWeylTestWithDirection Bcomp (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (fun x ↦ (Q x : ℂ)) (p m t) (H m t) (N m t) (c⁻¹ • ξ) y)
  have hq (t : ℝ) (ht : t ∈ S.bandTimeSupport m) : q t = vanishCloseHighAmp (w m) t := by
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    rw [hm t ht y ξ]
    exact S.highCompactTest_eq Q m t y ξ
  have hker : highPhysicalMidpointKernel id q v v =
      highPhysicalMidpointKernel id (vanishCloseHighAmp (w m)) (S.bandMode m plus)
        (S.bandMode m plus) := by
    funext x
    rw [hv]
    by_cases ht : x.2.1 ∈ S.bandTimeSupport m
    · simp only [highPhysicalMidpointKernel, hq _ ht]
    · have hz : S.bandMode m plus x.2 = 0 :=
        S.bandMode_eq_zero_off_time m x.2.1 ht x.2.2 plus
      simp only [highPhysicalMidpointKernel, hz, map_zero, mul_zero]
  have hmode : Measurable v ∧ MemLp v 2 MFT := hv ▸ hZ' m
  have hi : Integrable (highPhysicalMidpointKernel id q v v) (Measure.prod νs MFT) := by
    rw [hker, ← hv]
    exact hw.integrable_kernel hK m hmode.1 hmode.1 hmode.2 hmode.2
  have h := evaluatedWeylPairing_eq_midpointPairing Bcomp χ ρ Q (p m) (H m) (N m) (sg m) hi
  rw [h]
  unfold graphJoinMidpointPairing
  rw [← hker]

end GraphJoinFailureSequence

end NLW
