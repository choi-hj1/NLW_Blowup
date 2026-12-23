module

public import NLW.Acoustic.VanishCloseBandSumProbe
public import NLW.Acoustic.VanishCloseBandSumTruncate
public import NLW.Acoustic.VanishCloseReadoutLimits
public import NLW.Acoustic.VanishCloseLowPreRadian

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseLowPreHarmonic
import all NLW.Acoustic.VanishCloseLowPrePolar
import all NLW.Acoustic.VanishCloseReadoutLimits
import all NLW.Scalar.LogBandFixedExtraction
import all NLW.Scalar.WeylEvaluatedPositivity
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylLpExtraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairings of the limit measures in terms of the state

Section 8.9, (8.34): the limit measures are tested by pairings in cycle frequencies with the
displacement and the velocity of the extraction, whereas the balances use the unscaled radian
covectors. The two agree exactly.

* `VanishCloseBandSumBounded.of_jets`: symbols of nonpositive order have bounded amplitudes.
* `GraphJoinFailureSequence.bandSumProbe_bounded`: the probes have bounded amplitudes.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.re_vanishClosePairing_eq`: the pairing
  of the extraction with a matrix symbol is the sum of four pairings of probes with polarizations
  of the state.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- A measurable symbol of nonpositive order over a compact set of positions has a bounded
amplitude. -/
theorem VanishCloseBandSumBounded.of_jets {K : Set Space} (hK : IsCompact K) {f : PT → ℝ}
    (hfm : Measurable f) (hfK : ∀ t y ξ, y ∉ K → f (t, y, ξ) = 0) {s C : ℝ} (hs : s ≤ 0)
    (hj : ∀ t, VanishCloseBandSumJets s C (fun w ↦ f (t, w))) : VanishCloseBandSumBounded f := by
  refine ⟨GraphJoinFailureSequence.measurable_band_synthesis (f := fun t y ξ ↦ (f (t, y, ξ) : ℂ))
    (Complex.measurable_ofReal.comp hfm), ?_⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ K := by
    by_contra h
    push Not at h
    exact noncompact_univ Space ((eq_univ_of_forall h) ▸ hK)
  obtain ⟨A, hA₀, hA⟩ := exists_graph_join_signed_real_amplitude_from_jets (I := ℝ) hK
    (fun t y ξ ↦ f (t, y, ξ)) (fun _ _ ↦ 0) (j := s) (hj 0).nonneg (fun t ↦ (hj t).smooth)
    (fun t y hy ↦ funext fun ξ ↦ hfK t y ξ hy) hy₀ (fun t r hr y ξ ↦ (hj t).bound r hr y ξ)
  refine ⟨A, fun t z ξ ↦ ?_⟩
  obtain ⟨W, h₀, -, -⟩ := hA t
  have he : highSignedShiftAmplitude (fun _ ↦ ((0 : ℝ) : ℂ))
      (fun y ξ ↦ (f (t, y, ξ) : ℂ) - ((0 : ℝ) : ℂ)) = Amp f t :=
    congrArg₂ highSignedShiftAmplitude (funext fun _ ↦ Complex.ofReal_zero)
      (funext fun y ↦ funext fun ξ ↦ by rw [Complex.ofReal_zero, sub_zero])
  have h := W.norm_le z ξ
  rw [h₀, he] at h
  exact h.trans (mul_le_of_le_one_right hA₀
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket ξ) hs))

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The extraction symbol is real, and it is the probe. -/
theorem ofReal_bandSumProbe (q : WeylTestAmbient → ℝ) (m : ℕ) (t : ℝ) (y ξ : Space) :
    (S.bandSumProbe q m (t, y, ξ) : ℂ) = compactWeylTestWithDirection Bcomp
      (fun y ↦ (graphSourceCutoff houter (lt_add_one outer) y : ℂ))
      (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2)
      (fun x ↦ (q x : ℂ)) (S.bandPhase m t).1 (S.bandScale m t) (S.bandSumLog m t)
        ((2 * Real.pi)⁻¹ • ξ) y := by
  rw [compactWeylTest_cycle_smul Bcomp _ _ _ _ _ _ Real.two_pi_pos]
  have h (z : ℂ) (r : ℝ) (hz : z = (r : ℂ)) : ((z.re : ℝ) : ℂ) = z := by
    rw [hz, Complex.ofReal_re]
  refine h _ ((1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • ξ)) ^ 2 *
    (graphSourceCutoff houter (lt_add_one outer) y * q ((S.bandPhase m t).1, y, ‖ξ‖⁻¹ • ξ,
      twoScaleCoordinates (S.bandScale m t * Real.sqrt (1 +
        ⟪ξ, lowPreRadianMetric Bcomp ((S.bandPhase m t).1, y) ξ⟫_ℝ)) (S.bandSumLog m t)))) ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

/-- The value of a probe. -/
theorem bandSumProbe_eq (q : WeylTestAmbient → ℝ) (m : ℕ) (t : ℝ) (y ξ : Space) :
    S.bandSumProbe q m (t, y, ξ) =
      (1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • ξ)) ^ 2 *
        (graphSourceCutoff houter (lt_add_one outer) y * q ((S.bandPhase m t).1, y, ‖ξ‖⁻¹ • ξ,
          twoScaleCoordinates (S.bandScale m t * Real.sqrt (1 +
            ⟪ξ, lowPreRadianMetric Bcomp ((S.bandPhase m t).1, y) ξ⟫_ℝ)) (S.bandSumLog m t))) := by
  refine Complex.ofReal_injective ?_
  rw [S.ofReal_bandSumProbe, compactWeylTest_cycle_smul Bcomp _ _ _ _ _ _ Real.two_pi_pos]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

theorem bandSumProbe_eq_zero (q : WeylTestAmbient → ℝ) (m : ℕ) (t : ℝ) (y ξ : Space)
    (hy : y ∉ Metric.closedBall (0 : Space) (outer + 1)) : S.bandSumProbe q m (t, y, ξ) = 0 := by
  have h : graphSourceCutoff houter (lt_add_one outer) y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (Metric.ball_subset_closedBall
      ((graph_source_cutoff_spec houter (lt_add_one outer)).2.2.1 h))
  rw [bandSumProbe_eq, h, zero_mul, mul_zero]

theorem measurable_bandSumLog (m : ℕ) : Measurable (S.bandSumLog m) := by
  have hH : Measurable (S.bandScale m) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  exact measurable_const.max (Real.measurable_log.comp (measurable_const.div hH))

theorem measurable_bandSumProbe (hB : ContDiff ℝ ∞ Bcomp) {q : WeylTestAmbient → ℝ}
    (hq : ContDiff ℝ ∞ q) (m : ℕ) : Measurable (S.bandSumProbe q m) := by
  have hH : Measurable (S.bandScale m) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hp : Continuous fun p : PT ↦ (S.bandPhase m p.1).1 :=
    (contDiff_fst.comp (S.contDiff_bandPhase m)).continuous.comp continuous_fst
  have hy : Continuous fun p : PT ↦ p.2.1 := continuous_fst.comp continuous_snd
  have hξ : Continuous fun p : PT ↦ p.2.2 := continuous_snd.comp continuous_snd
  have hd : Measurable fun p : PT ↦ ‖p.2.2‖⁻¹ • p.2.2 := hξ.norm.measurable.inv.smul hξ.measurable
  have hr : Continuous fun p : PT ↦ Real.sqrt (1 +
      ⟪p.2.2, lowPreRadianMetric Bcomp ((S.bandPhase m p.1).1, p.2.1) p.2.2⟫_ℝ) :=
    Real.continuous_sqrt.comp (continuous_const.add (hξ.inner
      (((contDiff_lowPreRadianMetric hB).continuous.comp (hp.prodMk hy)).clm_apply hξ)))
  have hk : Measurable fun p : PT ↦ S.bandScale m p.1 * Real.sqrt (1 +
      ⟪p.2.2, lowPreRadianMetric Bcomp ((S.bandPhase m p.1).1, p.2.1) p.2.2⟫_ℝ) :=
    (hH.comp measurable_fst).mul hr.measurable
  have hkN := hk.div ((S.measurable_bandSumLog m).comp measurable_fst)
  have hQ := hq.continuous.measurable.comp (hp.measurable.prodMk (hy.measurable.prodMk
    (hd.prodMk ((hk.div ((measurable_const (a := (1 : ℝ))).add hk)).prodMk
      (hkN.div ((measurable_const (a := (1 : ℝ))).add hkN))))))
  have hχ := (graph_source_cutoff_spec houter (lt_add_one outer)).1.continuous.comp hy
  have hρ := (graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two).1.continuous.comp
    (hξ.const_smul (2 * Real.pi)⁻¹)
  have h := ((measurable_const (a := (1 : ℝ))).sub hρ.measurable).pow_const 2 |>.mul
    (hχ.measurable.mul hQ)
  have he : S.bandSumProbe q m = _ := funext fun p ↦ S.bandSumProbe_eq q m p.1 p.2.1 p.2.2
  rw [he]
  exact h

variable {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)

include hc hB hEll

/-- The probes have bounded amplitudes. -/
theorem bandSumProbe_bounded {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) (m : ℕ) :
    VanishCloseBandSumBounded (S.bandSumProbe q m) := by
  obtain ⟨C, -, hj⟩ := S.exists_bandSumProbe_jets hc hB hEll hq
  exact .of_jets (isCompact_closedBall _ _) (S.measurable_bandSumProbe hB hq m)
    (S.bandSumProbe_eq_zero q m) le_rfl (hj m)

/-- The pairing of a field of the extraction with a probe is the pairing of its radian dilation with
the symbol of the probe. -/
private theorem evaluatedWeylPairing_eq_pair {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) (m : ℕ)
    {u v : FT → ℂ} (hum : Measurable u) (hu : MemLp u 2 MFT) (hvm : Measurable v)
    (hv : MemLp v 2 MFT)
    (huv : ∀ x, v x = Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) • u (x.1, (2 * Real.pi)⁻¹ • x.2)) :
    evaluatedWeylPairing (volume : Measure ℝ) Bcomp (graphSourceCutoff houter (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (fun t ↦ (S.bandPhase m t).1)
      (S.bandScale m) (S.bandSumLog m) u = (Pair (S.bandSumProbe q m) v v).re := by
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec houter (lt_add_one outer)
  obtain ⟨hρs, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let d := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
  have hc₃ : (0 : ℝ) < (2 * Real.pi) ^ (3 : ℕ) := pow_pos Real.two_pi_pos 3
  have hd : 0 < d := Real.sqrt_pos.2 (inv_pos.mpr hc₃)
  have hd₂ : d * d = ((2 * Real.pi) ^ (3 : ℕ))⁻¹ := Real.mul_self_sqrt (inv_pos.mpr hc₃).le
  have hH : Measurable (S.bandScale m) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hback (x : FT) : u x = ((d⁻¹ : ℝ) : ℂ) * v (x.1, (2 * Real.pi) • x.2) := by
    rw [huv, inv_smul_smul₀ Real.two_pi_pos.ne', Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]
    change _ = ((d⁻¹ * d : ℝ) : ℂ) * _
    rw [inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_mul]
  have hp : Measurable fun t ↦ (S.bandPhase m t).1 :=
    (contDiff_fst.comp (S.contDiff_bandPhase m)).continuous.measurable
  have hact := (lowPre_action (τ := (volume : Measure ℝ)) (r := outer + 1)
    (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) hc hEll hB hχs
    (hχK.trans Metric.ball_subset_closedBall) hq (continuous_const.sub hρs.continuous).measurable
    (fun x ↦ abs_le.mpr ⟨by linarith only [(hρb x).2], by linarith only [(hρb x).1]⟩)
    hp (fun t ↦ (graphJoinLargeRebasedPhase_flow rate L₁ L₂ (S.s (S.σ m)) t).1) hH
    (fun t ↦ (S.bandScale_pos m t).le) (N := S.bandSumLog m) (S.measurable_bandSumLog m)
    (fun t ↦ zero_lt_one.trans_le (S.one_le_bandSumLog m t)) hum hum hu hu).1
  let Sy (t : ℝ) (ξ y : Space) : ℂ := compactWeylTestWithDirection Bcomp
      (fun y ↦ (graphSourceCutoff houter (lt_add_one outer) y : ℂ))
      (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2)
      (fun x ↦ (q x : ℂ)) (S.bandPhase m t).1 (S.bandScale m t) (S.bandSumLog m t) ξ y
  have hsym : (fun t ↦ highSignedShiftAmplitude 0
      (fun y η ↦ (1 : ℂ) * Sy t ((2 * Real.pi)⁻¹ • η) y)) = Amp (S.bandSumProbe q m) := by
    funext t
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    rw [one_mul]
    exact (S.ofReal_bandSumProbe q m t y ξ).symm
  have hj := hact.integrable_mul (memLp_joint_conj hu)
  have key := integral_lowPre_cycle_eq_midpoint (S := Sy) (w := fun _ ↦ 1) (u := v) (v := v)
    (U := u) (V := u) (α := ((d⁻¹ : ℝ) : ℂ)) (β := ((d⁻¹ : ℝ) : ℂ)) hvm hum
    (.of_forall hback) (.of_forall hback) (hj.congr (.of_forall fun x ↦ (one_mul _).symm))
    (by
      rw [hsym]
      exact (S.bandSumProbe_bounded hc hB hEll hq m).integrable hvm hvm hv hv)
  rw [hsym] at key
  have hone : ((d⁻¹ : ℝ) : ℂ) * conj ((d⁻¹ : ℝ) : ℂ) * (((2 * Real.pi) ^ 3 : ℝ)⁻¹ : ℝ) = 1 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hd₂]
    have : d⁻¹ * d⁻¹ * (d * d) = 1 := by field_simp
    rw [this, Complex.ofReal_one]
  have key' : (∫ x : FT, timeWeylShiftIntegral volume (fun p : ℝ × Space × Space ↦
      𝓕 (Sy p.1 p.2.2) p.2.1) u x * conj (u x) ∂MFT) = Pair (S.bandSumProbe q m) v v := by
    have h₁ : (∫ x : FT, timeWeylShiftIntegral volume (fun p : ℝ × Space × Space ↦
        𝓕 (Sy p.1 p.2.2) p.2.1) u x * conj (u x) ∂MFT) = ∫ x : FT, (1 : ℂ) *
          (timeWeylShiftIntegral volume (fun p : ℝ × Space × Space ↦
            𝓕 (Sy p.1 p.2.2) p.2.1) u x * conj (u x)) ∂MFT := by simp only [one_mul]
    rw [h₁, key, hone, one_mul]
    rfl
  exact congrArg Complex.re key'

/-- (B.25) and (8.34): the pairing of the extraction with a matrix symbol whose four polarized
traces are real is the sum of the pairings of their probes with the four polarizations of the state.
-/
theorem VanishCloseBandSumCoefficients.re_vanishClosePairing_eq {K : Set Space} {D κ K₀ : ℝ}
    (hS : S.VanishCloseBandSumCoefficients K D κ K₀) {Q : WeylTestAmbient → Mat₂}
    {q : Fin 4 → WeylTestAmbient → ℝ} (hq : ∀ j, ContDiff ℝ ∞ (q j))
    (hQ : ∀ x j, Matrix.trace (Q x * weylPolarizationMatrix (Pi.single j 1)) = (q j x : ℂ)) (m : ℕ) :
    (S.vanishClosePairing Q m).re = ∑ j, (Pair (S.bandSumProbe (q j) m)
      (weylLpPolarization (S.bandSumState m 0) (S.bandSumState m 1) j)
      (weylLpPolarization (S.bandSumState m 0) (S.bandSumState m 1) j)).re := by
  let l := S.σ m
  let U := graphJoinMetricSignedPair (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
  let d := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
  have hc₃ : (0 : ℝ) < (2 * Real.pi) ^ (3 : ℕ) := pow_pos Real.two_pi_pos 3
  have hd : 0 < d := Real.sqrt_pos.2 (inv_pos.mpr hc₃)
  have hst := S.bandSumState_eq_radianState m
  have h₀ (x : FT) : S.bandSumState m 0 x = d • U.1 (x.1, (2 * Real.pi)⁻¹ • x.2) :=
    congrFun (congrFun hst 0) x
  have h₁ (x : FT) : S.bandSumState m 1 x = d • U.2 (x.1, (2 * Real.pi)⁻¹ • x.2) :=
    congrFun (congrFun hst 1) x
  have hs (i : Fin 2) := hS.state_free i
  have hmem {u v : FT → ℂ} (h : ∀ x, v x = d • u (x.1, (2 * Real.pi)⁻¹ • x.2)) (hvm : Measurable v)
      (hv : MemLp v 2 MFT) : Measurable u ∧ MemLp u 2 MFT := by
    have hu : u = vanishCloseLowTwoPi v := by
      funext x
      have he : adjointAngularFrequency x.2 = (2 * Real.pi) • x.2 := rfl
      rw [vanishCloseLowTwoPi, he, h, inv_smul_smul₀ Real.two_pi_pos.ne', inv_smul_smul₀ hd.ne']
    rw [hu]
    exact ⟨measurable_vanishCloseLowTwoPi hvm, (memLp_vanishCloseLowTwoPi hv).1⟩
  let w := weylLpPolarization (S.bandSumState m 0) (S.bandSumState m 1)
  have hw (j : Fin 4) : Measurable (w j) ∧ MemLp (w j) 2 MFT := by
    obtain ⟨m₀, l₀⟩ := hs 0
    obtain ⟨m₁, l₁⟩ := hs 1
    fin_cases j
    · exact ⟨m₀ m, l₀.1 m⟩
    · exact ⟨m₁ m, l₁.1 m⟩
    · exact ⟨(m₀ m).add (m₁ m), (l₀.1 m).add (l₁.1 m)⟩
    · exact ⟨(m₀ m).add ((m₁ m).const_smul _), (l₀.1 m).add ((l₁.1 m).const_smul _)⟩
  have hwu (j : Fin 4) (x : FT) : w j x =
      d • weylLpPolarization U.1 U.2 j (x.1, (2 * Real.pi)⁻¹ • x.2) := by
    fin_cases j
    · exact h₀ x
    · exact h₁ x
    · change S.bandSumState m 0 x + S.bandSumState m 1 x = d • (U.1 _ + U.2 _)
      rw [h₀, h₁, smul_add]
    · change S.bandSumState m 0 x + (-Complex.I) • S.bandSumState m 1 x =
        d • (U.1 _ + (-Complex.I) • U.2 _)
      rw [h₀, h₁, smul_add, smul_comm d (-Complex.I)]
  unfold vanishClosePairing polarizedCompactWeylPairing
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu := hmem (hwu j) (hw j).1 (hw j).2
  have hre : (fun x ↦ (Matrix.trace (Q x * weylPolarizationMatrix (Pi.single j 1))).re) = q j := by
    funext x
    rw [hQ, Complex.ofReal_re]
  have key := S.evaluatedWeylPairing_eq_pair hc hB hEll (hq j) m hu.1 hu.2 (hw j).1 (hw j).2 (hwu j)
  refine Eq.trans ?_ key
  simp only [hre]
  rfl

end GraphJoinFailureSequence
end NLW
