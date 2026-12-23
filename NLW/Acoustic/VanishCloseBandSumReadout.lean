module

public import NLW.Acoustic.VanishCloseBandSumCutoff
public import NLW.Acoustic.VanishCloseBandSumRatio
public import NLW.Acoustic.VanishCloseBandSumTransport

import all NLW.Acoustic.GraphJoinCurrentReadout
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The readout of the extraction as a balance of truncated probes

Section 8.9, proof of (8.14): the pairing of the extraction with the readout matrix of two smooth
functions `r`, `s` is the balance of the probes of `-r` and `s`, that is, half of the sum of the
diagonal pairings of the first one and the current with the second one, up to the truncation.

* `VanishCloseBandSumCoefficients.exists_readout_cutoffs`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Pair" => vanishCloseBandSumPairing
local notation "Amp" => vanishCloseBandSumAmp

/-- The pairing with the fourth polarization. -/
private theorem pair_polarization {f : PT → ℝ} (hf : VanishCloseBandSumBounded f) {u v : FT → ℂ}
    (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    Pair f (u + (-Complex.I) • v) (u + (-Complex.I) • v) =
      Pair f u u + Complex.I * Pair f u v - Complex.I * Pair f v u + Pair f v v := by
  have i₁ := hf.integrable hum hum hu hu
  have i₂ := hf.integrable hum hvm hu hv
  have i₃ := hf.integrable hvm hum hv hu
  have i₄ := hf.integrable hvm hvm hv hv
  have h : highPhysicalMidpointKernel id (Amp f) (u + (-Complex.I) • v) (u + (-Complex.I) • v) =
      fun p ↦ highPhysicalMidpointKernel id (Amp f) u u p +
        Complex.I * highPhysicalMidpointKernel id (Amp f) u v p -
          Complex.I * highPhysicalMidpointKernel id (Amp f) v u p +
            highPhysicalMidpointKernel id (Amp f) v v p := by
    funext p
    simp only [highPhysicalMidpointKernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      map_neg, Complex.conj_I]
    linear_combination (-(Amp f p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • id p.1) * v (p.2.1, p.2.2 - id p.1) *
      conj (v p.2))) * Complex.I_sq
  have i₅ : Integrable (fun p ↦ Complex.I * highPhysicalMidpointKernel id (Amp f) u v p)
      (highSignedShiftMeasure.prod MFT) := i₂.const_mul _
  have i₆ : Integrable (fun p ↦ Complex.I * highPhysicalMidpointKernel id (Amp f) v u p)
      (highSignedShiftMeasure.prod MFT) := i₃.const_mul _
  have i₇ : Integrable (fun p ↦ highPhysicalMidpointKernel id (Amp f) u u p +
      Complex.I * highPhysicalMidpointKernel id (Amp f) u v p) (highSignedShiftMeasure.prod MFT) :=
    i₁.add i₅
  have i₈ : Integrable (fun p ↦ highPhysicalMidpointKernel id (Amp f) u u p +
      Complex.I * highPhysicalMidpointKernel id (Amp f) u v p -
        Complex.I * highPhysicalMidpointKernel id (Amp f) v u p) (highSignedShiftMeasure.prod MFT) :=
    i₇.sub i₆
  unfold vanishCloseBandSumPairing graphJoinMidpointPairing
  rw [h, integral_add i₈ i₄, integral_sub i₇ i₆, integral_add i₁ i₅, integral_const_mul,
    integral_const_mul]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)

include hS hc hB hEll

/-- Section 8.9, proof of (8.14): there are cutoffs in time and frequency, one at the times of the
members and at the covectors of the band sums, for which the pairing of the extraction with the
readout matrix of `r` and `s` is the balance of the truncated probes of `-r` and `s`, up to a
quantity tending to zero. -/
theorem exists_readout_cutoffs (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (α : ℝ)
    {r s : WeylTestAmbient → ℝ} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s) :
    ∃ (χ : ℕ → ℝ → ℝ) (ζ : Space → ℝ) (ρ : ℕ → ℝ) (N : ℕ → ℝ),
      S.VanishCloseBandSumCutoffs χ ζ ρ ∧ S.VanishCloseBandSumFull α χ ζ ρ ∧
      (∀ m, tsupport (χ m) ⊆ S.highTimes m) ∧ (∀ m, 1 ≤ N m) ∧
      (∀ m, ∀ p : PT, p.1 ∈ tsupport (χ m) →
        S.bandSumMagnitude m p ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m p.1 + 1) →
          ‖p.2.2‖ < N m) ∧
      Tendsto (fun m ↦
        (S.vanishClosePairing (fun x ↦ graphJoinCurrentReadoutMatrix (r x) (s x)) m).re -
          S.bandSumBalance m (S.bandSumCut χ ζ ρ (S.bandSumProbe fun x ↦ -r x) m)
            (S.bandSumCut χ ζ ρ (S.bandSumProbe s) m)) atTop (𝓝 0) := by
  classical
  let u (x : WeylTestAmbient) : ℝ := (r x - s x) / 2
  let v (x : WeylTestAmbient) : ℝ := s x / 2
  have hu : ContDiff ℝ ∞ u := (hr.sub hs).div_const 2
  have hv : ContDiff ℝ ∞ v := hs.div_const 2
  have bu (m : ℕ) := S.bandSumProbe_bounded hc hB hEll hu m
  have bv (m : ℕ) := S.bandSumProbe_bounded hc hB hEll hv m
  obtain ⟨χ, ζ, ρ, N, hχ, h₂, h₃, h₄, h₅, h₆⟩ := hS.exists_band_cutoffs α
    (![S.bandSumProbe u, S.bandSumProbe v] : Fin 2 → ℕ → PT → ℝ) (fun k m ↦ by
      fin_cases k
      · exact bu m
      · exact bv m)
  refine ⟨χ, ζ, ρ, N, hχ, h₂, h₃, h₄, h₅, ?_⟩
  let PU := fun m i j ↦ Pair (S.bandSumProbe u m) (S.bandSumState m i) (S.bandSumState m j)
  let PV := fun m i j ↦ Pair (S.bandSumProbe v m) (S.bandSumState m i) (S.bandSumState m j)
  let TU := fun m i j ↦ Pair (S.bandSumCut χ ζ ρ (S.bandSumProbe u) m) (S.bandSumState m i)
    (S.bandSumState m j)
  let TV := fun m i j ↦ Pair (S.bandSumCut χ ζ ρ (S.bandSumProbe v) m) (S.bandSumState m i)
    (S.bandSumState m j)
  have eu (i j : Fin 2) : Tendsto (fun m ↦ TU m i j - PU m i j) atTop (𝓝 0) := h₆ 0 i j
  have ev (i j : Fin 2) : Tendsto (fun m ↦ TV m i j - PV m i j) atTop (𝓝 0) := h₆ 1 i j
  have hlim : Tendsto (fun m ↦ -((TU m 0 0 - PU m 0 0) + (TU m 1 1 - PU m 1 1) + ((TV m 0 0 - PV m 0 0) +
      Complex.I * (TV m 0 1 - PV m 0 1) - Complex.I * (TV m 1 0 - PV m 1 0) + (TV m 1 1 - PV m 1 1))).re)
        atTop (𝓝 0) := by
    have h := ((eu 0 0).add (eu 1 1)).add ((((ev 0 0).add ((ev 0 1).const_mul Complex.I)).sub
      ((ev 1 0).const_mul Complex.I)).add (ev 1 1))
    have h' := ((Complex.continuous_re.tendsto _).comp h).neg
    have hz : -((0 : ℂ) + 0 + (0 + Complex.I * 0 - Complex.I * 0 + 0)).re = 0 := by simp
    rw [hz] at h'
    exact h'
  refine hlim.congr fun m ↦ ?_
  have hU (i : Fin 2) := hS.state_free i
  -- the pairing of the extraction
  let q : Fin 4 → WeylTestAmbient → ℝ := ![u, u, fun _ ↦ 0, v]
  have hq (j : Fin 4) : ContDiff ℝ ∞ (q j) := by
    fin_cases j
    exacts [hu, hu, contDiff_const, hv]
  have htr (x : WeylTestAmbient) (j : Fin 4) : Matrix.trace (graphJoinCurrentReadoutMatrix (r x) (s x) *
      weylPolarizationMatrix (Pi.single j 1)) = (q j x : ℂ) := by
    rw [graphJoinCurrentReadoutMatrix_trace]
    fin_cases j <;> rfl
  have e₁ : (S.vanishClosePairing (fun x ↦ graphJoinCurrentReadoutMatrix (r x) (s x)) m).re =
      (PU m 0 0 + PU m 1 1 + (PV m 0 0 + Complex.I * PV m 0 1 - Complex.I * PV m 1 0 + PV m 1 1)).re := by
    rw [VanishCloseBandSumCoefficients.re_vanishClosePairing_eq S hc hB hEll hS hq htr m, Fin.sum_univ_four]
    have hzero : S.bandSumProbe (fun _ ↦ 0) m = fun p ↦ 0 * S.bandSumProbe u m p := by
      funext p
      rw [S.bandSumProbe_eq_point, zero_mul, mul_zero, mul_zero]
    have h₂ : S.bandSumProbe (q 2) m = fun p ↦ 0 * S.bandSumProbe u m p := hzero
    rw [h₂, vanishCloseBandSumPairing_symbol_const_mul 0, Complex.ofReal_zero, zero_mul, Complex.zero_re,
      add_zero]
    have hpol := pair_polarization (bv m) ((hU 0).1 m) ((hU 1).1 m) ((hU 0).2.1 m) ((hU 1).2.1 m)
    change (PU m 0 0).re + (PU m 1 1).re + (Pair (S.bandSumProbe v m)
      (S.bandSumState m 0 + (-Complex.I) • S.bandSumState m 1)
        (S.bandSumState m 0 + (-Complex.I) • S.bandSumState m 1)).re = _
    rw [hpol, ← Complex.add_re, ← Complex.add_re]
  -- the balance of the truncated probes
  have hsym {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :=
    (S.regular_probe hc hB hEll hq).symbol_cut hS.damping_pos hS.isCompact (fun m t y ξ hy ↦
      S.bandSumProbe_eq_zero q m t y ξ fun h ↦ hy (hKo h)) hχ
  have sU := hsym hu
  have sV := hsym hv
  have hlin (x y : ℝ) (f f' f'' : ℕ → PT → ℝ) (h : ∀ p, f m p = x * f' m p + y * f'' m p) (p : PT) :
      S.bandSumCut χ ζ ρ f m p = x * S.bandSumCut χ ζ ρ f' m p + y * S.bandSumCut χ ζ ρ f'' m p := by
    simp only [bandSumCut, h]
    split_ifs <;> ring
  have c₁ : S.bandSumCut χ ζ ρ (S.bandSumProbe fun x ↦ -r x) m = fun p ↦
      -2 * (S.bandSumCut χ ζ ρ (S.bandSumProbe u) m p + S.bandSumCut χ ζ ρ (S.bandSumProbe v) m p) := by
    funext p
    rw [hlin (-2) (-2) _ (S.bandSumProbe u) (S.bandSumProbe v) fun p ↦ by
      rw [S.bandSumProbe_eq_point, S.bandSumProbe_eq_point u, S.bandSumProbe_eq_point v]
      simp only [u, v]
      ring]
    ring
  have c₂ : S.bandSumCut χ ζ ρ (S.bandSumProbe s) m = fun p ↦
      2 * S.bandSumCut χ ζ ρ (S.bandSumProbe v) m p := by
    funext p
    rw [hlin 2 0 _ (S.bandSumProbe v) (S.bandSumProbe v) fun p ↦ by
      rw [S.bandSumProbe_eq_point, S.bandSumProbe_eq_point v]
      simp only [v]
      ring]
    ring
  have hpair (i : Fin 2) : Pair (S.bandSumCut χ ζ ρ (S.bandSumProbe fun x ↦ -r x) m) (S.bandSumState m i)
      (S.bandSumState m i) = ((-2 : ℝ) : ℂ) * (TU m i i + TV m i i) := by
    rw [c₁, vanishCloseBandSumPairing_symbol_const_mul, vanishCloseBandSumPairing_symbol_add
      (sU.smooth m) (sU.compact m) (sV.smooth m) (sV.compact m) ((hU i).1 m) ((hU i).1 m) ((hU i).2.1 m)
        ((hU i).2.1 m)]
  have hcross : Pair (S.bandSumCut χ ζ ρ (S.bandSumProbe s) m) (S.bandSumState m 0)
      (S.bandSumState m 1) = ((2 : ℝ) : ℂ) * TV m 0 1 := by
    rw [c₂, vanishCloseBandSumPairing_symbol_const_mul]
  have hherm : TV m 1 0 = conj (TV m 0 1) := (conj_vanishCloseBandSumPairing (sV.smooth m)
    (sV.compact m) ((hU 0).1 m) ((hU 1).1 m) ((hU 0).2.1 m) ((hU 1).2.1 m)).symm
  unfold bandSumBalance
  rw [e₁, hpair 0, hpair 1, hcross, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    hherm]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
