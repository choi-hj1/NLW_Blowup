module

public import NLW.Acoustic.VanishCloseBandSumSlab

import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseBandSumSlab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The integrated derivative of the pairing with the state

Section 8.9, (8.30): the derivative of the pairing is integrated over the entire time line of the
tests. This is the exact identity at a fixed scale, for one scalar symbol and two components of the
state.

* `vanishCloseBandSumTime`: the time derivative of a symbol at a fixed unscaled covector.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.state_identity`: the identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing

/-- The time derivative of a real symbol at a fixed covector. -/
@[expose] def vanishCloseBandSumTime (f : PT → ℝ) (p : PT) : ℝ := fderiv ℝ f p (1, 0, 0)

theorem contDiff_vanishCloseBandSumTime {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vanishCloseBandSumTime f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The time derivative vanishes near every point where the symbol does. -/
theorem vanishCloseBandSumTime_eq_zero {f : PT → ℝ} {p : PT} (h : f =ᶠ[𝓝 p] 0) :
    vanishCloseBandSumTime f p = 0 := by
  rw [vanishCloseBandSumTime, h.fderiv_eq]
  simp

theorem hasCompactSupport_vanishCloseBandSumTime {f : PT → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (vanishCloseBandSumTime f) :=
  HasCompactSupport.of_support_subset_isCompact hfc fun p hp ↦ by
    by_contra hn
    exact hp (vanishCloseBandSumTime_eq_zero (notMem_tsupport_iff_eventuallyEq.mp hn))

/-- The complex time derivative at a fixed covector is the real one. -/
theorem fixedCovectorTimeDerivative_ofReal {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (p : PT) :
    graphJoinFixedCovectorTimeDerivative (fun p ↦ (f p : ℂ)) p = (vanishCloseBandSumTime f p : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p ((hf.differentiable (by simp)) p).hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ f) p (1, 0, 0) = _
  rw [h.fderiv]
  rfl

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The principal part and the drift part of the rate are square integrable on time slabs. -/
theorem slab_rates (m : ℕ) (T : ℝ) (i : Fin 2) :
    VanishCloseBandSumSlab T (S.bandSumPrincipal m i) ∧
      VanishCloseBandSumSlab T (S.bandSumDrift m i) := by
  obtain ⟨hG, hE, hP⟩ := hS.slab_rows m T
  fin_cases i
  · exact ⟨((hG true).sub (hG false)).const_smul _, (hE true).add (hE false)⟩
  · exact ⟨((hG true).add (hG false)).neg.sub (hP.const_smul _),
      ((hE true).sub (hE false)).const_smul _⟩

/-- Section 8.9, (8.30): the integrated derivative of the pairing of a compact smooth real symbol
with two components of the state, for a member whose forcing is square integrable and whose state is
differentiable in time with derivative given by the rate. -/
theorem state_identity {m : ℕ} {b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)}
    (hd : ∀ i t x, DifferentiableAt ℝ (fun r ↦ S.bandSumState m i (r, x)) t)
    (hD : ∀ i t, ∀ᵐ x ∂(volume : Measure Space),
      HasDerivAt (fun r ↦ S.bandSumState m i (r, x)) (S.bandSumRate m b₁ i (t, x)) t)
    (hΛ : ∀ i, Measurable (S.bandSumForcing m b₁ i) ∧ MemLp (S.bandSumForcing m b₁ i) 2 MFT)
    {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (i j : Fin 2) :
    let U := S.bandSumState m
    Pair (vanishCloseBandSumTime f) (U i) (U j) +
      (Pair f (S.bandSumPrincipal m i) (U j) + Pair f (U i) (S.bandSumPrincipal m j)) +
      Complex.I * (Pair f (U i) (S.bandSumDrift m j) - Pair f (S.bandSumDrift m i) (U j)) +
      (Pair f (S.bandSumForcing m b₁ i) (U j) + Pair f (U i) (S.bandSumForcing m b₁ j)) = 0 := by
  intro U
  obtain ⟨T, hT, hfT⟩ := exists_vanishCloseBandSum_time hfc
  have hfT' (t : ℝ) (ht : t ≥ T + 1) (y ξ : Space) : f (t, y, ξ) = 0 :=
    hfT t ((by linarith only [ht] : T ≤ t).trans (le_abs_self t)) y ξ
  have hUm (i : Fin 2) : Measurable (U i) := (hS.state_free i).1 m
  have hU₂ (i : Fin 2) : MemLp (U i) 2 MFT := (hS.state_free i).2.1 m
  have hU (i : Fin 2) : VanishCloseBandSumSlab (T + 1) (U i) := .of_memLp (hUm i) (hU₂ i)
  have hP (i : Fin 2) := (hS.slab_rates m (T + 1) i).1
  have hE (i : Fin 2) := (hS.slab_rates m (T + 1) i).2
  have hL (i : Fin 2) : VanishCloseBandSumSlab (T + 1) (S.bandSumForcing m b₁ i) :=
    .of_memLp (hΛ i).1 (hΛ i).2
  have hR (i : Fin 2) : VanishCloseBandSumSlab (T + 1) (S.bandSumRate m b₁ i) :=
    ((hP i).sub ((hE i).const_smul _)).add (hL i)
  -- the operators of the test
  let fc (p : PT) : ℂ := (f p : ℂ)
  have hfC : ContDiff ℝ ∞ fc := Complex.ofRealCLM.contDiff.comp hf
  have hfcC : HasCompactSupport fc := hfc.comp_left Complex.ofReal_zero
  let KS := (fun p : PT ↦ p.2.1) '' tsupport fc
  have hKS : IsCompact KS := hfcC.image (continuous_fst.comp continuous_snd)
  have hslab (t : ℝ) (y ξ : Space) (ht : t ∉ Metric.closedBall (0 : ℝ) T) : fc (t, y, ξ) = 0 := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    change ((f (t, y, ξ) : ℝ) : ℂ) = 0
    rw [hfT t ht.le y ξ, Complex.ofReal_zero]
  let T' := T + 1 / 2
  have hball : Metric.closedBall (0 : ℝ) T ⊆ Ioo (-T') T' := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    exact abs_lt.mp (ht.trans_lt (by dsimp only [T']; linarith only))
  obtain ⟨Op₀, hO, hOs, hOq, hOqt, hzero, -⟩ :=
    exists_graph_join_compact_symbol_test_quantization hfC hKS
      (fun t y ξ hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(t, y, ξ), h, rfl⟩)
      Metric.isClosed_closedBall hslab (exists_bandTest_quantization_jet hfC hfcC)
  have hqt : (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      graphJoinFixedCovectorTimeDerivative fc (t, y, ξ))) = Amp (vanishCloseBandSumTime f) := by
    funext t
    exact congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦
      fixedCovectorTimeDerivative_ofReal hf (t, y, ξ))
  have hqt' (t : ℝ) := congrFun hqt t
  simp only [hqt'] at hOqt hzero
  let χ := fun t ↦ Real.smoothTransition (1 - t)
  have hsub {u : FT → ℂ} (hu : VanishCloseBandSumSlab (T + 1) u) :
      MemLp u 2 (((volume : Measure ℝ).restrict (Ioo (-T - 1) (T + 1))).prod volume) :=
    hu.2.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Iio_self le_rfl) le_rfl)
  have hTf := contDiff_vanishCloseBandSumTime hf
  have hTc := hasCompactSupport_vanishCloseBandSumTime hfc
  have key : Pair (vanishCloseBandSumTime f) (U i) (U j) + Pair f (S.bandSumRate m b₁ i) (U j) +
      Pair f (U i) (S.bandSumRate m b₁ j) = 0 :=
    integral_high_physical_midpoint_current_eq_zero (μ := νs) (a₀ := -T - 1) (a := -T') (b := T')
      (b₀ := T + 1) (B := 1) (χ := χ) (q := Amp f) (qt := Amp (vanishCloseBandSumTime f)) (A := Op₀)
      zero_le_one (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))
      (Real.smoothTransition.one_of_one_le (by norm_num))
      (fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (fun t ht ↦ Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht))
      (by dsimp only [T']; linarith only [hT]) (by dsimp only [T']; linarith only)
      (by dsimp only [T']; linarith only) hO (hOs.trans hball) hOq hOqt
      (fun t ht ↦ (hzero t fun h ↦ ht (hball h)).1) (fun t ht ↦ (hzero t fun h ↦ ht (hball h)).2)
      (hUm j) (hUm i) (hR j).1 (hR i).1 (hsub (hU j)) (hsub (hU i))
      (memLp_high_physical_weight (hsub (hR j))) (memLp_high_physical_weight (hsub (hR i)))
      (fun x t _ ↦ hd j t x) (fun x t _ ↦ hd i t x)
      (fun t _ ↦ (hD j t).mono fun _ h ↦ h.deriv) (fun t _ ↦ (hD i t).mono fun _ h ↦ h.deriv)
      (integrable_vanishCloseBandSum hTf hTc (hUm i) (hUm j) (hU₂ i) (hU₂ j))
      (integrable_vanishCloseBandSum_slab hf hfc hfT' (hR i) (hU j))
      (integrable_vanishCloseBandSum_slab hf hfc hfT' (hU i) (hR j))
  have hsplit (i : Fin 2) : S.bandSumRate m b₁ i =
      S.bandSumPrincipal m i + (-Complex.I) • S.bandSumDrift m i + S.bandSumForcing m b₁ i := by
    rw [neg_smul, ← sub_eq_add_neg]
    rfl
  have hE' (i : Fin 2) := (hE i).const_smul (-Complex.I)
  rw [hsplit, hsplit,
    vanishCloseBandSumPairing_add_left hf hfc hfT' ((hP i).add (hE' i)) (hL i) (hU j),
    vanishCloseBandSumPairing_add_left hf hfc hfT' (hP i) (hE' i) (hU j),
    vanishCloseBandSumPairing_add_right hf hfc hfT' (hU i) ((hP j).add (hE' j)) (hL j),
    vanishCloseBandSumPairing_add_right hf hfc hfT' (hU i) (hP j) (hE' j),
    vanishCloseBandSumPairing_smul_left, vanishCloseBandSumPairing_smul_right, map_neg,
    Complex.conj_I, neg_neg] at key
  linear_combination key

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
