module

public import NLW.Acoustic.VanishCloseBandSumSigned
public import NLW.Acoustic.VanishCloseHighFaceSupply

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumSigned
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale balance for a truncated test

(8.30) and (8.35): for a real test of small order which lives at scaled frequencies above a constant
and at logarithmic magnitudes, the pairing of the current of the state with the derivative of the
test along the slow flow, and the pairings of the two components with the derivative along the field
of the root, are balanced with the bracket with the rapid symbol, up to a residual which tends to
zero along the members. The current enters through minus the imaginary part, the other pairings
through real parts.

* `GraphJoinFailureSequence.bandSumSlowD`, `bandSumRootD`, `bandSumRapidD`: the three derivatives.
* `VanishCloseBandSumCoefficients.tendsto_cut_balance`: the residual tends to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The derivative of a test along the slow flow, with the damping. -/
@[expose] def bandSumSlowD (b : ℕ → PT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  fderiv ℝ (b m) p (S.bandSumSlowField m p) + S.bandSumDamping m p * b m p

/-- The derivative of a test along the field of the root. -/
@[expose] def bandSumRootD (b : ℕ → PT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  fderiv ℝ (b m) p (S.bandSumRootField m p)

/-- The bracket of a test with the rapid symbol, up to the sign. -/
@[expose] def bandSumRapidD (b : ℕ → PT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
    ((S.bandSumRoot m p)⁻¹ * (S.bandSumRoot m p)⁻¹ * S.bandSumRootD b m p)

variable {S}

/-- A truncated test is bounded by the test at positive times of small scale. -/
theorem abs_cut_le (hδ : 0 < δ) {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) {G : ℕ → PT → ℝ} {m : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ t, S.bandScale m t < Real.exp (-1) → 0 < t → ∀ x, |G m (t, x)| ≤ A) (p : PT) :
    |S.bandSumCut χ ζ ρ G m p| ≤ A := by
  classical
  by_cases hm : S.k (S.σ m) < Real.exp (-1)
  swap
  · simp only [bandSumCut, hm, ite_false, abs_zero]
    exact hA
  simp only [bandSumCut, hm, ite_true]
  by_cases ht : p.1 ∈ tsupport (χ m)
  swap
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, zero_mul, abs_zero]
    exact hA
  have ht₀ : 0 < p.1 := (hχ.time m).2.2.1 ht
  have h₁ := (hχ.time m).2.2.2.1 (mem_range_self p.1)
  have h₂ := hχ.bound (ρ m • p.2.2)
  have h₃ : χ m p.1 * ζ (ρ m • p.2.2) ≤ 1 :=
    (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans_eq (one_mul 1)
  rw [abs_mul, abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₃).trans
    (h p.1 (S.bandScale_lt_of_pos hδ hm ht₀) ht₀ p.2)

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) {b : ℕ → PT → ℝ} {s : ℝ}
  (hb : S.VanishCloseBandSumRegular s b) (hs : 0 ≤ s) (hs₁ : 28 * s < 1)
  (hbK : ∀ m t y ξ, y ∉ K → b m (t, y, ξ) = 0)
  (hbH : ∀ m t y ξ, S.bandScale m t * J ξ < 3 → b m (t, y, ξ) = 0) {A : ℝ}
  (hbA : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, |b m (t, x)| ≤ A) {α : ℝ}
  (hbα : S.VanishCloseBandSumRegion α b) {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
  (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) (hfull : S.VanishCloseBandSumFull α χ ζ ρ)

include hS hKo hb hs hs₁ hbK hbH hbA hbα hχ hfull

/-- (8.35): the finite-scale balance for a truncated test, in the components of the state: its
residual tends to zero along the members. The derivatives of the test along the slow flow and along
the field of the root are assumed admissible, zero for positions outside `K`, and at the same
magnitudes. -/
theorem tendsto_cut_balance {s₁ s₂ : ℝ} (h₁ : S.VanishCloseBandSumRegular s₁ (S.bandSumSlowD b))
    (h₂ : S.VanishCloseBandSumRegular s₂ (S.bandSumRootD b))
    (k₁ : ∀ m t y ξ, y ∉ K → S.bandSumSlowD b m (t, y, ξ) = 0)
    (k₂ : ∀ m t y ξ, y ∉ K → S.bandSumRootD b m (t, y, ξ) = 0)
    (r₁ : S.VanishCloseBandSumRegion α (S.bandSumSlowD b))
    (r₂ : S.VanishCloseBandSumRegion α (S.bandSumRootD b)) :
    Tendsto (fun m ↦
      -(Pair (S.bandSumCut χ ζ ρ (S.bandSumSlowD b) m) (S.bandSumState m 0) (S.bandSumState m 1)).im -
        ((Pair (S.bandSumCut χ ζ ρ (S.bandSumRootD b) m) (S.bandSumState m 0) (S.bandSumState m 0)).re +
          (Pair (S.bandSumCut χ ζ ρ (S.bandSumRootD b) m) (S.bandSumState m 1)
            (S.bandSumState m 1)).re) / 2 +
        (Pair (S.bandSumCut χ ζ ρ (S.bandSumRapidD b) m) (S.bandSumState m 0)
          (S.bandSumState m 0)).re) atTop (𝓝 0) := by
  classical
  have hδ := hS.damping_pos
  have hK := hS.isCompact
  obtain ⟨y₀, hy₀⟩ := hS.exists_exterior
  have hG := hS.highBackground hKo
  obtain ⟨Mb, hMb, hbj⟩ := hG.metric_jets
  obtain ⟨M₁, hM₁, hBj⟩ := hG.drift_jets
  obtain ⟨Dr, hrate⟩ := hG.rate
  obtain ⟨b₁, hb₁⟩ := hG.perturbation
  let f := S.bandSumCut χ ζ ρ b
  have hf : VanishCloseBandSumSymbol K s f := hb.symbol_cut hδ hK hbK hχ
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hfA (m : ℕ) (p : PT) : |f m p| ≤ max A 0 := abs_cut_le hδ hχ (le_max_right _ _)
    (fun t ht _ x ↦ (hbA m t ht x).trans (le_max_left _ _)) p
  have hfH (m : ℕ) (t : ℝ) (y ξ : Space) (h : S.bandScale m t * J ξ < 3) : f m (t, y, ξ) = 0 := by
    simp only [f, bandSumCut, hbH m t y ξ h, mul_zero, ite_self]
  have hwin := S.tendsto_windowBalance hK hy₀ hδ hS.shift_nonneg hS.energy hS.metric_smooth
    hG.metric_exterior hMb hS.elliptic_pos hbj hS.metric_elliptic hS.drift_smooth hG.drift_exterior
    hM₁ hBj hrate hG.rapid hG.slow b₁ hb₁ hf.smooth hf.compact hf.exterior hs hs₁ hC
    (fun m t r hr y ξ ↦ hj m t r hr y ξ) hfA hfH hS.metric_symm hG.joint_jets
  refine hwin.congr' ?_
  filter_upwards [S.eventually_scale_lt] with m hm
  have hfm := hf.smooth m
  have hcm := hf.compact m
  have hZ (plus : Bool) : Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT :=
    ⟨(hS.mode_free plus).1 m, (hS.mode_free plus).2.1 m⟩
  have hGC : ContDiff ℝ ∞ fun p ↦ (f m p : ℂ) := Complex.ofRealCLM.contDiff.comp hfm
  have hcC : HasCompactSupport fun p ↦ (f m p : ℂ) := hcm.comp_left Complex.ofReal_zero
  let f₁ : PT → ℂ := graphJoinFixedCovectorTimeDerivative fun p ↦ (f m p : ℂ)
  let f₂ : PT → ℂ := vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m))) (f m)
  let f₃ (p : PT) : ℂ := ((S.bandSumDamping m p * f m p : ℝ) : ℂ)
  have h₁s : ContDiff ℝ ∞ f₁ := (hGC.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h₁c : HasCompactSupport f₁ := by
    refine (hcC.fderiv (𝕜 := ℝ)).mono' fun p hp ↦ subset_tsupport _ fun h ↦ hp ?_
    change fderiv ℝ (fun p ↦ (f m p : ℂ)) p (1, 0, 0) = 0
    rw [h]
    rfl
  have hdr : ContDiff ℝ ∞ (vanishCloseDriftSymbol (S.drift (S.σ m))) := by
    unfold vanishCloseDriftSymbol
    refine ContDiff.sum fun i _ ↦ ?_
    have hpr (i : Fin 3) : ContDiff ℝ ∞ fun v : Space ↦ v i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).contDiff
    exact ((hpr i).comp ((hS.drift_smooth m).comp (contDiff_fst.prodMk contDiff_snd.fst))).mul
      ((hpr i).comp contDiff_snd.snd)
  have h₂s : ContDiff ℝ ∞ f₂ := contDiff_transportBracket hdr hfm
  have h₂c : HasCompactSupport f₂ := hasCompactSupport_transportBracket hfm hcm
  have hda : ContDiff ℝ ∞ (S.bandSumDamping m) :=
    (contDiff_materialRate_joint (hS.metric_smooth m) (hS.drift_smooth m)
      fun p ξ ↦ (mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans
        (hS.metric_elliptic m p ξ)).sub contDiff_const
  have h₃s : ContDiff ℝ ∞ f₃ := Complex.ofRealCLM.contDiff.comp (hda.mul hfm)
  have h₃c : HasCompactSupport f₃ := hcm.mul_left.comp_left Complex.ofReal_zero
  have hadd₁ := S.bandPair_symbol_add (m := m) hZ h₁s h₁c h₂s h₂c
  have h₁₂s : ContDiff ℝ ∞ (f₁ + f₂) := h₁s.add h₂s
  have h₁₂c : HasCompactSupport (f₁ + f₂) := h₁c.add h₂c
  have hadd₂ := S.bandPair_symbol_add (m := m) hZ h₁₂s h₁₂c h₃s h₃c
  -- the truncated derivatives at the times of the member
  have hcut {G : ℕ → PT → ℝ} (hG : S.VanishCloseBandSumRegion α G) {t : ℝ}
      (ht : t ∈ S.bandTimeSupport m) (w : Space × Space) :
      S.bandSumCut χ ζ ρ G m =ᶠ[𝓝 (t, w)] G m := (cut_eventuallyEq hδ hχ hfull hG hm ht w).2
  have r₃ : S.VanishCloseBandSumRegion α (S.bandSumRapidD b) := fun m t ht x hx ↦
    r₂ m t ht x fun h ↦ hx (by rw [bandSumRapidD, h, mul_zero, mul_zero])
  have hslow : S.bandPair m (symbolAmplitude (f₁ + f₂ + f₃)) =
      S.bandPair m (Amp (S.bandSumCut χ ζ ρ (S.bandSumSlowD b) m)) := by
    refine (S.bandPair_congr fun t ht ↦ ?_).1
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    rw [(hcut r₁ ht (y, ξ)).eq_of_nhds]
    exact (hS.cut_brackets hfm (hcut hbα ht (y, ξ))).1
  have hroot : S.bandSumPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m))) (f m) (t, y, ξ))) =
      S.bandSumPair m (Amp (S.bandSumCut χ ζ ρ (S.bandSumRootD b) m)) := by
    refine (S.bandPair_congr fun t ht ↦ ?_).2.1
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    rw [(hcut r₂ ht (y, ξ)).eq_of_nhds]
    exact (hS.cut_brackets hfm (hcut hbα ht (y, ξ))).2.1
  have hrap : graphJoinMidpointPairing highSignedShiftMeasure
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
          (S.rapidPotential (S.σ m))) (f m) (t, y, ξ))) (S.bandDisplacement m) (S.bandDisplacement m) =
      -Pair (S.bandSumCut χ ζ ρ (S.bandSumRapidD b) m) (S.bandSumState m 0) (S.bandSumState m 0) := by
    have h := vanishCloseBandSumPairing_symbol_const_mul (-1)
      (S.bandSumCut χ ζ ρ (S.bandSumRapidD b) m) (S.bandSumState m 0) (S.bandSumState m 0)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
    rw [← h]
    refine (S.bandPair_congr fun t ht ↦ ?_).2.2
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    change _ = ((-1 * S.bandSumCut χ ζ ρ (S.bandSumRapidD b) m (t, y, ξ) : ℝ) : ℂ)
    rw [(hcut r₃ ht (y, ξ)).eq_of_nhds]
    exact (hS.cut_brackets hfm (hcut hbα ht (y, ξ))).2.2
  have g₁ := h₁.symbol_cut hδ hK k₁ hχ
  have g₂ := h₂.symbol_cut hδ hK k₂ hχ
  rw [← hS.bandPair_eq m (g₁.smooth m) (g₁.compact m), ← hS.bandSumPair_eq m (g₂.smooth m)
    (g₂.compact m), ← hslow, hadd₂, hadd₁, ← hroot, hrap, Complex.neg_re]
  change S.bandPair m (symbolAmplitude f₁) + S.bandPair m (symbolAmplitude f₂) - _ - _ +
    S.bandPair m (symbolAmplitude f₃) = _
  have hreal (a b c d e : ℝ) : a + b - c - -d + e = a + b + e - c + d := by ring
  exact hreal _ _ _ _ _

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
