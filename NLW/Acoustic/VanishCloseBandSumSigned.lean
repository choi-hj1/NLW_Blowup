module

public import NLW.Acoustic.VanishCloseBandSumCurrent
public import NLW.Acoustic.VanishCloseBandSumLocal
public import NLW.Acoustic.VanishCloseBandSumForm
public import NLW.Acoustic.VanishCloseTransportWindow

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumLocal
import all NLW.Acoustic.VanishCloseBandSumSlab
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseTransportFixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed pairings and the brackets of a truncated test

Section 8.9: the difference of the pairings of the two signed modes with a real symbol is minus the
imaginary part of the pairing of the two components of the state, and their sum is half the sum of
the real parts of the two diagonal pairings. At the times of the member the brackets of a truncated
test are those of the test.

* `VanishCloseBandSumCoefficients.bandPair_eq`, `VanishCloseBandSumCoefficients.bandSumPair_eq`.
* `GraphJoinFailureSequence.cut_eventuallyEq`.
* `VanishCloseBandSumCoefficients.cut_brackets`: the terms of the finite-scale balance.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "νs" => highSignedShiftMeasure
local notation "Amp" => vanishCloseBandSumAmp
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

/-- The pairings of the state in terms of the pairings of the signed modes. -/
private theorem state_pairings (m : ℕ) {e : PT → ℝ} (he : ContDiff ℝ ∞ e) (hc : HasCompactSupport e) :
    let P := fun s s' ↦ Pair e (S.bandMode m s) (S.bandMode m s')
    Pair e (S.bandSumState m 0) (S.bandSumState m 0) =
        P true true + P true false + (P false true + P false false) ∧
      Pair e (S.bandSumState m 1) (S.bandSumState m 1) =
        P true true - P true false - (P false true - P false false) ∧
      Pair e (S.bandSumState m 0) (S.bandSumState m 1) =
        -Complex.I * (P true true - P true false + (P false true - P false false)) := by
  intro P
  let zp := S.bandMode m true
  let zn := S.bandMode m false
  have hp := hS.mode_free true
  have hn := hS.mode_free false
  have mp : Measurable zp := hp.1 m
  have mn : Measurable zn := hn.1 m
  have lp : MemLp zp 2 MFT := hp.2.1 m
  have ln : MemLp zn 2 MFT := hn.2.1 m
  have hi {u v : FT → ℂ} (hu : Measurable u) (hv : Measurable v) (hu' : MemLp u 2 MFT)
      (hv' : MemLp v 2 MFT) := integrable_vanishCloseBandSum he hc hu hv hu' hv'
  have add_l {u u' v : FT → ℂ} (hu : Measurable u) (hu' : Measurable u') (hv : Measurable v)
      (lu : MemLp u 2 MFT) (lu' : MemLp u' 2 MFT) (lv : MemLp v 2 MFT) (c : ℂ) :
      Pair e (u + c • u') v = Pair e u v + c * Pair e u' v := by
    have h : highPhysicalMidpointKernel id (Amp e) (u + c • u') v = fun p ↦
        highPhysicalMidpointKernel id (Amp e) u v p +
          c * highPhysicalMidpointKernel id (Amp e) u' v p := by
      funext p
      simp only [highPhysicalMidpointKernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    unfold vanishCloseBandSumPairing graphJoinMidpointPairing
    rw [h, integral_add (hi hu hv lu lv) ((hi hu' hv lu' lv).const_mul c), integral_const_mul]
  have add_r {u v v' : FT → ℂ} (hu : Measurable u) (hv : Measurable v) (hv' : Measurable v')
      (lu : MemLp u 2 MFT) (lv : MemLp v 2 MFT) (lv' : MemLp v' 2 MFT) (c : ℂ) :
      Pair e u (v + c • v') = Pair e u v + conj c * Pair e u v' := by
    have h : highPhysicalMidpointKernel id (Amp e) u (v + c • v') = fun p ↦
        highPhysicalMidpointKernel id (Amp e) u v p +
          conj c * highPhysicalMidpointKernel id (Amp e) u v' p := by
      funext p
      simp only [highPhysicalMidpointKernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      ring
    unfold vanishCloseBandSumPairing graphJoinMidpointPairing
    rw [h, integral_add (hi hu hv lu lv) ((hi hu hv' lu lv').const_mul (conj c)), integral_const_mul]
  have h₀ : S.bandSumState m 0 = zp + (1 : ℂ) • zn := by rw [one_smul]; rfl
  have h₁ : S.bandSumState m 1 = Complex.I • (zp + (-1 : ℂ) • zn) := by
    funext x
    change Complex.I * (zp x - zn x) = Complex.I * (zp x + (-1) * zn x)
    ring
  have mq (c : ℂ) : Measurable (zp + c • zn) := mp.add (mn.const_smul c)
  have lq (c : ℂ) : MemLp (zp + c • zn) 2 MFT := lp.add (ln.const_smul c)
  have expand (c d : ℂ) : Pair e (zp + c • zn) (zp + d • zn) =
      P true true + conj d * P true false + c * (P false true + conj d * P false false) := by
    rw [add_l mp mn (mq d) lp ln (lq d), add_r mp mp mn lp lp ln, add_r mn mp mn ln lp ln]
  refine ⟨?_, ?_, ?_⟩
  · rw [h₀, expand, map_one]
    ring
  · rw [h₁, vanishCloseBandSumPairing_smul_left, vanishCloseBandSumPairing_smul_right, expand,
      Complex.conj_I, map_neg, map_one]
    linear_combination (-(P true true - P true false - (P false true - P false false))) * Complex.I_sq
  · rw [h₁, h₀, vanishCloseBandSumPairing_smul_right, expand, Complex.conj_I, map_neg, map_one]
    ring

/-- The difference of the pairings of the signed modes. -/
theorem bandPair_eq (m : ℕ) {e : PT → ℝ} (he : ContDiff ℝ ∞ e) (hc : HasCompactSupport e) :
    S.bandPair m (Amp e) = -(Pair e (S.bandSumState m 0) (S.bandSumState m 1)).im := by
  obtain ⟨-, -, h⟩ := hS.state_pairings m he hc
  have hp := hS.mode_free true
  have hn := hS.mode_free false
  have hswap := conj_vanishCloseBandSumPairing he hc (hp.1 m) (hn.1 m) (hp.2.1 m) (hn.2.1 m)
  have hd : S.bandPair m (Amp e) = (Pair e (S.bandMode m true) (S.bandMode m true)).re -
      (Pair e (S.bandMode m false) (S.bandMode m false)).re := rfl
  dsimp only at h
  rw [h, hd, ← hswap]
  simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

/-- The sum of the pairings of the signed modes. -/
theorem bandSumPair_eq (m : ℕ) {e : PT → ℝ} (he : ContDiff ℝ ∞ e) (hc : HasCompactSupport e) :
    S.bandSumPair m (Amp e) = ((Pair e (S.bandSumState m 0) (S.bandSumState m 0)).re +
      (Pair e (S.bandSumState m 1) (S.bandSumState m 1)).re) / 2 := by
  obtain ⟨h₀, h₁, -⟩ := hS.state_pairings m he hc
  have hd : S.bandSumPair m (Amp e) = (Pair e (S.bandMode m true) (S.bandMode m true)).re +
      (Pair e (S.bandMode m false) (S.bandMode m false)).re := rfl
  rw [h₀, h₁, hd]
  simp only [Complex.add_re, Complex.sub_re]
  ring

end VanishCloseBandSumCoefficients

/-- The magnitudes in the support of a sequence of symbols are at most those of the band sums. -/
@[expose] def VanishCloseBandSumRegion
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g) (α : ℝ)
    (G : ℕ → PT → ℝ) : Prop :=
  ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, G m (t, x) ≠ 0 →
    S.bandSumMagnitude m (t, x) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1)

variable {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}

/-- At the times of a late member a truncated test agrees with the test nearby. -/
theorem cut_eventuallyEq (hδ : 0 < δ) (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) {α : ℝ}
    (hfull : S.VanishCloseBandSumFull α χ ζ ρ) {G : ℕ → PT → ℝ} (hG : S.VanishCloseBandSumRegion α G)
    {m : ℕ} (hm : S.k (S.σ m) < Real.exp (-1)) {t : ℝ} (ht : t ∈ S.bandTimeSupport m)
    (w : Space × Space) :
    S.bandScale m t < Real.exp (-1) ∧ S.bandSumCut χ ζ ρ G m =ᶠ[𝓝 (t, w)] G m := by
  classical
  have h₁ := (hχ.time m).2.2.2.2 t ht
  have hsupp {s : ℝ} (hs : χ m s = 1) : s ∈ tsupport (χ m) := subset_tsupport _ (by
    rw [mem_support, hs]
    exact one_ne_zero)
  have hsmall {s : ℝ} (hs : χ m s = 1) : S.bandScale m s < Real.exp (-1) :=
    S.bandScale_lt_of_pos hδ hm ((hχ.time m).2.2.1 (hsupp hs))
  refine ⟨hsmall h₁.eq_of_nhds, ?_⟩
  filter_upwards [(continuous_fst.continuousAt (x := ((t, w) : PT))).eventually h₁] with p hp
  have hp' : χ m p.1 = 1 := hp
  simp only [bandSumCut, hm, ite_true, hp', one_mul]
  by_cases h : G m p = 0
  · rw [h, mul_zero]
  · rw [hfull m p.1 (hsupp hp') (hsmall hp') p.2.1 p.2.2 (hG m p.1 (hsmall hp') p.2 h), one_mul]

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- Section 8.9: at the times of a late member the terms of the finite-scale balance for a truncated
test are the derivatives of the test along the slow flow and along the field of the root. The
bracket with the rapid symbol `𝒱 / (2 h² λ_b)` is the latter times `-𝒱 / (2 h² λ_b²)`. -/
theorem cut_brackets {f G : PT → ℝ} (hf : ContDiff ℝ ∞ f) {m : ℕ} {t : ℝ} {w : Space × Space}
    (he : f =ᶠ[𝓝 (t, w)] G) :
    graphJoinFixedCovectorTimeDerivative (fun p ↦ (f p : ℂ)) (t, w) +
        vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m))) f (t, w) +
          ((S.bandSumDamping m (t, w) * f (t, w) : ℝ) : ℂ) =
      ((fderiv ℝ G (t, w) (S.bandSumSlowField m (t, w)) +
        S.bandSumDamping m (t, w) * G (t, w) : ℝ) : ℂ) ∧
    vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m))) f (t, w) =
      ((fderiv ℝ G (t, w) (S.bandSumRootField m (t, w)) : ℝ) : ℂ) ∧
    vanishCloseTransportBracket (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
        (S.rapidPotential (S.σ m))) f (t, w) =
      ((-1 * (S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2) *
        ((S.bandSumRoot m (t, w))⁻¹ * (S.bandSumRoot m (t, w))⁻¹ *
          fderiv ℝ G (t, w) (S.bandSumRootField m (t, w)))) : ℝ) : ℂ) := by
  have hfd := hf.differentiable (by simp) (t, w)
  have hsl : DifferentiableAt ℝ (fun w ↦ f (t, w)) w :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w
  have hDG : fderiv ℝ f (t, w) = fderiv ℝ G (t, w) := he.fderiv_eq
  have hval : f (t, w) = G (t, w) := he.eq_of_nhds
  have hroots : (fun v ↦ vanishCloseRootSymbol (S.metric (S.σ m)) (t, v)) =
      highRootAt (S.metric (S.σ m)) t := funext fun v ↦ vanishCloseRootSymbol_eq (t, v)
  have hrd : DifferentiableAt ℝ (fun v ↦ vanishCloseRootSymbol (S.metric (S.σ m)) (t, v)) w :=
    ((hS.contDiff_root m).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w
  have hmd : DifferentiableAt ℝ (fun v ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) (t, v)) w := by
    have h := (highMomentumAt_gradients (b := S.metric (S.σ m)) (θ := S.highPhase m t) (h := 1)
      (R := 1) (ν := 0) (r := 1) (t := t) ((hS.drift_smooth m).differentiable (by simp)) w).1
    rwa [one_smul] at h
  have hbr {H : PT → ℝ} (hH : DifferentiableAt ℝ (fun v ↦ H (t, v)) w) :
      vanishCloseTransportBracket H f (t, w) =
        ((fderiv ℝ G (t, w) (0, vanishCloseHamiltonVector (fun v ↦ H (t, v)) w) : ℝ) : ℂ) := by
    have h := vanishCloseTransportBracket_eq (p := (t, w)) hH hsl
    rw [vanishCloseHighPoisson_eq_fderiv, fderiv_slice_apply hfd, hDG] at h
    exact h
  have hroot : vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m))) f (t, w) =
      ((fderiv ℝ G (t, w) (S.bandSumRootField m (t, w)) : ℝ) : ℂ) := by
    rw [hbr hrd, hroots]
    rfl
  refine ⟨?_, hroot, ?_⟩
  · have hv : S.bandSumSlowField m (t, w) = (1, 0, 0) + (0,
        vanishCloseHamiltonVector (highMomentumAt (S.drift (S.σ m)) t) w) := by
      rw [Prod.mk_add_mk, add_zero]
      exact Prod.ext rfl (zero_add _).symm
    rw [fixedCovectorTimeDerivative_ofReal hf, hbr hmd, hval, hv, map_add]
    unfold vanishCloseBandSumTime
    rw [hDG]
    simp only [Complex.ofReal_add]
    rfl
  · let q := S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)
    let Λ (v : Space × Space) := vanishCloseRootSymbol (S.metric (S.σ m)) (t, v)
    have hΛ : Λ w ≠ 0 := (hS.root_pos m (t, w)).ne'
    have hd : HasFDerivAt (fun v ↦ vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
        (S.rapidPotential (S.σ m)) (t, v)) ((q * -(Λ w ^ 2)⁻¹) • fderiv ℝ Λ w) w :=
      ((hasDerivAt_inv hΛ).const_mul q).comp_hasFDerivAt w hrd.hasFDerivAt
    have hham : vanishCloseHamiltonVector (fun v ↦ vanishCloseRapidSymbol (S.metric (S.σ m))
        (S.bandScale m) (S.rapidPotential (S.σ m)) (t, v)) w =
          (q * -(Λ w ^ 2)⁻¹) • vanishCloseHamiltonVector Λ w := by
      have h₁ (a : ℝ) (A : Space × Space →L[ℝ] ℝ) :
          vanishCloseFiberVector (a • A) = a • vanishCloseFiberVector A := by
        unfold vanishCloseFiberVector
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_smul a (A (0, _)) _
      have h₂ (a : ℝ) (A : Space × Space →L[ℝ] ℝ) :
          vanishCloseBaseVector (a • A) = a • vanishCloseBaseVector A := by
        unfold vanishCloseBaseVector
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_smul a (A (_, 0)) _
      unfold vanishCloseHamiltonVector
      rw [hd.fderiv, h₁, h₂]
      exact Prod.ext rfl (smul_neg _ _).symm
    rw [hbr hd.differentiableAt, hham]
    have hsm : ((0 : ℝ), (q * -(Λ w ^ 2)⁻¹) • vanishCloseHamiltonVector Λ w) =
        (q * -(Λ w ^ 2)⁻¹) • ((0 : ℝ), vanishCloseHamiltonVector Λ w) :=
      Prod.ext (mul_zero _).symm rfl
    have hΛr : vanishCloseHamiltonVector Λ w =
        vanishCloseHamiltonVector (highRootAt (S.metric (S.σ m)) t) w :=
      congrArg (fun H ↦ vanishCloseHamiltonVector H w) hroots
    rw [hsm, map_smul, hΛr, smul_eq_mul]
    congr 1
    change q * -(Λ w ^ 2)⁻¹ * fderiv ℝ G (t, w) (S.bandSumRootField m (t, w)) =
      -1 * (q * ((Λ w)⁻¹ * (Λ w)⁻¹ * fderiv ℝ G (t, w) (S.bandSumRootField m (t, w))))
    rw [pow_two, mul_inv]
    ring

end VanishCloseBandSumCoefficients

end GraphJoinFailureSequence
end NLW
