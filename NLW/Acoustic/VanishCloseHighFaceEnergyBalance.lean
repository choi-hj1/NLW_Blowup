module

public import NLW.Acoustic.VanishCloseHighFaceEnergyPartition
public import NLW.Acoustic.VanishCloseHighFaceEnergyPotential
public import NLW.Acoustic.VanishCloseHighFaceEnergyTests

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseHighFaceActual
import all NLW.Acoustic.VanishCloseHighFaceEnergyTests
import all NLW.Acoustic.VanishCloseHighFaceWindow
import all NLW.Acoustic.VanishCloseTransportFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy identity in the limit of the members

Section 8.8, Lemma 8.13: the sum of the identities for the two signs, for tests supported in `k̂ >
10`. The slow symbol pairs with the sum of the squares of the signed modes, and the bracket with the
root with their difference.

* `GraphJoinFailureSequence.tendsto_highEnergy`: the difference of the finite-scale pairings with
  the two symbols of the signed equation tends to zero along the members. -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ : ℝ}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {Db K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K Db κ K₀)

include hS

/-- For a smooth compactly supported symbol, the real parts of the two diagonal pairings of the
state add up to twice the pairing of the signed modes. -/
theorem state_pair_add {m : ℕ} {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (Pair f (S.bandSumState m 0) (S.bandSumState m 0)).re +
      (Pair f (S.bandSumState m 1) (S.bandSumState m 1)).re =
        2 * S.bandSumPair m (vanishCloseBandSumAmp f) := by
  obtain ⟨T, -, hT⟩ := exists_vanishCloseBandSum_time hfc
  have h₁ (t : ℝ) (ht : t ≥ T) (y ξ : Space) : f (t, y, ξ) = 0 := hT t (le_trans ht (le_abs_self t)) y ξ
  have hZ (plus : Bool) : VanishCloseBandSumSlab T (S.bandMode m plus) :=
    .of_memLp ((hS.mode_free plus).1 m) ((hS.mode_free plus).2.1 m)
  have hZ' := (hZ false).const_smul (-1)
  let u := S.bandMode m true
  let v := S.bandMode m false
  have e₀ : Pair f (S.bandSumState m 0) (S.bandSumState m 0) =
      (Pair f u u + Pair f u v) + (Pair f v u + Pair f v v) := by
    change Pair f (u + v) (u + v) = _
    rw [vanishCloseBandSumPairing_add_left hf hfc h₁ (hZ true) (hZ false) ((hZ true).add (hZ false)),
      vanishCloseBandSumPairing_add_right hf hfc h₁ (hZ true) (hZ true) (hZ false),
      vanishCloseBandSumPairing_add_right hf hfc h₁ (hZ false) (hZ true) (hZ false)]
  have e₁ : Pair f (S.bandSumState m 1) (S.bandSumState m 1) =
      (Pair f u u - Pair f u v) - (Pair f v u - Pair f v v) := by
    change Pair f (Complex.I • (u - v)) (Complex.I • (u - v)) = _
    rw [sub_eq_add_neg, ← neg_one_smul ℂ v, vanishCloseBandSumPairing_smul_left,
      vanishCloseBandSumPairing_smul_right,
      vanishCloseBandSumPairing_add_left hf hfc h₁ (hZ true) hZ' ((hZ true).add hZ'),
      vanishCloseBandSumPairing_add_right hf hfc h₁ (hZ true) (hZ true) hZ',
      vanishCloseBandSumPairing_add_right hf hfc h₁ hZ' (hZ true) hZ']
    simp only [vanishCloseBandSumPairing_smul_left, vanishCloseBandSumPairing_smul_right, map_neg,
      map_one, Complex.conj_I]
    linear_combination -((Pair f u u - Pair f u v) - (Pair f v u - Pair f v v)) * Complex.I_mul_I
  rw [e₀, e₁]
  change _ = 2 * ((Pair f u u).re + (Pair f v v).re)
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- The sum of the pairings of the modes is additive in smooth compactly supported symbols. -/
theorem sumPair_add {m : ℕ} {f₁ f₂ : PT → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (c₁ : HasCompactSupport f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (c₂ : HasCompactSupport f₂) :
    S.bandSumPair m (vanishCloseBandSumAmp fun p ↦ f₁ p + f₂ p) =
      S.bandSumPair m (vanishCloseBandSumAmp f₁) + S.bandSumPair m (vanishCloseBandSumAmp f₂) := by
  have h (plus : Bool) := congrArg Complex.re (vanishCloseBandSumPairing_symbol_add h₁ c₁ h₂ c₂
    ((hS.mode_free plus).1 m) ((hS.mode_free plus).1 m) ((hS.mode_free plus).2.1 m)
    ((hS.mode_free plus).2.1 m))
  change (Pair _ _ _).re + (Pair _ _ _).re = ((Pair _ _ _).re + (Pair _ _ _).re) +
    ((Pair _ _ _).re + (Pair _ _ _).re)
  rw [h true, h false, Complex.add_re, Complex.add_re]
  ring

end VanishCloseBandSumCoefficients

/-- The slow symbols with the cutoff in time have compact support. -/
private theorem cutSlow_compact {c r₀ : ℝ} {f : RayR → ℝ} (hf : VanishCloseHighTest ho r₀ f)
    {χ : ℕ → ℝ → ℝ} {T : ℕ → ℝ} (hT : S.VanishCloseHighCutoffs (highSmall δ c r₀ M) χ T) (d : ℝ) (m : ℕ) :
    HasCompactSupport fun p ↦ χ m p.1 * S.highSlowSym c f (fun m ↦ 2 * T m) d m p := by
  have hT₀ : 0 < 2 * T m := by linarith only [hT.one_le m]
  let Kb := closedBall (0 : Space) (outer + 1) ×ˢ closedBall (0 : Space) (2 * (2 * T m))
  refine HasCompactSupport.intro ((hT.compact m).isCompact.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _) : IsCompact Kb)) fun p hp ↦ ?_
  by_cases ht : p.1 ∈ tsupport (χ m)
  swap
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have hw : p.2 ∉ Kb := fun h ↦ hp ⟨ht, h⟩
  have hcl : IsClosed Kb := isClosed_closedBall.prod isClosed_closedBall
  have hz : ∀ᶠ p' : PT in 𝓝 p, S.highTestAt c f (fun m ↦ 2 * T m) m p'.1 p'.2 = 0 := by
    filter_upwards [continuous_snd.continuousAt.eventually (hcl.isOpen_compl.mem_nhds hw)] with p' hp'
    exact testAt_eq_zero hf hT₀ (fun m ↦ 2 * T m) rfl hp' p'.1
  obtain ⟨h₁, h₂, h₃⟩ := (germ_zero hz).self_of_nhds
  have he : S.highSlowSym c f (fun m ↦ 2 * T m) d m p = 0 := by
    simp only [highSlowSym, h₁, h₂, h₃, mul_zero, add_zero]
  rw [he, mul_zero]

/-- Section 8.8, Lemma 8.13: in the sum of the identities for the two signs, the residual of the
finite-scale pairings tends to zero along the members, for tests supported in `k̂ ≥ 10`, where `k̂`
is `c` times `h λ_b / |log h|` in radian covectors and `c` is the height of a strip on which the
potential is analytic. The hypotheses concern the coefficients of the members and the potential as a
function of the rapid angle; the time cutoffs are zero at the members with a small logarithm. -/
theorem tendsto_highEnergy {K : Set Space} {Db K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K Db κ K₀)
    (hK : closedBall (0 : Space) (outer + 1) ⊆ K) (hL : S.VanishCloseHighCoefficients L M κ) {c r₀ : ℝ}
    (hr₀ : 10 / 11 ≤ r₀) {f : RayR → ℝ} (hf : VanishCloseHighTest ho r₀ f) {χ : ℕ → ℝ → ℝ} {T : ℕ → ℝ}
    (hT : S.VanishCloseHighCutoffs (highSmall δ c r₀ M) χ T) {V : ℝ → ℝ} {k₀ : ℝ}
    {e D : Fin 3 → ℝ → ℝ → ℝ} (hE : VanishCloseHighForm V c k₀ e D) (hV : ContDiff ℝ ∞ V) (θ₀ : ℕ → ℝ)
    (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t))
    (hlog : ∀ m, Real.log (1 / S.k (S.σ m)) < 3 * c * √(1 + 3 * M) / r₀ → χ m = 0)
    (hlog' : ∀ m, Real.log (1 / S.k (S.σ m)) < c * (k₀ + 1) / 10 → χ m = 0) :
    Tendsto (fun m ↦
      S.bandSumPair m (vanishCloseHighAmp fun p ↦
        χ m p.1 * S.highSlowSym c f (fun m ↦ 2 * T m) S.cStar m p) -
      S.bandPair m (vanishCloseHighAmp fun p ↦
        χ m p.1 * S.highRootSym c f (fun m ↦ 2 * T m) m p)) atTop (𝓝 0) := by
  have hδ := hS.damping_pos
  have hκ := hS.elliptic_pos
  have hc := hE.strip_pos
  have hr₁ : 0 < r₀ := lt_of_lt_of_le (by norm_num) hr₀
  have hq := highCut_gain hL hδ hκ hc hr₀ hf hT hK hlog hlog'
  have hqr := hq.mul_rate hS
  obtain ⟨b, hb₀, hb, hqb⟩ := hq.exists_low hS hE.one_le
  obtain ⟨A, hA, hj⟩ := hq.symbol.jets
  have hfA (m : ℕ) (p : PT) : |S.highCutTest c f χ T m p| ≤ A := by
    have h : VanishCloseBandSumJets 0 A fun w ↦ S.highCutTest c f χ T m (p.1, w) :=
      ⟨(hq.symbol.smooth m).comp (contDiff_const.prodMk contDiff_id), hA,
        fun r hr y ξ ↦ hj m p.1 r hr y ξ⟩
    have h' := h.abs_le p.2.1 p.2.2
    rwa [Real.rpow_zero, mul_one] at h'
  have h₁ := hS.tendsto_test_energy hK hq.symbol hfA hq.low hb₀ hb hqb
  have h₂ := hq.tendsto_potential hS hE θ₀ hV hθ
  have h₃ := hq.tendsto_partition hS hE.one_le
  have h₄ := hqr.tendsto_partition hS hE.one_le
  have hlim := ((h₁.add (h₂.const_mul 2)).add (h₄.const_mul (1 / 2))).add (h₃.const_mul S.cStar)
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hT.one] with m hone
  let q := S.highCutTest c f χ T m
  have hqs : ContDiff ℝ ∞ q := hq.symbol.smooth m
  have hqc : HasCompactSupport q := hq.symbol.compact m
  let sl (p : PT) : ℝ := χ m p.1 * S.highSlowSym c f (fun m ↦ 2 * T m) S.cStar m p
  have hsls : ContDiff ℝ ∞ sl := (exists_highSlow_slices hL hδ hκ hc hr₁ hf.smooth hf.radius hf.ball
    (fun m ↦ by linarith only [hT.one_le m]) hT.smooth hT.positive hT.bounded hT.small S.cStar).2 m
  have hslc : HasCompactSupport sl := cutSlow_compact hf hT S.cStar m
  let dt := vanishCloseBandSumTime q
  have hdts : ContDiff ℝ ∞ dt := contDiff_vanishCloseBandSumTime hqs
  have hdtc : HasCompactSupport dt := hasCompactSupport_vanishCloseBandSumTime hqc
  let rq (p : PT) : ℝ := S.highMaterialRate m p * q p
  have hrqs : ContDiff ℝ ∞ rq := hqr.symbol.smooth m
  have hrqc : HasCompactSupport rq := hqr.symbol.compact m
  let sh (p : PT) : ℝ := -(2 * S.cStar) * q p
  have hshs : ContDiff ℝ ∞ sh := contDiff_const.mul hqs
  have hshc : HasCompactSupport sh := hqc.mul_left
  let br (p : PT) : ℝ := sl p - (dt p + (rq p + sh p))
  have hbrs : ContDiff ℝ ∞ br := hsls.sub (hdts.add (hrqs.add hshs))
  have hbrc : HasCompactSupport br := hslc.sub (hdtc.add (hrqc.add hshc))
  have hterm {t : ℝ} (ht : t ∈ S.bandTimeSupport m) (w : Space × Space) :=
    terms_eq (S := S) (c := c) (f := f) (χ := χ) (T := T) hL hκ hqs (hone t ht) w
  -- the bracket with the drift
  have hdrift : S.bandSumPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m))) q (t, y, ξ))) =
        S.bandSumPair m (vanishCloseBandSumAmp br) := by
    refine (S.bandPair_congr fun t ht ↦ ?_).2.1
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    have h := (hterm ht (y, ξ)).1
    rw [fixedCovectorTimeDerivative_ofReal hqs] at h
    have hd : ((vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) S.cStar (t, y, ξ) *
        S.highCutTest c f χ T m (t, y, ξ) : ℝ) : ℂ) = ((rq (t, y, ξ) + sh (t, y, ξ) : ℝ) : ℂ) := by
      congr 1
      change (S.highMaterialRate m (t, y, ξ) - 2 * S.cStar) * q (t, y, ξ) =
        S.highMaterialRate m (t, y, ξ) * q (t, y, ξ) + -(2 * S.cStar) * q (t, y, ξ)
      ring
    rw [hd] at h
    change _ = ((sl (t, y, ξ) - (dt (t, y, ξ) + (rq (t, y, ξ) + sh (t, y, ξ))) : ℝ) : ℂ)
    rw [Complex.ofReal_sub, Complex.ofReal_add (dt (t, y, ξ))]
    change (dt (t, y, ξ) : ℂ) + _ + _ = (sl (t, y, ξ) : ℂ) at h
    rw [← h]
    ring
  have hroot : S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m))) q (t, y, ξ))) =
      S.bandPair m (vanishCloseHighAmp fun p ↦
        χ m p.1 * S.highRootSym c f (fun m ↦ 2 * T m) m p) := by
    refine (S.bandPair_congr fun t ht ↦ ?_).1
    exact congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ (hterm ht (y, ξ)).2)
  -- the sum of the parts of the slow symbol
  have hsum : S.bandSumPair m (vanishCloseBandSumAmp sl) = S.bandSumPair m (vanishCloseBandSumAmp br) +
      (S.bandSumPair m (vanishCloseBandSumAmp dt) + (S.bandSumPair m (vanishCloseBandSumAmp rq) +
        S.bandSumPair m (vanishCloseBandSumAmp sh))) := by
    rw [← hS.sumPair_add hrqs hrqc hshs hshc, ← hS.sumPair_add hdts hdtc (hrqs.add hshs) (hrqc.add hshc),
      ← hS.sumPair_add hbrs hbrc (hdts.add (hrqs.add hshs)) (hdtc.add (hrqc.add hshc))]
    exact congrArg (fun f ↦ S.bandSumPair m (vanishCloseBandSumAmp f))
      (funext fun p ↦ (sub_add_cancel _ _).symm)
  have hshift : S.bandSumPair m (vanishCloseBandSumAmp sh) =
      -(2 * S.cStar) * S.bandSumPair m (vanishCloseBandSumAmp q) := by
    have h (plus : Bool) := congrArg Complex.re (vanishCloseBandSumPairing_symbol_const_mul
      (-(2 * S.cStar)) q (S.bandMode m plus) (S.bandMode m plus))
    change (Pair sh _ _).re + (Pair sh _ _).re = _ * ((Pair q _ _).re + (Pair q _ _).re)
    rw [show (Pair sh (S.bandMode m true) (S.bandMode m true)).re = _ from h true,
      show (Pair sh (S.bandMode m false) (S.bandMode m false)).re = _ from h false,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  have s₁ := hS.state_pair_add (m := m) hdts hdtc
  have s₂ := hS.state_pair_add (m := m) hrqs hrqc
  have s₃ := hS.state_pair_add (m := m) hqs hqc
  change S.highEnergyTerms m q - 2 * _ + 2 * _ +
      1 / 2 * ((Pair rq (S.bandSumState m 1) (S.bandSumState m 1)).re -
        (Pair rq (S.bandSumState m 0) (S.bandSumState m 0)).re) +
      S.cStar * ((Pair q (S.bandSumState m 1) (S.bandSumState m 1)).re -
        (Pair q (S.bandSumState m 0) (S.bandSumState m 0)).re) =
    S.bandSumPair m (vanishCloseBandSumAmp sl) - _
  rw [hsum, hshift, ← hroot]
  change (((Pair dt (S.bandSumState m 0) (S.bandSumState m 0)).re +
      (Pair dt (S.bandSumState m 1) (S.bandSumState m 1)).re) / 2 +
    S.bandSumPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m))) q (t, y, ξ))) - _ +
    ((Pair rq (S.bandSumState m 0) (S.bandSumState m 0)).re -
      2 * S.cStar * (Pair q (S.bandSumState m 1) (S.bandSumState m 1)).re)) - _ + _ + _ + _ = _
  rw [hdrift]
  linear_combination (1 / 2) * s₁ + (1 / 2) * s₂ - S.cStar * s₃

end GraphJoinFailureSequence

end NLW
