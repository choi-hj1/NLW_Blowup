module

public import NLW.Acoustic.VanishCloseBandSumTest
public import NLW.Acoustic.VanishCloseHighFaceEnergyForcing

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseHighFaceEnergyForcing
import all NLW.Acoustic.VanishCloseHighFaceEnergySmall
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy identity for a scalar test, in the limit of the members

Section 8.8, Lemma 8.13: the part `Q P_±` of the test, summed over the two signs. The integrated
derivative of the pairings of both components of the state with a scalar test of order zero gives
the time derivative, the bracket with the drift, the bracket with the root, which now pairs with the
difference of the signs, and the lower terms. The potential contributes its principal term, which is
compensated by the part `Q (M_± - P_±)`.

* `VanishCloseBandSumCoefficients.tendsto_rapid_error`: the products with the potential.
* `VanishCloseBandSumCoefficients.tendsto_test_energy`: the remaining terms of the identity minus
  twice the principal term of the potential tend to zero.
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
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The symbol of the potential in the second row, divided by two, times a test. -/
@[expose] def highRapidSymbol (m : ℕ) (f : PT → ℝ) (p : PT) : ℝ :=
  S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) * ((S.bandSumRoot m p)⁻¹ * f p)

/-- The terms of the energy identity which remain in the limit. -/
@[expose] def highEnergyTerms (m : ℕ) (f : PT → ℝ) : ℝ :=
  ((Pair (vanishCloseBandSumTime f) (S.bandSumState m 0) (S.bandSumState m 0)).re +
    (Pair (vanishCloseBandSumTime f) (S.bandSumState m 1) (S.bandSumState m 1)).re) / 2 +
  S.bandSumPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseTransportBracket
    (vanishCloseDriftSymbol (S.drift (S.σ m))) f (t, y, ξ))) -
  S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseTransportBracket
    (vanishCloseRootSymbol (S.metric (S.σ m))) f (t, y, ξ))) +
  ((Pair (fun p ↦ S.highMaterialRate m p * f p) (S.bandSumState m 0) (S.bandSumState m 0)).re -
    2 * S.cStar * (Pair f (S.bandSumState m 1) (S.bandSumState m 1)).re)

theorem bandPair_eq_modes (m : ℕ) (q : ℝ → Space → Space → ℂ) : S.bandPair m q =
    (graphJoinMidpointPairing highSignedShiftMeasure q (S.bandMode m true) (S.bandMode m true)).re -
      (graphJoinMidpointPairing highSignedShiftMeasure q (S.bandMode m false)
        (S.bandMode m false)).re := rfl

variable {S}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- Section 8.8, Lemma 8.13: for tests supported at scaled frequencies which tend to infinity, the
error of the product with the potential tends to zero. -/
theorem tendsto_rapid_error {f : ℕ → PT → ℝ} (hf : VanishCloseBandSumSymbol K 0 f) {b : ℕ → ℝ}
    (hb₀ : ∀ m, 0 < b m) (hb : Tendsto b atTop atTop)
    (hfb : ∀ m t y ξ, S.bandScale m t * J ξ < b m → f m (t, y, ξ) = 0) (i : Fin 2) :
    Tendsto (fun m ↦ S.highRapidError m (f m) (S.bandSumState m i)) atTop (𝓝 0) := by
  obtain ⟨A, hA₀, hW⟩ := hS.exists_generator_bounds
  choose _ _ h₃ _ _ using hW
  choose W₃ w₃ using h₃
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hK₀ := (hS.energy _ (S.mem 0).1).nonneg
  have hH (m : ℕ) (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  let c (m : ℕ) (t : ℝ) : ℝ := S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)
  have hcs (m : ℕ) : ContDiff ℝ ∞ (c m) := (hS.rapid_smooth m).div
    (contDiff_const.mul ((S.contDiff_bandScale m).pow 2))
      fun t ↦ (mul_pos two_pos (pow_pos (hH m t) 2)).ne'
  have hf₀ (m : ℕ) (t : ℝ) : VanishCloseBandSumJets 0 C (fun w ↦ f m (t, w)) :=
    ⟨(hf.smooth m).comp (contDiff_const.prodMk contDiff_id), hC, fun r hr y ξ ↦ hj m t r hr y ξ⟩
  -- the test times the potential gains the square of the lower frequency
  have hf' : VanishCloseBandSumSymbol K 2 (fun m p ↦ b m ^ 2 * (c m p.1 * f m p)) := by
    refine ⟨fun m ↦ contDiff_const.mul (((hcs m).comp contDiff_fst).mul (hf.smooth m)),
      fun m ↦ (hf.compact m).mul_left.mul_left, fun m t y ξ hy ↦ ?_, K₀ / 2 * C, by positivity,
      fun m t r hr y ξ ↦ ?_⟩
    · change b m ^ 2 * (c m t * f m (t, y, ξ)) = 0
      rw [hf.exterior m t y ξ hy, mul_zero, mul_zero]
    · have h := ((hf₀ m t).time_factor (hb₀ m) (hH m t) hK₀ (hS.abs_rapid_factor_le m t)
        (hfb m t)).const_mul (b m ^ 2)
      have h' := h.bound r hr y ξ
      have he : |b m ^ 2| * (K₀ / (2 * b m ^ 2) * C) = K₀ / 2 * C := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have := (hb₀ m).ne'
        field_simp
      rwa [he, zero_add] at h'
  obtain ⟨B, hB, e⟩ := exists_bandSumPairing_product_bound (F := fun m ↦ S.bandSumRootAmp m true)
    (R := fun m p ↦ (S.bandSumRoot m p)⁻¹) hS.isCompact
    (fun m ↦ (hS.contDiff_root m).inv fun p ↦ (hS.root_pos m p).ne') (by norm_num)
    (by norm_num : (-1 : ℝ) ∈ Icc (-2 : ℝ) 1) (by norm_num) W₃ hA₀ w₃
    (fun m ↦ (hS.measurable_generators m).1 true) (fun m t y ξ ↦ (hS.generator_symbols m t y ξ).2.1) hf'
  obtain ⟨N₁, hN₁⟩ := (hS.state_free 0).2.2.1
  obtain ⟨N₂, hN₂⟩ := (hS.state_free i).2.2.1
  have hN₁₀ : 0 ≤ N₁ := lpNorm_nonneg.trans (hN₁ 0)
  have hz : Tendsto (fun m ↦ B * N₁ * N₂ / b m ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp hb).const_div_atTop _
  refine squeeze_zero_norm (fun m ↦ ?_) hz
  have h := e m m _ _ ((hS.state_free 0).1 m) ((hS.state_free i).1 m) ((hS.state_free 0).2.1 m)
    ((hS.state_free i).2.1 m)
  have he₁ := vanishCloseBandSumPairing_time_factor (fun p ↦ b m ^ 2 * f m p) (c m)
    (S.bandSumRootAmp m true) (S.bandSumState m 0) (S.bandSumState m i)
  have hb2 : 0 < b m ^ 2 := pow_pos (hb₀ m) 2
  have he₂ : (fun p ↦ (S.bandSumRoot m p)⁻¹ * (b m ^ 2 * (c m p.1 * f m p))) = fun p ↦
      b m ^ 2 * S.highRapidSymbol m (f m) p := by
    funext p
    simp only [highRapidSymbol, c]
    ring
  have he₃ : (fun p ↦ b m ^ 2 * (c m p.1 * f m p)) = fun p ↦ c m p.1 * (b m ^ 2 * f m p) := by
    funext p
    ring
  rw [he₂, he₃, ← he₁, vanishCloseBandSumPairing_symbol_const_mul,
    vanishCloseBandSumPairing_symbol_const_mul, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hb2] at h
  change ‖S.highRapidError m (f m) (S.bandSumState m i)‖ ≤ _
  rw [le_div_iff₀ hb2, mul_comm]
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hN₁ m) hB) (hN₂ m) lpNorm_nonneg (by positivity))

/-- Section 8.8, Lemma 8.13: for bounded tests of order zero which vanish for `h ⟨ξ⟩ < 3` and below
scaled frequencies which tend to infinity, the remaining terms of the energy identity minus twice
the principal term of the potential tend to zero. -/
theorem tendsto_test_energy (hKo : Metric.closedBall (0 : Space) (outer + 1) ⊆ K) {f : ℕ → PT → ℝ}
    (hf : VanishCloseBandSumSymbol K 0 f) {A : ℝ} (hfA : ∀ m p, |f m p| ≤ A)
    (hfH : ∀ m t y ξ, S.bandScale m t * J ξ < 3 → f m (t, y, ξ) = 0) {b : ℕ → ℝ}
    (hb₀ : ∀ m, 0 < b m) (hb : Tendsto b atTop atTop)
    (hfb : ∀ m t y ξ, S.bandScale m t * J ξ < b m → f m (t, y, ξ) = 0) :
    Tendsto (fun m ↦ S.highEnergyTerms m (f m) -
      2 * (Pair (S.highRapidSymbol m (f m)) (S.bandSumState m 0) (S.bandSumState m 1)).re)
      atTop (𝓝 0) := by
  obtain ⟨y₀, hy₀⟩ := hS.exists_exterior
  obtain ⟨C, hC, hj⟩ := hf.jets
  choose b₁ hb₁ hd hD using fun m ↦ hS.exists_state_rate m
  obtain ⟨Cf, hCf⟩ := hS.exists_forcing_bound b₁ hb₁
  have hforce := hS.tendsto_energy_forcing hKo hf hfA hfH b₁ hb₁
  have hroot (plus : Bool) : Tendsto (fun m ↦ 2 * (Pair (f m) (graphJoinPhysicalApplyRow
      (S.bandSumRootAmp m false) (S.bandMode m plus)) (S.bandMode m plus)).im -
      (graphJoinMidpointPairing highSignedShiftMeasure (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m))) (f m) (t, y, ξ)))
        (S.bandMode m plus) (S.bandMode m plus)).re) atTop (𝓝 0) := tendsto_root_commutator hS.isCompact hy₀ hS.metric_smooth
    hS.metric_exterior hS.const_pos hS.elliptic_pos hS.metric_slice_jets hS.metric_elliptic hf.smooth
    hf.compact hf.exterior le_rfl zero_lt_one hC hj (hS.mode_free plus).1 (hS.mode_free plus).2
  have hdrift (plus : Bool) : Tendsto (fun m ↦ 2 * (Pair (f m) (graphJoinPhysicalApplyRow
      (S.bandSumDriftAmp m) (S.bandMode m plus)) (S.bandMode m plus)).im -
      (graphJoinMidpointPairing highSignedShiftMeasure (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m))) (f m) (t, y, ξ)))
        (S.bandMode m plus) (S.bandMode m plus)).re) atTop (𝓝 0) := tendsto_drift_commutator hS.isCompact hy₀ hS.drift_smooth
    hS.drift_exterior hS.const_pos.le
    (fun m i t r hr y ↦ hS.drift_slice_jets m i t r (hr.trans (by norm_num)) y) hf.smooth
    hf.compact hf.exterior le_rfl zero_lt_one hC hj (hS.mode_free plus).1 (hS.mode_free plus).2
  have hrap := (Complex.continuous_re.tendsto 0).comp (hS.tendsto_rapid_error hf hb₀ hb hfb 1)
  rw [Complex.zero_re] at hrap
  have hlim := (((hroot true).sub (hroot false)).sub ((hdrift true).add (hdrift false))).add
    ((hrap.const_mul 2).sub hforce)
  simp only [sub_zero, add_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hCf] with m hm
  have hUm (i : Fin 2) := (hS.state_free i).1 m
  have hU₂ (i : Fin 2) := (hS.state_free i).2.1 m
  have hZm (plus : Bool) := (hS.mode_free plus).1 m
  have hZ₂ (plus : Bool) := (hS.mode_free plus).2.1 m
  obtain ⟨T, -, hT⟩ := exists_vanishCloseBandSum_time (hf.compact m)
  have hT' (t : ℝ) (ht : t ≥ T) (y ξ : Space) : f m (t, y, ξ) = 0 :=
    hT t (le_trans ht (le_abs_self t)) y ξ
  have hZT (plus : Bool) : VanishCloseBandSumSlab T (S.bandMode m plus) :=
    .of_memLp (hZm plus) (hZ₂ plus)
  obtain ⟨hG, hE, hP⟩ := hS.slab_rows m T
  -- the pairings with the two components in terms of the modes
  have hright {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hfT : ∀ t ≥ T, ∀ y ξ, f (t, y, ξ) = 0) {x : FT → ℂ} (hx : VanishCloseBandSumSlab T x) :
      Pair f x (S.bandSumState m 0) = Pair f x (S.bandMode m true) + Pair f x (S.bandMode m false) ∧
        Pair f x (S.bandSumState m 1) =
          -Complex.I * (Pair f x (S.bandMode m true) - Pair f x (S.bandMode m false)) := by
    constructor
    · exact vanishCloseBandSumPairing_add_right hf hfc hfT hx (hZT true) (hZT false)
    · change Pair f x (Complex.I • (S.bandMode m true - S.bandMode m false)) = _
      rw [vanishCloseBandSumPairing_smul_right, Complex.conj_I, sub_eq_add_neg,
        ← neg_one_smul ℂ (S.bandMode m false),
        vanishCloseBandSumPairing_add_right hf hfc hfT hx (hZT true) ((hZT false).const_smul _),
        vanishCloseBandSumPairing_smul_right, map_neg, map_one]
      ring
  have hrs := (hS.contDiff_root m).mul (hf.smooth m)
  have hds := (hS.contDiff_driftSymbol m).mul (hf.smooth m)
  have hr₀ (t : ℝ) (ht : t ≥ T) (y ξ : Space) : S.bandSumRoot m (t, y, ξ) * f m (t, y, ξ) = 0 := by
    rw [hT' t ht y ξ, mul_zero]
  have hd₀ (t : ℝ) (ht : t ≥ T) (y ξ : Space) :
      vanishCloseDriftSymbol (S.drift (S.σ m)) (t, y, ξ) * f m (t, y, ξ) = 0 := by
    rw [hT' t ht y ξ, mul_zero]
  have re₁ (plus : Bool) := hright (hf.smooth m) (hf.compact m) hT' (hG plus)
  have re₂ (plus : Bool) := hright hrs (hf.compact m).mul_left hr₀ (hZT plus)
  have de₁ (plus : Bool) := hright (hf.smooth m) (hf.compact m) hT' (hE plus)
  have de₂ (plus : Bool) := hright hds (hf.compact m).mul_left hd₀ (hZT plus)
  -- the diagonal pairings of real symbols are real
  have him {h : PT → ℝ} (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) {x : FT → ℂ}
      (hxm : Measurable x) (hx : MemLp x 2 MFT) : (Pair h x x).im = 0 :=
    Complex.conj_eq_iff_im.mp (conj_vanishCloseBandSumPairing hh hhc hxm hxm hx hx)
  have ri (plus : Bool) := him hrs (hf.compact m).mul_left (hZm plus) (hZ₂ plus)
  have di (plus : Bool) := him hds (hf.compact m).mul_left (hZm plus) (hZ₂ plus)
  have b₀ := hS.state_balance_eq (hd m) (hD m) (fun i ↦ ⟨(hm i).1, (hm i).2.1⟩) (hf.smooth m)
    (hf.compact m) 0 0
  have b₁' := hS.state_balance_eq (hd m) (hD m) (fun i ↦ ⟨(hm i).1, (hm i).2.1⟩) (hf.smooth m)
    (hf.compact m) 1 1
  have p₀ := (hS.principal_error (m := m) (hf.smooth m) (hf.compact m) (hUm 0) (hU₂ 0)).1
  have p₁ := (hS.principal_error (m := m) (hf.smooth m) (hf.compact m) (hUm 1) (hU₂ 1)).2
  have q₀ : S.highDriftDefect m (f m) 0 (S.bandSumState m 0) = _ :=
    (hS.drift_error (m := m) (hf.smooth m) (hf.compact m) (hUm 0) (hU₂ 0)).1
  have q₁ : S.highDriftDefect m (f m) 1 (S.bandSumState m 1) = _ :=
    (hS.drift_error (m := m) (hf.smooth m) (hf.compact m) (hUm 1) (hU₂ 1)).2
  -- the leading terms with the potential
  have hρs : ContDiff ℝ ∞ (S.highRapidSymbol m (f m)) := by
    have hH (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
    exact (((hS.rapid_smooth m).comp contDiff_fst).div
      (contDiff_const.mul (((S.contDiff_bandScale m).comp contDiff_fst).pow 2))
        fun p ↦ (mul_pos two_pos (pow_pos (hH p.1) 2)).ne').mul
      (((hS.contDiff_root m).inv fun p ↦ (hS.root_pos m p).ne').mul (hf.smooth m))
  have hρc : HasCompactSupport (S.highRapidSymbol m (f m)) := (hf.compact m).mul_left.mul_left
  have hfreq : (fun p ↦ S.bandSumFrequency m p * f m p) =
      fun p ↦ S.bandSumRoot m p * f m p + 2 * S.highRapidSymbol m (f m) p := by
    funext p
    have h₁ := (hS.root_pos m p).ne'
    have h₂ : S.bandScale m p.1 ≠ 0 := (mul_pos (S.k_pos _) (Real.exp_pos _)).ne'
    simp only [bandSumFrequency, highRapidSymbol]
    field_simp
  have l₀ : S.bandSumLeading m (f m) 0 (S.bandSumState m 0) =
      Pair (fun p ↦ S.bandSumRoot m p * f m p) (S.bandSumState m 1) (S.bandSumState m 0) := rfl
  have l₁ : S.bandSumLeading m (f m) 1 (S.bandSumState m 1) =
      -(Pair (fun p ↦ S.bandSumRoot m p * f m p) (S.bandSumState m 0) (S.bandSumState m 1) +
        2 * Pair (S.highRapidSymbol m (f m)) (S.bandSumState m 0) (S.bandSumState m 1)) := by
    change -Pair (fun p ↦ S.bandSumFrequency m p * f m p) _ _ = _
    rw [hfreq, vanishCloseBandSumPairing_symbol_add hrs (hf.compact m).mul_left
      (contDiff_const.mul hρs) hρc.mul_left (hUm 0) (hUm 1) (hU₂ 0) (hU₂ 1),
      vanishCloseBandSumPairing_symbol_const_mul, Complex.ofReal_ofNat]
  have hsw : (Pair (fun p ↦ S.bandSumRoot m p * f m p) (S.bandSumState m 1) (S.bandSumState m 0)).re =
      (Pair (fun p ↦ S.bandSumRoot m p * f m p) (S.bandSumState m 0) (S.bandSumState m 1)).re := by
    rw [← conj_vanishCloseBandSumPairing hrs (hf.compact m).mul_left (hUm 0) (hUm 1) (hU₂ 0) (hU₂ 1),
      Complex.conj_re]
  have r₀ := congrArg Complex.re b₀
  have r₁ := congrArg Complex.re b₁'
  rw [p₀, q₀, l₀] at r₀
  rw [p₁, q₁, l₁] at r₁
  simp only [highRootError, highDriftError, (re₁ _).1, (re₁ _).2, (re₂ _).1, (re₂ _).2, (de₁ _).1,
    (de₁ _).2, (de₂ _).1, (de₂ _).2, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat, ri, di, zero_mul, one_mul,
    sub_zero, zero_sub, zero_add, add_zero, neg_zero] at r₀ r₁
  simp only [bandPair_eq_modes, bandSumPair, highEnergyTerms, Function.comp_apply]
  linarith only [r₀, r₁, hsw]

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
