module

public import NLW.Acoustic.VanishCloseHighFaceEnergyCorrection

import all NLW.Acoustic.VanishCloseBandSumBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The principal term of the potential

Section 8.8, Lemma 8.13: the derivative of the pairing with `Q (M_+ + M_- - I)`. By the identity for
the frozen equation the leading products are the principal term of the potential in the balance of
the scalar test, up to terms with a gain.

* `VanishCloseHighGain.time_profile`: the time derivative of a part of the test.
* `VanishCloseHighGain.tendsto_potential`: the principal term of the potential tends to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Pair" => vanishCloseBandSumPairing

/-- The leading products of the mixed entries. -/
private theorem mixed_products {H l q v d e₀ e₂ : ℝ} (hH : H ≠ 0) (hl : l ≠ 0) :
    H⁻¹ * (q * d) = H⁻¹ * (q * (d + (1 + e₀) * (H * l) - (1 + e₂) * (H * l + v / (H * l)))) +
      ((-1 * (l * (q * e₀)) + (l + v / (H ^ 2 * l)) * (q * e₂)) +
        2 * (v / (2 * H ^ 2) * (l⁻¹ * q))) := by
  field_simp
  ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseHighGain

variable {K : Set Space} {Db κ K₀ : ℝ} {a k₀ : ℝ} {μ : ℕ → ℝ} {q q' : ℕ → PT → ℝ}
  (hq : S.VanishCloseHighGain K a k₀ μ q q') (hS : S.VanishCloseBandSumCoefficients K Db κ K₀)
  {V : ℝ → ℝ} {e D : Fin 3 → ℝ → ℝ → ℝ} (hE : VanishCloseHighForm V a k₀ e D) (θ₀ : ℕ → ℝ)

include hq hS hE

/-- Section 8.8, Lemma 8.13: the time derivative of a part of the test at a fixed radian covector is
its derivative in the rapid angle, divided by the scale, and a slow part. -/
theorem time_profile (i : Fin 3) {m : ℕ} {t : ℝ} {w : Space × Space}
    (hd : HasDerivAt (fun s ↦ q m (s, w)) (q' m (t, w)) t)
    (hs : ContDiff ℝ ∞ (S.highProfile θ₀ (e i) q m)) :
    vanishCloseBandSumTime (S.highProfile θ₀ (e i) q m) (t, w) =
      S.highSlowPart θ₀ (e i) q q' m (t, w) + (S.bandScale m t)⁻¹ *
        (q m (t, w) * deriv (e i (S.bandSumMagnitude m (t, w))) (S.bandSumAngle θ₀ m t)) := by
  rw [vanishCloseBandSumTime_eq_deriv hs.contDiffAt]
  let k (s : ℝ) := S.bandSumMagnitude m (s, w)
  let ϑ := S.bandSumAngle θ₀ m
  have hks : ContDiff ℝ ∞ k := (hS.contDiff_magnitude m).comp (contDiff_id.prodMk contDiff_const)
  have hkp : 0 < k t := hS.magnitude_pos m (t, w)
  have hkd : HasDerivAt k (k t * S.bandSumLogRate m (t, w)) t := by
    refine (hks.differentiable (by simp) t).hasDerivAt.congr_deriv ?_
    rw [bandSumLogRate, mul_div_cancel₀ _ hkp.ne',
      vanishCloseBandSumTime_eq_deriv (hS.contDiff_magnitude m).contDiffAt]
  have hϑ := hasDerivAt_bandSumAngle (S := S) hS.damping_pos θ₀ m t
  change deriv (fun s ↦ q m (s, w) * e i (k s) (ϑ s)) t = (q' m (t, w) * e i (k t) (ϑ t) +
    q m (t, w) * S.bandSumLogRate m (t, w) * (k t * deriv (fun k ↦ e i k (ϑ t)) (k t))) + _
  by_cases hk : μ m ≤ k t
  · have hk' : k₀ < k t := (lt_add_one k₀).trans_le ((hq.floor m).trans hk)
    obtain ⟨p₀, p₁, p₂⟩ := hE.partials i (θ := ϑ t) hk'
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (k s, ϑ s)) t p₀ (hkd.prodMk hϑ)
    have hv : ((k t * S.bandSumLogRate m (t, w), (S.bandScale m t)⁻¹) : ℝ × ℝ) =
        (k t * S.bandSumLogRate m (t, w)) • (1, 0) + (S.bandScale m t)⁻¹ • (0, 1) := by
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
    have hc' : HasDerivAt (fun s ↦ e i (k s) (ϑ s)) (k t * S.bandSumLogRate m (t, w) *
        deriv (fun k ↦ e i k (ϑ t)) (k t) + (S.bandScale m t)⁻¹ * deriv (e i (k t)) (ϑ t)) t := by
      refine HasDerivAt.congr_deriv hc ?_
      rw [hv, map_add, map_smul, map_smul, p₁, p₂, smul_eq_mul, smul_eq_mul]
    rw [(hd.fun_mul hc').deriv]
    ring
  · have hlt : k t < μ m := not_le.mp hk
    have hz (s : ℝ) (hs : k s < μ m) : q m (s, w) = 0 := by
      by_contra h
      exact absurd (hq.support m s w (Or.inl h)).2.2.1 (not_le.mpr hs)
    have hz' : q' m (t, w) = 0 := by
      by_contra h
      exact hk (hq.support m t w (Or.inr h)).2.2.1
    have hev : (fun s ↦ q m (s, w) * e i (k s) (ϑ s)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [hks.continuous.continuousAt.eventually (gt_mem_nhds hlt)] with s hs
      rw [hz s hs, zero_mul]
    rw [hev.deriv_eq, deriv_const, hz', hz t hlt]
    ring

/-- Section 8.8, Lemma 8.13: the principal term of the potential in the balance of the scalar test
tends to zero, because it is compensated by the part `Q (M_+ + M_- - I)` of the test. The hypotheses
concern the coefficients, the potential as a function of the rapid angle, and the tests. -/
theorem tendsto_potential (hV : ContDiff ℝ ∞ V)
    (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t)) :
    Tendsto (fun m ↦ (Pair (S.highRapidSymbol m (q m)) (S.bandSumState m 0) (S.bandSumState m 1)).re)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := hE.jets
  have hr (i : Fin 3) := hq.profile hS hE.one_le θ₀ (hE.smooth i) hC
    (fun n hn θ k hk ↦ hb i n (hn.trans (by norm_num)) θ k hk) hq.symbol fun m p hp ↦ Or.inl hp
  have hp (i : Fin 3) (j l : Fin 2) := hq.tendsto_parts hS hE θ₀ hV i j l
  have hre {z : ℕ → ℂ} (h : Tendsto z atTop (𝓝 0)) : Tendsto (fun m ↦ (z m).re) atTop (𝓝 0) := by
    have h' := (Complex.continuous_re.tendsto 0).comp h
    rwa [Complex.zero_re] at h'
  have hB (i : Fin 3) (j l : Fin 2) := hre (hq.tendsto_balance hS hE θ₀ i j l)
  have hs (i : Fin 3) (j l : Fin 2) := hre (hp i j l).1.2.2
  have hd (i : Fin 3) (j l : Fin 2) := hre (hp i j l).2.2.2
  have hlim := ((((hB 0 0 0).add ((hB 1 0 1).const_mul 2)).add (hB 2 1 1)).sub
    ((((hs 0 0 0).add (hd 0 0 0)).add ((hs 2 1 1).add (hd 2 1 1))).add
      (((hs 1 0 1).add (hd 1 0 1)).const_mul 2))).const_mul (1 / 4)
  simp only [mul_zero, add_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hq.time] with m hm
  have hU (i : Fin 2) := hS.state_free i
  have hUm (i : Fin 2) := (hU i).1 m
  have hU₂ (i : Fin 2) := (hU i).2.1 m
  let r (i : Fin 3) := S.highProfile θ₀ (e i) q m
  let s (i : Fin 3) := S.highSlowPart θ₀ (e i) q q' m
  let d (i : Fin 3) (p : PT) : ℝ := (S.bandScale m p.1)⁻¹ * S.highProfile θ₀ (D i) q m p
  have hrs (i : Fin 3) : ContDiff ℝ ∞ (r i) := (hr i).1 m
  have hrc (i : Fin 3) : HasCompactSupport (r i) := (hr i).2.1 m
  have hss (i : Fin 3) : ContDiff ℝ ∞ (s i) := (hp i 0 0).1.1 m
  have hsc (i : Fin 3) : HasCompactSupport (s i) := (hp i 0 0).1.2.1 m
  have hds (i : Fin 3) : ContDiff ℝ ∞ (d i) := (hp i 0 0).2.1 m
  have hdc (i : Fin 3) : HasCompactSupport (d i) := (hp i 0 0).2.2.1 m
  let root := S.bandSumRoot m
  let freq := S.bandSumFrequency m
  have hroot : ContDiff ℝ ∞ root := hS.contDiff_root m
  have hfreq : ContDiff ℝ ∞ freq := hS.contDiff_frequency m
  let ρ := S.highRapidSymbol m (q m)
  have hρs : ContDiff ℝ ∞ ρ := (((hS.rapid_smooth m).comp contDiff_fst).div
      (contDiff_const.mul (((S.contDiff_bandScale m).comp contDiff_fst).pow 2))
        fun p ↦ (mul_pos two_pos (pow_pos (S.bandScale_pos m p.1) 2)).ne').mul
      (((hS.contDiff_root m).inv fun p ↦ (hS.root_pos m p).ne').mul (hq.symbol.smooth m))
  have hρc : HasCompactSupport ρ := (hq.symbol.compact m).mul_left.mul_left
  -- the pointwise identities at the times of the member
  have key {t : ℝ} (ht : t ∈ S.bandTimeSupport m) (w : Space × Space) :
      vanishCloseBandSumTime (r 0) (t, w) = (s 0 (t, w) + d 0 (t, w)) + 2 * (freq (t, w) * r 1 (t, w)) ∧
      vanishCloseBandSumTime (r 2) (t, w) = (s 2 (t, w) + d 2 (t, w)) + -2 * (root (t, w) * r 1 (t, w)) ∧
      vanishCloseBandSumTime (r 1) (t, w) = (s 1 (t, w) + d 1 (t, w)) +
        ((-1 * (root (t, w) * r 0 (t, w)) + freq (t, w) * r 2 (t, w)) + 2 * ρ (t, w)) := by
    have hd (i : Fin 3) := hq.time_profile hS hE θ₀ i (hm t ht w) (hrs i)
    have hH := S.bandScale_pos m t
    have hl := hS.root_pos m (t, w)
    have hk : S.bandSumMagnitude m (t, w) = S.bandScale m t * root (t, w) := S.bandSumMagnitude_eq m (t, w)
    have hf : freq (t, w) = root (t, w) + V (S.bandSumAngle θ₀ m t) /
        (S.bandScale m t ^ 2 * root (t, w)) := by
      change S.bandSumRoot m (t, w) + S.rapidPotential (S.σ m) t / _ = _
      rw [hθ]
    have hρe : ρ (t, w) = V (S.bandSumAngle θ₀ m t) / (2 * S.bandScale m t ^ 2) *
        ((root (t, w))⁻¹ * q m (t, w)) := by
      change S.rapidPotential (S.σ m) t / _ * _ = _
      rw [hθ]
    by_cases hz : q m (t, w) = 0
    · have hr₀ (i : Fin 3) : r i (t, w) = 0 := by
        change q m (t, w) * _ = 0
        rw [hz, zero_mul]
      have hd₀ (i : Fin 3) : d i (t, w) = 0 := by
        change _ * (q m (t, w) * _) = 0
        rw [hz, zero_mul, mul_zero]
      have hρ₀ : ρ (t, w) = 0 := by rw [hρe, hz, mul_zero, mul_zero]
      refine ⟨(hd 0).trans ?_, (hd 2).trans ?_, (hd 1).trans ?_⟩
      · simp only [hz, hr₀, hd₀, zero_mul, mul_zero, add_zero]
        rfl
      · simp only [hz, hr₀, hd₀, zero_mul, mul_zero, add_zero]
        rfl
      · simp only [hz, hr₀, hd₀, hρ₀, zero_mul, mul_zero, add_zero]
        rfl
    · have hk₀ : k₀ < S.bandSumMagnitude m (t, w) := (lt_add_one k₀).trans_le
        ((hq.floor m).trans (hq.support m t w (Or.inl hz)).2.2.1)
      have e₀ := hE.displacement (S.bandSumAngle θ₀ m t) _ hk₀
      have e₁ := hE.mixed (S.bandSumAngle θ₀ m t) _ hk₀
      have e₂ := hE.velocity (S.bandSumAngle θ₀ m t) _ hk₀
      have hri (i : Fin 3) : r i (t, w) = q m (t, w) *
        e i (S.bandSumMagnitude m (t, w)) (S.bandSumAngle θ₀ m t) := rfl
      have hdi (i : Fin 3) : d i (t, w) = (S.bandScale m t)⁻¹ * (q m (t, w) *
        D i (S.bandSumMagnitude m (t, w)) (S.bandSumAngle θ₀ m t)) := rfl
      rw [hk] at e₀ e₁ e₂
      refine ⟨(hd 0).trans ?_, (hd 2).trans ?_, (hd 1).trans ?_⟩
      · rw [hdi, hri, hf, hk, ← e₀]
        field_simp
        ring
      · rw [hdi, hri, hk, ← e₂]
        field_simp
        ring
      · rw [hdi, hri, hri, hf, hρe, hk, ← e₁, add_assoc]
        exact congrArg (S.highSlowPart θ₀ (e 1) q q' m (t, w) + ·) (mixed_products hH.ne' hl.ne')
  -- additivity of the pairings
  have hadd {f₁ f₂ : PT → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (c₁ : HasCompactSupport f₁) (h₂ : ContDiff ℝ ∞ f₂)
      (c₂ : HasCompactSupport f₂) (j l : Fin 2) :
      Pair (fun p ↦ f₁ p + f₂ p) (S.bandSumState m j) (S.bandSumState m l) =
        Pair f₁ (S.bandSumState m j) (S.bandSumState m l) +
          Pair f₂ (S.bandSumState m j) (S.bandSumState m l) :=
    vanishCloseBandSumPairing_symbol_add h₁ c₁ h₂ c₂ (hUm j) (hUm l) (hU₂ j) (hU₂ l)
  have hms {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (c : ℝ) :
      ContDiff ℝ ∞ (fun p ↦ c * (f p * r i p)) := contDiff_const.mul (hf.mul (hrs i))
  have hmc (f : PT → ℝ) (i : Fin 3) (c : ℝ) : HasCompactSupport (fun p ↦ c * (f p * r i p)) :=
    (hrc i).mul_left.mul_left
  have t₀ : Pair (vanishCloseBandSumTime (r 0)) (S.bandSumState m 0) (S.bandSumState m 0) =
      (Pair (s 0) (S.bandSumState m 0) (S.bandSumState m 0) +
        Pair (d 0) (S.bandSumState m 0) (S.bandSumState m 0)) +
        2 * Pair (fun p ↦ freq p * r 1 p) (S.bandSumState m 0) (S.bandSumState m 0) := by
    rw [S.bandSumPairing_congr_time (f' := fun p ↦ (s 0 p + d 0 p) + 2 * (freq p * r 1 p))
        (fun t ht w ↦ (key ht w).1) 0 0,
      hadd ((hss 0).add (hds 0)) ((hsc 0).add (hdc 0)) (hms hfreq 1 2) (hmc freq 1 2),
      hadd (hss 0) (hsc 0) (hds 0) (hdc 0), vanishCloseBandSumPairing_symbol_const_mul,
      Complex.ofReal_ofNat]
  have t₂ : Pair (vanishCloseBandSumTime (r 2)) (S.bandSumState m 1) (S.bandSumState m 1) =
      (Pair (s 2) (S.bandSumState m 1) (S.bandSumState m 1) +
        Pair (d 2) (S.bandSumState m 1) (S.bandSumState m 1)) -
        2 * Pair (fun p ↦ root p * r 1 p) (S.bandSumState m 1) (S.bandSumState m 1) := by
    rw [S.bandSumPairing_congr_time (f' := fun p ↦ (s 2 p + d 2 p) + -2 * (root p * r 1 p))
        (fun t ht w ↦ (key ht w).2.1) 1 1,
      hadd ((hss 2).add (hds 2)) ((hsc 2).add (hdc 2)) (hms hroot 1 (-2)) (hmc root 1 (-2)),
      hadd (hss 2) (hsc 2) (hds 2) (hdc 2), vanishCloseBandSumPairing_symbol_const_mul]
    push_cast
    ring
  have t₁ : Pair (vanishCloseBandSumTime (r 1)) (S.bandSumState m 0) (S.bandSumState m 1) =
      (Pair (s 1) (S.bandSumState m 0) (S.bandSumState m 1) +
        Pair (d 1) (S.bandSumState m 0) (S.bandSumState m 1)) +
        ((-Pair (fun p ↦ root p * r 0 p) (S.bandSumState m 0) (S.bandSumState m 1) +
          Pair (fun p ↦ freq p * r 2 p) (S.bandSumState m 0) (S.bandSumState m 1)) +
            2 * Pair ρ (S.bandSumState m 0) (S.bandSumState m 1)) := by
    have hc₁ : HasCompactSupport fun p ↦ freq p * r 2 p := (hrc 2).mul_left
    have hc₂ : HasCompactSupport fun p ↦ 2 * ρ p := hρc.mul_left
    rw [S.bandSumPairing_congr_time (f' := fun p ↦ (s 1 p + d 1 p) +
        ((-1 * (root p * r 0 p) + freq p * r 2 p) + 2 * ρ p)) (fun t ht w ↦ (key ht w).2.2) 0 1,
      hadd ((hss 1).add (hds 1)) ((hsc 1).add (hdc 1))
        (((hms hroot 0 (-1)).add (hfreq.mul (hrs 2))).add (contDiff_const.mul hρs))
        (((hmc root 0 (-1)).add hc₁).add hc₂),
      hadd (hss 1) (hsc 1) (hds 1) (hdc 1),
      hadd ((hms hroot 0 (-1)).add (hfreq.mul (hrs 2))) ((hmc root 0 (-1)).add hc₁)
        (contDiff_const.mul hρs) hc₂,
      hadd (hms hroot 0 (-1)) (hmc root 0 (-1)) (hfreq.mul (hrs 2)) hc₁,
      vanishCloseBandSumPairing_symbol_const_mul, vanishCloseBandSumPairing_symbol_const_mul]
    push_cast
    ring
  -- the real parts of the leading terms
  have hsw : (Pair (fun p ↦ root p * r 0 p) (S.bandSumState m 1) (S.bandSumState m 0)).re =
      (Pair (fun p ↦ root p * r 0 p) (S.bandSumState m 0) (S.bandSumState m 1)).re := by
    rw [← conj_vanishCloseBandSumPairing (hroot.mul (hrs 0)) (hrc 0).mul_left (hUm 0) (hUm 1) (hU₂ 0)
      (hU₂ 1), Complex.conj_re]
  have b₀ : (S.highStateBalance m (r 0) 0 0).re =
      (Pair (vanishCloseBandSumTime (r 0)) (S.bandSumState m 0) (S.bandSumState m 0)).re +
        2 * (Pair (fun p ↦ root p * r 0 p) (S.bandSumState m 0) (S.bandSumState m 1)).re := by
    change (_ + Pair (fun p ↦ root p * r 0 p) (S.bandSumState m 1) (S.bandSumState m 0) +
      conj (Pair (fun p ↦ root p * r 0 p) (S.bandSumState m 1) (S.bandSumState m 0))).re = _
    rw [Complex.add_re, Complex.add_re, Complex.conj_re, hsw]
    ring
  have b₁ : (S.highStateBalance m (r 1) 0 1).re =
      (Pair (vanishCloseBandSumTime (r 1)) (S.bandSumState m 0) (S.bandSumState m 1)).re +
        (Pair (fun p ↦ root p * r 1 p) (S.bandSumState m 1) (S.bandSumState m 1)).re -
          (Pair (fun p ↦ freq p * r 1 p) (S.bandSumState m 0) (S.bandSumState m 0)).re := by
    change (_ + Pair (fun p ↦ root p * r 1 p) (S.bandSumState m 1) (S.bandSumState m 1) +
      conj (-Pair (fun p ↦ freq p * r 1 p) (S.bandSumState m 0) (S.bandSumState m 0))).re = _
    rw [Complex.add_re, Complex.add_re, Complex.conj_re, Complex.neg_re]
    ring
  have b₂ : (S.highStateBalance m (r 2) 1 1).re =
      (Pair (vanishCloseBandSumTime (r 2)) (S.bandSumState m 1) (S.bandSumState m 1)).re -
        2 * (Pair (fun p ↦ freq p * r 2 p) (S.bandSumState m 0) (S.bandSumState m 1)).re := by
    change (_ + -Pair (fun p ↦ freq p * r 2 p) (S.bandSumState m 0) (S.bandSumState m 1) +
      conj (-Pair (fun p ↦ freq p * r 2 p) (S.bandSumState m 0) (S.bandSumState m 1))).re = _
    rw [Complex.add_re, Complex.add_re, Complex.conj_re, Complex.neg_re]
    ring
  change 1 / 4 * ((S.highStateBalance m (r 0) 0 0).re + 2 * (S.highStateBalance m (r 1) 0 1).re +
    (S.highStateBalance m (r 2) 1 1).re -
      ((Pair (s 0) (S.bandSumState m 0) (S.bandSumState m 0)).re +
        (Pair (d 0) (S.bandSumState m 0) (S.bandSumState m 0)).re +
      ((Pair (s 2) (S.bandSumState m 1) (S.bandSumState m 1)).re +
        (Pair (d 2) (S.bandSumState m 1) (S.bandSumState m 1)).re) +
      2 * ((Pair (s 1) (S.bandSumState m 0) (S.bandSumState m 1)).re +
        (Pair (d 1) (S.bandSumState m 0) (S.bandSumState m 1)).re))) =
    (Pair ρ (S.bandSumState m 0) (S.bandSumState m 1)).re
  have t₀' := congrArg Complex.re t₀
  have t₁' := congrArg Complex.re t₁
  have t₂' := congrArg Complex.re t₂
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at t₀' t₁' t₂'
  rw [b₀, b₁, b₂]
  linarith only [t₀', t₁', t₂']

end VanishCloseHighGain

end GraphJoinFailureSequence
end NLW
