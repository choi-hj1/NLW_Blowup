module

public import NLW.Acoustic.VanishCloseBandSumTruncate
public import NLW.Acoustic.VanishCloseHighFaceEnergyGain
public import NLW.Acoustic.VanishCloseHighFaceEnergyTest

import all NLW.Acoustic.VanishCloseBandSumBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The compensation of the potential

Section 8.8, Lemma 8.13: the derivative in the fast angle and the products with the generator give
the pairing with the symbol `Q / H (∂_θ M_± + A^* M_± + M_± A)`, where `H` is the scale `h` of the
paper. By (8.27) it is exponentially small in `k`, and it is `O(H^(7/2))` on the support of the
test. Here this is used for the part `Q (M_+ + M_- - I)` of the test, in the coordinates `(Y_-,
Y_+)` of the proof of Lemma 8.12: this file shows that the balances of the parts of the test tend to
zero. The consequence for the principal term of the potential is
`VanishCloseHighGain.tendsto_potential` in `VanishCloseHighFaceEnergyPotential`.

* `VanishCloseHighGain`: the tests and their supports.
* `VanishCloseHighGain.profile`, `VanishCloseHighGain.defect`: the parts of the test have a gain.
* `VanishCloseHighGain.tendsto_balance`, `.tendsto_parts`: the limits for the parts of the test.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer houter rate L₁ L₂ Bcomp F g)

/-- Tests `q` of order zero with time derivatives `q'` of order zero at the times of the members,
both supported at positive times, at members with scale at most one, and at magnitudes `k ≥ μ m`
with `a k ≥ 10 log (1 / H)`, where `μ m ≥ k₀ + 1` tends to infinity. The tests `q` vanish for
`H ⟨ξ⟩ < 3`, and `q'` is their time derivative on the time supports of the members, for large `m`.
-/
structure VanishCloseHighGain (K : Set Space) (a k₀ : ℝ) (μ : ℕ → ℝ) (q q' : ℕ → PT → ℝ) : Prop where
  symbol : VanishCloseBandSumSymbol K 0 q
  symbol' : VanishCloseBandSumSymbol K 0 q'
  low : ∀ m t y ξ, S.bandScale m t * J ξ < 3 → q m (t, y, ξ) = 0
  floor : ∀ m, k₀ + 1 ≤ μ m
  tendsto : Tendsto μ atTop atTop
  time : ∀ᶠ m in atTop, ∀ t ∈ S.bandTimeSupport m, ∀ w, HasDerivAt (fun s ↦ q m (s, w)) (q' m (t, w)) t
  support : ∀ m t w, q m (t, w) ≠ 0 ∨ q' m (t, w) ≠ 0 → 0 < t ∧ S.k (S.σ m) ≤ 1 ∧
    μ m ≤ S.bandSumMagnitude m (t, w) ∧
      10 * Real.log (1 / S.bandScale m t) ≤ a * S.bandSumMagnitude m (t, w)

/-- A test times a function of the magnitude and of the rapid angle. -/
@[expose] def highProfile (θ₀ : ℕ → ℝ) (φ : ℝ → ℝ → ℝ) (q : ℕ → PT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  q m p * φ (S.bandSumMagnitude m p) (S.bandSumAngle θ₀ m p.1)

variable {S}

namespace VanishCloseHighGain

variable {K : Set Space} {Db κ K₀ : ℝ} {a k₀ : ℝ} {μ : ℕ → ℝ} {q q' : ℕ → PT → ℝ}
  (hq : S.VanishCloseHighGain K a k₀ μ q q') (hS : S.VanishCloseBandSumCoefficients K Db κ K₀)

include hq

theorem gain_pos (hk₀ : 1 ≤ k₀) (m : ℕ) : 0 < μ m ^ 2 :=
  pow_pos ((by linarith only [hk₀] : 0 < k₀ + 1).trans_le (hq.floor m)) 2

theorem tendsto_gain : Tendsto (fun m ↦ μ m ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp hq.tendsto

include hS

/-- A test with the support of `q`, times a function of the magnitude and the angle with logarithmic
derivatives of size `k⁻²`, has order zero with the gain `μ m ^ 2`. -/
theorem profile (hk₀ : 1 ≤ k₀) (θ₀ : ℕ → ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Ioi k₀ ×ˢ univ)) {C : ℝ} (hC : 0 ≤ C)
    (hφb : ∀ n ≤ 14, ∀ θ, ∀ k > k₀, ‖iteratedLogDeriv n (fun k ↦ φ k θ) k‖ ≤ C / k ^ 2)
    {r : ℕ → PT → ℝ} (hr : VanishCloseBandSumSymbol K 0 r)
    (hrq : ∀ m p, r m p ≠ 0 → q m p ≠ 0 ∨ q' m p ≠ 0) :
    (∀ m, ContDiff ℝ ∞ (S.highProfile θ₀ φ r m)) ∧ (∀ m, HasCompactSupport (S.highProfile θ₀ φ r m)) ∧
      VanishCloseBandSumSymbol K 0 fun m p ↦ μ m ^ 2 * S.highProfile θ₀ φ r m p := by
  have hlt : k₀ < k₀ + 1 := lt_add_one k₀
  have hsup (m : ℕ) (t : ℝ) (w : Space × Space) (h : r m (t, w) ≠ 0) :
      μ m ≤ S.bandSumMagnitude m (t, w) := (hq.support m t w (hrq m _ h)).2.2.1
  have hs (m : ℕ) : ContDiff ℝ ∞ (S.highProfile θ₀ φ r m) :=
    hS.contDiff_profile (hr.smooth m) hlt (fun p hp ↦ (hq.floor m).trans (hsup m p.1 p.2 hp)) hφ
      (contDiff_bandSumAngle hS.damping_pos θ₀ m)
  have hc (m : ℕ) : HasCompactSupport (S.highProfile θ₀ φ r m) := (hr.compact m).mul_right
  obtain ⟨A, hA, hj⟩ := hS.exists_profile_jets hr hlt (fun m _ ↦ hq.floor m) hsup
  have h := hj (fun m t k ↦ φ k (S.bandSumAngle θ₀ m t)) (fun m _ ↦ C / μ m ^ 2)
    (fun m _ ↦ div_nonneg hC (sq_nonneg _))
    (fun m t ↦ hφ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun k hk ↦ ⟨hk, mem_univ _⟩)
    (fun m t n hn k hk ↦ (hφb n hn _ k (hlt.trans_le ((hq.floor m).trans hk))).trans
      (div_le_div_of_nonneg_left hC (hq.gain_pos hk₀ m) (pow_le_pow_left₀
        ((by linarith only [hk₀] : 0 ≤ k₀ + 1).trans (hq.floor m)) hk 2)))
  refine ⟨hs, hc, fun m ↦ contDiff_const.mul (hs m), fun m ↦ (hc m).mul_left, fun m t y ξ hy ↦ ?_,
    A * C, by positivity, fun m t n hn y ξ ↦ ?_⟩
  · change μ m ^ 2 * (r m (t, y, ξ) * _) = 0
    rw [hr.exterior m t y ξ hy, zero_mul, mul_zero]
  · have h' := ((h m t).const_mul (μ m ^ 2)).bound n hn y ξ
    have hG := hq.gain_pos hk₀ m
    have he : |μ m ^ 2| * (A * (C / μ m ^ 2)) = A * C := by
      have hμ : μ m ≠ 0 := fun h ↦ by simp [h] at hG
      rw [abs_of_pos hG]
      field_simp
    rwa [he] at h'

/-- Section 8.8, Lemma 8.13: the test times the residual of the frozen equation, divided by the
scale, has order zero with a gain. -/
theorem defect (ha : 0 < a) (θ₀ : ℕ → ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Ioi k₀ ×ˢ univ)) {C : ℝ} (hC : 0 ≤ C)
    (hφb : ∀ n ≤ 14, ∀ θ, ∀ k > k₀,
      ‖iteratedLogDeriv n (fun k ↦ φ k θ) k‖ ≤ C * Real.exp (-a * k / 2)) :
    (∀ m, ContDiff ℝ ∞ fun p : PT ↦ (S.bandScale m p.1)⁻¹ * S.highProfile θ₀ φ q m p) ∧
      (∀ m, HasCompactSupport fun p : PT ↦ (S.bandScale m p.1)⁻¹ * S.highProfile θ₀ φ q m p) ∧
      VanishCloseBandSumSymbol K 0 fun m p ↦
        (S.k (S.σ m))⁻¹ * ((S.bandScale m p.1)⁻¹ * S.highProfile θ₀ φ q m p) := by
  have hlt : k₀ < k₀ + 1 := lt_add_one k₀
  have hr := hq.symbol
  have hs (m : ℕ) : ContDiff ℝ ∞ fun p : PT ↦ (S.bandScale m p.1)⁻¹ * S.highProfile θ₀ φ q m p :=
    (((contDiff_bandScale (S := S) m).comp contDiff_fst).inv fun p ↦ (S.bandScale_pos m p.1).ne').mul
      (hS.contDiff_profile (hr.smooth m) hlt (fun p hp ↦ (hq.floor m).trans
        (hq.support m p.1 p.2 (Or.inl hp)).2.2.1) hφ (contDiff_bandSumAngle hS.damping_pos θ₀ m))
  have hc (m : ℕ) : HasCompactSupport fun p : PT ↦ (S.bandScale m p.1)⁻¹ * S.highProfile θ₀ φ q m p :=
    (hr.compact m).mul_right.mul_left
  let ν (m : ℕ) (t : ℝ) : ℝ := max (μ m) (10 * Real.log (1 / S.bandScale m t) / a)
  obtain ⟨A, hA, hj⟩ := hS.exists_profile_jets hr hlt (μ := ν)
    (fun m t ↦ (hq.floor m).trans (le_max_left _ _)) (fun m t w hw ↦ by
      obtain ⟨-, -, h₁, h₂⟩ := hq.support m t w (Or.inl hw)
      refine max_le h₁ ((div_le_iff₀ ha).mpr ?_)
      rwa [mul_comm (S.bandSumMagnitude m (t, w))])
  have h := hj (fun m t k ↦ φ k (S.bandSumAngle θ₀ m t)) (fun m t ↦ C * S.bandScale m t ^ 5)
    (fun m t ↦ mul_nonneg hC (pow_nonneg (S.bandScale_pos m t).le 5))
    (fun m t ↦ hφ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun k hk ↦ ⟨hk, mem_univ _⟩)
    (fun m t n hn k hk ↦ by
      have hH := S.bandScale_pos m t
      have hk' : k₀ < k := hlt.trans_le (((hq.floor m).trans (le_max_left _ _)).trans hk)
      refine (hφb n hn _ k hk').trans (mul_le_mul_of_nonneg_left ?_ hC)
      have h₁ : 10 * Real.log (1 / S.bandScale m t) ≤ k * a :=
        (div_le_iff₀ ha).mp ((le_max_right _ _).trans hk)
      rw [one_div, Real.log_inv] at h₁
      rw [← Real.exp_log (pow_pos hH 5), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      linarith only [h₁])
  refine ⟨hs, hc, fun m ↦ contDiff_const.mul (hs m), fun m ↦ (hc m).mul_left, fun m t y ξ hy ↦ ?_,
    A * C, by positivity, fun m t n hn y ξ ↦ ?_⟩
  · change _ * (_ * (q m (t, y, ξ) * _)) = 0
    rw [hr.exterior m t y ξ hy, zero_mul, mul_zero, mul_zero]
  · by_cases hz : ∀ w, q m (t, w) = 0
    · have he : (fun x : Space × Space ↦ (S.k (S.σ m))⁻¹ * ((S.bandScale m t)⁻¹ *
          S.highProfile θ₀ φ q m (t, x.1, J ξ • x.2))) = fun _ ↦ 0 := by
        funext x
        change _ * (_ * (q m (t, x.1, J ξ • x.2) * _)) = 0
        rw [hz, zero_mul, mul_zero, mul_zero]
      change ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ (S.k (S.σ m))⁻¹ * ((S.bandScale m t)⁻¹ *
          S.highProfile θ₀ φ q m (t, x.1, J ξ • x.2))) _‖ ≤ _
      rw [he]
      have h₀ := (VanishCloseBandSumJets.const 0).bound n hn y ξ
      rw [abs_zero, zero_mul] at h₀
      exact h₀.trans (by rw [Real.rpow_zero, mul_one]; positivity)
    · push Not at hz
      obtain ⟨w, hw⟩ := hz
      obtain ⟨ht, hk, -⟩ := hq.support m t w (Or.inl hw)
      have hH := S.bandScale_pos m t
      have hkp := S.k_pos (S.σ m)
      have hHk : S.bandScale m t ≤ S.k (S.σ m) :=
        (carrierScale_mem_Icc hkp.le hS.damping_pos.le ht.le).2
      have h' := (((h m t).const_mul (S.bandScale m t)⁻¹).const_mul (S.k (S.σ m))⁻¹).bound n hn y ξ
      refine h'.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
      rw [abs_of_pos (inv_pos.mpr hH), abs_of_pos (inv_pos.mpr hkp)]
      have he : (S.k (S.σ m))⁻¹ * ((S.bandScale m t)⁻¹ * (A * (C * S.bandScale m t ^ 5))) =
          A * C * (S.bandScale m t ^ 4 / S.k (S.σ m)) := by
        field_simp
      rw [he]
      refine mul_le_of_le_one_right (by positivity) ((div_le_one hkp).mpr ?_)
      have h₁ : S.bandScale m t ≤ 1 := hHk.trans hk
      calc S.bandScale m t ^ 4 ≤ S.bandScale m t ^ 1 := pow_le_pow_of_le_one hH.le h₁ (by norm_num)
        _ ≤ _ := (pow_one _).trans_le hHk

end VanishCloseHighGain

/-- The balance of two components of the state against a symbol, without the errors. -/
@[expose] def highStateBalance (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer houter rate L₁ L₂ Bcomp F g)
    (m : ℕ) (f : PT → ℝ) (i j : Fin 2) : ℂ :=
  Pair (vanishCloseBandSumTime f) (S.bandSumState m i) (S.bandSumState m j) +
    S.bandSumLeading m f i (S.bandSumState m j) + conj (S.bandSumLeading m f j (S.bandSumState m i))

/-- The balance is homogeneous in the symbol. -/
theorem highStateBalance_const_mul (m : ℕ) (G : ℝ) {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) :
    S.highStateBalance m (fun p ↦ G * f p) i j = G * S.highStateBalance m f i j := by
  have h₁ : vanishCloseBandSumTime (fun p ↦ G * f p) = fun p ↦ G * vanishCloseBandSumTime f p := by
    funext p
    unfold vanishCloseBandSumTime
    rw [fderiv_const_mul (hf.differentiable (by simp) p)]
    rfl
  have h₂ (i : Fin 2) (v : FT → ℂ) :
      S.bandSumLeading m (fun p ↦ G * f p) i v = G * S.bandSumLeading m f i v := by
    have e (r : PT → ℝ) (u : FT → ℂ) : Pair (fun p ↦ r p * (G * f p)) u v =
        G * Pair (fun p ↦ r p * f p) u v := by
      rw [← vanishCloseBandSumPairing_symbol_const_mul]
      exact congrArg (fun f ↦ Pair f u v) (funext fun p ↦ mul_left_comm _ _ _)
    fin_cases i
    · exact e _ _
    · change -Pair _ _ _ = (G : ℂ) * -Pair _ _ _
      rw [e, mul_neg]
  unfold highStateBalance
  rw [h₁, vanishCloseBandSumPairing_symbol_const_mul, h₂, h₂, map_mul, Complex.conj_ofReal]
  ring

namespace VanishCloseHighGain

variable {K : Set Space} {Db κ K₀ : ℝ} {a k₀ : ℝ} {μ : ℕ → ℝ} {q q' : ℕ → PT → ℝ}
  (hq : S.VanishCloseHighGain K a k₀ μ q q') (hS : S.VanishCloseBandSumCoefficients K Db κ K₀)
  {V : ℝ → ℝ} {e D : Fin 3 → ℝ → ℝ → ℝ} (hE : VanishCloseHighForm V a k₀ e D) (θ₀ : ℕ → ℝ)

include hq hS hE

/-- The balances of the parts of the test tend to zero. -/
theorem tendsto_balance (i : Fin 3) (j l : Fin 2) :
    Tendsto (fun m ↦ S.highStateBalance m (S.highProfile θ₀ (e i) q m) j l) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := hE.jets
  obtain ⟨hs, -, hsym⟩ := hq.profile hS hE.one_le θ₀ (hE.smooth i) hC
    (fun n hn θ k hk ↦ hb i n (hn.trans (by norm_num)) θ k hk) hq.symbol fun m p hp ↦ Or.inl hp
  obtain ⟨B, hB, h⟩ := hS.exists_state_balance_bound hsym (b₀ := 3) (by norm_num) fun m t y ξ hlow ↦ by
    change μ m ^ 2 * (q m (t, y, ξ) * _) = 0
    rw [hq.low m t y ξ hlow, zero_mul, mul_zero]
  have hz : Tendsto (fun m ↦ B / μ m ^ 2) atTop (𝓝 0) := hq.tendsto_gain.const_div_atTop _
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [h] with m hm
  have hG := hq.gain_pos hE.one_le m
  have h' : ‖S.highStateBalance m (fun p ↦ μ m ^ 2 * S.highProfile θ₀ (e i) q m p) j l‖ ≤ B := hm j l
  rw [highStateBalance_const_mul m _ (hs m), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hG] at h'
  rwa [le_div_iff₀ hG, mul_comm]

/-- The slow part of the time derivative of a part of the test. -/
@[expose] def _root_.NLW.GraphJoinFailureSequence.highSlowPart
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer houter rate L₁ L₂ Bcomp F g) (θ₀ : ℕ → ℝ)
    (φ : ℝ → ℝ → ℝ) (q q' : ℕ → PT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  S.highProfile θ₀ φ q' m p + S.highProfile θ₀ (fun k θ ↦ iteratedLogDeriv 1 (fun k ↦ φ k θ) k)
    (fun m p ↦ q m p * S.bandSumLogRate m p) m p

/-- The slow parts and the residuals have a gain. -/
theorem tendsto_parts (hV : ContDiff ℝ ∞ V) (i : Fin 3) (j l : Fin 2) :
    ((∀ m, ContDiff ℝ ∞ (S.highSlowPart θ₀ (e i) q q' m)) ∧
      (∀ m, HasCompactSupport (S.highSlowPart θ₀ (e i) q q' m)) ∧
      Tendsto (fun m ↦ Pair (S.highSlowPart θ₀ (e i) q q' m) (S.bandSumState m j) (S.bandSumState m l))
        atTop (𝓝 0)) ∧
    (∀ m, ContDiff ℝ ∞ fun p : PT ↦ (S.bandScale m p.1)⁻¹ * S.highProfile θ₀ (D i) q m p) ∧
      (∀ m, HasCompactSupport fun p : PT ↦ (S.bandScale m p.1)⁻¹ * S.highProfile θ₀ (D i) q m p) ∧
      Tendsto (fun m ↦ Pair (fun p : PT ↦ (S.bandScale m p.1)⁻¹ * S.highProfile θ₀ (D i) q m p)
        (S.bandSumState m j) (S.bandSumState m l)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := hE.jets
  obtain ⟨C', hC', hb'⟩ := hE.defect_jets
  have hU (i : Fin 2) := hS.state_free i
  -- the test times the rate of the magnitude
  have hρ : VanishCloseBandSumSymbol K 0 fun m p ↦ q m p * S.bandSumLogRate m p := by
    obtain ⟨A, hA, hj⟩ := hq.symbol.jets
    obtain ⟨B, hB, hr⟩ := hS.exists_logRate_jets
    refine ⟨fun m ↦ (hq.symbol.smooth m).mul ((contDiff_vanishCloseBandSumTime
      (hS.contDiff_magnitude m)).div (hS.contDiff_magnitude m) fun p ↦ (hS.magnitude_pos m p).ne'),
      fun m ↦ (hq.symbol.compact m).mul_right, fun m t y ξ hy ↦ ?_, 2 ^ 14 * (A * B), by positivity,
      fun m t n hn y ξ ↦ ?_⟩
    · rw [hq.symbol.exterior m t y ξ hy, zero_mul]
    · have h₀ : VanishCloseBandSumJets 0 A (fun w ↦ q m (t, w)) :=
        ⟨(hq.symbol.smooth m).comp (contDiff_const.prodMk contDiff_id), hA,
          fun r hr y ξ ↦ hj m t r hr y ξ⟩
      have h := (h₀.mul (hr m t)).bound n hn y ξ
      rwa [add_zero] at h
  obtain ⟨s₁, c₁, y₁⟩ := hq.profile hS hE.one_le θ₀ (hE.smooth i) hC
    (fun n hn θ k hk ↦ hb i n (hn.trans (by norm_num)) θ k hk) hq.symbol' fun m p hp ↦ Or.inr hp
  obtain ⟨s₂, c₂, y₂⟩ := hq.profile hS hE.one_le θ₀
    (φ := fun k θ ↦ iteratedLogDeriv 1 (fun k ↦ e i k θ) k) (hE.contDiffOn_partials i).1 hC
    (fun n hn θ k hk ↦ by
      change ‖iteratedLogDeriv n (iteratedLogDeriv 1 fun k ↦ e i k θ) k‖ ≤ _
      rw [iteratedLogDeriv_shift]
      exact hb i (n + 1) (by omega) θ k hk) hρ fun m p hp ↦ Or.inl (left_ne_zero_of_mul hp)
  obtain ⟨s₃, c₃, y₃⟩ := hq.defect hS hE.strip_pos θ₀ (hE.contDiffOn_defect hV i) hC'
    (fun n hn θ k hk ↦ hb' i n hn θ k hk)
  have hlim {f : ℕ → PT → ℝ} {G : ℕ → ℝ} (hG₀ : ∀ m, 0 < G m) (hG : Tendsto G atTop atTop)
      (hf : VanishCloseBandSumSymbol K 0 fun m p ↦ G m * f m p) :=
    tendsto_pairing_of_gain hS.isCompact hG₀ hG hf (hU j).1 (hU l).1 (hU j).2.1 (hU l).2.1 (hU j).2.2.1
      (hU l).2.2.1
  have hk : Tendsto (fun m ↦ (S.k (S.σ m))⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨S.tendsto_k.comp S.strictMono.tendsto_atTop,
      .of_forall fun m ↦ S.k_pos _⟩).inv_tendsto_nhdsGT_zero
  refine ⟨⟨fun m ↦ (s₁ m).add (s₂ m), fun m ↦ (c₁ m).add (c₂ m), ?_⟩, s₃, c₃,
    hlim (fun m ↦ inv_pos.mpr (S.k_pos _)) hk y₃⟩
  have h := (hlim (hq.gain_pos hE.one_le) hq.tendsto_gain y₁).add
    (hlim (hq.gain_pos hE.one_le) hq.tendsto_gain y₂)
  rw [add_zero] at h
  refine h.congr fun m ↦ ?_
  exact (vanishCloseBandSumPairing_symbol_add (s₁ m) (c₁ m) (s₂ m) (c₂ m) ((hU j).1 m) ((hU l).1 m)
    ((hU j).2.1 m) ((hU l).2.1 m)).symm

end VanishCloseHighGain

end GraphJoinFailureSequence
end NLW
