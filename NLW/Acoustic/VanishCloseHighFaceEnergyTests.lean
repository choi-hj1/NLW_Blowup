module

public import NLW.Acoustic.VanishCloseHighFaceEnergyCorrection
public import NLW.Acoustic.VanishCloseHighFaceEnergyTime
public import NLW.Acoustic.VanishCloseHighFaceWindow

import all NLW.Acoustic.VanishCloseHighFaceActual
import all NLW.Acoustic.VanishCloseHighFaceBalance
import all NLW.Acoustic.VanishCloseHighFaceEnergyTime
import all NLW.Acoustic.VanishCloseHighFaceFamily
import all NLW.Acoustic.VanishCloseHighFaceWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The tests in the region `l > 10`

Section 8.8, Lemma 8.13: a slow test supported in `l > 10`, at the members of the failure sequence.
Here `l = a_p k / |log h|` is the relative frequency `k̂` of the paper, so in the region the
frequency satisfies `a_p k ≥ 10 |log h|`, and it tends to infinity uniformly.

* `GraphJoinFailureSequence.highLarge_of_test`: the frequencies where a test is not zero nearby.
* `GraphJoinFailureSequence.highCut_gain`: the tests have the properties used for the energy identity.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "J" => japaneseBracket

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ : ℝ}

/-- Section 8.8, Lemma 8.13: near a point at a positive time a test supported in `l ≥ 10` is zero,
or the frequency is at least `10 |log h| / c`, where `c` is the factor between the slot and the
relative magnitude in radian covectors. -/
theorem highLarge_of_test (hL : S.VanishCloseHighCoefficients L M κ) (hδ : 0 < δ) {c r₀ : ℝ} (hc : 0 < c)
    (hr₀ : 10 / 11 ≤ r₀) {f : RayR → ℝ} (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0) (N : ℕ → ℝ) (m : ℕ)
    (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) {p : PT} (ht : 0 < p.1) :
    (∀ᶠ p' : PT in 𝓝 p, S.highTestAt c f N m p'.1 p'.2 = 0) ∨
      10 * Real.log (1 / S.bandScale m p.1) ≤ c * S.bandSumMagnitude m p := by
  let x (p : PT) : ℝ := c * S.highScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2
  have hΛ : Continuous fun p : PT ↦ highRootAt (S.metric (S.σ m)) p.1 p.2 := by
    unfold highRootAt HighChart.quad
    have hb (i j : Fin 3) : Continuous fun p : PT ↦ S.metric (S.σ m) i j (p.1, p.2.1) :=
      (hL.smooth_metric m i j).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
    fun_prop
  have hx : Continuous x :=
    (continuous_const.mul ((S.continuous_highScale m).comp continuous_fst)).mul hΛ
  have hx₀ (p : PT) : 0 ≤ x p :=
    mul_nonneg (mul_nonneg hc.le (S.highScale_pos m p.1).le) (Real.sqrt_nonneg _)
  rcases lt_or_ge (x p) 10 with h | h
  · left
    filter_upwards [hx.continuousAt.eventually (gt_mem_nhds h)] with p' hp'
    change _ * f (_, _, x p' / (1 + x p'), _) = 0
    rw [hfr _ ?_, mul_zero]
    refine lt_of_lt_of_le ?_ hr₀
    rw [div_lt_div_iff₀ (by linarith only [hx₀ p']) (by norm_num)]
    linarith only [hp']
  · right
    have hl₁ : 1 ≤ Real.log (1 / S.k (S.σ m)) := (le_max_left 1 δ).trans (S.log_ge m hm)
    obtain ⟨hsc, hle⟩ := S.highScale_eq hδ hl₁ ht.le
    have hlog : Real.log (1 / S.bandScale m p.1) = Real.log (1 / S.k (S.σ m)) + δ * p.1 := by
      have h₀ := S.k_pos (S.σ m)
      change Real.log (1 / (S.k (S.σ m) * Real.exp (-δ * p.1))) = _
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul h₀.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    have hd : 0 < Real.log (1 / S.k (S.σ m)) + δ * p.1 := by positivity
    have hroot : highRootAt (S.metric (S.σ m)) p.1 p.2 = S.bandSumRoot m p :=
      (vanishCloseRootSymbol_eq (b := S.metric (S.σ m)) p).symm
    rw [hlog, bandSumMagnitude_eq]
    change 10 ≤ c * S.highScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2 at h
    rw [hsc, hroot] at h
    have h' := mul_le_mul_of_nonneg_right h hd.le
    refine h'.trans_eq ?_
    field_simp

section Gain

variable (hL : S.VanishCloseHighCoefficients L M κ) (hδ : 0 < δ) (hκ : 0 < κ) {c r₀ : ℝ}
  (hc : 0 < c) (hr₀ : 10 / 11 ≤ r₀) {f : RayR → ℝ} (hf : VanishCloseHighTest ho r₀ f)
  {χ : ℕ → ℝ → ℝ} {T : ℕ → ℝ} (hT : S.VanishCloseHighCutoffs (highSmall δ c r₀ M) χ T)

/-- The cutoff in time `χ` times the time derivative of the test with the frequency cutoff. It is
the derivative of `highCutTest` only where `χ` is locally one, as at the times of the members. -/
@[expose] def highCutTime (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
    (c : ℝ) (f : RayR → ℝ) (χ : ℕ → ℝ → ℝ) (T : ℕ → ℝ) (m : ℕ) (p : PT) : ℝ :=
  χ m p.1 * S.highTimeSym c f (fun m ↦ 2 * T m) m p

/-- The lower bound of the frequencies in the support of the tests. -/
@[expose] def highFloor (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
    (c k₀ : ℝ) (m : ℕ) : ℝ := max (k₀ + 1) (10 * Real.log (1 / S.k (S.σ m)) / c)

include hf in
/-- The tests vanish outside the ball and at frequencies above twice the cutoff frequency. -/
private theorem testAt_eq_zero {R : ℝ} (hR : 0 < R) (N : ℕ → ℝ) {m : ℕ} (hN : N m = R)
    {w : Space × Space} (hw : w ∉ closedBall (0 : Space) (outer + 1) ×ˢ closedBall (0 : Space) (2 * R))
    (s : ℝ) : S.highTestAt c f N m s w = 0 := by
  let q : RayR := (S.highPhase m s, w.1, c * S.highScale m s *
    highRootAt (S.metric (S.σ m)) s w / (1 + c * S.highScale m s *
      highRootAt (S.metric (S.σ m)) s w), ‖w.2‖⁻¹ • w.2)
  have he : S.highTestAt c f N m s w = vanishCloseFrequencyCutoff R w.2 * f q := by
    rw [← hN]
    rfl
  rw [he]
  by_cases hy : w.1 ∈ closedBall (0 : Space) (outer + 1)
  swap
  · rw [hf.ball q hy, mul_zero]
  have hξ : w.2 ∉ closedBall (0 : Space) (2 * R) := fun h ↦ hw ⟨hy, h⟩
  have h := not_le.mp (mt mem_closedBall_zero_iff.mpr hξ)
  have h' : 3 * R ^ 2 ≤ ‖w.2‖ ^ 2 := by
    have h₁ := pow_le_pow_left₀ (by positivity) h.le 2
    have h₂ : (2 * R) ^ 2 = 4 * R ^ 2 := by ring
    linarith only [h₁, h₂, sq_nonneg R]
  rw [vanishCloseFrequencyCutoff_zero hR h', zero_mul]

include hf hT in
private theorem cutTime_compact (m : ℕ) : HasCompactSupport (S.highCutTime c f χ T m) := by
  have hT₀ : 0 < 2 * T m := by linarith only [hT.one_le m]
  refine HasCompactSupport.intro ((hT.compact m).isCompact.prod
    ((isCompact_closedBall (0 : Space) (outer + 1)).prod
      (isCompact_closedBall (0 : Space) (2 * (2 * T m))))) fun p hp ↦ ?_
  have he : S.highCutTime c f χ T m p =
      χ m p.1 * deriv (fun s ↦ S.highTestAt c f (fun m ↦ 2 * T m) m s p.2) p.1 := rfl
  rw [he]
  by_cases ht : p.1 ∈ tsupport (χ m)
  swap
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have hz : (fun s ↦ S.highTestAt c f (fun m ↦ 2 * T m) m s p.2) = fun _ ↦ 0 :=
    funext fun s ↦ testAt_eq_zero hf hT₀ (fun m ↦ 2 * T m) rfl (fun h ↦ hp ⟨ht, h⟩) s
  rw [hz, deriv_const, mul_zero]

include hL hδ hκ hc hr₀ hf hT

/-- Section 8.8, Lemma 8.13: the tests supported in `l ≥ 10`, at the members, with the cutoffs in
time and frequency, have order zero, as have the functions `highCutTime` (`χ` times the derivative
of the frequency-cut test), and are supported at frequencies `k ≥ 10 |log h| / c`. The time cutoffs
are zero at the members with a small logarithm. -/
theorem highCut_gain {K : Set Space} (hK : closedBall (0 : Space) (outer + 1) ⊆ K) {k₀ : ℝ}
    (hlog : ∀ m, Real.log (1 / S.k (S.σ m)) < 3 * c * √(1 + 3 * M) / r₀ → χ m = 0)
    (hlog' : ∀ m, Real.log (1 / S.k (S.σ m)) < c * (k₀ + 1) / 10 → χ m = 0) :
    S.VanishCloseHighGain K c k₀ (S.highFloor c k₀) (S.highCutTest c f χ T) (S.highCutTime c f χ T) := by
  have hr₁ : 0 < r₀ := lt_of_lt_of_le (by norm_num) hr₀
  have hN (m : ℕ) : 1 ≤ 2 * T m := by linarith only [hT.one_le m]
  obtain ⟨h₁, h₁s⟩ := cutTest_slices hL hδ hκ hc hr₁ hf hT
  obtain ⟨h₂, h₂s⟩ := exists_highTime_slices hL hδ hκ hc hr₁ hf.smooth hf.radius hf.ball hN hT.smooth
    hT.positive hT.bounded hT.small
  have hmono {q : ℕ → PT → ℝ} (h : VanishCloseBandSumSymbol (closedBall (0 : Space) (outer + 1)) 0 q) :
      VanishCloseBandSumSymbol K 0 q :=
    ⟨h.smooth, h.compact, fun n t y ξ hy ↦ h.exterior n t y ξ fun hy' ↦ hy (hK hy'), h.jets⟩
  have hltop : Tendsto (fun m ↦ Real.log (1 / S.k (S.σ m))) atTop atTop :=
    (S.tendsto_bandLog one_pos).congr fun m ↦ div_one _
  refine ⟨hmono (h₁.symbol h₁s fun m ↦ cutTest_compact hf hT m),
    hmono (h₂.symbol h₂s fun m ↦ cutTime_compact hf hT m),
    cutTest_low hL hδ hc hr₁ hf hT hlog, fun m ↦ le_max_left _ _, ?_, ?_, fun m t w h ↦ ?_⟩
  · exact tendsto_atTop_mono (fun m ↦ le_max_right _ _)
      ((hltop.const_mul_atTop (by norm_num)).atTop_div_const hc)
  · filter_upwards [hT.one] with m hm t ht w
    have h := hm t ht
    have hd : HasDerivAt (fun s ↦ S.highCutTest c f χ T m (s, w))
        (deriv (fun s ↦ S.highCutTest c f χ T m (s, w)) t) t :=
      ((((h₁s m).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t).hasDerivAt
    refine hd.congr_deriv ?_
    have he : (fun s ↦ S.highCutTest c f χ T m (s, w)) =ᶠ[𝓝 t]
        fun s ↦ S.highTestAt c f (fun m ↦ 2 * T m) m s w := by
      filter_upwards [h] with s hs
      change χ m s * _ = _
      rw [hs, one_mul]
    rw [he.deriv_eq]
    change _ = χ m t * deriv (fun s ↦ S.highTestAt c f (fun m ↦ 2 * T m) m s w) t
    rw [h.eq_of_nhds, one_mul]
  · have hχ₀ : χ m t ≠ 0 := by
      rcases h with h | h
      · exact left_ne_zero_of_mul h
      · exact left_ne_zero_of_mul h
    have ht : 0 < t := hT.positive m (subset_tsupport _ hχ₀)
    have hm : S.k (S.σ m) ≤ highSmall δ c r₀ M := by
      by_contra! hlt
      exact hχ₀ (by rw [hT.small m hlt, Pi.zero_apply])
    have hl : c * (k₀ + 1) / 10 ≤ Real.log (1 / S.k (S.σ m)) := by
      by_contra! hlt
      exact hχ₀ (by rw [hlog' m hlt, Pi.zero_apply])
    have hkey : 10 * Real.log (1 / S.bandScale m t) ≤ c * S.bandSumMagnitude m (t, w) := by
      rcases highLarge_of_test hL hδ hc hr₀ hf.radius (fun m ↦ 2 * T m) m hm (p := (t, w)) ht with hz | hz
      · exfalso
        rcases h with h | h
        · exact right_ne_zero_of_mul h hz.self_of_nhds
        · exact right_ne_zero_of_mul h (germ_zero hz).self_of_nhds.2.2
      · exact hz
    have hk1 : S.k (S.σ m) ≤ 1 := hm.trans ((min_le_left _ _).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 δ)))))
    have hle : Real.log (1 / S.k (S.σ m)) ≤ Real.log (1 / S.bandScale m t) := by
      have hH : S.bandScale m t ≤ S.k (S.σ m) := (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht.le).2
      exact Real.log_le_log (one_div_pos.mpr (S.k_pos _))
        (one_div_le_one_div_of_le (mul_pos (S.k_pos _) (Real.exp_pos _)) hH)
    refine ⟨ht, hk1, max_le ?_ ?_, hkey⟩
    · have h₃ : c * (k₀ + 1) ≤ c * S.bandSumMagnitude m (t, w) := by linarith only [hl, hle, hkey]
      exact le_of_mul_le_mul_left h₃ hc
    · rw [div_le_iff₀ hc]
      linarith only [hle, hkey]

end Gain

end GraphJoinFailureSequence

end NLW
