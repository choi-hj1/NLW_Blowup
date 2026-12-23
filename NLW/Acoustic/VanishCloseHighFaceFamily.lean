module

public import NLW.Acoustic.VanishCloseHighFaceCharts
public import NLW.Acoustic.VanishCloseHighFaceCoefficients
public import NLW.Acoustic.VanishCloseHighFaceParameters
public import NLW.Acoustic.VanishCloseHighFaceSymbol

import all NLW.Acoustic.GraphJoinSignedChartTransport
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseHighFaceBalance
import all NLW.Acoustic.VanishCloseHighFaceSymbol
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tests of the failure sequence in the compact chart

Section 8.7, for (8.13) on the face `k = ∞`: under the hypotheses `VanishCloseHighCoefficients`, a
symbol which is a fixed smooth function of the chart point at the members with small scale, and
vanishes near the points where the test vanishes nearby, is smooth and has order zero uniformly in
the member after cutoffs in time. The supports lie at large covectors, since the relative magnitude
is bounded below on them.

* `VanishCloseHighCoefficients`: the hypotheses on the coefficients: values of the symbols, smooth,
  symmetric, elliptic, with uniform spatial jets through order fourteen of their one-jet.
* `highTestAt`, `highChartPoint`: the test and the chart point of a member.
* `exists_highFamily`: smoothness and uniform jets.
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
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The hypotheses on the coefficients of the members: they are values of the symbols of the graph,
smooth, symmetric and elliptic with constant `κ`, and at positive times the spatial jets through
order fourteen of their one-jets are bounded by `M`. -/
structure VanishCloseHighCoefficients {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (M κ : ℝ) :
    Prop where
  symbols : S.VanishCloseHighSymbols L
  smooth_metric : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)
  smooth_drift : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))
  symmetric : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p
  elliptic : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤
    ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)
  jets : ∀ m t, 0 < t → ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n
    (fun x : Space ↦ highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m)) (t, x)) y‖ ≤ M

/-- The logarithmic rate of `N` at a member. -/
@[expose] def highRate (m : ℕ) (t : ℝ) : ℝ := δ / (Real.log (1 / S.k (S.σ m)) + δ * t)

/-- The test at a member and a time, cut off at the frequency `N m`. -/
@[expose] def highTestAt (c : ℝ) (f : RayR → ℝ) (N : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    Space × Space → ℝ :=
  vanishCloseHighProduct (vanishCloseFrequencyCutoff (N m)) f (S.highPhase m t)
    (c * S.highScale m t) (highRootAt (S.metric (S.σ m)) t)

/-- The chart point of a member at the reference frequency `r`. -/
@[expose] def highChartPoint (N : ℕ → ℝ) (m : ℕ) (t r : ℝ) (w : Space × Space) : HighChart :=
  highChartAt (S.metric (S.σ m)) (S.drift (S.σ m)) (S.highPhase m t) (S.highScale m t) (N m)
    (S.highRate m t) r t w

variable {S}

theorem highPhase_mem (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
    (m : ℕ) (t : ℝ) : S.highPhase m t ∈ torusPhaseSet := by
  have hz (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : z.im ^ 2 + z.re ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm] at hz
    have hv := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at hv
    linarith only [hv]
  have h := graph_join_large_rebased_phase_mem rate L₁ L₂ (S.s (S.σ m)) t
  exact ⟨hz _ h.1, hz _ h.2⟩

private theorem quad_le {b : Fin 3 → Fin 3 → ℝ} {M : ℝ} (hb : ∀ i j, |b i j| ≤ M) (x : Space) :
    HighChart.quad b x ≤ 3 * M * ‖x‖ ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 0)
  have h (i j : Fin 3) : b i j * (x i * x j) ≤ M * ((x i ^ 2 + x j ^ 2) / 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hb i j) ?_ (abs_nonneg _) hM
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j).trans_eq ?_
  rw [hn]
  simp only [Fin.sum_univ_three]
  ring

variable {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {M κ : ℝ}

/-- The one-jet of the coefficients is bounded by `M` at positive times. -/
theorem VanishCloseHighCoefficients.norm_coeff_le (hL : S.VanishCloseHighCoefficients L M κ) (m : ℕ)
    {t : ℝ} (ht : 0 < t) (y : Space) :
    ‖highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m)) (t, y)‖ ≤ M := by
  have h := hL.jets m t ht 0 (Nat.zero_le _) y
  rwa [norm_iteratedFDeriv_zero] at h

/-- At positive times the root of the metric is at most `√(1 + 3 M) ⟨ξ⟩`. -/
theorem VanishCloseHighCoefficients.root_le (hL : S.VanishCloseHighCoefficients L M κ) (m : ℕ)
    {t : ℝ} (ht : 0 < t) (w : Space × Space) :
    highRootAt (S.metric (S.σ m)) t w ≤ √(1 + 3 * M) * J w.2 := by
  have hc := hL.norm_coeff_le m ht w.1
  have hb (i j : Fin 3) : |S.metric (S.σ m) i j (t, w.1)| ≤ M :=
    ((norm_le_pi_norm (fun j ↦ S.metric (S.σ m) i j (t, w.1)) j).trans (norm_le_pi_norm
      (fun i j ↦ S.metric (S.σ m) i j (t, w.1)) i)).trans ((norm_fst_le _).trans hc)
  have hM : 0 ≤ M := (norm_nonneg _).trans hc
  unfold highRootAt japaneseBracket
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h := quad_le hb w.2
  nlinarith only [h, hM, sq_nonneg ‖w.2‖]

/-- The radicand of the root is positive, for an elliptic metric (`κ > 0`). -/
theorem VanishCloseHighCoefficients.radicand_pos (hL : S.VanishCloseHighCoefficients L M κ)
    (hκ : 0 < κ) (m : ℕ) (t : ℝ) (w : Space × Space) :
    0 < 1 + HighChart.quad (fun i j ↦ S.metric (S.σ m) i j (t, w.1)) w.2 :=
  add_pos_of_pos_of_nonneg one_pos ((by positivity : 0 ≤ κ * ‖w.2‖ ^ 2).trans
    (hL.elliptic m (t, w.1) w.2))

/-- Small scale: the logarithm is large, and the test is zero at covectors which are not large. -/
@[expose] def highSmall (δ c r₀ M : ℝ) : ℝ :=
  min (Real.exp (-max 1 δ)) (r₀ / (4 * c * √(1 + 3 * M)))

theorem highSmall_pos {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hM : 0 ≤ M) :
    0 < highSmall δ c r₀ M :=
  lt_min (Real.exp_pos _) (by
    have := Real.sqrt_pos.mpr (by positivity : 0 < 1 + 3 * M)
    positivity)

private theorem log_ge (m : ℕ) {c r₀ : ℝ} (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) :
    max 1 δ ≤ Real.log (1 / S.k (S.σ m)) := by
  rw [one_div, Real.log_inv]
  have h := Real.log_le_log (S.k_pos _) (hm.trans (min_le_left _ _))
  rw [Real.log_exp] at h
  linarith only [h]

theorem highRate_mem (hδ : 0 < δ) (m : ℕ) {c r₀ : ℝ} (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M)
    {t : ℝ} (ht : 0 ≤ t) : S.highRate m t ∈ Icc (0 : ℝ) 1 := by
  have h := S.log_ge m hm
  have h₁ : δ ≤ Real.log (1 / S.k (S.σ m)) + δ * t :=
    ((le_max_right 1 δ).trans h).trans (le_add_of_nonneg_right (mul_nonneg hδ.le ht))
  exact ⟨div_nonneg hδ.le (hδ.le.trans h₁), (div_le_one (hδ.trans_le h₁)).mpr h₁⟩

/-- The scale of the relative magnitude decays at the rate `δ + ν`. -/
theorem hasDerivAt_highScale (hδ : 0 < δ) (m : ℕ) {c r₀ : ℝ}
    (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (S.highScale m) ((-δ - S.highRate m t) * S.highScale m t) t := by
  have hl : 1 ≤ Real.log (1 / S.k (S.σ m)) := (le_max_left 1 δ).trans (S.log_ge m hm)
  have hne : 0 < Real.log (1 / S.k (S.σ m)) + δ * t := by positivity
  have hH : HasDerivAt (S.bandScale m) (-δ * S.bandScale m t) t := by
    have h := ((((hasDerivAt_id t).const_mul (-δ)).exp).const_mul (S.k (S.σ m)))
    refine h.congr_deriv ?_
    change S.k (S.σ m) * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (S.k (S.σ m) * Real.exp (-δ * t))
    ring
  have hq := hH.div (((hasDerivAt_id t).const_mul δ).const_add (Real.log (1 / S.k (S.σ m)))) hne.ne'
  have he : S.highScale m =ᶠ[𝓝 t] fun t ↦ S.bandScale m t /
      (Real.log (1 / S.k (S.σ m)) + δ * t) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (S.highScale_eq hδ hl hs.le).1
  refine (hq.congr_of_eventuallyEq he).congr_deriv ?_
  rw [he.eq_of_nhds, highRate]
  simp only [id_eq]
  field_simp

/-- The chart point is smooth in the time, the position and the covector, at a fixed reference
frequency. -/
private theorem contDiffAt_highChartPoint (hL : S.VanishCloseHighCoefficients L M κ) (hδ : 0 < δ)
    {c r₀ : ℝ} (m : ℕ) (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) {N : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    {p : PT} (ht : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun p : PT ↦ S.highChartPoint N m p.1 r (p.2.1, r⁻¹ • p.2.2)) p := by
  have hb := hL.smooth_metric m
  have hB := hL.smooth_drift m
  have hl := S.log_ge m hm
  have hz : ContDiff ℝ ∞ fun p : PT ↦ (p.1, p.2.1) := contDiff_fst.prodMk contDiff_snd.fst
  have hco : ContDiff ℝ ∞ (highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m))) := by
    have hDb (i j : Fin 3) := (hb i j).fderiv_right (m := ∞) (by simp)
    exact (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hb i j).prodMk
      ((contDiff_pi.mpr fun k ↦ contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
        (hDb i j).clm_apply contDiff_const).prodMk ((contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
          (hDb i j).clm_apply contDiff_const).prodMk (hB.prodMk (contDiff_pi.mpr fun k ↦
            (hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))))
  have hθ : ContDiff ℝ ∞ (S.highPhase m) :=
    graphJoinChartPhaseCLM.contDiff.comp (contDiff_fst.comp (S.contDiff_bandPhase m))
  have hh : ContDiffAt ℝ ∞ (fun p : PT ↦ S.highScale m p.1) p :=
    (S.contDiffAt_highScale hδ (hm.trans ((min_le_left _ _).trans (Real.exp_le_exp.mpr
      (neg_le_neg (le_max_left 1 δ))))) ht).comp p contDiffAt_fst
  have hν : ContDiffAt ℝ ∞ (fun p : PT ↦ S.highRate m p.1) p := by
    have hne : 0 < Real.log (1 / S.k (S.σ m)) + δ * p.1 := by
      have := one_pos.trans_le ((le_max_left 1 δ).trans hl)
      positivity
    exact contDiffAt_const.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)) hne.ne'
  have hd : 1 + S.highScale m p.1 * r ≠ 0 := by
    have := (S.highScale_pos m p.1).le
    positivity
  exact ((hco.comp hz).contDiffAt).prodMk (((hθ.comp contDiff_fst).contDiffAt.prodMk
    (contDiffAt_snd.fst.prodMk (((hh.mul contDiffAt_const).div (contDiffAt_const.add
      (hh.mul contDiffAt_const)) hd).prodMk (contDiffAt_const.prodMk hν)))).prodMk
        ((contDiffAt_snd.snd.const_smul _).prodMk contDiffAt_const))

/-- Near each point at a positive time the test is zero, or the covector is large and the relative
magnitude is bounded below. -/
theorem VanishCloseHighCoefficients.test_cases (hL : S.VanishCloseHighCoefficients L M κ)
    (hδ : 0 < δ) {c r₀ R₁ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) {f : RayR → ℝ}
    (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0)
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) (N : ℕ → ℝ) (m : ℕ)
    (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) {p : PT} (ht : 0 < p.1) :
    (∀ᶠ p' : PT in 𝓝 p, S.highTestAt c f N m p'.1 p'.2 = 0) ∨
      (p.2.1 ∈ closedBall (0 : Space) R₁ ∧ 1 ≤ ‖p.2.2‖ ∧
        r₀ ≤ c * S.highScale m p.1 * √(1 + 3 * M) * J p.2.2) := by
  have hz {p' : PT} (h : f (S.highPhase m p'.1, p'.2.1, c * S.highScale m p'.1 *
      highRootAt (S.metric (S.σ m)) p'.1 p'.2 / (1 + c * S.highScale m p'.1 *
        highRootAt (S.metric (S.σ m)) p'.1 p'.2), ‖p'.2.2‖⁻¹ • p'.2.2) = 0) :
      S.highTestAt c f N m p'.1 p'.2 = 0 := by
    change _ * f _ = 0
    rw [h, mul_zero]
  by_cases hy : p.2.1 ∈ closedBall (0 : Space) R₁
  swap
  · left
    filter_upwards [continuous_snd.fst.continuousAt.eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds hy)] with p' hp'
    exact hz (hfy _ hp')
  have hΛ : Continuous fun p : PT ↦ highRootAt (S.metric (S.σ m)) p.1 p.2 := by
    unfold highRootAt HighChart.quad
    have hb (i j : Fin 3) : Continuous fun p : PT ↦ S.metric (S.σ m) i j (p.1, p.2.1) :=
      (hL.smooth_metric m i j).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
    fun_prop
  have hΛ₀ (p : PT) : 0 ≤ highRootAt (S.metric (S.σ m)) p.1 p.2 := Real.sqrt_nonneg _
  have ha : Continuous fun p : PT ↦ c * S.highScale m p.1 *
      highRootAt (S.metric (S.σ m)) p.1 p.2 :=
    (continuous_const.mul ((S.continuous_highScale m).comp continuous_fst)).mul hΛ
  have ha₀ (p : PT) : 0 ≤ c * S.highScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2 :=
    mul_nonneg (mul_nonneg hc.le (S.highScale_pos m p.1).le) (hΛ₀ p)
  rcases lt_or_ge (c * S.highScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2 /
    (1 + c * S.highScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2)) r₀ with hr | hr
  · left
    have hq := ha.div (continuous_const.add ha) fun p ↦ (by linarith only [ha₀ p] : 0 < 1 +
      c * S.highScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2).ne'
    filter_upwards [hq.continuousAt.eventually (gt_mem_nhds hr)] with p' hp'
    exact hz (hfr _ hp')
  · right
    have h₁ := hr.trans (div_le_self (ha₀ p) (le_add_of_nonneg_right (ha₀ p)))
    have hΛ₁ := hL.root_le m ht p.2
    have hh := S.highScale_pos m p.1
    have hM : 0 ≤ M := (norm_nonneg _).trans (hL.norm_coeff_le m ht 0)
    have hs := Real.sqrt_pos.mpr (by positivity : 0 < 1 + 3 * M)
    have h₂ : r₀ ≤ c * S.highScale m p.1 * √(1 + 3 * M) * J p.2.2 := by
      refine h₁.trans ((mul_le_mul_of_nonneg_left hΛ₁ (by positivity)).trans_eq ?_)
      ring
    refine ⟨hy, ?_, h₂⟩
    have hk : S.highScale m p.1 ≤ r₀ / (4 * c * √(1 + 3 * M)) :=
      (S.highScale_le hδ.le m ht.le).trans (hm.trans (min_le_right _ _))
    have h₃ : c * S.highScale m p.1 * √(1 + 3 * M) ≤ r₀ / 4 := by
      rw [le_div_iff₀ (by positivity)] at hk
      linarith only [hk]
    have hJ := japaneseBracket_pos p.2.2
    have h₄ : 4 ≤ J p.2.2 := by
      have h := h₂.trans (mul_le_mul_of_nonneg_right h₃ hJ.le)
      by_contra! hlt
      nlinarith only [h, hlt, hr₀]
    have h₅ := japaneseBracket_le_one_add_norm p.2.2
    linarith only [h₄, h₅]

/-- Section 8.7, for (8.13) on the face `k = ∞`: a symbol which is a fixed function of the chart
point, and is zero near the points where the test is zero nearby, is smooth and has order zero
uniformly in the member. It is cut off in time, and set to zero at the members with a large scale.
-/
theorem VanishCloseHighCoefficients.exists_highFamily (hL : S.VanishCloseHighCoefficients L M κ)
    (hδ : 0 < δ) (hκ : 0 < κ) {c r₀ R₁ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) {f : RayR → ℝ}
    (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0)
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) {N : ℕ → ℝ}
    (hN : ∀ m, 1 ≤ N m) {Ψ : HighChart → ℝ}
    (hΨ : ∀ x ∈ highChartRegular c, ContDiffAt ℝ ∞ Ψ x) {Q : ℕ → PT → ℝ}
    (hQ : ∀ m, S.k (S.σ m) ≤ highSmall δ c r₀ M → ∀ t, 0 < t → ∀ r, 0 < r → ∀ w : Space × Space,
      w.2 ≠ 0 → Q m (t, w.1, r • w.2) = Ψ (S.highChartPoint N m t r w))
    (hQ₀ : ∀ m, S.k (S.σ m) ≤ highSmall δ c r₀ M → ∀ p : PT, 0 < p.1 →
      (∀ᶠ p' : PT in 𝓝 p, S.highTestAt c f N m p'.1 p'.2 = 0) → ∀ᶠ p' : PT in 𝓝 p, Q m p' = 0)
    {χ : ℕ → ℝ → ℝ} (hχs : ∀ m, ContDiff ℝ ∞ (χ m)) (hχ : ∀ m, tsupport (χ m) ⊆ Ioi (0 : ℝ))
    (hχ₁ : ∀ m t, |χ m t| ≤ 1) (hχk : ∀ m, highSmall δ c r₀ M < S.k (S.σ m) → χ m = 0) :
    VanishCloseHighSlices (closedBall (0 : Space) R₁) (fun m p ↦ χ m p.1 * Q m p) ∧
      ∀ m, ContDiff ℝ ∞ fun p : PT ↦ χ m p.1 * Q m p := by
  have hreg : highParameters R₁ M κ ⊆ highChartRegular c := highParameters_subset hκ hc
  -- the two cases near a point
  have hcases (m : ℕ) (p : PT) : (∀ᶠ p' : PT in 𝓝 p, χ m p'.1 * Q m p' = 0) ∨
      (S.k (S.σ m) ≤ highSmall δ c r₀ M ∧ 0 < p.1 ∧ p.2.1 ∈ closedBall (0 : Space) R₁ ∧
        1 ≤ ‖p.2.2‖) := by
    rcases lt_or_ge (highSmall δ c r₀ M) (S.k (S.σ m)) with hm | hm
    · left
      exact .of_forall fun p' ↦ by rw [hχk m hm, Pi.zero_apply, zero_mul]
    by_cases ht : p.1 ∈ tsupport (χ m)
    swap
    · left
      filter_upwards [continuous_fst.continuousAt.eventually
        ((isClosed_tsupport (χ m)).isOpen_compl.mem_nhds ht)] with p' hp'
      rw [image_eq_zero_of_notMem_tsupport hp', zero_mul]
    have ht₀ : 0 < p.1 := hχ m ht
    rcases hL.test_cases hδ hc hr₀ hfr hfy N m hm ht₀ with h | h
    · left
      filter_upwards [hQ₀ m hm p ht₀ h] with p' hp'
      rw [hp', mul_zero]
    · exact .inr ⟨hm, ht₀, h.1, h.2.1⟩
  have hmem (m : ℕ) (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) {t : ℝ} (ht : 0 < t) {y ξ : Space}
      (hy : y ∈ closedBall (0 : Space) R₁) (hξ : 1 ≤ ‖ξ‖) :
      S.highChartPoint N m t (J ξ) (y, (J ξ)⁻¹ • ξ) ∈ highParameters R₁ M κ :=
    highChartAt_mem (S.highScale_pos m t) (hN m) (highRate_mem hδ m hm ht.le)
      (S.highPhase_mem m t) hy hξ
      (hL.norm_coeff_le m ht y) (hL.elliptic m (t, y))
  have hlocal (m : ℕ) (hm : S.k (S.σ m) ≤ highSmall δ c r₀ M) {p : PT} (ht : 0 < p.1)
      (hξ : 1 ≤ ‖p.2.2‖) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ p' : PT in 𝓝 p, Q m p' = Ψ (S.highChartPoint N m p'.1 r (p'.2.1, r⁻¹ • p'.2.2)) := by
    have hne : p.2.2 ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hξ)
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds ht),
      continuous_snd.snd.continuousAt.eventually (isOpen_ne.mem_nhds hne)] with p' ht' hξ'
    have h := hQ m hm p'.1 ht' r hr (p'.2.1, r⁻¹ • p'.2.2)
      (smul_ne_zero (inv_ne_zero hr.ne') hξ')
    simp only [smul_inv_smul₀ hr.ne'] at h
    exact h
  have hsmooth (m : ℕ) : ContDiff ℝ ∞ fun p : PT ↦ χ m p.1 * Q m p := by
    refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
    rcases hcases m p with h | ⟨hm, ht, hy, hξ⟩
    · exact contDiffAt_const.congr_of_eventuallyEq h
    · have hJ := japaneseBracket_pos p.2.2
      have hP := contDiffAt_highChartPoint hL hδ m hm (N := N) hJ ht
      have hQp := ((hΨ _ (hreg (hmem m hm ht hy hξ))).comp p hP).congr_of_eventuallyEq
        (hlocal m hm ht hξ hJ)
      exact ((hχs m).comp contDiff_fst).contDiffAt.mul hQp
  refine ⟨?_, hsmooth⟩
  let A := {q : ℕ × PT // S.k (S.σ q.1) ≤ highSmall δ c r₀ M ∧ 0 < q.2.1 ∧
    q.2.2.1 ∈ closedBall (0 : Space) R₁ ∧ 1 ≤ ‖q.2.2.2‖}
  let y (a : A) : Space := a.1.2.2.1
  let ξ (a : A) : Space := a.1.2.2.2
  let G (a : A) (x : Space × Space) : HighChart := S.highChartPoint N a.1.1 a.1.2.1 (J (ξ a)) x
  have hy (a : A) : y a ∈ closedBall (0 : Space) R₁ := a.2.2.2.1
  have hGm (a : A) : G a (highDilatedPoint y ξ a) ∈ highParameters R₁ M κ :=
    hmem a.1.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  have hsl (a : A) : ContDiff ℝ ∞ fun x : Space ↦
      highCoeffAt (S.metric (S.σ a.1.1)) (S.drift (S.σ a.1.1)) (a.1.2.1, x) := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    have h := (contDiffAt_highChartPoint hL hδ a.1.1 a.2.1 (N := N)
      one_pos (p := (a.1.2.1, x, 0)) a.2.2.1).fst
    exact h.comp x (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hG : LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ) G G :=
    (highJet_field hsl (D := M) fun a ↦ hL.jets a.1.1 a.1.2.1 a.2.2.1).prodMk
      (((highJet_const isCompact_torusPhaseSet fun a ↦ (hGm a).2.2.1.1).prodMk
        ((highJet_position hy).prodMk ((highJet_const hI fun a ↦ (hGm a).2.2.1.2.2.1).prodMk
          ((highJet_const hI fun a ↦ (hGm a).2.2.1.2.2.2.1).prodMk
            (highJet_const hI fun a ↦ (hGm a).2.2.1.2.2.2.2))))).prodMk
        ((highJet_covector hy).prodMk (highJet_const hI fun a ↦
          ⟨inv_nonneg.mpr (japaneseBracket_pos (ξ a)).le,
            inv_le_one_of_one_le₀ (one_le_japaneseBracket _)⟩)))
  refine .of_charts (fun m ↦ (hsmooth m).continuous.measurable) (fun m t y' ξ' hy' ↦ ?_)
    (isOpen_highChartRegular c) (isCompact_highParameters R₁ M κ) hreg hΨ hG (fun a ↦ ?_) hGm
    (c := fun a ↦ χ a.1.1 a.1.2.1) (fun a ↦ hχ₁ _ _) fun m t y' ξ' ↦ ?_
  · rcases hcases m (t, y', ξ') with h | h
    · exact h.self_of_nhds
    · exact absurd h.2.2.1 hy'
  · exact ((hsl a).comp contDiff_fst).contDiffAt.prodMk ((contDiffAt_const.prodMk
      (contDiffAt_fst.prodMk contDiffAt_const)).prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  · have hJ := japaneseBracket_pos ξ'
    have hD : ContinuousAt (fun x : Space × Space ↦ (t, x.1, J ξ' • x.2)) (y', (J ξ')⁻¹ • ξ') :=
      (continuous_const.prodMk (continuous_fst.prodMk
        (continuous_snd.fun_const_smul _))).continuousAt
    have hD₀ : (t, y', J ξ' • (J ξ')⁻¹ • ξ') = (t, y', ξ') := by rw [smul_inv_smul₀ hJ.ne']
    rcases hcases m (t, y', ξ') with h | ⟨hm, ht, hy', hξ'⟩
    · right
      rw [← hD₀] at h
      exact hD.eventually h
    · left
      refine ⟨⟨(m, t, y', ξ'), hm, ht, hy', hξ'⟩, rfl, rfl, ?_⟩
      have h := hlocal m hm (p := (t, y', ξ')) ht hξ' hJ
      rw [← hD₀] at h
      filter_upwards [hD.eventually h] with x hx
      change χ m t * Q m (t, x.1, J ξ' • x.2) = χ m t * Ψ (S.highChartPoint N m t (J ξ') x)
      rw [hx]
      simp only [inv_smul_smul₀ hJ.ne']

end GraphJoinFailureSequence

end NLW
