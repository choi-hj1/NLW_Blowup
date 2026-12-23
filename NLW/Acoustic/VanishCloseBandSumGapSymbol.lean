module

public import NLW.Acoustic.VanishCloseBandSumDilate
public import NLW.Acoustic.VanishCloseBandSumGapForms
public import NLW.Acoustic.VanishCloseBandSumGenerators

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Scalar.NarrowGapSymbolJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sums over gaps as symbols of the failure sequence

Section 8.9, proof of Lemma 8.14: the sums over the gaps `n_j ≤ b_* N` (in the paper `a_p k_j ≤ 10
l₀ |log h|`) with coefficients at the frequency `k` of the metric and at the rapid phase are symbols
of order `1 / 50` for the actual members, and of order `-24 / 25` with one factor `H`, under the
bounds on the weights, the payload and the factor stated in `regular_gap`.

* `contDiffAt_vanishCloseGapSum`: smoothness across the edges of the gaps.
* `GraphJoinFailureSequence.VanishCloseBandSumFactor`: admissible slowly varying factors.
* `GraphJoinFailureSequence.bandSumGap`: the sums on the members.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.raw_gap`: their derivatives in the rescaled
  covector.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.regular_gap`: their orders.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Raw" => Space × (Fin 3 → ℝ)

/-- A finite sum over gaps is smooth where its frequency, phase, weights and factors are, provided the
payload is smooth on the strips: the cutoffs vanish near the edges. -/
theorem contDiffAt_vanishCloseGapSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n w : ℕ → ℝ} {s : Finset ℕ} {cut : ℝ → ℝ} (hcut : ContDiff ℝ ∞ cut)
    (hsupp : ∀ u, 3 ≤ |u| → cut u = 0) (hw : ∀ j, 0 < w j) {T : ℕ → ℝ → ℝ → ℝ} {v R : ℕ → E → ℝ}
    {k θ : E → ℝ} {x : E} (hv : ∀ j ∈ s, ContDiffAt ℝ ∞ (v j) x)
    (hR : ∀ j ∈ s, ContDiffAt ℝ ∞ (R j) x) (hk : ContDiffAt ℝ ∞ k x) (hθ : ContDiffAt ℝ ∞ θ x)
    (hT : ∀ j ∈ s, k x ∈ Ioo (n j - 4 * w j) (n j + 4 * w j) →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ T j p.1 p.2) (k x, θ x)) :
    ContDiffAt ℝ ∞ (fun y ↦ vanishCloseGapSum s n w (fun j ↦ v j y) cut (fun j u ↦ T j u (θ y))
      (fun j ↦ R j y) (k y)) x := by
  unfold vanishCloseGapSum
  refine ContDiffAt.sum fun j hj ↦ ?_
  by_cases hx : |k x - n j| ≤ 3 * w j
  · have hwj := hw j
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    have hc : ContDiffAt ℝ ∞ (fun y ↦ cut ((k y - n j) / w j)) x :=
      hcut.contDiffAt.comp x ((hk.sub contDiffAt_const).div_const _)
    have hp : ContDiffAt ℝ ∞ (fun y ↦ T j (k y) (θ y)) x :=
      ContDiffAt.comp x (g := fun p : ℝ × ℝ ↦ T j p.1 p.2) (f := fun y ↦ (k y, θ y))
        (hT j hj ⟨by linarith only [hl, hwj], by linarith only [hu, hwj]⟩) (hk.prodMk hθ)
    exact (hv j hj).mul (hc.mul ((hR j hj).mul hp))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have habs : ContinuousAt (fun y ↦ |k y - n j|) x :=
      (hk.continuousAt.sub continuousAt_const).abs
    filter_upwards [ContinuousAt.eventually_lt continuousAt_const habs (lt_of_not_ge hx)] with y hy
    have harg : 3 ≤ |(k y - n j) / w j| := by
      rw [abs_div, abs_of_pos (hw j), le_div_iff₀ (hw j)]
      exact hy.le
    rw [hsupp _ harg, zero_mul, mul_zero]

/-- A term of the sum over gaps vanishes off the strip of radius `3 w`. -/
theorem exists_strip_of_vanishCloseGapSum_ne_zero {n w v r : ℕ → ℝ} {s : Finset ℕ} {cut : ℝ → ℝ}
    (hsupp : ∀ u, 3 ≤ |u| → cut u = 0) (hw : ∀ j, 0 < w j) {T : ℕ → ℝ → ℝ} {k : ℝ}
    (h : vanishCloseGapSum s n w v cut T r k ≠ 0) : ∃ j ∈ s, |k - n j| < 3 * w j := by
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨j, hj, lt_of_not_ge fun hx ↦ hne ?_⟩
  have harg : 3 ≤ |(k - n j) / w j| := by
    rw [abs_div, abs_of_pos (hw j), le_div_iff₀ (hw j)]
    exact hx
  rw [hsupp _ harg, zero_mul, mul_zero]

/-- A smooth function which vanishes for `|u| ≥ 3` has bounded derivatives. -/
theorem exists_iteratedDeriv_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ u, 3 ≤ |u| → f u = 0) (N : ℕ) :
    ∃ A > (0 : ℝ), ∀ i ≤ N, ∀ u, ‖iteratedDeriv i f u‖ ≤ A := by
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 3)
    fun u hu ↦ hsupp u (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
      exact (not_le.mp hu).le)
  have hb (i : ℕ) : ∃ C : ℝ, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ C :=
    (hf.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support (hc.iteratedFDeriv i)
  choose C hC using hb
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), |C i|, by positivity, fun i hi u ↦ ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (hC i u).trans ((le_abs_self _).trans ?_)
  have h := Finset.single_le_sum (f := fun i ↦ |C i|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The logarithm of the scale, divided by the half-width of the strip. -/
@[expose] def bandSumLength (α : ℝ) (m : ℕ) (t : ℝ) : ℝ := Real.log (1 / S.bandScale m t) / α

/-- The rapid phase, with a constant depending on the member. -/
@[expose] def bandSumAngle (θ₀ : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ := 1 / (δ * S.bandScale m t) + θ₀ m

/-- The magnitude `k` of the metric as a function of time, position and radian covector. -/
@[expose] def bandSumMagnitude (m : ℕ) (p : PT) : ℝ := S.bandFrequency m p.1 p.2.1 p.2.2

/-- Admissible factors, which may depend on the gap: smooth for each member, and at the scales less than
`e⁻¹` functions of the position and the rescaled covector whose derivatives of order at most
thirty cost powers of the logarithm for magnitudes between `1` and `6 b_* N + 3`. -/
structure VanishCloseBandSumFactor (α : ℝ) (J₀ : ℕ) (R : ℕ → ℕ → PT → ℝ) : Prop where
  smooth : ∀ m j, ContDiff ℝ ∞ (R m j)
  jets : ∃ T₀ > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∃ e : ℕ, ∀ m t, S.bandScale m t < Real.exp (-1) →
    ∀ j ≥ J₀, ∃ r : Raw → ℝ, ContDiff ℝ ∞ r ∧
      (∀ w, R m j (t, w) = r (vanishCloseBandSumScale (S.bandScale m t) w)) ∧
      ∀ x, 1 ≤ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2 →
        narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2 ≤
          3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) →
        ∀ i ≤ 30, ‖iteratedFDeriv ℝ i r x‖ ≤
          T₀ * (1 + S.bandSumLength α m t) ^ e * (D * (1 + S.bandSumLength α m t)) ^ i

/-- Symbols which at the scales less than `e⁻¹` are functions of the position and the rescaled covector
with derivatives of order at most `M` bounded by `L H^(-1/100)`. -/
@[expose] def VanishCloseBandSumRaw (M : ℕ) (L : ℝ) (G : ℕ → PT → ℝ) : Prop :=
  ∀ m t, S.bandScale m t < Real.exp (-1) → ∃ Q : Raw → ℝ, ContDiff ℝ ∞ Q ∧
    (∀ x, Q (vanishCloseBandSumScale (S.bandScale m t) x) = G m (t, x)) ∧
    ∀ i ≤ M, ∀ x, ‖iteratedFDeriv ℝ i Q x‖ ≤ L * S.bandScale m t ^ (-(1 / 100 : ℝ))

/-- The sum over the gaps `J₀ ≤ j` with `n_j ≤ b_* N`, with the weight
`Φ (n_j / N) N^(-r) w_j^(-q)`, the cutoff `cut ((k - n_j) / w_j)`, the factor `R j` and the
payload `T j` at the magnitude and the rapid phase. -/
@[expose] def bandSumGap {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (J₀ : ℕ)
    (w : ℕ → ℝ) (Φ : ℝ → ℝ) (r q : ℕ) (cut : ℝ → ℝ) (T : ℕ → ℝ → ℝ → ℝ) (θ₀ : ℕ → ℝ)
    (R : ℕ → ℕ → PT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  vanishCloseGapSum (scaledNarrowWindowActive n hn hα J₀ (S.bandScale m p.1)) n w
    (fun j ↦ Φ (n j / S.bandSumLength α m p.1) * (S.bandSumLength α m p.1)⁻¹ ^ r / w j ^ q) cut
    (fun j u ↦ T j u (S.bandSumAngle θ₀ m p.1)) (fun j ↦ R m j p) (S.bandSumMagnitude m p)

variable {S}

theorem bandSumMagnitude_eq (m : ℕ) (p : PT) :
    S.bandSumMagnitude m p = S.bandScale m p.1 * S.bandSumRoot m p :=
  narrowGapFrequency_radian_eq_graphMetricRoot (S.bandMetric m p.1) (S.bandScale_pos m p.1).le
    p.2.1 p.2.2

theorem one_lt_log_of_scale_lt {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) :
    1 < Real.log (1 / S.bandScale m t) := by
  have h := S.bandScale_pos m t
  rw [Real.lt_log_iff_exp_lt (one_div_pos.mpr h), lt_one_div (Real.exp_pos _) h, one_div,
    ← Real.exp_neg]
  exact ht

/-- At small scales the length is at least `1 / α`. -/
theorem bandSumLength_inv_lt {α : ℝ} (hα : 0 < α) {m : ℕ} {t : ℝ}
    (ht : S.bandScale m t < Real.exp (-1)) :
    0 < S.bandSumLength α m t ∧ (S.bandSumLength α m t)⁻¹ ≤ α := by
  have h := one_lt_log_of_scale_lt ht
  have h₀ : 0 < S.bandSumLength α m t := div_pos (zero_lt_one.trans h) hα
  refine ⟨h₀, ?_⟩
  rw [bandSumLength, inv_div, div_le_iff₀ (zero_lt_one.trans h)]
  exact le_mul_of_one_le_right hα.le h.le

theorem contDiffAt_bandSumLength (α : ℝ) (m : ℕ) (t : ℝ) :
    ContDiffAt ℝ ∞ (S.bandSumLength α m) t := by
  have h := S.bandScale_pos m t
  exact ((contDiffAt_const.div (contDiff_bandScale m).contDiffAt h.ne').log
    (one_div_pos.mpr h).ne').div_const _

theorem contDiff_bandSumAngle (hδ : 0 < δ) (θ₀ : ℕ → ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (S.bandSumAngle θ₀ m) :=
  (contDiff_const.div (contDiff_const.mul (contDiff_bandScale m))
    fun t ↦ (mul_pos hδ (S.bandScale_pos m t)).ne').add contDiff_const

/-- Near a time of small scale the active gaps may be replaced by a fixed finite set. -/
theorem bandSumGap_eventuallyEq {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    (J₀ : ℕ) (w : ℕ → ℝ) {Φ : ℝ → ℝ} (hΦ : ∀ u ≥ narrowWindowB, Φ u = 0) (r q : ℕ) (cut : ℝ → ℝ)
    (T : ℕ → ℝ → ℝ → ℝ) (θ₀ : ℕ → ℝ) (R : ℕ → ℕ → PT → ℝ) (m : ℕ) {t : ℝ}
    (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :
    S.bandSumGap hn hα J₀ w Φ r q cut T θ₀ R m =ᶠ[𝓝 (t, x)] fun p ↦
      vanishCloseGapSum (scaledNarrowWindowActive n hn hα J₀ (S.bandScale m t / 2)) n w
        (fun j ↦ Φ (n j / S.bandSumLength α m p.1) * (S.bandSumLength α m p.1)⁻¹ ^ r / w j ^ q) cut
        (fun j u ↦ T j u (S.bandSumAngle θ₀ m p.1)) (fun j ↦ R m j p) (S.bandSumMagnitude m p) := by
  have hH := S.bandScale_pos m t
  have hc : Continuous fun p : PT ↦ S.bandScale m p.1 :=
    (contDiff_bandScale m).continuous.comp continuous_fst
  filter_upwards [eventually_bandScale_lt ht x,
    continuousAt_const.eventually_lt hc.continuousAt (half_lt_self hH)] with p hp hp'
  have hN := (bandSumLength_inv_lt hα hp).1
  refine Finset.sum_subset (scaledNarrowWindowActive_subset_of_le (half_pos hH) hp'.le)
    fun j hj hj' ↦ ?_
  have hlt : narrowWindowB * S.bandSumLength α m p.1 < n j := lt_of_not_ge fun h ↦
    hj' (mem_scaledNarrowWindowActive.mpr ⟨(mem_scaledNarrowWindowActive.mp hj).1, h⟩)
  have hz : Φ (n j / S.bandSumLength α m p.1) = 0 := hΦ _ ((le_div_iff₀ hN).mpr hlt.le)
  simp only [hz, zero_mul, zero_div]

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

theorem contDiff_magnitude (m : ℕ) : ContDiff ℝ ∞ (S.bandSumMagnitude m) := by
  have h : S.bandSumMagnitude m = fun p ↦ S.bandScale m p.1 * S.bandSumRoot m p :=
    funext fun p ↦ S.bandSumMagnitude_eq m p
  rw [h]
  exact ((contDiff_bandScale m).comp contDiff_fst).mul (hS.contDiff_root m)

theorem magnitude_pos (m : ℕ) (p : PT) : 0 < S.bandSumMagnitude m p := by
  rw [bandSumMagnitude_eq]
  exact mul_pos (S.bandScale_pos m p.1) (hS.root_pos m p)

/-- The metric in the coordinates of the estimates for sums over gaps. -/
theorem bandMetric_elliptic (m : ℕ) (t : ℝ) (y : Space) (z : Fin 3 → ℝ) :
    κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * z i * z j := by
  have h := hS.metric_elliptic m (t, y) (WithLp.toLp 2 z)
  have hz : ‖z‖ ≤ ‖(WithLp.toLp 2 z : Space)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      PiLp.norm_apply_le (WithLp.toLp 2 z : Space) i
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    hS.elliptic_pos.le).trans (h.trans_eq ?_)
  simp only [mul_assoc]
  rfl

theorem contDiff_bandMetric (m : ℕ) (t : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun y ↦ S.bandMetric m t y i j) :=
  (hS.metric_smooth m i j).comp (contDiff_const.prodMk contDiff_id)

/-- The jets in the rescaled covector of a sum over gaps on the members. -/
theorem exists_gap_raw_jets {n w : ℕ → ℝ} {α c : ℝ} {J₀ : ℕ}
    (hW : VanishCloseBandSumWindows n w α c J₀) {cut : ℝ → ℝ} (hcut : ContDiff ℝ ∞ cut)
    (hsupp : ∀ u, 3 ≤ |u| → cut u = 0) {Cv B : ℝ} (hCv : 0 < Cv) (hB : 0 < B) {d q : ℕ}
    (hq : q + 30 ≤ 50) {T : ℕ → ℝ → ℝ → ℝ}
    (hTj : ∀ θ, ∀ j ≥ J₀, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j),
      ContDiffAt ℝ 30 (fun v ↦ T j v θ) u ∧
        ∀ i ≤ 30, ‖iteratedDeriv i (fun v ↦ T j v θ) u‖ ≤ B * (1 + n j) ^ d)
    {R : ℕ → ℕ → PT → ℝ} (hR : S.VanishCloseBandSumFactor α J₀ R) :
    ∃ C > (0 : ℝ), ∀ m t, S.bandScale m t < Real.exp (-1) → ∃ r : ℕ → Raw → ℝ,
      (∀ j, ContDiff ℝ ∞ (r j)) ∧
      (∀ j ≥ J₀, ∀ w, R m j (t, w) = r j (vanishCloseBandSumScale (S.bandScale m t) w)) ∧
      ∀ θ (v : ℕ → ℝ), (∀ j ∈ scaledNarrowWindowActive n hW.tendsto hW.strip_pos J₀ (S.bandScale m t),
        |v j| ≤ Cv * (w j)⁻¹ ^ q) → ∀ x i, i ≤ 30 →
        ‖iteratedFDeriv ℝ i (fun x : Raw ↦ vanishCloseGapSum (scaledNarrowWindowActive n hW.tendsto
          hW.strip_pos J₀ (S.bandScale m t)) n w v cut (fun j u ↦ T j u θ) (fun j ↦ r j x)
            (narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2)) x‖ ≤
          C * S.bandScale m t ^ (-(1 / 100 : ℝ)) := by
  classical
  obtain ⟨T₀, hT₀, D₁, hD₁, e, hRj⟩ := hR.jets
  obtain ⟨A, hA, hcutB⟩ := exists_iteratedDeriv_bound hcut hsupp 30
  obtain ⟨D₂, hD₂, hfreq⟩ := narrowGapFrequency_active_jet_le
    (b := fun p : ℕ × ℝ ↦ S.bandMetric p.1 p.2) hS.const_pos hS.elliptic_pos
    (fun p i j ↦ (hS.contDiff_bandMetric p.1 p.2 i j).of_le (by simp))
    (fun p i j r hr y ↦ hS.metric_slice_jets p.1 p.2 i j r hr y)
    (fun p y z ↦ hS.bandMetric_elliptic p.1 p.2 y z) hW.tendsto hW.strip_pos hW.width_le
    (fun j hj ↦ by linarith only [hW.high j hj, hW.width_pos j])
  let small (m : ℕ) (t : ℝ) : Prop := S.bandScale m t < Real.exp (-1)
  have hrex (m : ℕ) (t : ℝ) (ht : small m t) (j : ℕ) : ∃ r : Raw → ℝ, ContDiff ℝ ∞ r ∧
      (j ≥ J₀ → (∀ w, R m j (t, w) = r (vanishCloseBandSumScale (S.bandScale m t) w)) ∧
        ∀ x, 1 ≤ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2 →
          narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2 ≤
            3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) →
          ∀ i ≤ 30, ‖iteratedFDeriv ℝ i r x‖ ≤
            T₀ * (1 + S.bandSumLength α m t) ^ e * (D₁ * (1 + S.bandSumLength α m t)) ^ i) := by
    by_cases hj : j ≥ J₀
    · obtain ⟨r, h₁, h₂, h₃⟩ := hRj m t ht j hj
      exact ⟨r, h₁, fun _ ↦ ⟨h₂, h₃⟩⟩
    · exact ⟨fun _ ↦ 0, contDiff_const, fun h ↦ absurd h hj⟩
  choose r hr hrR using hrex
  let active (m : ℕ) (t : ℝ) := scaledNarrowWindowActive n hW.tendsto hW.strip_pos J₀ (S.bandScale m t)
  let ι := {p : (ℕ × ℝ) × (ℕ → ℝ) // small p.1.1 p.1.2 ∧
    ∀ j ∈ active p.1.1 p.1.2, |p.2 j| ≤ Cv * (w j)⁻¹ ^ q}
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsmall (τ : ι) : S.bandScale τ.val.1.1 τ.val.1.2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨S.bandScale_pos _ _, τ.property.1.le.trans hexp⟩
  have hB₀ : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
  have hB₁ : narrowWindowB ≤ 1 := by norm_num [narrowWindowB]
  obtain ⟨C, hC, hjets⟩ := hW.exists_gapSum_jets (ι := ι) (Θ := ℝ) (E := Raw) (cut := cut)
    (hcut.of_le (by simp)) hsupp hA hB hCv (hD₁.trans (le_max_left D₁ D₂)) hT₀ hcutB
    (m := d) (e := e) (d := 1) hq (T := fun θ j v ↦ T j v θ) hTj
    (H := fun τ ↦ S.bandScale τ.val.1.1 τ.val.1.2) hsmall
    (k := fun τ x ↦ narrowGapFrequency (S.bandMetric τ.val.1.1 τ.val.1.2)
      (S.bandScale τ.val.1.1 τ.val.1.2) x.1 x.2)
    (R := fun τ j ↦ r τ.val.1.1 τ.val.1.2 τ.property.1 j) (v := fun τ ↦ τ.val.2)
    (fun τ ↦ contDiff_narrowGapFrequency (hsmall τ).1
      (fun i j ↦ (hS.contDiff_bandMetric _ _ i j).of_le (by simp))
      (fun y z ↦ (mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans
        (hS.bandMetric_elliptic _ _ y z)))
    (fun τ j ↦ (hr _ _ τ.property.1 j).of_le (by simp))
    (fun τ j hj x hx ↦ by
      obtain ⟨hH₀, hH₁⟩ := hsmall τ
      obtain ⟨hj₀, hjN⟩ := mem_scaledNarrowWindowActive.mp hj
      have hN := (bandSumLength_inv_lt hW.strip_pos τ.property.1).1.le
      have hWp : 0 ≤ 1 + S.bandSumLength α τ.val.1.1 τ.val.1.2 := add_nonneg zero_le_one hN
      have hw := hW.width_pos j
      obtain ⟨hl, hu⟩ := abs_le.mp hx
      have hhigh := hW.high j hj₀
      have hw₁ := hW.width_le j hj₀
      rw [pow_one]
      refine ⟨fun i hi hi' ↦ (hfreq τ.val.1 _ hH₀ hH₁ j hj x hx i hi hi').trans ?_, fun i hi ↦
        ((hrR _ _ τ.property.1 j hj₀).2 x (by linarith only [hl, hhigh, hw]) ?_ i hi).trans ?_⟩
      · exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hD₂) hWp)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hWp) i
      · have h₁ : n j ≤ narrowWindowB * S.bandSumLength α τ.val.1.1 τ.val.1.2 := hjN
        have h₂ := mul_nonneg hB₀ hN
        linarith only [hu, h₁, h₂, hw₁]
      · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hD₁) hWp)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hWp) i) ?_
        exact mul_nonneg hT₀.le (pow_nonneg hWp _))
    (fun τ ↦ τ.property.2)
  refine ⟨C, hC, fun m t ht ↦ ⟨r m t ht, hr m t ht, fun j hj ↦ (hrR m t ht j hj).1,
    fun θ v hv x i hi ↦ ?_⟩⟩
  exact hjets ⟨((m, t), v), ht, hv⟩ θ x i hi

/-- Proof of Lemma 8.14: a sum over the gaps `n_j ≤ b_* N` with a weight at most `C w^(-q)`, `q ≤
20`, has derivatives of order at most thirty bounded by `C H^(-1/100)` in the position and the
rescaled covector. -/
theorem raw_gap {n w : ℕ → ℝ} {α c : ℝ} {J₀ : ℕ}
    (hW : VanishCloseBandSumWindows n w α c J₀) {Φ : ℝ → ℝ} {CΦ : ℝ}
    (hΦ₁ : ∀ u ≥ 0, |Φ u| ≤ CΦ) (r : ℕ) {q : ℕ}
    (hq : q + 30 ≤ 50) {cut : ℝ → ℝ} (hcut : ContDiff ℝ ∞ cut)
    (hsupp : ∀ u, 3 ≤ |u| → cut u = 0) {B : ℝ} (hB : 0 < B) {d : ℕ} {T : ℕ → ℝ → ℝ → ℝ}
    (hT : ∀ j ≥ J₀, ∀ θ, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j),
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ T j p.1 p.2) (u, θ))
    (hTj : ∀ θ, ∀ j ≥ J₀, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j), ∀ i ≤ 30,
      ‖iteratedDeriv i (fun v ↦ T j v θ) u‖ ≤ B * (1 + n j) ^ d)
    (θ₀ : ℕ → ℝ) {R : ℕ → ℕ → PT → ℝ} (hR : S.VanishCloseBandSumFactor α J₀ R) :
    ∃ L > (0 : ℝ), S.VanishCloseBandSumRaw 30 L
      (S.bandSumGap hW.tendsto hW.strip_pos J₀ w Φ r q cut T θ₀ R) := by
  let G := S.bandSumGap hW.tendsto hW.strip_pos J₀ w Φ r q cut T θ₀ R
  have hα := hW.strip_pos
  have hslice (θ : ℝ) (j : ℕ) (hj : j ≥ J₀) (u : ℝ) (hu : u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j)) :
      ContDiffAt ℝ ∞ (fun v ↦ T j v θ) u :=
    ContDiffAt.comp u (g := fun p : ℝ × ℝ ↦ T j p.1 p.2) (f := fun v ↦ (v, θ)) (hT j hj θ u hu)
      (contDiffAt_id.prodMk contDiffAt_const)
  have hCΦ : 0 ≤ CΦ := (abs_nonneg _).trans (hΦ₁ 0 le_rfl)
  obtain ⟨C, hC, hraw⟩ := hS.exists_gap_raw_jets hW hcut hsupp
    (Cv := (CΦ + 1) * α ^ r) (by positivity) hB hq
    (fun θ j hj u hu ↦ ⟨(hslice θ j hj u hu).of_le (by simp), hTj θ j hj u hu⟩) hR
  refine ⟨C, hC, fun m t ht ↦ ?_⟩
  obtain ⟨ρ, hρ, hρR, hj⟩ := hraw m t ht
  have hH := S.bandScale_pos m t
  obtain ⟨hN, hNi⟩ := bandSumLength_inv_lt hα ht
  let s := scaledNarrowWindowActive n hW.tendsto hα J₀ (S.bandScale m t)
  let v (j : ℕ) : ℝ := Φ (n j / S.bandSumLength α m t) * (S.bandSumLength α m t)⁻¹ ^ r / w j ^ q
  let Q (x : Raw) : ℝ := vanishCloseGapSum s n w v cut (fun j u ↦ T j u (S.bandSumAngle θ₀ m t))
    (fun j ↦ ρ j x) (narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2)
  have hv (j : ℕ) (_ : j ∈ s) : |v j| ≤ (CΦ + 1) * α ^ r * (w j)⁻¹ ^ q := by
    have hw := hW.width_pos j
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hN.le) r),
      abs_of_pos (pow_pos hw q), inv_pow (w j) q, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right (mul_le_mul ((hΦ₁ _ (div_nonneg (hW.center_nonneg j) hN.le)).trans
      (by linarith only)) (pow_le_pow_left₀ (inv_nonneg.mpr hN.le) hNi r)
        (pow_nonneg (inv_nonneg.mpr hN.le) r) (by positivity)) (pow_pos hw q).le
  have hkc : ContDiff ℝ ∞ (fun x : Raw ↦
      narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2) :=
    contDiff_narrowGapFrequency hH (fun i j ↦ hS.contDiff_bandMetric m t i j)
      (fun y z ↦ (mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans (hS.bandMetric_elliptic m t y z))
  have hQ : ContDiff ℝ ∞ Q := contDiff_iff_contDiffAt.mpr fun x ↦
    contDiffAt_vanishCloseGapSum hcut hsupp hW.width_pos (fun _ _ ↦ contDiffAt_const)
      (fun j _ ↦ (hρ j).contDiffAt) hkc.contDiffAt contDiffAt_const
      (fun j hj hu ↦ hT j (mem_scaledNarrowWindowActive.mp hj).1 _ _ hu)
  have hQG (x : Space × Space) : Q (vanishCloseBandSumScale (S.bandScale m t) x) = G m (t, x) :=
    Finset.sum_congr rfl fun j hj ↦ by
      change v j * (cut _ * (ρ j (vanishCloseBandSumScale (S.bandScale m t) x) * _)) =
        v j * (cut _ * (R m j (t, x) * _))
      rw [hρR j (mem_scaledNarrowWindowActive.mp hj).1 x]
      rfl
  exact ⟨Q, hQ, hQG, fun i hi x ↦ hj (S.bandSumAngle θ₀ m t) v hv x i hi⟩

omit hS in
/-- The map to the rescaled covector is onto. -/
theorem exists_scale_eq {H : ℝ} (hH : 0 < H) (x : Raw) : ∃ w, vanishCloseBandSumScale H w = x :=
  ⟨(x.1, H⁻¹ • WithLp.toLp 2 x.2), by
    change (x.1, WithLp.ofLp (H • H⁻¹ • WithLp.toLp 2 x.2)) = x
    rw [smul_inv_smul₀ hH.ne']⟩

/-- Symbols with the bounds of `VanishCloseBandSumRaw` which are smooth in time and live at magnitudes
between `1` and `6 b_* N + 3` have order `1 / 50`, and order `-24 / 25` with one factor `H`. -/
theorem regular_of_raw {α : ℝ} (hα : 0 < α) {M : ℕ} (hM : 14 ≤ M) {L : ℝ} (hL : 0 ≤ L)
    {G : ℕ → PT → ℝ} (hG : S.VanishCloseBandSumRaw M L G)
    (hsm : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, ContDiffAt ℝ ∞ (G m) (t, x))
    (hsupp : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, G m (t, x) ≠ 0 →
      1 ≤ S.bandSumMagnitude m (t, x) ∧
        S.bandSumMagnitude m (t, x) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1)) :
    S.VanishCloseBandSumRegular (1 / 50) G ∧
      S.VanishCloseBandSumRegular (-(24 / 25)) (fun m p ↦ S.bandScale m p.1 * G m p) := by
  obtain ⟨C', -, hdil⟩ := exists_logarithmic_symbol_jets
    (b := fun p : ℕ × ℝ ↦ S.bandMetric p.1 p.2) hS.const_pos hS.elliptic_pos hα
    (fun p i j ↦ hS.contDiff_bandMetric p.1 p.2 i j)
    (fun p i j r hr y ↦ hS.metric_slice_jets p.1 p.2 i j r hr y)
    (fun p y ξ ↦ hS.metric_elliptic p.1 (p.2, y) ξ) hL
  have hexp : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have key (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1)) :
      VanishCloseBandSumJets (1 / 50) C' (fun x ↦ G m (t, x)) ∧
      VanishCloseBandSumJets (-(24 / 25)) C' (fun x ↦ S.bandScale m t * G m (t, x)) := by
    obtain ⟨Q, hQ, hQG, hj⟩ := hG m t ht
    have hH := S.bandScale_pos m t
    have h := hdil (m, t) (S.bandScale m t) hH (ht.trans hexp) Q hQ
      (fun i hi x ↦ hj i (hi.trans hM) x)
      (fun x hx ↦ by
        obtain ⟨z, rfl⟩ := exists_scale_eq hH x
        rw [hQG] at hx
        exact hsupp m t ht z hx)
    simp only [hQG] at h
    exact h
  refine ⟨⟨hsm, C', fun m t ht ↦ (key m t ht).1⟩, ⟨fun m t ht x ↦ ?_, C', fun m t ht ↦ (key m t ht).2⟩⟩
  exact ((contDiff_bandScale m).comp contDiff_fst).contDiffAt.mul (hsm m t ht x)

omit hS in
/-- The magnitudes in the support of a sum over gaps. -/
theorem gap_support {n w : ℕ → ℝ} {α c : ℝ} {J₀ : ℕ} (hW : VanishCloseBandSumWindows n w α c J₀)
    (Φ : ℝ → ℝ) (r q : ℕ) {cut : ℝ → ℝ} (hsupp : ∀ u, 3 ≤ |u| → cut u = 0) (T : ℕ → ℝ → ℝ → ℝ)
    (θ₀ : ℕ → ℝ) (R : ℕ → ℕ → PT → ℝ) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1))
    {x : Space × Space}
    (hx : S.bandSumGap hW.tendsto hW.strip_pos J₀ w Φ r q cut T θ₀ R m (t, x) ≠ 0) :
    1 ≤ S.bandSumMagnitude m (t, x) ∧
      S.bandSumMagnitude m (t, x) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) := by
  obtain ⟨j, hj, hx⟩ := exists_strip_of_vanishCloseGapSum_ne_zero hsupp hW.width_pos hx
  obtain ⟨hj₀, hjN⟩ := mem_scaledNarrowWindowActive.mp hj
  have hw := hW.width_pos j
  have hw₁ := hW.width_le j hj₀
  have hhigh := hW.high j hj₀
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  have hjN' : n j ≤ narrowWindowB * S.bandSumLength α m t := hjN
  have hb : 0 ≤ narrowWindowB * S.bandSumLength α m t :=
    mul_nonneg (by norm_num [narrowWindowB]) (bandSumLength_inv_lt hW.strip_pos ht).1.le
  exact ⟨by linarith only [hl, hhigh, hw], by linarith only [hu, hjN', hw₁, hb]⟩

/-- Proof of Lemma 8.14: a sum over the gaps `n_j ≤ b_* N` with a weight at most `C w^(-q)`, `q ≤
20`, has order `1 / 50` on the members, and order `-24 / 25` with one factor `H`. -/
theorem regular_gap (hδ : 0 < δ) {n w : ℕ → ℝ} {α c : ℝ} {J₀ : ℕ}
    (hW : VanishCloseBandSumWindows n w α c J₀) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ₀ : ∀ u ≥ narrowWindowB, Φ u = 0) {CΦ : ℝ} (hΦ₁ : ∀ u ≥ 0, |Φ u| ≤ CΦ) (r : ℕ) {q : ℕ}
    (hq : q + 30 ≤ 50) {cut : ℝ → ℝ} (hcut : ContDiff ℝ ∞ cut)
    (hsupp : ∀ u, 3 ≤ |u| → cut u = 0) {B : ℝ} (hB : 0 < B) {d : ℕ} {T : ℕ → ℝ → ℝ → ℝ}
    (hT : ∀ j ≥ J₀, ∀ θ, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j),
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ T j p.1 p.2) (u, θ))
    (hTj : ∀ θ, ∀ j ≥ J₀, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j), ∀ i ≤ 30,
      ‖iteratedDeriv i (fun v ↦ T j v θ) u‖ ≤ B * (1 + n j) ^ d)
    (θ₀ : ℕ → ℝ) {R : ℕ → ℕ → PT → ℝ} (hR : S.VanishCloseBandSumFactor α J₀ R) :
    let G := S.bandSumGap hW.tendsto hW.strip_pos J₀ w Φ r q cut T θ₀ R
    S.VanishCloseBandSumRegular (1 / 50) G ∧
      S.VanishCloseBandSumRegular (-(24 / 25)) (fun m p ↦ S.bandScale m p.1 * G m p) := by
  intro G
  have hα := hW.strip_pos
  obtain ⟨L, hL, hG⟩ := hS.raw_gap hW hΦ₁ r hq hcut hsupp hB hT hTj θ₀ hR
  refine hS.regular_of_raw hα (M := 30) (by norm_num) hL.le hG (fun m t ht x ↦ ?_)
    (fun m t ht x hx ↦ gap_support hW Φ r q hsupp T θ₀ R ht hx)
  have hN := bandSumLength_inv_lt hα ht
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (bandSumGap_eventuallyEq hW.tendsto hα J₀ w hΦ₀ r q cut T θ₀ R m ht x)
  have hL : ContDiffAt ℝ ∞ (fun p : PT ↦ S.bandSumLength α m p.1) (t, x) :=
    ContDiffAt.comp (t, x) (contDiffAt_bandSumLength α m t) contDiffAt_fst
  refine contDiffAt_vanishCloseGapSum hcut hsupp hW.width_pos (fun j _ ↦ ?_)
    (fun j _ ↦ (hR.smooth m j).contDiffAt) (hS.contDiff_magnitude m).contDiffAt
    ((contDiff_bandSumAngle hδ θ₀ m).comp contDiff_fst).contDiffAt
    (fun j hj hu ↦ hT j (mem_scaledNarrowWindowActive.mp hj).1 _ _ hu)
  exact ((hΦ.contDiffAt.comp (t, x) (contDiffAt_const.div hL hN.1.ne')).mul
    ((hL.inv hN.1.ne').pow r)).div_const _

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
