module

public import NLW.Acoustic.VanishCloseHighFaceBalance
public import NLW.Acoustic.VanishCloseHighFaceCompact

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseHighFaceBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The compactified tests of the failure sequence as slice symbols

Section 8.7, for (8.13) on the face `k = ∞`: at the scales of the failure sequence the compactified
symbol of a smooth test, which is zero for small relative magnitudes and independent of the
magnitude `k`, is smooth in all variables and has order zero uniformly in the member, after a cutoff
in time and at the members with small scale.

* `GraphJoinFailureSequence.highCutCompact`: the symbol, cut off in time, at small scales.
* `GraphJoinFailureSequence.exists_highCutCompact`: smoothness and uniform jets.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The relative magnitude slot of the extraction at a radian covector. -/
@[expose] def highSlot (m : ℕ) (p : PT) : ℝ :=
  S.highScale m p.1 * √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
    Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ) /
  (1 + S.highScale m p.1 * √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
    Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ))

theorem highScale_pos (m : ℕ) (t : ℝ) : 0 < S.highScale m t :=
  div_pos (mul_pos (S.k_pos _) (Real.exp_pos _)) (zero_lt_one.trans_le (le_max_left _ _))

theorem highScale_le (hδ : 0 ≤ δ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    S.highScale m t ≤ S.k (S.σ m) :=
  (div_le_self (mul_pos (S.k_pos _) (Real.exp_pos _)).le (le_max_left _ _)).trans
    (carrierScale_mem_Icc (S.k_pos _).le hδ ht).2

/-- The compactified test, cut off in time, at the members with small scale. -/
@[expose] def highCutCompact (Q : WeylTestAmbient → ℝ) (χ : ℕ → ℝ → ℝ) (k₀ : ℝ) (m : ℕ)
    (p : PT) : ℝ :=
  open scoped Classical in if S.k (S.σ m) ≤ k₀ then χ m p.1 * S.highCompactTest Q m p else 0

variable {Q : WeylTestAmbient → ℝ} (hQ₁ : ∀ p y d u l, Q (p, y, d, (u, l)) = Q (p, y, d, (1, l)))

include hQ₁

private theorem highCompactTest_eq_slot (m : ℕ) (p : PT) : S.highCompactTest Q m p =
    graphSourceCutoff ho (lt_add_one outer) p.2.1 *
      ((1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • p.2.2)) ^ 2 *
        Q ((S.bandPhase m p.1).1, p.2.1, ‖p.2.2‖⁻¹ • p.2.2, (1, S.highSlot m p))) := by
  unfold highCompactTest
  rw [twoScaleCoordinates, hQ₁]
  have h : S.bandScale m p.1 * √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
      Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ) /
        max 1 (Real.log (1 / S.bandScale m p.1)) = S.highScale m p.1 *
      √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
        Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ) :=
    mul_div_right_comm _ _ _
  exact congrArg (fun s ↦ graphSourceCutoff ho (lt_add_one outer) p.2.1 *
    ((1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • p.2.2)) ^ 2 *
      Q ((S.bandPhase m p.1).1, p.2.1, ‖p.2.2‖⁻¹ • p.2.2, (1, s / (1 + s))))) h

private theorem highCompactTest_chart (m : ℕ) (t : ℝ) (y : Space) {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : 2 ≤ ‖(2 * Real.pi)⁻¹ • r • x‖) : S.highCompactTest Q m (t, y, r • x) =
      highCompactChart Bcomp (graphSourceCutoff ho (lt_add_one outer)) Q
        ((S.bandPhase m t).1, y, S.highScale m t * r / (1 + S.highScale m t * r), x, r⁻¹) := by
  have ha := S.highScale_pos m t
  have hc : graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • r • x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have h' := mem_ball_zero_iff.mp
      ((graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two).2.2.1 h)
    exact absurd h' (not_lt.mpr hx)
  have hd : ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hr.ne', one_mul]
  rw [S.highCompactTest_eq_slot hQ₁]
  change _ * ((1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • r • x)) ^ 2 *
    Q ((S.bandPhase m t).1, y, ‖r • x‖⁻¹ • (r • x), (1, S.highSlot m (t, y, r • x)))) = _
  rw [hc, hd, sub_zero, one_pow, one_mul]
  unfold highCompactChart
  congr 7
  let I := ⟪(2 * Real.pi)⁻¹ • x, Bcomp ((S.bandPhase m t).1, y) ((2 * Real.pi)⁻¹ • x)⟫_ℝ
  have hI : ⟪(2 * Real.pi)⁻¹ • r • x, Bcomp ((S.bandPhase m t).1, y)
      ((2 * Real.pi)⁻¹ • r • x)⟫_ℝ = r ^ 2 * I := by
    rw [smul_comm, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hK : √(1 + r ^ 2 * I) = r * √(r⁻¹ ^ 2 + I) := by
    rw [show 1 + r ^ 2 * I = r ^ 2 * (r⁻¹ ^ 2 + I) by field_simp,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  change S.highScale m t * √(1 + ⟪(2 * Real.pi)⁻¹ • r • x, Bcomp ((S.bandPhase m t).1, y)
      ((2 * Real.pi)⁻¹ • r • x)⟫_ℝ) / (1 + S.highScale m t * √(1 + ⟪(2 * Real.pi)⁻¹ • r • x,
        Bcomp ((S.bandPhase m t).1, y) ((2 * Real.pi)⁻¹ • r • x)⟫_ℝ)) =
    S.highScale m t * r / (1 + S.highScale m t * r) * √(r⁻¹ ^ 2 + I) /
      (1 - S.highScale m t * r / (1 + S.highScale m t * r) +
        S.highScale m t * r / (1 + S.highScale m t * r) * √(r⁻¹ ^ 2 + I))
  rw [hI, hK]
  generalize √(r⁻¹ ^ 2 + I) = s
  have h₁ : 0 < 1 + S.highScale m t * r := by positivity
  have h₂ : 1 - S.highScale m t * r / (1 + S.highScale m t * r) = 1 / (1 + S.highScale m t * r) := by
    field_simp
    ring
  rw [h₂, div_mul_eq_mul_div, ← add_div, div_div_div_cancel_right₀ h₁.ne', mul_assoc]

omit hQ₁ in
private theorem continuous_highScale (m : ℕ) : Continuous (S.highScale m) := by
  have hH : Continuous (S.bandScale m) := by
    unfold bandScale carrierScale
    fun_prop
  have hH₀ (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  exact hH.div (continuous_const.max ((continuous_const.div hH fun t ↦ (hH₀ t).ne').log fun t ↦
    (one_div_pos.mpr (hH₀ t)).ne')) fun t ↦ (zero_lt_one.trans_le (le_max_left _ _)).ne'

omit hQ₁ in
private theorem continuous_highSlot (hB : Continuous Bcomp) (m : ℕ) :
    Continuous (S.highSlot m) := by
  have hp : Continuous fun t ↦ (S.bandPhase m t).1 := (S.contDiff_bandPhase m).continuous.fst
  have hx : Continuous fun p : PT ↦ (2 * Real.pi)⁻¹ • p.2.2 :=
    continuous_snd.snd.fun_const_smul _
  have hK : Continuous fun p : PT ↦ S.highScale m p.1 * √(1 + ⟪(2 * Real.pi)⁻¹ • p.2.2,
      Bcomp ((S.bandPhase m p.1).1, p.2.1) ((2 * Real.pi)⁻¹ • p.2.2)⟫_ℝ) :=
    ((S.continuous_highScale m).comp continuous_fst).mul (continuous_const.add
      (hx.inner ((hB.comp ((hp.comp continuous_fst).prodMk continuous_snd.fst)).clm_apply hx))).sqrt
  refine hK.div (continuous_const.add hK) fun p ↦ ?_
  have := (S.highScale_pos m p.1).le
  positivity

omit hQ₁ in
private theorem contDiffAt_highScale (hδ : 0 < δ) {m : ℕ} (hk : S.k (S.σ m) ≤ Real.exp (-1)) {t : ℝ}
    (ht : 0 < t) : ContDiffAt ℝ ∞ (S.highScale m) t := by
  have hl : 1 ≤ Real.log (1 / S.k (S.σ m)) := by
    rw [one_div, Real.log_inv]
    have h := Real.log_le_log (S.k_pos _) hk
    rw [Real.log_exp] at h
    linarith only [h]
  have hne : Real.log (1 / S.k (S.σ m)) + δ * t ≠ 0 := by positivity
  have hH : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  refine (hH.contDiffAt.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    hne).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  exact (S.highScale_eq hδ hl hr.le).1

/-- The parameters of the chart at a fixed reference frequency `r`. -/
private def slotParameters (m : ℕ) (r : ℝ) (p : PT) : WeylPhaseAmbient × Space × ℝ × Space × ℝ :=
  ((S.bandPhase m p.1).1, p.2.1, S.highScale m p.1 * r / (1 + S.highScale m p.1 * r),
    r⁻¹ • p.2.2, r⁻¹)

omit hQ₁ in
private theorem slotParameters_mem (m : ℕ) (t : ℝ) {y ξ : Space}
    (hy : y ∈ closedBall (0 : Space) (outer + 1)) (hξ : 3 ≤ ‖(2 * Real.pi)⁻¹ • ξ‖) :
    S.slotParameters m (J ξ) (t, y, ξ) ∈ highCompactParameters (outer + 1) := by
  have ha := S.highScale_pos m t
  have hJ := japaneseBracket_pos ξ
  have h₁ := highDilated_sq_add ξ
  have hd : 0 < 1 + S.highScale m t * J ξ := by positivity
  have h3 : 3 ≤ ‖ξ‖ := by
    refine hξ.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)
    linarith only [Real.two_le_pi]
  have h₂ : (J ξ)⁻¹ ^ 2 ≤ 1 / 2 := by
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    have h := pow_le_pow_left₀ (by norm_num) (h3.trans (norm_le_japaneseBracket ξ)) 2
    linarith only [h]
  refine ⟨graph_join_large_rebased_phase_mem rate L₁ L₂ _ t, hy,
    ⟨by change 0 ≤ S.highScale m t * J ξ / _; positivity, (div_le_one hd).mpr
      (le_add_of_nonneg_left zero_le_one)⟩, h₁, ?_⟩
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  change (1 / 2 : ℝ) ^ 2 ≤ ‖(J ξ)⁻¹ • ξ‖ ^ 2
  linarith only [h₁, h₂]

/-- Near a point with a large covector the test is the chart. -/
private theorem highCompactTest_eventuallyEq (m : ℕ) {p : PT}
    (hξ : 3 ≤ ‖(2 * Real.pi)⁻¹ • p.2.2‖) {r : ℝ} (hr : 0 < r) :
    S.highCompactTest Q m =ᶠ[𝓝 p] fun p' ↦
      highCompactChart Bcomp (graphSourceCutoff ho (lt_add_one outer)) Q (S.slotParameters m r p') := by
  have hc : Continuous fun p : PT ↦ ‖(2 * Real.pi)⁻¹ • p.2.2‖ :=
    (continuous_snd.snd.fun_const_smul _).norm
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
    ((by norm_num : (2 : ℝ) < 3).trans_le hξ))] with p' hp'
  have he : r • r⁻¹ • p'.2.2 = p'.2.2 := smul_inv_smul₀ hr.ne' _
  have h := S.highCompactTest_chart hQ₁ m p'.1 p'.2.1 hr (x := r⁻¹ • p'.2.2) (by rw [he]; exact hp'.le)
  rw [he] at h
  exact h

variable {κ : ℝ} (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
  (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
  (hQ : ContDiff ℝ ∞ Q) {l₁ : ℝ} (hQ₀ : ∀ x : WeylTestAmbient, x.2.2.2.2 ≤ l₁ → Q x = 0)

include hB hQ₀ in
/-- Near each point the symbol is zero, or the time is positive and the covector is large. -/
private theorem highCutCompact_cases {χ : ℕ → ℝ → ℝ}
    (hχ : ∀ m, tsupport (χ m) ⊆ Ioi (0 : ℝ)) {k₀ : ℝ} {m : ℕ}
    (hk : S.k (S.σ m) ≤ k₀)
    (hlow : ∀ a ∈ Ioc (0 : ℝ) k₀, ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) (outer + 1),
      ∀ η : Space, l₁ ≤ a * √(1 + ⟪η, Bcomp (p, y) η⟫_ℝ) / (1 + a * √(1 + ⟪η, Bcomp (p, y) η⟫_ℝ)) →
        3 ≤ ‖η‖) (hδ : 0 ≤ δ) (p : PT) :
    (S.highCutCompact Q χ k₀ m =ᶠ[𝓝 p] fun _ ↦ 0) ∨
      (0 < p.1 ∧ p.2.1 ∈ closedBall (0 : Space) (outer + 1) ∧ 3 ≤ ‖(2 * Real.pi)⁻¹ • p.2.2‖) := by
  have hz {p' : PT} (h : χ m p'.1 * S.highCompactTest Q m p' = 0) :
      S.highCutCompact Q χ k₀ m p' = 0 := by
    simp only [highCutCompact, hk, ite_true, h]
  by_cases ht : p.1 ∈ tsupport (χ m)
  swap
  · left
    filter_upwards [continuous_fst.continuousAt.eventually
      ((isClosed_tsupport (χ m)).isOpen_compl.mem_nhds ht)] with p' hp'
    exact hz (by rw [image_eq_zero_of_notMem_tsupport hp', zero_mul])
  by_cases hy : p.2.1 ∈ tsupport (graphSourceCutoff ho (lt_add_one outer))
  swap
  · left
    filter_upwards [continuous_snd.fst.continuousAt.eventually
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)] with p' hp'
    refine hz ?_
    rw [S.highCompactTest_eq_slot hQ₁, image_eq_zero_of_notMem_tsupport hp', zero_mul, mul_zero]
  have hy' : p.2.1 ∈ closedBall (0 : Space) (outer + 1) :=
    ball_subset_closedBall ((graph_source_cutoff_spec ho (lt_add_one outer)).2.2.1 hy)
  rcases lt_or_ge (S.highSlot m p) l₁ with hl | hl
  · left
    filter_upwards [(S.continuous_highSlot hB.continuous m).continuousAt.eventually
      (gt_mem_nhds hl)] with p' hp'
    refine hz ?_
    rw [S.highCompactTest_eq_slot hQ₁, hQ₀ _ hp'.le, mul_zero, mul_zero, mul_zero]
  · have ht₀ : 0 < p.1 := hχ m ht
    exact .inr ⟨ht₀, hy', hlow _ ⟨S.highScale_pos m p.1, (S.highScale_le hδ m ht₀.le).trans hk⟩ _
      (graph_join_large_rebased_phase_mem rate L₁ L₂ _ p.1) _ hy' _ hl⟩

include hκ hB hell hQ hQ₀ in
/-- Section 8.7, for (8.13) on the face `k = ∞`: at small scales the compactified symbol of a test
which is zero for `l ≤ l₁` and independent of `k` is smooth in all variables and has order zero,
uniformly in the member of the sequence. -/
theorem exists_highCutCompact (hδ : 0 < δ) (hl₁ : 0 < l₁) {χ : ℕ → ℝ → ℝ}
    (hχs : ∀ m, ContDiff ℝ ∞ (χ m)) (hχ : ∀ m, tsupport (χ m) ⊆ Ioi (0 : ℝ))
    (hχ₁ : ∀ m t, |χ m t| ≤ 1) :
    ∃ k₀ > (0 : ℝ), VanishCloseHighSlices (closedBall (0 : Space) (outer + 1))
      (S.highCutCompact Q χ k₀) ∧ ∀ m, ContDiff ℝ ∞ (S.highCutCompact Q χ k₀ m) := by
  classical
  obtain ⟨k₁, hk₁, hlow₁⟩ := exists_highCompactLow hB.continuous (outer + 1) hl₁
  let k₀ := min k₁ (Real.exp (-1))
  have hk₀ : 0 < k₀ := lt_min hk₁ (Real.exp_pos _)
  have hlow := fun a (ha : a ∈ Ioc (0 : ℝ) k₀) ↦ hlow₁ a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩
  have hreg := highCompactParameters_subset hκ hell (outer + 1)
  have hχs' := (graph_source_cutoff_spec ho (lt_add_one outer)).1
  have hsmooth (m : ℕ) : ContDiff ℝ ∞ (S.highCutCompact Q χ k₀ m) := by
    by_cases hk : S.k (S.σ m) ≤ k₀
    · refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
      rcases S.highCutCompact_cases hQ₁ hB hQ₀ hχ hk hlow hδ.le p with h | ⟨ht, hy, hξ⟩
      · exact contDiffAt_const.congr_of_eventuallyEq h
      · have hJ := japaneseBracket_pos p.2.2
        have ha : ContDiffAt ℝ ∞ (fun p : PT ↦ S.highScale m p.1) p :=
          (S.contDiffAt_highScale hδ (hk.trans (min_le_right _ _)) ht).comp p contDiffAt_fst
        have hpar : ContDiffAt ℝ ∞ (S.slotParameters m (J p.2.2)) p := by
          refine ((contDiff_fst.comp (S.contDiff_bandPhase m)).comp contDiff_fst).contDiffAt.prodMk
            (contDiffAt_snd.fst.prodMk (((ha.mul contDiffAt_const).div
              (contDiffAt_const.add (ha.mul contDiffAt_const)) ?_).prodMk
                ((contDiffAt_snd.snd.const_smul _).prodMk contDiffAt_const)))
          have := (S.highScale_pos m p.1).le
          positivity
        have hc := (contDiffAt_highCompactChart hB hχs' hQ
          (hreg (S.slotParameters_mem m p.1 hy hξ))).comp p hpar
        refine (((hχs m).comp contDiff_fst).contDiffAt.mul hc).congr_of_eventuallyEq ?_
        filter_upwards [S.highCompactTest_eventuallyEq hQ₁ m hξ hJ] with p' hp'
        simp only [highCutCompact, hk, ite_true, hp']
        rfl
    · have he : S.highCutCompact Q χ k₀ m = fun _ ↦ 0 := by
        funext p
        simp only [highCutCompact, hk, ite_false]
      rw [he]
      exact contDiff_const
  refine ⟨k₀, hk₀, ?_, hsmooth⟩
  let A := {q : ℕ × PT // S.k (S.σ q.1) ≤ k₀ ∧ q.2.2.1 ∈ closedBall (0 : Space) (outer + 1) ∧
    3 ≤ ‖(2 * Real.pi)⁻¹ • q.2.2.2‖}
  let y (a : A) : Space := a.1.2.2.1
  let ξ (a : A) : Space := a.1.2.2.2
  let f (a : A) (x : Space × Space) : WeylPhaseAmbient × Space × ℝ × Space × ℝ :=
    ((S.bandPhase a.1.1 a.1.2.1).1, x.1, S.highScale a.1.1 a.1.2.1 * J (ξ a) /
      (1 + S.highScale a.1.1 a.1.2.1 * J (ξ a)), x.2, (J (ξ a))⁻¹)
  have hy (a : A) : y a ∈ closedBall (0 : Space) (outer + 1) := a.2.2.1
  have hmem (a : A) : f a (highDilatedPoint y ξ a) ∈ highCompactParameters (outer + 1) :=
    S.slotParameters_mem a.1.1 a.1.2.1 a.2.2.1 a.2.2.2
  have hf : LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ) f f :=
    (highJet_const isCompact_weylPhaseTorus fun a ↦ (hmem a).1).prodMk
      ((highJet_position hy).prodMk ((highJet_const isCompact_Icc fun a ↦ (hmem a).2.2.1).prodMk
        ((highJet_covector hy).prodMk (highJet_const (isCompact_Icc (a := (0 : ℝ)) (b := 1))
          fun a ↦ ⟨inv_nonneg.mpr (japaneseBracket_pos _).le,
            inv_le_one_of_one_le₀ (one_le_japaneseBracket _)⟩))))
  refine .of_charts (fun m ↦ (hsmooth m).continuous.measurable) (fun m t y ξ hy ↦ ?_)
    (isOpen_highCompactRegular hB.continuous) (isCompact_highCompactParameters (outer + 1)) hreg
    (fun x hx ↦ contDiffAt_highCompactChart hB hχs' hQ hx) hf (fun a ↦ ?_) hmem
    (c := fun a ↦ χ a.1.1 a.1.2.1) (fun a ↦ hχ₁ _ _) fun m t y' ξ' ↦ ?_
  · have hz : graphSourceCutoff ho (lt_add_one outer) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (ball_subset_closedBall
        ((graph_source_cutoff_spec ho (lt_add_one outer)).2.2.1 h))
    simp only [highCutCompact, S.highCompactTest_eq_slot hQ₁, hz, zero_mul, mul_zero, ite_self]
  · exact contDiffAt_const.prodMk (contDiffAt_fst.prodMk (contDiffAt_const.prodMk
      (contDiffAt_snd.prodMk contDiffAt_const)))
  · have hJ := japaneseBracket_pos ξ'
    have hD : ContinuousAt (fun x : Space × Space ↦ (t, x.1, J ξ' • x.2)) (y', (J ξ')⁻¹ • ξ') :=
      (continuous_const.prodMk (continuous_fst.prodMk
        (continuous_snd.fun_const_smul _))).continuousAt
    have hD₀ : (t, y', J ξ' • (J ξ')⁻¹ • ξ') = (t, y', ξ') := by rw [smul_inv_smul₀ hJ.ne']
    by_cases hk : S.k (S.σ m) ≤ k₀
    · have hcases := S.highCutCompact_cases hQ₁ hB hQ₀ hχ hk hlow hδ.le (t, y', ξ')
      rcases hcases with h | ⟨ht, hy', hξ⟩
      · right
        rw [← hD₀] at h
        exact hD.eventually h
      · left
        refine ⟨⟨(m, t, y', ξ'), hk, hy', hξ⟩, rfl, rfl, ?_⟩
        have h := S.highCompactTest_eventuallyEq hQ₁ m hξ hJ
        rw [← hD₀] at h
        filter_upwards [hD.eventually h] with x hx
        simp only [highCutCompact, hk, ite_true, hx, slotParameters, inv_smul_smul₀ hJ.ne']
        rfl
    · right
      exact .of_forall fun x ↦ by simp only [highCutCompact, hk, ite_false]

end GraphJoinFailureSequence

end NLW
