module

public import NLW.Acoustic.VanishCloseHighFaceCharts
public import NLW.Acoustic.VanishCloseHighFaceModes

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseHighFaceBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The compactified tests on `k = ∞`

Section 8.7, for (8.13) on the face `k = ∞`: a smooth test of the extraction which is zero for small
relative magnitudes `l` (the relative frequency `k̂` of the paper) and does not depend on the
magnitude `k` is to give symbols of order zero, uniformly in the scale and up to `l = ∞`. This file
sets up the compact chart for it and shows that at small scales a lower bound for `l` puts the
covector at large size. The order zero statement is not proved here (see
`VanishCloseHighFaceSymbol`).

* `exists_highCompactLow`: at small scales a lower bound for `l` gives a lower bound for the
covector.
* `highCompactChart`: the test as a function of parameters in a compact set.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Chart" => WeylPhaseAmbient × Space × ℝ × Space × ℝ

/-- The square of the metric length in the chart, `e² + ⟨c x, B (c x)⟩` with `c = 1 / (2 π)`. -/
@[expose] def highCompactLengthSq (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (g : Chart) : ℝ :=
  g.2.2.2.2 ^ 2 + ⟪(2 * Real.pi)⁻¹ • g.2.2.2.1, B (g.1, g.2.1) ((2 * Real.pi)⁻¹ • g.2.2.2.1)⟫_ℝ

/-- The compactified test in the chart `(p, y, s, x, e)`, with `s = a ⟨ξ⟩ / (1 + a ⟨ξ⟩)` for the ratio `a`
of the scales, `x = ξ / ⟨ξ⟩` and `e = 1 / ⟨ξ⟩`. -/
@[expose] def highCompactChart (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ : Space → ℝ)
    (Q : WeylTestAmbient → ℝ) (g : Chart) : ℝ :=
  χ g.2.1 * Q (g.1, g.2.1, ‖g.2.2.2.1‖⁻¹ • g.2.2.2.1, (1, g.2.2.1 * √(highCompactLengthSq B g) /
    (1 - g.2.2.1 + g.2.2.1 * √(highCompactLengthSq B g))))

/-- The compact set of parameters. -/
@[expose] def highCompactParameters (R : ℝ) : Set Chart :=
  weylPhaseTorus ×ˢ (closedBall (0 : Space) R ×ˢ (Icc (0 : ℝ) 1 ×ˢ
    {w : Space × ℝ | ‖w.1‖ ^ 2 + w.2 ^ 2 = 1 ∧ 1 / 2 ≤ ‖w.1‖}))

theorem isCompact_highCompactParameters (R : ℝ) : IsCompact (highCompactParameters R) := by
  refine isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod (isCompact_Icc.prod ?_))
  refine ((isCompact_closedBall (0 : Space) 1).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    ).of_isClosed_subset ?_ fun w hw ↦ ⟨?_, ?_⟩
  · exact (isClosed_eq ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2))
      continuous_const).inter (isClosed_le continuous_const continuous_fst.norm)
  · refine mem_closedBall_zero_iff.mpr ((sq_le_one_iff₀ (norm_nonneg _)).mp ?_)
    linarith only [hw.1, sq_nonneg w.2]
  · refine abs_le.mp ((sq_le_one_iff_abs_le_one _).mp ?_)
    linarith only [hw.1, sq_nonneg ‖w.1‖]

private theorem continuous_highCompactLengthSq {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : Continuous B) : Continuous (highCompactLengthSq B) := by
  unfold highCompactLengthSq
  have hx : Continuous fun g : Chart ↦ (2 * Real.pi)⁻¹ • g.2.2.2.1 :=
    continuous_snd.snd.snd.fst.fun_const_smul _
  exact (continuous_snd.snd.snd.snd.pow 2).add
    (hx.inner ((hB.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply hx))

/-- The set of parameters at which the chart is smooth. -/
@[expose] def highCompactRegular (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Set Chart :=
  {g | g.2.2.2.1 ≠ 0 ∧ 0 < highCompactLengthSq B g ∧
    0 < 1 - g.2.2.1 + g.2.2.1 * √(highCompactLengthSq B g)}

theorem isOpen_highCompactRegular {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : Continuous B) : IsOpen (highCompactRegular B) := by
  have hl := continuous_highCompactLengthSq hB
  have hs : Continuous fun g : Chart ↦ g.2.2.1 := continuous_snd.snd.fst
  exact (isOpen_ne_fun continuous_snd.snd.snd.fst continuous_const).inter
    ((isOpen_lt continuous_const hl).inter
      (isOpen_lt continuous_const ((continuous_const.sub hs).add (hs.mul hl.sqrt))))

/-- The compact set of parameters is regular for an elliptic metric. -/
theorem highCompactParameters_subset {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (R : ℝ) : highCompactParameters R ⊆ highCompactRegular B := by
  rintro ⟨p, y, s, x, e⟩ ⟨hp, -, hs, -, hx⟩
  have hx₀ : 0 < ‖x‖ := one_half_pos.trans_le hx
  have hl : 0 < highCompactLengthSq B (p, y, s, x, e) := by
    have h := hell p hp y ((2 * Real.pi)⁻¹ • x)
    have h₁ : 0 < κ * ‖(2 * Real.pi)⁻¹ • x‖ ^ 2 := by
      rw [norm_smul]
      have := norm_pos_iff.mpr (inv_ne_zero Real.two_pi_pos.ne')
      positivity
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (h₁.trans_le h)
  refine ⟨norm_pos_iff.mp hx₀, hl, ?_⟩
  have hr := Real.sqrt_pos.mpr hl
  rcases hs.1.eq_or_lt with h | h
  · change 0 < 1 - s + s * _
    rw [show s = 0 from h.symm]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (mul_pos h hr)

theorem contDiffAt_highCompactChart {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : ContDiff ℝ ∞ B) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) {Q : WeylTestAmbient → ℝ}
    (hQ : ContDiff ℝ ∞ Q) {g : Chart} (hg : g ∈ highCompactRegular B) :
    ContDiffAt ℝ ∞ (highCompactChart B χ Q) g := by
  obtain ⟨hx, hl, hd⟩ := hg
  have cy : ContDiff ℝ ∞ fun g : Chart ↦ g.2.1 := contDiff_snd.fst
  have cs : ContDiff ℝ ∞ fun g : Chart ↦ g.2.2.1 := contDiff_snd.snd.fst
  have cx : ContDiff ℝ ∞ fun g : Chart ↦ g.2.2.2.1 := contDiff_snd.snd.snd.fst
  have ce : ContDiff ℝ ∞ fun g : Chart ↦ g.2.2.2.2 := contDiff_snd.snd.snd.snd
  have cx' : ContDiff ℝ ∞ fun g : Chart ↦ (2 * Real.pi)⁻¹ • g.2.2.2.1 := cx.const_smul _
  have cl : ContDiff ℝ ∞ (highCompactLengthSq B) := (ce.pow 2).add
    (cx'.inner ℝ ((hB.comp (contDiff_fst.prodMk cy)).clm_apply cx'))
  have cr := cl.contDiffAt.sqrt hl.ne'
  have cn : ContDiffAt ℝ ∞ (fun g : Chart ↦ ‖g.2.2.2.1‖⁻¹ • g.2.2.2.1) g :=
    ((cx.contDiffAt.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul cx.contDiffAt
  have cq := (cs.contDiffAt.mul cr).div
    ((contDiffAt_const.sub cs.contDiffAt).add (cs.contDiffAt.mul cr)) hd.ne'
  exact (hχ.comp cy).contDiffAt.mul (hQ.contDiffAt.comp g (contDiffAt_fst.prodMk
    (cy.contDiffAt.prodMk (cn.prodMk (contDiffAt_const.prodMk cq)))))

/-- At small scales a lower bound for the relative magnitude gives a lower bound for the covector. -/
theorem exists_highCompactLow {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : Continuous B) (R : ℝ) {l₁ : ℝ} (hl₁ : 0 < l₁) :
    ∃ k₀ > (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) k₀, ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) R,
      ∀ η : Space, l₁ ≤ a * √(1 + ⟪η, B (p, y) η⟫_ℝ) / (1 + a * √(1 + ⟪η, B (p, y) η⟫_ℝ)) →
        3 ≤ ‖η‖ := by
  obtain ⟨M, hM⟩ := ((isCompact_weylPhaseTorus.prod
    (isCompact_closedBall (0 : Space) R)).image hB).isBounded.exists_norm_le
  let M' := max M 0
  let K₁ := √(1 + 9 * M')
  have hM' : 0 ≤ M' := le_max_right _ _
  have hK₁ : 0 < K₁ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨l₁ / (2 * K₁), by positivity, fun a ha p hp y hy η h ↦ ?_⟩
  by_contra! hη
  have hK : √(1 + ⟪η, B (p, y) η⟫_ℝ) ≤ K₁ := by
    refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
    have h₁ := (real_inner_le_norm η (B (p, y) η)).trans
      (mul_le_mul_of_nonneg_left ((B (p, y)).le_opNorm η) (norm_nonneg η))
    have h₂ : ‖B (p, y)‖ ≤ M' := (hM _ ⟨(p, y), ⟨hp, hy⟩, rfl⟩).trans (le_max_left _ _)
    have h₃ : ‖η‖ ^ 2 ≤ 9 := by
      have h := pow_le_pow_left₀ (norm_nonneg η) hη.le 2
      linarith only [h]
    calc _ ≤ ‖η‖ * (‖B (p, y)‖ * ‖η‖) := h₁
      _ = ‖B (p, y)‖ * ‖η‖ ^ 2 := by ring
      _ ≤ M' * 9 := mul_le_mul h₂ h₃ (sq_nonneg _) hM'
      _ = 9 * M' := mul_comm _ _
  have hs : 0 ≤ a * √(1 + ⟪η, B (p, y) η⟫_ℝ) := mul_nonneg ha.1.le (Real.sqrt_nonneg _)
  have h₁ : a * √(1 + ⟪η, B (p, y) η⟫_ℝ) ≤ l₁ / 2 := by
    refine (mul_le_mul ha.2 hK (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h₂ := h.trans ((div_le_self hs (le_add_of_nonneg_right hs)).trans h₁)
  linarith only [h₂, hl₁]

end NLW
