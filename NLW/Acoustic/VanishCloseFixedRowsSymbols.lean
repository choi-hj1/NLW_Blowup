module

public import NLW.Acoustic.VanishCloseSymbolsCompare
public import NLW.Acoustic.LogFaceMeasureIdentification
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth symbols of the positive system

Lemma 8.8. The symbols of the rows are functions of the compactified slow variables. With `m` the
magnitude of the carrier slot, computed with a comparison metric `B`, and a smooth metric `b`, the
metric ratio is `s = ⟨b d, d⟩ ^ (1 / 2)` and the frequency is `k = s (2 π m) / ⟨B d, d⟩ ^ (1 / 2)`.
The bracket of the operators, `H Λ`, differs from `2 π m / ⟨B d, d⟩ ^ (1 / 2)` by `H²` times a
smooth symbol. Outside the actual range of the variables the quadratic forms are modified so that
the metric ratio is smooth on the whole ambient space; the other symbols are smooth on compact parts
of the slots.

* `fixedRowsFloor`: the modification, equal to the identity above `κ / 2`.
* `fixedRowsRatio`: the metric ratio.
* `fixedRowsBase`, `fixedRowsLength`: the two forms of the bracket.
* `fixedRowsGap`: their difference divided by `H²`.
* `fixedRows_contDiff_mul`: a symbol localized in the slots is smooth.
-/

public section

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- A smooth modification of the identity which is at least `κ / 4`, and equal to the identity above
`κ / 2`. -/
@[expose] def fixedRowsFloor (κ t : ℝ) : ℝ :=
  κ / 4 + (t - κ / 4) * Real.smoothTransition ((t - κ / 4) / (κ / 4))

theorem contDiff_fixedRowsFloor (κ : ℝ) : ContDiff ℝ ∞ (fixedRowsFloor κ) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

theorem le_fixedRowsFloor {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : κ / 4 ≤ fixedRowsFloor κ t := by
  refine le_add_of_nonneg_right ?_
  by_cases ht : t ≤ κ / 4
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), mul_zero]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem fixedRowsFloor_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : 0 < fixedRowsFloor κ t :=
  (by positivity : 0 < κ / 4).trans_le (le_fixedRowsFloor hκ t)

theorem fixedRowsFloor_eq {κ t : ℝ} (hκ : 0 < κ) (ht : κ / 2 ≤ t) : fixedRowsFloor κ t = t := by
  have h : 1 ≤ (t - κ / 4) / (κ / 4) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [fixedRowsFloor, Real.smoothTransition.one_of_one_le h]
  ring

/-- The metric ratio `⟨b d, d⟩ ^ (1 / 2)` of a smooth metric, in the slow variables. -/
@[expose] def fixedRowsRatio (κ : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (x : WeylTestAmbient) : ℝ :=
  Real.sqrt (fixedRowsFloor κ (vanishCloseQuad (b (x.1, x.2.1)) x.2.2.1))

theorem fixedRowsRatio_pos {κ : ℝ} (hκ : 0 < κ)
    (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (x : WeylTestAmbient) :
    0 < fixedRowsRatio κ b x := Real.sqrt_pos.mpr (fixedRowsFloor_pos hκ _)

theorem contDiff_fixedRowsRatio {κ : ℝ} (hκ : 0 < κ)
    {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fixedRowsRatio κ b) := by
  have h₁ : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ b (x.1, x.2.1) :=
    hb.comp (contDiff_fst.prodMk contDiff_snd.fst)
  have h₂ : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.2.1 := contDiff_snd.snd.fst
  have h₃ : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦
      vanishCloseQuad (b (x.1, x.2.1)) x.2.2.1 :=
    ((h₁.clm_apply h₂).inner ℝ h₂).add (contDiff_const.sub (h₂.norm_sq ℝ))
  exact ((contDiff_fixedRowsFloor κ).comp h₃).sqrt fun x ↦ (fixedRowsFloor_pos hκ _).ne'

/-- The bracket of the frequency at the principal order, in the slow variables. -/
@[expose] def fixedRowsBase (κ : ℝ) (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (x : WeylTestAmbient) : ℝ :=
  2 * Real.pi * graphJoinCompactMagnitude x / fixedRowsRatio κ B x

/-- The slots in a compact part of the open interval. -/
@[expose] def fixedRowsSlots (a b : ℝ) : Set WeylTestAmbient := {x | x.2.2.2.1 ∈ Icc a b}

theorem isClosed_fixedRowsSlots (a b : ℝ) : IsClosed (fixedRowsSlots a b) :=
  isClosed_Icc.preimage (by fun_prop : Continuous fun x : WeylTestAmbient ↦ x.2.2.2.1)

theorem fixedRowsMagnitude_pos {a b : ℝ} (ha : 0 < a) (hb : b < 1) {x : WeylTestAmbient}
    (hx : x ∈ fixedRowsSlots a b) : 0 < graphJoinCompactMagnitude x :=
  div_pos (ha.trans_le hx.1) (sub_pos.mpr (hx.2.trans_lt hb))

theorem contDiffAt_fixedRowsMagnitude {a b : ℝ} (hb : b < 1) {x : WeylTestAmbient}
    (hx : x ∈ fixedRowsSlots a b) : ContDiffAt ℝ ∞ graphJoinCompactMagnitude x := by
  have hu : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.2.2.1 := by fun_prop
  exact hu.contDiffAt.div (contDiffAt_const.sub hu.contDiffAt) (sub_pos.mpr (hx.2.trans_lt hb)).ne'

theorem fixedRowsBase_pos {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hb : b < 1)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) {x : WeylTestAmbient}
    (hx : x ∈ fixedRowsSlots a b) : 0 < fixedRowsBase κ B x :=
  div_pos (mul_pos Real.two_pi_pos (fixedRowsMagnitude_pos ha hb hx)) (fixedRowsRatio_pos hκ B x)

theorem contDiffAt_fixedRowsBase {κ a b : ℝ} (hκ : 0 < κ) (hb : b < 1)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : ContDiff ℝ ∞ B) {x : WeylTestAmbient}
    (hx : x ∈ fixedRowsSlots a b) : ContDiffAt ℝ ∞ (fixedRowsBase κ B) x :=
  (contDiffAt_const.mul (contDiffAt_fixedRowsMagnitude hb hx)).div
    (contDiff_fixedRowsRatio hκ hB).contDiffAt (fixedRowsRatio_pos hκ B x).ne'

/-- The bracket `H Λ` of the operators, in the slow variables and the scale. -/
@[expose] def fixedRowsLength (κ c : ℝ) (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (w : ℝ × WeylTestAmbient) : ℝ :=
  Real.sqrt (fixedRowsFloor (2 * c ^ 2) (fixedRowsBase κ B w.2 ^ 2 +
    w.1 ^ 2 * (1 - (2 * Real.pi) ^ 2 / fixedRowsRatio κ B w.2 ^ 2)))

theorem fixedRowsLength_pos {c : ℝ} (hc : 0 < c) (κ : ℝ)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (w : ℝ × WeylTestAmbient) :
    0 < fixedRowsLength κ c B w := Real.sqrt_pos.mpr (fixedRowsFloor_pos (by positivity) _)

/-- The difference of the two brackets divided by the square of the scale. -/
@[expose] def fixedRowsGap (κ c : ℝ) (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (w : ℝ × WeylTestAmbient) : ℝ :=
  (1 - (2 * Real.pi) ^ 2 / fixedRowsRatio κ B w.2 ^ 2) /
    (fixedRowsLength κ c B w + fixedRowsBase κ B w.2)

section Joint

variable {κ c a b : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

theorem contDiff_fixedRows_defect (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ fun w : ℝ × WeylTestAmbient ↦
      1 - (2 * Real.pi) ^ 2 / fixedRowsRatio κ B w.2 ^ 2 :=
  contDiff_const.sub (contDiff_const.div
    (((contDiff_fixedRowsRatio hκ hB).comp contDiff_snd).pow 2)
    fun w ↦ pow_ne_zero 2 (fixedRowsRatio_pos hκ B w.2).ne')

theorem contDiffAt_fixedRowsLength (hκ : 0 < κ) (hc : 0 < c) (hb : b < 1) (hB : ContDiff ℝ ∞ B)
    {w : ℝ × WeylTestAmbient} (hw : w.2 ∈ fixedRowsSlots a b) :
    ContDiffAt ℝ ∞ (fixedRowsLength κ c B) w := by
  have h₁ : ContDiffAt ℝ ∞ (fun w : ℝ × WeylTestAmbient ↦ fixedRowsBase κ B w.2) w :=
    (contDiffAt_fixedRowsBase hκ hb hB hw).comp w contDiffAt_snd
  exact ((contDiff_fixedRowsFloor _).contDiffAt.comp w ((h₁.pow 2).add ((contDiffAt_fst.pow 2).mul
    (contDiff_fixedRows_defect hκ hB).contDiffAt))).sqrt
      (fixedRowsFloor_pos (by positivity) _).ne'

theorem contDiffAt_fixedRowsGap (hκ : 0 < κ) (hc : 0 < c) (ha : 0 < a) (hb : b < 1)
    (hB : ContDiff ℝ ∞ B) {w : ℝ × WeylTestAmbient} (hw : w.2 ∈ fixedRowsSlots a b) :
    ContDiffAt ℝ ∞ (fixedRowsGap κ c B) w :=
  (contDiff_fixedRows_defect hκ hB).contDiffAt.div ((contDiffAt_fixedRowsLength hκ hc hb hB hw).add
    ((contDiffAt_fixedRowsBase hκ hb hB hw).comp w contDiffAt_snd))
    (add_pos (fixedRowsLength_pos hc κ B w) (fixedRowsBase_pos hκ ha hb B hw)).ne'

/-- A symbol localized in a compact part of the slots is smooth if its factor is smooth there. -/
theorem fixedRows_contDiff_mul {φ : WeylTestAmbient → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b) {G : ℝ × WeylTestAmbient → ℝ}
    (hG : ∀ w : ℝ × WeylTestAmbient, w.2 ∈ fixedRowsSlots a b → ContDiffAt ℝ ∞ G w) :
    ContDiff ℝ ∞ fun w : ℝ × WeylTestAmbient ↦ φ w.2 * G w := by
  refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
  by_cases hw : w.2 ∈ fixedRowsSlots a b
  · exact (hφ.comp contDiff_snd).contDiffAt.mul (hG w hw)
  · have ho : {v : ℝ × WeylTestAmbient | v.2 ∉ fixedRowsSlots a b} ∈ nhds w :=
      ((isClosed_fixedRowsSlots a b).isOpen_compl.preimage continuous_snd).mem_nhds hw
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ho] with v hv
    have : φ v.2 = 0 := by_contra fun h ↦ hv (hφs _ h)
    rw [this, zero_mul]

end Joint

end NLW
