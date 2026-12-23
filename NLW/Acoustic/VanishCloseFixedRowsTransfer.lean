module

public import NLW.Acoustic.VanishCloseFixedRowsOperators
public import NLW.Acoustic.VanishCloseFixedRowsSliceCompare
public import NLW.Acoustic.VanishCloseFixedRowsSlotSymbol
public import NLW.Acoustic.VanishCloseFixedRowsWeight

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Transfer of the slot symbols between the two pairs

Lemmas 8.8 and 8.9. On one time slice the operators of all scalar slot symbols are compared at once,
with one constant for all symbols. The constant in front of the distance of the metrics does not
depend on the smooth metric.

* `fixedRowsSlotTwist`: a slot symbol with `m` powers of the metric ratio removed.
* `FixedRowsTransferBound`: the estimate for given constants.
* `exists_fixedRows_transfer`: the comparison.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- A slot symbol with `m` powers of the metric ratio removed. -/
@[expose] def fixedRowsSlotTwist (κ : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (φ g s : WeylTestAmbient → ℝ) (l : Fin 3) (n m : ℕ) : WeylTestAmbient → ℝ :=
  fixedRowsTwist κ b (fixedRowsSlotFactor φ g s l n) fun t ↦ t⁻¹ ^ m

theorem fixedRowsSlotTwist_zero (κ : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (φ g s : WeylTestAmbient → ℝ) (l : Fin 3) (n : ℕ) :
    fixedRowsSlotTwist κ b φ g s l n 0 = fixedRowsSlotFactor φ g s l n := by
  funext x
  rw [fixedRowsSlotTwist, fixedRowsTwist, pow_zero, mul_one]

/-- The norm of a difference of two operators on `L²`, from functions which represent the inputs. -/
theorem norm_fixedRowsOperator_sub_le {q q' : Space → Space → ℂ} {C C' e : ℝ} (hq : FixedRowsAmp C q)
    (hq' : FixedRowsAmp C' q') {u u' : L²} {f f' : Space → ℂ} (hu : u =ᵐ[volume] f)
    (hu' : u' =ᵐ[volume] f')
    (h : FixedRowsLe (fun x ↦ weylFourierOp volume q f x - weylFourierOp volume q' f' x) e) :
    ‖fixedRowsOperator q u - fixedRowsOperator q' u'‖ ≤ e := by
  have hrep {q : Space → Space → ℂ} {C : ℝ} (hq : FixedRowsAmp C q) {u : L²} {f : Space → ℂ}
      (hu : u =ᵐ[volume] f) : fixedRowsOperator q u =ᵐ[volume] weylFourierOp volume q f := by
    refine (fixedRowsOperator_ae hq u).trans (.of_forall fun x ↦ integral_congr_ae ?_)
    have h := ((volume : Measure Space).measurePreserving_sub_left x).quasiMeasurePreserving.ae hu
    filter_upwards [h] with z hz
    rw [hz]
  have h₁ : (fun x ↦ weylFourierOp volume q f x - weylFourierOp volume q' f' x) =ᵐ[volume]
      (fixedRowsOperator q u - fixedRowsOperator q' u' : L²) := by
    filter_upwards [hrep hq hu, hrep hq' hu', Lp.coeFn_sub (fixedRowsOperator q u)
      (fixedRowsOperator q' u')] with x h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, h₁, h₂]
  exact (Lp.norm_def _).trans_le (h.congr h₁).2

/-- The estimate on one slice between a pair `(root (χ w), χ T)` with the metric root of `A` and the pair
`(Λ w, P₁ T)`, for a family of symbols `F l n m`: replacing `m` by `m + 1` in the first
component corresponds to the metric root. The bounds `a₁, …, a₅` are the ones of `w`, of `Λ w`, of its part at
low frequencies, of `T`, and of its part at intermediate frequencies. -/
@[expose] def FixedRowsTransferBound {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (κ r L c₁ η C C' : ℝ)
    (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (F : Fin 3 → ℕ → ℕ → WeylTestAmbient → ℝ) : Prop :=
  ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
    ∀ (A : Space → Space →L[ℝ] Space) (ε : ℝ), ContDiff ℝ ∞ A → FixedRowsJets L A →
    (∀ y, r ≤ ‖y‖ → A y = ContinuousLinearMap.id ℝ Space) →
    (∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) → FixedRowsJets ε (fun y ↦ A y - b (p, y)) →
    ∀ G : Fin 3 → Fin 3 → Space → ℝ, (∀ i j y, G i j y = A y (EuclideanSpace.single j 1) i) →
    ∀ (w T : Space → ℂ) (D a₁ a₂ a₃ a₄ a₅ : ℝ), Measurable w → (∀ x, J x * ‖w x‖ ≤ D) →
    FixedRowsLe w a₁ → FixedRowsLe (fun x ↦ Λ x • w x) a₂ →
    FixedRowsLe (fun x ↦ (1 - graphJoinSignedCutoff H x) • (Λ x • w x)) a₃ →
    Measurable (weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift G)
      fun x ↦ graphJoinSignedCutoff H x • w x) → Measurable T → FixedRowsLe T a₄ →
    FixedRowsLe (fun x ↦ fixedRowsGate (c₁ / 4) (H * Λ x) • T x) a₅ →
    ∀ u u' : Fin 2 → L², (u 0 =ᵐ[volume] fun x ↦ Λ x • w x) →
    (u 1 =ᵐ[volume] fun x ↦ carrierP σ₁ (H / η) x • T x) →
    (u' 0 =ᵐ[volume] weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift G)
      fun x ↦ graphJoinSignedCutoff H x • w x) →
    (u' 1 =ᵐ[volume] fun x ↦ graphJoinSignedCutoff H x • T x) →
    ∀ l, ∀ n ≤ 2, ∀ m ≤ 1, ∀ j,
    ‖fixedRowsOperator (fixedRowsAmplitude ho B (F l n (m + fixedRowsPower j)) p H) (u' j) -
      fixedRowsOperator (fixedRowsAmplitude ho B (F l n m) p H) (u j)‖ ≤
      C * (a₁ + a₃ + a₅) + (C * ε + C' * H) * a₂ + C * H * a₄

variable {outer κ β a₀ a b₁ : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ g s : WeylTestAmbient → ℝ}

/-- Lemmas 8.8 and 8.9: on one slice, the operators of the slot symbols applied to the pair `(root
(χ w), χ T)` and to the pair `(Λ w, Π₁ T)`. -/
theorem exists_fixedRows_transfer (hB : FixedRowsFrame outer κ β B) (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁)
    (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ x, 0 < g x) (hs : ContDiff ℝ ∞ s) {η : ℝ} (hη : 0 < η)
    (hηc : 4 * η ≤ a₀ / Real.sqrt β) (r L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : WeylPhaseAmbient × Space → Space →L[ℝ] Space, ContDiff ℝ ∞ b →
        (∀ p ∈ weylPhaseTorus, FixedRowsJets L fun y ↦ b (p, y)) →
        (∀ p ∈ weylPhaseTorus, ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ) →
        (∀ l, ∀ n ≤ 2, ∀ m ≤ 2, ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, FixedRowsAmp C
          (fixedRowsAmplitude hB.outer_pos B (fixedRowsSlotTwist κ b φ g s l n m) p H)) ∧
        ∃ C' : ℝ, 0 ≤ C' ∧ FixedRowsTransferBound hB.outer_pos B κ r L (a₀ / Real.sqrt β) η C C' b
          (fixedRowsSlotTwist κ b φ g s) := by
  have ha' : 0 < a := ha₀.trans_le ha
  have hF (l : Fin 3) (n : ℕ) := contDiff_fixedRowsSlotFactor hg hg₀ hs hφ ha' hb₁ hφs l n
  have hFs (l : Fin 3) (n : ℕ) (x : WeylTestAmbient) (hx : fixedRowsSlotFactor φ g s l n x ≠ 0) :
      x ∈ fixedRowsSlots a b₁ := hφs x (fixedRowsSlotFactor_ne_zero hx)
  choose c₀ hc₀ h₀ using fun i : Fin 3 × Fin 3 × Fin 3 ↦
    exists_fixedRowsTwist_amp hB (hF i.1 i.2.1) (contDiffAt_fixedRows_inv_pow i.2.2) L
  choose c₁ hc₁ h₁ using fun i : Fin 3 × Fin 3 × Fin 3 ↦
    exists_fixedRows_first_compare hB ha₀ ha hb₁ (hF i.1 i.2.1) (hFs i.1 i.2.1) i.2.2 r L
  choose c₂ hc₂ h₂ using fun i : Fin 3 × Fin 3 × Fin 3 ↦
    exists_fixedRows_second_compare hB ha₀ ha hb₁ (hF i.1 i.2.1) (hFs i.1 i.2.1) hη hηc i.2.2 L
  let C := ∑ i, (c₀ i + c₁ i + c₂ i)
  have hCi (i) : c₀ i + c₁ i + c₂ i ≤ C := Finset.single_le_sum (f := fun i ↦ c₀ i + c₁ i + c₂ i)
    (fun i _ ↦ add_nonneg (add_nonneg (hc₀ i) (hc₁ i)) (hc₂ i)) (Finset.mem_univ i)
  have hC : 0 ≤ C := (add_nonneg (add_nonneg (hc₀ 0) (hc₁ 0)) (hc₂ 0)).trans (hCi 0)
  refine ⟨C, hC, fun b hb hbL hbκ ↦ ?_⟩
  have hamp (l : Fin 3) (n : ℕ) (hn : n ≤ 2) (m : ℕ) (hm : m ≤ 2) (H : ℝ) (hH : H ∈ Ioc (0 : ℝ) 1)
      (p : WeylPhaseAmbient) (hp : p ∈ weylPhaseTorus) : FixedRowsAmp C
        (fixedRowsAmplitude hB.outer_pos B (fixedRowsSlotTwist κ b φ g s l n m) p H) := by
    let i : Fin 3 × Fin 3 × Fin 3 := (l, ⟨n, by omega⟩, ⟨m, by omega⟩)
    exact (h₀ i b hb hbL H hH p hp).mono (by linarith [hCi i, hc₁ i, hc₂ i])
  refine ⟨hamp, ?_⟩
  choose c₃ hc₃ h₃ using fun i ↦ h₁ i b hb hbL hbκ
  have hCi' (i) : c₃ i ≤ ∑ i, c₃ i := Finset.single_le_sum (fun i _ ↦ hc₃ i) (Finset.mem_univ i)
  refine ⟨∑ i, c₃ i, Finset.sum_nonneg fun i _ ↦ hc₃ i, ?_⟩
  intro H hH p hp A ε hA hAL hAr hAκ hAε G hG w T D a₁ a₂ a₃ a₄ a₅ hw hD ha₁ ha₂ ha₃ hZ hT ha₄ ha₅
    u u' hu₀ hu₁ hu'₀ hu'₁ l n hn m hm j
  have n₁ := ha₁.nonneg
  have n₂ := ha₂.nonneg
  have n₃ := ha₃.nonneg
  have n₄ := ha₄.nonneg
  have n₅ := ha₅.nonneg
  have nε := hAε.nonneg
  have nH := hH.1.le
  let i : Fin 3 × Fin 3 × Fin 3 := (l, ⟨n, by omega⟩, ⟨m, by omega⟩)
  have k₀ := hc₀ i
  have k₁ : c₁ i ≤ C := by linarith [hCi i, hc₂ i]
  have k₂ : c₂ i ≤ C := by linarith [hCi i, hc₁ i]
  have hS : 0 ≤ ∑ i, c₃ i := (hc₃ i).trans (hCi' i)
  have q₁ := hamp l n hn (m + fixedRowsPower j) (by have := fixedRowsPower_le j; omega) H hH p hp
  have q₂ := hamp l n hn m (by omega) H hH p hp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · refine (norm_fixedRowsOperator_sub_le q₁ q₂ hu'₀ hu₀ (h₃ i H hH p hp A ε hA hAL hAr hAκ hAε G hG w D
      a₁ a₂ a₃ hw hD ha₁ ha₂ ha₃ hZ)).trans ?_
    have e₁ := mul_le_mul_of_nonneg_right k₁ n₁
    have e₂ := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right k₁ nε)
      (mul_le_mul_of_nonneg_right (hCi' i) nH)) n₂
    have e₃ := mul_le_mul_of_nonneg_right k₁ n₃
    have e₄ := mul_nonneg hC n₅
    have e₅ := mul_nonneg (mul_nonneg hC nH) n₄
    linarith
  · refine (norm_fixedRowsOperator_sub_le q₁ q₂ hu'₁ hu₁ (h₂ i b hb hbL H hH p hp T a₄ a₅ hT ha₄
      ha₅)).trans ?_
    have e₁ := mul_le_mul_of_nonneg_right k₂ n₅
    have e₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k₂ nH) n₄
    have e₃ := mul_nonneg hC n₁
    have e₄ := mul_nonneg hC n₃
    have e₅ := mul_nonneg (add_nonneg (mul_nonneg hC nε) (mul_nonneg hS nH)) n₂
    linarith

end NLW
