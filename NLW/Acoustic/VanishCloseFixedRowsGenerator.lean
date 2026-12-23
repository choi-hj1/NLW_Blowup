module

public import NLW.Acoustic.VanishCloseFixedRowsRepresentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The operators of the covariance at one time

Lemmas 8.8 and 8.9. Let `Q`, `T` and `L` quantize the weight, its fast derivative and the slot
symbol at one time. Then `L = T + P + P^*`, where `P` quantizes the product of the weight with the
generator. The real pairing of `T u + 2 Q v - L u` with `u` is therefore twice the real pairing of
`Q v - P u` with `u`, which is the one estimated in `exists_fixedRows_pairing`.

* `FixedRowsBounded`: bounded amplitudes of the symbols.
* `fixedRowsWeightEntry`, `fixedRowsRowEntry`, `fixedRowsColEntry`: the entries of `Q`, `P`, `P^*`.
* `represents_fixedRows_weight`, `represents_fixedRows_gap`: the representations.
* `re_inner_fixedRows_remainder`: the pairing identity.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => L² →L[ℂ] L²
local notation "PairOp" => Pair →L[ℂ] Pair

variable {outer κ β C : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ} {p : WeylPhaseAmbient} {H : ℝ}

/-- The amplitudes of the symbols of the weight and of its products with the frequency are bounded
at one phase and one scale. -/
structure FixedRowsBounded {outer : ℝ} (ho : 0 < outer) (C κ : ℝ)
    (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (φ : WeylTestAmbient → ℝ)
    (p : WeylPhaseAmbient) (H : ℝ) : Prop where
  ratio : ∀ n ≤ 2, FixedRowsAmp C (fixedRowsAmplitude ho B (fixedRowsSymE κ b φ n) p H)
  freq : ∀ n ≤ 2, FixedRowsAmp C (fixedRowsAmplitude ho B (fixedRowsSymK κ B b φ n) p H)
  inverse : ∀ n ≤ 1, FixedRowsAmp C (fixedRowsAmplitude ho B (fixedRowsSymI κ B b φ n) p H)

theorem fixedRowsPower_add_le (i j : Fin 2) : fixedRowsPower i + fixedRowsPower j ≤ 2 :=
  add_le_add (fixedRowsPower_le i) (fixedRowsPower_le j)

section Entries

/-- The entries of the quantized weight. -/
@[expose] def fixedRowsWeightEntry {outer : ℝ} (ho : 0 < outer) (κ : ℝ)
    (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (φ : WeylTestAmbient → ℝ)
    (p : WeylPhaseAmbient) (H : ℝ) (M : CMat) (i j : Fin 2) : Op :=
  M i j • fixedRowsSymbolOp ho B p H (fixedRowsSymE κ b φ (fixedRowsPower i + fixedRowsPower j))

/-- The entries of the quantized product of the weight with the generator. -/
@[expose] def fixedRowsRowEntry {outer : ℝ} (ho : 0 < outer) (κ : ℝ)
    (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (φ : WeylTestAmbient → ℝ)
    (p : WeylPhaseAmbient) (H : ℝ) (M : CMat) (v : ℝ) (i j : Fin 2) : Op :=
  fixedRowsRowK M i j • fixedRowsSymbolOp ho B p H (fixedRowsSymK κ B b φ (fixedRowsRowIndex i j)) +
    fixedRowsRowI M v i j • fixedRowsSymbolOp ho B p H (fixedRowsSymI κ B b φ (fixedRowsPower i))

/-- The entries of the quantized adjoint product. -/
@[expose] def fixedRowsColEntry {outer : ℝ} (ho : 0 < outer) (κ : ℝ)
    (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (φ : WeylTestAmbient → ℝ)
    (p : WeylPhaseAmbient) (H : ℝ) (M : CMat) (v : ℝ) (i j : Fin 2) : Op :=
  fixedRowsColK M i j • fixedRowsSymbolOp ho B p H (fixedRowsSymK κ B b φ (fixedRowsRowIndex j i)) +
    fixedRowsColI M v i j • fixedRowsSymbolOp ho B p H (fixedRowsSymI κ B b φ (fixedRowsPower j))

end Entries

/-- The symbols are smooth. -/
structure FixedRowsSmooth (κ : ℝ) (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (φ : WeylTestAmbient → ℝ) : Prop where
  ratio : ∀ n, ContDiff ℝ ∞ (fixedRowsSymE κ b φ n)
  freq : ∀ n, ContDiff ℝ ∞ (fixedRowsSymK κ B b φ n)
  inverse : ∀ n, ContDiff ℝ ∞ (fixedRowsSymI κ B b φ n)

theorem fixedRowsSmooth (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B) (hb : ContDiff ℝ ∞ b) {a b₁ : ℝ}
    (ha : 0 < a) (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁) :
    FixedRowsSmooth κ B b φ := by
  have hr := contDiff_fixedRowsRatio hκ hb
  have hbs {x : WeylTestAmbient} (hx : x ∈ fixedRowsSlots a b₁) := contDiffAt_fixedRowsBase hκ hb₁ hB hx
  have sm {G : WeylTestAmbient → ℝ} (hG : ∀ x ∈ fixedRowsSlots a b₁, ContDiffAt ℝ ∞ G x) :
      ContDiff ℝ ∞ fun x ↦ φ x * G x :=
    (fixedRows_contDiff_mul (G := fun w ↦ G w.2) hφ hφs fun w hw ↦ (hG w.2 hw).comp w contDiffAt_snd).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  exact ⟨fun n ↦ sm fun x _ ↦ (hr.pow n).contDiffAt,
    fun n ↦ sm fun x hx ↦ (hr.pow (n + 1)).contDiffAt.mul (hbs hx),
    fun n ↦ sm fun x hx ↦ (hr.pow n).contDiffAt.mul
      ((hbs hx).inv (fixedRowsBase_pos hκ ha hb₁ B hx).ne')⟩

section Represents

/-- The quantized weight. -/
theorem represents_fixedRows_weight (hB : FixedRowsFrame outer κ β B) (hp : p ∈ weylPhaseTorus)
    (hH : 0 ≤ H) (hs : FixedRowsSmooth κ B b φ) (hC : FixedRowsBounded hB.outer_pos C κ B b φ p H)
    (M : CMat) :
    SlotCovRepresents (slotCovEval B
      (fun y ↦ (graphSourceCutoff hB.outer_pos (lt_add_one outer) y : ℂ))
      (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2)
      (slotCovWeightSymbol φ (fixedRowsRatio κ b) M) p H (max 1 (Real.log (1 / H))))
      (slotCovMatrixOp (fixedRowsWeightEntry hB.outer_pos κ B b φ p H M)) := by
  refine slotCovRepresents_matrixOp fun i j u ↦ ?_
  have h := fixedRows_symbolOp_sum hB hp hH (ι := Unit)
    (F := fun _ ↦ fixedRowsSymE κ b φ (fixedRowsPower i + fixedRowsPower j)) (fun _ ↦ hs.ratio _)
    (fun _ ↦ hC.ratio _ (fixedRowsPower_add_le i j)) (fun _ ↦ M i j)
    (G := fun x ↦ slotCovWeightSymbol φ (fixedRowsRatio κ b) M x i j)
    (fun x ↦ by rw [slotCovWeightSymbol_eq_fixedRows, Finset.univ_unique, Finset.sum_singleton]) u
  rw [Finset.univ_unique, Finset.sum_singleton] at h
  exact h

/-- Lemma 8.9: the quantized slot symbol is `T + P + P^*`. -/
theorem represents_fixedRows_gap (hB : FixedRowsFrame outer κ β B) (hp : p ∈ weylPhaseTorus)
    (hH : 0 ≤ H) (hs : FixedRowsSmooth κ B b φ) (hC : FixedRowsBounded hB.outer_pos C κ B b φ p H)
    (V : C(ℝ, ℝ)) {a b₁ : ℝ} (ha : 0 < a) (hb₁ : b₁ < 1)
    (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁) (R : ℝ → CMat) (z : Circle) :
    SlotCovRepresents (slotCovEval B
      (fun y ↦ (graphSourceCutoff hB.outer_pos (lt_add_one outer) y : ℂ))
      (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2)
      (fun x ↦ vanishCloseGapSymbol V (fixedRowsFactor κ B b) (fixedRowsRatio κ b) φ R (z, x)) p H
      (max 1 (Real.log (1 / H))))
      (slotCovMatrixOp fun i j ↦
        fixedRowsWeightEntry hB.outer_pos κ B b φ p H (deriv R (Complex.arg z)) i j +
          fixedRowsRowEntry hB.outer_pos κ B b φ p H (R (Complex.arg z)) (V (Complex.arg z)) i j +
          fixedRowsColEntry hB.outer_pos κ B b φ p H (R (Complex.arg z)) (V (Complex.arg z)) i j) := by
  refine slotCovRepresents_matrixOp fun i j u ↦ ?_
  let F : Fin 5 → WeylTestAmbient → ℝ :=
    ![fixedRowsSymE κ b φ (fixedRowsPower i + fixedRowsPower j),
      fixedRowsSymK κ B b φ (fixedRowsRowIndex i j), fixedRowsSymI κ B b φ (fixedRowsPower i),
      fixedRowsSymK κ B b φ (fixedRowsRowIndex j i), fixedRowsSymI κ B b φ (fixedRowsPower j)]
  let c : Fin 5 → ℂ := ![deriv R (Complex.arg z) i j, fixedRowsRowK (R (Complex.arg z)) i j,
    fixedRowsRowI (R (Complex.arg z)) (V (Complex.arg z)) i j, fixedRowsColK (R (Complex.arg z)) i j,
    fixedRowsColI (R (Complex.arg z)) (V (Complex.arg z)) i j]
  have hF (k : Fin 5) : ContDiff ℝ ∞ (F k) := by
    fin_cases k
    · exact hs.ratio _
    · exact hs.freq _
    · exact hs.inverse _
    · exact hs.freq _
    · exact hs.inverse _
  have hFC (k : Fin 5) : FixedRowsAmp C (fixedRowsAmplitude hB.outer_pos B (F k) p H) := by
    fin_cases k
    · exact hC.ratio _ (fixedRowsPower_add_le i j)
    · exact hC.freq _ (fixedRowsRowIndex_le i j)
    · exact hC.inverse _ (fixedRowsPower_le i)
    · exact hC.freq _ (fixedRowsRowIndex_le j i)
    · exact hC.inverse _ (fixedRowsPower_le j)
  have h := fixedRows_symbolOp_sum hB hp hH hF hFC c (G := fun x ↦
    vanishCloseGapSymbol V (fixedRowsFactor κ B b) (fixedRowsRatio κ b) φ R (z, x) i j) (fun x ↦ by
      rw [vanishCloseGapSymbol_eq_fixedRows hB.pos V ha hb₁ hφs, Fin.sum_univ_five]
      simp only [c, F, Matrix.cons_val]
      ring) u
  have e : (∑ k, c k • fixedRowsSymbolOp hB.outer_pos B p H (F k)) =
      fixedRowsWeightEntry hB.outer_pos κ B b φ p H (deriv R (Complex.arg z)) i j +
        fixedRowsRowEntry hB.outer_pos κ B b φ p H (R (Complex.arg z)) (V (Complex.arg z)) i j +
        fixedRowsColEntry hB.outer_pos κ B b φ p H (R (Complex.arg z)) (V (Complex.arg z)) i j := by
    rw [Fin.sum_univ_five]
    simp only [c, F, Matrix.cons_val, fixedRowsWeightEntry, fixedRowsRowEntry, fixedRowsColEntry]
    abel
  rw [e] at h
  exact h

end Represents

section Pairing

/-- The operator of a matrix of entries, tested against the operator of the adjoint entries. -/
theorem inner_slotCovMatrixOp {A A' : Fin 2 → Fin 2 → Op}
    (h : ∀ i j u v, inner ℂ (A i j u) v = inner ℂ u (A' j i v)) (u v : Pair) :
    inner ℂ (slotCovMatrixOp A u) v = inner ℂ u (slotCovMatrixOp A' v) := by
  simp only [PiLp.inner_apply, slotCovMatrixOp_apply, sum_inner, inner_sum, h]
  exact Finset.sum_comm

variable {ho : 0 < outer}

theorem inner_fixedRowsSymbolOp {F : WeylTestAmbient → ℝ}
    (hF : FixedRowsAmp C (fixedRowsAmplitude ho B F p H)) (c c' : ℂ) (hc : conj c = c') (u v : L²) :
    inner ℂ ((c • fixedRowsSymbolOp ho B p H F) u) v =
      inner ℂ u ((c' • fixedRowsSymbolOp ho B p H F) v) := by
  rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, hc]
  exact congrArg _ (inner_fixedRowsOperator hF (conj_fixedRowsAmplitude ho F p H) u v)

/-- The quantized Hermitian weight is self-adjoint. -/
theorem inner_fixedRows_weight (hC : FixedRowsBounded ho C κ B b φ p H) {M : CMat}
    (hM : M.IsHermitian) (u v : Pair) :
    inner ℂ (slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M) u) v =
      inner ℂ u (slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M) v) := by
  refine inner_slotCovMatrixOp (fun i j u v ↦ ?_) u v
  rw [fixedRowsWeightEntry, fixedRowsWeightEntry, add_comm (fixedRowsPower j)]
  exact inner_fixedRowsSymbolOp (hC.ratio _ (fixedRowsPower_add_le i j)) _ _ (hM.apply j i) u v

/-- The two products are adjoint. -/
theorem inner_fixedRows_row (hC : FixedRowsBounded ho C κ B b φ p H) {M : CMat}
    (hM : M.IsHermitian) (v₀ : ℝ) (u v : Pair) :
    inner ℂ (slotCovMatrixOp (fixedRowsRowEntry ho κ B b φ p H M v₀) u) v =
      inner ℂ u (slotCovMatrixOp (fixedRowsColEntry ho κ B b φ p H M v₀) v) := by
  refine inner_slotCovMatrixOp (fun i j u v ↦ ?_) u v
  rw [fixedRowsRowEntry, fixedRowsColEntry, add_apply, add_apply, inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·)
    (inner_fixedRowsSymbolOp (hC.freq _ (fixedRowsRowIndex_le i j)) _ _ (conj_fixedRowsRowK hM i j) u v)
    (inner_fixedRowsSymbolOp (hC.inverse _ (fixedRowsPower_le i)) _ _
      (conj_fixedRowsRowI hM v₀ i j) u v)

/-- The field `Q v - P u` on the frequency side. -/
theorem inner_fixedRows_remainder (hC : FixedRowsBounded ho C κ B b φ p H) (M : CMat) (v₀ : ℝ)
    {u v : Pair} {U W : Fin 2 → Space → ℂ} (hU : ∀ i, u i =ᵐ[volume] U i)
    (hW : ∀ i, v i =ᵐ[volume] W i) :
    inner ℂ u (slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M) v -
        slotCovMatrixOp (fixedRowsRowEntry ho κ B b φ p H M v₀) u) =
      ∑ i, ∫ x, fixedRowsRemainder v₀ M (fun n ↦ fixedRowsAmplitude ho B (fixedRowsSymE κ b φ n) p H)
        (fun n ↦ fixedRowsAmplitude ho B (fixedRowsSymK κ B b φ n) p H)
        (fun n ↦ fixedRowsAmplitude ho B (fixedRowsSymK κ B b φ (n + 1)) p H)
        (fun n ↦ fixedRowsAmplitude ho B (fixedRowsSymI κ B b φ n) p H) U W i x * conj (U i x) := by
  -- the action on an almost everywhere representative
  have hop {F : WeylTestAmbient → ℝ} (hF : FixedRowsAmp C (fixedRowsAmplitude ho B F p H)) {f : L²}
      {g : Space → ℂ} (hfg : f =ᵐ[volume] g) : fixedRowsSymbolOp ho B p H F f =ᵐ[volume]
        weylFourierOp volume (fixedRowsAmplitude ho B F p H) g := by
    refine (fixedRowsOperator_ae hF f).trans (.of_forall fun x ↦ integral_congr_ae ?_)
    have h := (((volume : Measure Space).measurePreserving_sub_left x).quasiMeasurePreserving).ae hfg
    filter_upwards [h] with z hz
    rw [hz]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have hi := fixedRowsPower_le i
  let E (n : ℕ) := fixedRowsSymbolOp ho B p H (fixedRowsSymE κ b φ n)
  let K (n : ℕ) := fixedRowsSymbolOp ho B p H (fixedRowsSymK κ B b φ n)
  let I (n : ℕ) := fixedRowsSymbolOp ho B p H (fixedRowsSymI κ B b φ n)
  have he : (slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M) v -
      slotCovMatrixOp (fixedRowsRowEntry ho κ B b φ p H M v₀) u) i =
      (M i 0 • E (fixedRowsPower i + 1) (v 0) + M i 1 • E (fixedRowsPower i) (v 1)) -
        ((-M i 1 • K (fixedRowsPower i + 1) (u 0) + -(M i 1 * v₀) • I (fixedRowsPower i) (u 0)) +
          (M i 0 • K (fixedRowsPower i) (u 1) + (0 : ℂ) • I (fixedRowsPower i) (u 1))) := by
    rw [PiLp.sub_apply, slotCovMatrixOp_apply, slotCovMatrixOp_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    rfl
  rw [he]
  filter_upwards [hU i, hop (hC.ratio _ (Nat.succ_le_succ hi)) (hW 0),
    hop (hC.ratio _ (hi.trans one_le_two)) (hW 1), hop (hC.freq _ (Nat.succ_le_succ hi)) (hU 0),
    hop (hC.inverse _ hi) (hU 0), hop (hC.freq _ (hi.trans one_le_two)) (hU 1),
    Lp.coeFn_sub (M i 0 • E (fixedRowsPower i + 1) (v 0) + M i 1 • E (fixedRowsPower i) (v 1))
      ((-M i 1 • K (fixedRowsPower i + 1) (u 0) + -(M i 1 * v₀) • I (fixedRowsPower i) (u 0)) +
        (M i 0 • K (fixedRowsPower i) (u 1) + (0 : ℂ) • I (fixedRowsPower i) (u 1))),
    Lp.coeFn_add (M i 0 • E (fixedRowsPower i + 1) (v 0)) (M i 1 • E (fixedRowsPower i) (v 1)),
    Lp.coeFn_add (-M i 1 • K (fixedRowsPower i + 1) (u 0) + -(M i 1 * v₀) • I (fixedRowsPower i) (u 0))
      (M i 0 • K (fixedRowsPower i) (u 1) + (0 : ℂ) • I (fixedRowsPower i) (u 1)),
    Lp.coeFn_add (-M i 1 • K (fixedRowsPower i + 1) (u 0)) (-(M i 1 * v₀) • I (fixedRowsPower i) (u 0)),
    Lp.coeFn_add (M i 0 • K (fixedRowsPower i) (u 1)) ((0 : ℂ) • I (fixedRowsPower i) (u 1)),
    Lp.coeFn_smul (M i 0) (E (fixedRowsPower i + 1) (v 0)),
    Lp.coeFn_smul (M i 1) (E (fixedRowsPower i) (v 1)),
    Lp.coeFn_smul (-M i 1) (K (fixedRowsPower i + 1) (u 0)),
    Lp.coeFn_smul (-(M i 1 * v₀)) (I (fixedRowsPower i) (u 0)),
    Lp.coeFn_smul (M i 0) (K (fixedRowsPower i) (u 1)),
    Lp.coeFn_smul (0 : ℂ) (I (fixedRowsPower i) (u 1))]
    with x h₀ h₁ h₂ h₃ h₄ h₅ a₁ a₂ a₃ a₄ a₅ s₁ s₂ s₃ s₄ s₅ s₆
  rw [RCLike.inner_apply, h₀, a₁, Pi.sub_apply, a₂, a₃, Pi.add_apply, Pi.add_apply, a₄, a₅,
    Pi.add_apply, Pi.add_apply, s₁, s₂, s₃, s₄, s₅, s₆]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h₁, h₂, h₃, h₄, h₅, fixedRowsRemainder]
  ring

/-- Lemma 8.9: the real pairing of `T u + 2 Q v - L u` with `u`. -/
theorem re_inner_fixedRows_remainder (hC : FixedRowsBounded ho C κ B b φ p H) {M : CMat}
    (hM : M.IsHermitian) (M' : CMat) (v₀ : ℝ) {u v : Pair} {U W : Fin 2 → Space → ℂ}
    (hU : ∀ i, u i =ᵐ[volume] U i) (hW : ∀ i, v i =ᵐ[volume] W i) :
    (inner ℂ u (slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M') u +
        slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M) v -
        slotCovMatrixOp (fun i j ↦ fixedRowsWeightEntry ho κ B b φ p H M' i j +
          fixedRowsRowEntry ho κ B b φ p H M v₀ i j + fixedRowsColEntry ho κ B b φ p H M v₀ i j) u)).re +
      (inner ℂ u (slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M) v)).re =
      2 * (∑ i, ∫ x, fixedRowsRemainder v₀ M
        (fun n ↦ fixedRowsAmplitude ho B (fixedRowsSymE κ b φ n) p H)
        (fun n ↦ fixedRowsAmplitude ho B (fixedRowsSymK κ B b φ n) p H)
        (fun n ↦ fixedRowsAmplitude ho B (fixedRowsSymK κ B b φ (n + 1)) p H)
        (fun n ↦ fixedRowsAmplitude ho B (fixedRowsSymI κ B b φ n) p H) U W i x *
          conj (U i x)).re := by
  rw [← inner_fixedRows_remainder hC M v₀ hU hW]
  have hL : slotCovMatrixOp (fun i j ↦ fixedRowsWeightEntry ho κ B b φ p H M' i j +
      fixedRowsRowEntry ho κ B b φ p H M v₀ i j + fixedRowsColEntry ho κ B b φ p H M v₀ i j) =
      slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ p H M') +
        slotCovMatrixOp (fixedRowsRowEntry ho κ B b φ p H M v₀) +
        slotCovMatrixOp (fixedRowsColEntry ho κ B b φ p H M v₀) := by
    rw [← map_add, ← map_add]
    rfl
  have h₁ := inner_fixedRows_row hC hM v₀ u u
  have h₂ : (inner ℂ u (slotCovMatrixOp (fixedRowsColEntry ho κ B b φ p H M v₀) u)).re =
      (inner ℂ u (slotCovMatrixOp (fixedRowsRowEntry ho κ B b φ p H M v₀) u)).re := by
    rw [← h₁, ← inner_conj_symm, Complex.conj_re]
  rw [hL]
  simp only [add_apply, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re, h₂]
  ring

end Pairing

end NLW
