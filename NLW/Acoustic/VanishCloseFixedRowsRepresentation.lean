module

public import NLW.Acoustic.VanishCloseFixedRowsData
public import NLW.Acoustic.VanishCloseFixedRowsOperators
public import NLW.Acoustic.VanishCloseSlotCovAssembly

import all NLW.Acoustic.VanishCloseGapExtractionWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quantized weight and slot symbol

Lemmas 8.8 and 8.9. For the metric ratio `s` of a smooth metric and the frequency `g m`, the weight
`φ diag (s, 1) M diag (s, 1)` and the slot symbol are matrices of real symbols of the slow variables
with coefficients depending on the fast angle. The slot symbol is the fast derivative of the weight,
plus the product of the weight with the generator, plus the adjoint of this product.

* `fixedRowsFactor`: the frequency factor `g`.
* `vanishCloseGapSymbol_eq_fixedRows`: the slot symbol in terms of the scalar symbols.
* `fixedRowsSymbolOp`, `fixedRows_symbolOp_sum`: the operators of the symbols.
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

section Symbols

variable {κ : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {φ : WeylTestAmbient → ℝ}

/-- The ratio of the frequency of the metric `b` to the magnitude computed with `B`. -/
@[expose] def fixedRowsFactor (κ : ℝ) (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (x : WeylTestAmbient) : ℝ :=
  2 * Real.pi * fixedRowsRatio κ b x / fixedRowsRatio κ B x

theorem fixedRowsFactor_pos (hκ : 0 < κ) (x : WeylTestAmbient) : 0 < fixedRowsFactor κ B b x :=
  div_pos (mul_pos Real.two_pi_pos (fixedRowsRatio_pos hκ b x)) (fixedRowsRatio_pos hκ B x)

theorem contDiff_fixedRowsFactor (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fixedRowsFactor κ B b) :=
  (contDiff_const.mul (contDiff_fixedRowsRatio hκ hb)).div (contDiff_fixedRowsRatio hκ hB)
    fun x ↦ (fixedRowsRatio_pos hκ B x).ne'

/-- The power of the metric ratio in the entry `(i, j)` of the weight times the generator. -/
@[expose] def fixedRowsRowIndex (i j : Fin 2) : ℕ :=
  if j = 1 then fixedRowsPower i else fixedRowsPower i + 1

theorem fixedRowsRowIndex_le (i j : Fin 2) : fixedRowsRowIndex i j ≤ 2 := by
  have := fixedRowsPower_le i
  unfold fixedRowsRowIndex
  split <;> omega

/-- The coefficient of the frequency in the weight times the generator. -/
@[expose] def fixedRowsRowK (M : CMat) (i j : Fin 2) : ℂ := if j = 1 then M i 0 else -M i 1

/-- The coefficient of the reciprocal frequency in the weight times the generator. -/
@[expose] def fixedRowsRowI (M : CMat) (v : ℝ) (i j : Fin 2) : ℂ :=
  if j = 1 then 0 else -(M i 1 * v)

/-- The coefficient of the frequency in the adjoint of the generator times the weight. -/
@[expose] def fixedRowsColK (M : CMat) (i j : Fin 2) : ℂ := if i = 1 then M 0 j else -M 1 j

/-- The coefficient of the reciprocal frequency in the adjoint of the generator times the weight. -/
@[expose] def fixedRowsColI (M : CMat) (v : ℝ) (i j : Fin 2) : ℂ :=
  if i = 1 then 0 else -(M 1 j * v)

theorem conj_fixedRowsRowK {M : CMat} (hM : M.IsHermitian) (i j : Fin 2) :
    conj (fixedRowsRowK M i j) = fixedRowsColK M j i := by
  have h (k l : Fin 2) : conj (M k l) = M l k := hM.apply l k
  unfold fixedRowsRowK fixedRowsColK
  split <;> simp [h]

theorem conj_fixedRowsRowI {M : CMat} (hM : M.IsHermitian) (v : ℝ) (i j : Fin 2) :
    conj (fixedRowsRowI M v i j) = fixedRowsColI M v j i := by
  have h (k l : Fin 2) : conj (M k l) = M l k := hM.apply l k
  unfold fixedRowsRowI fixedRowsColI
  split <;> simp [h]

/-- The entries of the weight. -/
theorem slotCovWeightSymbol_eq_fixedRows (M : CMat) (x : WeylTestAmbient) (i j : Fin 2) :
    slotCovWeightSymbol φ (fixedRowsRatio κ b) M x i j =
      M i j * (fixedRowsSymE κ b φ (fixedRowsPower i + fixedRowsPower j) x : ℂ) := by
  simp only [slotCovWeightSymbol, fixedRowsSymE, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot, fixedRowsPower] <;> ring

/-- Lemma 8.9: the entries of the slot symbol. -/
theorem vanishCloseGapSymbol_eq_fixedRows (hκ : 0 < κ) (V : C(ℝ, ℝ)) {a b₁ : ℝ} (ha : 0 < a)
    (hb₁ : b₁ < 1) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁) (R : ℝ → CMat) (z : Circle)
    (x : WeylTestAmbient) (i j : Fin 2) :
    vanishCloseGapSymbol V (fixedRowsFactor κ B b) (fixedRowsRatio κ b) φ R (z, x) i j =
      deriv R (Complex.arg z) i j *
          (fixedRowsSymE κ b φ (fixedRowsPower i + fixedRowsPower j) x : ℂ) +
        (fixedRowsRowK (R (Complex.arg z)) i j *
            (fixedRowsSymK κ B b φ (fixedRowsRowIndex i j) x : ℂ) +
          fixedRowsRowI (R (Complex.arg z)) (V (Complex.arg z)) i j *
            (fixedRowsSymI κ B b φ (fixedRowsPower i) x : ℂ)) +
        (fixedRowsColK (R (Complex.arg z)) i j *
            (fixedRowsSymK κ B b φ (fixedRowsRowIndex j i) x : ℂ) +
          fixedRowsColI (R (Complex.arg z)) (V (Complex.arg z)) i j *
            (fixedRowsSymI κ B b φ (fixedRowsPower j) x : ℂ)) := by
  have hs₀ (x : WeylTestAmbient) := (fixedRowsRatio_pos hκ b x).ne'
  rw [vanishCloseGapSymbol_eq_slotCov hs₀ ha hb₁ hφs, Matrix.add_apply, Matrix.add_apply,
    slotCovWeightSymbol_eq_fixedRows]
  by_cases hx : φ x = 0
  · simp [slotCovWeightSymbol, fixedRowsSymE, fixedRowsSymK, fixedRowsSymI, hx]
  have hψ := slotCovCutoff_eq_one ha hb₁ (hφs x hx)
  have hs : (fixedRowsRatio κ b x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs₀ x)
  have hbase : (fixedRowsBase κ B x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fixedRowsBase_pos hκ ha hb₁ B (hφs x hx)).ne'
  have hk : fixedRowsFactor κ B b x * graphJoinCompactMagnitude x =
      fixedRowsRatio κ b x * fixedRowsBase κ B x := by
    rw [fixedRowsFactor, fixedRowsBase]
    ring
  simp only [slotCovGenerator, hψ, one_mul, hk, fixedRowsSymE, fixedRowsSymK, fixedRowsSymI,
    slotCovWeightSymbol, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, add_assoc]
  generalize deriv R (Complex.arg z) = R'
  generalize R (Complex.arg z) = M
  generalize V (Complex.arg z) = v
  generalize fixedRowsRatio κ b x = s at *
  generalize fixedRowsBase κ B x = m at *
  fin_cases i <;> fin_cases j <;>
    simp [vanishCloseGapRoot, fixedRowsPower, fixedRowsRowIndex, fixedRowsRowK, fixedRowsRowI,
      fixedRowsColK, fixedRowsColI] <;> field_simp <;> ring

end Symbols

section Operators

variable {outer κ β C : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ} {p : WeylPhaseAmbient} {H : ℝ}

/-- The operator of a real symbol at one phase and one scale. -/
@[expose] def fixedRowsSymbolOp {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (p : WeylPhaseAmbient) (H : ℝ)
    (F : WeylTestAmbient → ℝ) : Op := fixedRowsOperator (fixedRowsAmplitude ho B F p H)

/-- A complex combination of real symbols is quantized by the combination of their operators. -/
theorem fixedRows_symbolOp_sum (hB : FixedRowsFrame outer κ β B) (hp : p ∈ weylPhaseTorus)
    (hH : 0 ≤ H) {ι : Type*} [Fintype ι] {F : ι → WeylTestAmbient → ℝ}
    (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (hC : ∀ k, FixedRowsAmp C (fixedRowsAmplitude hB.outer_pos B (F k) p H)) (c : ι → ℂ)
    {G : WeylTestAmbient → ℂ} (hG : ∀ x, G x = ∑ k, c k * (F k x : ℂ)) (u : L²) :
    (∑ k, c k • fixedRowsSymbolOp hB.outer_pos B p H (F k)) u =ᵐ[volume]
      weylFourierOp volume (fun z ξ ↦ 𝓕 (compactWeylTestWithDirection B
        (fun y ↦ (graphSourceCutoff hB.outer_pos (lt_add_one outer) y : ℂ))
        (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2) G p H
        (max 1 (Real.log (1 / H))) ξ) z) u := by
  have hT (k : ι) := slotCovTest_fixedRowsTest hB.outer_pos hB.pos hB.smooth (hB.lower p hp) (hF k) hH
  have hamp (z ξ : Space) : 𝓕 (compactWeylTestWithDirection B
      (fun y ↦ (graphSourceCutoff hB.outer_pos (lt_add_one outer) y : ℂ))
      (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2) G p H
      (max 1 (Real.log (1 / H))) ξ) z =
      ∑ k, c k * fixedRowsAmplitude hB.outer_pos B (F k) p H z ξ := by
    have hi (k : ι) := (Real.fourierIntegral_convergent_iff z).2
      (((hT k).contDiff ξ).continuous.integrable_of_hasCompactSupport ((hT k).hasCompactSupport ξ)
        (μ := volume))
    simp only [fixedRowsAmplitude, Real.fourier_eq, ← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ (hi k).const_mul _]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    change _ * (_ * (_ * G (fixedRowsPoint B p H ξ y))) =
      ∑ k, c k * (_ * (_ * (_ * (F k (fixedRowsPoint B p H ξ y) : ℂ))))
    rw [hG, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h₁ : ∀ᵐ x, ∀ k ∈ Finset.univ, Integrable fun z ↦
      fixedRowsAmplitude hB.outer_pos B (F k) p H z (x - (1 / 2 : ℝ) • z) * u (x - z) :=
    (Finset.eventually_all _).mpr fun k _ ↦
      ((hC k).op_le (Lp.stronglyMeasurable u).measurable (fixedRowsLe_coe u)).1
  have h₂ : (∑ k, c k • fixedRowsSymbolOp hB.outer_pos B p H (F k)) u =ᵐ[volume] fun x ↦
      ∑ k, c k * weylFourierOp volume (fixedRowsAmplitude hB.outer_pos B (F k) p H) u x := by
    have h₃ : ∀ᵐ x, ∀ k ∈ Finset.univ, (c k • fixedRowsSymbolOp hB.outer_pos B p H (F k) u) x =
        c k * weylFourierOp volume (fixedRowsAmplitude hB.outer_pos B (F k) p H) u x :=
      (Finset.eventually_all _).mpr fun k _ ↦ by
        filter_upwards [Lp.coeFn_smul (c k) (fixedRowsSymbolOp hB.outer_pos B p H (F k) u),
          fixedRowsOperator_ae (hC k) u] with x e₁ e₂
        rw [e₁, Pi.smul_apply, smul_eq_mul]
        exact congrArg _ e₂
    simp only [sum_apply, smul_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun k ↦ c k • fixedRowsSymbolOp hB.outer_pos B p H (F k) u), h₃] with x e₁ e₂
    rw [e₁, Finset.sum_apply]
    exact Finset.sum_congr rfl e₂
  filter_upwards [h₁, h₂] with x hx e₂
  rw [e₂]
  unfold weylFourierOp
  simp only [hamp, Finset.sum_mul, ← integral_const_mul]
  rw [← integral_finsetSum _ fun k hk ↦ (hx k hk).const_mul (c k)]
  exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm)

end Operators

end NLW
