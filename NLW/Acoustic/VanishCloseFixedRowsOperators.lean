module

public import NLW.Acoustic.VanishCloseFixedRowsPairing
public import NLW.Acoustic.VanishCloseRowsSlices

import NLW.Scalar.WeakRegular
import NLW.Scalar.LowCrossTime
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Quantized amplitudes acting on curves in `L²`

Appendix B.4, (B.19). An amplitude with rapid decay in the shift defines a bounded operator on `L²`
of the frequency. For a real symbol the operator is self-adjoint. For amplitudes and fields which
are jointly measurable in time and frequency the operators map square integrable curves to square
integrable curves.

* `fixedRowsOperator`: the operator with a given amplitude.
* `norm_fixedRowsOperator_le`, `inner_fixedRowsOperator`: its norm, and the symmetry.
* `memLp_fixedRowsOperator_curve`: the action on curves.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ComplexConjugate

namespace NLW

local notation "ST" => ℝ × Space
local notation "J" => japaneseBracket
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => L² →L[ℂ] L²

open scoped Classical in
/-- The operator on `L²` with a given Weyl amplitude, and zero if there is none. -/
@[expose] def fixedRowsOperator (q : Space → Space → ℂ) : Op :=
  if h : ∃ A : Op, ∀ u : L², A u =ᵐ[volume] weylFourierOp volume q u then h.choose else 0

/-- The decay weight of the amplitudes is integrable. -/
theorem integrable_fixedRows_decay : Integrable fun z : Space ↦ (J z ^ (8 : ℕ))⁻¹ := by
  refine integrable_fixedRows_weight.mono'
    (measurable_fixedRows_japaneseBracket.pow_const 8).inv.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (fixedRows_inv_nonneg z 8)]
  simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)

variable {q : Space → Space → ℂ} {C : ℝ}

theorem fixedRowsLe_coe (u : L²) : FixedRowsLe u ‖u‖ := ⟨Lp.memLp u, (Lp.norm_def u).ge⟩

theorem fixedRowsOperator_ae (hq : FixedRowsAmp C q) (u : L²) :
    fixedRowsOperator q u =ᵐ[volume] weylFourierOp volume q u := by
  obtain ⟨A, hA, -⟩ := exists_weylFourierOp_clm (μ := (volume : Measure Space)) hq.measurable
    (integrable_fixedRows_decay.const_mul C) (.of_forall hq.norm_le)
  have h : ∃ A : Op, ∀ u : L², A u =ᵐ[volume] weylFourierOp volume q u := ⟨A, hA⟩
  rw [fixedRowsOperator, dite_eq_left h]
  exact h.choose_spec u

theorem norm_fixedRowsOperator_le (hq : FixedRowsAmp C q) (u : L²) :
    ‖fixedRowsOperator q u‖ ≤ fixedRowsMass * C * ‖u‖ := by
  have h := ((hq.op_le (Lp.stronglyMeasurable u).measurable (fixedRowsLe_coe u)).2.congr
    (fixedRowsOperator_ae hq u).symm).2
  exact (Lp.norm_def _).trans_le h

/-- The operator of a real symbol is self-adjoint. -/
theorem inner_fixedRowsOperator (hq : FixedRowsAmp C q) (hqs : ∀ z ξ, conj (q (-z) ξ) = q z ξ)
    (u v : L²) : inner ℂ (fixedRowsOperator q u) v = inner ℂ u (fixedRowsOperator q v) := by
  have h := hq.pairing hqs (Lp.stronglyMeasurable v).measurable (Lp.stronglyMeasurable u).measurable
    (fixedRowsLe_coe v) (fixedRowsLe_coe u)
  rw [L2.inner_def, L2.inner_def]
  have h₁ : ∫ x, inner ℂ (fixedRowsOperator q u x) (v x) =
      ∫ x, v x * conj (weylFourierOp volume q u x) := by
    refine integral_congr_ae ?_
    filter_upwards [fixedRowsOperator_ae hq u] with x hx
    rw [hx]
    rfl
  have h₂ : ∫ x, inner ℂ (u x) (fixedRowsOperator q v x) =
      ∫ x, weylFourierOp volume q v x * conj (u x) := by
    refine integral_congr_ae ?_
    filter_upwards [fixedRowsOperator_ae hq v] with x hx
    rw [hx]
    rfl
  rw [h₁, h₂, h]

/-- The action of an operator on a curve given by a jointly measurable field. -/
theorem memLp_fixedRowsOperator_curve {q : ℝ → Space → Space → ℂ}
    (hq : Measurable fun w : ℝ × Space × Space ↦ q w.1 w.2.1 w.2.2) {s : Set ℝ}
    (hs : MeasurableSet s) (hC : ∀ t ∈ s, FixedRowsAmp C (q t)) {f : ST → ℂ} (hf : Measurable f)
    {u : ℝ → L²} (hu : ∀ t, u t =ᵐ[volume] fun x ↦ f (t, x)) (hu₂ : MemLp u 2 (volume.restrict s)) :
    MemLp (fun t ↦ fixedRowsOperator (q t) (u t)) 2 (volume.restrict s) := by
  let F : ℝ → Space → ℂ := fun t ↦ weylFourierOp volume (q t) (fun x ↦ f (t, x))
  have hF : Measurable (uncurry F) := by
    have h₁ : Measurable fun p : ST × Space ↦
        q p.1.1 p.2 (p.1.2 - (1 / 2 : ℝ) • p.2) * f (p.1.1, p.1.2 - p.2) := by
      have h₂ : Measurable fun p : ST × Space ↦ (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • p.2) := by
        fun_prop
      have h₃ : Measurable fun p : ST × Space ↦ (p.1.1, p.1.2 - p.2) := by fun_prop
      exact (hq.comp h₂).mul (hf.comp h₃)
    exact (h₁.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space))).measurable
  have hrep : ∀ᵐ t ∂(volume.restrict s), fixedRowsOperator (q t) (u t) =ᵐ[volume] F t := by
    refine (ae_restrict_mem hs).mono fun t ht ↦ ?_
    refine (fixedRowsOperator_ae (hC t ht) (u t)).trans (.of_forall fun x ↦ ?_)
    refine integral_congr_ae ?_
    have h := ((volume : Measure Space).measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (hu t)
    filter_upwards [h] with z hz
    rw [hz]
  refine hu₂.of_le_mul (c := fixedRowsMass * C) (aestronglyMeasurable_of_ae_fourier_slice hF hrep) ?_
  exact (ae_restrict_mem hs).mono fun t ht ↦ norm_fixedRowsOperator_le (hC t ht) (u t)

/-- A curve of pairs with square integrable components is square integrable. -/
theorem memLp_fixedRows_pair {μ : Measure ℝ} {g : ℝ → Pair}
    (hg : ∀ i, MemLp (fun t ↦ g t i) 2 μ) : MemLp g 2 μ := by
  have he : g = fun t ↦ rowsInclusion 0 (g t 0) + rowsInclusion 1 (g t 1) := by
    funext t
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [rowsInclusion]
  rw [he]
  exact ((rowsInclusion 0).comp_memLp' (hg 0)).add ((rowsInclusion 1).comp_memLp' (hg 1))

/-- A bounded measurable factor. -/
theorem memLp_fixedRows_smul {μ : Measure ℝ} {c : ℝ → ℂ} (hc : Measurable c) {M : ℝ}
    (hM : ∀ t, ‖c t‖ ≤ M) {u : ℝ → L²} (hu : MemLp u 2 μ) : MemLp (fun t ↦ c t • u t) 2 μ := by
  refine hu.of_le_mul (c := M) (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)

end NLW
