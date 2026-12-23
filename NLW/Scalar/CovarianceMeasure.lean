module

public import NLW.Oscillator.SmallChange
public import NLW.Scalar.ScalarMeasure
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Slow covariance measures

Positive matrix tests give the slow position and trace measures. Two positive
tests splitting the Hill current give a signed difference with half-trace control.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise ENNReal

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- Pull a slow scalar test back and multiply a constant covariance matrix by it. -/
@[expose] noncomputable def slowCovarianceTest
    (slow : C(X, S)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    C(S, ℝ) →ₗ[ℝ] C(X, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun f := f.comp slow • ContinuousMap.const X A
  map_add' f g := ContinuousMap.ext fun x => add_smul (f (slow x)) (g (slow x)) A
  map_smul' r f := ContinuousMap.ext fun x => smul_assoc r (f (slow x)) A

/-- The slow field evaluates to the scalar test at the projected point times the matrix. -/
@[simp] theorem slowCovarianceTest_apply
    (slow : C(X, S)) (A : Matrix (Fin 2) (Fin 2) ℂ) (f : C(S, ℝ)) (x : X) :
    slowCovarianceTest slow A f x = f (slow x) • A :=
  rfl

private theorem posSemidef_real_smul {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : (r • A).PosSemidef := by
  apply Matrix.PosSemidef.smul hA hr

private theorem hillCurrentMatrix_entries :
    hillCurrentMatrix = !![0, -(1 / 2 : ℝ) • Complex.I; (1 / 2 : ℝ) • Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [hillCurrentMatrix, Complex.div_re, Complex.div_im, Complex.mul_re,
      Complex.mul_im, Complex.smul_re, Complex.smul_im]

private noncomputable def currentPart (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + r • hillCurrentMatrix

private theorem currentPart_posSemidef (r : ℝ) (hr : r = 1 / 2 ∨ r = -(1 / 2)) :
    (currentPart r).PosSemidef := by
  let B : Matrix (Fin 1) (Fin 2) ℂ := !![1, -(2 * r) • Complex.I]
  have hB : (1 / 4 : ℝ) • (Bᴴ * B) = currentPart r := by
    rcases hr with rfl | rfl <;>
      rw [currentPart, hillCurrentMatrix_entries] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [B, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
        Matrix.one_apply, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.smul_re, Complex.smul_im]
  rw [← hB]
  exact posSemidef_real_smul (Matrix.posSemidef_conjTranspose_mul_self B) (by norm_num)

variable [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]

/-- A positive constant matrix test defines a finite regular measure on the slow space,
with total mass given by the constant matrix field. -/
theorem exists_slow_covariance_measure
    (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ)
    (hΛ : ∀ F : C(X, Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, (F x).PosSemidef) → 0 ≤ Λ F)
    (slow : C(X, S)) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ.Regular ∧
      (∀ f : C(S, ℝ), (∫ s, f s ∂μ) = Λ (slowCovarianceTest slow A f)) ∧
      μ.real univ = Λ (ContinuousMap.const X A) := by
  let L := Λ.toLinearMap.comp (slowCovarianceTest slow A)
  have hL (f : C(S, ℝ)) (hf : ∀ s, 0 ≤ f s) : 0 ≤ L f :=
    hΛ _ fun x => by
      rw [slowCovarianceTest_apply]
      exact posSemidef_real_smul hA (hf (slow x))
  obtain ⟨μ, hfin, hreg, hrep, hmass⟩ :=
    exists_measure_of_positive_linearMap (LinearMap.id : C(S, ℝ) →ₗ[ℝ] C(S, ℝ))
      denseRange_id 1 rfl L hL
  refine ⟨μ, hfin, hreg, hrep, hmass.trans ?_⟩
  apply congrArg Λ
  ext1 x
  simp

private theorem regular_add_of_finite {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular] :
    (μ + ν).Regular := by
  have hout : (μ + ν).OuterRegular := by
    constructor
    intro A _ r hr
    rw [add_apply] at hr
    obtain ⟨ε, hε, hgap⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hr
    obtain ⟨U, hAU, hU, hμU⟩ := A.exists_isOpen_lt_of_lt (μ A + (ε : ℝ≥0∞) / 2) (by
      exact ENNReal.lt_add_right (measure_ne_top μ A) (ENNReal.div_pos (by exact_mod_cast hε.ne') (by norm_num)).ne')
    obtain ⟨V, hAV, hV, hνV⟩ := A.exists_isOpen_lt_of_lt (ν A + (ε : ℝ≥0∞) / 2) (by
      exact ENNReal.lt_add_right (measure_ne_top ν A) (ENNReal.div_pos (by exact_mod_cast hε.ne') (by norm_num)).ne')
    refine ⟨U ∩ V, subset_inter hAU hAV, hU.inter hV, ?_⟩
    rw [add_apply]
    calc
      _ ≤ μ U + ν V := add_le_add (measure_mono inter_subset_left)
        (measure_mono inter_subset_right)
      _ ≤ (μ A + (ε : ℝ≥0∞) / 2) + (ν A + (ε : ℝ≥0∞) / 2) := add_le_add hμU.le hνV.le
      _ = μ A + ν A + ε := by rw [add_add_add_comm, ENNReal.add_halves]
      _ < r := hgap
  exact ⟨fun U hU => Measure.InnerRegular.innerRegular hU.measurableSet⟩

/-- The slow position and trace measures and a positive splitting of the signed Hill current.
The two current measures sum to half the trace measure, so their difference has total
variation bounded by half the trace. The constant identity test is the total trace mass. -/
theorem exists_slow_covariance_measures
    (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ)
    (hΛ : ∀ F : C(X, Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, (F x).PosSemidef) → 0 ≤ Λ F)
    (slow : C(X, S)) :
    ∃ μ τ νpos νneg : Measure S,
      (IsFiniteMeasure μ ∧ μ.Regular) ∧ (IsFiniteMeasure τ ∧ τ.Regular) ∧
      (IsFiniteMeasure νpos ∧ νpos.Regular) ∧ (IsFiniteMeasure νneg ∧ νneg.Regular) ∧
      (∀ f : C(S, ℝ), (∫ s, f s ∂μ) =
        Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f)) ∧
      (∀ f : C(S, ℝ), (∫ s, f s ∂τ) = Λ (slowCovarianceTest slow 1 f)) ∧
      (∀ f : C(S, ℝ), (∫ s, f s ∂νpos) - (∫ s, f s ∂νneg) =
        Λ (slowCovarianceTest slow hillCurrentMatrix f)) ∧
      νpos + νneg = (1 / 2 : ℝ≥0∞) • τ ∧
      τ.real univ = Λ (ContinuousMap.const X 1) := by
  obtain ⟨μ, hμ, hrμ, hp, _⟩ := exists_slow_covariance_measure Λ hΛ slow
    (Matrix.diagonal ![(1 : ℂ), 0]) (Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp)
  obtain ⟨τ, hτ, hrτ, ht, hm⟩ := exists_slow_covariance_measure Λ hΛ slow 1 Matrix.PosSemidef.one
  obtain ⟨νpos, hpos, hrpos, hplus, _⟩ := exists_slow_covariance_measure Λ hΛ slow
    (currentPart (1 / 2)) (currentPart_posSemidef _ (Or.inl rfl))
  obtain ⟨νneg, hneg, hrneg, hminus, _⟩ := exists_slow_covariance_measure Λ hΛ slow
    (currentPart (-(1 / 2))) (currentPart_posSemidef _ (Or.inr rfl))
  have hadd : ∀ f : C(S, ℝ),
      slowCovarianceTest slow (currentPart (1 / 2)) f +
        slowCovarianceTest slow (currentPart (-(1 / 2))) f =
      (1 / 2 : ℝ) • slowCovarianceTest slow 1 f := by
    intro f
    ext1 x
    simp only [add_apply, smul_apply, slowCovarianceTest_apply,
      currentPart, smul_add, smul_comm (f (slow x)) (1 / 2 : ℝ)]
    module
  have hsub : ∀ f : C(S, ℝ),
      slowCovarianceTest slow (currentPart (1 / 2)) f -
        slowCovarianceTest slow (currentPart (-(1 / 2))) f =
      slowCovarianceTest slow hillCurrentMatrix f := by
    intro f
    ext1 x
    simp only [sub_apply, slowCovarianceTest_apply, currentPart, smul_add]
    module
  refine ⟨μ, τ, νpos, νneg, ⟨hμ, hrμ⟩, ⟨hτ, hrτ⟩, ⟨hpos, hrpos⟩, ⟨hneg, hrneg⟩,
    hp, ht, ?_, ?_, hm⟩
  · intro f
    rw [hplus, hminus, ← map_sub, hsub]
  · have : (νpos + νneg).Regular := regular_add_of_finite
    have : ((1 / 2 : ℝ≥0∞) • τ).Regular := Measure.Regular.smul (by norm_num)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    change (∫ s, f.toContinuousMap s ∂(νpos + νneg)) =
      ∫ s, f.toContinuousMap s ∂((1 / 2 : ℝ≥0∞) • τ)
    have hpint : Integrable f.toContinuousMap νpos := f.integrable
    have hnint : Integrable f.toContinuousMap νneg := f.integrable
    rw [integral_add_measure hpint hnint,
      hplus f.toContinuousMap, hminus f.toContinuousMap, ← map_add, hadd, map_smul,
      integral_smul_measure, ht f.toContinuousMap]
    norm_num [smul_eq_mul]

omit [T2Space S] in
/-- A difference represented by two finite positive measures whose sum is half the trace
has its tested norm bounded by the half-trace integral of the absolute test. -/
theorem norm_integral_sub_le_half_trace
    {τ νpos νneg : Measure S} [IsFiniteMeasure νpos] [IsFiniteMeasure νneg]
    (hsum : νpos + νneg = (1 / 2 : ℝ≥0∞) • τ) (f : C(S, ℝ)) :
    ‖(∫ s, f s ∂νpos) - (∫ s, f s ∂νneg)‖ ≤ (1 / 2 : ℝ) * ∫ s, ‖f s‖ ∂τ := by
  have hp : Integrable f νpos :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hn : Integrable f νneg :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  calc
    _ ≤ ‖∫ s, f s ∂νpos‖ + ‖∫ s, f s ∂νneg‖ := norm_sub_le _ _
    _ ≤ (∫ s, ‖f s‖ ∂νpos) + (∫ s, ‖f s‖ ∂νneg) :=
      add_le_add (norm_integral_le_integral_norm f) (norm_integral_le_integral_norm f)
    _ = (1 / 2 : ℝ) * ∫ s, ‖f s‖ ∂τ := by
      rw [← integral_add_measure hp.norm hn.norm, hsum, integral_smul_measure]
      norm_num [smul_eq_mul]

omit [TopologicalSpace S] [CompactSpace S] [T2Space S] [BorelSpace S] in
/-- The finite-measure difference on any measurable set is bounded by half the trace
there. Together with additivity of the trace this bounds the sum over disjoint parts. -/
theorem abs_measureReal_sub_le_half_trace
    {τ νpos νneg : Measure S} [IsFiniteMeasure νpos] [IsFiniteMeasure νneg]
    (hsum : νpos + νneg = (1 / 2 : ℝ≥0∞) • τ) (E : Set S) :
    |νpos.real E - νneg.real E| ≤ (1 / 2 : ℝ) * τ.real E := by
  calc
    _ ≤ |νpos.real E| + |νneg.real E| := abs_sub _ _
    _ = (νpos + νneg).real E := by
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg, measureReal_add_apply]
    _ = _ := by
      rw [hsum, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ← measureReal_def]
      norm_num

omit [CompactSpace S] in
/-- If the fast space carries its Borel structure, the slow measure for any positive constant
matrix test is the pushforward of the measure for that test on the fast space. -/
theorem exists_covariance_measure_map
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ)
    (hΛ : ∀ F : C(X, Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, (F x).PosSemidef) → 0 ≤ Λ F)
    (slow : C(X, S)) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    ∃ ρ : Measure X, IsFiniteMeasure ρ ∧ ρ.Regular ∧
      (∀ f : C(X, ℝ), (∫ x, f x ∂ρ) = Λ (slowCovarianceTest (ContinuousMap.id X) A f)) ∧
      IsFiniteMeasure (ρ.map slow) ∧ (ρ.map slow).Regular ∧
      ∀ f : C(S, ℝ), (∫ s, f s ∂(ρ.map slow)) = Λ (slowCovarianceTest slow A f) := by
  obtain ⟨ρ, hfin, hreg, hρ, _⟩ :=
    exists_slow_covariance_measure Λ hΛ (ContinuousMap.id X) A hA
  let σ := ρ.map slow
  have hslow := slow.continuous.measurable
  have hσfin : IsFiniteMeasure σ := ρ.isFiniteMeasure_map slow
  have hσinner : σ.InnerRegular := Measure.InnerRegular.map_of_continuous slow.continuous
  have hσouter : σ.OuterRegular := by
    constructor
    intro E hE r hr
    change ρ.map slow E < r at hr
    rw [Measure.map_apply hslow hE] at hr
    obtain ⟨U, hEU, hU, hρU⟩ := (slow ⁻¹' E).exists_isOpen_lt_of_lt r hr
    have hV : IsOpen (slow '' Uᶜ)ᶜ := (slow.continuous.isClosedMap _ hU.isClosed_compl).isOpen_compl
    refine ⟨(slow '' Uᶜ)ᶜ, ?_, hV, ?_⟩
    · rintro s hs ⟨x, hx, rfl⟩
      exact hx (hEU hs)
    · change ρ.map slow (slow '' Uᶜ)ᶜ < r
      rw [Measure.map_apply hslow hV.measurableSet]
      refine (measure_mono ?_).trans_lt hρU
      intro x hx
      by_contra hxu
      exact hx ⟨x, hxu, rfl⟩
  have hσreg : σ.Regular := ⟨fun U hU => Measure.InnerRegular.innerRegular hU.measurableSet⟩
  refine ⟨ρ, hfin, hreg, hρ, hσfin, hσreg, fun f => ?_⟩
  rw [integral_map hslow.aemeasurable f.continuous.aestronglyMeasurable]
  exact hρ (f.comp slow)

end NLW
