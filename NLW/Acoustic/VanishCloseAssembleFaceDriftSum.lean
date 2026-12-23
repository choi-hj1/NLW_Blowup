module

public import NLW.Acoustic.VanishCloseAssembleFaceMetricPair

import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsPairing
import NLW.Acoustic.VanishCloseFixedRowsOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutator with the whole drift on a time slice

Lemmas 8.9 and 8.10: the sum over the three components of `exists_assemble_drift`. The symbol of the
commutator of a test with the drift is `- H_{B·ζ} G`. Here `H_F G` is the bracket `{F, G}`.

* `assembleDriftSum`: the drift on the Fourier side of a time slice.
* `exists_assemble_drift_sum`: the commutator, with the symbol `assembleDriftSymbol`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- The amplitude of the drift with the coefficients `d`. -/
@[expose] def assembleDriftSum (d : Fin 3 → Space → ℂ) (z ξ : Space) : ℂ :=
  ∑ i, d i z * (2 * Real.pi * Complex.I * (ξ i : ℝ))

variable {G : PS × Space → ℝ} {H a : ℝ} {U : Space → ℂ}

namespace AssembleSlice

/-- The displacement and its first moment are square integrable, with a bound which depends on `H`. -/
theorem moment_le (hU : AssembleSlice H a U) :
    FixedRowsLe U (H⁻¹ * a) ∧ FixedRowsLe (fun x ↦ (J x : ℂ) * U x) (H⁻¹ * a) := by
  have hH := hU.pos
  have hi : 0 ≤ H⁻¹ := inv_nonneg.mpr hH.le
  have hm : Measurable fun x ↦ (J x : ℂ) * U x :=
    (Complex.measurable_ofReal.comp measurable_fixedRows_japaneseBracket).mul hU.measurable
  have key (x : Space) : J x * ‖U x‖ ≤ H⁻¹ * ‖((H * Λ x : ℝ) : ℂ) * U x‖ := by
    have hΛ : 0 ≤ Λ x := (japaneseBracket_pos x).le.trans (bracket_ge x)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hH.le hΛ), ← mul_assoc,
      inv_mul_cancel_left₀ hH.ne']
    exact mul_le_mul_of_nonneg_right (bracket_ge x) (norm_nonneg _)
  refine ⟨hU.bound.of_norm_le hU.measurable.aestronglyMeasurable hi fun x ↦ ?_,
    hU.bound.of_norm_le (g := fun x ↦ (J x : ℂ) * U x) hm.aestronglyMeasurable hi fun x ↦ ?_⟩
  · exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket x)).trans (key x)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_pos x).le]
    exact key x

end AssembleSlice

/-- The drift is the sum of its components, for inputs with a bounded first moment. -/
theorem assembleDriftSum_eq {d : Fin 3 → Space → ℂ} {D M : ℝ} (hd : ∀ i, FixedRowsAmp D fun z _ ↦ d i z)
    (hd' : ∀ i, FixedRowsAmp M fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d i z) {ψ : Space → ℂ}
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (hB' : ∀ i x, ‖((x i : ℝ) : ℂ) * ψ x‖ ≤ B) (x : Space) :
    weylFourierOp volume (assembleDriftSum d) ψ x = ∑ i, assembleDriftOp (d i) i ψ x := by
  have hm (i : Fin 3) : Measurable fun ξ : Space ↦ ((ξ i : ℝ) : ℂ) * ψ ξ :=
    (Complex.measurable_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).mul hψ
  have hi (i : Fin 3) : Integrable fun z ↦
      d i z * (2 * Real.pi * Complex.I * (((x - (1 / 2 : ℝ) • z) i : ℝ) : ℂ)) * ψ (x - z) := by
    refine (((assemble_op_integrable (hd i) (hm i) (hB' i) x).1.const_mul (2 * Real.pi * Complex.I)).add
      ((assemble_op_integrable (hd' i) hψ hB x).1.const_mul (1 / 2))).congr (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  unfold assembleDriftOp weylFourierOp assembleDriftSum
  rw [← integral_finsetSum _ fun i _ ↦ hi i]
  exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_mul _ _ _)

/-- Lemmas 8.9 and 8.10: the commutator of a test with the drift, applied to `U`, is minus the
quantization of `H_{P·ζ} G`, up to an error of size `x₀ + H (1 + M)`. The constant of `x₀` depends
on the test only. Here `H_F G` is the bracket `{F, G}`. -/
theorem exists_assemble_drift_sum (hG : AssembleTest G) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {P : Fin 3 → WeylPhaseAmbient × Space → ℝ}, (∀ i, AssembleSmooth (P i)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {H a : ℝ} {U : Space → ℂ}, AssembleSlice H a U → ∀ θ {d : Fin 3 → Space → ℂ}
      {x₀ D M : ℝ}, (∀ i, FixedRowsAmp x₀ (fun z _ ↦ d i z - assembleFourier (P i) θ z)) →
      (∀ i, FixedRowsAmp D (fun z _ ↦ d i z)) →
      (∀ i, FixedRowsAmp M (fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d i z)) →
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) *
        (assembleOp G H θ (weylFourierOp volume (assembleDriftSum d) U) x -
          weylFourierOp volume (assembleDriftSum d) (assembleOp G H θ U) x +
            assembleOp (assembleDriftSymbol P G) H θ U x)) ((C₀ * x₀ + C * (H * (1 + M))) * a) := by
  choose A hA h using fun i ↦ exists_assemble_drift hG i
  refine ⟨∑ i, A i, Finset.sum_nonneg fun i _ ↦ hA i, fun {P} hP ↦ ?_⟩
  choose B hB h using fun i ↦ h i (hP i)
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ ↦ hB i, fun {H a U} hU θ d x₀ D M hx₀ hd hd' ↦ ?_⟩
  have hH := hU.pos
  obtain ⟨b, hb, -, hbc⟩ := hU.exists_bound
  obtain ⟨CG, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  obtain ⟨CP, -, hqP⟩ := (⟨fun i ↦ (exists_assembleAmp_le (hG.pos i).toAssembleSmooth).choose, trivial,
    fun i ↦ (exists_assembleAmp_le (hG.pos i).toAssembleSmooth).choose_spec.2 H θ⟩ :
      ∃ CP : Fin 3 → ℝ, True ∧ ∀ i, FixedRowsAmp (CP i) (assembleAmp (assemblePos G i) H θ))
  -- bounds of the first moments
  have hinv : 1 ≤ H⁻¹ := (one_le_inv₀ hH).mpr hU.le_one
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hbU (x : Space) : ‖U x‖ ≤ H⁻¹ * b := (hb x).trans (le_mul_of_one_le_left hb₀ hinv)
  have hbY (i : Fin 3) (x : Space) : ‖((x i : ℝ) : ℂ) * U x‖ ≤ H⁻¹ * b := by
    have e : ((x i : ℝ) : ℂ) * U x = (H : ℂ)⁻¹ * (((H * x i : ℝ) : ℂ) * U x) := by
      have hH₀ : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
      rw [Complex.ofReal_mul]
      field_simp
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le]
    exact mul_le_mul_of_nonneg_left (hbc i x) (inv_nonneg.mpr hH.le)
  have hYm (i : Fin 3) : Measurable fun ξ : Space ↦ ((ξ i : ℝ) : ℂ) * U ξ :=
    (Complex.measurable_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).mul hU.measurable
  let φ := assembleOp G H θ U
  have hφm : Measurable φ := measurable_assembleOp hG H θ hU.measurable
  have hφB (x : Space) := (assemble_op_integrable (hq H θ) hU.measurable hb x).2
  have hφc : ∃ b', ∀ i x, ‖((x i : ℝ) : ℂ) * φ x‖ ≤ b' := by
    let c (i : Fin 3) := CG * (∫ z : Space, (J z ^ (8 : ℕ))⁻¹) * (H⁻¹ * b) +
      ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ * (CP i * (∫ z : Space, (J z ^ (8 : ℕ))⁻¹) * b)
    have hc (i : Fin 3) (x : Space) : ‖((x i : ℝ) : ℂ) * φ x‖ ≤ c i := by
      rw [show ((x i : ℝ) : ℂ) * φ x = _ from coordinate_assembleOp hG i hU.measurable hb (hbY i) x]
      refine (norm_add_le _ _).trans (add_le_add (assemble_op_integrable (hq H θ) (hYm i) (hbY i) x).2 ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (assemble_op_integrable (hqP i) hU.measurable hb x).2 (norm_nonneg _)
    refine ⟨∑ i, c i, fun i x ↦ (hc i x).trans (Finset.single_le_sum (f := c) (fun j _ ↦
      (norm_nonneg _).trans (hc j 0)) (Finset.mem_univ i))⟩
  obtain ⟨b', hb'⟩ := hφc
  -- the components of the drift are square integrable
  have hY (i : Fin 3) : FixedRowsLe (fun ξ : Space ↦ ((ξ i : ℝ) : ℂ) * U ξ) (H⁻¹ * a) := by
    refine hU.moment_le.2.of_norm_le (hYm i).aestronglyMeasurable zero_le_one (fun x ↦ ?_) |>.mono
      (one_mul _).le
    rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (japaneseBracket_pos x).le]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x i).trans (norm_le_japaneseBracket x)) (norm_nonneg _)
  have hKm (i : Fin 3) : Measurable (assembleDriftOp (d i) i U) := by
    rw [funext (assembleDriftOp_eq (hd i) (hd' i) hU.measurable hbU (hbY i))]
    exact ((measurable_fixedRows_op (hd i).measurable (hYm i)).const_mul _).add
      ((measurable_fixedRows_op (hd' i).measurable hU.measurable).const_mul _)
  have hK (i : Fin 3) : FixedRowsLe (assembleDriftOp (d i) i U) (‖(2 * Real.pi * Complex.I : ℂ)‖ *
      (fixedRowsMass * D * (H⁻¹ * a)) + ‖(1 / 2 : ℂ)‖ * (fixedRowsMass * M * (H⁻¹ * a))) := by
    rw [funext (assembleDriftOp_eq (hd i) (hd' i) hU.measurable hbU (hbY i))]
    exact (((hd i).op_le (hYm i) (hY i)).2.const_mul _).add
      (((hd' i).op_le hU.measurable hU.moment_le.1).2.const_mul _)
  have e₁ : weylFourierOp volume (assembleDriftSum d) U = fun x ↦ ∑ i, assembleDriftOp (d i) i U x :=
    funext (assembleDriftSum_eq hd hd' hU.measurable hbU hbY)
  have e₂ (x : Space) : weylFourierOp volume (assembleDriftSum d) φ x = ∑ i, assembleDriftOp (d i) i φ x :=
    assembleDriftSum_eq hd hd' hφm (fun x ↦ (hφB x).trans (le_max_left _ b'))
      (fun i x ↦ (hb' i x).trans (le_max_right _ _)) x
  have e₃ := (hq H θ).op_sum Finset.univ hKm hK
  -- the symbol
  have t₁ (i : Fin 3) := (hG.pos i).product (hP i).smooth
  have t₂ (i k : Fin 3) := ((hG.cov k).product ((hP i).grad k).smooth).zeta i
  have e₄ (x : Space) : assembleOp (assembleDriftSymbol P G) H θ U x =
      ∑ i, (assembleOp (assembleProduct (assemblePos G i) (P i)) H θ U x -
        ∑ k, assembleOp (assembleZeta i (assembleProduct (assembleCov G k) (assembleGrad (P i) k))) H θ U x) := by
    have s {ι : Type} (s : Finset ι) {F : ι → PS × Space → ℝ} (hF : ∀ i, AssembleTest (F i)) :
        assembleOp (fun x ↦ ∑ i ∈ s, F i x) H θ U x = ∑ i ∈ s, assembleOp (F i) H θ U x := by
      have h := assembleOp_sum (H := H) (θ := θ) s (fun _ ↦ (1 : ℝ)) hF hU.measurable hb x
      simpa only [one_mul, Complex.ofReal_one] using h
    rw [Finset.sum_sub_distrib, ← s _ t₁, ← Finset.sum_congr rfl fun i _ ↦ s Finset.univ (t₂ i),
      ← s Finset.univ fun i ↦ AssembleTest.sum Finset.univ (t₂ i)]
    exact assembleOp_sub (AssembleTest.sum Finset.univ t₁) (AssembleTest.sum Finset.univ fun i ↦
      AssembleTest.sum Finset.univ (t₂ i)) hU.measurable hb x
  have hs := FixedRowsLe.sum Finset.univ fun i _ ↦ h i hU θ (hx₀ i) (hd i) (hd' i)
  refine (hs.mono (le_of_eq ?_)).congr ?_
  · simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  · filter_upwards [e₃] with x hx
    have e₅ : assembleOp G H θ (weylFourierOp volume (assembleDriftSum d) U) x =
        ∑ i, assembleOp G H θ (assembleDriftOp (d i) i U) x := by
      rw [e₁]
      exact hx
    rw [e₅, e₄, show weylFourierOp volume (assembleDriftSum d) (assembleOp G H θ U) x = _ from e₂ x,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]

end NLW
