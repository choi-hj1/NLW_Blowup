module

public import NLW.Acoustic.VanishCloseAssembleFaceSymbols
public import NLW.Acoustic.VanishCloseFixedRowsDrift

import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsPairing
import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutator with the drift on a time slice

Lemma 8.9: the commutator of a test with `D` gives the operator with the symbol `𝒯 Q` in the limit.
On a time slice the displacement enters through `U = H⁻¹ ŵ`, with the gradient norm of `ŵ` bounded.
The commutator of a test with one component of the drift is of order one and has the symbol `-H_{B
ζᵢ} G`. Here `H_F G` is the bracket `{F, G}`.

* `AssembleSlice`: the displacement of a time slice.
* `exists_assembleOp_le`: the weighted bound of the operator of a test.
* `exists_assemble_drift`: the commutator with one component of the drift.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- The rescaled displacement `U = H⁻¹ ŵ` of a time slice, with `‖Λ ŵ‖ ≤ a`. -/
structure AssembleSlice (H a : ℝ) (U : Space → ℂ) : Prop where
  pos : 0 < H
  le_one : H ≤ 1
  measurable : Measurable U
  decay : ∃ B, ∀ x, J x ^ 2 * ‖U x‖ ≤ B
  bound : FixedRowsLe (fun x ↦ ((H * Λ x : ℝ) : ℂ) * U x) a

namespace AssembleSlice

variable {H a : ℝ} {U : Space → ℂ}

theorem weight_pos (hU : AssembleSlice H a U) (x : Space) : 0 < assembleWeight H x :=
  zero_lt_one.trans_le (one_le_assembleWeight hU.pos x)

theorem bracket_ge (x : Space) : J x ≤ Λ x := japaneseBracket_le_scalarBracketFrequency x

/-- The displacement is dominated by the weighted gradient. -/
theorem norm_le (hU : AssembleSlice H a U) (x : Space) :
    ‖U x‖ ≤ assembleWeight H x * ‖((H * Λ x : ℝ) : ℂ) * U x‖ := by
  have hH := hU.pos
  have hJ := japaneseBracket_pos x
  have hΛ : 0 < Λ x := hJ.trans_le (bracket_ge x)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hH hΛ).le, ← mul_assoc]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  have h₁ : 1 ≤ (H * J x)⁻¹ * (H * Λ x) := by
    rw [inv_mul_eq_div, one_le_div (mul_pos hH hJ)]
    exact mul_le_mul_of_nonneg_left (bracket_ge x) hH.le
  rw [assembleWeight, add_mul]
  exact h₁.trans (le_add_of_nonneg_left (by positivity))

/-- The rescaled gradient `H ξᵢ U`. -/
theorem coordinate_le (hU : AssembleSlice H a U) (i : Fin 3) (x : Space) :
    ‖((H * x i : ℝ) : ℂ) * U x‖ ≤ ‖((H * Λ x : ℝ) : ℂ) * U x‖ := by
  have hH := hU.pos
  have hΛ : 0 ≤ Λ x := (japaneseBracket_pos x).le.trans (bracket_ge x)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hH.le hΛ), abs_mul, abs_of_pos hH]
  exact mul_le_mul_of_nonneg_left (((PiLp.norm_apply_le x i).trans (norm_le_japaneseBracket x)).trans
    (bracket_ge x)) hH.le

theorem measurable_coordinate (hU : AssembleSlice H a U) (i : Fin 3) :
    Measurable fun x : Space ↦ ((H * x i : ℝ) : ℂ) * U x :=
  (Complex.measurable_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.const_mul H)).mul
    hU.measurable

theorem measurable_gradient (hU : AssembleSlice H a U) :
    Measurable fun x : Space ↦ ((H * Λ x : ℝ) : ℂ) * U x :=
  (Complex.measurable_ofReal.comp (measurable_fixedRows_bracket.const_mul H)).mul hU.measurable

theorem coordinate_weight_le (hU : AssembleSlice H a U) (i : Fin 3) (x : Space) :
    ‖((H * x i : ℝ) : ℂ) * U x‖ ≤ assembleWeight H x * ‖((H * Λ x : ℝ) : ℂ) * U x‖ :=
  (hU.coordinate_le i x).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_assembleWeight hU.pos x))

/-- One bound for all the fields of a slice. -/
theorem exists_bound (hU : AssembleSlice H a U) : ∃ B : ℝ, (∀ x, ‖U x‖ ≤ B) ∧
    (∀ x, ‖((H * Λ x : ℝ) : ℂ) * U x‖ ≤ B) ∧ ∀ i x, ‖((H * x i : ℝ) : ℂ) * U x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hU.decay
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hB₀ : 0 ≤ B := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (hB 0)
  have h₁ (x : Space) : ‖U x‖ ≤ B := (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (one_le_japaneseBracket x))).trans (hB x)
  have h₂ (x : Space) : ‖((H * Λ x : ℝ) : ℂ) * U x‖ ≤ 2 * Real.pi * B := by
    have hJ := one_le_japaneseBracket x
    have hΛ : 0 ≤ Λ x := (japaneseBracket_pos x).le.trans (bracket_ge x)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hU.pos.le hΛ)]
    calc _ ≤ 1 * (2 * Real.pi * J x ^ 2) * ‖U x‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hU.le_one ((fixedRows_bracket_le_two_pi x).trans ?_)
            hΛ zero_le_one) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (le_self_pow₀ hJ two_ne_zero) (by positivity)
      _ = 2 * Real.pi * (J x ^ 2 * ‖U x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB x) (by positivity)
  exact ⟨2 * Real.pi * B, fun x ↦ (h₁ x).trans (le_mul_of_one_le_left hB₀ hπ), h₂,
    fun i x ↦ (hU.coordinate_le i x).trans (h₂ x)⟩

end AssembleSlice

variable {G : PS × Space → ℝ}

/-- The weighted bound of the operator of a test. -/
theorem exists_assembleOp_le (hG : AssembleTest G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ}, 0 < H → ∀ θ
    {ψ f : Space → ℂ}, Measurable ψ → (∀ x, ‖ψ x‖ ≤ assembleWeight H x * ‖f x‖) → ∀ {e : ℝ},
    FixedRowsLe f e → FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * assembleOp G H θ ψ x) (C * e) := by
  obtain ⟨C, hC, c, hc, h⟩ := exists_assemble_uniform hG
  refine ⟨fixedRowsMass * ((1 + 2 / c) ^ 2 * C), mul_nonneg fixedRowsMass_nonneg (by positivity),
    fun {H} hH θ ψ f hψ hψf e he ↦ ?_⟩
  obtain ⟨hq, -, hs, -⟩ := h hH.le θ
  exact assemble_localized_single hq hc hH hs hψ hψf he

/-- The component `d` of the drift in the direction `i`, on the Fourier side of a time slice. -/
@[expose] def assembleDriftOp (d : Space → ℂ) (i : Fin 3) (ψ : Space → ℂ) : Space → ℂ :=
  weylFourierOp volume (fun z ξ ↦ d z * (2 * Real.pi * Complex.I * (ξ i : ℝ))) ψ

private theorem two_pi_I_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- The drift is the multiplication of the derivative, and half the divergence of the coefficient. -/
theorem assembleDriftOp_eq {d : Space → ℂ} {D M : ℝ} (hd : FixedRowsAmp D fun z _ ↦ d z) {i : Fin 3}
    (hd' : FixedRowsAmp M fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d z) {ψ : Space → ℂ}
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (hB' : ∀ x, ‖((x i : ℝ) : ℂ) * ψ x‖ ≤ B) (x : Space) :
    assembleDriftOp d i ψ x = 2 * Real.pi * Complex.I *
        weylFourierOp volume (fun z _ ↦ d z) (fun ξ ↦ ((ξ i : ℝ) : ℂ) * ψ ξ) x +
      1 / 2 * weylFourierOp volume (fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d z) ψ x := by
  have hm : Measurable fun ξ : Space ↦ ((ξ i : ℝ) : ℂ) * ψ ξ :=
    (Complex.measurable_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).mul hψ
  unfold assembleDriftOp weylFourierOp
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((assemble_op_integrable hd hm hB' x).1.const_mul _) ((assemble_op_integrable hd' hψ hB x).1.const_mul _)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem drift_algebra {w h q₁ p₁ q₂ p₂ e₁ e₂ s t t' l r y : ℂ} (hh : h ≠ 0)
    (hl : l = 2 * Real.pi * Complex.I * (h⁻¹ * q₁) + 1 / 2 * q₂)
    (hr : r = 2 * Real.pi * Complex.I * (h⁻¹ * p₁) + e₁ + 1 / 2 * p₂)
    (hy : y = s - h / (2 * (2 * Real.pi * Complex.I)) * t) (ht : t' = w * t) :
    2 * Real.pi * Complex.I * h⁻¹ * (w * (q₁ - p₁ - h / (2 * Real.pi * Complex.I) * y)) - w * (e₁ - e₂) +
      1 / 2 * (w * (q₂ - p₂)) - h / (2 * (2 * Real.pi * Complex.I)) * t' = w * (l - r + (e₂ - s)) := by
  have hπ := two_pi_I_ne
  have e : 2 * Real.pi * Complex.I * h⁻¹ * (h / (2 * Real.pi * Complex.I)) = 1 := by field_simp
  rw [hl, hr, hy, ht]
  linear_combination (-(w * (s - h / (2 * (2 * Real.pi * Complex.I)) * t))) * e

/-- Lemmas 8.9 and 8.10: the commutator of a test with the component `d ∂ᵢ` of the drift, divided by
`H` and applied to `ŵ = H U`, is minus the quantization of `P ∂_{yᵢ} G - ∑ₖ ζᵢ ∂ₖ P ∂_{ζₖ} G`, up to
an error of size `x₀ + H (1 + M)`, where the constant of `x₀` depends on the test only. Here the
Fourier coefficients of `d` differ from those of the fixed smooth `P` by `x₀`, and `M` bounds those
of `∂ᵢ d`. -/
theorem exists_assemble_drift (hG : AssembleTest G) (i : Fin 3) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {P : WeylPhaseAmbient × Space → ℝ}, AssembleSmooth P → ∃ C : ℝ, 0 ≤ C ∧ ∀ {H a : ℝ} {U : Space → ℂ}, AssembleSlice H a U → ∀ θ {d : Space → ℂ} {x₀ D M : ℝ},
      FixedRowsAmp x₀ (fun z _ ↦ d z - assembleFourier P θ z) → FixedRowsAmp D (fun z _ ↦ d z) →
      FixedRowsAmp M (fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d z) →
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) *
        (assembleOp G H θ (assembleDriftOp d i U) x - assembleDriftOp d i (assembleOp G H θ U) x +
          (assembleOp (assembleProduct (assemblePos G i) P) H θ U x -
            ∑ k, assembleOp (assembleZeta i (assembleProduct (assembleCov G k) (assembleGrad P k))) H θ U x)))
        ((C₀ * x₀ + C * (H * (1 + M))) * a) := by
  obtain ⟨A₁, hA₁, h₁⟩ := exists_assemble_smooth hG
  obtain ⟨A₂, hA₂, h₂⟩ := exists_assemble_smooth (hG.pos i)
  refine ⟨2 * Real.pi * A₁ + A₂, by positivity, fun {P} hP ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ hP
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ hP
  obtain ⟨C₃, hC₃, h₃⟩ := exists_assemble_commutator hG
  let F (k : Fin 3) : PS × Space → ℝ := assembleProduct (assembleCov G k) (assembleGrad P k)
  have hF (k : Fin 3) : AssembleTest (F k) := (hG.cov k).product (hP.grad k).smooth
  choose C₄ hC₄ h₄ using fun k ↦ exists_assembleOp_le ((hF k).pos i)
  have hS : 0 ≤ ∑ k, C₄ k := Finset.sum_nonneg fun k _ ↦ hC₄ k
  refine ⟨2 * Real.pi * C₁ + C₂ + C₃ + ∑ k, C₄ k, by positivity,
    fun {H a U} hU θ d x₀ D M hx₀ hd hd' ↦ ?_⟩
  have hH := hU.pos
  have hH₀ : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have hπ := two_pi_I_ne
  have ha := hU.bound.nonneg
  have hx := hx₀.nonneg
  have hM := hd'.nonneg
  obtain ⟨B, hB, hBf, hBc⟩ := hU.exists_bound
  have hdm : Measurable d := hd.measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : Space))))
  let X : Space → ℂ := fun x ↦ ((H * x i : ℝ) : ℂ) * U x
  let Y : Space → ℂ := fun x ↦ ((x i : ℝ) : ℂ) * U x
  have hX := hU.measurable_coordinate i
  have hYX (x : Space) : Y x = (H : ℂ)⁻¹ * X x := by
    simp only [X, Y, Complex.ofReal_mul]
    field_simp
  have hYm : Measurable Y :=
    (Complex.measurable_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).mul hU.measurable
  have hBH : B ≤ H⁻¹ * B := le_mul_of_one_le_left ((norm_nonneg _).trans (hB 0)) ((one_le_inv₀ hH).mpr hU.le_one)
  have hBY (x : Space) : ‖Y x‖ ≤ H⁻¹ * B := by
    rw [hYX, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le]
    exact mul_le_mul_of_nonneg_left (hBc i x) (inv_nonneg.mpr hH.le)
  have hBU (x : Space) : ‖U x‖ ≤ H⁻¹ * B := (hB x).trans hBH
  obtain ⟨CG, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  have hqa := hq H θ
  -- the four errors
  obtain ⟨e₁, -⟩ := h₁ hH hU.le_one θ hx₀ hdm hX hU.measurable_gradient (hBc i) hBf (hU.coordinate_weight_le i)
    hU.bound
  obtain ⟨-, e₂⟩ := h₂ hH hU.le_one θ hx₀ hdm hU.measurable hU.measurable_gradient hB hBf hU.norm_le hU.bound
  obtain ⟨e₃, -⟩ := h₃ hH hU.le_one θ hd' hU.measurable hU.measurable_gradient hB hBf hU.norm_le hU.bound
  have e₄ (k : Fin 3) := h₄ k hH θ hU.measurable hU.norm_le hU.bound
  have E₁ := e₁.const_mul (2 * Real.pi * Complex.I * (H : ℂ)⁻¹)
  have E₃ := e₃.const_mul (1 / 2)
  have E₄ := (FixedRowsLe.sum Finset.univ fun k _ ↦ e₄ k).const_mul (H / (2 * (2 * Real.pi * Complex.I)))
  -- the pieces of the two products
  have hop₁ : assembleDriftOp d i U = fun x ↦ 2 * Real.pi * Complex.I *
        weylFourierOp volume (fun z _ ↦ d z) Y x +
      1 / 2 * weylFourierOp volume (fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d z) U x :=
    funext (assembleDriftOp_eq hd hd' hU.measurable hBU hBY)
  have hdY (x : Space) := (assemble_op_integrable hd hYm hBY x).2
  have hdU (x : Space) := (assemble_op_integrable hd' hU.measurable hB x).2
  have hmY := measurable_fixedRows_op hd.measurable hYm
  have hmU := measurable_fixedRows_op hd'.measurable hU.measurable
  have hleft (x : Space) : assembleOp G H θ (assembleDriftOp d i U) x =
      2 * Real.pi * Complex.I * assembleOp G H θ (weylFourierOp volume (fun z _ ↦ d z) Y) x +
        1 / 2 * assembleOp G H θ (weylFourierOp volume
          (fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d z) U) x := by
    rw [hop₁]
    refine (assemble_op_add hqa (hmY.const_mul _) (hmU.const_mul _) (fun x ↦ (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hdY x) (norm_nonneg _))) (fun x ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hdU x) (norm_nonneg _))) x).trans ?_
    exact congrArg₂ (· + ·) (fixedRows_op_const_mul _ _ _ x) (fixedRows_op_const_mul _ _ _ x)
  -- the output of the test
  let φ := assembleOp G H θ U
  have hφm : Measurable φ := measurable_assembleOp hG H θ hU.measurable
  have hφB (x : Space) := (assemble_op_integrable hqa hU.measurable hB x).2
  have hφc (x : Space) : ((x i : ℝ) : ℂ) * φ x = assembleOp G H θ Y x +
      (1 / (2 * Real.pi * Complex.I) : ℂ) * assembleOp (assemblePos G i) H θ U x :=
    coordinate_assembleOp hG i hU.measurable hB hBY x
  obtain ⟨CP, -, hqP⟩ := exists_assembleAmp_le (hG.pos i).toAssembleSmooth
  have hAY (x : Space) := (assemble_op_integrable hqa hYm hBY x).2
  have hAP (x : Space) := (assemble_op_integrable (hqP H θ) hU.measurable hB x).2
  have hmAY : Measurable (assembleOp G H θ Y) := measurable_assembleOp hG H θ hYm
  have hmAP := measurable_assembleOp (hG.pos i) H θ hU.measurable
  have hφcB : ∃ B', ∀ x, ‖((x i : ℝ) : ℂ) * φ x‖ ≤ B' := ⟨_, fun x ↦ by
    rw [hφc]
    exact (norm_add_le _ _).trans (add_le_add (hAY x) ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hAP x) (norm_nonneg _))))⟩
  obtain ⟨B', hB'⟩ := hφcB
  have hright (x : Space) : assembleDriftOp d i φ x = 2 * Real.pi * Complex.I *
        weylFourierOp volume (fun z _ ↦ d z) (assembleOp G H θ Y) x +
      weylFourierOp volume (fun z _ ↦ d z) (assembleOp (assemblePos G i) H θ U) x +
      1 / 2 * weylFourierOp volume (fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d z) φ x := by
    rw [assembleDriftOp_eq hd hd' hφm (fun x ↦ (hφB x).trans (le_max_left _ B'))
      (fun x ↦ (hB' x).trans (le_max_right _ _)) x, funext hφc]
    have hs := assemble_op_add hd hmAY (hmAP.const_mul (1 / (2 * Real.pi * Complex.I) : ℂ)) hAY
      (fun x ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hAP x) (norm_nonneg _))) x
    rw [hs, fixedRows_op_const_mul]
    field_simp
  -- the scaling `Y = H⁻¹ X`
  have hYe : Y = fun x ↦ (H : ℂ)⁻¹ * X x := funext hYX
  have hs₁ (x : Space) : assembleOp G H θ (weylFourierOp volume (fun z _ ↦ d z) Y) x =
      (H : ℂ)⁻¹ * assembleOp G H θ (weylFourierOp volume (fun z _ ↦ d z) X) x := by
    rw [hYe, funext (fixedRows_op_const_mul (fun z _ ↦ d z) (H : ℂ)⁻¹ X)]
    exact fixedRows_op_const_mul _ _ _ x
  have hs₂ (x : Space) : weylFourierOp volume (fun z _ ↦ d z) (assembleOp G H θ Y) x =
      (H : ℂ)⁻¹ * weylFourierOp volume (fun z _ ↦ d z) (assembleOp G H θ X) x := by
    have e : assembleOp G H θ Y = fun x ↦ (H : ℂ)⁻¹ * assembleOp G H θ X x := by
      rw [hYe]
      exact funext (fixedRows_op_const_mul _ _ _)
    rw [e]
    exact fixedRows_op_const_mul _ _ _ x
  have hcov (k : Fin 3) (x : Space) : assembleOp (F k) H θ X x = assembleOp (assembleZeta i (F k)) H θ U x -
      (H / (2 * (2 * Real.pi * Complex.I)) : ℂ) * assembleOp (assemblePos (F k) i) H θ U x :=
    assembleOp_covector (hF k) i hU.measurable hB x
  refine (((E₁.sub e₂).add E₃).sub E₄).mono ?_ |>.congr (.of_forall fun x ↦ ?_)
  · have n₁ : ‖2 * Real.pi * Complex.I * (H : ℂ)⁻¹‖ = 2 * Real.pi * H⁻¹ := by
      simp [Complex.norm_real, abs_of_pos Real.pi_pos, abs_of_pos hH]
    have n₂ : ‖(H / (2 * (2 * Real.pi * Complex.I)) : ℂ)‖ ≤ H := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hH.le]
      refine div_le_self hH.le ?_
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le]
      linarith only [Real.two_le_pi]
    have n₃ : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    rw [n₁, ← Finset.sum_mul]
    have t₁ : 2 * Real.pi * H⁻¹ * ((A₁ * x₀ + C₁ * H) * H * a) = 2 * Real.pi * (A₁ * x₀ + C₁ * H) * a := by
      field_simp
    have t₃ : ‖(1 / 2 : ℂ)‖ * (C₃ * M * H * a) ≤ C₃ * M * H * a :=
      mul_le_of_le_one_left (by positivity) n₃
    have t₄ : ‖(H / (2 * (2 * Real.pi * Complex.I)) : ℂ)‖ * ((∑ k, C₄ k) * a) ≤ H * ((∑ k, C₄ k) * a) :=
      mul_le_mul_of_nonneg_right n₂ (by positivity)
    rw [t₁]
    have hle₂ : M * H ≤ H * (1 + M) := by linarith only [hH]
    have hle₃ : H ≤ H * (1 + M) := le_mul_of_one_le_right hH.le (le_add_of_nonneg_right hM)
    calc _ ≤ 2 * Real.pi * (A₁ * x₀ + C₁ * (H * (1 + M))) * a + (A₂ * x₀ + C₂ * (H * (1 + M))) * a +
          C₃ * (H * (1 + M)) * a + (∑ k, C₄ k) * (H * (1 + M)) * a := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) (t₃.trans ?_)) (t₄.trans ?_)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hle₃ hC₁)) (by positivity)) ha
          · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle₃ hC₂)) ha
          · rw [mul_assoc C₃]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle₂ hC₃) ha
          · calc H * ((∑ k, C₄ k) * a) = (∑ k, C₄ k) * H * a := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle₃ hS) ha
      _ = _ := by ring
  · have hsum : ∑ k, assembleOp (F k) H θ X x = ∑ k, assembleOp (assembleZeta i (F k)) H θ U x -
        (H / (2 * (2 * Real.pi * Complex.I)) : ℂ) * ∑ k, assembleOp (assemblePos (F k) i) H θ U x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hcov k x
    refine drift_algebra hH₀ ((hleft x).trans ?_) ((hright x).trans ?_) hsum (Finset.mul_sum _ _ _).symm
    · rw [hs₁]
      rfl
    · rw [hs₂]
      rfl

end NLW
