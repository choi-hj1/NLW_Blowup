module

public import NLW.Acoustic.VanishCloseAssembleFaceBalance
public import NLW.Acoustic.VanishCloseAssembleFaceDriftSum
public import NLW.Acoustic.VanishCloseAssembleFaceMetricTerm

import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport identity on a time slice

(8.13), at finite scale and at one time. The equations are `U' = δ U + H⁻¹ Y - K U` and `Y' = - M ŵ
- K Y - v₀ ŵ + F - 2 c Y` for the displacement `U = H⁻¹ ŵ` and the velocity `Y`, with the drift `K`
and the divergence operator `M`. In the imaginary part of the derivative of `⟨Op(G) U, Y⟩` the rapid
potential and the pairing of `Y` with itself are real and drop out. The shift gives the term `- 2 c
G` of the symbol below.

* `assembleTotalSymbol`: the symbol `𝒯 G + (δ - 2 c) G`.
* `exists_assemble_identity`: the derivative is the integrand of `assembleBalance`, up to small errors.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- The symbol `𝒯 G + (δ - 2 c) G` of the pairing with the velocity. -/
@[expose] def assembleTotalSymbol (δ c : ℝ) (Ω : ℝ × ℝ) (P : Fin 3 → WeylPhaseAmbient × Space → ℝ)
    (G : PS × Space → ℝ) (x : PS × Space) : ℝ :=
  assembleTimeSymbol δ Ω G x + assembleDriftSymbol P G x + (δ - 2 * c) * G x

/-- The divergence operator `M` of the metric `1 + p`, applied to `ŵ = H U`. -/
@[expose] def assembleDivergence (p : Fin 3 → Fin 3 → Space → ℂ) (H : ℝ) (U : Space → ℂ) (x : Space) : ℂ :=
  ∑ i, ((2 * Real.pi * x i : ℝ) : ℂ) * fixedRowsFlux p (fun x ↦ H * U x) i x

variable {G : PS × Space → ℝ}

theorem AssembleTest.totalSymbol (hG : AssembleTest G) (δ c : ℝ) (Ω : ℝ × ℝ)
    {P : Fin 3 → WeylPhaseAmbient × Space → ℝ} (hP : ∀ i, AssembleSmooth (P i)) :
    AssembleTest (assembleTotalSymbol δ c Ω P G) :=
  ((hG.timeSymbol δ Ω).add (hG.driftSymbol hP)).add (hG.const_mul _)

/-- Pairing of an output with weighted norm at most `c` with a field dominated by the weighted `f`. -/
theorem assemble_pair_weighted {H : ℝ} (hH : 0 < H) {E φ f : Space → ℂ} {c b : ℝ}
    (hE : FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * E x) c) (hφ : Measurable φ)
    (h : ∀ x, ‖φ x‖ ≤ assembleWeight H x * ‖f x‖) (hf : FixedRowsLe f b) :
    ‖∫ x, E x * conj (φ x)‖ ≤ c * b := by
  have hw (x : Space) : 0 < assembleWeight H x := zero_lt_one.trans_le (one_le_assembleWeight hH x)
  have hm : Measurable fun x : Space ↦ ((assembleWeight H x)⁻¹ : ℂ) * φ x :=
    (Complex.measurable_ofReal.comp (measurable_assembleWeight H)).inv.mul hφ
  have h₁ : FixedRowsLe (fun x ↦ ((assembleWeight H x)⁻¹ : ℂ) * φ x) b := by
    have h₂ := hf.of_norm_le hm.aestronglyMeasurable zero_le_one fun x ↦ by
      rw [one_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw x).le,
        inv_mul_le_iff₀ (hw x)]
      exact h x
    rwa [one_mul] at h₂
  have hb := fixedRows_norm_integral_mul_conj_le hE h₁
  refine (congrArg norm (integral_congr_ae (.of_forall fun x ↦ ?_))).trans_le hb
  have hne : (assembleWeight H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw x).ne'
  rw [map_mul, map_inv₀, Complex.conj_ofReal]
  field_simp

private theorem real_pairing (hG : AssembleTest G) (H : ℝ) (θ : WeylPhaseAmbient) {f : Space → ℂ}
    (hf : Measurable f) {a : ℝ} (hfa : FixedRowsLe f a) :
    (∫ x, assembleOp G H θ f x * conj (f x)).im = 0 := by
  obtain ⟨_, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← integral_conj]
  refine Eq.trans ?_ ((hq H θ).pairing (conj_assembleAmp G H θ) hf hf hfa hfa).symm
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [map_mul, Complex.conj_conj]
  exact mul_comm _ _

private theorem identity_algebra {I₀ I₁ I₂ Q L₁ L₂ S₁ S₂ φ N : ℂ} {δ c v h : ℝ} (h₁ : S₁.im = 0)
    (h₂ : S₂.im = 0) : ((-Q + L₁ - v * S₁ + φ - 2 * c * I₁) + I₀ + (δ * I₁ + h * S₂ - L₂)).im -
      ((I₀ + I₂ + (δ - 2 * c : ℝ) * I₁).im + 2 * Real.pi * N.re) =
        -(Q.im + 2 * Real.pi * N.re) - (L₂ - L₁ + I₂).im + φ.im := by
  have e₁ : (2 * c * I₁ : ℂ) = ((2 * c : ℝ) : ℂ) * I₁ := by push_cast; ring
  rw [e₁]
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.im_ofReal_mul, h₁, h₂]
  ring

/-- (8.13), at finite scale and at one time: the imaginary part of the derivative of `⟨Op(G) U, Y⟩`
is the integrand of `assembleBalance`, up to an error of size `x₀ + H (1 + M)` relative to the norms
`a` of the gradient and `b` of the saturated velocity, and an error from the forcing `F`. The
constant of `x₀` depends on the test, `δ`, `c` and `Ω` only, not on the coefficients `P` and `g`. -/
theorem exists_assemble_identity (hG : AssembleTest G) (δ c : ℝ) (Ω : ℝ × ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {P : Fin 3 → WeylPhaseAmbient × Space → ℝ}
      {g : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ}, (∀ i, AssembleSmooth (P i)) →
      (∀ i j, AssembleSmooth (g i j)) → ∃ C : ℝ, 0 ≤ C ∧ ∀ {H a : ℝ} {U : Space → ℂ}, AssembleSlice H a U →
      ∀ θ {d : Fin 3 → Space → ℂ} {p : Fin 3 → Fin 3 → Space → ℂ} {x₀ D M K : ℝ},
      (∀ i, FixedRowsAmp x₀ (fun z _ ↦ d i z - assembleFourier (P i) θ z)) →
      (∀ i, FixedRowsAmp D (fun z _ ↦ d i z)) →
      (∀ i, FixedRowsAmp M (fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * d i z)) →
      FixedRowsDrift K (assembleDriftSum d) →
      (∀ z ξ, conj (assembleDriftSum d (-z) ξ) = -assembleDriftSum d z ξ) →
      (∀ i j, FixedRowsAmp x₀ (fun z _ ↦ p i j z - assembleFourier (g i j) θ z)) →
      (∀ i j, FixedRowsAmp D (fun z _ ↦ p i j z)) → (∀ i j z, conj (p i j (-z)) = p i j z) →
      (∀ i j, p i j = p j i) → ∀ {Y y F : Space → ℂ} {b f : ℝ}, Measurable Y →
      (∀ x, ‖Y x‖ ≤ assembleWeight H x * ‖y x‖) → FixedRowsLe y b →
      (∃ b', FixedRowsLe (fun x ↦ (J x : ℂ) * Y x) b') → FixedRowsLe F f →
      (∃ m, FixedRowsLe (assembleDivergence p H U) m) → ∀ v₀ : ℝ,
      |((∫ x, assembleOp G H θ U x * conj (-assembleDivergence p H U x -
              weylFourierOp volume (assembleDriftSum d) Y x - v₀ * U x + F x - 2 * c * Y x)) +
            (∫ x, assembleOp (assembleTimeSymbol δ Ω G) H θ U x * conj (Y x)) +
            ∫ x, assembleOp G H θ (fun x ↦ δ * U x + (H : ℂ)⁻¹ * Y x -
              weylFourierOp volume (assembleDriftSum d) U x) x * conj (Y x)).im -
          ((∫ x, assembleOp (assembleTotalSymbol δ c Ω P G) H θ U x * conj (Y x)).im +
            2 * Real.pi * (∫ x, assembleOp (assembleMetricSymbol g G) H θ U x * conj (U x)).re)| ≤
        (C₀ * x₀ + C * (H * (1 + M))) * (a * (a + b)) + C * (a * f) := by
  obtain ⟨A₁, hA₁, h₁⟩ := exists_assemble_drift_sum hG
  obtain ⟨A₂, hA₂, h₂⟩ := exists_assemble_metric hG
  obtain ⟨A₃, hA₃, h₃⟩ := exists_assembleOp_le hG
  refine ⟨A₁ + A₂, add_nonneg hA₁ hA₂, fun {P g} hP hg ↦ ?_⟩
  obtain ⟨B₁, hB₁, h₁⟩ := h₁ hP
  obtain ⟨B₂, hB₂, h₂⟩ := h₂ hg
  refine ⟨B₁ + B₂ + A₃, by positivity, fun {H a U} hU θ d p x₀ D M K hx₀ hd hd' hk hks hy₀ hp hps hsym
    Y y F b f hY hYy hy hYJ hF hdiv v₀ ↦ ?_⟩
  have hH := hU.pos
  have ha := hU.bound.nonneg
  have hb := hy.nonneg
  have hx := (hx₀ 0).nonneg
  have hM := (hd' 0).nonneg
  have hf := hF.nonneg
  obtain ⟨b', hYJ⟩ := hYJ
  obtain ⟨m, hdiv⟩ := hdiv
  have hJm : Measurable fun x : Space ↦ (J x : ℂ) :=
    Complex.measurable_ofReal.comp measurable_fixedRows_japaneseBracket
  have hYl : FixedRowsLe Y b' := by
    have h := hYJ.of_norm_le hY.aestronglyMeasurable zero_le_one fun x ↦ by
      rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_pos x).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket x)
    rwa [one_mul] at h
  obtain ⟨hUl, hUJ⟩ := hU.moment_le
  obtain ⟨_, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  have hqa := hq H θ
  let A := assembleOp G H θ
  let Kd := weylFourierOp volume (assembleDriftSum d)
  have hAUm : Measurable (A U) := measurable_assembleOp hG H θ hU.measurable
  have hAU := hU.unweight hAUm (h₃ hH θ hU.measurable hU.norm_le hU.bound)
  have hAUJ := hqa.bracket_op_le hU.measurable hUJ
  have hKUm : Measurable (Kd U) := measurable_fixedRows_op hk.measurable hU.measurable
  have hKU := hk.op_le hU.measurable hUJ
  have hKYm : Measurable (Kd Y) := measurable_fixedRows_op hk.measurable hY
  have hKY := hk.op_le hY hYJ
  have hKAm : Measurable (Kd (A U)) := measurable_fixedRows_op hk.measurable hAUm
  have hKA := hk.op_le hAUm hAUJ
  have hAKm : Measurable (A (Kd U)) := measurable_assembleOp hG H θ hKUm
  have hAK := (hqa.op_le hKUm hKU).2
  have hAY := (hqa.op_le hY hYl).2
  -- the symbols
  have hT₀ := hG.timeSymbol δ Ω
  have hT₁ := hG.driftSymbol hP
  have op_L2 {F : PS × Space → ℝ} (hF : AssembleTest F) : ∃ c, FixedRowsLe (assembleOp F H θ U) c := by
    obtain ⟨C, -, h⟩ := exists_assembleAmp_le hF.toAssembleSmooth
    exact ⟨_, ((h H θ).op_le hU.measurable hUl).2⟩
  obtain ⟨_, hO₀⟩ := op_L2 hT₀
  obtain ⟨_, hO₁⟩ := op_L2 hT₁
  have i₀ := fixedRows_integrable_mul_conj hO₀ hYl
  have i₁ := fixedRows_integrable_mul_conj hO₁ hYl
  have i₂ := fixedRows_integrable_mul_conj hAU hYl
  obtain ⟨B, hB, -⟩ := hU.exists_bound
  let I₀ := ∫ x, assembleOp (assembleTimeSymbol δ Ω G) H θ U x * conj (Y x)
  let I₁ := ∫ x, A U x * conj (Y x)
  let I₂ := ∫ x, assembleOp (assembleDriftSymbol P G) H θ U x * conj (Y x)
  let Q := ∫ x, A U x * conj (assembleDivergence p H U x)
  let L₁ := ∫ x, Kd (A U) x * conj (Y x)
  let L₂ := ∫ x, A (Kd U) x * conj (Y x)
  let S₁ := ∫ x, A U x * conj (U x)
  let S₂ := ∫ x, A Y x * conj (Y x)
  let φ := ∫ x, A U x * conj (F x)
  have e₀ : (∫ x, assembleOp (assembleTotalSymbol δ c Ω P G) H θ U x * conj (Y x)) =
      I₀ + I₂ + (δ - 2 * c : ℝ) * I₁ := by
    simp only [I₀, I₁, I₂]
    rw [← integral_const_mul, ← integral_add i₀ i₁]
    refine Eq.trans ?_ (integral_add (i₀.add i₁) (i₂.const_mul _))
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have e := assembleOp_add (H := H) (θ := θ) (hT₀.add hT₁) (hG.const_mul (δ - 2 * c)) hU.measurable hB x
    rw [assembleOp_add hT₀ hT₁ hU.measurable hB, assembleOp_const_mul hG _ hU.measurable hB] at e
    dsimp only
    rw [show assembleOp (assembleTotalSymbol δ c Ω P G) H θ U x = _ from e]
    ring
  -- the derivative of the velocity
  have j₁ := fixedRows_integrable_mul_conj hAU hdiv
  have j₂ := fixedRows_integrable_mul_conj hAU hKY
  have j₃ := fixedRows_integrable_mul_conj hAU hUl
  have j₄ := fixedRows_integrable_mul_conj hAU hF
  have hskew : (∫ x, A U x * conj (Kd Y x)) = -L₁ := by
    rw [← neg_eq_iff_eq_neg]
    exact (fixedRows_drift_pairing hk hks hAUm hY hAUJ hYl).symm
  have e₁ : (∫ x, A U x * conj (-assembleDivergence p H U x - Kd Y x - v₀ * U x + F x - 2 * c * Y x)) =
      -Q + L₁ - v₀ * S₁ + φ - 2 * c * I₁ := by
    have h : (∫ x, A U x * conj (-assembleDivergence p H U x - Kd Y x - v₀ * U x + F x - 2 * c * Y x)) =
        -Q - (∫ x, A U x * conj (Kd Y x)) - v₀ * S₁ + φ - 2 * c * I₁ := by
      simp only [Q, S₁, φ, I₁]
      rw [← integral_neg, ← integral_const_mul, ← integral_const_mul]
      have k₁ : Integrable fun x ↦ -(A U x * conj (assembleDivergence p H U x)) := j₁.neg
      have k₂ : Integrable fun x ↦ -(A U x * conj (assembleDivergence p H U x)) - A U x * conj (Kd Y x) :=
        k₁.sub j₂
      have k₃ : Integrable fun x ↦ -(A U x * conj (assembleDivergence p H U x)) - A U x * conj (Kd Y x) -
          v₀ * (A U x * conj (U x)) := k₂.sub (j₃.const_mul _)
      have k₄ : Integrable fun x ↦ -(A U x * conj (assembleDivergence p H U x)) - A U x * conj (Kd Y x) -
          v₀ * (A U x * conj (U x)) + A U x * conj (F x) := k₃.add j₄
      rw [← integral_sub k₁ j₂, ← integral_sub k₂ (j₃.const_mul _), ← integral_add k₃ j₄,
        ← integral_sub k₄ (i₂.const_mul _)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [map_sub, map_add, map_neg, map_mul, Complex.conj_ofReal, map_ofNat]
      ring
    rw [h, hskew]
    ring
  -- the derivative of the displacement
  have hdU₁ : FixedRowsLe (fun x ↦ (δ : ℂ) * U x + (H : ℂ)⁻¹ * Y x) _ := (hUl.const_mul _).add (hYl.const_mul _)
  have hdU₁m : Measurable fun x ↦ (δ : ℂ) * U x + (H : ℂ)⁻¹ * Y x :=
    (hU.measurable.const_mul _).add (hY.const_mul _)
  have e₂ : (∫ x, A (fun x ↦ δ * U x + (H : ℂ)⁻¹ * Y x - Kd U x) x * conj (Y x)) =
      δ * I₁ + (H⁻¹ : ℝ) * S₂ - L₂ := by
    have a₁ := hqa.op_sub hdU₁m hKUm hdU₁ hKU
    have a₂ := hqa.op_add (hU.measurable.const_mul (δ : ℂ)) (hY.const_mul (H : ℂ)⁻¹) (hUl.const_mul _)
      (hYl.const_mul _)
    have k₁ : Integrable fun x ↦ (δ : ℂ) * (A U x * conj (Y x)) := i₂.const_mul (δ : ℂ)
    have k₂ : Integrable fun x ↦ ((H⁻¹ : ℝ) : ℂ) * (A Y x * conj (Y x)) :=
      (fixedRows_integrable_mul_conj hAY hYl).const_mul ((H⁻¹ : ℝ) : ℂ)
    have k₃ : Integrable fun x ↦ A (Kd U) x * conj (Y x) := fixedRows_integrable_mul_conj hAK hYl
    have k₄ : Integrable fun x ↦ (δ : ℂ) * (A U x * conj (Y x)) + ((H⁻¹ : ℝ) : ℂ) * (A Y x * conj (Y x)) :=
      k₁.add k₂
    simp only [I₁, S₂, L₂]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add k₁ k₂]
    refine Eq.trans ?_ (integral_sub k₄ k₃)
    refine integral_congr_ae ?_
    filter_upwards [a₁, a₂] with x h₁ h₂
    have h₃ : A (fun x ↦ δ * U x + (H : ℂ)⁻¹ * Y x - Kd U x) x =
        δ * A U x + (H : ℂ)⁻¹ * A Y x - A (Kd U) x := by
      refine h₁.trans (congrArg (· - A (Kd U) x) (h₂.trans ?_))
      rw [fixedRows_op_const_mul, fixedRows_op_const_mul]
      rfl
    rw [h₃, Complex.ofReal_inv]
    ring
  have hS₁ : S₁.im = 0 := real_pairing hG H θ hU.measurable hUl
  have hS₂ : S₂.im = 0 := real_pairing hG H θ hY hYl
  -- the three errors
  have b₁ : |Q.im + 2 * Real.pi * (assembleForm (assembleMetricSymbol g G) H θ U).re| ≤
      (A₂ * x₀ + B₂ * H) * a ^ 2 := h₂ hU θ hy₀ hp hps hsym
  have b₂ : |(L₂ - L₁ + I₂).im| ≤ (A₁ * x₀ + B₁ * (H * (1 + M))) * a * b := by
    refine (Complex.abs_im_le_norm _).trans ?_
    refine le_trans (le_of_eq (congrArg norm ?_)) (assemble_pair_weighted hH (h₁ hU θ hx₀ hd hd') hY hYy hy)
    have k₁ : Integrable fun x ↦ A (Kd U) x * conj (Y x) := fixedRows_integrable_mul_conj hAK hYl
    have k₂ : Integrable fun x ↦ Kd (A U) x * conj (Y x) := fixedRows_integrable_mul_conj hKA hYl
    have k₃ : Integrable fun x ↦ A (Kd U) x * conj (Y x) - Kd (A U) x * conj (Y x) := k₁.sub k₂
    simp only [L₁, L₂, I₂]
    rw [← integral_sub k₁ k₂, ← integral_add k₃ i₁]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [A, Kd]
    ring
  have b₃ : |φ.im| ≤ A₃ * a * f :=
    (Complex.abs_im_le_norm _).trans (fixedRows_norm_integral_mul_conj_le hAU hF)
  have hmain := identity_algebra (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (Q := Q) (L₁ := L₁) (L₂ := L₂)
    (φ := φ) (N := assembleForm (assembleMetricSymbol g G) H θ U) (δ := δ) (c := c) (v := v₀) (h := H⁻¹) hS₁ hS₂
  change |((∫ x, A U x * conj (-assembleDivergence p H U x - Kd Y x - v₀ * U x + F x - 2 * c * Y x)) + I₀ +
      ∫ x, A (fun x ↦ δ * U x + (H : ℂ)⁻¹ * Y x - Kd U x) x * conj (Y x)).im -
        ((∫ x, assembleOp (assembleTotalSymbol δ c Ω P G) H θ U x * conj (Y x)).im +
          2 * Real.pi * (assembleForm (assembleMetricSymbol g G) H θ U).re)| ≤ _
  rw [e₀, e₁, e₂, hmain]
  have hHM : H ≤ H * (1 + M) := le_mul_of_one_le_right hH.le (le_add_of_nonneg_right hM)
  have hHM₀ : 0 ≤ H * (1 + M) := by positivity
  have haa : a ^ 2 ≤ a * (a + b) := by nlinarith only [mul_nonneg ha hb]
  have hab : a * b ≤ a * (a + b) := by nlinarith only [sq_nonneg a]
  have hS₀ : 0 ≤ a * (a + b) := by positivity
  calc _ ≤ |Q.im + 2 * Real.pi * (assembleForm (assembleMetricSymbol g G) H θ U).re| + |(L₂ - L₁ + I₂).im| +
        |φ.im| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_neg]
    _ ≤ (A₂ * x₀ + B₂ * H) * a ^ 2 + (A₁ * x₀ + B₁ * (H * (1 + M))) * a * b + A₃ * a * f :=
        add_le_add (add_le_add b₁ b₂) b₃
    _ ≤ (A₂ * x₀ + B₂ * (H * (1 + M))) * (a * (a + b)) +
          (A₁ * x₀ + B₁ * (H * (1 + M))) * (a * (a + b)) + A₃ * (a * f) := by
        refine add_le_add (add_le_add ?_ ?_) (mul_assoc _ _ _).le
        · exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hHM hB₂)) haa (sq_nonneg a)
            (by positivity)
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hab (by positivity)
    _ ≤ _ := by
        have r₁ : 0 ≤ A₃ * (H * (1 + M)) * (a * (a + b)) := by positivity
        have r₂ : 0 ≤ (B₁ + B₂) * (a * f) := by positivity
        nlinarith only [r₁, r₂]

end NLW
