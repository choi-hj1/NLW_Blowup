module

public import NLW.Acoustic.VanishCloseAssembleFaceSlice

import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairings with a metric coefficient on a time slice

Lemmas 8.9 and 8.10: in the pairings of the principal terms one factor of the gradient is moved to
the symbol, a coefficient of the metric is replaced by its product with the test, and the commutator
with the coefficient by its principal symbol. All errors are small in the weighted norms.

* `AssembleSlice.pair_le`: the pairing of a weighted output with a field of the slice.
* `exists_assemble_pair_covector`, `exists_assemble_pair_product`, `exists_assemble_pair_commutator`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- The rescaled gradient `H ξᵢ U` of a time slice. -/
@[expose] def assembleGradient (H : ℝ) (U : Space → ℂ) (i : Fin 3) (x : Space) : ℂ :=
  ((H * x i : ℝ) : ℂ) * U x

namespace AssembleSlice

variable {H a : ℝ} {U : Space → ℂ}

theorem gradient_le (hU : AssembleSlice H a U) (i : Fin 3) : FixedRowsLe (assembleGradient H U i) a := by
  have h := hU.bound.of_norm_le (hU.measurable_coordinate i).aestronglyMeasurable zero_le_one fun x ↦ by
    rw [one_mul]
    exact hU.coordinate_le i x
  rwa [one_mul] at h

theorem measurable_gradient_coordinate (hU : AssembleSlice H a U) (i : Fin 3) :
    Measurable (assembleGradient H U i) := hU.measurable_coordinate i

theorem gradient_weight_le (hU : AssembleSlice H a U) (i : Fin 3) (x : Space) :
    ‖assembleGradient H U i x‖ ≤ assembleWeight H x * ‖((H * Λ x : ℝ) : ℂ) * U x‖ :=
  hU.coordinate_weight_le i x

/-- The pairing of an output `E` with weighted norm at most `c` with a field dominated by the weighted
gradient. -/
theorem pair_le (hU : AssembleSlice H a U) {E φ : Space → ℂ} {c : ℝ}
    (hE : FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * E x) c) (hφ : Measurable φ)
    (h : ∀ x, ‖φ x‖ ≤ assembleWeight H x * ‖((H * Λ x : ℝ) : ℂ) * U x‖) :
    Integrable (fun x ↦ E x * conj (φ x)) ∧ ‖∫ x, E x * conj (φ x)‖ ≤ c * a := by
  have hw (x : Space) := hU.weight_pos x
  have hm : Measurable fun x : Space ↦ ((assembleWeight H x)⁻¹ : ℂ) * φ x :=
    (Complex.measurable_ofReal.comp (measurable_assembleWeight H)).inv.mul hφ
  have h₁ : FixedRowsLe (fun x ↦ ((assembleWeight H x)⁻¹ : ℂ) * φ x) a := by
    have h₂ := hU.bound.of_norm_le hm.aestronglyMeasurable zero_le_one fun x ↦ by
      rw [one_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw x).le,
        inv_mul_le_iff₀ (hw x)]
      exact h x
    rwa [one_mul] at h₂
  have e (x : Space) : (assembleWeight H x : ℂ) * E x * conj (((assembleWeight H x)⁻¹ : ℂ) * φ x) =
      E x * conj (φ x) := by
    have hne : (assembleWeight H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw x).ne'
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hi := fixedRows_integrable_mul_conj hE h₁
  have hb := fixedRows_norm_integral_mul_conj_le hE h₁
  simp only [e] at hi hb
  exact ⟨hi, hb⟩

/-- The weight can be dropped. -/
theorem unweight (hU : AssembleSlice H a U) {E : Space → ℂ} {c : ℝ} (hEm : Measurable E)
    (hE : FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * E x) c) : FixedRowsLe E c := by
  have h := hE.of_norm_le hEm.aestronglyMeasurable zero_le_one fun x ↦ by
    rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hU.weight_pos x).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_assembleWeight hU.pos x)
  rwa [one_mul] at h

end AssembleSlice

variable {G : PS × Space → ℝ}

private theorem two_pi_I_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private theorem norm_quarter_le {H : ℝ} (hH : 0 < H) : ‖(H / (2 * (2 * Real.pi * Complex.I)) : ℂ)‖ ≤ H := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hH.le]
  refine div_le_self hH.le ?_
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  linarith only [Real.two_le_pi]

private theorem norm_inv_two_pi_I_le : ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_one]
  refine div_le_self zero_le_one ?_
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  linarith only [Real.two_le_pi]

/-- The pairing with the gradient `H ξⱼ U` puts a factor `ζⱼ` into the symbol. -/
theorem exists_assemble_pair_covector (hG : AssembleTest G) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H a : ℝ} {U : Space → ℂ}, AssembleSlice H a U → ∀ θ,
      ‖(∫ x, assembleOp G H θ U x * conj (assembleGradient H U j x)) -
        ∫ x, assembleOp (assembleZeta j G) H θ U x * conj (U x)‖ ≤ C * H * a ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_assembleOp_le (hG.pos j)
  obtain ⟨C', hC', h'⟩ := exists_assembleOp_le (hG.zeta j)
  refine ⟨C, hC, fun {H a U} hU θ ↦ ?_⟩
  obtain ⟨B, hB, -⟩ := hU.exists_bound
  let κ : ℂ := H / (2 * (2 * Real.pi * Complex.I))
  have h₁ := hU.pair_le (h hU.pos θ hU.measurable hU.norm_le hU.bound) hU.measurable hU.norm_le
  have h₂ := hU.pair_le (h' hU.pos θ hU.measurable hU.norm_le hU.bound) hU.measurable hU.norm_le
  have e : (∫ x, assembleOp G H θ U x * conj (assembleGradient H U j x)) =
      (∫ x, assembleOp (assembleZeta j G) H θ U x * conj (U x)) +
        κ * ∫ x, assembleOp (assemblePos G j) H θ U x * conj (U x) := by
    rw [← integral_const_mul, ← integral_add h₂.1 (h₁.1.const_mul κ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hc := covector_assembleOp (H := H) (θ := θ) hG j hU.measurable hB x
    simp only [assembleGradient, map_mul, Complex.conj_ofReal]
    linear_combination (conj (U x)) * hc
  rw [e, add_sub_cancel_left, norm_mul]
  calc _ ≤ H * (C * a * a) := mul_le_mul (norm_quarter_le hU.pos) h₁.2 (norm_nonneg _) hU.pos.le
    _ = _ := by ring

/-- The pairing of a test with `p (H ξⱼ U)`, for a real coefficient `p` close to `P`: the symbol is `ζⱼ P G`. -/
theorem exists_assemble_pair_product (hG : AssembleTest G) (j : Fin 3) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {P : WeylPhaseAmbient × Space → ℝ}, AssembleSmooth P → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H a : ℝ} {U : Space → ℂ}, AssembleSlice H a U → ∀ θ {p : Space → ℂ} {x₀ D : ℝ},
      FixedRowsAmp x₀ (fun z _ ↦ p z - assembleFourier P θ z) → FixedRowsAmp D (fun z _ ↦ p z) →
      (∀ z, conj (p (-z)) = p z) →
      ‖(∫ x, assembleOp G H θ U x *
          conj (weylFourierOp volume (fun z _ ↦ p z) (assembleGradient H U j) x)) -
        ∫ x, assembleOp (assembleZeta j (assembleProduct G P)) H θ U x * conj (U x)‖ ≤
          (C₀ * x₀ + C * H) * a ^ 2 := by
  obtain ⟨C₀, hC₀, h⟩ := exists_assemble_smooth hG
  obtain ⟨C₂, hC₂, h₂⟩ := exists_assembleOp_le hG
  refine ⟨C₀, hC₀, fun {P} hP ↦ ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h hP
  have hGP : AssembleTest (assembleProduct G P) := hG.product hP.smooth
  obtain ⟨C₃, hC₃, h₃⟩ := exists_assemble_pair_covector hGP j
  obtain ⟨C₄, hC₄, h₄⟩ := exists_assembleOp_le hGP
  refine ⟨C₁ + C₃, add_nonneg hC₁ hC₃, fun {H a U} hU θ p x₀ D hx₀ hp hps ↦ ?_⟩
  obtain ⟨B, hB, hBf, -⟩ := hU.exists_bound
  have hpm : Measurable p := hp.measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : Space))))
  have hXm := hU.measurable_gradient_coordinate j
  have hAm := measurable_assembleOp hG H θ hU.measurable
  have hA := hU.unweight hAm (h₂ hU.pos θ hU.measurable hU.norm_le hU.bound)
  obtain ⟨-, hE⟩ := h hU.pos hU.le_one θ hx₀ hpm hU.measurable hU.measurable_gradient hB hBf hU.norm_le hU.bound
  have h₅ := hU.pair_le hE hXm (hU.gradient_weight_le j)
  have h₆ := hU.pair_le (h₄ hU.pos θ hU.measurable hU.norm_le hU.bound) hXm (hU.gradient_weight_le j)
  have e : (∫ x, assembleOp G H θ U x *
        conj (weylFourierOp volume (fun z _ ↦ p z) (assembleGradient H U j) x)) =
      (∫ x, (weylFourierOp volume (fun z _ ↦ p z) (assembleOp G H θ U) x -
        assembleOp (assembleProduct G P) H θ U x) * conj (assembleGradient H U j x)) +
          ∫ x, assembleOp (assembleProduct G P) H θ U x * conj (assembleGradient H U j x) := by
    rw [← hp.pairing (fun z _ ↦ hps z) hAm hXm hA (hU.gradient_le j)]
    refine Eq.trans ?_ (integral_add h₅.1 h₆.1)
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [e, add_sub_assoc]
  refine (norm_add_le _ _).trans ((add_le_add h₅.2 (h₃ hU θ)).trans_eq ?_)
  ring

/-- The commutator of a test with a coefficient `p` close to `P`, between two components of the gradient: divided by
`H`, its symbol is `∑ₖ ζⱼ ζᵢ ∂ₖ P ∂_{ζₖ} G / (2 π i)`. -/
theorem exists_assemble_pair_commutator (hG : AssembleTest G) (i j : Fin 3) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {P : WeylPhaseAmbient × Space → ℝ}, AssembleSmooth P → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H a : ℝ} {U : Space → ℂ}, AssembleSlice H a U → ∀ θ {p : Space → ℂ} {x₀ : ℝ},
      FixedRowsAmp x₀ (fun z _ ↦ p z - assembleFourier P θ z) → Measurable p →
      ‖(H : ℂ)⁻¹ * (∫ x, (assembleOp G H θ (weylFourierOp volume (fun z _ ↦ p z) (assembleGradient H U i)) x -
          weylFourierOp volume (fun z _ ↦ p z) (assembleOp G H θ (assembleGradient H U i)) x) *
            conj (assembleGradient H U j x)) -
        1 / (2 * Real.pi * Complex.I) * ∑ k, ∫ x, assembleOp (assembleZeta j (assembleZeta i
          (assembleProduct (assembleCov G k) (assembleGrad P k)))) H θ U x * conj (U x)‖ ≤
            (C₀ * x₀ + C * H) * a ^ 2 := by
  obtain ⟨C₀, hC₀, h⟩ := exists_assemble_smooth hG
  refine ⟨C₀, hC₀, fun {P} hP ↦ ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h hP
  let F (k : Fin 3) : PS × Space → ℝ := assembleProduct (assembleCov G k) (assembleGrad P k)
  have hF (k : Fin 3) : AssembleTest (F k) := (hG.cov k).product (hP.grad k).smooth
  choose A hA hAp using fun k ↦ exists_assemble_pair_covector ((hF k).zeta i) j
  choose A' hA' hAp' using fun k ↦ exists_assembleOp_le ((hF k).pos i)
  choose A'' hA'' hAp'' using fun k ↦ exists_assembleOp_le ((hF k).zeta i)
  refine ⟨C₁ + ∑ k, (A k + A' k), add_nonneg hC₁ (Finset.sum_nonneg fun k _ ↦ add_nonneg (hA k) (hA' k)),
    fun {H a U} hU θ p x₀ hx₀ hpm ↦ ?_⟩
  have hH := hU.pos
  have hH₀ : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  obtain ⟨B, hB, hBf, hBc⟩ := hU.exists_bound
  have ha₂ : 0 ≤ a ^ 2 := sq_nonneg a
  have hXm (i : Fin 3) := hU.measurable_gradient_coordinate i
  let κ : ℂ := H / (2 * (2 * Real.pi * Complex.I))
  let q : ℂ := 1 / (2 * Real.pi * Complex.I)
  let X := assembleGradient H U
  obtain ⟨hE, -⟩ := h hH hU.le_one θ hx₀ hpm (hXm i) hU.measurable_gradient (hBc i) hBf
    (hU.gradient_weight_le i) hU.bound
  have h₁ := hU.pair_le hE (hXm j) (hU.gradient_weight_le j)
  have h₂ (k : Fin 3) := hU.pair_le (hAp' k hH θ hU.measurable hU.norm_le hU.bound) (hXm j)
    (hU.gradient_weight_le j)
  have h₃ (k : Fin 3) := hU.pair_le (hAp'' k hH θ hU.measurable hU.norm_le hU.bound) (hXm j)
    (hU.gradient_weight_le j)
  have hcov (k : Fin 3) (x : Space) : assembleOp (F k) H θ (X i) x =
      assembleOp (assembleZeta i (F k)) H θ U x - κ * assembleOp (assemblePos (F k) i) H θ U x :=
    assembleOp_covector (hF k) i hU.measurable hB x
  let E (x : Space) : ℂ := assembleOp G H θ (weylFourierOp volume (fun z _ ↦ p z) (X i)) x -
    weylFourierOp volume (fun z _ ↦ p z) (assembleOp G H θ (X i)) x -
      (H / (2 * Real.pi * Complex.I) : ℂ) * ∑ k, assembleOp (F k) H θ (X i) x
  have e : (∫ x, (assembleOp G H θ (weylFourierOp volume (fun z _ ↦ p z) (X i)) x -
        weylFourierOp volume (fun z _ ↦ p z) (assembleOp G H θ (X i)) x) * conj (X j x)) =
      (∫ x, E x * conj (X j x)) + (H * q) * ∑ k, ((∫ x, assembleOp (assembleZeta i (F k)) H θ U x *
        conj (X j x)) - κ * ∫ x, assembleOp (assemblePos (F k) i) H θ U x * conj (X j x)) := by
    let f (k : Fin 3) (x : Space) : ℂ := assembleOp (assembleZeta i (F k)) H θ U x * conj (X j x) -
      κ * (assembleOp (assemblePos (F k) i) H θ U x * conj (X j x))
    have hf (k : Fin 3) : Integrable (f k) := (h₃ k).1.sub ((h₂ k).1.const_mul κ)
    have hfi (k : Fin 3) : ∫ x, f k x = (∫ x, assembleOp (assembleZeta i (F k)) H θ U x *
        conj (X j x)) - κ * ∫ x, assembleOp (assemblePos (F k) i) H θ U x * conj (X j x) :=
      (integral_sub (h₃ k).1 ((h₂ k).1.const_mul κ)).trans (congrArg _ (integral_const_mul _ _))
    have hs (x : Space) : ∑ k, f k x = (∑ k, assembleOp (F k) H θ (X i) x) * conj (X j x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hcov]; ring
    have hsum : ∑ k, ∫ x, f k x = ∫ x, ∑ k, f k x := (integral_finsetSum _ fun k _ ↦ hf k).symm
    simp only [← hfi]
    rw [hsum, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add h₁.1 ((integrable_finsetSum _ fun k _ ↦ hf k).const_mul (H * q)))
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (_ - _) * conj (X j x) = E x * conj (X j x) + (H * q) * ∑ k, f k x
    rw [hs]
    simp only [E, q]
    ring
  have hmain : (H : ℂ)⁻¹ * (∫ x, (assembleOp G H θ (weylFourierOp volume (fun z _ ↦ p z) (X i)) x -
        weylFourierOp volume (fun z _ ↦ p z) (assembleOp G H θ (X i)) x) * conj (X j x)) -
      q * ∑ k, ∫ x, assembleOp (assembleZeta j (assembleZeta i (F k))) H θ U x * conj (U x) =
      (H : ℂ)⁻¹ * (∫ x, E x * conj (X j x)) + q * ∑ k, (((∫ x, assembleOp (assembleZeta i (F k)) H θ U x *
        conj (X j x)) - ∫ x, assembleOp (assembleZeta j (assembleZeta i (F k))) H θ U x * conj (U x)) -
          κ * ∫ x, assembleOp (assemblePos (F k) i) H θ U x * conj (X j x)) := by
    rw [e]
    simp only [Finset.sum_sub_distrib]
    field_simp
    ring
  change ‖(H : ℂ)⁻¹ * (∫ x, (assembleOp G H θ (weylFourierOp volume (fun z _ ↦ p z) (X i)) x -
        weylFourierOp volume (fun z _ ↦ p z) (assembleOp G H θ (X i)) x) * conj (X j x)) -
      q * ∑ k, ∫ x, assembleOp (assembleZeta j (assembleZeta i (F k))) H θ U x * conj (U x)‖ ≤ _
  rw [hmain]
  have b₁ : ‖(H : ℂ)⁻¹ * ∫ x, E x * conj (X j x)‖ ≤ (C₀ * x₀ + C₁ * H) * a ^ 2 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le, inv_mul_le_iff₀ hH]
    exact h₁.2.trans_eq (by ring)
  have b₂ (k : Fin 3) : ‖((∫ x, assembleOp (assembleZeta i (F k)) H θ U x * conj (X j x)) -
      ∫ x, assembleOp (assembleZeta j (assembleZeta i (F k))) H θ U x * conj (U x)) -
        κ * ∫ x, assembleOp (assemblePos (F k) i) H θ U x * conj (X j x)‖ ≤ (A k + A' k) * (H * a ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ A k * H * a ^ 2 + H * (A' k * a * a) := add_le_add (hAp k hU θ)
          (mul_le_mul (norm_quarter_le hH) (h₂ k).2 (norm_nonneg _) hH.le)
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ (C₀ * x₀ + C₁ * H) * a ^ 2 + 1 * ∑ k, (A k + A' k) * (H * a ^ 2) := by
        refine add_le_add b₁ ?_
        rw [norm_mul]
        exact mul_le_mul norm_inv_two_pi_I_le ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ b₂ k))
          (norm_nonneg _) zero_le_one
    _ = _ := by rw [← Finset.sum_mul]; ring

end NLW
