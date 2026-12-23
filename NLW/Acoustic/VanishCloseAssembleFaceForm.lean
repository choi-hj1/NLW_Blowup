module

public import NLW.Acoustic.VanishCloseAssembleFaceMetricPair

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quadratic form of a test on a time slice

Lemmas 8.9 and 8.10. The quadratic form of a test on the displacement is linear in the test, and is
expanded for the symbol `H_{|ζ|²/2} G` of a metric. The second part is the algebra of the imaginary
part of the pairing with the divergence operator. Here `H_F G` is the bracket `{F, G}`.

* `assembleForm`: the quadratic form, with its linearity.
* `AssembleSlice.form_metricSymbol`: the form of the metric symbol.
* `assemble_metric_algebra`: the imaginary part of the pairing in terms of the commutators.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- The quadratic form of a test on the displacement. -/
@[expose] def assembleForm (G : PS × Space → ℝ) (H : ℝ) (θ : WeylPhaseAmbient) (U : Space → ℂ) : ℂ :=
  ∫ x, assembleOp G H θ U x * conj (U x)

namespace AssembleSlice

variable {G : PS × Space → ℝ} {H a : ℝ} {U : Space → ℂ}

theorem integrable_form (hU : AssembleSlice H a U) (hG : AssembleTest G)
    (θ : WeylPhaseAmbient) : Integrable fun x ↦ assembleOp G H θ U x * conj (U x) := by
  obtain ⟨_, _, h⟩ := exists_assembleOp_le hG
  exact (hU.pair_le (h hU.pos θ hU.measurable hU.norm_le hU.bound) hU.measurable hU.norm_le).1

theorem form_sum (hU : AssembleSlice H a U) {ι : Type*} (s : Finset ι)
    {F : ι → PS × Space → ℝ} (hF : ∀ i, AssembleTest (F i)) (θ : WeylPhaseAmbient) :
    assembleForm (fun x ↦ ∑ i ∈ s, F i x) H θ U = ∑ i ∈ s, assembleForm (F i) H θ U := by
  obtain ⟨B, hB, -⟩ := hU.exists_bound
  unfold assembleForm
  rw [← integral_finsetSum _ fun i _ ↦ hU.integrable_form (hF i) θ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h := assembleOp_sum (H := H) (θ := θ) s (fun _ ↦ (1 : ℝ)) hF hU.measurable hB x
  simp only [one_mul, Complex.ofReal_one] at h
  dsimp only
  rw [h, Finset.sum_mul]

theorem form_add (hU : AssembleSlice H a U) {F : PS × Space → ℝ} (hG : AssembleTest G)
    (hF : AssembleTest F) (θ : WeylPhaseAmbient) :
    assembleForm (fun x ↦ G x + F x) H θ U = assembleForm G H θ U + assembleForm F H θ U := by
  obtain ⟨B, hB, -⟩ := hU.exists_bound
  unfold assembleForm
  rw [← integral_add (hU.integrable_form hG θ) (hU.integrable_form hF θ)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [assembleOp_add hG hF hU.measurable hB, add_mul]

theorem form_const_mul (hU : AssembleSlice H a U) (hG : AssembleTest G) (c : ℝ)
    (θ : WeylPhaseAmbient) : assembleForm (fun x ↦ c * G x) H θ U = c * assembleForm G H θ U := by
  obtain ⟨B, hB, -⟩ := hU.exists_bound
  unfold assembleForm
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [assembleOp_const_mul hG c hU.measurable hB, mul_assoc]

/-- The quadratic form of the metric symbol. -/
theorem form_metricSymbol (hU : AssembleSlice H a U) (hG : AssembleTest G)
    {g : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ} (hg : ∀ i j, AssembleSmooth (g i j))
    (θ : WeylPhaseAmbient) : assembleForm (assembleMetricSymbol g G) H θ U =
      ∑ i, assembleForm (assembleZeta i (assemblePos G i)) H θ U +
        ∑ i, ∑ j, assembleForm (assembleZeta j (assembleProduct (assemblePos G i) (g i j))) H θ U -
      1 / 2 * ∑ i, ∑ j, ∑ k, assembleForm (assembleZeta j (assembleZeta i
        (assembleProduct (assembleCov G k) (assembleGrad (g i j) k)))) H θ U := by
  have h₁ (i : Fin 3) := (hG.pos i).zeta i
  have h₂ (i j : Fin 3) := ((hG.pos i).product (hg i j).smooth).zeta j
  have h₃ (i j k : Fin 3) := (((hG.cov k).product ((hg i j).grad k).smooth).zeta i).zeta j
  have t₂ := AssembleTest.sum Finset.univ fun i ↦ AssembleTest.sum Finset.univ (h₂ i)
  have t₃ := AssembleTest.sum Finset.univ fun i ↦ AssembleTest.sum Finset.univ fun j ↦
    AssembleTest.sum Finset.univ (h₃ i j)
  have s₂ : assembleForm (fun x ↦ ∑ i, ∑ j,
      assembleZeta j (assembleProduct (assemblePos G i) (g i j)) x) H θ U =
        ∑ i, ∑ j, assembleForm (assembleZeta j (assembleProduct (assemblePos G i) (g i j))) H θ U :=
    (hU.form_sum _ (fun i ↦ AssembleTest.sum Finset.univ (h₂ i)) θ).trans
      (Finset.sum_congr rfl fun i _ ↦ hU.form_sum _ (h₂ i) θ)
  have s₃ : assembleForm (fun x ↦ ∑ i, ∑ j, ∑ k, assembleZeta j (assembleZeta i
      (assembleProduct (assembleCov G k) (assembleGrad (g i j) k))) x) H θ U =
        ∑ i, ∑ j, ∑ k, assembleForm (assembleZeta j (assembleZeta i
          (assembleProduct (assembleCov G k) (assembleGrad (g i j) k)))) H θ U :=
    (hU.form_sum _ (fun i ↦ AssembleTest.sum Finset.univ fun j ↦ AssembleTest.sum Finset.univ (h₃ i j)) θ).trans
      (Finset.sum_congr rfl fun i _ ↦ (hU.form_sum _ (fun j ↦ AssembleTest.sum Finset.univ (h₃ i j)) θ).trans
        (Finset.sum_congr rfl fun j _ ↦ hU.form_sum _ (h₃ i j) θ))
  have e : assembleMetricSymbol g G = fun x ↦ (∑ i, assembleZeta i (assemblePos G i) x +
      ∑ i, ∑ j, assembleZeta j (assembleProduct (assemblePos G i) (g i j)) x) +
    -(1 / 2) * ∑ i, ∑ j, ∑ k, assembleZeta j (assembleZeta i
      (assembleProduct (assembleCov G k) (assembleGrad (g i j) k))) x := by
    funext x
    unfold assembleMetricSymbol
    ring
  rw [e, hU.form_add ((AssembleTest.sum Finset.univ h₁).add t₂) (t₃.const_mul _),
    hU.form_add (AssembleTest.sum Finset.univ h₁) t₂, hU.form_const_mul t₃, hU.form_sum _ h₁, s₂, s₃]
  push_cast
  ring

end AssembleSlice

private theorem inv_two_pi_I : (1 / (2 * Real.pi * Complex.I) : ℂ) =
    ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq, neg_neg]

/-- The algebra of the imaginary part of the pairing with the divergence operator: `R` are the diagonal terms, `T` the
pairings with the metric perturbation, `M` the commutators, `S` and `V` the terms with a position derivative, and
`N` is the form of the metric symbol. -/
theorem assemble_metric_algebra {h : ℝ} {Z R S N₁ : ℂ} {T M K V N₂ : Fin 3 → Fin 3 → ℂ} {N : ℂ}
    (hZ : Z = (2 * Real.pi) ^ 2 * ((h : ℂ)⁻¹ * R + (h : ℂ)⁻¹ * ∑ i, ∑ j, T i j +
      1 / (2 * Real.pi * Complex.I) * (S + ∑ i, ∑ j, V i j)))
    (hR : R.im = 0) (hM : ∀ i j, M i j = conj (T j i) - T i j)
    (hN : N = N₁ + ∑ i, ∑ j, N₂ i j - 1 / 2 * ∑ i, ∑ j, K i j) {e₁ e₂ e₃ : ℝ} (h₁ : ‖S - N₁‖ ≤ e₁)
    (h₂ : ∀ i j, ‖V i j - N₂ i j‖ ≤ e₂)
    (h₃ : ∀ i j, ‖(h : ℂ)⁻¹ * M i j - 1 / (2 * Real.pi * Complex.I) * K i j‖ ≤ e₃) :
    |Z.im + 2 * Real.pi * N.re| ≤ 2 * Real.pi * (e₁ + 9 * e₂) + 2 * Real.pi ^ 2 * (9 * e₃) := by
  have hπ := Real.pi_pos
  let E := ∑ i, ∑ j, ((h : ℂ)⁻¹ * M i j - 1 / (2 * Real.pi * Complex.I) * K i j)
  let D := (S - N₁) + ∑ i, ∑ j, (V i j - N₂ i j)
  let T₀ := ∑ i, ∑ j, T i j
  let K₀ := ∑ i, ∑ j, K i j
  let V₀ := ∑ i, ∑ j, V i j
  let N₀ := ∑ i, ∑ j, N₂ i j
  have hsum : ∑ i, ∑ j, M i j = conj T₀ - T₀ := by
    simp only [T₀, hM, Finset.sum_sub_distrib, map_sum]
    rw [Finset.sum_comm]
  have hE : (h : ℂ)⁻¹ * (conj T₀ - T₀) = E + 1 / (2 * Real.pi * Complex.I) * K₀ := by
    rw [← hsum]
    simp only [E, K₀, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hIim (r : ℝ) (z : ℂ) : (((r : ℝ) : ℂ) * Complex.I * z).im = r * z.re := by
    rw [mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im]
  have hT : h⁻¹ * T₀.im = 1 / (4 * Real.pi) * K₀.re - E.im / 2 := by
    have h₄ := congrArg Complex.im hE
    rw [inv_two_pi_I, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.add_im, hIim, Complex.sub_im,
      Complex.conj_im] at h₄
    have h₅ : 1 / (4 * Real.pi) = 1 / (2 * Real.pi) / 2 := by ring
    rw [h₅]
    linarith only [h₄]
  have hZi : Z.im = (2 * Real.pi) ^ 2 * (h⁻¹ * T₀.im - 1 / (2 * Real.pi) * (S + V₀).re) := by
    have hc : ((2 * Real.pi) ^ 2 : ℂ) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hZ, inv_two_pi_I, hc, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.add_im, Complex.add_im,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, hR, hIim]
    ring
  have hD : D = S + V₀ - (N₁ + N₀) := by
    simp only [D, V₀, N₀, Finset.sum_sub_distrib]
    ring
  have hNr : N.re = (N₁ + N₀).re - 1 / 2 * K₀.re := by
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hN, hc, Complex.sub_re, Complex.re_ofReal_mul]
  have key : Z.im + 2 * Real.pi * N.re = -(2 * Real.pi) * D.re - 2 * Real.pi ^ 2 * E.im := by
    rw [hZi, hT, hNr, hD, Complex.sub_re]
    field_simp
    ring
  have b₂ {f : Fin 3 → Fin 3 → ℂ} {e : ℝ} (hf : ∀ i j, ‖f i j‖ ≤ e) : ‖∑ i, ∑ j, f i j‖ ≤ 9 * e := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hf i j)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hDn : |D.re| ≤ e₁ + 9 * e₂ :=
    (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add h₁ (b₂ h₂)))
  have hEn : |E.im| ≤ 9 * e₃ := (Complex.abs_im_le_norm _).trans (b₂ h₃)
  rw [key]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left hDn (by positivity))
    (mul_le_mul_of_nonneg_left hEn (by positivity))

end NLW
