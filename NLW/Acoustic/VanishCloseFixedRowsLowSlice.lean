module

public import NLW.Acoustic.VanishCloseFixedRowsPairing
public import NLW.Acoustic.VanishCloseRowsSlices

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The drift at low frequencies

Lemma 8.8. At frequencies with `H Λ ≤ 2` the drift, multiplied by the scale, is bounded on `L²`. A
cutoff in `H Λ` commutes with the drift up to an error of size `H` in the bracket norm.

* `fixedRows_lpNorm_le_of_slices`: a space-time norm from norms on time slices.
* `FixedRowsDrift.low_op_le`: the drift behind a low-frequency multiplier.
* `FixedRowsDrift.profile_op_le`: a cutoff applied to the drift of a field.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- The norm of a slice in `L²`. -/
theorem norm_rowsSlice_eq (f : ST → ℂ) (t : ℝ) :
    ‖rowsSlice f t‖ = lpNorm (fun x ↦ f (t, x)) 2 volume := by
  by_cases h : MemLp (fun x ↦ f (t, x)) 2 volume
  · rw [Lp.norm_def, eLpNorm_congr_ae (rowsSlice_ae h), toReal_eLpNorm]
  · rw [lpNorm_of_not_memLp h, rowsSlice, dite_eq_right h, norm_zero]

/-- A bound on all time slices, linear in the norms of the slices of other fields, gives the bound
in space and time. -/
theorem fixedRows_lpNorm_le_of_slices {ι : Type*} (s : Finset ι) {F : ST → ℂ} {G : ι → ST → ℂ}
    (hF : Measurable F) (hF₂ : MemLp F 2 MST) (hG : ∀ i ∈ s, Measurable (G i) ∧ MemLp (G i) 2 MST)
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (h : ∀ t, lpNorm (fun x ↦ F (t, x)) 2 volume ≤
      ∑ i ∈ s, c i * lpNorm (fun x ↦ G i (t, x)) 2 volume) :
    lpNorm F 2 MST ≤ ∑ i ∈ s, c i * lpNorm (G i) 2 MST := by
  have hm (i : ι) (hi : i ∈ s) : MemLp (c i • fun t ↦ ‖rowsSlice (G i) t‖) 2 volume :=
    ((memLp_rowsSlice (hG i hi).1 (hG i hi).2).1.norm).const_smul (c i)
  rw [← (memLp_rowsSlice hF hF₂).2]
  refine (lpNorm_mono_real (memLp_finsetSum' s hm) fun t ↦ ?_).trans
    ((lpNorm_sum_le hm (by norm_num)).trans (Finset.sum_le_sum fun i hi ↦ ?_))
  · rw [norm_rowsSlice_eq, Finset.sum_apply]
    refine (h t).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Pi.smul_apply, norm_rowsSlice_eq, smul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := memLp_rowsSlice (hG i hi).1 (hG i hi).2
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (hc i hi),
      lpNorm_norm h₁.aestronglyMeasurable, h₂]

namespace FixedRowsDrift

variable {D : ℝ} {k : Space → Space → ℂ}

/-- At low frequencies the drift is bounded on `L²`. -/
theorem low_op_le (hk : FixedRowsDrift D k) {m : Space → ℝ} (hm : Measurable m) {M : ℝ}
    (hM : ∀ x, |m x| * J x ≤ M) {f : Space → ℂ} (hf : Measurable f) {a : ℝ} (ha : FixedRowsLe f a) :
    FixedRowsLe (fun x ↦ (m x : ℂ) * weylFourierOp volume k f x)
      (fixedRowsMass * (2 * D * M) * a) := by
  have hM₀ : 0 ≤ M := (mul_nonneg (abs_nonneg _) (japaneseBracket_pos _).le).trans (hM 0)
  have hD := hk.nonneg
  have hK : Measurable (uncurry fun x z : Space ↦
      (m x : ℂ) * (k z (x - (1 / 2 : ℝ) • z) * f (x - z))) :=
    ((Complex.measurable_ofReal.comp hm).comp measurable_fst).mul (hk.measurable_kernel hf)
  refine (fixedRows_kernel hK ha (by positivity) fun x z ↦ ?_).2.congr (.of_forall fun x ↦ ?_)
  · have h₁ := fixedRows_bracket_mid_le (x - z) (-z)
    have e₁ : x - z - (1 / 2 : ℝ) • -z = x - (1 / 2 : ℝ) • z := by module
    have e₂ : x - z - -z = x := by abel
    have e₃ : J (-z) = J z := by rw [japaneseBracket, japaneseBracket, norm_neg]
    rw [e₁, e₂, e₃] at h₁
    have hz := japaneseBracket_pos z
    have hw := fixedRows_weight_le (z := z) (k := 1) (by norm_num)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      _ ≤ |m x| * (D * (2 * J z * J x) * (J z ^ (8 : ℕ))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ((hk.norm_le _ _).trans ?_) (abs_nonneg _)
        gcongr
      _ = 2 * D * (|m x| * J x) * (J z ^ 1 * (J z ^ (8 : ℕ))⁻¹) := by ring
      _ ≤ 2 * D * M * (J z ^ (4 : ℕ))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hM x) (by positivity)) hw (by positivity) (by positivity)
  · exact integral_const_mul _ _

/-- A Lipschitz cutoff in `H Λ` applied to the drift of a field with finite bracket norm. -/
theorem profile_op_le (hk : FixedRowsDrift D k) {ψ : ℝ → ℝ} (hψ : Measurable ψ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlip : ∀ s t, |ψ s - ψ t| ≤ ℓ * |s - t|) (hψ₁ : ∀ s, |ψ s| ≤ 1) {H : ℝ} (hH : 0 ≤ H)
    {f : Space → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, J x * ‖f x‖ ≤ B) {a b : ℝ}
    (ha : FixedRowsLe (fun x ↦ (Λ x : ℂ) * f x) a)
    (hb : FixedRowsLe (fun x ↦ (J x : ℂ) * ((ψ (H * Λ x) : ℂ) * f x)) b) :
    FixedRowsLe (fun x ↦ (ψ (H * Λ x) : ℂ) * weylFourierOp volume k f x)
      (fixedRowsMass * (4 * Real.pi * D * ℓ * H) * a + fixedRowsMass * (2 * D) * b) := by
  have hD := hk.nonneg
  have hm : Measurable fun x ↦ ψ (H * Λ x) :=
    hψ.comp (measurable_const.mul measurable_fixedRows_bracket)
  have hB' (x : Space) : J x * ‖(ψ (H * Λ x) : ℂ) * f x‖ ≤ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hψ₁ _))
      (japaneseBracket_pos _).le).trans (hB x)
  have h₁ := hk.commutator_le hm hf hB hB' ha (c := 4 * Real.pi * D * ℓ * H) (by positivity)
    fun x z ↦ ?_
  · have h₂ := hk.op_le ((Complex.measurable_ofReal.comp hm).mul hf) hb
    refine (h₁.add h₂).congr (.of_forall fun x ↦ ?_)
    exact sub_add_cancel _ _
  · have hz := japaneseBracket_pos z
    have h₁ := abs_fixedRows_bracket_sub_le x (x - z)
    rw [sub_sub_cancel] at h₁
    have h₂ := norm_le_japaneseBracket z
    have h₃ := hk.norm_kernel_le (f := f) x z
    have h₄ := japaneseBracket_le_scalarBracketFrequency (x - z)
    have h₅ := fixedRows_weight_le (z := z) (k := 2) (by norm_num)
    have h₆ : |ψ (H * Λ x) - ψ (H * Λ (x - z))| ≤ ℓ * (H * (2 * Real.pi * J z)) := by
      refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hℓ)
      rw [← mul_sub, abs_mul, abs_of_nonneg hH]
      exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) hH
    rw [norm_mul] at h₃
    have h₇ : ‖(Λ (x - z) : ℂ) * f (x - z)‖ = Λ (x - z) * ‖f (x - z)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fixedRows_bracket_pos _).le]
    rw [h₇]
    calc
      _ = ‖k z (x - (1 / 2 : ℝ) • z)‖ * ‖f (x - z)‖ * |ψ (H * Λ x) - ψ (H * Λ (x - z))| := by ring
      _ ≤ 2 * D * (J z * (J z ^ (8 : ℕ))⁻¹) * (J (x - z) * ‖f (x - z)‖) *
          (ℓ * (H * (2 * Real.pi * J z))) := mul_le_mul h₃ h₆ (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg (japaneseBracket_pos _).le (norm_nonneg _)))
      _ = 4 * Real.pi * D * ℓ * H * (J z ^ 2 * (J z ^ (8 : ℕ))⁻¹) * (J (x - z) * ‖f (x - z)‖) := by
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h₅ (by positivity))
        (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))
        (mul_nonneg (japaneseBracket_pos _).le (norm_nonneg _)) (by positivity)

end FixedRowsDrift

end NLW
