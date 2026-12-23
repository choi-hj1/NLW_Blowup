module

public import NLW.Scalar.WeylCompose
public import NLW.Scalar.WeylBound
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Scalar.FourierField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shift kernels on fixed time slices

Lemma B.5 and (B.19). On a fixed time slice every operator of the positive system is an integral
over a frequency shift `z`, whose kernel decays rapidly in `z`. The bounds needed for the rows are
all of the form that the kernel is at most `c ⟨z⟩⁻⁴` times the translated input.

* `FixedRowsLe`: a function on the frequency space is in `L²` with norm at most `c`.
* `fixedRows_kernel`: the bound for one integral over the shift.
* `FixedRowsAmp`: an amplitude with decay `⟨z⟩⁻⁸`, uniformly in the frequency.
* `FixedRowsAmp.op_le`: its action is bounded on `L²`.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket

/-- A function of the frequency is square integrable, with norm at most `c`. -/
@[expose] def FixedRowsLe (f : Space → ℂ) (c : ℝ) : Prop :=
  MemLp f 2 (volume : Measure Space) ∧ lpNorm f 2 (volume : Measure Space) ≤ c

namespace FixedRowsLe

variable {f g : Space → ℂ} {a b : ℝ}

theorem nonneg (hf : FixedRowsLe f a) : 0 ≤ a := lpNorm_nonneg.trans hf.2

theorem mono (hf : FixedRowsLe f a) (h : a ≤ b) : FixedRowsLe f b := ⟨hf.1, hf.2.trans h⟩

theorem congr (hf : FixedRowsLe f a) (h : f =ᵐ[volume] g) : FixedRowsLe g a :=
  ⟨hf.1.ae_eq h, by
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae h, toReal_eLpNorm]
    exact hf.2⟩

theorem add (hf : FixedRowsLe f a) (hg : FixedRowsLe g b) :
    FixedRowsLe (fun x ↦ f x + g x) (a + b) :=
  ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 (by norm_num)).trans (add_le_add hf.2 hg.2)⟩

theorem neg (hf : FixedRowsLe f a) : FixedRowsLe (fun x ↦ -f x) a :=
  ⟨hf.1.neg, (lpNorm_neg f 2 volume).trans_le hf.2⟩

theorem sub (hf : FixedRowsLe f a) (hg : FixedRowsLe g b) :
    FixedRowsLe (fun x ↦ f x - g x) (a + b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Domination by a multiple of a square integrable function. -/
theorem of_norm_le (hf : FixedRowsLe f a) (hg : AEStronglyMeasurable g volume) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, ‖g x‖ ≤ c * ‖f x‖) : FixedRowsLe g (c * a) := by
  have hm : MemLp (c • fun x ↦ ‖f x‖) 2 (volume : Measure Space) := hf.1.norm.const_smul c
  refine ⟨hf.1.of_le_mul hg (.of_forall h), (lpNorm_mono_real hm h).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc, lpNorm_norm hf.1.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left hf.2 hc

theorem const_mul (hf : FixedRowsLe f a) (c : ℂ) : FixedRowsLe (fun x ↦ c * f x) (‖c‖ * a) :=
  hf.of_norm_le (hf.1.aestronglyMeasurable.const_mul c) (norm_nonneg c)
    fun x ↦ (norm_mul c (f x)).le

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Space → ℂ} {A : ι → ℝ}
    (h : ∀ i ∈ s, FixedRowsLe (F i) (A i)) :
    FixedRowsLe (fun x ↦ ∑ i ∈ s, F i x) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MemLp.zero, (lpNorm_zero (E := ℂ) 2 (volume : Measure Space)).le⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end FixedRowsLe

/-- The mass of the shift weight `⟨z⟩⁻⁴`. -/
@[expose] def fixedRowsMass : ℝ := ∫ z : Space, (J z ^ (4 : ℕ))⁻¹

theorem integrable_fixedRows_weight : Integrable fun z : Space ↦ (J z ^ (4 : ℕ))⁻¹ :=
  integrable_japaneseBracket_neg_four.congr (.of_forall fun z ↦ by
    dsimp only
    rw [zpow_neg]
    rfl)

theorem fixedRowsMass_nonneg : 0 ≤ fixedRowsMass :=
  integral_nonneg fun z ↦ inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _)

/-- Lemma B.5: a kernel bounded by `c ⟨z⟩⁻⁴` times the translated input has an absolutely convergent
shift integral for almost every output, and the integral is bounded on `L²`. -/
theorem fixedRows_kernel {K : Space → Space → ℂ} {f : Space → ℂ} {c a : ℝ}
    (hK : Measurable (uncurry K)) (hf : FixedRowsLe f a) (hc : 0 ≤ c)
    (hdom : ∀ x z, ‖K x z‖ ≤ c * (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖) :
    (∀ᵐ x, Integrable (K x)) ∧ FixedRowsLe (fun x ↦ ∫ z, K x z) (fixedRowsMass * c * a) := by
  obtain ⟨h₁, h₂, h₃⟩ := memLp_integral_of_norm_le_shift (μ := (volume : Measure Space))
    hK.aestronglyMeasurable (integrable_fixedRows_weight.const_mul c)
    (.of_forall fun z ↦ mul_nonneg hc (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _)))
    hf.1 (.of_forall fun x ↦ .of_forall fun z ↦ hdom x z)
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  rw [integral_const_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_left hf.2 (mul_nonneg fixedRowsMass_nonneg hc)

/-- A shift amplitude with decay `⟨z⟩⁻⁸`, uniformly in the frequency. -/
structure FixedRowsAmp (C : ℝ) (q : Space → Space → ℂ) : Prop where
  measurable : Measurable (uncurry q)
  norm_le : ∀ z ξ, ‖q z ξ‖ ≤ C * (J z ^ (8 : ℕ))⁻¹

/-- Four powers of the shift are absorbed by the decay of an amplitude. -/
theorem fixedRows_weight_le {z : Space} {k : ℕ} (hk : k ≤ 4) :
    J z ^ k * (J z ^ (8 : ℕ))⁻¹ ≤ (J z ^ (4 : ℕ))⁻¹ := by
  have hz := japaneseBracket_pos z
  have h₁ : J z ^ k ≤ J z ^ 4 := pow_le_pow_right₀ (one_le_japaneseBracket z) hk
  rw [show J z ^ (8 : ℕ) = J z ^ 4 * J z ^ 4 by ring, mul_inv, ← mul_assoc]
  refine mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg hz.le _)) ?_
  rw [← div_eq_mul_inv]
  exact (div_le_one (pow_pos hz 4)).mpr h₁

namespace FixedRowsAmp

variable {q : Space → Space → ℂ} {C : ℝ}

theorem nonneg (hq : FixedRowsAmp C q) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hq.norm_le 0 0))
    (inv_pos.mpr (pow_pos (japaneseBracket_pos _) _))

theorem mono (hq : FixedRowsAmp C q) {D : ℝ} (h : C ≤ D) : FixedRowsAmp D q :=
  ⟨hq.measurable, fun z ξ ↦ (hq.norm_le z ξ).trans (mul_le_mul_of_nonneg_right h
    (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _)))⟩

/-- The shift kernel of the action of an amplitude is measurable. -/
theorem measurable_kernel (hq : FixedRowsAmp C q) {f : Space → ℂ} (hf : Measurable f) :
    Measurable (uncurry fun x z : Space ↦ q z (x - (1 / 2 : ℝ) • z) * f (x - z)) := by
  have h : Measurable fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2) := by fun_prop
  exact (hq.measurable.comp h).mul (hf.comp (measurable_fst.sub measurable_snd))

/-- The shift integral is absolutely convergent almost everywhere, and the action is bounded. -/
theorem op_le (hq : FixedRowsAmp C q) {f : Space → ℂ} {a : ℝ} (hfm : Measurable f)
    (hf : FixedRowsLe f a) :
    (∀ᵐ x, Integrable fun z ↦ q z (x - (1 / 2 : ℝ) • z) * f (x - z)) ∧
      FixedRowsLe (weylFourierOp volume q f) (fixedRowsMass * C * a) := by
  refine fixedRows_kernel (hq.measurable_kernel hfm) hf hq.nonneg fun x z ↦ ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((hq.norm_le _ _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hq.nonneg
  simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)

end FixedRowsAmp

end NLW
