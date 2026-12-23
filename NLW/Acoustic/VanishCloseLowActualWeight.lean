module

public import NLW.Scalar.LowSignedQuantizedRows

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted square norms of low fields

Lemma 8.7. The errors of the low rows are measured in the norms `‖⟨ξ⟩ ^ r u‖` of `L²(dt dξ)`. A Weyl
operator of order `j` maps the weight `r + j` to the weight `r`, uniformly in the time.

* `VanishCloseLowActualLe`: a measurable field with a weighted square norm at most `C`.
* `VanishCloseLowActualLe.op`: the action of a Weyl operator.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket

/-- A measurable field whose square norm with the weight `⟨ξ⟩ ^ r` is at most `C`. -/
structure VanishCloseLowActualLe (r : ℝ) (u : FT → ℂ) (C : ℝ) : Prop where
  measurable : Measurable u
  memLp : MemLp (spatialFourierWeight r u) 2 MFT
  le : lpNorm (spatialFourierWeight r u) 2 MFT ≤ C

namespace VanishCloseLowActualLe

variable {r r' C C' D : ℝ} {u v : FT → ℂ}

private theorem measurable_weight (r : ℝ) (hu : Measurable u) :
    Measurable (spatialFourierWeight r u) :=
  ((continuous_japaneseBracket_rpow r).measurable.comp measurable_snd).smul hu

theorem nonneg (h : VanishCloseLowActualLe r u C) : 0 ≤ C := lpNorm_nonneg.trans h.le

theorem mono (h : VanishCloseLowActualLe r u C) (hC : C ≤ C') : VanishCloseLowActualLe r u C' :=
  ⟨h.measurable, h.memLp, h.le.trans hC⟩

/-- A field dominated by another one in weighted size. -/
theorem of_norm_le (h : VanishCloseLowActualLe r u C) (hv : Measurable v) (hD : 0 ≤ D)
    (hle : ∀ x : FT, J x.2 ^ r' * ‖v x‖ ≤ D * (J x.2 ^ r * ‖u x‖)) :
    VanishCloseLowActualLe r' v (D * C) := by
  have hb (x : FT) : ‖spatialFourierWeight r' v x‖ ≤ D * ‖spatialFourierWeight r u x‖ := by
    have hJ := japaneseBracket_pos x.2
    simpa only [spatialFourierWeight, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hJ.le _)]
      using hle x
  have hm := MemLp.of_le_mul h.memLp (measurable_weight r' hv).aestronglyMeasurable (.of_forall hb)
  refine ⟨hv, hm, ?_⟩
  have hn := h.memLp.norm.const_smul D
  have h₁ : lpNorm (spatialFourierWeight r' v) 2 MFT ≤
      lpNorm (D • fun x ↦ ‖spatialFourierWeight r u x‖) 2 MFT :=
    lpNorm_mono_real hn hb
  rw [lpNorm_const_smul, lpNorm_norm h.memLp.aestronglyMeasurable, coe_nnNorm,
    Real.norm_of_nonneg hD] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left h.le hD)

/-- A smaller weight. -/
theorem of_le (h : VanishCloseLowActualLe r u C) (hr : r' ≤ r) : VanishCloseLowActualLe r' u C := by
  have := h.of_norm_le (r' := r') (v := u) (D := 1) h.measurable zero_le_one
    (fun x ↦ by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket _) hr) (norm_nonneg _))
  rwa [one_mul] at this

theorem congr (h : VanishCloseLowActualLe r u C) (hv : Measurable v) (he : u =ᵐ[MFT] v) :
    VanishCloseLowActualLe r v C := by
  have hw : spatialFourierWeight r u =ᵐ[MFT] spatialFourierWeight r v :=
    he.mono fun x hx ↦ congrArg (J x.2 ^ r • ·) hx
  exact ⟨hv, h.memLp.ae_eq hw, (show lpNorm (spatialFourierWeight r v) 2 MFT =
    lpNorm (spatialFourierWeight r u) 2 MFT by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae hw]).trans_le h.le⟩

theorem add (h : VanishCloseLowActualLe r u C) (h' : VanishCloseLowActualLe r v C') :
    VanishCloseLowActualLe r (fun x ↦ u x + v x) (C + C') := by
  have he : spatialFourierWeight r (fun x ↦ u x + v x) =
      spatialFourierWeight r u + spatialFourierWeight r v :=
    funext fun x ↦ smul_add _ _ _
  refine ⟨h.measurable.add h'.measurable, he ▸ h.memLp.add h'.memLp, ?_⟩
  rw [he]
  exact (lpNorm_add_le h.memLp (by norm_num)).trans (add_le_add h.le h'.le)

/-- A bounded factor. -/
theorem mul (h : VanishCloseLowActualLe r u C) {c : FT → ℂ} (hc : Measurable c) (hD : 0 ≤ D)
    (hcu : ∀ x, u x ≠ 0 → ‖c x‖ ≤ D) : VanishCloseLowActualLe r (fun x ↦ c x * u x) (D * C) := by
  refine h.of_norm_le (hc.mul h.measurable) hD (fun x ↦ ?_)
  have hJ := Real.rpow_nonneg (japaneseBracket_pos x.2).le r
  rw [norm_mul, mul_left_comm]
  by_cases hx : u x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_right (hcu x hx) (mul_nonneg hJ (norm_nonneg _))

theorem neg (h : VanishCloseLowActualLe r u C) : VanishCloseLowActualLe r (fun x ↦ -u x) C := by
  have := h.of_norm_le (r' := r) h.measurable.neg zero_le_one (fun x ↦ by
    rw [one_mul, Pi.neg_apply, norm_neg])
  rwa [one_mul] at this

theorem sub (h : VanishCloseLowActualLe r u C) (h' : VanishCloseLowActualLe r v C') :
    VanishCloseLowActualLe r (fun x ↦ u x - v x) (C + C') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- The weights around the midpoint of a shift. -/
private theorem midpoint_weight_le (r r' : ℝ) (z ξ : Space) :
    J (ξ + (1 / 2 : ℝ) • z) ^ r * J (ξ - (1 / 2 : ℝ) • z) ^ (-r') ≤
      (2 * J z) ^ (|r| + |r'|) * J ξ ^ (r - r') := by
  have hz : 0 < 2 * J z := mul_pos two_pos (japaneseBracket_pos z)
  have hξ := japaneseBracket_pos ξ
  have h₁ := japaneseBracket_add_smul_rpow_le ξ z (show |(1 / 2 : ℝ)| ≤ 1 by norm_num) r
  have h₂ := japaneseBracket_add_smul_rpow_le ξ z (show |(-(1 / 2) : ℝ)| ≤ 1 by norm_num) (-r')
  rw [neg_smul, ← sub_eq_add_neg, abs_neg] at h₂
  refine (mul_le_mul h₁ h₂ (Real.rpow_nonneg (japaneseBracket_pos _).le _) (by positivity)).trans_eq
    ?_
  rw [Real.rpow_add hz, sub_eq_add_neg, Real.rpow_add hξ]
  ring

/-- A Weyl operator of order `r' - r` maps the weight `r'` to the weight `r`. The amplitude may
depend on the time and on a parameter of the shift. -/
theorem op {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ] {s : Z → Space}
    {q : ℝ → Z → Space → ℂ} {A : Z → ℝ} (hs : Measurable s)
    (hq : Measurable fun p : ℝ × Z × Space ↦ q p.1 p.2.1 p.2.2) (hA : Measurable A)
    (hA₀ : ∀ z, 0 ≤ A z) (hAi : Integrable (fun z ↦ A z * (2 * J (s z)) ^ (|r| + |r'|)) μ)
    (hb : ∀ t z ξ, ‖q t z ξ‖ ≤ A z * J ξ ^ (r' - r)) (hu : VanishCloseLowActualLe r' u C) :
    VanishCloseLowActualLe r
      (fun x ↦ lowMeasuredWeylOp μ s (q x.1) (fun ξ ↦ u (x.1, ξ)) x.2)
      ((∫ z, A z * (2 * J (s z)) ^ (|r| + |r'|) ∂μ) * C) := by
  let w (ξ z : Space) : ℝ := J (ξ + (1 / 2 : ℝ) • z) ^ r * J (ξ - (1 / 2 : ℝ) • z) ^ (-r')
  let b (t : ℝ) (z : Z) (ξ : Space) : ℂ := w ξ (s z) • q t z ξ
  have hJ (a : ℝ) : Measurable fun x : Space ↦ J x ^ a := (continuous_japaneseBracket_rpow a).measurable
  have hbm : Measurable fun p : ℝ × Z × Space ↦ b p.1 p.2.1 p.2.2 := by
    refine Measurable.smul (((hJ r).comp ?_).mul ((hJ (-r')).comp ?_)) hq <;> fun_prop
  have hJs : Measurable fun z ↦ (2 * J (s z)) ^ (|r| + |r'|) := by
    have h₁ : Measurable fun z ↦ 2 * J (s z) :=
      ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp hs).const_mul 2
    exact h₁.pow_const _
  have hA' (z : Z) : 0 ≤ A z * (2 * J (s z)) ^ (|r| + |r'|) :=
    mul_nonneg (hA₀ z) (Real.rpow_nonneg (mul_pos two_pos (japaneseBracket_pos _)).le _)
  have hbb (t : ℝ) (z : Z) (ξ : Space) : ‖b t z ξ‖ ≤ A z * (2 * J (s z)) ^ (|r| + |r'|) := by
    have hw₀ : 0 ≤ w ξ (s z) := mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      (Real.rpow_nonneg (japaneseBracket_pos _).le _)
    have hξ := japaneseBracket_pos ξ
    rw [norm_smul, Real.norm_of_nonneg hw₀]
    refine (mul_le_mul (midpoint_weight_le r r' (s z) ξ) (hb t z ξ) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (mul_pos two_pos (japaneseBracket_pos _)).le _)
        (Real.rpow_nonneg hξ.le _))).trans_eq ?_
    have h₁ : J ξ ^ (r - r') * J ξ ^ (r' - r) = 1 := by
      rw [← Real.rpow_add hξ, sub_add_sub_cancel', sub_self, Real.rpow_zero]
    linear_combination (A z * (2 * J (s z)) ^ (|r| + |r'|)) * h₁
  obtain ⟨hm, hn⟩ := memLp_lowMeasuredWeylOp (μ := μ) (τ := (volume : Measure ℝ)) hs hbm
    (measurable_weight r' hu.measurable) hu.memLp (hA.mul hJs) hAi hA' (.of_forall hbb)
  have he : (fun x : FT ↦ lowMeasuredWeylOp μ s (b x.1)
      (fun ξ ↦ spatialFourierWeight r' u (x.1, ξ)) x.2) = spatialFourierWeight r
        fun x ↦ lowMeasuredWeylOp μ s (q x.1) (fun ξ ↦ u (x.1, ξ)) x.2 := by
    funext x
    unfold spatialFourierWeight lowMeasuredWeylOp
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have h₁ : x.2 - (1 / 2 : ℝ) • s z + (1 / 2 : ℝ) • s z = x.2 := by abel
    have h₂ : x.2 - (1 / 2 : ℝ) • s z - (1 / 2 : ℝ) • s z = x.2 - s z := by module
    have h₃ : J (x.2 - s z) ^ (-r') * J (x.2 - s z) ^ r' = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos _), neg_add_cancel, Real.rpow_zero]
    simp only [b, w, h₁, h₂]
    rw [smul_mul_smul_comm, mul_assoc, h₃, mul_one]
  rw [he] at hm hn
  exact ⟨measurable_lowMeasuredWeylOp hs hq hu.measurable, hm, hn.trans
    (mul_le_mul_of_nonneg_left hu.le (integral_nonneg hA'))⟩

end VanishCloseLowActualLe

end NLW
