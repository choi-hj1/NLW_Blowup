module

public import NLW.Scalar.FreeFrequency
public import NLW.Scalar.WeylPairOrder

import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.WeylBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commutators of spatial cutoffs with Weyl operators in weighted norms

(8.17): the low fields are nested Weyl operators applied to the profiles of a compactly supported
test. A spatial cutoff acts on Fourier profiles by convolution. Its commutator with a Weyl operator
gains one frequency derivative of the symbol. The estimate is stated with the weight of the input,
so that symbols of order zero gain a full power of the frequency.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

local notation "J" => japaneseBracket

private theorem lowPre_two_bracket_rpow_le (z : Space) {r : ℝ} (hr : |r| ≤ 1) :
    (2 * J z) ^ |r| ≤ 2 * J z := by
  have h : 1 ≤ 2 * J z := by linarith [one_le_japaneseBracket z]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h hr

private theorem lowPre_bracket_half (x z : Space) {r : ℝ} (hr : |r| ≤ 1) :
    J (x + (1 / 2 : ℝ) • z) ^ r ≤ (2 * J z) * J x ^ r :=
  (japaneseBracket_half_shift_rpow_le x z r).trans (mul_le_mul_of_nonneg_right
    (lowPre_two_bracket_rpow_le z hr) (Real.rpow_nonneg (japaneseBracket_pos x).le r))

private theorem lowPre_bracket_add (x z : Space) {r : ℝ} (hr : |r| ≤ 1) :
    J (x + z) ^ r ≤ (2 * J z) * J x ^ r :=
  (japaneseBracket_add_rpow_le x z r).trans (mul_le_mul_of_nonneg_right
    (lowPre_two_bracket_rpow_le z hr) (Real.rpow_nonneg (japaneseBracket_pos x).le r))

private theorem lowPre_norm_weight (r : ℝ) (v : Space → ℂ) (x : Space) :
    ‖J x ^ r • v x‖ = J x ^ r * ‖v x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le r)]

/-- The commutator of a spatial cutoff and a Weyl operator at a fixed time. -/
theorem memLp_lowPre_cutoff_commutator {ν : Measure Space} [SFinite ν]
    {a : Space → Space → ℂ} {b v : Space → ℂ} {A D j r : ℝ}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable b) (hv : Measurable v)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hj : |j| ≤ 1) (hr : |r| ≤ 1)
    (haA : ∀ z x, ‖a z x‖ ≤ A * J z * J x ^ j)
    (haD : ∀ z x s, ‖a z (x - s) - a z x‖ ≤ D * J z * J s ^ 2 * J (x - s) ^ r)
    (hν : Integrable (fun z ↦ J z ^ 2) ν) (hb₂ : Integrable (fun s ↦ ‖b s‖ * J s ^ 2))
    (hvj : MemLp (fun x ↦ J x ^ j • v x) 2 volume) (hvr : MemLp (fun x ↦ J x ^ r • v x) 2 volume) :
    let E := weylShiftIntegral volume (fun s _ ↦ b s) (weylShiftIntegral ν a v) -
      weylShiftIntegral ν a (weylShiftIntegral volume (fun s _ ↦ b s) v)
    MemLp E 2 volume ∧ lpNorm E 2 volume ≤
      (2 * D * (∫ z, J z ^ 2 ∂ν) * ∫ s, ‖b s‖ * J s ^ 2) *
        lpNorm (fun x ↦ J x ^ r • v x) 2 volume := by
  intro E
  let S (p : Space × Space) := p.1 + p.2
  let K₁ (x : Space) (p : Space × Space) : ℂ :=
    b p.2 * (a p.1 (x - p.2 - (1 / 2 : ℝ) • p.1) * v (x - p.2 - p.1))
  let K₂ (x : Space) (p : Space × Space) : ℂ :=
    a p.1 (x - (1 / 2 : ℝ) • p.1) * (b p.2 * v (x - p.1 - p.2))
  have hS : Measurable S := measurable_fst.add measurable_snd
  have hJ : Measurable (fun x : Space ↦ J x) := lipschitzWith_japaneseBracket.continuous.measurable
  have hK₁ : Measurable (Function.uncurry K₁) := by
    have h₁ : Measurable fun q : Space × Space × Space ↦
        (q.2.1, q.1 - q.2.2 - (1 / 2 : ℝ) • q.2.1) := by fun_prop
    have h₂ : Measurable fun q : Space × Space × Space ↦ q.1 - q.2.2 - q.2.1 := by fun_prop
    exact (hb.comp measurable_snd.snd).mul ((ha.comp h₁).mul (hv.comp h₂))
  have hK₂ : Measurable (Function.uncurry K₂) := by
    have h₁ : Measurable fun q : Space × Space × Space ↦
        (q.2.1, q.1 - (1 / 2 : ℝ) • q.2.1) := by fun_prop
    have h₂ : Measurable fun q : Space × Space × Space ↦ q.1 - q.2.1 - q.2.2 := by fun_prop
    exact (ha.comp h₁).mul ((hb.comp measurable_snd.snd).mul (hv.comp h₂))
  have hw (e : ℝ) : Measurable fun x : Space ↦ J x ^ e • v x :=
    (continuous_japaneseBracket_rpow e).measurable.smul hv
  have hprod : Integrable (fun p : Space × Space ↦ J p.1 ^ 2 * (‖b p.2‖ * J p.2 ^ 2))
      (ν.prod volume) := hν.mul_prod hb₂
  have hprodm : Measurable fun p : Space × Space ↦ J p.1 ^ 2 * (‖b p.2‖ * J p.2 ^ 2) :=
    ((hJ.comp measurable_fst).pow_const 2).mul
      ((hb.comp measurable_snd).norm.mul ((hJ.comp measurable_snd).pow_const 2))
  have hpos (z : Space) : 0 < J z := japaneseBracket_pos z
  -- the two points where the symbol is evaluated
  have hmid (x : Space) (p : Space × Space) :
      x - p.2 - (1 / 2 : ℝ) • p.1 = x - S p + (1 / 2 : ℝ) • p.1 := by
    simp only [S]
    module
  have hmid' (x : Space) (p : Space × Space) :
      x - (1 / 2 : ℝ) • p.1 = x - S p + (1 / 2 : ℝ) • p.1 + p.2 := by
    simp only [S]
    module
  have hsub (x : Space) (p : Space × Space) : x - p.2 - p.1 = x - S p := by
    simp only [S]
    abel
  have hsub' (x : Space) (p : Space × Space) : x - p.1 - p.2 = x - S p := by
    simp only [S]
    abel
  have hB₁ (x : Space) (p : Space × Space) :
      ‖K₁ x p‖ ≤ 4 * A * (J p.1 ^ 2 * (‖b p.2‖ * J p.2 ^ 2)) * ‖J (x - S p) ^ j • v (x - S p)‖ := by
    have h₁ := (haA p.1 (x - S p + (1 / 2 : ℝ) • p.1)).trans (mul_le_mul_of_nonneg_left
      (lowPre_bracket_half (x - S p) p.1 hj) (mul_nonneg hA (hpos p.1).le))
    have h₂ : 1 ≤ J p.2 ^ 2 := one_le_pow₀ (one_le_japaneseBracket p.2)
    have hq : 0 ≤ J (x - S p) ^ j := Real.rpow_nonneg (hpos _).le j
    simp only [K₁, hsub, hmid, norm_mul, lowPre_norm_weight]
    calc
      _ ≤ ‖b p.2‖ * ((A * J p.1 * (2 * J p.1 * J (x - S p) ^ j)) * ‖v (x - S p)‖) := by gcongr
      _ = 2 * A * (J p.1 ^ 2 * (‖b p.2‖ * 1)) * (J (x - S p) ^ j * ‖v (x - S p)‖) := by ring
      _ ≤ _ := by
        have := (hpos p.1).le
        gcongr
        norm_num
  have hB₂ (x : Space) (p : Space × Space) :
      ‖K₂ x p‖ ≤ 4 * A * (J p.1 ^ 2 * (‖b p.2‖ * J p.2 ^ 2)) * ‖J (x - S p) ^ j • v (x - S p)‖ := by
    have h₀ := (lowPre_bracket_add (x - S p + (1 / 2 : ℝ) • p.1) p.2 hj).trans
      (mul_le_mul_of_nonneg_left (lowPre_bracket_half (x - S p) p.1 hj)
        (mul_nonneg zero_le_two (hpos p.2).le))
    have h₁ := (haA p.1 (x - S p + (1 / 2 : ℝ) • p.1 + p.2)).trans (mul_le_mul_of_nonneg_left
      h₀ (mul_nonneg hA (hpos p.1).le))
    have h₂ : J p.2 ≤ J p.2 ^ 2 := le_self_pow₀ (one_le_japaneseBracket p.2) two_ne_zero
    have hq : 0 ≤ J (x - S p) ^ j := Real.rpow_nonneg (hpos _).le j
    simp only [K₂, hsub', hmid', norm_mul, lowPre_norm_weight]
    calc
      _ ≤ (A * J p.1 * (2 * J p.2 * (2 * J p.1 * J (x - S p) ^ j))) *
          (‖b p.2‖ * ‖v (x - S p)‖) := by gcongr
      _ = 4 * A * (J p.1 ^ 2 * (‖b p.2‖ * J p.2)) * (J (x - S p) ^ j * ‖v (x - S p)‖) := by ring
      _ ≤ _ := by
        have := (hpos p.1).le
        gcongr
  have hB (x : Space) (p : Space × Space) :
      ‖K₁ x p - K₂ x p‖ ≤ 2 * D * (J p.1 ^ 2 * (‖b p.2‖ * J p.2 ^ 2)) *
        ‖J (x - S p) ^ r • v (x - S p)‖ := by
    have h₀ := haD p.1 (x - (1 / 2 : ℝ) • p.1) p.2
    have he : x - (1 / 2 : ℝ) • p.1 - p.2 = x - S p + (1 / 2 : ℝ) • p.1 := by
      rw [hmid', add_sub_cancel_right]
    rw [he] at h₀
    have h₁ := h₀.trans (mul_le_mul_of_nonneg_left (lowPre_bracket_half (x - S p) p.1 hr)
      (mul_nonneg (mul_nonneg hD (hpos p.1).le) (sq_nonneg (J p.2))))
    have hK : K₁ x p - K₂ x p = b p.2 * (a p.1 (x - S p + (1 / 2 : ℝ) • p.1) -
        a p.1 (x - (1 / 2 : ℝ) • p.1)) * v (x - S p) := by
      simp only [K₁, K₂, hsub, hsub', hmid]
      ring
    rw [hK, norm_mul, norm_mul, lowPre_norm_weight]
    calc
      _ ≤ ‖b p.2‖ * (D * J p.1 * J p.2 ^ 2 * (2 * J p.1 * J (x - S p) ^ r)) * ‖v (x - S p)‖ := by
        gcongr
      _ = _ := by ring
  have hnn (p : Space × Space) : 0 ≤ J p.1 ^ 2 * (‖b p.2‖ * J p.2 ^ 2) := by positivity
  obtain ⟨hi₁, -, -⟩ := memLp_integral_of_norm_le_parametric_shift (σ := ν.prod volume) hS hK₁
    (hprodm.const_mul (4 * A)) (hprod.const_mul (4 * A))
    (fun p ↦ mul_nonneg (by positivity) (hnn p)) (hw j) hvj hB₁
  obtain ⟨hi₂, -, -⟩ := memLp_integral_of_norm_le_parametric_shift (σ := ν.prod volume) hS hK₂
    (hprodm.const_mul (4 * A)) (hprod.const_mul (4 * A))
    (fun p ↦ mul_nonneg (by positivity) (hnn p)) (hw j) hvj hB₂
  obtain ⟨-, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift (σ := ν.prod volume)
    (K := fun x p ↦ K₁ x p - K₂ x p) hS (hK₁.sub hK₂)
    (hprodm.const_mul (2 * D)) (hprod.const_mul (2 * D))
    (fun p ↦ mul_nonneg (by positivity) (hnn p)) (hw r) hvr hB
  have he : (fun x ↦ ∫ p, (K₁ x p - K₂ x p) ∂(ν.prod volume)) =ᵐ[volume] E := by
    filter_upwards [hi₁, hi₂] with x h₁ h₂
    rw [integral_sub h₁ h₂, integral_prod_symm _ h₁, integral_prod _ h₂]
    simp only [E, Pi.sub_apply, weylShiftIntegral, K₁, K₂, integral_const_mul]
  have hc : (∫ p : Space × Space, 2 * D * (J p.1 ^ 2 * (‖b p.2‖ * J p.2 ^ 2)) ∂(ν.prod volume)) =
      2 * D * (∫ z, J z ^ 2 ∂ν) * ∫ s, ‖b s‖ * J s ^ 2 := by
    rw [integral_const_mul, integral_prod_mul (fun z ↦ J z ^ 2) (fun s ↦ ‖b s‖ * J s ^ 2)]
    ring
  refine ⟨hm.ae_eq he, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae he, toReal_eLpNorm, ← hc]
  exact hn

/-- (8.17): a spatial cutoff commutes with a time-dependent Weyl operator up to the joint norm of
the input with the weight of the symbol derivative. -/
theorem memLp_lowPre_time_cutoff_commutator {ν : Measure Space} [SFinite ν]
    {a : ℝ × Space × Space → ℂ} {b : Space → ℂ} {v : ℝ × Space → ℂ} {A D j r : ℝ}
    (ha : Measurable a) (hb : Measurable b) (hv : Measurable v)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hj : |j| ≤ 1) (hr : |r| ≤ 1)
    (haA : ∀ t z x, ‖a (t, z, x)‖ ≤ A * J z * J x ^ j)
    (haD : ∀ t z x s, ‖a (t, z, x - s) - a (t, z, x)‖ ≤ D * J z * J s ^ 2 * J (x - s) ^ r)
    (hν : Integrable (fun z ↦ J z ^ 2) ν) (hb₂ : Integrable (fun s ↦ ‖b s‖ * J s ^ 2))
    (hvj : MemLp (spatialFourierWeight j v) 2 ((volume : Measure ℝ).prod volume))
    (hvr : MemLp (spatialFourierWeight r v) 2 ((volume : Measure ℝ).prod volume)) :
    let C := timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ b w.2.1)
    let E := C (timeWeylShiftIntegral ν a v) - timeWeylShiftIntegral ν a (C v)
    MemLp E 2 ((volume : Measure ℝ).prod volume) ∧ lpNorm E 2 ((volume : Measure ℝ).prod volume) ≤
      (2 * D * (∫ z, J z ^ 2 ∂ν) * ∫ s, ‖b s‖ * J s ^ 2) *
        lpNorm (spatialFourierWeight r v) 2 ((volume : Measure ℝ).prod volume) := by
  intro C E
  have hb' : Measurable fun w : ℝ × Space × Space ↦ b w.2.1 := hb.comp measurable_snd.fst
  have hE : Measurable E :=
    (measurable_timeWeylShiftIntegral hb' (measurable_timeWeylShiftIntegral ha hv)).sub
      (measurable_timeWeylShiftIntegral ha (measurable_timeWeylShiftIntegral hb' hv))
  have hI : 0 ≤ (∫ z, J z ^ 2 ∂ν) * ∫ s, ‖b s‖ * J s ^ 2 :=
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
  refine memLp_prod_of_slice_bound hvr hE.aestronglyMeasurable
    (by rw [mul_assoc]; exact mul_nonneg (by positivity) hI) ?_
  have hs {e : ℝ} (h : MemLp (spatialFourierWeight e v) 2 ((volume : Measure ℝ).prod volume)) :
      ∀ᵐ t ∂(volume : Measure ℝ), MemLp (fun x ↦ J x ^ e • v (t, x)) 2 volume := by
    filter_upwards [h.aestronglyMeasurable.prodMk_left,
      (h.integrable_norm_pow (show (2 : ℕ) ≠ 0 by norm_num)).prod_right_ae] with t h₁ h₂
    exact memLp_two_of_integrable_norm_sq h₁ h₂
  filter_upwards [hs hvj, hs hvr] with t h₁ h₂
  exact memLp_lowPre_cutoff_commutator (a := fun z x ↦ a (t, z, x)) (v := fun x ↦ v (t, x))
    (ha.comp (measurable_const.prodMk measurable_id)) hb (hv.comp measurable_prodMk_left)
    hA hD hj hr (haA t) (haD t) hν hb₂ h₁ h₂

end NLW
