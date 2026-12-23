module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.NonproductOperator
public import NLW.Scalar.TerminalAlgebra
public import NLW.Scalar.TerminalProduct

import Mathlib.Tactic.Ring

/-! # Terminal decay of the projected nonlinear source

The high-frequency part of the decoded fixed-point equation is controlled
power by power. Truncating the smoothing kernel produces an error controlled
by the negative-order source norm.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace NLW

local notation "μ" => (fun a : ℝ ↦ volume.restrict (Ioi a))
local notation "λ₀" => japaneseBracket

variable {h δ a : ℝ} {n p : ℕ}

local notation "H" => sourceScheduleScale h δ

private theorem continuous_terminalForcing_scale : Continuous H := by
  unfold sourceScheduleScale
  fun_prop

private theorem terminalForcing_scale_pos (hh : 0 < h) (t : ℝ) : 0 < H t :=
  mul_pos hh (Real.exp_pos _)

/-- A smoothing error with arbitrarily large powers of time and frequency
decay maps the spatial order-minus-one source space to every terminal order. -/
theorem scalar_tail_decay_smoothing_error {S : ℝ → ℝ} (hS : Measurable S)
    (hpos : ∀ t, 0 < S t) (hle : ∀ᵐ z ∂sourceTailMeasure a, S z.1 ≤ 1)
    {u : ℝ × Space → ℂ}
    (hu : MemLp (fun z ↦ (λ₀ z.2)⁻¹ • u z) 2 (sourceTailMeasure a))
    {e : ℝ × Space → ℝ} (he : Measurable e)
    (herror : ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂sourceTailMeasure a,
      ‖e z‖ ≤ C * S z.1 ^ (N : ℝ) * (λ₀ z.2 ^ j)⁻¹) :
    scalarTailDecay S λ₀ n a volume (fun z ↦ e z • u z) := by
  intro m hm
  obtain ⟨C, hC, hbound⟩ := herror ⌈m⌉₊ (n + 1)
  let r (z : ℝ × Space) := (S z.1 ^ (-m) * λ₀ z.2 ^ (n + 1)) * e z
  have hr : Measurable r :=
    (((hS.comp measurable_fst).pow_const (-m)).mul
      ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const
        (n + 1))).mul he
  have hfactor (z : ℝ × Space) :
      r z • ((λ₀ z.2)⁻¹ • u z) = (S z.1 ^ (-m) * λ₀ z.2 ^ n) • (e z • u z) := by
    rw [smul_smul, smul_smul]
    congr 1
    dsimp only [r]
    rw [pow_succ, show (S z.1 ^ (-m) * (λ₀ z.2 ^ n * λ₀ z.2) * e z) * (λ₀ z.2)⁻¹ =
      (S z.1 ^ (-m) * λ₀ z.2 ^ n * e z) * (λ₀ z.2 * (λ₀ z.2)⁻¹) by ring,
      mul_inv_cancel₀ (japaneseBracket_pos z.2).ne', mul_one]
  refine hu.of_le_mul (c := C)
    ((hr.aestronglyMeasurable.smul hu.aestronglyMeasurable).congr
      (Eventually.of_forall hfactor)) ?_
  filter_upwards [hle, hbound] with z hz hbez
  have hfreqPos : 0 < λ₀ z.2 ^ (n + 1) := pow_pos (japaneseBracket_pos z.2) _
  have hsp : λ₀ z.2 ^ (n + 1) * ‖e z‖ ≤ C * S z.1 ^ (⌈m⌉₊ : ℝ) := by
    calc
      _ ≤ λ₀ z.2 ^ (n + 1) * (C * S z.1 ^ (⌈m⌉₊ : ℝ) * (λ₀ z.2 ^ (n + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hbez hfreqPos.le
      _ = _ := by rw [mul_left_comm, mul_inv_cancel₀ hfreqPos.ne', mul_one]
  have ht : S z.1 ^ (-m) * S z.1 ^ (⌈m⌉₊ : ℝ) ≤ 1 := by
    rw [← Real.rpow_add (hpos z.1), ← Real.rpow_zero (S z.1)]
    exact Real.rpow_le_rpow_of_exponent_ge (hpos z.1) hz
      (by linarith only [Nat.le_ceil m])
  have hrC : ‖r z‖ ≤ C := by
    dsimp only [r]
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hpos z.1).le _) hfreqPos.le),
      mul_assoc]
    calc
      _ ≤ S z.1 ^ (-m) * (C * S z.1 ^ (⌈m⌉₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsp (Real.rpow_nonneg (hpos z.1).le _)
      _ = C * (S z.1 ^ (-m) * S z.1 ^ (⌈m⌉₊ : ℝ)) := by rw [mul_left_comm]
      _ ≤ C := mul_le_of_le_one_right hC ht
  rw [← hfactor z, norm_smul]
  exact mul_le_mul_of_nonneg_right hrC (norm_nonneg _)

/-- The full-frequency source weight controls the spatial order-minus-one
norm of a decoded coordinate whenever its time and level factor is at least one. -/
theorem memLp_inv_bracket_smul_sourceDecode {S f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    (hS : Measurable S) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂sourceTailMeasure a, 0 < S z.1 ∧ S z.1 < 1 ∧ 0 < W z)
    (hweight : ∀ᵐ z ∂sourceTailMeasure a, 1 ≤ sourceTimeWeight S z.1 * W z)
    (F : Lp ℂ 2 (sourceTailMeasure a)) :
    MemLp (fun z ↦ (λ₀ z.2)⁻¹ • sourceDecode S f W F z) 2 (sourceTailMeasure a) := by
  have hfull := (sourceDecode_lp_rep hS hf hW hpos F).1.1
  have hdec := aestronglyMeasurable_sourceDecode hS hf hW (Lp.memLp F).aestronglyMeasurable
  have hbr : Measurable (fun z : ℝ × Space ↦ (λ₀ z.2)⁻¹) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).inv
  refine hfull.of_le_mul (c := 1) (hbr.aestronglyMeasurable.smul hdec) ?_
  filter_upwards [hweight] with z hz
  rw [one_mul, sourceX0Profile, mul_smul (W z),
    smul_smul (sourceTimeWeight S z.1) (W z), norm_smul (sourceTimeWeight S z.1 * W z),
    Real.norm_of_nonneg (zero_le_one.trans hz)]
  exact le_mul_of_one_le_left (norm_nonneg _) hz

/-- The high-frequency part of a decoded nonproduct fixed point has terminal
decay. The coefficient and every field factor supply their second-power
frequency tails, along with weighted spatial Fourier masses. -/
theorem scalar_tail_decay_supported_sourceDecode_of_nonproduct_fixedPoint
    (hh : 0 < h) (hδ : 0 ≤ δ)
    (hsmall : (↑(p + 1) : ℝ) * H a ^ 2 ≤ 1)
    {f : ℝ → ℝ} {W : ℝ × Space → ℝ} {F : Lp ℂ 2 (sourceTailMeasure a)}
    {R : ℝ × Space → ℂ} {c : ℕ → ℝ → Space → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure a) → ℝ → Space → ℂ}
    (hEq : ∀ᵐ z ∂sourceTailMeasure a, sourceDecode H f W F z =
      R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) q (fun _ : Fin l ↦ F) z)
    (hR : Measurable R)
    (hRtail : scalarTailDecay H λ₀ n a volume (scalarFrequencyTail H λ₀ 4 R))
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    (hq : Measurable (Function.uncurry (q F)))
    (hci : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ t ∂μ a, Integrable (c l t))
    (hqi : ∀ᵐ t ∂μ a, Integrable (q F t))
    {dc dq : ℝ} (hdc : 0 ≤ dc) (hdq : 0 ≤ dq)
    (hcm : ∀ l ∈ Finset.Icc 2 p,
      MemLp (fun t ↦ H t ^ dc * lpNorm (c l t) 1 volume) ∞ (μ a))
    (hqm : MemLp (fun t ↦ H t ^ dq * lpNorm (q F t) 1 volume) ∞ (μ a))
    (hct : ∀ l ∈ Finset.Icc 2 p, scalarTailDecay H λ₀ n a volume
      (scalarFrequencyTail H λ₀ 2 (Function.uncurry (c l))))
    (hqt : scalarTailDecay H λ₀ n a volume
      (scalarFrequencyTail H λ₀ 2 (Function.uncurry (q F))))
    {P : ℝ × Space → ℝ} (hP : Measurable P) {B : ℝ} (hB : ∀ z, ‖P z‖ ≤ B)
    (hsupp : ∀ z, λ₀ z.2 < (H z.1 ^ 4)⁻¹ → P z = 0) :
    scalarTailDecay H λ₀ n a volume (fun z ↦ P z • sourceDecode H f W F z) := by
  have hres := scalar_tail_decay_smul_of_eq_zero_below_cutoff
    continuous_terminalForcing_scale (terminalForcing_scale_pos hh)
    lipschitzWith_japaneseBracket.continuous.measurable hR hP hB hsupp hRtail
  have hpow (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      scalarTailDecay H λ₀ n a volume
        (fun z ↦ P z • nonproductProfile H (c l) q (fun _ : Fin l ↦ F) z) := by
    let u : Fin (l + 1) → ℝ → Space → ℂ := Fin.cases (c l) (fun _ ↦ q F)
    let d : Fin (l + 1) → ℝ := Fin.cases dc (fun _ ↦ dq)
    have hsmall' : (↑(l + 1) : ℝ) * H a ^ 2 ≤ 1 := by
      have hlp : l ≤ p := (Finset.mem_Icc.mp hl).2
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hlp)
        (sq_nonneg (H a))).trans hsmall
    have hdecay := scalar_tail_decay_sourceScheduleScale_supported_foldl_complexConvolution
      hh hδ n l hsmall' u
      (by
        intro i
        cases i using Fin.cases
        · exact hc l hl
        · exact hq)
      (by
        filter_upwards [hci l hl, hqi] with t hcit hqit
        intro i
        cases i using Fin.cases
        · exact hcit
        · exact hqit)
      (d := d)
      (by
        intro i
        cases i using Fin.cases
        · exact hdc
        · exact hdq)
      (by
        intro i
        cases i using Fin.cases
        · exact hcm l hl
        · exact hqm)
      (by
        intro i
        cases i using Fin.cases
        · exact hct l hl
        · exact hqt)
      hP hB hsupp
    simpa only [u, Fin.cases_zero, Fin.cases_succ, nonproductProfile,
      smul_comm (P _) (H _ ^ (-2 : ℝ))] using hdecay
  have hsum := scalarTailDecay.sum (Finset.Icc 2 p) _ hpow
  have hsub : scalarTailDecay H λ₀ n a volume
      (fun z ↦ P z • R z - ∑ l ∈ Finset.Icc 2 p,
        P z • nonproductProfile H (c l) q (fun _ : Fin l ↦ F) z) := by
    intro m hm
    refine ((hres m hm).sub (hsum m hm)).ae_eq ?_
    exact Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm
  refine hsub.congr ?_
  filter_upwards [hEq] with z hz
  rw [hz, smul_sub, Finset.smul_sum]

/-- At the cutoff of the smoothing projection, the decoded source from the
fixed-point equation has terminal decay after applying Q_s. Its symbol is
1 - p_s - e_s, with high-frequency support imposed on 1 - p_s. -/
theorem scalar_tail_decay_projected_sourceDecode_of_nonproduct_fixedPoint
    (hh : 0 < h) (hδ : 0 ≤ δ)
    (hsmall : (↑(p + 1) : ℝ) * H a ^ 2 ≤ 1)
    {f : ℝ → ℝ} {W : ℝ × Space → ℝ} {F : Lp ℂ 2 (sourceTailMeasure a)}
    {R : ℝ × Space → ℂ} {c : ℕ → ℝ → Space → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure a) → ℝ → Space → ℂ}
    (hEq : ∀ᵐ z ∂sourceTailMeasure a, sourceDecode H f W F z =
      R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) q (fun _ : Fin l ↦ F) z)
    (hR : Measurable R)
    (hRtail : ∀ j : ℕ, scalarTailDecay H λ₀ j a volume (scalarFrequencyTail H λ₀ 4 R))
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    (hq : Measurable (Function.uncurry (q F)))
    (hci : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ t ∂μ a, Integrable (c l t))
    (hqi : ∀ᵐ t ∂μ a, Integrable (q F t))
    {dc dq : ℝ} (hdc : 0 ≤ dc) (hdq : 0 ≤ dq)
    (hcm : ∀ l ∈ Finset.Icc 2 p,
      MemLp (fun t ↦ H t ^ dc * lpNorm (c l t) 1 volume) ∞ (μ a))
    (hqm : MemLp (fun t ↦ H t ^ dq * lpNorm (q F t) 1 volume) ∞ (μ a))
    (hct : ∀ l ∈ Finset.Icc 2 p, scalarTailDecay H λ₀ n a volume
      (scalarFrequencyTail H λ₀ 2 (Function.uncurry (c l))))
    (hqt : scalarTailDecay H λ₀ n a volume
      (scalarFrequencyTail H λ₀ 2 (Function.uncurry (q F))))
    (hF : MemLp (fun z ↦ (λ₀ z.2)⁻¹ • sourceDecode H f W F z) 2 (sourceTailMeasure a))
    {ps es : ℝ × Space → ℝ} (hps : Measurable ps) (hes : Measurable es)
    {B : ℝ} (hB : ∀ z, ‖1 - ps z‖ ≤ B)
    (hsupp : ∀ z, λ₀ z.2 < (H z.1 ^ 4)⁻¹ → 1 - ps z = 0)
    (herror : ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂sourceTailMeasure a,
      ‖es z‖ ≤ C * H z.1 ^ (N : ℝ) * (λ₀ z.2 ^ j)⁻¹) :
    scalarTailDecay H λ₀ n a volume (fun z ↦ (1 - ps z - es z) • sourceDecode H f W F z) := by
  have hhigh := scalar_tail_decay_supported_sourceDecode_of_nonproduct_fixedPoint
    hh hδ hsmall hEq hR (hRtail n) hc hq hci hqi hdc hdq hcm hqm hct hqt
    (measurable_const.sub hps) hB hsupp
  have ha : H a ≤ 1 := by
    have hsq : H a ^ 2 ≤ 1 := by
      have hp : (1 : ℝ) ≤ ↑(p + 1) := by exact_mod_cast Nat.succ_pos p
      exact (le_mul_of_one_le_left (sq_nonneg (H a)) hp).trans hsmall
    nlinarith only [hsq, sq_nonneg (H a - 1)]
  have hle : ∀ᵐ z ∂sourceTailMeasure a, H z.1 ≤ 1 := by
    have ht : ∀ᵐ t ∂μ a, t ∈ Ioi a := ae_restrict_mem measurableSet_Ioi
    have ht' : ∀ᵐ z ∂sourceTailMeasure a, z.1 ∈ Ioi a :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi)).2
        (ht.mono fun _ hta ↦ Eventually.of_forall fun _ ↦ hta)
    filter_upwards [ht'] with z hz
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_of_lt hz) (neg_nonpos.mpr hδ))) hh.le).trans ha
  have herr := scalar_tail_decay_smoothing_error (n := n)
    continuous_terminalForcing_scale.measurable (terminalForcing_scale_pos hh) hle hF hes.neg
    (fun N j ↦ by simpa only [Pi.neg_apply, norm_neg] using herror N j)
  simpa only [sub_eq_add_neg, add_smul, neg_smul, Pi.neg_apply, Pi.add_apply, Pi.one_apply]
    using hhigh.add herr

end NLW
