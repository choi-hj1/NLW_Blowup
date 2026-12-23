module

public import NLW.Acoustic.GraphRegularSelection
public import NLW.Scalar.BackwardWeightedTests

import NLW.Scalar.BoxSpatialFourier
import NLW.Scalar.FieldControl
import NLW.Scalar.SpatialJetWeights
import NLW.Scalar.SourceSmallField
import NLW.Scalar.TerminalJoinedIteration
import Mathlib.Tactic.Positivity

/-! # Local integrability of the graph join

The outgoing weights control the same order-three Fourier norm for the
displacement and the velocity. Spatial Cauchy–Schwarz then bounds the inverse
Fourier integrals on compact time slabs.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "λ₀" => japaneseBracket

private theorem measurable_graphJoin_cubic :
    Measurable (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ)) :=
  ((lipschitzWith_japaneseBracket (E := Space)).continuous.pow 3).measurable.comp measurable_snd

private theorem graphJoin_fieldTimeWeight_lower {h δ s : ℝ} (hh : 0 < h)
    (hδ : 0 ≤ δ) (hs : 0 ≤ s) : h ^ (20 : ℕ) ≤ fieldTimeWeight h δ s := by
  have hp : 0 < h ^ (20 : ℕ) := pow_pos hh _
  have hv : 0 < fieldTimeWeight h δ s :=
    mul_pos (Real.exp_pos _) (pow_pos (mul_pos hh (Real.exp_pos _)) _)
  have hinv : (fieldTimeWeight h δ s)⁻¹ ≤ (h ^ (20 : ℕ))⁻¹ := by
    rw [fieldTimeWeight_inv_eq]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hp.le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hδ) hs)))
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hv) hinv

/-- The regular graph coordinates control the unscaled joint order-three
Sobolev profiles on the open tail, including the one-loss velocity. -/
theorem graphJoin_cubic_memLp_of_weighted
    {a h δ C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels s, 0 ≤ Δ i s)
    {q dq : ℝ → Space → ℂ} (hq : Measurable (uncurry q)) (hdq : Measurable (uncurry dq)) :
    let H := sourceScheduleScale h δ
    let W := fun x : ST ↦ thresholdWeightOut (levels x.1) K (fun i ↦ Δ i x.1)
      (100 * δ * x.1) C (H x.1) (λ₀ x.2) * thresholdD4 (H x.1) (λ₀ x.2)
    MemLp (fun x : ST ↦ W x • q x.1 x.2) 2 (sourceTailMeasure a) →
    MemLp (fun x : ST ↦ (W x * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) • dq x.1 x.2)
      2 (sourceTailMeasure a) →
    MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • q x.1 x.2) 2 (sourceTailMeasure a) ∧
    MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • dq x.1 x.2) 2 (sourceTailMeasure a) := by
  intro H W hqW hdqW
  have hp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hpow : 0 < h ^ (20 : ℕ) := pow_pos hh _
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure a) ν[a] :=
    Measure.quasiMeasurePreserving_fst
  have htail : ∀ᵐ s ∂ν[a], a < s := ae_restrict_mem measurableSet_Ioi
  have hweight : ∀ᵐ x ∂sourceTailMeasure a,
      h ^ (20 : ℕ) * λ₀ x.2 ^ (3 : ℕ) ≤ W x ∧
      h ^ (20 : ℕ) * λ₀ x.2 ^ (3 : ℕ) ≤ 2 * (W x * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) := by
    filter_upwards [hfst.ae htail, hfst.ae hΔ] with x hx hΔx
    have hs := ha.trans hx.le
    have hH₁ : H x.1 ≤ 1 := by
      change h * Real.exp (-δ * x.1) ≤ 1
      exact (mul_le_of_le_one_right hh.le
        (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ hs)))).trans hh₁
    have htime := graphJoin_fieldTimeWeight_lower hh hδ hs
    have hbase := mul_le_mul_of_nonneg_right htime (pow_nonneg (japaneseBracket_pos x.2).le 3)
    obtain ⟨hw, hdw⟩ := fieldControl_weight_le (K := K) (C := C) (F₀ := 100 * δ * x.1)
      (hp x.1) hH₁ (one_le_japaneseBracket x.2) hΔx
    exact ⟨hbase.trans hw, hbase.trans (by simpa only [fieldTimeWeight, H, W, sourceScheduleScale, mul_assoc] using hdw)⟩
  have hremove {u : ℝ → Space → ℂ} {m : ST → ℝ} (hu : Measurable (uncurry u))
      (hm : MemLp (fun x : ST ↦ m x • u x.1 x.2) 2 (sourceTailMeasure a))
      (hle : ∀ᵐ x ∂sourceTailMeasure a, h ^ (20 : ℕ) * λ₀ x.2 ^ (3 : ℕ) ≤ m x) :
      MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • u x.1 x.2) 2 (sourceTailMeasure a) := by
    refine hm.of_le_mul (c := (h ^ (20 : ℕ))⁻¹)
      (measurable_graphJoin_cubic.smul hu).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    have hj := pow_nonneg (japaneseBracket_pos x.2).le 3
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hj,
      Real.norm_of_nonneg ((mul_nonneg hpow.le hj).trans hx), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hpow).2 (by simpa only [mul_comm] using hx))
      (norm_nonneg _)
  refine ⟨hremove hq hqW (hweight.mono fun _ hx ↦ hx.1), ?_⟩
  have hv := hdqW.const_smul (2 : ℝ)
  change MemLp (fun x : ST ↦ (2 : ℝ) • ((W x * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) • dq x.1 x.2))
    2 (sourceTailMeasure a) at hv
  simp only [smul_smul] at hv
  exact hremove hdq hv (hweight.mono fun _ hx ↦ hx.2)

/-- A joint order-three Sobolev bound gives Fourier L¹ slices with their
Cauchy–Schwarz bound, time L² control of the Fourier mass, and local
integrability of the real inverse transform throughout the open time strip. -/
theorem graphJoin_fourier_slices_of_cubic {a : ℝ} {q : ℝ → Space → ℂ}
    (hm : Measurable (uncurry q))
    (h₂ : MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • q x.1 x.2) 2 (sourceTailMeasure a)) :
    (∀ᵐ s ∂ν[a], Integrable (q s) ∧
      (∫ ξ, ‖q s ξ‖) ≤ fourierSobolevConstant *
        lpNorm (fun ξ ↦ λ₀ ξ ^ (3 : ℕ) • q s ξ) 2 volume) ∧
    MemLp (fun s ↦ ∫ ξ, ‖q s ξ‖) 2 ν[a] ∧
    LocallyIntegrableOn (realSpatialJet q []) (Ioi a ×ˢ univ) volume := by
  obtain ⟨hslices, _, _⟩ :=
    memLp_slice_two_and_lpNorm_eq_of_prod (measurable_graphJoin_cubic.smul hm) h₂
  have hs : ∀ᵐ s ∂ν[a], Integrable (q s) ∧
      (∫ ξ, ‖q s ξ‖) ≤ fourierSobolevConstant *
        lpNorm (fun ξ ↦ λ₀ ξ ^ (3 : ℕ) • q s ξ) 2 volume := by
    filter_upwards [hslices] with s hs
    obtain ⟨hi, hb⟩ := integrable_fourier_of_ae_weighted (φ := q s) hs.coeFn_toLp
    rw [Lp.norm_toLp, toReal_eLpNorm] at hb
    exact ⟨hi, hb⟩
  have ht : MemLp (fun s ↦ ∫ ξ, ‖q s ξ‖) 2 ν[a] := by
    simpa only [pow_zero, one_mul] using
      (memLp_time_fourier_moment_of_memLp hm 0 h₂).2
  refine ⟨hs, ht, ?_⟩
  change LocallyIntegrableOn (fun z : ST ↦ (𝓕⁻ (q z.1) z.2).re) (Ioi a ×ˢ univ) volume
  apply locallyIntegrableOn_re_fourierInv_slices isOpen_Ioi hm
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
  intro J hJ hJc
  have : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hJc.measure_lt_top⟩
  exact (ht.mono_measure (Measure.restrict_mono hJ le_rfl)).integrable (by norm_num)

private theorem graphJoin_memLp_of_cubic {a : ℝ} {u : ℝ → Space → ℂ}
    (hu : Measurable (uncurry u))
    (hu₃ : MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • u x.1 x.2) 2 (sourceTailMeasure a)) :
    MemLp (uncurry u) 2 (backwardSourceMeasure a) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure]
  refine hu₃.of_le hu.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos x.2).le _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_japaneseBracket x.2))

/-- The branch coordinate bounds give joint unweighted L², Fourier L¹
slices, and locally integrable physical displacement and velocity for the
selected fields on every open tail where the selection is defined. -/
theorem GraphRegularSelection.graphJoin_integrability
    {a t₀ h δ C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    (ha₀ : t₀ ≤ a) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels s, 0 ≤ Δ i s) (F : Lp ℂ 2 (sourceTailMeasure a)) :
    let q := sel.q a F
    let dq := sel.q' a F
    MemLp (uncurry q) 2 (backwardSourceMeasure a) ∧
    MemLp (uncurry dq) 2 (backwardSourceMeasure a) ∧
    (∀ᵐ s ∂ν[a], Integrable (q s)) ∧
    (∀ᵐ s ∂ν[a], Integrable (dq s)) ∧
    LocallyIntegrableOn (realSpatialJet q []) (Ioi a ×ˢ univ) volume ∧
    LocallyIntegrableOn (realSpatialJet dq []) (Ioi a ×ˢ univ) volume := by
  intro q dq
  have hq := sel.measurable_q a ha₀ F
  have hdq := sel.measurable_q' a ha₀ F
  obtain ⟨hqW, hdqW⟩ := sel.weighted_memLp ha₀ F
  obtain ⟨hq₃, hdq₃⟩ := graphJoin_cubic_memLp_of_weighted
    (K := K) (C := C) hh hh₁ hδ ha hΔ hq hdq hqW hdqW
  obtain ⟨hq₁, _, hqloc⟩ := graphJoin_fourier_slices_of_cubic hq hq₃
  obtain ⟨hdq₁, _, hdqloc⟩ := graphJoin_fourier_slices_of_cubic hdq hdq₃
  exact ⟨graphJoin_memLp_of_cubic hq hq₃, graphJoin_memLp_of_cubic hdq hdq₃, hq₁.mono (fun _ h ↦ h.1),
    hdq₁.mono (fun _ h ↦ h.1), hqloc, hdqloc⟩

/-- The original input in a regular graph join has square-integrable
order-three Fourier profile. Above the source threshold this uses the cubic
term in the source coordinate. Below it the order-minus-one term controls the
cubic profile because the frequency is bounded by the inverse square scale. -/
theorem graphJoin_source_cubic_memLp
    {a h δ C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hactive : ∀ i, Measurable (fun s ↦ if i ∈ levels s then Δ i s else 0))
    (hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels s, 0 ≤ Δ i s)
    (hlate : ∀ᵐ s ∂ν[a], 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    (F : Lp ℂ 2 (sourceTailMeasure a)) :
    let H := sourceScheduleScale h δ
    let f₀ := fun s : ℝ ↦ 100 * δ * s
    let f := sourceFullExponent levels Δ f₀
    let W := sourcePlusWeight levels K Δ f₀ H C
    let d := sourceDecode H f W F
    Measurable d ∧ MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • d x) 2 (sourceTailMeasure a) := by
  intro H f₀ f W d
  have hH : Measurable H := by
    change Measurable (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hf₀ : Measurable f₀ := by
    dsimp only [f₀]
    fun_prop
  have hf : Measurable f := measurable_sourceFullExponent levels hactive hf₀
  have hW : Measurable W :=
    measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive hf₀ hH
  have hm : Measurable d :=
    (measurable_sourceTotalWeight hH hf hW).inv.smul (Lp.stronglyMeasurable F).measurable
  refine ⟨hm, ?_⟩
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure a) ν[a] :=
    Measure.quasiMeasurePreserving_fst
  have htail : ∀ᵐ s ∂ν[a], a < s := ae_restrict_mem measurableSet_Ioi
  have hp : 0 < h ^ (20 : ℕ) := pow_pos hh _
  have hweight : ∀ᵐ x ∂sourceTailMeasure a,
      h ^ (20 : ℕ) * λ₀ x.2 ^ (3 : ℕ) ≤ sourceTotalWeight H f W x := by
    filter_upwards [hfst.ae htail, hfst.ae hΔ, hfst.ae hlate] with x hx hΔx hlog
    have hscale : 0 < H x.1 := mul_pos hh (Real.exp_pos _)
    have hscale₁ : H x.1 ≤ 1 :=
      ((one_lt_inv₀ hscale).mp (Real.log_pos_iff (inv_nonneg.mpr hscale.le) |>.mp
        (zero_lt_one.trans_le hlog))).le
    have hl := japaneseBracket_pos x.2
    have htime : 1 ≤ sourceTimeWeight H x.1 := Real.one_le_rpow hlog (by norm_num)
    have hWt : Real.exp (f₀ x.1) ≤ W x := by
      unfold W sourcePlusWeight thresholdWeightPlus thresholdWeight
      exact Real.exp_le_exp.mpr (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i hi ↦ hΔx i (mem_thresholdLevels.mp hi).1))
    have hF : Real.exp (f₀ x.1) ≤ Real.exp (f x.1) := by
      unfold f sourceFullExponent
      exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (Finset.sum_nonneg hΔx))
    have htimeW := graphJoin_fieldTimeWeight_lower hh hδ (ha.trans hx.le)
    change h ^ (20 : ℕ) ≤ Real.exp (f₀ x.1) * H x.1 ^ (20 : ℕ) at htimeW
    rw [sourceTotalWeight_apply]
    by_cases hhigh : x ∈ sourceHighSet H
    · rw [indicator_of_mem hhigh]
      have hmain : h ^ (20 : ℕ) * λ₀ x.2 ^ (3 : ℕ) ≤
          Real.exp (f x.1) * (H x.1 ^ (20 : ℕ) * λ₀ x.2 ^ (3 : ℕ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (htimeW.trans (mul_le_mul_of_nonneg_right hF (pow_nonneg hscale.le _)))
          (pow_nonneg hl.le _)
      exact (hmain.trans (le_mul_of_one_le_left (by positivity) htime)).trans
        (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans htime)
          (mul_nonneg ((Real.exp_pos _).le.trans hWt) (inv_nonneg.mpr hl.le))))
    · rw [indicator_of_notMem hhigh, add_zero]
      have hfreq : λ₀ x.2 < ((H x.1) ^ (2 : ℕ))⁻¹ := lt_of_not_ge hhigh
      have hprod : H x.1 ^ (2 : ℕ) * λ₀ x.2 ≤ 1 := by
        simpa only [mul_inv_cancel₀ (pow_pos hscale 2).ne'] using
          mul_le_mul_of_nonneg_left hfreq.le (pow_nonneg hscale.le 2)
      have hlow : H x.1 ^ (20 : ℕ) * λ₀ x.2 ^ (4 : ℕ) ≤ 1 := by
        calc
          _ = H x.1 ^ (12 : ℕ) * (H x.1 ^ (2 : ℕ) * λ₀ x.2) ^ (4 : ℕ) := by ring
          _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hscale.le hscale₁)
            (pow_le_one₀ (by positivity) hprod) (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have hmain : h ^ (20 : ℕ) * λ₀ x.2 ^ (3 : ℕ) ≤ W x * (λ₀ x.2)⁻¹ := by
        apply (le_mul_inv_iff₀ hl).2
        rw [mul_assoc, ← pow_succ]
        calc
          _ ≤ (Real.exp (f₀ x.1) * H x.1 ^ (20 : ℕ)) * λ₀ x.2 ^ (4 : ℕ) :=
            mul_le_mul_of_nonneg_right htimeW (pow_nonneg hl.le _)
          _ ≤ Real.exp (f₀ x.1) := by
            rw [mul_assoc]
            exact mul_le_of_le_one_right (Real.exp_pos _).le hlow
          _ ≤ W x := hWt
      exact hmain.trans (le_mul_of_one_le_left
        (mul_nonneg ((Real.exp_pos _).le.trans hWt) (inv_nonneg.mpr hl.le)) htime)
  refine (Lp.memLp F).of_le_mul (c := (h ^ (20 : ℕ))⁻¹)
    (measurable_graphJoin_cubic.smul hm).aestronglyMeasurable ?_
  filter_upwards [hweight] with x hx
  have hbr := pow_nonneg (japaneseBracket_pos x.2).le 3
  have hpos : 0 < sourceTotalWeight H f W x :=
    (mul_pos hp (pow_pos (japaneseBracket_pos x.2) _)).trans_le hx
  change ‖λ₀ x.2 ^ (3 : ℕ) • ((sourceTotalWeight H f W x)⁻¹ • F x)‖ ≤ _
  rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hbr (inv_nonneg.mpr hpos.le))]
  exact mul_le_mul_of_nonneg_right
    ((mul_inv_le_iff₀ hpos).2 ((le_inv_mul_iff₀ hp).2 hx))
    (norm_nonneg _)

/-- The decoded original forcing in the regular graph equation is measurable,
jointly square integrable, and Fourier integrable for almost every time. -/
theorem graphJoin_source_integrability
    {a h δ C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hactive : ∀ i, Measurable (fun s ↦ if i ∈ levels s then Δ i s else 0))
    (hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels s, 0 ≤ Δ i s)
    (hlate : ∀ᵐ s ∂ν[a], 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    (F : Lp ℂ 2 (sourceTailMeasure a)) :
    let H := sourceScheduleScale h δ
    let f₀ := fun s : ℝ ↦ 100 * δ * s
    let d := sourceDecode H (sourceFullExponent levels Δ f₀) (sourcePlusWeight levels K Δ f₀ H C) F
    Measurable d ∧ MemLp d 2 (backwardSourceMeasure a) ∧
      (∀ᵐ s ∂ν[a], Integrable (fun ξ ↦ d (s, ξ))) := by
  intro H f₀ d
  obtain ⟨hm, h₃⟩ := graphJoin_source_cubic_memLp (K := K) (C := C) hh hδ ha hactive hΔ hlate F
  have h₂ := graphJoin_memLp_of_cubic (u := curry d) hm h₃
  have h₁ := (graphJoin_fourier_slices_of_cubic (q := curry d) hm h₃).1
  exact ⟨hm, h₂, h₁.mono fun _ hs ↦ hs.1⟩

/-- The high regularity hypothesis for the backward gain is on the
complementary part of the decoded corrected source. It gives all local
Sobolev orders for the selected cutoff fields, with the low velocity formed
using the derivative of the same cutoff symbol. -/
theorem RegularGraphJoin.selected_sobolev_of_projected_source
    {p : ℕ} {h δ C t₀ a γ : ℝ} {A t K : ℕ → ℝ} {levels : ℝ → Finset ℕ}
    {Δ : ℕ → ℝ → ℝ} {graph : RegularGraphTrial h δ t₀}
    {sel : GraphRegularSelection h δ C t₀ levels K Δ} {F : Lp ℂ 2 (sourceTailMeasure a)}
    {cutoff : TerminalGraphCutoff (sourceScheduleScale h δ) a} {v : ℝ → Space → ℂ}
    (join : RegularGraphJoin p h δ C t₀ levels K Δ graph sel γ A t a F cutoff v)
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hlog : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) :
    let H := sourceScheduleScale h δ
    let f₀ := fun s : ℝ ↦ 100 * δ * s
    let decode := sourceDecode H (sourceFullExponent levels Δ f₀) (sourcePlusWeight levels K Δ f₀ H C)
    (∀ n : ℕ, 4 ≤ n → scalarTailDecay H λ₀ n a volume
      (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • decode join.correctedSource x)) →
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • sel.q a F x.1 x.2) 2 ((volume.restrict J).prod volume)) ∧
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • sel.q' a F x.1 x.2) 2 ((volume.restrict J).prod volume)) := by
  intro H f₀ decode hsource
  have hH : Continuous H :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hj : Measurable (λ₀ : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hbase := scalar_terminal_tail_decay hh hδ ht hA hlog hj japaneseBracket_pos
    join.measurable_z join.measurable_dz join.weighted_z join.weighted_dz
  have htail (n : ℕ) : scalarTailDecay H λ₀ n a volume join.z ∧
      scalarTailDecay H λ₀ (n - 1) a volume join.dz := by
    by_cases hn : n ≤ 4
    · exact ⟨hbase.1.mono_order hj one_le_japaneseBracket hn,
        hbase.2.mono_order hj one_le_japaneseBracket (Nat.sub_le_sub_right hn 1)⟩
    · have hn' : 4 ≤ n - 1 := by omega
      obtain ⟨hz, hdz⟩ := join.backward_gain (n - 1) hn' (hsource (n - 1) hn')
      exact ⟨hz.mono_order hj one_le_japaneseBracket (by omega), hdz⟩
  have hsub {J : Set ℝ} (hJ : J ⊆ Ioi a) :
      (volume.restrict J).prod (volume : Measure Space) ≤ sourceTailMeasure a :=
    Measure.prod_mono (Measure.restrict_mono hJ le_rfl) le_rfl
  have hwNeg {J : Set ℝ} (hJ : J ⊆ Ioi a) :
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • join.w x) 2 ((volume.restrict J).prod volume) := by
    refine (join.memLp_w.mono_measure (hsub hJ)).of_le
      ((hj.comp measurable_snd).inv.smul join.measurable_w).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hx := japaneseBracket_pos x.2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((inv_le_one₀ hx).2 (one_le_japaneseBracket _))
  let w := scalarLocalizedMultiplier cutoff.χ (fun x ↦ cutoff.ps x + cutoff.es x) join.w
  let dw := scalarLocalizedMultiplier cutoff.χ (fun x ↦ cutoff.ps x + cutoff.es x) join.dw
  let wt := scalarLocalizedMultiplier cutoff.χ (fun x ↦ cutoff.dps x + cutoff.des x) join.w
  have hs := cutoff.measurable_ps.add cutoff.measurable_es
  have hst := cutoff.measurable_dps.add cutoff.measurable_des
  obtain ⟨hq, hdq⟩ := scalar_terminal_graph_sobolev join.measurable_z join.measurable_dz
    hH hp htail cutoff.χ (w := w) (dw := fun s ξ ↦ dw s ξ + wt s ξ)
    (fun n _ hJ hJc ↦ memLp_scalarLocalizedMultiplier hH hp cutoff.χ hs join.measurable_w
      cutoff.symbol_decay hJc n (hwNeg hJ))
    (fun n J hJ hJc ↦ by
      have hdw := memLp_scalarLocalizedMultiplier hH hp cutoff.χ hs join.measurable_dw
        cutoff.symbol_decay hJc n (join.local_dw J hJ hJc)
      have hwt := memLp_scalarLocalizedMultiplier hH hp cutoff.χ hst join.measurable_w
        cutoff.time_symbol_decay hJc n (hwNeg hJ)
      convert hdw.add hwt using 1
      funext x
      exact smul_add ..)
  refine ⟨fun n J hJ hJc ↦ (hq n J hJ hJc).ae_eq ?_,
    fun n J hJ hJc ↦ (hdq n J hJ hJc).ae_eq ?_⟩
  · filter_upwards [ae_mono (hsub hJ) join.field_rep] with x hx
    exact congrArg (λ₀ x.2 ^ n • ·) hx.symm
  · filter_upwards [ae_mono (hsub hJ) join.derivative_rep] with x hx
    exact congrArg (λ₀ x.2 ^ n • ·) hx.symm

/-- With the projected corrected source regular at every terminal order,
the selected displacement and velocity have locally integrable spatial
jets and the weak spatial derivatives used in the transpose identity. -/
theorem RegularGraphJoin.selected_spatial_partials_of_projected_source
    {p : ℕ} {h δ C t₀ a γ : ℝ} {A t K : ℕ → ℝ} {levels : ℝ → Finset ℕ}
    {Δ : ℕ → ℝ → ℝ} {graph : RegularGraphTrial h δ t₀}
    {sel : GraphRegularSelection h δ C t₀ levels K Δ} {F : Lp ℂ 2 (sourceTailMeasure a)}
    {cutoff : TerminalGraphCutoff (sourceScheduleScale h δ) a} {v : ℝ → Space → ℂ}
    (join : RegularGraphJoin p h δ C t₀ levels K Δ graph sel γ A t a F cutoff v)
    (ha : t₀ ≤ a) (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i)
    (hA : Tendsto A atTop atTop) (hlog : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    {D : Set ST} (hD : D ⊆ Ioi a ×ˢ univ) :
    let H := sourceScheduleScale h δ
    let f₀ := fun s : ℝ ↦ 100 * δ * s
    let decode := sourceDecode H (sourceFullExponent levels Δ f₀) (sourcePlusWeight levels K Δ f₀ H C)
    (∀ n : ℕ, 4 ≤ n → scalarTailDecay H λ₀ n a volume
      (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • decode join.correctedSource x)) →
    (∀ (i : Fin 3) w, HasWeakSpacetimePartialOn D i.succ
      (realSpatialJet (sel.q a F) w) (realSpatialJet (sel.q a F) (i :: w))) ∧
    (∀ (i : Fin 3) w, HasWeakSpacetimePartialOn D i.succ
      (realSpatialJet (sel.q' a F) w) (realSpatialJet (sel.q' a F) (i :: w))) ∧
    (∀ w, LocallyIntegrableOn (realSpatialJet (sel.q a F) w) D volume) ∧
    (∀ w, LocallyIntegrableOn (realSpatialJet (sel.q' a F) w) D volume) := by
  intro H f₀ decode hsource
  obtain ⟨hq, hdq⟩ := join.selected_sobolev_of_projected_source hh hδ ht hA hlog hsource
  have hqm := sel.measurable_q a ha F
  have hdqm := sel.measurable_q' a ha F
  obtain ⟨hqsp, hqloc⟩ :=
    realSpatialJet_weak_partials_and_locallyIntegrableOn isOpen_Ioi hD hqm
      (fun n J hJ hJc ↦ integrable_fourier_moment_on_compact hqm hJc n (hq (n + 3) J hJ hJc))
  obtain ⟨hdqsp, hdqloc⟩ :=
    realSpatialJet_weak_partials_and_locallyIntegrableOn isOpen_Ioi hD hdqm
      (fun n J hJ hJc ↦ integrable_fourier_moment_on_compact hdqm hJc n (hdq (n + 3) J hJ hJc))
  exact ⟨hqsp, hdqsp, hqloc, hdqloc⟩

end NLW
