module

public import NLW.Acoustic.GraphJoinLocalIntegrability
public import NLW.Scalar.SpatialJetFamily

import NLW.Scalar.FourierField
import NLW.Scalar.FieldIntegrability
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Finite spatial jets of the graph selection

The outgoing fourth-order coordinate gives four spatial orders for the
displacement and three for the velocity on the whole late tail. In three
dimensions, two of these orders suffice to pass from Fourier L² to L¹.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "λ₀" => japaneseBracket

private theorem graphJoin_outgoing_lower {h δ s C : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hδ : 0 ≤ δ) (hs : 0 ≤ s) {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    (hΔ : ∀ i ∈ levels, 0 ≤ Δ i) {freq : ℝ} (hfreq : 1 ≤ freq) :
    let H := sourceScheduleScale h δ s
    let W := thresholdWeightOut levels K Δ (100 * δ * s) C H freq * thresholdD4 H freq
    h ^ (20 : ℕ) * freq ^ (4 : ℕ) ≤ W ∧
      (h ^ (21 : ℕ) / 2) * freq ^ (3 : ℕ) ≤ W * (freq + H⁻¹)⁻¹ := by
  intro H W
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 :=
    (mul_le_of_le_one_right hh.le
      (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ hs)))).trans hh₁
  have hfreq_nonneg : 0 ≤ freq := zero_le_one.trans hfreq
  have hμ : 0 < freq + H⁻¹ := add_pos_of_nonneg_of_pos hfreq_nonneg (inv_pos.mpr hH)
  have hexp : Real.exp (100 * δ * s) ≤ thresholdWeightOut levels K Δ (100 * δ * s) C H freq := by
    apply Real.exp_le_exp.mpr
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦
      hΔ i (mem_thresholdLevels.mp hi).1)
  have hbase : Real.exp (100 * δ * s) * H ^ (20 : ℕ) * freq ^ (4 : ℕ) ≤ W := by
    rw [mul_assoc]
    apply mul_le_mul hexp _ (mul_nonneg (pow_nonneg hH.le _) (pow_nonneg hfreq_nonneg _))
      ((Real.exp_pos _).le.trans hexp)
    unfold thresholdD4
    rw [mul_pow, ← pow_mul]
    exact le_add_of_nonneg_left zero_le_one
  have htime (n : ℕ) (hn : n ≤ 100) :
      h ^ n ≤ Real.exp (100 * δ * s) * H ^ n := by
    have hnonneg : 0 ≤ ((100 : ℝ) - n) * (δ * s) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (mul_nonneg hδ hs)
    calc
      h ^ n ≤ h ^ n * Real.exp ((100 - (n : ℝ)) * (δ * s)) :=
        le_mul_of_one_le_right (pow_nonneg hh.le _) (Real.one_le_exp_iff.mpr hnonneg)
      _ = Real.exp (100 * δ * s) * H ^ n := by
        dsimp only [H, sourceScheduleScale]
        rw [mul_pow, ← Real.exp_natCast_mul,
          mul_left_comm (Real.exp (100 * δ * s)) (h ^ n), ← Real.exp_add]
        congr 2
        ring
  refine ⟨(mul_le_mul_of_nonneg_right (htime 20 (by decide)) (pow_nonneg hfreq_nonneg _)).trans hbase,
    (le_mul_inv_iff₀ hμ).2 ?_⟩
  have hx : H * (freq + H⁻¹) ≤ 2 * freq := by
    rw [mul_add, mul_inv_cancel₀ hH.ne', two_mul]
    exact add_le_add (mul_le_of_le_one_left hfreq_nonneg hH₁) hfreq
  calc
    (h ^ (21 : ℕ) / 2) * freq ^ (3 : ℕ) * (freq + H⁻¹)
        ≤ (Real.exp (100 * δ * s) * H ^ (21 : ℕ) / 2) * freq ^ (3 : ℕ) * (freq + H⁻¹) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (htime 21 (by decide)) (by norm_num))
          (pow_nonneg hfreq_nonneg _)) hμ.le
    _ = (Real.exp (100 * δ * s) * H ^ (20 : ℕ) * freq ^ (3 : ℕ) / 2) *
          (H * (freq + H⁻¹)) := by ring
    _ ≤ (Real.exp (100 * δ * s) * H ^ (20 : ℕ) * freq ^ (3 : ℕ) / 2) * (2 * freq) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = Real.exp (100 * δ * s) * H ^ (20 : ℕ) * freq ^ (4 : ℕ) := by ring
    _ ≤ W := hbase

private theorem graphJoin_memLp_bracket_pow {a c : ℝ} {u : ℝ → Space → ℂ}
    {m : ST → ℝ} {n : ℕ} (hc : 0 < c) (hu : Measurable (uncurry u))
    (hm : MemLp (fun z : ST ↦ m z • u z.1 z.2) 2 (sourceTailMeasure a))
    (hle : ∀ᵐ z ∂sourceTailMeasure a, c * λ₀ z.2 ^ n ≤ m z) :
    MemLp (fun z : ST ↦ λ₀ z.2 ^ n • u z.1 z.2) 2 (sourceTailMeasure a) := by
  have hj : Measurable (fun z : ST ↦ λ₀ z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  refine hm.of_le_mul (c := c⁻¹) ((hj.pow_const n).smul hu).aestronglyMeasurable ?_
  filter_upwards [hle] with z hz
  have hp := pow_nonneg (japaneseBracket_pos z.2).le n
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hp,
    Real.norm_of_nonneg ((mul_nonneg hc.le hp).trans hz), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hc).2 hz)
    (norm_nonneg _)

/-- For every input source the outgoing weighted coordinates control a joint
order-four displacement and an order-three velocity on the selected tail. -/
theorem GraphRegularSelection.graphJoin_spatial_memLp
    {a t₀ h δ C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    (ha₀ : t₀ ≤ a) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels s, 0 ≤ Δ i s) (F : Lp ℂ 2 (sourceTailMeasure a)) :
    MemLp (fun z : ST ↦ λ₀ z.2 ^ (4 : ℕ) • sel.q a F z.1 z.2) 2 (sourceTailMeasure a) ∧
    MemLp (fun z : ST ↦ λ₀ z.2 ^ (3 : ℕ) • sel.q' a F z.1 z.2) 2 (sourceTailMeasure a) := by
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure a) ν[a] :=
    Measure.quasiMeasurePreserving_fst
  have htail : ∀ᵐ s ∂ν[a], a < s := ae_restrict_mem measurableSet_Ioi
  have hweight := ((hfst.ae htail).and (hfst.ae hΔ)).mono fun z hz ↦
    graphJoin_outgoing_lower (C := C) (K := K) hh hh₁ hδ (ha.trans hz.1.le)
      hz.2 (one_le_japaneseBracket z.2)
  obtain ⟨hq, hdq⟩ := sel.weighted_memLp ha₀ F
  exact ⟨graphJoin_memLp_bracket_pow (pow_pos hh _) (sel.measurable_q a ha₀ F) hq
      (hweight.mono fun _ hz ↦ hz.1),
    graphJoin_memLp_bracket_pow (div_pos (pow_pos hh _) (by norm_num))
      (sel.measurable_q' a ha₀ F) hdq (hweight.mono fun _ hz ↦ hz.2)⟩

private theorem norm_spatialFourierWord_le_bracket (w : List (Fin 3))
    (f : Space → ℂ) (ξ : Space) :
    ‖spatialFourierWord w f ξ‖ ≤
      ‖2 * (Real.pi : ℂ) * Complex.I‖ ^ w.length * (λ₀ ξ ^ w.length * ‖f ξ‖) := by
  induction w with
  | nil => simp [spatialFourierWord]
  | cons i w ih =>
    have hi : ‖(ξ i : ℂ)‖ ≤ λ₀ ξ :=
      (Complex.norm_real (ξ i)).trans_le ((PiLp.norm_apply_le ξ i).trans (norm_le_japaneseBracket ξ))
    change ‖spatialFourierFactor i ξ * spatialFourierWord w f ξ‖ ≤ _
    rw [spatialFourierFactor, norm_mul, norm_mul, List.length_cons, pow_succ, pow_succ]
    calc
      _ ≤ (‖2 * (Real.pi : ℂ) * Complex.I‖ * λ₀ ξ) *
          (‖2 * (Real.pi : ℂ) * Complex.I‖ ^ w.length * (λ₀ ξ ^ w.length * ‖f ξ‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) ih (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (japaneseBracket_pos ξ).le)
      _ = _ := by ac_rfl

/-- Two spare Japanese-bracket powers control the spatial L¹ norm of a
Fourier word. Its L¹ mass lies in time L² with the physical Fourier factor
raised to the word length in the slice estimate. -/
theorem fourierWord_slices_of_spatial_memLp {μ : Measure ℝ} [SFinite μ] {n : ℕ}
    {u : ℝ → Space → ℂ} (hu : Measurable (uncurry u))
    (h₂ : MemLp (fun z : ST ↦ λ₀ z.2 ^ (n + 2) • u z.1 z.2) 2 (μ.prod volume))
    (w : List (Fin 3)) (hw : w.length ≤ n) :
    (∀ᵐ s ∂μ, Integrable (spatialFourierWord w (u s)) ∧
      (∫ ξ, ‖spatialFourierWord w (u s) ξ‖) ≤
        (fourierL1Constant * ‖2 * (Real.pi : ℂ) * Complex.I‖ ^ w.length) *
          lpNorm (fun ξ ↦ λ₀ ξ ^ (n + 2) • u s ξ) 2 volume) ∧
    MemLp (fun s ↦ ∫ ξ, ‖spatialFourierWord w (u s) ξ‖) 2 μ := by
  have hj : Measurable (fun z : ST ↦ λ₀ z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hm := measurable_spatialFourierWord hu w
  obtain ⟨hs, ht, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod ((hj.pow_const (n + 2)).smul hu) h₂
  let c := ‖2 * (Real.pi : ℂ) * Complex.I‖ ^ w.length
  have hc : 0 ≤ c := pow_nonneg (norm_nonneg _) _
  have hb : ∀ᵐ s ∂μ, Integrable (spatialFourierWord w (u s)) ∧
      (∫ ξ, ‖spatialFourierWord w (u s) ξ‖) ≤
        (fourierL1Constant * c) * lpNorm (fun ξ ↦ λ₀ ξ ^ (n + 2) • u s ξ) 2 volume := by
    filter_upwards [hs] with s hs
    have hwmeas : Measurable (spatialFourierWord w (u s)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have hle (ξ : Space) : ‖λ₀ ξ ^ (2 : ℕ) • spatialFourierWord w (u s) ξ‖ ≤
        ‖c • (λ₀ ξ ^ (n + 2) • u s ξ)‖ := by
      have hp (k : ℕ) : 0 ≤ λ₀ ξ ^ k := pow_nonneg (japaneseBracket_pos ξ).le _
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hp 2),
        Real.norm_of_nonneg (hp (n + 2)), Real.norm_of_nonneg hc]
      calc
        _ ≤ λ₀ ξ ^ (2 : ℕ) * (c * (λ₀ ξ ^ w.length * ‖u s ξ‖)) :=
          mul_le_mul_of_nonneg_left (norm_spatialFourierWord_le_bracket w (u s) ξ) (hp 2)
        _ ≤ λ₀ ξ ^ (2 : ℕ) * (c * (λ₀ ξ ^ n * ‖u s ξ‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket ξ) hw)
              (norm_nonneg _)) hc) (hp 2)
        _ = _ := by rw [pow_add]; ac_rfl
    have hs' : MemLp (fun ξ ↦ λ₀ ξ ^ (2 : ℕ) • spatialFourierWord w (u s) ξ) 2 volume :=
      (hs.const_smul c).mono
        ((((lipschitzWith_japaneseBracket (E := Space)).continuous.pow 2).measurable.smul
          hwmeas).aestronglyMeasurable) (ae_of_all _ hle)
    obtain ⟨hi, hiB⟩ := integrable_fourier_of_memLp_japaneseBracket_sq_weighted hs'
    rw [Lp.norm_toLp, toReal_eLpNorm] at hiB
    refine ⟨hi, hiB.trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ fourierL1Constant_nonneg
    calc
      _ ≤ lpNorm (c • fun ξ : Space ↦ λ₀ ξ ^ (n + 2) • u s ξ) 2 volume := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        refine ENNReal.toReal_mono (hs.const_smul c).eLpNorm_ne_top
          (eLpNorm_mono_ae hs'.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_))
        simpa only [Pi.smul_apply] using hle ξ
      _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]
  refine ⟨hb, (ht.const_mul (fourierL1Constant * c)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [hb] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hs.2

/-- On the open time strip, a joint spatial Sobolev bound of order
(n+2) gives local integrability of jets through order (n) and the weak
spatial equations between successive jets. The domain may be any subset
of the strip. -/
theorem realSpatialJet_finite_weak_partials_of_spatial_memLp {a : ℝ} {n : ℕ}
    {u : ℝ → Space → ℂ} (hu : Measurable (uncurry u))
    (h₂ : MemLp (fun z : ST ↦ λ₀ z.2 ^ (n + 2) • u z.1 z.2) 2 (sourceTailMeasure a))
    {D : Set ST} (hD : D ⊆ Ioi a ×ˢ univ) :
    (∀ (i : Fin 3) (w : List (Fin 3)), (i :: w).length ≤ n →
      HasWeakSpacetimePartialOn D i.succ (realSpatialJet u w) (realSpatialJet u (i :: w))) ∧
    (∀ w : List (Fin 3), w.length ≤ n → LocallyIntegrableOn (realSpatialJet u w) D volume) := by
  have hslice (w : List (Fin 3)) (hw : w.length ≤ n) :=
    (fourierWord_slices_of_spatial_memLp (μ := ν[a]) hu h₂ w hw).1.mono fun _ hs ↦ hs.1
  have hmass (w : List (Fin 3)) (hw : w.length ≤ n) :
      LocallyIntegrableOn (fun s ↦ ∫ ξ, ‖spatialFourierWord w (u s) ξ‖) (Ioi a) volume := by
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
    intro J hJ hJc
    have : IsFiniteMeasure (volume.restrict J) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hJc.measure_lt_top⟩
    exact ((fourierWord_slices_of_spatial_memLp (μ := ν[a]) hu h₂ w hw).2.mono_measure
      (Measure.restrict_mono hJ le_rfl)).integrable (by norm_num)
  have hloc (w : List (Fin 3)) (hw : w.length ≤ n) :
      LocallyIntegrableOn (realSpatialJet u w) D volume :=
    (locallyIntegrableOn_re_fourierInv_slices isOpen_Ioi (measurable_spatialFourierWord hu w)
      (hmass w hw)).mono_set hD
  refine ⟨fun i w hiw ↦ ?_, hloc⟩
  have hw : w.length ≤ n := (Nat.le_succ w.length).trans hiw
  refine ⟨hloc w hw, hloc (i :: w) hiw, ?_⟩
  intro φ hφ hc hs
  have he : spacetimeBasisDirection i.succ = (0, EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    rw [spacetimeBasisDirection_succ, EuclideanSpace.basisFun_apply]
    rfl
  simpa only [realSpatialJet, spacetimeBasisPartial, he] using
    integral_re_fourierInv_word_mul_spacetime_fderiv isOpen_Ioi hu w i
      (hslice w hw) (hslice (i :: w) hiw) (hmass w hw) (hmass (i :: w) hiw)
      (hφ.of_le (by simp)) hc (hs.trans hD)

/-- On a common full-measure set of times, every pair of successive
spatial jets within the order bound is related by a classical coordinate
line derivative at every spatial point. -/
theorem realSpatialJet_finite_line_derivatives_of_spatial_memLp {a : ℝ} {n : ℕ}
    {u : ℝ → Space → ℂ} (hu : Measurable (uncurry u))
    (h₂ : MemLp (fun z : ST ↦ λ₀ z.2 ^ (n + 2) • u z.1 z.2) 2 (sourceTailMeasure a)) :
    ∀ᵐ s ∂ν[a], ∀ (i : Fin 3) (w : List (Fin 3)), (i :: w).length ≤ n →
      ∀ x : Space, HasLineDerivAt ℝ (fun y ↦ realSpatialJet u w (s, y))
        (realSpatialJet u (i :: w) (s, x)) x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  have hs : ∀ᵐ s ∂ν[a], ∀ w : List (Fin 3), w.length ≤ n → Integrable (spatialFourierWord w (u s)) :=
    ae_all_iff.mpr fun w ↦ by
      by_cases hw : w.length ≤ n
      · exact (fourierWord_slices_of_spatial_memLp (μ := ν[a]) hu h₂ w hw).1.mono
          fun _ hs _ ↦ hs.1
      · exact ae_of_all _ fun _ h ↦ (hw h).elim
  filter_upwards [hs] with s hs
  intro i w hiw x
  have hw : w.length ≤ n := (Nat.le_succ w.length).trans hiw
  have hd := hasLineDerivAt_fourierInv_spatialFourierWord (u s) w i x (hs w hw) (hs (i :: w) hiw)
  rw [HasLineDerivAt] at hd ⊢
  simpa only [realSpatialJet, Complex.reCLM_apply, Function.comp_def] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd

section Selection

variable {a t₀ h δ C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    (ha₀ : t₀ ≤ a) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels s, 0 ≤ Δ i s) (F : Lp ℂ 2 (sourceTailMeasure a))

include ha₀ hh hh₁ hδ ha hΔ

/-- For every source, the displacement Fourier words through length two and
velocity Fourier words through length one are integrable on almost every
slice. Their spatial L¹ masses are square integrable in time. -/
theorem GraphRegularSelection.graphJoin_finite_fourier_slices :
    (∀ w : List (Fin 3), w.length ≤ 2 →
      (∀ᵐ s ∂ν[a], Integrable (spatialFourierWord w (sel.q a F s))) ∧
      MemLp (fun s ↦ ∫ ξ, ‖spatialFourierWord w (sel.q a F s) ξ‖) 2 ν[a]) ∧
    (∀ w : List (Fin 3), w.length ≤ 1 →
      (∀ᵐ s ∂ν[a], Integrable (spatialFourierWord w (sel.q' a F s))) ∧
      MemLp (fun s ↦ ∫ ξ, ‖spatialFourierWord w (sel.q' a F s) ξ‖) 2 ν[a]) := by
  obtain ⟨hq, hdq⟩ := sel.graphJoin_spatial_memLp ha₀ hh hh₁ hδ ha hΔ F
  constructor
  · intro w hw
    obtain ⟨hs, ht⟩ := fourierWord_slices_of_spatial_memLp (μ := ν[a])
      (sel.measurable_q a ha₀ F) hq w hw
    exact ⟨hs.mono fun _ h ↦ h.1, ht⟩
  · intro w hw
    obtain ⟨hs, ht⟩ := fourierWord_slices_of_spatial_memLp (μ := ν[a])
      (sel.measurable_q' a ha₀ F) hdq w hw
    exact ⟨hs.mono fun _ h ↦ h.1, ht⟩

/-- For every source, the selected displacement and velocity have locally
integrable real jets through orders two and one, with the corresponding
weak spatial partials on any subset of the open time strip. -/
theorem GraphRegularSelection.graphJoin_finite_spatial_partials
    {D : Set ST} (hD : D ⊆ Ioi a ×ˢ univ) :
    (∀ (i : Fin 3) (w : List (Fin 3)), w.length < 2 →
      HasWeakSpacetimePartialOn D i.succ (realSpatialJet (sel.q a F) w)
        (realSpatialJet (sel.q a F) (i :: w))) ∧
    (∀ i : Fin 3, HasWeakSpacetimePartialOn D i.succ (realSpatialJet (sel.q' a F) [])
      (realSpatialJet (sel.q' a F) [i])) ∧
    (∀ w : List (Fin 3), w.length ≤ 2 → LocallyIntegrableOn (realSpatialJet (sel.q a F) w) D volume) ∧
    (∀ w : List (Fin 3), w.length ≤ 1 → LocallyIntegrableOn (realSpatialJet (sel.q' a F) w) D volume) := by
  obtain ⟨hq, hdq⟩ := sel.graphJoin_spatial_memLp ha₀ hh hh₁ hδ ha hΔ F
  obtain ⟨hp, hl⟩ := realSpatialJet_finite_weak_partials_of_spatial_memLp
    (n := 2) (sel.measurable_q a ha₀ F) hq hD
  obtain ⟨hp', hl'⟩ := realSpatialJet_finite_weak_partials_of_spatial_memLp
    (n := 1) (sel.measurable_q' a ha₀ F) hdq hD
  exact ⟨fun i w hw ↦ hp i w hw, fun i ↦ hp' i [] (Nat.le_refl 1), hl, hl'⟩

/-- For every source, at almost every time the classical coordinate
derivatives of the physical displacement and velocity realize their
Fourier jets through orders two and one, respectively. -/
theorem GraphRegularSelection.graphJoin_finite_spatial_line_derivatives :
    ∀ᵐ s ∂ν[a],
    (∀ (i : Fin 3) (w : List (Fin 3)), w.length < 2 → ∀ x : Space,
      HasLineDerivAt ℝ (fun y ↦ realSpatialJet (sel.q a F) w (s, y))
        (realSpatialJet (sel.q a F) (i :: w) (s, x)) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) ∧
    (∀ (i : Fin 3) (x : Space), HasLineDerivAt ℝ (fun y ↦ realSpatialJet (sel.q' a F) [] (s, y))
      (realSpatialJet (sel.q' a F) [i] (s, x)) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  obtain ⟨hq, hdq⟩ := sel.graphJoin_spatial_memLp ha₀ hh hh₁ hδ ha hΔ F
  filter_upwards [realSpatialJet_finite_line_derivatives_of_spatial_memLp (n := 2)
    (sel.measurable_q a ha₀ F) hq, realSpatialJet_finite_line_derivatives_of_spatial_memLp
    (n := 1) (sel.measurable_q' a ha₀ F) hdq] with s hs hs'
  exact ⟨fun i w hw ↦ hs i w hw, fun i ↦ hs' i [] (Nat.le_refl 1)⟩

end Selection

end NLW
