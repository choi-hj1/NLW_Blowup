module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.TerminalAlgebra
public import NLW.Scalar.FieldWeight

import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalProduct
import NLW.Scalar.WeylBound
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Terminal iteration and local Sobolev bounds

The fixed selected field gains one spatial order at a time from its projected
source. The resulting estimates give the local Fourier regularity of the sum
of the localized terminal component and the regularized component.
-/

public section

namespace NLW

open Filter FourierTransform Function MeasureTheory Set
open scoped FourierTransform

local notation "ST" => ℝ × Space
local notation "tailMeasure" => (fun b : ℝ ↦ Measure.prod (Measure.restrict volume (Ioi b)) (volume : Measure Space))
local notation "D" => (fun (H : ℝ → ℝ) n b u ↦ scalarTailDecay H japaneseBracket n b volume u)

private theorem source_scale_continuous (h δ : ℝ) :
    Continuous (sourceScheduleScale h δ) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem source_scale_positive {h : ℝ} (hh : 0 < h) (δ a : ℝ) :
    0 < sourceScheduleScale h δ a :=
  mul_pos hh (Real.exp_pos _)

/-- A bounded measurable real Fourier multiplier preserves each terminal order. -/
theorem scalarTailDecay.bounded_fourier_multiplier
    {H : ℝ → ℝ} {b : ℝ} {n : ℕ} {u : ST → ℂ}
    (hu : D H n b u) (hH : Measurable H) (hH₀ : ∀ a, 0 < H a)
    {Q : ST → ℝ} (hQ : Measurable Q) {B : ℝ}
    (hB : ∀ᵐ x ∂tailMeasure b, ‖Q x‖ ≤ B) :
    D H n b (fun x ↦ Q x • u x) :=
  hu.smul_of_norm_le_inv_rpow hH hH₀ hQ.aestronglyMeasurable
    (N := 0) le_rfl (by simpa only [neg_zero, Real.rpow_zero, mul_one] using hB)

private theorem tail_sub {H : ℝ → ℝ} {b : ℝ} {n : ℕ} {u v : ST → ℂ}
    (hu : D H n b u) (hv : D H n b v) : D H n b (fun x ↦ u x - v x) :=
  fun m hm ↦ by
    convert (hu m hm).sub (hv m hm) using 1
    funext x
    exact smul_sub ..

/-- The projected corrected source has the common terminal order of the
projected forcing and the two unprojected error terms. -/
theorem scalar_tail_decay_projected_corrected_source
    {H : ℝ → ℝ} {b : ℝ} {n : ℕ} {F F' comm pot : ST → ℂ}
    {Q : ST → ℝ} (hQ : Measurable Q) {B : ℝ}
    (hB : ∀ᵐ x ∂tailMeasure b, ‖Q x‖ ≤ B)
    (hH : Measurable H) (hH₀ : ∀ a, 0 < H a)
    (hF' : F' =ᵐ[tailMeasure b] fun x ↦ F x - comm x - pot x)
    (hF : D H n b (fun x ↦ Q x • F x))
    (hcomm : D H n b comm) (hpot : D H n b pot) :
    D H n b (fun x ↦ Q x • F' x) := by
  have hc := hcomm.bounded_fourier_multiplier hH hH₀ hQ hB
  have hp := hpot.bounded_fourier_multiplier hH hH₀ hQ hB
  apply (tail_sub (tail_sub hF hc) hp).congr
  filter_upwards [hF'] with x hx
  rw [hx, smul_sub, smul_sub]

/-- The terminal estimate and the conditional projected source estimate give
all terminal orders for the same selected field and velocity. Orders below
the initial pair follow by dropping spatial weights. -/
theorem scalar_terminal_tail_decay_all_orders
    {h δ γ b : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 0 < Real.log (sourceScheduleScale h δ b)⁻¹)
    {z dz F F' comm pot : ST → ℂ} (hz : Measurable z) (hdz : Measurable dz)
    (hz₄ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A t 0 x.1 *
      d4 (sourceScheduleScale h δ x.1) (japaneseBracket x.2)) • z x)
      2 (tailMeasure b))
    (hdz₃ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A t 0 x.1 *
      (d4 (sourceScheduleScale h δ x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹)) • dz x)
      2 (tailMeasure b))
    {Q : ST → ℝ} (hQ : Measurable Q) {B : ℝ}
    (hB : ∀ᵐ x ∂tailMeasure b, ‖Q x‖ ≤ B)
    (hF' : F' =ᵐ[tailMeasure b] fun x ↦ F x - comm x - pot x)
    (hF : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b z →
      D (sourceScheduleScale h δ) n b (fun x ↦ Q x • F x))
    (hcomm : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b comm)
    (hpot : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b pot)
    (hgain : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b (fun x ↦ Q x • F' x) →
      D (sourceScheduleScale h δ) (n + 1) b z ∧ D (sourceScheduleScale h δ) n b dz) :
    ∀ n : ℕ, D (sourceScheduleScale h δ) n b z ∧ D (sourceScheduleScale h δ) (n - 1) b dz := by
  let H := sourceScheduleScale h δ
  have hj : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hbase : D H 4 b z ∧ D H 3 b dz :=
    scalar_terminal_tail_decay hh hδ ht hA hb hj japaneseBracket_pos hz hdz hz₄ hdz₃
  have hall (k : ℕ) : D H (k + 4) b z ∧ D H (k + 3) b dz := by
    induction k with
    | zero => exact hbase
    | succ k ih =>
      have hk : 4 ≤ k + 4 := Nat.le_add_left 4 k
      have hs := scalar_tail_decay_projected_corrected_source hQ hB
        (source_scale_continuous h δ).measurable (source_scale_positive hh δ)
        hF' (hF _ hk ih.1) (hcomm _ hk) (hpot _ hk)
      simpa only [Nat.succ_add, Nat.add_succ] using hgain _ hk hs
  intro n
  obtain ⟨hn, hd⟩ := hall n
  exact ⟨hn.mono_order hj one_le_japaneseBracket (Nat.le_add_right n 4),
    hd.mono_order hj one_le_japaneseBracket ((Nat.sub_le n 1).trans (Nat.le_add_right n 3))⟩

/-- A terminal tail yields an unweighted spatial Sobolev bound on each
compact time set contained in the tail. -/
theorem scalarTailDecay.memLp_on_compact_time
    {H : ℝ → ℝ} {b : ℝ} {n : ℕ} {u : ST → ℂ}
    (hu : D H n b u) (hH : Continuous H) (hH₀ : ∀ a, 0 < H a)
    {K : Set ℝ} (hKb : K ⊆ Ioi b) (hK : IsCompact K) :
    MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n • u x) 2
      ((volume.restrict K).prod volume) := by
  have hw := (hu 1 zero_lt_one).mono_measure
    (Measure.prod_mono (Measure.restrict_mono hKb le_rfl) le_rfl)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hH.continuousOn
  have heq (x : ST) :
      H x.1 • ((H x.1 ^ (-(1 : ℝ)) * japaneseBracket x.2 ^ n) • u x) =
        japaneseBracket x.2 ^ n • u x := by
    rw [smul_smul, ← mul_assoc, Real.rpow_neg_one, mul_inv_cancel₀ (hH₀ x.1).ne', one_mul]
  refine hw.of_le_mul (c := M)
    (((hH.measurable.comp measurable_fst).aestronglyMeasurable.smul
      hw.aestronglyMeasurable).congr (ae_of_all _ heq)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) hK.isClosed.measurableSet)] with x hx
  rw [← heq x, norm_smul, Real.norm_of_nonneg (hH₀ x.1).le]
  exact mul_le_mul_of_nonneg_right (hM (mem_image_of_mem H hx)) (norm_nonneg _)


/-- Fourier convolution in the spatial variable by the transform of a fixed
Schwartz cutoff. -/
@[expose] noncomputable def scalarSpatialCutoffFourier (χ : SchwartzMap Space ℂ)
    (u : ST → ℂ) (a : ℝ) (ξ : Space) : ℂ :=
  complexConvolution (𝓕 χ : SchwartzMap Space ℂ) (fun η ↦ u (a, η)) ξ

/-- The localized Fourier profile is jointly measurable. -/
theorem measurable_scalarSpatialCutoffFourier (χ : SchwartzMap Space ℂ)
    {u : ST → ℂ} (hu : Measurable u) :
    Measurable (uncurry (scalarSpatialCutoffFourier χ u)) := by
  let c : SchwartzMap Space ℂ := 𝓕 χ
  have hc : Measurable (fun p : ST × Space ↦ c p.2) :=
    c.continuous.measurable.comp measurable_snd
  have hz : Measurable (fun p : ST × Space ↦ u (p.1.1, p.1.2 - p.2)) :=
    hu.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.sub measurable_snd))
  exact (hc.mul hz).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable

private theorem integrable_schwartz_bracket_moment (c : SchwartzMap Space ℂ) (n : ℕ) :
    Integrable (fun ξ ↦ ‖c ξ‖ * (2 * japaneseBracket ξ) ^ (n : ℝ)) := by
  have h := ((c.integrable.norm).add (c.integrable_pow_mul volume n)).const_mul (4 ^ n : ℝ)
  refine h.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact (c.continuous.measurable.norm.mul
      ((lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2).pow_const
        (n : ℝ))).aestronglyMeasurable
  have hb : japaneseBracket ξ ≤ 2 * max 1 ‖ξ‖ := by
    rw [japaneseBracket, Real.sqrt_le_left (by positivity)]
    have h₁ : 1 ≤ max 1 ‖ξ‖ := le_max_left _ _
    have h₂ : ‖ξ‖ ≤ max 1 ‖ξ‖ := le_max_right _ _
    have hp := pow_le_pow_left₀ (norm_nonneg ξ) h₂ 2
    nlinarith only [hp, h₁, sq_nonneg (max 1 ‖ξ‖ - 1)]
  have hbr : 0 ≤ 2 * japaneseBracket ξ := mul_nonneg (by norm_num) (japaneseBracket_pos ξ).le
  rw [Real.rpow_natCast, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hbr _))]
  calc
    _ ≤ ‖c ξ‖ * (2 * (2 * max 1 ‖ξ‖)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbr (mul_le_mul_of_nonneg_left hb (by norm_num)) n)
        (norm_nonneg _)
    _ = (4 : ℝ) ^ n * (max 1 ‖ξ‖ ^ n * ‖c ξ‖) := by
      rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, mul_pow]
      ring
    _ ≤ (4 : ℝ) ^ n * (‖c ξ‖ + ‖ξ‖ ^ n * ‖c ξ‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hx : ‖ξ‖ ≤ 1
      · rw [max_eq_left hx, one_pow, one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · rw [max_eq_right (le_of_not_ge hx)]
        exact le_add_of_nonneg_left (norm_nonneg _)

/-- Multiplication by a fixed Schwartz cutoff preserves the spatial Sobolev
order in a joint time-space Fourier estimate. -/
theorem memLp_scalarSpatialCutoffFourier
    {μ : Measure ℝ} [SFinite μ] (χ : SchwartzMap Space ℂ)
    {u : ST → ℂ} (hu : Measurable u) (n : ℕ)
    (h : MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n • u x) 2 (μ.prod volume)) :
    MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n • scalarSpatialCutoffFourier χ u x.1 x.2)
      2 (μ.prod volume) := by
  let c : SchwartzMap Space ℂ := 𝓕 χ
  let C := ∫ ξ, ‖c ξ‖ * (2 * japaneseBracket ξ) ^ (n : ℝ)
  have hweight : Measurable (fun x : ST ↦ japaneseBracket x.2 ^ n) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const n
  have hm : Measurable
      (fun x : ST ↦ japaneseBracket x.2 ^ n • scalarSpatialCutoffFourier χ u x.1 x.2) :=
    hweight.smul (measurable_scalarSpatialCutoffFourier χ hu)
  have hmeas : Measurable (fun x : ST ↦ japaneseBracket x.2 ^ n • u x) :=
    hweight.smul hu
  obtain ⟨hs, ht⟩ := (memLp_two_prod_iff_slice hmeas).mp h
  have hslice : ∀ᵐ a ∂μ,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ n • scalarSpatialCutoffFourier χ u a ξ) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ n • scalarSpatialCutoffFourier χ u a ξ) 2 volume ≤
        C * lpNorm (fun ξ ↦ japaneseBracket ξ ^ n • u (a, ξ)) 2 volume := by
    filter_upwards [hs] with a ha
    have hmoment := integrable_schwartz_bracket_moment c n
    have hc : Measurable (fun q : Space × Space ↦ c q.1) :=
      c.continuous.measurable.comp measurable_fst
    have hw := memLp_weylShiftIntegral (μ := volume) (q := fun ξ _ ↦ c ξ)
      (A := fun ξ ↦ ‖c ξ‖) (v := fun ξ ↦ u (a, ξ)) (n : ℝ) 0 hc
      (ae_of_all _ fun _ _ ↦ by rw [Real.rpow_zero, mul_one])
      (by simpa only [sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_zero, add_zero]
        using hmoment)
      (by simpa only [Real.rpow_natCast] using ha)
    simpa only [sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_zero, add_zero,
      Real.rpow_natCast, scalarSpatialCutoffFourier, complexConvolution, weylShiftIntegral, C]
      using hw.2
  refine (memLp_two_prod_iff_slice hm).mpr ⟨hslice.mono fun _ ha ↦ ha.1, ?_⟩
  refine ht.of_le_mul (c := C) (measurable_lpNorm_slice hm 2).aestronglyMeasurable ?_
  filter_upwards [hslice] with a ha
  simpa only [Real.norm_of_nonneg lpNorm_nonneg] using ha.2

/-- On each time slice with integrable Fourier data, the localized Fourier
profile represents multiplication by the physical cutoff. -/
theorem fourierInv_scalarSpatialCutoffFourier
    (χ : SchwartzMap Space ℂ) {u : ST → ℂ} {a : ℝ}
    (hu : Integrable (fun ξ ↦ u (a, ξ))) (x : Space) :
    𝓕⁻ (scalarSpatialCutoffFourier χ u a) x =
      χ x * 𝓕⁻ (fun ξ ↦ u (a, ξ)) x := by
  let c : SchwartzMap Space ℂ := 𝓕 χ
  have hχ : (𝓕⁻ (c : Space → ℂ)) x = χ x := by
    rw [← SchwartzMap.fourierInv_coe, show c = 𝓕 χ from rfl, fourierInv_fourier_eq]
  change 𝓕⁻ (complexConvolution (c : Space → ℂ) (fun ξ ↦ u (a, ξ))) x = _
  rw [fourierInv_complexConvolution c.integrable hu, hχ]

/-- The sum of the localized terminal and regularized Fourier components
supplies both local Sobolev inputs of the graph weak closure, on every compact
time slab and at every spatial order. The regularized profiles already
include their spatial cutoff. -/
theorem scalar_terminal_graph_sobolev
    {H : ℝ → ℝ} {b : ℝ} {z dz : ST → ℂ} (hz : Measurable z) (hdz : Measurable dz)
    (hH : Continuous H) (hH₀ : ∀ a, 0 < H a)
    (htail : ∀ n : ℕ, D H n b z ∧ D H (n - 1) b dz)
    (χ : SchwartzMap Space ℂ) {w dw : ℝ → Space → ℂ}
    (hw : ∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi b → IsCompact K →
      MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n • w x.1 x.2) 2
        ((volume.restrict K).prod volume))
    (hdw : ∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi b → IsCompact K →
      MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n • dw x.1 x.2) 2
        ((volume.restrict K).prod volume)) :
    (∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi b → IsCompact K →
      MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n •
        (w x.1 x.2 + scalarSpatialCutoffFourier χ z x.1 x.2)) 2
        ((volume.restrict K).prod volume)) ∧
    (∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi b → IsCompact K →
      MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n •
        (dw x.1 x.2 + scalarSpatialCutoffFourier χ dz x.1 x.2)) 2
        ((volume.restrict K).prod volume)) := by
  constructor
  · intro n K hKb hK
    have ht := (htail n).1.memLp_on_compact_time hH hH₀ hKb hK
    convert (hw n K hKb hK).add (memLp_scalarSpatialCutoffFourier χ hz n ht) using 1
    funext x
    exact smul_add ..
  · intro n K hKb hK
    have ht := (htail (n + 1)).2.memLp_on_compact_time hH hH₀ hKb hK
    convert (hdw n K hKb hK).add (memLp_scalarSpatialCutoffFourier χ hdz n ht) using 1
    funext x
    exact smul_add ..

/-- The terminal estimate, the three source bounds and backward gain supply
both graph Sobolev inputs for the selected sum, with the localized regularized
component contributing its own local bounds. -/
theorem scalar_terminal_graph_sobolev_of_backward_gain
    {h δ γ b : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 0 < Real.log (sourceScheduleScale h δ b)⁻¹)
    {z dz F F' comm pot : ST → ℂ} (hz : Measurable z) (hdz : Measurable dz)
    (hz₄ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A t 0 x.1 *
      d4 (sourceScheduleScale h δ x.1) (japaneseBracket x.2)) • z x)
      2 (tailMeasure b))
    (hdz₃ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A t 0 x.1 *
      (d4 (sourceScheduleScale h δ x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹)) • dz x)
      2 (tailMeasure b))
    {Q : ST → ℝ} (hQ : Measurable Q) {B : ℝ}
    (hB : ∀ᵐ x ∂tailMeasure b, ‖Q x‖ ≤ B)
    (hF' : F' =ᵐ[tailMeasure b] fun x ↦ F x - comm x - pot x)
    (hF : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b z →
      D (sourceScheduleScale h δ) n b (fun x ↦ Q x • F x))
    (hcomm : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b comm)
    (hpot : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b pot)
    (hgain : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b (fun x ↦ Q x • F' x) →
      D (sourceScheduleScale h δ) (n + 1) b z ∧ D (sourceScheduleScale h δ) n b dz)
    (χ : SchwartzMap Space ℂ) {w dw : ℝ → Space → ℂ}
    (hw : ∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi b → IsCompact K →
      MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n • w x.1 x.2) 2
        ((volume.restrict K).prod volume))
    (hdw : ∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi b → IsCompact K →
      MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n • dw x.1 x.2) 2
        ((volume.restrict K).prod volume)) :
    (∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi b → IsCompact K →
      MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n •
        (w x.1 x.2 + scalarSpatialCutoffFourier χ z x.1 x.2)) 2
        ((volume.restrict K).prod volume)) ∧
    (∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi b → IsCompact K →
      MemLp (fun x : ST ↦ japaneseBracket x.2 ^ n •
        (dw x.1 x.2 + scalarSpatialCutoffFourier χ dz x.1 x.2)) 2
        ((volume.restrict K).prod volume)) := by
  have htail :=
    scalar_terminal_tail_decay_all_orders hh hδ ht hA hb hz hdz hz₄ hdz₃ hQ hB hF' hF hcomm hpot hgain
  exact scalar_terminal_graph_sobolev hz hdz (source_scale_continuous h δ)
    (source_scale_positive hh δ) htail χ hw hdw

end NLW
