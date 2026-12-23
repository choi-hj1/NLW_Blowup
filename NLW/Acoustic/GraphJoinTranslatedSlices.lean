module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.JoinLowField
public import NLW.Scalar.JoinWaveSymbols

import NLW.Acoustic.GraphJoinBranches
import NLW.Scalar.BackwardWaveDensity
import NLW.Scalar.JoinErrorReal
import NLW.Scalar.JoinBackwardOutputs
import NLW.Scalar.JoinedErrorWeights
import Mathlib.Tactic.Positivity

/-! # Translated Fourier slices of the graph join

The localized low symbols and the decoded complementary weights give spatial
L² slices for each term before convolution by the outer cutoff.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "λ₀" => japaneseBracket

private theorem ae_memLp_two_spatial_slice {μ : Measure ℝ} [SFinite μ] {f : ST → ℂ}
    (hf : MemLp f 2 (μ.prod volume)) :
    ∀ᵐ s ∂μ, MemLp (fun ξ ↦ f (s, ξ)) 2 volume := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with s hm hs
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hs

private theorem ae_memLp_two_spatial_slice_of_compact {a : ℝ} {f : ST → ℂ}
    (hf : ∀ J : Set ℝ, J ⊆ Ioi a → IsCompact J →
      MemLp f 2 ((volume.restrict J).prod volume)) :
    ∀ᵐ s ∂ν[a], MemLp (fun ξ ↦ f (s, ξ)) 2 volume := by
  let J (n : ℕ × ℕ) := Icc (a + 1 / ((n.1 : ℝ) + 1)) (n.2 : ℝ)
  have hsub (n : ℕ × ℕ) : J n ⊆ Ioi a := by
    intro s hs
    exact (lt_add_of_pos_right a (by positivity)).trans_le hs.1
  have hcover : (⋃ n, J n) = Ioi a := by
    apply Subset.antisymm (iUnion_subset hsub)
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
    obtain ⟨m, hm⟩ := exists_nat_ge s
    exact mem_iUnion.mpr ⟨(n, m), ⟨(lt_sub_iff_add_lt'.mp hn).le, hm⟩⟩
  rw [← hcover]
  exact (ae_restrict_iUnion_iff _ _).mpr fun n ↦
    ae_memLp_two_spatial_slice (hf (J n) (hsub n) isCompact_Icc)

/-- A spatial L² slice can be convolved with the Fourier transform of a
Schwartz cutoff at every translated frequency. The resulting property holds
almost everywhere for the tail product measure. -/
theorem ae_integrable_translated_fourier_cutoff {a : ℝ} (ψ : 𝓢(Space, ℂ))
    {u : ST → ℂ} (hu : ∀ᵐ s ∂ν[a], MemLp (fun ξ ↦ u (s, ξ)) 2 volume) :
    ∀ᵐ x ∂sourceTailMeasure a,
      Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (x.1, x.2 - y)) := by
  have hs : ∀ᵐ s ∂ν[a], ∀ ξ : Space,
      Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (s, ξ - y)) := by
    filter_upwards [hu] with s hs
    have hψ := (𝓕 ψ : 𝓢(Space, ℂ)).memLp 2 two_ne_zero volume
    exact ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℂ ℂ) hψ hs
  rw [sourceTailMeasure]
  exact (Measure.quasiMeasurePreserving_fst.ae hs).mono fun x hx ↦ hx x.2

private theorem memLp_two_join_symbol_mul {m f : Space → ℂ} {r : Space → ℝ} {D : ℝ}
    (hm : Measurable m) (hf : Measurable f) (hr : ∀ ξ, 0 ≤ r ξ)
    (hbound : ∀ ξ, ‖m ξ‖ ≤ D * r ξ)
    (hLp : MemLp (fun ξ ↦ r ξ • f ξ) 2 volume) :
    MemLp (fun ξ ↦ m ξ * f ξ) 2 volume := by
  refine hLp.of_le_mul (c := D) (hm.mul hf).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (hr ξ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound ξ) (norm_nonneg _)

private theorem ae_memLp_two_decoded_slices {a h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hlog : Real.log h / δ < a)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (y : Lp ℂ 2 (backwardSourceMeasure a) × Lp ℂ 2 (backwardSourceMeasure a)) :
    let U := backwardWaveWeight h δ γ A t
    ∀ᵐ s ∂ν[a], MemLp (fun ξ ↦ backwardDecode U 0 y.1 (s, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ backwardDecode U 1 y.2 (s, ξ)) 2 volume := by
  intro U
  have hweight (j : ℤ) : Measurable (U j) := measurable_backwardWaveWeight ht hA j
  have hmeas (j : ℤ) (v : Lp ℂ 2 (backwardSourceMeasure a)) :
      Measurable (backwardDecode U j v) :=
    (measurable_backwardTotalWeight (loss := j) fun i _ ↦ hweight i.2).inv.smul
      (Lp.stronglyMeasurable v).measurable
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure
    (γ := γ) (A := A) (t := t) hh hδ hlog
  obtain ⟨hz, hdz, _⟩ := backwardDecode_d4_memLp_and_lpNorm_le (fun i _ ↦ hweight i.2) hpos y
  have htoProduct {f : ST → ℂ} (hf : MemLp f 2 (backwardSourceMeasure a)) :
      MemLp f 2 (ν[a].prod volume) := by
    rw [← sourceTailMeasure, ← backwardSourceMeasure_eq_sourceTailMeasure]
    exact hf
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_memLp_two_spatial_slice (htoProduct hz), ae_memLp_two_spatial_slice (htoProduct hdz)]
    with s (hs : s ∈ Ioi a) hzs hdzs
  have hUs : 0 < U 0 s := backwardWaveWeight_pos hh hδ (hlog.trans hs)
  have hH : 0 < sourceScheduleScale h δ s := mul_pos hh (Real.exp_pos _)
  have harg : Measurable (fun ξ : Space ↦ (s, ξ)) := measurable_const.prodMk measurable_id
  have hremove {v : Space → ℂ} {c : ℝ} {r : Space → ℝ}
      (hv : Measurable v) (hc : 0 < c) (hr : ∀ ξ, c ≤ r ξ)
      (hLp : MemLp (fun ξ ↦ (U 0 s * r ξ) • v ξ) 2 volume) : MemLp v 2 volume := by
    have hspos := mul_pos hUs hc
    refine hLp.of_le_mul (c := (U 0 s * c)⁻¹) hv.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have hle := mul_le_mul_of_nonneg_left (hr ξ) hUs.le
    rw [norm_smul, Real.norm_of_nonneg (hspos.le.trans hle), ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) ((le_inv_mul_iff₀ hspos).2 (by simpa using hle))
  constructor
  · refine hremove ((hmeas 0 y.1).comp harg) zero_lt_one (fun ξ ↦ ?_) hzs
    exact le_add_of_nonneg_right (by positivity)
  · refine hremove ((hmeas 1 y.2).comp harg) (pow_pos hH 20) (fun ξ ↦ ?_) hdzs
    apply (le_mul_inv_iff₀ (japaneseBracket_pos ξ)).2
    calc
      sourceScheduleScale h δ s ^ 20 * λ₀ ξ ≤ sourceScheduleScale h δ s ^ 20 * λ₀ ξ ^ 4 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hH.le _)
        rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
        exact le_mul_of_one_le_left (japaneseBracket_pos ξ).le
          (one_le_pow₀ (one_le_japaneseBracket ξ))
      _ = (sourceScheduleScale h δ s ^ 5 * λ₀ ξ) ^ 4 := by rw [mul_pow, ← pow_mul]
      _ ≤ d4 (sourceScheduleScale h δ s) (λ₀ ξ) := le_add_of_nonneg_left zero_le_one

/-- The five exact branch representatives used in the graph cutoff have
integrable translated convolution integrands almost everywhere on the
source tail. The terminal pair is the backward decode of any two encoded
outputs, in particular the pair evaluated at the corrected source. -/
theorem graphJoin_ae_integrable_translated_slices
    {a h δ Cb : ℝ} {A t K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 < δ) (ha : 0 ≤ a) (hC : 0 ≤ Cb)
    (hcap : ∀ i s, A i - Real.sqrt (A i) ≤ s →
      K i ≤ Real.log (sourceScheduleScale h δ s)⁻¹ ^ (1 / 16 : ℝ))
    (hlog : Real.log h / δ < a)
    (ψ ρ : 𝓢(Space, ℂ)) (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (symbols : JoinWaveTailSymbolBounds ρ h δ a)
    {w dw : ST → ℂ} (hwm : Measurable w) (hdwm : Measurable dw)
    (hw : MemLp (sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb) 0 w)
      2 (sourceTailMeasure a))
    (hdw : MemLp (sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb) 1 dw)
      2 (sourceTailMeasure a))
    (y : Lp ℂ 2 (backwardSourceMeasure a) × Lp ℂ 2 (backwardSourceMeasure a)) :
    let U := backwardWaveWeight h δ (100 * δ) A t
    let z := backwardDecode U 0 y.1
    let dz := backwardDecode U 1 y.2
    ∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w x),
        (fun x ↦ joinLowSymbol ρ h δ x * dw x),
        (fun x ↦ joinLowSymbolDt ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
      ∀ᵐ x ∂sourceTailMeasure a,
        Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (x.1, x.2 - y)) := by
  intro U z dz
  obtain ⟨hw₂, _, hdwloc⟩ := graphJoin_low_integrability hs ht hh hδ ha hC hcap hwm hdwm hw hdw
  rw [sourceTailMeasure] at hw₂
  have hdecoded := ae_memLp_two_decoded_slices (γ := 100 * δ) hh hδ hlog ht
    (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) y
  obtain ⟨D₀, _, h₀⟩ := symbols.localized_bound 0
  obtain ⟨D₁, _, h₁⟩ := symbols.localized_bound 1
  obtain ⟨Dt, _, hdt⟩ := symbols.localized_dt_bound 0
  have hslices : ∀ᵐ s ∂ν[a], ∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w x),
      (fun x ↦ joinLowSymbol ρ h δ x * dw x),
      (fun x ↦ joinLowSymbolDt ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
      MemLp (fun ξ ↦ u (s, ξ)) 2 volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_memLp_two_spatial_slice hw₂,
      ae_memLp_two_spatial_slice_of_compact hdwloc, hdecoded]
      with s (hs' : s ∈ Ioi a) hws hdws hzds
    have hp (ξ : Space) : joinLowSymbol ρ h δ (s, ξ) =
        ((joinSymbol h δ (s, ξ) + (joinError ρ h δ s ξ).re : ℝ) : ℂ) := by
      rw [joinLowSymbol, Complex.ofReal_add, ofReal_re_joinError hρeven hρreal]
    have hpt (ξ : Space) : joinLowSymbolDt ρ h δ (s, ξ) =
        ((symbols.cutoffDt (s, ξ) + symbols.errorDt (s, ξ) : ℝ) : ℂ) := by
      have hr := ofReal_re_iteratedDeriv_joinError (h := h) (δ := δ) (a := s)
        hρeven hρreal 1 ξ
      simp only [iteratedDeriv_one] at hr
      rw [joinLowSymbolDt, Complex.ofReal_add, symbols.cutoffDt_eq (s, ξ) hs',
        symbols.errorDt_eq (s, ξ) hs', hr]
    have harg : Measurable (fun ξ : Space ↦ (s, ξ)) := measurable_const.prodMk measurable_id
    have hpM : Measurable (fun ξ ↦ joinLowSymbol ρ h δ (s, ξ)) :=
      ((Complex.continuous_ofReal.measurable.comp (measurable_joinSymbol h δ)).add
        (measurable_joinError ρ h δ)).comp harg
    have hptM : Measurable (fun ξ ↦ joinLowSymbolDt ρ h δ (s, ξ)) := by
      simp_rw [hpt]
      exact Complex.continuous_ofReal.measurable.comp
        ((symbols.measurable_cutoffDt.add symbols.measurable_errorDt).comp harg)
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · refine memLp_two_join_symbol_mul (r := fun _ ↦ 1) (D := D₀)
        hpM (hwm.comp harg) (fun _ ↦ zero_le_one) (fun ξ ↦ ?_) (by simpa using hws)
      rw [hp, Complex.norm_real]
      simpa using h₀ (s, ξ) hs'
    · refine memLp_two_join_symbol_mul (D := D₁ * sourceScheduleScale h δ s ^ (-(5 * (1 : ℝ))))
        hpM (hdwm.comp harg) (fun ξ ↦ inv_nonneg.mpr (japaneseBracket_pos ξ).le)
        (fun ξ ↦ ?_) hdws
      rw [hp, Complex.norm_real]
      simpa only [pow_one, Nat.cast_one] using h₁ (s, ξ) hs'
    · refine memLp_two_join_symbol_mul (r := fun _ ↦ 1) (D := Dt)
        hptM (hwm.comp harg) (fun _ ↦ zero_le_one) (fun ξ ↦ ?_) (by simpa using hws)
      rw [hpt, Complex.norm_real]
      simpa using hdt (s, ξ) hs'
    · exact hzds.1
    · exact hzds.2
  exact fun u hu ↦ ae_integrable_translated_fourier_cutoff ψ (hslices.mono fun _ h ↦ h u hu)

end NLW
