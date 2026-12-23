module

public import NLW.Scalar.BackwardSlope

import all NLW.Scalar.BackwardSlope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Smooth backward wave weights

On the positive logarithmic scale, the source weights of Section 9.3 are smooth. Their finite sum
has compact-set bounds and a positive smooth extension from any closed late half-strip.
-/

public section

open Filter Set
open scoped BigOperators ContDiff

namespace NLW

/-- The logarithm of the inverse schedule scale is smooth on the whole time axis. -/
theorem contDiff_log_inv_sourceScheduleScale {h δ : ℝ} (hh : 0 < h) :
    ContDiff ℝ ∞ (fun a ↦ Real.log (sourceScheduleScale h δ a)⁻¹) := by
  simp_rw [log_inv_sourceScheduleScale hh]
  exact (contDiff_const.mul contDiff_id).add contDiff_const

/-- The logarithmic scale is positive exactly on the indicated open half-line. -/
theorem log_inv_sourceScheduleScale_pos_iff {h δ a : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    0 < Real.log (sourceScheduleScale h δ a)⁻¹ ↔ Real.log h / δ < a := by
  rw [log_inv_sourceScheduleScale hh, Real.log_inv, div_lt_iff₀ hδ]
  constructor <;> intro ha <;> linarith only [ha]

/-- The actual backward wave weight is smooth wherever the logarithmic scale is positive. -/
theorem contDiffOn_backwardWaveWeight {h δ γ : ℝ} {A t : ℕ → ℝ} {l : ℤ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) :
    ContDiffOn ℝ ∞ (backwardWaveWeight h δ γ A t l) (Ioi (Real.log h / δ)) := by
  have hquarter : ContDiffOn ℝ ∞ (sourceTimeWeight (sourceScheduleScale h δ))
      (Ioi (Real.log h / δ)) :=
    (contDiff_log_inv_sourceScheduleScale hh).contDiffOn.rpow_const_of_ne
      (fun _ ha ↦ ((log_inv_sourceScheduleScale_pos_iff hh hδ).2 ha).ne')
  have hscale : ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  have hpower : ContDiff ℝ ∞ (fun a ↦ sourceScheduleScale h δ a ^ l) := by
    simp_rw [← Real.rpow_intCast]
    exact hscale.rpow_const_of_ne (fun _ ↦ (mul_pos hh (Real.exp_pos _)).ne')
  exact (hquarter.mul (contDiff_smoothLevelLimit γ (δ / 32) ht hA).exp.contDiffOn).mul
    hpower.contDiffOn

/-- The logarithm of the backward wave weight is smooth throughout the positive time domain. -/
theorem contDiffOn_log_backwardWaveWeight {h δ γ : ℝ} {A t : ℕ → ℝ} {l : ℤ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) :
    ContDiffOn ℝ ∞ (fun a ↦ Real.log (backwardWaveWeight h δ γ A t l a))
      (Ioi (Real.log h / δ)) :=
  (contDiffOn_backwardWaveWeight hh hδ ht hA).log
    (fun _ ha ↦ (backwardWaveWeight_pos hh hδ ha).ne')

/-- The Japanese bracket is smooth on a real inner product space, including at zero. -/
theorem contDiff_japaneseBracket {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (japaneseBracket : E → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x ↦ (zero_lt_one_add_norm_sq x).ne')

/-- The finite sum of the four source weights is jointly smooth in time and frequency. -/
theorem contDiffOn_sum_backwardWaveWeight {h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ ∑ p ∈ backwardWavePairs,
      backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1))
      (Ioi (Real.log h / δ) ×ˢ univ) := by
  apply ContDiffOn.sum
  intro p _
  have htime : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ backwardWaveWeight h δ γ A t p.2 z.1)
      (Ioi (Real.log h / δ) ×ˢ univ) :=
    (contDiffOn_backwardWaveWeight hh hδ ht hA).comp contDiff_fst.contDiffOn
      (fun _ hz ↦ hz.1)
  have hfrequency : ContDiff ℝ ∞ (fun z : ℝ × Space ↦ japaneseBracket z.2 ^ (p.1 - 1)) := by
    simp_rw [← Real.rpow_intCast]
    exact (contDiff_japaneseBracket.comp contDiff_snd).rpow_const_of_ne
      (fun z ↦ (japaneseBracket_pos z.2).ne')
  exact htime.mul hfrequency.contDiffOn

/-- The sum is strictly positive throughout the positive time domain. -/
theorem sum_backwardWaveWeight_pos {h δ γ a : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a) (ξ : Space) :
    0 < ∑ p ∈ backwardWavePairs,
      backwardWaveWeight h δ γ A t p.2 a * japaneseBracket ξ ^ (p.1 - 1) := by
  apply Finset.sum_pos
  · intro p _
    exact mul_pos (backwardWaveWeight_pos hh hδ ha) (zpow_pos (japaneseBracket_pos ξ) _)
  · exact ⟨(0, 0), by simp [backwardWavePairs]⟩

/-- On each compact subset of the positive time domain the sum is bounded above
and bounded below by a positive constant. -/
theorem exists_bounds_sum_backwardWaveWeight {h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    {K : Set (ℝ × Space)} (hK : IsCompact K) (hTime : K ⊆ Ioi (Real.log h / δ) ×ˢ univ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ z ∈ K,
      m ≤ (∑ p ∈ backwardWavePairs,
        backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1)) ∧
      (∑ p ∈ backwardWavePairs,
        backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1)) ≤ M := by
  have hcont := (contDiffOn_sum_backwardWaveWeight (γ := γ) hh hδ ht hA).continuousOn.mono hTime
  obtain ⟨m, hm, hmin⟩ := hK.exists_forall_le' hcont
    (fun z hz ↦ sum_backwardWaveWeight_pos hh hδ (hTime hz).1 z.2)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨m, 1, hm, fun _ hz ↦ hz.elim⟩
  · obtain ⟨zmax, _, hmax⟩ := hK.exists_isMaxOn hne hcont
    exact ⟨m, _, hm, fun z hz ↦ ⟨hmin z hz, hmax hz⟩⟩

/-- The sum extends to a positive smooth weight on the full time–frequency space.
A smooth cutoff keeps early times in the positive domain and leaves times from the chosen start fixed. -/
theorem exists_contDiff_pos_extension_sum_backwardWaveWeight {h δ γ b : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : Real.log h / δ < b) :
    ∃ W : ℝ × Space → ℝ, ContDiff ℝ ∞ W ∧ (∀ z, 0 < W z) ∧
      EqOn W (fun z ↦ ∑ p ∈ backwardWavePairs,
        backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1))
        (Ici b ×ˢ univ) := by
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  let τ : ℝ → ℝ := fun a ↦ c + Real.smoothTransition ((a - c) / (b - c)) * (a - c)
  have hτ : ContDiff ℝ ∞ τ :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))
  have hdomain (a : ℝ) : Real.log h / δ < τ a := by
    apply hc.trans_le
    change c ≤ c + Real.smoothTransition ((a - c) / (b - c)) * (a - c)
    apply le_add_of_nonneg_right
    rcases le_total a c with hac | hca
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hac) (sub_pos.mpr hcb).le), zero_mul]
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hca)
  have htail {a : ℝ} (ha : b ≤ a) : τ a = a := by
    dsimp only [τ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hcb)).2
      (sub_le_sub_right ha c)), one_mul, add_sub_cancel]
  let φ : ℝ × Space → ℝ × Space := fun z ↦ (τ z.1, z.2)
  have hφ : ContDiff ℝ ∞ φ := (hτ.comp contDiff_fst).prodMk contDiff_snd
  have hφdomain (z : ℝ × Space) : φ z ∈ Ioi (Real.log h / δ) ×ˢ univ :=
    ⟨hdomain z.1, mem_univ _⟩
  have hsmooth := (contDiffOn_sum_backwardWaveWeight (γ := γ) hh hδ ht hA).comp_contDiff
    hφ hφdomain
  refine ⟨_, hsmooth, ?_, ?_⟩
  · exact fun z ↦ sum_backwardWaveWeight_pos hh hδ (hdomain z.1) z.2
  · intro z hz
    dsimp only [Function.comp_apply, φ]
    rw [htail hz.1]

end NLW
