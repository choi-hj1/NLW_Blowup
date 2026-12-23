module

public import NLW.Scalar.BackwardCoordinates
public import NLW.Scalar.BackwardDensity
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

import all NLW.Scalar.BackwardSlope
import NLW.Scalar.BackwardSmoothWeight
import NLW.Scalar.TerminalProduct
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.WeakRegular
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! # The orthogonal vector for the backward test operator

The weighted Fourier representative extends by zero to the entire time axis.
It has locally integrable spatial (H^{-3}) norm and annihilates the test
operator in the full-line weak pairing.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}

private abbrev tailStrip (a : ℝ) : Set (ℝ × Space) := Ioi a ×ˢ univ

private theorem measurableSet_tailStrip (a : ℝ) : MeasurableSet (tailStrip a) :=
  measurableSet_Ioi.prod MeasurableSet.univ

private noncomputable def backwardVectorExtension
    (u : Lp ℂ 2 (backwardSourceMeasure a)) : ℝ × Space → ℂ :=
  (tailStrip a).indicator ((Lp.memLp u).aestronglyMeasurable.mk u)

private theorem backwardVectorExtension_ae (u : Lp ℂ 2 (backwardSourceMeasure a)) :
    backwardVectorExtension u =ᵐ[backwardSourceMeasure a] u := by
  filter_upwards [ae_restrict_mem (measurableSet_tailStrip a),
    (Lp.memLp u).aestronglyMeasurable.ae_eq_mk] with z hz hu
  exact (indicator_of_mem hz _).trans hu.symm

private theorem measurable_backwardVectorExtension
    (u : Lp ℂ 2 (backwardSourceMeasure a)) : Measurable (backwardVectorExtension u) :=
  (Lp.memLp u).aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
    (measurableSet_tailStrip a)

private theorem memLp_backwardVectorExtension
    (u : Lp ℂ 2 (backwardSourceMeasure a)) :
    MemLp (backwardVectorExtension u) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_tailStrip a).nullMeasurableSet).2
    ((Lp.memLp u).ae_eq (Lp.memLp u).aestronglyMeasurable.ae_eq_mk)

/-- The spatial Fourier representative of the annihilator, multiplied by the actual
source weight and extended by zero at and before the initial time. -/
noncomputable def backwardOrthogonalFourier (h δ γ : ℝ) (A t : ℕ → ℝ)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) : ℝ × Space → ℂ :=
  backwardEncode (backwardWaveWeight h δ γ A t) 1 (backwardVectorExtension u)

local notation "W" => backwardWaveWeight h δ γ A t
local notation "w" => backwardOrthogonalFourier h δ γ A t

/-- The full-line Fourier representative agrees on the tail with the weighted vector. -/
theorem backwardOrthogonalFourier_ae (u : Lp ℂ 2 (backwardSourceMeasure a)) :
    w u =ᵐ[backwardSourceMeasure a] backwardEncode W 1 u := by
  filter_upwards [backwardVectorExtension_ae u] with z hz
  simp only [backwardOrthogonalFourier, backwardEncode, hz]

/-- The full-line Fourier representative is zero at and before the initial time. -/
theorem backwardOrthogonalFourier_eq_zero (u : Lp ℂ 2 (backwardSourceMeasure a))
    {s : ℝ} (hs : s ≤ a) (ξ : Space) : w u (s, ξ) = 0 := by
  have hn : (s, ξ) ∉ tailStrip a := fun hz ↦ (not_lt_of_ge hs) hz.1
  simp only [backwardOrthogonalFourier, backwardEncode, backwardVectorExtension,
    indicator_of_notMem hn, smul_zero]

/-- Multiplication by the actual source weight preserves joint measurability. -/
theorem measurable_backwardOrthogonalFourier (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) : Measurable (w u) :=
  (measurable_backwardTotalWeight (loss := 1)
    (fun p _ ↦ measurable_backwardWaveWeight ht hA p.2)).smul
    (measurable_backwardVectorExtension u)

/-- The Fourier coordinates of the order-minus-three Bessel potential of the representative. -/
noncomputable def backwardOrthogonalBesselProfile (h δ γ : ℝ) (A t : ℕ → ℝ)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) (z : ℝ × Space) : ℂ :=
  japaneseBracket z.2 ^ (-3 : ℤ) • backwardOrthogonalFourier h δ γ A t u z

local notation "b" => backwardOrthogonalBesselProfile h δ γ A t

private theorem measurable_backwardOrthogonalBesselProfile
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) : Measurable (b u) :=
  ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const _).smul
    (measurable_backwardOrthogonalFourier ht hA u)

private theorem norm_backwardOrthogonalBesselProfile_le
    (u : Lp ℂ 2 (backwardSourceMeasure a)) (z : ℝ × Space) :
    ‖b u z‖ ≤ (∑ p ∈ backwardWavePairs, ‖W p.2 z.1‖) * ‖backwardVectorExtension u z‖ := by
  simp only [backwardOrthogonalBesselProfile, backwardOrthogonalFourier, backwardEncode,
    backwardTotalWeight, backwardCoordinateWeight, smul_smul, Finset.mul_sum]
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hj : p.1 - 1 ≤ (3 : ℤ) := by
    simp only [backwardWavePairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hpow : japaneseBracket z.2 ^ ((-3 : ℤ) + (p.1 - 1)) ≤ 1 := by
    rw [← zpow_zero (japaneseBracket z.2)]
    exact zpow_le_zpow_right₀ (one_le_japaneseBracket z.2) (by omega)
  rw [mul_comm (W p.2 z.1), ← mul_assoc, ← zpow_add₀ (japaneseBracket_pos z.2).ne', norm_mul,
    Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos z.2).le _)]
  exact mul_le_of_le_one_left (norm_nonneg _) hpow

private theorem backwardOrthogonal_slices
    (u : Lp ℂ 2 (backwardSourceMeasure a)) :
    (∀ᵐ s ∂(volume : Measure ℝ), MemLp (fun ξ ↦ backwardVectorExtension u (s, ξ)) 2 volume) ∧
      MemLp (fun s ↦ lpNorm (fun ξ ↦ backwardVectorExtension u (s, ξ)) 2 volume) 2 volume := by
  apply (memLp_two_prod_iff_slice (measurable_backwardVectorExtension u)).1
  rw [← Measure.volume_eq_prod]
  exact memLp_backwardVectorExtension u

/-- The normalized Fourier representative is in spatial L² for almost every time. -/
theorem ae_memLp_backwardOrthogonalBesselProfile (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) :
    ∀ᵐ s ∂(volume : Measure ℝ), MemLp (fun ξ ↦ b u (s, ξ)) 2 volume := by
  filter_upwards [(backwardOrthogonal_slices u).1] with s hs
  exact (hs.norm.const_smul (∑ p ∈ backwardWavePairs, ‖W p.2 s‖)).mono'
    (((measurable_backwardOrthogonalBesselProfile ht hA u).comp
      measurable_prodMk_left).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ norm_backwardOrthogonalBesselProfile_le u (s, ξ))

/-- The spatial order-minus-three norm of the representative is locally integrable
in time on the entire line, including intervals that cross the initial time. -/
theorem locallyIntegrable_backwardOrthogonalBesselNorm
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) (u : Lp ℂ 2 (backwardSourceMeasure a)) :
    LocallyIntegrable (fun s ↦ lpNorm (fun ξ ↦ b u (s, ξ)) 2 volume) volume := by
  intro s
  let K := Icc a (max a (s + 1))
  have hc : ContinuousOn (fun r ↦ ∑ p ∈ backwardWavePairs, ‖W p.2 r‖) K :=
    continuousOn_finsetSum _ fun p _ ↦ (contDiffOn_backwardWaveWeight hh hδ ht hA).continuousOn.norm.mono
      (fun _ hr ↦ ha.trans_le hr.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨Icc (s - 1) (s + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  apply memLp_one_iff_integrable.mp
  apply MemLp.mono_exponent (q := 2) _ (by norm_num)
  have hm : Measurable (fun r ↦ lpNorm (fun ξ ↦ b u (r, ξ)) 2 volume) :=
    measurable_lpNorm_slice (f := fun r ξ ↦ b u (r, ξ))
      (measurable_backwardOrthogonalBesselProfile ht hA u) 2
  refine (((backwardOrthogonal_slices u).2.restrict _).const_smul (max 0 M)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
    ae_mono Measure.restrict_le_self (backwardOrthogonal_slices u).1] with r hr hslice
  by_cases hra : r ≤ a
  · have hz : (fun ξ ↦ b u (r, ξ)) = 0 := by
      funext ξ
      simp only [backwardOrthogonalBesselProfile, backwardOrthogonalFourier_eq_zero u hra,
        smul_zero, Pi.zero_apply]
    rw [hz, lpNorm_zero, norm_zero]
    exact mul_nonneg (le_max_left _ _) lpNorm_nonneg
  · have hrK : r ∈ K := ⟨(lt_of_not_ge hra).le, hr.2.trans (le_max_right _ _)⟩
    have hbound : (∑ p ∈ backwardWavePairs, ‖W p.2 r‖) ≤ max 0 M :=
      (hM ⟨r, hrK, rfl⟩).trans (le_max_right _ _)
    change ‖lpNorm (fun ξ ↦ b u (r, ξ)) 2 volume‖ ≤ max 0 M *
      lpNorm (fun ξ ↦ backwardVectorExtension u (r, ξ)) 2 volume
    rw [Real.norm_of_nonneg lpNorm_nonneg, ← lpNorm_norm hslice.aestronglyMeasurable 2,
      ← Real.norm_of_nonneg (le_max_left 0 M)]
    change _ ≤ (↑‖max 0 M‖₊ : ℝ) * _
    rw [← lpNorm_const_smul (max 0 M)]
    refine lpNorm_mono_real (hslice.norm.const_smul (max 0 M)) fun ξ ↦ ?_
    exact (norm_backwardOrthogonalBesselProfile_le u (r, ξ)).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

/-- Almost-everywhere vanishing of the zero-extended Fourier representative forces the
original orthogonal vector to be zero. -/
theorem eq_zero_of_ae_backwardOrthogonalFourier_eq_zero
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a)
    {u : Lp ℂ 2 (backwardSourceMeasure a)}
    (hu : w u =ᵐ[(volume : Measure (ℝ × Space))] 0) : u = 0 := by
  apply Lp.ext
  filter_upwards [ae_mono Measure.restrict_le_self hu, backwardOrthogonalFourier_ae u,
    ae_restrict_mem (measurableSet_tailStrip a), Lp.coeFn_zero ℂ 2 (backwardSourceMeasure a)]
    with z hz hencode htail hzero
  rw [hzero]
  have hpos : 0 < backwardTotalWeight W 1 z :=
    backwardTotalWeight_pos fun _ _ ↦ backwardWaveWeight_pos hh hδ (ha.trans htail.1)
  have hmul : backwardTotalWeight W 1 z • u z = (0 : ℂ) := hencode.symm.trans hz
  exact (smul_eq_zero.mp hmul).resolve_left hpos.ne'

/-- The ordinary L² inner product with the encoded output equals the weak Fourier pairing
with the zero-extended weighted representative, integrated over the whole time axis. -/
theorem backwardOrthogonal_integral_eq_inner
    (u : Lp ℂ 2 (backwardSourceMeasure a)) {F : ℝ × Space → ℂ}
    (hF : MemLp (backwardEncode W 1 F) 2 (backwardSourceMeasure a)) :
    let f := fun z : ℝ × Space ↦ inner ℂ (w u z) (F z)
    Integrable f volume ∧
      (∫ s : ℝ, ∫ ξ : Space, f (s, ξ)) = inner ℂ u (hF.toLp (backwardEncode W 1 F)) := by
  dsimp only
  let f := fun z : ℝ × Space ↦ inner ℂ (w u z) (F z)
  let v := hF.toLp (backwardEncode W 1 F)
  have heq : (fun z ↦ inner ℂ (u z) (v z)) =ᵐ[backwardSourceMeasure a] f := by
    filter_upwards [hF.coeFn_toLp, backwardOrthogonalFourier_ae u] with z hz hw
    change inner ℂ (u z) (v z) = inner ℂ (w u z) (F z)
    rw [show v z = backwardEncode W 1 F z from hz, hw]
    simp only [backwardEncode, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, inner_smul_real_right]
  have hi := (L2.integrable_inner (𝕜 := ℂ) u v).congr heq
  have hf : (tailStrip a).indicator f = f := by
    funext z
    by_cases hz : z ∈ tailStrip a
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      have hle : z.1 ≤ a := le_of_not_gt (fun ht ↦ hz ⟨ht, mem_univ _⟩)
      rcases z with ⟨s, ξ⟩
      change 0 = inner ℂ (w u (s, ξ)) (F (s, ξ))
      rw [backwardOrthogonalFourier_eq_zero u hle, inner_zero_left]
  have hfull : Integrable f volume := by
    rw [← hf]
    exact IntegrableOn.integrable_indicator hi (measurableSet_tailStrip a)
  refine ⟨hfull, ?_⟩
  calc
    (∫ s : ℝ, ∫ ξ : Space, f (s, ξ)) = ∫ z, f z := by
      rw [Measure.volume_eq_prod] at hfull ⊢
      exact (integral_prod f hfull).symm
    _ = ∫ z, f z ∂backwardSourceMeasure a := by
      rw [← integral_indicator (measurableSet_tailStrip a), hf]
    _ = inner ℂ u v := (integral_congr_ae heq).symm.trans (L2.inner_def u v).symm

/-- Orthogonality to the encoded smooth test operator gives full-line weak adjoint
annihilation in Fourier coordinates. The operator acts on the whole test before its
output is encoded on the tail, so tests may cross the initial time. -/
theorem backwardOrthogonal_weak_adjoint
    (u : Lp ℂ 2 (backwardSourceMeasure a))
    (L : (ℝ × Space → ℂ) → ℝ × Space → ℂ)
    (hL : ∀ z : ℝ × Space → ℂ, ContDiff ℝ ∞ z → HasCompactSupport z →
      MemLp (backwardEncode W 1 (fun p ↦ 𝓕 (fun x ↦ L z (p.1, x)) p.2)) 2
        (backwardSourceMeasure a))
    (hu : ∀ z hz hc, inner ℂ u ((hL z hz hc).toLp
      (backwardEncode W 1 (fun p ↦ 𝓕 (fun x ↦ L z (p.1, x)) p.2))) = 0)
    (z : ℝ × Space → ℂ) (hz : ContDiff ℝ ∞ z) (hc : HasCompactSupport z) :
    (∫ s : ℝ, ∫ ξ : Space, inner ℂ (w u (s, ξ)) (𝓕 (fun x ↦ L z (s, x)) ξ)) = 0 :=
  (backwardOrthogonal_integral_eq_inner u (hL z hz hc)).2.trans (hu z hz hc)

/-- The spatial L² chart of the order-minus-three representative, in Fourier coordinates.
On the null set of times without an L² slice this chart is set to zero. -/
noncomputable def backwardOrthogonalBesselSlice (h δ γ : ℝ) (A t : ℕ → ℝ)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) (s : ℝ) : Lp ℂ 2 (volume : Measure Space) := by
  classical
  exact if hs : MemLp (fun ξ ↦ backwardOrthogonalBesselProfile h δ γ A t u (s, ξ)) 2 volume
    then hs.toLp _ else 0

local notation "B" => backwardOrthogonalBesselSlice h δ γ A t

/-- The Fourier L² chart represents the normalized Fourier profile almost everywhere. -/
theorem backwardOrthogonalBesselSlice_ae (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) :
    ∀ᵐ s ∂(volume : Measure ℝ), B u s =ᵐ[volume] fun ξ ↦ b u (s, ξ) := by
  filter_upwards [ae_memLp_backwardOrthogonalBesselProfile ht hA u] with s hs
  rw [backwardOrthogonalBesselSlice, dite_eq_left hs]
  exact hs.coeFn_toLp

/-- The spatial L² chart of the representative is Bochner locally integrable in time. -/
theorem locallyIntegrable_backwardOrthogonalBesselSlice
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) (u : Lp ℂ 2 (backwardSourceMeasure a)) :
    LocallyIntegrable (B u) volume := by
  have hm := aestronglyMeasurable_of_ae_fourier_slice
    (u := fun s ξ ↦ b u (s, ξ)) (measurable_backwardOrthogonalBesselProfile ht hA u)
    (backwardOrthogonalBesselSlice_ae ht hA u)
  refine (locallyIntegrable_backwardOrthogonalBesselNorm (γ := γ) hh hδ ht hA ha u).mono hm ?_
  filter_upwards [ae_memLp_backwardOrthogonalBesselProfile ht hA u] with s hs
  rw [backwardOrthogonalBesselSlice, dite_eq_left hs, Lp.norm_toLp, toReal_eLpNorm,
    Real.norm_of_nonneg lpNorm_nonneg]

/-- The physical-space representative is obtained by undoing spatial Fourier transformation
and the order-minus-three Bessel potential. -/
noncomputable def backwardOrthogonalDistribution (h δ γ : ℝ) (A t : ℕ → ℝ)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) (s : ℝ) : 𝓢'(Space, ℂ) :=
  TemperedDistribution.besselPotential Space ℂ 3 (𝓕⁻ (backwardOrthogonalBesselSlice h δ γ A t u s : 𝓢'(Space, ℂ)))

local notation "D" => backwardOrthogonalDistribution h δ γ A t

/-- The order-minus-three potential of the physical representative is the inverse Fourier
transform of its L² chart. -/
theorem besselPotential_backwardOrthogonalDistribution
    (u : Lp ℂ 2 (backwardSourceMeasure a)) (s : ℝ) :
    TemperedDistribution.besselPotential Space ℂ (-3) (D u s) =
      (𝓕⁻ (B u s) : Lp ℂ 2 (volume : Measure Space)) := by
  rw [backwardOrthogonalDistribution, TemperedDistribution.besselPotential_besselPotential_apply]
  norm_num only [add_neg_cancel, TemperedDistribution.besselPotential_zero,
    ContinuousLinearMap.id_apply]
  exact Lp.fourierInv_toTemperedDistribution_eq _

/-- Each spatial representative belongs to the Bessel-potential space of order minus three. -/
theorem memSobolev_backwardOrthogonalDistribution
    (u : Lp ℂ 2 (backwardSourceMeasure a)) (s : ℝ) :
    TemperedDistribution.MemSobolev (-3) 2 (D u s) :=
  ⟨𝓕⁻ (B u s), besselPotential_backwardOrthogonalDistribution u s⟩

private theorem backwardOrthogonalBesselSlice_eq_zero_of_distribution
    {u : Lp ℂ 2 (backwardSourceMeasure a)} {s : ℝ} (hs : D u s = 0) : B u s = 0 := by
  have hz := besselPotential_backwardOrthogonalDistribution (h := h) (δ := δ) (γ := γ)
    (A := A) (t := t) u s
  rw [hs, map_zero] at hz
  have hi : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2) :=
    (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot)
  have he : (𝓕⁻ (B u s) : Lp ℂ 2 (volume : Measure Space)) = 0 := by
    apply hi
    rw [map_zero, Lp.toTemperedDistributionCLM_apply, ← hz]
  have hfourier := congrArg (fun f : Lp ℂ 2 (volume : Measure Space) ↦ 𝓕 f) he
  simpa only [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_zero] using hfourier

/-- Almost-everywhere vanishing in physical spatial distributions forces the original
weighted L² vector to vanish. -/
theorem eq_zero_of_ae_backwardOrthogonalDistribution_eq_zero
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) {u : Lp ℂ 2 (backwardSourceMeasure a)}
    (hu : ∀ᵐ s ∂(volume : Measure ℝ), D u s = 0) : u = 0 := by
  apply eq_zero_of_ae_backwardOrthogonalFourier_eq_zero hh hδ ha
  have hm : MeasurableSet {z | w u z = 0} :=
    (measurable_backwardOrthogonalFourier ht hA u) (isClosed_singleton.measurableSet :
      MeasurableSet ({0} : Set ℂ))
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae hm).2
  filter_upwards [hu, backwardOrthogonalBesselSlice_ae ht hA u] with s hs hb
  rw [backwardOrthogonalBesselSlice_eq_zero_of_distribution hs] at hb
  filter_upwards [hb, Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ hξ hz
  have hbzero : japaneseBracket ξ ^ (-3 : ℤ) • w u (s, ξ) = 0 := hξ.symm.trans hz
  exact (smul_eq_zero.mp hbzero).resolve_left (zpow_pos (japaneseBracket_pos ξ) _).ne'

/-- The physical representative vanishes at and before the initial time. -/
theorem backwardOrthogonalDistribution_eq_zero
    (u : Lp ℂ 2 (backwardSourceMeasure a)) {s : ℝ} (hs : s ≤ a) : D u s = 0 := by
  have he : (fun ξ ↦ b u (s, ξ)) = 0 := by
    funext ξ
    simp only [backwardOrthogonalBesselProfile, backwardOrthogonalFourier_eq_zero u hs,
      smul_zero, Pi.zero_apply]
  have hmem : MemLp (fun ξ ↦ b u (s, ξ)) 2 volume := by rw [he]; exact MemLp.zero
  have hB : B u s = 0 := by
    rw [backwardOrthogonalBesselSlice, dite_eq_left hmem, Lp.eq_zero_iff_ae_eq_zero]
    exact hmem.coeFn_toLp.trans (.of_forall (congrFun he))
  rw [backwardOrthogonalDistribution, hB, ← Lp.toTemperedDistributionCLM_apply, map_zero,
    FourierTransform.fourierInv_zero, map_zero]

private theorem fourierInv_schwartz_conj_apply (φ : 𝓢(Space, ℂ)) (ξ : Space) :
    (𝓕⁻ (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap) : 𝓢(Space, ℂ)) ξ =
      star ((𝓕 φ : 𝓢(Space, ℂ)) ξ) := by
  change _ = (starRingEnd ℂ) ((𝓕 φ : 𝓢(Space, ℂ)) ξ)
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
    Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul, map_mul]
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- On every slice with L² Bessel coordinates, the physical-space sesquilinear pairing
against a Schwartz test is the unweighted Fourier pairing with the representative. -/
theorem backwardOrthogonalDistribution_pairing
    (u : Lp ℂ 2 (backwardSourceMeasure a)) {s : ℝ}
    (hs : B u s =ᵐ[volume] fun ξ ↦ b u (s, ξ)) (φ : 𝓢(Space, ℂ)) :
    star (D u s (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)) =
      ∫ ξ, inner ℂ (w u (s, ξ)) ((𝓕 φ : 𝓢(Space, ℂ)) ξ) := by
  have htemp : (fun ξ : Space ↦ (((1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (3 / 2))
  rw [backwardOrthogonalDistribution, TemperedDistribution.besselPotential,
    TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  change (starRingEnd ℂ) (∫ _, _) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [hs] with ξ hξ
  have hpow : (1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) = japaneseBracket ξ ^ (3 : ℤ) := by
    rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [SchwartzMap.smulLeftCLM_apply_apply htemp, fourierInv_schwartz_conj_apply, hξ]
  simp only [hpow, backwardOrthogonalBesselProfile, RCLike.inner_apply',
    RCLike.real_smul_eq_coe_mul, smul_eq_mul, map_mul, starRingEnd_apply, star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [RCLike.conj_ofReal (K := ℂ) (japaneseBracket ξ ^ (-3 : ℤ))]
  have hcancel : ((japaneseBracket ξ ^ (3 : ℤ) : ℝ) : ℂ) *
      ((japaneseBracket ξ ^ (-3 : ℤ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos ξ).ne']
    norm_num
  calc
    _ = ((((japaneseBracket ξ ^ (3 : ℤ) : ℝ) : ℂ) *
      ((japaneseBracket ξ ^ (-3 : ℤ) : ℝ) : ℂ)) *
      ((starRingEnd ℂ) (w u (s, ξ)) * (𝓕 φ : 𝓢(Space, ℂ)) ξ)) := by
        rw [mul_mul_mul_comm, mul_comm ((𝓕 φ : 𝓢(Space, ℂ)) ξ) ((starRingEnd ℂ) (w u (s, ξ)))]
        simp only [RCLike.ofReal_eq_complex_ofReal]
    _ = _ := by rw [hcancel, one_mul]

/-- Orthogonality to the encoded operator gives the full-line weak physical-space
adjoint equation. The test operator here has Schwartz spatial output slices. -/
theorem backwardOrthogonal_weak_adjoint_distribution
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (u : Lp ℂ 2 (backwardSourceMeasure a))
    (L : (ℝ × Space → ℂ) → ℝ → 𝓢(Space, ℂ))
    (hL : ∀ z : ℝ × Space → ℂ, ContDiff ℝ ∞ z → HasCompactSupport z →
      MemLp (backwardEncode W 1 (fun p ↦ (𝓕 (L z p.1) : 𝓢(Space, ℂ)) p.2)) 2
        (backwardSourceMeasure a))
    (hu : ∀ z hz hc, inner ℂ u ((hL z hz hc).toLp
      (backwardEncode W 1 (fun p ↦ (𝓕 (L z p.1) : 𝓢(Space, ℂ)) p.2))) = 0)
    (z : ℝ × Space → ℂ) (hz : ContDiff ℝ ∞ z) (hc : HasCompactSupport z) :
    Integrable (fun s ↦ star (D u s ((L z s).postcompCLM Complex.conjCLE.toContinuousLinearMap)))
      volume ∧
      (∫ s, star (D u s ((L z s).postcompCLM Complex.conjCLE.toContinuousLinearMap))) = 0 := by
  obtain ⟨hi, he⟩ := backwardOrthogonal_integral_eq_inner u (hL z hz hc)
  rw [Measure.volume_eq_prod] at hi
  have hpair : (fun s ↦ ∫ ξ, inner ℂ (w u (s, ξ)) ((𝓕 (L z s) : 𝓢(Space, ℂ)) ξ))
      =ᵐ[volume] fun s ↦ star (D u s ((L z s).postcompCLM Complex.conjCLE.toContinuousLinearMap)) :=
    (backwardOrthogonalBesselSlice_ae ht hA u).mono fun s hs ↦
      (backwardOrthogonalDistribution_pairing u hs (L z s)).symm
  exact ⟨hi.integral_prod_left.congr hpair, (integral_congr_ae hpair.symm).trans
    (he.trans (hu z hz hc))⟩

/-- The range of the smooth test operator after spatial Fourier transformation and
source encoding on the tail. The tests have compact support on the full spacetime. -/
noncomputable def backwardEncodedTestRange (h δ γ : ℝ) (A t : ℕ → ℝ) (a : ℝ)
    (L : (ℝ × Space → ℂ) → ℝ → 𝓢(Space, ℂ))
    (hL : ∀ z : ℝ × Space → ℂ, ContDiff ℝ ∞ z → HasCompactSupport z →
      MemLp (backwardEncode (backwardWaveWeight h δ γ A t) 1
        (fun p ↦ (𝓕 (L z p.1) : 𝓢(Space, ℂ)) p.2)) 2 (backwardSourceMeasure a)) :
    Set (Lp ℂ 2 (backwardSourceMeasure a)) :=
  Set.range fun z : {z : ℝ × Space → ℂ // ContDiff ℝ ∞ z ∧ HasCompactSupport z} ↦
    (hL z.1 z.2.1 z.2.2).toLp _

/-- A vector in the orthogonal complement of the encoded test range yields a weak
adjoint solution on the entire time axis by zero extension. -/
theorem backwardOrthogonal_weak_adjoint_of_mem_orthogonal
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (u : Lp ℂ 2 (backwardSourceMeasure a))
    (L : (ℝ × Space → ℂ) → ℝ → 𝓢(Space, ℂ))
    (hL : ∀ z : ℝ × Space → ℂ, ContDiff ℝ ∞ z → HasCompactSupport z →
      MemLp (backwardEncode W 1 (fun p ↦ (𝓕 (L z p.1) : 𝓢(Space, ℂ)) p.2)) 2
        (backwardSourceMeasure a))
    (hu : u ∈ (Submodule.span ℂ (backwardEncodedTestRange h δ γ A t a L hL))ᗮ)
    (z : ℝ × Space → ℂ) (hz : ContDiff ℝ ∞ z) (hc : HasCompactSupport z) :
    Integrable (fun s ↦ star (D u s ((L z s).postcompCLM Complex.conjCLE.toContinuousLinearMap)))
      volume ∧
      (∫ s, star (D u s ((L z s).postcompCLM Complex.conjCLE.toContinuousLinearMap))) = 0 := by
  refine backwardOrthogonal_weak_adjoint_distribution ht hA u L hL ?_ z hz hc
  intro φ hφ hcφ
  exact (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span
    (show _ ∈ backwardEncodedTestRange h δ γ A t a L hL from
      ⟨⟨φ, hφ, hcφ⟩, rfl⟩))

end NLW
