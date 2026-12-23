module

public import NLW.Scalar.BackwardAdjointBridge
public import NLW.Scalar.BackwardFourierData
public import NLW.Scalar.BackwardSmoothWeight

import all NLW.Scalar.BackwardSlope
import all NLW.Scalar.BackwardOrthogonal
import NLW.Scalar.AnnularSeparation
import NLW.Scalar.FourierField
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # The encoded range of smooth compact wave tests

Spatial Fourier decay on a common compact spatial support gives simultaneous
square integrability in the four backward source weights. The physical tests
are defined on the full time axis and may meet the starting time.
-/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)

private theorem norm_iteratedFDeriv_wave_slice_le {F : ST → ℂ} (hF : ContDiff ℝ ∞ F)
    (j : ℕ) (s : ℝ) (x : Space) :
    ‖iteratedFDeriv ℝ j (fun y ↦ F (s, y)) x‖ ≤ ‖iteratedFDeriv ℝ j F (s, x)‖ := by
  let G := ContinuousLinearMap.inr ℝ ℝ Space
  let H := fun q : ST ↦ F ((s, 0) + q)
  have hH : ContDiff ℝ ∞ H := hF.comp (contDiff_const.add contDiff_id)
  have heq : (fun y ↦ F (s, y)) = H ∘ G := by
    funext y
    change F (s, y) = F ((s, 0) + (0, y))
    simp
  rw [heq, G.iteratedFDeriv_comp_right hH x (i := j) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hG : ‖G‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ Space
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hG)).trans_eq ?_
  rw [iteratedFDeriv_comp_add_left]
  change ‖iteratedFDeriv ℝ j F ((s, 0) + (0, x))‖ = _
  simp only [Prod.mk_add_mk, add_zero, zero_add]

private theorem uniform_norm_iteratedFDeriv_wave {F : ST → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (n : ℕ) :
    ∃ L ≥ 0, ∀ j ≤ n, ∀ q, ‖iteratedFDeriv ℝ j F q‖ ≤ L := by
  have hbd (j : Fin (n + 1)) : ∃ M : ℝ, ∀ q, ‖iteratedFDeriv ℝ (j : ℕ) F q‖ ≤ M :=
    (hFc.iteratedFDeriv (j : ℕ)).exists_bound_of_continuous (hF.continuous_iteratedFDeriv (by simp))
  choose M hM using hbd
  refine ⟨∑ j, max 0 (M j), Finset.sum_nonneg (fun j _ ↦ le_max_left _ _), ?_⟩
  intro j hj q
  let k : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hM k q).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (M j)) (Finset.mem_univ k)))

private theorem norm_fourier_wave_slice_decay {F : ST → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) :
    ∃ C ≥ 0, ∀ s ξ, ‖𝓕 (fun x ↦ F (s, x)) ξ‖ ≤ C * japaneseBracket ξ ^ (-6 : ℤ) := by
  let K := Prod.snd '' tsupport F
  have hK : IsCompact K := hFc.image continuous_snd
  obtain ⟨L, hL, hbound⟩ := uniform_norm_iteratedFDeriv_wave hF hFc 6
  refine ⟨compactFourierDecayConstant 3 K * L, mul_nonneg ?_ hL, ?_⟩
  · unfold compactFourierDecayConstant
    positivity
  intro s ξ
  have hsupp : tsupport (fun x ↦ F (s, x)) ⊆ K :=
    closure_minimal (fun x hx ↦ ⟨(s, x), subset_tsupport F hx, rfl⟩) hK.isClosed
  have hs : ContDiff ℝ (2 * 3 : ℕ) (fun x ↦ F (s, x)) :=
    (hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, show (2 : ℤ) * 3 = 6 by decide] using
    norm_fourier_le_compact_derivative_bound hK hs hsupp
      (fun j hj x ↦ (norm_iteratedFDeriv_wave_slice_le hF j s x).trans (hbound j hj (s, x))) ξ

private theorem contDiff_spatial_fourier_wave {F : ST → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) :
    ContDiff ℝ ∞ (fun q : ST ↦ 𝓕 (fun x ↦ F (q.1, x)) q.2) := by
  have heq : (fun q : ST ↦ 𝓕 (fun x ↦ F (q.1, x)) q.2) =
      (Function.uncurry (backwardFourierData F)) ∘ (fun q : ST ↦ (q.1, -q.2)) := by
    funext q
    rw [Function.comp_apply, Function.uncurry, backwardFourierData, Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [heq]
  exact (contDiff_backwardFourierData hF hFc).comp (contDiff_fst.prodMk contDiff_snd.neg)

private theorem fourier_wave_slice_eq_zero {F : ST → ℂ} {s : ℝ}
    (hs : s ∉ Prod.fst '' tsupport F) (ξ : Space) :
    𝓕 (fun x ↦ F (s, x)) ξ = 0 := by
  rw [← neg_neg ξ, ← Real.fourierInv_eq_fourier_neg]
  change backwardFourierData F s (-ξ) = 0
  rw [backwardFourierData_eq_zero_of_notMem hs]
  rfl

/-- The spatial Fourier transform of a smooth compact spacetime function belongs
to the weighted tail space at each spatial order at most four. The time weight
only needs measurability and continuity on the closed tail. -/
theorem memLp_weighted_spatial_fourier_wave {F : ST → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (a : ℝ) {w : ℝ → ℝ} (hw : Measurable w)
    (hwc : ContinuousOn w (Ici a)) {j : ℤ} (hj : j ≤ 4) :
    MemLp (fun q : ST ↦ (w q.1 * japaneseBracket q.2 ^ j) •
      𝓕 (fun x ↦ F (q.1, x)) q.2) 2 (backwardSourceMeasure a) := by
  let K := (Prod.fst '' tsupport F) ∩ Ici a
  have hK : IsCompact K := (hFc.image continuous_fst).inter_right isClosed_Ici
  have hKs : MeasurableSet (K ×ˢ (univ : Set Space)) := hK.measurableSet.prod MeasurableSet.univ
  obtain ⟨M, hM⟩ := hK.bddAbove_image ((hwc.mono inter_subset_right).norm)
  obtain ⟨C, hC, hdec⟩ := norm_fourier_wave_slice_decay hF hFc
  let g : ST → ℂ := fun q ↦ (w q.1 * japaneseBracket q.2 ^ j) • 𝓕 (fun x ↦ F (q.1, x)) q.2
  have hg : Measurable g := (((hw.comp measurable_fst).mul
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const j)).smul
      (contDiff_spatial_fourier_wave hF hFc).continuous.measurable)
  have hbound :
      MemLp (fun q : ST ↦ (max 0 M * C) * (japaneseBracket q.2 ^ 2)⁻¹) 2
        (volume.restrict (K ×ˢ (univ : Set Space))) := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict K) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
    exact (memLp_inv_japaneseBracket_sq.const_mul (max 0 M * C)).comp_snd _
  have hm : MemLp g 2 (volume.restrict (K ×ˢ (univ : Set Space))) := by
    apply hbound.mono' hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hKs] with q hq
    have hqk : q.1 ∈ K := hq.1
    have hwM : ‖w q.1‖ ≤ max 0 M := (hM ⟨q.1, hqk, rfl⟩).trans (le_max_right _ _)
    have hJ := japaneseBracket_pos q.2
    change ‖(w q.1 * japaneseBracket q.2 ^ j) • 𝓕 (fun x ↦ F (q.1, x)) q.2‖ ≤ _
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (zpow_nonneg hJ.le _)]
    calc
      _ ≤ (max 0 M * japaneseBracket q.2 ^ j) * (C * japaneseBracket q.2 ^ (-6 : ℤ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hwM (zpow_nonneg hJ.le _))
          (hdec q.1 q.2) (norm_nonneg _) (mul_nonneg (le_max_left _ _) (zpow_nonneg hJ.le _))
      _ = (max 0 M * C) * japaneseBracket q.2 ^ (j - 6) := by
        rw [sub_eq_add_neg, zpow_add₀ hJ.ne']
        ring
      _ ≤ (max 0 M * C) * japaneseBracket q.2 ^ (-2 : ℤ) :=
        mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ (one_le_japaneseBracket _) (by omega))
          (mul_nonneg (le_max_left _ _) hC)
      _ = _ := by rw [zpow_neg, zpow_ofNat]
  have hI : MemLp ((K ×ˢ (univ : Set Space)).indicator g) 2 (volume : Measure ST) :=
    (memLp_indicator_iff_restrict hKs.nullMeasurableSet).2 hm
  have htail : MemLp ((K ×ˢ (univ : Set Space)).indicator g) 2 (backwardSourceMeasure a) :=
    hI.mono_measure Measure.restrict_le_self
  refine MemLp.ae_eq ?_ htail
  filter_upwards [ae_restrict_mem ((measurableSet_Ioi (a := a)).prod MeasurableSet.univ)] with q hq
  by_cases hqk : q.1 ∈ K
  · have hqmem : q ∈ K ×ˢ (univ : Set Space) := ⟨hqk, mem_univ _⟩
    exact indicator_of_mem hqmem g
  · have hz : q.1 ∉ Prod.fst '' tsupport F := fun ht ↦ hqk ⟨ht, hq.1.le⟩
    have hqmem : q ∉ K ×ˢ (univ : Set Space) := fun h ↦ hqk h.1
    rw [indicator_of_notMem hqmem]
    exact (show g q = 0 by simp only [g, fourier_wave_slice_eq_zero hz, smul_zero]).symm

/-- The physical wave operator packaged as spatial Schwartz slices. The
Schwartz representation is used on the smooth compactly supported test space. -/
noncomputable def backwardWaveTestOperator {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (z : ST → ℂ) (s : ℝ) : S := by
  classical
  exact if hz : ContDiff ℝ ∞ z ∧ HasCompactSupport z then
    backwardTestWave_schwartzSlice hB hc hd hz.1 hz.2 s else 0

/-- The concrete test operator agrees with the physical wave on every smooth
compactly supported spacetime test. -/
theorem backwardWaveTestOperator_apply {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {z : ST → ℂ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) (s : ℝ) (x : Space) :
    backwardWaveTestOperator hB hc hd z s x = backwardTestWave B c d z (s, x) := by
  rw [backwardWaveTestOperator, dite_eq_left ⟨hz, hzc⟩, backwardTestWave_schwartzSlice_apply]

private theorem waveOperatorFourier_eq {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {z : ST → ℂ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (fun q : ST ↦ (𝓕 (backwardWaveTestOperator hB hc hd z q.1) : S) q.2) =
      fun q : ST ↦ 𝓕 (fun x ↦ backwardTestWave B c d z (q.1, x)) q.2 := by
  funext q
  rw [SchwartzMap.fourier_coe]
  exact congrArg (fun f : Space → ℂ ↦ 𝓕 f q.2)
    (funext (backwardWaveTestOperator_apply hB hc hd hz hzc q.1))

/-- The actual stage weights encode every global smooth compactly supported
wave test in the ordinary tail source Hilbert space. -/
theorem memLp_encoded_backwardWaveTestOperator {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {h δ γ a : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a)
    (z : ST → ℂ) (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    MemLp (backwardEncode (backwardWaveWeight h δ γ A t) 1
      (fun q ↦ (𝓕 (backwardWaveTestOperator hB hc hd z q.1) : S) q.2))
      2 (backwardSourceMeasure a) := by
  rw [waveOperatorFourier_eq hB hc hd hz hzc]
  have hlate : ∀ᵐ q ∂backwardSourceMeasure a, Real.log h / δ < q.1 :=
    (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun q hq ↦ ha.trans hq.1
  apply (memLp_backwardEncode_iff (fun p _ ↦ measurable_backwardWaveWeight ht hA p.2)
    (ae_backwardWaveWeight_pos hh hδ hlate)).2
  intro p hp
  have hj : p.1 - 1 ≤ 3 := by
    simp only [backwardWavePairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  exact memLp_weighted_spatial_fourier_wave (contDiff_backwardTestWave hB hc hd hz)
    (hasCompactSupport_backwardTestWave B c d hzc) a (measurable_backwardWaveWeight ht hA p.2)
    ((contDiffOn_backwardWaveWeight hh hδ ht hA).continuousOn.mono
      (fun s hs ↦ ha.trans_le hs)) (hj.trans (by decide))

/-- The complex vector space of globally smooth compactly supported spacetime tests. -/
@[expose] def backwardWaveTestSpace : Submodule ℂ (ST → ℂ) where
  carrier := {z | ContDiff ℝ ∞ z ∧ HasCompactSupport z}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  smul_mem' r _z hz := ⟨hz.1.const_smul r, hz.2.smul_left (f := fun _ ↦ r)⟩

private theorem wave_transport_smooth {B : ST → Space} {c : ST → ℝ} {z : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (backwardShiftedTransport B c z) :=
  ((hz.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hB)).add (hc.smul hz)

private theorem wave_transport_add (B : ST → Space) (c : ST → ℝ) {z w : ST → ℂ}
    (hz : Differentiable ℝ z) (hw : Differentiable ℝ w) :
    backwardShiftedTransport B c (z + w) = backwardShiftedTransport B c z + backwardShiftedTransport B c w := by
  funext q
  simp only [backwardShiftedTransport, fderiv_add (hz q) (hw q), add_apply, Pi.add_apply, smul_add]
  abel

private theorem wave_transport_smul (B : ST → Space) (c : ST → ℝ) (r : ℂ) {z : ST → ℂ}
    (hz : Differentiable ℝ z) :
    backwardShiftedTransport B c (r • z) = r • backwardShiftedTransport B c z := by
  funext q
  simp only [backwardShiftedTransport, fderiv_const_smul (hz q), smul_apply, Pi.smul_apply, smul_add,
    smul_comm (c q) r]

private noncomputable def waveFlux (d : Fin 3 → Fin 3 → ST → ℝ) (i : Fin 3) (z : ST → ℂ) (q : ST) : ℂ :=
  ∑ k : Fin 3, d i k q • fderiv ℝ z q (0, EuclideanSpace.single k 1)

private theorem waveFlux_def (d : Fin 3 → Fin 3 → ST → ℝ) (i : Fin 3) (z : ST → ℂ) :
    waveFlux d i z = fun q ↦ ∑ k : Fin 3, d i k q • fderiv ℝ z q (0, EuclideanSpace.single k 1) := rfl

private theorem waveFlux_smooth {d : Fin 3 → Fin 3 → ST → ℝ} {z : ST → ℂ}
    (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (hz : ContDiff ℝ ∞ z) (i : Fin 3) :
    ContDiff ℝ ∞ (waveFlux d i z) := by
  unfold waveFlux
  exact ContDiff.sum fun k _ ↦ (hd i k).smul ((hz.fderiv_right (by simp)).clm_apply contDiff_const)

private theorem waveFlux_add (d : Fin 3 → Fin 3 → ST → ℝ) (i : Fin 3)
    {z w : ST → ℂ} (hz : Differentiable ℝ z) (hw : Differentiable ℝ w) :
    waveFlux d i (z + w) = waveFlux d i z + waveFlux d i w := by
  funext q
  simp only [waveFlux, fderiv_add (hz q) (hw q), add_apply, smul_add, Finset.sum_add_distrib, Pi.add_apply]

private theorem waveFlux_smul (d : Fin 3 → Fin 3 → ST → ℝ) (i : Fin 3) (r : ℂ)
    {z : ST → ℂ} (hz : Differentiable ℝ z) :
    waveFlux d i (r • z) = r • waveFlux d i z := by
  funext q
  simp only [waveFlux, fderiv_const_smul (hz q), smul_apply, smul_comm (d i _ q) r, Pi.smul_apply,
    Finset.smul_sum]

private theorem backwardTestWave_add_smooth {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ} (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c)
    (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) {z w : ST → ℂ} (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) :
    backwardTestWave B c d (z + w) = backwardTestWave B c d z + backwardTestWave B c d w := by
  have hzd := hz.differentiable (by simp)
  have hwd := hw.differentiable (by simp)
  have hTz := (wave_transport_smooth hB hc hz).differentiable (by simp)
  have hTw := (wave_transport_smooth hB hc hw).differentiable (by simp)
  have hflux (i : Fin 3) (q : ST) :=
    fderiv_add ((waveFlux_smooth hd hz i).differentiable (by simp) q)
      ((waveFlux_smooth hd hw i).differentiable (by simp) q)
  funext q
  simp only [backwardTestWave, ← waveFlux_def, wave_transport_add B c hzd hwd,
    wave_transport_add B c hTz hTw, waveFlux_add d _ hzd hwd, hflux, add_apply,
    Finset.sum_add_distrib, Pi.add_apply]
  abel

private theorem backwardTestWave_smul_smooth {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ} (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c)
    (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (r : ℂ) {z : ST → ℂ} (hz : ContDiff ℝ ∞ z) :
    backwardTestWave B c d (r • z) = r • backwardTestWave B c d z := by
  have hzd := hz.differentiable (by simp)
  have hTz := (wave_transport_smooth hB hc hz).differentiable (by simp)
  have hflux (i : Fin 3) (q : ST) :=
    fderiv_const_smul ((waveFlux_smooth hd hz i).differentiable (by simp) q) r
  funext q
  simp only [backwardTestWave, ← waveFlux_def, wave_transport_smul B c r hzd, wave_transport_smul B c r hTz,
    waveFlux_smul d _ r hzd, hflux, smul_apply, Pi.smul_apply, smul_sub, Finset.smul_sum]

private theorem waveTestOperator_add {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ} (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c)
    (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (u v : backwardWaveTestSpace) (s : ℝ) :
    backwardWaveTestOperator hB hc hd (u + v : backwardWaveTestSpace) s =
      backwardWaveTestOperator hB hc hd u s + backwardWaveTestOperator hB hc hd v s := by
  have hu : ContDiff ℝ ∞ (u : ST → ℂ) ∧ HasCompactSupport (u : ST → ℂ) := u.property
  have hv : ContDiff ℝ ∞ (v : ST → ℂ) ∧ HasCompactSupport (v : ST → ℂ) := v.property
  ext x
  rw [Submodule.coe_add, add_apply, backwardWaveTestOperator_apply hB hc hd hu.1 hu.2,
    backwardWaveTestOperator_apply hB hc hd hv.1 hv.2,
    backwardWaveTestOperator_apply hB hc hd (z := (u : ST → ℂ) + (v : ST → ℂ))
      (hu.1.add hv.1) (hu.2.add hv.2),
    backwardTestWave_add_smooth hB hc hd hu.1 hv.1]
  rfl

private theorem waveTestOperator_smul {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ} (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c)
    (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (r : ℂ) (u : backwardWaveTestSpace) (s : ℝ) :
    backwardWaveTestOperator hB hc hd (r • u : backwardWaveTestSpace) s =
      r • backwardWaveTestOperator hB hc hd u s := by
  have hu : ContDiff ℝ ∞ (u : ST → ℂ) ∧ HasCompactSupport (u : ST → ℂ) := u.property
  ext x
  rw [Submodule.coe_smul, smul_apply, backwardWaveTestOperator_apply hB hc hd hu.1 hu.2,
    backwardWaveTestOperator_apply hB hc hd (z := r • (u : ST → ℂ))
      (hu.1.const_smul r) (hu.2.smul_left (f := fun _ ↦ r)),
    backwardTestWave_smul_smooth hB hc hd r hu.1]
  rfl

section Range

variable {B : ST → Space} {c : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

local notation "W" => backwardWaveWeight h δ γ A t
local notation "Z" => backwardOrthogonalBesselSlice h δ γ A t

/-- The encoded wave range uses all full-line compact smooth tests. -/
noncomputable def backwardWaveEncodedRange : Set (Lp ℂ 2 (backwardSourceMeasure a)) :=
  backwardEncodedTestRange h δ γ A t a (backwardWaveTestOperator hB hc hd)
    (memLp_encoded_backwardWaveTestOperator hB hc hd hh hδ ht hA ha)

private noncomputable def waveEncodedFunction (u : backwardWaveTestSpace) : ST → ℂ :=
  backwardEncode W 1 (fun q ↦ (𝓕 (backwardWaveTestOperator hB hc hd u q.1) : S) q.2)

include hh hδ ht hA ha in
private theorem waveEncodedFunction_memLp (u : backwardWaveTestSpace) :
    MemLp (waveEncodedFunction (h := h) (δ := δ) (γ := γ) (A := A) (t := t) hB hc hd u) 2
      (backwardSourceMeasure a) :=
  memLp_encoded_backwardWaveTestOperator hB hc hd hh hδ ht hA ha u u.property.1 u.property.2

local notation "E" => waveEncodedFunction (h := h) (δ := δ) (γ := γ) (A := A) (t := t) hB hc hd
local notation "hE" => waveEncodedFunction_memLp (γ := γ) hB hc hd hh hδ ht hA ha

/-- Applying the wave, taking the spatial Fourier transform, and encoding
defines a complex-linear map from smooth compact tests to the tail source space. -/
noncomputable def backwardWaveEncodedLinear :
    backwardWaveTestSpace →ₗ[ℂ] Lp ℂ 2 (backwardSourceMeasure a) where
  toFun u := (hE u).toLp (E u)
  map_add' u v := by
    change (hE (u + v)).toLp (E (u + v)) = (hE u).toLp (E u) + (hE v).toLp (E v)
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    refine .of_forall fun q ↦ ?_
    simp only [waveEncodedFunction, backwardEncode, waveTestOperator_add hB hc hd,
      FourierTransform.fourier_add, add_apply, smul_add, Pi.add_apply]
  map_smul' r u := by
    change (hE (r • u)).toLp (E (r • u)) = r • (hE u).toLp (E u)
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    refine .of_forall fun q ↦ ?_
    simp only [waveEncodedFunction, backwardEncode, waveTestOperator_smul hB hc hd,
      fourier_smul, smul_apply, Pi.smul_apply, smul_comm (backwardTotalWeight W 1 q) r]

/-- The encoded wave range is precisely the range of the encoded linear operator. -/
theorem backwardWaveEncodedRange_eq_linearRange :
    backwardWaveEncodedRange (γ := γ) hB hc hd hh hδ ht hA ha =
      LinearMap.range (backwardWaveEncodedLinear (γ := γ) hB hc hd hh hδ ht hA ha) := by
  ext f
  unfold backwardWaveEncodedRange backwardEncodedTestRange
  change (_ ∈ _) ↔ f ∈ LinearMap.range (backwardWaveEncodedLinear (γ := γ) hB hc hd hh hδ ht hA ha)
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u.1, u.2⟩, hu⟩, fun ⟨u, hu⟩ ↦ ⟨⟨u.1, u.2⟩, hu⟩⟩

/-- Orthogonality to the concrete encoded wave range yields the full-line
second-time weak adjoint in the order-minus-five Bessel chart. -/
theorem backwardWaveEncodedRange_weak_second
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (b : ℝ)
    (hmatch : ∀ s i x,
      backwardBesselPhysicalCoefficient ((v i).constant s) ((v i).profile s) x = (B (s, x) i : ℂ))
    (hmatchDeriv : ∀ s i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv s) ((v i).profileDeriv s) x =
        ((fderiv ℝ B (s, x) (1, 0)) i : ℂ))
    (hhalf : ∀ s x, c (s, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 - b)
    (hhalfDeriv : ∀ s x, fderiv ℝ c (s, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (s, y) (1, 0)) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2)
    (hmetric : ∀ s i j x,
      backwardBesselPhysicalCoefficient ((g j i).constant s) ((g j i).profile s) x =
        (d i j (s, x) : ℂ))
    (u : Lp ℂ 2 (backwardSourceMeasure a))
    (hu : u ∈ (Submodule.span ℂ (backwardWaveEncodedRange (γ := γ) hB hc hd hh hδ ht hA ha))ᗮ) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ s, deriv (deriv φ) s • backwardBesselLower 2 (Z u s)) +
        (∫ s, deriv φ s • backwardBesselWeakAdjointB (-3) b v s (Z u s)) =
          ∫ s, φ s • backwardBesselAdjointC (-3) b v g s (Z u s) := by
  refine backwardOrthogonal_weak_second_of_wave v g b hB hc hd hmatch hmatchDeriv hhalf hhalfDeriv hmetric
    hh hδ ht hA ha u (backwardWaveTestOperator hB hc hd)
    (fun _ hz hzc ↦ backwardWaveTestOperator_apply hB hc hd hz hzc)
    (memLp_encoded_backwardWaveTestOperator hB hc hd hh hδ ht hA ha) ?_
  intro z hz hzc
  exact (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span
    (show _ ∈ backwardWaveEncodedRange (γ := γ) hB hc hd hh hδ ht hA ha by
      unfold backwardWaveEncodedRange backwardEncodedTestRange
      exact ⟨⟨z, hz, hzc⟩, rfl⟩))

end Range

end NLW
