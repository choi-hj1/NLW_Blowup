module

public import NLW.Scalar.JoinedBandClosure
public import NLW.Scalar.ResolvedGrowth
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # First-band nullity for the resolved Hamiltonian field

The low diagonal equations yield the separated controls through the joined
stationarity theorem. The resolved Hamiltonian laws and the pointwise weighted
geometry give growth on a ray end. Continuous extensions from the compact
concentration set allow the stationarity test to use the ambient space.
The closed-band conclusion descends to the common covector measure.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

private theorem exists_continuous_extension {X F : Type*} [TopologicalSpace X] [NormalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set X} {f : X → F} (hK : IsClosed K) (hf : ContinuousOn f K) :
    ∃ g : X → F, Continuous g ∧ EqOn g f K := by
  let L := (Module.finBasis ℝ F).equivFunL
  let fK : C(K, Fin (Module.finrank ℝ F) → ℝ) :=
    ⟨fun q ↦ L (f q), L.continuous.comp hf.domRestrict⟩
  obtain ⟨g, hg⟩ := fK.exists_restrict_eq hK
  refine ⟨fun q ↦ L.symm (g q), L.symm.continuous.comp g.continuous, ?_⟩
  intro q hq
  have h := congrArg (fun G : C(K, Fin (Module.finrank ℝ F) → ℝ) ↦ G ⟨q, hq⟩) hg
  change g q = L (f q) at h
  change L.symm (g q) = f q
  rw [h, L.symm_apply_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ : ℝ}

local notation "W" => resolvedRayVelocity k m Ω δ
local notation "e" => resolvedRayError k m Ω
local notation "kR" => resolvedRayAmbientMagnitude k

/-- The joined mass and each joined sheet vanish on the closed first band.
The original mass, obtained by recombining radius and direction, vanishes on
the corresponding closed band, including the zero covector and the upper
endpoint. With `n₀ = n 0`, the last conclusion supplies the initial-band
premise of `measure_torus_ray_positive_bands_eq_zero_of_two_measures`. -/
theorem measure_restrict_resolved_first_band_eq_zero
    {μ : Measure (ResolvedRayPhase E)} {Y ν : Bool → Measure (ResolvedRayPhase E)}
    [IsFiniteMeasure μ] [∀ s, IsFiniteMeasure (Y s)] [∀ s, IsFiniteMeasure (ν s)]
    {K : Set (ResolvedRayPhase E)} {β : ℝ → ℝ}
    {α c C D a u n₀ w₀ : ℝ}
    (hK : IsCompact K) (hphase : K ⊆ resolvedRayPhaseSet)
    (hμ : ∀ᵐ q ∂μ, q ∈ K) (hY : ∀ s, ∀ᵐ q ∂Y s, q ∈ K)
    (hν : ∀ s, ∀ᵐ q ∂ν s, q ∈ K)
    (hk : ∀ z, z.2.2 ≠ 0 → ContDiffAt ℝ ∞ k z)
    (hkm : Measurable k) (hkh : torus_ray_pos_homogeneous k)
    (hm : ∀ q ∈ K, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hp : ∀ q ∈ K, 0 < k (resolvedRayUnit q))
    (hΩ : Ω.1 ≠ 0) (hδ : δ < 1) (hc : 3 / 4 ≤ c) (hα : 0 ≤ α)
    (ha : a < 0) (hu : classTwoThreshold < u) (hβ : ContDiffOn ℝ ∞ β (Ioo a u))
    (hzeroβ : HasDerivAt β (1 / Real.sqrt (1 + 2 * α)) 0)
    (hb : ∀ r ∈ Icc 0 classTwoThreshold, 3 / 4 < deriv β r ∧ deriv β r < 5 / 4)
    (herr : ∀ r ∈ Icc 0 classTwoThreshold, |deriv β r - 1| ≤ D)
    (hC : (4 : ℝ) / 3 ≤ C)
    (hdom : ∀ (n : ℕ) B, MeasurableSet B →
      B ⊆ {q | classTwoThreshold ≤ kR q ∧ kR q ≤ (n : ℝ)} →
      |(ν true).real B - (ν false).real B| ≤ C * μ.real B)
    (hmass : lowTransportMeasure (lowSheetDiagonal kR Y true) (deriv β ∘ kR) +
      lowTransportMeasure (lowSheetDiagonal kR Y false) (deriv β ∘ kR) =
        μ.restrict {q | kR q < classTwoThreshold})
    (hweak : ∀ s Q, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ {q | kR q < classTwoThreshold} →
      (∫ q, (fderiv ℝ Q q (W q 0 - W q 1 - (lowSheetSign s * deriv β (kR q)) • W q 0) +
        (-e q - 2 * c) * Q q) ∂lowSheetDiagonal kR Y s) = 0)
    (hjoined : ∀ Q, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      let F := fun q ↦ fderiv ℝ Q q (W q 0 - W q 1) - (2 * c + e q) * Q q
      (∫ q, fderiv ℝ Q q (W q 0) ∂μ) =
        (∫ q, F q ∂lowSignJoinCurrent kR Y ν true) -
        (∫ q, F q ∂lowSignJoinCurrent kR Y ν false))
    (hw₀ : 0 < w₀)
    (hgap : (μ.map resolvedRayBlowDown) {q | |k q - n₀| < w₀} = 0)
    {orientation : ResolvedRayOrientation (K ∩ {q | kR q ≤ n₀}) W C}
    (geometry : ResolvedRayWeightedGeometry orientation (Real.sqrt (1 + 2 * α))) :
    μ.restrict {q | kR q ≤ n₀} = 0 ∧
      (∀ s, (lowSignJoinMeasure kR (deriv β ∘ kR) Y μ s).restrict {q | kR q ≤ n₀} = 0) ∧
      (μ.map resolvedRayBlowDown).restrict (k ⁻¹' Iic n₀) = 0 := by
  have hk₂ q (hq : q ∈ K) : ContDiffAt ℝ 2 k (resolvedRayUnit q) := by
    have hdir : (resolvedRayUnit q).2.2 ≠ 0 := by
      change q.2.2.2 ≠ 0
      exact norm_ne_zero_iff.mp ((hphase hq).2.2.trans_ne one_ne_zero)
    exact (hk _ hdir).of_le (by norm_num)
  have hmag : ContDiff ℝ ∞ kR := contDiff_resolved_rayAmbientMagnitude hk
  have hphaseμ : ∀ᵐ q ∂μ, q ∈ resolvedRayPhaseSet := hμ.mono fun _ hq ↦ hphase hq
  have hgapR : μ {q | |kR q - n₀| < w₀} = 0 := by
    let B : Set ℝ := {r | |r - n₀| < w₀}
    have hB : MeasurableSet B :=
      isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const |>.measurableSet
    exact Measure.restrict_eq_zero.mp
      ((restrict_map_resolvedRayBlowDown_magnitude_eq_zero_iff hphaseμ hkm hkh hB).mp
        (Measure.restrict_eq_zero.mpr hgap))
  have hW (v : ℝ) : ContinuousOn (fun q ↦ W q v) K := by
    intro q hq
    have h := contDiffAt_resolved_rayVelocity (n := 1) (δ := δ) (p := (q, v))
      Ω (hk₂ q hq) (hm q hq)
    have hv : ContDiffAt ℝ 1 (fun z : ResolvedRayPhase E ↦ (z, v)) q :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (h.comp q hv).continuousAt.continuousWithinAt
  have he : ContinuousOn e K := by
    intro q hq
    exact (contDiffAt_resolved_rayError (n := 1) Ω (hk₂ q hq) (hm q hq)
      (hp q hq)).continuousAt.continuousWithinAt
  obtain ⟨H, hH, hHeq⟩ := exists_continuous_extension hK.isClosed (hW 0)
  obtain ⟨T, hT, hTeq⟩ := exists_continuous_extension hK.isClosed ((hW 0).sub (hW 1))
  obtain ⟨error, herror, heeq⟩ := exists_continuous_extension hK.isClosed he
  have hH₀ q (hq : q ∈ K) : H q = W q 0 := hHeq hq
  have hT₀ q (hq : q ∈ K) : T q = W q 0 - W q 1 := hTeq hq
  have hfield q (hq : q ∈ K) (v : ℝ) : H q - v • T q = W q v := by
    have hv := resolved_rayVelocity_sub_of_control k m Ω δ q v 0
    rw [sub_zero] at hv
    rw [hH₀ q hq, hT₀ q hq, sub_eq_add_neg, ← smul_neg, neg_sub, add_comm, ← hv,
      sub_add_cancel]
  have h₀ q (hq : q ∈ K) : 0 ≤ kR q := by
    rw [resolved_rayAmbientMagnitude_eq (hphase hq)]
    exact mul_nonneg (hphase hq).2.1 (hp q hq).le
  have hweak' s Q (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
      (hQs : tsupport Q ⊆ {q | kR q < classTwoThreshold}) :
      (∫ q, (fderiv ℝ Q q (T q - (lowSheetSign s * deriv β (kR q)) • H q) +
        (-error q - 2 * c) * Q q) ∂lowSheetDiagonal kR Y s) = 0 := by
    refine (integral_congr_ae ?_).trans (hweak s Q hQ hQc hQs)
    exact (ae_restrict_of_ae (hY s)).mono fun q hq ↦ by
      dsimp only
      rw [hT₀ q hq, hH₀ q hq, heeq hq]
  have hjoined' Q (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) :
      let F := fun q ↦ fderiv ℝ Q q (T q) - (2 * c + error q) * Q q
      (∫ q, fderiv ℝ Q q (H q) ∂μ) =
        (∫ q, F q ∂lowSignJoinCurrent kR Y ν true) -
        (∫ q, F q ∂lowSignJoinCurrent kR Y ν false) := by
    have hcurrent s : ∀ᵐ q ∂lowSignJoinCurrent kR Y ν s, q ∈ K :=
      ae_add_measure_iff.mpr ⟨ae_restrict_of_ae (hY s), ae_restrict_of_ae (hν s)⟩
    have hleft := integral_congr_ae (f := fun q ↦ fderiv ℝ Q q (H q))
      (g := fun q ↦ fderiv ℝ Q q (W q 0)) (hμ.mono fun q hq ↦ by
        dsimp only
        rw [hH₀ q hq])
    have hright s := integral_congr_ae
      (f := fun q ↦ fderiv ℝ Q q (T q) - (2 * c + error q) * Q q)
      (g := fun q ↦ fderiv ℝ Q q (W q 0 - W q 1) - (2 * c + e q) * Q q)
      ((hcurrent s).mono fun q hq ↦ by
        dsimp only
        rw [hT₀ q hq, heeq hq])
    dsimp only
    rw [hleft, hright true, hright false]
    exact hjoined Q hQ hQc
  have hlaw q (hq : q ∈ K ∩ {z | kR z ≤ n₀}) v (_ : v ∈ Icc (-C) C) :
      fderiv ℝ kR q (H q - v • T q) = ((δ + error q) * v) * kR q := by
    rw [hfield q hq.1, heeq hq.1]
    exact fderiv_resolved_rayAmbientMagnitude_velocity Ω δ v q (hphase hq.1).2.2 hkh
      ((hk₂ q hq.1).differentiableAt (by norm_num)) ((hm q hq.1).differentiableAt (by norm_num))
      (hp q hq.1)
  have hcomponent q (hq : q ∈ K ∩ {z | kR z ≤ n₀}) v (_ : v ∈ Icc (-C) C) :
      resolvedRayTimeCircle (H q - v • T q) =
        (-Ω.1 * v * (resolvedRayTimeCircle q).2, Ω.1 * v * (resolvedRayTimeCircle q).1) := by
    rw [hfield q hq.1]
    simpa only [resolvedRayTimeCircle_apply] using resolved_ray_timeCircle_velocity k m Ω δ v q
  have hgrowth (x : ℝ → ResolvedRayPhase E) (v : ℝ → ℝ)
      (hpath : is_classTwoPath (K ∩ {q | kR q ≤ n₀}) kR n₀ C (Real.sqrt (1 + 2 * α))
        (4 * D) (lowSignJoinField H T error c) x v) :
      0 < limsup (fun t ↦ (∫ s in 0..t, (2 * c + error (x s)) * v s) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + error (x s)) * v s) / t) atTop := by
    have hx t := (hpath.1 (mem_univ t)).1
    -- The joined path already carries the low-band copy modulus on each connected interval.
    have hresolved : is_classTwoPath (K ∩ {q | kR q ≤ n₀}) kR n₀ C (Real.sqrt (1 + 2 * α))
        (4 * D) (resolvedRayActionField k m Ω δ c) x v := by
      obtain ⟨hmap, hrange, hv, hac, hbound, hderiv, hcontrol⟩ := hpath
      refine ⟨hmap, hrange, hv, hac, hbound, hderiv.mono (fun t ht ↦ ?_), hcontrol⟩
      rw [lowSignJoinField_apply, hfield _ (hx t)] at ht
      simpa only [resolvedRayActionField_apply] using ht
    have hw : 1 ≤ Real.sqrt (1 + 2 * α) :=
      Real.one_le_sqrt.mpr (by linarith only [hα])
    have herrpath s : error (x s) = e (x s) := heeq (hx s)
    simp only [herrpath]
    exact geometry.classTwo_growth hresolved (inter_subset_left.trans hphase)
      (fun q hq ↦ hk₂ q hq.1) (fun q hq ↦ hm q hq.1) hkh (fun q hq ↦ hp q hq.1) hδ hw hc
  obtain ⟨hresolved, hsheets⟩ := measure_restrict_firstBand_eq_zero_of_lowSignJoin
    hK hμ hY hν hmag h₀ hH hT herror ha hu hβ hzeroβ hb herr hC hdom hmass hweak' hjoined'
    hw₀ hgapR hlaw hΩ resolvedRayTimeCircle.continuous resolvedRayTimeCircle.continuous
    (fun _ hq ↦ resolved_ray_timeCircle_unit (hphase hq.1)) hcomponent hgrowth
  exact ⟨hresolved, hsheets, (restrict_map_resolvedRayBlowDown_magnitude_eq_zero_iff
    hphaseμ hkm hkh measurableSet_Iic).mpr hresolved⟩

end NLW
