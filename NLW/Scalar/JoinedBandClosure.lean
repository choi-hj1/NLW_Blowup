module

public import NLW.Scalar.FirstBandExclusion
public import NLW.Scalar.LowSignJoin
public import NLW.Scalar.ResolvedRay

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The closed initial band of the joined current

The low diagonal equations and the two-measure identity give the signed
stationary sheets in the ambient resolved coordinates. Their sum is the
original mass, so its upper null gap is a null gap for each sheet. Class (ii)
exclusion applies on the compact intersection with the closed lower band.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The initial closed magnitude band has zero original mass and zero mass
on each joined sheet. The low weak equations retain their separate controls
at zero. The closed high part, including the joining threshold, is assigned
by `lowSignJoinMeasure`. The magnitude and first-circle laws and the two
oriented growth alternatives are needed only on the compact lower band. -/
theorem measure_restrict_firstBand_eq_zero_of_lowSignJoin
    {μ : Measure E} {Y ν : Bool → Measure E}
    [IsFiniteMeasure μ] [∀ s, IsFiniteMeasure (Y s)] [∀ s, IsFiniteMeasure (ν s)]
    {K : Set E} {k e : E → ℝ} {H T : E → E} {β : ℝ → ℝ}
    {α c C D a u n₀ w₀ Ω δ : ℝ} {phase velocity : E → ℝ × ℝ}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hY : ∀ s, ∀ᵐ x ∂Y s, x ∈ K) (hν : ∀ s, ∀ᵐ x ∂ν s, x ∈ K)
    (hk : ContDiff ℝ ∞ k) (hk₀ : ∀ x ∈ K, 0 ≤ k x)
    (hH : Continuous H) (hT : Continuous T) (he : Continuous e)
    (ha : a < 0) (hu : classTwoThreshold < u) (hβ : ContDiffOn ℝ ∞ β (Ioo a u))
    (hzeroβ : HasDerivAt β (1 / Real.sqrt (1 + 2 * α)) 0)
    (hb : ∀ r ∈ Icc 0 classTwoThreshold, 3 / 4 < deriv β r ∧ deriv β r < 5 / 4)
    (herr : ∀ r ∈ Icc 0 classTwoThreshold, |deriv β r - 1| ≤ D)
    (hC : (4 : ℝ) / 3 ≤ C)
    (hdom : ∀ (n : ℕ) B, MeasurableSet B →
      B ⊆ {x | classTwoThreshold ≤ k x ∧ k x ≤ (n : ℝ)} →
      |(ν true).real B - (ν false).real B| ≤ C * μ.real B)
    (hmass : lowTransportMeasure (lowSheetDiagonal k Y true) (deriv β ∘ k) +
      lowTransportMeasure (lowSheetDiagonal k Y false) (deriv β ∘ k) =
        μ.restrict {x | k x < classTwoThreshold})
    (hweak : ∀ s Q, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ {x | k x < classTwoThreshold} →
      (∫ x, (fderiv ℝ Q x (T x - (lowSheetSign s * deriv β (k x)) • H x) +
        (-e x - 2 * c) * Q x) ∂lowSheetDiagonal k Y s) = 0)
    (hjoined : ∀ Q, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      let F := fun x ↦ fderiv ℝ Q x (T x) - (2 * c + e x) * Q x
      (∫ x, fderiv ℝ Q x (H x) ∂μ) =
        (∫ x, F x ∂lowSignJoinCurrent k Y ν true) -
        (∫ x, F x ∂lowSignJoinCurrent k Y ν false))
    (hw₀ : 0 < w₀)
    (hgap : μ {x | |k x - n₀| < w₀} = 0)
    (hklaw : ∀ x ∈ K ∩ {y | k y ≤ n₀}, ∀ v ∈ Icc (-C) C,
      fderiv ℝ k x (H x - v • T x) = ((δ + e x) * v) * k x)
    (hΩ : Ω ≠ 0) (hphase : Continuous phase) (hvelocity : Continuous velocity)
    (hcircle : ∀ x ∈ K ∩ {y | k y ≤ n₀}, (phase x).1 ^ 2 + (phase x).2 ^ 2 = 1)
    (hcomponent : ∀ x ∈ K ∩ {y | k y ≤ n₀}, ∀ v ∈ Icc (-C) C,
      velocity (H x - v • T x) = (-Ω * v * (phase x).2, Ω * v * (phase x).1))
    (hgrowth : ∀ (x : ℝ → E) (v : ℝ → ℝ),
      is_classTwoPath (K ∩ {y | k y ≤ n₀}) k n₀ C (Real.sqrt (1 + 2 * α))
        (4 * D) (lowSignJoinField H T e c) x v →
      0 < limsup (fun t ↦ (∫ s in 0..t, (2 * c + e (x s)) * v s) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + e (x s)) * v s) / t) atTop) :
    μ.restrict {y | k y ≤ n₀} = 0 ∧
      ∀ s, (lowSignJoinMeasure k (deriv β ∘ k) Y μ s).restrict {y | k y ≤ n₀} = 0 := by
  let B : Set E := {y | k y ≤ n₀}
  let m := lowSignJoinMeasure k (deriv β ∘ k) Y μ
  let A := lowSignJoinField H T e c
  obtain ⟨v, _, _, _, hsum, hmfin, hmK, hU, hbound, hdev, hzero, hsmall, hall, hsep⟩ :=
    exists_lowSignJoin_stationarity hK hμ hY hν hk hk₀ hH hT he ha hu hβ hzeroβ hb herr
      hC hdom hmass hweak hjoined
  let U := lowSignJoinControl k (deriv β ∘ k) v
  let (s : Bool) : IsFiniteMeasure (m s) := hmfin s
  have hmle (s : Bool) : m s ≤ μ := by
    rw [← hsum]
    cases s
    · exact Measure.le_add_left le_rfl
    · exact Measure.le_add_right le_rfl
  have hmgap (s : Bool) : m s {x | |k x - n₀| < w₀} = 0 :=
    le_antisymm ((hmle s _).trans_eq hgap) zero_le
  have hB : IsClosed B := isClosed_le hk.continuous continuous_const
  have hmKB (s : Bool) : ∀ᵐ x ∂(m s).restrict B, x ∈ K ∩ B :=
    (ae_restrict_of_ae (hmK s)).and (ae_restrict_mem hB.measurableSet)
  have ht : (0 : ℝ) < classTwoThreshold := by norm_num [classTwoThreshold]
  have hw : 0 < Real.sqrt (1 + 2 * α) := by
    apply lt_of_le_of_ne (Real.sqrt_nonneg _)
    intro h
    have hder := (hb 0 ⟨le_rfl, ht.le⟩).1
    rw [hzeroβ.deriv, ← h, div_zero] at hder
    norm_num at hder
  have hq (x : E) (v : ℝ) : (A x v).2 = (2 * c + e x) * v := by
    exact congrArg Prod.snd (lowSignJoinField_apply H T e c x v)
  have hZ (x : E) (v : ℝ) : (A x v).1 = H x - v • T x := by
    exact congrArg Prod.fst (lowSignJoinField_apply H T e c x v)
  obtain ⟨htrue, hfalse⟩ :=
    measures_restrict_firstBand_eq_zero_of_classTwo_sign_stationarity
      (μ := m) (A := A) (u := U) (K := K ∩ B) (n₀ := n₀) (M := n₀)
      hk hw₀ hmgap (hK.inter_right hB) hmKB (fun s ↦ (hU s).aemeasurable) hbound
      (continuous_lowSignJoinField hH hT he)
      (fun f hf _ _ ↦ hall f hf) (fun s f hf _ hfL ↦ hsep s f hf hfL)
      (fun x hx ↦ ⟨hk₀ x hx.1, hx.2⟩) hw hdev hzero hsmall he (fun x _ v _ ↦ hq x v)
      (fun x hx v hv ↦ by rw [hZ]; exact hklaw x hx v hv)
      hΩ hphase hvelocity hcircle
      (fun x hx v hv ↦ by rw [hZ]; exact hcomponent x hx v hv) hgrowth
  have hμB : μ.restrict B = 0 := by
    rw [← hsum, Measure.restrict_add, htrue, hfalse, add_zero]
  exact ⟨hμB, fun s ↦ Bool.rec hfalse htrue s⟩

section BlowDown

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The ambient resolved magnitude agrees with the original homogeneous
magnitude after recombining the covector, including at radius zero. -/
theorem resolved_rayAmbientMagnitude_eq_blowDown_of_mem
    {k : TorusRayPhase F → ℝ} (hkh : torus_ray_pos_homogeneous k)
    {q : ResolvedRayPhase F} (hq : q ∈ resolvedRayPhaseSet) :
    resolvedRayAmbientMagnitude k q = k (resolvedRayBlowDown q) := by
  rw [(resolved_rayAmbientMagnitude_eventuallyEq k hq.2.2).eq_of_nhds]
  rcases hq.2.1.eq_or_lt with hr | hr
  · have hzero := hkh 2 (by norm_num) (q.1, q.2.1, (0 : F))
    simp only [torusRayFiberScale_apply, smul_zero] at hzero
    have hkzero : k (q.1, q.2.1, (0 : F)) = 0 := by linarith only [hzero]
    simpa only [resolvedRayMagnitude, resolvedRayBlowDown, ← hr, zero_mul, zero_smul]
      using hkzero.symm
  · exact resolved_rayMagnitude_eq_blowDown hkh q hr

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Recombination transports the restriction to any Borel magnitude set. In
particular this takes the closed lower band in resolved coordinates to the
closed lower band of the common covector measure. -/
theorem restrict_map_resolvedRayBlowDown_magnitude
    {μ : Measure (ResolvedRayPhase F)} {k : TorusRayPhase F → ℝ} {B : Set ℝ}
    (hμ : ∀ᵐ q ∂μ, q ∈ resolvedRayPhaseSet) (hk : Measurable k)
    (hkh : torus_ray_pos_homogeneous k) (hB : MeasurableSet B) :
    (μ.map resolvedRayBlowDown).restrict (k ⁻¹' B) =
      (μ.restrict (resolvedRayAmbientMagnitude k ⁻¹' B)).map resolvedRayBlowDown := by
  have hmap : Measurable (resolvedRayBlowDown (E := F)) :=
    (contDiff_resolved_rayBlowDown (n := 0)).continuous.measurable
  have hmag : k ∘ resolvedRayBlowDown =ᵐ[μ] resolvedRayAmbientMagnitude k :=
    hμ.mono fun _ hq ↦ (resolved_rayAmbientMagnitude_eq_blowDown_of_mem hkh hq).symm
  rw [Measure.restrict_map hmap (hk hB)]
  exact congrArg (Measure.map resolvedRayBlowDown) (Measure.restrict_congr_set (hmag.preimage B))

/-- Nullity of a magnitude restriction is equivalent before and after
recombination. This applies to the zero slice as well as to closed bands
and their endpoints. -/
theorem restrict_map_resolvedRayBlowDown_magnitude_eq_zero_iff
    {μ : Measure (ResolvedRayPhase F)} {k : TorusRayPhase F → ℝ} {B : Set ℝ}
    (hμ : ∀ᵐ q ∂μ, q ∈ resolvedRayPhaseSet) (hk : Measurable k)
    (hkh : torus_ray_pos_homogeneous k) (hB : MeasurableSet B) :
    (μ.map resolvedRayBlowDown).restrict (k ⁻¹' B) = 0 ↔
      μ.restrict (resolvedRayAmbientMagnitude k ⁻¹' B) = 0 := by
  rw [restrict_map_resolvedRayBlowDown_magnitude hμ hk hkh hB]
  exact Measure.map_eq_zero_iff
    (contDiff_resolved_rayBlowDown (n := 0)).continuous.measurable.aemeasurable

end BlowDown

end NLW
