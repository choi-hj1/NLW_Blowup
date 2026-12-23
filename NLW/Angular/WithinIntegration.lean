module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Differentiation within a parameter domain under a fixed interval integral

Compactness of the integration interval makes continuity of the parameter jets uniform
near each parameter. A mean value estimate on the intersection of the domain with a
ball then controls the integrated remainder, including at boundary points.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E}

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
private theorem uniform_norm_sub_lt {F : E → ℝ → G}
    (hF : ContinuousOn (uncurry F) (U ×ˢ Icc (0 : ℝ) 1))
    {x : E} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r ∩ U, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F y t - F x t‖ < ε := by
  let K := Icc (0 : ℝ) 1
  let g : E × ℝ → ℝ := fun z ↦ ‖F z.1 z.2 - F x z.2‖
  have hg : ContinuousOn g (U ×ˢ K) :=
    (hF.sub ((hF.uncurry_left x hx).comp continuous_snd.continuousOn fun _ hz ↦ hz.2)).norm
  have hnear : g ⁻¹' Iio ε ∈ 𝓝ˢ[U ×ˢ K] ({x} ×ˢ K) := by
    rw [mem_nhdsSetWithin_iff_forall]
    intro z hz
    have hz₁ : z.1 = x := mem_singleton_iff.mp hz.1
    have hzero : g z = 0 := by simp only [g, hz₁, sub_self, norm_zero]
    exact (hg z ⟨hz₁ ▸ hx, hz.2⟩).preimage_mem_nhdsWithin
      (Iio_mem_nhds (hzero.symm ▸ hε))
  obtain ⟨V, hV, hVK⟩ := generalized_tube_lemma_left isCompact_singleton isCompact_Icc hnear
  rw [nhdsSetWithin_singleton] at hV
  obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r, hr, fun y hy t ht ↦ ?_⟩
  have hyt : (y, t) ∈ g ⁻¹' Iio ε := hVK ⟨hWV ⟨hrW hy.1, hy.2⟩, ht⟩
  exact hyt

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
private theorem intervalIntegrable_slice {F : E → ℝ → G}
    (hF : ContinuousOn (uncurry F) (U ×ˢ Icc (0 : ℝ) 1)) {x : E} (hx : x ∈ U) :
    IntervalIntegrable (F x) volume 0 1 :=
  (hF.uncurry_left x hx).intervalIntegrable_of_Icc zero_le_one

private theorem norm_unit_intervalIntegral_le {f : ℝ → G} {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C) : ‖∫ t in (0 : ℝ)..1, f t‖ ≤ C := by
  have hb : ∀ t ∈ uIoc (0 : ℝ) 1, ‖f t‖ ≤ C := by
    rw [uIoc_of_le zero_le_one]
    exact fun t ht ↦ h t (Ioc_subset_Icc_self ht)
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb

omit [NormedSpace ℝ E] in
private theorem continuousOn_unit_intervalIntegral [CompleteSpace G] {F : E → ℝ → G}
    (hF : ContinuousOn (uncurry F) (U ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) U := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r, hr, h⟩ := uniform_norm_sub_lt hF hx (half_pos hε)
  refine ⟨r, hr, fun y hy hyx ↦ ?_⟩
  rw [dist_eq_norm_sub, ← intervalIntegral.integral_sub (intervalIntegrable_slice hF hy)
    (intervalIntegrable_slice hF hx)]
  exact (norm_unit_intervalIntegral_le (fun t ht ↦ (h y ⟨hyx, hy⟩ t ht).le)).trans_lt
    (half_lt_self hε)

/-- A jointly continuous slice derivative differentiates the fixed interval integral within
a convex parameter domain. The derivative is valid at every point of the domain. -/
theorem hasFDerivWithinAt_unit_intervalIntegral [CompleteSpace G]
    {F : E → ℝ → G} {D : E → ℝ → E →L[ℝ] G} (hU : Convex ℝ U)
    (hF : ContinuousOn (uncurry F) (U ×ˢ Icc (0 : ℝ) 1))
    (hD : ContinuousOn (uncurry D) (U ×ˢ Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivWithinAt (F · t) (D x t) U x)
    {x : E} (hx : x ∈ U) :
    HasFDerivWithinAt (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, D x t) U x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, h⟩ := uniform_norm_sub_lt hD hx hε
  have hball : Metric.ball x r ∩ U ∈ 𝓝[U] x :=
    inter_comm U _ ▸ inter_mem_nhdsWithin U (Metric.ball_mem_nhds x hr)
  filter_upwards [hball] with y hy
  have hDi := intervalIntegrable_slice hD hx
  have hDiy : IntervalIntegrable (fun t ↦ D x t (y - x)) volume 0 1 :=
    (((ContinuousLinearMap.apply ℝ G) (y - x)).continuous.comp_continuousOn
      (hD.uncurry_left x hx)).intervalIntegrable_of_Icc zero_le_one
  rw [ContinuousLinearMap.intervalIntegral_apply hDi,
    ← intervalIntegral.integral_sub (intervalIntegrable_slice hF hy.2)
      (intervalIntegrable_slice hF hx),
    ← intervalIntegral.integral_sub
      ((intervalIntegrable_slice hF hy.2).sub (intervalIntegrable_slice hF hx)) hDiy]
  apply norm_unit_intervalIntegral_le
  intro t ht
  exact ((convex_ball x r).inter hU).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (s := Metric.ball x r ∩ U)
    (fun z hz ↦ (hderiv z hz.2 t ht).mono inter_subset_right)
    (fun z hz ↦ (h z hz t ht).le) ⟨Metric.mem_ball_self hr, hx⟩ hy

/-- The within Taylor coefficients of the fixed interval integral are obtained by integrating
the within Taylor coefficients of the parameter slices. -/
theorem hasFTaylorSeriesUpToOn_unit_intervalIntegral [CompleteSpace G]
    {F : E → ℝ → G} (hU : Convex ℝ U) (hUd : UniqueDiffOn ℝ U)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ Icc (0 : ℝ) 1)) :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, F x t)
      (fun x n ↦ ∫ t in (0 : ℝ)..1, iteratedFDerivWithin ℝ n (F · t) U x) U := by
  let p := ftaylorSeriesWithin ℝ (uncurry F) (U ×ˢ Icc (0 : ℝ) 1)
  have hp : HasFTaylorSeriesUpToOn ∞ (uncurry F) p (U ×ˢ Icc (0 : ℝ) 1) :=
    hF.ftaylorSeriesWithin (hUd.prod uniqueDiffOn_Icc_zero_one)
  let q : E → ℝ → FormalMultilinearSeries ℝ E G := fun x t n ↦
    (p (x, t) n).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ E ℝ)
  have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasFTaylorSeriesUpToOn ∞ (F · t) (q · t) U := by
    let a : E →ᴬ[ℝ] E × ℝ :=
      { toFun := fun x ↦ (x, t)
        linear := LinearMap.inl ℝ E ℝ
        map_vadd' _ _ := by simp
        cont := continuous_id.prodMk continuous_const }
    exact (hp.comp_continuousAffineMap a).mono (fun x hx ↦ ⟨hx, ht⟩)
  have hjoint (n : ℕ) :
      ContinuousOn (uncurry fun x t ↦ q x t n) (U ×ˢ Icc (0 : ℝ) 1) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn
      (hp.cont n (by simp))
  have hIntegral : HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, F x t)
      (fun x n ↦ ∫ t in (0 : ℝ)..1, q x t n) U := by
    constructor
    · intro x hx
      let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) G 0
      change L (∫ t in (0 : ℝ)..1, q x t 0) = _
      rw [← L.intervalIntegral_comp_comm (intervalIntegrable_slice (hjoint 0) hx)]
      exact intervalIntegral.integral_congr fun t ht ↦
        (hslice t (by rwa [uIcc_of_le zero_le_one] at ht)).zero_eq x hx
    · intro n hn x hx
      let L : ContinuousMultilinearMap ℝ (fun _ : Fin n.succ ↦ E) G ≃ₗᵢ[ℝ]
          (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) G) :=
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin n.succ ↦ E) G
      have hcomm : (∫ t in (0 : ℝ)..1, L (q x t n.succ)) =
          L (∫ t in (0 : ℝ)..1, q x t n.succ) := by
        exact LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ)
          (E := ContinuousMultilinearMap ℝ (fun _ : Fin n.succ ↦ E) G)
          (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) G)
          (a := 0) (b := 1) (μ := volume) (by exact L.toLinearIsometry) (fun t ↦ q x t n.succ)
      have hD : ContinuousOn (uncurry fun y t ↦ L (q y t n.succ))
          (U ×ˢ Icc (0 : ℝ) 1) :=
        L.continuous.comp_continuousOn (hjoint n.succ)
      exact (hasFDerivWithinAt_unit_intervalIntegral hU (hjoint n) hD
        (fun y hy t ht ↦ (hslice t ht).fderivWithin n hn y hy) hx).congr_fderiv hcomm
    · intro n _
      exact continuousOn_unit_intervalIntegral (hjoint n)
  refine hIntegral.congr_series fun n hn x hx ↦ intervalIntegral.integral_congr ?_
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact (hslice t ht).eq_iteratedFDerivWithin_of_uniqueDiffOn hn hUd hx

/-- A jointly smooth integrand on the product with the unit interval has a smooth fixed interval
integral within the convex parameter domain, including at its boundary points. -/
theorem contDiffOn_unit_intervalIntegral [CompleteSpace G]
    {F : E → ℝ → G} (hU : Convex ℝ U) (hUd : UniqueDiffOn ℝ U)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) U :=
  (hasFTaylorSeriesUpToOn_unit_intervalIntegral hU hUd hF).contDiffOn

/-- Every iterated within Fréchet derivative of the fixed interval integral is the integral
of the corresponding within derivative of the parameter slice, with the integration variable
held fixed. The formula holds at all points of the parameter domain. -/
theorem iteratedFDerivWithin_unit_intervalIntegral [CompleteSpace G]
    {F : E → ℝ → G} (hU : Convex ℝ U) (hUd : UniqueDiffOn ℝ U)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ Icc (0 : ℝ) 1)) (n : ℕ) {x : E} (hx : x ∈ U) :
    iteratedFDerivWithin ℝ n (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) U x =
      ∫ t in (0 : ℝ)..1, iteratedFDerivWithin ℝ n (F · t) U x := by
  symm
  exact (hasFTaylorSeriesUpToOn_unit_intervalIntegral hU hUd hF)
    |>.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hUd hx

/-- The first within Fréchet derivative of the fixed interval integral commutes with integration
in continuous linear map form. -/
theorem fderivWithin_unit_intervalIntegral [CompleteSpace G]
    {F : E → ℝ → G} (hU : Convex ℝ U) (hUd : UniqueDiffOn ℝ U)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ Icc (0 : ℝ) 1)) {x : E} (hx : x ∈ U) :
    fderivWithin ℝ (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) U x =
      ∫ t in (0 : ℝ)..1, fderivWithin ℝ (F · t) U x := by
  let L := continuousMultilinearCurryFin1 ℝ E G
  have hd := (hasFTaylorSeriesUpToOn_unit_intervalIntegral hU hUd hF)
    |>.hasFDerivWithinAt (by simp) hx
  rw [hd.fderivWithin (hUd x hx)]
  change L (∫ t in (0 : ℝ)..1, iteratedFDerivWithin ℝ 1 (F · t) U x) = _
  calc
    _ = ∫ t in (0 : ℝ)..1, L (iteratedFDerivWithin ℝ 1 (F · t) U x) :=
      (L.toLinearIsometry.intervalIntegral_comp_comm
        (fun t ↦ iteratedFDerivWithin ℝ 1 (F · t) U x)).symm
    _ = _ := intervalIntegral.integral_congr fun t _ ↦ ContinuousLinearMap.ext fun v ↦ by
      change iteratedFDerivWithin ℝ 1 (F · t) U x (Fin.snoc 0 v) = _
      rw [iteratedFDerivWithin_one_apply (hUd x hx), Fin.snoc_zero]

end NLW
