module

public import NLW.Radial.JoinedKernelSupports

import all NLW.Radial.JoinedKernelSupports
import NLW.Cauchy.CompactIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Native descent of the joined kernel averages -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

private theorem norm_shell_direction (y : UnitSphere) : ‖(y : Space)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using y.property

/-- The polar projection from native physical coordinates to the regular Cartesian chart. -/
@[expose] noncomputable def joinedNativePolarPoint (z : Annulus) : Space :=
  Real.sinh z.1 • (z.2.2 : Space)

/-- The polar projection is continuous even at the axis. -/
theorem continuous_joinedNativePolarPoint : Continuous joinedNativePolarPoint :=
  (Real.continuous_sinh.comp continuous_fst).smul
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))

private theorem joined_native_polar_dist (z : Annulus) (hz : 0 ≤ z.1) :
    hyperbolicChartDist (joinedNativePolarPoint z) 0 = z.1 := by
  rw [joined_hyperbolic_distance_pole, joinedNativePolarPoint, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr hz), norm_shell_direction, mul_one, Real.arsinh_sinh]

/-- Read the actual physical exterior average on the native radial, torus and sphere coordinates. -/
@[expose] noncomputable def joinedNativeBallAverage
    (ν : Measure Space) (α L K τ η : ℝ) (v w : ℝ × ℝ)
    (f : OuterTorus → Space → ℝ) (z : Annulus) : ℝ :=
  joinedHyperbolicTorusAverage ν joinedSquaredDistanceProfile τ
    (joinedHyperbolicKernelMass joinedSquaredDistanceProfile τ) joinedSmoothAverageProfile v w η
    (fun a y ↦ (1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist y 0))) *
      f a y) z.2.1 (joinedNativePolarPoint z)

/-- The ball term already vanishes on a collar of the seam when its width
is smaller than the distance between the seam and the partition. -/
theorem joinedNativeBallAverage_eq_zero {α L K τ η : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hτ : 0 < τ)
    (ν : Measure Space) (v w : ℝ × ℝ) {f : OuterTorus → Space → ℝ}
    (hf : Continuous (uncurry f)) (z : Annulus) (hz : 0 ≤ z.1)
    (hgap : radialXi α L (11 * K / 10) + τ ≤ z.1) :
    joinedNativeBallAverage ν α L K τ η v w f z = 0 := by
  exact joinedHyperbolicTorusAverage_partition_eq_zero hα hL hK hτ ν
    (fun _ hs ↦ joinedSquaredDistanceProfile_eq_zero hs) _ joinedSmoothAverageProfile v w η hf _
    ((joined_native_polar_dist z hz).symm ▸ hgap)

/-- The partition makes the physical integration domain a compact Cartesian ball.
The integral on this ball is the full physical average, with its original measure. -/
theorem joinedNativeBallAverage_eq_restrict {α L K τ η : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (v w : ℝ × ℝ) {f : OuterTorus → Space → ℝ} (hf : Continuous (uncurry f))
    (z : Annulus) :
    joinedNativeBallAverage hyperbolicChartVolume α L K τ η v w f z =
      joinedNativeBallAverage
        (hyperbolicChartVolume.restrict (Metric.closedBall 0 (Real.sinh (radialXi α L K))))
        α L K τ η v w f z := by
  have hr : Continuous (fun y : Space ↦ hyperbolicChartDist y 0) := by
    simp_rw [joined_hyperbolic_distance_pole]
    exact (Real.contDiff_arsinh (n := ∞)).continuous.comp continuous_norm
  have hk : Continuous (radialKappa α L) := by unfold radialKappa; fun_prop
  have hg : Continuous (uncurry (fun (a : OuterTorus) (y : Space) ↦
      (1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist y 0))) * f a y)) :=
    (continuous_const.sub ((contDiff_joinedShellErrorCutoff K).continuous.comp
      (hk.comp (hr.comp continuous_snd)))).mul hf
  unfold joinedNativeBallAverage
  rw [joinedHyperbolicTorusAverage_eq_integral_periodicKernel _ _ _ _ _ _ _ _ hg,
    joinedHyperbolicTorusAverage_eq_integral_periodicKernel _ _ _ _ _ _ _ _ hg]
  rw [← setIntegral_univ (μ := hyperbolicChartVolume)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
  intro y hy
  have hdist : radialXi α L K < hyperbolicChartDist y 0 := by
    rw [joined_hyperbolic_distance_pole, ← Real.sinh_lt_sinh, Real.sinh_arsinh]
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy.2
  have hκ : radialKappa α L (hyperbolicChartDist y 0) ≤ 11 * K / 10 := by
    have he : Real.exp (-2 * hyperbolicChartDist y 0) ≤ Real.exp (-2 * radialXi α L K) :=
      Real.exp_le_exp.mpr (by linarith only [hdist])
    have hle : radialKappa α L (hyperbolicChartDist y 0) ≤
        radialKappa α L (radialXi α L K) :=
      div_le_div_of_nonneg_right he (mul_pos hα hL).le
    rw [radialKappa_radialXi hα hL hK] at hle
    linarith only [hle, hK]
  simp only [joinedShellErrorCutoff_eq_one hK hκ, sub_self, zero_mul, integral_zero, mul_zero]

private theorem hyperbolicChartVolume_le_volume : hyperbolicChartVolume ≤ volume := by
    apply Measure.le_iff.mpr
    intro t ht
    rw [hyperbolicChartVolume, withDensity_apply _ ht, ← setLIntegral_one t]
    apply lintegral_mono
    intro y
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply inv_le_one_of_one_le₀
    change 1 ≤ Real.sqrt (1 + ‖y‖ ^ 2)
    exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖y‖])

/-- The actual ball average has an all-orders Cartesian lift after the supported
integral is restricted to the compact physical chart. -/
theorem contDiff_joinedNativeBallAverage_cartesian {α L K τ η : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hτ : τ ≠ 0) (hη : η ≠ 0)
    (v w : ℝ × ℝ) (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    {f : OuterTorus → Space → ℝ} (hf : Continuous (uncurry f)) :
    ∃ B : (ℝ × ℝ) × Space → ℝ, ContDiff ℝ ∞ B ∧
      ∀ (r : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        B (θ, Real.sinh r • (y : Space)) =
          joinedNativeBallAverage hyperbolicChartVolume α L K τ η v w f
            (r, (↑θ.1, ↑θ.2), y) := by
  let s := Metric.closedBall (0 : Space) (Real.sinh (radialXi α L K))
  let chart : C(s, Space) := ⟨Subtype.val, continuous_subtypeVal⟩
  let ν := hyperbolicChartVolume.comap (Subtype.val : s → Space)
  let g := fun (a : OuterTorus) (y : Space) ↦
    (1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist y 0))) * f a y
  have hmap : ν.map chart = hyperbolicChartVolume.restrict s :=
    map_comap_subtypeVal Metric.isClosed_closedBall.measurableSet _
  let : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : IsFiniteMeasure ν := ⟨by
    change (hyperbolicChartVolume.comap (Subtype.val : s → Space)) univ < ⊤
    rw [comap_subtypeVal_apply Metric.isClosed_closedBall.measurableSet, image_univ,
      Subtype.range_coe]
    exact (hyperbolicChartVolume_le_volume s).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hr : Continuous (fun y : Space ↦ hyperbolicChartDist y 0) := by
    simp_rw [joined_hyperbolic_distance_pole]
    exact (Real.contDiff_arsinh (n := ∞)).continuous.comp continuous_norm
  have hk : Continuous (radialKappa α L) := by unfold radialKappa; fun_prop
  have hg : Continuous (uncurry g) :=
    (continuous_const.sub ((contDiff_joinedShellErrorCutoff K).continuous.comp
      (hk.comp (hr.comp continuous_snd)))).mul hf
  refine ⟨fun q ↦ joinedHyperbolicTorusAverage (ν.map chart) joinedSquaredDistanceProfile τ
      (joinedHyperbolicKernelMass joinedSquaredDistanceProfile τ) joinedSmoothAverageProfile v w η
      g (↑q.1.1, ↑q.1.2) q.2,
    contDiff_joinedHyperbolicTorusAverage_native_lift ν chart
    contDiff_joinedSquaredDistanceProfile hτ _ joinedSmoothAverageProfile
    contDiff_joinedSmoothAverageProfile v w hη hdet hg, ?_⟩
  intro r θ y
  rw [joinedNativeBallAverage_eq_restrict hα hL hK v w hf, hmap]
  rfl

section Shell

variable {G : Type*} [Group G] [MeasurableSpace G] [MulAction G UnitSphere]

/-- The native outer average uses the actual periodized cylinder shifts
and the normalized rotation profile. -/
@[expose] noncomputable def joinedNativeShellAverage
    (haar : Measure G) (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (ε K τ η radius : ℝ) (v w : ℝ × ℝ)
    (f : AcousticCylinder 1 → UnitSphere → ℝ) (z : Annulus) : ℝ :=
  joinedShellRotationAverage joinedSmoothAverageProfile v w τ η haar
    (joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius)
    (fun q y ↦ joinedShellErrorCutoff K (1 + ε * q.1) * f q y)
    (z.1, z.2.1) z.2.2

/-- The actual shell average vanishes on both sides of the extended shell. -/
theorem joinedNativeShellAverage_eq_zero {ε K τ η radius : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hτ : 0 < τ)
    (hl : ε * τ < 1 / 8) (hu : ε * τ < K / 10)
    (haar : Measure G) (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ) (v w : ℝ × ℝ)
    {f : AcousticCylinder 1 → UnitSphere → ℝ} (hf : Continuous (uncurry f))
    (hs : ∀ q y, 1 + ε * q.1 < 1 / 4 → f q y = 0) (z : Annulus)
    (hz : 1 + ε * z.1 ≤ 1 / 8 ∨ 14 * K / 10 ≤ 1 + ε * z.1) :
    joinedNativeShellAverage haar rotation ε K τ η radius v w f z = 0 :=
  joinedShellRotationAverage_partition_eq_zero joinedSmoothAverageProfile v w η
    hε hτ hK hl hu haar _ hf hs _ _ hz

end Shell

/-- The shell integral on the padded chart is the integral on the matching
physical annulus with its absolute radial Jacobian and the forward clock shift. -/
theorem integral_joined_extended_shell_chart {ε α L K floor R : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hK : 1 / 2 ≤ K) (hl : 0 < floor)
    (Ω : ℝ × ℝ) {H : ℝ → ℝ} (hH : Continuous H) (F : C(Annulus, ℝ)) :
    (∫ q, F q ∂((volume.restrict (Icc ((floor - 1) / ε) ((14 * K / 10 - 1) / ε))).prod
        (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure))) =
      ∫ q, F (joinedAnnularChart ε α L Ω H q)
        ∂joinedAnnularJacobianMeasure ε α L R
          (radialXi α L (14 * K / 10)) (radialXi α L floor) := by
  have hm := measurePreserving_joinedAnnularChart (R := R)
    (a := radialXi α L (14 * K / 10)) (b := radialXi α L floor) hε hα hL Ω hH
  rw [image_joined_shell_extension hε hα hL hK hl] at hm
  rw [← hm.map_eq]
  exact integral_map hm.measurable.aemeasurable F.continuous.aestronglyMeasurable

/-- The full-line radial integral of a shell term with the partition support
equals its physical-annulus integral with the signed clock's absolute Jacobian.
The formula also applies when the radial kernel has been differentiated. -/
theorem integral_joined_shell_radial_descent {ε α L K floor low : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hK : 1 / 2 ≤ K) (hl : 0 < floor)
    (hlow : floor ≤ low) (P A : ℝ → ℝ)
    (hA : ∀ y, 1 + ε * y ∉ Icc low (13 * K / 10) → A y = 0) :
    (∫ y, P y * A y) =
      ∫ ξ in Icc (radialXi α L (14 * K / 10)) (radialXi α L floor),
        (2 * radialKappa α L ξ / ε) *
          (P (radialOuterCoordinate ε α L id ξ) * A (radialOuterCoordinate ε α L id ξ)) := by
  let a := radialXi α L (14 * K / 10)
  let b := radialXi α L floor
  let X := radialOuterCoordinate ε α L id
  let s := Icc ((floor - 1) / ε) ((14 * K / 10 - 1) / ε)
  have hK' : 0 < K := by linarith only [hK]
  calc
    _ = ∫ y in s, P y * A y := by
      rw [← setIntegral_univ (μ := (volume : Measure ℝ))]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ s)
      intro y hy
      rw [hA y ?_, mul_zero]
      intro ht
      apply hy.2
      refine ⟨(div_le_iff₀ hε).2 ?_, (le_div_iff₀ hε).2 ?_⟩
      · linarith only [ht.1, hlow]
      · linarith only [ht.2, hK']
    _ = ∫ ξ in X '' Icc a b, P ξ * A ξ := by
      rw [image_joined_shell_extension hε hα hL hK hl]
    _ = _ := by
      have hj (ξ : ℝ) : 0 < 2 * radialKappa α L ξ / ε :=
        div_pos (mul_pos (by norm_num) (radial_kappa_pos hα hL)) hε
      have hd (ξ : ℝ) := hasDerivAt_annularOuterCoordinate ε α L ξ
      have hinj : Injective X :=
        (strictAnti_of_deriv_neg fun ξ ↦ by
          rw [(hd ξ).deriv]
          exact neg_neg_of_pos (hj ξ)).injective
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
        (fun ξ _ ↦ (hd ξ).hasDerivWithinAt) hinj.injOn (fun y ↦ P y * A y)]
      simp only [abs_neg, abs_of_pos (hj _), smul_eq_mul, a, b]

section ShellIntegral

variable {G : Type*} [Group G] [MeasurableSpace G] [MulAction G UnitSphere]

/-- The shell kernel integral runs over the same padded annulus as the
clock change. Its angular displacements remain the original periodized steps. -/
theorem joinedNativeShellAverage_eq_radial_descent {ε α L K τ η radius : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hK : 1 / 2 ≤ K) (hτ : 0 < τ)
    (haar : Measure G) (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ) (v w : ℝ × ℝ)
    {f : AcousticCylinder 1 → UnitSphere → ℝ} (hf : Continuous (uncurry f))
    (hs : ∀ q y, 1 + ε * q.1 < 1 / 4 → f q y = 0) (z : Annulus) :
    joinedNativeShellAverage haar rotation ε K τ η radius v w f z =
      ∫ g, joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius g *
        (∫ ξ in Icc (radialXi α L (14 * K / 10)) (radialXi α L (1 / 8)),
          (2 * radialKappa α L ξ / ε) *
            (joinedRadialAverageKernel joinedSmoothAverageProfile τ z.1
                (radialOuterCoordinate ε α L id ξ) *
              (∫ st : ℝ × ℝ, (joinedSmoothAverageProfile.toFun st.1 *
                  joinedSmoothAverageProfile.toFun st.2) *
                (joinedShellErrorCutoff K (radialKappa α L ξ) *
                  f (radialOuterCoordinate ε α L id ξ,
                    z.2.1 + (acousticAngleStep 1 v (τ * st.1) +
                      acousticAngleStep 1 w (τ * η * st.2))) (g • z.2.2))
                ∂((volume : Measure ℝ).restrict (Icc (-1) 1)).prod
                  ((volume : Measure ℝ).restrict (Icc (-1) 1))))) ∂haar := by
  have hK' : 0 < K := by linarith only [hK]
  unfold joinedNativeShellAverage joinedShellRotationAverage
  apply integral_congr_ae
  refine Eventually.of_forall fun g ↦ congrArg
    (fun t ↦ joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius g * t) ?_
  have hc : Continuous (fun q : AcousticCylinder 1 ↦ joinedShellErrorCutoff K (1 + ε * q.1) *
      f q (g • z.2.2)) :=
    ((contDiff_joinedShellErrorCutoff K).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_fst))).mul
      (hf.comp (continuous_id.prodMk continuous_const))
  rw [acoustic_directional_average_eq_joinedRadialAverageKernel
    joinedSmoothAverageProfile v w η hτ hc]
  let A := fun y : ℝ ↦
    ∫ st : ℝ × ℝ, (joinedSmoothAverageProfile.toFun st.1 * joinedSmoothAverageProfile.toFun st.2) *
      (joinedShellErrorCutoff K (1 + ε * y) *
        f (y, z.2.1 + (acousticAngleStep 1 v (τ * st.1) +
          acousticAngleStep 1 w (τ * η * st.2))) (g • z.2.2))
      ∂((volume : Measure ℝ).restrict (Icc (-1) 1)).prod
        ((volume : Measure ℝ).restrict (Icc (-1) 1))
  have hA (y : ℝ) (hy : 1 + ε * y ∉ Icc (1 / 4) (13 * K / 10)) : A y = 0 := by
    by_cases hlo : 1 + ε * y < 1 / 4
    · have he (θ : OuterTorus) : f (y, θ) (g • z.2.2) = 0 := hs _ _ hlo
      simp only [A, he, mul_zero, integral_zero]
    · have hhi : 13 * K / 10 ≤ 1 + ε * y := by
        by_contra! h
        exact hy ⟨le_of_not_gt hlo, h.le⟩
      simp only [A, joinedShellErrorCutoff_eq_zero hK' hhi, zero_mul, mul_zero, integral_zero]
  change (∫ y, joinedRadialAverageKernel joinedSmoothAverageProfile τ z.1 y * A y) = _
  rw [integral_joined_shell_radial_descent hε hα hL hK (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4) _ A hA]
  have hk (ξ : ℝ) : 1 + ε * radialOuterCoordinate ε α L id ξ = radialKappa α L ξ := by
    change 1 + ε * ((radialKappa α L ξ - 1) / ε) = _
    field_simp
    ring
  simp only [A, hk]

end ShellIntegral

/-- A shell kernel applies an arbitrary radial density on the directional
box and keeps the original angular and Haar weights. -/
@[expose] noncomputable def joinedNativeShellBox {G : Type*}
    [Group G] [MeasurableSpace G] [MulAction G UnitSphere]
    (haar : Measure G) (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (τ η radius : ℝ) (v w : ℝ × ℝ) (b₀ : ℝ → ℝ)
    (f : AcousticCylinder 1 → UnitSphere → ℝ) (z : Annulus) : ℝ :=
  ∫ g, joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius g *
    (∫ a, (b₀ a.1 * (joinedSmoothAverageProfile.toFun a.2.1 *
        joinedSmoothAverageProfile.toFun a.2.2)) *
      f ((z.1, z.2.1) + acousticAverageStep 1 v w τ η a) (g • z.2.2) ∂acousticAverageBox) ∂haar

/-- The signed output derivative of the radial kernel in rescaled
displacement coordinates. The integration measure stays fixed on the box. -/
@[expose] noncomputable def joinedNativeShellDerivativeProfile (τ t : ℝ) : ℝ :=
  -deriv joinedSmoothAverageProfile.toFun t / τ

/-- The differentiated acoustic profile remains continuous. -/
theorem continuous_joinedNativeShellDerivativeProfile (τ : ℝ) :
    Continuous (joinedNativeShellDerivativeProfile τ) := by
  have h : ContDiff ℝ ∞ (deriv joinedSmoothAverageProfile.toFun) :=
    ContDiff.deriv' (by simpa using contDiff_joinedSmoothAverageProfile)
  exact h.continuous.neg.div_const τ

/-- The signed box weight represents the exterior radial derivative under
the radial change of variables, including the Lebesgue Jacobian. -/
theorem joinedNativeShellDerivativeProfile_eq_kernel {τ : ℝ} (hτ : 0 < τ) (x t : ℝ) :
    joinedNativeShellDerivativeProfile τ t =
      τ * deriv (fun s ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ s (x + τ * t)) x := by
  have he : (x + τ * t - x) / τ = t := by
    field_simp
    ring
  rw [joinedNativeShellDerivativeProfile,
    (hasDerivAt_joinedRadialAverageKernel joinedSmoothAverageProfile hτ x (x + τ * t)).deriv, he]
  field_simp

/-- Support of the input weight keeps the box kernel inside the padded
annulus. This applies in particular to the differentiated box weight. -/
theorem joinedNativeShellBox_eq_zero {G : Type*}
    [Group G] [MeasurableSpace G] [MulAction G UnitSphere]
    {ε K τ η radius floor low : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hl : ε * τ < low - floor) (hu : ε * τ < K / 10)
    (haar : Measure G) (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (v w : ℝ × ℝ) (b₀ : ℝ → ℝ)
    {f : AcousticCylinder 1 → UnitSphere → ℝ}
    (hf : ∀ q y, 1 + ε * q.1 ∉ Icc low (13 * K / 10) → f q y = 0)
    (z : Annulus) (hz : 1 + ε * z.1 ≤ floor ∨ 14 * K / 10 ≤ 1 + ε * z.1) :
    joinedNativeShellBox haar rotation τ η radius v w b₀ f z = 0 := by
  let I := Icc (-1 : ℝ) 1
  have hbox : acousticAverageBox =
      (volume : Measure AcousticAverageCoordinates).restrict (I ×ˢ (I ×ˢ I)) := by
    simp only [I, acousticAverageBox, Measure.volume_eq_prod, Measure.prod_restrict]
  have hv (g : G) : (∫ a, (b₀ a.1 * (joinedSmoothAverageProfile.toFun a.2.1 *
        joinedSmoothAverageProfile.toFun a.2.2)) *
      f ((z.1, z.2.1) + acousticAverageStep 1 v w τ η a) (g • z.2.2) ∂acousticAverageBox) = 0 := by
    rw [hbox]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure AcousticAverageCoordinates))
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc) :
        MeasurableSet (I ×ˢ (I ×ˢ I)))] with a ha
    have hclose : |z.1 + τ * a.1 - z.1| ≤ τ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hτ]
      exact mul_le_of_le_one_right hτ.le (abs_le.mpr ha.1)
    have hnot : 1 + ε * (z.1 + τ * a.1) ∉ Icc low (13 * K / 10) := by
      intro h
      obtain ⟨h₁, h₂⟩ := joined_shell_kernel_buffer hε hl hu h.1 h.2 hclose
      exact hz.elim h₁.not_ge h₂.not_ge
    have hzero := hf ((z.1, z.2.1) + acousticAverageStep 1 v w τ η a)
      (g • z.2.2) hnot
    rw [hzero, mul_zero]
  simp only [joinedNativeShellBox, hv, mul_zero, integral_zero]

private theorem continuous_joined_rotation_density {G : Type*}
    [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (haar : Measure G) (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j)) (τ radius : ℝ) :
    Continuous (joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius) := by
  have htrace : Continuous (fun g : G ↦ ∑ i : Fin 3, (rotation g).val i i) :=
    continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).comp ((continuous_apply i).comp hrot))
  exact (contDiff_joinedSquaredDistanceProfile.continuous.comp
    ((continuous_const.sub htrace).div_const _)).div_const _

section NativeFamilies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def compactIntegralFamily {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (F : C(X × Y, E →L[ℝ] ℝ)) :
    C(X, E →L[ℝ] ℝ) :=
  ⟨fun x ↦ ∫ y, F (x, y) ∂μ, continuous_compact_integral F.continuous⟩

private theorem compactIntegralFamily_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (F : C(X × Y, E →L[ℝ] ℝ)) (x : X) (u : E) :
    compactIntegralFamily μ F x u = ∫ y, F (x, y) u ∂μ := by
  have hc : Continuous (fun y : Y ↦ F (x, y)) :=
    F.continuous.comp (continuous_const.prodMk continuous_id)
  have h : Integrable (fun y ↦ F (x, y)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ContinuousLinearMap.integral_apply h u

/-- A continuous coefficient multiplying the inner kernel read from a bounded energy slot. -/
noncomputable def joinedNativeKernelSlot {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (c : C(Y, ℝ)) (inner : C(Y × X, ℝ)) (slot : E →L[ℝ] Lp ℝ 2 μ) :
    C(Y, E →L[ℝ] ℝ) :=
  ⟨fun y ↦ c y • (joinedKernelFamily μ inner y).comp slot,
    c.continuous.smul ((joinedKernelFamily μ inner).continuous.clm_comp_const slot)⟩

/-- Reading the slot and multiplying the coefficient gives the inner
integral in the fixed-width sandwich. -/
theorem joinedNativeKernelSlot_apply {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (c : C(Y, ℝ)) (inner : C(Y × X, ℝ)) (slot : E →L[ℝ] Lp ℝ 2 μ) (y : Y) (u : E) :
    joinedNativeKernelSlot μ c inner slot y u =
      c y * (∫ x, inner (y, x) * slot u x ∂μ) := by
  change c y * joinedKernelFamily μ inner y (slot u) = _
  rw [joinedKernelFamily_apply]

/-- The physical average gives a continuous native family of bounded energy
reads. Both integrations use the physical kernel measures. -/
theorem exists_joinedNativeBallAverageFamily {α L K τ η : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (v w : ℝ × ℝ)
    (F : C(OuterTorus × Space, E →L[ℝ] ℝ)) :
    ∃ B : C(Annulus, E →L[ℝ] ℝ), ∀ z u,
      B z u = joinedNativeBallAverage hyperbolicChartVolume α L K τ η v w
        (fun a y ↦ F (a, y) u) z := by
  let s := Metric.closedBall (0 : Space) (Real.sinh (radialXi α L K))
  let chart : C(s, Space) := ⟨Subtype.val, continuous_subtypeVal⟩
  let ν := hyperbolicChartVolume.comap (Subtype.val : s → Space)
  have hmap : ν.map chart = hyperbolicChartVolume.restrict s :=
    map_comap_subtypeVal Metric.isClosed_closedBall.measurableSet _
  let : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : IsFiniteMeasure ν := ⟨by
    change (hyperbolicChartVolume.comap (Subtype.val : s → Space)) univ < ⊤
    rw [comap_subtypeVal_apply Metric.isClosed_closedBall.measurableSet, image_univ,
      Subtype.range_coe]
    exact (hyperbolicChartVolume_le_volume s).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let k := joinedSmoothAverageProfile
  let m := joinedHyperbolicAngleMeasure 1 k v w τ η
  let : IsProbabilityMeasure m := isProbabilityMeasure_joinedHyperbolicAngleMeasure 1 k v w τ η
  have hr : Continuous (fun y : Space ↦ hyperbolicChartDist y 0) := by
    simp_rw [joined_hyperbolic_distance_pole]
    exact (Real.contDiff_arsinh (n := (∞ : ℕ∞ω))).continuous.comp continuous_norm
  have hk : Continuous (radialKappa α L) := by unfold radialKappa; fun_prop
  let c : C(Space, ℝ) :=
    ⟨fun y ↦ 1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist y 0)),
      continuous_const.sub ((contDiff_joinedShellErrorCutoff K).continuous.comp (hk.comp hr))⟩
  let D : C((OuterTorus × Space) × OuterTorus, E →L[ℝ] ℝ) :=
    ⟨fun q ↦ c q.1.2 • F (q.1.1 + q.2, q.1.2),
      (c.continuous.comp (continuous_snd.comp continuous_fst)).smul
        (F.continuous.comp (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
          (continuous_snd.comp continuous_fst)))⟩
  let A := compactIntegralFamily m D
  let W := joinedHyperbolicKernel joinedSquaredDistanceProfile τ
    (joinedHyperbolicKernelMass joinedSquaredDistanceProfile τ)
  have hW : Continuous (uncurry W) :=
    (contDiff_joinedHyperbolicKernel contDiff_joinedSquaredDistanceProfile _ _).continuous
  let J : C(Annulus × s, E →L[ℝ] ℝ) :=
    ⟨fun q ↦ W (joinedNativePolarPoint q.1) (chart q.2) • A (q.1.2.1, chart q.2),
      (hW.comp ((continuous_joinedNativePolarPoint.comp continuous_fst).prodMk
        (chart.continuous.comp continuous_snd))).smul
        (A.continuous.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          (chart.continuous.comp continuous_snd)))⟩
  refine ⟨compactIntegralFamily ν J, fun z u ↦ ?_⟩
  have hf : Continuous (uncurry (fun (a : OuterTorus) (y : Space) ↦ F (a, y) u)) :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp F.continuous
  have hg : Continuous (uncurry (fun (a : OuterTorus) (y : Space) ↦ c y * F (a, y) u)) :=
    (c.continuous.comp continuous_snd).mul hf
  rw [joinedNativeBallAverage_eq_restrict hα hL hK v w hf, compactIntegralFamily_apply]
  unfold joinedNativeBallAverage
  change (∫ y, J (z, y) u ∂ν) =
    joinedHyperbolicTorusAverage (hyperbolicChartVolume.restrict s) joinedSquaredDistanceProfile τ
      (joinedHyperbolicKernelMass joinedSquaredDistanceProfile τ) k v w η
      (fun a y ↦ c y * F (a, y) u) z.2.1 (joinedNativePolarPoint z)
  rw [← hmap, joinedHyperbolicTorusAverage_eq_compact_chart ν chart
    contDiff_joinedSquaredDistanceProfile.continuous τ _ k v w η hg]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  change W (joinedNativePolarPoint z) (chart y) * A (z.2.1, chart y) u =
    W (joinedNativePolarPoint z) (chart y) *
      joinedPhysicalAngularWeight k v w τ η (fun a b ↦ c b * F (a, b) u) z.2.1 (chart y)
  rw [compactIntegralFamily_apply]
  unfold joinedPhysicalAngularWeight
  rfl

/-- Integration over the fixed directional box and Haar measure preserves
continuity of the native family of bounded energy reads. -/
theorem exists_joinedNativeShellBoxFamily {G : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G UnitSphere] [ContinuousSMul G UnitSphere]
    (haar : Measure G) [IsFiniteMeasure haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j))
    (τ η radius : ℝ) (v w : ℝ × ℝ) {b₀ : ℝ → ℝ} (hb₀ : Continuous b₀)
    (F : C(AcousticCylinder 1 × UnitSphere, E →L[ℝ] ℝ)) :
    ∃ O : C(Annulus, E →L[ℝ] ℝ), ∀ z u,
      O z u = joinedNativeShellBox haar rotation τ η radius v w b₀
        (fun q y ↦ F (q, y) u) z := by
  let I := Icc (-1 : ℝ) 1
  let s := I ×ˢ (I ×ˢ I)
  let box : Measure s := (volume : Measure AcousticAverageCoordinates).comap Subtype.val
  have hs : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hm : box.map (Subtype.val : s → AcousticAverageCoordinates) = acousticAverageBox := by
    rw [show acousticAverageBox = (volume : Measure AcousticAverageCoordinates).restrict s by
      simp only [s, I, acousticAverageBox, Measure.volume_eq_prod, Measure.prod_restrict]]
    exact map_comap_subtypeVal hs.isClosed.measurableSet _
  let : IsFiniteMeasure box := ⟨by
    change ((volume : Measure AcousticAverageCoordinates).comap
      (Subtype.val : s → AcousticAverageCoordinates)) univ < ⊤
    rw [comap_subtypeVal_apply hs.isClosed.measurableSet, image_univ, Subtype.range_coe]
    exact hs.measure_lt_top⟩
  let k := joinedSmoothAverageProfile
  let shift := acousticAverageStep 1 v w τ η
  have ha (d : ℝ × ℝ) : Continuous (acousticAngleStep 1 d) :=
    ((AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const)).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const))
  have hshift : Continuous shift :=
    (continuous_const.mul continuous_fst).prodMk
      (((ha v).comp (continuous_const.mul (continuous_fst.comp continuous_snd))).add
        ((ha w).comp (continuous_const.mul (continuous_snd.comp continuous_snd))))
  let b : C(AcousticAverageCoordinates, ℝ) :=
    ⟨fun q ↦ b₀ q.1 * (k.toFun q.2.1 * k.toFun q.2.2),
      (hb₀.comp continuous_fst).mul
        ((k.contDiff.continuous.comp (continuous_fst.comp continuous_snd)).mul
          (k.contDiff.continuous.comp (continuous_snd.comp continuous_snd)))⟩
  let Z := AcousticCylinder 1 × UnitSphere
  let j : C(Z × AcousticAverageCoordinates, AcousticCylinder 1) :=
    ⟨fun q ↦ q.1.1 + shift q.2,
      (continuous_fst.comp continuous_fst).add (hshift.comp continuous_snd)⟩
  let D : C(Z × AcousticAverageCoordinates, E →L[ℝ] ℝ) :=
    ⟨fun q ↦ b q.2 • F (j q, q.1.2),
      (b.continuous.comp continuous_snd).smul
        (F.continuous.comp (j.continuous.prodMk (continuous_snd.comp continuous_fst)))⟩
  let A := compactIntegralFamily box (D.comp
    ⟨fun q : Z × s ↦ (q.1, (q.2 : AcousticAverageCoordinates)),
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)⟩)
  let ρ := joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius
  have hρ : Continuous ρ := continuous_joined_rotation_density haar rotation hrot τ radius
  let L : C(Annulus × G, E →L[ℝ] ℝ) :=
    ⟨fun q ↦ ρ q.2 • A ((q.1.1, q.1.2.1), q.2 • q.1.2.2),
      (hρ.comp continuous_snd).smul (A.continuous.comp
        (((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_snd.smul (continuous_snd.comp (continuous_snd.comp continuous_fst)))))⟩
  refine ⟨compactIntegralFamily haar L, fun z u ↦ ?_⟩
  rw [compactIntegralFamily_apply]
  unfold joinedNativeShellBox
  apply integral_congr_ae
  refine Eventually.of_forall fun g ↦ ?_
  let q : Z := ((z.1, z.2.1), g • z.2.2)
  change ρ g * A q u = ρ g * (∫ a, D (q, a) u ∂acousticAverageBox)
  apply congrArg (ρ g * ·)
  unfold A
  rw [compactIntegralFamily_apply]
  have hc : Continuous (fun a : AcousticAverageCoordinates ↦ D (q, a) u) :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (D.continuous.comp (continuous_const.prodMk continuous_id))
  change (∫ a : s, D (q, (a : AcousticAverageCoordinates)) u ∂box) =
    ∫ a, D (q, a) u ∂acousticAverageBox
  rw [← hm, integral_map continuous_subtypeVal.measurable.aemeasurable hc.aestronglyMeasurable]

/-- The periodized shell average gives a continuous native family of
bounded energy reads. Integration is over the fixed directional box and Haar measure. -/
theorem exists_joinedNativeShellAverageFamily {G : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G UnitSphere] [ContinuousSMul G UnitSphere]
    (haar : Measure G) [IsFiniteMeasure haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j))
    (ε K τ η radius : ℝ) (v w : ℝ × ℝ)
    (F : C(AcousticCylinder 1 × UnitSphere, E →L[ℝ] ℝ)) :
    ∃ O : C(Annulus, E →L[ℝ] ℝ), ∀ z u,
      O z u = joinedNativeShellAverage haar rotation ε K τ η radius v w
        (fun q y ↦ F (q, y) u) z := by
  let c : C(AcousticCylinder 1, ℝ) :=
    ⟨fun q ↦ joinedShellErrorCutoff K (1 + ε * q.1),
      (contDiff_joinedShellErrorCutoff K).continuous.comp
        (continuous_const.add (continuous_const.mul continuous_fst))⟩
  let D : C(AcousticCylinder 1 × UnitSphere, E →L[ℝ] ℝ) :=
    ⟨fun q ↦ c q.1 • F q, (c.continuous.comp continuous_fst).smul F.continuous⟩
  exact exists_joinedNativeShellBoxFamily haar rotation hrot τ η radius v w
    joinedSmoothAverageProfile.contDiff.continuous D

/-- The signed radial derivative of the exterior shell kernel, applied
to the coefficient-weighted inner read of the radial energy slot. -/
theorem exists_joinedNativeShellDivergenceFamily {G : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G UnitSphere] [ContinuousSMul G UnitSphere]
    (haar : Measure G) [IsFiniteMeasure haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j))
    (τ η radius : ℝ) (v w : ℝ × ℝ)
    (F : C(AcousticCylinder 1 × UnitSphere, E →L[ℝ] ℝ)) :
    ∃ O : C(Annulus, E →L[ℝ] ℝ), ∀ z u,
      O z u = joinedNativeShellBox haar rotation τ η radius v w
        (joinedNativeShellDerivativeProfile τ) (fun q y ↦ F (q, y) u) z :=
  exists_joinedNativeShellBoxFamily haar rotation hrot τ η radius v w
    (continuous_joinedNativeShellDerivativeProfile τ) F

/-- The ball and shell exterior averages and the shell radial divergence
give a compact operator in the native joined source norm. The argument
builds the output maps from the fixed kernel measures on the coefficient-weighted
inner reads. -/
theorem exists_isCompactOperator_joinedNativeKernelPerturbation {G : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G UnitSphere] [ContinuousSMul G UnitSphere]
    {ε α L δ R a xc S K τ η radius : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (hK : 0 < K)
    (haar : Measure G) [IsFiniteMeasure haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j)) (v w : ℝ × ℝ)
    (Fb : C(OuterTorus × Space, E →L[ℝ] ℝ))
    (Fx F₁ : C(AcousticCylinder 1 × UnitSphere, E →L[ℝ] ℝ)) :
    ∃ B O : C(Annulus, E →L[ℝ] ℝ),
      (∀ z u, B z u = joinedNativeBallAverage hyperbolicChartVolume α L K τ η v w
        (fun θ y ↦ Fb (θ, y) u) z) ∧
      (∀ z u, O z u = joinedNativeShellAverage haar rotation ε K τ η radius v w
        (fun q y ↦ Fx (q, y) u) z +
        joinedNativeShellBox haar rotation τ η radius v w
          (joinedNativeShellDerivativeProfile τ) (fun q y ↦ F₁ (q, y) u) z) ∧
      IsCompactOperator (joinedNativeFixedWidthPerturbation (a := a) (xc := xc) (S := S)
        (Ω := Ω) ρb ρx hH hε hα hL hδ hd hd₀ B O) := by
  obtain ⟨B, hB⟩ := exists_joinedNativeBallAverageFamily (τ := τ) (η := η) hα hL hK v w Fb
  obtain ⟨O, hO⟩ := exists_joinedNativeShellAverageFamily haar rotation hrot ε K τ η radius v w Fx
  obtain ⟨D, hD⟩ := exists_joinedNativeShellDivergenceFamily haar rotation hrot τ η radius v w F₁
  refine ⟨B, O + D, hB, ?_, ?_⟩
  · intro z u
    change O z u + D z u = _
    rw [hO, hD]
  · exact isCompactOperator_joinedNativeFixedWidthPerturbation ρb ρx hH hε hα hL hδ hd hd₀ B (O + D)

end NativeFamilies

/-- The physical and shell values of the descended kernels agree at each
positive-radius chart match after applying the acoustic source factor. -/
theorem joined_native_kernel_descent_overlap {ε α L : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (Ω : ℝ × ℝ) (H d : ℝ → ℝ) (B O : Annulus → ℝ) (z : Annulus)
    (hd : d z.1 ≠ 0) :
    let σ := joinedAcousticSourceScale ε (d z.1) (radialKappa α L z.1)
    let x := joinedAnnularChart ε α L Ω H z
    σ * B (joinedAnnularChartInv ε α L Ω H x) + O x =
      σ * (B z + σ⁻¹ * O x) := by
  dsimp only
  rw [joinedAnnularChartInv_leftInverse hε.ne' hα hL Ω H z, mul_add, ← mul_assoc,
    mul_inv_cancel₀, one_mul]
  exact div_ne_zero (mul_ne_zero hd (pow_ne_zero _ hε.ne'))
    (mul_ne_zero (by norm_num) (radial_kappa_pos hα hL).ne')

/-- The ball-side contribution vanishes at and beyond the seam when the
common width fits inside the hyperbolic collar. -/
theorem joinedNativeBallAverage_eq_zero_at_seam {α L K τ η : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hτ : 0 < τ)
    (hgap : τ < radialXi α L K - radialXi α L (11 * K / 10))
    (ν : Measure Space) (v w : ℝ × ℝ) {f : OuterTorus → Space → ℝ}
    (hf : Continuous (uncurry f)) (z : Annulus) (hpos : 0 ≤ z.1)
    (hz : radialXi α L K ≤ z.1) :
    joinedNativeBallAverage ν α L K τ η v w f z = 0 :=
  joinedNativeBallAverage_eq_zero hα hL hK hτ ν v w hf z hpos
    (by linarith only [hgap, hz])

private theorem integral_compact_radial_chart {s : Set ℝ} (hs : MeasurableSet s)
    {A : ℝ → ℝ} (hA₀ : ∀ y ∉ s, A y = 0)
    (f : ℝ → ℝ) :
    (∫ y : s, f y * A y ∂(volume : Measure ℝ).comap (Subtype.val : s → ℝ)) =
      ∫ y, f y * A y := by
  let μ : Measure s := (volume : Measure ℝ).comap Subtype.val
  have hmap : μ.map (Subtype.val : s → ℝ) = (volume : Measure ℝ).restrict s :=
    map_comap_subtypeVal hs _
  calc
    _ = ∫ y in s, f y * A y := by
      rw [← hmap]
      exact ((MeasurableEmbedding.subtypeVal hs).integral_map (μ := μ) (fun y ↦ f y * A y)).symm
    _ = _ := by
      rw [← setIntegral_univ (μ := (volume : Measure ℝ))]
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ s)
      intro y hy
      rw [hA₀ y hy.2, mul_zero]

/-- A radial convolution with a continuous input supported in a compact
interval has derivative given by the differentiated kernel on that interval. -/
theorem hasDerivAt_joined_radial_kernel_integral {a b τ : ℝ} (hτ : 0 < τ)
    {A : ℝ → ℝ} (hA : Continuous A) (hA₀ : ∀ y ∉ Icc a b, A y = 0) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y, joinedRadialAverageKernel joinedSmoothAverageProfile τ t y * A y)
      (∫ y, deriv (fun t ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ t y) x * A y) x := by
  let s : Set ℝ := Icc a b
  have hs : IsCompact s := isCompact_Icc
  have hm : MeasurableSet s := measurableSet_Icc
  let μ : Measure s := (volume : Measure ℝ).comap Subtype.val
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure ℝ).comap (Subtype.val : s → ℝ)) univ < ⊤
    rw [comap_subtypeVal_apply hm, image_univ, Subtype.range_coe]
    exact hs.measure_lt_top⟩
  have hrestrict := integral_compact_radial_chart hm hA₀
  have hP := (contDiff_joinedRadialAverageKernel joinedSmoothAverageProfile
    contDiff_joinedSmoothAverageProfile τ).continuous
  have hD := (contDiff_deriv_joinedRadialAverageKernel joinedSmoothAverageProfile
    contDiff_joinedSmoothAverageProfile hτ).continuous
  have hc : Continuous (uncurry (fun t (y : s) ↦
      joinedRadialAverageKernel joinedSmoothAverageProfile τ t y * A y)) :=
    (hP.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).mul
      (hA.comp (continuous_subtypeVal.comp continuous_snd))
  have hd : Continuous (uncurry (fun t (y : s) ↦
      deriv (fun p ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ p y) t * A y)) :=
    (hD.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).mul
      (hA.comp (continuous_subtypeVal.comp continuous_snd))
  have hpoint (t : ℝ) (y : s) :
      HasDerivAt (fun p ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ p y * A y)
        (deriv (fun p ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ p y) t * A y) t := by
    have hp := hasDerivAt_joinedRadialAverageKernel joinedSmoothAverageProfile hτ t (y : ℝ)
    rw [hp.deriv]
    exact hp.mul_const _
  have h := hasDerivAt_compact_integral (μ := μ) hc hd hpoint x
  change HasDerivAt (fun t ↦ ∫ y : s, joinedRadialAverageKernel joinedSmoothAverageProfile τ t y *
      A y ∂μ)
    (∫ y : s, deriv (fun t ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ t y) x * A y ∂μ)
    x at h
  have he (t : ℝ) := hrestrict (fun y ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ t y)
  rw [funext he] at h
  rwa [hrestrict (fun y ↦ deriv (fun t ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ t y) x)] at h

/-- Pulling the native shell average back through a rotation of a fixed pole
recovers the smooth ambient matrix lift for the actual periodized kernel. -/
theorem exists_contDiff_joinedNativeShellAverage_lift {G : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MulAction G UnitSphere]
    (haar : Measure G) [IsFiniteMeasure haar] [Measure.IsMulRightInvariant haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j))
    {ε K τ η radius : ℝ} (v w : ℝ × ℝ)
    (hτ : τ ≠ 0) (hη : η ≠ 0) (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    {f : AcousticCylinder 1 → UnitSphere → ℝ} (hf : Continuous (uncurry f))
    (pole : UnitSphere) (hpole : Continuous fun g : G ↦ g • pole) :
    ∃ O : (Fin 3 → Fin 3 → ℝ) × (ℝ × (ℝ × ℝ)) → ℝ, ContDiff ℝ ∞ O ∧
      ∀ g (x : ℝ) (θ : ℝ × ℝ), O ((fun i j ↦ (rotation (g⁻¹)).val i j), (x, θ)) =
        joinedNativeShellAverage haar rotation ε K τ η radius v w f (x, (↑θ.1, ↑θ.2), g • pole) := by
  have hc : Continuous (uncurry (fun (q : AcousticCylinder 1) (y : UnitSphere) ↦
      joinedShellErrorCutoff K (1 + ε * q.1) * f q y)) :=
    ((contDiff_joinedShellErrorCutoff K).continuous.comp
      (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_fst)))).mul hf
  obtain ⟨O, hO, he⟩ := exists_contDiff_joinedShellRotationAverage_native_lift haar rotation hrot
    contDiff_joinedSquaredDistanceProfile radius joinedSmoothAverageProfile
    contDiff_joinedSmoothAverageProfile v w hτ hη hdet hc pole hpole
  exact ⟨O, hO, fun g x θ ↦ he g (x, θ)⟩

/-- The rescaled signed radial factor integrates to the differentiated
full-line kernel. No extra power of the width is introduced in the box measure. -/
theorem integral_joinedNativeShellDerivativeProfile_eq {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ) (A : ℝ → ℝ) :
    (∫ r in Icc (-1 : ℝ) 1, joinedNativeShellDerivativeProfile τ r * A (x + τ * r)) =
      ∫ y, deriv (fun t ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ t y) x * A y := by
  let k := joinedSmoothAverageProfile
  have hz (r : ℝ) (hr : |r| > 1) : k.toFun r = 0 := by
    by_contra hn
    exact hr.not_gt (abs_lt.mpr (k.support_subset hn))
  have hd (r : ℝ) (hr : r ∉ Icc (-1 : ℝ) 1) : deriv k.toFun r = 0 := by
    have ha : 1 < |r| := lt_of_not_ge (fun h ↦ hr (abs_le.mp h))
    have hev : ∀ᶠ t in nhds r, 1 < |t| :=
      continuous_abs.continuousAt.eventually (lt_mem_nhds ha)
    exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun t ht ↦ hz t ht)).deriv
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
    (subset_univ (Icc (-1 : ℝ) 1)), setIntegral_univ]
  · let P := fun y ↦ deriv (fun t ↦ joinedRadialAverageKernel k τ t y) x * A y
    have hp (r : ℝ) : joinedNativeShellDerivativeProfile τ r * A (x + τ * r) =
        τ * P (x + τ * r) := by
      dsimp only [P]
      rw [joinedNativeShellDerivativeProfile_eq_kernel hτ x r, mul_assoc]
    simp_rw [hp, integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun t ↦ P (x + t)), smul_eq_mul,
      abs_of_pos (inv_pos.mpr hτ), integral_add_left_eq_self]
    exact mul_inv_cancel_left₀ hτ.ne' _
  · intro r hr
    rw [joinedNativeShellDerivativeProfile, hd r hr.2, neg_zero, zero_div, zero_mul]

/-- The differentiated shell convolution uses the same padded physical
integration domain and the same absolute clock Jacobian as the undifferentiated term. -/
theorem integral_joined_shell_derivative_descent {ε α L K floor low τ : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hK : 1 / 2 ≤ K) (hl : 0 < floor)
    (hlow : floor ≤ low) (hτ : 0 < τ) (x : ℝ) (A : ℝ → ℝ)
    (hA : ∀ y, 1 + ε * y ∉ Icc low (13 * K / 10) → A y = 0) :
    (∫ r in Icc (-1 : ℝ) 1, joinedNativeShellDerivativeProfile τ r * A (x + τ * r)) =
      ∫ ξ in Icc (radialXi α L (14 * K / 10)) (radialXi α L floor),
        (2 * radialKappa α L ξ / ε) *
          (deriv (fun t ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ t
            (radialOuterCoordinate ε α L id ξ)) x * A (radialOuterCoordinate ε α L id ξ)) := by
  rw [integral_joinedNativeShellDerivativeProfile_eq hτ]
  exact integral_joined_shell_radial_descent hε hα hL hK hl hlow _ A hA

private theorem continuous_integral_restrict_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] {s : Set Y} (hs : IsCompact s)
    {F : X → Y → ℝ} (hF : Continuous (uncurry F)) :
    Continuous (fun x ↦ ∫ y in s, F x y ∂μ) := by
  let ν : Measure s := μ.comap Subtype.val
  have hm : MeasurableSet s := hs.isClosed.measurableSet
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let : IsFiniteMeasure ν := ⟨by
    change (μ.comap (Subtype.val : s → Y)) univ < ⊤
    rw [comap_subtypeVal_apply hm, image_univ, Subtype.range_coe]
    exact hs.measure_lt_top⟩
  have he (x : X) : (∫ y in s, F x y ∂μ) = ∫ y : s, F x y ∂ν := by
    rw [← map_comap_subtypeVal hm μ]
    exact (MeasurableEmbedding.subtypeVal hm).integral_map _
  simp_rw [he]
  exact continuous_compact_integral
    (hF.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

private theorem continuous_joined_shell_angle_step (d : ℝ × ℝ) :
    Continuous (acousticAngleStep 1 d) :=
  ((AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const)).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const))

private theorem continuous_joined_shell_step (v w : ℝ × ℝ) (τ η : ℝ) :
    Continuous (acousticAverageStep 1 v w τ η) :=
  (continuous_const.mul continuous_fst).prodMk
    (((continuous_joined_shell_angle_step v).comp
      (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      ((continuous_joined_shell_angle_step w).comp
        (continuous_const.mul (continuous_snd.comp continuous_snd))))

/-- On a fixed output angle and sphere direction, integrate the angular
and rotation weights in the shell average before applying the radial kernel. -/
@[expose] noncomputable def joinedNativeShellAngularRead {G : Type*}
    [Group G] [MeasurableSpace G] [MulAction G UnitSphere]
    (haar : Measure G) (ρ : G → ℝ) (τ η : ℝ) (v w : ℝ × ℝ)
    (f : AcousticCylinder 1 → UnitSphere → ℝ) (θ : OuterTorus) (y : UnitSphere) (r : ℝ) : ℝ :=
  ∫ g, ρ g * (∫ st : ℝ × ℝ,
    (joinedSmoothAverageProfile.toFun st.1 * joinedSmoothAverageProfile.toFun st.2) *
      f (r, θ + (acousticAngleStep 1 v (τ * st.1) + acousticAngleStep 1 w (τ * η * st.2))) (g • y)
    ∂((volume : Measure ℝ).restrict (Icc (-1) 1)).prod
      ((volume : Measure ℝ).restrict (Icc (-1) 1))) ∂haar

/-- The angular and Haar integrations preserve continuity of the radial input. -/
theorem continuous_joinedNativeShellAngularRead {G : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G UnitSphere] [ContinuousSMul G UnitSphere]
    (haar : Measure G) [IsFiniteMeasure haar] {ρ : G → ℝ} (hρ : Continuous ρ)
    (τ η : ℝ) (v w : ℝ × ℝ) {f : AcousticCylinder 1 → UnitSphere → ℝ}
    (hf : Continuous (uncurry f)) (θ : OuterTorus) (y : UnitSphere) :
    Continuous (joinedNativeShellAngularRead haar ρ τ η v w f θ y) := by
  let k := joinedSmoothAverageProfile
  let A := fun (q : ℝ × G) (st : ℝ × ℝ) ↦ (k.toFun st.1 * k.toFun st.2) *
    f (q.1, θ + (acousticAngleStep 1 v (τ * st.1) +
      acousticAngleStep 1 w (τ * η * st.2))) (q.2 • y)
  have hA : Continuous (uncurry A) := by
    have hv := continuous_joined_shell_angle_step v
    have hw := continuous_joined_shell_angle_step w
    have hk := k.contDiff.continuous
    unfold uncurry A
    fun_prop
  have hj := continuous_integral_restrict_compact (volume : Measure (ℝ × ℝ))
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) hA
  apply continuous_compact_integral
  unfold uncurry
  rw [Measure.prod_restrict]
  exact (hρ.comp continuous_snd).mul hj

/-- The periodized shell box factors into its fixed-angle read and an
ordinary one-dimensional radial convolution. -/
theorem joinedNativeShellBox_eq_radial {G : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G UnitSphere] [ContinuousSMul G UnitSphere]
    (haar : Measure G) [IsFiniteMeasure haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (τ η radius : ℝ) (v w : ℝ × ℝ) {b₀ : ℝ → ℝ} (hb₀ : Continuous b₀)
    {f : AcousticCylinder 1 → UnitSphere → ℝ} (hf : Continuous (uncurry f))
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j))
    (z : Annulus) :
    joinedNativeShellBox haar rotation τ η radius v w b₀ f z =
      ∫ r in Icc (-1 : ℝ) 1, b₀ r *
        joinedNativeShellAngularRead haar
          (joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius)
          τ η v w f z.2.1 z.2.2 (z.1 + τ * r) := by
  let I := Icc (-1 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let k := joinedSmoothAverageProfile
  let ρ := joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius
  have hρ : Continuous ρ := continuous_joined_rotation_density haar rotation hrot τ radius
  let A := fun (g : G) (a : AcousticAverageCoordinates) ↦
    ρ g * ((b₀ a.1 * (k.toFun a.2.1 * k.toFun a.2.2)) *
      f ((z.1, z.2.1) + acousticAverageStep 1 v w τ η a) (g • z.2.2))
  have hA : Continuous (uncurry A) := by
    have hk := k.contDiff.continuous
    have hstep := continuous_joined_shell_step v w τ η
    unfold uncurry A
    fun_prop
  have hs : acousticAverageBox = (volume : Measure AcousticAverageCoordinates).restrict
      (I ×ˢ (I ×ˢ I)) := by
    simp only [I, acousticAverageBox, Measure.volume_eq_prod, Measure.prod_restrict]
  have hI : IsCompact I := isCompact_Icc
  have hi : Integrable (uncurry A) (haar.prod acousticAverageBox) := by
    rw [hs, ← Measure.restrict_univ (μ := haar), Measure.prod_restrict]
    exact hA.continuousOn.integrableOn_compact (isCompact_univ.prod (hI.prod (hI.prod hI)))
  unfold joinedNativeShellBox
  simp_rw [← integral_const_mul]
  change (∫ g, ∫ a, A g a ∂acousticAverageBox ∂haar) = _
  rw [integral_integral_swap hi]
  have hj : Integrable (fun a ↦ ∫ g, A g a ∂haar) (μ.prod (μ.prod μ)) := hi.integral_prod_right
  rw [show acousticAverageBox = μ.prod (μ.prod μ) from rfl, integral_prod _ hj]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  let Q := fun (g : G) (st : ℝ × ℝ) ↦ ρ g * ((k.toFun st.1 * k.toFun st.2) *
    f (z.1 + τ * r, z.2.1 + (acousticAngleStep 1 v (τ * st.1) +
      acousticAngleStep 1 w (τ * η * st.2))) (g • z.2.2))
  have hQ : Continuous (uncurry Q) := by
    have hk := k.contDiff.continuous
    have hv := continuous_joined_shell_angle_step v
    have hw := continuous_joined_shell_angle_step w
    unfold uncurry Q
    fun_prop
  have hQi : Integrable (uncurry Q) (haar.prod (μ.prod μ)) := by
    rw [show μ.prod μ = (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) by
      simp only [μ, Measure.volume_eq_prod, Measure.prod_restrict],
      ← Measure.restrict_univ (μ := haar), Measure.prod_restrict]
    exact hQ.continuousOn.integrableOn_compact (isCompact_univ.prod (hI.prod hI))
  calc
    _ = ∫ st, ∫ g, b₀ r * Q g st ∂haar ∂μ.prod μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun st ↦ ?_
      apply integral_congr_ae
      refine Eventually.of_forall fun g ↦ ?_
      simp only [A, Q, acousticAverageStep, Prod.add_def]
      ring
    _ = b₀ r * (∫ g, ∫ st, Q g st ∂μ.prod μ ∂haar) := by
      simp_rw [integral_const_mul]
      rw [← integral_integral_swap hQi]
    _ = _ := by simp only [joinedNativeShellAngularRead, Q, integral_const_mul]; rfl

private theorem integral_joined_shell_profile_eq {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ) (A : ℝ → ℝ) :
    (∫ r in Icc (-1 : ℝ) 1, joinedSmoothAverageProfile.toFun r * A (x + τ * r)) =
      ∫ y, joinedRadialAverageKernel joinedSmoothAverageProfile τ x y * A y := by
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
    (subset_univ (Icc (-1 : ℝ) 1)), setIntegral_univ]
  · let P := fun y ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ x y * A y
    have he (r : ℝ) : joinedSmoothAverageProfile.toFun r * A (x + τ * r) =
        τ * P (x + τ * r) := by
      have hh : (x + τ * r - x) / τ = r := by field_simp; ring
      simp only [P, joinedRadialAverageKernel, hh]
      field_simp
    simp_rw [he, integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun t ↦ P (x + t)), smul_eq_mul,
      abs_of_pos (inv_pos.mpr hτ), integral_add_left_eq_self]
    exact mul_inv_cancel_left₀ hτ.ne' _
  · intro r hr
    have hzero : joinedSmoothAverageProfile.toFun r = 0 := by
      by_contra hn
      exact hr.2 (Ioo_subset_Icc_self (joinedSmoothAverageProfile.support_subset hn))
    rw [hzero, zero_mul]

/-- Applying the signed shell profile gives the exterior radial derivative
of the actual periodized average, with angles and sphere direction fixed. -/
theorem hasDerivAt_joinedNativeShellBox {G : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G UnitSphere] [ContinuousSMul G UnitSphere]
    (haar : Measure G) [IsFiniteMeasure haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    {a b τ η radius : ℝ} (hτ : 0 < τ) (v w : ℝ × ℝ)
    {f : AcousticCylinder 1 → UnitSphere → ℝ} (hf : Continuous (uncurry f))
    (hfs : ∀ r ∉ Icc a b, ∀ θ y, f (r, θ) y = 0)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j))
    (z : Annulus) :
    HasDerivAt (fun x ↦ joinedNativeShellBox haar rotation τ η radius v w
      joinedSmoothAverageProfile.toFun f (x, z.2))
      (joinedNativeShellBox haar rotation τ η radius v w
        (joinedNativeShellDerivativeProfile τ) f z) z.1 := by
  let ρ := joinedRotationDensity haar rotation joinedSquaredDistanceProfile τ radius
  have hρ : Continuous ρ := continuous_joined_rotation_density haar rotation hrot τ radius
  let A := joinedNativeShellAngularRead haar ρ τ η v w f z.2.1 z.2.2
  have hA : Continuous A := continuous_joinedNativeShellAngularRead haar hρ τ η v w hf z.2.1 z.2.2
  have hA₀ (r : ℝ) (hr : r ∉ Icc a b) : A r = 0 := by
    have he (θ : OuterTorus) (y : UnitSphere) : f (r, θ) y = 0 := hfs r hr θ y
    simp only [A, joinedNativeShellAngularRead, he, mul_zero, integral_zero]
  have he (x : ℝ) : joinedNativeShellBox haar rotation τ η radius v w
      joinedSmoothAverageProfile.toFun f (x, z.2) =
        ∫ r, joinedRadialAverageKernel joinedSmoothAverageProfile τ x r * A r := by
    rw [joinedNativeShellBox_eq_radial haar rotation τ η radius v w
      joinedSmoothAverageProfile.contDiff.continuous hf hrot]
    exact integral_joined_shell_profile_eq hτ x A
  have hd : joinedNativeShellBox haar rotation τ η radius v w
      (joinedNativeShellDerivativeProfile τ) f z =
        ∫ r, deriv (fun t ↦ joinedRadialAverageKernel joinedSmoothAverageProfile τ t r) z.1 * A r := by
    rw [joinedNativeShellBox_eq_radial haar rotation τ η radius v w
      (continuous_joinedNativeShellDerivativeProfile τ) hf hrot]
    exact integral_joinedNativeShellDerivativeProfile_eq hτ z.1 A
  rw [funext he, hd]
  exact hasDerivAt_joined_radial_kernel_integral hτ hA hA₀ z.1

/-- A single averaging width localizes both shell terms to the padded
annulus. The derivative term uses the support of its own coefficient. -/
theorem joined_native_shell_terms_eq_zero {G : Type*}
    [Group G] [MeasurableSpace G] [MulAction G UnitSphere]
    {ε K τ η radius : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hK : 0 < K)
    (hl : ε * τ < 1 / 8) (hu : ε * τ < K / 10)
    (haar : Measure G) (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (v w : ℝ × ℝ) {f F₁ : AcousticCylinder 1 → UnitSphere → ℝ}
    (hf : Continuous (uncurry f)) (hs : ∀ q y, 1 + ε * q.1 < 1 / 4 → f q y = 0)
    (h₁ : ∀ q y, 1 + ε * q.1 ∉ Icc (1 / 4) (13 * K / 10) → F₁ q y = 0)
    (z : Annulus) (hz : 1 + ε * z.1 ≤ 1 / 8 ∨ 14 * K / 10 ≤ 1 + ε * z.1) :
    joinedNativeShellAverage haar rotation ε K τ η radius v w f z +
      joinedNativeShellBox haar rotation τ η radius v w
        (joinedNativeShellDerivativeProfile τ) F₁ z = 0 := by
  rw [joinedNativeShellAverage_eq_zero hε hK hτ hl hu haar rotation v w hf hs z hz,
    joinedNativeShellBox_eq_zero (low := 1 / 4) hε hτ (by linarith only [hl]) hu
      haar rotation v w _ h₁ z hz, add_zero]

end NLW
