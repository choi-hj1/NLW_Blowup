module

public import NLW.Radial.JoinedPerturbationAssembly

import all NLW.Radial.JoinedRegularizationCompact
import NLW.Acoustic.SeedRadialKernelControl
import NLW.Angular.ConeSurface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Native source embedding and seam estimates for the seed correction

The source embedding has an exact norm determined by the two chart
volumes. The acoustic normalization gives a quantitative relation between
the two kernel norms at corresponding points above the annular floor.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

private theorem seedNativeToLp_const_norm {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ) :
    ‖ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const X c)‖ =
      ‖c‖ * Real.sqrt (μ.real univ) := by
  rw [Lp.norm_def, eLpNorm_congr_ae
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X c))]
  change lpNorm (fun _ : X ↦ c) 2 μ = _
  rw [lpNorm_const' (by norm_num) (by simp), Real.sqrt_eq_rpow]
  norm_num

private theorem seedNativeToLp_norm_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ≤ Real.sqrt (μ.real univ) * ‖f‖ := by
  let g : C(X, ℝ) := ContinuousMap.const X ‖f‖
  calc
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ≤ ‖ContinuousMap.toLp 2 μ ℝ g‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with x hf hg
      rw [hf, hg]
      change ‖f x‖ ≤ ‖‖f‖‖
      rw [Real.norm_of_nonneg (norm_nonneg f)]
      exact f.norm_coe_le_norm x
    _ = Real.sqrt (μ.real univ) * ‖f‖ := by
      change ‖ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const X ‖f‖)‖ = _
      rw [seedNativeToLp_const_norm, Real.norm_of_nonneg (norm_nonneg f), mul_comm]

private theorem seedNativeSourceMap_apply_norm {R a b S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (f : C(BallForcingDomain R, ℝ) × C(ShellForcingDomain a b, ℝ)) :
    ‖joinedContinuousSourceMap (S := S) ρb ρx f‖ =
      ‖ContinuousMap.toLp 2 (ballForcingMeasure R ρb) ℝ f.1‖ +
      ‖ContinuousMap.toLp 2 (shellForcingMeasure a b S ρx) ℝ f.2‖ := by
  rw [WithLp.prod_norm_eq_of_L1]
  rfl

/-- Section 5.6. The native source embedding from the maximum of the continuous chart norms to the
sum of the two source norms has norm equal to the sum of the square roots of the chart volumes. Both
constant chart functions attain the bound. -/
theorem norm_seedNativeSourceMap {R a b S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ)) :
    ‖joinedContinuousSourceMap (a := a) (xc := b) (S := S) ρb ρx‖ =
      Real.sqrt ((ballForcingMeasure R ρb).real univ) +
      Real.sqrt ((shellForcingMeasure a b S ρx).real univ) := by
  let A := joinedContinuousSourceMap (a := a) (xc := b) (S := S) ρb ρx
  let cb := Real.sqrt ((ballForcingMeasure R ρb).real univ)
  let cx := Real.sqrt ((shellForcingMeasure a b S ρx).real univ)
  change ‖A‖ = cb + cx
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound A
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    intro f
    rw [seedNativeSourceMap_apply_norm ρb ρx f, add_mul]
    refine add_le_add ((seedNativeToLp_norm_le _ _).trans ?_)
      ((seedNativeToLp_norm_le _ _).trans ?_)
    · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [Prod.norm_def]
      exact le_max_left _ _
    · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [Prod.norm_def]
      exact le_max_right _ _
  · let f : C(BallForcingDomain R, ℝ) × C(ShellForcingDomain a b, ℝ) :=
      (ContinuousMap.const _ 1, ContinuousMap.const _ 1)
    have hf : ‖f‖ ≤ 1 := by
      rw [Prod.norm_def]
      apply max_le
      · exact (ContinuousMap.norm_le f.1 zero_le_one).2 (fun _ ↦ by
          change ‖(1 : ℝ)‖ ≤ 1
          rw [norm_one])
      · exact (ContinuousMap.norm_le f.2 zero_le_one).2 (fun _ ↦ by
          change ‖(1 : ℝ)‖ ≤ 1
          rw [norm_one])
    have he : ‖A f‖ = cb + cx := by
      rw [seedNativeSourceMap_apply_norm ρb ρx f]
      simp only [f, seedNativeToLp_const_norm, norm_one, one_mul, cb, cx]
    rw [← he]
    exact (A.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg A) hf)

/-- Section 5.6. The unit weight on the physical shell gives its length times the area of the sphere
of radius `S`. -/
theorem seedNativeShellMeasure_real_univ {a b : ℝ} (hab : a ≤ b) (S : ℝ) :
    (shellForcingMeasure a b S 1).real univ =
      (4 * Real.pi * S ^ 2) * (b - a) := by
  let ν := (volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)
  have hν : ν univ = ENNReal.ofReal (b - a) := by
    change ((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)) univ = _
    rw [comap_subtypeVal_apply measurableSet_Icc volume univ,
      image_univ, Subtype.range_coe, Real.volume_Icc]
  have htorus : (ν.prod outerTorusMeasure) univ = ν univ := by
    rw [← univ_prod_univ, Measure.prod_prod,
      show outerTorusMeasure univ = 1 from measure_univ, mul_one]
  have hsphere : ((ν.prod outerTorusMeasure).prod sphereProb) univ = ν univ := by
    rw [← univ_prod_univ, Measure.prod_prod,
      show sphereProb univ = 1 from measure_univ, mul_one, htorus]
  have harea : (volume : Measure Space).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, volume_space_unitBall]
    have hd : Module.finrank ℝ Space = 3 := by simp [Space, finrank_euclideanSpace]
    rw [hd]
    push_cast
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hm : shellForcingMeasure a b S 1 =
      ((volume : Measure Space).toSphere univ * ENNReal.ofReal (S ^ 2)) •
        ((ν.prod outerTorusMeasure).prod sphereProb) := by
    rw [shellForcingMeasure_eq_withDensity]
    change ((ν.prod outerTorusMeasure).prod sphereProb).withDensity
      (fun _ ↦ (volume : Measure Space).toSphere univ * ENNReal.ofReal (1 * S ^ 2)) = _
    rw [one_mul, withDensity_const]
  rw [Measure.real, hm, smul_apply, smul_eq_mul, hsphere, hν, harea]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi),
    ENNReal.toReal_ofReal (sq_nonneg S), ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Section 5.6. With the moving physical endpoint and fixed positive sphere radius the source
embedding has no uniform bound on a positive interval accumulating at zero. -/
theorem not_exists_eventually_norm_seedNativeMovingSourceMap_le
    (R a ℓ α S : ℝ) (hS : 0 < S) (v : ℝ → ℝ) :
    ¬ ∃ D : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ‖joinedContinuousSourceMap (R := R) (a := a)
        (xc := (radialOuterCoefficients ε ℓ α v).xc) (S := S) 1 1‖ ≤ D := by
  rintro ⟨D, hD⟩
  let C : ℝ := 4 * Real.pi * S ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨ε, hbound, hlarge⟩ :=
    (hD.and (eventually_lt_seedPhysicalShellEndpoint (a + D ^ 2 / C) ℓ α v)).exists
  let b := (radialOuterCoefficients ε ℓ α v).xc
  have hlen : D ^ 2 / C < b - a :=
    (lt_sub_iff_add_lt).2 (by simpa only [b, add_comm] using hlarge)
  have hab : a ≤ b :=
    sub_nonneg.mp ((div_nonneg (sq_nonneg D) hC.le).trans hlen.le)
  have hstrict : D < Real.sqrt (C * (b - a)) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [mul_comm C]
    exact (div_lt_iff₀ hC).1 hlen
  change ‖joinedContinuousSourceMap (R := R) (a := a) (xc := b) (S := S) 1 1‖ ≤ D
    at hbound
  rw [norm_seedNativeSourceMap, seedNativeShellMeasure_real_univ hab S] at hbound
  have hle : Real.sqrt (C * (b - a)) ≤ D :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hbound
  exact hstrict.not_ge hle

section Seam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R a b ε α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
variable (hδ : 0 < δ) (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)

local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

variable (B O : C(Annulus, E →L[ℝ] ℝ))

local notation "Forward" =>
  (ContinuousMap.mk (joinedAnnularChart ε α L Ω H)
    (continuous_joinedAnnularChart ε α L Ω hH) : C(Annulus, Annulus))
local notation "BallKernel" =>
  (joinedBallPerturbationFamily B O joinedNativeAnnularCoordinates
    (ContinuousMap.comp Forward joinedNativeAnnularCoordinates)
    (joinedBallInverseSourceScale ε α L hε hα hL hd hd₀))
local notation "ShellKernel" =>
  (joinedShellPerturbationFamily B O
    (ContinuousMap.comp (joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ)
      (joinedNativeAnnularCoordinates : C(ShellForcingDomain a b, Annulus)))
    joinedNativeAnnularCoordinates (joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd))

/-- Section 5.6. On the physical seam the shell kernel gains two powers of the parameter relative to
the ball kernel, with the remaining clock factor evaluated at the common point. -/
theorem norm_seedNativeShellKernel_le_on_seam
    (z : BallForcingDomain R) (x : ShellForcingDomain a b)
    (hx : joinedAnnularChart ε α L Ω H (joinedNativeAnnularCoordinates z) =
      joinedNativeAnnularCoordinates x)
    (hfloor : δ ≤ 1 + ε * x.1.1.1)
    (m : ℕ) {A N : ℝ}
    (hclock : |d z.1.1.1| / (4 * radialKappa α L z.1.1.1) ≤ A)
    (hball : ‖BallKernel z‖ ≤ ε ^ (m + 1) * N) :
    ‖ShellKernel x‖ ≤ ε ^ (m + 3) * (A * N) := by
  let s : C(ShellForcingDomain a b, ℝ) :=
    joinedShellSourceScale (a := a) (xc := b) ε α L δ Ω hH hα hL hδ hd
  have he : ShellKernel x = s x • BallKernel z := by
    apply ContinuousLinearMap.ext
    intro u
    exact joinedNativePerturbationFamily_overlap hH hε hα hL hδ hd hd₀ B O z x hx hfloor u
  have hcoord := joinedNativeAnnularCoordinates_overlap Ω hH hε hα hL hδ z x hx hfloor
  have hrad : radialOuterCoordinate ε α L id z.1.1.1 = x.1.1.1 :=
    congrArg Prod.fst hx
  have hk : 1 + ε * x.1.1.1 = radialKappa α L z.1.1.1 := by
    rw [← hrad, radialOuterCoordinate, id_eq]
    field_simp [hε.ne'] <;> ring
  have hfloor' : δ ≤ radialKappa α L z.1.1.1 := hk ▸ hfloor
  have hs : s x = joinedAcousticSourceScale ε (d z.1.1.1) (radialKappa α L z.1.1.1) := by
    simp only [s, joinedShellSourceScale, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
      hcoord, hk, max_eq_right hfloor'] <;> rfl
  have hκ : 0 < 4 * radialKappa α L z.1.1.1 :=
    mul_pos (by norm_num) (radial_kappa_pos hα hL)
  have hsNorm : ‖s x‖ = ε ^ 2 * (|d z.1.1.1| / (4 * radialKappa α L z.1.1.1)) := by
    rw [hs, joinedAcousticSourceScale, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg ε), abs_of_pos hκ]
    simp only [div_eq_mul_inv]
    ring
  have hscale : ‖s x‖ ≤ ε ^ 2 * A := by
    rw [hsNorm]
    exact mul_le_mul_of_nonneg_left hclock (sq_nonneg _)
  have hA : 0 ≤ A := (div_nonneg (abs_nonneg _) hκ.le).trans hclock
  calc
    ‖ShellKernel x‖ = ‖s x‖ * ‖BallKernel z‖ := by rw [he, norm_smul]
    _ ≤ (ε ^ 2 * A) * (ε ^ (m + 1) * N) :=
      mul_le_mul hscale hball (norm_nonneg _) (mul_nonneg (sq_nonneg _) hA)
    _ = ε ^ (m + 3) * (A * N) := by
      rw [show m + 3 = (m + 1) + 2 from rfl, pow_add ε (m + 1) 2]
      ring

end Seam

end NLW
