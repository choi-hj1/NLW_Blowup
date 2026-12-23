module

public import NLW.Acoustic.AcousticEndpointLinearization
public import NLW.Acoustic.SeedRadialTrialJets
public import NLW.Angular.RoundDiskSobolev
public import NLW.Angular.SeeleyWeights
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import NLW.Radial.HyperbolicBallCover
public import NLW.Radial.OuterWeightGradient

import NLW.Angular.ProjectionArea
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local chart estimates for seed jets

The chart estimates apply to the square of each differentiated component before summing.
A localized field with zero spatial face values descends to five circles, where the frequency
weight for three spare derivatives gives an absolute summability estimate. Finite Seeley
reflection reproduces the jets at the shell endpoint. Amplitude integration compares seed
coefficients while the prescribed large coefficient is held fixed.
-/

public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal

namespace NLW

/-- In a boosted ball the weighted integral of any nonnegative jet density controls its
unweighted integral at the central weight. The auxiliary measured variable can carry both
torus angles, and the same comparison holds for each center of a localization. -/
theorem seed_ball_lintegral_le_weighted
    {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar c : Space)
    {r B A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * r) * Real.cosh 2) ≤ A)
    (hd : ∀ y ∈ Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      DifferentiableAt ℝ (fun u => Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ y ∈ Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      ‖fderiv ℝ (fun u => Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    (g : Space × Θ → ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-A) * hyperbolicBallRho ε N ψ ystar c) *
        (∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall c (2 * r), g (x, θ)
          ∂hyperbolicChartVolume ∂ν) ≤
      ∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall c (2 * r),
        ENNReal.ofReal (hyperbolicBallRho ε N ψ ystar x) * g (x, θ)
        ∂hyperbolicChartVolume ∂ν := by
  let a := ENNReal.ofReal (Real.exp (-A) * hyperbolicBallRho ε N ψ ystar c)
  change a * _ ≤ _
  rw [← lintegral_const_mul' a _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro θ
  dsimp only
  rw [← lintegral_const_mul' a _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (measurableSet_hyperbolicChartClosedBall _ _)
  intro x hx
  have hc : a ≤ ENNReal.ofReal (hyperbolicBallRho ε N ψ ystar x) :=
    ENNReal.ofReal_le_ofReal
      (hyperbolicBallRho_comparable_on_chart ε N hψ ystar c hr hr1 hB hscale hd hgrad hx).1
  gcongr

/-- Changing variables to the centered Cartesian ball preserves the local hyperbolic
integral and transports the integrand by the inverse boost. -/
theorem seed_lintegral_boosted_ball (c : Space) (r : ℝ) {g : Space → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ x in hyperbolicChartClosedBall c r, g x ∂hyperbolicChartVolume) =
      ∫⁻ y in Metric.closedBall (0 : Space) (Real.sinh r),
        g (joinedHyperboloidBoost y (-c)) ∂hyperbolicChartVolume := by
  let T := fun x => joinedHyperboloidBoost x c
  let S := fun y => joinedHyperboloidBoost y (-c)
  have hT : Measurable T := (contDiff_joinedHyperboloidBoost_fixed c).continuous.measurable
  have hS : Measurable S := (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous.measurable
  have hTS : Function.RightInverse S T := fun y => by
    simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse y (-c)
  have hmap : Measure.map T hyperbolicChartVolume = hyperbolicChartVolume := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hT hs]
    have h := hyperbolicChartVolume_boost_image c (hT hs)
    change hyperbolicChartVolume (T '' (T ⁻¹' s)) = hyperbolicChartVolume (T ⁻¹' s) at h
    rw [image_preimage_eq _ hTS.surjective] at h
    exact h.symm
  let Q := Metric.closedBall (0 : Space) (Real.sinh r)
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have hpre : T ⁻¹' Q = hyperbolicChartClosedBall c r := by
    ext x
    change dist (T x) 0 ≤ Real.sinh r ↔ Real.arsinh ‖T x‖ ≤ r
    rw [dist_zero_right, ← Real.sinh_le_sinh (x := Real.arsinh ‖T x‖) (y := r),
      Real.sinh_arsinh]
  change _ = ∫⁻ y in Q, (g ∘ S) y ∂hyperbolicChartVolume
  have hmapQ : Measure.map T (hyperbolicChartVolume.restrict
      (hyperbolicChartClosedBall c r)) = hyperbolicChartVolume.restrict Q := by
    rw [← hpre, ← Measure.restrict_map hT hQ, hmap]
  rw [← hmapQ, lintegral_map (hg.comp hS) hT]
  apply lintegral_congr
  intro x
  change g x = g (S (T x))
  rw [show S (T x) = x from joinedHyperboloidBoost_neg_inverse x c]

private theorem seed_lintegral_north_density {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w in northHemisphere, g w ∂sphereProb) =
      ENNReal.ofReal (1 / (4 * Real.pi)) *
        ∫⁻ z in northProjectionDisk, ENNReal.ofReal (northProjectionHeight z)⁻¹ *
          g (northProjectionChart z) := by
  rw [← map_northProjectionChart_withDensity, lintegral_map hg measurable_northProjectionChart]
  change (∫⁻ z, (g ∘ northProjectionChart) z ∂_) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    measurable_northProjectionDensity.coe_nnreal_ennreal
    (hg.comp measurable_northProjectionChart),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  change (northProjectionDensity z : ℝ≥0∞) * g (northProjectionChart z) = _
  rw [← ENNReal.ofReal_coe_nnreal, coe_northProjectionDensity,
    show 1 / (4 * Real.pi * northProjectionHeight z) =
      (1 / (4 * Real.pi)) * (northProjectionHeight z)⁻¹ by ring,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- A scaled cap integral in the physical surface measure is its planar chart integral
with the reciprocal-height density. -/
theorem seed_lintegral_scaled_cap {J r : ℝ} (hJ : 0 < J) (hrJ : r ≤ J)
    (p : UnitSphere) {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w in physicalRoundDisk p J r, g w ∂physicalSphereArea J) =
      ∫⁻ y in frameChartDisk r, (frameChartAreaDensity J y : ℝ≥0∞) *
        g (frameChartDirection p J y) := by
  let C := physicalRoundDisk p J r
  have hC : MeasurableSet C := measurableSet_physicalRoundDisk p J r
  have hsub : C ⊆ frameChartUnitHemisphere p := fun _ hw => hw.1
  have h := lintegral_frameChartArea seed_lintegral_north_density hJ p (hg.indicator hC)
  rw [lintegral_indicator hC, Measure.restrict_restrict_of_subset hsub] at h
  rw [h, ← Measure.restrict_restrict_of_subset (show frameChartDisk r ⊆ frameChartDisk J from
    fun _ hy => hy.trans_le hrJ), ← lintegral_indicator (measurableSet_frameChartDisk r)]
  apply setLIntegral_congr_fun (measurableSet_frameChartDisk J)
  intro y hy
  dsimp only [C]
  have hmem := frameChartDirection_mem_physicalRoundDisk_iff hJ p hy (r := r)
  by_cases hy' : y ∈ frameChartDisk r
  · rw [indicator_of_mem hy', indicator_of_mem (hmem.mpr hy')]
  · rw [indicator_of_notMem hy', indicator_of_notMem (fun hw => hy' (hmem.mp hw)), mul_zero]

/-- Planar Lebesgue measure controls the smaller integral, with constant one in
the scaled projection coordinates of the cap. -/
theorem seed_lintegral_planar_le_scaled_cap {J r : ℝ} (hJ : 0 < J) (hrJ : r ≤ J)
    (p : UnitSphere) {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in frameChartDisk r, g (frameChartDirection p J y)) ≤
      ∫⁻ w in physicalRoundDisk p J r, g w ∂physicalSphereArea J := by
  rw [seed_lintegral_scaled_cap hJ hrJ p hg]
  apply setLIntegral_mono' (measurableSet_frameChartDisk r)
  intro y hy
  have hyJ : y ∈ frameChartDisk J := hy.trans_le hrJ
  have hnorm : ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ < J := hyJ
  have hsq := (sq_lt_sq₀ (norm_nonneg _) hJ.le).mpr hnorm
  rw [frameChart_pair_norm_sq] at hsq
  have hheight : 0 < Real.sqrt (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) :=
    Real.sqrt_pos.2 (sub_pos.2 hsq)
  have hle : (1 : ℝ) ≤ (frameChartAreaDensity J y : ℝ) := by
    rw [coe_frameChartAreaDensity hJ, le_div_iff₀ hheight, one_mul]
    exact (Real.sqrt_le_sqrt (sub_le_self _ (by positivity))).trans_eq (Real.sqrt_sq hJ.le)
  have hle' : (1 : ℝ≥0∞) ≤ (frameChartAreaDensity J y : ℝ≥0∞) := by exact_mod_cast hle
  exact le_mul_of_one_le_left' hle'

/-- On a scaled cap centered at the outer localization direction, its actual weighted
area controls the planar integral. The displayed inverse factor comes from the chord bound
by the angular radius. -/
theorem seed_lintegral_planar_le_weighted_outer_cap
    {ε ℓ α θ : ℝ} (N : ℕ) (hε : 0 ≤ ε) (hJ : 0 < radialOuterRadius ε ℓ α)
    (hθ : 0 ≤ θ) (hθπ : θ < Real.pi / 2) (p : UnitSphere)
    {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    let J := radialOuterRadius ε ℓ α
    let ξc := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
    let H := ε ^ N * Real.exp ((1 - ε ^ 3) * ξc)
    ENNReal.ofReal (1 + (H * θ) ^ 2)⁻¹ *
        (∫⁻ y in frameChartDisk (J * Real.sin θ), g (frameChartDirection p J y)) ≤
      ∫⁻ w in physicalRoundDisk p J (J * Real.sin θ),
        ENNReal.ofReal (radialOuterRho ε ℓ α N p w) * g w ∂physicalSphereArea J := by
  dsimp only
  let J := radialOuterRadius ε ℓ α
  let ξc := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
  let H := ε ^ N * Real.exp ((1 - ε ^ 3) * ξc)
  let a := ENNReal.ofReal (1 + (H * θ) ^ 2)⁻¹
  change a * _ ≤ ∫⁻ w in physicalRoundDisk p J (J * Real.sin θ),
    ENNReal.ofReal (radialOuterRho ε ℓ α N p w) * g w ∂physicalSphereArea J
  have hr : J * Real.sin θ ≤ J := mul_le_of_le_one_right hJ.le (Real.sin_le_one _)
  calc
    _ ≤ a * (∫⁻ w in physicalRoundDisk p J (J * Real.sin θ), g w ∂physicalSphereArea J) := by
      have h := seed_lintegral_planar_le_scaled_cap hJ hr p hg
      gcongr
    _ ≤ _ := by
      rw [← lintegral_const_mul' a _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' (measurableSet_physicalRoundDisk p J _)
      intro w hw
      have hwθ : sphericalArc w p < θ := by
        rwa [physicalRoundDisk_eq_arcBall hJ hθ hθπ] at hw
      have hd : ‖(w : Space) - (p : Space)‖ ≤ θ := by
        rw [← dist_eq_norm]
        exact (dist_le_sphericalArc w p).trans hwθ.le
      have hH : 0 ≤ H := mul_nonneg (pow_nonneg hε _) (Real.exp_pos _).le
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ H * ‖(w : Space) - (p : Space)‖)
        (mul_le_mul_of_nonneg_left hd hH) 2
      have hw' : a ≤ ENNReal.ofReal (radialOuterRho ε ℓ α N p w) := by
        apply ENNReal.ofReal_le_ofReal
        change (1 + (H * θ) ^ 2)⁻¹ ≤ (1 + H ^ 2 * ‖(w : Space) - (p : Space)‖ ^ 2)⁻¹
        rw [← mul_pow]
        exact inv_anti₀ (by positivity) (add_le_add_right hsq 1)
      gcongr

/-- A continuous chart field which vanishes on the spatial faces of its unit cell
descends to a continuous function on five circles. The last two coordinates are the
original angles. The lift agrees with the field throughout the closed spatial cell. -/
theorem exists_seed_spatial_periodization
    {f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ} (hf : Continuous f)
    (hzero : ∀ x θ i, x i = 0 ∨ x i = 1 → f (x, θ) = 0) :
    ∃ F : ContinuousMap (UnitAddTorus (Fin 3 ⊕ Fin 2)) ℂ,
      ∀ (x : Fin 3 → ℝ) (θ : UnitAddTorus (Fin 2)), (∀ i, x i ∈ Icc (0 : ℝ) 1) →
        F (Sum.elim (fun i => (x i : UnitAddCircle)) θ) = f (x, θ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let s (u : UnitAddTorus (Fin 3 ⊕ Fin 2)) (i : Fin 3) : ℝ :=
    (AddCircle.equivIco (1 : ℝ) 0 (u (.inl i))).val
  have hs (u) (i) : s u i ∈ Ico (0 : ℝ) 1 := by
    simpa only [s, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (u (.inl i))).property
  let F (u : UnitAddTorus (Fin 3 ⊕ Fin 2)) : ℂ := f (s u, fun j => u (.inr j))
  have heval (x : Fin 3 → ℝ) (θ : UnitAddTorus (Fin 2)) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
      F (Sum.elim (fun i => (x i : UnitAddCircle)) θ) = f (x, θ) := by
    let u : UnitAddTorus (Fin 3 ⊕ Fin 2) := Sum.elim (fun i => (x i : UnitAddCircle)) θ
    change f (s u, θ) = f (x, θ)
    by_cases hb : ∃ i, x i = 1
    · obtain ⟨i, hi⟩ := hb
      have hsi : s u i = 0 := by
        change (AddCircle.equivIco (1 : ℝ) 0 (x i : UnitAddCircle)).val = 0
        rw [hi, AddCircle.coe_period]
        exact AddCircle.equivIco_coe_of_mem (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))
      rw [hzero _ _ i (Or.inl hsi), hzero _ _ i (Or.inr hi)]
    · have he : s u = x := by
        funext i
        apply AddCircle.equivIco_coe_of_mem
        rw [zero_add]
        exact ⟨(hx i).1, lt_of_le_of_ne (hx i).2 (fun hi => hb ⟨i, hi⟩)⟩
      rw [he]
  let Q := (Fin 3 → ↑(Icc (0 : ℝ) 1)) × UnitAddTorus (Fin 2)
  let q (z : Q) : UnitAddTorus (Fin 3 ⊕ Fin 2) :=
    Sum.elim (fun i => ((z.1 i).val : UnitAddCircle)) z.2
  have hcq : Continuous q := by
    apply continuous_pi
    intro i
    cases i with
    | inl j =>
      exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtypeVal.comp
        ((continuous_apply j).comp continuous_fst))
    | inr j => exact (continuous_apply j).comp continuous_snd
  have hq : Function.Surjective q := by
    intro u
    refine ⟨(fun i => ⟨s u i, ⟨(hs u i).1, (hs u i).2.le⟩⟩, fun j => u (.inr j)), ?_⟩
    funext i
    cases i with
    | inl j => exact AddCircle.coe_equivIco
    | inr j => rfl
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hq hcq
  have hcomp : F ∘ q = fun z : Q => f (fun i => (z.1 i).val, z.2) := by
    funext z
    exact heval _ _ (fun i => (z.1 i).property)
  have hF : Continuous F := by
    apply hquot.continuous_iff.mpr
    rw [hcomp]
    apply hf.comp
    exact (continuous_pi fun j => continuous_subtypeVal.comp
      ((continuous_apply j).comp continuous_fst)).prodMk continuous_snd
  exact ⟨⟨F, hF⟩, heval⟩

/-- Six inverse powers of the frequency size are summable on the five-dimensional
integer lattice. The comparison uses five one-dimensional exponents of size 6/5. -/
theorem summable_seed_frequency_inv_pow_six :
    Summable (fun k : Fin 5 → ℤ => ((1 + ‖k‖) ^ (6 : ℕ))⁻¹) := by
  let w (z : ℤ) : ℝ := (1 + ‖z‖) ^ (-(6 / 5 : ℝ))
  have hw₀ (z : ℤ) : 0 ≤ w z := by dsimp [w]; positivity
  have hw : Summable w := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (6 / 5)).2 (by norm_num)
    have hnat : Summable (fun n : ℕ => w (n : ℤ)) := by
      refine h.congr fun n => ?_
      dsimp [w]
      rw [Int.norm_natCast, Real.rpow_neg (by positivity), one_div,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), add_comm (n : ℝ) 1]
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨hnat, by simpa only [w, norm_neg] using hnat⟩
  have hprod : ∀ d : ℕ, Summable (fun k : Fin d → ℤ => ∏ i, w (k i)) := by
    intro d
    induction d with
    | zero => exact Summable.of_finite
    | succ d ih =>
      let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)
      apply e.summable_iff.mp
      have hp := hw.mul_of_nonneg ih hw₀ (fun k => Finset.prod_nonneg fun i _ => hw₀ (k i))
      simpa only [Function.comp_def, e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ] using hp
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hprod 5)
  let A : ℝ := 1 + ‖k‖
  have hA : 0 < A := by dsimp [A]; positivity
  have hsplit : (A ^ (6 : ℕ))⁻¹ = ∏ _i : Fin 5, A ^ (-(6 / 5 : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast (A ^ (-(6 / 5 : ℝ))) 5,
      ← Real.rpow_mul hA.le, show -(6 / 5 : ℝ) * ((5 : ℕ) : ℝ) = -(6 : ℝ) by norm_num,
      Real.rpow_neg hA.le, Real.rpow_ofNat]
  change (A ^ (6 : ℕ))⁻¹ ≤ _
  rw [hsplit]
  apply Finset.prod_le_prod₀
  · intro i _
    positivity
  · intro i _
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add le_rfl (norm_le_pi_norm k i)) (by norm_num)

/-- The five-dimensional Cauchy–Schwarz estimate converts a square sum with
three spare derivatives into the absolute sum of the Fourier amplitudes. -/
theorem seed_frequency_l1_le_three_spare {a : (Fin 5 → ℤ) → ℂ}
    (ha : Summable (fun k => ((1 + ‖k‖) ^ 3 * ‖a k‖) ^ 2)) :
    Summable (fun k => ‖a k‖) ∧
      (∑' k, ‖a k‖) ≤
        Real.sqrt (∑' k : Fin 5 → ℤ, ((1 + ‖k‖) ^ (6 : ℕ))⁻¹) *
          Real.sqrt (∑' k, ((1 + ‖k‖) ^ 3 * ‖a k‖) ^ 2) := by
  let w (k : Fin 5 → ℤ) : ℝ := ((1 + ‖k‖) ^ (3 : ℕ))⁻¹
  let v (k : Fin 5 → ℤ) : ℝ := (1 + ‖k‖) ^ 3 * ‖a k‖
  have hw : ∀ k, w k ^ 2 = ((1 + ‖k‖) ^ (6 : ℕ))⁻¹ := fun k => by
    change (((1 + ‖k‖) ^ (3 : ℕ))⁻¹) ^ (2 : ℕ) = _
    rw [inv_pow, ← pow_mul]
  have hp : ∀ k, w k * v k = ‖a k‖ := fun k => by
    dsimp [w, v]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    (f := w) (g := v) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr (by norm_num)) (fun k => by dsimp [w]; positivity)
    (fun k => by dsimp [v]; positivity)
    (by simpa only [Real.rpow_two, hw] using summable_seed_frequency_inv_pow_six)
    (by simpa only [Real.rpow_two, v] using ha)
  simpa only [hp, Real.rpow_two, hw, ← Real.sqrt_eq_rpow, v] using h

/-- Finite Seeley reflection matches the normal derivative of order m at the shell
endpoint whenever there are more than m nodes. The function may already be a mixed
tangential derivative, so the identity also matches mixed endpoint jets. -/
theorem iteratedDeriv_seed_seeley_at_zero {f : ℝ → ℝ} {n m : ℕ}
    (hf : ContDiff ℝ m f) (hm : m < n) :
    iteratedDeriv m (fun x => ∑ j ∈ Finset.range n,
      seeleyFiniteWeight n j * f (-(2 : ℝ) ^ j * x)) 0 = iteratedDeriv m f 0 := by
  have hdiff (j : ℕ) : ContDiff ℝ m (fun x : ℝ =>
      seeleyFiniteWeight n j * f (-(2 : ℝ) ^ j * x)) :=
    contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))
  rw [iteratedDeriv_fun_sum (fun j _ => (hdiff j).contDiffAt)]
  trans (∑ j ∈ Finset.range n, seeleyFiniteWeight n j * (-(2 : ℝ) ^ j) ^ m) *
    iteratedDeriv m f 0
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hf]
    simp only [mul_zero, mul_assoc]
  · rw [sum_seeleyFiniteWeight_mul_pow hm, one_mul]

/-- The increment of a coefficient is the integral of its amplitude derivative. Adding
the same prescribed large coefficient at both ends cancels it exactly. -/
theorem seed_fixed_coefficient_amplitude_increment {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a da : ℝ → F} (P₁ : F)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (da t) t)
    (hi : IntervalIntegrable da volume 0 1) :
    (P₁ + a 1) - (P₁ + a 0) = ∫ t in (0 : ℝ)..1, da t := by
  rw [add_sub_add_left_eq_sub]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le zero_le_one] using ht)) hi).symm

/-- An amplitude derivative bound on the unit segment transfers to the coefficient
increment with exactly the same polynomial loss. -/
theorem norm_seed_fixed_coefficient_amplitude_increment_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a da : ℝ → F} (P₁ : F) {C ε V : ℝ} (N : ℕ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (da t) t)
    (hi : IntervalIntegrable da volume 0 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖da t‖ ≤ C * ε⁻¹ ^ N * V) :
    ‖(P₁ + a 1) - (P₁ + a 0)‖ ≤ C * ε⁻¹ ^ N * V := by
  rw [seed_fixed_coefficient_amplitude_increment P₁ hd hi]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := da) (C := C * ε⁻¹ ^ N * V) (fun t ht =>
      by
      rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hb t ⟨ht.1.le, ht.2⟩)
  simpa only [sub_zero, abs_one, mul_one] using h


/-- The binomial derivative expansion yields a local square-integral product bound.
For total order at most m, one of the two factors in each term has three spare
derivatives when m is at least five. The measure may be restricted to a chart. -/
theorem eLpNorm_seed_iteratedFDeriv_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {m k : ℕ} (hm : 5 ≤ m) (hk : k ≤ m)
    {F₂ G₂ Fsup Gsup : ℝ≥0∞}
    (hF₂ : ∀ i ≤ m, eLpNorm (iteratedFDeriv ℝ i f) 2 μ ≤ F₂)
    (hG₂ : ∀ i ≤ m, eLpNorm (iteratedFDeriv ℝ i g) 2 μ ≤ G₂)
    (hFsup : ∀ i, i + 3 ≤ m → eLpNorm (iteratedFDeriv ℝ i f) ∞ μ ≤ Fsup)
    (hGsup : ∀ i, i + 3 ≤ m → eLpNorm (iteratedFDeriv ℝ i g) ∞ μ ≤ Gsup) :
    eLpNorm (iteratedFDeriv ℝ k (fun x => f x * g x)) 2 μ ≤
      2 ^ k * max (Fsup * G₂) (F₂ * Gsup) := by
  let a (i : ℕ) (x : E) := ‖iteratedFDeriv ℝ i f x‖
  let b (j : ℕ) (x : E) := ‖iteratedFDeriv ℝ j g x‖
  let q (i : ℕ) : E → ℝ := (k.choose i : ℝ) • fun x => a i x * b (k - i) x
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      eLpNorm (q i) 2 μ ≤ (k.choose i : ℝ≥0∞) * max (Fsup * G₂) (F₂ * Gsup) := by
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have ha : ∀ p, eLpNorm (a i) p μ = eLpNorm (iteratedFDeriv ℝ i f) p μ :=
      fun _ => eLpNorm_norm _ (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    have hb : ∀ p, eLpNorm (b (k - i)) p μ = eLpNorm (iteratedFDeriv ℝ (k - i) g) p μ :=
      fun _ => eLpNorm_norm _ (hg.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    have hc : Continuous (fun (z : ℝ × ℝ) => z.1 * z.2) :=
      continuous_fst.mul continuous_snd
    have hmul : ∀ᵐ x ∂μ, ‖a i x * b (k - i) x‖₊ ≤
        (1 : ℝ≥0) * ‖a i x‖₊ * ‖b (k - i) x‖₊ :=
      Filter.Eventually.of_forall fun x => by rw [nnNorm_mul, one_mul]
    change eLpNorm ((k.choose i : ℝ) • fun x => a i x * b (k - i) x) 2 μ ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_natCast]
    gcongr
    by_cases hlow : i + 3 ≤ m
    · have h := eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_pos (2 : ℝ≥0∞)
        (fun x y : ℝ => x * y) 1 hc hmul (by norm_num)
      rw [ENNReal.coe_one, one_mul, ha, hb] at h
      exact h.trans ((mul_le_mul' (hFsup i hlow) (hG₂ (k - i) (by omega))).trans
        (le_max_left _ _))
    · have h := eLpNorm_le_eLpNorm_mul_eLpNorm_top_of_pos (2 : ℝ≥0∞)
        (fun x y : ℝ => x * y) 1 hc hmul (by norm_num)
      rw [ENNReal.coe_one, one_mul, ha, hb] at h
      exact h.trans ((mul_le_mul' (hF₂ i (by omega)) (hGsup (k - i) (by omega))).trans
        (le_max_right _ _))
  calc
    _ ≤ eLpNorm (∑ i ∈ Finset.range (k + 1), q i) 2 μ := by
      apply eLpNorm_mono_real
        ((hf.mul hg).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      intro x
      simpa only [q, a, b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using
        norm_iteratedFDeriv_mul_le hf hg x (n := k) (by simp)
    _ ≤ ∑ i ∈ Finset.range (k + 1), eLpNorm (q i) 2 μ := eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ≥0∞) * max (Fsup * G₂) (F₂ * Gsup) :=
      Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
      Nat.cast_ofNat]


/-- The increment of the physical reciprocal, after normalizing by the base gap,
has an explicit trial first-jet factor in every summand. -/
theorem seed_normalized_gap_inv_sub_one {n : ℕ} (p v : SeedFirstJet n) (α ε t : ℝ)
    (hp : seedSpacelike p ≠ 0)
    (ht : seedSpacelike (seedJetSegment p v (α * ε / 2) t) ≠ 0) :
    let d := seedSpacelike (seedJetSegment p v (α * ε / 2) t) / seedSpacelike p
    d⁻¹ - 1 = (t * ε / 2 * (α / seedSpacelike p)) *
      (∑ i, v.2 i * (2 * p.2 i + (t * (α * ε / 2)) * v.2 i)) * d⁻¹ := by
  dsimp only
  let d := seedSpacelike (seedJetSegment p v (α * ε / 2) t) / seedSpacelike p
  change d⁻¹ - 1 = _ * d⁻¹
  have hd : d ≠ 0 := div_ne_zero ht hp
  have hgap := seed_normalized_gap p v α ε t hp
  change d = _ at hgap
  calc
    d⁻¹ - 1 = (1 - d) * d⁻¹ := by rw [sub_mul, one_mul, mul_inv_cancel₀ hd]
    _ = _ := by
      have hdef : 1 - d = (t * ε / 2 * (α / seedSpacelike p)) *
          ∑ i, v.2 i * (2 * p.2 i + (t * (α * ε / 2)) * v.2 i) := by
        rw [hgap]
        ring
      rw [hdef]

/-- The phase slope of the actual scaled outer jet has constant amplitude derivative. -/
theorem hasDerivAt_seed_outer_slope (α : ℝ) (p v : AcousticOuterFirstJet) (t : ℝ) :
    HasDerivAt (fun s : ℝ => acousticOuterSlope α (p + s • v)) (α * v.2.1) t := by
  change HasDerivAt (fun s : ℝ => 1 + α * (p.2.1 + s * v.2.1)) _ t
  simpa only [one_mul] using
    ((((hasDerivAt_id' t).mul_const v.2.1).const_add p.2.1).const_mul α).const_add 1

/-- The amplitude derivative of the actual scaled metric numerator pairs each varied
component with its current value. The angular metric factor is fixed along the segment. -/
theorem hasDerivAt_seed_outer_numerator (α L κ : ℝ) (p v : AcousticOuterFirstJet) (t : ℝ) :
    HasDerivAt (fun s : ℝ => acousticOuterNumerator α L κ (p + s • v))
      (2 * v.1 - α * κ * (2 * (p.1 + t * v.1) * v.1) -
        α * ScaledAcousticJet.angularCoeff α L κ *
          (2 * (p.2.2.1 + t * v.2.2.1) * v.2.2.1 +
            2 * (p.2.2.2 + t * v.2.2.2) * v.2.2.2)) t := by
  have h (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add a
  have hs (a b : ℝ) : HasDerivAt (fun s : ℝ => (a + s * b) ^ 2)
      (2 * (a + t * b) * b) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (h a b).fun_pow 2
  have hG := (hs p.2.2.1 v.2.2.1).add (hs p.2.2.2 v.2.2.2)
  have hR := ((h p.1 v.1).const_mul 2).sub ((hs p.1 v.1).const_mul (α * κ))
  convert hR.sub (hG.const_mul (α * ScaledAcousticJet.angularCoeff α L κ)) using 1
  funext s
  simp only [acousticOuterNumerator, acousticOuterJet, ScaledAcousticJet.numerator,
    ScaledAcousticJet.gradSq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, Pi.sub_apply, Pi.add_apply]
  ring

end NLW
