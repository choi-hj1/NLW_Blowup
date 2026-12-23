module

public import NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The difference energy at order zero on the whole sphere

Section 6.2, uniqueness for the finite symmetric system (6.6). The energy of a difference `w`, with
the time matrix `A` and the fluxes `S j` along the tangential generators, is integrated over the
torus times the whole sphere. The coefficients are functions of time and of the point with one
derivative; nothing is assumed about caps, frames or the radius.

The results summarized here hold under the hypotheses of `outerExact_difference_eq_zero`.
-/

public section

open Function MeasureTheory Set
open scoped Matrix

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterExactDifference : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance instIsOpenPosMeasureSphereProbOuterExactDifference :
    sphereProb.IsOpenPosMeasure := by
  unfold sphereProb
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

local instance instIsOpenPosMeasureOuterTransverseMeasureOuterExactDifference :
    outerTransverseMeasure.IsOpenPosMeasure := by
  unfold outerTransverseMeasure outerTorusMeasure
  infer_instance

private theorem outerExact_pair_continuous :
    Continuous (fun p : Mat × Vec × Vec ↦ p.2.1 ⬝ᵥ (Matrix.of p.1 *ᵥ p.2.2)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

private theorem outerExact_continuous_slice {E : Type*} [TopologicalSpace E] {a b : ℝ}
    {f : ℝ → X → E} (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ (univ : Set X))) {t : ℝ}
    (ht : t ∈ Icc a b) : Continuous (f t) := continuousOn_univ.mp (hf.uncurry_left t ht)

/-- Section 6.2: a section with one continuous derivative which vanishes at the initial time
vanishes on the interval, if it satisfies a symmetric system whose right side is bounded by the
section itself. The hypothesis `hbound` bounds the derivatives of the coefficients, `heq` contains
the system. -/
theorem outerExact_difference_eq_zero {a b c K L J : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hL : 0 ≤ L)
    {A At : ℝ → X → Mat} {S Sx : Letter → ℝ → X → Mat} {w wt : ℝ → X → Vec}
    {wx : Letter → ℝ → X → Vec}
    (hA : ContinuousOn (uncurry A) (Icc a b ×ˢ (univ : Set X)))
    (hAt : ContinuousOn (uncurry At) (Icc a b ×ˢ (univ : Set X)))
    (hw : ContinuousOn (uncurry w) (Icc a b ×ˢ (univ : Set X)))
    (hwt : ContinuousOn (uncurry wt) (Icc a b ×ˢ (univ : Set X)))
    (hS : ∀ j, ∀ t ∈ Icc a b, Continuous (S j t)) (hSx : ∀ j, ∀ t ∈ Icc a b, Continuous (Sx j t))
    (hwx : ∀ j, ∀ t ∈ Icc a b, Continuous (wx j t))
    (hAd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s ↦ A s x) (At t x) t)
    (hwd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s ↦ w s x) (wt t x) t)
    (hSd : ∀ t ∈ Ioo a b, ∀ j s x, HasDerivAt
      (fun r ↦ S j t (finiteAcousticTangentialFlow J j r x))
        (Sx j t (finiteAcousticTangentialFlow J j s x)) s)
    (hwxd : ∀ t ∈ Ioo a b, ∀ j s x, HasDerivAt
      (fun r ↦ w t (finiteAcousticTangentialFlow J j r x))
        (wx j t (finiteAcousticTangentialFlow J j s x)) s)
    (hAs : ∀ t ∈ Icc a b, ∀ x, (Matrix.of (A t x)).IsSymm)
    (hSs : ∀ t ∈ Icc a b, ∀ j x, (Matrix.of (S j t x)).IsSymm)
    (hmass : ∀ t ∈ Icc a b, ∀ x, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ finiteAcousticDiskDensity (A t x) z)
    (hbound : ∀ t ∈ Ioo a b, ∀ x, finiteAcousticDiskDensity (At t x) (w t x) +
      ∑ j, finiteAcousticDiskDensity (Sx j t x) (w t x) ≤ K * ∑ i, w t x i ^ 2)
    (heq : ∀ t ∈ Ioo a b, ∀ x, w t x ⬝ᵥ (Matrix.of (A t x) *ᵥ wt t x +
      ∑ j, Matrix.of (S j t x) *ᵥ wx j t x) ≤ L * ∑ i, w t x i ^ 2)
    (hzero : ∀ x, w a x = 0) : ∀ t ∈ Icc a b, ∀ x, w t x = 0 := by
  let e (s : ℝ) (x : X) : ℝ := finiteAcousticDiskDensity (A s x) (w s x)
  let q (s : ℝ) (x : X) : ℝ := finiteAcousticDiskDensity (At s x) (w s x) +
    2 * (w s x ⬝ᵥ (Matrix.of (A s x) *ᵥ wt s x))
  let p (j : Letter) (s : ℝ) (x : X) : ℝ := finiteAcousticDiskDensity (S j s x) (w s x)
  let d (j : Letter) (s : ℝ) (x : X) : ℝ := finiteAcousticDiskDensity (Sx j s x) (w s x) +
    2 * (w s x ⬝ᵥ (Matrix.of (S j s x) *ᵥ wx j s x))
  have hcts := outerExact_pair_continuous
  have he : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set X)) :=
    hcts.comp_continuousOn (hA.prodMk (hw.prodMk hw))
  have hq : ContinuousOn (uncurry q) (Icc a b ×ˢ (univ : Set X)) :=
    (hcts.comp_continuousOn (hAt.prodMk (hw.prodMk hw))).add
      (continuousOn_const.mul (hcts.comp_continuousOn (hA.prodMk (hw.prodMk hwt))))
  have hws {s : ℝ} (hs : s ∈ Icc a b) := outerExact_continuous_slice hw hs
  have htime (s : ℝ) (hs : s ∈ Ioo a b) (x : X) : HasDerivAt (e · x) (q s x) s :=
    (disk_pair_hasDerivAt (hwd s hs x) (hAd s hs x)).congr_deriv (by
      rw [disk_pair_symmetric (hAs s (Ioo_subset_Icc_self hs) x)]
      simp only [q]
      ring)
  have hspace (s : ℝ) (hs : s ∈ Ioo a b) (j : Letter) (r : ℝ) (x : X) :
      HasDerivAt (fun l ↦ p j s (finiteAcousticTangentialFlow J j l x))
        (d j s (finiteAcousticTangentialFlow J j r x)) r :=
    (disk_pair_hasDerivAt (hwxd s hs j r x) (hSd s hs j r x)).congr_deriv (by
      rw [disk_pair_symmetric (hSs s (Ioo_subset_Icc_self hs) j _)]
      simp only [d]
      ring)
  have hM : 0 ≤ (K + 2 * L) / c := div_nonneg (by linarith only [hK, hL]) hc.le
  have hbulk (s : ℝ) (hs : s ∈ Ioo a b) (x : X) :
      q s x + ∑ j, d j s x ≤ (K + 2 * L) / c * e s x + 0 := by
    have h₁ := mul_le_mul_of_nonneg_left (hmass s (Ioo_subset_Icc_self hs) x (w s x)) hM
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at h₁
    have h₂ := hbound s hs x
    have h₃ := heq s hs x
    simp only [dotProduct_add, dotProduct_sum] at h₃
    simp only [q, d, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ ≤ (K + 2 * L) / c * finiteAcousticDiskDensity (A s x) (w s x) + 0
    linarith only [h₁, h₂, h₃]
  have henergy (n : ℕ) (s : ℝ) (hs : s ∈ Ioo a b) :
      let E := fun s ↦ ∫ x, finiteAcousticDiskCutoff n (fun _ ↦ 0) (fun _ : X ↦ 1) s x * e s x ∂outerTransverseMeasure
      HasDerivAt E (deriv E s) s ∧ deriv E s ≤ (K + 2 * L) / c * E s + 0 := by
    have h := finiteAcousticDisk_cutoff_energy (J := J) (K := (K + 2 * L) / c)
      (H := fun _ ↦ 0) contDiff_const (height := fun _ : X ↦ 1) continuous_const
      (hx := fun _ _ ↦ 0) (fun _ ↦ continuous_const) (fun _ s _ ↦ hasDerivAt_const s 1)
      (e := e) (q := q) (B := fun _ _ ↦ 0) (p := p) (d := d) he hq htime
      (fun s hs j ↦ hcts.comp ((hS j s (Ioo_subset_Icc_self hs)).prodMk
        ((hws (Ioo_subset_Icc_self hs)).prodMk (hws (Ioo_subset_Icc_self hs)))))
      (fun s hs j ↦ (hcts.comp ((hSx j s (Ioo_subset_Icc_self hs)).prodMk
        ((hws (Ioo_subset_Icc_self hs)).prodMk (hws (Ioo_subset_Icc_self hs))))).add
        (continuous_const.mul (hcts.comp ((hS j s (Ioo_subset_Icc_self hs)).prodMk
          ((hws (Ioo_subset_Icc_self hs)).prodMk (hwx j s (Ioo_subset_Icc_self hs)))))))
      hspace hbulk (fun _ _ ↦ continuous_const)
      (fun s _ x _ ↦ by simp) n hs
    simpa only [mul_zero, integral_zero] using h
  intro t ht x
  have hu : {x : X | (0 : ℝ) < 1} = univ := by simp
  have hgr := finiteAcousticDisk_energy_le_gronwall (H := fun _ ↦ 0) continuous_const
    (height := fun _ : X ↦ 1) continuous_const he henergy ht
  have h₀ (x : X) : e a x = 0 := by
    simp only [e, hzero x, finiteAcousticDiskDensity, zero_dotProduct]
  simp only [hu, h₀, Measure.restrict_univ, integral_zero, gronwallBound_ε0_δ0] at hgr
  have hn (y : X) : 0 ≤ e t y := (mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦
    sq_nonneg (w t y i))).trans (hmass t ht y _)
  have hec : Continuous (e t) := outerExact_continuous_slice he ht
  have hae := (integral_eq_zero_iff_of_nonneg hn (disk_integrable hec)).mp
    (le_antisymm hgr (integral_nonneg hn))
  have hval : e t x = 0 := congrFun ((hec.ae_eq_iff_eq outerTransverseMeasure continuous_zero).mp hae) x
  have hsq : ∑ i, w t x i ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right ((hmass t ht x (w t x)).trans hval.le) hc
  funext i
  have hi := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w t x j)) (Finset.mem_univ i)).trans hsq
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hi (sq_nonneg _))

end NLW
