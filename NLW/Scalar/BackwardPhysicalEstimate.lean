module

public import NLW.Scalar.BackwardPhysicalMoments
public import NLW.Scalar.BackwardTestRealization
public import NLW.Scalar.BackwardWeightedTests
public import NLW.Scalar.BackwardWaveOutput

import all NLW.Scalar.BackwardSlope

/-! # Weighted test estimates from physical coefficients

A common compact spatial remainder support, low derivative bounds, and
ellipticity determine the unweighted estimate constant before the stage
weights and tail start are chosen.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "ST" => ℝ × Space

/-- The coercivity conversion factor from physical ellipticity to the Bessel
chart energy with its zeroth-order term. -/
@[expose] noncomputable def backwardPhysicalTestCoercivity (ell : ℝ) : ℝ :=
  (Real.sqrt (min 1 (ell * (2 * Real.pi) ^ 2)))⁻¹

private theorem backwardPhysicalTestCoercivity_nonneg (ell : ℝ) :
    0 ≤ backwardPhysicalTestCoercivity ell :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem backwardPhysicalTestCoercivity_eq {ell : ℝ} (hell : 0 < ell) :
    backwardPhysicalTestCoercivity ell ^ 2 * min 1 (ell * (2 * Real.pi) ^ 2) = 1 := by
  have hμ : 0 < min 1 (ell * (2 * Real.pi) ^ 2) := lt_min zero_lt_one (by positivity)
  rw [backwardPhysicalTestCoercivity, inv_pow, Real.sq_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']

/-- A common unweighted estimate constant for the four backward test orders,
depending on the spatial support, shift, derivative bound and ellipticity. -/
@[expose] noncomputable def backwardPhysicalTestConstant (K : Set Space) (b M ell : ℝ) : ℝ :=
  backwardTestIntegralConstant b (backwardPhysicalTestCoercivity ell)
    (backwardPhysicalUniformMomentBound K M)

/-- The uniform backward test baseline formed from the physical constants.
Its inputs are independent of the tail start and terminal time. -/
@[expose] noncomputable def backwardPhysicalTestBaseline (δ : ℝ) (K : Set Space) (b M ell : ℝ) : ℝ :=
  backwardTestBaseline δ (fun _ ↦ backwardPhysicalTestConstant K b M ell)

/-- The physical estimate constant is positive whenever the uniform spatial
derivative bound is nonnegative. -/
theorem backwardPhysicalTestConstant_pos (K : Set Space) (b ell : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 < backwardPhysicalTestConstant K b M ell := by
  have hmoment (n : ℕ) : 0 ≤ backwardPhysicalMomentConstant n K := by
    have h := fourierL1Constant_nonneg
    unfold backwardPhysicalMomentConstant
    positivity
  exact backwardTestIntegralConstant_pos (backwardPhysicalTestCoercivity_nonneg ell)
    (add_nonneg (add_nonneg (add_nonneg hM (mul_nonneg (hmoment 5) hM))
      (mul_nonneg (hmoment 4) hM)) (mul_nonneg (hmoment 0) hM))

/-- The physical baseline dominates the unweighted estimate rate by at
least one on the positive logarithmic time scale. -/
theorem backwardPhysicalTestBaseline_slope {h δ s : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (K : Set Space) (b M ell : ℝ) {p : ℤ × ℤ} (hp : p ∈ backwardWavePairs)
    (hs : Real.log h / δ < s) :
    backwardPhysicalTestConstant K b M ell + 1 <
      deriv (fun u ↦ Real.log
        (backwardWaveWeight h δ (backwardPhysicalTestBaseline δ K b M ell) A t p.2 u)) s :=
  backwardTestBaseline_slope hh hδ ht hA (fun _ ↦ backwardPhysicalTestConstant K b M ell) hp hs

section Physical

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i k, ContDiff ℝ ∞ (dbase i k))
variable (hK : IsCompact K) (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i k s x, x ∉ K → d i k (s, x) = dbase i k s)
variable {a M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
variable (hβc : ∀ t ∈ Ioi a, ∀ i, ‖Bbase t i‖ ≤ M)
variable (hgc : ∀ t ∈ Ioi a, ∀ i k, ‖dbase i k t‖ ≤ M ∧ ‖deriv (dbase i k) t‖ ≤ M)
variable (hβjet : ∀ t ∈ Ioi a, ∀ i n, n ≤ 7 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ M)
variable (hgjet : ∀ t ∈ Ioi a, ∀ i k n, n ≤ 6 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ d i k (t, y) - dbase i k t) x‖ ≤ M)
variable (hgdjet : ∀ t ∈ Ioi a, ∀ i k n, n ≤ 2 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i k) (t, y) (1, 0) - deriv (dbase i k) t) x‖ ≤ M)
variable (hsymm : ∀ t x i k, d i k (t, x) = d k i (t, x))
variable (helliptic : ∀ t ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
  ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ k, d i k (t, x) * (z i * z k))

local notation "Cphy" => backwardPhysicalTestConstant K b M ell
local notation "wave" => backwardTestWave B (backwardHalfDivergenceShift B b) d

include hB hd Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic

/-- The backward integral estimate on physical compact tests holds uniformly
for every integer spatial order from minus one through four. -/
theorem backward_physical_unweighted_test_bound
    (z : backwardWaveTestSpace) (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4) :
    ∀ r ∈ Ioi a, backwardSobolevSliceNorm j (backwardWaveSpatialFourier z) r +
      backwardSobolevSliceNorm (j - 1) (backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z)) r ≤
        Cphy * ∫ s in Ioi r, Real.exp (Cphy * (s - r)) *
          backwardSobolevSliceNorm (j - 1) (backwardWaveSpatialFourier (wave z)) s := by
  obtain ⟨β, g, R, _c, hRdef, hR, _hc, _hcoerc, hmatch, hmatchDeriv, hmetric,
    _hmetricT, _hgderiv, _hreal, _hgconst, hβ, hg, hgt, _henergy⟩ :=
    exists_backwardBesselPhysicalMoments hB hd (fun i s ↦ Bbase s i) dbase
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hBbase) hdbase hK
      (fun s x hs i ↦ congrArg (fun V : Space ↦ V i) (hB_out s x hs))
      (fun s x hs i k ↦ hd_out i k s x hs) hM hell hβc hgc hβjet hgjet hgdjet
      (fun q i k ↦ hsymm q.1 q.2 i k) helliptic
  intro r hr
  have hz : ContDiff ℝ ∞ (z : ST → ℂ) ∧ HasCompactSupport (z : ST → ℂ) := z.property
  have he := backwardTestWave_slice_norm_le_integral_of_moments hB hd hz.1 hz.2
    j hj₀ hj₁ b β g (backwardPhysicalTestCoercivity_nonneg ell) hR hell
    (backwardPhysicalTestCoercivity_eq hell).ge hβ hg hgt hmatch hmatchDeriv
    (fun t i k x ↦ (hmetric t i k x).symm) (fun t _ ↦ hsymm t) helliptic hr
  simpa only [backwardSobolevSliceNorm, backwardWaveSpatialFourier, backwardWavePhysicalTimeDerivative,
    backwardTestTimeDeriv, backwardPhysicalTestConstant, hRdef] using he

/-- The four estimates use the same physical estimate constant and the same
test-independent baseline. -/
theorem backward_physical_unweighted_test_pair_bounds :
    ∀ (z : backwardWaveTestSpace) (p : ℤ × ℤ), p ∈ backwardWavePairs →
      ∀ r ∈ Ioi a, backwardSobolevSliceNorm p.1 (backwardWaveSpatialFourier z) r +
        backwardSobolevSliceNorm (p.1 - 1) (backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z)) r ≤
          Cphy * ∫ s in Ioi r, Real.exp (Cphy * (s - r)) *
            backwardSobolevSliceNorm (p.1 - 1) (backwardWaveSpatialFourier (wave z)) s := by
  intro z p hp
  have hj : -1 ≤ p.1 ∧ p.1 ≤ 4 := by
    simp only [backwardWavePairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  exact backward_physical_unweighted_test_bound b hB hd Bbase dbase hBbase hdbase hK hB_out hd_out
    hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic z p.1 hj.1 hj.2

/-- The four joint weighted estimates for physical compact tests, with baseline
fixed by the supplied spatial bounds. Only the time-tail measure uses the start
time. -/
theorem backward_physical_weighted_test_pair_bounds
    {h δ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) (z : backwardWaveTestSpace) :
    let U := backwardWaveWeight h δ (backwardPhysicalTestBaseline δ K b M ell) A t
    let P := backwardWaveSpatialFourier (wave z)
    let u := backwardWaveSpatialFourier z
    let du := backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z)
    ∀ p ∈ backwardWavePairs,
      MemLp (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) ∧
      MemLp (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ∧
      lpNorm (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) +
        lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ≤
        (2 * Cphy) * lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • P q) 2
          (sourceTailMeasure a) := by
  have hback := backward_physical_unweighted_test_pair_bounds b hB hd Bbase dbase hBbase hdbase
    hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic z
  exact backward_wave_test_weighted_pair_bounds
    (C := fun _ ↦ Cphy) hh hδ ht hA ha
    (fun _ _ ↦ (backwardPhysicalTestConstant_pos K b ell hM).le)
    hB (contDiff_backwardHalfDivergenceShift hB b) hd z hback

end Physical

end NLW
