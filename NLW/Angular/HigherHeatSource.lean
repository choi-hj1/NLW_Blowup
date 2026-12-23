module

public import NLW.Angular.JointSource

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Abel

/-! # The higher inward heat source

The joint source splits into a scalar difference of slow logarithmic coefficients
and a chart contribution carrying all products involving earlier oscillatory
profiles. The scalar formula works on any spatial carrier, so it can be formed
from the global slow potentials before restriction to a chart.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

variable {a : ℝ}

/-- The scalar velocity at order `j` contributed by the radial background and
the slow heat potentials. The spatial point is held fixed in the derivative. -/
@[expose] noncomputable def inwardScalarSlowVelocity {Y : Type*} (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) (j : ℕ) (t : ℝ) (y : Y) : ℂ :=
  (radialProfileVelocity c ℓ t j : ℂ) +
    if 2 ≤ j then 2 * derivWithin (fun u ↦ H (j - 2) (u, y)) (Ici a) t else 0

/-- The global slow part of the heat source, with the purely radial logarithmic
coefficient subtracted. Both logarithmic coefficients are formed pointwise in space
from velocities strictly below order `i`. -/
@[expose] noncomputable def inwardSlowHeatSource {Y : Type*} (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) (i : ℕ) (t : ℝ) (y : Y) : ℂ :=
  derivWithin (fun u : ℝ ↦
    logCoeff (u : ℂ) (truncateProfile i (fun j ↦ inwardScalarSlowVelocity a c ℓ H j u y)) i -
      logCoeff (u : ℂ) (truncateProfile i (fun j ↦ (radialProfileVelocity c ℓ u j : ℂ))) i)
    (Ici a) t / 2

/-- Restricting global slow potentials along a spatial chart restricts their
scalar source by the same map. Only time differentiation enters this source. -/
theorem inward_slow_heat_source_comp_chart {X Y : Type*} (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) (chart : X → Y)
    (i : ℕ) (t : ℝ) (y : X) :
    inwardSlowHeatSource a c ℓ (fun j p ↦ H j (p.1, chart p.2)) i t y =
      inwardSlowHeatSource a c ℓ H i t (chart y) := rfl

/-- The change in velocity when the oscillatory potentials are inserted is their
velocity alone. This is the differing factor in the oscillatory logarithmic
products, including products with slow or radial factors. -/
theorem profileVelocity_sub_slow {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : ProfileOperators A) (F H Gb : ℕ → A) (j : ℕ) :
    profileVelocity D F H Gb j - profileVelocity D 0 H Gb j =
      profileVelocity D F 0 0 j := by
  by_cases hj : 2 ≤ j
  · have hj₁ : 1 ≤ j := by omega
    simp only [profileVelocity, profilePotential, ite_eq_left hj, ite_eq_left hj₁,
      Pi.zero_apply, map_zero, mul_zero, zero_add, add_zero, map_add, mul_add]
    abel
  · simp only [profileVelocity, ite_eq_right hj, Pi.zero_apply, map_zero,
      mul_zero, ite_self, add_zero, sub_zero]

private theorem kappaDerivation_zeroMode_apply_derivWithin (h : ProfilePoint → ℂ)
    (hh : ContDiffOn ℝ ∞ h (profileDomain a)) (z : profileDomain a) (q : WaveLattice) :
    kappaDerivation a (zeroMode h hh) z q =
      derivWithin (fun t : ℝ ↦ h (t, z.val.2)) (Ici a) z.val.1 * latticeDelta q := by
  rw [kappaDerivation, directionalDerivation_zeroMode_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ (t, z.val.2)) (1, 0, 0) z.val.1 :=
    (hasDerivAt_id' z.val.1).prodMk (hasDerivAt_const z.val.1 z.val.2)
  have hmaps : MapsTo (fun t : ℝ ↦ (t, z.val.2)) (Ici a) (profileDomain a) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hd := ((hh.differentiableOn (by simp)) z.val z.property).hasFDerivWithinAt
  exact congrArg (· * latticeDelta q)
    ((hd.comp_hasDerivWithinAt z.val.1 hline.hasDerivWithinAt hmaps).derivWithin
      (uniqueDiffOn_Ici a z.val.1 z.property.1)).symm

/-- The radial and slow heat potentials contribute only to the joint mode of
the velocity. Its coefficient is the pointwise scalar slow velocity. -/
theorem inward_slow_profileVelocity_apply (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (j : ℕ) (z : profileDomain a) (q : WaveLattice) :
    profileVelocity (inwardProfileOperators a P d Λ) 0 (fun k ↦ zeroMode (H k) (hH k))
      (radialPotentialCoeff a c ℓ) j z q =
      inwardScalarSlowVelocity a c ℓ H j z.val.1 z.val.2 * latticeDelta q := by
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let H₀ : ℕ → SlowProfile a := fun k ↦ zeroMode (H k) (hH k)
  have hadd : profileVelocity D 0 H₀ Gb j =
      profileVelocity D 0 0 Gb j + (if 2 ≤ j then 2 * D.slow (H₀ (j - 2)) else 0) := by
    by_cases hj : 2 ≤ j <;>
      simp only [profileVelocity, profilePotential, hj, ite_true, ite_false,
        Pi.zero_apply, map_zero, mul_zero, ite_self, zero_add, add_zero, map_add, mul_add]
  rw [show profileVelocity D 0 H₀ Gb j z q = _ from congrArg (fun U : SlowProfile a ↦ U z q) hadd,
    SlowProfile.add_apply, inward_radial_profileVelocity_apply, inwardScalarSlowVelocity, add_mul]
  congr 1
  by_cases hj : 2 ≤ j
  · rw [ite_eq_left hj, ite_eq_left hj, two_mul, two_mul, SlowProfile.add_apply, add_mul]
    rw [show D.slow (H₀ (j - 2)) z q =
        derivWithin (fun t : ℝ ↦ H (j - 2) (t, z.val.2)) (Ici a) z.val.1 * latticeDelta q
      from kappaDerivation_zeroMode_apply_derivWithin _ _ _ _]
  · rw [ite_eq_right hj, ite_eq_right hj, SlowProfile.zero_apply, zero_mul]

private noncomputable def constantSlice : ℂ →ₐ[ℚ] RapidSeries where
  toFun := RapidSeries.constant
  map_one' := RapidSeries.ext fun q ↦ by
    rw [RapidSeries.constant_apply, RapidSeries.one_apply, one_mul]
  map_zero' := RapidSeries.ext fun q ↦ by rw [RapidSeries.constant_apply, RapidSeries.zero_apply, zero_mul]
  map_mul' r s := (RapidSeries.constant_mul r s).symm
  map_add' r s := RapidSeries.ext fun q ↦ by
    simp only [RapidSeries.constant_apply, RapidSeries.add_apply, add_mul]
  commutes' r := RapidSeries.ext fun q ↦ by
    rw [RapidSeries.constant_apply, RapidSeries.algebraMap_apply]
    rfl

private theorem eval_logCoeff_of_scalar (z : profileDomain a) (R : ℕ → SlowProfile a)
    (r : ℕ → ℂ) (hr : ∀ j q, R j z q = r j * latticeDelta q) (i : ℕ) :
    logCoeff (kappa a) R i z 0 = logCoeff (z.val.1 : ℂ) r i := by
  have hR (j : ℕ) : SlowProfile.eval z (R j) = constantSlice (r j) := by
    apply RapidSeries.ext
    intro q
    exact hr j q
  rw [← SlowProfile.eval_apply, eval_inward_logCoeff]
  simp only [hR]
  change logCoeff (constantSlice (z.val.1 : ℂ)) (fun j ↦ constantSlice (r j)) i 0 = _
  rw [← map_logCoeff]
  change logCoeff (z.val.1 : ℂ) r i * latticeDelta 0 = _
  rw [latticeDelta, ite_eq_left rfl, mul_one]

private theorem slowProfile_sub_apply (U V : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) : (U - V) z q = U z q - V z q := by
  change SlowProfile.eval z (U - V) q = SlowProfile.eval z U q - SlowProfile.eval z V q
  rw [map_sub, RapidSeries.sub_apply]

/-- With all oscillatory potentials removed, the joint heat source is the
scalar slow source evaluated at the chart point. -/
theorem inward_joint_heat_source_slow_eq (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (i : ℕ) (z : profileDomain a) :
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    inwardJointHeatSource i (profileVelocity D 0 (fun k ↦ zeroMode (H k) (hH k)) Gb)
      (profileVelocity D 0 0 Gb) z = inwardSlowHeatSource a c ℓ H i z.val.1 z.val.2 := by
  dsimp only
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let R := profileVelocity D 0 (fun k ↦ zeroMode (H k) (hH k)) Gb
  let Rb := profileVelocity D 0 0 Gb
  change inwardJointHeatSource i R Rb z = _
  rw [inward_joint_heat_source_eq_derivWithin i R Rb (by simp [R, profileVelocity])
    (by simp [Rb, profileVelocity])]
  unfold inwardSlowHeatSource
  congr 1
  have hEq : EqOn
      (fun t : ℝ ↦ (logCoeff (kappa a) R i - logCoeff (kappa a) Rb i).representative (t, z.val.2) 0)
      (fun t : ℝ ↦
        logCoeff (t : ℂ) (truncateProfile i (fun j ↦ inwardScalarSlowVelocity a c ℓ H j t z.val.2)) i -
          logCoeff (t : ℂ) (truncateProfile i (fun j ↦ (radialProfileVelocity c ℓ t j : ℂ))) i)
      (Ici a) := by
    intro t ht
    have hb : (radialProfileVelocity c ℓ t 0 : ℂ) = 0 := by
      rw [radialProfileVelocity_eq_zero_of_lt_two c ℓ t (by omega), Complex.ofReal_zero]
    have hs : inwardScalarSlowVelocity a c ℓ H 0 t z.val.2 = 0 := by
      rw [inwardScalarSlowVelocity, hb, ite_eq_right (by omega), add_zero]
    let w : profileDomain a := ⟨(t, z.val.2), ht, mem_univ _⟩
    change (logCoeff (kappa a) R i - logCoeff (kappa a) Rb i).representative w 0 = _
    rw [representative_apply, slowProfile_sub_apply,
      eval_logCoeff_of_scalar w R _ (fun j q ↦ inward_slow_profileVelocity_apply P d Λ c ℓ H hH j w q),
      eval_logCoeff_of_scalar w Rb _ (fun j q ↦ inward_radial_profileVelocity_apply P d Λ c ℓ j w q)]
    exact congrArg₂ (· - ·) (logCoeff_eq_truncate (t : ℂ) _ hs i)
      (logCoeff_eq_truncate (t : ℂ) _ hb i)
  exact derivWithin_congr hEq (hEq z.property.1)

/-- The chart source is the global scalar slow term plus the contribution of
products involving oscillatory potentials. The second term subtracts the log
coefficient computed with the very same slow velocities and with no
oscillatory velocities. This difference is the term for chart tapering. All
velocity inputs are truncated to orders strictly below `i`. -/
theorem inward_joint_heat_source_eq_slow_add_oscillatory (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (i : ℕ) (z : profileDomain a) :
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let H₀ := fun k ↦ zeroMode (H k) (hH k)
    inwardJointHeatSource i (profileVelocity D F H₀ Gb) (profileVelocity D 0 0 Gb) z =
      inwardSlowHeatSource a c ℓ H i z.val.1 z.val.2 +
        inwardJointHeatSource i (profileVelocity D F H₀ Gb) (profileVelocity D 0 H₀ Gb) z := by
  dsimp only
  rw [← inward_joint_heat_source_slow_eq P d Λ c ℓ H hH i z, add_comm]
  simp only [inwardJointHeatSource, map_sub, slowProfile_sub_apply, ← add_div, sub_add_sub_cancel]

end NLW
