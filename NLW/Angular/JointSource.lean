module

public import NLW.Angular.InwardRadialExact

import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # The joint constant equation of the inward recursion

Slow derivatives preserve vanishing of a fixed wave coefficient on the closed
profile domain. The joint equation uses the flat chart heat operator and a
logarithmic source computed from lower-order velocities.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

variable {a : ℝ}

/-- Slow differentiation of a wave coefficient uses any ambient function agreeing
with that coefficient throughout the profile domain. -/
theorem SlowProfile.directionalDerivation_apply_of_coefficient_eq (u : SlowProfile a)
    (v : ProfilePoint) (q : WaveLattice) (f : ProfilePoint → ℂ)
    (hf : ∀ z : profileDomain a, f z = u z q) (z : profileDomain a) :
    directionalDerivation v u z q = fderivWithin ℝ f (profileDomain a) z v := by
  rw [directionalDerivation_apply]
  have heq : EqOn (fun w ↦ u.representative w q) f (profileDomain a) :=
    fun w hw ↦ (u.representative_apply ⟨w, hw⟩ q).trans (hf ⟨w, hw⟩).symm
  rw [fderivWithin_congr' heq z.property]

/-- Any wave coefficient vanishing on the entire slab also vanishes after each
slow directional derivative, including at the initial time. -/
theorem SlowProfile.directionalDerivation_apply_eq_zero (u : SlowProfile a)
    (v : ProfilePoint) (q : WaveLattice) (hu : ∀ z : profileDomain a, u z q = 0)
    (z : profileDomain a) :
    directionalDerivation v u z q = 0 := by
  rw [u.directionalDerivation_apply_of_coefficient_eq v q (fun _ ↦ 0)
    (fun w ↦ (hu w).symm) z, fderivWithin_const_apply]
  rfl

/-- The inward slow time derivative preserves zero joint coefficients at all
earlier orders. -/
theorem inward_slow_apply_joint_eq_zero (P d Λ : ℕ) (F : ℕ → SlowProfile a) {i : ℕ}
    (hF : ∀ j < i, ∀ z : profileDomain a, F j z 0 = 0)
    {j : ℕ} (hj : j < i) (z : profileDomain a) :
    (inwardProfileOperators a P d Λ).slow (F j) z 0 = 0 :=
  (F j).directionalDerivation_apply_eq_zero (1, 0, 0) 0 (hF j hj) z

/-- The inward flat slow Laplacian preserves zero joint coefficients at all
earlier orders, by coefficientwise differentiation twice in each spatial direction. -/
theorem inward_laplacian_apply_joint_eq_zero (P d Λ : ℕ) (F : ℕ → SlowProfile a) {i : ℕ}
    (hF : ∀ j < i, ∀ z : profileDomain a, F j z 0 = 0)
    {j : ℕ} (hj : j < i) (z : profileDomain a) :
    profileLaplacian (inwardProfileOperators a P d Λ) (F j) z 0 = 0 := by
  have hsecond (v : ProfilePoint) :
      directionalDerivation v (directionalDerivation v (F j)) z 0 = 0 :=
    (directionalDerivation v (F j)).directionalDerivation_apply_eq_zero v 0
      ((F j).directionalDerivation_apply_eq_zero v 0 (hF j hj)) z
  change (directionalDerivation (0, 1, 0) (directionalDerivation (0, 1, 0) (F j)) +
    directionalDerivation (0, 0, 1) (directionalDerivation (0, 0, 1) (F j))) z 0 = 0
  rw [SlowProfile.add_apply, hsecond, hsecond, add_zero]

/-- The joint heat source is half the slow time derivative of the radially
subtracted logarithmic coefficient, formed from velocities strictly below the order. -/
@[expose] noncomputable def inwardJointHeatSource (i : ℕ)
    (R Rb : ℕ → SlowProfile a) (z : profileDomain a) : ℂ :=
  kappaDerivation a (logCoeff (kappa a) (truncateProfile i R) i -
    logCoeff (kappa a) (truncateProfile i Rb) i) z 0 / 2

/-- Agreement of the earlier velocities determines the heat source at every slow point. -/
theorem inward_joint_heat_source_eq_of_agree_below {i : ℕ}
    {R Rb R' Rb' : ℕ → SlowProfile a}
    (hR : ∀ j < i, R j = R' j) (hRb : ∀ j < i, Rb j = Rb' j) (z : profileDomain a) :
    inwardJointHeatSource i R Rb z = inwardJointHeatSource i R' Rb' z := by
  have htr {U V : ℕ → SlowProfile a} (h : ∀ j < i, U j = V j) :
      truncateProfile i U = truncateProfile i V := by
    funext j
    by_cases hj : j < i
    · simp only [truncateProfile, ite_eq_left hj, h j hj]
    · simp only [truncateProfile, ite_eq_right hj]
  unfold inwardJointHeatSource
  rw [htr hR, htr hRb]

/-- The joint heat source is invariant under changes to the current slow
potential and to the fast potential contributing to the current velocity. -/
theorem inward_joint_heat_source_eq_of_earlier_potentials (P d Λ : ℕ)
    {i : ℕ} {F H F' H' : ℕ → SlowProfile a} (Gb : ℕ → SlowProfile a)
    (hF : ∀ j < i - 1, F j = F' j) (hH : ∀ j < i - 2, H j = H' j)
    (z : profileDomain a) :
    let D := inwardProfileOperators a P d Λ
    inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z =
      inwardJointHeatSource i (profileVelocity D F' H' Gb) (profileVelocity D 0 0 Gb) z := by
  intro D
  apply inward_joint_heat_source_eq_of_agree_below _ (fun _ _ ↦ rfl)
  intro j hj
  unfold profileVelocity
  congr 1
  · by_cases hj₁ : 1 ≤ j
    · rw [ite_eq_left hj₁, ite_eq_left hj₁, hF (j - 1) (by omega)]
    · rw [ite_eq_right hj₁, ite_eq_right hj₁]
  · by_cases hj₂ : 2 ≤ j
    · rw [ite_eq_left hj₂, ite_eq_left hj₂, profilePotential, profilePotential,
        hF (j - 2) (by omega), hH (j - 2) (by omega)]
    · rw [ite_eq_right hj₂, ite_eq_right hj₂]

private theorem SlowProfile.kappaDerivation_apply_eq_derivWithin (u : SlowProfile a)
    (q : WaveLattice) (f : ProfilePoint → ℂ) (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    (heq : ∀ z : profileDomain a, f z = u z q) (z : profileDomain a) :
    kappaDerivation a u z q =
      derivWithin (fun t : ℝ ↦ f (t, z.val.2)) (Ici a) z.val.1 := by
  rw [kappaDerivation, u.directionalDerivation_apply_of_coefficient_eq _ q f heq z]
  have hline : HasDerivAt (fun t : ℝ ↦ (t, z.val.2)) (1, 0, 0) z.val.1 :=
    (hasDerivAt_id' z.val.1).prodMk (hasDerivAt_const z.val.1 z.val.2)
  have hd := ((hf.differentiableOn (by simp)) z.val z.property).hasFDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ (t, z.val.2)) (Ici a) (profileDomain a) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  exact ((hd.comp_hasDerivWithinAt z.val.1 hline.hasDerivWithinAt hmaps).derivWithin
    (uniqueDiffOn_Ici a z.val.1 z.property.1)).symm

/-- For velocity perturbations with zero constant order, the truncated source
equals half the actual time derivative of the joint coefficient of Tᵢ - Tᵢᵇ. -/
theorem inward_joint_heat_source_eq_derivWithin (i : ℕ) (R Rb : ℕ → SlowProfile a)
    (hR : R 0 = 0) (hRb : Rb 0 = 0) (z : profileDomain a) :
    inwardJointHeatSource i R Rb z =
      derivWithin (fun t : ℝ ↦
        (logCoeff (kappa a) R i - logCoeff (kappa a) Rb i).representative (t, z.val.2) 0)
        (Ici a) z.val.1 / 2 := by
  unfold inwardJointHeatSource
  rw [← logCoeff_eq_truncate (kappa a) R hR i, ← logCoeff_eq_truncate (kappa a) Rb hRb i]
  let u := logCoeff (kappa a) R i - logCoeff (kappa a) Rb i
  rw [u.kappaDerivation_apply_eq_derivWithin 0 (fun w ↦ u.representative w 0)
    (u.locallyRapid_representative.contDiffOn 0) (fun w ↦ u.representative_apply w 0) z]

/-- The chart heat operator ∂κ - (∂y₁² + ∂y₂²)/4 on a scalar slow coefficient. -/
@[expose] noncomputable def inwardChartHeatOperator (h : ProfilePoint → ℂ)
    (z : profileDomain a) : ℂ :=
  derivWithin (fun t : ℝ ↦ h (t, z.val.2)) (Ici a) z.val.1 -
    (fderivWithin ℝ (fun w ↦ fderivWithin ℝ h (profileDomain a) w (0, 1, 0))
        (profileDomain a) z (0, 1, 0) +
      fderivWithin ℝ (fun w ↦ fderivWithin ℝ h (profileDomain a) w (0, 0, 1))
        (profileDomain a) z (0, 0, 1)) / 4

/-- The projected slow differential operator agrees with the scalar chart
heat operator on any smooth representative of the joint coefficient. -/
theorem inward_chart_heat_operator_eq (P d Λ : ℕ) (u : SlowProfile a)
    (h : ProfilePoint → ℂ) (hh : ContDiffOn ℝ ∞ h (profileDomain a))
    (heq : ∀ z : profileDomain a, h z = u z 0) (z : profileDomain a) :
    inwardChartHeatOperator h z =
      (inwardProfileOperators a P d Λ).slow u z 0 -
        profileLaplacian (inwardProfileOperators a P d Λ) u z 0 / 4 := by
  have hsecond (v : ProfilePoint) :
      directionalDerivation v (directionalDerivation v u) z 0 =
        fderivWithin ℝ (fun w ↦ fderivWithin ℝ h (profileDomain a) w v)
          (profileDomain a) z v :=
    (directionalDerivation v u).directionalDerivation_apply_of_coefficient_eq v 0 _
      (fun w ↦ (u.directionalDerivation_apply_of_coefficient_eq v 0 h heq w).symm) z
  unfold inwardChartHeatOperator
  rw [← u.kappaDerivation_apply_eq_derivWithin 0 h hh heq z]
  change _ = kappaDerivation a u z 0 -
    (directionalDerivation (0, 1, 0) (directionalDerivation (0, 1, 0) u) +
      directionalDerivation (0, 0, 1) (directionalDerivation (0, 0, 1) u)) z 0 / 4
  rw [SlowProfile.add_apply, hsecond, hsecond]

/-- A smooth chart potential inserted in the joint mode has its own scalar
chart heat operator on the joint coefficient. -/
theorem inward_chart_heat_operator_zeroMode (P d Λ : ℕ) (h : ProfilePoint → ℂ)
    (hh : ContDiffOn ℝ ∞ h (profileDomain a)) (z : profileDomain a) :
    inwardChartHeatOperator h z =
      (inwardProfileOperators a P d Λ).slow (zeroMode h hh) z 0 -
        profileLaplacian (inwardProfileOperators a P d Λ) (zeroMode h hh) z 0 / 4 :=
  inward_chart_heat_operator_eq P d Λ (zeroMode h hh) h hh
    (fun w ↦ by rw [zeroMode_apply, latticeDelta, ite_eq_left rfl, mul_one]) z

/-- At each order at least two, subtracting the radial equation yields the
joint chart heat equation for the slow potential with a source from earlier velocities. -/
theorem inward_residual_sub_radial_joint_zero_iff (P d Λ : ℕ) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0) (z : profileDomain a) :
    let D := inwardProfileOperators a P d Λ
    (profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F H Gb -
      profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i 0 0 Gb) z 0 = 0 ↔
      inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z =
        inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z := by
  intro D
  have hj : i - 2 < i - 1 := by omega
  have he := inward_profile_is_fourier_evaluation P d Λ z
  have hheat := he.residual_sub_radial_joint_zero_heat_iff (kappa a) (SlowProfile.ell a ℓ) F H Gb hi
    (inward_slow_apply_joint_eq_zero P d Λ F hF hj z)
    (inward_laplacian_apply_joint_eq_zero P d Λ F hF hj z)
  rw [inward_chart_heat_operator_eq P d Λ (H (i - 2)) _
    ((H (i - 2)).locallyRapid_representative.contDiffOn 0)
    (fun w ↦ (H (i - 2)).representative_apply w 0) z]
  unfold inwardJointHeatSource
  rw [← inward_profile_logCoeff_eq_truncate P d Λ F H Gb i,
    ← inward_profile_logCoeff_eq_truncate P d Λ 0 0 Gb i]
  exact hheat

/-- For the exact radial stationary series, the full inward joint equation is
equivalent to the chart heat equation with the radial contribution removed from its source. -/
theorem inward_residual_joint_zero_iff (P d Λ : ℕ) (ℓ : ℝ)
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0) (z : profileDomain a) :
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F H Gb z 0 = 0 ↔
      inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z =
        inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z := by
  simpa only [inward_radial_profileResidualCoeff_eq_zero P d Λ hc hrec ℓ i, sub_zero] using
    inward_residual_sub_radial_joint_zero_iff P d Λ ℓ F H (radialPotentialCoeff a c ℓ) hi hF z

end NLW
