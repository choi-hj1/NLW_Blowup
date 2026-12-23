module

public import NLW.Angular.HeatIntrinsic
public import NLW.Angular.RealSeries

import NLW.Angular.ProfileMultipliers
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Reality of the higher inward heat step

Conjugation of the joint coefficient follows from symmetry of the lower
Fourier coefficients and reality of the lower slow potentials. The heat
inverse preserves this reality on the spherical time slab.
-/

public section

open Function Set
open scoped BigOperators ComplexConjugate ContDiff

namespace NLW

open SlowProfile

variable {a : ℝ}

private def SymmetricProfile (u : SlowProfile a) : Prop :=
  ∀ z : profileDomain a, LatticeConjSymmetric (u z)

private theorem SymmetricProfile.add {u v : SlowProfile a}
    (hu : SymmetricProfile u) (hv : SymmetricProfile v) : SymmetricProfile (u + v) := by
  intro z q
  simp only [SlowProfile.add_apply, hu z q, hv z q, map_add]

private theorem SymmetricProfile.sub {u v : SlowProfile a}
    (hu : SymmetricProfile u) (hv : SymmetricProfile v) : SymmetricProfile (u - v) := by
  intro z q
  change SlowProfile.eval z (u - v) (-q) = conj (SlowProfile.eval z (u - v) q)
  simp only [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply, hu z q, hv z q]

private theorem SymmetricProfile.mul {u v : SlowProfile a}
    (hu : SymmetricProfile u) (hv : SymmetricProfile v) : SymmetricProfile (u * v) := by
  intro z q
  simp only [mul_apply, (hu z).conv (hv z) q]

private theorem symmetricProfile_zero : SymmetricProfile (0 : SlowProfile a) := by
  intro z q
  simp only [SlowProfile.zero_apply, map_zero]

private theorem symmetric_delta {r : ℂ} (hr : conj r = r) :
    LatticeConjSymmetric (fun q ↦ r * latticeDelta q) := by
  intro q
  by_cases h : q = 0
  · simp only [h, neg_zero, latticeDelta, ite_true, mul_one, hr]
  · simp only [latticeDelta, ite_eq_right h, ite_eq_right (neg_ne_zero.mpr h), mul_zero, map_zero]

private theorem symmetricProfile_rat (r : ℚ) :
    SymmetricProfile (algebraMap ℚ (SlowProfile a) r) := by
  intro z
  have he (q : WaveLattice) :
      (algebraMap ℚ (SlowProfile a) r) z q = ((r : ℝ) : ℂ) * latticeDelta q := by
    rw [← mul_one (algebraMap ℚ (SlowProfile a) r), ← Algebra.smul_def, rat_smul_apply,
      one_apply, Complex.ofReal_ratCast]
  intro q
  rw [he, he]
  exact symmetric_delta (Complex.conj_ofReal (r : ℝ)) q

private theorem SymmetricProfile.two_mul {u : SlowProfile a} (hu : SymmetricProfile u) :
    SymmetricProfile (2 * u) := by
  rw [_root_.two_mul]
  exact hu.add hu

private theorem symmetricProfile_sum {ι : Type*} (I : Finset ι) (f : ι → SlowProfile a)
    (hf : ∀ j ∈ I, SymmetricProfile (f j)) : SymmetricProfile (∑ j ∈ I, f j) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact symmetricProfile_zero
  | insert j I hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private theorem SymmetricProfile.slow {u : SlowProfile a} (hu : SymmetricProfile u)
    (v : ProfilePoint) : SymmetricProfile (directionalDerivation v u) := by
  intro z q
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  rw [u.directionalDerivation_apply_of_coefficient_eq v (-q)
    (L ∘ fun w ↦ u.representative w q) (fun w ↦ by
      rw [comp_apply, u.representative_apply w]
      exact (hu w q).symm), directionalDerivation_apply]
  rw [L.fderivWithin_comp_left
    ((u.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) z z.property)
    (uniqueDiffOn_profile_domain a z z.property)]
  rfl

private theorem SymmetricProfile.fastAxial {u : SlowProfile a} (hu : SymmetricProfile u)
    (d : ℕ) : SymmetricProfile (fastAxialDerivation d u) := by
  intro z q
  change fastDirectionalDerivation d 0 1 u z (-q) =
    conj (fastDirectionalDerivation d 0 1 u z q)
  rw [fastDirectionalDerivation_apply, fastDirectionalDerivation_apply]
  exact (hu z).mul_char_derivative_multiplier d 0 1 q

private theorem symmetricProfile_log (R : ℕ → SlowProfile a) (n : ℕ)
    (hR : ∀ j ≤ n, SymmetricProfile (R j)) : SymmetricProfile (logCoeff (kappa a) R n) := by
  have hκ : SymmetricProfile (kappa a) := fun z q ↦ by
    simp only [kappa_apply]
    exact symmetric_delta (Complex.conj_ofReal z.val.1) q
  have hp (l m : ℕ) (hm : m ≤ n) :
      SymmetricProfile (cauchyPowCoeff (fun j ↦ kappa a * R j) l m) := by
    induction l generalizing m with
    | zero =>
      rw [cauchyPowCoeff_zero]
      split
      · intro z q
        simpa only [one_apply, Complex.ofReal_one, one_mul] using
          symmetric_delta (Complex.conj_ofReal 1) q
      · exact symmetricProfile_zero
    | succ l ih =>
      rw [cauchyPowCoeff_succ]
      exact symmetricProfile_sum _ _ fun j hj ↦
        (hκ.mul (hR j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hm))).mul
          (ih (m - j) ((Nat.sub_le ..).trans hm))
  unfold logCoeff
  exact symmetricProfile_sum _ _ fun l _ ↦ (symmetricProfile_rat _).mul (hp l n le_rfl)

/-- Inserting a real scalar potential in the joint mode gives conjugate-symmetric slices. -/
theorem zero_mode_conj_symmetric {H : ProfilePoint → ℂ}
    (hH : ContDiffOn ℝ ∞ H (profileDomain a))
    (hreal : ∀ z : profileDomain a, conj (H z) = H z) (z : profileDomain a) :
    LatticeConjSymmetric (zeroMode H hH z) := by
  intro q
  rw [zeroMode_apply, zeroMode_apply]
  exact symmetric_delta (hreal z) q

private theorem symmetric_inward_velocity (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    {F H : ℕ → SlowProfile a} {i : ℕ}
    (hF : ∀ j < i - 1, SymmetricProfile (F j))
    (hH : ∀ j < i - 2, SymmetricProfile (H j)) {j : ℕ} (hj : j < i) :
    SymmetricProfile (profileVelocity (inwardProfileOperators a P d Λ) F H
      (radialPotentialCoeff a c ℓ) j) := by
  unfold profileVelocity
  apply SymmetricProfile.add
  · split
    · exact ((hF (j - 1) (by omega)).fastAxial d).two_mul
    · exact symmetricProfile_zero
  · split
    · have hb : SymmetricProfile (radialPotentialCoeff a c ℓ (j - 2)) := by
        intro z q
        simp only [radialPotentialCoeff_apply]
        exact symmetric_delta (Complex.conj_ofReal _) q
      have hp := (hb.add (hH (j - 2) (by omega))).add (hF (j - 2) (by omega))
      exact (hp.slow (1, 0, 0)).two_mul
    · exact symmetricProfile_zero

/-- The joint logarithmic heat source is real if the earlier velocity slices
in both logarithms are conjugate-symmetric. -/
theorem conj_inward_joint_heat_source {i : ℕ} {R Rb : ℕ → SlowProfile a}
    (hR : ∀ j < i, ∀ z : profileDomain a, LatticeConjSymmetric (R j z))
    (hRb : ∀ j < i, ∀ z : profileDomain a, LatticeConjSymmetric (Rb j z))
    (z : profileDomain a) :
    conj (inwardJointHeatSource i R Rb z) = inwardJointHeatSource i R Rb z := by
  have hlog (V : ℕ → SlowProfile a) (hV : ∀ j < i, SymmetricProfile (V j)) :
      SymmetricProfile (logCoeff (kappa a) (truncateProfile i V) i) := by
    apply symmetricProfile_log
    intro j _
    unfold truncateProfile
    split
    · exact hV j ‹j < i›
    · exact symmetricProfile_zero
  have hsym := ((hlog R hR).sub (hlog Rb hRb)).slow (1, 0, 0) z 0
  rw [neg_zero] at hsym
  unfold inwardJointHeatSource
  rw [map_div₀, map_ofNat, kappaDerivation, ← hsym]

private theorem conj_derivWithin_Ici {f : ℝ → ℂ} {t : ℝ}
    (ht : a ≤ t) (hf : ∀ u ≥ a, conj (f u) = f u) :
    conj (derivWithin f (Ici a) t) = derivWithin f (Ici a) t := by
  by_cases hd : DifferentiableWithinAt ℝ f (Ici a) t
  · let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    have h := L.hasFDerivAt.comp_hasDerivWithinAt t hd.hasDerivWithinAt
    exact ((h.congr (fun u hu ↦ (hf u hu).symm) (hf t ht).symm).derivWithin
      (uniqueDiffOn_Ici a t ht)).symm
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd, map_zero]

private theorem conj_scalar_logCoeff (t : ℝ) (R : ℕ → ℂ) (i : ℕ)
    (hR : ∀ j < i, conj (R j) = R j) :
    conj (logCoeff (t : ℂ) (truncateProfile i R) i) =
      logCoeff (t : ℂ) (truncateProfile i R) i := by
  let C : ℂ →ₐ[ℚ] ℂ := Complex.conjAe.toAlgHom.restrictScalars ℚ
  change C (logCoeff (t : ℂ) (truncateProfile i R) i) = _
  rw [map_logCoeff, show C (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t]
  congr 1
  funext j
  change conj (truncateProfile i R j) = truncateProfile i R j
  unfold truncateProfile
  split
  · exact hR j ‹j < i›
  · exact map_zero _

/-- The globally formed slow heat source is real from the earlier real scalar
potentials, with the real radial series subtracted inside the logarithm. -/
theorem conj_inward_slow_heat_source {Y : Type*}
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) (i : ℕ) (t : Ici a) (y : Y)
    (hH : ∀ j < i - 2, ∀ u ≥ a, conj (H j (u, y)) = H j (u, y)) :
    conj (inwardSlowHeatSource a c ℓ H i t y) = inwardSlowHeatSource a c ℓ H i t y := by
  unfold inwardSlowHeatSource
  rw [map_div₀, map_ofNat]
  congr 1
  apply conj_derivWithin_Ici t.property
  intro u hu
  rw [map_sub, conj_scalar_logCoeff, conj_scalar_logCoeff]
  · exact fun j _ ↦ Complex.conj_ofReal _
  · intro j hj
    unfold inwardScalarSlowVelocity
    rw [map_add, Complex.conj_ofReal]
    split
    · rw [map_mul, map_ofNat, conj_derivWithin_Ici hu (hH (j - 2) (by omega))]
    · rw [map_zero]

/-- The tapered chart correction is real when its lower oscillatory profiles
are conjugate-symmetric and its lower joint potentials are real. -/
theorem conj_inward_oscillatory_heat_source (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (F : ℕ → SlowProfile a) (K : ℕ → ProfilePoint → ℂ)
    (hK : ∀ j, ContDiffOn ℝ ∞ (K j) (profileDomain a)) (i : ℕ) (z : profileDomain a)
    (hF : ∀ j < i - 1, ∀ w : profileDomain a, LatticeConjSymmetric (F j w))
    (hreal : ∀ j < i - 2, ∀ w : profileDomain a, conj (K j w) = K j w) :
    conj (inwardOscillatoryHeatSource P d Λ c ℓ F K hK i z) =
      inwardOscillatoryHeatSource P d Λ c ℓ F K hK i z := by
  have hKreal (j : ℕ) (hj : j < i - 2) : SymmetricProfile (zeroMode (K j) (hK j)) :=
    zero_mode_conj_symmetric (hK j) (hreal j hj)
  unfold inwardOscillatoryHeatSource
  exact conj_inward_joint_heat_source
    (fun _ hj ↦ symmetric_inward_velocity P d Λ c ℓ hF hKreal hj)
    (fun _ hj ↦ symmetric_inward_velocity P d Λ c ℓ
      (fun _ _ ↦ symmetricProfile_zero) hKreal hj) z

/-- The actual global heat source is fixed by conjugation. The chart projections
have real coordinates and every taper acts by multiplication by a real scalar. -/
theorem conj_global_inward_heat_source {ι Y : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (project : ι → Y → ℝ × ℝ) (taper : ι → Y → ℝ)
    (i : ℕ) (t : Ici a) (y : Y)
    (hH : ∀ j < i - 2, ∀ u ≥ a, conj (H j (u, y)) = H j (u, y))
    (hF : ∀ k, ∀ j < i - 1, ∀ z : profileDomain a, LatticeConjSymmetric (F k j z))
    (hreal : ∀ k, ∀ j < i - 2, ∀ z : profileDomain a, conj (K k j z) = K k j z) :
    conj (globalInwardHeatSource P d Λ c ℓ H F K hK project taper i t y) =
      globalInwardHeatSource P d Λ c ℓ H F K hK project taper i t y := by
  simp only [globalInwardHeatSource, map_add, map_sum, map_mul, Complex.conj_ofReal,
    conj_inward_slow_heat_source c ℓ H i t y hH,
    conj_inward_oscillatory_heat_source P d Λ c ℓ _ _ _ i _ (hF _) (hreal _)]

/-- The chart cutoff preserves reality from the sphere alone. On the support
of the planar bump the normalized chart lift belongs to the unit sphere. -/
theorem conj_inward_chart_slow_potential (p : UnitSphere) {J B C : ℝ}
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (H : ℝ × Space → ℂ)
    (hH : ∀ u ≥ a, ∀ y : UnitSphere, conj (H (u, y)) = H (u, y))
    (z : profileDomain a) :
    conj (inwardChartSlowPotential p J hB hBC H z) =
      inwardChartSlowPotential p J hB hBC H z := by
  have hJ : 0 < J := hB.trans (hBC.trans hCJ)
  unfold inwardChartSlowPotential
  rw [map_mul, Complex.conj_ofReal]
  by_cases hz : ‖(!₂[z.val.2.1, z.val.2.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J
  · let y : UnitSphere := ⟨J⁻¹ • frameChart p J z.val.2, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJ), norm_frameChart p hz,
        inv_mul_cancel₀ hJ.ne'])⟩
    rw [show conj (H (z.val.1, J⁻¹ • frameChart p J z.val.2)) =
      H (z.val.1, J⁻¹ • frameChart p J z.val.2) from hH z.val.1 z.property.1 y]
  · have hb : inwardPlanarBump hB hBC !₂[z.val.2.1, z.val.2.2] = 0 :=
      (inwardPlanarBump hB hBC).zero_of_le_dist (by
        rw [dist_zero_right]
        exact hCJ.le.trans (le_of_not_ge hz))
    rw [hb, Complex.ofReal_zero, zero_mul, zero_mul]

/-- The actual ambient packet source has zero imaginary part on the sphere.
Only spherical reality of the previous global potentials is required. -/
theorem im_inward_packet_heat_source_ambient_eq_zero {ι : Type*} [Fintype ι]
    {a J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (i : ℕ)
    (hreal : ∀ j < i - 2, ∀ u ≥ a, ∀ y : UnitSphere, conj (H j (u, y)) = H j (u, y))
    (hF : ∀ k, ∀ j < i - 1, ∀ z : profileDomain a, LatticeConjSymmetric (F k j z))
    {t : ℝ} (ht : a ≤ t) (y : UnitSphere) :
    (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y).im = 0 := by
  rw [← show ((⟨t, ht⟩ : Ici a) : ℝ) = t from rfl,
    inwardPacketHeatSourceAmbient_restrict, ← Complex.conj_eq_iff_im]
  unfold inwardPacketHeatSource
  exact conj_global_inward_heat_source P d Λ c ℓ _ F _ _ _ _ i ⟨t, ht⟩ y
    (fun j hj u hu ↦ hreal j hj u hu y) hF
    (fun k j hj z ↦ conj_inward_chart_slow_potential (p k) hB hBC hCJ (H j) (hreal j hj) z)

/-- Vanishing imaginary trace gives the intrinsic source decay condition at
every scale, with constant zero for each angular word and decay order. -/
theorem hasScaledSphereSourceDecay_im_of_real_trace {J a s : ℝ} {f : ℝ → Space → ℂ}
    (hf : ∀ u ≥ a, ∀ y : UnitSphere, (f u y).im = 0) :
    HasScaledSphereSourceDecay J a s (fun u x ↦ (f u x).im) := by
  have hzero (w : List (Fin 3 × Fin 3)) :
      scaledSphereWord J w (fun _ ↦ 0) = fun _ ↦ 0 := by
    induction w with
    | nil => rfl
    | cons ij w ih =>
      funext y
      unfold scaledSphereWord sphereAngularDerivative
      rw [ih]
      split
      · rw [deriv_const, mul_zero]
      · rw [mul_zero]
  intro w j
  refine ⟨0, le_rfl, fun t ht y ↦ ?_⟩
  rw [funext (hf t ht), hzero, abs_zero, zero_mul]

/-- The spherical heat inverse of the zero source vanishes, mode by mode. -/
theorem angular_heat_inverse_zero_source (r b a t : ℝ) (y : UnitSphere) :
    angularHeatInverse r b a (fun _ _ ↦ 0) t y = 0 := by
  simp only [angularHeatInverse, heatSourceMode, zonalIntegral, mul_zero,
    MeasureTheory.integral_zero, heatModeInverse, intervalIntegral.integral_zero,
    sub_self, tsum_zero]

/-- A source real on the spherical time slab has an inverse with vanishing
imaginary part everywhere on that slab, including at its initial time. -/
theorem im_complex_angular_heat_inverse_eq_zero {J b a : ℝ} {f : ℝ → Space → ℂ}
    (hf : ∀ u ≥ a, ∀ y : UnitSphere, (f u y).im = 0) {t : ℝ} (ht : a ≤ t)
    (y : UnitSphere) : (complexAngularHeatInverse J b a f t y).im = 0 := by
  rw [complexAngularHeatInverse, Complex.equivRealProdCLM_symm_apply_im,
    angularHeatInverse_congr_on_timeSlab (f := fun u x ↦ (f u x).im)
      (g := fun _ _ ↦ 0) hf ht y, angular_heat_inverse_zero_source]

/-- The output of the actual packet heat step is real on the spherical slab
and can serve as the next real joint coefficient in the iteration. -/
theorem conj_inward_packet_heat_inverse {ι : Type*} [Fintype ι]
    {a J b r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (i : ℕ)
    (hreal : ∀ j < i - 2, ∀ u ≥ a, ∀ y : UnitSphere, conj (H j (u, y)) = H j (u, y))
    (hF : ∀ k, ∀ j < i - 1, ∀ z : profileDomain a, LatticeConjSymmetric (F k j z))
    {t : ℝ} (ht : a ≤ t) (y : UnitSphere) :
    let U := complexAngularHeatInverse J b a
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i)
    conj (U t y) = U t y :=
  Complex.conj_eq_iff_im.mpr (im_complex_angular_heat_inverse_eq_zero
    (fun _ hu w ↦ im_inward_packet_heat_source_ambient_eq_zero P d Λ c ℓ H hH F p
      hr hrR hB hBC hCJ i hreal hF hu w) ht y)

/-- A smooth extension of a real heat inverse can itself be chosen real
throughout the ambient space by taking its real part. -/
theorem exists_real_extension_complex_angular_heat_inverse {J b a : ℝ} {f : ℝ → Space → ℂ}
    (hf : ∀ u ≥ a, ∀ y : UnitSphere, (f u y).im = 0)
    {G : ℝ × Space → ℂ} (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (htrace : ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = complexAngularHeatInverse J b a f t y) :
    ∃ Gℝ : ℝ × Space → ℝ, ContDiffOn ℝ ∞ Gℝ (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ t ≥ a, ∀ y : UnitSphere, (Gℝ (t, y) : ℂ) = complexAngularHeatInverse J b a f t y := by
  refine ⟨fun w ↦ (G w).re, Complex.reCLM.contDiff.comp_contDiffOn hG, ?_⟩
  intro t ht y
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using congrArg Complex.re (htrace t ht y)
  · rw [Complex.ofReal_im, im_complex_angular_heat_inverse_eq_zero hf ht y]

/-- The actual packet heat step provides a real smooth ambient potential for
the next iteration. The decay input concerns only the real component of the
forcing. -/
theorem exists_real_inward_packet_heat_potential {ι : Type*} [Fintype ι]
    {a J b s r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (i : ℕ)
    (hreal : ∀ j < i - 2, ∀ u ≥ a, ∀ y : UnitSphere, conj (H j (u, y)) = H j (u, y))
    (hF : ∀ k, ∀ j < i - 1, ∀ z : profileDomain a, LatticeConjSymmetric (F k j z))
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hs : 0 < s) (hsb : s ≤ b)
    (hre : HasScaledSphereSourceDecay J a s (fun t x ↦
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t x).re)) :
    let U := complexAngularHeatInverse J b a
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i)
    ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ t ≥ a, ∀ y : UnitSphere, (G (t, y) : ℂ) = U t y := by
  let A := inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i
  obtain ⟨f, hf, hrestrict⟩ :=
    exists_contDiff_inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i
  have htrace (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : (A t y).re = (f t y).re :=
    congrArg Complex.re ((inwardPacketHeatSourceAmbient_restrict P d Λ c ℓ H hH F p
      hr hrR hB hBC hCJ i ⟨t, ht⟩ y).trans (hrestrict ⟨t, ht⟩ y).symm)
  obtain ⟨G, hG, hEq⟩ := exists_contDiffOn_angularHeatInverse_joint_extension
    (f := fun t x ↦ (f t x).re) (Complex.reCLM.contDiff.comp hf) hJ ha hb hs hsb (hre.congr htrace)
  refine ⟨G, hG, fun t ht y ↦ Complex.ext ?_ ?_⟩
  · rw [Complex.ofReal_re, hEq t ht y, complexAngularHeatInverse,
      Complex.equivRealProdCLM_symm_apply_re]
    exact angularHeatInverse_congr_on_timeSlab (fun u hu w ↦ (htrace u hu w).symm) ht y
  · rw [Complex.ofReal_im, im_complex_angular_heat_inverse_eq_zero
      (fun _ hu w ↦ im_inward_packet_heat_source_ambient_eq_zero P d Λ c ℓ H hH F p
        hr hrR hB hBC hCJ i hreal hF hu w) ht y]

end NLW
