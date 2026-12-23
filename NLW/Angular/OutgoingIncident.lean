module

public import NLW.Angular.OutgoingRoot
public import NLW.Angular.OutgoingFlow
public import NLW.Angular.IncidentFamily

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Outgoing incident waves

The characteristic solution of the outgoing Burgers equation uses the original
coefficients throughout an open neighborhood of the outgoing half-line.
-/

public section

open scoped ContDiff Topology

namespace NLW

private noncomputable def extendedDiscriminant (n K t : ℝ) : ℝ :=
  let d := outgoingDiscriminant n K t
  let χ := Real.smoothTransition (2 - 4 * d)
  χ + (1 - χ) * d

private theorem contDiff_discriminant (n K : ℝ) :
    ContDiff ℝ ∞ (outgoingDiscriminant n K) := by
  unfold outgoingDiscriminant
  exact contDiff_const.sub
    (((contDiff_id.sub contDiff_const).mul contDiff_const).div_const _)

private theorem extendedDiscriminant_pos (n K t : ℝ) :
    0 < extendedDiscriminant n K t := by
  unfold extendedDiscriminant
  dsimp only
  set d := outgoingDiscriminant n K t
  by_cases hd : d ≤ 1 / 4
  · rw [Real.smoothTransition.one_of_one_le (by linarith only [hd])]
    simp
  · set χ := Real.smoothTransition (2 - 4 * d)
    have h₀ : 0 ≤ χ := Real.smoothTransition.nonneg _
    have h₁ : χ ≤ 1 := Real.smoothTransition.le_one _
    rcases h₀.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, zero_add]
      linarith only [hd]
    · exact add_pos_of_pos_of_nonneg h
        (mul_nonneg (sub_nonneg.mpr h₁) (by linarith only [hd]))

private theorem extendedDiscriminant_eq {n K t : ℝ}
    (ht : 1 / 2 < outgoingDiscriminant n K t) :
    extendedDiscriminant n K t = outgoingDiscriminant n K t := by
  unfold extendedDiscriminant
  dsimp only
  rw [Real.smoothTransition.zero_of_nonpos (by linarith only [ht])]
  simp

private noncomputable def extendedSqrt (n K t : ℝ) : ℝ :=
  Real.sqrt (extendedDiscriminant n K t)

private theorem extendedSqrt_pos (n K t : ℝ) : 0 < extendedSqrt n K t :=
  Real.sqrt_pos.2 (extendedDiscriminant_pos n K t)

private theorem contDiff_extendedSqrt (n K : ℝ) : ContDiff ℝ ∞ (extendedSqrt n K) := by
  have hd := contDiff_discriminant n K
  have hχ : ContDiff ℝ ∞ (fun t => Real.smoothTransition (2 - 4 * outgoingDiscriminant n K t)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hd))
  exact (hχ.add ((contDiff_const.sub hχ).mul hd)).sqrt
    (fun t => (extendedDiscriminant_pos n K t).ne')

private noncomputable def extendedRoot (n K t : ℝ) : ℝ :=
  K / (2 * n * (1 + extendedSqrt n K t))

private theorem contDiff_extendedRoot {n K : ℝ} (hn : n ≠ 0) :
    ContDiff ℝ ∞ (extendedRoot n K) :=
  contDiff_const.div (contDiff_const.mul (contDiff_const.add (contDiff_extendedSqrt n K)))
    (fun t => mul_ne_zero (mul_ne_zero (by norm_num) hn)
      (add_pos zero_lt_one (extendedSqrt_pos n K t)).ne')

private theorem extendedRoot_eq {n K t : ℝ} (ht : 1 / 2 < outgoingDiscriminant n K t) :
    extendedRoot n K t = outgoingRoot n K t := by
  rw [extendedRoot, extendedSqrt, extendedDiscriminant_eq ht, outgoingRoot]

private theorem eventuallyEq_extendedRoot {n K t : ℝ}
    (ht : 1 / 2 < outgoingDiscriminant n K t) :
    extendedRoot n K =ᶠ[𝓝 t] outgoingRoot n K := by
  filter_upwards [((contDiff_discriminant n K).continuous.continuousAt.eventually
    (lt_mem_nhds ht))] with x hx
  exact extendedRoot_eq hx

/-- The linearization of the outgoing quadratic in its radial frequency. -/
@[expose] noncomputable def outgoingGap (n K t : ℝ) : ℝ :=
  n - 2 * (t - 1) * outgoingRoot n K t

/-- The spatial velocity in the outgoing Burgers equation. -/
@[expose] noncomputable def outgoingIncidentVelocity (n : ℝ) (k : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (1 / (2 * outgoingGap n (planarNormSq k) t)) • k

/-- The linear amplitude coefficient in the outgoing Burgers equation. -/
@[expose] noncomputable def outgoingIncidentLinear (n K t : ℝ) : ℝ :=
  (n - (t - 1) * outgoingRoot n K t) * outgoingRoot n K t / outgoingGap n K t ^ 2

/-- The nonlinear angular transport coefficient in the outgoing Burgers equation. -/
@[expose] noncomputable def outgoingIncidentNonlinear (n K t : ℝ) : ℝ :=
  outgoingRoot n K t ^ 2 / outgoingGap n K t

private noncomputable def extendedVelocity (n : ℝ) (k : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (1 / (2 * n * extendedSqrt n (planarNormSq k) t)) • k

private noncomputable def extendedLinear (n K t : ℝ) : ℝ :=
  (K / (4 * n ^ 2)) / extendedSqrt n K t ^ 2

private theorem contDiff_extendedVelocity {n : ℝ} (hn : n ≠ 0) (k : ℝ × ℝ) :
    ContDiff ℝ ∞ (extendedVelocity n k) :=
  (contDiff_const.div (contDiff_const.mul (contDiff_extendedSqrt n _))
    (fun t => mul_ne_zero (mul_ne_zero (by norm_num) hn) (extendedSqrt_pos n _ t).ne')).smul
    contDiff_const

private theorem contDiff_extendedLinear (n K : ℝ) : ContDiff ℝ ∞ (extendedLinear n K) :=
  contDiff_const.div ((contDiff_extendedSqrt n K).pow 2)
    (fun t => pow_ne_zero _ (extendedSqrt_pos n K t).ne')

private theorem contDiff_deriv_extendedRoot {n K : ℝ} (hn : n ≠ 0) :
    ContDiff ℝ ∞ (deriv (extendedRoot n K)) :=
  contDiff_infty_iff_deriv.mp (contDiff_extendedRoot hn) |>.2

private theorem extendedVelocity_eq {n t : ℝ} {k : ℝ × ℝ} (hn : n ≠ 0)
    (ht : 1 / 2 < outgoingDiscriminant n (planarNormSq k) t) :
    extendedVelocity n k t = outgoingIncidentVelocity n k t := by
  rw [extendedVelocity, outgoingIncidentVelocity, outgoingGap, extendedSqrt,
    extendedDiscriminant_eq ht, outgoing_root_gap hn (by linarith only [ht]), mul_assoc]

private theorem extendedLinear_eq {n K t : ℝ} (hn : n ≠ 0)
    (ht : 1 / 2 < outgoingDiscriminant n K t) :
    extendedLinear n K t = outgoingIncidentLinear n K t := by
  rw [extendedLinear, extendedSqrt, extendedDiscriminant_eq ht, outgoingIncidentLinear,
    outgoingGap, outgoing_root_amplitude_coefficient hn (by linarith only [ht])]

private theorem deriv_extendedRoot_eq {n K t : ℝ} (hn : n ≠ 0)
    (ht : 1 / 2 < outgoingDiscriminant n K t) :
    deriv (extendedRoot n K) t = outgoingIncidentNonlinear n K t := by
  rw [(eventuallyEq_extendedRoot ht).deriv_eq, deriv_outgoing_root hn (by linarith only [ht])]
  rfl

/-- The cosine wave obtained by spatial translation, scalar damping, and inversion
of the outgoing angular characteristic. -/
noncomputable def outgoingIncidentWave (n : ℝ) (k : ℝ × ℝ) (A : ℝ × ℝ → ℝ) :
    ℝ × (ℝ × ℝ) × ℝ → ℝ :=
  outgoingFlow (extendedVelocity n k) (extendedLinear n (planarNormSq k))
    (deriv (extendedRoot n (planarNormSq k))) A

/-- The open branch and subcritical characteristic conditions for the constructed wave. -/
noncomputable def outgoingIncidentRegion (n : ℝ) (k : ℝ × ℝ) (A : ℝ × ℝ → ℝ) :
    Set (ℝ × (ℝ × ℝ) × ℝ) :=
  {p | 1 / 2 < outgoingDiscriminant n (planarNormSq k) p.1} ∩
    outgoingFlowSubcritical (extendedVelocity n k) (extendedLinear n (planarNormSq k))
      (deriv (extendedRoot n (planarNormSq k))) A

/-- The region of the outgoing incident construction is open for smooth initial amplitude. -/
theorem isOpen_outgoingIncidentRegion {n : ℝ} {k : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    (hn : n ≠ 0) (hA : ContDiff ℝ ∞ A) : IsOpen (outgoingIncidentRegion n k A) :=
  (isOpen_lt continuous_const ((contDiff_discriminant n _).continuous.comp continuous_fst)).inter
    (isOpen_outgoingFlowSubcritical (contDiff_extendedVelocity hn k) (contDiff_extendedLinear n _)
      (contDiff_deriv_extendedRoot hn) hA)

/-- The constructed incident wave is jointly smooth on its open region. -/
theorem contDiffAt_outgoingIncidentWave {n : ℝ} {k : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    (hn : n ≠ 0) (hA : ContDiff ℝ ∞ A) {p : ℝ × (ℝ × ℝ) × ℝ}
    (hp : p ∈ outgoingIncidentRegion n k A) :
    ContDiffAt ℝ ∞ (outgoingIncidentWave n k A) p :=
  contDiffAt_outgoingFlow (contDiff_extendedVelocity hn k) (contDiff_extendedLinear n _)
    (contDiff_deriv_extendedRoot hn) hA hp.2

/-- The constructed incident wave satisfies the outgoing Burgers PDE with the
original coefficients, including the original spatial transport vector. -/
theorem outgoingIncidentWave_pde {n : ℝ} {k : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    (hn : n ≠ 0) (hA : ContDiff ℝ ∞ A) {t θ : ℝ} {y : ℝ × ℝ}
    (hp : (t, y, θ) ∈ outgoingIncidentRegion n k A) :
    let q := outgoingIncidentWave n k A
    deriv (fun s => q (s, y, θ)) t +
      fderiv ℝ q (t, y, θ) (0, outgoingIncidentVelocity n k t, 0) -
      outgoingIncidentLinear n (planarNormSq k) t * q (t, y, θ) +
      outgoingIncidentNonlinear n (planarNormSq k) t * q (t, y, θ) *
        deriv (fun z => q (t, y, z)) θ = 0 := by
  have h := outgoingFlow_pde (contDiff_extendedVelocity hn k) (contDiff_extendedLinear n _)
    (contDiff_deriv_extendedRoot hn) hA hp.2
  have ht : 1 / 2 < outgoingDiscriminant n (planarNormSq k) t := hp.1
  simpa only [outgoingIncidentWave, extendedVelocity_eq hn ht, extendedLinear_eq hn ht,
    deriv_extendedRoot_eq hn ht] using h

/-- At the transition the wave equals the prescribed cosine data. -/
@[simp] theorem outgoingIncidentWave_one (n : ℝ) (k : ℝ × ℝ) (A : ℝ × ℝ → ℝ)
    (y : ℝ × ℝ) (θ : ℝ) : outgoingIncidentWave n k A (1, y, θ) = A y * Real.cos θ :=
  outgoingFlow_one _ _ _ _ _ _

/-- Each angular profile is periodic and has zero mean before crossing. -/
theorem outgoingIncidentWave_periodic_mean {n : ℝ} {k : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    {t θ : ℝ} {y : ℝ × ℝ} (hp : (t, y, θ) ∈ outgoingIncidentRegion n k A) :
    Function.Periodic (fun z => outgoingIncidentWave n k A (t, y, z)) (2 * Real.pi) ∧
      (∫ z in (0 : ℝ)..2 * Real.pi, outgoingIncidentWave n k A (t, y, z)) = 0 :=
  ⟨periodic_outgoingFlow hp.2, integral_outgoingFlow_eq_zero hp.2⟩


private theorem half_lt_outgoingDiscriminant {n K t : ℝ} (hK : 0 ≤ K) (ht : t ≤ 1) :
    1 / 2 < outgoingDiscriminant n K t :=
  (by norm_num : (1 / 2 : ℝ) < 1).trans_le (one_le_outgoing_discriminant hK ht)

private theorem extendedLinear_nonneg (n : ℝ) {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    0 ≤ extendedLinear n K t := by
  unfold extendedLinear
  positivity

private theorem deriv_extendedRoot_nonneg {n K t : ℝ} (hn : 0 < n) (hK : 0 ≤ K) (ht : t ≤ 1) :
    0 ≤ deriv (extendedRoot n K) t := by
  have hD : 0 < outgoingDiscriminant n K t :=
    zero_lt_one.trans_le (one_le_outgoing_discriminant hK ht)
  rw [deriv_extendedRoot_eq hn.ne' (half_lt_outgoingDiscriminant hK ht),
    outgoingIncidentNonlinear, outgoingGap, outgoing_root_gap hn.ne' hD.le]
  exact div_nonneg (sq_nonneg _) (mul_nonneg hn.le (Real.sqrt_nonneg _))

private theorem abs_incident_shift_le {n K t : ℝ} (hn : 0 < n) (hK : 0 ≤ K) (ht : t ≤ 1) :
    |outgoingDisplacement (extendedLinear n K) (deriv (extendedRoot n K)) t| ≤
      outgoingRoot n K 1 - outgoingRoot n K t := by
  let a := extendedLinear n K
  let μ := extendedRoot n K
  have hd : Continuous (outgoingDamping a) :=
    (contDiff_outgoingDamping (contDiff_extendedLinear n K)).continuous
  have hc : Continuous (deriv μ) := (contDiff_deriv_extendedRoot hn.ne').continuous
  have hnonneg : 0 ≤ ∫ s in t..1, deriv μ s * outgoingDamping a s :=
    intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (deriv_extendedRoot_nonneg hn hK hs.2) (outgoingDamping_pos a s).le
  rw [outgoingDisplacement, intervalIntegral.integral_symm t 1, abs_neg, abs_of_nonneg hnonneg]
  calc
    _ ≤ ∫ s in t..1, deriv μ s := by
      apply intervalIntegral.integral_mono_on ht ((hc.mul hd).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
      intro s hs
      exact mul_le_of_le_one_right (deriv_extendedRoot_nonneg hn hK hs.2)
        (outgoingDamping_le_one hs.2 (fun x _ => extendedLinear_nonneg n hK x))
    _ = μ 1 - μ t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => ((contDiff_extendedRoot hn.ne' : ContDiff ℝ ∞ μ).differentiable
          (by simp) s).hasDerivAt) (hc.intervalIntegrable _ _)
    _ = _ := by
      change extendedRoot n K 1 - extendedRoot n K t = _

      rw [extendedRoot_eq (half_lt_outgoingDiscriminant (n := n) hK le_rfl),
        extendedRoot_eq (half_lt_outgoingDiscriminant (n := n) hK ht)]

/-- The angular displacement per unit initial amplitude for the constructed wave. -/
noncomputable def outgoingIncidentShift (n K t : ℝ) : ℝ :=
  outgoingDisplacement (extendedLinear n K) (deriv (extendedRoot n K)) t

/-- The angular shift is bounded by the decrease in radial frequency. -/
theorem abs_outgoingIncidentShift_le {n K t : ℝ} (hn : 0 < n) (hK : 0 ≤ K) (ht : t ≤ 1) :
    |outgoingIncidentShift n K t| ≤ outgoingRoot n K 1 - outgoingRoot n K t :=
  abs_incident_shift_le hn hK ht

/-- The initial-angle displacement is uniformly bounded by one half under the
smallness condition on the initial amplitude. -/
theorem abs_outgoingIncidentShift_mul_le_half {n K M t : ℝ} {E : Type*}
    {A : E → ℝ} (hn : 0 < n) (hK : 0 < K) (ht : t ≤ 1) (hA : ∀ y, |A y| ≤ M)
    (hsmall : outgoingRoot n K 1 * M ≤ 1 / 2) (y : E) :
    |outgoingIncidentShift n K t * A y| ≤ 1 / 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hA y)
  have hμ : 0 < outgoingRoot n K t := (outgoing_root_pos_iff hK).mpr hn
  have hshift := abs_outgoingIncidentShift_le hn hK.le ht
  rw [abs_mul]
  exact (mul_le_mul hshift (hA y) (abs_nonneg _) ((abs_nonneg _).trans hshift)).trans
    ((mul_le_mul_of_nonneg_right (sub_le_self _ hμ.le) hM).trans hsmall)

/-- The half-line stays in the open region under the threshold μ(1) M ≤ 1/2. -/
theorem mem_outgoingIncidentRegion_of_le_one {n M t θ : ℝ} {k y : ℝ × ℝ}
    {A : ℝ × ℝ → ℝ} (hn : 0 < n) (hK : 0 < planarNormSq k) (ht : t ≤ 1)
    (hA : ∀ y, |A y| ≤ M) (hsmall : outgoingRoot n (planarNormSq k) 1 * M ≤ 1 / 2) :
    (t, y, θ) ∈ outgoingIncidentRegion n k A :=
  ⟨half_lt_outgoingDiscriminant hK.le ht,
    (abs_outgoingIncidentShift_mul_le_half hn hK ht hA hsmall _).trans_lt (by norm_num)⟩

/-- Uniform outgoing amplitude and angular derivative bounds on the backward
half-line. The two separate bounds are M and 2 M, respectively. -/
theorem outgoingIncidentWave_backward_bounds {n M t θ : ℝ} {k y : ℝ × ℝ}
    {A : ℝ × ℝ → ℝ} (hn : 0 < n) (hK : 0 < planarNormSq k) (ht : t ≤ 1)
    (hA : ∀ y, |A y| ≤ M) (hsmall : outgoingRoot n (planarNormSq k) 1 * M ≤ 1 / 2) :
    |outgoingIncidentWave n k A (t, y, θ)| ≤ M ∧
    |deriv (fun z => outgoingIncidentWave n k A (t, y, z)) θ| ≤ 2 * M := by
  let v := extendedVelocity n k
  let a := extendedLinear n (planarNormSq k)
  let c := deriv (extendedRoot n (planarNormSq k))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hA 0)
  have hsub : |outgoingDisplacement a c t * A (y - outgoingTranslation v t)| ≤ 1 / 2 :=
    abs_outgoingIncidentShift_mul_le_half hn hK ht hA hsmall _
  have hp : (t, y, θ) ∈ outgoingFlowSubcritical v a c A := hsub.trans_lt (by norm_num)
  have hnum : outgoingDamping a t * |A (y - outgoingTranslation v t)| ≤ M :=
    (mul_le_of_le_one_left (abs_nonneg _) (outgoingDamping_le_one ht
      (fun x _ => extendedLinear_nonneg n hK.le x))).trans (hA _)
  refine ⟨(abs_outgoingFlow_le (v := v) (a := a) (c := c)).trans hnum,
    (abs_deriv_outgoingFlow_angle_le hp).trans ?_⟩
  apply (div_le_iff₀ (by linarith only [hsub])).2
  have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 -
    |outgoingDisplacement a c t * A (y - outgoingTranslation v t)| by linarith only [hsub])
    (mul_nonneg (by norm_num) hM : 0 ≤ 2 * M)
  linarith only [h, hnum]


/-- The outgoing wave for a paper angular direction and its prescribed incident amplitude. -/
noncomputable def outgoingAngularWave (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (i : AngularIndex N) : ℝ × (ℝ × ℝ) × ℝ → ℝ :=
  outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
    (incidentAmplitude N Λ lam)

private theorem abs_incidentAmplitude_le {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (hlam : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) (y : ℝ × ℝ) :
    |incidentAmplitude N Λ lam y| ≤ 245760 / (Λ ^ 2 * (N : ℝ)) := by
  have hden := mul_pos (pow_pos hΛ 2) (Nat.cast_pos.mpr hN)
  rw [incidentAmplitude, abs_div, abs_of_pos hden, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760), abs_of_nonneg (hlam y).1]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (hlam y).2) hden.le

private theorem outgoing_root_angular_one (N : ℕ) (Λ : ℝ) (i : AngularIndex N) :
    outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) 1 =
      angularRadial N Λ i :=
  outgoing_root_one _ _

private theorem angular_outgoing_params {N : ℕ} {Λ : ℝ} (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (i : AngularIndex N) :
    0 < angularTemporal N i ∧ 0 < planarNormSq (angularWaveVector N Λ i) := by
  have hn := zero_lt_one.trans_le (angular_temporal_bounds hN i).1
  have hs := (div_pos (pow_pos hΛ 2) (by norm_num : (0 : ℝ) < 32)).trans_le
    (angular_radial_bounds hN Λ i).1
  have hk : 0 < planarNormSq (angularWaveVector N Λ i) / (4 * angularTemporal N i) := hs
  exact ⟨hn, (div_pos_iff_of_pos_right (by positivity)).mp hk⟩

/-- The angular family has the explicit subcriticality parameter 1228800 / N. -/
theorem angular_outgoing_smallness {N : ℕ} {Λ : ℝ} (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (i : AngularIndex N) :
    outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) 1 *
      (245760 / (Λ ^ 2 * (N : ℝ))) ≤ 1228800 / (N : ℝ) := by
  have hΛsq : 0 < Λ ^ 2 := pow_pos hΛ 2
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    _ ≤ (5 * Λ ^ 2) * (245760 / (Λ ^ 2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_right ((outgoing_root_angular_one N Λ i).trans_le
        (angular_radial_bounds hN Λ i).2) (by positivity)
    _ = _ := by field_simp [hΛsq.ne', hN'.ne']; ring

/-- The entire outgoing angular family belongs to the open existence region
on the backward half-line and satisfies the stated outgoing-size estimates. -/
theorem outgoingAngularWave_backward {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1)
    (i : AngularIndex N) {t : ℝ} (ht : t ≤ 1) (y : ℝ × ℝ) (θ : ℝ) :
    (t, y, θ) ∈ outgoingIncidentRegion (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) ∧
    |outgoingAngularWave N Λ lam i (t, y, θ)| +
      |deriv (fun z => outgoingAngularWave N Λ lam i (t, y, z)) θ| ≤
        737280 / (Λ ^ 2 * (N : ℝ)) ∧
    0 < outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) t ∧
    outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) t ≤ 5 * Λ ^ 2 := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  obtain ⟨hn, hk⟩ := angular_outgoing_params hN₁ hΛ i
  have hN' : (2457600 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN₁
  have hhalf : 1228800 / (N : ℝ) ≤ 1 / 2 :=
    (div_le_iff₀ hNpos).2 (by linarith only [hN'])
  have hsmall := (angular_outgoing_smallness hN₁ hΛ i).trans hhalf
  have ha := abs_incidentAmplitude_le hN₁ hΛ hlam
  obtain ⟨hq, hd⟩ := outgoingIncidentWave_backward_bounds
    (y := y) (θ := θ) hn hk ht ha hsmall
  refine ⟨mem_outgoingIncidentRegion_of_le_one hn hk ht ha hsmall, ?_,
    (outgoing_root_pos_iff hk).mpr hn, ?_⟩
  · exact (add_le_add hq hd).trans (by ring_nf; rfl)
  · have habs := abs_outgoing_root_le (n := angularTemporal N i) hk.le ht
    rw [abs_of_pos ((outgoing_root_pos_iff hk).mpr hn),
      abs_of_pos ((outgoing_root_pos_iff hk).mpr hn), outgoing_root_angular_one] at habs
    exact habs.trans (angular_radial_bounds hN₁ Λ i).2


/-- The spatial translation used by the constructed outgoing wave. -/
noncomputable def outgoingIncidentTranslation (n : ℝ) (k : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  outgoingTranslation (extendedVelocity n k) t

/-- The spatial translation integrates the velocity in (4.5) on the backward half-line. -/
theorem outgoingIncidentTranslation_eq_integral {n t : ℝ} {k : ℝ × ℝ}
    (hn : n ≠ 0) (ht : t ≤ 1) :
    outgoingIncidentTranslation n k t = ∫ s in 1..t, outgoingIncidentVelocity n k s := by
  have hk : 0 ≤ planarNormSq k := by unfold planarNormSq; positivity
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_ge ht] at hs
  exact extendedVelocity_eq hn (half_lt_outgoingDiscriminant hk hs.2)

private theorem outgoingIncidentTranslation_formula {n t : ℝ} {k : ℝ × ℝ}
    (hn : n ≠ 0) (hk : 0 < planarNormSq k) (ht : t ≤ 1) :
    outgoingIncidentTranslation n k t =
      (n / planarNormSq k * (1 - Real.sqrt (outgoingDiscriminant n (planarNormSq k) t))) • k := by
  let K := planarNormSq k
  have hK : K ≠ 0 := hk.ne'

  let F := fun s => (n / K * (1 - Real.sqrt (outgoingDiscriminant n K s))) • k
  have hv : ∀ s ∈ Set.uIcc 1 t, HasDerivAt F (extendedVelocity n k s) s := by
    intro s hs
    rw [Set.uIcc_of_ge ht] at hs
    have hlt : 1 / 2 < outgoingDiscriminant n K s := half_lt_outgoingDiscriminant hk.le hs.2
    have hz : 0 < Real.sqrt (outgoingDiscriminant n K s) :=
      Real.sqrt_pos.2 (by linarith only [hlt])
    have hψ : HasDerivAt (outgoingDiscriminant n K) (-(1 * K / n ^ 2)) s :=
      (((hasDerivAt_id' s).sub_const 1).mul_const K |>.div_const (n ^ 2)).const_sub 1
    have hd := ((hψ.sqrt (by linarith only [hlt])).const_sub 1).const_mul (n / K)
    have hvel : n / K * -( -(1 * K / n ^ 2) /
        (2 * Real.sqrt (outgoingDiscriminant n K s))) =
        1 / (2 * n * extendedSqrt n K s) := by
      rw [extendedSqrt, extendedDiscriminant_eq hlt]
      field_simp [hn, hK, hz.ne']
    exact (hd.congr_deriv hvel).smul_const k
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hv
    ((contDiff_extendedVelocity hn k).continuous.intervalIntegrable 1 t)
  have hF₁ : F 1 = 0 := by
    simp [F, outgoingDiscriminant]
  simpa only [outgoingIncidentTranslation, outgoingTranslation, hF₁, sub_zero, F, K] using h

/-- The Euclidean translation length is at most the square root of the radial change. -/
theorem sqrt_planarNormSq_outgoingIncidentTranslation_le {n t : ℝ} {k : ℝ × ℝ}
    (hn : 0 < n) (hk : 0 < planarNormSq k) (ht : t ≤ 1) :
    Real.sqrt (planarNormSq (outgoingIncidentTranslation n k t)) ≤ Real.sqrt (1 - t) := by
  let K := planarNormSq k
  have hK : K ≠ 0 := hk.ne'

  let z := Real.sqrt (outgoingDiscriminant n K t)
  have hD := one_le_outgoing_discriminant (n := n) hk.le ht
  have hz : 1 ≤ z := Real.one_le_sqrt.mpr hD
  have hsq : z ^ 2 = 1 - (t - 1) * K / n ^ 2 :=
    Real.sq_sqrt (zero_le_one.trans hD)
  have hsq' : z ^ 2 - 1 = (1 - t) * K / n ^ 2 := by
    rw [hsq]
    ring
  have hdiff : (z - 1) ^ 2 ≤ (1 - t) * K / n ^ 2 := by
    rw [← hsq']
    nlinarith only [hz]
  rw [outgoingIncidentTranslation_formula hn.ne' hk ht, planar_norm_sq_smul]
  apply (Real.sqrt_le_sqrt_iff (sub_nonneg.mpr ht)).2
  change (n / K * (1 - z)) ^ 2 * K ≤ 1 - t
  have h := mul_le_mul_of_nonneg_left hdiff (div_nonneg (sq_nonneg n) hk.le)
  calc
    _ = (n ^ 2 / K) * (z - 1) ^ 2 := by field_simp [hk.ne']; ring
    _ ≤ (n ^ 2 / K) * ((1 - t) * K / n ^ 2) := h
    _ = _ := by field_simp [hn.ne', hK]


private theorem outgoingIncident_damping_eq {n K t : ℝ} (hn : n ≠ 0) (hK : 0 ≤ K)
    (ht : t ≤ 1) :
    outgoingDamping (extendedLinear n K) t = outgoingDamping (outgoingIncidentLinear n K) t := by
  apply congrArg Real.exp
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_ge ht] at hs
  exact extendedLinear_eq hn (half_lt_outgoingDiscriminant hK hs.2)

/-- The actual nonlinear coefficient and damping give the same outgoing shift. -/
theorem outgoingIncidentShift_eq {n K t : ℝ} (hn : n ≠ 0) (hK : 0 ≤ K)
    (ht : t ≤ 1) :
    outgoingIncidentShift n K t =
      outgoingDisplacement (outgoingIncidentLinear n K) (outgoingIncidentNonlinear n K) t := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_ge ht] at hs
  dsimp only

  rw [deriv_extendedRoot_eq hn (half_lt_outgoingDiscriminant hK hs.2),
    outgoingIncident_damping_eq hn hK hs.2]

/-- On the backward half-line the construction is the characteristic formula integrating the
coefficients of (4.5). -/
theorem outgoingIncidentWave_eq_flow {n t θ : ℝ} {k y : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    (hn : n ≠ 0) (ht : t ≤ 1) :
    outgoingIncidentWave n k A (t, y, θ) =
      outgoingFlow (outgoingIncidentVelocity n k) (outgoingIncidentLinear n (planarNormSq k))
        (outgoingIncidentNonlinear n (planarNormSq k)) A (t, y, θ) := by
  have hk : 0 ≤ planarNormSq k := by unfold planarNormSq; positivity
  unfold outgoingIncidentWave outgoingFlow
  dsimp only
  change (outgoingDamping (extendedLinear n (planarNormSq k)) t *
    A (y - outgoingIncidentTranslation n k t)) * burgCosProfile (outgoingIncidentShift n (planarNormSq k) t *
    A (y - outgoingIncidentTranslation n k t), θ) = _
  rw [outgoingIncidentShift_eq hn hk ht, outgoingIncident_damping_eq hn hk ht]
  have htranslation : outgoingIncidentTranslation n k t =
      outgoingTranslation (outgoingIncidentVelocity n k) t :=
    outgoingIncidentTranslation_eq_integral hn ht
  rw [htranslation]

/-- For fixed coefficients and an amplitude bound, a common short extension to
the right of one keeps every spatial point and angle in the open region. -/
theorem exists_outgoingIncident_right_extension {n M : ℝ} {k : ℝ × ℝ} (hn : n ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ (A : ℝ × ℝ → ℝ), (∀ y, |A y| ≤ M) →
      ∀ t ∈ Set.Icc 1 (1 + δ), ∀ y θ, (t, y, θ) ∈ outgoingIncidentRegion n k A := by
  let K := planarNormSq k
  have hs : Continuous (outgoingIncidentShift n K) :=
    (contDiff_outgoingDisplacement (contDiff_extendedLinear n K)
      (contDiff_deriv_extendedRoot hn)).continuous
  have ho : IsOpen ({t : ℝ | 1 / 2 < outgoingDiscriminant n K t} ∩
      {t : ℝ | |outgoingIncidentShift n K t| * M < 1}) :=
    (isOpen_lt continuous_const (contDiff_discriminant n K).continuous).inter
      (isOpen_lt (hs.abs.mul continuous_const) continuous_const)
  have h₁ : (1 : ℝ) ∈ {t : ℝ | 1 / 2 < outgoingDiscriminant n K t} ∩
      {t : ℝ | |outgoingIncidentShift n K t| * M < 1} := by
    constructor
    · change 1 / 2 < outgoingDiscriminant n K 1
      norm_num [outgoingDiscriminant]
    · change |outgoingIncidentShift n K 1| * M < 1
      norm_num [outgoingIncidentShift, outgoingDisplacement]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 1 h₁
  refine ⟨r / 2, by positivity, fun A ha t ht y θ => ?_⟩
  have hnear : t ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2, hr]
  have hmem := hball hnear
  refine ⟨hmem.1, ?_⟩
  change |outgoingIncidentShift n K t * A (y - outgoingIncidentTranslation n k t)| < 1
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (ha _) (abs_nonneg _)).trans_lt hmem.2

/-- The finite angular family has a common right extension independent of the envelope. -/
theorem exists_outgoingAngular_right_extension {N : ℕ} {Λ : ℝ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i : AngularIndex N, ∀ t ∈ Set.Icc 1 (1 + δ), ∀ y θ,
        (t, y, θ) ∈ outgoingIncidentRegion (angularTemporal N i) (angularWaveVector N Λ i)
          (incidentAmplitude N Λ lam) := by
  have h (i : AngularIndex N) := exists_outgoingIncident_right_extension
    (k := angularWaveVector N Λ i) (M := 245760 / (Λ ^ 2 * (N : ℝ)))
    (angular_outgoing_params hN hΛ i).1.ne'
  choose δ hδ hex using h
  let : Nonempty (AngularIndex N) := ⟨.inl ⟨0, hN⟩⟩
  obtain ⟨i₀, hmin⟩ := Finite.exists_min δ
  refine ⟨δ i₀, hδ i₀, fun lam hlam i t ht => ?_⟩
  exact hex i _ (abs_incidentAmplitude_le hN hΛ hlam) t
    ⟨ht.1, ht.2.trans (add_le_add_right (hmin i) 1)⟩


/-- The outgoing angular characteristic has Jacobian at least one half in its
initial angle, uniformly in the spatial footpoint. -/
theorem outgoingIncident_angleJacobian_ge_half {n K M t : ℝ} {E : Type*} {A : E → ℝ}
    (hn : 0 < n) (hK : 0 < K) (ht : t ≤ 1) (hA : ∀ y, |A y| ≤ M)
    (hsmall : outgoingRoot n K 1 * M ≤ 1 / 2) (y : E) (θ : ℝ) :
    1 / 2 ≤ 1 - outgoingIncidentShift n K t * A y * Real.sin θ := by
  have h := abs_outgoingIncidentShift_mul_le_half hn hK ht hA hsmall y
  have hprod : outgoingIncidentShift n K t * A y * Real.sin θ ≤ 1 / 2 := by
    calc
      _ ≤ |outgoingIncidentShift n K t * A y * Real.sin θ| := le_abs_self _
      _ ≤ |outgoingIncidentShift n K t * A y| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      _ ≤ _ := h
  linarith only [hprod]

/-- Each outgoing angular mode is smooth and solves its original Burgers
equation everywhere on the backward half-line. -/
theorem outgoingAngularWave_pde {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hlamrange : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1)
    (i : AngularIndex N) {t θ : ℝ} {y : ℝ × ℝ} (ht : t ≤ 1) :
    let n := angularTemporal N i
    let k := angularWaveVector N Λ i
    let q := outgoingAngularWave N Λ lam i
    ContDiffAt ℝ ∞ q (t, y, θ) ∧
      deriv (fun s => q (s, y, θ)) t +
        fderiv ℝ q (t, y, θ) (0, outgoingIncidentVelocity n k t, 0) -
        outgoingIncidentLinear n (planarNormSq k) t * q (t, y, θ) +
        outgoingIncidentNonlinear n (planarNormSq k) t * q (t, y, θ) *
          deriv (fun z => q (t, y, z)) θ = 0 := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  have hn := (angular_outgoing_params hN₁ hΛ i).1.ne'
  have ha : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    (contDiff_const.mul hlam).div_const _
  have hp := (outgoingAngularWave_backward hN hΛ hlamrange i ht y θ).1
  exact ⟨contDiffAt_outgoingIncidentWave hn ha hp, outgoingIncidentWave_pde hn ha hp⟩


/-- For the given angular amplitudes, the angular characteristic perturbation
has magnitude at most 1228800 / N at every footpoint. -/
theorem abs_outgoingAngular_shift_mul_le {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (hlam : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1)
    (i : AngularIndex N) {t : ℝ} (ht : t ≤ 1) (y : ℝ × ℝ) :
    |outgoingIncidentShift (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) t *
      incidentAmplitude N Λ lam y| ≤ 1228800 / (N : ℝ) := by
  obtain ⟨hn, hk⟩ := angular_outgoing_params hN hΛ i
  have hs := abs_outgoingIncidentShift_le hn hk.le ht
  have hμ := (outgoing_root_pos_iff (κ := t) hk).mpr hn
  have hshift := hs.trans (sub_le_self _ hμ.le)
  rw [abs_mul]
  exact (mul_le_mul hshift (abs_incidentAmplitude_le hN hΛ hlam y)
    (abs_nonneg _) ((abs_nonneg _).trans hshift)).trans (angular_outgoing_smallness hN hΛ i)

end NLW
