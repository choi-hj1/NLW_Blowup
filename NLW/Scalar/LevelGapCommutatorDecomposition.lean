module

public import NLW.Scalar.LevelUntruncatedGapCommutator
public import NLW.Scalar.JoinCycles
public import NLW.Scalar.LevelPhysicalCutoff

import NLW.Scalar.WeylLimitPositivity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The level gap commutator

The physical expansion separates the two spatial differential coefficients.
The Fourier estimates retain the midpoint through the Poisson term, the
right product, and the restrictions on both endpoints of the remainders.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap LineDeriv

local notation "ST" => ℝ × Space

/-- The Cartesian spatial derivative at fixed physical time. -/
@[expose] noncomputable def physicalLevelSpatialDerivative (i : Fin 3) (u : ST → ℝ) (z : ST) : ℝ :=
  fderiv ℝ u z (0, levelGapSpatialDirection i)

/-- The scalar term in the shifted transport derivative. -/
@[expose] noncomputable def physicalLevelTransportCorrection (B : Fin 3 → ST → ℝ) (b : ℝ)
    (z : ST) : ℝ :=
  (∑ i, physicalLevelSpatialDerivative i (B i) z) / 2 + b

/-- The spatial part of the unshifted transport derivative. -/
@[expose] noncomputable def physicalLevelSpatialTransport (B : Fin 3 → ST → ℝ) (u : ST → ℝ)
    (z : ST) : ℝ :=
  (∑ i, B i z * physicalLevelSpatialDerivative i u z) +
    physicalLevelTransportCorrection B 0 z * u z

/-- The spatial differential coefficient of the first time derivative. -/
@[expose] noncomputable def physicalLevelVelocityCoefficient (B : Fin 3 → ST → ℝ) (b : ℝ)
    (u : ST → ℝ) (z : ST) : ℝ :=
  (∑ i, (2 * B i z) * physicalLevelSpatialDerivative i u z) +
    (2 * physicalLevelTransportCorrection B b z) * u z

/-- The velocity coefficient is twice the shifted spatial transport. -/
theorem physicalLevelVelocityCoefficient_eq_spatialTransport
    (B : Fin 3 → ST → ℝ) (b : ℝ) (u : ST → ℝ) (z : ST) :
    physicalLevelVelocityCoefficient B b u z =
      2 * physicalLevelSpatialTransport B u z + 2 * b * u z := by
  simp only [physicalLevelVelocityCoefficient, physicalLevelSpatialTransport,
    physicalLevelTransportCorrection, add_zero, mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- The spatial differential coefficient of the displacement. -/
@[expose] noncomputable def physicalLevelDisplacementCoefficient
    (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (V : ST → ℝ) (b : ℝ)
    (u : ST → ℝ) (z : ST) : ℝ :=
  let d := physicalLevelSpatialDerivative
  let dt := physicalLevelTimeDerivative
  let c := physicalLevelTransportCorrection B b
  (∑ i, ∑ j, (B i z * B j z - g i j z) * d i (d j u) z) +
    (∑ i, (dt (B i) z + (∑ j, B j z * d j (B i) z) + 2 * c z * B i z -
      ∑ j, d j (g j i) z) * d i u z) +
    (dt c z + (∑ i, B i z * d i c z) + (c z) ^ 2 + V z) * u z

/-- The time-time coefficient is exactly the identity. The other two terms
are spatial differential operators on the velocity and displacement. -/
theorem physicalLevelOperator_eq_time_add_spatial_coefficients
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hw : ContDiff ℝ ∞ w) (b : ℝ) (z : ST) :
    physicalLevelOperator B g V b w z =
      physicalLevelTimeDerivative (physicalLevelTimeDerivative w) z +
      physicalLevelVelocityCoefficient B b (physicalLevelTimeDerivative w) z +
      physicalLevelDisplacementCoefficient B g V b w z := by
  let dt := physicalLevelTimeDerivative
  let d := physicalLevelSpatialDerivative
  let c := physicalLevelTransportCorrection B b
  let m := ∑ i, ∑ j, (B i z * B j z - g i j z) * d i (d j w) z
  let l := ∑ i, (dt (B i) z + (∑ j, B j z * d j (B i) z) +
    2 * c z * B i z - ∑ j, d j (g j i) z) * d i w z
  let W := (dt c z + (∑ i, B i z * d i c z) + (c z) ^ 2 + V z) * w z
  have h := physicalLevelOperator_differential_expansion (V := V) hB hg hw b z
  change _ = dt (dt w) z + (∑ i, 2 * B i z * d i (dt w) z) +
    2 * c z * dt w z + m + l + W at h
  change _ = dt (dt w) z + ((∑ i, 2 * B i z * d i (dt w) z) +
    2 * c z * dt w z) + (m + l + W)
  rw [h]
  abel

private theorem contDiff_levelSpatialDerivative {u : ST → ℝ}
    (hu : ContDiff ℝ ∞ u) (i : Fin 3) : ContDiff ℝ ∞ (physicalLevelSpatialDerivative i u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem physicalLevelVelocityCoefficient_test {B : Fin 3 → ST → ℝ} {u : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ContDiff ℝ ∞ u) (b : ℝ) :
    ContDiff ℝ ∞ (physicalLevelVelocityCoefficient B b u) ∧
      tsupport (physicalLevelVelocityCoefficient B b u) ⊆ tsupport u := by
  have hsum : ContDiff ℝ ∞ (fun z ↦ ∑ i, (2 * B i z) * physicalLevelSpatialDerivative i u z) :=
    ContDiff.sum fun i _ ↦ (contDiff_const.mul (hB i)).mul (contDiff_levelSpatialDerivative hu i)
  have hc : ContDiff ℝ ∞ (physicalLevelTransportCorrection B b) :=
    ((ContDiff.sum fun i _ ↦ contDiff_levelSpatialDerivative (hB i) i).div_const 2).add contDiff_const
  refine ⟨hsum.add ((contDiff_const.mul hc).mul hu), closure_minimal ?_ (isClosed_tsupport _)⟩
  intro x hx
  by_contra hx'
  have h0 : u x = 0 := image_eq_zero_of_notMem_tsupport hx'
  have hd (i) : physicalLevelSpatialDerivative i u x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh ↦ hx' (tsupport_fderiv_apply_subset ℝ _ hh))
  exact hx (by simp only [physicalLevelVelocityCoefficient, h0, hd, mul_zero, Finset.sum_const_zero, add_zero])

private theorem levelKernel_integrable {k : ST × Space → ℝ} {u : ST → ℝ}
    (hk : Continuous k) (hu : Continuous u) (huc : HasCompactSupport u) (z : ST) :
    Integrable (fun y ↦ k (z, y) * u (z.1, y)) := by
  apply ((hk.comp (continuous_const.prodMk continuous_id)).mul
    (hu.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (huc.image continuous_snd)
  intro y hy
  by_contra hn
  have hz : u (z.1, y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hn ⟨(z.1, y), h, rfl⟩)
  exact hy (mul_eq_zero_of_right _ hz)

private theorem physicalLevelTimeDerivative_kernel_action {k : ST × Space → ℝ} {w : ST → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    physicalLevelTimeDerivative (physicalLevelKernelTest k w) =
      physicalLevelKernelTest (levelMidpointTimeDerivative k) w +
        physicalLevelKernelTest k (physicalLevelTimeDerivative w) := by
  funext z
  rcases z with ⟨a, x⟩
  have he : HasDerivAt (fun b : ℝ ↦ (b, x)) ((1 : ℝ), (0 : Space)) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a x)
  have hs := contDiff_physicalLevelKernelTest hk hw hwc
  have h := (hs.differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a he
  exact h.unique (hasDerivAt_physicalLevelKernelTest_time hk hw hwc a x)

private theorem physicalLevelVelocityCoefficient_add {B : Fin 3 → ST → ℝ} {u v : ST → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (b : ℝ) (z : ST) :
    physicalLevelVelocityCoefficient B b (u + v) z =
      physicalLevelVelocityCoefficient B b u z + physicalLevelVelocityCoefficient B b v z := by
  simp only [physicalLevelVelocityCoefficient, physicalLevelSpatialDerivative,
    fderiv_add (hu.differentiable (by simp) z) (hv.differentiable (by simp) z),
    add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

/-- The high-cutoff commutator is collected into two spatial operators.
The velocity coefficient is applied to the time derivative after recovering
it from the transport derivative. Taking the low kernel without a diagonal
cutoff gives the same identity for the untruncated midpoint operator. -/
theorem physical_level_high_kernel_commutator_spatial_coefficients
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {k : ST × Space → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hk : ContDiff ℝ ∞ k) (b : ℝ) (a : ℝ) (x : Space) :
    let P := physicalLevelOperator B g V b
    let K := physicalLevelKernelTest k
    let Q := fun u : ST → ℝ ↦ u - K u
    let K₁ := physicalLevelKernelTest (levelMidpointTimeDerivative k)
    let K₂ := physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
    let F := physicalLevelVelocityCoefficient B b
    let G := physicalLevelDisplacementCoefficient B g V b
    let S := physicalLevelSpatialTransport B
    let Z₂ := physicalLevelTimeDerivative w + S w
    let v := Z₂ - S w
    let z := (a, x)
    P (Q w) z - Q (P w) z =
      -(2 * K₁ v z + (F (K v) z - K (F v) z) +
        K₂ w z + F (K₁ w) z + (G (K w) z - K (G w) z)) := by
  intro P K Q K₁ K₂ F G S Z₂ v z
  have hv : v = physicalLevelTimeDerivative w := add_sub_cancel_right _ _
  rw [hv]
  have hdt := physicalLevelTimeDerivative_test hw
  have hdd := physicalLevelTimeDerivative_test hdt.1
  have hdtc : HasCompactSupport (physicalLevelTimeDerivative w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hdt.2
  have hddc : HasCompactSupport (physicalLevelTimeDerivative (physicalLevelTimeDerivative w)) :=
    hdtc.of_isClosed_subset (isClosed_tsupport _) hdd.2
  have hF := physicalLevelVelocityCoefficient_test hB hdt.1 b
  have hFc : HasCompactSupport (F (physicalLevelTimeDerivative w)) :=
    hdtc.of_isClosed_subset (isClosed_tsupport _) hF.2
  have hsplit (y : ST) := physicalLevelOperator_eq_time_add_spatial_coefficients
    (V := V) hB hg hw b y
  have hG' : G w = P w - (physicalLevelTimeDerivative (physicalLevelTimeDerivative w) +
      F (physicalLevelTimeDerivative w)) := by
    funext y
    change G w y = physicalLevelOperator B g V b w y - (_ + _)
    rw [hsplit]
    exact (add_sub_cancel_left _ _).symm
  have hP := physicalLevelOperator_test hB hg hV b hw
  have hGc : HasCompactSupport (G w) := by
    rw [hG']
    have hPc : HasCompactSupport (P w) := hwc.of_isClosed_subset (isClosed_tsupport _) hP.2
    exact hPc.sub (hddc.add hFc)
  have hG : ContDiff ℝ ∞ (G w) := by rw [hG']; exact hP.1.sub (hdd.1.add hF.1)
  have hin : K (P w) z = K (physicalLevelTimeDerivative (physicalLevelTimeDerivative w)) z +
      K (F (physicalLevelTimeDerivative w)) z + K (G w) z := by
    let f := fun y ↦ k (z, y) * physicalLevelTimeDerivative (physicalLevelTimeDerivative w) (a, y)
    let g := fun y ↦ k (z, y) * F (physicalLevelTimeDerivative w) (a, y)
    let h := fun y ↦ k (z, y) * G w (a, y)
    have hf : Integrable f := levelKernel_integrable hk.continuous hdd.1.continuous hddc z
    have hg' : Integrable g := levelKernel_integrable hk.continuous hF.1.continuous hFc z
    have hh : Integrable h := levelKernel_integrable hk.continuous hG.continuous hGc z
    change (∫ y, k (z, y) * P w (a, y)) = (∫ y, f y) + (∫ y, g y) + ∫ y, h y
    rw [← integral_add hf hg', ← integral_add (f := fun y ↦ f y + g y) (hf.add hg') hh]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      change k (z, y) * physicalLevelOperator B _ V b w (a, y) = _
      rw [hsplit]
      simp only [f, g, h, F, G, mul_add]
  have hKw := contDiff_physicalLevelKernelTest hk hw hwc
  have hp := congrFun (physicalLevelOperator_sub hB hg hV b hw hKw) z
  change P (Q w) z = P w z - P (K w) z at hp
  have hout := physicalLevelOperator_eq_time_add_spatial_coefficients
    (V := V) hB hg hKw b z
  change P (K w) z = _ at hout
  have htime := physicalLevelKernelTest_time_second_commutator hk hw hwc a x
  dsimp only at htime
  have hvel : F (physicalLevelTimeDerivative (K w)) z =
      F (K₁ w) z + F (K (physicalLevelTimeDerivative w)) z := by
    rw [show physicalLevelTimeDerivative (K w) = K₁ w + K (physicalLevelTimeDerivative w)
      from physicalLevelTimeDerivative_kernel_action hk hw hwc]
    exact physicalLevelVelocityCoefficient_add
      (contDiff_physicalLevelKernelTest (contDiff_levelMidpointTimeDerivative hk) hw hwc)
      (contDiff_physicalLevelKernelTest hk hdt.1 hdtc) b z
  change P (Q w) z - (P w z - K (P w) z) = _
  rw [hp, hout, hin]
  rw [show physicalLevelVelocityCoefficient B b (physicalLevelTimeDerivative (K w)) z =
    _ from hvel]
  linarith only [htime]

/-- The actual compact metric complement is constant throughout a
frequency ball below the inner radius or above the outer radius. The
bounds are uniform in the physical midpoint. -/
theorem physicalLevelMetricComplement_plateau_ball
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {a lo hi c C l r ρ : ℝ} {x : Space}
    (hH : 0 < H a) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hEll : ∀ (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, g i j (a, y) * ξ i * ξ j) ∧
        (∑ i, ∑ j, g i j (a, y) * ξ i * ξ j) ≤ C * ‖ξ‖ ^ 2)
    (hl : C * l ^ 2 ≤ lo ^ 2) (hu : hi ^ 2 ≤ c * r ^ 2) :
    (H a * ‖x‖ + ρ ≤ l → ∀ y ξ, ‖ξ - x‖ ≤ ρ / H a →
      physicalLevelMetricComplement H g lo hi ((a, y), ξ) = 1) ∧
    (r + ρ ≤ H a * ‖x‖ → ∀ y ξ, ‖ξ - x‖ ≤ ρ / H a →
      physicalLevelMetricComplement H g lo hi ((a, y), ξ) = 0) := by
  refine ⟨?_, ?_⟩
  · intro hx y ξ hξ
    have hs : H a * ‖ξ - x‖ ≤ ρ := by
      rw [mul_comm]
      exact (le_div_iff₀ hH).mp hξ
    have ht := mul_le_mul_of_nonneg_left (norm_add_le (ξ - x) x) hH.le
    rw [sub_add_cancel, mul_add] at ht
    have hξl : H a * ‖ξ‖ ≤ l := by linarith only [hs, ht, hx]
    apply physicalLevelMetricComplement_eq_one hlo hhi
    calc
      _ ≤ H a ^ 2 * (C * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (hEll y ξ).2 (sq_nonneg _)
      _ = C * (H a * ‖ξ‖) ^ 2 := by ring
      _ ≤ C * l ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hH.le (norm_nonneg _)) hξl 2) hC
      _ ≤ _ := hl
  · intro hx y ξ hξ
    have hs : H a * ‖ξ - x‖ ≤ ρ := by
      rw [mul_comm]
      exact (le_div_iff₀ hH).mp hξ
    have ht := mul_le_mul_of_nonneg_left (norm_add_le (x - ξ) ξ) hH.le
    rw [sub_add_cancel, mul_add, norm_sub_rev] at ht
    have hrξ : r ≤ H a * ‖ξ‖ := by linarith only [hs, ht, hx]
    apply physicalLevelMetricComplement_eq_zero hlo hhi
    calc
      _ ≤ c * r ^ 2 := hu
      _ ≤ c * (H a * ‖ξ‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrξ 2) hc
      _ = H a ^ 2 * (c * ‖ξ‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hEll y ξ).1 (sq_nonneg _)

/-- The first two time derivatives of the cutoff vanish on either open
plateau when differentiated at fixed physical frequency. -/
theorem physicalLevelMetricComplement_timeJets_eq_zero_of_plateau
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {a lo hi c C l r : ℝ} {x y : Space}
    (hH : ∀ t, 0 < H t) (hcont : Continuous H)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 ≤ c) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hEll : ∀ (t : ℝ) (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, g i j (t, y) * ξ i * ξ j) ∧
        (∑ i, ∑ j, g i j (t, y) * ξ i * ξ j) ≤ C * ‖ξ‖ ^ 2)
    (hl : C * l ^ 2 ≤ lo ^ 2) (hu : hi ^ 2 ≤ c * r ^ 2)
    (hx : H a * ‖x‖ < l ∨ r < H a * ‖x‖) :
    let q := fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), x)
    deriv q a = 0 ∧ deriv (deriv q) a = 0 := by
  intro q
  have hscale : Continuous (fun t ↦ H t * ‖x‖) := hcont.mul continuous_const
  have hconst : ∃ v : ℝ, q =ᶠ[nhds a] fun _ ↦ v := by
    rcases hx with hx | hx
    · refine ⟨1, ?_⟩
      filter_upwards [hscale.continuousAt.eventually_lt continuousAt_const hx] with t ht
      exact (physicalLevelMetricComplement_plateau_ball (hH t) hlo hhi hc hC hr
        (hEll t) hl hu (x := x) (ρ := 0)).1 (by simpa only [add_zero] using ht.le)
        y x (by rw [sub_self, norm_zero, zero_div])
    · refine ⟨0, ?_⟩
      filter_upwards [continuousAt_const.eventually_lt hscale.continuousAt hx] with t ht
      exact (physicalLevelMetricComplement_plateau_ball (hH t) hlo hhi hc hC hr
        (hEll t) hl hu (x := x) (ρ := 0)).2 (by simpa only [add_zero] using ht.le)
        y x (by rw [sub_self, norm_zero, zero_div])
  obtain ⟨v, hv⟩ := hconst
  exact ⟨hv.deriv.eq_of_nhds.trans (deriv_const _ _), hv.deriv.deriv.eq_of_nhds.trans (by simp)⟩

/-- The low midpoint cutoff's exterior label is carried by the zero
shift. The compact difference carries all other shifts. -/
@[expose] noncomputable def levelMetricComplementWeylAmplitude
    (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a : ℝ) (y₀ z ξ : Space) : ℂ :=
  compactWeylShiftAmplitude
    (fun p : ℝ × Space ↦ (physicalLevelMetricComplement H g lo hi ((p.1, y₀), p.2) : ℂ))
    (fun p : ℝ × Space × Space ↦
      (physicalLevelMetricComplement H g lo hi ((p.1, p.2.1), p.2.2) : ℂ) -
        (physicalLevelMetricComplement H g lo hi ((p.1, y₀), p.2.2) : ℂ)) (a, z, ξ)

private theorem levelMetricComplementWeylAmplitude_eq_of_constant
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a b : ℝ} {ξ : Space}
    (h : ∀ y, physicalLevelMetricComplement H g lo hi ((a, y), ξ) = b) (y₀ z : Space) :
    levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ = if z = 0 then (b : ℂ) else 0 := by
  simp only [levelMetricComplementWeylAmplitude, compactWeylShiftAmplitude, h, sub_self]
  have hz : 𝓕 (fun _ : Space ↦ (0 : ℂ)) z = 0 := by
    simp only [Real.fourier_eq, smul_zero, integral_zero]
  rw [hz]

/-- Both plateaux of the actual low midpoint symbol give the zero-shift
amplitudes required for endpoint cancellation. -/
theorem levelMetricComplementWeylAmplitude_plateau_ball
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {a lo hi c C l r ρ : ℝ} {x : Space}
    (hH : 0 < H a) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 ≤ c) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hEll : ∀ (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, g i j (a, y) * ξ i * ξ j) ∧
        (∑ i, ∑ j, g i j (a, y) * ξ i * ξ j) ≤ C * ‖ξ‖ ^ 2)
    (hl : C * l ^ 2 ≤ lo ^ 2) (hu : hi ^ 2 ≤ c * r ^ 2) (y₀ : Space)
    (hx : H a * ‖x‖ + ρ ≤ l ∨ r + ρ ≤ H a * ‖x‖) :
    ∃ b : ℂ, ∀ z ξ, ‖ξ - x‖ ≤ ρ / H a →
      levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ = if z = 0 then b else 0 := by
  have h := physicalLevelMetricComplement_plateau_ball hH hlo hhi hc hC hr hEll hl hu (x := x)
    (ρ := ρ)
  rcases hx with hx | hx
  · exact ⟨(1 : ℝ), fun z ξ hξ ↦
      levelMetricComplementWeylAmplitude_eq_of_constant (fun y ↦ h.1 hx y ξ hξ) y₀ z⟩
  · exact ⟨(0 : ℝ), fun z ξ hξ ↦
      levelMetricComplementWeylAmplitude_eq_of_constant (fun y ↦ h.2 hx y ξ hξ) y₀ z⟩

/-- The actual untruncated physical high cutoff has Fourier action equal
to the identity minus the Weyl action of its low complement. The exterior
metric gives only the zero shift, so this is the same amplitude that
cancels on both plateaux. -/
theorem fourier_physical_level_high_eq_metric_complement_weyl
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a : ℝ} {y₀ : Space} {w : ST → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) :
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let u := fun y ↦ (w (a, y) : ℂ)
    let ext := fun ξ ↦ (p ((a, y₀), ξ) : ℂ)
    let b := fun y ξ ↦ (p ((a, y), ξ) : ℂ) - ext ξ
    Continuous k → (∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ))) →
    LevelMidpointFourierData ext b → Integrable (𝓕 u) →
    (∀ ξ, Integrable (fun z ↦ windowSpatialFourier b z (ξ - (1 / 2 : ℝ) • z) * 𝓕 u (ξ - z))) →
    ∀ ξ, weightedLevelTestFourier (w - physicalLevelKernelTest k w) (a, ξ) =
      𝓕 u ξ - weylFourierOp (volume + Measure.dirac 0)
        (levelMetricComplementWeylAmplitude H g lo hi a y₀) (𝓕 u) ξ := by
  intro p k u ext b hk hp hd huF hb ξ
  let v := physicalLevelKernelTest k w
  have hu : Continuous u :=
    Complex.continuous_ofReal.comp (hw.comp (continuous_const.prodMk continuous_id))
  have huc : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    intro y hy
    exact ⟨(a, y), subset_tsupport w (fun hz ↦ hy (by simp [u, hz])), rfl⟩
  have huI : Integrable u := hu.integrable_of_hasCompactSupport huc
  obtain ⟨hv, hvF⟩ := physicalLevel_untruncated_kernelTest_fourier (a := a)
    hk hp (physicalLevelMetricComplement_even H g lo hi) hw hwc hd huF
  have hsub : weightedLevelTestFourier (w - v) (a, ξ) = 𝓕 u ξ - weightedLevelTestFourier v (a, ξ) := by
    change 𝓕 (fun y ↦ (((w - v) (a, y) : ℝ) : ℂ)) ξ = _
    simp only [Pi.sub_apply, Complex.ofReal_sub, weightedLevelTestFourier, Real.fourier_eq, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 huI)
      ((Real.fourierIntegral_convergent_iff ξ).2 hv)
  have hatch := weylFourierOp_compactWeylShiftAmplitude
    (fun p' : ℝ × Space ↦ (p ((p'.1, y₀), p'.2) : ℂ))
    (fun p' : ℝ × Space × Space ↦
      (p ((p'.1, p'.2.1), p'.2.2) : ℂ) - (p ((p'.1, y₀), p'.2.2) : ℂ)) a (𝓕 u) ξ (hb ξ)
  change weylFourierOp _ (levelMetricComplementWeylAmplitude H g lo hi a y₀) (𝓕 u) ξ =
    ext ξ * 𝓕 u ξ + weylFourierOp volume (windowSpatialFourier b) (𝓕 u) ξ at hatch
  change ∀ ξ, weightedLevelTestFourier v (a, ξ) =
    ext ξ * 𝓕 u ξ + weylFourierOp volume (windowSpatialFourier b) (𝓕 u) ξ at hvF
  change weightedLevelTestFourier (w - v) (a, ξ) = _
  rw [hsub, hvF, hatch]

/-- A differential monomial with the coefficient on the left has the cycles
momentum evaluated at the incoming frequency. This shift in the argument
retains the lower order Weyl terms when the coefficient is collected. -/
@[expose] noncomputable def levelDifferentialWeylAmplitude
    (c : Space → ℂ) (indices : List (Fin 3)) (H : ℝ) (z η : Space) : ℂ :=
  c z * (indices.map fun i ↦
    (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((η - (1 / 2 : ℝ) • z) i : ℂ)).prod

/-- At the Weyl midpoint, the monomial sees the incoming frequency. -/
theorem levelDifferentialWeylAmplitude_midpoint
    (c : Space → ℂ) (indices : List (Fin 3)) (H : ℝ) (z ξ : Space) :
    levelDifferentialWeylAmplitude c indices H z (ξ - (1 / 2 : ℝ) • z) =
      c z * (indices.map fun i ↦
        (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((ξ - z) i : ℂ)).prod := by
  rw [levelDifferentialWeylAmplitude, sub_sub, ← add_smul]
  norm_num

/-- Apply a list of Cartesian derivatives with one factor of the scale for
each derivative. -/
@[expose] noncomputable def levelScaledSpatialMonomial (H : ℝ) :
    List (Fin 3) → 𝓢(Space, ℂ) → 𝓢(Space, ℂ)
  | [], u => u
  | i :: is, u =>
    (H : ℂ) • (∂_{EuclideanSpace.single i (1 : ℝ)} (levelScaledSpatialMonomial H is u))

/-- The scaled spatial differential monomial has the product of its cycles
momentum factors as Fourier multiplier. -/
theorem fourier_levelScaledSpatialMonomial (H : ℝ) (is : List (Fin 3))
    (u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (levelScaledSpatialMonomial H is u) ξ =
      (is.map fun i ↦ (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ)).prod *
        𝓕 u ξ := by
  induction is with
  | nil => simp only [levelScaledSpatialMonomial, List.map_nil, List.prod_nil, one_mul]
  | cons i is ih =>
    rw [levelScaledSpatialMonomial, FourierTransform.fourier_smul, smul_apply,
      fourier_schwartz_coord_deriv_apply, ih]
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      List.map_cons, List.prod_cons]
    ring

/-- Each Cartesian monomial in the displacement, velocity, and drift
coefficients has this exact Fourier Weyl action for Schwartz coefficients. -/
theorem fourier_mul_levelScaledSpatialMonomial_eq_weyl
    (H : ℝ) (is : List (Fin 3)) (c u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (fun y ↦ c y * levelScaledSpatialMonomial H is u y) ξ =
      weylFourierOp volume
        (levelDifferentialWeylAmplitude (𝓕 (c : Space → ℂ)) is H)
        (𝓕 (u : Space → ℂ)) ξ := by
  rw [fourier_schwartz_mul_eq_complexConvolution, complexConvolution, weylFourierOp]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  dsimp only
  rw [levelDifferentialWeylAmplitude_midpoint,
    ← SchwartzMap.fourier_coe (levelScaledSpatialMonomial H is u),
    fourier_levelScaledSpatialMonomial, SchwartzMap.fourier_coe u]
  exact (mul_assoc _ _ _).symm

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- A Fourier action in which each integration parameter supplies a net
shift and the amplitude is evaluated at the midpoint of the endpoints. -/
@[expose] noncomputable def levelMidpointShiftIntegral {P : Type*} [MeasurableSpace P]
    (σ : Measure P) (s : P → Space) (a : P → Space → ℂ) (v : Space → ℂ) (x : Space) : ℂ :=
  ∫ p, a p (x - (1 / 2 : ℝ) • s p) * v (x - s p) ∂σ

private theorem level_midpoint_shift_integral_congr_ae {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {s : P → Space} (hs : Measurable s)
    {a : P → Space → ℂ} {v w : Space → ℂ}
    (hv : Measurable v) (hw : Measurable w) (he : v =ᵐ[volume] w) :
    levelMidpointShiftIntegral σ s a v =ᵐ[volume] levelMidpointShiftIntegral σ s a w := by
  have ht : Measurable (fun xp : Space × P ↦ xp.1 - s xp.2) :=
    measurable_fst.sub (hs.comp measurable_snd)
  have hm := measurableSet_eq_fun (hv.comp ht) (hw.comp ht)
  have h : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ p ∂σ, v (x - s p) = w (x - s p) := by
    apply (Measure.ae_ae_comm hm).mpr
    exact .of_forall fun p ↦ (measurePreserving_sub_right volume (s p)).quasiMeasurePreserving.ae he
  filter_upwards [h] with x hx
  exact integral_congr_ae (hx.mono fun p hp ↦ congrArg (fun u ↦
    a p (x - (1 / 2 : ℝ) • s p) * u) hp)

private theorem exists_level_midpoint_shift_clm {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {s : P → Space} (hs : Measurable s)
    {a : P → Space → ℂ} {B : P → ℝ}
    (ha : Measurable (Function.uncurry a)) (hB : Measurable B) (hBi : Integrable B σ)
    (hdom : ∀ p y, ‖a p y‖ ≤ B p) :
    ∃ T : L² →L[ℂ] L², (∀ u : L², T u =ᵐ[volume] levelMidpointShiftIntegral σ s a u) ∧
      ‖T‖ ≤ ∫ p, B p ∂σ := by
  have hKm : Measurable (fun xp : Space × P ↦
      a xp.2 (xp.1 - (1 / 2 : ℝ) • s xp.2)) := by
    exact ha.comp (measurable_snd.prodMk
      (measurable_fst.sub ((measurable_const (a := (1 / 2 : ℝ))).smul (hs.comp measurable_snd))))
  have hB₀ p : 0 ≤ B p := (norm_nonneg _).trans (hdom p 0)
  have h (u : L²) :=
    memLp_integral_of_norm_le_parametric_shift (σ := σ) (g := ⇑u)
      (K := fun x p ↦ a p (x - (1 / 2 : ℝ) • s p) * u (x - s p)) hs
      (hKm.mul ((Lp.stronglyMeasurable u).measurable.comp
        (measurable_fst.sub (hs.comp measurable_snd))))
      hB hBi hB₀ (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
      (fun x p ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hdom _ _) (norm_nonneg _))
  let F (u : L²) : L² := (h u).2.1.toLp (levelMidpointShiftIntegral σ s a u)
  have hF (u : L²) : F u =ᵐ[volume] levelMidpointShiftIntegral σ s a u := (h u).2.1.coeFn_toLp
  have hn (u : L²) : ‖F u‖ ≤ (∫ p, B p ∂σ) * ‖u‖ := by
    change (eLpNorm (⇑(F u)) 2 volume).toReal ≤ _ * (eLpNorm (⇑u) 2 volume).toReal
    rw [eLpNorm_congr_ae (hF u), toReal_eLpNorm, toReal_eLpNorm]
    exact (h u).2.2
  let T : L² →ₗ[ℂ] L² :=
    { toFun := F
      map_add' := by
        intro u w
        have he := level_midpoint_shift_integral_congr_ae (σ := σ) hs (a := a)
          (Lp.stronglyMeasurable (u + w)).measurable
          ((Lp.stronglyMeasurable u).measurable.add (Lp.stronglyMeasurable w).measurable)
          (Lp.coeFn_add u w)
        apply Lp.ext
        filter_upwards [hF (u + w), hF u, hF w, Lp.coeFn_add (F u) (F w),
          he, (h u).1, (h w).1] with x h₁ h₂ h₃ h₄ h₅ hi hj
        change F (u + w) x = (F u + F w : L²) x
        rw [h₁, show (F u + F w : L²) x = F u x + F w x from h₄, h₂, h₃, h₅]
        simp only [levelMidpointShiftIntegral, Pi.add_apply, mul_add]
        exact integral_add hi hj
      map_smul' := by
        intro c u
        have he := level_midpoint_shift_integral_congr_ae (σ := σ) hs (a := a)
          (Lp.stronglyMeasurable (c • u)).measurable
          ((Lp.stronglyMeasurable u).measurable.const_smul c)
          (Lp.coeFn_smul c u)
        apply Lp.ext
        filter_upwards [hF (c • u), hF u, Lp.coeFn_smul c (F u), he] with x h₁ h₂ h₃ h₄
        change F (c • u) x = (c • F u : L²) x
        rw [h₁, show (c • F u : L²) x = c • F u x from h₃, h₂, h₄]
        simp only [levelMidpointShiftIntegral, Pi.smul_apply, mul_smul_comm, integral_smul] }
  exact ⟨T.mkContinuous _ hn, hF, T.mkContinuous_norm_le (integral_nonneg hB₀) hn⟩

/-- Split an absolutely dominated midpoint action into its restriction to
two annular endpoints and its separated tail. The estimate uses the sum of
shift lengths to retain cancellation even when the shifts nearly cancel
in the net displacement. -/
theorem exists_level_midpoint_annular_split {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {s : P → Space} {size B : P → ℝ}
    {a : P → Space → ℂ} {G : Set Space} {H ρ : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (hG : MeasurableSet G)
    (hs : Measurable s) (hsize : Measurable size) (hsize₀ : ∀ p, 0 ≤ size p)
    (ha : Measurable (Function.uncurry a)) (hBm : Measurable B) (hBi : Integrable B σ)
    (hbound : ∀ p y, ‖a p y‖ ≤ B p)
    (hflat : ∀ p y, size p ≤ ρ / H →
      (y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G) → a p y = 0) :
    ∃ R E : L² →L[ℂ] L², ‖R‖ ≤ ∫ p, B p ∂σ ∧
      (∀ n : ℕ, Integrable (fun p ↦ B p * size p ^ n) σ →
        ‖E‖ ≤ (H / ρ) ^ n * (∫ p, B p * size p ^ n ∂σ)) ∧
      (∀ u : L², (R u + E u : L²) =ᵐ[volume] levelMidpointShiftIntegral σ s a u) ∧
      (∀ u g : L², g =ᵐ[volume] G.indicator (⇑u) → R u = R g) ∧
      (∀ u : L², (R u : L²) =ᵐ[volume] G.indicator (⇑(R u))) := by
  classical
  let far := {p : P | ρ / H < size p}
  let localPair := {z : P × Space |
    z.2 - (1 / 2 : ℝ) • (s z.1) ∈ G ∧ z.2 + (1 / 2 : ℝ) • (s z.1) ∈ G}
  let r (p : P) (y : Space) := localPair.indicator (Function.uncurry a) (p, y)
  let e (p : P) (y : Space) := localPairᶜ.indicator (Function.uncurry a) (p, y)
  have hfar : MeasurableSet far := measurableSet_lt measurable_const hsize
  have hsh : Measurable (fun z : P × Space ↦
      (1 / 2 : ℝ) • (s z.1)) :=
    (measurable_const (a := (1 / 2 : ℝ))).smul
      (hs.comp measurable_fst)
  have hloc : MeasurableSet localPair :=
    (measurable_snd.sub hsh hG).inter (measurable_snd.add hsh hG)
  have hB₀ (p) : 0 ≤ B p := (norm_nonneg _).trans (hbound p 0)
  have hr : Measurable (Function.uncurry r) := ha.indicator hloc
  have he : Measurable (Function.uncurry e) := ha.indicator hloc.compl
  have hrB (p y) : ‖r p y‖ ≤ B p := by
    by_cases hy : (p, y) ∈ localPair
    · simpa only [r, indicator_of_mem hy, Function.uncurry] using hbound p y
    · simpa only [r, indicator_of_notMem hy, norm_zero] using hB₀ p
  have heB (p y) : ‖e p y‖ ≤ far.indicator B p := by
    by_cases hp : p ∈ far
    · rw [indicator_of_mem hp]
      by_cases hy : (p, y) ∈ localPair
      · simpa only [e, indicator_of_notMem (show (p, y) ∉ localPairᶜ from not_not_intro hy), norm_zero] using hB₀ p
      · simpa only [e, indicator_of_mem (show (p, y) ∈ localPairᶜ from hy),
          Function.uncurry] using hbound p y
    · rw [indicator_of_notMem hp]
      by_cases hy : (p, y) ∈ localPair
      · simp only [e, indicator_of_notMem (show (p, y) ∉ localPairᶜ from not_not_intro hy), norm_zero, le_refl]
      · have hz := hflat p y (le_of_not_gt hp) (not_and_or.mp hy)
        simp only [e, indicator_of_mem (show (p, y) ∈ localPairᶜ from hy),
          Function.uncurry, hz, norm_zero, le_refl]
  obtain ⟨R, hR, hRn⟩ := exists_level_midpoint_shift_clm hs hr hBm hBi hrB
  obtain ⟨E, hE, hEn⟩ := exists_level_midpoint_shift_clm hs he
    (hBm.indicator hfar) (hBi.indicator hfar) heB
  refine ⟨R, E, ?_, ?_, ?_, ?_, ?_⟩
  · exact hRn
  · intro n hn
    refine hEn.trans ?_
    rw [← integral_const_mul]
    apply integral_mono (hBi.indicator hfar) (hn.const_mul _)
    intro p
    by_cases hp : p ∈ far
    · rw [indicator_of_mem hp]
      change B p ≤ (H / ρ) ^ n * (B p * size p ^ n)
      have hscale : 1 ≤ H / ρ * size p := by
        have hp' : ρ / H ≤ size p := le_of_lt hp
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ, one_mul, mul_comm H]
        exact (div_le_iff₀ hH).mp hp'
      rw [← mul_assoc, mul_comm ((H / ρ) ^ n) (B p), mul_assoc, ← mul_pow]
      simpa only [one_pow, mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hscale n) (hB₀ p)
    · rw [indicator_of_notMem hp]
      exact mul_nonneg (pow_nonneg (div_nonneg hH.le hρ.le) _) (mul_nonneg (hB₀ p)
        (pow_nonneg (hsize₀ p) _))
  · intro u
    have hA (p y) : r p y + e p y = a p y := by
      by_cases hy : (p, y) ∈ localPair
      · simp only [r, e, indicator_of_mem hy, indicator_of_notMem (show (p, y) ∉ localPairᶜ from not_not_intro hy),
          add_zero, Function.uncurry]
      · simp only [r, e, indicator_of_notMem hy,
          indicator_of_mem (show (p, y) ∈ localPairᶜ from hy), zero_add, Function.uncurry]
    have hInt (b : P → Space → ℂ) (D : P → ℝ)
        (hb : Measurable (Function.uncurry b)) (hD : Measurable D)
        (hDi : Integrable D σ) (hbD : ∀ p y, ‖b p y‖ ≤ D p) :
        ∀ᵐ x ∂(volume : Measure Space), Integrable (fun p ↦
          b p (x - (1 / 2 : ℝ) • (s p)) * u (x - s p)) σ :=
      (memLp_integral_of_norm_le_parametric_shift (g := ⇑u)
        (K := fun x p ↦ b p (x - (1 / 2 : ℝ) • (s p)) * u (x - s p)) hs
        ((hb.comp (measurable_snd.prodMk (measurable_fst.sub
          ((measurable_const (a := (1 / 2 : ℝ))).smul (hs.comp measurable_snd))))).mul
          ((Lp.stronglyMeasurable u).measurable.comp
            (measurable_fst.sub (hs.comp measurable_snd))))
        hD hDi (fun p ↦ (norm_nonneg _).trans (hbD p 0))
        (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
        (fun x p ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbD _ _) (norm_nonneg _))).1
    filter_upwards [hInt r B hr hBm hBi hrB,
      hInt e (far.indicator B) he (hBm.indicator hfar) (hBi.indicator hfar) heB,
      hR u, hE u, Lp.coeFn_add (R u) (E u)] with x hi hj hxR hxE hx
    rw [hx, Pi.add_apply, hxR, hxE, levelMidpointShiftIntegral, levelMidpointShiftIntegral, ← integral_add hi hj,
      levelMidpointShiftIntegral]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by dsimp only; rw [← add_mul, hA]
  · intro u g hg
    apply Lp.ext
    have hh := level_midpoint_shift_integral_congr_ae (σ := σ) hs (a := r)
      (Lp.stronglyMeasurable g).measurable ((Lp.stronglyMeasurable u).measurable.indicator hG) hg
    filter_upwards [hR u, hR g, hh] with x hu hv hhx
    rw [hu, hv, hhx, levelMidpointShiftIntegral, levelMidpointShiftIntegral]
    apply integral_congr_ae
    refine .of_forall fun p ↦ ?_
    let y := x - (1 / 2 : ℝ) • (s p)
    have hin : y - (1 / 2 : ℝ) • (s p) = x - s p := by
      dsimp only [y]
      rw [sub_sub, ← add_smul]
      norm_num
    by_cases hp : (p, y) ∈ localPair
    · exact congrArg (r p y * ·) (indicator_of_mem (show x - s p ∈ G from hin ▸ hp.1) _).symm
    · simp only [show r p y = 0 from indicator_of_notMem hp _, zero_mul, y]
  · intro u
    filter_upwards [hR u] with x hx
    by_cases hGx : x ∈ G
    · rw [indicator_of_mem hGx]
    rw [indicator_of_notMem hGx, hx, levelMidpointShiftIntegral]
    apply integral_eq_zero_of_ae
    refine .of_forall fun p ↦ ?_
    have hout : x - (1 / 2 : ℝ) • (s p) + (1 / 2 : ℝ) • (s p) = x :=
      sub_add_cancel _ _
    have hp : (p, x - (1 / 2 : ℝ) • (s p)) ∉ localPair :=
      fun h ↦ hGx (hout ▸ h.2)
    simp only [r, indicator_of_notMem hp, zero_mul, Pi.zero_apply]

/-- The two midpoints at which the first factor is sampled in a triple
product lie within the total shift length of either endpoint. -/
theorem level_pair_comp_left_midpoints_near_endpoint
    (p : Space × Space) (z y x : Space)
    (hx : x = y - (1 / 2 : ℝ) • (p.1 + p.2 + z) ∨
      x = y + (1 / 2 : ℝ) • (p.1 + p.2 + z)) :
    ‖y - x‖ ≤ (‖p.1‖ + ‖p.2‖ + ‖z‖) / 2 ∧
    ‖y + (1 / 2 : ℝ) • z - x‖ ≤ ‖p.1‖ + ‖p.2‖ + ‖z‖ := by
  have hn (u : Space) : ‖(1 / 2 : ℝ) • u‖ = ‖u‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hb := (norm_add_le (p.1 + p.2) z).trans
    (add_le_add_left (norm_add_le p.1 p.2) _)
  have hy : ‖y - x‖ ≤ (‖p.1‖ + ‖p.2‖ + ‖z‖) / 2 := by
    rcases hx with rfl | rfl
    · rw [sub_sub_cancel, hn]
      exact div_le_div_of_nonneg_right hb (by norm_num)
    · rw [sub_add_cancel_left, norm_neg, hn]
      exact div_le_div_of_nonneg_right hb (by norm_num)
  refine ⟨hy, ?_⟩
  rw [show y + (1 / 2 : ℝ) • z - x = (1 / 2 : ℝ) • z + (y - x) by abel]
  refine (norm_add_le _ _).trans ?_
  rw [hn]
  linarith only [hy, norm_nonneg p.1, norm_nonneg p.2]

/-- A short triple-shift insertion defect vanishes when the support of the
left amplitude has a buffer from either endpoint outside the annulus. -/
theorem weyl_pair_cutoff_product_remainder_eq_zero_of_left_buffer
    {a : Space × Space → Space → ℂ} {χ : Space → Space → ℂ}
    {G : Set Space} {r : ℝ}
    (hbuffer : ∀ x ∉ G, ∀ p t, ‖t - x‖ ≤ r → a p t = 0)
    (p : Space × Space) (z y : Space) (hs : ‖p.1‖ + ‖p.2‖ + ‖z‖ ≤ r)
    (hx : y - (1 / 2 : ℝ) • (p.1 + p.2 + z) ∉ G ∨
      y + (1 / 2 : ℝ) • (p.1 + p.2 + z) ∉ G) :
    weylPairCutoffProductRemainder a χ p z y = 0 := by
  obtain ⟨x, hx, hx'⟩ : ∃ x, x ∉ G ∧
      (x = y - (1 / 2 : ℝ) • (p.1 + p.2 + z) ∨
        x = y + (1 / 2 : ℝ) • (p.1 + p.2 + z)) := by
    rcases hx with hx | hx
    · exact ⟨_, hx, Or.inl rfl⟩
    · exact ⟨_, hx, Or.inr rfl⟩
  have hdist := level_pair_comp_left_midpoints_near_endpoint p z y x hx'
  have hy : ‖y - x‖ ≤ r := by
    linarith only [hdist.1, hs, norm_nonneg p.1, norm_nonneg p.2, norm_nonneg z]
  rw [weylPairCutoffProductRemainder, hbuffer x hx p y hy,
    hbuffer x hx p _ (hdist.2.trans hs), zero_mul, zero_mul, sub_zero]

/-- Composing a transition amplitude with a scaled first-order drift
costs one power of the scale. It suffices to bound the drift increment
globally, since the shifted transition amplitude bounds the frequency
at which the drift itself is evaluated. -/
theorem norm_level_pair_scaled_drift_product_remainder_le
    {H K : ℝ} {a : Space × Space → Space → ℂ} {d : Space → Space → ℂ}
    {B C : Space × Space → ℝ} {D : Space → ℝ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hK : 0 ≤ K) (hD : ∀ z, 0 ≤ D z)
    (hB : ∀ p y, ‖a p y‖ ≤ B p)
    (haLip : ∀ p y y', ‖a p y - a p y'‖ ≤ H * C p * ‖y - y'‖)
    (haSupp : ∀ p y, a p y ≠ 0 → H * ‖y‖ ≤ K)
    (hd₀ : ∀ z, d z 0 = 0)
    (hdLip : ∀ z y y', ‖d z y - d z y'‖ ≤ H * D z * ‖y - y'‖)
    (p : Space × Space) (z y : Space) :
    ‖weylPairCutoffProductRemainder a d p z y‖ ≤
      H * D z * (C p * ‖z‖ * (K + (‖z‖ + ‖p.1 + p.2‖) / 2) +
        B p * ‖p.1 + p.2‖) / 2 := by
  let e := (1 / 2 : ℝ) • z
  let t := (1 / 2 : ℝ) • (p.1 + p.2)
  have hn (v : Space) : ‖(1 / 2 : ℝ) • v‖ = ‖v‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have he : ‖e‖ = ‖z‖ / 2 := hn z
  have ht : ‖t‖ = ‖p.1 + p.2‖ / 2 := hn _
  have hB₀ : 0 ≤ B p := (norm_nonneg _).trans (hB p y)
  have hd (v : Space) : ‖d z v‖ ≤ D z * (H * ‖v‖) := by
    simpa only [hd₀, sub_zero, mul_left_comm H (D z), mul_assoc] using hdLip z v 0
  have hinc : ‖d z (y - t) - d z y‖ ≤ H * D z * (‖p.1 + p.2‖ / 2) := by
    rw [← ht]
    simpa only [sub_sub_cancel_left, norm_neg] using hdLip z (y - t) y
  have ha : ‖a p (y + e) - a p y‖ ≤ H * C p * (‖z‖ / 2) := by
    rw [← he]
    simpa only [add_sub_cancel_left] using haLip p (y + e) y
  have hbase : 0 ≤ K + (‖z‖ + ‖p.1 + p.2‖) / 2 :=
    add_nonneg hK (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num))
  have hfirst : ‖a p (y + e) - a p y‖ * ‖d z (y - t)‖ ≤
      (H * C p * (‖z‖ / 2)) * (D z * (K + (‖z‖ + ‖p.1 + p.2‖) / 2)) := by
    by_cases hz : a p (y + e) - a p y = 0
    · rw [hz, norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans ha) (mul_nonneg (hD z) hbase)
    have hy : H * ‖y - t‖ ≤ K + (‖z‖ + ‖p.1 + p.2‖) / 2 := by
      have hye : H * ‖y‖ ≤ K + ‖z‖ / 2 := by
        by_cases h₀ : a p y = 0
        · have h₁ : a p (y + e) ≠ 0 := fun hh ↦ hz (by rw [hh, h₀, sub_self])
          have h₂ := mul_le_mul_of_nonneg_left (norm_sub_le (y + e) e) hH
          rw [add_sub_cancel_right, mul_add] at h₂
          have h₃ := mul_le_of_le_one_left (norm_nonneg e) hH₁
          linarith only [h₂, h₃, haSupp p (y + e) h₁, he]
        · linarith only [haSupp p y h₀, norm_nonneg z]
      have hb := mul_le_mul_of_nonneg_left (norm_sub_le y t) hH
      rw [mul_add] at hb
      have h₃ := mul_le_of_le_one_left (norm_nonneg t) hH₁
      linarith only [hb, hye, h₃, ht]
    exact mul_le_mul ha ((hd _).trans (mul_le_mul_of_nonneg_left hy (hD z)))
      (norm_nonneg _) ((norm_nonneg _).trans ha)
  change ‖a p (y + e) * d z (y - t) - a p y * d z y‖ ≤ _
  rw [show a p (y + e) * d z (y - t) - a p y * d z y =
    (a p (y + e) - a p y) * d z (y - t) + a p y * (d z (y - t) - d z y) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  refine (add_le_add hfirst (mul_le_mul (hB p y) hinc (norm_nonneg _) hB₀)).trans_eq ?_
  ring

/-- The exact common-midpoint formula for right composition with a scaled
drift of linear frequency growth. Compact scaled frequency support of the
left amplitude makes the full product absolutely integrable under a first
shift moment. -/
theorem weyl_pair_integral_comp_scaled_drift
    {μ ν τ : Measure Space} [SFinite μ] [SFinite ν] [SFinite τ]
    {a : Space × Space → Space → ℂ} {d : Space → Space → ℂ} {u : Space → ℂ}
    {H K U : ℝ} {B : Space × Space → ℝ} {D : Space → ℝ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hK : 0 ≤ K) (hD : ∀ z, 0 ≤ D z)
    (ha : Measurable (Function.uncurry a)) (hd : Measurable (Function.uncurry d))
    (hu : Measurable u) (hU : ∀ x, ‖u x‖ ≤ U)
    (hB : ∀ p y, ‖a p y‖ ≤ B p)
    (haSupp : ∀ p y, a p y ≠ 0 → H * ‖y‖ ≤ K)
    (hdGrowth : ∀ z y, ‖d z y‖ ≤ D z * (H * ‖y‖))
    (hI : Integrable (fun r : (Space × Space) × Space ↦
      B r.1 * D r.2 * (K + (‖r.2‖ + ‖r.1.1 + r.1.2‖) / 2)) ((μ.prod ν).prod τ))
    (x : Space) :
    let σ := (μ.prod ν).prod τ
    let s := fun r : (Space × Space) × Space ↦ r.1.1 + r.1.2 + r.2
    weylPairIntegral μ ν a (weylFourierOp τ d u) x =
      levelMidpointShiftIntegral σ s (fun r y ↦ a r.1 y * d r.2 y) u x +
        levelMidpointShiftIntegral σ s
          (fun r y ↦ weylPairCutoffProductRemainder a d r.1 r.2 y) u x := by
  intro σ s
  let e (r : (Space × Space) × Space) := (1 / 2 : ℝ) • r.2
  let t (r : (Space × Space) × Space) := (1 / 2 : ℝ) • (r.1.1 + r.1.2)
  let m (r : (Space × Space) × Space) := x - (1 / 2 : ℝ) • s r
  let shifted (r : (Space × Space) × Space) :=
    a r.1 (m r + e r) * d r.2 (m r - t r) * u (x - s r)
  let center (r : (Space × Space) × Space) := a r.1 (m r) * d r.2 (m r) * u (x - s r)
  have hs : Measurable s := (measurable_fst.fst.add measurable_fst.snd).add measurable_snd
  have hm : Measurable m := measurable_const.sub (hs.fun_const_smul _)
  have he : Measurable e := measurable_snd.fun_const_smul _
  have ht : Measurable t := (measurable_fst.fst.add measurable_fst.snd).fun_const_smul _
  have hU₀ := (norm_nonneg _).trans (hU 0)
  have hi {l r : ((Space × Space) × Space) → Space}
      (hl : Measurable l) (hr : Measurable r)
      (hnear : ∀ p, ‖r p - l p‖ ≤ (‖p.2‖ + ‖p.1.1 + p.1.2‖) / 2) :
      Integrable (fun p ↦ a p.1 (l p) * d p.2 (r p) * u (x - s p)) σ := by
    refine (hI.mul_const U).mono'
      (((ha.comp (measurable_fst.prodMk hl)).mul (hd.comp (measurable_snd.prodMk hr))).mul
        (hu.comp (measurable_const.sub hs))).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hB₀ : 0 ≤ B p.1 := (norm_nonneg _).trans (hB _ 0)
    by_cases hp : a p.1 (l p) = 0
    · simp only [hp, zero_mul, norm_zero]
      have hK₀ : 0 ≤ K + (‖p.2‖ + ‖p.1.1 + p.1.2‖) / 2 :=
        add_nonneg hK (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num))
      exact mul_nonneg (mul_nonneg (mul_nonneg hB₀ (hD _)) hK₀) hU₀
    · have hr' : H * ‖r p‖ ≤ K + (‖p.2‖ + ‖p.1.1 + p.1.2‖) / 2 := by
        have hb := mul_le_mul_of_nonneg_left (norm_add_le (r p - l p) (l p)) hH
        rw [sub_add_cancel, mul_add] at hb
        exact hb.trans ((add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) hH₁).trans (hnear p))
          (haSupp _ _ hp)).trans_eq (add_comm _ _))
      rw [norm_mul, norm_mul, mul_assoc (B p.1) (D p.2)]
      refine mul_le_mul (mul_le_mul (hB _ _)
        ((hdGrowth _ _).trans (mul_le_mul_of_nonneg_left hr' (hD _)))
        (norm_nonneg _) hB₀) (hU _) (norm_nonneg _) ?_
      have hK₀ := (mul_nonneg hH (norm_nonneg _)).trans hr'
      exact mul_nonneg hB₀ (mul_nonneg (hD _) hK₀)
  have hshift : Integrable shifted σ := hi (hm.add he) (hm.sub ht) fun p ↦ by
    have hdist : (m p - t p) - (m p + e p) = -(t p + e p) := by abel
    rw [hdist, norm_neg]
    refine (norm_add_le _ _).trans_eq ?_
    simp only [e, t, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hcenter : Integrable center σ := hi hm hm fun p ↦ by
    rw [sub_self, norm_zero]
    positivity
  have hdef : Integrable (fun r ↦ weylPairCutoffProductRemainder a d r.1 r.2 (m r) *
      u (x - s r)) σ := (hshift.sub hcenter).congr (.of_forall fun r ↦ by
        simp only [shifted, center, Pi.sub_apply, weylPairCutoffProductRemainder, e, t, sub_mul])
  change _ = (∫ r, center r ∂σ) + ∫ r,
    weylPairCutoffProductRemainder a d r.1 r.2 (m r) * u (x - s r) ∂σ
  rw [← integral_add hcenter hdef]
  trans ∫ r, shifted r ∂σ
  · rw [show σ = (μ.prod ν).prod τ from rfl, integral_prod _ hshift]
    unfold weylPairIntegral
    apply integral_congr_ae
    refine .of_forall fun p ↦ ?_
    unfold weylFourierOp
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    have he' : m (p, z) + e (p, z) = x - (1 / 2 : ℝ) • (p.1 + p.2) := by
      dsimp only [m, e, s]
      rw [smul_add]
      abel
    have ht' : m (p, z) - t (p, z) = x - (p.1 + p.2) - (1 / 2 : ℝ) • z := by
      dsimp only [m, t, s]
      rw [smul_add]
      have hh : (1 / 2 : ℝ) • (p.1 + p.2) + (1 / 2 : ℝ) • (p.1 + p.2) = p.1 + p.2 := by
        rw [← add_smul]
        norm_num
      calc
        _ = x - ((1 / 2 : ℝ) • (p.1 + p.2) + (1 / 2 : ℝ) • (p.1 + p.2)) -
          (1 / 2 : ℝ) • z := by abel
        _ = _ := by rw [hh]
    dsimp only
    rw [show shifted (p, z) = a p (m (p, z) + e (p, z)) *
      d z (m (p, z) - t (p, z)) * u (x - s (p, z)) from rfl, he', ht', mul_assoc]
    simp only [s, sub_add_eq_sub_sub]
  · apply integral_congr_ae
    exact .of_forall fun r ↦ by
      simp only [shifted, center, e, t, weylPairCutoffProductRemainder, sub_mul, add_sub_cancel]

/-- The scaled drift on the right of a transition term has the exact
midpoint principal product, an order-`H` annular defect, and a
separated defect bounded by higher drift and cutoff shift moments. -/
theorem exists_level_pair_scaled_drift_decomposition
    {μ ν τ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    {a : Space × Space → Space → ℂ} {χ : Space → Space → ℂ}
    {G : Set Space} {H ρ K : ℝ} {B C : Space × Space → ℝ} {D : Space → ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hK : 0 ≤ K) (hG : MeasurableSet G)
    (ha : Measurable (Function.uncurry a)) (hχ : Measurable (Function.uncurry χ))
    (hBm : Measurable B) (hCm : Measurable C) (hDm : Measurable D) (hD : ∀ z, 0 ≤ D z)
    (hB : ∀ p y, ‖a p y‖ ≤ B p) (hd₀ : ∀ z, χ z 0 = 0)
    (haLip : ∀ p y y', ‖a p y - a p y'‖ ≤ H * C p * ‖y - y'‖)
    (hχLip : ∀ z y y', ‖χ z y - χ z y'‖ ≤ H * D z * ‖y - y'‖)
    (haSupp : ∀ p y, a p y ≠ 0 → H * ‖y‖ ≤ K)
    (hbuffer : ∀ x ∉ G, ∀ p t, ‖t - x‖ ≤ ρ / H → a p t = 0)
    (hI : Integrable (fun r : (Space × Space) × Space ↦
      B r.1 * D r.2 * (K + (‖r.2‖ + ‖r.1.1 + r.1.2‖) / 2)) ((μ.prod ν).prod τ)) :
    let σ := (μ.prod ν).prod τ
    let s := fun r : (Space × Space) × Space ↦ r.1.1 + r.1.2 + r.2
    let size := fun r : (Space × Space) × Space ↦ ‖r.1.1‖ + ‖r.1.2‖ + ‖r.2‖
    let W := fun r : (Space × Space) × Space ↦
      D r.2 * (C r.1 * ‖r.2‖ * (K + (‖r.2‖ + ‖r.1.1 + r.1.2‖) / 2) +
        B r.1 * ‖r.1.1 + r.1.2‖) / 2
    Integrable W σ →
    ∃ R E : L² →L[ℂ] L², ‖R‖ ≤ H * ∫ r, W r ∂σ ∧
      (∀ n : ℕ, Integrable (fun r ↦ W r * size r ^ n) σ →
        ‖E‖ ≤ H * ((H / ρ) ^ n * ∫ r, W r * size r ^ n ∂σ)) ∧
      (∀ u : L², (R u + E u : L²) =ᵐ[volume] levelMidpointShiftIntegral σ s
        (fun r y ↦ weylPairCutoffProductRemainder a χ r.1 r.2 y) u) ∧
      (∀ u : L², (∃ U, ∀ y, ‖u y‖ ≤ U) →
        (fun x ↦ weylPairIntegral μ ν a (weylFourierOp τ χ u) x) =ᵐ[volume]
          fun x ↦ levelMidpointShiftIntegral σ s (fun r y ↦ a r.1 y * χ r.2 y) u x +
            (R u + E u : L²) x) ∧
      (∀ u g : L², g =ᵐ[volume] G.indicator (⇑u) → R u = R g) ∧
      (∀ u : L², (R u : L²) =ᵐ[volume] G.indicator (⇑(R u))) := by
  intro σ s size W hWi
  let d (r : (Space × Space) × Space) (y : Space) :=
    weylPairCutoffProductRemainder a χ r.1 r.2 y
  have hs : Measurable s := (measurable_fst.fst.add measurable_fst.snd).add measurable_snd
  have hsize : Measurable size :=
    (measurable_fst.fst.norm.add measurable_fst.snd.norm).add measurable_snd.norm
  have hjoin : Measurable (fun r : (Space × Space) × Space ↦ ‖r.1.1 + r.1.2‖) :=
    (measurable_fst.fst.add measurable_fst.snd).norm
  have hrad : Measurable (fun r : (Space × Space) × Space ↦
      K + (‖r.2‖ + ‖r.1.1 + r.1.2‖) / 2) :=
    measurable_const.add ((measurable_snd.norm.add hjoin).div_const _)
  have hW : Measurable W := ((hDm.comp measurable_snd).mul
    ((((hCm.comp measurable_fst).mul measurable_snd.norm).mul hrad).add
      ((hBm.comp measurable_fst).mul hjoin))).div_const _
  have hd : Measurable (Function.uncurry d) := by
    have hp : Measurable (fun r : ((Space × Space) × Space) × Space ↦ r.1.1) := measurable_fst.fst
    have hz : Measurable (fun r : ((Space × Space) × Space) × Space ↦ r.1.2) := measurable_fst.snd
    have hsum : Measurable (fun r : ((Space × Space) × Space) × Space ↦ r.1.1.1 + r.1.1.2) :=
      hp.fst.add hp.snd
    exact ((ha.comp (hp.prodMk (measurable_snd.add (hz.const_smul (1 / 2 : ℝ))))).mul
      (hχ.comp (hz.prodMk (measurable_snd.sub (hsum.const_smul (1 / 2 : ℝ)))))).sub
        ((ha.comp (hp.prodMk measurable_snd)).mul (hχ.comp (hz.prodMk measurable_snd)))
  have hbound (r y) : ‖d r y‖ ≤ H * W r :=
    (norm_level_pair_scaled_drift_product_remainder_le hH.le hH₁ hK hD hB haLip haSupp
      hd₀ hχLip r.1 r.2 y).trans_eq (by dsimp only [W]; ring)
  have hflat (r y) : size r ≤ ρ / H →
      (y - (1 / 2 : ℝ) • s r ∉ G ∨ y + (1 / 2 : ℝ) • s r ∉ G) → d r y = 0 :=
    weyl_pair_cutoff_product_remainder_eq_zero_of_left_buffer hbuffer r.1 r.2 y
  obtain ⟨R, E, hR, hE, hRE, hin, hout⟩ := exists_level_midpoint_annular_split
    hH hρ hG hs hsize (fun r ↦ by dsimp only [size]; positivity) hd
      (measurable_const.mul hW) (hWi.const_mul H) hbound hflat
  refine ⟨R, E, ?_, ?_, hRE, ?_, hin, hout⟩
  · simpa only [Pi.mul_apply, integral_const_mul] using hR
  · intro n hn
    have h := hE n (by simpa only [Pi.mul_apply, mul_assoc] using hn.const_mul H)
    simpa only [Pi.mul_apply, mul_assoc, integral_const_mul, mul_left_comm ((H / ρ) ^ n) H] using h
  · intro u hu
    obtain ⟨U, hU⟩ := hu
    filter_upwards [hRE u] with x hx
    rw [hx]
    have hgrowth (z y) : ‖χ z y‖ ≤ D z * (H * ‖y‖) := by
      simpa only [hd₀, sub_zero, mul_left_comm H (D z), mul_assoc] using hχLip z y 0
    exact weyl_pair_integral_comp_scaled_drift hH.le hH₁ hK hD ha hχ
      (Lp.stronglyMeasurable u).measurable hU hB haSupp hgrowth hI x

/-- A spatial Weyl factor applied to the right of a pair action contributes
a common-midpoint factor and a defect restricted to the enlarged annulus
up to a tail of arbitrary moment order. This applies to both insertion of
the gap cutoff and the scaled drift composition. -/
theorem exists_level_pair_right_product_decomposition
    {μ ν τ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    {a : Space × Space → Space → ℂ} {χ : Space → Space → ℂ}
    {G : Set Space} {H ρ D : ℝ} {B C : Space × Space → ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (hG : MeasurableSet G)
    (ha : Measurable (Function.uncurry a)) (hχ : Measurable (Function.uncurry χ))
    (hBm : Measurable B) (hCm : Measurable C) (hBi : Integrable B (μ.prod ν))
    (hB : ∀ p y, ‖a p y‖ ≤ B p) (hχD : ∀ z y, ‖χ z y‖ ≤ D)
    (haLip : ∀ p y y', ‖a p y - a p y'‖ ≤ H * C p * ‖y - y'‖)
    (hχLip : ∀ z y y', ‖χ z y - χ z y'‖ ≤ H * D * ‖y - y'‖)
    (hbuffer : ∀ x ∉ G, ∀ p t, ‖t - x‖ ≤ ρ / H → a p t = 0) :
    let σ := (μ.prod ν).prod τ
    let s := fun r : (Space × Space) × Space ↦ r.1.1 + r.1.2 + r.2
    let size := fun r : (Space × Space) × Space ↦ ‖r.1.1‖ + ‖r.1.2‖ + ‖r.2‖
    let W := fun r : (Space × Space) × Space ↦
      D * (C r.1 * ‖r.2‖ + B r.1 * ‖r.1.1 + r.1.2‖) / 2
    Integrable W σ →
    ∃ R E : L² →L[ℂ] L², ‖R‖ ≤ H * ∫ r, W r ∂σ ∧
      (∀ n : ℕ, Integrable (fun r ↦ W r * size r ^ n) σ →
        ‖E‖ ≤ H * ((H / ρ) ^ n * ∫ r, W r * size r ^ n ∂σ)) ∧
      (∀ u : L², (R u + E u : L²) =ᵐ[volume] levelMidpointShiftIntegral σ s
        (fun r y ↦ weylPairCutoffProductRemainder a χ r.1 r.2 y) u) ∧
      (∀ u : L², (∃ U, ∀ y, ‖u y‖ ≤ U) →
        (fun x ↦ weylPairIntegral μ ν a (weylFourierOp τ χ u) x) =ᵐ[volume]
          fun x ↦ levelMidpointShiftIntegral σ s (fun r y ↦ a r.1 y * χ r.2 y) u x +
            (R u + E u : L²) x) ∧
      (∀ u g : L², g =ᵐ[volume] G.indicator (⇑u) → R u = R g) ∧
      (∀ u : L², (R u : L²) =ᵐ[volume] G.indicator (⇑(R u))) := by
  intro σ s size W hWi
  let d (r : (Space × Space) × Space) (y : Space) :=
    weylPairCutoffProductRemainder a χ r.1 r.2 y
  have hs : Measurable s := (measurable_fst.fst.add measurable_fst.snd).add measurable_snd
  have hsize : Measurable size :=
    (measurable_fst.fst.norm.add measurable_fst.snd.norm).add measurable_snd.norm
  have hW : Measurable W := (measurable_const.mul (((hCm.comp measurable_fst).mul
    measurable_snd.norm).add ((hBm.comp measurable_fst).mul
      (measurable_fst.fst.add measurable_fst.snd).norm))).div_const _
  have hd : Measurable (Function.uncurry d) := by
    have hp : Measurable (fun r : ((Space × Space) × Space) × Space ↦ r.1.1) := measurable_fst.fst
    have hz : Measurable (fun r : ((Space × Space) × Space) × Space ↦ r.1.2) := measurable_fst.snd
    have hsum : Measurable (fun r : ((Space × Space) × Space) × Space ↦ r.1.1.1 + r.1.1.2) :=
      hp.fst.add hp.snd
    exact ((ha.comp (hp.prodMk (measurable_snd.add (hz.const_smul (1 / 2 : ℝ))))).mul
      (hχ.comp (hz.prodMk (measurable_snd.sub (hsum.const_smul (1 / 2 : ℝ)))))).sub
        ((ha.comp (hp.prodMk measurable_snd)).mul (hχ.comp (hz.prodMk measurable_snd)))
  have hbound (r y) : ‖d r y‖ ≤ H * W r :=
    (norm_weyl_pair_cutoff_product_remainder_le hB hχD haLip hχLip r.1 r.2 y).trans_eq (by
      dsimp only [W]
      ring)
  have hflat (r y) : size r ≤ ρ / H →
      (y - (1 / 2 : ℝ) • s r ∉ G ∨ y + (1 / 2 : ℝ) • s r ∉ G) → d r y = 0 :=
    weyl_pair_cutoff_product_remainder_eq_zero_of_left_buffer hbuffer r.1 r.2 y
  obtain ⟨R, E, hR, hE, hRE, hin, hout⟩ := exists_level_midpoint_annular_split
    hH hρ hG hs hsize (fun r ↦ by dsimp only [size]; positivity) hd
      (measurable_const.mul hW) (hWi.const_mul H) hbound hflat
  refine ⟨R, E, ?_, ?_, hRE, ?_, hin, hout⟩
  · simpa only [Pi.mul_apply, integral_const_mul] using hR
  · intro n hn
    have h := hE n (by simpa only [Pi.mul_apply, mul_assoc] using hn.const_mul H)
    simpa only [Pi.mul_apply, mul_assoc, integral_const_mul, mul_left_comm ((H / ρ) ^ n) H] using h
  · intro u hu
    obtain ⟨U, hU⟩ := hu
    filter_upwards [hRE u] with x hx
    rw [hx]
    exact weyl_pair_integral_comp_cutoff ha hχ (Lp.stronglyMeasurable u).measurable hBi hB hχD hU x

private theorem level_gap_Lp_eq_of_schwartz_pairing {u v : L²}
    (h : ∀ w : SchwartzMap Space ℂ,
      (∫ x, u x * star (w x)) = ∫ x, v x * star (w x)) : u = v := by
  have hd : DenseRange (fun w : SchwartzMap Space ℂ ↦ w.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  apply ext_inner_left ℂ
  have he : (fun z : L² ↦ inner ℂ z u) = fun z : L² ↦ inner ℂ z v := by
    apply hd.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    funext w
    simp only [Function.comp_apply, id_eq, L2.inner_def, RCLike.inner_apply']
    have hw := w.coeFn_toLp (p := 2) two_ne_zero (volume : Measure Space)
    calc
      _ = ∫ x, u x * star (w x) := integral_congr_ae (hw.mono fun x hx ↦ by rw [hx]; exact mul_comm _ _)
      _ = ∫ x, v x * star (w x) := h w
      _ = _ := integral_congr_ae (hw.mono fun x hx ↦ by rw [hx]; exact mul_comm _ _)
  exact congrFun he

/-- Inserting the gap cutoff into a leading pair action gives its bounded
operator applied to the cutoff input. The equality is tested on the
Schwartz core, where the common-midpoint product is identified by the
reconstructed plateau. The insertion errors have both annular endpoints,
up to the separated tail. -/
theorem exists_level_pair_operator_gap_insertion
    {μ ν τ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    {a : Space × Space → Space → ℂ} {χ : Space → Space → ℂ}
    {G : Set Space} {H ρ D : ℝ} {B C : Space × Space → ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (hG : MeasurableSet G)
    (ha : Measurable (Function.uncurry a)) (hχ : Measurable (Function.uncurry χ))
    (hBm : Measurable B) (hCm : Measurable C) (hBi : Integrable B (μ.prod ν))
    (hB : ∀ p y, ‖a p y‖ ≤ B p) (hχD : ∀ z y, ‖χ z y‖ ≤ D)
    (haLip : ∀ p y y', ‖a p y - a p y'‖ ≤ H * C p * ‖y - y'‖)
    (hχLip : ∀ z y y', ‖χ z y - χ z y'‖ ≤ H * D * ‖y - y'‖)
    (hbuffer : ∀ x ∉ G, ∀ p t, ‖t - x‖ ≤ ρ / H → a p t = 0)
    (hχone : ∀ y η, weylPairShiftSymbol μ ν a y η ≠ 0 → weylShiftSymbol τ χ y η = 1) :
    let σ := (μ.prod ν).prod τ
    let size := fun r : (Space × Space) × Space ↦ ‖r.1.1‖ + ‖r.1.2‖ + ‖r.2‖
    let W := fun r : (Space × Space) × Space ↦
      D * (C r.1 * ‖r.2‖ + B r.1 * ‖r.1.1 + r.1.2‖) / 2
    Integrable W σ →
    ∃ A R E : L² →L[ℂ] L², ‖A‖ ≤ (∫ p, B p ∂(μ.prod ν)) ∧
      ‖R‖ ≤ H * ∫ r, W r ∂σ ∧
      (∀ n : ℕ, Integrable (fun r ↦ W r * size r ^ n) σ →
        ‖E‖ ≤ H * ((H / ρ) ^ n * ∫ r, W r * size r ^ n ∂σ)) ∧
      (∀ u g : L², g =ᵐ[volume] G.indicator (⇑u) → R u = R g) ∧
      (∀ (v : SchwartzMap Space ℂ) (u z : L²),
        u =ᵐ[volume] (v : Space → ℂ) → z =ᵐ[volume] weylFourierOp τ χ v →
        weylPairIntegral μ ν a v =ᵐ[volume] (A z - (R u + E u) : L²)) := by
  intro σ size W hWi
  obtain ⟨R, E, hR, hE, hRE, _, hIn, _⟩ :=
    exists_level_pair_right_product_decomposition hH hρ hG ha hχ hBm hCm hBi
      hB hχD haLip hχLip hbuffer hWi
  obtain ⟨A, hA, hAn⟩ := exists_weyl_pair_integral_clm ha hBm hBi hB
  refine ⟨A, R, E, hAn, hR, hE, hIn, ?_⟩
  intro v u z hu hz
  have hχv : Measurable (weylFourierOp τ χ v) := by
    have hm : Measurable (fun t : Space × Space ↦ (t.2, t.1 - (1 / 2 : ℝ) • t.2)) := by fun_prop
    have hs : Measurable (fun t : Space × Space ↦ t.1 - t.2) := measurable_fst.sub measurable_snd
    exact ((hχ.comp hm).mul (v.continuous.measurable.comp hs)).stronglyMeasurable.integral_prod_right'.measurable
  have hAz := (hA z).trans (weyl_pair_integral_congr_ae
    (Lp.stronglyMeasurable z).measurable hχv hz)
  have hd := (hRE u).trans (level_midpoint_shift_integral_congr_ae (σ := σ)
    ((measurable_fst.fst.add measurable_fst.snd).add measurable_snd)
    (Lp.stronglyMeasurable u).measurable v.continuous.measurable hu)
  have hv := (hA u).trans (weyl_pair_integral_congr_ae
    (Lp.stronglyMeasurable u).measurable v.continuous.measurable hu)
  suffices he : A u = A z - (R u + E u) by
    rw [he] at hv
    exact hv.symm
  apply level_gap_Lp_eq_of_schwartz_pairing
  intro w
  have h := integral_weyl_pair_comp_cutoff_sub_defect ha hχ hBi hB hχD hχone v w
  calc
    _ = ∫ x, weylPairIntegral μ ν a v x * star (w x) :=
      integral_congr_ae (hv.mono fun x hx ↦ by rw [hx])
    _ = _ := h.symm.trans (integral_congr_ae (by
      filter_upwards [hAz, hd, Lp.coeFn_sub (A z) (R u + E u)] with x hAzx hdx hx
      rw [hx, Pi.sub_apply, hAzx, hdx]
      rfl))

/-- The scalar Weyl Poisson amplitude divided by the semiclassical scale. -/
@[expose] noncomputable def levelScaledWeylPoissonAmplitude (H : ℝ)
    (q f : Space → Space → ℂ) (p : Space × Space) (y : Space) : ℂ :=
  (H : ℂ)⁻¹ * (weylPairPoissonAmplitude q f p y / Complex.I)

/-- A bounded frequency window on the cutoff suffices for a uniform
principal commutator bound with a differential factor. Only the values
and derivatives of the differential factor inside the window enter. -/
theorem norm_levelScaledWeylPoissonAmplitude_le_of_frequency_window
    {H K Q F : ℝ} {q f : Space → Space → ℂ}
    (hH : 0 < H) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (hq : ∀ z y, H * ‖y‖ > K → q z y = 0)
    (hq₀ : ∀ z y, ‖q z y‖ ≤ Q) (hq₁ : ∀ z y, ‖fderiv ℝ (q z) y‖ ≤ Q * H)
    (hf₀ : ∀ z y, H * ‖y‖ ≤ K → ‖f z y‖ ≤ F)
    (hf₁ : ∀ z y, H * ‖y‖ ≤ K → ‖fderiv ℝ (f z) y‖ ≤ F * H)
    (p : Space × Space) (y : Space) :
    ‖levelScaledWeylPoissonAmplitude H q f p y‖ ≤ Q * F * (‖p.1‖ + ‖p.2‖) := by
  by_cases hy : H * ‖y‖ ≤ K
  · rw [levelScaledWeylPoissonAmplitude, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hH.le, norm_div, Complex.norm_I, div_one, weylPairPoissonAmplitude]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hH.le)).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul]
    have h₁ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (q p.1) y) p.2).trans
      (mul_le_mul_of_nonneg_right (hq₁ _ _) (norm_nonneg _))
    have h₂ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (f p.2) y) p.1).trans
      (mul_le_mul_of_nonneg_right (hf₁ _ _ hy) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul h₁ (hf₀ _ _ hy) (norm_nonneg _) (by positivity))
      (mul_le_mul (hq₀ _ _) h₂ (norm_nonneg _) hQ)) (inv_nonneg.mpr hH.le)).trans_eq ?_
    field_simp
    ring
  · have hy' := lt_of_not_ge hy
    have hd : fderiv ℝ (q p.1) y = 0 := by
      have he : q p.1 =ᶠ[nhds y] fun _ ↦ 0 := by
        have ho : IsOpen {t : Space | K < H * ‖t‖} :=
          isOpen_lt continuous_const (continuous_const.mul continuous_norm)
        filter_upwards [ho.mem_nhds hy'] with t ht
        exact hq _ _ ht
      rw [he.fderiv_eq]
      exact (hasFDerivAt_const (𝕜 := ℝ) (x := y) (0 : ℂ)).fderiv
    rw [levelScaledWeylPoissonAmplitude, weylPairPoissonAmplitude, hq _ _ hy', hd]
    have hz : (0 : Space →L[ℝ] ℂ) p.2 = 0 := rfl
    simp only [hz, zero_mul, mul_zero, sub_self, zero_div, norm_zero]
    exact mul_nonneg (mul_nonneg hQ hF) (add_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem measurable_levelScaledWeylPoissonAmplitude
    {H Q F : ℝ} {q f : Space → Space → ℂ}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f) :
    Measurable (Function.uncurry (levelScaledWeylPoissonAmplitude H q f)) := by
  have h₁ : Measurable (fun z : (Space × Space) × Space ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h₂ : Measurable (fun z : (Space × Space) × Space ↦ (z.1.2, z.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have happ : Measurable (fun a : (Space →L[ℝ] ℂ) × Space ↦ a.1 a.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have hq' := happ.comp ((hq.measurable_fderiv.comp h₁).prodMk measurable_fst.snd)
  have hf' := happ.comp ((hf.measurable_fderiv.comp h₂).prodMk measurable_fst.fst)
  exact measurable_const.mul (((hq'.mul (measurable_const.mul (hf.measurable.comp h₂))).sub
    ((measurable_const.mul (hq.measurable.comp h₁)).mul hf')).div_const _)

/-- When either endpoint has a flat cutoff neighborhood, the scaled cubic
defect also vanishes for short shifts. This uses cancellation of both the
exact commutator and its Poisson amplitude on the same plateau. -/
theorem scaled_weyl_commutator_cubic_defect_eq_zero_of_flat_endpoints
    {H r : ℝ} {q f : Space → Space → ℂ} {p : Space × Space} {y : Space}
    (hr : 0 < r) (hs : ‖p.1‖ + ‖p.2‖ ≤ r)
    (hflat : ∃ x c, (x = y - (1 / 2 : ℝ) • (p.1 + p.2) ∨
      x = y + (1 / 2 : ℝ) • (p.1 + p.2)) ∧
      ∀ z t, ‖t - x‖ ≤ r → q z t = if z = 0 then c else 0) :
    (H : ℂ)⁻¹ * (weylPairCommutatorAmplitude q f p y -
      weylPairPoissonAmplitude q f p y / Complex.I) = 0 := by
  obtain ⟨x, c, hx, hflat⟩ := hflat
  have hdist := (level_pair_comp_left_midpoints_near_endpoint p 0 y x (by
    simpa only [add_zero] using hx)).1
  rw [norm_zero, add_zero] at hdist
  have hy : ‖y - x‖ < r := by linarith only [hdist, hs, hr]
  have hq := hflat p.1 y hy.le
  have hd : fderiv ℝ (q p.1) y = 0 := by
    have he : q p.1 =ᶠ[nhds y] fun _ ↦ if p.1 = 0 then c else 0 := by
      have hopen : IsOpen {t : Space | ‖t - x‖ < r} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      filter_upwards [hopen.mem_nhds hy] with t ht
      exact hflat _ _ (le_of_lt ht)
    rw [he.fderiv_eq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (x := y) (if p.1 = 0 then c else 0)).fderiv
  have hcomm := weyl_pair_commutator_amplitude_eq_zero_of_flat_endpoints (f := f) hs
    ⟨x, c, hx, fun t ht ↦ hflat p.1 t ht⟩
  rw [hcomm, weylPairPoissonAmplitude, hd, hq]
  by_cases hp : p.1 = 0
  · simp [hp]
  · simp [hp]

/-- The divided scalar commutator on a bounded semiclassical spatial factor
has a bounded principal operator and a localized cubic Taylor error. The
annular error retains two powers of the scale after division, and its tail
gains any additional available absolute shift moment. -/
theorem exists_level_scaled_weyl_commutator_decomposition
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {G : Set Space} {H ρ Q F : ℝ} {q f : Space → Space → ℂ} {M : Space × Space → ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (hG : MeasurableSet G)
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (hq₃ : ∀ z, ContDiff ℝ 3 (q z)) (hf₃ : ∀ z, ContDiff ℝ 3 (f z))
    (hflat : ∀ x ∉ G, ∃ c : ℂ,
      ∀ z t, ‖t - x‖ ≤ ρ / H → q z t = if z = 0 then c else 0)
    (hMm : Measurable M) (hMi : Integrable M (μ.prod ν))
    (hM : ∀ p y, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖deriv (deriv (deriv (fun u : ℝ ↦
        q p.1 (y + (u / 2) • p.2) * f p.2 (y - (u / 2) • p.1)))) t‖ ≤
          H ^ 3 * M p)
    (h₁ : Integrable (fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖) (μ.prod ν)) :
    let size := fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖
    ∃ A R E : L² →L[ℂ] L²,
      ‖A‖ ≤ Q * F * (∫ p, size p ∂(μ.prod ν)) ∧
      ‖R‖ ≤ H ^ 2 / 3 * (∫ p, M p ∂(μ.prod ν)) ∧
      (∀ n : ℕ, Integrable (fun p ↦ M p * size p ^ n) (μ.prod ν) →
        ‖E‖ ≤ H ^ 2 / 3 * ((H / ρ) ^ n * ∫ p, M p * size p ^ n ∂(μ.prod ν))) ∧
      (∀ u : L², A u =ᵐ[volume] weylPairIntegral μ ν (levelScaledWeylPoissonAmplitude H q f) u) ∧
      (∀ (u : L²) (v : Space → ℂ), Measurable v → (∃ U, ∀ y, ‖v y‖ ≤ U) →
        u =ᵐ[volume] v →
        (fun x ↦ (H : ℂ)⁻¹ * (weylFourierOp μ q (weylFourierOp ν f v) x -
          weylFourierOp ν f (weylFourierOp μ q v) x)) =ᵐ[volume] (A u + (R u + E u) : L²)) ∧
      (∀ u g : L², g =ᵐ[volume] G.indicator (⇑u) → R u = R g) ∧
      (∀ u : L², (R u : L²) =ᵐ[volume] G.indicator (⇑(R u))) := by
  intro size
  let a := levelScaledWeylPoissonAmplitude H q f
  let d := fun p y ↦ (H : ℂ)⁻¹ * (weylPairCommutatorAmplitude q f p y -
    weylPairPoissonAmplitude q f p y / Complex.I)
  let s := fun p : Space × Space ↦ p.1 + p.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hsize : Measurable size := measurable_fst.norm.add measurable_snd.norm
  have ham : Measurable (Function.uncurry a) := measurable_levelScaledWeylPoissonAmplitude hq hf
  have hnH : ‖(H : ℂ)⁻¹‖ = H⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le]
  have ha (p y) : ‖a p y‖ ≤ Q * F * size p := by
    dsimp only [a, levelScaledWeylPoissonAmplitude]
    rw [norm_mul, hnH]
    refine (mul_le_mul_of_nonneg_left (norm_weyl_pair_poisson_div_le hq hf hH.le p y)
      (inv_nonneg.mpr hH.le)).trans_eq ?_
    change H⁻¹ * (Q * F * H * size p) = _
    field_simp
  have hdm : Measurable (Function.uncurry d) := by
    have hq' (c : ℝ) : Measurable
        (fun r : (Space × Space) × Space ↦ q r.1.1 (r.2 + c • r.1.2)) :=
      hq.measurable.comp (measurable_fst.fst.prodMk
        (measurable_snd.add (measurable_fst.snd.const_smul c)))
    have hf' (c : ℝ) : Measurable
        (fun r : (Space × Space) × Space ↦ f r.1.2 (r.2 + c • r.1.1)) :=
      hf.measurable.comp (measurable_fst.snd.prodMk
        (measurable_snd.add (measurable_fst.fst.const_smul c)))
    have hc := ((hq' (1 / 2)).mul (hf' (-(1 / 2)))).sub
      ((hf' (1 / 2)).mul (hq' (-(1 / 2))))
    have h := ((measurable_const (a := (H : ℂ)⁻¹)).mul hc).sub ham
    convert h using 1
    funext r
    simp only [d, a, Function.uncurry, Pi.sub_apply, Pi.mul_apply,
      weylPairCommutatorAmplitude, weylComposeAmplitude, neg_smul, ← sub_eq_add_neg,
      levelScaledWeylPoissonAmplitude, mul_sub]
  have hd (p y) : ‖d p y‖ ≤ H ^ 2 / 3 * M p := by
    dsimp only [d]
    rw [norm_mul, hnH]
    refine (mul_le_mul_of_nonneg_left (norm_weyl_pair_commutator_sub_poisson_le_third p y
      (hq₃ _) (hf₃ _) (hM p y)) (inv_nonneg.mpr hH.le)).trans_eq ?_
    field_simp
  have hzero p y (hsmall : size p ≤ ρ / H)
      (he : y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G) : d p y = 0 := by
    apply scaled_weyl_commutator_cubic_defect_eq_zero_of_flat_endpoints (div_pos hρ hH) hsmall
    rcases he with he | he
    · obtain ⟨c, hc⟩ := hflat _ he
      exact ⟨_, c, Or.inl rfl, hc⟩
    · obtain ⟨c, hc⟩ := hflat _ he
      exact ⟨_, c, Or.inr rfl, hc⟩
  obtain ⟨A, hA, hAn⟩ := exists_weyl_pair_integral_clm ham
    (measurable_const.mul hsize) (h₁.const_mul _) ha
  obtain ⟨R, E, hR, hE, hRE, hIn, hOut⟩ := exists_level_midpoint_annular_split
    hH hρ hG hs hsize (fun p ↦ add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
    hdm (measurable_const.mul hMm) (hMi.const_mul _) hd hzero
  refine ⟨A, R, E, ?_, ?_, ?_, hA, ?_, hIn, hOut⟩
  · simpa only [Pi.mul_apply, integral_const_mul] using hAn
  · simpa only [Pi.mul_apply, integral_const_mul] using hR
  · intro n hn
    have h := hE n (by simpa only [Pi.mul_apply, mul_assoc] using hn.const_mul (H ^ 2 / 3))
    simpa only [Pi.mul_apply, mul_assoc, integral_const_mul, mul_left_comm ((H / ρ) ^ n) (H ^ 2 / 3)] using h
  · intro u v hv hV huv
    obtain ⟨U, hU⟩ := hV
    have hu := (Lp.stronglyMeasurable u).measurable
    have hAv := (hA u).trans (weyl_pair_integral_congr_ae hu hv huv)
    have hRv := (hRE u).trans (level_midpoint_shift_integral_congr_ae (σ := μ.prod ν)
      hs hu hv huv)
    have hint {b : Space × Space → Space → ℂ} {D : Space × Space → ℝ}
        (hb : Measurable (Function.uncurry b)) (hDi : Integrable D (μ.prod ν))
        (hD : ∀ p y, ‖b p y‖ ≤ D p) (x : Space) :
        Integrable (fun p ↦ b p (x - (1 / 2 : ℝ) • s p) * v (x - s p)) (μ.prod ν) := by
      have h₀ : Measurable (fun p ↦ x - s p) := measurable_const.sub hs
      have hm : Measurable (fun p ↦ x - (1 / 2 : ℝ) • s p) :=
        measurable_const.sub (hs.fun_const_smul (1 / 2 : ℝ))
      refine (hDi.mul_const U).mono'
        ((hb.comp (measurable_id.prodMk hm)).mul (hv.comp h₀)).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hD _ _) (hU _) (norm_nonneg _) ((norm_nonneg _).trans (hD p 0))
    filter_upwards [hAv, hRv, Lp.coeFn_add (A u) (R u + E u)] with x hAx hRx hx
    rw [weyl_fourier_commutator_eq_pairIntegral hq.measurable hf.measurable hv hq.norm_le
      hf.norm_le hU, hx, Pi.add_apply, hAx, hRx]
    simp only [weylPairIntegral, levelMidpointShiftIntegral, ← integral_const_mul]
    rw [← integral_add (hint ham (h₁.const_mul _) ha x) (hint hdm (hMi.const_mul _) hd x)]
    apply integral_congr_ae
    refine .of_forall fun p ↦ ?_
    dsimp only [a, d, s, levelScaledWeylPoissonAmplitude]
    ring

/-- At the edge of the enlarged annulus, a plateau with twice the
separation radius leaves a buffer for the scaled Poisson amplitude. -/
theorem levelScaledWeylPoissonAmplitude_eq_zero_of_plateau_buffer
    {H r : ℝ} {q f : Space → Space → ℂ} {x y : Space}
    (hr : 0 < r) (hy : ‖y - x‖ ≤ r)
    (hflat : ∃ c : ℂ, ∀ z t, ‖t - x‖ ≤ 2 * r → q z t = if z = 0 then c else 0)
    (p : Space × Space) :
    levelScaledWeylPoissonAmplitude H q f p y = 0 := by
  obtain ⟨c, hc⟩ := hflat
  have hy' : ‖y - x‖ < 2 * r := by linarith only [hy, hr]
  have he : q p.1 =ᶠ[nhds y] fun _ ↦ if p.1 = 0 then c else 0 := by
    have hopen : IsOpen {t : Space | ‖t - x‖ < 2 * r} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    filter_upwards [hopen.mem_nhds hy'] with t ht
    exact hc _ _ (le_of_lt ht)
  have hd : fderiv ℝ (q p.1) y = 0 := by
    rw [he.fderiv_eq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (x := y) (if p.1 = 0 then c else 0)).fderiv
  rw [levelScaledWeylPoissonAmplitude, weylPairPoissonAmplitude, hd, hc _ _ hy'.le]
  by_cases hp : p.1 = 0
  · simp [hp]
  · simp [hp]

/-- Assemble the cubic Taylor and spatial gap insertion terms for a
bounded semiclassical factor. The equality holds in Fourier `L²` on
Schwartz data, with the remainder acting on the enlarged annulus. -/
theorem exists_level_scaled_weyl_commutator_with_gap
    {μ ν τ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    {G : Set Space} {H ρ Q F D : ℝ} {q f χ : Space → Space → ℂ} {M : Space × Space → ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hG : MeasurableSet G)
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (hq₃ : ∀ z, ContDiff ℝ 3 (q z)) (hf₃ : ∀ z, ContDiff ℝ 3 (f z))
    (hflat : ∀ x ∉ G, ∃ c : ℂ,
      ∀ z t, ‖t - x‖ ≤ 2 * (ρ / H) → q z t = if z = 0 then c else 0)
    (hMm : Measurable M) (hMi : Integrable M (μ.prod ν))
    (hM : ∀ p y, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖deriv (deriv (deriv (fun u : ℝ ↦
        q p.1 (y + (u / 2) • p.2) * f p.2 (y - (u / 2) • p.1)))) t‖ ≤ H ^ 3 * M p)
    (hχ : Measurable (Function.uncurry χ)) (hχD : ∀ z y, ‖χ z y‖ ≤ D)
    (hχLip : ∀ z y y', ‖χ z y - χ z y'‖ ≤ H * D * ‖y - y'‖)
    (hχone : ∀ y η, weylPairShiftSymbol μ ν (levelScaledWeylPoissonAmplitude H q f) y η ≠ 0 →
      weylShiftSymbol τ χ y η = 1) :
    let σ := (μ.prod ν).prod τ
    let size := fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖
    let W := fun r : (Space × Space) × Space ↦
      D * ((2 * Q * F * size r.1) * ‖r.2‖ + (Q * F * size r.1) * ‖r.1.1 + r.1.2‖) / 2
    Integrable size (μ.prod ν) → Integrable W σ →
    ∃ A R E : L² →L[ℂ] L²,
      ‖A‖ ≤ Q * F * ∫ p, size p ∂(μ.prod ν) ∧
      ‖R‖ ≤ H * ((∫ p, M p ∂(μ.prod ν)) / 3 + ∫ r, W r ∂σ) ∧
      (∀ n : ℕ, Integrable (fun p ↦ M p * size p ^ n) (μ.prod ν) →
        Integrable (fun r : (Space × Space) × Space ↦ W r * (size r.1 + ‖r.2‖) ^ n) σ →
        ‖E‖ ≤ H ^ 2 / 3 * ((H / ρ) ^ n * ∫ p, M p * size p ^ n ∂(μ.prod ν)) +
          H * ((H / ρ) ^ n * ∫ r, W r * (size r.1 + ‖r.2‖) ^ n ∂σ)) ∧
      (∀ (v : SchwartzMap Space ℂ) (u z g : L²),
        u =ᵐ[volume] (v : Space → ℂ) → z =ᵐ[volume] weylFourierOp τ χ v →
        g =ᵐ[volume] G.indicator (⇑u) →
        (fun x ↦ (H : ℂ)⁻¹ * (weylFourierOp μ q (weylFourierOp ν f v) x -
          weylFourierOp ν f (weylFourierOp μ q v) x)) =ᵐ[volume] (A z + R g + E u : L²)) := by
  intro σ size W hsize hW
  let a := levelScaledWeylPoissonAmplitude H q f
  have hs : Measurable size := measurable_fst.norm.add measurable_snd.norm
  have ham := measurable_levelScaledWeylPoissonAmplitude hq hf
  have ha (p y) : ‖a p y‖ ≤ Q * F * size p := by
    dsimp only [a, levelScaledWeylPoissonAmplitude]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le]
    refine (mul_le_mul_of_nonneg_left (norm_weyl_pair_poisson_div_le hq hf hH.le p y)
      (inv_nonneg.mpr hH.le)).trans_eq ?_
    change H⁻¹ * (Q * F * H * size p) = _
    field_simp
  have haLip (p y y') : ‖a p y - a p y'‖ ≤ H * (2 * Q * F * size p) * ‖y - y'‖ :=
    norm_weyl_pair_scaled_poisson_increment_le hH hq hf p y y'
  have haBuff (x : Space) (hx : x ∉ G) (p t) (ht : ‖t - x‖ ≤ ρ / H) : a p t = 0 :=
    levelScaledWeylPoissonAmplitude_eq_zero_of_plateau_buffer (div_pos hρ hH) ht (hflat x hx) p
  have hsmallFlat (x : Space) (hx : x ∉ G) : ∃ c : ℂ,
      ∀ z t, ‖t - x‖ ≤ ρ / H → q z t = if z = 0 then c else 0 := by
    obtain ⟨c, hc⟩ := hflat x hx
    exact ⟨c, fun z t ht ↦ hc z t (ht.trans (by linarith only [div_pos hρ hH]))⟩
  obtain ⟨P, R₁, E₁, _, hR₁, hE₁, hP, hC, hIn₁, _⟩ :=
    exists_level_scaled_weyl_commutator_decomposition hH hρ hG hq hf hq₃ hf₃
      hsmallFlat hMm hMi hM hsize
  obtain ⟨A, R₂, E₂, hA, hR₂, hE₂, hIn₂, hχP⟩ := exists_level_pair_operator_gap_insertion
    hH hρ hG ham hχ (measurable_const.mul hs) (measurable_const.mul hs)
    (hsize.const_mul _) ha hχD haLip hχLip haBuff hχone hW
  refine ⟨A, R₁ - R₂, E₁ - E₂, ?_, ?_, ?_, ?_⟩
  · simpa only [Pi.mul_apply, integral_const_mul] using hA
  · refine (norm_sub_le _ _).trans ((add_le_add hR₁ hR₂).trans ?_)
    have hM₀ : 0 ≤ ∫ p, M p ∂(μ.prod ν) := integral_nonneg fun p ↦
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hM p 0 0 (by norm_num))) (pow_pos hH 3)
    have hH₂ : H ^ 2 ≤ H := by
      rw [pow_two]
      exact mul_le_of_le_one_right hH.le hH₁
    calc
      _ ≤ H / 3 * (∫ p, M p ∂(μ.prod ν)) + H * ∫ r, W r ∂σ :=
        add_le_add_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hH₂ (by norm_num : (0 : ℝ) ≤ 3)) hM₀) _
      _ = _ := by ring
  · intro n hn hWn
    exact (norm_sub_le _ _).trans (add_le_add (hE₁ n hn) (hE₂ n hWn))
  · intro v u z g hu hz hg
    have hComm := hC u v v.continuous.measurable
      ⟨SchwartzMap.seminorm ℝ 0 0 v, v.norm_le_seminorm ℝ⟩ hu
    have hPa := (hP u).trans (weyl_pair_integral_congr_ae
      (Lp.stronglyMeasurable u).measurable v.continuous.measurable hu)
    have he : P u = A z - (R₂ u + E₂ u) := Lp.ext (hPa.trans (hχP v u z hu hz))
    calc
      _ =ᵐ[volume] (P u + (R₁ u + E₁ u) : L²) := hComm
      _ =ᵐ[volume] (A z + (R₁ - R₂) g + (E₁ - E₂) u : L²) := by
        rw [he, hIn₁ u g hg, hIn₂ u g hg]
        have heq : A z - (R₂ g + E₂ u) + (R₁ g + E₁ u) =
            A z + (R₁ - R₂) g + (E₁ - E₂) u := by
          change A z - (R₂ g + E₂ u) + (R₁ g + E₁ u) =
            A z + (R₁ g - R₂ g) + (E₁ u - E₂ u)
          abel
        rw [heq]

/-- The scaled third-order expansion also applies to spatial factors of
positive order. The norm here is taken after subtracting the principal
action, so the bound keeps the cubic gain across the full frequency range. -/
theorem scaled_weyl_fourier_commutator_sub_poisson_bound
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ} {H j k : ℝ} {M : Space × Space → ℝ}
    (hH : 0 < H) (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hμ : Integrable (weylPairMoment 0 (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment 0 (j + k - 2)) ν)
    (hv : Continuous v) (hvc : HasCompactSupport v)
    (hq₃ : ∀ z, ContDiff ℝ 3 (q z)) (hf₃ : ∀ z, ContDiff ℝ 3 (f z))
    (hMi : Integrable M (μ.prod ν))
    (hM : ∀ p y, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖deriv (deriv (deriv (fun u : ℝ ↦
        q p.1 (y + (u / 2) • p.2) * f p.2 (y - (u / 2) • p.1)))) t‖ ≤
          H ^ 3 * M p) :
    ∀ᵐ x ∂(volume : Measure Space),
      ‖(H : ℂ)⁻¹ * (weylFourierOp μ q (weylFourierOp ν f v) x -
        weylFourierOp ν f (weylFourierOp μ q v) x) -
        weylPairIntegral μ ν (levelScaledWeylPoissonAmplitude H q f) v x‖ ≤
      (H ^ 2 / 3) * ∫ p : Space × Space, M p * ‖v (x - (p.1 + p.2))‖ ∂(μ.prod ν) := by
  obtain ⟨he, hb⟩ := weyl_fourier_commutator_third_order_remainder
    hq hf hj hk hμ hν hv hvc hq₃ hf₃ (hMi.const_mul (H ^ 3)) hM
  have hprincipal (x : Space) :
      weylPairIntegral μ ν (levelScaledWeylPoissonAmplitude H q f) v x =
        (H : ℂ)⁻¹ * weylPairIntegral μ ν
          (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I) v x := by
    simp only [weylPairIntegral, levelScaledWeylPoissonAmplitude, mul_assoc, integral_const_mul]
  filter_upwards [hb] with x hx
  rw [he x, hprincipal x, mul_add, add_sub_cancel_left, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hH.le]
  refine (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hH.le)).trans_eq ?_
  simp only [show ∀ p : Space × Space,
      H ^ 3 * M p / 3 * ‖v (x - (p.1 + p.2))‖ =
        (H ^ 3 / 3) * (M p * ‖v (x - (p.1 + p.2))‖) from fun p ↦ by ring,
    integral_const_mul]
  field_simp

/-- Taking twice the desired tail order absorbs half-scale growth of the
absolute shift moments. -/
theorem level_gap_tail_norm_le_of_half_scale_moment
    {E : L² →L[ℂ] L²} {H ρ W C : ℝ} (hH : 0 < H) (hρ : 0 < ρ)
    (n : ℕ) (hm : W ≤ C * H⁻¹ ^ n)
    (he : ‖E‖ ≤ (H / ρ) ^ (2 * n) * W) :
    ‖E‖ ≤ (C / ρ ^ (2 * n)) * H ^ n := by
  refine he.trans ((mul_le_mul_of_nonneg_left hm (pow_nonneg (div_nonneg hH.le hρ.le) _)).trans_eq ?_)
  have hp : H ^ (2 * n) = H ^ n * H ^ n := by rw [two_mul, pow_add]
  rw [div_pow, hp, inv_pow]
  field_simp [ne_of_gt hH, ne_of_gt hρ]

end NLW
