module

public import NLW.Radial.ModeRegularity
public import NLW.Radial.Sinhc
public import NLW.Radial.InteriorState
public import Mathlib.Analysis.Complex.Basic

import NLW.Cauchy.IntervalTrace
import NLW.Oscillator.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Regular center solutions for complex time Fourier modes -/

public section

open Set MeasureTheory Filter
open scoped ContDiff Interval Topology NNReal ComplexConjugate

namespace NLW

private theorem complex_center_mem {r : ℝ} (hr : 0 ≤ r) : (0 : ℝ) ∈ Icc (-r) r :=
  ⟨neg_nonpos.mpr hr, hr⟩

private theorem complex_scale_mem {r x t : ℝ} (hx : x ∈ Icc (-r) r) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x ∈ Icc (-r) r := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg ht.1]
  calc
    t * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x)
    _ ≤ r := by simpa only [one_mul] using abs_le.mpr hx

private theorem complex_center_average_congr (l : ℕ) {r : ℝ} {f g : ℝ → ℂ}
    (he : EqOn f g (Icc (-r) r)) :
    EqOn (modeIntegralAverage l f) (modeIntegralAverage l g) (Icc (-r) r) := by
  intro x hx
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [he (complex_scale_mem hx ht)]

/-- The fixed-interval mode average of a continuous source is continuous up to the center
and both endpoints of a closed symmetric interval. -/
theorem complex_continuousOn_modeIntegralAverage (l : ℕ) {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-r) r)) :
    ContinuousOn (modeIntegralAverage l f) (Icc (-r) r) := by
  let p := projIcc (-r) r (neg_le_self hr)
  have hF : Continuous (fun x => f (p x)) := hf.domRestrict.comp continuous_projIcc
  have he : EqOn f (fun x => f (p x)) (Icc (-r) r) := fun x hx => by
    change f x = f (p x)
    rw [show p x = ⟨x, hx⟩ from projIcc_of_mem _ hx]
  exact (contDiff_zero.mp (contDiff_modeIntegralAverage l (contDiff_zero.mpr hF))).continuousOn.congr
    (complex_center_average_congr l he)

private theorem complex_center_primitive_deriv {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-r) r)) {x : ℝ} (hx : x ∈ Icc (-r) r) :
    HasDerivWithinAt (fun y => ∫ t in (0 : ℝ)..y, f t) (f x) (Icc (-r) r) x := by
  have hi : IntervalIntegrable f volume 0 x := (hf.mono (ordConnected_Icc.uIcc_subset (complex_center_mem hr) hx)).intervalIntegrable
  let _ : Fact (x ∈ Icc (-r) r) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)

/-- The complex source after the lower-order radial terms are moved to the right. -/
@[expose] def complexRegularCenterSource (h c₁ c₀ u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  h x + c₁ x * v x + c₀ x * u x

private theorem complex_center_source_continuousOn {s : Set ℝ} {h c₁ c₀ u v : ℝ → ℂ}
    (hh : ContinuousOn h s) (h₁ : ContinuousOn c₁ s) (h₀ : ContinuousOn c₀ s)
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (complexRegularCenterSource h c₁ c₀ u v) s :=
  (hh.add (h₁.mul hv)).add (h₀.mul hu)

/-- A regular solution with velocity (v=u'). The differential equation for the
velocity is imposed at nonzero radii, and the velocity is continuous at the center. -/
structure IsComplexRegularCenterSolution (l : ℕ) (r : ℝ) (a : ℂ) (h c₁ c₀ u v : ℝ → ℂ) : Prop where
  value_zero : u 0 = a
  velocity_zero : v 0 = 0
  continuous_velocity : ContinuousOn v (Icc (-r) r)
  hasDerivWithinAt_position : ∀ x ∈ Icc (-r) r, HasDerivWithinAt u (v x) (Icc (-r) r) x
  hasDerivWithinAt_velocity : ∀ x ∈ Icc (-r) r, x ≠ 0 →
    HasDerivWithinAt v
      (complexRegularCenterSource h c₁ c₀ u v x - (↑(2 * l + 2 : ℕ) / x : ℝ) • v x) (Icc (-r) r) x

namespace IsComplexRegularCenterSolution

/-- Integrating the velocity and the weighted equation gives the two integral equations
on the whole closed interval, including zero. -/
theorem integral_eqs {l : ℕ} {r : ℝ} {a : ℂ} {h c₁ c₀ u v : ℝ → ℂ}
    (hr : 0 ≤ r) (hh : ContinuousOn h (Icc (-r) r))
    (h₁ : ContinuousOn c₁ (Icc (-r) r)) (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v) :
    EqOn u (fun x => a + ∫ t in (0 : ℝ)..x, v t) (Icc (-r) r) ∧
      EqOn v (modeIntegral l (complexRegularCenterSource h c₁ c₀ u v)) (Icc (-r) r) := by
  let J := Icc (-r) r
  have hvc := hs.continuous_velocity
  have huc := HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position
  have hF := complex_center_source_continuousOn hh h₁ h₀ huc hvc
  let k : ℕ := 2 * l + 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hkc : ContinuousOn (fun y : ℝ => y ^ k • v y) J :=
    (continuous_id.pow _).continuousOn.smul hvc
  have hFc : ContinuousOn (fun y : ℝ => y ^ k • complexRegularCenterSource h c₁ c₀ u v y) J :=
    (continuous_id.pow _).continuousOn.smul hF
  have hseg (x : ℝ) (hx : x ∈ J) : uIcc 0 x ⊆ J :=
    ordConnected_Icc.uIcc_subset (complex_center_mem hr) hx
  have hlarge (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ uIoo 0 x) :
      J ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (uIoo_subset_Ioo (complex_center_mem hr) hx hy))
      Ioo_subset_Icc_self
  constructor
  · intro x hx
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right (huc.mono (hseg x hx))
      (fun y hy => ((hs.hasDerivWithinAt_position y (hseg x hx (uIoo_subset_uIcc_self hy))).hasDerivAt
        (hlarge x hx y hy)).hasDerivWithinAt) ((hvc.mono (hseg x hx)).intervalIntegrable)
    change u x = a + ∫ t in (0 : ℝ)..x, v t
    rw [hi, hs.value_zero]
    ring
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      rw [hs.velocity_zero, modeIntegral_zero]
    have hd (y : ℝ) (hy : y ∈ uIoo 0 x) :
        HasDerivWithinAt (fun z : ℝ => z ^ k • v z)
          (y ^ k • complexRegularCenterSource h c₁ c₀ u v y) (Ioi y) y := by
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact left_notMem_uIoo hy
      have hvd := (hs.hasDerivWithinAt_velocity y (hseg x hx (uIoo_subset_uIcc_self hy)) hy0).hasDerivAt
        (hlarge x hx y hy)
      have hp := ((hasDerivAt_id' (x := y)).pow k).smul hvd
      apply HasDerivAt.hasDerivWithinAt
      convert hp using 1
      change y ^ k • complexRegularCenterSource h c₁ c₀ u v y =
        y ^ k • (complexRegularCenterSource h c₁ c₀ u v y - (↑k / y : ℝ) • v y) +
          (↑k * y ^ (k - 1) * 1) • v y
      have he : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hcancel : y ^ k * (↑k / y) = ↑k * y ^ (k - 1) := by
        rw [he]
        field_simp [hy0]
      rw [smul_sub, smul_smul, mul_one, hcancel, sub_add_cancel]
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hkc.mono (hseg x hx))
      hd ((hFc.mono (hseg x hx)).intervalIntegrable)
    rw [zero_pow hk0, zero_smul, sub_zero] at hi
    apply smul_right_injective ℂ (pow_ne_zero k hx0)
    change x ^ k • v x = x ^ k • _
    rw [← hi]
    exact (pow_smul_modeIntegral l (complexRegularCenterSource h c₁ c₀ u v) x).symm

end IsComplexRegularCenterSolution

/-- The two integral equations imply the regular initial conditions and the radial
differential equation. -/
theorem isComplexRegularCenterSolution_of_integral_eqs {l : ℕ} {r : ℝ} {a : ℂ} {h c₁ c₀ u v : ℝ → ℂ}
    (hr : 0 ≤ r) (hu : ContinuousOn u (Icc (-r) r)) (hv : ContinuousOn v (Icc (-r) r))
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (eu : EqOn u (fun x => a + ∫ t in (0 : ℝ)..x, v t) (Icc (-r) r))
    (ev : EqOn v (modeIntegral l (complexRegularCenterSource h c₁ c₀ u v)) (Icc (-r) r)) :
    IsComplexRegularCenterSolution l r a h c₁ c₀ u v := by
  have hF := complex_center_source_continuousOn hh h₁ h₀ hu hv
  refine ⟨?_, (ev (complex_center_mem hr)).trans (modeIntegral_zero _ _), hv, ?_, ?_⟩
  · simpa only [intervalIntegral.integral_same, add_zero] using eu (complex_center_mem hr)
  · intro x hx
    exact ((complex_center_primitive_deriv hr hv hx).const_add a).congr_of_mem eu hx
  · intro x hx hx0
    simpa only [ev hx] using
      (hasDerivWithinAt_modeIntegral l hF hx hx0).congr_of_mem ev hx

private theorem complex_center_mode_sub (l : ℕ) {r : ℝ} (hr : 0 ≤ r) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-r) r)) (hg : ContinuousOn g (Icc (-r) r))
    {x : ℝ} (hx : x ∈ Icc (-r) r) :
    modeIntegral l f x - modeIntegral l g x = modeIntegral l (fun y => f y - g y) x := by
  by_cases hx0 : x = 0
  · simp only [hx0, modeIntegral_zero, sub_zero]
  have seg := ordConnected_Icc.uIcc_subset (complex_center_mem hr) hx
  have hi (w : ℝ → ℂ) (hw : ContinuousOn w (Icc (-r) r)) :
      IntervalIntegrable (fun y : ℝ => y ^ (2 * l + 2) • w y) volume 0 x :=
    (((continuous_id.pow _).continuousOn.smul hw).mono seg).intervalIntegrable
  rw [modeIntegral_eq_inv_pow_smul l f hx0, modeIntegral_eq_inv_pow_smul l g hx0,
    modeIntegral_eq_inv_pow_smul l (fun y => f y - g y) hx0, ← smul_sub,
    ← intervalIntegral.integral_sub (hi f hf) (hi g hg)]
  simp only [smul_sub]

/-- If the radius and the radius times the sum of the coefficient bounds are at most
one half, the regular problem has a solution on the closed symmetric interval.
Any two regular solutions agree there in both value and velocity. -/
theorem exists_complexRegularCenterSolution_of_bound (l : ℕ) {r B : ℝ} (hr : 0 < r)
    (hrhalf : r ≤ 1 / 2) (hrB : r * B ≤ 1 / 2)
    (a : ℂ) {h c₁ c₀ : ℝ → ℂ}
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (hB : ∀ x ∈ Icc (-r) r, ‖c₁ x‖ + ‖c₀ x‖ ≤ B) :
    ∃ u v, IsComplexRegularCenterSolution l r a h c₁ c₀ u v ∧
      ∀ u' v', IsComplexRegularCenterSolution l r a h c₁ c₀ u' v' →
        EqOn u' u (Icc (-r) r) ∧ EqOn v' v (Icc (-r) r) := by
  let J := Icc (-r) r
  let p := projIcc (-r) r (neg_le_self hr.le)
  have hp : Continuous p := continuous_projIcc
  let X := C(J, ℂ × ℂ)
  let U (w : X) (x : ℝ) := (w (p x)).1
  let V (w : X) (x : ℝ) := (w (p x)).2
  have hU (w : X) : Continuous (U w) := (w.continuous.comp hp).fst
  have hV (w : X) : Continuous (V w) := (w.continuous.comp hp).snd
  let F (w : X) := complexRegularCenterSource h c₁ c₀ (U w) (V w)
  have hF (w : X) : ContinuousOn (F w) J :=
    complex_center_source_continuousOn hh h₁ h₀ (hU w).continuousOn (hV w).continuousOn
  let T (w : X) : X :=
    ⟨fun x => (a + ∫ t in (0 : ℝ)..(x : ℝ), V w t, modeIntegral l (F w) x),
      (continuousOn_iff_continuous_domRestrict.mp <|
        (continuousOn_const.add (HasDerivWithinAt.continuousOn fun x hx =>
          complex_center_primitive_deriv hr.le (hV w).continuousOn hx)).prodMk
          ((continuous_id.continuousOn).smul (complex_continuousOn_modeIntegralAverage l hr.le (hF w))))⟩
  have hBn : 0 ≤ B :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hB 0 (complex_center_mem hr.le))
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro w z
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro x
    have huv (y : ℝ) : ‖(U w y - U z y, V w y - V z y)‖ ≤ dist w z := by
      have hpoint := (ContinuousMap.dist_le (f := w) (g := z) dist_nonneg).mp le_rfl (p y)
      rw [dist_eq_norm] at hpoint
      exact hpoint
    have hu (y : ℝ) := (norm_fst_le (U w y - U z y, V w y - V z y)).trans (huv y)
    have hv (y : ℝ) := (norm_snd_le (U w y - U z y, V w y - V z y)).trans (huv y)
    have hfd (y : ℝ) (hy : y ∈ J) : ‖F w y - F z y‖ ≤ B * dist w z := by
      have he : F w y - F z y =
          c₁ y * (V w y - V z y) + c₀ y * (U w y - U z y) := by
        dsimp only [F, complexRegularCenterSource]
        ring
      rw [he]
      calc
        _ ≤ ‖c₁ y‖ * ‖V w y - V z y‖ + ‖c₀ y‖ * ‖U w y - U z y‖ := by
          simpa only [norm_mul] using norm_add_le (c₁ y * (V w y - V z y))
            (c₀ y * (U w y - U z y))
        _ ≤ (‖c₁ y‖ + ‖c₀ y‖) * dist w z := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hv y) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _))
        _ ≤ _ := mul_le_mul_of_nonneg_right (hB y hy) dist_nonneg
    rw [dist_eq_norm]
    change max
      ‖(a + ∫ t in (0 : ℝ)..(x : ℝ), V w t) - (a + ∫ t in (0 : ℝ)..(x : ℝ), V z t)‖
      ‖modeIntegral l (F w) x - modeIntegral l (F z) x‖ ≤ _
    apply max_le
    · rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub ((hV w).intervalIntegrable _ _) ((hV z).intervalIntegrable _ _)]
      calc
        _ ≤ dist w z * |(x : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => hv y
        _ ≤ (1 / 2) * dist w z := by
          rw [sub_zero, mul_comm (dist w z)]
          exact mul_le_mul_of_nonneg_right ((abs_le.mpr x.property).trans hrhalf) dist_nonneg
    · rw [complex_center_mode_sub l hr.le (hF w) (hF z) x.property]
      calc
        _ ≤ r * (B * dist w z) / (↑(2 * l + 2 : ℕ) + 1) :=
          norm_modeIntegral_le_radius l x.property hfd
        _ ≤ r * (B * dist w z) := div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
        _ ≤ (1 / 2) * dist w z := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hrB dist_nonneg
  let w := ContractingWith.fixedPoint T hcontract
  have hw : Function.IsFixedPt T w := hcontract.fixedPoint_isFixedPt
  have he (x : J) := DFunLike.congr_fun hw.eq x
  have eu : EqOn (U w) (fun x => a + ∫ t in (0 : ℝ)..x, V w t) J := by
    intro x hx
    change (w (p x)).1 = _
    rw [show p x = ⟨x, hx⟩ from projIcc_of_mem _ hx]
    exact (congrArg Prod.fst (he ⟨x, hx⟩)).symm
  have ev : EqOn (V w) (modeIntegral l (F w)) J := by
    intro x hx
    change (w (p x)).2 = _
    rw [show p x = ⟨x, hx⟩ from projIcc_of_mem _ hx]
    exact (congrArg Prod.snd (he ⟨x, hx⟩)).symm
  refine ⟨U w, V w, isComplexRegularCenterSolution_of_integral_eqs hr.le (hU w).continuousOn
    (hV w).continuousOn hh h₁ h₀ eu ev, ?_⟩
  intro u v hs
  have huc := HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position
  let z : X := ⟨fun x => (u x, v x), huc.domRestrict.prodMk hs.continuous_velocity.domRestrict⟩
  have eU : EqOn (U z) u J := fun x hx => by
    change u (p x) = u x
    rw [show p x = ⟨x, hx⟩ from projIcc_of_mem _ hx]
  have eV : EqOn (V z) v J := fun x hx => by
    change v (p x) = v x
    rw [show p x = ⟨x, hx⟩ from projIcc_of_mem _ hx]
  obtain ⟨e₁, e₂⟩ := hs.integral_eqs hr.le hh h₁ h₀
  have ez : Function.IsFixedPt T z := by
    ext x
    · change a + (∫ t in (0 : ℝ)..(x : ℝ), V z t) = u x
      rw [e₁ x.property]
      exact congrArg (a + ·) (intervalIntegral.integral_congr fun y hy =>
        eV (ordConnected_Icc.uIcc_subset (complex_center_mem hr.le) x.property hy))
    · change modeIntegral l (F z) x = v x
      rw [e₂ x.property, modeIntegral, modeIntegral]
      exact congrArg ((x : ℝ) • ·) (complex_center_average_congr l (r := r)
        (f := F z) (g := complexRegularCenterSource h c₁ c₀ u v)
        (fun y hy => by dsimp only [F, complexRegularCenterSource]; rw [eU hy, eV hy]) x.property)
  have ew : z = w := hcontract.fixedPoint_unique ez
  exact ⟨fun x hx => (eU hx).symm.trans (congrArg (fun q => U q x) ew),
    fun x hx => (eV hx).symm.trans (congrArg (fun q => V q x) ew)⟩

/-- Continuous complex coefficients on a neighborhood of zero give a unique regular
solution on a sufficiently small closed symmetric interval. -/
theorem exists_complexRegularCenterSolution (l : ℕ) {R : ℝ} (hR : 0 < R) (a : ℂ)
    {h c₁ c₀ : ℝ → ℂ} (hh : ContinuousOn h (Icc (-R) R))
    (h₁ : ContinuousOn c₁ (Icc (-R) R)) (h₀ : ContinuousOn c₀ (Icc (-R) R)) :
    ∃ r, 0 < r ∧ r ≤ R ∧ ∃ u v, IsComplexRegularCenterSolution l r a h c₁ c₀ u v ∧
      ∀ u' v', IsComplexRegularCenterSolution l r a h c₁ c₀ u' v' →
        EqOn u' u (Icc (-r) r) ∧ EqOn v' v (Icc (-r) r) := by
  have hc : ContinuousOn (fun x => ‖c₁ x‖ + ‖c₀ x‖) (Icc (-R) R) := h₁.norm.add h₀.norm
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
  have hbound (x : ℝ) (hx : x ∈ Icc (-R) R) : ‖c₁ x‖ + ‖c₀ x‖ ≤ B :=
    hB (mem_image_of_mem _ hx)
  have hBn : 0 ≤ B :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hbound 0 (complex_center_mem hR.le))
  let r := min R ((1 / 2) / (1 + B))
  have hr : 0 < r := lt_min hR (by positivity)
  have hrR : r ≤ R := min_le_left _ _
  have hsmall : r * (1 + B) ≤ 1 / 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hrhalf : r ≤ 1 / 2 := by
    calc
      r ≤ r * (1 + B) := le_mul_of_one_le_right hr.le (by linarith)
      _ ≤ _ := hsmall
  have hrB : r * B ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : B ≤ 1 + B) hr.le).trans hsmall
  have hsub : Icc (-r) r ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg hrR) hrR
  exact ⟨r, hr, hrR, exists_complexRegularCenterSolution_of_bound l hr hrhalf hrB a
    (hh.mono hsub) (h₁.mono hsub) (h₀.mono hsub) (fun x hx => hbound x (hsub hx))⟩


open ContinuousLinearMap (fst snd)

private noncomputable def complexModeLinear (l : ℕ) (c₁ c₀ : ℝ → ℂ) (x : ℝ) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (snd ℝ ℂ ℂ).prod
    (c₀ x • fst ℝ ℂ ℂ + (c₁ x - (↑(2 * l + 2 : ℕ) : ℂ) / x) • snd ℝ ℂ ℂ)

private theorem complexModeLinear_continuousOn {l : ℕ} {c₁ c₀ : ℝ → ℂ} {J : Set ℝ}
    (h₁ : ContinuousOn c₁ J) (h₀ : ContinuousOn c₀ J) (hJ : ∀ x ∈ J, x ≠ 0) :
    ContinuousOn (complexModeLinear l c₁ c₀) J := by
  have hb := h₁.sub (continuousOn_const.div (Complex.continuous_ofReal.comp_continuousOn continuousOn_id)
    (fun x hx => Complex.ofReal_ne_zero.mpr (hJ x hx)) :
    ContinuousOn (fun x : ℝ => (↑(2 * l + 2 : ℕ) : ℂ) / (x : ℂ)) J)
  exact (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℂ) (G := ℂ) ℝ).continuous.comp_continuousOn
    (continuousOn_const.prodMk
      ((h₀.smul (continuousOn_const (c := fst ℝ ℂ ℂ))).add
        (hb.smul (continuousOn_const (c := snd ℝ ℂ ℂ)))))

private theorem complexModeLinear_apply (l : ℕ) (h c₁ c₀ : ℝ → ℂ) (x : ℝ) (u v : ℂ) :
    complexModeLinear l c₁ c₀ x (u, v) + (0, h x) =
      (v, h x + c₁ x * v + c₀ x * u - (↑(2 * l + 2 : ℕ) : ℂ) / x * v) := by
  change (v + 0, c₀ x * u + (c₁ x - (↑(2 * l + 2 : ℕ) : ℂ) / x) * v + h x) = _
  simp only [add_zero, Prod.mk.injEq, true_and]
  ring

private theorem exists_complex_mode_continuation_on_Icc
    {l : ℕ} {r p q t : ℝ} {a : ℂ} {h c₁ c₀ u v : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v)
    (hh : ContinuousOn h (Icc p q)) (h₁ : ContinuousOn c₁ (Icc p q))
    (h₀ : ContinuousOn c₀ (Icc p q)) (hpq : ∀ x ∈ Icc p q, x ≠ 0)
    {b d : ℝ} (ht : t ∈ Icc b d)
    (hover : Icc b d ⊆ Icc p q) (hcenter : Icc b d ⊆ Icc (-r) r) :
    ∃ U V : ℝ → ℂ, EqOn U u (Icc b d) ∧ EqOn V v (Icc b d) ∧
      ∀ x ∈ Icc p q, HasDerivAt U (V x) x ∧
        HasDerivAt V
          (complexRegularCenterSource h c₁ c₀ U V x - (↑(2 * l + 2 : ℕ) / x : ℝ) • V x) x := by
  have hL := complexModeLinear_continuousOn (l := l) h₁ h₀ hpq
  obtain ⟨w, hw, hw'⟩ := exists_hasDerivAt_affine_ode_on_Icc hL
    (continuousOn_const.prodMk hh : ContinuousOn (fun x => ((0 : ℂ), h x)) (Icc p q))
    (hover ht) (u t, v t)
  have hmatch : EqOn w (fun x => (u x, v x)) (Icc b d) := by
    apply eqOn_of_hasDerivWithinAt_affine_ode (hL.mono hover) ht
      (fun x hx => (hw' x (hover hx)).hasDerivWithinAt) _ hw
    intro x hx
    rw [complexModeLinear_apply]
    simpa only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
      complexRegularCenterSource] using
      ((hs.hasDerivWithinAt_position x (hcenter hx)).prodMk
        (hs.hasDerivWithinAt_velocity x (hcenter hx) (hpq x (hover hx)))).mono hcenter
  refine ⟨fun x => (w x).1, fun x => (w x).2,
    fun x hx => congrArg Prod.fst (hmatch hx), fun x hx => congrArg Prod.snd (hmatch hx), ?_⟩
  intro x hx
  have hd := hw' x hx
  change HasDerivAt w (complexModeLinear l c₁ c₀ x ((w x).1, (w x).2) + (0, h x)) x at hd
  rw [complexModeLinear_apply] at hd
  refine ⟨?_, ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_fst', Prod.fst] using hd.hasFDerivAt.fst.hasDerivAt
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_snd', Prod.snd, complexRegularCenterSource, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_natCast] using hd.hasFDerivAt.snd.hasDerivAt

namespace IsComplexRegularCenterSolution

/-- Continue a complex regular center solution to a larger closed symmetric interval.
The two ordinary evolutions agree with the original solution in both position and velocity
on their overlaps with the center interval. -/
theorem exists_continuation
    {l : ℕ} {r R : ℝ} {a : ℂ} {h c₁ c₀ u v : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v) (hr : 0 < r) (hrR : r ≤ R)
    (hh : ContinuousOn h (Icc (-R) R)) (h₁ : ContinuousOn c₁ (Icc (-R) R))
    (h₀ : ContinuousOn c₀ (Icc (-R) R)) :
    ∃ U V : ℝ → ℂ, IsComplexRegularCenterSolution l R a h c₁ c₀ U V ∧
      EqOn U u (Icc (-r) r) ∧ EqOn V v (Icc (-r) r) := by
  let s := r / 2
  have hs0 : 0 < s := half_pos hr
  have hsr : s < r := half_lt_self hr
  have hR : 0 < R := hr.trans_le hrR
  have hp : Icc s R ⊆ Icc (-R) R := Icc_subset_Icc_left (by linarith)
  have hn : Icc (-R) (-s) ⊆ Icc (-R) R := Icc_subset_Icc_right (by linarith)
  obtain ⟨up, vp, eup, evp, hdp⟩ :=
    exists_complex_mode_continuation_on_Icc hs (hh.mono hp) (h₁.mono hp) (h₀.mono hp)
      (fun x hx => (hs0.trans_le hx.1).ne') (t := s) (b := s) (d := r) ⟨le_rfl, hsr.le⟩
      (Icc_subset_Icc_right hrR) (Icc_subset_Icc_left (by linarith))
  obtain ⟨un, vn, eun, evn, hdn⟩ :=
    exists_complex_mode_continuation_on_Icc hs (hh.mono hn) (h₁.mono hn) (h₀.mono hn)
      (fun x hx => (hx.2.trans_lt (neg_lt_zero.mpr hs0)).ne) (t := -s) (b := -r) (d := -s)
      ⟨neg_le_neg hsr.le, le_rfl⟩ (Icc_subset_Icc_left (neg_le_neg hrR))
      (Icc_subset_Icc_right (by linarith))
  let patch (f fn fp : ℝ → ℂ) (x : ℝ) := if x < -s then fn x else if s < x then fp x else f x
  let U := patch u un up
  let V := patch v vn vp
  have agree (f fn fp : ℝ → ℂ) (en : EqOn fn f (Icc (-r) (-s)))
      (ep : EqOn fp f (Icc s r)) :
      EqOn (patch f fn fp) f (Icc (-r) r) ∧
      EqOn (patch f fn fp) fn (Icc (-R) (-s)) ∧
      EqOn (patch f fn fp) fp (Icc s R) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      by_cases hxn : x < -s
      · simpa only [patch, ite_eq_left hxn] using en ⟨hx.1, hxn.le⟩
      by_cases hxp : s < x
      · simpa only [patch, ite_eq_right hxn, ite_eq_left hxp] using ep ⟨hxp.le, hx.2⟩
      · simp only [patch, ite_eq_right hxn, ite_eq_right hxp]
    · intro x hx
      rcases hx.2.lt_or_eq with hxn | rfl
      · simp only [patch, ite_eq_left hxn]
      · have hns : -s ≤ s := neg_le_self hs0.le
        simpa only [patch, lt_irrefl, ite_false, not_lt_of_ge hns] using
          (en ⟨neg_le_neg hsr.le, le_rfl⟩).symm
    · intro x hx
      rcases hx.1.lt_or_eq with hxp | he
      · have hxn : ¬ x < -s := by linarith
        simp only [patch, ite_eq_right hxn, ite_eq_left hxp]
      · subst x
        have hns : -s ≤ s := neg_le_self hs0.le
        simpa only [patch, not_lt_of_ge hns, lt_irrefl, ite_false] using
          (ep ⟨le_rfl, hsr.le⟩).symm
  obtain ⟨eu, eUn, eUp⟩ := agree u un up eun eup
  obtain ⟨ev, eVn, eVp⟩ := agree v vn vp evn evp
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have local_data (x : ℝ) (hx : x ∈ Icc (-R) R) :
      ∃ (J : Set ℝ) (f g : ℝ → ℂ), x ∈ J ∧ J ∈ 𝓝[Icc (-R) R] x ∧
        EqOn U f J ∧ EqOn V g J ∧ ContinuousWithinAt g J x ∧
        HasDerivWithinAt f (g x) J x ∧
        (x ≠ 0 → HasDerivWithinAt g
          (complexRegularCenterSource h c₁ c₀ f g x - (↑(2 * l + 2 : ℕ) / x : ℝ) • g x) J x) := by
    by_cases hxn : x < -s
    · have hxJ : x ∈ Icc (-R) (-s) := ⟨hx.1, hxn.le⟩
      obtain ⟨hu, hv⟩ := hdn x hxJ
      refine ⟨_, _, _, hxJ, ?_, eUn, eVn, hv.continuousAt.continuousWithinAt,
        hu.hasDerivWithinAt, fun _ => hv.hasDerivWithinAt⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hxn))
        (fun _ hy => ⟨hy.1.1, hy.2.le⟩)
    by_cases hxp : s < x
    · have hxJ : x ∈ Icc s R := ⟨hxp.le, hx.2⟩
      obtain ⟨hu, hv⟩ := hdp x hxJ
      refine ⟨_, _, _, hxJ, ?_, eUp, eVp, hv.continuousAt.continuousWithinAt,
        hu.hasDerivWithinAt, fun _ => hv.hasDerivWithinAt⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hxp))
        (fun _ hy => ⟨hy.2.le, hy.1.2⟩)
    · have hxJ : x ∈ Ioo (-r) r :=
        ⟨(neg_lt_neg hsr).trans_le (le_of_not_gt hxn), (le_of_not_gt hxp).trans_lt hsr⟩
      have hxJ' := Ioo_subset_Icc_self hxJ
      exact ⟨_, _, _, hxJ', mem_nhdsWithin_of_mem_nhds
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxJ) Ioo_subset_Icc_self),
        eu, ev, hs.continuous_velocity x hxJ', hs.hasDerivWithinAt_position x hxJ',
        hs.hasDerivWithinAt_velocity x hxJ'⟩
  refine ⟨U, V, ⟨(eu hzero).trans hs.value_zero, (ev hzero).trans hs.velocity_zero, ?_, ?_, ?_⟩,
    eu, ev⟩
  · intro x hx
    obtain ⟨J, f, g, hxJ, hJ, eU, eV, hc, _, _⟩ := local_data x hx
    exact (hc.congr_of_mem eV hxJ).mono_of_mem_nhdsWithin hJ
  · intro x hx
    obtain ⟨J, f, g, hxJ, hJ, eU, eV, _, hd, _⟩ := local_data x hx
    rw [eV hxJ]
    exact (hd.congr_of_mem eU hxJ).mono_of_mem_nhdsWithin hJ
  · intro x hx hx0
    obtain ⟨J, f, g, hxJ, hJ, eU, eV, _, _, hd⟩ := local_data x hx
    simp only [complexRegularCenterSource, eU hxJ, eV hxJ]
    exact ((hd hx0).congr_of_mem eV hxJ).mono_of_mem_nhdsWithin hJ

variable {l : ℕ} {r : ℝ} {a : ℂ} {h c₁ c₀ u v : ℝ → ℂ}

private theorem mono (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v)
    {s : ℝ} (hsr : s ≤ r) : IsComplexRegularCenterSolution l s a h c₁ c₀ u v := by
  have hsub : Icc (-s) s ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg hsr) hsr
  exact ⟨hs.value_zero, hs.velocity_zero, hs.continuous_velocity.mono hsub,
    fun x hx => (hs.hasDerivWithinAt_position x (hsub hx)).mono hsub,
    fun x hx hx0 => (hs.hasDerivWithinAt_velocity x (hsub hx) hx0).mono hsub⟩

private theorem eqOn_away {U V : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v)
    (ht : IsComplexRegularCenterSolution l r a h c₁ c₀ U V)
    {p q t : ℝ} (hsub : Icc p q ⊆ Icc (-r) r) (htm : t ∈ Icc p q)
    (hne : ∀ x ∈ Icc p q, x ≠ 0)
    (h₁ : ContinuousOn c₁ (Icc p q)) (h₀ : ContinuousOn c₀ (Icc p q))
    (eu : u t = U t) (ev : v t = V t) :
    EqOn u U (Icc p q) ∧ EqOn v V (Icc p q) := by
  have hd {f g : ℝ → ℂ} (hf : IsComplexRegularCenterSolution l r a h c₁ c₀ f g)
      (x : ℝ) (hx : x ∈ Icc p q) :
      HasDerivWithinAt (fun y => (f y, g y))
        (complexModeLinear l c₁ c₀ x (f x, g x) + (0, h x)) (Icc p q) x := by
    rw [complexModeLinear_apply]
    simpa only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
      complexRegularCenterSource] using
      ((hf.hasDerivWithinAt_position x (hsub hx)).prodMk
        (hf.hasDerivWithinAt_velocity x (hsub hx) (hne x hx))).mono hsub
  have e := eqOn_of_hasDerivWithinAt_affine_ode
    (complexModeLinear_continuousOn h₁ h₀ hne (l := l)) htm (hd hs) (hd ht)
    (Prod.ext eu ev)
  exact ⟨fun x hx => congrArg Prod.fst (e hx), fun x hx => congrArg Prod.snd (e hx)⟩

/-- The regular initial value determines position and velocity on the entire ball. -/
theorem eqOn {U V : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v)
    (ht : IsComplexRegularCenterSolution l r a h c₁ c₀ U V) (hr : 0 < r)
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r)) :
    EqOn u U (Icc (-r) r) ∧ EqOn v V (Icc (-r) r) := by
  obtain ⟨s, hs0, hsr, u₀, v₀, _, huniq⟩ := exists_complexRegularCenterSolution l hr a hh h₁ h₀
  obtain ⟨eu, ev⟩ := huniq u v (hs.mono hsr)
  obtain ⟨eU, eV⟩ := huniq U V (ht.mono hsr)
  have e (x : ℝ) (hx : x ∈ Icc (-s) s) : u x = U x ∧ v x = V x :=
    ⟨(eu hx).trans (eU hx).symm, (ev hx).trans (eV hx).symm⟩
  have hp : Icc s r ⊆ Icc (-r) r :=
    Icc_subset_Icc_left ((neg_nonpos.mpr hr.le).trans hs0.le)
  have hn : Icc (-r) (-s) ⊆ Icc (-r) r :=
    Icc_subset_Icc_right ((neg_nonpos.mpr hs0.le).trans hr.le)
  have ep := e s ⟨neg_le_self hs0.le, le_rfl⟩
  have en := e (-s) ⟨le_rfl, neg_le_self hs0.le⟩
  obtain ⟨eup, evp⟩ := hs.eqOn_away ht hp ⟨le_rfl, hsr⟩
    (fun x hx => (hs0.trans_le hx.1).ne') (h₁.mono hp) (h₀.mono hp) ep.1 ep.2
  obtain ⟨eun, evn⟩ := hs.eqOn_away ht hn ⟨neg_le_neg hsr, le_rfl⟩
    (fun x hx => (hx.2.trans_lt (neg_lt_zero.mpr hs0)).ne)
    (h₁.mono hn) (h₀.mono hn) en.1 en.2
  have hall (x : ℝ) (hx : x ∈ Icc (-r) r) : u x = U x ∧ v x = V x := by
    by_cases hn' : x ≤ -s
    · exact ⟨eun ⟨hx.1, hn'⟩, evn ⟨hx.1, hn'⟩⟩
    by_cases hp' : s ≤ x
    · exact ⟨eup ⟨hp', hx.2⟩, evp ⟨hp', hx.2⟩⟩
    exact e x ⟨(lt_of_not_ge hn').le, (lt_of_not_ge hp').le⟩
  exact ⟨fun x hx => (hall x hx).1, fun x hx => (hall x hx).2⟩

private theorem neg_mapsTo_complex_center_Icc (r : ℝ) :
    MapsTo (fun x : ℝ => -x) (Icc (-r) r) (Icc (-r) r) :=
  fun _ hx => ⟨neg_le_neg hx.2, neg_le_of_neg_le hx.1⟩

/-- The regular center equations are covariant under reflection. Position, forcing,
and the zeroth-order coefficient are pulled back, while velocity and the first-order
coefficient are pulled back with a minus sign. -/
theorem reflect (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v) :
    IsComplexRegularCenterSolution l r a (fun x => h (-x)) (fun x => -c₁ (-x))
      (fun x => c₀ (-x)) (fun x => u (-x)) (fun x => -v (-x)) := by
  have hneg := neg_mapsTo_complex_center_Icc r
  refine ⟨by simpa only [neg_zero] using hs.value_zero,
    by simp only [neg_zero, hs.velocity_zero],
    (hs.continuous_velocity.comp continuous_neg.continuousOn hneg).neg, ?_, ?_⟩
  · intro x hx
    have hd := (hs.hasDerivWithinAt_position (-x) (hneg hx)).scomp x
      (hasDerivAt_id' x).neg.hasDerivWithinAt hneg
    simp only [neg_smul, one_smul] at hd
    exact hd
  · intro x hx hx0
    have hd := (hs.hasDerivWithinAt_velocity (-x) (hneg hx) (neg_ne_zero.mpr hx0)).scomp x
      (hasDerivAt_id' x).neg.hasDerivWithinAt hneg
    have hd' := hd.neg
    simp only [neg_smul, one_smul, neg_neg, complexRegularCenterSource,
      div_neg, neg_smul, smul_neg, neg_mul, mul_neg] at hd' ⊢
    exact hd'

/-- Even forcing and zeroth-order coefficient and an odd first-order coefficient
make reflection preserve the regular center problem, including the initial value. -/
theorem reflect_of_parity (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v)
    (hh : ∀ x ∈ Icc (-r) r, h (-x) = h x)
    (h₁ : ∀ x ∈ Icc (-r) r, c₁ (-x) = -c₁ x)
    (h₀ : ∀ x ∈ Icc (-r) r, c₀ (-x) = c₀ x) :
    IsComplexRegularCenterSolution l r a h c₁ c₀ (fun x => u (-x)) (fun x => -v (-x)) := by
  have hs' := hs.reflect
  refine ⟨hs'.value_zero, hs'.velocity_zero, hs'.continuous_velocity,
    hs'.hasDerivWithinAt_position, ?_⟩
  intro x hx hx0
  simpa only [complexRegularCenterSource, hh x hx, h₁ x hx, h₀ x hx, neg_neg] using
    hs'.hasDerivWithinAt_velocity x hx hx0

/-- A regular differential-equation solution is smooth through the center
when the forcing and coefficients are smooth. -/
theorem contDiffOn (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v) (hr : 0 < r)
    (hh : ContDiffOn ℝ ∞ h (Icc (-r) r))
    (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-r) r))
    (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-r) r)) :
    ContDiffOn ℝ ∞ u (Icc (-r) r) ∧ ContDiffOn ℝ ∞ v (Icc (-r) r) := by
  obtain ⟨hu, hv⟩ := hs.integral_eqs hr.le hh.continuousOn h₁.continuousOn h₀.continuousOn
  exact contDiffOn_of_mode_integral_equations_Icc (𝕜 := ℂ) l hr hh h₀ h₁
    (HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position) hs.continuous_velocity hu
    (by
      intro x hx
      rw [hv hx]
      congr 1)

/-- Even forcing and potential and odd drift yield even position and odd velocity. -/
theorem parity (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v) (hr : 0 < r)
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (eh : Function.Even h) (e₁ : Function.Odd c₁) (e₀ : Function.Even c₀) :
    ∀ x ∈ Icc (-r) r, u (-x) = u x ∧ v (-x) = -v x := by
  obtain ⟨eu, ev⟩ := (hs.reflect_of_parity (fun x _ => eh x) (fun x _ => e₁ x)
    (fun x _ => e₀ x)).eqOn hs hr hh h₁ h₀
  intro x hx
  exact ⟨eu hx, neg_eq_iff_eq_neg.mp (ev hx)⟩

/-- Conjugation commutes with the regular center equation, including the central datum. -/
theorem map_conj (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v) :
    IsComplexRegularCenterSolution l r (conj a) (fun x => conj (h x))
      (fun x => conj (c₁ x)) (fun x => conj (c₀ x))
      (fun x => conj (u x)) (fun x => conj (v x)) := by
  refine ⟨congrArg conj hs.value_zero, by simp only [hs.velocity_zero, map_zero],
    Complex.conjCLE.continuous.comp_continuousOn hs.continuous_velocity, ?_, ?_⟩
  · intro x hx
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x
      (hs.hasDerivWithinAt_position x hx)
  · intro x hx hne
    have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x
      (hs.hasDerivWithinAt_velocity x hx hne)
    change HasDerivWithinAt (fun y => conj (v y))
      (conj (complexRegularCenterSource h c₁ c₀ u v x -
        (↑(2 * l + 2 : ℕ) / x : ℝ) • v x)) (Icc (-r) r) x at hd
    simpa only [complexRegularCenterSource, map_add, map_mul, map_sub,
      Complex.real_smul, Complex.conj_ofReal] using hd

end IsComplexRegularCenterSolution

/-- The regularized velocity equation holds at the center as well as at
nonzero radii. Its derivative at zero is the center source divided by 2l+3. -/
theorem IsComplexRegularCenterSolution.hasDerivWithinAt_velocity_zero
    {l : ℕ} {r : ℝ} {a : ℂ} {h c₁ c₀ u v : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l r a h c₁ c₀ u v) (hr : 0 ≤ r)
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r)) :
    HasDerivWithinAt v ((1 / (↑(2 * l + 2 : ℕ) + 1) : ℝ) • (h 0 + c₀ 0 * a))
      (Icc (-r) r) 0 := by
  have hF := complex_center_source_continuousOn hh h₁ h₀
    (HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position) hs.continuous_velocity
  have he := (hs.integral_eqs hr hh h₁ h₀).2
  have hd := (hasDerivWithinAt_modeIntegral_eq_average l hF
    (complex_center_mem hr)).congr_of_mem he (complex_center_mem hr)
  apply hd.congr_deriv
  rw [modeIntegralAverage_zero, complexRegularCenterSource, hs.velocity_zero, hs.value_zero,
    mul_zero, add_zero, smul_smul]
  nth_rw 1 [← one_smul ℝ (h 0 + c₀ 0 * a)]
  rw [← sub_smul]
  have hk : (↑(2 * l + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  congr 1
  field_simp
  ring

/-- Continuous complex coefficients give a unique regular solution on the
full signed interval for any complex central value. -/
theorem exists_complexRegularCenterSolution_on_Icc (l : ℕ) {R : ℝ} (hR : 0 < R) (a : ℂ)
    {h c₁ c₀ : ℝ → ℂ} (hh : ContinuousOn h (Icc (-R) R))
    (h₁ : ContinuousOn c₁ (Icc (-R) R)) (h₀ : ContinuousOn c₀ (Icc (-R) R)) :
    ∃ U V, IsComplexRegularCenterSolution l R a h c₁ c₀ U V ∧
      ∀ u v, IsComplexRegularCenterSolution l R a h c₁ c₀ u v →
        EqOn u U (Icc (-R) R) ∧ EqOn v V (Icc (-R) R) := by
  obtain ⟨r, hr, hrR, u, v, hs, _⟩ := exists_complexRegularCenterSolution l hR a hh h₁ h₀
  obtain ⟨U, V, hUV, _, _⟩ := hs.exists_continuation hr hrR hh h₁ h₀
  exact ⟨U, V, hUV, fun _ _ huv => huv.eqOn hUV hR hh h₁ h₀⟩

private noncomputable def modeTaylorQuotient (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv f (t * x)

private theorem contDiff_modeTaylorQuotient {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (modeTaylorQuotient f) :=
  contDiff_spatial_intervalIntegral
    (w := fun t x : ℝ => deriv f (t * x))
    ((ContDiff.deriv' (n := ∞) (by simpa using hf)).comp (contDiff_fst.mul contDiff_snd)) 0 1

private theorem modeTaylorQuotient_zero (f : ℝ → ℝ) :
    modeTaylorQuotient f 0 = deriv f 0 := by
  simp [modeTaylorQuotient]

private theorem modeTaylorQuotient_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : ℝ} (hx : x ≠ 0) : modeTaylorQuotient f x = (f x - f 0) / x := by
  have hf' := (ContDiff.deriv' (n := ∞) (by simpa using hf)).continuous
  rw [modeTaylorQuotient, intervalIntegral.integral_comp_mul_right _ hx, zero_mul, one_mul,
    intervalIntegral.integral_deriv_eq_sub (fun y _ => hf.differentiable (by simp) y)
      (hf'.intervalIntegrable _ _), smul_eq_mul, div_eq_inv_mul]

private theorem deriv_odd_of_even {f : ℝ → ℝ} (he : Function.Even f) :
    Function.Odd (deriv f) := by
  intro x
  have h := deriv_comp_neg f x
  rw [show (fun y => f (-y)) = f from funext he] at h
  rw [h, neg_neg]

private theorem deriv_even_of_odd {f : ℝ → ℝ} (ho : Function.Odd f) :
    Function.Even (deriv f) := by
  intro x
  have h := deriv_comp_neg f x
  rw [show (fun y => f (-y)) = -f from funext ho, deriv.neg] at h
  exact (neg_inj.mp h).symm

private theorem modeTaylorQuotient_even {f : ℝ → ℝ} (ho : Function.Odd f) :
    Function.Even (modeTaylorQuotient f) := by
  intro x
  simp only [modeTaylorQuotient, mul_neg, (deriv_even_of_odd ho).eq]

private theorem modeTaylorQuotient_odd {f : ℝ → ℝ} (he : Function.Even f) :
    Function.Odd (modeTaylorQuotient f) := by
  intro x
  simp only [modeTaylorQuotient, mul_neg, (deriv_odd_of_even he).eq,
    intervalIntegral.integral_neg]

private theorem modeTaylorQuotient_twice_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) {x : ℝ} (hx : x ≠ 0) :
    modeTaylorQuotient (modeTaylorQuotient f) x = (f x - f 0) / x ^ 2 := by
  rw [modeTaylorQuotient_eq (contDiff_modeTaylorQuotient hf) hx,
    (modeTaylorQuotient_odd he).map_zero, sub_zero, modeTaylorQuotient_eq hf hx,
    div_div, pow_two]

private noncomputable def ballMetricCorrection (α : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * α * modeTaylorQuotient v x ^ 2 / (1 - v x ^ 2)

private noncomputable def ballFourierDriftFactor (α ν : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((-4 * α * modeTaylorQuotient v x * deriv v x / (1 - v x ^ 2) ^ 2 : ℝ) +
    2 * (modeTaylorQuotient (modeTaylorQuotient radialCoth) x + ballMetricCorrection α v x : ℝ) -
    2 * (1 + 2 * (α : ℂ)) * modeTaylorQuotient v x * (Complex.I * ν)) / radialA α (v x)

/-- The regular first-order coefficient on the right of the divided ball mode equation. -/
noncomputable def ballFourierC₁ (α ν : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℂ :=
  -(x : ℂ) * ballFourierDriftFactor α ν v x

/-- The regular zeroth-order coefficient on the right of the divided ball mode equation. -/
noncomputable def ballFourierC₀ (l : ℕ) (α ν : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℂ :=
  -((l : ℂ) * (l + 1) *
      ((modeTaylorQuotient (modeTaylorQuotient (fun y => sinhc y ^ 2)) x / sinhc x ^ 2 -
        ballMetricCorrection α v x : ℝ) / radialA α (v x) : ℝ) +
    l * ballFourierDriftFactor α ν v x +
    ((1 + 2 * α) * (1 - v x ^ 2) * ν ^ 2 / radialA α (v x) : ℝ))

private theorem contDiffOn_radialA_fourier {s : Set ℝ} {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v s) (hw : ∀ x ∈ s, 1 - v x ^ 2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => radialA α (v x)) s :=
  (contDiffOn_const.sub (contDiffOn_const.mul (hv.pow 2))).div
    (contDiffOn_const.sub (hv.pow 2)) hw

private theorem contDiffOn_ballMetricCorrection {s : Set ℝ} {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ x ∈ s, 1 - v x ^ 2 ≠ 0) :
    ContDiffOn ℝ ∞ (ballMetricCorrection α v) s :=
  (contDiffOn_const.mul ((contDiff_modeTaylorQuotient hv).contDiffOn.pow 2)).div
    (contDiffOn_const.sub (hv.contDiffOn.pow 2)) hw

private theorem contDiffOn_ballFourierDriftFactor {s : Set ℝ} {α ν : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ x ∈ s, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ s, radialA α (v x) ≠ 0) :
    ContDiffOn ℝ ∞ (ballFourierDriftFactor α ν v) s := by
  have hq := (contDiff_modeTaylorQuotient hv).contDiffOn (s := s)
  have hd := ((contDiffOn_const (c := -4 * α).mul hq).mul (ContDiff.deriv' (n := ∞) (by simpa using hv)).contDiffOn).div
    ((contDiffOn_const.sub (hv.contDiffOn.pow 2)).pow 2)
    (fun x hx => pow_ne_zero _ (hw x hx))
  have hc := (contDiff_modeTaylorQuotient (contDiff_modeTaylorQuotient
    contDiff_radialCoth)).contDiffOn.add (contDiffOn_ballMetricCorrection (α := α) hv hw)
  have coe : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hdC := coe.comp_contDiffOn hd
  have hcC := coe.comp_contDiffOn hc
  have hqC := coe.comp_contDiffOn hq
  have haC := coe.comp_contDiffOn (contDiffOn_radialA_fourier (α := α) hv.contDiffOn hw)
  have hcross := ((contDiffOn_const (c := 2 * (1 + 2 * (α : ℂ)))).mul hqC).mul
    (contDiffOn_const (c := Complex.I * (ν : ℂ)))
  have hi := haC.inv (fun x hx => Complex.ofReal_ne_zero.mpr (ha x hx))
  refine (((hdC.add ((contDiffOn_const (c := (2 : ℂ))).mul hcC)).sub hcross).mul hi).congr ?_
  intro x _
  simp only [ballFourierDriftFactor, Function.comp_apply, Pi.inv_apply, Pi.mul_apply,
    div_eq_mul_inv]

/-- Both coefficients in the divided ball equation are smooth on the signed radial
interval, including the center. The two nonvanishing conditions are the ball ellipticity
and the nondegeneracy of the slope denominator. -/
theorem contDiffOn_ballFourierCoefficients {s : Set ℝ} {α ν : ℝ} {v : ℝ → ℝ} (l : ℕ)
    (hv : ContDiff ℝ ∞ v) (hw : ∀ x ∈ s, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ s, radialA α (v x) ≠ 0) :
    ContDiffOn ℝ ∞ (ballFourierC₁ α ν v) s ∧
      ContDiffOn ℝ ∞ (ballFourierC₀ l α ν v) s := by
  have hd := contDiffOn_ballFourierDriftFactor (ν := ν) hv hw ha
  have hA := contDiffOn_radialA_fourier (α := α) hv.contDiffOn hw
  have hS := (contDiff_modeTaylorQuotient (contDiff_modeTaylorQuotient
    (contDiff_sinhc.pow 2))).contDiffOn (s := s) |>.div ((contDiff_sinhc.pow 2).contDiffOn)
      (fun x _ => pow_ne_zero _ (sinhc_pos x).ne')
  have hQ := (hS.sub (contDiffOn_ballMetricCorrection (α := α) hv hw)).div hA ha
  have hν := ((contDiffOn_const (c := 1 + 2 * α).mul
    ((contDiffOn_const (c := (1 : ℝ))).sub (hv.contDiffOn.pow 2))).mul
    (contDiffOn_const (c := ν ^ 2))).div hA ha
  have coe : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact ⟨((coe.comp_contDiffOn contDiffOn_id).neg).mul hd,
    (((contDiffOn_const.mul (coe.comp_contDiffOn hQ)).add
      (contDiffOn_const.mul hd)).add (coe.comp_contDiffOn hν)).neg⟩

private theorem ballFourierDriftFactor_even {v : ℝ → ℝ} (ho : Function.Odd v)
    (α ν : ℝ) : Function.Even (ballFourierDriftFactor α ν v) := by
  intro x
  simp only [ballFourierDriftFactor, ballMetricCorrection, radialA,
    (modeTaylorQuotient_even ho).eq, (deriv_even_of_odd ho).eq, ho.eq, neg_sq,
    (modeTaylorQuotient_even (modeTaylorQuotient_odd radialCoth_even)).eq]

/-- Odd background slope gives an odd drift and an even potential in the divided equation. -/
theorem ballFourierCoefficients_parity {v : ℝ → ℝ} (ho : Function.Odd v)
    (l : ℕ) (α ν : ℝ) :
    Function.Odd (ballFourierC₁ α ν v) ∧ Function.Even (ballFourierC₀ l α ν v) := by
  constructor
  · intro x
    simp only [ballFourierC₁, Complex.ofReal_neg, neg_neg, neg_mul,
      (ballFourierDriftFactor_even ho α ν).eq]
  · intro x
    have hS : Function.Even (fun x => sinhc x ^ 2) := fun y => by simp only [sinhc_even.eq]
    simp only [ballFourierC₀, ballMetricCorrection, radialA,
      (modeTaylorQuotient_even ho).eq, (ballFourierDriftFactor_even ho α ν).eq,
      (modeTaylorQuotient_even (modeTaylorQuotient_odd hS)).eq, sinhc_even.eq, ho.eq, neg_sq]

private theorem ballMetricCorrection_eq {α x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hx : x ≠ 0)
    (hw : 1 - v x ^ 2 ≠ 0) :
    ballMetricCorrection α v x = (1 - radialA α (v x)) / x ^ 2 := by
  rw [ballMetricCorrection, modeTaylorQuotient_eq hv hx, ho.map_zero, sub_zero, radialA]
  field_simp
  ring

private theorem deriv_radialA_fourier {α x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : 1 - v x ^ 2 ≠ 0) :
    deriv (fun y => radialA α (v y)) x = -4 * α * v x * deriv v x / (1 - v x ^ 2) ^ 2 := by
  have hd := ((hv.differentiable (by simp) x).hasDerivAt.pow 2)
  have h := ((hd.const_mul (1 + 2 * α)).const_sub 1).div (hd.const_sub 1) hw
  change deriv ((fun y => 1 - (1 + 2 * α) * (v ^ 2) y) /
    (fun y => 1 - (v ^ 2) y)) x = _
  rw [h.deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- First-order coefficient in the physical Fourier-mode operator, after expanding
the radial divergence. The time differentiation eigenvalue is I times ν. -/
@[expose] noncomputable def ballFourierDrift (α ν : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℂ :=
  (↑(deriv (fun y => radialA α (v y)) x) : ℂ) + 2 * (Real.cosh x / Real.sinh x : ℝ) -
    2 * (1 + 2 * (α : ℂ)) * v x * (Complex.I * ν)

/-- Zeroth-order coefficient in the physical Fourier-mode operator from the
spherical eigenvalue and the second time derivative. -/
@[expose] noncomputable def ballFourierPotential (l : ℕ) (α ν : ℝ)
    (v : ℝ → ℝ) (x : ℝ) : ℂ :=
  (-(l : ℝ) * (l + 1) / Real.sinh x ^ 2 + (1 + 2 * α) * (1 - v x ^ 2) * ν ^ 2 : ℝ)

private theorem ballFourierDrift_eq {α ν x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hx : x ≠ 0)
    (hw : 1 - v x ^ 2 ≠ 0) (ha : radialA α (v x) ≠ 0) :
    ballFourierDrift α ν v x =
      radialA α (v x) * (2 / (x : ℂ) - ballFourierC₁ α ν v x) := by
  have hX : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hA : (radialA α (v x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hC := modeTaylorQuotient_twice_eq contDiff_radialCoth radialCoth_even hx
  rw [radialCoth_zero, radialCoth_eq_mul_cosh_div_sinh hx] at hC
  rw [ballFourierDrift, deriv_radialA_fourier hv hw, ballFourierC₁,
    ballFourierDriftFactor, ballMetricCorrection_eq hv ho hx hw, hC,
    modeTaylorQuotient_eq hv hx, ho.map_zero, sub_zero]
  push_cast
  field_simp
  ring

private theorem ballFourierPotential_eq {α ν x : ℝ} {v : ℝ → ℝ} (l : ℕ)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hx : x ≠ 0)
    (hw : 1 - v x ^ 2 ≠ 0) (ha : radialA α (v x) ≠ 0) :
    ballFourierPotential l α ν v x =
      radialA α (v x) * (-ballFourierC₀ l α ν v x +
        l * ballFourierC₁ α ν v x / x - (l : ℂ) * (l + 1) / (x : ℂ) ^ 2) := by
  have hX : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hA : (radialA α (v x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hS : (sinhc x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sinhc_pos x).ne'
  have he : Function.Even (fun y => sinhc y ^ 2) := fun y => by simp only [sinhc_even.eq]
  have hQ := modeTaylorQuotient_twice_eq (contDiff_sinhc.pow 2) he hx
  simp only [sinhc_zero, one_pow] at hQ
  have hs := (mul_sinhc x).symm
  rw [ballFourierPotential, hs, ballFourierC₀, ballFourierC₁,
    ballMetricCorrection_eq hv ho hx hw, hQ]
  push_cast
  field_simp
  ring

/-- Substituting the degree factor into the physical ball Fourier operator gives
the divided equation. The arguments on the left are the value, first derivative
and second derivative of the degree factor times the quotient. -/
theorem ballFourierMode_substitution {α ν x : ℝ} {v : ℝ → ℝ} (l : ℕ)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hx : x ≠ 0)
    (hw : 1 - v x ^ 2 ≠ 0) (ha : radialA α (v x) ≠ 0) (u u' u'' : ℂ) :
    radialA α (v x) * ((x : ℂ) ^ l *
      (u'' + 2 * l / (x : ℂ) * u' + (l : ℂ) * ((l : ℂ) - 1) / (x : ℂ) ^ 2 * u)) +
    ballFourierDrift α ν v x * ((x : ℂ) ^ l * (u' + l / (x : ℂ) * u)) +
    ballFourierPotential l α ν v x * ((x : ℂ) ^ l * u) =
    radialA α (v x) * (x : ℂ) ^ l *
      (u'' + (↑(2 * l + 2 : ℕ) : ℂ) / x * u' -
        (ballFourierC₁ α ν v x * u' + ballFourierC₀ l α ν v x * u)) := by
  rw [ballFourierDrift_eq hv ho hx hw ha, ballFourierPotential_eq l hv ho hx hw ha]
  push_cast
  have hX : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp
  ring

/-- Reversing the time frequency conjugates both regular coefficients. -/
theorem ballFourierCoefficients_neg (l : ℕ) (α ν : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    ballFourierC₁ α (-ν) v x = conj (ballFourierC₁ α ν v x) ∧
      ballFourierC₀ l α (-ν) v x = conj (ballFourierC₀ l α ν v x) := by
  have hd : ballFourierDriftFactor α (-ν) v x = conj (ballFourierDriftFactor α ν v x) := by
    simp only [ballFourierDriftFactor, Complex.ofReal_neg, map_div₀, map_sub, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_one]
    ring
  constructor
  · simp only [ballFourierC₁, hd, map_mul, map_neg, Complex.conj_ofReal]
  · simp only [ballFourierC₀, hd, neg_sq, map_neg, map_add, map_mul, map_natCast,
      map_one, Complex.conj_ofReal]

/-- A smooth even divided forcing and an arbitrary complex central value determine
a regular ball Fourier mode. Both components are smooth up to the outer radius. -/
theorem exists_complexRegularBallMode {R α ν : ℝ} (l : ℕ) (hR : 0 < R) (a : ℂ)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    {h : ℝ → ℂ} (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h) :
    ∃ u p : ℝ → ℂ,
      IsComplexRegularCenterSolution l R a h (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p ∧
      ContDiffOn ℝ ∞ u (Icc (-R) R) ∧ ContDiffOn ℝ ∞ p (Icc (-R) R) ∧
      (∀ x ∈ Icc (-R) R, u (-x) = u x ∧ p (-x) = -p x) := by
  obtain ⟨hc₁, hc₀⟩ := contDiffOn_ballFourierCoefficients (ν := ν) l hv hw ha
  obtain ⟨u, p, hs, _⟩ := exists_complexRegularCenterSolution_on_Icc l hR a
    hh.continuousOn hc₁.continuousOn hc₀.continuousOn
  obtain ⟨hu, hp⟩ := hs.contDiffOn hR hh hc₁ hc₀
  obtain ⟨e₁, e₀⟩ := ballFourierCoefficients_parity ho l α ν
  exact ⟨u, p, hs, hu, hp,
    hs.parity hR hh.continuousOn hc₁.continuousOn hc₀.continuousOn he e₁ e₀⟩

/-- At opposite frequencies, conjugate forcing and center value give conjugate
regular positions and velocities everywhere on the ball. -/
theorem complexRegularBallMode_frequency_reversal {R α ν : ℝ} {l : ℕ} {a : ℂ}
    {v : ℝ → ℝ} {h u p U P : ℝ → ℂ} (hR : 0 < R)
    (hv : ContDiff ℝ ∞ v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hh : ContinuousOn h (Icc (-R) R))
    (hs : IsComplexRegularCenterSolution l R a h
      (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p)
    (ht : IsComplexRegularCenterSolution l R (conj a) (fun x => conj (h x))
      (ballFourierC₁ α (-ν) v) (ballFourierC₀ l α (-ν) v) U P) :
    EqOn U (fun x => conj (u x)) (Icc (-R) R) ∧
      EqOn P (fun x => conj (p x)) (Icc (-R) R) := by
  obtain ⟨hc₁, hc₀⟩ := contDiffOn_ballFourierCoefficients (ν := -ν) l hv hw ha
  have e₁ := funext fun x => (ballFourierCoefficients_neg l α ν v x).1
  have e₀ := funext fun x => (ballFourierCoefficients_neg l α ν v x).2
  apply ht.eqOn _ hR (Complex.conjCLE.continuous.comp_continuousOn hh)
    hc₁.continuousOn hc₀.continuousOn
  rw [e₁, e₀]
  exact hs.map_conj

/-- A pair of conjugate mode amplitudes, multiplied by the degree factor and
opposite time characters, has real sum. A real spherical harmonic preserves it. -/
theorem ballFourier_pair_real (l : ℕ) (ν t x Y : ℝ) (u : ℂ) :
    (Y * ((x : ℂ) ^ l * u * Complex.exp (Complex.I * ν * t) +
      (x : ℂ) ^ l * conj u * Complex.exp (Complex.I * (-ν : ℝ) * t))).im = 0 := by
  have he : Complex.exp (Complex.I * (-ν : ℝ) * t) =
      conj (Complex.exp (Complex.I * ν * t)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  rw [he, show (x : ℂ) ^ l * conj u * conj (Complex.exp (Complex.I * ν * t)) =
    conj ((x : ℂ) ^ l * u * Complex.exp (Complex.I * ν * t)) by
      simp only [map_mul, map_pow, Complex.conj_ofReal] ]
  rw [Complex.add_conj]
  simp only [← Complex.ofReal_mul, Complex.ofReal_im]

private theorem hasDerivWithinAt_ballDegreeFactor (l : ℕ) {s : Set ℝ} {x : ℝ}
    (hx : x ≠ 0) : HasDerivWithinAt (fun y : ℝ => y ^ l)
      (x ^ l * ((l : ℝ) / x)) s x := by
  refine (hasDerivWithinAt_pow l x).congr_deriv ?_
  cases l with
  | zero => simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero]
  | succ n =>
    rw [pow_succ, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hx, Nat.add_sub_cancel]
    exact mul_comm _ _

/-- The value and velocity of a regular quotient reconstruct a physical radial
mode solving the Fourier equation off the axis, including at the outer endpoint. -/
theorem IsComplexRegularCenterSolution.physical_ball_mode
    {l : ℕ} {R α ν : ℝ} {a : ℂ} {v : ℝ → ℝ} {h u p : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l R a h
      (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0) :
    ∃ w' : ℝ → ℂ, ∀ x ∈ Icc (-R) R, x ≠ 0 →
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ l * u y) (w' x) (Icc (-R) R) x ∧
      ∃ w'' : ℂ, HasDerivWithinAt w' w'' (Icc (-R) R) x ∧
        radialA α (v x) * w'' + ballFourierDrift α ν v x * w' x +
          ballFourierPotential l α ν v x * ((x : ℂ) ^ l * u x) =
            radialA α (v x) * (x : ℂ) ^ l * h x := by
  refine ⟨fun y => y ^ l • (p y + ((l : ℝ) / y) • u y), ?_⟩
  intro x hx hx0
  have hX : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hd := hasDerivWithinAt_ballDegreeFactor l (s := Icc (-R) R) hx0
  have hu := hs.hasDerivWithinAt_position x hx
  have hvel := hs.hasDerivWithinAt_velocity x hx hx0
  let q := complexRegularCenterSource h (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p x -
    (↑(2 * l + 2 : ℕ) / x : ℝ) • p x
  have hRatio : HasDerivWithinAt (fun y : ℝ => (l : ℝ) / y)
      (-(l : ℝ) / x ^ 2) (Icc (-R) R) x := by
    convert ((hasDerivAt_inv hx0).const_mul (l : ℝ)).hasDerivWithinAt using 1
    · funext y
      rw [div_eq_mul_inv]
    · ring
  constructor
  · have hd' := hd.smul hu
    change HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ l * u y)
      (x ^ l • (p x + ((l : ℝ) / x) • u x)) _ _
    have he : (fun y : ℝ => y ^ l • u y) = (fun y : ℝ => (y : ℂ) ^ l * u y) := by
      funext y
      simp only [Complex.real_smul, Complex.ofReal_pow]
    rw [← he]
    refine hd'.congr_deriv ?_
    simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul]
    ring
  · let w'' := (x : ℂ) ^ l *
        (q + 2 * l / (x : ℂ) * p x + (l : ℂ) * ((l : ℂ) - 1) / (x : ℂ) ^ 2 * u x)
    refine ⟨w'', ?_, ?_⟩
    · have hd' := hd.smul (hvel.add (hRatio.smul hu))
      apply hd'.congr_deriv
      dsimp only [w'']
      change (x ^ l : ℝ) • (q + (((l : ℝ) / x) • p x + (-(l : ℝ) / x ^ 2) • u x)) +
        (x ^ l * ((l : ℝ) / x)) • (p x + ((l : ℝ) / x) • u x) = _
      simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_neg]
      field_simp
      ring
    · simp only [w'', Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_natCast]
      rw [ballFourierMode_substitution l hv ho hx0 (hw x hx) (ha x hx)]
      dsimp only [q, complexRegularCenterSource]
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
      ring

end NLW
