module

public import NLW.Radial.ModeIntegral

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp

/-! # The regular initial-value problem for a radial mode -/

public section

open Set MeasureTheory Filter
open scoped Interval Topology NNReal

namespace NLW

private theorem center_mem {r : ℝ} (hr : 0 ≤ r) : (0 : ℝ) ∈ Icc (-r) r :=
  ⟨neg_nonpos.mpr hr, hr⟩

private theorem scale_mem {r x t : ℝ} (hx : x ∈ Icc (-r) r) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x ∈ Icc (-r) r := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg ht.1]
  calc
    t * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x)
    _ ≤ r := by simpa only [one_mul] using abs_le.mpr hx

private theorem center_average_congr (l : ℕ) {r : ℝ} {f g : ℝ → ℝ}
    (he : EqOn f g (Icc (-r) r)) :
    EqOn (modeIntegralAverage l f) (modeIntegralAverage l g) (Icc (-r) r) := by
  intro x hx
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [he (scale_mem hx ht)]

/-- The fixed-interval mode average of a continuous source is continuous up to the center
and both endpoints of a closed symmetric interval. -/
theorem continuousOn_modeIntegralAverage (l : ℕ) {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-r) r)) :
    ContinuousOn (modeIntegralAverage l f) (Icc (-r) r) := by
  let p := projIcc (-r) r (neg_le_self hr)
  have hF : Continuous (fun x => f (p x)) := hf.domRestrict.comp continuous_projIcc
  have he : EqOn f (fun x => f (p x)) (Icc (-r) r) := fun x hx => by
    change f x = f (p x)
    rw [show p x = ⟨x, hx⟩ from projIcc_of_mem _ hx]
  exact (contDiff_zero.mp (contDiff_modeIntegralAverage l (contDiff_zero.mpr hF))).continuousOn.congr
    (center_average_congr l he)

/-- The regular mode primitive has a one-sided derivative at either endpoint and a
derivative through zero. Its derivative is expressed using the continuous mode average. -/
theorem hasDerivWithinAt_modeIntegral_regular (l : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-r) r)) {x : ℝ} (hx : x ∈ Icc (-r) r) :
    HasDerivWithinAt (modeIntegral l f)
      (f x - (↑(2 * l + 2 : ℕ) : ℝ) * modeIntegralAverage l f x) (Icc (-r) r) x := by
  by_cases hx0 : x = 0
  · subst x
    have hd : HasDerivWithinAt (modeIntegral l f) (modeIntegralAverage l f 0)
        (Icc (-r) r) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine Filter.Tendsto.congr' ?_ ((continuousOn_modeIntegralAverage l hr hf 0 hx).mono sdiff_subset)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y ≠ 0 := hy.2
      symm
      rw [slope_def_field, modeIntegral_zero, sub_zero, sub_zero, modeIntegral, smul_eq_mul]
      field_simp
    convert hd using 1
    rw [modeIntegralAverage_zero, smul_eq_mul]
    field_simp
    ring
  · convert hasDerivWithinAt_modeIntegral l hf hx hx0 using 1
    rw [modeIntegral, smul_eq_mul, smul_eq_mul]
    field_simp

private theorem center_primitive_deriv {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-r) r)) {x : ℝ} (hx : x ∈ Icc (-r) r) :
    HasDerivWithinAt (fun y => ∫ t in (0 : ℝ)..y, f t) (f x) (Icc (-r) r) x := by
  have hi : IntervalIntegrable f volume 0 x := (hf.mono (ordConnected_Icc.uIcc_subset (center_mem hr) hx)).intervalIntegrable
  let _ : Fact (x ∈ Icc (-r) r) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)

/-- The real source after the lower-order radial terms are moved to the right. -/
@[expose] def regularCenterSource (h c₁ c₀ u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  h x + c₁ x * v x + c₀ x * u x

private theorem center_source_continuousOn {s : Set ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hh : ContinuousOn h s) (h₁ : ContinuousOn c₁ s) (h₀ : ContinuousOn c₀ s)
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (regularCenterSource h c₁ c₀ u v) s :=
  (hh.add (h₁.mul hv)).add (h₀.mul hu)

/-- A regular solution with velocity (v=u'). The differential equation for the
velocity is imposed at nonzero radii, and the velocity is continuous at the center. -/
structure IsRegularCenterSolution (l : ℕ) (r a : ℝ) (h c₁ c₀ u v : ℝ → ℝ) : Prop where
  value_zero : u 0 = a
  velocity_zero : v 0 = 0
  continuous_velocity : ContinuousOn v (Icc (-r) r)
  hasDerivWithinAt_position : ∀ x ∈ Icc (-r) r, HasDerivWithinAt u (v x) (Icc (-r) r) x
  hasDerivWithinAt_velocity : ∀ x ∈ Icc (-r) r, x ≠ 0 →
    HasDerivWithinAt v
      (regularCenterSource h c₁ c₀ u v x - (↑(2 * l + 2 : ℕ) / x : ℝ) * v x) (Icc (-r) r) x

namespace IsRegularCenterSolution

/-- Integrating the velocity and the weighted equation gives the two integral equations
on the whole closed interval, including zero. -/
theorem integral_eqs {l : ℕ} {r a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hr : 0 ≤ r) (hh : ContinuousOn h (Icc (-r) r))
    (h₁ : ContinuousOn c₁ (Icc (-r) r)) (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) :
    EqOn u (fun x => a + ∫ t in (0 : ℝ)..x, v t) (Icc (-r) r) ∧
      EqOn v (modeIntegral l (regularCenterSource h c₁ c₀ u v)) (Icc (-r) r) := by
  let J := Icc (-r) r
  have hvc := hs.continuous_velocity
  have huc := HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position
  have hF := center_source_continuousOn hh h₁ h₀ huc hvc
  let k : ℕ := 2 * l + 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hkc : ContinuousOn (fun y : ℝ => y ^ k * v y) J :=
    (continuous_id.pow _).continuousOn.mul hvc
  have hFc : ContinuousOn (fun y : ℝ => y ^ k * regularCenterSource h c₁ c₀ u v y) J :=
    (continuous_id.pow _).continuousOn.mul hF
  have hseg (x : ℝ) (hx : x ∈ J) : uIcc 0 x ⊆ J :=
    ordConnected_Icc.uIcc_subset (center_mem hr) hx
  have hlarge (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ uIoo 0 x) :
      J ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (uIoo_subset_Ioo (center_mem hr) hx hy))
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
        HasDerivWithinAt (fun z : ℝ => z ^ k * v z)
          (y ^ k * regularCenterSource h c₁ c₀ u v y) (Ioi y) y := by
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact left_notMem_uIoo hy
      have hvd := (hs.hasDerivWithinAt_velocity y (hseg x hx (uIoo_subset_uIcc_self hy)) hy0).hasDerivAt
        (hlarge x hx y hy)
      have hp := ((hasDerivAt_id' (x := y)).pow k).mul hvd
      apply HasDerivAt.hasDerivWithinAt
      convert hp using 1
      change y ^ k * regularCenterSource h c₁ c₀ u v y =
        (↑k * y ^ (k - 1) * 1) * v y + y ^ k *
          (regularCenterSource h c₁ c₀ u v y - (↑k / y : ℝ) * v y)
      have he : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [he]
      field_simp [hy0]
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hkc.mono (hseg x hx))
      hd ((hFc.mono (hseg x hx)).intervalIntegrable)
    rw [zero_pow hk0, zero_mul, sub_zero] at hi
    apply mul_left_cancel₀ (pow_ne_zero k hx0)
    rw [← hi]
    exact (pow_smul_modeIntegral l (regularCenterSource h c₁ c₀ u v) x).symm

/-- The velocity has a continuous derivative on the closed interval. At the center this
regularized formula gives (u''(0)=(h(0)+c_0(0)a)/(2l+3)). -/
theorem hasDerivWithinAt_velocity_regular {l : ℕ} {r a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hr : 0 ≤ r) (hh : ContinuousOn h (Icc (-r) r))
    (h₁ : ContinuousOn c₁ (Icc (-r) r)) (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) :
    ContinuousOn (fun x => regularCenterSource h c₁ c₀ u v x -
      (↑(2 * l + 2 : ℕ) : ℝ) * modeIntegralAverage l (regularCenterSource h c₁ c₀ u v) x)
      (Icc (-r) r) ∧
    (∀ x ∈ Icc (-r) r, HasDerivWithinAt v
      (regularCenterSource h c₁ c₀ u v x -
        (↑(2 * l + 2 : ℕ) : ℝ) * modeIntegralAverage l (regularCenterSource h c₁ c₀ u v) x)
      (Icc (-r) r) x) ∧
    HasDerivWithinAt v ((h 0 + c₀ 0 * a) / (↑(2 * l + 2 : ℕ) + 1)) (Icc (-r) r) 0 := by
  have hF := center_source_continuousOn hh h₁ h₀
    (HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position) hs.continuous_velocity
  have he := (hs.integral_eqs hr hh h₁ h₀).2
  have hd (x : ℝ) (hx : x ∈ Icc (-r) r) := (hasDerivWithinAt_modeIntegral_regular l hr hF hx).congr_of_mem he hx
  refine ⟨hF.sub (continuousOn_const.mul (continuousOn_modeIntegralAverage l hr hF)), hd, ?_⟩
  convert hd 0 (center_mem hr) using 1
  rw [modeIntegralAverage_zero, smul_eq_mul, regularCenterSource, hs.velocity_zero, hs.value_zero,
    mul_zero, add_zero]
  field_simp
  ring

end IsRegularCenterSolution


/-- The two integral equations imply the regular initial conditions and the radial
differential equation. -/
theorem isRegularCenterSolution_of_integral_eqs {l : ℕ} {r a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hr : 0 ≤ r) (hu : ContinuousOn u (Icc (-r) r)) (hv : ContinuousOn v (Icc (-r) r))
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (eu : EqOn u (fun x => a + ∫ t in (0 : ℝ)..x, v t) (Icc (-r) r))
    (ev : EqOn v (modeIntegral l (regularCenterSource h c₁ c₀ u v)) (Icc (-r) r)) :
    IsRegularCenterSolution l r a h c₁ c₀ u v := by
  have hF := center_source_continuousOn hh h₁ h₀ hu hv
  refine ⟨?_, (ev (center_mem hr)).trans (modeIntegral_zero _ _), hv, ?_, ?_⟩
  · simpa only [intervalIntegral.integral_same, add_zero] using eu (center_mem hr)
  · intro x hx
    exact ((center_primitive_deriv hr hv hx).const_add a).congr_of_mem eu hx
  · intro x hx hx0
    simpa only [smul_eq_mul, ev hx] using
      (hasDerivWithinAt_modeIntegral l hF hx hx0).congr_of_mem ev hx

private theorem center_mode_sub (l : ℕ) {r : ℝ} (hr : 0 ≤ r) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-r) r)) (hg : ContinuousOn g (Icc (-r) r))
    {x : ℝ} (hx : x ∈ Icc (-r) r) :
    modeIntegral l f x - modeIntegral l g x = modeIntegral l (fun y => f y - g y) x := by
  by_cases hx0 : x = 0
  · simp only [hx0, modeIntegral_zero, sub_zero]
  have seg := ordConnected_Icc.uIcc_subset (center_mem hr) hx
  have hi (w : ℝ → ℝ) (hw : ContinuousOn w (Icc (-r) r)) :
      IntervalIntegrable (fun y : ℝ => y ^ (2 * l + 2) • w y) volume 0 x :=
    (((continuous_id.pow _).continuousOn.smul hw).mono seg).intervalIntegrable
  rw [modeIntegral_eq_inv_pow_smul l f hx0, modeIntegral_eq_inv_pow_smul l g hx0,
    modeIntegral_eq_inv_pow_smul l (fun y => f y - g y) hx0, ← smul_sub,
    ← intervalIntegral.integral_sub (hi f hf) (hi g hg)]
  simp only [smul_sub]

/-- If the radius and the radius times the sum of the coefficient bounds are at most
one half, the regular problem has a solution on the closed symmetric interval.
Any two regular solutions agree there in both value and velocity. -/
theorem exists_regularCenterSolution_of_bound (l : ℕ) {r B : ℝ} (hr : 0 < r)
    (hrhalf : r ≤ 1 / 2) (hrB : r * B ≤ 1 / 2)
    (a : ℝ) {h c₁ c₀ : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (hB : ∀ x ∈ Icc (-r) r, ‖c₁ x‖ + ‖c₀ x‖ ≤ B) :
    ∃ u v, IsRegularCenterSolution l r a h c₁ c₀ u v ∧
      ∀ u' v', IsRegularCenterSolution l r a h c₁ c₀ u' v' →
        EqOn u' u (Icc (-r) r) ∧ EqOn v' v (Icc (-r) r) := by
  let J := Icc (-r) r
  let p := projIcc (-r) r (neg_le_self hr.le)
  have hp : Continuous p := continuous_projIcc
  let X := C(J, ℝ × ℝ)
  let U (w : X) (x : ℝ) := (w (p x)).1
  let V (w : X) (x : ℝ) := (w (p x)).2
  have hU (w : X) : Continuous (U w) := (w.continuous.comp hp).fst
  have hV (w : X) : Continuous (V w) := (w.continuous.comp hp).snd
  let F (w : X) := regularCenterSource h c₁ c₀ (U w) (V w)
  have hF (w : X) : ContinuousOn (F w) J :=
    center_source_continuousOn hh h₁ h₀ (hU w).continuousOn (hV w).continuousOn
  let T (w : X) : X :=
    ⟨fun x => (a + ∫ t in (0 : ℝ)..(x : ℝ), V w t, modeIntegral l (F w) x),
      (continuousOn_iff_continuous_domRestrict.mp <|
        (continuousOn_const.add (HasDerivWithinAt.continuousOn fun x hx =>
          center_primitive_deriv hr.le (hV w).continuousOn hx)).prodMk
          ((continuous_id.continuousOn).smul (continuousOn_modeIntegralAverage l hr.le (hF w))))⟩
  have hBn : 0 ≤ B :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hB 0 (center_mem hr.le))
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
        dsimp only [F, regularCenterSource]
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
    · rw [center_mode_sub l hr.le (hF w) (hF z) x.property]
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
  refine ⟨U w, V w, isRegularCenterSolution_of_integral_eqs hr.le (hU w).continuousOn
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
        eV (ordConnected_Icc.uIcc_subset (center_mem hr.le) x.property hy))
    · change modeIntegral l (F z) x = v x
      rw [e₂ x.property, modeIntegral, modeIntegral]
      exact congrArg ((x : ℝ) • ·) (center_average_congr l (r := r)
        (f := F z) (g := regularCenterSource h c₁ c₀ u v)
        (fun y hy => by dsimp only [F, regularCenterSource]; rw [eU hy, eV hy]) x.property)
  have ew : z = w := hcontract.fixedPoint_unique ez
  exact ⟨fun x hx => (eU hx).symm.trans (congrArg (fun q => U q x) ew),
    fun x hx => (eV hx).symm.trans (congrArg (fun q => V q x) ew)⟩

/-- Continuous real coefficients on a neighborhood of zero give a unique regular
solution on a sufficiently small closed symmetric interval. -/
theorem exists_regularCenterSolution (l : ℕ) {R : ℝ} (hR : 0 < R) (a : ℝ)
    {h c₁ c₀ : ℝ → ℝ} (hh : ContinuousOn h (Icc (-R) R))
    (h₁ : ContinuousOn c₁ (Icc (-R) R)) (h₀ : ContinuousOn c₀ (Icc (-R) R)) :
    ∃ r, 0 < r ∧ r ≤ R ∧ ∃ u v, IsRegularCenterSolution l r a h c₁ c₀ u v ∧
      ∀ u' v', IsRegularCenterSolution l r a h c₁ c₀ u' v' →
        EqOn u' u (Icc (-r) r) ∧ EqOn v' v (Icc (-r) r) := by
  have hc : ContinuousOn (fun x => ‖c₁ x‖ + ‖c₀ x‖) (Icc (-R) R) := h₁.norm.add h₀.norm
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
  have hbound (x : ℝ) (hx : x ∈ Icc (-R) R) : ‖c₁ x‖ + ‖c₀ x‖ ≤ B :=
    hB (mem_image_of_mem _ hx)
  have hBn : 0 ≤ B :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hbound 0 (center_mem hR.le))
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
  exact ⟨r, hr, hrR, exists_regularCenterSolution_of_bound l hr hrhalf hrB a
    (hh.mono hsub) (h₁.mono hsub) (h₀.mono hsub) (fun x hx => hbound x (hsub hx))⟩


namespace IsRegularCenterSolution

/-- On the open interval the velocity is the ordinary derivative of the solution. -/
theorem deriv_eq_velocity {l : ℕ} {r a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) :
    EqOn (deriv u) v (Ioo (-r) r) := by
  intro x hx
  exact ((hs.hasDerivWithinAt_position x (Ioo_subset_Icc_self hx)).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)).deriv

/-- The ordinary second derivative is continuous through the center, takes the
regular center value, and satisfies the singular equation at every nonzero interior point. -/
theorem deriv_deriv_eqs {l : ℕ} {r a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}
    (hr : 0 < r) (hh : ContinuousOn h (Icc (-r) r))
    (h₁ : ContinuousOn c₁ (Icc (-r) r)) (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) :
    deriv u 0 = 0 ∧
    deriv (deriv u) 0 = (h 0 + c₀ 0 * a) / (↑(2 * l + 2 : ℕ) + 1) ∧
    ContinuousOn (deriv (deriv u)) (Ioo (-r) r) ∧
    ∀ x ∈ Ioo (-r) r, x ≠ 0 →
      deriv (deriv u) x + (↑(2 * l + 2 : ℕ) / x : ℝ) * deriv u x =
        regularCenterSource h c₁ c₀ u (deriv u) x := by
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hj (x : ℝ) (hx : x ∈ Ioo (-r) r) : Icc (-r) r ∈ 𝓝 x :=
    mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
  have he (x : ℝ) (hx : x ∈ Ioo (-r) r) : deriv u =ᶠ[𝓝 x] v :=
    hs.deriv_eq_velocity.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
  obtain ⟨hc, hd, hd0⟩ := hs.hasDerivWithinAt_velocity_regular hr.le hh h₁ h₀
  refine ⟨(hs.deriv_eq_velocity hzero).trans hs.velocity_zero,
    ((hd0.hasDerivAt (hj 0 hzero)).congr_of_eventuallyEq (he 0 hzero)).deriv, ?_, ?_⟩
  · apply (hc.mono Ioo_subset_Icc_self).congr
    intro x hx
    exact (((hd x (Ioo_subset_Icc_self hx)).hasDerivAt (hj x hx)).congr_of_eventuallyEq
      (he x hx)).deriv
  · intro x hx hx0
    have hv := (hs.hasDerivWithinAt_velocity x (Ioo_subset_Icc_self hx) hx0).hasDerivAt (hj x hx)
    rw [(hv.congr_of_eventuallyEq (he x hx)).deriv, hs.deriv_eq_velocity hx, sub_add_cancel,
      regularCenterSource, regularCenterSource, hs.deriv_eq_velocity hx]

end IsRegularCenterSolution

end NLW
