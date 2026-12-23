module

public import NLW.Radial.JoinedPhysicalCoreLinear
public import NLW.Radial.JoinedLocalMultiplierSeam

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Weak transmission of a physical shooting mode on the common collar -/

public section

open Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace NLW

private theorem integral_mul_add_mul_deriv {u u' : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hu : ContinuousOn u (Icc s t)) (hu' : ContinuousOn u' (Icc s t))
    (hD : ∀ r ∈ Ioo s t, HasDerivAt u (u' r) r)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (∫ r in s..t, u r * deriv φ r + u' r * φ r) = u t * φ t - u s * φ s := by
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hu.mul hφ.continuous.continuousOn)
  · intro r hr
    exact ((hD r hr).mul (hφ.differentiable_one r).hasDerivAt).congr_deriv (by ring)
  · exact ((hu.mul hφ'.continuousOn).add (hu'.mul hφ.continuous.continuousOn)).intervalIntegrable_of_Icc hst

/-- Two classical radial branches with the same flux have no interior boundary
term when tested against a single smooth function on their common interval. -/
theorem integral_mul_add_mul_deriv_of_seam {s c t : ℝ} (hsc : s ≤ c) (hct : c ≤ t)
    {u v u' v' : ℝ → ℂ}
    (hu : ContinuousOn u (Icc s c)) (hv : ContinuousOn v (Icc c t))
    (hu' : ContinuousOn u' (Icc s c)) (hv' : ContinuousOn v' (Icc c t))
    (huD : ∀ r ∈ Ioo s c, HasDerivAt u (u' r) r)
    (hvD : ∀ r ∈ Ioo c t, HasDerivAt v (v' r) r)
    (hmatch : u c = v c) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (∫ r in s..c, u r * deriv φ r + u' r * φ r) +
      (∫ r in c..t, v r * deriv φ r + v' r * φ r) =
        v t * φ t - u s * φ s := by
  rw [integral_mul_add_mul_deriv hsc hu hu' huD hφ,
    integral_mul_add_mul_deriv hct hv hv' hvD hφ, hmatch]
  ring

section PhysicalMode

variable {ε ℓ α a rc : ℝ} {v ξ q : ℝ → ℝ}
  {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "K" => radialCut ε
local notation "R" => radialXi α (ε ^ 2 * ℓ) K
local notation "S" => radialOuterRadius ε ℓ α
local notation "A" => (fun r => radialA α (v (ξ r)))
local notation "X" => radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
local notation "b" => localizedBallCoefficients α ξ A
local notation "ν" => matchedBallFrequency m Ω ε
local notation "H" => radialConjugationShift α rc (v ∘ ξ)

variable (f : PhysicalJoinedDirichletMode ε α a (radialXi α (ε ^ 2 * ℓ) (radialCut ε))
  (radialCut ε) (radialOuterRadius ε ℓ α) v (radialOuterCoefficients ε ℓ α v) m Ω l Y h g)

local notation "B" => f.ballClockAmplitude rc ξ q H
local notation "F" => (f.shellAmplitude ∘ X)
local notation "J" => (fun r => ((-2 / ε : ℝ) : ℂ) * f.shellFlux (X r))

/-- The normalized ball value and clock derivative match the shell value and
transported conormal at the physical interface. -/
theorem PhysicalJoinedCollarData.mode_ballClockAmplitude_seam
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hrc : 0 < rc) (hξc : ξ rc = R)
    (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (hξcont : Continuous ξ) (hq : Continuous q)
    (hq' : q rc = (1 - A rc) * Real.coth (ξ rc) + A rc - radialConjugationB α)
    (hξ : HasDerivAt ξ (A rc) rc) :
    B rc = F rc ∧ derivWithin B (Icc 0 rc) rc = J rc := by
  have hX : X rc = (c).xc := by
    change (radialKappa α (ε ^ 2 * ℓ) (ξ rc) - 1) / ε = (K - 1) / ε
    rw [hξc, radialKappa_radialXi hα (mul_pos (pow_pos hε _) hℓ)
      (zero_lt_one.trans_le data.cut_ge_one)]
  have hR := data.radius_pos
  have hbase := joinedRegularAmplitude_base (q := q) (hξc.symm ▸ hR.ne')
  have hHz : H rc = 0 := intervalIntegral.integral_same
  have hHd : HasDerivAt H (radialConjugationShiftRate α (v (ξ rc))) rc :=
    ((continuous_const.mul (data.slope_smooth.continuous.comp hξcont)).sub
      continuous_const).integral_hasStrictDerivAt rc rc |>.hasDerivAt
  have hval := f.matched.value_match
  have hA : radialA α (v R) ≠ 0 :=
    (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds R).2.1.ne'
  have hflux : ((-2 / ε : ℝ) : ℂ) * f.shellFlux (c).xc =
      (radialA α (v R) : ℂ) * ballToShellModeSlope l ν R
        (radialConjugationLogRate α R / radialA α (v R))
        (radialConjugationShiftRate α (v R) / radialA α (v R))
        (f.ballAmplitude R) (f.ballSlope R) := by
    rw [f.matched.flux_match, (data.seam_coefficients hε hℓ hα hα₁).1]
    push_cast
    have hK : (K : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le data.cut_ge_one).ne'
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne', hK]
  constructor
  · simp only [PhysicalJoinedDirichletMode.ballClockAmplitude, hbase, hHz, Complex.ofReal_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, comp_apply, hX, hval, hξc]
  · have hder := f.hasDerivWithinAt_ballClockAmplitude (rc := rc) hmap ⟨hrc.le, le_rfl⟩ hq
      (hξc.symm ▸ hR.ne') hξ hq' hHd
    change derivWithin B (Icc 0 rc) rc = ((-2 / ε : ℝ) : ℂ) * f.shellFlux (X rc)
    rw [hder.derivWithin (uniqueDiffOn_Icc hrc rc ⟨hrc.le, le_rfl⟩), hX, hflux]
    rw [hξc, hbase, hHz, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    unfold ballToShellModeSlope
    push_cast
    field_simp [hA, Complex.ofReal_ne_zero.mpr hA]
    ring

/-- A physical shell interval extends a positive distance past the matching
radius in the common clock. The bounds place that interval inside the
range where the physical coefficient identities hold. -/
theorem PhysicalJoinedCollarData.exists_mode_clock_collar
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    {T : ℝ} (hc : rc ∈ Ioo 0 T) (ha : a < (c).xc)
    (hξ : Continuous ξ) (hξc : ξ rc = R)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A r) r) :
    ∃ t ∈ Ioo rc T, MapsTo X (Icc rc t) (Icc a (c).xc) ∧
      ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r) := by
  have hK : 1 / 2 < K := (by norm_num : (1 / 2 : ℝ) < 1).trans_le data.cut_ge_one
  obtain ⟨_, _, _, δ, hδ, hχ, hκ⟩ :=
    exists_physical_joined_collar (v := v) hε hℓ hα hK rfl ha
  have hmono : StrictMonoOn ξ (Ioo 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..) hξ.continuousOn
    intro r hr
    rw [interior_Ioo] at hr
    rw [(hclock r hr).deriv]
    exact (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds (ξ r)).2.1
  have hnearξ : ∀ᶠ r in 𝓝 rc, ξ r < R + δ :=
    hξ.continuousAt (Iio_mem_nhds (hξc.symm ▸ lt_add_of_pos_right R hδ))
  have hnear : ∀ᶠ r in 𝓝 rc, ξ r < R + δ ∧ r < T :=
    hnearξ.and (Iio_mem_nhds hc.2)
  obtain ⟨t, hct, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hnear)
  have ht := (hsub ⟨hct.le, le_rfl⟩).2
  have hm (r : ℝ) (hr : r ∈ Icc rc t) : ξ r ∈ Icc R (R + δ) :=
    ⟨hξc ▸ hmono.monotoneOn hc ⟨hc.1.trans_le hr.1, (hsub hr).2⟩ hr.1, (hsub hr).1.le⟩
  exact ⟨t, ⟨hct, ht⟩, fun r hr => hχ (hm r hr), fun r hr => (hκ _ (hm r hr)).le⟩

/-- The shell integral in the common clock includes the positive Jacobian
`2P/ε` and reverses its radial endpoints. -/
theorem PhysicalJoinedCollarData.integral_clock_to_shell
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    {t : ℝ} (hct : rc ≤ t) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Icc rc t) (Ioi 0))
    (hclock : ∀ r ∈ Icc rc t, HasDerivAt ξ (A r) r)
    (hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    {G : ℝ → ℂ} (hG : ContinuousOn G (X '' Icc rc t)) :
    (∫ r in rc..t, (2 * (c).P (X r) / ε) • G (X r)) = ∫ x in X t..(c).xc, G x := by
  have hX : X rc = (c).xc := by
    change (radialKappa α (ε ^ 2 * ℓ) (ξ rc) - 1) / ε = (K - 1) / ε
    rw [hξc, radialKappa_radialXi hα (mul_pos (pow_pos hε _) hℓ)
      (zero_lt_one.trans_le data.cut_ge_one)]
  have hp (r : ℝ) (hr : r ∈ Icc rc t) :
      (c).P (X r) = radialKappa α (ε ^ 2 * ℓ) (ξ r) * A r := by
    obtain ⟨hv, hv₁⟩ := data.slope_bounds _ (hξpos hr)
    exact (physical_joined_collar_principal hε hℓ hα hα₁ (hξpos hr)
      data.unit_radius_pos hv hv₁ (hphysical r hr)).1
  have hD (r : ℝ) (hr : r ∈ Icc rc t) : HasDerivAt X (-(2 * (c).P (X r) / ε)) r := by
    rw [hp r hr]
    exact hasDerivAt_radialOuterCoordinate (hclock r hr)
  have hξcont : ContinuousOn ξ (Icc rc t) :=
    fun r hr => (hclock r hr).continuousAt.continuousWithinAt
  have hκ : ContinuousOn (fun r => radialKappa α (ε ^ 2 * ℓ) (ξ r)) (Icc rc t) :=
    fun r hr => ((hasDerivAt_radial_kappa α (ε ^ 2 * ℓ) (ξ r)).continuousAt.comp
      (hclock r hr).continuousAt).continuousWithinAt
  have hv := data.slope_smooth.continuous.comp_continuousOn hξcont
  have hA : ContinuousOn A (Icc rc t) :=
    (continuousOn_const.sub ((hv.pow 2).const_mul (1 + 2 * α))).div
      (continuousOn_const.sub (hv.pow 2))
      (fun r _ => (physical_clock_coefficient_bounds hα hα₁ data.slope_odd
        data.slope_bounds (ξ r)).1.ne')
  have hPc := (hκ.mul hA).congr hp
  have hd : ∀ r ∈ uIcc rc t, HasDerivAt X (-(2 * (c).P (X r) / ε)) r := by
    simpa only [uIcc_of_le hct] using hD
  have heq := intervalIntegral.integral_deriv_smul_comp' hd
    (by simpa only [uIcc_of_le hct, Pi.neg_def] using ((hPc.const_mul 2).div_const ε).neg)
    (by simpa only [uIcc_of_le hct] using hG)
  rw [hX, intervalIntegral.integral_symm (f := G) (X t) (c).xc] at heq
  simp only [neg_smul, Function.comp_apply, intervalIntegral.integral_neg] at heq
  exact neg_injective heq

/-- With a test pulled back from the shell, the clock forcing density
`4P/ε²` becomes the constant factor `2/ε` in the native shell integral. -/
theorem PhysicalJoinedCollarData.integral_clock_source_to_shell
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    {t : ℝ} (hct : rc ≤ t) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Icc rc t) (Ioi 0))
    (hclock : ∀ r ∈ Icc rc t, HasDerivAt ξ (A r) r)
    (hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    {g ψ : ℝ → ℂ}
    (hg : ContinuousOn g (X '' Icc rc t)) (hψ : ContinuousOn ψ (X '' Icc rc t)) :
    (∫ r in rc..t, ((4 * (c).P (X r) / ε ^ 2 : ℝ) : ℂ) * g (X r) * ψ (X r)) =
      ((2 / ε : ℝ) : ℂ) * (∫ x in X t..(c).xc, g x * ψ x) := by
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ r in rc..t, (2 * (c).P (X r) / ε) • (((2 / ε : ℝ) : ℂ) * (g (X r) * ψ (X r))) := by
      apply intervalIntegral.integral_congr
      intro r _
      simp only [Complex.real_smul]
      push_cast
      have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      field_simp [he]
      ring
    _ = _ := data.integral_clock_to_shell hε hℓ hα hα₁ hct hξc hξpos hclock hphysical
      ((hg.mul hψ).const_mul _)

section WeakIdentity

variable {s t T : ℝ}

local notation "U" => derivWithin B (Icc 0 rc)
local notation "D" => (((2 * BallCoefficients.B b : ℝ) : ℂ) + Complex.I * ((-2 * BallCoefficients.s b * ν : ℝ) : ℂ))
local notation "V" => (fun r => (((l : ℝ) * (l + 1) * BallCoefficients.C b r + BallCoefficients.Q b r : ℝ) : ℂ))
local notation "fB" => (fun r => normalizedBallModeFactor α ν rc v ξ r *
  ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r)))
local notation "fS" => (fun r => ((4 * OuterCoefficients.P c (X r) / ε ^ 2 : ℝ) : ℂ) * g (X r))

/-- On a common clock collar, the actual single mode satisfies both the weak
radial derivative relation and the weak modal equation. The angular term is
the spherical eigenvalue of degree `l`, and the drift uses the physical
Fourier frequency. Tests may be nonzero at the seam. -/
theorem PhysicalJoinedCollarData.mode_weak_clock_transmission
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hs : 0 < s) (hsc : s < rc) (hct : rc < t) (ht : t < T)
    (hξ : ContDiff ℝ ∞ ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (hmono : StrictMonoOn ξ (Icc 0 rc))
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A r) r)
    (hq : ContDiff ℝ ∞ q)
    (hq' : ∀ r ∈ Ioc 0 rc,
      q r = (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (hg : ContinuousOn g (Icc a (c).xc))
    (hX : MapsTo X (Icc rc t) (Icc a (c).xc))
    (hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : φ s = 0) (hφt : φ t = 0) :
    ((∫ r in s..rc, B r * deriv φ r + U r * φ r) +
      (∫ r in rc..t, F r * deriv φ r + J r * φ r) = 0) ∧
    ((∫ r in s..rc, U r * deriv φ r + (fB r - D * U r + V r * B r) * φ r) +
      (∫ r in rc..t, J r * deriv φ r + (fS r - D * J r + V r * F r) * φ r) = 0) := by
  have hrc := hs.trans hsc
  have hc : rc ∈ Ioo 0 T := ⟨hrc, hct.trans ht⟩
  have hR := data.radius_pos
  have hv := data.slope_smooth
  have ho := data.slope_odd
  have hcoeff := physical_clock_coefficient_bounds hα hα₁ ho data.slope_bounds
  have hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R) := by
    intro r hr
    have h0 := hmono.monotoneOn ⟨le_rfl, hrc.le⟩ hr hr.1
    have h1 := hmono.monotoneOn hr ⟨hrc.le, le_rfl⟩ hr.2
    rw [hξ₀] at h0
    rw [hξc] at h1
    exact ⟨(neg_nonpos.mpr hR.le).trans h0, h1⟩
  have hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0 := fun x _ => (hcoeff x).1.ne'
  have hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0 := fun x _ => (hcoeff x).2.1.ne'
  have hode (r : ℝ) (hr : r ∈ Ioo 0 T) :
      A r * deriv v (ξ r) = 2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r) :=
    data.slope_equation _ (hξpos hr)
  have hBc := f.contDiffOn_ballClockAmplitude hR hv hden hA hh hξ hq
    (contDiff_radialConjugationShift (α := α) (rc := rc) (hv.comp hξ)) hmap
  have hUc := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp hBc |>.2
  have hleft : Icc s rc ⊆ Icc 0 rc := Icc_subset_Icc_left hs.le
  have hleftPos : Icc s rc ⊆ Ioo 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans_lt hc.2⟩
  have hrightPos : Icc rc t ⊆ Ioo 0 T := fun _ hr => ⟨hrc.trans_le hr.1, hr.2.trans_lt ht⟩
  have hXc : Continuous X := by
    unfold radialOuterCoordinate radialKappa
    fun_prop
  have hFc : ContinuousOn F (Icc rc t) := f.smoothShell.continuousOn.comp hXc.continuousOn hX
  have hJc : ContinuousOn J (Icc rc t) :=
    (f.smoothFlux.continuousOn.comp hXc.continuousOn hX).const_mul _
  have hBc' := hBc.continuousOn.mono hleft
  have hUc' := hUc.continuousOn.mono hleft
  have hI (r : ℝ) (hr : r ∈ Ioo 0 rc) : Icc 0 rc ∈ 𝓝 r :=
    Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
  have hBD (r : ℝ) (hr : r ∈ Ioo s rc) : HasDerivAt B (U r) r :=
    ((hBc.differentiableOn (by simp) r (hleft (Ioo_subset_Icc_self hr))).hasDerivWithinAt).hasDerivAt
      (hI r ⟨hs.trans hr.1, hr.2⟩)
  have hUD (r : ℝ) (hr : r ∈ Ioo s rc) : HasDerivAt U (fB r - D * U r + V r * B r) r := by
    have hr' : r ∈ Ioo 0 rc := ⟨hs.trans hr.1, hr.2⟩
    have heq : U =ᶠ[𝓝 r] deriv B :=
      Filter.mem_of_superset (Ioo_mem_nhds hr'.1 hr'.2) (fun x hx => derivWithin_of_mem_nhds (hI x hx))
    have hd := ((hUc.differentiableOn (by simp) r (Ioo_subset_Icc_self hr')).hasDerivWithinAt).hasDerivAt
      (hI r hr')
    have hde : deriv U r = deriv (deriv B) r := heq.deriv_eq
    have hm := f.ballClockAmplitude_modalEquation hh hα hR hc hv ho (hξ.of_le (by simp)) hξ₀ hξc
      hξpos hmono hden hA hdenClock hclock hode hq' hr'
    change deriv (deriv B) r + D * deriv B r - V r * B r = fB r at hm
    apply hd.congr_deriv
    rw [derivWithin_of_mem_nhds (hI r hr'), hde, heq.eq_of_nhds]
    linear_combination hm
  have hshell (r : ℝ) (hr : r ∈ Ioo rc t) :
      HasDerivAt F (J r) r ∧ HasDerivAt J (fS r - D * J r + V r * F r) r := by
    have hr' := Ioo_subset_Icc_self hr
    have hrT := hrightPos hr'
    obtain ⟨hvp, hv₁⟩ := data.slope_bounds _ (hξpos hrT)
    have hD := IsComplexShellMode.physical_collar_clock_equations hε hℓ hα hα₁
      (hξpos hrT) data.unit_radius_pos hvp hv₁ (hphysical r hr') (hclock r hrT) hr'
      hX f.matched.shell
    have hn : Icc rc t ∈ 𝓝 r :=
      Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
    refine ⟨hD.1.hasDerivAt hn, (hD.2.hasDerivAt hn).congr_deriv (by push_cast; ring)⟩
  have hAc : Continuous A :=
    (continuous_const.sub (continuous_const.mul ((hv.continuous.comp hξ.continuous).pow 2))).div
      (continuous_const.sub ((hv.continuous.comp hξ.continuous).pow 2))
      (fun r => (hcoeff (ξ r)).1.ne')
  have hVc : ContinuousOn V (Icc s t) := by
    have hξp : MapsTo ξ (Icc s t) (Ioi 0) :=
      fun r hr => hξpos ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
    have hsinh : Continuous (fun r => Real.sinh (ξ r)) := Real.continuous_sinh.comp hξ.continuous
    have hdenom (r : ℝ) (hr : r ∈ Icc s t) : Real.sinh (ξ r) ^ 2 ≠ 0 :=
      pow_ne_zero _ (Real.sinh_pos_iff.mpr (hξp hr)).ne'
    have hC := hAc.continuousOn.div (hsinh.pow 2).continuousOn hdenom
    have hone : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc s t) := continuousOn_const
    have hQ := (hone.sub hAc.continuousOn).div (hsinh.pow 2).continuousOn hdenom
    exact Complex.continuous_ofReal.comp_continuousOn
      ((hC.const_mul ((l : ℝ) * (l + 1))).add (hQ.add continuousOn_const))
  have hfBc : ContinuousOn fB (Icc s rc) := by
    have hξp : MapsTo ξ (Icc s rc) (Ioi 0) := fun _ hr => hξpos (hleftPos hr)
    have hcoth : ContinuousOn (Real.coth ∘ ξ) (Icc s rc) := by
      simp only [Function.comp_def, Real.coth_eq_cosh_div_sinh]
      exact (Real.continuous_cosh.comp hξ.continuous).continuousOn.div
        (Real.continuous_sinh.comp hξ.continuous).continuousOn
        (fun r hr => (Real.sinh_pos_iff.mpr (hξp hr)).ne')
    have hlog : ContinuousOn (fun r => radialConjugationLogRate α (ξ r)) (Icc s rc) :=
      hcoth.sub continuousOn_const
    have hprim : ContinuousOn
        (fun r => ∫ u in rc..r, radialConjugationLogRate α (ξ u)) (Icc s rc) := by
      have hi := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hlog.intervalIntegrable_of_Icc hsc.le) (right_mem_uIcc : rc ∈ uIcc s rc)
      simpa only [uIcc_of_le hsc.le] using hi
    have hshift := (contDiff_radialConjugationShift (α := α) (rc := rc) (hv.comp hξ)).continuous
    have hhc := hh.continuousOn.comp hξ.continuous.continuousOn (fun r hr => hmap (hleft hr))
    unfold normalizedBallModeFactor radialConjugationAmplitude radialConjugationLogAmplitude
    change ContinuousOn (fun r => ((Real.exp (∫ u in rc..r, radialConjugationLogRate α (ξ u)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (ν : ℂ)) * (H r : ℂ)) *
      ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r))) (Icc s rc)
    have hex := Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hprim)
    have hphase := Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hshift).const_mul (-(Complex.I * (ν : ℂ))))
    have hAc' := (Complex.continuous_ofReal.comp hAc).pow 2
    have hξc' := (Complex.continuous_ofReal.comp hξ.continuous).pow l
    exact (hex.mul hphase.continuousOn).mul
      ((hAc'.continuousOn.mul hξc'.continuousOn).mul hhc)
  have hPc : ContinuousOn (fun r => (c).P (X r)) (Icc rc t) := by
    have he (r : ℝ) (hr : r ∈ Icc rc t) :
        (c).P (X r) = radialKappa α (ε ^ 2 * ℓ) (ξ r) * A r := by
      obtain ⟨hp, hp₁⟩ := data.slope_bounds _ (hξpos (hrightPos hr))
      exact (physical_joined_collar_principal hε hℓ hα hα₁ (hξpos (hrightPos hr))
        data.unit_radius_pos hp hp₁ (hphysical r hr)).1
    have hk : Continuous (fun r => radialKappa α (ε ^ 2 * ℓ) (ξ r)) :=
      continuous_iff_continuousAt.mpr fun r =>
        (hasDerivAt_radial_kappa α (ε ^ 2 * ℓ) (ξ r)).continuousAt.comp hξ.continuous.continuousAt
    exact (hk.mul hAc).continuousOn.congr he
  have hfSc : ContinuousOn fS (Icc rc t) :=
    (Complex.continuous_ofReal.comp_continuousOn ((hPc.const_mul 4).div_const _)).mul
      (hg.comp hXc.continuousOn hX)
  obtain ⟨hm, hm'⟩ := data.mode_ballClockAmplitude_seam f hε hℓ hα hα₁ hrc hξc hmap
    hξ.continuous hq.continuous (hq' rc ⟨hrc, le_rfl⟩) (hclock rc hc)
  constructor
  · simpa only [hφs, hφt, mul_zero, sub_zero] using
      integral_mul_add_mul_deriv_of_seam hsc.le hct.le hBc' hFc hUc' hJc
        hBD (fun r hr => (hshell r hr).1) hm hφ
  · have hVb := hVc.mono (Icc_subset_Icc_right hct.le)
    have hVs := hVc.mono (Icc_subset_Icc_left hsc.le)
    have hl : ContinuousOn (fun r => fB r - D * U r + V r * B r) (Icc s rc) :=
      (hfBc.sub (hUc'.const_mul D)).add (hVb.mul hBc')
    have hr : ContinuousOn (fun r => fS r - D * J r + V r * F r) (Icc rc t) :=
      (hfSc.sub (hJc.const_mul D)).add (hVs.mul hFc)
    simpa only [hφs, hφt, mul_zero, sub_zero] using
      integral_mul_add_mul_deriv_of_seam hsc.le hct.le hUc' hJc hl hr
        hUD (fun r hr => (hshell r hr).2) hm' hφ

end WeakIdentity

end PhysicalMode

end NLW
