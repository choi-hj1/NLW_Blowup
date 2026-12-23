module

public import NLW.Radial.JoinedPhysicalModalEquation

import NLW.Radial.OuterPairingConversion
import NLW.Radial.JetBox
import all NLW.Radial.Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Separated Dirichlet modes from the actual physical collar -/

public section

open Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace NLW

variable {ε ℓ α : ℝ} {v : ℝ → ℝ}

local notation "K" => radialCut ε
local notation "a" => (-3 * K / ε)
local notation "R" => radialXi α (ε ^ 2 * ℓ) K
local notation "S" => radialOuterRadius ε ℓ α
local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "A" => (fun y => radialA α (v y))
local notation "κ" => radialKappa α (ε ^ 2 * ℓ)
local notation "χ" => (fun y => (κ y - 1) / ε)
local notation "r" => (fun y => ∫ u in (0 : ℝ)..y, (A u)⁻¹)

/-- The normalized clock time at the physical interface. -/
@[expose] noncomputable def physicalJoinedSeamTime (ε ℓ α : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..radialXi α (ε ^ 2 * ℓ) (radialCut ε), (radialA α (v u))⁻¹

local notation "rc" => physicalJoinedSeamTime ε ℓ α v

/-- The normalized clock reaches the prescribed interface radius. -/
theorem PhysicalJoinedCollarData.clock_seam (data : PhysicalJoinedCollarData ε ℓ α v) :
    data.clock rc = R :=
  data.clock_left_inv R

/-- The interface is a positive distance from the clock origin. -/
theorem PhysicalJoinedCollarData.seam_time_pos (data : PhysicalJoinedCollarData ε ℓ α v) :
    0 < rc :=
  data.clock_strictMono.lt_iff_lt.mp (by rw [data.clock_zero, data.clock_seam]; exact data.radius_pos)

/-- The physical clock is smooth, by bootstrapping its first-order equation. -/
theorem PhysicalJoinedCollarData.contDiff_clock (data : PhysicalJoinedCollarData ε ℓ α v)
    (hα : 0 < α) (hα₁ : α < 1) : ContDiff ℝ ∞ data.clock := by
  have hv := data.slope_smooth
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.sub (contDiff_const.mul (hv.pow 2))).div
      (contDiff_const.sub (hv.pow 2)) fun y =>
        (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds y).1.ne'
  have hd : deriv data.clock = A ∘ data.clock :=
    funext fun t => (data.clock_deriv t).deriv
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact data.clock_smooth.of_le (by norm_num)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, hd]
    exact ⟨fun t => (data.clock_deriv t).differentiableAt,
      fun hn => by simp at hn, ((contDiff_infty.mp hA) n).comp ih⟩

/-- The regular logarithmic amplitude remainder, pulled back to the physical clock,
has a smooth extension through the origin. -/
theorem PhysicalJoinedCollarData.exists_clock_remainder (data : PhysicalJoinedCollarData ε ℓ α v)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ ∀ t > 0,
      q t = (1 - A (data.clock t)) * Real.coth (data.clock t) +
        A (data.clock t) - radialConjugationB α := by
  have hden y := (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds y).1.ne'
  obtain ⟨q, hq, heq⟩ :=
    exists_smooth_radialConjugationRemainder (α := α) data.slope_smooth data.slope_odd hden
  have hpos (t : ℝ) (ht : 0 < t) : 0 < data.clock t := by
    rw [← data.clock_zero]
    exact data.clock_strictMono ht
  exact ⟨q ∘ data.clock, hq.comp (data.contDiff_clock hα hα₁),
    fun t ht => heq _ (hpos t ht).ne'⟩

/-- The ball clock remains in the physical radial interval up to the seam. -/
theorem PhysicalJoinedCollarData.clock_mapsTo_ball (data : PhysicalJoinedCollarData ε ℓ α v) :
    MapsTo data.clock (Icc 0 rc) (Icc (-R) R) := by
  intro t ht
  have hlo := data.clock_strictMono.monotone ht.1
  have hhi := data.clock_strictMono.monotone ht.2
  rw [data.clock_zero] at hlo
  rw [data.clock_seam] at hhi
  exact ⟨(neg_nonpos.mpr data.radius_pos.le).trans hlo, hhi⟩

/-- Each labeled separated source has a Dirichlet shot on the actual geometry.
The sources are the original half-scaled generators on their original intervals. -/
theorem PhysicalJoinedCollarData.nonempty_separatedModeFamily
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) (Ω : ℝ × ℝ) :
    Nonempty (∀ i : JoinedSeparatedModeIndex R a (c).xc,
      PhysicalJoinedDirichletMode ε α a R K S v c
        i.frequency Ω i.degree i.harmonic i.ball i.shell) := by
  have hK : 1 / 2 < K := (by norm_num : (1 / 2 : ℝ) < 1).trans_le data.cut_ge_one
  obtain ⟨hχ, hχ', _, _⟩ := exists_physical_joined_collar (v := v)
    hε hℓ hα hK rfl data.shell_lt
  apply Classical.nonempty_pi.mpr
  intro i
  have hsmooth : ContDiff ℝ ∞ i.shell := by
    rcases i with ⟨p, j | j⟩
    · exact contDiff_const
    · exact contDiff_const.mul j.val.smooth_radial
  have hball : ∀ᶠ y in 𝓝 R, i.ball y = 0 := by
    rcases i with ⟨p, j | j⟩
    · exact j.val.eventually_divided_eq_zero.mono fun y hy => by
        change (p.1 j.val / 2) * j.val.divided y = 0
        rw [hy, mul_zero]
    · exact Filter.Eventually.of_forall fun _ => rfl
  have hshell : ∀ᶠ y in 𝓝 R, i.shell (χ y) = 0 := by
    rcases i with ⟨p, j | j⟩
    · exact Filter.Eventually.of_forall fun _ => rfl
    · exact (j.val.eventually_radial_comp_eq_zero hχ'.continuousAt hχ).mono fun y hy => by
        change (p.2 j.val / 2) * j.val.radial (χ y) = 0
        rw [hy, mul_zero]
  obtain ⟨_, _, _, _, _, sol, _⟩ := data.exists_dirichlet_mode hε hℓ hα hα₁ i.frequency Ω
    i.isSolidHarmonic i.ball_smooth_even.1 i.ball_smooth_even.2 hsmooth.contDiffOn hball hshell
  exact ⟨sol⟩

/-- A simultaneous choice of shots on the separated index of the physical weak inverse. -/
noncomputable def PhysicalJoinedCollarData.separatedModeFamily
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) (Ω : ℝ × ℝ)
    (i : JoinedSeparatedModeIndex R a (c).xc) :
    PhysicalJoinedDirichletMode ε α a R K S v c
      i.frequency Ω i.degree i.harmonic i.ball i.shell :=
  Classical.choice (data.nonempty_separatedModeFamily hε hℓ hα hα₁ Ω) i

/-- The shell reference radius in the physical modal norm is positive. -/
theorem PhysicalJoinedCollarData.outerRadius_pos (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) : 0 < S :=
  div_pos (Real.sinh_pos_iff.mpr data.unit_radius_pos) hε

/-- The principal coefficient is differentiable and nonzero on the entire
extended shell interval used for the modal energy. -/
theorem PhysicalJoinedCollarData.shell_principal_regular (data : PhysicalJoinedCollarData ε ℓ α v) :
    ∀ x ∈ Icc a (c).xc, DifferentiableAt ℝ (c).P x ∧ (c).P x ≠ 0 :=
  fun x hx => ⟨(data.shell_coefficients x hx).1.differentiableAt (by simp),
    (data.shell_coefficients x hx).2.2.2.1.ne'⟩

/-- The clock pulled back to the shell reaches the native seam abscissa. -/
theorem PhysicalJoinedCollarData.outerCoordinate_seam (data : PhysicalJoinedCollarData ε ℓ α v)
    (hℓ : 0 < ℓ) (hα : 0 < α) (hε : 0 < ε) :
    radialOuterCoordinate ε α (ε ^ 2 * ℓ) data.clock rc = (c).xc := by
  change (κ (data.clock rc) - 1) / ε = (K - 1) / ε
  rw [data.clock_seam, radialKappa_radialXi hα (mul_pos (pow_pos hε 2) hℓ)
    (zero_lt_one.trans_le data.cut_ge_one)]

/-- The seam matches the drift, angular and potential coefficients in the
clock normalization of the separated weak inverse. -/
theorem PhysicalJoinedCollarData.inverse_seam_coefficients
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) :
    let b := localizedBallCoefficients α data.clock (A ∘ data.clock)
    b.s = (c).k ∧ b.B = (c).B ∧
      b.C rc * S ^ 2 * ε ^ 2 / (c).P (c).xc = (c).b (c).xc ∧
      (c).q (c).xc = ε ^ 2 * b.Q rc / (4 * (c).P (c).xc) := by
  intro b
  have hr : 0 < data.clock rc := data.clock_seam.symm ▸ data.radius_pos
  obtain ⟨hv, hv₁⟩ := data.slope_bounds _ hr
  have hκ : κ (data.clock rc) = K := by
    rw [data.clock_seam, radialKappa_radialXi hα (mul_pos (pow_pos hε 2) hℓ)
      (zero_lt_one.trans_le data.cut_ge_one)]
  have hk : 1 / 2 ≤ κ (data.clock rc) := by
    rw [hκ]
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans data.cut_ge_one
  obtain ⟨_, _, _, hb, hq⟩ := radial_outer_physical_coefficients
    hε hℓ hα hα₁ hr data.unit_radius_pos hv hv₁ hk
  rw [data.outerCoordinate_seam hℓ hα hε] at hb hq
  exact ⟨rfl, rfl, hb, hq⟩

/-- The smooth remainder gives matching clock values and derivatives for
every shot. The derivative uses the conormal with the reversed shell sign. -/
theorem PhysicalJoinedCollarData.exists_separatedModeFamily_clock_match
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) (Ω : ℝ × ℝ) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      (∀ t > 0, q t = (1 - A (data.clock t)) * Real.coth (data.clock t) +
        A (data.clock t) - radialConjugationB α) ∧
      ∃ f : ∀ i : JoinedSeparatedModeIndex R a (c).xc,
        PhysicalJoinedDirichletMode ε α a R K S v c
          i.frequency Ω i.degree i.harmonic i.ball i.shell,
        ∀ i,
          let B := (f i).ballClockAmplitude rc data.clock q
            (radialConjugationShift α rc (v ∘ data.clock))
          B rc = (f i).shellAmplitude (c).xc ∧
            derivWithin B (Icc 0 rc) rc = ((-2 / ε : ℝ) : ℂ) * (f i).shellFlux (c).xc := by
  obtain ⟨q, hq, hrem⟩ := data.exists_clock_remainder hα hα₁
  let f := data.separatedModeFamily hε hℓ hα hα₁ Ω
  refine ⟨q, hq, hrem, f, fun i => by
    have hmatch := data.mode_ballClockAmplitude_seam (f i) hε hℓ hα hα₁
      data.seam_time_pos data.clock_seam data.clock_mapsTo_ball data.clock_smooth.continuous
      hq.continuous (hrem rc data.seam_time_pos) (data.clock_deriv rc)
    simpa only [Function.comp_apply, data.outerCoordinate_seam hℓ hα hε] using hmatch⟩

/-- The clock inverse is continuous, with derivative given by the reciprocal
of the physical radial coefficient. -/
theorem PhysicalJoinedCollarData.hasDerivAt_clockInverse
    (data : PhysicalJoinedCollarData ε ℓ α v) (hα : 0 < α) (hα₁ : α < 1) (y : ℝ) :
    HasDerivAt r (A y)⁻¹ y := by
  have hA : Continuous A :=
    (continuous_const.sub (continuous_const.mul (data.slope_smooth.continuous.pow 2))).div
      (continuous_const.sub (data.slope_smooth.continuous.pow 2)) fun z =>
        (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds z).1.ne'
  exact (hA.inv₀ fun z =>
    (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds z).2.1.ne'
    ).integral_hasStrictDerivAt 0 y |>.hasDerivAt

/-- Both clock charts have continuous inverses on a common, positive-width collar.
The quadratic test from the native weak inverse is positive at the interface. -/
theorem PhysicalJoinedCollarData.exists_inverse_clock_collar
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) (Ω : ℝ × ℝ) :
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) data.clock
    ∃ s t : ℝ, 0 < s ∧ s < rc ∧ rc < t ∧
      (∀ u ∈ Icc rc t, 1 / 2 ≤ κ (data.clock u)) ∧
      a ≤ X t ∧ X t < (c).xc ∧ MapsTo X (Icc rc t) (Icc (X t) (c).xc) ∧
      ContinuousOn r (Icc (data.clock s) R) ∧
      MapsTo r (Icc (data.clock s) R) (Icc s rc) ∧
      (∀ u ∈ Icc s rc, r (data.clock u) = u) ∧
      ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc (X t) (c).xc) ∧
        MapsTo ρ (Icc (X t) (c).xc) (Icc rc t) ∧
        (∀ u ∈ Icc rc t, ρ (X u) = u) ∧
        0 < (joinedCollarQuadraticTest ε Ω s t).radial rc := by
  intro X
  have hrc := data.seam_time_pos
  have hc : rc ∈ Ioo 0 (rc + 1) := ⟨hrc, lt_add_one _⟩
  obtain ⟨t, ht, hmap, hphys⟩ := data.exists_mode_clock_collar hε hℓ hα hα₁
    hc data.shell_lt data.clock_smooth.continuous data.clock_seam
    (fun u _ => data.clock_deriv u)
  let s := rc / 2
  have hs : 0 < s := by dsimp [s]; linarith only [hrc]
  have hsc : s < rc := by dsimp [s]; linarith only [hrc]
  have hK : 1 / 2 < K := (by norm_num : (1 / 2 : ℝ) < 1).trans_le data.cut_ge_one
  obtain ⟨_, _, hanti, _⟩ :=
    exists_physical_joined_collar (v := v) hε hℓ hα hK rfl data.shell_lt
  have hX : StrictAnti X := hanti.comp_strictMono data.clock_strictMono
  have hXc : X rc = (c).xc := data.outerCoordinate_seam hℓ hα hε
  have hxt := hmap (show t ∈ Icc rc t from ⟨ht.1.le, le_rfl⟩)
  have hr : Continuous r := continuous_iff_continuousAt.mpr fun y =>
    (data.hasDerivAt_clockInverse hα hα₁ y).continuousAt
  have hrmono : StrictMono r := by
    intro x y hxy
    apply data.clock_strictMono.lt_iff_lt.mp
    rwa [data.clock_left_inv x, data.clock_left_inv y]
  let ρ := fun x => r (radialXi α (ε ^ 2 * ℓ) (1 + ε * x))
  have hscale (u : ℝ) : 1 + ε * X u = κ (data.clock u) := by
    change 1 + ε * ((κ (data.clock u) - 1) / ε) = κ (data.clock u)
    field_simp [hε.ne']
    ring
  have hpos (x : ℝ) (hx : x ∈ Icc (X t) (c).xc) : 0 < 1 + ε * x := by
    have hlow := hphys t ⟨ht.1.le, le_rfl⟩
    rw [← hscale] at hlow
    exact ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hlow).trans_le
      (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 hε.le) 1)
  have hL : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  have hrmap : MapsTo r (Icc (data.clock s) R) (Icc s rc) := by
    intro y hy
    exact ⟨(data.clock_right_inv s).symm ▸ hrmono.monotone hy.1, hrmono.monotone hy.2⟩
  have hρ : ContinuousOn ρ (Icc (X t) (c).xc) := by
    apply hr.comp_continuousOn
    unfold radialXi
    have hm : Continuous (fun x : ℝ => α * (ε ^ 2 * ℓ) * (1 + ε * x)) :=
      (continuous_const.add (continuous_id.const_mul ε)).const_mul _
    have hn (x : ℝ) (hx : x ∈ Icc (X t) (c).xc) :
        α * (ε ^ 2 * ℓ) * (1 + ε * x) ≠ 0 := (mul_pos (mul_pos hα hL) (hpos x hx)).ne'
    have hone : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc (X t) (c).xc) := continuousOn_const
    have hf := hone.div hm.continuousOn hn
    exact (hf.log fun x hx => div_ne_zero one_ne_zero (hn x hx)).div_const 2
  have hρmap : MapsTo ρ (Icc (X t) (c).xc) (Icc rc t) := by
    intro x hx
    have hi : X (ρ x) = x := by
      change (κ (data.clock (r (radialXi α (ε ^ 2 * ℓ) (1 + ε * x)))) - 1) / ε = x
      rw [data.clock_left_inv _, radialKappa_radialXi hα hL (hpos x hx)]
      field_simp [hε.ne']
      ring
    exact ⟨hX.le_iff_ge.mp (by rw [hi, hXc]; exact hx.2),
      hX.le_iff_ge.mp (by rw [hi]; exact hx.1)⟩
  have hρX (u : ℝ) : ρ (X u) = u := by
    change r (radialXi α (ε ^ 2 * ℓ) (1 + ε * X u)) = u
    rw [hscale, radialXi_radialKappa hα hL]
    exact data.clock_right_inv u
  exact ⟨s, t, hs, hsc, ht.1, hphys, hxt.1, (hX ht.1).trans_eq hXc,
    fun u hu => ⟨hX.antitone hu.2, (hX.antitone hu.1).trans_eq hXc⟩, hr.continuousOn,
    hrmap, fun u _ => data.clock_right_inv u, ρ, hρ, hρmap, fun u _ => hρX u,
    joinedCollarQuadraticTest_radial_pos hsc ht.1⟩

/-- The seam-normalized amplitude and shift have the spatial derivatives used
by the separated shooting problem. -/
theorem PhysicalJoinedCollarData.normalized_seam_profiles
    (data : PhysicalJoinedCollarData ε ℓ α v) (hα : 0 < α) (hα₁ : α < 1) :
    let d := radialConjugationAmplitude α rc data.clock ∘ r
    let H := radialConjugationShift α rc (v ∘ data.clock) ∘ r
    d R = 1 ∧ H R = 0 ∧
      HasDerivAt d (radialConjugationLogRate α R / A R) R ∧
      HasDerivAt H (radialConjugationShiftRate α (v R) / A R) R := by
  intro d H
  have hrc := data.seam_time_pos
  have hc : rc ∈ Ioo 0 (rc + 1) := ⟨hrc, lt_add_one _⟩
  have hpos : MapsTo data.clock (Ioo 0 (rc + 1)) (Ioi 0) := fun u hu => by
    change 0 < data.clock u
    rw [← data.clock_zero]
    exact data.clock_strictMono hu.1
  have hd := hasDerivAt_radialConjugationAmplitude (α := α)
    data.clock_smooth.continuous.continuousOn hpos hc hc
  have hH := hasDerivAt_radialConjugationShift (α := α)
    (data.slope_smooth.continuous.comp data.clock_smooth.continuous).continuousOn hc hc
  have hr := data.hasDerivAt_clockInverse hα hα₁ R
  rw [radialConjugationAmplitude_base, one_mul, data.clock_seam] at hd
  simp only [Function.comp_apply, data.clock_seam] at hH
  exact ⟨radialConjugationAmplitude_base α rc data.clock,
    radialConjugationShift_base α rc (v ∘ data.clock),
    by simpa only [div_eq_mul_inv] using hd.comp R hr,
    by simpa only [div_eq_mul_inv] using hH.comp R hr⟩

/-- The native weak-equation pairings act on the data-selected singleton
shots on one common collar, for every separated equation test. -/
theorem PhysicalJoinedCollarData.exists_separatedMode_weakEquationPairings
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) (Ω : ℝ × ℝ)
    [DecidableEq (JoinedSeparatedModeIndex R a (c).xc)] :
    let f := data.separatedModeFamily hε hℓ hα hα₁ Ω
    let energy := fun i : JoinedSeparatedModeIndex R a (c).xc => joinedPhysicalFiniteEnergy f (fun j => j.isSolidHarmonic.contDiff)
      {i} data.radius_pos data.shell_lt data.shell_principal_regular
    let source : JoinedSeparatedModeIndex R a (c).xc → JoinedL2Source R a (c).xc S 1 1 := joinedPhysicalModeSource
      JoinedSeparatedModeIndex.frequency JoinedSeparatedModeIndex.degree
      JoinedSeparatedModeIndex.harmonic JoinedSeparatedModeIndex.ball JoinedSeparatedModeIndex.shell
      (fun i => i.isSolidHarmonic.contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) data.slope_smooth (fun x _ =>
        (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds x).1.ne')).continuousOn
      (fun i => i.ball_smooth_even.1.continuousOn.mono
        (Icc_subset_Icc_left (neg_nonpos.mpr data.radius_pos.le)))
      (fun i => i.shell_continuous.continuousOn)
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) data.clock
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      (∀ u > 0, q u = (1 - A (data.clock u)) * Real.coth (data.clock u) +
        A (data.clock u) - radialConjugationB α) ∧
    ∃ s t : ℝ, 0 < s ∧ s < rc ∧ rc < t ∧
      0 < (joinedCollarQuadraticTest ε Ω s t).radial rc ∧
      let Q := JoinedCollarEquationTest ε Ω s t
      ∃ (lhs : Q → JoinedPhysicalModalL2 R a (c).xc S →L[ℝ] ℝ)
        (rhs : Q → JoinedL2Source R a (c).xc S 1 1 →L[ℝ] ℝ),
        (∀ θ i, lhs θ (energy i) = rhs θ (source i)) ∧
        (∀ θ i, rhs θ (source i) =
          joinedModalTest S (joinedProductTest θ.phase θ.sphere θ.sphere_smooth.continuous)
            i.frequency i.isSolidHarmonic.contDiff.continuous
            ((∫ u in s..rc, normalizedBallModeFactor α (matchedBallFrequency i.frequency Ω ε)
              rc v data.clock u *
              ((A (data.clock u) : ℂ) ^ 2 * (data.clock u : ℂ) ^ i.degree * i.ball (data.clock u)) *
              (θ.radial u : ℂ)) +
             ∫ u in rc..t, ((4 * (c).P (X u) / ε ^ 2 : ℝ) : ℂ) * i.shell (X u) * (θ.radial u : ℂ))) ∧
        ∀ θ i,
          let B := (f i).ballClockAmplitude rc data.clock q
            (radialConjugationShift α rc (v ∘ data.clock))
          let U := derivWithin B (Icc 0 rc)
          let P := (f i).shellAmplitude ∘ X
          let V := fun u => ((-2 / ε : ℝ) : ℂ) * (f i).shellFlux (X u)
          let term := joinedClockEquationEnergyTerm (localizedBallCoefficients α data.clock
            (A ∘ data.clock)) (matchedBallFrequency i.frequency Ω ε) i.degree
            (fun u => (θ.radial u : ℂ))
          lhs θ (energy i) =
            -joinedModalTest S (joinedProductTest θ.phase θ.sphere θ.sphere_smooth.continuous)
              i.frequency i.isSolidHarmonic.contDiff.continuous
              ((∫ u in s..rc, term B U u) + ∫ u in rc..t, term P V u) := by
  intro f energy source X
  obtain ⟨q, hq, hrem⟩ := data.exists_clock_remainder hα hα₁
  obtain ⟨s, t, hs, hsc, hct, hphys, hau, hut, hX, hρb, hρbmap, hρbξ, ρ, hρ, hρmap, hρX, hquad⟩ :=
    data.exists_inverse_clock_collar hε hℓ hα hα₁ Ω
  have hpos : MapsTo data.clock (Ioo 0 (t + 1)) (Ioi 0) := fun u hu => by
    change 0 < data.clock u
    rw [← data.clock_zero]
    exact data.clock_strictMono hu.1
  have hden (u : ℝ) : 1 - v (data.clock u) ^ 2 ≠ 0 :=
    (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds (data.clock u)).1.ne'
  have htest (θ : JoinedCollarEquationTest ε Ω s t) :=
    data.exists_joinedPhysicalWeakEquationPairing
      (ι := JoinedSeparatedModeIndex R a (c).xc) f (fun i => i.isSolidHarmonic)
      hε hℓ hα hα₁ data.shell_lt data.shell_principal_regular (data.outerRadius_pos hε).ne'
      hs hsc hct (lt_add_one t) (data.contDiff_clock hα hα₁) data.clock_zero data.clock_seam
      hpos (data.clock_strictMono.strictMonoOn _) (fun u _ => hden u) (fun u _ => data.clock_deriv u)
      hq (fun u hu => hrem u hu.1) (fun i => i.ball_smooth_even.1)
      (fun i => i.shell_continuous.continuousOn) hphys hau hut.le hX
      hρb hρbmap hρbξ hρ hρmap hρX θ.phase θ.phaseDeriv θ.phase_hasDeriv
      θ.sphere_smooth θ.radial_smooth θ.radial_left θ.radial_right
  let lhs := fun θ => Classical.choose (htest θ)
  let rhs := fun θ => Classical.choose (Classical.choose_spec (htest θ))
  have hspec (θ : JoinedCollarEquationTest ε Ω s t) :=
    Classical.choose_spec (Classical.choose_spec (htest θ))
  exact ⟨q, hq, hrem, s, t, hs, hsc, hct, hquad, lhs, rhs,
    fun θ i => (hspec θ).1 i, fun θ i => (hspec θ).2.1 i, fun θ i => (hspec θ).2.2 i⟩

end NLW
