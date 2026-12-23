module

public import NLW.Radial.ComplexRegularMode
public import NLW.Radial.OuterPairingConversion

import all NLW.Radial.ComplexRegularMode
import all NLW.Radial.Asymptotic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import NLW.Radial.HarmonicCenter
import NLW.Radial.BallOrigin
import NLW.Oscillator.LinearEvolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Radial Fourier flux and Dirichlet traces -/

public section

open Set MeasureTheory Filter
open scoped ContDiff Topology Interval ComplexConjugate

namespace NLW

/-- The radial pairing for the divergence equation with drift `B + i D`.
Its frequency-dependent coefficient agrees on the two sides of the physical interface. -/
@[expose] noncomputable def complexModeFlux (A B D : ℝ) (w p : ℂ) : ℝ :=
  A * ((conj w * p).re + (D / B) * (conj w * p).im) +
    (B + D / B * D) / 2 * (conj w * w).re

/-- The conjugate pairing with a frequency-dependent rotation gives a real
coercive flux identity. -/
theorem hasDerivAt_complexModeFlux {A : ℝ → ℝ} {w p : ℝ → ℂ} {x A' B D V : ℝ}
    {p' : ℂ} (hB : B ≠ 0)
    (hA : HasDerivAt A A' x) (hw : HasDerivAt w (p x) x) (hp : HasDerivAt p p' x)
    (he : (A x : ℂ) * p' + (A' + B + Complex.I * D) * p x - V * w x = 0) :
    HasDerivAt (fun t => complexModeFlux (A t) B D (w t) (p t))
      (A x * (conj (p x) * p x).re + V * (conj (w x) * w x).re) x := by
  have hc : HasDerivAt (fun t => conj (w t)) (conj (p x)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hw
  have hz := hc.mul hp
  have hn := hc.mul hw
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hz
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hz
  have hnr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hn
  have h := (hA.mul (hre.add (him.const_mul (D / B)))).add
    (hnr.const_mul ((B + D / B * D) / 2))
  refine h.congr_deriv ?_
  have heR := congrArg Complex.re he
  have heI := congrArg Complex.im he
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, zero_mul, mul_zero, zero_add, add_zero, sub_zero] at heR heI
  change A' * ((conj (w x) * p x).re + D / B * (conj (w x) * p x).im) +
    A x * ((conj (p x) * p x + conj (w x) * p').re +
      D / B * (conj (p x) * p x + conj (w x) * p').im) +
    (B + D / B * D) / 2 * (conj (p x) * w x + conj (w x) * p x).re = _
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  let d := D / B
  have hd : B * d = D := by dsimp [d]; field_simp
  change _ + A x * (_ + d * _) + (B + d * D) / 2 * _ = _
  linear_combination ((w x).re - d * (w x).im) * heR +
    ((w x).im + d * (w x).re) * heI -
    ((w x).re * (p x).im - (w x).im * (p x).re) * hd

private theorem complex_mode_density_nonneg {A V : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V)
    (w p : ℂ) :
    0 ≤ A * (conj p * p).re + V * (conj w * w).re := by
  have h (z : ℂ) : 0 ≤ (conj z * z).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith only [sq_nonneg z.re, sq_nonneg z.im]
  exact add_nonneg (mul_nonneg hA (h p)) (mul_nonneg hV (h w))

private theorem complexModeFlux_continuousOn {s : Set ℝ} {A : ℝ → ℝ} {w p : ℝ → ℂ} {B D : ℝ}
    (hA : ContinuousOn A s) (hw : ContinuousOn w s) (hp : ContinuousOn p s) :
    ContinuousOn (fun t => complexModeFlux (A t) B D (w t) (p t)) s := by
  have hc := Complex.conjCLE.continuous.comp_continuousOn hw
  have hre := Complex.continuous_re.comp_continuousOn (hc.mul hp)
  have him := Complex.continuous_im.comp_continuousOn (hc.mul hp)
  have hnr := Complex.continuous_re.comp_continuousOn (hc.mul hw)
  exact (hA.mul (hre.add (him.const_mul _))).add (hnr.const_mul _)

/-- The flux is monotone on a closed interval where both interior energy
densities are nonnegative. The differential equation is used in the interior. -/
theorem monotoneOn_complexModeFlux {a b B D : ℝ} {A V : ℝ → ℝ} {w p : ℝ → ℂ}
    (hB : B ≠ 0) (hA : ContinuousOn A (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (he : ∀ x ∈ Ioo a b, ∃ A' : ℝ, ∃ p' : ℂ,
      HasDerivAt A A' x ∧ HasDerivAt w (p x) x ∧ HasDerivAt p p' x ∧
      (A x : ℂ) * p' + (A' + B + Complex.I * D) * p x - V x * w x = 0)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ A x ∧ 0 ≤ V x) :
    MonotoneOn (fun t => complexModeFlux (A t) B D (w t) (p t)) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (complexModeFlux_continuousOn hA hw hp)
  · rw [interior_Icc]
    intro x hx
    obtain ⟨A', p', hA', hw', hp', hEq⟩ := he x hx
    exact (hasDerivAt_complexModeFlux hB hA' hw' hp' hEq).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨A', p', hA', hw', hp', hEq⟩ := he x hx
    rw [(hasDerivAt_complexModeFlux hB hA' hw' hp' hEq).deriv]
    exact complex_mode_density_nonneg (hpos x hx).1 (hpos x hx).2 _ _

/-- Integrating the conjugate pairing on an annulus gives the difference of
the two radial fluxes. The energy may be singular at the axis, so the lemma
requires integrability of the density on the chosen interval. -/
theorem integral_complexModeFlux_density {a b B D : ℝ} {A V : ℝ → ℝ} {w p : ℝ → ℂ}
    (hab : a ≤ b) (hB : B ≠ 0) (hA : ContinuousOn A (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (he : ∀ x ∈ Ioo a b, ∃ A' : ℝ, ∃ p' : ℂ,
      HasDerivAt A A' x ∧ HasDerivAt w (p x) x ∧ HasDerivAt p p' x ∧
      (A x : ℂ) * p' + (A' + B + Complex.I * D) * p x - V x * w x = 0)
    (hi : IntervalIntegrable
      (fun x => A x * (conj (p x) * p x).re + V x * (conj (w x) * w x).re) volume a b) :
    (∫ x in a..b, A x * (conj (p x) * p x).re + V x * (conj (w x) * w x).re) =
      complexModeFlux (A b) B D (w b) (p b) - complexModeFlux (A a) B D (w a) (p a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (complexModeFlux_continuousOn hA hw hp) (fun x hx => ?_) hi
  obtain ⟨A', p', hA', hw', hp', hEq⟩ := he x hx
  exact hasDerivAt_complexModeFlux hB hA' hw' hp' hEq

/-- A smooth regular quotient reconstructs the separated field in Cartesian
coordinates using the solid harmonic, including at the axis. -/
theorem contDiffOn_complex_solid_mode {R : ℝ} (hR : 0 < R) {P : Space → ℝ}
    (hP : ContDiff ℝ ∞ P) {u : ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ u (Icc (-R) R))
    (he : ∀ r ∈ Icc (-R) R, u (-r) = u r) (z : ℂ) :
    ContDiffOn ℝ ∞ (fun x : Space => ((P x : ℂ) * u ‖x‖ * z).re) (Metric.ball 0 R) := by
  let s := Ioo (-R) R
  have hr : ContDiffOn ℝ ∞ (fun x => (u x).re) s :=
    Complex.reCLM.contDiff.comp_contDiffOn (hu.mono Ioo_subset_Icc_self)
  have hi : ContDiffOn ℝ ∞ (fun x => (u x).im) s :=
    Complex.imCLM.contDiff.comp_contDiffOn (hu.mono Ioo_subset_Icc_self)
  have hre := contDiffOn_solid_mul_even_comp_norm hR hP hr
    (fun r hr => congrArg Complex.re (he r (Ioo_subset_Icc_self hr)))
  have him := contDiffOn_solid_mul_even_comp_norm hR hP hi
    (fun r hr => congrArg Complex.im (he r (Ioo_subset_Icc_self hr)))
  simpa only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, add_zero] using (hre.mul (contDiffOn_const (c := z.re))).sub
      (him.mul (contDiffOn_const (c := z.im)))

/-- The Cartesian solid harmonic has the radial degree factor used in the mode equation. -/
theorem complex_solid_mode_eq_polar {l : ℕ} {P : Space → ℝ}
    (hP : ∀ (r : ℝ) (x : Space), 0 < r → P (r • x) = r ^ l * P x)
    (u : ℝ → ℂ) (z : ℂ) {x : Space} (hx : x ≠ 0) :
    (P x : ℂ) * u ‖x‖ * z =
      (P (‖x‖⁻¹ • x) : ℂ) * ((‖x‖ : ℂ) ^ l * u ‖x‖ * z) := by
  rw [solid_eq_radial_pow_mul_unit hP hx, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- The separated divergence equation on a closed annulus or regular radial
interval, with first derivative as a second component. -/
structure IsComplexRadialMode (a b B D : ℝ) (A V : ℝ → ℝ) (w p : ℝ → ℂ)
    (F : ℝ → ℂ := 0) : Prop where
  continuous_position : ContinuousOn w (Icc a b)
  continuous_velocity : ContinuousOn p (Icc a b)
  equation : ∀ x ∈ Ioo a b, ∃ A' : ℝ, ∃ p' : ℂ,
    HasDerivAt A A' x ∧ HasDerivAt w (p x) x ∧ HasDerivAt p p' x ∧
    (A x : ℂ) * p' + (A' + B + Complex.I * D) * p x - V x * w x = F x

/-- The interface flux scales by the signed radial clock Jacobian. In the
outer coordinate the same time frequency is multiplied by `ε`. -/
theorem complexModeFlux_join {ε P B s ν : ℝ} (hε : ε ≠ 0) (hB : B ≠ 0)
    (w p : ℂ) :
    complexModeFlux P (-ε * B) (s * (ε * ν)) w p =
      -(ε / 2) * complexModeFlux 1 (2 * B) (-2 * s * ν) w
        ((↑(-(2 * P / ε)) : ℂ) * p) := by
  have hratio : s * (ε * ν) / (-ε * B) = (-2 * s * ν) / (2 * B) := by
    field_simp
  rw [complexModeFlux, complexModeFlux, hratio, mul_left_comm (conj w)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  field_simp
  ring

/-- The regular-axis flux vanishes and the interface fluxes cancel with
opposite orientations. The resulting estimate excludes a zero outer trace
whenever the normalized inner amplitude is nonzero at an interior point
with strictly positive potential. -/
theorem complex_radial_outer_trace_ne_zero {ε B s ν rc a b : ℝ} {P Vi Vo : ℝ → ℝ}
    {w p W Q : ℝ → ℂ} (hε : 0 < ε) (hB : B ≠ 0) (hrc : 0 < rc) (hab : a ≤ b)
    (hi : IsComplexRadialMode 0 rc (2 * B) (-2 * s * ν) (fun _ => 1) Vi w p)
    (ho : IsComplexRadialMode a b (-ε * B) (s * (ε * ν)) P Vo W Q)
    (hP : ContinuousOn P (Icc a b))
    (hViC : ContinuousOn Vi (Ioo 0 rc)) (hVi : ∀ x ∈ Ioo 0 rc, 0 ≤ Vi x)
    (hVo : ∀ x ∈ Ioo a b, 0 ≤ P x ∧ 0 ≤ Vo x)
    (haxis : w 0 = 0) (hmatch : w rc = W b)
    (hvel : p rc = (↑(-(2 * P b / ε)) : ℂ) * Q b)
    {r : ℝ} (hr : r ∈ Ioo 0 rc) (hVr : 0 < Vi r) (hwr : w r ≠ 0) :
    W a ≠ 0 := by
  let J := fun x => complexModeFlux 1 (2 * B) (-2 * s * ν) (w x) (p x)
  let K := fun x => complexModeFlux (P x) (-ε * B) (s * (ε * ν)) (W x) (Q x)
  have hint := monotoneOn_complexModeFlux (mul_ne_zero two_ne_zero hB)
    (continuousOn_const (c := (1 : ℝ))) hi.continuous_position hi.continuous_velocity
    hi.equation (fun x hx => ⟨zero_le_one, hVi x hx⟩)
  have hout := monotoneOn_complexModeFlux (mul_ne_zero (neg_ne_zero.mpr hε.ne') hB)
    hP ho.continuous_position ho.continuous_velocity ho.equation hVo
  have hJ0 : J 0 = 0 := by simp [J, complexModeFlux, haxis]
  have hJo : K b = -(ε / 2) * J rc := by
    dsimp [J, K]
    rw [hmatch, hvel]
    exact complexModeFlux_join hε.ne' hB _ _
  intro hz
  have hK0 : K a = 0 := by simp [K, complexModeFlux, hz]
  have hK : 0 ≤ K b := hK0 ▸ hout ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hJ : J rc ≤ 0 := by
    rw [hJo] at hK
    exact nonpos_of_mul_nonneg_right hK (neg_lt_zero.mpr (half_pos hε))
  have hJzero : EqOn J (fun _ => 0) (Icc 0 rc) := by
    intro x hx
    apply le_antisymm
    · exact (hint hx ⟨hrc.le, le_rfl⟩ hx.2).trans hJ
    · exact hJ0 ▸ hint ⟨le_rfl, hrc.le⟩ hx hx.1
  let density := fun x => (conj (p x) * p x).re + Vi x * (conj (w x) * w x).re
  have hnorm (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdpos : 0 < density r := by
    dsimp only [density]
    rw [hnorm, hnorm]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hVr (pow_pos (norm_pos_iff.mpr hwr) 2))
  have hwc := hi.continuous_position.mono (Ioo_subset_Icc_self (a := 0) (b := rc))
  have hpc := hi.continuous_velocity.mono (Ioo_subset_Icc_self (a := 0) (b := rc))
  have hdc : ContinuousOn density (Ioo 0 rc) := (Complex.continuous_re.comp_continuousOn
    ((Complex.conjCLE.continuous.comp_continuousOn hpc).mul hpc)).add
    (hViC.mul (Complex.continuous_re.comp_continuousOn
      ((Complex.conjCLE.continuous.comp_continuousOn hwc).mul hwc)))
  have hrn := isOpen_Ioo.mem_nhds hr
  have hne : ∀ᶠ x in 𝓝 r, x ∈ Ioo 0 rc ∧ 0 < density x :=
    (show ∀ᶠ x in 𝓝 r, x ∈ Ioo 0 rc from hrn).and
      ((hdc.continuousAt hrn).eventually (Ioi_mem_nhds hdpos))
  obtain ⟨d₁, d₂, hrd, hd⟩ := hne.exists_Ioo_subset
  have hr₁ := hrd.1
  have hr₂ := hrd.2
  let c₁ := (d₁ + r) / 2
  let c₂ := (r + d₂) / 2
  have hc : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith only [hr₁, hr₂]
  have hsub (x : ℝ) (hx : x ∈ Icc c₁ c₂) : x ∈ Ioo 0 rc ∧ 0 < density x := by
    apply hd
    exact ⟨(show d₁ < c₁ by dsimp only [c₁]; linarith).trans_le hx.1,
      hx.2.trans_lt (show c₂ < d₂ by dsimp only [c₂]; linarith)⟩
  have hcsub : Icc c₁ c₂ ⊆ Ioo 0 rc := fun x hx => (hsub x hx).1
  have hdi : IntervalIntegrable density volume c₁ c₂ := by
    rw [← uIcc_of_le hc.le] at hcsub
    exact (hdc.mono hcsub).intervalIntegrable
  have hintegral := integral_complexModeFlux_density (w := w) (p := p) (V := Vi) hc.le
    (mul_ne_zero two_ne_zero hB) continuousOn_const
    (hwc.mono hcsub) (hpc.mono hcsub)
    (fun x hx => hi.equation x (hcsub (Ioo_subset_Icc_self hx)))
    (by simpa only [one_mul] using hdi)
  change _ = J c₂ - J c₁ at hintegral
  rw [hJzero (Ioo_subset_Icc_self (hcsub ⟨hc.le, le_rfl⟩)),
    hJzero (Ioo_subset_Icc_self (hcsub ⟨le_rfl, hc.le⟩)), sub_self] at hintegral
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hdi
    (fun x hx => (hsub x (Ioo_subset_Icc_self hx)).2) hc
  simp only [one_mul] at hintegral
  exact hpos.ne' hintegral

/-- Adding a scalar multiple of a regular homogeneous mode changes the center
datum by the same multiple and preserves the forcing. -/
theorem IsComplexRegularCenterSolution.add_const_mul_homogeneous
    {l : ℕ} {R : ℝ} {a b k : ℂ} {h c₁ c₀ u p U P : ℝ → ℂ}
    (hu : IsComplexRegularCenterSolution l R a h c₁ c₀ u p)
    (hU : IsComplexRegularCenterSolution l R b 0 c₁ c₀ U P) :
    IsComplexRegularCenterSolution l R (a + k * b) h c₁ c₀
      (fun x => u x + k * U x) (fun x => p x + k * P x) := by
  refine ⟨by rw [hu.value_zero, hU.value_zero],
    by simp only [hu.velocity_zero, hU.velocity_zero, mul_zero, add_zero],
    hu.continuous_velocity.add (hU.continuous_velocity.const_mul k), ?_, ?_⟩
  · intro x hx
    exact (hu.hasDerivWithinAt_position x hx).add ((hU.hasDerivWithinAt_position x hx).const_mul k)
  · intro x hx hx0
    refine ((hu.hasDerivWithinAt_velocity x hx hx0).add
      ((hU.hasDerivWithinAt_velocity x hx hx0).const_mul k)).congr_deriv ?_
    simp only [complexRegularCenterSource, Pi.zero_apply, zero_add, Complex.real_smul]
    ring

/-- Opposite Fourier frequencies solve the conjugated divergence equation,
with the same real principal and potential coefficients. -/
theorem IsComplexRadialMode.conj {a b B D : ℝ} {A V : ℝ → ℝ} {w p F : ℝ → ℂ}
    (h : IsComplexRadialMode a b B D A V w p F) :
    IsComplexRadialMode a b B (-D) A V (fun x => conj (w x)) (fun x => conj (p x))
      (fun x => conj (F x)) := by
  refine ⟨Complex.conjCLE.continuous.comp_continuousOn h.continuous_position,
    Complex.conjCLE.continuous.comp_continuousOn h.continuous_velocity, ?_⟩
  intro x hx
  obtain ⟨A', p', hA', hw', hp', he⟩ := h.equation x hx
  refine ⟨A', conj p', hA', Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hw',
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hp', ?_⟩
  have hh := congrArg conj he
  simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg] at hh ⊢
  simpa only [neg_mul, mul_neg] using hh

/-- A time character differentiated along the physical time variable has
eigenvalue `I * ν`, so the second time derivative contributes `-ν²`. -/
theorem hasDerivAt_ballMode_timeCharacter (ν t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ν * s))
      ((Complex.I * ν) * Complex.exp (Complex.I * ν * t)) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa only [mul_one, mul_comm (Complex.exp (Complex.I * ν * t))] using!
    (h.const_mul (Complex.I * (ν : ℂ))).cexp

open ContinuousLinearMap (fst snd)

private noncomputable def outerModeEvolution (P B D V P' : ℝ) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (snd ℝ ℂ ℂ).prod (((V : ℂ) / P) • fst ℝ ℂ ℂ -
    (((P' + B + Complex.I * D) / P : ℂ)) • snd ℝ ℂ ℂ)

/-- The ordinary radial equation continues from the interface to the
artificial boundary with the prescribed interface value and velocity. -/
theorem exists_complexRadialMode_outer {a b B D : ℝ} {A V : ℝ → ℝ} (hab : a ≤ b)
    (hA : ∀ x ∈ Icc a b, DifferentiableAt ℝ A x)
    (hA' : ContinuousOn (deriv A) (Icc a b))
    (hpos : ∀ x ∈ Icc a b, A x ≠ 0) (hV : ContinuousOn V (Icc a b))
    {F : ℝ → ℂ} (hF : ContinuousOn F (Icc a b)) (z q : ℂ) :
    ∃ W Q : ℝ → ℂ, IsComplexRadialMode a b B D A V W Q F ∧ W b = z ∧ Q b = q := by
  let L := fun x => outerModeEvolution (A x) B D (V x) (deriv A x)
  have hc : ContinuousOn A (Icc a b) := fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hAc := Complex.continuous_ofReal.comp_continuousOn hc
  have hAₙ := fun x hx => Complex.ofReal_ne_zero.mpr (hpos x hx)
  have hVc := (Complex.continuous_ofReal.comp_continuousOn hV).div hAc hAₙ
  have hDc := (((Complex.continuous_ofReal.comp_continuousOn hA').add
    (continuousOn_const (c := (B : ℂ)))).add
    (continuousOn_const (c := Complex.I * (D : ℂ)))).div hAc hAₙ
  have hL : ContinuousOn L (Icc a b) :=
    (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℂ) (G := ℂ) ℝ).continuous.comp_continuousOn
      (continuousOn_const.prodMk
        ((hVc.smul (continuousOn_const (c := fst ℝ ℂ ℂ))).sub
          (hDc.smul (continuousOn_const (c := snd ℝ ℂ ℂ)))))
  obtain ⟨Y, hY, hY'⟩ := exists_hasDerivAt_affine_ode_on_Icc hL
    (continuousOn_const.prodMk (hF.div hAc hAₙ) :
      ContinuousOn (fun x => ((0 : ℂ), F x / A x)) (Icc a b)) ⟨hab, le_rfl⟩ (z, q)
  let W := fun x => (Y x).1
  let Q := fun x => (Y x).2
  have hjet (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt W (Q x) x ∧ HasDerivAt Q
        ((V x : ℂ) / A x * W x - (deriv A x + B + Complex.I * D) / A x * Q x + F x / A x) x := by
    have hy := hY' x hx
    change HasDerivAt Y (L x (Y x) + (0, F x / A x)) x at hy
    change HasDerivAt Y (Q x + 0,
      (V x : ℂ) / A x * W x - (deriv A x + B + Complex.I * D) / A x * Q x + F x / A x) x at hy
    rw [add_zero] at hy
    constructor
    · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
        ContinuousLinearMap.coe_fst'] using hy.hasFDerivAt.fst.hasDerivAt
    · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
        ContinuousLinearMap.coe_snd'] using hy.hasFDerivAt.snd.hasDerivAt
  refine ⟨W, Q, ⟨fun x hx => (hjet x hx).1.continuousAt.continuousWithinAt,
    fun x hx => (hjet x hx).2.continuousAt.continuousWithinAt, ?_⟩,
    congrArg Prod.fst hY, congrArg Prod.snd hY⟩
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  refine ⟨deriv A x, _, (hA x hx').hasDerivAt, (hjet x hx').1, (hjet x hx').2, ?_⟩
  field_simp [hAₙ x hx']
  ring

private theorem ball_mode_conjugation_algebra {α v vr ξ : ℝ} (l : ℕ)
    (hk : 0 ≤ 1 + 2 * α) (hv : 1 - v ^ 2 ≠ 0) (hξ : 0 < ξ)
    (hv' : vr = 2 * (1 - α) - 2 * v * Real.coth ξ) (j f f' f'' : ℂ) :
    let A := radialA α v
    let s := Real.sqrt (1 + 2 * α)
    let B := radialConjugationB α
    let Q := radialConjugationQ α v ξ
    let C := A / Real.sinh ξ ^ 2
    let E := (radialConjugationLogRate α ξ : ℂ) - radialConjugationShiftRate α v * j
    let E' := -(C : ℂ) - ((1 + 2 * α) * vr : ℝ) * j
    f'' + 2 * E * f' + (E ^ 2 + E') * f +
      (2 * B - 2 * s * j) * (f' + E * f) -
      (((l : ℝ) * (l + 1) * C + Q : ℝ) : ℂ) * f =
      f'' + (2 * (Real.coth ξ : ℂ) - 2 * (1 + 2 * (α : ℂ)) * v * j) * f' -
        (((l : ℝ) * (l + 1) * C : ℝ) : ℂ) * f -
        ((1 + 2 * α) * (1 - v ^ 2) * A : ℝ) * j ^ 2 * f := by
  have h₂ := congrArg Complex.ofReal (radial_conjugation_along_along_coeff hk hv)
  have h₁ := congrArg Complex.ofReal (radial_conjugation_along_coeff hk hv')
  have h₀ := congrArg Complex.ofReal (radial_conjugation_scalar_coeff hk (v := v) hξ)
  dsimp only
  simp only [radialConjugationLogRate, radialConjugationShiftRate] at h₂ ⊢
  push_cast at h₂ h₁ h₀ ⊢
  linear_combination -j ^ 2 * f * h₂ - j * f * h₁ - f * h₀

/-- The normalized ball potential is positive for positive α and physical slopes. -/
theorem radialConjugationQ_pos {α v ξ : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : 0 ≤ v) (hv' : v ≤ 1 - α) :
    0 < radialConjugationQ α v ξ := by
  have hw : 0 < 1 - v ^ 2 := by nlinarith only [hv, hv', hα, mul_nonneg hv (show 0 ≤ 1 - v by linarith)]
  have hA : 1 - radialA α v = 2 * α * v ^ 2 / (1 - v ^ 2) := by
    rw [radialA]
    field_simp
    ring
  rw [radialConjugationQ, hA]
  exact add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos (sq_pos_of_pos hα) (by linarith only [hα₁]))

/-- The conjugating amplitude and inverse time translation acting on a
physical Fourier coefficient. -/
@[expose] noncomputable def normalizedBallModeFactor (α ν rc : ℝ)
    (v ξ : ℝ → ℝ) (r : ℝ) : ℂ :=
  (radialConjugationAmplitude α rc ξ r : ℂ) *
    Complex.exp (-(Complex.I * ν) * radialConjugationShift α rc (v ∘ ξ) r)

/-- A regular Fourier quotient in the physical radius gives the normalized
ball mode. The amplitude vanishes at the axis and the time translation acts
by the Fourier character, with eigenvalue `I * ν`. -/
theorem IsComplexRegularCenterSolution.exists_normalized_ball_mode
    {l : ℕ} {R α ν rc T : ℝ} {a : ℂ} {v ξ : ℝ → ℝ} {h u p : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l R a h
      (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R))
    (hα : 0 < α) (hc : rc ∈ Ioo 0 T)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hξ : ContDiff ℝ 1 ξ) (hξ0 : ξ 0 = 0)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξR : MapsTo ξ (Icc 0 rc) (Ioo (-R) R))
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r)) :
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    let g := normalizedBallModeFactor α ν rc v ξ
    ∃ w q : ℝ → ℂ,
      IsComplexRadialMode 0 rc (2 * b.B) (-2 * b.s * ν) (fun _ => 1)
        (fun r => (l : ℝ) * (l + 1) * b.C r + b.Q r) w q
        (fun r => g r * ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r))) ∧
      w 0 = 0 ∧
      ∀ r ∈ Ioc 0 rc, w r = g r * ((ξ r : ℂ) ^ l * u (ξ r)) := by
  intro Ac b g
  let A := fun x => radialA α (v x)
  let j := Complex.I * (ν : ℂ)
  let ψ := fun x : ℝ => (x : ℂ) ^ l * u x
  have hR : 0 < R := by
    have hh := hξR ⟨le_rfl, hc.1.le⟩
    rw [hξ0] at hh
    exact hh.2
  have hk : 0 ≤ 1 + 2 * α := by positivity
  obtain ⟨hc₁, hc₀⟩ := contDiffOn_ballFourierCoefficients (ν := ν) l hv hden hA
  obtain ⟨hu, _⟩ := hs.contDiffOn hR hh hc₁ hc₀
  obtain ⟨ψ', hψ⟩ := hs.physical_ball_mode hv ho hden hA
  let z := v ∘ ξ
  let qv := fun r => modeTaylorQuotient v (ξ r)
  have hqv : Continuous qv := (contDiff_modeTaylorQuotient hv).continuous.comp hξ.continuous
  have hz : Continuous z := hv.continuous.comp hξ.continuous
  have hz' : EqOn z (fun r => ξ r * qv r) (Icc 0 T) := by
    intro r _
    change v (ξ r) = ξ r * modeTaylorQuotient v (ξ r)
    by_cases hx : ξ r = 0
    · simp only [hx, ho.map_zero, zero_mul]
    · rw [modeTaylorQuotient_eq hv hx, ho.map_zero, sub_zero, mul_div_cancel₀ _ hx]
  obtain ⟨d, hd, hd0, hde⟩ := exists_contDiff_radialConjugationAmplitude_extension
    (α := α) hc hξ hξ0 hξpos hz.continuousOn hqv.continuousOn hz' hdenClock hclock
  obtain ⟨H, hH, hHe⟩ := exists_contDiff_radialConjugationShift_extension
    (α := α) (Ioo_subset_Icc_self hc) hz.continuousOn
  let G := fun r => (d r : ℂ) * Complex.exp (-j * H r)
  let f := ψ ∘ ξ
  let f₁ := fun r => (A (ξ r) : ℂ) * ψ' (ξ r)
  let w := fun r => G r * f r
  let s := ξ ⁻¹' Ioo (-R) R
  have hsopen : IsOpen s := isOpen_Ioo.preimage hξ.continuous
  have hdC : ContDiff ℝ 1 (fun r => (d r : ℂ)) := Complex.ofRealCLM.contDiff.comp hd
  have hHC : ContDiff ℝ 1 (fun r => (H r : ℂ)) := Complex.ofRealCLM.contDiff.comp hH
  have hG : ContDiff ℝ 1 G := hdC.mul ((contDiff_const (c := -j)).mul hHC).cexp
  have hf : ContDiffOn ℝ 1 f s := ((Complex.ofRealCLM.contDiff.pow l).contDiffOn.mul
    (hu.of_le (by simp))).comp hξ.contDiffOn (fun _ hx => Ioo_subset_Icc_self hx)
  have hw : ContDiffOn ℝ 1 w s := hG.contDiffOn.mul hf
  have hm (r : ℝ) (hr : r ∈ Ioc 0 rc) : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_lt hc.2⟩
  refine ⟨w, deriv w, ⟨hw.continuousOn.mono hξR,
    (hw.continuousOn_deriv_of_isOpen hsopen le_rfl).mono hξR, ?_⟩, ?_, ?_⟩
  · intro r hr
    have hr₀ := hm r ⟨hr.1, hr.2.le⟩
    have hneigh : Ioo 0 rc ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    let E := fun x => (radialConjugationLogRate α (ξ x) : ℂ) -
      radialConjugationShiftRate α (z x) * j
    have hG' (x : ℝ) (hx : x ∈ Ioo 0 T) : HasDerivAt G (G x * E x) x := by
      have hdd := (hasDerivAt_radialConjugationAmplitude (α := α) hξ.continuous.continuousOn
        hξpos hc hx).congr_of_eventuallyEq
          (hde.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
      rw [← hde hx] at hdd
      have hHH := (hasDerivAt_radialConjugationShift (α := α) hz.continuousOn hc hx).congr_of_eventuallyEq
        ((hHe.mono Ioo_subset_Icc_self).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
      have hdC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdd
      have hHC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hHH
      refine (hdC.mul (hHC.const_mul (-j)).cexp).congr_deriv ?_
      change _ = (d x : ℂ) * Complex.exp (-j * H x) * E x
      simp only [E, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul]
      ring
    have hf' (x : ℝ) (hx : x ∈ Ioo 0 rc) : HasDerivAt f (f₁ x) x := by
      have hξx := hξR (Ioo_subset_Icc_self hx)
      have hp := (hψ _ (Ioo_subset_Icc_self hξx) (hξpos (hm x ⟨hx.1, hx.2.le⟩)).ne').1
      have hp' := hp.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hξx) Ioo_subset_Icc_self)
      refine (hp'.scomp x (hclock x (hm x ⟨hx.1, hx.2.le⟩))).congr_deriv ?_
      simp only [f₁, A, Complex.real_smul]
    have hw' (x : ℝ) (hx : x ∈ Ioo 0 rc) :
        HasDerivAt w (G x * (f₁ x + E x * f x)) x := by
      refine ((hG' x (hm x ⟨hx.1, hx.2.le⟩)).mul (hf' x hx)).congr_deriv ?_
      ring
    have hdw : deriv w =ᶠ[𝓝 r] fun x => G x * (f₁ x + E x * f x) :=
      Filter.mem_of_superset hneigh (fun x hx => (hw' x hx).deriv)
    have hξr := hξR (Ioo_subset_Icc_self hr)
    have hξrpos := hξpos hr₀
    obtain ⟨_, p₂, hp₂, he⟩ :=
      hψ _ (Ioo_subset_Icc_self hξr) hξrpos.ne'
    have hψ₂ := hp₂.hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hξr) Ioo_subset_Icc_self)
    have hAr : DifferentiableAt ℝ A (ξ r) := by
      unfold A radialA
      exact ((differentiableAt_const _).sub
        (((hv.differentiable (by simp) _).pow 2).const_mul _)).div
        ((differentiableAt_const _).sub ((hv.differentiable (by simp) _).pow 2))
        (hden _ (Ioo_subset_Icc_self hξr))
    let f₂ := (A (ξ r) : ℂ) * ((A (ξ r) : ℂ) * p₂ + deriv A (ξ r) * ψ' (ξ r))
    have hf₂ : HasDerivAt f₁ f₂ r := by
      have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (ξ r) hAr.hasDerivAt).mul hψ₂
      refine (h.scomp r (hclock r hr₀)).congr_deriv ?_
      simp only [Complex.real_smul, f₂, Function.comp_apply, Complex.ofRealCLM_apply, A]
      ring
    have hv' := hasDerivAt_radial_slope_comp_clock
      (hv.differentiable (by simp) (ξ r)).hasDerivAt (hclock r hr₀) (hode r hr₀)
    let vr := 2 * (1 - α) - 2 * z r * Real.coth (ξ r)
    let E₂ := -(b.C r : ℂ) - ((1 + 2 * α) * vr : ℝ) * j
    have hE₂ : HasDerivAt E E₂ r := by
      have hlog := hasDerivAt_radialConjugationLogRate (hclock r hr₀) hξrpos
      have hshift := hasDerivAt_radialConjugationShiftRate (α := α) hv'
      have hlogC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hlog
      have hshiftC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hshift
      convert hlogC.sub (hshiftC.mul_const j) using 1
      · funext x
        simp only [E, z, Pi.sub_apply, Function.comp_apply, Complex.ofRealCLM_apply]
      · simp only [E₂, localizedBallCoefficients, b, Ac, Complex.ofReal_neg,
          Complex.ofRealCLM_apply, vr, z, Function.comp_apply]
    have hwd := ((hG' r hr₀).mul (hf₂.add (hE₂.mul (hf' r hr)))).congr_of_eventuallyEq hdw
    refine ⟨0, _, hasDerivAt_const r 1, (hw' r hr).congr_deriv (hw' r hr).deriv.symm, hwd, ?_⟩
    have hphys :
        f₂ + (2 * (Real.coth (ξ r) : ℂ) - 2 * (1 + 2 * (α : ℂ)) * z r * j) * f₁ r -
          (((l : ℝ) * (l + 1) * b.C r : ℝ) : ℂ) * f r -
          ((1 + 2 * α) * (1 - z r ^ 2) * A (ξ r) : ℝ) * j ^ 2 * f r = (A (ξ r) : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r) := by
      simp only [f₂, f₁, f, ψ, z, Function.comp_apply, b, Ac, localizedBallCoefficients,
        ballFourierDrift, ballFourierPotential] at he ⊢
      rw [Real.coth_eq_cosh_div_sinh]
      push_cast at he ⊢
      dsimp only [j, A]
      rw [mul_pow, Complex.I_sq]
      linear_combination (radialA α (v (ξ r)) : ℂ) * he
    have hconj := ball_mode_conjugation_algebra l hk (hdenClock r (Ioo_subset_Icc_self hr₀))
      hξrpos (v := z r) (vr := vr) (by rfl) j (f r) (f₁ r) f₂
    change f₂ + 2 * E r * f₁ r + (E r ^ 2 + E₂) * f r +
      (2 * (b.B : ℂ) - 2 * (b.s : ℂ) * j) * (f₁ r + E r * f r) -
      (((l : ℝ) * (l + 1) * b.C r + b.Q r : ℝ) : ℂ) * f r = _ at hconj
    have hconj := hconj.trans hphys
    have hg : g r = G r := by
      dsimp only [g, normalizedBallModeFactor, G, j]
      rw [hde hr₀, hHe (Ioo_subset_Icc_self hr₀)]
    rw [(hw' r hr).deriv, hg]
    simp only [w, Ac, A, Pi.add_apply, Pi.mul_apply, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, zero_add] at hconj ⊢
    push_cast at hconj ⊢
    dsimp only [j] at hconj
    linear_combination G r * hconj
  · simp only [w, G, hd0, Complex.ofReal_zero, zero_mul]
  · intro r hr
    dsimp only [w, G, f, ψ, g, normalizedBallModeFactor, Function.comp_apply]
    rw [hde (hm r hr), hHe (Ioo_subset_Icc_self (hm r hr))]

/-- The physical outer angular coefficient is measured at radius `R`. -/
@[expose] noncomputable def outerFourierPotential (l : ℕ) (R : ℝ)
    (c : OuterCoefficients) (x : ℝ) : ℝ :=
  c.b x / (4 * R ^ 2) * ((l : ℝ) * (l + 1)) + c.q x

/-- The artificial extension retains a nonnegative zeroth-order potential
in the Fourier equation, including the transition where the cutoff varies. -/
theorem radialOuterCoefficients_q_nonneg {ε ℓ α x : ℝ} {v : ℝ → ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hs : α * (ε ^ 2 * ℓ) * radialCut ε < 1)
    (hv : ∀ t, 0 < t → 0 < v t ∧ v t < 1 - α)
    (hx : x ≤ (radialOuterCoefficients ε ℓ α v).xc) :
    0 ≤ (radialOuterCoefficients ε ℓ α v).q x := by
  let L := ε ^ 2 * ℓ
  let κ := 1 + ε * x
  have hL : 0 < L := by dsimp only [L]; positivity
  by_cases hc : κ ≤ 1 / 4
  · rw [(radialOuterCoefficients_eq_const (ε := ε) (ℓ := ℓ) (α := α) (v := v) hc).2.2]
  have hκ : 0 < κ := lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (lt_of_not_ge hc)
  have hκK : κ ≤ radialCut ε := by
    change x ≤ (radialCut ε - 1) / ε at hx
    have h := (le_div_iff₀ hε).mp hx
    dsimp only [κ]
    nlinarith only [h]
  have hκs : α * L * κ < 1 := (mul_le_mul_of_nonneg_left hκK (mul_pos hα hL).le).trans_lt hs
  have hξ : 0 < radialXi α L κ := by
    unfold radialXi
    exact half_pos (Real.log_pos ((lt_div_iff₀ (mul_pos (mul_pos hα hL) hκ)).2
      (by simpa only [one_mul] using hκs)))
  obtain ⟨hv₀, hv₁⟩ := hv _ hξ
  have hP := outerPrincipal_eq_mul_radialA hα hL hκ hv₀ (by linarith only [hv₁, hα])
  have hPpos : 0 < outerPrincipal α L v κ :=
    hP ▸ mul_pos hκ (radial_coefficient_bounds hα hα₁ hv₀.le hv₁.le).1
  have hq := outerPotential_eq_radial_ratio (ε := ε) hα hL hκ hξ hP hPpos.ne'
  have hqpos : 0 < outerPotential ε α L v κ := by
    rw [hq]
    exact div_pos (mul_pos (pow_pos hε 2) (radialConjugationQ_pos hα hα₁ hv₀.le hv₁.le))
      (mul_pos (by norm_num) hPpos)
  change 0 ≤ outerBlend 0 (outerPotential ε α L v) κ
  simpa only [outerBlend, outerCoefficientCutoff, zero_add, sub_zero] using
    mul_nonneg (Real.smoothTransition.nonneg (4 * κ - 1)) hqpos.le

/-- The outer potential is the ball potential times the physical conversion
factor at every point where the outer coefficients have their physical form. -/
theorem outerFourierPotential_eq_scaled_ball {ε ℓ α r : ℝ} {v ξ : ℝ → ℝ}
    (l : ℕ) (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ r) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ r)) (hv₁ : v (ξ r) < 1 - α)
    (hphysical : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r)) :
    let c := radialOuterCoefficients ε ℓ α v
    let b := localizedBallCoefficients α ξ (fun u => radialA α (v (ξ u)))
    let x := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ r
    let R := radialOuterRadius ε ℓ α
    outerFourierPotential l R c x =
      ε ^ 2 / (4 * c.P x) * ((l : ℝ) * (l + 1) * b.C r + b.Q r) := by
  intro c b x R
  obtain ⟨_, _, hP, hb, hq⟩ :=
    radial_outer_physical_coefficients hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical
  change 0 < c.P x at hP
  change b.C r * R ^ 2 * ε ^ 2 / c.P x = c.b x at hb
  change c.q x = ε ^ 2 * b.Q r / (4 * c.P x) at hq
  have hR : 0 < R := div_pos (Real.sinh_pos_iff.mpr hξ₁) hε
  rw [outerFourierPotential, ← hb, hq]
  field_simp [hR.ne', hP.ne']

/-- Superposition preserves the radial equation with the original forcing. -/
theorem IsComplexRadialMode.add_const_mul_homogeneous
    {a b B D : ℝ} {A V : ℝ → ℝ} {w p W Q F : ℝ → ℂ} {k : ℂ}
    (h : IsComplexRadialMode a b B D A V w p F)
    (h₀ : IsComplexRadialMode a b B D A V W Q) :
    IsComplexRadialMode a b B D A V (fun x => w x + k * W x)
      (fun x => p x + k * Q x) F := by
  refine ⟨h.continuous_position.add (h₀.continuous_position.const_mul k),
    h.continuous_velocity.add (h₀.continuous_velocity.const_mul k), ?_⟩
  intro x hx
  obtain ⟨A', p', ha, hw, hp, he⟩ := h.equation x hx
  obtain ⟨A₀', Q', ha₀, hw₀, hp₀, he₀⟩ := h₀.equation x hx
  rw [← ha.deriv, ha₀.deriv] at he
  refine ⟨A₀', p' + k * Q', ha₀, hw.add (hw₀.const_mul k),
    hp.add (hp₀.const_mul k), ?_⟩
  change _ = (0 : ℂ) at he₀
  linear_combination he + k * he₀

/-- The interface data for the separated ball and outer equations. The
velocity conversion is the reversed radial clock in `OuterPairingConversion`. -/
structure ComplexModeInterface (ε P rc xc : ℝ) (w p W Q : ℝ → ℂ) : Prop where
  value : w rc = W xc
  velocity : p rc = (↑(-(2 * P / ε)) : ℂ) * Q xc

/-- Matching is preserved by the same superposition on both intervals. -/
theorem ComplexModeInterface.add_const_mul {ε P rc xc : ℝ}
    {w p W Q u v U V : ℝ → ℂ} {k : ℂ}
    (h : ComplexModeInterface ε P rc xc w p W Q)
    (h₀ : ComplexModeInterface ε P rc xc u v U V) :
    ComplexModeInterface ε P rc xc (fun r => w r + k * u r) (fun r => p r + k * v r)
      (fun x => W x + k * U x) (fun x => Q x + k * V x) := by
  constructor
  · rw [h.value, h₀.value]
  · rw [h.velocity, h₀.velocity]
    ring

/-- Matching also commutes with frequency reversal. -/
theorem ComplexModeInterface.conj {ε P rc xc : ℝ}
    {w p W Q : ℝ → ℂ} (h : ComplexModeInterface ε P rc xc w p W Q) :
    ComplexModeInterface ε P rc xc (fun r => conj (w r)) (fun r => conj (p r))
      (fun x => conj (W x)) (fun x => conj (Q x)) := by
  refine ⟨congrArg conj h.value, ?_⟩
  simpa only [map_mul, Complex.conj_ofReal] using congrArg conj h.velocity

/-- A nonvanishing regular homogeneous trace allows an arbitrary Dirichlet
value by one superposition, while preserving the forcing on both intervals. -/
theorem exists_matched_complexMode_dirichlet
    {a xc rc ε Bi Di Bo Do : ℝ} {A V P Z : ℝ → ℝ}
    {w p W Q u v U V₀ f F : ℝ → ℂ} (d : ℂ)
    (hi : IsComplexRadialMode 0 rc Bi Di A V w p f)
    (ho : IsComplexRadialMode a xc Bo Do P Z W Q F)
    (hmatch : ComplexModeInterface ε (P xc) rc xc w p W Q)
    (hi₀ : IsComplexRadialMode 0 rc Bi Di A V u v)
    (ho₀ : IsComplexRadialMode a xc Bo Do P Z U V₀)
    (hmatch₀ : ComplexModeInterface ε (P xc) rc xc u v U V₀)
    (htrace : U a ≠ 0) :
    ∃ k : ℂ,
      IsComplexRadialMode 0 rc Bi Di A V (fun r => w r + k * u r) (fun r => p r + k * v r) f ∧
      IsComplexRadialMode a xc Bo Do P Z (fun x => W x + k * U x) (fun x => Q x + k * V₀ x) F ∧
      ComplexModeInterface ε (P xc) rc xc (fun r => w r + k * u r) (fun r => p r + k * v r)
        (fun x => W x + k * U x) (fun x => Q x + k * V₀ x) ∧ W a + k * U a = d := by
  let k := (d - W a) / U a
  refine ⟨k, hi.add_const_mul_homogeneous hi₀, ho.add_const_mul_homogeneous ho₀,
    hmatch.add_const_mul hmatch₀, ?_⟩
  dsimp only [k]
  rw [div_mul_cancel₀ _ htrace]
  ring

/-- The radial Fourier mode with center coefficient one has a nonzero
Dirichlet trace at the artificial boundary. The proof uses the conjugate
radial pairing with the physical interface conversion and regular-axis flux. -/
theorem complex_regular_mode_outer_trace_ne_zero
    {l : ℕ} {ε ℓ α ν a rc T R : ℝ} {v ξ : ℝ → ℝ} {u p w q W Q : ℝ → ℂ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hc : rc ∈ Ioo 0 T) (hξ : Continuous ξ) (hξ0 : ξ 0 = 0)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (hξR : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (hs : IsComplexRegularCenterSolution l R 1 0
      (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p)
    (hscale : α * (ε ^ 2 * ℓ) * radialCut ε < 1)
    (hvcont : Continuous v) (hv : ∀ t, 0 < t → 0 < v t ∧ v t < 1 - α) :
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    let c := radialOuterCoefficients ε ℓ α v
    let R₀ := radialOuterRadius ε ℓ α
    a ≤ c.xc →
    ContinuousOn c.P (Icc a c.xc) →
    (∀ x ∈ Icc a c.xc, 0 < c.P x ∧ 0 ≤ c.b x) →
    IsComplexRadialMode 0 rc (2 * b.B) (-2 * b.s * ν) (fun _ => 1)
      (fun r => (l : ℝ) * (l + 1) * b.C r + b.Q r) w q →
    IsComplexRadialMode a c.xc (-ε * c.B) (c.k * (ε * ν)) c.P
      (outerFourierPotential l R₀ c) W Q →
    ComplexModeInterface ε (c.P c.xc) rc c.xc w q W Q →
    w 0 = 0 →
    (∀ r ∈ Ioc 0 rc, w r =
      normalizedBallModeFactor α ν rc v ξ r * ((ξ r : ℂ) ^ l * u (ξ r))) →
    W a ≠ 0 := by
  intro A b c R₀ hab hP hPc hi hout hmatch haxis hmode
  have hinner (x : ℝ) (hx : x ∈ Ioo 0 rc) :
      0 < (l : ℝ) * (l + 1) * b.C x + b.Q x := by
    have hp := hξpos ⟨hx.1, hx.2.trans hc.2⟩
    obtain ⟨hv₀, hv₁⟩ := hv _ hp
    have ha : 0 < A x := (radial_coefficient_bounds hα hα₁ hv₀.le hv₁.le).1
    have hC : 0 ≤ b.C x := div_nonneg ha.le (sq_nonneg _)
    have hQ : 0 < b.Q x := radialConjugationQ_pos hα hα₁ hv₀.le hv₁.le
    exact add_pos_of_nonneg_of_pos (by positivity) hQ
  have hViC : ContinuousOn (fun r => (l : ℝ) * (l + 1) * b.C r + b.Q r) (Ioo 0 rc) := by
    have hvc := (hvcont.comp hξ).continuousOn (s := Ioo 0 rc)
    have hAc : ContinuousOn A (Ioo 0 rc) := by
      change ContinuousOn (fun r => radialA α ((v ∘ ξ) r)) _
      unfold radialA
      exact (continuousOn_const.sub ((hvc.pow 2).const_mul _)).div
        (continuousOn_const.sub (hvc.pow 2)) fun r hr => by
          obtain ⟨h₀, h₁⟩ := hv _ (hξpos ⟨hr.1, hr.2.trans hc.2⟩)
          change 1 - v (ξ r) ^ 2 ≠ 0
          rw [show 1 - v (ξ r) ^ 2 = (1 - v (ξ r)) * (1 + v (ξ r)) by ring]
          exact mul_ne_zero (by linarith only [h₁, hα]) (by linarith only [h₀])
    have hS := (Real.continuous_sinh.comp hξ).continuousOn (s := Ioo 0 rc) |>.pow 2
    have hSₙ (r : ℝ) (hr : r ∈ Ioo 0 rc) : Real.sinh (ξ r) ^ 2 ≠ 0 :=
      pow_ne_zero _ (Real.sinh_pos_iff.2 (hξpos ⟨hr.1, hr.2.trans hc.2⟩)).ne'
    exact ((hAc.div hS hSₙ).const_mul _).add
      (((continuousOn_const.sub hAc).div hS hSₙ).add continuousOn_const)
  have houter (x : ℝ) (hx : x ∈ Ioo a c.xc) :
      0 ≤ c.P x ∧ 0 ≤ outerFourierPotential l R₀ c x := by
    obtain ⟨hp, hb⟩ := hPc x (Ioo_subset_Icc_self hx)
    exact ⟨hp.le, add_nonneg (by positivity)
      (radialOuterCoefficients_q_nonneg hε hℓ hα hα₁ hscale hv hx.2.le)⟩
  have hu : ContinuousOn u (Icc (-R) R) := fun x hx =>
    (hs.hasDerivWithinAt_position x hx).continuousWithinAt
  have huc : ContinuousOn (u ∘ ξ) (Icc 0 rc) := hu.comp hξ.continuousOn hξR
  have hnonzero : ∀ᶠ r in 𝓝[Icc 0 rc] 0, u (ξ r) ≠ 0 := by
    have hz : u (ξ 0) ≠ 0 := by rw [hξ0, hs.value_zero]; exact one_ne_zero
    exact (huc 0 ⟨le_rfl, hc.1.le⟩).eventually (isOpen_ne.mem_nhds hz)
  have hfreq : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 rc] 0 := by
    have hle : Icc 0 rc ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds hc.1)] with r hr hrc
      exact ⟨(mem_Ioi.mp hr).le, (mem_Iio.mp hrc).le⟩
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hle)
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 rc ∧ u (ξ r) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hc.1), hnonzero.filter_mono hfreq] with r hr hrc hnr
    exact ⟨⟨hr, hrc⟩, hnr⟩
  obtain ⟨r, hr, hur⟩ := Filter.Eventually.exists hnear
  have hwr : w r ≠ 0 := by
    rw [hmode r ⟨hr.1, hr.2.le⟩, normalizedBallModeFactor]
    have hx := hξpos ⟨hr.1, hr.2.trans hc.2⟩
    exact mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (radialConjugationAmplitude_pos α rc ξ r).ne')
      (Complex.exp_ne_zero _))
      (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))) hur)
  have hB : b.B ≠ 0 :=
    (mul_pos (Real.sqrt_pos.2 (by positivity)) (sub_pos.2 hα₁)).ne'
  exact complex_radial_outer_trace_ne_zero hε hB hc.1 hab hi hout hP hViC
    (fun x hx => (hinner x hx).le) houter haxis hmatch.value hmatch.velocity hr
    (hinner r hr) hwr

/-- The physical interface clock has the signed derivative used to match
the radial velocities. -/
theorem hasDerivAt_radialOuterCoordinate_at_interface
    {ε ℓ α rc : ℝ} {v ξ : ℝ → ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ rc) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ rc)) (hv₁ : v (ξ rc) < 1 - α)
    (hK : 1 / 2 ≤ radialCut ε)
    (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc) :
    HasDerivAt (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ)
      (-(2 * (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc / ε)) rc := by
  have hL : 0 < ε ^ 2 * ℓ := by positivity
  have hK₀ : 0 < radialCut ε := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hK
  have hκ : radialKappa α (ε ^ 2 * ℓ) (ξ rc) = radialCut ε := by
    rw [hξc, radialKappa_radialXi hα hL hK₀]
  have hx := radialOuterCoordinate_interface (v := v) hα hL hK₀ hξc
  obtain ⟨_, hP, _, _, _⟩ :=
    radial_outer_physical_coefficients hε hℓ hα hα₁ hξ hξ₁ hv hv₁ (hκ.symm ▸ hK)
  change (radialOuterCoefficients ε ℓ α v).P
    (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc) =
      radialKappa α (ε ^ 2 * ℓ) (ξ rc) * radialA α (v (ξ rc)) at hP
  rw [← hx, hP]
  exact hasDerivAt_radialOuterCoordinate hclock

/-- For smooth even divided forcing and continuous outer forcing, a regular
center quotient and its matched extension attain any specified outer trace.
The shooting direction is the homogeneous quotient with center value one. -/
theorem exists_complexRegularBallMode_dirichlet
    {ε ℓ α ν a rc T R : ℝ} (l : ℕ) (d : ℂ)
    {v ξ : ℝ → ℝ} {h F : ℝ → ℂ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hscale : α * (ε ^ 2 * ℓ) * radialCut ε < 1)
    (hK : 1 / 2 ≤ radialCut ε)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hc : rc ∈ Ioo 0 T) (hR : 0 < R)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ t, 0 < t → 0 < v t ∧ v t < 1 - α)
    (hξ : ContDiff ℝ 1 ξ) (hξ0 : ξ 0 = 0)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξR : MapsTo ξ (Icc 0 rc) (Ioo (-R) R))
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h) :
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    let c := radialOuterCoefficients ε ℓ α v
    let R₀ := radialOuterRadius ε ℓ α
    let g := normalizedBallModeFactor α ν rc v ξ
    let V := fun r => (l : ℝ) * (l + 1) * b.C r + b.Q r
    let f := fun r => g r * ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r))
    a ≤ c.xc →
    (∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧ ContinuousAt c.b x ∧
      ContinuousAt c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x) →
    ContinuousOn F (Icc a c.xc) →
    radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc = c.xc ∧
    HasDerivAt (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ)
      (-(2 * c.P c.xc / ε)) rc ∧
    ∃ k : ℂ, ∃ u p w q W Q : ℝ → ℂ,
      IsComplexRegularCenterSolution l R k h (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p ∧
      ContDiffOn ℝ ∞ u (Icc (-R) R) ∧ (∀ r ∈ Icc (-R) R, u (-r) = u r) ∧
      IsComplexRadialMode 0 rc (2 * b.B) (-2 * b.s * ν) (fun _ => 1) V w q f ∧
      IsComplexRadialMode a c.xc (-ε * c.B) (c.k * (ε * ν)) c.P
        (outerFourierPotential l R₀ c) W Q F ∧
      ComplexModeInterface ε (c.P c.xc) rc c.xc w q W Q ∧ w 0 = 0 ∧ W a = d ∧
      ∀ r ∈ Ioc 0 rc, w r = g r * ((ξ r : ℂ) ^ l * u (ξ r)) := by
  intro A b c R₀ g V f hac hcoeff hF
  have hL : 0 < ε ^ 2 * ℓ := by positivity
  have hK₀ : 0 < radialCut ε := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hK
  have hrc := hξpos hc
  obtain ⟨hvc, hvc₁⟩ := hvp _ hrc
  refine ⟨radialOuterCoordinate_interface (v := v) hα hL hK₀ hξc,
    hasDerivAt_radialOuterCoordinate_at_interface hε hℓ hα hα₁ hrc hξ₁ hvc hvc₁
      hK hξc (hclock rc hc), ?_⟩
  have hP' : ContinuousOn (deriv c.P) (Icc a c.xc) := fun x hx =>
    ((hcoeff x hx).1.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hPd : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x :=
    fun x hx => (hcoeff x hx).1.differentiableAt (by simp)
  have hPc : ContinuousOn c.P (Icc a c.xc) :=
    fun x hx => (hPd x hx).continuousAt.continuousWithinAt
  have hPpos (x : ℝ) (hx : x ∈ Icc a c.xc) : 0 < c.P x := (hcoeff x hx).2.2.2.1
  have hV : ContinuousOn (outerFourierPotential l R₀ c) (Icc a c.xc) := by
    have hb : ContinuousOn c.b (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.1.continuousWithinAt
    have hq : ContinuousOn c.q (Icc a c.xc) :=
      fun x hx => (hcoeff x hx).2.2.1.continuousWithinAt
    exact ((hb.div_const _).mul continuousOn_const).add hq
  let J := (↑(-(2 * c.P c.xc / ε)) : ℂ)
  have hJ : J ≠ 0 := Complex.ofReal_ne_zero.mpr
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero (hPpos _ ⟨hac, le_rfl⟩).ne') hε.ne'))
  have extend (w q H : ℝ → ℂ) (hH : ContinuousOn H (Icc a c.xc)) :
      ∃ W Q : ℝ → ℂ, IsComplexRadialMode a c.xc (-ε * c.B) (c.k * (ε * ν)) c.P
        (outerFourierPotential l R₀ c) W Q H ∧
        ComplexModeInterface ε (c.P c.xc) rc c.xc w q W Q := by
    obtain ⟨W, Q, hW, hval, hvel⟩ := exists_complexRadialMode_outer
      (B := -ε * c.B) (D := c.k * (ε * ν)) hac hPd hP'
      (fun x hx => (hPpos x hx).ne') hV hH (w rc) (q rc / J)
    refine ⟨W, Q, hW, hval.symm, ?_⟩
    change q rc = J * Q c.xc
    rw [hvel, mul_comm, div_mul_cancel₀ _ hJ]
  obtain ⟨u₀, p₀, h₀, hu₀, _, he₀⟩ := exists_complexRegularBallMode (ν := ν) l hR 1 hv ho
    hden hA (h := 0) contDiffOn_const (fun _ => rfl)
  obtain ⟨w₀, q₀, hwi₀, hwz₀, hnorm₀⟩ := h₀.exists_normalized_ball_mode
    contDiffOn_const hα hc hv ho hξ hξ0 hξpos hξR hden hA hdenClock hclock hode
  have hwi₀' : IsComplexRadialMode 0 rc (2 * b.B) (-2 * b.s * ν) (fun _ => 1) V w₀ q₀ := by
    have hz : (fun r : ℝ => normalizedBallModeFactor α ν rc v ξ r *
        ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * (0 : ℝ → ℂ) (ξ r))) = 0 := by
      funext r
      simp only [Pi.zero_apply, mul_zero]
    rw [← hz]
    exact hwi₀
  obtain ⟨W₀, Q₀, hWo₀, hm₀⟩ := extend w₀ q₀ 0 continuousOn_const
  have ht := complex_regular_mode_outer_trace_ne_zero hε hℓ hα hα₁ hc hξ.continuous hξ0 hξpos
    (fun x hx => Ioo_subset_Icc_self (hξR hx)) h₀ hscale hv.continuous hvp hac hPc
    (fun x hx => ⟨hPpos x hx, (hcoeff x hx).2.2.2.2⟩) hwi₀' hWo₀ hm₀ hwz₀ hnorm₀
  obtain ⟨u, p, hu, huu, _, hue⟩ := exists_complexRegularBallMode (ν := ν) l hR 0 hv ho hden hA hh he
  obtain ⟨w, q, hwi, hwz, hnorm⟩ := hu.exists_normalized_ball_mode
    hh hα hc hv ho hξ hξ0 hξpos hξR hden hA hdenClock hclock hode
  obtain ⟨W, Q, hWo, hm⟩ := extend w q F hF
  obtain ⟨k, hki, hko, hkm, hkd⟩ :=
    exists_matched_complexMode_dirichlet d hwi hWo hm hwi₀' hWo₀ hm₀ ht
  refine ⟨k, fun r => u r + k * u₀ r, fun r => p r + k * p₀ r,
    fun r => w r + k * w₀ r, fun r => q r + k * q₀ r,
    fun x => W x + k * W₀ x, fun x => Q x + k * Q₀ x, ?_,
    huu.add (contDiffOn_const.mul hu₀), ?_, hki, hko, hkm,
    by simp only [hwz, hwz₀, mul_zero, add_zero], hkd, ?_⟩
  · simpa only [mul_one, zero_add] using hu.add_const_mul_homogeneous (k := k) h₀
  · intro r hr
    change u (-r) + k * u₀ (-r) = u r + k * u₀ r
    rw [(hue r hr).1, (he₀ r hr).1]
  · intro r hr
    change w r + k * w₀ r = _
    rw [hnorm r hr, hnorm₀ r hr]
    ring

/-- The physical quotient at the reversed frequency gives the conjugate
forcing and conjugate center coefficient. -/
theorem IsComplexRegularCenterSolution.reverse_ball_frequency
    {l : ℕ} {R α ν : ℝ} {k : ℂ} {v : ℝ → ℝ} {h u p : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l R k h
      (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p) :
    IsComplexRegularCenterSolution l R (conj k) (fun x => conj (h x))
      (ballFourierC₁ α (-ν) v) (ballFourierC₀ l α (-ν) v)
      (fun x => conj (u x)) (fun x => conj (p x)) := by
  rw [show ballFourierC₁ α (-ν) v = fun x => conj (ballFourierC₁ α ν v x) from
    funext fun x => (ballFourierCoefficients_neg l α ν v x).1,
    show ballFourierC₀ l α (-ν) v = fun x => conj (ballFourierC₀ l α ν v x) from
    funext fun x => (ballFourierCoefficients_neg l α ν v x).2]
  exact hs.map_conj

/-- The normalized mode factor conjugates under reversal of physical
frequency, so the reconstructed ball amplitude reverses consistently. -/
theorem normalizedBallModeFactor_neg (α ν rc : ℝ) (v ξ : ℝ → ℝ) (r : ℝ) :
    normalizedBallModeFactor α (-ν) rc v ξ r = conj (normalizedBallModeFactor α ν rc v ξ r) := by
  rw [normalizedBallModeFactor, normalizedBallModeFactor, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- The sign of the second physical time derivative is the one used in
`ballFourierPotential` before the time translation removes the second
time derivative from the normalized operator. -/
theorem deriv_deriv_ballMode_timeCharacter (ν t : ℝ) :
    deriv (deriv (fun s : ℝ => Complex.exp (Complex.I * ν * s))) t =
      -((ν : ℂ) ^ 2) * Complex.exp (Complex.I * ν * t) := by
  rw [show deriv (fun s : ℝ => Complex.exp (Complex.I * ν * s)) =
    fun s : ℝ => (Complex.I * ν) * Complex.exp (Complex.I * ν * s) from
      funext fun s => (hasDerivAt_ballMode_timeCharacter ν s).deriv]
  rw [((hasDerivAt_ballMode_timeCharacter ν t).const_mul (Complex.I * (ν : ℂ))).deriv,
    ← mul_assoc]
  have h : Complex.I * (ν : ℂ) * (Complex.I * (ν : ℂ)) = -(ν : ℂ) ^ 2 := by
    rw [← pow_two, mul_pow, Complex.I_sq, neg_one_mul]
  rw [h]

/-- The opposite Fourier characters combine to the real Cartesian field.
In the ball take the solid harmonic for the spatial factor and the regular
quotient for the amplitude. The same identity with the spherical harmonic
and the continued amplitude gives the real outer field. -/
theorem ofReal_complexMode_pair (ν t Y : ℝ) (u : ℂ) :
    ((2 * Y * (u * Complex.exp (Complex.I * ν * t)).re : ℝ) : ℂ) =
      Y * (u * Complex.exp (Complex.I * ν * t) +
        conj u * Complex.exp (Complex.I * (-ν : ℝ) * t)) := by
  have h : Complex.exp (Complex.I * (-ν : ℝ) * t) =
      conj (Complex.exp (Complex.I * ν * t)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  rw [h, ← map_mul, Complex.add_conj]
  push_cast
  ring

/-- For sufficiently small scales, the physical outer coefficients supply
the smoothness and positivity premises of the Dirichlet theorem on the
entire extended interval. -/
theorem eventually_complexMode_outer_coefficients {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let a := -3 * radialCut ε / ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          let c := radialOuterCoefficients ε ℓ α v
          a ≤ c.xc ∧ ∀ x ∈ Icc a c.xc, ContDiffAt ℝ ∞ c.P x ∧ ContinuousAt c.b x ∧
            ContinuousAt c.q x ∧ 0 < c.P x ∧ 0 ≤ c.b x := by
  filter_upwards [eventually_radialOuterCoefficients hℓ] with ε he
  intro L a α ha ha₁ hr hs v hv ho href c
  obtain ⟨hε, _, _, _, _, hax, _, _, _, _, _, _, hc, _⟩ := he α ha ha₁ hr hs v hv ho href
  refine ⟨hax, fun x hx => ?_⟩
  obtain ⟨hP, hb, hq, hp, _, _, hb₀, _⟩ := hc x hx
  have hm : 0 < min 1 (ℓ / 16) := lt_min zero_lt_one (by positivity)
  exact ⟨hP, hb.continuousAt, hq.continuousAt, (mul_pos hm (pow_pos hε 2)).trans_le hp,
    (by norm_num : (0 : ℝ) ≤ 9 / 10).trans hb₀⟩

end NLW
