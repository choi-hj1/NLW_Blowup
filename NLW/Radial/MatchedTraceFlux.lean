module

public import NLW.Radial.ComplexModeTrace
public import NLW.Radial.ShellModeContinuation

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Conversion of physical radial shots to shell flux data -/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

private theorem hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt
    {a b : ℝ} {f f' : ℝ → ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt f (f' x) (Icc a b) x := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [Icc_self] at hx ⊢
    rw [mem_singleton_iff] at hx
    subst x
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr HasFDerivWithinAt.singleton
  have hc : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  rw [← hc, hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo (fun y hy => (hf y (hc ▸ hy)).mono Ioo_subset_Icc_self)
  have ht := (hf' x hx).mono Ioo_subset_Icc_self
  have he :
      Tendsto (fun y => (1 : ℝ →L[ℝ] ℝ).smulRight (f' y)) (𝓝[Ioo a b] x)
        (𝓝 ((1 : ℝ →L[ℝ] ℝ).smulRight (f' x))) :=
    (isBoundedBilinearMap_smulRight.continuous_right.continuousAt).tendsto.comp ht
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hd y hy).hasFDerivAt.fderiv.symm

/-- Multiplication of the shell velocity by the principal coefficient gives the divergence-form
flux. Continuity of the right-hand sides gives the two one-sided derivatives at the endpoints. -/
theorem IsComplexRadialMode.to_shell_flux {a b B D : ℝ} {P V : ℝ → ℝ}
    {W Q g : ℝ → ℂ} (hs : IsComplexRadialMode a b B D P V W Q g)
    (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    (hP₀ : ∀ x ∈ Icc a b, P x ≠ 0) (hV : ContinuousOn V (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    IsComplexShellMode a b P ((B : ℂ) + Complex.I * D) (fun x => (V x : ℂ)) g W
      (fun x => (P x : ℂ) * Q x) := by
  have hcP := Complex.continuous_ofReal.comp_continuousOn hP
  have hcV := Complex.continuous_ofReal.comp_continuousOn hV
  have hQ (x : ℝ) (hx : x ∈ Icc a b) :
      (P x : ℂ) * Q x / (P x : ℂ) = Q x := by
    rw [mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hP₀ x hx))]
  constructor
  · intro x hx
    rw [hQ x hx]
    refine hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt hab hs.continuous_position
      hs.continuous_velocity (fun y hy => ?_) hx
    obtain ⟨_, _, _, hw, _, _⟩ := hs.equation y hy
    exact hw
  · intro x hx
    rw [hQ x hx]
    refine hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt hab
      (hcP.mul hs.continuous_velocity)
      ((hg.sub (continuousOn_const.mul hs.continuous_velocity)).add
        (hcV.mul hs.continuous_position)) (fun y hy => ?_) hx
    obtain ⟨dP, dQ, hp, _, hq, he⟩ := hs.equation y hy
    refine (hp.ofReal_comp.mul hq).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    linear_combination he

/-- The real shell potential in the radial shot and the complex potential in the flux system
are evaluations of the same physical coefficients. -/
theorem shellFourierPotential_radialOuterCoefficients
    (l : ℕ) (ε ℓ α : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    let c := radialOuterCoefficients ε ℓ α v
    let ℛ := radialOuterRadius ε ℓ α
    shellFourierPotential l ℛ c.b c.q x = (outerFourierPotential l ℛ c x : ℂ) := by
  intro c ℛ
  rw [shellFourierPotential, outerFourierPotential]
  congr 1
  ring

/-- The drift uses the same physical frequency on the ball and the rescaled frequency
on the shell. -/
theorem shellFourierDrift_eq_radial (ε ν s B : ℝ) :
    shellFourierDrift ε ν s B = ((-ε * B : ℝ) : ℂ) + Complex.I * ((s * (ε * ν) : ℝ) : ℂ) := by
  simp only [shellFourierDrift, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- A center solution on a larger symmetric interval restricts to the physical ball. -/
theorem IsComplexRegularCenterSolution.restrict_radius
    {l : ℕ} {R T : ℝ} {a : ℂ} {h c₁ c₀ u p : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l T a h c₁ c₀ u p) (hRT : R ≤ T) :
    IsComplexRegularCenterSolution l R a h c₁ c₀ u p := by
  have hsub : Icc (-R) R ⊆ Icc (-T) T := Icc_subset_Icc (neg_le_neg hRT) hRT
  exact ⟨hs.value_zero, hs.velocity_zero, hs.continuous_velocity.mono hsub,
    fun x hx => (hs.hasDerivWithinAt_position x (hsub hx)).mono hsub,
    fun x hx hx₀ => (hs.hasDerivWithinAt_velocity x (hsub hx) hx₀).mono hsub⟩

/-- At the physical interface the conjugation is normalized to one. Its derivative in
the radial coordinate `r` is the chart slope multiplied by the clock derivative. -/
theorem ComplexModeInterface.to_matched_endpoints
    {l : ℕ} {α ν ε K P rc xc T L : ℝ} {v ξ : ℝ → ℝ}
    {u p w q W Q : ℝ → ℂ}
    (hm : ComplexModeInterface ε P rc xc w q W Q)
    (hc : rc ∈ Ioo 0 T) (hξ : Continuous ξ) (hv : Continuous v)
    (hpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
    (hu : ∀ y ∈ Icc (-L) L, HasDerivWithinAt u (p y) (Icc (-L) L) y)
    (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (hq : HasDerivWithinAt w (q rc) (Icc 0 rc) rc)
    (hnorm : ∀ r ∈ Ioc 0 rc, w r =
      normalizedBallModeFactor α ν rc v ξ r * ((ξ r : ℂ) ^ l * u (ξ r)))
    (hε : ε ≠ 0) (hK : K ≠ 0) (hP₀ : P ≠ 0)
    (hP : P = K * radialA α (v (ξ rc))) :
    let R := ξ rc
    let A := radialA α (v R)
    let slope := ballToShellModeSlope l ν R
      (radialConjugationLogRate α R / A) (radialConjugationShiftRate α (v R) / A) (u R) (p R)
    W xc = (R : ℂ) ^ l * u R ∧
    q rc = ((-2 / ε : ℝ) : ℂ) * ((P : ℂ) * Q xc) ∧
    (P : ℂ) * Q xc = (P : ℂ) * ((ε / (-2 * K) : ℝ) : ℂ) * slope := by
  intro R A slope
  have hA : A ≠ 0 := fun hz => hP₀ (by rw [hP, show radialA α (v (ξ rc)) = 0 from hz, mul_zero])
  have hrc : rc ∈ Ioc 0 rc := ⟨hc.1, le_rfl⟩
  have hvalue : W xc = (R : ℂ) ^ l * u R := by
    rw [← hm.value, hnorm rc hrc]
    simp [normalizedBallModeFactor, R]
  have hvelocity : q rc = ((-2 / ε : ℝ) : ℂ) * ((P : ℂ) * Q xc) := by
    rw [hm.velocity]
    push_cast
    ring
  have hR := hξL (Ioc_subset_Icc_self hrc)
  have hu' := (hu _ (Ioo_subset_Icc_self hR)).hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hR) Ioo_subset_Icc_self)
  have hd := hasDerivAt_radialConjugationAmplitude (α := α) hξ.continuousOn hpos hc hc
  have hH := hasDerivAt_radialConjugationShift (α := α)
    (hv.comp hξ).continuousOn hc hc
  have hf := ((hclock.ofReal_comp.pow l).mul (hu'.scomp rc hclock))
  have hphase := ((hH.ofReal_comp.const_mul (-(Complex.I * (ν : ℂ)))).cexp)
  have hprod := (hd.ofReal_comp.mul hphase).mul hf
  have hnorm' : HasDerivWithinAt w ((A : ℂ) * slope) (Ioc 0 rc) rc := by
    refine (hprod.hasDerivWithinAt.congr_deriv ?_).congr (fun r hr => hnorm r hr) (hnorm rc hrc)
    simp only [Pi.mul_apply, Pi.pow_apply, radialConjugationAmplitude_base, radialConjugationShift_base,
      one_mul, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.real_smul, Function.comp_apply, Complex.ofReal_div, slope,
      ballToShellModeSlope, R, A]
    field_simp [Complex.ofReal_ne_zero.mpr (show radialA α (v (ξ rc)) ≠ 0 from hA)]
    ring
  have hderiv := ((hq.mono Ioc_subset_Icc_self).derivWithin (uniqueDiffOn_Ioc 0 rc _ hrc)).symm.trans
    (hnorm'.derivWithin (uniqueDiffOn_Ioc 0 rc _ hrc))
  refine ⟨hvalue, hvelocity, ?_⟩
  calc
    (P : ℂ) * Q xc = ((-ε / 2 : ℝ) : ℂ) * q rc := by
      rw [hvelocity]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hε]
    _ = (P : ℂ) * ((ε / (-2 * K) : ℝ) : ℂ) * slope := by
      rw [hderiv, hP]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hK]
      ring

/-- A vanishing divided ball source has identically zero transformed shell source. -/
theorem ballToShellModeSource_zero (ε ν : ℝ) (κ d H : ℝ → ℝ) :
    ballToShellModeSource ε ν κ d H 0 = 0 := by
  funext y
  simp only [ballToShellModeSource, Pi.zero_apply, mul_zero]

/-- In the physical chart, the source transition agrees with the normalized radial source
multiplied by the shell operator conversion factor. The radius map `r` is evaluated only
where it is an inverse of the physical clock `ξ`. -/
theorem ballToShellModeSource_eq_radial {l : ℕ} {ε ν α rc y P : ℝ}
    {v ξ r κ : ℝ → ℝ} {h : ℝ → ℂ} (hchart : ξ (r y) = y)
    (hκ : κ y ≠ 0) (hA : radialA α (v y) ≠ 0) (hP : P = κ y * radialA α (v y)) :
    ballToShellModeSource ε ν κ
      (radialConjugationAmplitude α rc ξ ∘ r) (radialConjugationShift α rc (v ∘ ξ) ∘ r)
      (fun z => (radialA α (v z) : ℂ) * (z : ℂ) ^ l * h z) y =
    ((ε ^ 2 / (4 * P) : ℝ) : ℂ) * (normalizedBallModeFactor α ν rc v ξ (r y) *
      ((radialA α (v (ξ (r y))) : ℂ) ^ 2 * (ξ (r y) : ℂ) ^ l * h (ξ (r y)))) := by
  rw [hchart, hP]
  simp only [ballToShellModeSource, ballToShellModeFactor, normalizedBallModeFactor,
    Function.comp_apply]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hκ, Complex.ofReal_ne_zero.mpr hA]

section PhysicalShot

variable {l : ℕ} {ε ℓ α ν a rc T L : ℝ} {v ξ : ℝ → ℝ}

local notation "𝒸" => radialOuterCoefficients ε ℓ α v
local notation "ρc" => ξ rc
local notation "𝒦" => radialCut ε
local notation "A" => (fun y => radialA α (v y))
local notation "ℛ" => radialOuterRadius ε ℓ α
local notation "𝒟" => shellFourierDrift ε ν (OuterCoefficients.k 𝒸) (OuterCoefficients.B 𝒸)
local notation "𝒱" => shellFourierPotential l ℛ (OuterCoefficients.b 𝒸) (OuterCoefficients.q 𝒸)
local notation "dRate" =>
  ((Real.cosh ρc / Real.sinh ρc - OuterCoefficients.B 𝒸) / A ρc)
local notation "HRate" => (((1 + 2 * α) * v ρc - Real.sqrt (1 + 2 * α)) / A ρc)

local notation "κphys" => radialKappa α (ε ^ 2 * ℓ)
local notation "χphys" => (fun y => (κphys y - 1) / ε)

/-- On the physical overlap, prescribing the shell source by scaling the normalized
radial source gives the ball-to-shell transition in the common chart. -/
theorem eqOn_physical_shell_source
    {O : Set ℝ} {r : ℝ → ℝ} {h g : ℝ → ℂ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hvp : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α)
    (hr : MapsTo r O (Ioo 0 T)) (hchart : EqOn (ξ ∘ r) id O)
    (hphys : ∀ y ∈ O, 1 / 2 ≤ κphys y)
    (hg : ∀ y ∈ O, g (χphys y) =
      ((ε ^ 2 / (4 * (𝒸).P (χphys y)) : ℝ) : ℂ) *
        (normalizedBallModeFactor α ν rc v ξ (r y) *
          ((A (ξ (r y)) : ℂ) ^ 2 * (ξ (r y) : ℂ) ^ l * h (ξ (r y))))) :
    EqOn (g ∘ χphys) (ballToShellModeSource ε ν κphys
      (radialConjugationAmplitude α rc ξ ∘ r) (radialConjugationShift α rc (v ∘ ξ) ∘ r)
      (fun y => (A y : ℂ) * (y : ℂ) ^ l * h y)) O := by
  intro y hy
  have hey : ξ (r y) = y := hchart hy
  have hξr := hξpos (hr hy)
  obtain ⟨hv₀, hv₁⟩ := hvp _ hξr
  have hky : 0 < κphys y := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hphys y hy)
  obtain ⟨_, hp, _, _, _⟩ := radial_outer_physical_coefficients hε hℓ hα hα₁ hξr hξ₁ hv₀ hv₁
    (hey.symm ▸ hphys y hy)
  change (𝒸).P (χphys (ξ (r y))) = κphys (ξ (r y)) * A (ξ (r y)) at hp
  rw [hey] at hp hv₀ hv₁
  have hAy := (radial_coefficient_bounds hα hα₁ hv₀.le hv₁.le).1.ne'
  exact (hg y hy).trans (ballToShellModeSource_eq_radial hey hky.ne' hAy hp).symm

/-- The physical homogeneous unit shot supplies the nonzero Dirichlet trace of the
matched shell continuation. The center quotient is restricted to the cutoff radius. -/
theorem exists_matchedBallShellMode_unit_trace
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hscale : α * (ε ^ 2 * ℓ) * 𝒦 < 1) (hK : 1 / 2 ≤ 𝒦)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1) (hξc : ρc = radialXi α (ε ^ 2 * ℓ) 𝒦)
    (hc : rc ∈ Ioo 0 T) (hL : 0 < L)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α)
    (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0) (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
    (hden : ∀ y ∈ Icc (-L) L, 1 - v y ^ 2 ≠ 0)
    (hA : ∀ y ∈ Icc (-L) L, A y ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A (ξ r)) r)
    (hode : ∀ r ∈ Ioo 0 T, A (ξ r) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (ha : a ≤ (𝒸).xc)
    (hcoeff : ∀ x ∈ Icc a (𝒸).xc, ContDiffAt ℝ ∞ (𝒸).P x ∧ ContinuousAt (𝒸).b x ∧
      ContinuousAt (𝒸).q x ∧ 0 < (𝒸).P x ∧ 0 ≤ (𝒸).b x) :
    ∃ u p F J, IsComplexRegularCenterSolution l ρc 1 0 (ballFourierC₁ α ν v)
      (ballFourierC₀ l α ν v) u p ∧
      IsMatchedShellMode l ν ρc dRate HRate ε 𝒦 a (𝒸).xc (𝒸).P 𝒟 𝒱 0 u p F J ∧ F a ≠ 0 := by
  have hK₀ : 0 < 𝒦 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hK
  have hscale₀ : 0 < ε ^ 2 * ℓ := by positivity
  have hκ : radialKappa α (ε ^ 2 * ℓ) ρc = 𝒦 := by
    rw [hξc, radialKappa_radialXi hα hscale₀ hK₀]
  have hR := hξpos hc
  obtain ⟨hvc, hvc₁⟩ := hvp _ hR
  have hX := radialOuterCoordinate_interface (v := v) hα hscale₀ hK₀ hξc
  obtain ⟨_, hPinterface, _⟩ :=
    radial_outer_physical_coefficients hε hℓ hα hα₁ hR hξ₁ hvc hvc₁ (hκ.symm ▸ hK)
  rw [hX, hκ] at hPinterface
  have hPd : ∀ x ∈ Icc a (𝒸).xc, DifferentiableAt ℝ (𝒸).P x :=
    fun x hx => (hcoeff x hx).1.differentiableAt (by simp)
  have hP : ContinuousOn (𝒸).P (Icc a (𝒸).xc) :=
    fun x hx => (hPd x hx).continuousAt.continuousWithinAt
  have hP' : ContinuousOn (deriv (𝒸).P) (Icc a (𝒸).xc) := fun x hx =>
    ((hcoeff x hx).1.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hP₀ (x : ℝ) (hx : x ∈ Icc a (𝒸).xc) : (𝒸).P x ≠ 0 := (hcoeff x hx).2.2.2.1.ne'
  have hb : ContinuousOn (𝒸).b (Icc a (𝒸).xc) := fun x hx => (hcoeff x hx).2.1.continuousWithinAt
  have hq : ContinuousOn (𝒸).q (Icc a (𝒸).xc) := fun x hx => (hcoeff x hx).2.2.1.continuousWithinAt
  have hV : ContinuousOn (outerFourierPotential l ℛ 𝒸) (Icc a (𝒸).xc) :=
    ((hb.div_const _).mul continuousOn_const).add hq
  obtain ⟨u, p, hu, _, _, _⟩ := exists_complexRegularBallMode (ν := ν) l hL 1 hv ho
    hden hA (h := 0) contDiffOn_const (fun _ => rfl)
  obtain ⟨w, q, hwi, hw₀, hnorm⟩ := hu.exists_normalized_ball_mode
    contDiffOn_const hα hc hv ho hξ hξ₀ hξpos hξL hden hA hdenClock hclock hode
  have hz : (fun r : ℝ => normalizedBallModeFactor α ν rc v ξ r *
      (((A (ξ r) : ℝ) : ℂ) ^ 2 * (ξ r : ℂ) ^ l * (0 : ℝ → ℂ) (ξ r))) = 0 := by
    funext r
    simp only [Pi.zero_apply, mul_zero]
  rw [hz] at hwi
  let jac : ℂ := (-(2 * (𝒸).P (𝒸).xc / ε) : ℝ)
  have hjac : jac ≠ 0 := Complex.ofReal_ne_zero.mpr
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero (hP₀ _ ⟨ha, le_rfl⟩)) hε.ne'))
  obtain ⟨W, Q, hWo, hval, hvel⟩ := exists_complexRadialMode_outer
    (B := -ε * (𝒸).B) (D := (𝒸).k * (ε * ν)) ha hPd hP' hP₀ hV
    (F := 0) continuousOn_const (w rc) (q rc / jac)
  have hmatch : ComplexModeInterface ε ((𝒸).P (𝒸).xc) rc (𝒸).xc w q W Q := by
    refine ⟨hval.symm, ?_⟩
    change q rc = jac * Q (𝒸).xc
    rw [hvel, mul_div_cancel₀ _ hjac]
  have ht := complex_regular_mode_outer_trace_ne_zero hε hℓ hα hα₁ hc hξ.continuous hξ₀ hξpos
    (fun x hx => Ioo_subset_Icc_self (hξL hx)) hu hscale hv.continuous hvp ha hP
    (fun x hx => (hcoeff x hx).2.2.2) hwi hWo hmatch hw₀ hnorm
  have hw' : HasDerivWithinAt w (q rc) (Icc 0 rc) rc := by
    refine hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt hc.1.le hwi.continuous_position
      hwi.continuous_velocity (fun x hx => ?_) ⟨hc.1.le, le_rfl⟩
    obtain ⟨_, _, _, hp, _, _⟩ := hwi.equation x hx
    exact hp
  obtain ⟨hW, _, hJ⟩ := hmatch.to_matched_endpoints hc hξ.continuous hv.continuous hξpos hξL
    hu.hasDerivWithinAt_position (hclock rc hc) hw' hnorm hε.ne' hK₀.ne'
    (hP₀ _ ⟨ha, le_rfl⟩) hPinterface
  have hpot : 𝒱 = fun x => (outerFourierPotential l ℛ 𝒸 x : ℂ) :=
    funext (shellFourierPotential_radialOuterCoefficients l ε ℓ α v)
  have hVc : ContinuousOn 𝒱 (Icc a (𝒸).xc) := by
    rw [hpot]
    exact Complex.continuous_ofReal.comp_continuousOn hV
  have hs : IsComplexShellMode a (𝒸).xc (𝒸).P 𝒟 𝒱 0 W (fun x => ((𝒸).P x : ℂ) * Q x) := by
    rw [shellFourierDrift_eq_radial, hpot]
    exact hWo.to_shell_flux ha hP hP₀ hV continuousOn_const
  have hRle : ρc ≤ L := (hξL ⟨hc.1.le, le_rfl⟩).2.le
  have hphysical : IsMatchedShellMode l ν ρc dRate HRate ε 𝒦 a (𝒸).xc (𝒸).P 𝒟 𝒱 0 u p W
      (fun x => ((𝒸).P x : ℂ) * Q x) := by
    refine ⟨hs, hW, ?_⟩
    have hB : (𝒸).B = radialConjugationB α := rfl
    simpa only [hB, radialConjugationLogRate, Real.coth_eq_cosh_div_sinh,
      radialConjugationShiftRate] using hJ
  obtain ⟨F, J, hF⟩ := exists_matchedShellMode (l := l) (ν := ν) (R := ρc)
    (dξ := dRate) (Hξ := HRate) (ε := ε) (K := 𝒦) ha hP hP₀ hVc continuousOn_const u p
  have he := (hF.eqOn hphysical ha hP hP₀ hVc rfl rfl).1 (left_mem_Icc.mpr ha)
  exact ⟨u, p, F, J, hu.restrict_radius hRle, hF, he ▸ ht⟩

/-- The physical divided source gives a regular matched solution with zero artificial-boundary
trace. The correction adds the unit shot with its trace fixed by shell uniqueness. -/
theorem exists_physical_matchedBallShellMode_zero_dirichlet
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hscale : α * (ε ^ 2 * ℓ) * 𝒦 < 1) (hK : 1 / 2 ≤ 𝒦)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1) (hξc : ρc = radialXi α (ε ^ 2 * ℓ) 𝒦)
    (hc : rc ∈ Ioo 0 T) (hL : 0 < L)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α)
    (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0) (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
    (hden : ∀ y ∈ Icc (-L) L, 1 - v y ^ 2 ≠ 0)
    (hA : ∀ y ∈ Icc (-L) L, A y ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A (ξ r)) r)
    (hode : ∀ r ∈ Ioo 0 T, A (ξ r) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (ha : a ≤ (𝒸).xc)
    (hcoeff : ∀ x ∈ Icc a (𝒸).xc, ContDiffAt ℝ ∞ (𝒸).P x ∧ ContinuousAt (𝒸).b x ∧
      ContinuousAt (𝒸).q x ∧ 0 < (𝒸).P x ∧ 0 ≤ (𝒸).b x)
    {O : Set ℝ} {r : ℝ → ℝ} {h g : ℝ → ℂ}
    (hh : ContDiffOn ℝ ∞ h (Icc (-ρc) ρc)) (he : Function.Even h)
    (hg : ContinuousOn g (Icc a (𝒸).xc))
    (hmap : MapsTo χphys O (Icc a (𝒸).xc))
    (hr : MapsTo r O (Ioo 0 T)) (hchart : EqOn (ξ ∘ r) id O)
    (hphys : ∀ y ∈ O, 1 / 2 ≤ κphys y)
    (hsource : ∀ y ∈ O, g (χphys y) =
      ((ε ^ 2 / (4 * (𝒸).P (χphys y)) : ℝ) : ℂ) *
        (normalizedBallModeFactor α ν rc v ξ (r y) *
          ((A (ξ (r y)) : ℂ) ^ 2 * (ξ (r y) : ℂ) ^ l * h (ξ (r y))))) :
    ∃ z u p F J, IsComplexRegularCenterSolution l ρc z h (ballFourierC₁ α ν v)
      (ballFourierC₀ l α ν v) u p ∧
      IsMatchedShellMode l ν ρc dRate HRate ε 𝒦 a (𝒸).xc (𝒸).P 𝒟 𝒱 g u p F J ∧
      ContDiffOn ℝ ∞ u (Icc (-ρc) ρc) ∧ ContDiffOn ℝ ∞ p (Icc (-ρc) ρc) ∧ F a = 0 := by
  obtain ⟨u₁, p₁, F₁, J₁, hu₁, hF₁, ht⟩ := exists_matchedBallShellMode_unit_trace
    (l := l) (ν := ν) hε hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀ hξpos
    hξL hden hA hdenClock hclock hode ha hcoeff
  have hR := hξpos hc
  have hRle : ρc ≤ L := (hξL ⟨hc.1.le, le_rfl⟩).2.le
  have hsub : Icc (-ρc) ρc ⊆ Icc (-L) L := Icc_subset_Icc (neg_le_neg hRle) hRle
  have hden' : ∀ y ∈ Icc (-ρc) ρc, 1 - v y ^ 2 ≠ 0 := fun y hy => hden y (hsub hy)
  have hA' : ∀ y ∈ Icc (-ρc) ρc, A y ≠ 0 := fun y hy => hA y (hsub hy)
  have hP : ContinuousOn (𝒸).P (Icc a (𝒸).xc) :=
    fun x hx => (hcoeff x hx).1.continuousAt.continuousWithinAt
  have hP₀ : ∀ x ∈ Icc a (𝒸).xc, (𝒸).P x ≠ 0 := fun x hx => (hcoeff x hx).2.2.2.1.ne'
  have hb : ContinuousOn (𝒸).b (Icc a (𝒸).xc) := fun x hx => (hcoeff x hx).2.1.continuousWithinAt
  have hq : ContinuousOn (𝒸).q (Icc a (𝒸).xc) := fun x hx => (hcoeff x hx).2.2.1.continuousWithinAt
  have htransition := eqOn_physical_shell_source hε hℓ hα hα₁ hξ₁ hξpos hvp hr hchart hphys hsource
  obtain ⟨u₀, p₀, F₀, J₀, hu₀, hF₀, hu₀s, hp₀s, _⟩ :=
    exists_matchedBallShellMode (dξ := dRate) (Hξ := HRate) (K := 𝒦) (s := (𝒸).k)
      (B := (𝒸).B) (Rstar := ℛ) hR ha 0 hv ho hden' hA' hh he hP hP₀ hb hq hg hmap htransition
  obtain ⟨h₁, h₀⟩ := contDiffOn_ballFourierCoefficients (ν := ν) l hv hden' hA'
  obtain ⟨hu₁s, hp₁s⟩ := hu₁.contDiffOn hR contDiffOn_const h₁ h₀
  let z := -F₀ a / F₁ a
  refine ⟨z, _, _, _, _, ?_, hF₀.add_mul hF₁ z, hu₀s.add (contDiffOn_const.mul hu₁s),
    hp₀s.add (contDiffOn_const.mul hp₁s), ?_⟩
  · simpa only [zero_add, mul_one] using hu₀.add_const_mul_homogeneous (k := z) hu₁
  · change F₀ a + (-F₀ a / F₁ a) * F₁ a = 0
    rw [div_mul_cancel₀ _ ht, add_neg_cancel]

end PhysicalShot

end NLW
