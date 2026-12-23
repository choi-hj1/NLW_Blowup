module

public import NLW.Radial.PhysicalJoinedCore

/-! # Mode-by-mode uniqueness for the unperturbed joined Dirichlet problem

Proposition 5.3, step 1 of the proof (the inverse of the radial operator). For a fixed angular and
temporal mode, the joined problem is an ordinary differential problem: a regular ball shot
(`IsComplexRegularCenterSolution`) continued across the seam into the shell (`IsMatchedShellMode`),
with the Dirichlet condition at the outer shell end `x = a`.

Regular solutions are determined by their center value (`IsComplexRegularCenterSolution.eqOn`)
and the shell continuation by its seam data (`IsMatchedShellMode.eqOn`). Hence
the Dirichlet trace is affine in the center value, with slope the Dirichlet
trace `F₁ a` of the homogeneous unit shot. The exact nonresonance condition is
`F₁ a ≠ 0` (`PhysicalJoinedModeNonresonant`):

* under it, two joined Dirichlet modes with the same forcing coincide
  (`PhysicalJoinedDirichletMode.eqOn_of_nonresonant`), and a homogeneous one
  vanishes (`joinedMode_eq_zero_of_nonresonant`);
* without it, adding the unit shot to any Dirichlet mode gives a second
  Dirichlet mode with a different center value (`joinedMode_add_unit_of_resonant`).
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- Adding a multiple of the homogeneous unit shot shifts the center value. -/
theorem IsComplexRegularCenterSolution.add_mul_unit {l : ℕ} {R : ℝ} {a : ℂ}
    {h c₁ c₀ u p v q : ℝ → ℂ}
    (hu : IsComplexRegularCenterSolution l R a h c₁ c₀ u p)
    (hv : IsComplexRegularCenterSolution l R 1 0 c₁ c₀ v q) (b : ℂ) :
    IsComplexRegularCenterSolution l R (a + b) h c₁ c₀
      (fun x => u x + b * v x) (fun x => p x + b * q x) := by
  refine ⟨?_, ?_, hu.continuous_velocity.add (continuousOn_const.mul hv.continuous_velocity),
    ?_, ?_⟩
  · simp only [hu.value_zero, hv.value_zero, mul_one]
  · simp only [hu.velocity_zero, hv.velocity_zero, mul_zero, add_zero]
  · exact fun x hx => (hu.hasDerivWithinAt_position x hx).add
      ((hv.hasDerivWithinAt_position x hx).const_mul b)
  · intro x hx hx₀
    refine ((hu.hasDerivWithinAt_velocity x hx hx₀).add
      ((hv.hasDerivWithinAt_velocity x hx hx₀).const_mul b)).congr_deriv ?_
    simp only [complexRegularCenterSource, Pi.zero_apply, Complex.real_smul]
    ring

/-- The zero field is a homogeneous regular solution with center value zero. -/
theorem isComplexRegularCenterSolution_zero {l : ℕ} {R : ℝ} {c₁ c₀ : ℝ → ℂ} :
    IsComplexRegularCenterSolution l R 0 0 c₁ c₀ 0 0 := by
  refine ⟨rfl, rfl, continuousOn_const, fun x _ => ?_, fun x _ _ => ?_⟩
  · exact (hasDerivWithinAt_const x (Icc (-R) R) (0 : ℂ)).congr_deriv rfl
  · refine (hasDerivWithinAt_const x (Icc (-R) R) (0 : ℂ)).congr_deriv ?_
    simp [complexRegularCenterSource]

/-- The zero field is a homogeneous matched shell continuation of the zero shot. -/
theorem isMatchedShellMode_zero {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ} {P : ℝ → ℝ}
    {D : ℂ} {V : ℝ → ℂ} :
    IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V 0 0 0 0 0 := by
  refine ⟨⟨fun x _ => ?_, fun x _ => ?_⟩, by simp, by simp [ballToShellModeSlope]⟩
  · refine (hasDerivWithinAt_const x (Icc xMinus xc) (0 : ℂ)).congr_deriv ?_
    simp
  · refine (hasDerivWithinAt_const x (Icc xMinus xc) (0 : ℂ)).congr_deriv ?_
    simp

section Generic

variable {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ} {z z' D : ℂ}
  {P : ℝ → ℝ} {h c₁ c₀ V g u p F J U W G Q u₁ p₁ F₁ J₁ : ℝ → ℂ}

/-- Proposition 5.3, step 1 of the proof, uniqueness for one joined mode: if the homogeneous unit
shot has nonzero Dirichlet trace, two regular matched solutions with the same forcing and the same
Dirichlet trace coincide, including their center values. -/
theorem joinedMode_eqOn_of_nonresonant
    (hR : 0 < R) (hx : xMinus ≤ xc)
    (hh : ContinuousOn h (Icc (-R) R)) (hc₁ : ContinuousOn c₁ (Icc (-R) R))
    (hc₀ : ContinuousOn c₀ (Icc (-R) R)) (hP : ContinuousOn P (Icc xMinus xc))
    (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0) (hV : ContinuousOn V (Icc xMinus xc))
    (hu₁ : IsComplexRegularCenterSolution l R 1 0 c₁ c₀ u₁ p₁)
    (hF₁ : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V 0 u₁ p₁ F₁ J₁)
    (hres : F₁ xMinus ≠ 0)
    (hu : IsComplexRegularCenterSolution l R z h c₁ c₀ u p)
    (hF : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J)
    (hU : IsComplexRegularCenterSolution l R z' h c₁ c₀ U W)
    (hG : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g U W G Q)
    (hD : F xMinus = G xMinus) :
    z = z' ∧ EqOn u U (Icc (-R) R) ∧ EqOn p W (Icc (-R) R) ∧
      EqOn F G (Icc xMinus xc) ∧ EqOn J Q (Icc xMinus xc) := by
  have hRR : R ∈ Icc (-R) R := right_mem_Icc.mpr (neg_le_self hR.le)
  have hsum := hU.add_mul_unit hu₁ (z - z')
  rw [add_sub_cancel] at hsum
  obtain ⟨eu, ep⟩ := hu.eqOn hsum hR hh hc₁ hc₀
  have eF : F xMinus = G xMinus + (z - z') * F₁ xMinus :=
    (hF.eqOn (hG.add_mul hF₁ (z - z')) hx hP hP₀ hV (eu hRR) (ep hRR)).1
      (left_mem_Icc.mpr hx)
  have hz : z = z' := by
    rw [hD] at eF
    have hm : (z - z') * F₁ xMinus = 0 := by linear_combination -eF
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hres)
  subst hz
  obtain ⟨eu', ep'⟩ := hu.eqOn hU hR hh hc₁ hc₀
  obtain ⟨eF', eJ'⟩ := hF.eqOn hG hx hP hP₀ hV (eu' hRR) (ep' hRR)
  exact ⟨rfl, eu', ep', eF', eJ'⟩

/-- Proposition 5.3, step 1 of the proof, trivial kernel of one joined mode: under nonresonance a
homogeneous regular matched solution with zero Dirichlet trace vanishes. -/
theorem joinedMode_eq_zero_of_nonresonant
    (hR : 0 < R) (hx : xMinus ≤ xc)
    (hc₁ : ContinuousOn c₁ (Icc (-R) R))
    (hc₀ : ContinuousOn c₀ (Icc (-R) R)) (hP : ContinuousOn P (Icc xMinus xc))
    (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0) (hV : ContinuousOn V (Icc xMinus xc))
    (hu₁ : IsComplexRegularCenterSolution l R 1 0 c₁ c₀ u₁ p₁)
    (hF₁ : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V 0 u₁ p₁ F₁ J₁)
    (hres : F₁ xMinus ≠ 0)
    (hu : IsComplexRegularCenterSolution l R z 0 c₁ c₀ u p)
    (hF : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V 0 u p F J)
    (hD : F xMinus = 0) :
    z = 0 ∧ EqOn u 0 (Icc (-R) R) ∧ EqOn p 0 (Icc (-R) R) ∧
      EqOn F 0 (Icc xMinus xc) ∧ EqOn J 0 (Icc xMinus xc) :=
  joinedMode_eqOn_of_nonresonant hR hx continuousOn_const hc₁ hc₀ hP hP₀ hV hu₁ hF₁ hres
    hu hF isComplexRegularCenterSolution_zero isMatchedShellMode_zero hD

/-- Proposition 5.3, step 1 of the proof, exactness of the nonresonance condition: if the
homogeneous unit shot has zero Dirichlet trace, adding it to a Dirichlet mode produces a second
Dirichlet mode with the same forcing and center value shifted by one. -/
theorem joinedMode_add_unit_of_resonant
    (hu₁ : IsComplexRegularCenterSolution l R 1 0 c₁ c₀ u₁ p₁)
    (hF₁ : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V 0 u₁ p₁ F₁ J₁)
    (hres : F₁ xMinus = 0)
    (hu : IsComplexRegularCenterSolution l R z h c₁ c₀ u p)
    (hF : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J)
    (hD : F xMinus = 0) :
    IsComplexRegularCenterSolution l R (z + 1) h c₁ c₀
      (fun x => u x + 1 * u₁ x) (fun x => p x + 1 * p₁ x) ∧
    IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g
      (fun x => u x + 1 * u₁ x) (fun x => p x + 1 * p₁ x)
      (fun x => F x + 1 * F₁ x) (fun x => J x + 1 * J₁ x) ∧
    F xMinus + 1 * F₁ xMinus = 0 ∧ z + 1 ≠ z := by
  refine ⟨hu.add_mul_unit hu₁ 1, hF.add_mul hF₁ 1, by rw [hD, hres]; ring, ?_⟩
  intro hz
  have h1 : (1 : ℂ) = 0 := by linear_combination hz
  exact one_ne_zero h1

end Generic

section Physical

/-- The exact nonresonance condition of the joined Dirichlet mode `(m, Ω, l)`:
the homogeneous regular ball shot with center value one, continued across
the seam into the shell, has nonzero Dirichlet trace at the outer end `a`. -/
@[expose] def PhysicalJoinedModeNonresonant (ε α a R K Rstar : ℝ) (v : ℝ → ℝ)
    (c : OuterCoefficients) (m : ℤ × ℤ) (Ω : ℝ × ℝ) (l : ℕ) : Prop :=
  ∃ u₁ p₁ F₁ J₁ : ℝ → ℂ,
    IsComplexRegularCenterSolution l R 1 0 (ballFourierC₁ α (matchedBallFrequency m Ω ε) v)
      (ballFourierC₀ l α (matchedBallFrequency m Ω ε) v) u₁ p₁ ∧
    IsMatchedShellMode l (matchedBallFrequency m Ω ε) R
      (radialConjugationLogRate α R / radialA α (v R))
      (radialConjugationShiftRate α (v R) / radialA α (v R)) ε K a c.xc c.P
      (shellFourierDrift ε (matchedBallFrequency m Ω ε) c.k c.B)
      (shellFourierPotential l Rstar c.b c.q) 0 u₁ p₁ F₁ J₁ ∧
    F₁ a ≠ 0

variable {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients} {m : ℤ × ℤ}
  {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}

theorem continuousOn_shellFourierPotential {s : Set ℝ} (hb : ContinuousOn c.b s)
    (hq : ContinuousOn c.q s) :
    ContinuousOn (shellFourierPotential l Rstar c.b c.q) s :=
  Complex.continuous_ofReal.comp_continuousOn
    ((((hb.mul continuousOn_const).mul continuousOn_const).div_const _).add hq)

/-- Proposition 5.3, step 1 of the proof, uniqueness of the unperturbed joined problem mode by mode:
under `PhysicalJoinedModeNonresonant`, two physical joined Dirichlet modes with the same forcing
have the same center value, ball amplitude and slope, shell amplitude and flux. -/
theorem PhysicalJoinedDirichletMode.eqOn_of_nonresonant
    (f f' : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g)
    (hnr : PhysicalJoinedModeNonresonant ε α a R K Rstar v c m Ω l)
    (hR : 0 < R) (ha : a ≤ c.xc) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hh : ContinuousOn h (Icc (-R) R)) (hP : ContinuousOn c.P (Icc a c.xc))
    (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) (hb : ContinuousOn c.b (Icc a c.xc))
    (hq : ContinuousOn c.q (Icc a c.xc)) :
    f.center = f'.center ∧ EqOn f.ballAmplitude f'.ballAmplitude (Icc (-R) R) ∧
      EqOn f.ballSlope f'.ballSlope (Icc (-R) R) ∧
      EqOn f.shellAmplitude f'.shellAmplitude (Icc a c.xc) ∧
      EqOn f.shellFlux f'.shellFlux (Icc a c.xc) := by
  obtain ⟨u₁, p₁, F₁, J₁, h₁, h₂, h₃⟩ := hnr
  have hc := contDiffOn_ballFourierCoefficients (ν := matchedBallFrequency m Ω ε) l hv hw hA
  exact joinedMode_eqOn_of_nonresonant hR ha hh hc.1.continuousOn hc.2.continuousOn hP hP₀
    (continuousOn_shellFourierPotential hb hq) h₁ h₂ h₃ f.regular f.matched f'.regular
    f'.matched (f.dirichlet.trans f'.dirichlet.symm)

/-- Proposition 5.3, step 1 of the proof, trivial kernel of a physical joined mode: an unforced
physical joined Dirichlet mode vanishes under `PhysicalJoinedModeNonresonant`. -/
theorem PhysicalJoinedDirichletMode.eq_zero_of_nonresonant
    (f : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y 0 0)
    (hnr : PhysicalJoinedModeNonresonant ε α a R K Rstar v c m Ω l)
    (hR : 0 < R) (ha : a ≤ c.xc) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hP : ContinuousOn c.P (Icc a c.xc))
    (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) (hb : ContinuousOn c.b (Icc a c.xc))
    (hq : ContinuousOn c.q (Icc a c.xc)) :
    f.center = 0 ∧ EqOn f.ballAmplitude 0 (Icc (-R) R) ∧
      EqOn f.ballSlope 0 (Icc (-R) R) ∧
      EqOn f.shellAmplitude 0 (Icc a c.xc) ∧ EqOn f.shellFlux 0 (Icc a c.xc) := by
  obtain ⟨u₁, p₁, F₁, J₁, h₁, h₂, h₃⟩ := hnr
  have hc := contDiffOn_ballFourierCoefficients (ν := matchedBallFrequency m Ω ε) l hv hw hA
  exact joinedMode_eq_zero_of_nonresonant hR ha hc.1.continuousOn hc.2.continuousOn hP hP₀
    (continuousOn_shellFourierPotential hb hq) h₁ h₂ h₃ f.regular f.matched f.dirichlet

end Physical

end NLW
