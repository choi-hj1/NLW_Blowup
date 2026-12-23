module

public import NLW.Radial.OuterWeightGradient
public import NLW.Radial.BallBudget

import NLW.Radial.JetBox
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical outer operator and the signed flux at the ball interface -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval NNReal Topology

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

/-- The outer radial coordinate `x = (κ - 1) / ε` along the ball clock. -/
@[expose] noncomputable def radialOuterCoordinate (ε α L : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (radialKappa α L (ξ r) - 1) / ε

/-- The decreasing radial Jacobian obtained from `dξ/dr = A_b`. -/
theorem hasDerivAt_radialOuterCoordinate {ε α L r A : ℝ} {ξ : ℝ → ℝ}
    (hξ : HasDerivAt ξ A r) :
    HasDerivAt (radialOuterCoordinate ε α L ξ)
      (-(2 * (radialKappa α L (ξ r) * A) / ε)) r := by
  unfold radialOuterCoordinate
  have h := (((hasDerivAt_radial_kappa α L (ξ r)).comp r hξ).sub_const 1).div_const ε
  change HasDerivAt (fun u => ((radialKappa α L ∘ ξ) u - 1) / ε) _ r
  convert h using 1
  ring

/-- On the physical region the extended coefficients are the three rescaled
ball coefficients, and the principal coefficient includes the radial Jacobian. -/
theorem radial_outer_physical_coefficients {ε ℓ α r : ℝ} {v ξ : ℝ → ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ r) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ r)) (hv₁ : v (ξ r) < 1 - α)
    (hphysical : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r)) :
    let L := ε ^ 2 * ℓ
    let A := fun u => radialA α (v (ξ u))
    let x := radialOuterCoordinate ε α L ξ r
    let c := radialOuterCoefficients ε ℓ α v
    let b := localizedBallCoefficients α ξ A
    let R := radialOuterRadius ε ℓ α
    (1 + ε * x = radialKappa α L (ξ r)) ∧
      c.P x = radialKappa α L (ξ r) * A r ∧ 0 < c.P x ∧
      b.C r * R ^ 2 * ε ^ 2 / c.P x = c.b x ∧
      c.q x = ε ^ 2 * b.Q r / (4 * c.P x) := by
  intro L A x c b R
  let κ := radialKappa α L (ξ r)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hκ : 0 < κ := radial_kappa_pos hα hL
  have hi : radialXi α L κ = ξ r := radialXi_radialKappa hα hL (ξ r)
  have hx : 1 + ε * x = κ := by
    change 1 + ε * ((κ - 1) / ε) = κ
    field_simp [hε.ne']
    ring
  have ⟨hp, hb, hq⟩ := radialOuterCoefficients_eq_physical (ε := ε) (ℓ := ℓ) (α := α)
    (v := v) (x := x) (by rw [hx]; exact hphysical)
  change c.P x = outerPrincipal α L v (1 + ε * x) at hp
  change c.b x = outerAngular α L (1 + ε * x) at hb
  change c.q x = outerPotential ε α L v (1 + ε * x) at hq
  rw [hx] at hp hb hq
  have ha := outerPrincipal_eq_mul_radialA (v := v) hα hL hκ
    (hi.symm ▸ hv) (hi.symm ▸ hv₁.trans (sub_lt_self 1 hα))
  have hA : 0 < A r :=
    (radial_coefficient_bounds hα hα₁ hv.le hv₁.le).1
  have hp' : c.P x = κ * A r := hp.trans (by rw [ha, hi])
  have hP : 0 < c.P x := hp' ▸ mul_pos hκ hA
  have hPn : outerPrincipal α L v κ ≠ 0 := hp ▸ hP.ne'
  have hb' := outerAngular_eq_radial_ratio hα hL hκ (hi.symm ▸ hξ) hξ₁ ha hPn
  have hq' := outerPotential_eq_radial_ratio (ε := ε) hα hL hκ (hi.symm ▸ hξ) ha hPn
  refine ⟨hx, hp', hP, ?_, ?_⟩
  · rw [hb, hb', hi, ← hp]
    change A r / Real.sinh (ξ r) ^ 2 *
      (Real.sinh (radialXi α L 1) / ε) ^ 2 * ε ^ 2 / c.P x = _
    field_simp [hε.ne']
    exact mul_comm ..
  · rw [hq, hq', hi, ← hp]
    rfl

private theorem phaseShift_inv_smul (ε : ℝ) (Ω : ℝ × ℝ) (t : ℝ) :
    outerPhaseShift (ε⁻¹ • Ω) t = outerPhaseShift Ω (t / ε) := by
  simp only [outerPhaseShift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
  congr 2 <;> ring

private theorem rotationGradient_unit_eq_smul {R : ℝ} (hR : R ≠ 0) (F : Space → ℝ)
    (y : Space) : outerRotationGradient 1 F y = R • outerRotationGradient R F y := by
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    scaledAngularWord, inv_one, one_mul]
  field_simp [hR]

/-- The exact pullback of the divergence-form outer operator. The radial jet
is differentiated as a product, and the phase parameter in the ball runs at
speed `1 / ε`. The angular jets are the actual sphere Laplacians. -/
theorem radial_outer_operator_eq_scaled_ball {ε ℓ α r : ℝ} {v ξ : ℝ → ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ r) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ r)) (hv₁ : v (ξ r) < 1 - α)
    (hphysical : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hclock : HasDerivAt ξ (radialA α (v (ξ r))) r)
    (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (θ : OuterTorus) (y : UnitSphere) :
    let c := radialOuterCoefficients ε ℓ α v
    let b := localizedBallCoefficients α ξ (fun u => radialA α (v (ξ u)))
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
    let R := radialOuterRadius ε ℓ α
    let f := outerOrbitFields R Ω F U V θ y
    let g := ballOrbitFields (ε⁻¹ • Ω) (F ∘ X)
      (fun u θ' y' => -(2 * c.P (X u) / ε) * U (X u) θ' y')
      (fun u θ' y' => V (X u) θ' y' / ε) θ y
    OuterHasDerivatives c f (X r) 0 →
    c.operator f (X r) 0 = ε ^ 2 / (4 * c.P (X r)) * b.operator g r 0 := by
  intro c b X R f g hjet
  obtain ⟨_, hp, hP, hb, hq⟩ :=
    radial_outer_physical_coefficients hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical
  have hX : HasDerivAt X (-(2 * c.P (X r) / ε)) r := by
    rw [hp]
    exact hasDerivAt_radialOuterCoordinate hclock
  have hPr := hjet.P.hasDerivAt.mul hjet.Ur.hasDerivAt
  have hrad := (((hPr.comp r hX).const_mul (-2 : ℝ)).div_const ε)
  have hRad : deriv (fun u => g.U u 0) r =
      -2 * ((deriv c.P (X r) * f.U (X r) 0 +
        c.P (X r) * deriv (fun u => f.U u 0) (X r)) * (-(2 * c.P (X r) / ε))) / ε := by
    rw [← hrad.deriv]
    congr 1
    funext u
    simp only [g, f, ballOrbitFields, outerOrbitFields, comp_apply, Pi.mul_apply, phaseShift_inv_smul, zero_div]
    ring
  have ht₀ : HasDerivAt (fun t : ℝ => t / ε) (1 / ε) 0 :=
    (hasDerivAt_id' (0 : ℝ)).div_const ε
  have ht := (hjet.Ut.hasDerivAt.comp_of_eq 0 ht₀ (zero_div ε).symm).const_mul (-(2 * c.P (X r) / ε))
  have hTime : deriv (g.U r) 0 =
      -(2 * c.P (X r) / ε) * (deriv (f.U (X r)) 0 * (1 / ε)) := by
    simpa only [g, f, ballOrbitFields, outerOrbitFields, phaseShift_inv_smul, zero_div,
      comp_apply, id_eq] using ht.deriv
  have hF : g.F r 0 = f.F (X r) 0 := by
    simp only [g, f, ballOrbitFields, outerOrbitFields, comp_apply, phaseShift_inv_smul, zero_div]
  have hU : g.U r 0 = -(2 * c.P (X r) / ε) * f.U (X r) 0 := by
    simp only [g, f, ballOrbitFields, outerOrbitFields, phaseShift_inv_smul, zero_div]
  have hR : R ≠ 0 := (div_pos (Real.sinh_pos_iff.mpr hξ₁) hε).ne'
  have hlap : g.lap r 0 = R ^ 2 * f.lap (X r) 0 := by
    simp only [g, f, ballOrbitFields, outerOrbitFields, comp_apply, phaseShift_inv_smul, zero_div]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR), one_mul]
  have hs : b.s = c.k := rfl
  have hB : b.B = c.B := rfl
  change 0 < c.P (X r) at hP
  change b.C r * R ^ 2 * ε ^ 2 / c.P (X r) = c.b (X r) at hb
  change c.q (X r) = ε ^ 2 * b.Q r / (4 * c.P (X r)) at hq
  have he : c.eps = ε := rfl
  have hPr' := hPr.deriv
  change deriv (fun u => c.P u * f.U u 0) (X r) = _ at hPr'
  rw [OuterCoefficients.operator, BallCoefficients.operator, hPr', hRad, hTime,
    hF, hU, hlap, hs, hB, ← hb, hq, he]
  field_simp [hε.ne', hP.ne']
  ring

/-- The physical interface is `x = x_c` in the outer coordinate. -/
theorem radialOuterCoordinate_interface {ε ℓ α rc : ℝ} {v ξ : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < ε ^ 2 * ℓ) (hK : 0 < radialCut ε)
    (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) :
    radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc = (radialOuterCoefficients ε ℓ α v).xc := by
  rw [radialOuterCoordinate, hξc, radialKappa_radialXi hα hL hK]
  rfl

/-- The physical outer density uses the squared chord distance on the unit sphere. -/
theorem radial_outer_rho_eq_inv_chord (ε ℓ α : ℝ) (N : ℕ) (y ystar : UnitSphere) :
    radialOuterRho ε ℓ α N ystar y =
      (1 + ε ^ (2 * N) *
        Real.exp ((2 - 2 * ε ^ 3) * radialXi α (ε ^ 2 * ℓ) (radialCut ε)) *
        (2 * (1 - ⟪(y : Space), (ystar : Space)⟫_ℝ)))⁻¹ := by
  rw [radialOuterRho, ballInterfaceRho, ball_chord_sq_eq, mul_pow, ← pow_mul, Nat.mul_comm N 2]
  rw [pow_two (Real.exp _), ← Real.exp_add]
  congr 1
  have he (t : ℝ) : (1 - ε ^ 3) * t + (1 - ε ^ 3) * t = (2 - 2 * ε ^ 3) * t := by ring
  rw [he]

/-- At the common interface, the weighted outer flux minus the ball flux is
the negative weight-derivative term. Matching is imposed on the common trace
and its first radial derivative in the common coordinates. The normal and
phase factors follow by the chain rule and the angular factor by metric scaling. -/
theorem radial_outer_flux_sub_ball_flux {ε ℓ α rc : ℝ} {v ξ ψ γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hK : 1 ≤ radialCut ε) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hξ₂ : 2 ≤ ξ rc) (hψ : ∀ t ≥ 2, ψ t = 1)
    (hv : 0 < v (ξ rc)) (hv₁ : v (ξ rc) < 1 - α)
    (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (N : ℕ) (ystar : UnitSphere) (Ω : ℝ × ℝ)
    {F U V Fb Ub Vb : ℝ → OuterTorus → Space → ℝ}
    (θ : OuterTorus) (y : UnitSphere) :
    let c := radialOuterCoefficients ε ℓ α v
    let b := localizedBallCoefficients α ξ (fun u => radialA α (v (ξ u)))
    let R := radialOuterRadius ε ℓ α
    let ρ := radialOuterRho ε ℓ α N ystar
    let w := localizedBallWeight ε rc N ψ ξ γ₀ ystar
    let a₁ := localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar
    let p := ballAngularWeights w a₁ y
    let f := outerOrbitFields R Ω F U V θ y
    let g := ballOrbitFields (ε⁻¹ • Ω) Fb Ub Vb θ y
    (∀ θ' (y' : UnitSphere), Fb rc θ' y' = F c.xc θ' y') →
    ContDiff ℝ ∞ (Fb rc θ) → ContDiff ℝ ∞ (F c.xc θ) →
    HasDerivAt (fun r => F (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ r) θ y)
      (Ub rc θ y) rc →
    OuterHasDerivatives c f c.xc 0 → BallHasDerivatives g rc 0 →
    c.radialFlux f (ρ y) c.xc 0 - b.multiplierRadialFlux g p rc 0 =
      -(deriv (fun r => w r y) rc) / 2 * (F c.xc θ y) ^ 2 := by
  intro c b R ρ w a₁ p f g htrace hFb hF hnormal hf hg
  have hL : 0 < ε ^ 2 * ℓ := by positivity
  have hKp := zero_lt_one.trans_le hK
  have hXc : radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc = c.xc :=
    radialOuterCoordinate_interface hα hL hKp hξc
  have hκ : radialKappa α (ε ^ 2 * ℓ) (ξ rc) = radialCut ε := by
    rw [hξc, radialKappa_radialXi hα hL hKp]
  obtain ⟨_, hp, hP, hb, hq⟩ :=
    radial_outer_physical_coefficients hε hℓ hα hα₁ (by linarith only [hξ₂])
      hξ₁ hv hv₁ (hκ ▸ (by linarith only [hK] : 1 / 2 ≤ radialCut ε))
  change c.P (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc) =
    radialKappa α (ε ^ 2 * ℓ) (ξ rc) * radialA α (v (ξ rc)) at hp
  change 0 < c.P (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc) at hP
  change b.C rc * R ^ 2 * ε ^ 2 / c.P (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc) =
    c.b (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc) at hb
  change c.q (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc) =
    ε ^ 2 * b.Q rc / (4 * c.P (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc)) at hq
  rw [hXc] at hp hP hb hq
  have hX : HasDerivAt (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ) (-(2 * c.P c.xc / ε)) rc := by
    rw [hp]
    exact hasDerivAt_radialOuterCoordinate hclock
  have hz (speed : ℝ × ℝ) : outerPhaseShift speed 0 = 0 := by simp [outerPhaseShift]
  have hFc : g.F rc 0 = f.F c.xc 0 := by
    simpa only [f, g, outerOrbitFields, ballOrbitFields, hz, add_zero] using htrace θ y
  have hUr := (hf.Fr.comp_of_eq rc hX hXc.symm)
  have hU : g.U rc 0 = -(2 * c.P c.xc / ε) * f.U c.xc 0 := by
    have hn : HasDerivAt ((fun x => f.F x 0) ∘ radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ)
        (g.U rc 0) rc := by
      simpa only [f, g, ballOrbitFields, outerOrbitFields, comp_def, hz, add_zero] using hnormal
    exact (hn.unique hUr).trans (mul_comm ..)
  have hV : g.V rc 0 = f.V c.xc 0 / ε := by
    have ht₀ : HasDerivAt (fun t : ℝ => t / ε) (1 / ε) 0 :=
      (hasDerivAt_id' (0 : ℝ)).div_const ε
    have ht := hf.Ft.comp_of_eq 0 ht₀ (zero_div ε).symm
    have htime : g.F rc = (f.F c.xc) ∘ (fun t : ℝ => t / ε) := by
      funext t
      simp only [g, f, ballOrbitFields, outerOrbitFields, comp_apply, phaseShift_inv_smul]
      exact htrace _ y
    have hgt := hg.Ft
    rw [htime] at hgt
    simpa only [div_eq_mul_inv, one_mul] using hgt.unique ht
  have hR : 0 < R := div_pos (Real.sinh_pos_iff.mpr hξ₁) hε
  have hG : ‖g.G rc 0‖ = R * ‖f.G c.xc 0‖ := by
    have hgrad : outerRotationGradient 1 (Fb rc θ) y =
        outerRotationGradient 1 (F c.xc θ) y := by
      apply PiLp.ext
      intro ij
      simp only [outerRotationGradient, PiLp.toLp_apply, scaledAngularWord, inv_one, one_mul]
      rw [← sphereAngularDerivative_restrict hFb, ← sphereAngularDerivative_restrict hF,
        show (fun z : UnitSphere => Fb rc θ z) = (fun z : UnitSphere => F c.xc θ z) from
          funext (htrace θ)]
    simp only [g, f, ballOrbitFields, outerOrbitFields, hz, add_zero]
    rw [hgrad, rotationGradient_unit_eq_smul hR.ne', norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hρ : ρ y = radialWeightRho
      (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ) rc := by
    change ballInterfaceRho ε N (radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (y : Space) (ystar : Space) = _
    rw [← hξc]
    exact ballInterfaceRho_eq_radialWeightRho ε rc N (y : Space) (ystar : Space) (hψ _ hξ₂)
  have hw : p.w rc = c.lam * ε ^ 2 / 2 * ρ y := by
    change w rc y = ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 * ρ y
    simp only [w, localizedBallWeight, radialWeight, intervalIntegral.integral_same,
      neg_zero, Real.exp_zero, mul_one, hρ]
  have hlog : 0 < Real.log ε⁻¹ ^ 2 :=
    sq_pos_of_pos (Real.log_pos ((one_lt_inv₀ hε).2 hε₁))
  have ha : p.a rc = ε ^ 2 / (4 * c.P c.xc) * ρ y := by
    change localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar rc y = _
    simp only [localizedBallRadialWeight, ballRadialMultiplier, ballRadialEnvelope,
      sub_self, mul_zero, Real.exp_zero, mul_one, hξc, ρ, radialOuterRho]
    rw [ballRadialCutoff_eq_one hlog (neg_nonpos.mpr hlog.le), mul_one]
  have hwpos : 0 < p.w rc := by
    rw [hw]
    exact mul_pos (by change 0 < ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2; positivity)
      (radialOuterRho_pos ε ℓ α N ystar y)
  have hη : c.eta c.xc = -c.lam :=
    (radialOuterCoefficients_at_interface (ℓ := ℓ) (α := α) (v := v) hε.ne' hK).2.2.2
  have hdt : deriv p.w rc = p.w rc * (deriv p.w rc / p.w rc) := by field_simp [hwpos.ne']
  have hs : b.s = c.k := rfl
  have hB : b.B = c.B := rfl
  have hval : f.F c.xc 0 = F c.xc θ y := by
    simp only [f, outerOrbitFields, hz, add_zero]
  rw [OuterCoefficients.radialFlux, BallCoefficients.multiplierRadialFlux,
    BallCoefficients.radialRadialFlux, b.temporalRadialFlux_eq_interface g p.w rc 0 hwpos.ne',
    hs, hB, hFc, ← hval]
  exact radial_interface_boundary_cancel hε.ne' hP.ne' hb hq ha hη hw hdt hU hV hG


private theorem localized_ball_interface_weight_deriv_nonneg
    {ε rc A : ℝ} {N : ℕ} {ψ ξ γ₀ : ℝ → ℝ} {y ystar : Space}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hξ₂ : 2 ≤ ξ rc)
    (hclock : HasDerivAt ξ A rc) (hψdiff : DifferentiableAt ℝ ψ (ξ rc))
    (hψone : ∀ t ≥ 2, ψ t = 1) (hγ₀cont : Continuous γ₀)
    (hγ₀end : γ₀ rc = (2 - ε ^ 3) * A + ε ^ 5) (hA : 0 ≤ A) :
    0 ≤ deriv (fun r => localizedBallWeight ε rc N ψ ξ γ₀ ystar r y) rc := by
  let p := ε ^ (2 * N) * ‖y - ystar‖ ^ 2
  let z := radialWeightCutoff p ε ψ ξ
  let d := ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hz : 0 ≤ z rc := by
    simp only [z, radialWeightCutoff, hψone _ hξ₂, one_mul]
    exact mul_nonneg hp (Real.exp_pos _).le
  have hw := radial_weight_pos (rc := rc) (γ₀ := γ₀) hd hz
  have hγ := radial_weight_gamma_tail_eq (rc := rc) hd hp hξ₂ hclock
    hψdiff hψone hγ₀cont hγ₀end
  change deriv (radialWeight d rc z γ₀) rc / radialWeight d rc z γ₀ rc = _ at hγ
  have hρ : 0 ≤ radialWeightRho z rc :=
    inv_nonneg.mpr (add_nonneg zero_le_one hz)
  have hpow := pow_le_pow_left₀ hε.le hεmax 3
  have hfac : 0 ≤ 2 - 2 * ε ^ 3 := by norm_num at hpow; linarith only [hpow]
  have hcoef : 0 ≤ 2 - ε ^ 3 - (2 - 2 * ε ^ 3) * (1 - radialWeightRho z rc) := by
    nlinarith only [mul_nonneg hfac hρ, pow_nonneg hε.le 3]
  change 0 ≤ deriv (radialWeight d rc z γ₀) rc
  have hnonneg : 0 ≤ deriv (radialWeight d rc z γ₀) rc / radialWeight d rc z γ₀ rc := by
    rw [hγ]
    exact add_nonneg (pow_nonneg hε.le 5) (mul_nonneg hA hcoef)
  simpa only [zero_mul] using (le_div_iff₀ hw).mp hnonneg

/-- The weighted estimate for the actual extended outer operator, joined to
the localized ball pairing in the same torus and physical surface measure.
The two surviving signed fluxes are displayed explicitly. -/
theorem eventually_integral_radial_joined_pairing_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let a := -3 * radialCut ε / ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * v t ^ 2) / (1 - v t ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ N : ℕ, 4 ≤ N → ∀ (ystar : UnitSphere) (Ω : ℝ × ℝ)
            (F U V Fb Ub Vb : ℝ → OuterTorus → Space → ℝ)
            (rc : ℝ) (ξ ψ γ₀ : ℝ → ℝ),
            let c := radialOuterCoefficients ε ℓ α v
            let R := radialOuterRadius ε ℓ α
            let ρ := radialOuterRho ε ℓ α N ystar
            let f := fun z : OuterTorus × UnitSphere => outerOrbitFields R Ω F U V z.1 z.2
            let flux := fun x z => c.radialFlux (f z) (ρ z.2) x 0
            let energy := fun x z =>
              7 / 30 * (f z).U x 0 ^ 2 + (c.lam / c.K / 5) * (f z).V x 0 ^ 2 +
                (c.lam / 8) * ‖(f z).G x 0‖ ^ 2
            let μ := joinedAngularArea R • outerTransverseMeasure
            let A := fun r => radialA α (v (ξ r))
            let b := localizedBallCoefficients α ξ A
            let w := localizedBallWeight ε rc N ψ ξ γ₀ ystar
            let a₁ := localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar
            let g := fun z : Transverse => ballOrbitFields (ε⁻¹ • Ω) Fb Ub Vb z.1 z.2
            let p := fun z : Transverse => ballAngularWeights w a₁ z.2
            0 < rc →
            ξ rc = radialXi α L (radialCut ε) →
            HasDerivAt ξ (A rc) rc →
            Differentiable ℝ ψ → (∀ t ≥ 2, ψ t = 1) →
            Continuous γ₀ → γ₀ rc = (2 - ε ^ 3) * A rc + ε ^ 5 →
            (∀ θ (y : UnitSphere), Fb rc θ y = F c.xc θ y) →
            (∀ θ (y : UnitSphere),
              HasDerivAt (fun r => F (radialOuterCoordinate ε α L ξ r) θ y) (Ub rc θ y) rc) →
            (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (F x θ)) →
            (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (U x θ)) →
            (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (V x θ)) →
            (∀ (θ : OuterTorus) (y : UnitSphere), F a θ y = 0) →
            (∀ x ∈ Icc a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
              OuterHasDerivatives c (outerOrbitFields R Ω F U V θ y) x 0) →
            (∀ z, IntervalIntegrable (fun x => deriv (flux · z) x) volume a c.xc) →
            ContinuousOn (uncurry fun x z => deriv (c.timeFlux (f z) (ρ z.2) x) 0)
              (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z =>
              c.angularFluxDiv (f z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0)
              (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z =>
              c.bulk (f z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0)
              (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z => (f z).F x 0) (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z => (f z).U x 0) (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z => (f z).V x 0) (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z => (f z).G x 0) (Icc a c.xc ×ˢ univ) →
            (∀ r ∈ Ioc 0 rc, ContDiff ℝ ∞ (w r)) →
            (∀ r ∈ Ioc 0 rc, ContDiff ℝ ∞ (a₁ r)) →
            (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Fb r θ)) →
            (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Ub r θ)) →
            (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Vb r θ)) →
            (∀ r ∈ Ioc 0 rc, ∀ (θ : OuterTorus) (y : UnitSphere),
              BallHasDerivatives (g (θ, y)) r 0) →
            (∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => w x y) r) →
            (∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (deriv (fun x => w x y)) r) →
            (∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => a₁ x y) r) →
            (∀ r ∈ Ioc 0 rc, DifferentiableAt ℝ b.C r) →
            (∀ r ∈ Ioc 0 rc, DifferentiableAt ℝ b.Q r) →
            let ballPair := fun r z => b.multiplierPairing (g z) (p z) r 0
            let ballFlux := fun r z => b.multiplierRadialFlux (g z) (p z) r 0
            let ballBulk := fun r z => b.multiplierBulk (g z) (p z) r 0
            let radialDiv := fun r z => deriv (fun x => b.radialRadialFlux (g z) (p z).a x 0) r +
              deriv (fun x => b.temporalRadialFlux (g z) (p z).w x 0) r
            let timeFlux := fun r z τ =>
              b.radialTimeFlux (g z) (p z).a r τ + b.temporalTimeFlux (g z) (p z).w r τ
            let timeDiv := fun r z => deriv (b.radialTimeFlux (g z) (p z).a r) 0 +
              deriv (b.temporalTimeFlux (g z) (p z).w r) 0
            (∀ r ∈ Ioc 0 rc, Continuous (fun z => timeFlux r z 0)) →
            (∀ r ∈ Ioc 0 rc, Continuous (timeDiv r)) →
            (∀ r ∈ Ioc 0 rc, Integrable (fun z => b.radialAngularFluxDiv (g z) (p z) r 0)
              outerTransverseMeasure) →
            (∀ r ∈ Ioc 0 rc, Integrable (fun z => b.temporalAngularFluxDiv (g z) (p z) r 0)
              outerTransverseMeasure) →
            (∀ r ∈ Ioc 0 rc, Integrable (ballFlux r) outerTransverseMeasure) →
            (∀ l ∈ Ioo 0 rc, Integrable (Function.uncurry radialDiv)
              ((volume.restrict (Ioc l rc)).prod outerTransverseMeasure)) →
            Integrable (Function.uncurry ballPair) ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure) →
            Integrable (Function.uncurry ballBulk) ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure) →
            ContinuousOn (fun q : ℝ × Transverse => (g q.2).F q.1 0) (Icc 0 rc ×ˢ univ) →
            ContinuousOn (fun q : ℝ × Transverse => (g q.2).U q.1 0) (Icc 0 rc ×ˢ univ) →
            ContinuousOn (fun q : ℝ × Transverse => (g q.2).V q.1 0) (Icc 0 rc ×ˢ univ) →
            ContinuousOn (fun q : ℝ × Transverse => (p q.2).w q.1) (Icc 0 rc ×ˢ univ) →
            ContinuousOn (fun q : ℝ × Transverse => deriv (p q.2).w q.1) (Icc 0 rc ×ˢ univ) →
            (∀ z, (g z).F 0 0 = 0) → (∀ z, (g z).V 0 0 = 0) →
            (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, (p z).a r = 0) →
            let rightResidual := fun z : Transverse =>
              -(deriv (fun r => w r z.2) rc) / 2 * F c.xc z.1 z.2 ^ 2
            let leftResidual := fun z : Transverse => -(ρ z.2 * (c.P a / 2 * U a z.1 z.2 ^ 2))
            let innerEnergy := ∫ r in 0..rc, ∫ z, ballBulk r z ∂μ
            let outerEnergy := c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 * energy x z) ∂μ)
            let pairBall := ∫ r in 0..rc, ∫ z, ballPair r z ∂μ
            let pairOuter := ∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (f z) x 0 *
              c.operator (f z) x 0) ∂μ
            ((∫ z, flux c.xc z ∂μ) - (∫ z, flux a z ∂μ) - (∫ z, ballFlux rc z ∂μ) =
              (∫ z, rightResidual z ∂μ) + (∫ z, leftResidual z ∂μ)) ∧
            (pairOuter - pairBall ≤ -innerEnergy - outerEnergy +
              (∫ z, rightResidual z ∂μ) + (∫ z, leftResidual z ∂μ)) ∧
            pairOuter - pairBall ≤ -innerEnergy - outerEnergy := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [eventually_integral_radial_outer_pairing_le hℓ, eventually_radialOuterCoefficients hℓ,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    he.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (tendsto_sq_mul_radialCut_zero ℓ).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / Real.exp 4 by positivity))]
    with ε houter hcoeff hεmem hεsmall hLsmall
  intro L a α hα hαhalf hround hlog v hv hODE href N hN ystar Ω F U V Fb Ub Vb rc ξ ψ γ₀
    c R ρ f flux energy μ A b w a₁ g p hrc hξc hclock hψdiff hψone hγ₀cont hγ₀end htrace hnormal
    hF hU hV hzero hjet hrad htd had hbulk hFc hUc hVc hGc
    hw ha hFb hUb hVb hbjet hw₁ hw₂ ha₁ hC hQ
    ballPair ballFlux ballBulk radialDiv timeFlux timeDiv hbtf hbtd hradAng htempAng
    hbflux hdiv hpair hbbulk hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hacut
    rightResidual leftResidual innerEnergy outerEnergy pairBall pairOuter

  have hε : 0 < ε := hεmem
  have hεmax : ε ≤ 1 / 2 := (mem_Iio.mp hεsmall).le
  have hε₁ : ε < 1 := (mem_Iio.mp hεsmall).trans (by norm_num)
  have hα₁ : α < 1 := hαhalf.trans (by norm_num)
  obtain ⟨_, _, _, hK, _, hab, _, hPa, _, _, _, _, _, _⟩ :=
    hcoeff α hα hαhalf hround hlog v hv hODE href
  have hL : 0 < ε ^ 2 * ℓ := by positivity
  have hradius (κ : ℝ) (hκ : 0 < κ) (hκK : κ ≤ radialCut ε) :
      2 ≤ radialXi α (ε ^ 2 * ℓ) κ := by
    have hscale : α * (ε ^ 2 * ℓ) * κ ≤ 1 / Real.exp 4 := by
      rw [mul_assoc]
      have hs := (mul_le_mul_of_nonneg_left hκK hL.le).trans (mem_Iio.mp hLsmall).le
      exact (mul_le_of_le_one_left (mul_nonneg hL.le hκ.le) hα₁.le).trans hs
    have heq := mul_radial_kappa_eq_exp (ξ := radialXi α (ε ^ 2 * ℓ) κ) hα.ne' hL.ne'
    rw [radialKappa_radialXi hα hL hκ] at heq
    have hh : Real.exp (-2 * radialXi α (ε ^ 2 * ℓ) κ) ≤ Real.exp (-4) := by
      rw [← heq, Real.exp_neg, ← one_div]
      exact hscale
    have hh' := Real.exp_le_exp.mp hh
    linarith only [hh']
  have hξ₂ : 2 ≤ ξ rc := hξc ▸ hradius _ (zero_lt_one.trans_le hK) le_rfl
  have hξpos : 0 < ξ rc := by linarith only [hξ₂]
  have hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1 := by
    have := hradius 1 zero_lt_one hK
    linarith
  have hxc : c.xc ∈ Icc a c.xc := ⟨hab, le_rfl⟩
  have hright (z : Transverse) : flux c.xc z - ballFlux rc z = rightResidual z :=
    radial_outer_flux_sub_ball_flux (v := v) hε hε₁ hℓ hα hα₁ hK hξ₁ hξc hξ₂ hψone
      (hODE _ hξpos).2.1 (hODE _ hξpos).2.2.1 hclock N ystar Ω z.1 z.2
      htrace (hFb rc ⟨hrc, le_rfl⟩ z.1) (hF c.xc hxc z.1) (hnormal z.1 z.2)
      (hjet c.xc hxc z.1 z.2) (hbjet rc ⟨hrc, le_rfl⟩ z.1 z.2)
  have hleft (z : Transverse) : -flux a z = leftResidual z :=
    neg_outer_radialFlux_of_dirichlet c R Ω (hF a ⟨le_rfl, hab⟩) hzero z.1 z.2
      (ρ z.2) (hjet a ⟨le_rfl, hab⟩ z.1 z.2)
  have hOuter := houter α hα hαhalf hround hlog v hv hODE href N hN ystar Ω F U V
    hF hU hV hzero hjet hrad htd had hbulk hFc hUc hVc hGc
  have hBall := intervalIntegral_ball_multiplier_eq_flux_add_bulk b (ε⁻¹ • Ω)
    hrc hw ha hFb hUb hVb hbjet hw₁ hw₂ ha₁ hC hQ hbtf hbtd hradAng htempAng
    hbflux hdiv hpair hbbulk hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hacut
  have hBallArea : pairBall = (∫ z, ballFlux rc z ∂μ) + innerEnergy := by
    simp only [pairBall, innerEnergy, μ, integral_smul_nnreal_measure, NNReal.smul_def,
      smul_eq_mul, intervalIntegral.integral_const_mul]
    change (joinedAngularArea R : ℝ) *
      (∫ r in 0..rc, ∫ z, ballPair r z ∂outerTransverseMeasure) = _
    rw [show (∫ r in 0..rc, ∫ z, ballPair r z ∂outerTransverseMeasure) =
      (∫ z, ballFlux rc z ∂outerTransverseMeasure) +
        (∫ r in 0..rc, ∫ z, ballBulk r z ∂outerTransverseMeasure) from hBall, mul_add]
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp
    (isCompact_sphere (0 : Space) 1)
  have hintegrable (x : ℝ) (hx : x ∈ Icc a c.xc) : Integrable (flux x) μ := by
    have hs {E : Type} [TopologicalSpace E] {j : ℝ → Transverse → E} (hj : ContinuousOn (uncurry j) (Icc a c.xc ×ˢ univ)) :
        Continuous (j x) := continuousOn_univ.mp
      (hj.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hx, hz⟩))
    have hF₀ := hs hFc
    have hU₀ := hs hUc
    have hV₀ := hs hVc
    have hG₀ := (hs hGc).norm
    have hρ₀ : Continuous (fun z : Transverse => ρ z.2) :=
      (contDiff_radialOuterRho ε ℓ α N ystar).continuous.comp
        (continuous_subtypeVal.comp continuous_snd)
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold flux OuterCoefficients.radialFlux outerInterfacePrincipal outerInterfaceMultiplier
    exact (hρ₀.mul ((((hU₀.pow 2).const_mul _).sub ((hG₀.pow 2).const_mul _)).sub
      ((hF₀.pow 2).const_mul _))).add
      (((hρ₀.mul continuous_const).mul (((hV₀.pow 2).const_mul _).add
        ((hU₀.const_mul _).mul hV₀))).add
        (((hρ₀.mul continuous_const).mul continuous_const).mul (((hU₀.const_mul _).mul hF₀).sub
          ((hF₀.pow 2).const_mul _))))
  have hballInt : Integrable (ballFlux rc) μ :=
    (hbflux rc ⟨hrc, le_rfl⟩).smul_measure_nnreal
  have hrightInt : (∫ z, flux c.xc z ∂μ) - (∫ z, ballFlux rc z ∂μ) =
      ∫ z, rightResidual z ∂μ := by
    rw [← integral_sub (hintegrable c.xc hxc) hballInt]
    exact integral_congr_ae (ae_of_all μ hright)
  have hleftInt : -(∫ z, flux a z ∂μ) = ∫ z, leftResidual z ∂μ := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all μ hleft)
  have hsigned : (∫ z, flux c.xc z ∂μ) - (∫ z, flux a z ∂μ) -
      (∫ z, ballFlux rc z ∂μ) =
      (∫ z, rightResidual z ∂μ) + (∫ z, leftResidual z ∂μ) := by
    linarith only [hrightInt, hleftInt]
  have hRightNonpos : (∫ z, rightResidual z ∂μ) ≤ 0 := by
    apply integral_nonpos
    intro z
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (localized_ball_interface_weight_deriv_nonneg
          (y := z.2) hε hεmax hξ₂ hclock (hψdiff _) hψone hγ₀cont hγ₀end
          (radial_coefficient_bounds hα hα₁ (hODE _ hξpos).2.1.le
            (hODE _ hξpos).2.2.1.le).1.le)) zero_le_two)
      (sq_nonneg _)
  have hLeftNonpos : (∫ z, leftResidual z ∂μ) ≤ 0 := by
    apply integral_nonpos
    intro z
    exact neg_nonpos.mpr (mul_nonneg (radialOuterRho_pos ε ℓ α N ystar z.2).le
      (mul_nonneg (div_nonneg (hPa ▸ sq_nonneg ε) zero_le_two) (sq_nonneg _)))
  have hBound : pairOuter - pairBall ≤ -innerEnergy - outerEnergy +
      (∫ z, rightResidual z ∂μ) + (∫ z, leftResidual z ∂μ) := by
    change pairOuter ≤ (∫ z, flux c.xc z ∂μ) -
      (∫ z, ρ z.2 * (c.P a / 2 * U a z.1 z.2 ^ 2) ∂μ) - outerEnergy at hOuter
    have hneg : (∫ z, leftResidual z ∂μ) =
        -(∫ z, ρ z.2 * (c.P a / 2 * U a z.1 z.2 ^ 2) ∂μ) := by
      simp only [leftResidual, integral_neg]
    linarith only [hOuter, hBallArea, hrightInt, hneg]
  exact ⟨hsigned, hBound, by linarith only [hBound, hRightNonpos, hLeftNonpos]⟩

end NLW
