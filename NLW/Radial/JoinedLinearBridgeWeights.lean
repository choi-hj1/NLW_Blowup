module

public import NLW.Radial.JoinedLinearBallIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth family of ball multipliers joining the localized weights to the weight one

Proposition 5.4 and the weight (5.11). In the two ball multipliers the exponent `N` enters only
through `t = ε ^ N`. For real `t` the multipliers form a family; the first one is smooth in `t`, the
radius and the point for smooth `ξ`, `γ` and a smooth nonnegative `ψ`, and so is the second; the
localized weights are the values at `t = ε ^ N` and the weight one is the value at `t = 0`.
Consequently the pairing density and the bulk density of a smooth ball field are continuous in all
the variables away from the center.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere
local notation "Rot" => EuclideanSpace ℝ (Fin 3 × Fin 3)
local notation "Param" => ℝ × ℝ × Space

/-- The first multiplier of the family: `t` replaces `ε ^ N`. -/
@[expose] noncomputable def joinedLinearFamilyWeight (ε rc : ℝ) (ψ ξ γ : ℝ → ℝ) (ystar : Space)
    (p : Param) : ℝ :=
  ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 * (1 + p.1 ^ 2 * ‖p.2.2 - ystar‖ ^ 2 *
    (ψ (ξ p.2.1) * Real.exp ((2 - 2 * ε ^ 3) * ξ p.2.1)))⁻¹ * Real.exp (-(∫ u in p.2.1..rc, γ u))

/-- The second multiplier of the family. -/
@[expose] noncomputable def joinedLinearFamilyRadial (ε P rc ξc : ℝ) (ystar : Space) (p : Param) :
    ℝ :=
  ε ^ 2 / (4 * P) * (1 + (p.1 * Real.exp ((1 - ε ^ 3) * ξc)) ^ 2 * ‖p.2.2 - ystar‖ ^ 2)⁻¹ *
    Real.exp (3 * (p.2.1 - rc)) * ballRadialCutoff ε (p.2.1 - rc)

/-- The multipliers of the family at a point of the sphere. -/
@[expose] noncomputable def joinedLinearFamily (ε P rc : ℝ) (ψ ξ γ : ℝ → ℝ) (ystar : Space)
    (z : ℝ × UnitSphere) : BallWeights Rot :=
  ballAngularWeights (fun r x => joinedLinearFamilyWeight ε rc ψ ξ γ ystar (z.1, r, x))
    (fun r x => joinedLinearFamilyRadial ε P rc (ξ rc) ystar (z.1, r, x)) z.2

section Values

variable {ε ℓ α rc : ℝ} {v ξ ψ : ℝ → ℝ}

theorem actualBallWeights_eq_family (N : ℕ) (ystar y : UnitSphere) :
    actualBallWeights ε ℓ α v ξ rc N ψ ystar y = joinedLinearFamily ε
      ((radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc) rc ψ ξ
        (joinedClockRate ε (radialConjugationB α) ξ fun s => radialA α (v (ξ s))) ystar
          (ε ^ N, y) := by
  have h (r : ℝ) (x : Space) : localizedBallWeight ε rc N ψ ξ
      (joinedClockRate ε (radialConjugationB α) ξ fun s => radialA α (v (ξ s))) ystar r x =
      joinedLinearFamilyWeight ε rc ψ ξ
        (joinedClockRate ε (radialConjugationB α) ξ fun s => radialA α (v (ξ s))) ystar
          (ε ^ N, r, x) := by
    rw [localizedBallWeight, radialWeight, radialWeightRho, radialWeightCutoff,
      joinedLinearFamilyWeight, ← pow_mul, mul_comm N 2]
  rw [actualBallWeights, joinedLinearFamily]
  exact congrArg (fun w => ballAngularWeights w _ y) (funext fun r => funext fun x => h r x)

theorem joinedLinearBallWeights_none_eq_family (N : ℕ) (ystar y : UnitSphere) :
    joinedLinearBallWeights ε ℓ α v ξ rc N ψ none y = joinedLinearFamily ε
      ((radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc) rc ψ ξ
        (joinedClockRate ε (radialConjugationB α) ξ fun s => radialA α (v (ξ s))) ystar
          (0, y) := by
  unfold joinedLinearBallWeights joinedLinearFamily joinedLinearFamilyWeight
    joinedLinearFamilyRadial radialWeight radialWeightRho ballRadialMultiplier ballRadialEnvelope
  simp only [zero_pow two_ne_zero, zero_mul, add_zero, inv_one, mul_one]

end Values

section Smooth

variable {ε P rc : ℝ} {ψ ξ γ : ℝ → ℝ} (ystar : Space)

theorem contDiff_joinedLinearFamilyWeight (hψ : ContDiff ℝ ∞ ψ) (hξ : ContDiff ℝ ∞ ξ)
    (hγ : ContDiff ℝ ∞ γ) (hψ₀ : ∀ x, 0 ≤ ψ x) :
    ContDiff ℝ ∞ (joinedLinearFamilyWeight ε rc ψ ξ γ ystar) := by
  have hr : ContDiff ℝ ∞ fun p : Param => p.2.1 := contDiff_fst.comp contDiff_snd
  have he : ContDiff ℝ ∞ fun r => ∫ u in rc..r, γ u := by
    have hd (r : ℝ) := (hγ.continuous.integral_hasStrictDerivAt rc r).hasDerivAt
    refine contDiff_infty_iff_deriv.mpr ⟨fun r => (hd r).differentiableAt, ?_⟩
    rw [show deriv (fun r => ∫ u in rc..r, γ u) = γ from funext fun r => (hd r).deriv]
    exact hγ
  have hq : ContDiff ℝ ∞ fun p : Param => 1 + p.1 ^ 2 * ‖p.2.2 - ystar‖ ^ 2 *
      (ψ (ξ p.2.1) * Real.exp ((2 - 2 * ε ^ 3) * ξ p.2.1)) :=
    contDiff_const.add (((contDiff_fst.pow 2).mul ((contDiff_norm_sq ℝ).comp
      ((contDiff_snd.comp contDiff_snd).sub contDiff_const))).mul ((hψ.comp (hξ.comp hr)).mul
        (Real.contDiff_exp.comp (contDiff_const.mul (hξ.comp hr)))))
  have h := (contDiff_const (c := ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2)).mul (hq.inv fun p =>
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg (sq_nonneg p.1) (sq_nonneg _))
      (mul_nonneg (hψ₀ (ξ p.2.1)) (Real.exp_pos _).le))).ne')
  convert h.mul (Real.contDiff_exp.comp (he.comp hr)) using 1
  funext p
  rw [joinedLinearFamilyWeight, ← intervalIntegral.integral_symm]
  rfl

theorem contDiff_joinedLinearFamilyRadial (ξc : ℝ) :
    ContDiff ℝ ∞ (joinedLinearFamilyRadial ε P rc ξc ystar) := by
  have hr : ContDiff ℝ ∞ fun p : Param => p.2.1 - rc :=
    (contDiff_fst.comp contDiff_snd).sub contDiff_const
  have hq : ContDiff ℝ ∞ fun p : Param => 1 + (p.1 * Real.exp ((1 - ε ^ 3) * ξc)) ^ 2 *
      ‖p.2.2 - ystar‖ ^ 2 :=
    contDiff_const.add (((contDiff_fst.mul contDiff_const).pow 2).mul ((contDiff_norm_sq ℝ).comp
      ((contDiff_snd.comp contDiff_snd).sub contDiff_const)))
  exact ((contDiff_const.mul (hq.inv fun p => by positivity)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul hr))).mul ((contDiff_ballRadialCutoff ε).comp hr)

/-- The radial derivative of a smooth function of the parameter, the radius and the point. -/
private theorem exists_radial_deriv {W : Param → ℝ} (hW : ContDiff ℝ ∞ W) :
    ∃ W' : Param → ℝ, ContDiff ℝ ∞ W' ∧ ∀ (t r : ℝ) (x : Space),
      HasDerivAt (fun s => W (t, s, x)) (W' (t, r, x)) r := by
  refine ⟨fun p => fderiv ℝ W p (0, 1, 0), (hW.fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const, fun t r x => ?_⟩
  have h := ((hW.differentiable (by simp)) (t, r, x)).hasFDerivAt
  exact h.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk ((hasDerivAt_id' r).prodMk
    (hasDerivAt_const r x)))

/-- The gradient on the sphere of a smooth function is continuous in all the variables. -/
private theorem continuous_family_gradient {W : Param → ℝ} (hW : ContDiff ℝ ∞ W) :
    Continuous fun q : ℝ × ℝ × UnitSphere =>
      outerRotationGradient 1 (fun x => W (q.1, q.2.1, x)) q.2.2 := by
  have hd (t r : ℝ) (y e : Space) : fderiv ℝ (fun x => W (t, r, x)) y e =
      fderiv ℝ W (t, r, y) (0, 0, e) := by
    have h := (((hW.differentiable (by simp)) (t, r, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const t y).prodMk ((hasFDerivAt_const r y).prodMk (hasFDerivAt_id y)))).fderiv
    exact congrArg (fun T : Space →L[ℝ] ℝ => T e) h
  have hcoord (k : Fin 3) : Continuous fun q : ℝ × ℝ × UnitSphere => (q.2.2 : Space) k :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij => continuous_const.mul
    (continuous_const.mul ?_))
  simp only [scaledAngularWord, angularDerivative, hd]
  refine ((hW.continuous_fderiv (by simp)).comp (continuous_fst.prodMk ((continuous_fst.comp
    continuous_snd).prodMk (continuous_subtypeVal.comp (continuous_snd.comp
      continuous_snd))))).clm_apply (continuous_const.prodMk (continuous_const.prodMk ?_))
  exact ((hcoord ij.1).smul continuous_const).sub ((hcoord ij.2).smul continuous_const)

/-- Section 5.2: for a smooth ball field the pairing density and the bulk density of the family are
continuous in the radius, the parameter and the point, away from the center. -/
theorem continuousOn_joinedLinearFamily_densities {ℓ α a₀ Cρ : ℝ} {v q : ℝ → ℝ} {Ω : ℝ × ℝ}
    {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ} (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : IsBallAngularCutoff ψ)
    (hγ : ContDiff ℝ ∞ γ) (hball : IsSmoothBallField rc Ω Fb Ub Vb) :
    let b := actualBallCoefficients α v ξ
    let g := fun z : ℝ × Z => ballOrbitFields Ω Fb Ub Vb z.2.1 z.2.2
    let p := fun z : ℝ × Z => joinedLinearFamily ε P rc ψ ξ γ ystar (z.1, z.2.2)
    ContinuousOn (fun q : ℝ × ℝ × Z => b.multiplierPairing (g q.2) (p q.2) q.1 0)
        (Ioc 0 rc ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × ℝ × Z => b.multiplierBulk (g q.2) (p q.2) q.1 0)
        (Ioc 0 rc ×ˢ univ) := by
  intro b g p
  let S : Set (ℝ × ℝ × Z) := Ioc 0 rc ×ˢ univ
  let W := joinedLinearFamilyWeight ε rc ψ ξ γ ystar
  let A := joinedLinearFamilyRadial ε P rc (ξ rc) ystar
  have hW : ContDiff ℝ ∞ W := contDiff_joinedLinearFamilyWeight ystar hψ.smooth H.smooth hγ hψ.nonneg
  have hA : ContDiff ℝ ∞ A := contDiff_joinedLinearFamilyRadial ystar (ξ rc)
  obtain ⟨W₁, hW₁, hWd⟩ := exists_radial_deriv hW
  obtain ⟨W₂, hW₂, hWd₂⟩ := exists_radial_deriv hW₁
  obtain ⟨A₁, hA₁, hAd⟩ := exists_radial_deriv hA
  have hopen : IsOpen {r | 0 < ξ r} := isOpen_lt continuous_const H.smooth.continuous
  have hpos : ∀ r ∈ Ioc 0 rc, 0 < ξ r := fun r hr => H.zero ▸ H.strictMono hr.1
  have hAs := H.contDiff_jacobian hv
  have hn (r : ℝ) (hr : r ∈ {r | 0 < ξ r}) : Real.sinh (ξ r) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Real.sinh_pos_iff.mpr hr).ne'
  have hs : ContDiffOn ℝ ∞ (fun r => Real.sinh (ξ r) ^ 2) {r | 0 < ξ r} :=
    ((Real.contDiff_sinh.comp H.smooth).pow 2).contDiffOn
  have hC : ContDiffOn ℝ ∞ b.C {r | 0 < ξ r} := hAs.contDiffOn.div hs hn
  have hQ : ContDiffOn ℝ ∞ b.Q {r | 0 < ξ r} :=
    ((contDiff_const.sub hAs).contDiffOn.div hs hn).add contDiffOn_const
  have hlift {k : ℝ → ℝ} (hk : ContinuousOn k {r | 0 < ξ r}) :
      ContinuousOn (fun q : ℝ × ℝ × Z => k q.1) S :=
    hk.comp continuous_fst.continuousOn fun q hq => hpos q.1 hq.1
  have hfield {E : Type} [TopologicalSpace E] {k : ℝ × Z → E}
      (hk : ContinuousOn k (Icc 0 rc ×ˢ univ)) :
      ContinuousOn (fun q : ℝ × ℝ × Z => k (q.1, q.2.2)) S :=
    hk.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun q hq => ⟨Ioc_subset_Icc_self hq.1, mem_univ _⟩
  have hparam {k : Param → ℝ} (hk : ContDiff ℝ ∞ k) :
      ContinuousOn (fun q : ℝ × ℝ × Z => k (q.2.1, q.1, (q.2.2.2 : Space))) S :=
    (hk.continuous.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk
      (continuous_subtypeVal.comp (continuous_snd.comp (continuous_snd.comp
        continuous_snd)))))).continuousOn
  have hgrad {k : Param → ℝ} (hk : ContDiff ℝ ∞ k) : ContinuousOn (fun q : ℝ × ℝ × Z =>
      outerRotationGradient 1 (fun x => k (q.2.1, q.1, x)) (q.2.2.2 : Space)) S :=
    ((continuous_family_gradient hk).comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp
        continuous_snd))))).continuousOn
  have hw₁ (z : ℝ × Z) : deriv (p z).w = fun r => W₁ (z.1, r, z.2.2) :=
    funext fun r => (hWd z.1 r z.2.2).deriv
  have hprod {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k {r | 0 < ξ r}) : ContinuousOn
      (fun q : ℝ × ℝ × Z => deriv (fun r => (p q.2).a r * k r) q.1) S := by
    have h := ((hparam hA₁).mul (hlift hk.continuousOn)).add
      ((hparam hA).mul (hlift (hk.deriv_of_isOpen hopen (m := ∞) (by simp)).continuousOn))
    refine h.congr fun q hq => ?_
    have hkd := ((hk.differentiableOn (by simp)) q.1 (hpos q.1 hq.1)).differentiableAt
      (hopen.mem_nhds (hpos q.1 hq.1))
    exact ((hAd q.2.1 q.1 q.2.2.2).mul hkd.hasDerivAt).deriv
  exact b.continuousOn_multiplier_pairing_and_bulk g p 0 S (hlift hC.continuousOn)
    (hlift hQ.continuousOn) (hfield hball.cont_F) (hfield hball.cont_U) (hfield hball.cont_V)
    (hfield hball.cont_G) (hfield hball.cont_lap) (hfield hball.cont_Ur) (hfield hball.cont_Ut)
    (hparam hW) ((hparam hW₁).congr fun q _ => congrFun (hw₁ q.2) q.1)
    ((hparam hW₂).congr fun q _ => by
      simp only [hw₁]
      exact (hWd₂ q.2.1 q.1 q.2.2.2).deriv)
    (hparam hA) ((hparam hA₁).congr fun q _ => (hAd q.2.1 q.1 q.2.2.2).deriv)
    (hprod hC) (hprod hQ) (hgrad hW) (hgrad hA)

end Smooth

end NLW
