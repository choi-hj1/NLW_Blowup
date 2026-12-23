module

public import NLW.Acoustic.OuterExactPhase
import NLW.Acoustic.OuterExactSection
import NLW.Acoustic.OuterDampingReadback
import NLW.Acoustic.OuterDampingRealize
import all NLW.Acoustic.OuterExactPhase
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteFlowCharts

/-! # The solution of the system defined by an exact phase

Section 6.2, (6.3) and (6.6). A phase with two derivatives at the points of the graphs with
parameter in `[a, b]`, which solves the scaled equation there, defines a solution of the finite
system on the torus times the whole sphere, in either normalization, wherever the coefficients are
defined and the time matrix is positive. This is applied to the exact interior solution near the
start of the transition, and to the phase of the transition in the outgoing normalization.

The results summarized here hold under the hypotheses of `exists_outerExactSolution_of_phase`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles}
  {height reference U : Phys → ℝ} {a b μ : ℝ}

/-- The array of a phase with two derivatives has one continuous derivative. -/
theorem contDiffAt_outerExactState (hh : ContDiff ℝ ∞ height) {x : Phys}
    (hU : ContDiffAt ℝ 2 U (height x, x.2)) (hf : ContDiffAt ℝ 2 reference (height x, x.2)) :
    ContDiffAt ℝ 1 (outerExactState mode ε J Ω height U reference) x := by
  have hp := contDiffAt_outerExactPotential (mode := mode) (ε := ε) hh hU hf
  have hv := contDiffAt_outerExactVelocity (mode := mode) (ε := ε) hh hU hf
  have hq (i : Fin 4) : ContDiffAt ℝ 1 (fun s ↦ acousticPhysicalSectionGradient J Ω
      (outerExactPotential mode ε height U reference) s i) x :=
    (hp.fderiv_right (m := 1) (by norm_num)).clm_apply
      (((contDiff_acousticPhysicalSectionGenerators J Ω i.succ).of_le (by simp)).contDiffAt)
  refine contDiffAt_pi.mpr fun i ↦ ?_
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · exact hp.of_le (by norm_num)
  · exact hv.add (contDiffAt_const.mul (hq 0))
  · exact contDiffAt_const.mul (hq i)

private theorem outerExact_periodic_graph {A : Type*} {f : Phys → A} (hhp : AcousticPhysicalPeriodic height)
    (hf : AcousticPhysicalPeriodic f) : AcousticPhysicalPeriodic (fun x ↦ f (height x, x.2)) := by
  intro i x
  have h := hf i (height x, x.2)
  have he : ((height x, x.2) : Phys) + acousticPhysicalAnglePeriod i =
      (height (x + acousticPhysicalAnglePeriod i), (x + acousticPhysicalAnglePeriod i).2) := by
    rw [hhp i x]
    exact Prod.ext (add_zero _) rfl
  exact (congrArg f he).symm.trans h

theorem periodic_outerExactState (hhp : AcousticPhysicalPeriodic height)
    (hUp : AcousticPhysicalPeriodic U) (hrefp : AcousticPhysicalPeriodic reference) :
    AcousticPhysicalPeriodic (outerExactState mode ε J Ω height U reference) := by
  have hd : AcousticPhysicalPeriodic (U - reference) := fun i x ↦ by
    simp only [Pi.sub_apply, hUp i x, hrefp i x]
  have hp : AcousticPhysicalPeriodic (outerExactPotential mode ε height U reference) :=
    fun i x ↦ congrArg ((mode.potentialVariationScale ε)⁻¹ * ·)
      (outerExact_periodic_graph hhp hd i x)
  have hv : AcousticPhysicalPeriodic (outerExactVelocity mode ε height U reference) :=
    fun i x ↦ congrArg (fun T : Phys →L[ℝ] ℝ ↦
      (mode.velocityVariationScale ε)⁻¹ * (2 * T (1, (0, 0), 0)))
        (outerExact_periodic_graph hhp hd.fderiv i x)
  have hq := acousticPhysicalSectionGradient_periodic J Ω hp
  intro i x
  have e₁ (y : Phys) : outerExactState mode ε J Ω height U reference y =
      Fin.cases (outerExactPotential mode ε height U reference y)
        (Fin.cases (outerExactVelocity mode ε height U reference y + mode.eta ε *
          acousticPhysicalSectionGradient J Ω (outerExactPotential mode ε height U reference) y 0)
          (fun j ↦ finiteGraphWeight ε j * acousticPhysicalSectionGradient J Ω
            (outerExactPotential mode ε height U reference) y j)) := rfl
  rw [e₁, e₁, hp i x, hv i x, hq i x]

/-- The potential slot of the array, and the gradient slots as derivatives of the potential. -/
private theorem outerExactState_slots (x : Phys) :
    outerExactState mode ε J Ω height U reference x 0 =
        outerExactPotential mode ε height U reference x ∧
      ∀ i : Fin 4, outerExactState mode ε J Ω height U reference x i.succ.succ =
        finiteGraphWeight ε i * fderiv ℝ (outerExactPotential mode ε height U reference) x
          (acousticPhysicalSectionGenerators J Ω x.2.2 i.succ) := ⟨rfl, fun _ ↦ rfl⟩

/-- Section 6.2, (6.6): the solution on the whole sphere defined by an exact phase. The words of
positive length are the first derivatives. The coefficients are asked to be defined at the array of
the phase, with time matrix at least `μ`, in some cap about every point. -/
theorem exists_outerExactSolution_of_phase (hε : ε ≠ 0) (hJ : J ≠ 0)
    (hR : nullSphereRadius (α * L) = ε * J) (hab : a < b) (hμ : 0 < μ) (hh : ContDiff ℝ ∞ height)
    (hhp : AcousticPhysicalPeriodic height) (href : ContDiff ℝ ∞ reference)
    (hrefp : AcousticPhysicalPeriodic reference)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (hUp : AcousticPhysicalPeriodic U)
    (hU₂ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
    (heq : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      scaledAcousticGraphRhs α L δ (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
        (height (t, θ, (y : Space))) y = 0)
    (hdom : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ∃ pole : UnitSphere,
      (y : Space) ∈ acousticSphericalCap pole (1 / 4) ∧
      let q : FiniteAcousticPoint := (acousticCapBackground pole y
        (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
          outerExactState mode ε J Ω height U reference (t, θ, (y : Space)))
      q ∈ finiteAcousticPointDomain mode ε α L 0 ∧ ∀ z : Vec, μ * (∑ j, z j ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 q y).1 *ᵥ z)) :
    ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      OuterExactSolution mode ε α L δ J Ω height reference a b μ 1 G V ∧
      ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          outerExactState mode ε J Ω height U reference (t, θ, (y : Space)) := by
  let A := outerExactState mode ε J Ω height U reference
  have hf (x : Phys) : ContDiffAt ℝ 2 reference (height x, x.2) :=
    (href.of_le (by simp)).contDiffAt
  have hA₁ (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles) (y : UnitSphere) :
      ContDiffAt ℝ 1 A (t, θ, (y : Space)) :=
    contDiffAt_outerExactState hh (hU₂ t ht θ y) (hf (t, θ, (y : Space)))
  obtain ⟨S, St, Sx, hSc, hStc, hSxc, hS, hSt, hSx⟩ := exists_outerExact_section hab.le J
    (periodic_outerExactState (mode := mode) (ε := ε) (J := J) (Ω := Ω) hhp hUp hrefp) hA₁
  let G : List Letter → ℝ → C(X, Vec) := fun w ↦ match w with
    | [] => S
    | [j] => Sx j
    | _ :: _ :: _ => fun _ ↦ 0
  have hval {t : ℝ} (ht : t ∈ Icc a b) (z : Angles × Space) (hz : ‖z.2‖ = 1) : A (t, z) =
      S t (((z.1.1 : UnitAddCircle), (z.1.2 : UnitAddCircle)),
        ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩) :=
    (hS t ht z.1 ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩).symm
  have hy₁ (y : UnitSphere) : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hSx₀ {t : ℝ} (ht : t ∈ Icc a b) (j : Letter) :
      HasDerivAt (fun r ↦ (S t).comp (finiteAcousticTangentialFlow J j r)) (Sx j t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using hSx t ht j 0
  refine ⟨G, St, ⟨hStc, fun w ↦ ?_, hSt, fun t ht w hw j s ↦ ?_, fun t ht θ y ↦ ?_,
    fun t ht θ y i ↦ ?_⟩, hS⟩
  · match w with
    | [] => exact hSc
    | [j] => exact hSxc j
    | _ :: _ :: _ => exact continuous_const
  · obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hw)
    exact hSx t ht j s
  · obtain ⟨pole, hcap, hd, hm⟩ := hdom t ht θ y
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    have hz : A (t, θ, (y : Space)) = S t x := (hS t ht θ y).symm
    have hAd := (hA₁ t ht θ y).differentiableAt (by simp)
    have hVt : St t x = fderiv ℝ A (t, θ, (y : Space)) (1, (0, 0), 0) :=
      section_time_eq_fderiv hab ht (hSt t ht) hAd (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hval hs (θ, (y : Space)) (hy₁ y))
    have hYt (i : Fin 4) : finiteAcousticClockDirections Ω (fun j ↦ Sx j t x) i =
        fderiv ℝ A (t, θ, (y : Space)) (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ) :=
      finiteAcousticClockDirections_eq_fderiv hJ Ω (d := fun j ↦ Sx j t) (hSx₀ ht) hAd
        (Eventually.of_forall fun z hz ↦ hval ht z hz) i
    have hsys := (outerExact_system_iff_scaledAcousticGraphRhs (mode := mode) (Ω := Ω) (δ := δ) hh
      hrate pole (hU₂ t ht θ y) (hf (t, θ, (y : Space))) hε hR hcap hμ hd hm).mpr (heq t ht θ y)
    have hd' : ((acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height
        reference (t, θ, y)), A (t, θ, (y : Space))) : FiniteAcousticPoint) ∈
          finiteAcousticPointDomain mode ε α L 0 := hd
    have hm' : ∀ z : Vec, μ * (∑ j, z j ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 (acousticCapBackground pole y
        (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
          A (t, θ, (y : Space))) y).1 *ᵥ z) := hm
    change Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
        (_, A (t, θ, (y : Space))) y).1 *ᵥ fderiv ℝ A (t, θ, (y : Space)) (1, (0, 0), 0) +
      (∑ k : Fin 4, Matrix.of ((finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
        (_, A (t, θ, (y : Space))) y).2.1 k) *ᵥ fderiv ℝ A (t, θ, (y : Space))
          (acousticPhysicalSectionGenerators J Ω (y : Space) k.succ)) =
      Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
        (_, A (t, θ, (y : Space))) y).2.2.1 *ᵥ A (t, θ, (y : Space)) +
      (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
        (_, A (t, θ, (y : Space))) y).2.2.2 at hsys
    rw [hz] at hd' hm' hsys
    rw [← hVt] at hsys
    simp only [← hYt] at hsys
    exact ⟨pole, hcap, hd', hm', hsys⟩
  · let p := outerExactPotential mode ε height U reference
    obtain ⟨-, hg⟩ := outerExactState_slots (mode := mode) (ε := ε) (J := J) (Ω := Ω)
      (height := height) (U := U) (reference := reference) (t, θ, (y : Space))
    have hw : finiteGraphWeight ε i ≠ 0 := by
      unfold finiteGraphWeight
      split_ifs
      · exact pow_ne_zero 2 hε
      · exact one_ne_zero
    have hpd : DifferentiableAt ℝ p (t, θ, (y : Space)) :=
      (contDiffAt_outerExactPotential (mode := mode) (ε := ε) hh (hU₂ t ht θ y)
        (hf (t, θ, (y : Space)))).differentiableAt (by simp)
    have hne : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₁]; exact one_ne_zero)
    have hLd : DifferentiableAt ℝ (fun z ↦ finiteAcousticAmbientLift (S t) z 0) (θ, (y : Space)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0).hasFDerivAt.comp
        (θ, (y : Space)) (hasFDerivAt_finiteAcousticAmbientLift hJ (p := (θ, (y : Space))) hne
          (hSx₀ ht))).differentiableAt
    have he := damping_fderiv_eq_of_sphere (J := J) (Ω := Ω) (F := p)
      (F₂ := fun z ↦ finiteAcousticAmbientLift (S t) z 0) hpd hLd (Eventually.of_forall fun z hz ↦ by
        have h₁ := congrFun (hval ht z hz) 0
        refine Eq.trans h₁ ?_
        exact congrFun (finiteAcousticAmbientLift_unit (S t) z.1
          ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩).symm 0) i
    change (finiteGraphWeight ε i)⁻¹ * S t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      i.succ.succ = _
    rw [hS t ht θ y, hg i, inv_mul_cancel_left₀ hw]
    exact he

end NLW
