module

public import NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames

/-! # The gradient constraint for data of finite regularity

Section 6.2, after (6.6): zero initial constraints persist, so the gradient components of the
solution are the derivatives of its potential. The initial potential is the trace of the interior
solution, which has finite regularity at fixed `ε`. Only its differentiability at the points of the
initial graph is used here.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Matrix NNReal Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space

local instance instCompactSpaceUnitSphereOuterExactConstraint : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem outerExact_initial_lift_gradient {ε : ℝ} (hε : ε ≠ 0)
    (J : ℝ) (Ω : ℝ × ℝ) (mode : FiniteGraphNormalization) (a : ℝ)
    (potential velocity : P → ℝ) (hp : ∀ z : E, ‖z.2‖ = 1 → DifferentiableAt ℝ potential (a, z))
    (g : C(X, Vec))
    (htrace : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    (hg : ∀ x : E, x.2 ≠ 0 → DifferentiableAt ℝ (fun z => finiteAcousticAmbientLift g z 0) x)
    (i : Fin 4) (z : E) (hz : ‖z.2‖ = 1) :
    (finiteGraphWeight ε i)⁻¹ * finiteAcousticAmbientLift g z i.succ.succ =
      fderiv ℝ (fun x => finiteAcousticAmbientLift g x 0) z
        (acousticPhysicalSectionGenerators J Ω z.2 i.succ).2 := by
  let y : UnitSphere := ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨c, hc0, hcn, hc⟩ := exists_finiteAcousticPhysical_orbit J Ω z.1 y i
  have hcz : c 0 = z := by simpa only [y, Prod.mk.eta] using hc0
  let Y := (acousticPhysicalSectionGenerators J Ω z.2 i.succ).2
  have hc' : HasDerivAt c Y 0 := by simpa only [hcz, Y] using hc 0
  have hn : z.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have ha (f : E → ℝ) (hf : DifferentiableAt ℝ f z) :
      HasDerivAt (f ∘ c) (fderiv ℝ f z Y) 0 := by
    rw [← hcz] at hf
    simpa only [hcz] using hf.hasFDerivAt.comp_hasDerivAt 0 hc'
  have hdf := ha (fun x => finiteAcousticAmbientLift g x 0) (hg z hn)
  have hdp :=
    ((hp (c 0) (hcn 0)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) a).prodMk hc'))
  have hd : HasDerivAt (fun r => potential (a, c r))
      (acousticPhysicalSectionGradient J Ω potential (a, z) i) 0 := by
    have he : (0, Y) = acousticPhysicalSectionGenerators J Ω z.2 i.succ := by
      have h (j : Fin 4) : ((0 : ℝ), (acousticPhysicalSectionGenerators J Ω z.2 j.succ).2) =
          acousticPhysicalSectionGenerators J Ω z.2 j.succ :=
        Fin.cases rfl (fun _ => rfl) j
      exact h i
    simpa only [hcz, Function.comp_def, he, acousticPhysicalSectionGradient] using hdp
  have he (r : ℝ) : potential (a, c r) = finiteAcousticAmbientLift g (c r) 0 := by
    let v : UnitSphere := ⟨(c r).2, mem_sphere_zero_iff_norm.mpr (hcn r)⟩
    have hv : c r = ((c r).1, (v : Space)) := Prod.mk.eta.symm
    nth_rw 2 [hv]
    rw [finiteAcousticAmbientLift_unit, htrace]
    rfl
  have hf := hdf.unique (hd.congr_of_eventuallyEq (Eventually.of_forall fun r => (he r).symm))
  have hw : finiteGraphWeight ε i ≠ 0 := by
    by_cases hi : i = 0
    · simpa only [hi, finiteGraphWeight, ite_true] using pow_ne_zero 2 hε
    · simpa only [hi, finiteGraphWeight, ite_false] using (one_ne_zero : (1 : ℝ) ≠ 0)
  have hv : z = (z.1, (y : Space)) := Prod.mk.eta.symm
  have hf' : finiteAcousticAmbientLift g z i.succ.succ =
      finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω potential (a, z) i := by
    rw [hv, finiteAcousticAmbientLift_unit, htrace]
    rfl
  rw [hf', ← mul_assoc, inv_mul_cancel₀ hw, one_mul, ← hf]

/-- Section 6.2: the glued solution has the four physical derivatives of its potential on the whole
closed interval, for a differentiable initial potential. The proof is that of
`finiteAcousticPhysical_gradient_eq_of_glued`, which asks for smooth data. -/
theorem outerExact_gradient_eq_of_glued
    {J ε : ℝ} (hJ : J ≠ 0) (hε : ε ≠ 0) (Ω : ℝ × ℝ)
    (mode : FiniteGraphNormalization) (α ℓ δ : ℝ) {a T : ℝ} (ha : a ≤ T)
    (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hpotential : ∀ z : E, ‖z.2‖ = 1 → DifferentiableAt ℝ potential (a, z))
    (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec))
    (hGc : ∀ w, Continuous (G w))
    (hV : ∀ t ∈ Icc a T, HasDerivWithinAt (G []) (V t) (Icc a T) t)
    (hG : ∀ t ∈ Icc a T, ∀ w : List Letter, w.length < 2 → ∀ j,
      HasDerivAt (fun u => (G w t).comp (finiteAcousticTangentialFlow J j u)) (G (j :: w) t) 0)
    (hinit : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    {μ : ℝ} (hμ : 0 < μ)
    (heq : ∀ t ∈ Icc a T, ∀ (θ : ℝ × ℝ) (y : UnitSphere), ∃ pole : UnitSphere,
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
      let p : FiniteAcousticPoint := (acousticCapBackground pole y B, G [] t x)
      let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
      (∀ z : Vec, μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
      Matrix.of C.1 *ᵥ V t x +
        (∑ j, Matrix.of (C.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
        Matrix.of C.2.2.1 *ᵥ G [] t x + C.2.2.2) :
    ∀ t ∈ Icc a T, ∀ (θ : ℝ × ℝ) (y : UnitSphere) (i : Fin 4),
      (finiteGraphWeight ε i)⁻¹ *
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) i.succ.succ =
        fderiv ℝ (fun z => finiteAcousticAmbientLift (G [] t) z 0) (θ, y)
          (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2 := by
  let I := Icc a T
  let U (t : ℝ) := finiteAcousticAmbientLift (G [] t)
  let H (t : ℝ) (z : E) := U t z 0
  let Y (z : E) (i : Fin 4) := (acousticPhysicalSectionGenerators J Ω z.2 i.succ).2
  let η := mode.eta ε
  let b (z : P) := mode.b ε (acousticPhysicalHeightSpeed mode ε height z)
  let p (i : Fin 4) (t : ℝ) (z : E) := (finiteGraphWeight ε i)⁻¹ * U t z i.succ.succ
  let S (t : ℝ) (z : E) := b (t, z) * (U t z 1 - η * p 0 t z)
  have hb : ContDiff ℝ ∞ b := by
    have h := contDiff_acousticPhysicalHeightSpeed mode ε hh
    cases mode <;> simp only [b, FiniteGraphNormalization.b] <;> fun_prop
  have h0 (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun u => (G [] t).comp (finiteAcousticTangentialFlow J j u)) (G [j] t) 0 :=
    hG t ht [] (by decide) j
  have h1 (w : Letter) (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun u => (G [w] t).comp (finiteAcousticTangentialFlow J j u)) (G [j, w] t) 0 :=
    hG t ht [w] (by simp) j
  have hC (k : Fin 6) : PhysicalSpatialC1 I (fun t z => U t z k) :=
    physicalSpatialC1_component_of_words hJ I (G []) (fun j => G [j])
      (hGc []) (fun j => hGc [j]) h0 k
  have hpc (i : Fin 4) : PhysicalSpatialC1 I (p i) :=
    (hC i.succ.succ).const_mul (finiteGraphWeight ε i)⁻¹
  have hqc (i : Fin 4) : PhysicalSpatialC1 I (fun t z => fderiv ℝ (H t) z (Y z i)) :=
    physicalSpatialC1_gradient_of_words hJ Ω I (G []) (fun j => G [j]) h0
      (fun j => physicalSpatialC1_component_of_words hJ I (G [j]) (fun k => G [k, j])
        (hGc [j]) (fun k => hGc [k, j]) (h1 j) 0) i
  have hSc : PhysicalSpatialC1 I S :=
    (PhysicalSpatialC1.of_ambient hb).mul ((hC 1).sub ((hpc 0).const_mul η))
  have hH (t : ℝ) (ht : t ∈ I) (z : E) (hz : z.2 ≠ 0) : ContDiffAt ℝ 2 (H t) z := by
    let L : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have h := contDiffOn_finiteAcousticAmbientLift_of_words (r := 2) hJ (fun w => G w t) (hG t ht)
    have h' := h.contDiffAt (isOpen_ambientDomain.mem_nhds hz)
    exact L.contDiff.contDiffAt.comp z h'
  have hrows (t : ℝ) (ht : t ∈ I) (z : E) (hz : ‖z.2‖ = 1) :
      HasDerivWithinAt (fun r => H r z) (S t z) I t ∧ ∀ i : Fin 4,
      HasDerivWithinAt (fun r => p i r z)
        (fderiv ℝ (S t) z (Y z i) - η * b (t, z) *
          (fderiv ℝ (p i t) z (Y z 0) - fderiv ℝ (p 0 t) z (Y z i))) I t := by
    let y : UnitSphere := ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨pole, he⟩ := heq t ht z.1 y
    simpa only [H, S, p, b, η, U, Y, y, Prod.mk.eta] using
      finiteAcousticPhysical_lifted_kinematic_time hJ hε Ω mode α ℓ δ height profile hh
        (G []) (V t) (fun j => G [j] t) I t z.1 pole y (hV t ht) (h0 t ht) hμ he
  have hstart (i : Fin 4) (z : E) (hz : ‖z.2‖ = 1) :
      p i a z = fderiv ℝ (H a) z (Y z i) :=
    outerExact_initial_lift_gradient hε J Ω mode a potential velocity hpotential
      (G [] a) hinit ((hC 0).diff a ⟨le_rfl, ha⟩) i z hz
  have hgrad := finiteAcousticPhysical_gradient_of_kinematic_time J ε Ω mode ha height hh hhp
    H S p hH hSc.value hSc.deriv hSc.diff (fun i => (hpc i).diff)
    (fun t ht z hz => (hrows t ht z hz).1)
    (fun i => (hpc i).deriv.clm_apply continuousOn_const)
    (fun i => (hqc i).deriv.clm_apply continuousOn_const)
    (fun i t ht z hz => (hrows t ht z hz).2 i) hstart
  intro t ht θ y i
  simpa only [p, H, U, Y, finiteAcousticAmbientLift_unit] using
    hgrad i t ht (θ, y) (mem_sphere_zero_iff_norm.mp y.property)

end NLW
