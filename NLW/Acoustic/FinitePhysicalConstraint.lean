module

public import NLW.Acoustic.FinitePhysicalTensorSolution
public import NLW.Acoustic.FiniteConstraint
import all NLW.Acoustic.FiniteNonlinearPatch
public import NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedRotationKernel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Kinematic constraints of the periodic physical evolution -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Matrix NNReal Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ

private theorem split_physical_array (v : Vec) :
    Fin.cases (v 0) (Fin.cases (v 1) (fun i : Fin 4 => v i.succ.succ)) = v := by
  funext i
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) i

private theorem physical_potential_mass_mulVec (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Vec) :
    finiteGraphPotentialMass A N *ᵥ v =
      Fin.cases (v 0) (Fin.cases (A * v 1) (N *ᵥ fun i : Fin 4 => v i.succ.succ)) := by
  nth_rw 1 [← split_physical_array v]
  have h (s : ℝ) (w : Fin 5 → ℝ) :
      finiteGraphPotentialMass A N *ᵥ Fin.cases s w =
        Fin.cases s (finiteGraphMass A N *ᵥ w) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [finiteGraphPotentialMass, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_succ (n := 5), Fin.cases_zero, Fin.cases_succ, zero_mul, one_mul,
        Finset.sum_const_zero, add_zero, zero_add]
  rw [h, finite_graph_mass_mulVec]

private theorem physical_potential_flux_mulVec (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) (v : Vec) :
    finiteGraphPotentialPrincipal ε η A b T N k *ᵥ v =
      Fin.cases 0 (finiteGraphPrincipal ε η A b T N k *ᵥ
        Fin.cases (v 1) (fun i : Fin 4 => v i.succ.succ)) := by
  nth_rw 1 [← split_physical_array v]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [finiteGraphPotentialPrincipal, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_succ (n := 5), Fin.cases_zero, Fin.cases_succ, zero_mul,
      Finset.sum_const_zero, zero_add]

private theorem finite_graph_kinematic_rows_of_array
    (ε η A b c z f : ℝ) (T e β : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (U V : Vec) (W : Fin 4 → Vec) {μ : ℝ} (hμ : 0 < μ)
    (hmass : ∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (finiteGraphPotentialMass A N *ᵥ w))
    (hsys : finiteGraphPotentialMass A N *ᵥ V +
      (∑ k, finiteGraphPotentialPrincipal ε η A b T N k *ᵥ W k) =
      finiteGraphLowerMatrix ε η A b c z e β N *ᵥ U +
        Fin.cases 0 (Fin.cases f fun _ => 0)) :
    let u := finiteGraphOrdinaryVelocity ε η (U 1) (fun i => U i.succ.succ)
    V 0 = b * u ∧ ∀ i : Fin 4,
      V i.succ.succ + η * b * W 0 i.succ.succ -
        b * (finiteGraphWeight ε i * W i 1) = (finiteGraphWeight ε i * β i) * u := by
  let u := finiteGraphOrdinaryVelocity ε η (U 1) (fun i => U i.succ.succ)
  let qt : Fin 4 → ℝ := fun i => V i.succ.succ
  let qy (k : Fin 4) (i : Fin 4) := W k i.succ.succ
  let vy : Fin 4 → ℝ := fun k => W k 1
  have hlow := finite_graph_lower_matrix_mulVec ε η A b c z e β N
    (U 0) (U 1) (fun i => U i.succ.succ)
  rw [split_physical_array] at hlow
  simp_rw [physical_potential_mass_mulVec, physical_potential_flux_mulVec,
    finite_graph_principal_mulVec, hlow] at hsys
  constructor
  · simpa only [Pi.add_apply, Finset.sum_apply, Fin.cases_zero, Finset.sum_const_zero, add_zero,
      finiteGraphLowerAction] using congrFun hsys (0 : Fin 6)
  · have hflux (i : Fin 4) :
        (∑ k, (-b * (N * finiteGraphJ ε) i k * vy k +
          if k = 0 then η * b * (N *ᵥ qy k) i else 0)) =
        (η * b) * (N *ᵥ qy 0) i - b * (N *ᵥ (finiteGraphJ ε *ᵥ vy)) i := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
        Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
      ring
    have hg : N *ᵥ (qt + (η * b) • qy 0 - b • (finiteGraphJ ε *ᵥ vy)) =
        N *ᵥ (u • (finiteGraphJ ε *ᵥ β)) := by
      funext i
      have hi := congrFun hsys i.succ.succ
      simp only [Pi.add_apply, Finset.sum_apply, Fin.cases_succ, add_zero,
        finiteGraphLowerAction] at hi
      change (N *ᵥ qt) i + _ = (N *ᵥ (u • (finiteGraphJ ε *ᵥ β))) i at hi
      rw [hflux] at hi
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_sub_assoc]
      exact hi
    intro i
    have hi := congrFun (finite_graph_gradient_mulVec_injective_of_mass_lower hμ hmass hg) i
    simpa only [qt, qy, vy, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      finite_graph_j_mulVec, mul_comm u] using hi

/-- The true completed point coefficients give the potential equation and
the four kinematic rows. Coercivity cancels the full rotation block, including
its redundant normal component. -/
theorem finiteAcousticPhysicalPoint_kinematic_rows
    (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ) (p : FiniteAcousticPoint)
    (y : UnitSphere) (V : Vec) (W : Fin 4 → Vec) {μ : ℝ} (hμ : 0 < μ)
    (hmass : let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p y
      ∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w))
    (hsys : let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p y
      Matrix.of C.1 *ᵥ V + (∑ j, Matrix.of (C.2.1 j) *ᵥ W j) =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2) :
    let b := mode.b ε p.speed
    let η := mode.eta ε
    let u := finiteGraphOrdinaryVelocity ε η (p.2 1) (fun i => p.2 i.succ.succ)
    V 0 = b * u ∧ ∀ i : Fin 4,
      V i.succ.succ + η * b * W 0 i.succ.succ -
        b * (finiteGraphWeight ε i * W i 1) =
        (finiteGraphWeight ε i * p.weightGrad i) * u := by
  let P := finiteAcousticPointJet mode ε γ p
  let S := acousticOuterCompletedPrincipal mode ε p.speed α ℓ p.height P p.shear
    (Matrix.of p.frame) y
  let b := mode.b ε p.speed
  let η := mode.eta ε
  let Q := acousticOuterSignedSecantLower mode ε p.speed α ℓ p.height δ γ P
    p.prevFirst p.prevSecond p.shear p.weightGrad p.weightTime (ε⁻¹ • Matrix.of p.frame) p.connection
  let N := finiteGraphModifiedMatrix ε η S.1 b S.2.1 S.2.2
  let F := acousticOuterSignedComparisonSource mode ε p.speed
    (acousticOuterResidual α ℓ p.height δ p.prevFirst p.prevSecond)
  have ofMat (A : Matrix (Fin 6) (Fin 6) ℝ) : Matrix.of (A : Fin 6 → Fin 6 → ℝ) = A := by
    ext i j
    exact Matrix.of_apply _ _ _
  have hforcing : acousticOuterSignedComparisonForcing mode ε p.speed
      (acousticOuterResidual α ℓ p.height δ p.prevFirst p.prevSecond) =
      Fin.cases 0 (Fin.cases F fun _ => 0) := rfl
  exact finite_graph_kinematic_rows_of_array ε η S.1 b Q.1 Q.2.2 F S.2.1 Q.2.1
    p.weightGrad N p.2 V W hμ (by
      simpa only [finiteAcousticPhysicalPointCoefficients, acousticOuterCompletedMass,
        finiteGraphOverlapMass, S, N, η, b, P, ofMat] using hmass) (by
      simpa only [finiteAcousticPhysicalPointCoefficients, acousticOuterCompletedMass,
        acousticOuterCompletedFlux, finiteGraphOverlapMass, finiteGraphOverlapFlux,
        acousticOuterCompletedSecantLower, acousticOuterCompletedLowerMatrix,
        hforcing, S, N, η, b, P, Q, F, ofMat] using hsys)


/-- Cancel the rescaling in the four kinematic rows. The remaining error
is exactly the difference of the ordered clock and component derivatives. -/
theorem finiteAcousticPhysicalPoint_unweighted_kinematic_rows
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (p : FiniteAcousticPoint) (y : UnitSphere) (V : Vec) (W : Fin 4 → Vec)
    {μ : ℝ} (hμ : 0 < μ)
    (hmass : let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p y
      ∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w))
    (hsys : let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p y
      Matrix.of C.1 *ᵥ V + (∑ j, Matrix.of (C.2.1 j) *ᵥ W j) =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2) :
    let b := mode.b ε p.speed
    let η := mode.eta ε
    let u := finiteGraphOrdinaryVelocity ε η (p.2 1) (fun i => p.2 i.succ.succ)
    let Yp := fun (j i : Fin 4) => (finiteGraphWeight ε i)⁻¹ * W j i.succ.succ
    V 0 = b * u ∧ ∀ i : Fin 4,
      (finiteGraphWeight ε i)⁻¹ * V i.succ.succ =
        b * (W i 1 - η * Yp i 0) + p.weightGrad i * u -
          η * b * (Yp 0 i - Yp i 0) := by
  dsimp only
  obtain ⟨hh, hq⟩ := finiteAcousticPhysicalPoint_kinematic_rows mode ε α ℓ δ γ p y V W
    hμ hmass hsys
  refine ⟨hh, fun i => ?_⟩
  let w := finiteGraphWeight ε i
  have hw : w ≠ 0 := by
    by_cases hi : i = 0
    · simpa only [w, hi, finiteGraphWeight, ite_true] using pow_ne_zero 2 hε
    · simpa only [w, hi, finiteGraphWeight, ite_false] using (one_ne_zero : (1 : ℝ) ≠ 0)
  let b := mode.b ε p.speed
  let η := mode.eta ε
  let u := finiteGraphOrdinaryVelocity ε η (p.2 1) (fun j => p.2 j.succ.succ)
  have hh' : w⁻¹ * (w * W i 1) = W i 1 := by rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  have hβ : w⁻¹ * (w * p.weightGrad i * u) = p.weightGrad i * u := by
    rw [← mul_assoc w⁻¹, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  have hq' : V i.succ.succ + η * b * W 0 i.succ.succ - b * (w * W i 1) =
      w * p.weightGrad i * u := hq i
  have he := congrArg (fun r : ℝ => w⁻¹ * r) hq'
  change w⁻¹ * (_ - _) = _ at he
  rw [mul_sub, mul_add, mul_left_comm w⁻¹ b, hh', hβ] at he
  change w⁻¹ * V i.succ.succ = b * (W i 1 - η * _) + p.weightGrad i * u -
    η * b * (w⁻¹ * W 0 i.succ.succ - _)
  linarith only [he]

local notation "X" => OuterTorus × UnitSphere
local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space
local notation "Letter" => ShiftedAcousticTangentialLetter

private theorem physical_word_apply_eq_fderiv {J : ℝ} (hJ : J ≠ 0) (θ : ℝ × ℝ)
    (y : UnitSphere) (g : C(X, Vec)) (d : Letter → C(X, Vec))
    (hd : ∀ j, HasDerivAt (fun u => g.comp (finiteAcousticTangentialFlow J j u)) (d j) 0)
    (j : Letter) :
    d j (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      fderiv ℝ (finiteAcousticAmbientLift g) (θ, y) (flowVelocity J (θ, y) j) := by
  have hy : (y : Space) ≠ 0 := by
    have hn := mem_sphere_zero_iff_norm.mp y.property
    intro he
    rw [he, norm_zero] at hn
    exact zero_ne_one hn
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hx : ambientProjection (θ, y) = x := by
    rw [ambientProjection, finiteAcousticDirection_eq]
    rfl
  have hl := hasFDerivAt_finiteAcousticAmbientLift hJ (p := (θ, y)) hy hd
  have h := hl.differentiableAt.hasFDerivAt
  have hcurve := hasDerivAt_ambientFlow J (θ, y) j
  have hz : traceAmbientFlow J j 0 (θ, y) = (θ, (y : Space)) :=
    traceAmbientFlow_zero J j _
  rw [← hz] at h
  have hc := h.comp_hasDerivAt 0 hcurve
  have he (s : ℝ) : finiteAcousticAmbientLift g (traceAmbientFlow J j s (θ, y)) =
      g (finiteAcousticTangentialFlow J j s x) := by
    change g (ambientProjection (traceAmbientFlow J j s (θ, y))) = _
    rw [ambientProjection_flow J j s hy, hx]
  rw [hz, show (finiteAcousticAmbientLift g ∘ fun s =>
    traceAmbientFlow J j s (θ, y)) = (fun s => g (finiteAcousticTangentialFlow J j s x))
      from funext he] at hc
  let ev : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
  have hw := ev.hasFDerivAt.comp_hasDerivAt 0 (hd j)
  exact hw.unique (by simpa only [ev, Function.comp_def, ContinuousMap.evalCLM_apply,
    ContinuousMap.comp_apply] using hc)

private theorem sum_acousticPhysicalSectionGradient_rotation (J : ℝ) (Ω : ℝ × ℝ)
    (b : P → ℝ) (x : P) :
    ∑ i : Fin 3, shiftedRotationKernel x.2.2 i *
      acousticPhysicalSectionGradient J Ω b x i.succ = 0 := by
  let L := fderiv ℝ b x
  have hd : ∀ i : Fin 3, acousticPhysicalSectionGradient J Ω b x i.succ =
      L (0, (0, 0), J⁻¹ • shiftedRotationDirection x.2.2 i) := by
    intro i
    rfl
  simp_rw [hd, ← smul_eq_mul, ← map_smul, ← map_sum]
  have hz : (∑ i : Fin 3, shiftedRotationKernel x.2.2 i •
      ((0, (0, 0), J⁻¹ • shiftedRotationDirection x.2.2 i) : P)) = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]
      change (∑ i : Fin 3, shiftedRotationKernel x.2.2 i • (0 : ℝ)) = 0
      simp
    · simp only [Prod.snd_sum, Prod.fst_sum, Prod.snd_zero, Prod.fst_zero]
      change (∑ i : Fin 3, shiftedRotationKernel x.2.2 i • (0 : ℝ × ℝ)) = 0
      simp
    · simp only [Prod.snd_sum, Prod.snd_zero]
      change (∑ i : Fin 3, shiftedRotationKernel x.2.2 i •
        (J⁻¹ • shiftedRotationDirection x.2.2 i)) = 0
      simp_rw [smul_comm _ J⁻¹, ← Finset.smul_sum, shifted_rotation_direction_sum, smul_zero]
  rw [hz, map_zero]

private theorem sum_physicalWord_rotation {J : ℝ} (hJ : J ≠ 0) (θ : ℝ × ℝ)
    (y : UnitSphere) (g : C(X, Vec)) (d : Letter → C(X, Vec))
    (hd : ∀ j, HasDerivAt (fun u => g.comp (finiteAcousticTangentialFlow J j u)) (d j) 0)
    (k : Fin 6) :
    ∑ i : Fin 3, shiftedRotationKernel (y : Space) i *
      d (.inr i) (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) k = 0 := by
  let L : E →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp
    (fderiv ℝ (finiteAcousticAmbientLift g) (θ, y))
  have h (i : Fin 3) : d (.inr i) (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) k =
      L (0, J⁻¹ • shiftedRotationDirection (y : Space) i) := by
    rw [physical_word_apply_eq_fderiv hJ θ y g d hd]
    rfl
  simp_rw [h, ← smul_eq_mul, ← map_smul, ← map_sum]
  have hz : (∑ i : Fin 3, shiftedRotationKernel (y : Space) i •
      ((0, J⁻¹ • shiftedRotationDirection (y : Space) i) : E)) = 0 := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      change (∑ i : Fin 3, shiftedRotationKernel (y : Space) i • (0 : ℝ × ℝ)) = 0
      simp
    · simp only [Prod.snd_sum, Prod.snd_zero]
      change (∑ i : Fin 3, shiftedRotationKernel (y : Space) i •
        (J⁻¹ • shiftedRotationDirection (y : Space) i)) = 0
      simp_rw [smul_comm _ J⁻¹, ← Finset.smul_sum, shifted_rotation_direction_sum, smul_zero]
  rw [hz, map_zero]

/-- The redundant normal component of the finite array, before any
gradient identities have been assumed. -/
noncomputable def finiteAcousticRotationNormal (y : UnitSphere) (U : Vec) : ℝ :=
  ∑ i : Fin 3, shiftedRotationKernel (y : Space) i * U i.succ.succ.succ

/-- At any solution point, the completed system transports the redundant
normal component only along the clock. The source and rotation derivatives
of the velocity cancel by cyclic redundancy. -/
theorem finiteAcousticRotationNormal_clock_rows {J : ℝ} (hJ : J ≠ 0) (Ω : ℝ × ℝ)
    (mode : FiniteGraphNormalization) (ε α ℓ δ : ℝ) (height profile : P → ℝ)
    (pole y : UnitSphere) (t : ℝ) (θ : ℝ × ℝ)
    (g : C(X, Vec)) (d : Letter → C(X, Vec)) (v : Vec)
    (hd : ∀ j, HasDerivAt (fun u => g.comp (finiteAcousticTangentialFlow J j u)) (d j) 0)
    {μ : ℝ} (hμ : 0 < μ)
    (heq :
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
      let p : FiniteAcousticPoint := (acousticCapBackground pole y B, g x)
      let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
      (∀ z : Vec, μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
      Matrix.of C.1 *ᵥ v +
        (∑ j, Matrix.of (C.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun i => d i x) j) =
        Matrix.of C.2.2.1 *ᵥ g x + C.2.2.2) :
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let b := mode.b ε (acousticPhysicalHeightSpeed mode ε height (t, θ, y))
    finiteAcousticRotationNormal y v + mode.eta ε * b *
      finiteAcousticRotationNormal y (finiteAcousticClockDirections Ω (fun i => d i x) 0) = 0 := by
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
  let p : FiniteAcousticPoint := (acousticCapBackground pole y B, g x)
  let W := finiteAcousticClockDirections Ω (fun i => d i x)
  let b := mode.b ε (acousticPhysicalHeightSpeed mode ε height (t, θ, y))
  let η := mode.eta ε
  let u := finiteGraphOrdinaryVelocity ε η (g x 1) (fun i => g x i.succ.succ)
  let n := shiftedRotationKernel (y : Space)
  have hrows := (finiteAcousticPhysicalPoint_kinematic_rows mode ε α ℓ δ 0 p y v W hμ
    heq.1 heq.2).2
  have hβ : ∑ i : Fin 3, n i * p.weightGrad i.succ = 0 :=
    sum_acousticPhysicalSectionGradient_rotation J Ω
      (fun z => mode.b ε (acousticPhysicalHeightSpeed mode ε height z)) (t, θ, y)
  have hW : ∑ i : Fin 3, n i * W i.succ 1 = 0 := by
    simpa only [W, finiteAcousticClockDirections_succ] using
      sum_physicalWord_rotation hJ θ y g d hd (1 : Fin 6)
  change (∑ i : Fin 3, n i * v i.succ.succ.succ) +
    η * b * (∑ i : Fin 3, n i * W 0 i.succ.succ.succ) = 0
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun (i : Fin 3) _ =>
    congrArg (fun r : ℝ => n i * r) (hrows i.succ)
  simp only [finiteGraphWeight, Fin.succ_ne_zero, ite_false, one_mul] at hsum
  change (∑ i : Fin 3, n i * (v i.succ.succ.succ + η * b * W 0 i.succ.succ.succ -
    b * W i.succ 1)) = ∑ i : Fin 3, n i * (p.weightGrad i.succ * u) at hsum
  have hright (i : Fin 3) : n i * (p.weightGrad i.succ * u) =
      n i * p.weightGrad i.succ * u := by ring
  have hleft (i : Fin 3) : n i * (v i.succ.succ.succ + η * b * W 0 i.succ.succ.succ -
      b * W i.succ 1) = n i * v i.succ.succ.succ + η * b * (n i * W 0 i.succ.succ.succ) -
      b * (n i * W i.succ 1) := by ring
  simpa only [hleft, hright, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hβ, hW, mul_zero, zero_mul, sub_zero] using hsum

private theorem hasDerivWithinAt_along_clock
    {a T s : ℝ} (hs : s ∈ Icc a T) (F D : ℝ → ℝ → ℝ)
    (hD : ContinuousOn (Function.uncurry D) (Icc a T ×ˢ (univ : Set ℝ)))
    (hx : ∀ t ∈ Icc a T, ∀ u, HasDerivAt (F t) (D t u) u)
    (γ : ℝ → ℝ) (hγc : ContinuousOn γ (Icc a T)) {v w : ℝ}
    (hγ : HasDerivWithinAt γ v (Icc a T) s)
    (ht : HasDerivWithinAt (fun t => F t (γ s)) w (Icc a T) s) :
    HasDerivWithinAt (fun t => F t (γ t)) (w + v * D s (γ s)) (Icc a T) s := by
  let cl := projIcc a T (hs.1.trans hs.2)
  have hcl (t : ℝ) (ht : t ∈ Icc a T) : (cl t : ℝ) = t := by
    exact congrArg Subtype.val (projIcc_of_mem (hs.1.trans hs.2) ht)
  let A (t r : ℝ) := D (cl t) (γ s + r * (γ (cl t) - γ s))
  have hc : Continuous (fun t : ℝ => (cl t : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hγcl : Continuous (fun t : ℝ => γ (cl t)) :=
    hγc.comp_continuous hc (fun t => (cl t).2)
  have hA : Continuous (Function.uncurry A) := hD.comp_continuous
    ((hc.comp continuous_fst).prodMk
      (continuous_const.add (continuous_snd.mul ((hγcl.comp continuous_fst).sub
        continuous_const)))) (fun _ => ⟨(cl _).2, mem_univ _⟩)
  let M (t : ℝ) := ∫ r in (0 : ℝ)..1, A t r
  have hM : Continuous M :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA 0 1
  have hMs : M s = D s (γ s) := by
    simp only [M, A, hcl s hs, sub_self, mul_zero, add_zero, intervalIntegral.integral_const,
      sub_zero, one_smul]
  have hdecomp (t : ℝ) (ht' : t ∈ Icc a T) :
      (γ t - γ s) * M t = F t (γ t) - F t (γ s) := by
    let L (r : ℝ) := γ s + r * (γ t - γ s)
    have hline (r : ℝ) : HasDerivAt L (γ t - γ s) r := by
      simpa only [one_mul] using (((hasDerivAt_id' r).mul_const (γ t - γ s)).const_add (γ s))
    have hd (r : ℝ) : HasDerivAt (fun q => F t (L q)) ((γ t - γ s) * A t r) r := by
      simpa only [Function.comp_def, A, hcl t ht', L, mul_comm] using
        (hx t ht' (L r)).comp r (hline r)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((continuous_const.mul (hA.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hi
    have h1 : L 1 = γ t := by simp [L]
    have h0 : L 0 = γ s := by simp [L]
    rw [h1, h0] at hi
    exact hi
  have hrem : HasDerivWithinAt (fun t => (γ t - γ s) * M t)
      (v * D s (γ s)) (Icc a T) s := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at hγ ⊢
    have hm : Tendsto M (𝓝[Icc a T \ {s}] s) (𝓝 (M s)) :=
      hM.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hMs] at hm
    apply (hγ.mul hm).congr'
    filter_upwards with t
    simp only [slope, smul_eq_mul, vsub_eq_sub, sub_self, zero_mul, sub_zero]
    ring
  refine (ht.add hrem).congr ?_ ?_
  · intro t ht'
    change F t (γ t) = F t (γ s) + (γ t - γ s) * M t
    rw [hdecomp t ht']
    ring
  · simp

/-- Uniqueness for homogeneous transport on a fixed clock line, with the
time derivatives understood on the closed lifespan. -/
theorem eq_zero_of_finiteAcoustic_clock_transport {a T η : ℝ}
    (b : ℝ × ℝ → ℝ) (hb : ∀ t ∈ Icc a T, ∀ u, DifferentiableAt ℝ b (t, u))
    {B L : ℝ≥0} (hB : ∀ t ∈ Icc a T, ∀ u, ‖b (t, u)‖ ≤ B)
    (hL : ∀ t ∈ Icc a T, ∀ u, ‖fderiv ℝ b (t, u) (0, 1)‖ ≤ L)
    (F D : ℝ → ℝ → ℝ)
    (hD : ContinuousOn (Function.uncurry D) (Icc a T ×ˢ (univ : Set ℝ)))
    (hx : ∀ t ∈ Icc a T, ∀ u, HasDerivAt (F t) (D t u) u)
    (ht : ∀ t ∈ Icc a T, ∀ u,
      HasDerivWithinAt (fun s => F s u) (-(η * b (t, u)) * D t u) (Icc a T) t)
    (hzero : ∀ u, F a u = 0) :
    ∀ t ∈ Icc a T, ∀ u, F t u = 0 := by
  intro t htt u
  have hsub : Icc a t ⊆ Icc a T := fun s hs => ⟨hs.1, hs.2.trans htt.2⟩
  obtain ⟨γ, hγt, hγ⟩ := exists_finite_constraint_characteristic (η := η) htt.1 (1 : ℝ) u b
    (fun s hs => hb s (hsub hs)) (fun s hs => hB s (hsub hs))
    (fun s hs => hL s (hsub hs))
  let Γ (s : ℝ) := u + γ s
  have hΓ (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivWithinAt Γ (η * b (s, Γ s)) (Icc a t) s := by
    simpa only [Γ, smul_eq_mul, mul_one] using (hγ s hs).const_add u
  have hpath (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivWithinAt (fun r => F r (Γ r)) 0 (Icc a t) s := by
    have h := hasDerivWithinAt_along_clock hs F D
      (hD.mono (prod_mono hsub Subset.rfl)) (fun r hr => hx r (hsub hr)) Γ
      (fun r hr => (hΓ r hr).continuousWithinAt) (hΓ s hs)
      ((ht s (hsub hs) (Γ s)).mono hsub)
    simpa only [neg_mul, neg_add_cancel] using h
  have hc := eq_of_has_deriv_right_eq
    (fun s hs => (hpath s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun s _ => (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
    (fun s hs => (hpath s hs).continuousWithinAt)
    continuousOn_const (hzero (Γ a)) t ⟨htt.1, le_rfl⟩
  simpa only [Γ, hγt, add_zero] using hc

private theorem finiteAcousticClock_word_fderiv {J : ℝ} (hJ : J ≠ 0) (Ω θ : ℝ × ℝ)
    (y : UnitSphere) (g : C(X, Vec)) (d : Letter → C(X, Vec))
    (hd : ∀ j, HasDerivAt (fun u => g.comp (finiteAcousticTangentialFlow J j u)) (d j) 0) :
    finiteAcousticClockDirections Ω
      (fun i => d i (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) 0 =
      fderiv ℝ (finiteAcousticAmbientLift g) (θ, y) (Ω, 0) := by
  rw [finiteAcousticClockDirections_zero, physical_word_apply_eq_fderiv hJ θ y g d hd,
    physical_word_apply_eq_fderiv hJ θ y g d hd, ← map_smul, ← map_smul, ← map_add]
  congr 1
  rcases Ω with ⟨ω₁, ω₂⟩
  simp [flowVelocity, tracePhaseVelocity]

/-- The four directions used by the physical equations are the actual two-
frequency clock and the three divided rotations of the lifted array. -/
theorem finiteAcousticPhysical_words_apply_eq_fderiv {J : ℝ} (hJ : J ≠ 0)
    (Ω θ : ℝ × ℝ) (y : UnitSphere) (g : C(X, Vec)) (d : Letter → C(X, Vec))
    (hd : ∀ j, HasDerivAt (fun u => g.comp (finiteAcousticTangentialFlow J j u)) (d j) 0) :
    ∀ i : Fin 4,
      finiteAcousticClockDirections Ω
        (fun j => d j (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) i =
        fderiv ℝ (finiteAcousticAmbientLift g) (θ, y)
          (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2 := by
  refine Fin.cases (finiteAcousticClock_word_fderiv hJ Ω θ y g d hd) (fun i => ?_)
  rw [finiteAcousticClockDirections_succ, physical_word_apply_eq_fderiv hJ θ y g d hd]
  rfl

/-- At a point of a glued chart, the actual lifted array has the potential
row and the unweighted kinematic evolution. The source derivative is the
ordinary derivative of the product of the height speed factor and
the reconstructed ordinary velocity. -/
theorem finiteAcousticPhysical_lifted_kinematic_time
    {J ε : ℝ} (hJ : J ≠ 0) (hε : ε ≠ 0) (Ω : ℝ × ℝ)
    (mode : FiniteGraphNormalization) (α ℓ δ : ℝ)
    (height profile : P → ℝ) (hh : ContDiff ℝ ∞ height)
    (g : ℝ → C(X, Vec)) (V : C(X, Vec)) (d : Letter → C(X, Vec))
    (I : Set ℝ) (t : ℝ) (θ : ℝ × ℝ) (pole y : UnitSphere)
    (ht : HasDerivWithinAt g V I t)
    (hd : ∀ j, HasDerivAt (fun u => (g t).comp (finiteAcousticTangentialFlow J j u)) (d j) 0)
    {μ : ℝ} (hμ : 0 < μ)
    (heq :
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
      let p : FiniteAcousticPoint := (acousticCapBackground pole y B, g t x)
      let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
      (∀ z : Vec, μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
      Matrix.of C.1 *ᵥ V x +
        (∑ j, Matrix.of (C.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun i => d i x) j) =
        Matrix.of C.2.2.1 *ᵥ g t x + C.2.2.2) :
    let U := fun r => finiteAcousticAmbientLift (g r)
    let p := fun i : Fin 4 => fun r z => (finiteGraphWeight ε i)⁻¹ * U r z i.succ.succ
    let b := fun (z : P) => mode.b ε (acousticPhysicalHeightSpeed mode ε height z)
    let η := mode.eta ε
    let u := fun z => U t z 1 - η * p 0 t z
    let z : E := (θ, y)
    let Y := fun i : Fin 4 => (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2
    HasDerivWithinAt (fun r => U r z 0) (b (t, z) * u z) I t ∧ ∀ i : Fin 4,
      HasDerivWithinAt (fun r => p i r z)
        (fderiv ℝ (fun w => b (t, w) * u w) z (Y i) -
          η * b (t, z) * (fderiv ℝ (p i t) z (Y 0) - fderiv ℝ (p 0 t) z (Y i))) I t := by
  intro U p b η u z Y
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
  let pt : FiniteAcousticPoint := (acousticCapBackground pole y B, g t x)
  let W := finiteAcousticClockDirections Ω (fun i => d i x)
  have hrows := finiteAcousticPhysicalPoint_unweighted_kinematic_rows mode hε α ℓ δ 0 pt y
    (V x) W hμ heq.1 heq.2
  have hv (k : Fin 6) : HasDerivWithinAt (fun r => U r z k) (V x k) I t := by
    let L : C(X, Vec) →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp (ContinuousMap.evalCLM ℝ x)
    simpa only [U, z, x, L, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousMap.evalCLM_apply, finiteAcousticAmbientLift_unit]
      using L.hasFDerivAt.comp_hasDerivWithinAt t ht
  have hvel : u z = finiteGraphOrdinaryVelocity ε η (pt.2 1) (fun i => pt.2 i.succ.succ) := by
    simp only [u, p, U, z, x, pt, finiteAcousticAmbientLift_unit, finiteGraphOrdinaryVelocity]
    ring
  have hb1 : b (t, z) = mode.b ε pt.speed := rfl
  have hy : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]; exact one_ne_zero)
  have hU : DifferentiableAt ℝ (U t) z :=
    (hasFDerivAt_finiteAcousticAmbientLift hJ (p := (θ, y)) hy hd).differentiableAt
  have hu (k : Fin 6) : HasFDerivAt (fun w => U t w k)
      ((ContinuousLinearMap.proj k).comp (fderiv ℝ (U t) z)) z :=
    by simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj k : Vec →L[ℝ] ℝ).hasFDerivAt.comp z hU.hasFDerivAt
  have hW (i : Fin 4) : W i = fderiv ℝ (U t) z (Y i) :=
    finiteAcousticPhysical_words_apply_eq_fderiv hJ Ω θ y (g t) d hd i
  have hβ (i : Fin 4) : fderiv ℝ (fun w => b (t, w)) z (Y i) = pt.weightGrad i := by
    have hbc := contDiff_acousticPhysicalHeightSpeed mode ε hh
    have hb : ContDiff ℝ ∞ b := by
      cases mode <;> simp only [b, FiniteGraphNormalization.b] <;> fun_prop
    have h := ((hb.differentiable (by simp) (t, z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (e₀ := t) (f₀ := z))).fderiv
    have hd' : fderiv ℝ (fun w => b (t, w)) z =
        (fderiv ℝ b (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) := h
    have he : (0, Y i) = acousticPhysicalSectionGenerators J Ω (y : Space) i.succ :=
      Fin.cases rfl (fun _ => rfl) i
    rw [hd', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, he]
    rfl
  refine ⟨?_, fun i => ?_⟩
  · simpa only [hb1, hvel] using (hv 0).congr_deriv hrows.1
  · have hpder (k : Fin 4) : HasFDerivAt (p k t)
        ((finiteGraphWeight ε k)⁻¹ • ((ContinuousLinearMap.proj k.succ.succ).comp
          (fderiv ℝ (U t) z))) z :=
      (hu k.succ.succ).const_mul (finiteGraphWeight ε k)⁻¹
    have hpd (j k : Fin 4) :
        fderiv ℝ (p k t) z (Y j) = (finiteGraphWeight ε k)⁻¹ * W j k.succ.succ := by
      rw [(hpder k).fderiv, hW]
      rfl
    have hvd (j : Fin 4) : fderiv ℝ u z (Y j) =
        W j 1 - η * ((finiteGraphWeight ε 0)⁻¹ * W j (0 : Fin 4).succ.succ) := by
      have h := (hu 1).sub ((hpder 0).const_mul η)
      change HasFDerivAt u _ z at h
      rw [h.fderiv, hW]
      rfl
    have hbd : DifferentiableAt ℝ (fun w => b (t, w)) z := by
      have hbc := contDiff_acousticPhysicalHeightSpeed mode ε hh
      have hb : ContDiff ℝ ∞ b := by
        cases mode <;> simp only [b, FiniteGraphNormalization.b] <;> fun_prop
      exact (hb.differentiable (by simp) (t, z)).comp z
        (hasFDerivAt_prodMk_right (e₀ := t) (f₀ := z)).differentiableAt
    have hud : DifferentiableAt ℝ u z :=
      ((hu 1).sub ((hpder 0).const_mul η)).differentiableAt
    have hdprod := (hbd.hasFDerivAt.mul hud.hasFDerivAt).fderiv
    change fderiv ℝ (fun w => b (t, w) * u w) z = _ at hdprod
    apply ((hv i.succ.succ).const_mul (finiteGraphWeight ε i)⁻¹).congr_deriv
    rw [hdprod]
    change _ = b (t, z) * fderiv ℝ u z (Y i) + u z * fderiv ℝ (fun w => b (t, w)) z (Y i) -
      η * b (t, z) * (fderiv ℝ (p i t) z (Y 0) - fderiv ℝ (p 0 t) z (Y i))
    rw [hβ, hvd, hpd, hpd, hb1, hvel]
    rw [hrows.2 i]
    ring

private theorem norm_bound_of_acousticPhysicalPeriodic
    {f : P → ℝ} (hc : Continuous f) (hf : AcousticPhysicalPeriodic f)
    (a T : ℝ) (y : UnitSphere) :
    ∃ B : ℝ≥0, ∀ t ∈ Icc a T, ∀ θ : ℝ × ℝ, ‖f (t, θ, y)‖ ≤ B := by
  let K : Set P := Icc a T ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ {(y : Space)})
  have hK : IsCompact K := isCompact_Icc.prod
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton)
  obtain ⟨B, hB⟩ := (hK.image hc.norm).bddAbove
  refine ⟨⟨max B 0, le_max_right _ _⟩, fun t ht θ => ?_⟩
  let q : P := (t, (Int.fract θ.1, Int.fract θ.2), y)
  have hq : q ∈ K := ⟨ht, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩
  have he₁ := (hf 0).sub_zsmul_eq (x := (t, θ, (y : Space))) ⌊θ.1⌋
  have he₂ := (hf 1).sub_zsmul_eq
    (x := (t, θ, (y : Space)) - ⌊θ.1⌋ • acousticPhysicalAnglePeriod 0) ⌊θ.2⌋
  have he : q = (t, θ, (y : Space)) - ⌊θ.1⌋ • acousticPhysicalAnglePeriod 0 -
      ⌊θ.2⌋ • acousticPhysicalAnglePeriod 1 := by
    rcases θ with ⟨θ₁, θ₂⟩
    have hp : acousticPhysicalAnglePeriod 1 = (0, (0, 1), 0) := rfl
    rw [hp]
    simp only [q, Int.fract, acousticPhysicalAnglePeriod, Fin.cases_zero,
      Prod.sub_def, Prod.smul_mk, zsmul_eq_mul, mul_one, mul_zero, sub_zero, zsmul_zero]
  have hEq : f q = f (t, θ, y) := by rw [he, he₂, he₁]
  rw [← hEq]
  exact (hB ⟨q, hq, rfl⟩).trans (le_max_left _ _)

/-- Scalar initial arrays have exactly zero component in the redundant
rotation direction. -/
theorem finiteAcousticRotationNormal_initialArray
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ) (a : ℝ)
    (potential velocity : P → ℝ) (θ : ℝ × ℝ) (y : UnitSphere) :
    finiteAcousticRotationNormal y
      (acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) = 0 := by
  simpa only [finiteAcousticRotationNormal, acousticPhysicalInitialArray, Fin.cases_succ,
    finiteGraphWeight, Fin.succ_ne_zero, ite_false, one_mul] using
    sum_acousticPhysicalSectionGradient_rotation J Ω potential (a, θ, y)

/-- The redundant rotation component of the actual glued physical
evolution vanishes for the full closed lifespan. -/
theorem finiteAcousticRotationNormal_eq_zero_of_physical
    {J : ℝ} (hJ : J ≠ 0) (Ω : ℝ × ℝ)
    (mode : FiniteGraphNormalization) (ε α ℓ δ : ℝ) {a T : ℝ}
    (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (g V : ℝ → C(X, Vec)) (d : Letter → ℝ → C(X, Vec))
    (hdc : ∀ j, Continuous (d j))
    (hV : ∀ t ∈ Icc a T, HasDerivWithinAt g (V t) (Icc a T) t)
    (hd : ∀ t ∈ Icc a T, ∀ j,
      HasDerivAt (fun u => (g t).comp (finiteAcousticTangentialFlow J j u)) (d j t) 0)
    (hinit : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    {μ : ℝ} (hμ : 0 < μ)
    (heq : ∀ t ∈ Icc a T, ∀ (θ : ℝ × ℝ) (y : UnitSphere), ∃ pole : UnitSphere,
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
      let p : FiniteAcousticPoint := (acousticCapBackground pole y B, g t x)
      let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
      (∀ z : Vec, μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
      Matrix.of C.1 *ᵥ V t x +
        (∑ j, Matrix.of (C.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun i => d i t x) j) =
        Matrix.of C.2.2.1 *ᵥ g t x + C.2.2.2) :
    ∀ t ∈ Icc a T, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      finiteAcousticRotationNormal y (g t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) = 0 := by
  intro t ht θ y
  let dir : P := (0, Ω, 0)
  let b (p : P) := mode.b ε (acousticPhysicalHeightSpeed mode ε height p)
  have hb : ContDiff ℝ ∞ b := by
    have h := contDiff_acousticPhysicalHeightSpeed mode ε hh
    cases mode <;> simp only [b, FiniteGraphNormalization.b] <;> fun_prop
  have hbp : AcousticPhysicalPeriodic b := fun i p =>
    congrArg (mode.b ε) (acousticPhysicalHeightSpeed_periodic mode ε hhp i p)
  obtain ⟨B, hB⟩ := norm_bound_of_acousticPhysicalPeriodic hb.continuous hbp a T y
  obtain ⟨L, hL⟩ := norm_bound_of_acousticPhysicalPeriodic
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const :
      Continuous (fun p => fderiv ℝ b p dir))
    (fun i p => congrArg (fun D : P →L[ℝ] ℝ => D dir) (hbp.fderiv i p)) a T y
  let A (u : ℝ) : ℝ × ℝ := θ + u • Ω
  let x (u : ℝ) : X := ((((A u).1 : UnitAddCircle), ((A u).2 : UnitAddCircle)), y)
  let b' (p : ℝ × ℝ) := b (p.1, A p.2, y)
  let normal : Vec →L[ℝ] ℝ := ∑ i : Fin 3, shiftedRotationKernel (y : Space) i •
    ContinuousLinearMap.proj i.succ.succ.succ
  have hn (w : Vec) : normal w = finiteAcousticRotationNormal y w := by
    unfold normal finiteAcousticRotationNormal
    rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) w, map_sum]
    simp [smul_eq_mul]
  let D (r u : ℝ) := normal (finiteAcousticClockDirections Ω (fun j => d j r (x u)) 0)
  have hDb : Continuous (Function.uncurry D) := by
    have hx : Continuous x := by
      have hA : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
      exact (((AddCircle.continuous_mk' 1).comp hA.fst).prodMk
        ((AddCircle.continuous_mk' 1).comp hA.snd)).prodMk continuous_const
    have hc (i : Letter) : Continuous (fun p : ℝ × ℝ => d i p.1 (x p.2)) :=
      continuous_eval.comp ((hdc i).comp continuous_fst |>.prodMk
        (hx.comp continuous_snd))
    simpa only [Function.uncurry_def, Function.comp_def, Pi.add_apply, Pi.smul_apply, D,
      finiteAcousticClockDirections_zero] using
      normal.continuous.comp (((hc (.inl 0)).const_smul Ω.1).add
        ((hc (.inl 1)).const_smul Ω.2))
  have hl (u : ℝ) : HasDerivAt (fun v => (A v, (y : Space))) (Ω, 0) u := by
    simpa only [A, one_smul] using
      (((hasDerivAt_id' u).smul_const Ω).const_add θ).prodMk (hasDerivAt_const u (y : Space))
  have bline (p : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => (q.1, A q.2, (y : Space)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Ω).prod 0)) p := by
    exact hasFDerivAt_fst.prodMk
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Ω).hasFDerivAt.const_add θ).prodMk
        (hasFDerivAt_const (y : Space) p))
  have hb' (p : ℝ × ℝ) := ((hb.differentiable (by simp) _).hasFDerivAt.comp p (bline p))
  have hb'D (p : ℝ × ℝ) : fderiv ℝ b' p (0, 1) = fderiv ℝ b (p.1, A p.2, y) dir := by
    dsimp only [b']
    rw [show (fun q : ℝ × ℝ => b (q.1, A q.2, y)) =
      b ∘ (fun q => (q.1, A q.2, (y : Space))) from rfl, (hb' p).fderiv]
    simp [dir]
  have hf := eq_zero_of_finiteAcoustic_clock_transport (η := mode.eta ε) b'
    (fun r _ u => (hb' (r, u)).differentiableAt)
    (fun r hr u => hB r hr (A u))
    (fun r hr u => by rw [hb'D]; exact hL r hr (A u))
    (fun r u => normal (g r (x u))) D hDb.continuousOn ?_ ?_ ?_
  · simpa only [hn, x, A, zero_smul, add_zero] using hf t ht 0
  · intro r hr u
    have hy : (y : Space) ≠ 0 := (norm_ne_zero_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp y.property]; exact one_ne_zero))
    have hg := (hasFDerivAt_finiteAcousticAmbientLift hJ (p := (A u, y)) hy (hd r hr)).differentiableAt
    have hh := hg.hasFDerivAt.comp_hasDerivAt u (hl u)
    rw [← finiteAcousticClock_word_fderiv hJ Ω (A u) y (g r) (fun j => d j r) (hd r hr)] at hh
    simpa only [Function.comp_def, finiteAcousticAmbientLift_unit, D, x] using
      normal.hasFDerivAt.comp_hasDerivAt u hh
  · intro r hr u
    obtain ⟨pole, he⟩ := heq r hr (A u) y
    have hn' := finiteAcousticRotationNormal_clock_rows hJ Ω mode ε α ℓ δ height profile
      pole y r (A u) (g r) (fun j => d j r) (V r (x u)) (hd r hr) hμ he
    have h := (normal.comp (ContinuousMap.evalCLM ℝ (x u))).hasFDerivAt.comp_hasDerivWithinAt r (hV r hr)
    apply h.congr_deriv
    change normal (V r (x u)) = -(mode.eta ε * b' (r, u)) * D r u
    simp only [hn, D]
    simpa only [neg_mul] using eq_neg_of_add_eq_zero_left hn'
  · intro u
    simp only [hn, x, hinit, finiteAcousticRotationNormal_initialArray]

/-- A spatial first derivative of the potential row acquires the time
derivative of its source by integration on the closed lifespan. The
spatial derivative can be taken along any time-independent orbit. -/
theorem hasDerivWithinAt_spatial_of_finiteAcoustic_time_row
    {a T : ℝ} (ha : a ≤ T) (h A S B : ℝ → ℝ → ℝ)
    (hS : ContinuousOn (Function.uncurry S) (Icc a T ×ˢ (univ : Set ℝ)))
    (hB : ContinuousOn (Function.uncurry B) (Icc a T ×ˢ (univ : Set ℝ)))
    (ht : ∀ t ∈ Icc a T, ∀ u,
      HasDerivWithinAt (fun r => h r u) (S t u) (Icc a T) t)
    (hx : ∀ t ∈ Icc a T, ∀ u, HasDerivAt (h t) (A t u) u)
    (hSx : ∀ t ∈ Icc a T, ∀ u, HasDerivAt (S t) (B t u) u) :
    ∀ t ∈ Icc a T, ∀ u,
      HasDerivWithinAt (fun r => A r u) (B t u) (Icc a T) t := by
  have htime (t : ℝ) (ht' : t ∈ Icc a T) (u : ℝ) :
      h t u - h a u = ∫ r in a..t, S r u := by
    have hsub : Icc a t ⊆ Icc a T := fun r hr => ⟨hr.1, hr.2.trans ht'.2⟩
    have hcS : ContinuousOn (fun r => S r u) (Icc a t) :=
      hS.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hsub hr, mem_univ _⟩)
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht'.1
      (fun r hr => ((ht r (hsub hr) u).mono hsub).continuousWithinAt)
      (fun r hr => (ht r (hsub (mem_Icc_of_Ioo hr)) u).mono_of_mem_nhdsWithin
        (mem_of_superset (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)) hsub)) ?_).symm
    exact (uIcc_of_le ht'.1 ▸ hcS).intervalIntegrable
  have heq (t : ℝ) (ht' : t ∈ Icc a T) (u : ℝ) :
      A t u - A a u = ∫ r in a..t, B r u := by
    have hsub : uIcc a t ⊆ Icc a T := by
      rw [uIcc_of_le ht'.1]
      exact fun r hr => ⟨hr.1, hr.2.trans ht'.2⟩
    have hBc : ContinuousOn (fun q : ℝ × ℝ => B q.2 q.1) (univ ×ˢ uIcc a t) :=
      hB.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun q hq => ⟨hsub hq.2, mem_univ _⟩)
    have hfderiv : EqOn (fun q : ℝ × ℝ => fderiv ℝ (S q.2) q.1)
        (fun q => ContinuousLinearMap.toSpanSingleton ℝ (B q.2 q.1)) (univ ×ˢ uIcc a t) :=
      fun q hq => (hSx q.2 (hsub hq.2) q.1).hasFDerivAt.fderiv
    have hc := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn hBc
    have hF := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
      (f := fun u r => S r u) (univ_mem (f := 𝓝 u))
      (hS.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun q hq => ⟨hsub hq.2, mem_univ _⟩))
      (fun r hr u _ => (hSx r (hsub hr) u).differentiableAt.differentiableWithinAt)
      (hc.congr hfderiv)
    have hslice : ContinuousOn (fun r => fderiv ℝ (S r) u) (uIcc a t) :=
      ContinuousOn.uncurry_left (f := fun u r => fderiv ℝ (S r) u) u (mem_univ _)
        (hc.congr hfderiv)
    have hint : HasDerivAt (fun v => ∫ r in a..t, S r v) (∫ r in a..t, B r u) u := by
      convert hF.hasDerivAt using 1
      rw [ContinuousLinearMap.intervalIntegral_apply hslice.intervalIntegrable]
      exact intervalIntegral.integral_congr fun r hr => (hSx r (hsub hr) u).deriv.symm
    exact ((hx t ht' u).sub (hx a ⟨le_rfl, ha⟩ u)).unique
      (hint.congr_of_eventuallyEq (Eventually.of_forall (fun v => htime t ht' v)))
  intro t ht' u
  let cl := projIcc a T ha
  have hcl (r : ℝ) (hr : r ∈ Icc a T) : (cl r : ℝ) = r :=
    congrArg Subtype.val (projIcc_of_mem ha hr)
  let C (r : ℝ) := B (cl r) u
  have hclc : Continuous (fun r : ℝ => (cl r : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hc : Continuous C := hB.comp_continuous
    (hclc.prodMk (continuous_const (y := u)))
    (fun r => ⟨(cl r).2, mem_univ _⟩)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (A a u)
  rw [show C t = B t u from congrArg (fun r => B r u) (hcl t ht')] at hd
  refine hd.hasDerivWithinAt.congr ?_ ?_
  · intro r hr
    have hE : (∫ s in a..r, C s) = ∫ s in a..r, B s u :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hr.1] at hs
        exact congrArg (fun v => B v u) (hcl s ⟨hs.1, hs.2.trans hr.2⟩)
    rw [hE, ← heq r hr u]
    ring
  · have hE : (∫ s in a..t, C s) = ∫ s in a..t, B s u :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht'.1] at hs
        exact congrArg (fun v => B v u) (hcl s ⟨hs.1, hs.2.trans ht'.2⟩)
    rw [hE, ← heq t ht' u]
    ring

/-- Once the clock component is matched, the difference between a gradient
entry and the corresponding derivative of the potential has homogeneous
transport. This uses only the within-time kinematic equations on the line. -/
theorem finiteAcoustic_gradient_eq_of_clock_line
    {a T η : ℝ} (b : ℝ × ℝ → ℝ)
    (hb : ∀ t ∈ Icc a T, ∀ u, DifferentiableAt ℝ b (t, u))
    {B L : ℝ≥0} (hB : ∀ t ∈ Icc a T, ∀ u, ‖b (t, u)‖ ≤ B)
    (hL : ∀ t ∈ Icc a T, ∀ u, ‖fderiv ℝ b (t, u) (0, 1)‖ ≤ L)
    (p q P' Q' S : ℝ → ℝ → ℝ)
    (hcP : ContinuousOn (Function.uncurry P') (Icc a T ×ˢ (univ : Set ℝ)))
    (hcQ : ContinuousOn (Function.uncurry Q') (Icc a T ×ˢ (univ : Set ℝ)))
    (hp : ∀ t ∈ Icc a T, ∀ u, HasDerivAt (p t) (P' t u) u)
    (hq : ∀ t ∈ Icc a T, ∀ u, HasDerivAt (q t) (Q' t u) u)
    (hpt : ∀ t ∈ Icc a T, ∀ u,
      HasDerivWithinAt (fun s => p s u) (S t u - η * b (t, u) * (P' t u - Q' t u)) (Icc a T) t)
    (hqt : ∀ t ∈ Icc a T, ∀ u, HasDerivWithinAt (fun s => q s u) (S t u) (Icc a T) t)
    (hinit : ∀ u, p a u = q a u) :
    ∀ t ∈ Icc a T, ∀ u, p t u = q t u := by
  intro t ht u
  apply sub_eq_zero.mp
  refine eq_zero_of_finiteAcoustic_clock_transport (η := η) b hb hB hL
    (fun s v => p s v - q s v) (fun s v => P' s v - Q' s v)
    (hcP.sub hcQ) (fun s hs v => (hp s hs v).sub (hq s hs v)) ?_ ?_ t ht u
  · intro s hs v
    apply ((hpt s hs v).sub (hqt s hs v)).congr_deriv
    ring
  · intro v
    rw [hinit v, sub_self]

/-- The prescribed clock commutes with every physical derivative of a
twice continuously differentiable lifted potential. The rotation vectors
depend only on the sphere coordinate. -/
theorem finiteAcousticPhysical_mixed_clock_eq (J : ℝ) (Ω : ℝ × ℝ)
    (h : E → ℝ) (z : E) (hh : ContDiffAt ℝ 2 h z) :
    let Y (x : E) (i : Fin 4) :=
      (acousticPhysicalSectionGenerators J Ω x.2 i.succ).2
    ∀ i : Fin 4,
      fderiv ℝ (fun w => fderiv ℝ h w (Y w i)) z (Y z 0) =
        fderiv ℝ (fun w => fderiv ℝ h w (Y w 0)) z (Y z i) := by
  intro Y i
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) z := (hh.fderiv_right (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))).differentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hY (i : Fin 4) : Differentiable ℝ (fun w => Y w i) := by
    have h := (contDiff_acousticPhysicalSectionGenerators J Ω i.succ).comp
      (contDiff_const (c := (0 : ℝ)) |>.prodMk (show ContDiff ℝ ∞ (id : E → E) from contDiff_id))
    exact h.snd.differentiable (by simp)
  have hY0 (w : E) : Y w 0 = (Ω, 0) := rfl
  have hline : HasDerivAt (fun r : ℝ => z + r • (Ω, (0 : Space))) (Ω, 0) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (Ω, (0 : Space))).const_add z)
  have hYclock (r : ℝ) : Y (z + r • (Ω, 0)) i = Y z i := by
    have he : (z + r • (Ω, (0 : Space))).2 = z.2 := by
      change z.2 + r • (0 : Space) = z.2
      rw [smul_zero, add_zero]
    exact congrArg (fun u => (acousticPhysicalSectionGenerators J Ω u i.succ).2) he
  have hzero : fderiv ℝ (fun w => Y w i) z (Ω, 0) = 0 := by
    have hd := ((hY i).differentiableAt (x := z)).hasFDerivAt
    have hc : HasFDerivAt (fun w => Y w i) (fderiv ℝ (fun w => Y w i) z)
        (z + (0 : ℝ) • (Ω, 0)) := by simpa only [zero_smul, add_zero] using hd
    have hd' := hc.comp_hasDerivAt 0 hline
    rw [show (fun w => Y w i) ∘ (fun r : ℝ => z + r • (Ω, (0 : Space))) =
      (fun _ => Y z i) from funext hYclock] at hd'
    exact hd'.unique (hasDerivAt_const (0 : ℝ) (Y z i))
  rw [fderiv_clm_apply hdh (hY i).differentiableAt]
  simp_rw [hY0]
  have hcst : fderiv ℝ (fun _ : E => (Ω, (0 : Space))) z = 0 :=
    (hasFDerivAt_const (Ω, (0 : Space)) z).fderiv
  rw [fderiv_clm_apply hdh (differentiableAt_const _), hcst]
  change fderiv ℝ h z (fderiv ℝ (fun w => Y w i) z (Ω, 0)) +
      fderiv ℝ (fderiv ℝ h) z (Ω, 0) (Y z i) =
    fderiv ℝ h z 0 + fderiv ℝ (fderiv ℝ h) z (Y z i) (Ω, 0)
  rw [hzero]
  simp only [map_zero, zero_add]
  exact hh.isSymmSndFDerivAt (by norm_num) (Ω, 0) (Y z i)

private theorem exists_finiteAcousticPhysical_orbit (J : ℝ) (Ω θ : ℝ × ℝ) (y : UnitSphere)
    (i : Fin 4) :
    ∃ c : ℝ → E, c 0 = (θ, (y : Space)) ∧ (∀ r, ‖(c r).2‖ = 1) ∧
      ∀ r, HasDerivAt c (acousticPhysicalSectionGenerators J Ω (c r).2 i.succ).2 r := by
  refine Fin.cases ?_ (fun j => ?_) i
  · refine ⟨fun r => (θ + r • Ω, y), by simp, fun _ => mem_sphere_zero_iff_norm.mp y.property,
      fun r => ?_⟩
    simpa only [acousticPhysicalSectionGenerators, Fin.cases_succ, Fin.cases_zero, one_smul] using
      ((((hasDerivAt_id' r).smul_const Ω).const_add θ).prodMk (hasDerivAt_const r (y : Space)))
  · let c (r : ℝ) := traceAmbientFlow J (.inr j) r (θ, y)
    refine ⟨c, traceAmbientFlow_zero J _ _, fun r => ?_, fun r => ?_⟩
    · change ‖shiftedAcousticTangentialRotation J (.inr j) r (y : Space)‖ = 1
      rw [(shiftedAcousticTangentialRotation J (.inr j) r).norm_map,
        mem_sphere_zero_iff_norm.mp y.property]
    · have hshift : HasDerivAt (fun s : ℝ => s - r) 1 r :=
        (hasDerivAt_id' r).sub_const r
      have h := (hasDerivAt_ambientFlow J (c r) (.inr j)).scomp_of_eq r hshift (sub_self r).symm
      have he (s : ℝ) : traceAmbientFlow J (.inr j) (s - r) (c r) = c s := by
        change traceAmbientFlow J (.inr j) (s - r)
          (traceAmbientFlow J (.inr j) r (θ, y)) = traceAmbientFlow J (.inr j) s (θ, y)
        rw [← traceAmbientFlow_add, show r + (s - r) = s by ring]
      have hf : (fun v => traceAmbientFlow J (.inr j) v (c r)) ∘ (fun s : ℝ => s - r) = c :=
        funext he
      rw [hf, one_smul] at h
      have heq : (acousticPhysicalSectionGenerators J Ω (c r).2 j.succ.succ).2 =
          flowVelocity J (c r) (.inr j) := rfl
      rw [heq]
      exact h

/-- For a spatially differentiable lifted potential the time row differentiates
along every physical orbit, including the divided rotations. The only joint
continuity needed is that of the source and its spatial first derivative. -/
theorem hasDerivWithinAt_finiteAcousticPhysical_spatial_time
    (J : ℝ) (Ω : ℝ × ℝ) {a T : ℝ} (ha : a ≤ T) (H S : ℝ → E → ℝ)
    (hS : ContinuousOn (Function.uncurry S) (Icc a T ×ˢ {x : E | x.2 ≠ 0}))
    (hDS : ContinuousOn (fun q : ℝ × E => fderiv ℝ (S q.1) q.2)
      (Icc a T ×ˢ {x : E | x.2 ≠ 0}))
    (hHd : ∀ t ∈ Icc a T, ∀ x : E, x.2 ≠ 0 → DifferentiableAt ℝ (H t) x)
    (hSd : ∀ t ∈ Icc a T, ∀ x : E, x.2 ≠ 0 → DifferentiableAt ℝ (S t) x)
    (ht : ∀ t ∈ Icc a T, ∀ x : E, ‖x.2‖ = 1 →
      HasDerivWithinAt (fun r => H r x) (S t x) (Icc a T) t)
    (t : ℝ) (ht' : t ∈ Icc a T) (θ : ℝ × ℝ) (y : UnitSphere) (i : Fin 4) :
    let Y := (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2
    HasDerivWithinAt (fun r => fderiv ℝ (H r) (θ, y) Y)
      (fderiv ℝ (S t) (θ, y) Y) (Icc a T) t := by
  obtain ⟨c, hc0, hcn, hc⟩ := exists_finiteAcousticPhysical_orbit J Ω θ y i
  let Y (z : E) := (acousticPhysicalSectionGenerators J Ω z.2 i.succ).2
  let F (t r : ℝ) := H t (c r)
  let A (t r : ℝ) := fderiv ℝ (H t) (c r) (Y (c r))
  let Q (t r : ℝ) := S t (c r)
  let R (t r : ℝ) := fderiv ℝ (S t) (c r) (Y (c r))
  have hne (r : ℝ) : (c r).2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hcn]; exact one_ne_zero)
  have hcont : Continuous c := continuous_iff_continuousAt.mpr fun r => (hc r).continuousAt
  have hmap : MapsTo (fun q : ℝ × ℝ => (q.1, c q.2)) (Icc a T ×ˢ univ)
      (Icc a T ×ˢ {z : E | z.2 ≠ 0}) := fun q hq => ⟨hq.1, hne q.2⟩
  have hcomp : Continuous (fun q : ℝ × ℝ => (q.1, c q.2)) :=
    continuous_fst.prodMk (hcont.comp continuous_snd)
  have hQc : ContinuousOn (Function.uncurry Q) (Icc a T ×ˢ (univ : Set ℝ)) :=
    hS.comp hcomp.continuousOn hmap
  have hRc : ContinuousOn (Function.uncurry R) (Icc a T ×ˢ (univ : Set ℝ)) := by
    have hY : Continuous Y := by
      exact ((contDiff_acousticPhysicalSectionGenerators J Ω i.succ).continuous.comp
        (continuous_const.prodMk continuous_id : Continuous (fun z : E => ((0 : ℝ), z)))).snd
    exact (hDS.comp hcomp.continuousOn hmap).clm_apply
      ((hY.comp (hcont.comp continuous_snd)).continuousOn)
  have h := hasDerivWithinAt_spatial_of_finiteAcoustic_time_row ha F A Q R hQc hRc
    (fun t hs r => ht t hs (c r) (hcn r))
    (fun t ht r => (hHd t ht (c r) (hne r)).hasFDerivAt.comp_hasDerivAt r (hc r))
    (fun t ht r => (hSd t ht (c r) (hne r)).hasFDerivAt.comp_hasDerivAt r (hc r)) t ht' 0
  simpa only [A, R, Y, hc0] using h

/-- Homogeneous transport along the actual two-frequency clock on the
sphere section. Smooth periodic height gives bounded characteristic speed
and directional derivative along every lifted clock line. -/
theorem eq_zero_of_finiteAcousticPhysical_transport
    (Ω : ℝ × ℝ) (mode : FiniteGraphNormalization) (ε : ℝ) {a T : ℝ}
    (height : P → ℝ) (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (F : ℝ → E → ℝ)
    (hD : ContinuousOn (fun q : ℝ × E => fderiv ℝ (F q.1) q.2 (Ω, 0))
      (Icc a T ×ˢ {z : E | z.2 ≠ 0}))
    (hx : ∀ t ∈ Icc a T, ∀ x : E, x.2 ≠ 0 → DifferentiableAt ℝ (F t) x)
    (ht : ∀ t ∈ Icc a T, ∀ x : E, ‖x.2‖ = 1 →
      HasDerivWithinAt (fun s => F s x)
        (-(mode.eta ε * mode.b ε (acousticPhysicalHeightSpeed mode ε height (t, x))) *
          fderiv ℝ (F t) x (Ω, 0)) (Icc a T) t)
    (hzero : ∀ x : E, ‖x.2‖ = 1 → F a x = 0) :
    ∀ t ∈ Icc a T, ∀ x : E, ‖x.2‖ = 1 → F t x = 0 := by
  intro t ht' x hxn
  let y : UnitSphere := ⟨x.2, mem_sphere_zero_iff_norm.mpr hxn⟩
  have hy : x.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hxn]; exact one_ne_zero)
  let d : E := (Ω, 0)
  let b (p : P) := mode.b ε (acousticPhysicalHeightSpeed mode ε height p)
  have hb : ContDiff ℝ ∞ b := by
    have h := contDiff_acousticPhysicalHeightSpeed mode ε hh
    cases mode <;> simp only [b, FiniteGraphNormalization.b] <;> fun_prop
  have hbp : AcousticPhysicalPeriodic b := fun i p =>
    congrArg (mode.b ε) (acousticPhysicalHeightSpeed_periodic mode ε hhp i p)
  obtain ⟨B, hB⟩ := norm_bound_of_acousticPhysicalPeriodic hb.continuous hbp a T y
  obtain ⟨L, hL⟩ := norm_bound_of_acousticPhysicalPeriodic
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const :
      Continuous (fun p => fderiv ℝ b p (0, d)))
    (fun i p => congrArg (fun D : P →L[ℝ] ℝ => D (0, d)) (hbp.fderiv i p)) a T y
  let A (r : ℝ) : E := (x.1 + r • Ω, x.2)
  let b' (p : ℝ × ℝ) := b (p.1, A p.2)
  let D (s r : ℝ) := fderiv ℝ (F s) (A r) d
  have hA (r : ℝ) : HasDerivAt A d r := by
    simpa only [A, d, one_smul] using
      (((hasDerivAt_id' r).smul_const Ω).const_add x.1).prodMk (hasDerivAt_const r x.2)
  have hc : Continuous A := continuous_iff_continuousAt.mpr fun r => (hA r).continuousAt
  have hbline (p : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => (q.1, A q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Ω).prod 0)) p := by
    exact hasFDerivAt_fst.prodMk
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Ω).hasFDerivAt.const_add x.1).prodMk
        (hasFDerivAt_const x.2 p))
  have hb' (p : ℝ × ℝ) := ((hb.differentiable (by simp) _).hasFDerivAt.comp p (hbline p))
  have hb'D (p : ℝ × ℝ) : fderiv ℝ b' p (0, 1) = fderiv ℝ b (p.1, A p.2) (0, d) := by
    change fderiv ℝ (b ∘ (fun q : ℝ × ℝ => (q.1, A q.2))) p (0, 1) = _
    rw [(hb' p).fderiv]
    simp [d]
  have hDc : ContinuousOn (Function.uncurry D) (Icc a T ×ˢ (univ : Set ℝ)) :=
    hD.comp (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, hy⟩)
  have h := eq_zero_of_finiteAcoustic_clock_transport (η := mode.eta ε) b'
    (fun r _ u => (hb' (r, u)).differentiableAt)
    (fun r hr u => hB r hr (A u).1)
    (fun r hr u => by rw [hb'D]; exact hL r hr (A u).1)
    (fun r u => F r (A u)) D hDc
    (fun r hr u => (hx r hr (A u) hy).hasFDerivAt.comp_hasDerivAt u (hA u))
    (fun r hr u => ht r hr (A u) hxn)
    (fun u => hzero (A u) hxn) t ht' 0
  simpa only [A, zero_smul, add_zero, Prod.mk.eta] using h

/-- The kinematic equations and a matched scalar gradient propagate all
four gradient components on the spherical section. The first component
has the same time derivative as the clock derivative of the potential.
Every other component is then transported along the same clock. -/
theorem finiteAcousticPhysical_gradient_of_kinematic_time
    (J ε : ℝ) (Ω : ℝ × ℝ) (mode : FiniteGraphNormalization) {a T : ℝ} (ha : a ≤ T)
    (height : P → ℝ) (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (H S : ℝ → E → ℝ) (p : Fin 4 → ℝ → E → ℝ)
    (hH : ∀ t ∈ Icc a T, ∀ x : E, x.2 ≠ 0 → ContDiffAt ℝ 2 (H t) x)
    (hS : ContinuousOn (Function.uncurry S) (Icc a T ×ˢ {x : E | x.2 ≠ 0}))
    (hDS : ContinuousOn (fun q : ℝ × E => fderiv ℝ (S q.1) q.2)
      (Icc a T ×ˢ {x : E | x.2 ≠ 0}))
    (hSd : ∀ t ∈ Icc a T, ∀ x : E, x.2 ≠ 0 → DifferentiableAt ℝ (S t) x)
    (hp : ∀ i, ∀ t ∈ Icc a T, ∀ x : E, x.2 ≠ 0 → DifferentiableAt ℝ (p i t) x)
    (ht : ∀ t ∈ Icc a T, ∀ x : E, ‖x.2‖ = 1 →
      HasDerivWithinAt (fun r => H r x) (S t x) (Icc a T) t) :
    let Y (x : E) (i : Fin 4) := (acousticPhysicalSectionGenerators J Ω x.2 i.succ).2
    let q (i : Fin 4) (t : ℝ) (x : E) := fderiv ℝ (H t) x (Y x i)
    let b (t : ℝ) (x : E) := mode.b ε (acousticPhysicalHeightSpeed mode ε height (t, x))
    (∀ i, ContinuousOn (fun z : ℝ × E => fderiv ℝ (p i z.1) z.2 (Ω, 0))
      (Icc a T ×ˢ {x : E | x.2 ≠ 0})) →
    (∀ i, ContinuousOn (fun z : ℝ × E => fderiv ℝ (q i z.1) z.2 (Ω, 0))
      (Icc a T ×ˢ {x : E | x.2 ≠ 0})) →
    (∀ i, ∀ t ∈ Icc a T, ∀ x : E, ‖x.2‖ = 1 →
      HasDerivWithinAt (fun r => p i r x)
        (fderiv ℝ (S t) x (Y x i) - mode.eta ε * b t x *
          (fderiv ℝ (p i t) x (Y x 0) - fderiv ℝ (p 0 t) x (Y x i))) (Icc a T) t) →
    (∀ i (x : E), ‖x.2‖ = 1 → p i a x = q i a x) →
    ∀ i, ∀ t ∈ Icc a T, ∀ x : E, ‖x.2‖ = 1 → p i t x = q i t x := by
  intro Y q b hpc hqc hpt hinit
  have hY (i : Fin 4) : Differentiable ℝ (fun w => Y w i) := by
    have hc := (contDiff_acousticPhysicalSectionGenerators J Ω i.succ).comp
      (contDiff_const (c := (0 : ℝ)) |>.prodMk (show ContDiff ℝ ∞ (id : E → E) from contDiff_id))
    exact hc.snd.differentiable (by simp)
  have hQd (i : Fin 4) (t : ℝ) (ht : t ∈ Icc a T) (x : E) (hx : x.2 ≠ 0) :
      DifferentiableAt ℝ (q i t) x :=
    (((hH t ht x hx).fderiv_right (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)).clm_apply (hY i).differentiableAt
  have hqt (i : Fin 4) (t : ℝ) (hr : t ∈ Icc a T) (x : E) (hx : ‖x.2‖ = 1) :
      HasDerivWithinAt (fun r => q i r x) (fderiv ℝ (S t) x (Y x i)) (Icc a T) t := by
    let y : UnitSphere := ⟨x.2, mem_sphere_zero_iff_norm.mpr hx⟩
    simpa only [Y, q, y, Prod.mk.eta] using
      hasDerivWithinAt_finiteAcousticPhysical_spatial_time J Ω ha H S hS hDS
        (fun t ht x hx => (hH t ht x hx).differentiableAt (by norm_num)) hSd ht t hr x.1 y i
  have hclock (t : ℝ) (hr : t ∈ Icc a T) (x : E) (hx : ‖x.2‖ = 1) :
      p 0 t x = q 0 t x := by
    have hp0 (r : ℝ) (hs : r ∈ Icc a T) :
        HasDerivWithinAt (fun t => p 0 t x) (fderiv ℝ (S r) x (Y x 0)) (Icc a T) r := by
      simpa only [sub_self, mul_zero, sub_zero] using hpt 0 r hs x hx
    exact eq_of_has_deriv_right_eq
      (fun s hs => (hp0 s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => (hqt 0 s (mem_Icc_of_Ico hs) x hx).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => (hp0 s hs).continuousWithinAt)
      (fun s hs => (hqt 0 s hs x hx).continuousWithinAt) (hinit 0 x hx) t hr
  have hclock' (i : Fin 4) (t : ℝ) (hr : t ∈ Icc a T) (x : E) (hx : ‖x.2‖ = 1) :
      fderiv ℝ (p 0 t) x (Y x i) = fderiv ℝ (q 0 t) x (Y x i) := by
    let y : UnitSphere := ⟨x.2, mem_sphere_zero_iff_norm.mpr hx⟩
    obtain ⟨c, hc0, hcn, hc⟩ := exists_finiteAcousticPhysical_orbit J Ω x.1 y i
    have hcx : c 0 = x := by simpa only [y, Prod.mk.eta] using hc0
    have hn : x.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
    have hc' : HasDerivAt c (Y x i) 0 := by simpa only [Y, hcx] using hc 0
    have he (F : E → ℝ) (hF : DifferentiableAt ℝ F x) :
        HasDerivAt (F ∘ c) (fderiv ℝ F x (Y x i)) 0 := by
      rw [← hcx] at hF
      simpa only [hcx] using hF.hasFDerivAt.comp_hasDerivAt 0 hc'
    exact (he (p 0 t) (hp 0 t hr x hn)).unique
      ((he (q 0 t) (hQd 0 t hr x hn)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => hclock t hr (c r) (hcn r)))
  intro i t hr x hx
  apply sub_eq_zero.mp
  let F (t : ℝ) (x : E) := p i t x - q i t x
  have hf (r : ℝ) (hs : r ∈ Icc a T) (z : E) (hn : z.2 ≠ 0) :
      fderiv ℝ (F r) z (Ω, 0) =
        fderiv ℝ (p i r) z (Ω, 0) - fderiv ℝ (q i r) z (Ω, 0) := by
    have h := ((hp i r hs z hn).hasFDerivAt.sub (hQd i r hs z hn).hasFDerivAt).fderiv
    change fderiv ℝ (F r) z = _ at h
    rw [h]
    rfl
  refine eq_zero_of_finiteAcousticPhysical_transport Ω mode ε height hh hhp F
    ((hpc i).sub (hqc i) |>.congr fun z hz => hf z.1 hz.1 z.2 hz.2)
    (fun s hs z hn => (hp i s hs z hn).sub (hQd i s hs z hn)) ?_
    (fun z hz => sub_eq_zero.mpr (hinit i z hz)) t hr x hx
  intro s hs z hz
  have hn : z.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hm : fderiv ℝ (q i s) z (Y z 0) = fderiv ℝ (q 0 s) z (Y z i) :=
    finiteAcousticPhysical_mixed_clock_eq J Ω (H s) z (hH s hs z hn) i
  apply ((hpt i s hs z hz).sub (hqt i s hs z hz)).congr_deriv
  rw [hf s hs z hn, hclock' i s hs z hz, ← hm]
  have hY0 : Y z 0 = (Ω, 0) := rfl
  rw [hY0]
  ring

private structure PhysicalSpatialC1 (I : Set ℝ) (F : ℝ → E → ℝ) : Prop where
  value : ContinuousOn (Function.uncurry F) (I ×ˢ {z : E | z.2 ≠ 0})
  diff : ∀ t ∈ I, ∀ z : E, z.2 ≠ 0 → DifferentiableAt ℝ (F t) z
  deriv : ContinuousOn (fun q : ℝ × E => fderiv ℝ (F q.1) q.2)
    (I ×ˢ {z : E | z.2 ≠ 0})

private theorem PhysicalSpatialC1.mul {I : Set ℝ} {F G : ℝ → E → ℝ}
    (hf : PhysicalSpatialC1 I F) (hg : PhysicalSpatialC1 I G) :
    PhysicalSpatialC1 I (fun t z => F t z * G t z) := by
  refine ⟨hf.value.mul hg.value, fun t ht z hz => (hf.diff t ht z hz).mul (hg.diff t ht z hz), ?_⟩
  refine ((hf.value.smul hg.deriv).add (hg.value.smul hf.deriv)).congr ?_
  intro q hq
  exact ((hf.diff q.1 hq.1 q.2 hq.2).hasFDerivAt.mul
    (hg.diff q.1 hq.1 q.2 hq.2).hasFDerivAt).fderiv

private theorem PhysicalSpatialC1.sub {I : Set ℝ} {F G : ℝ → E → ℝ}
    (hf : PhysicalSpatialC1 I F) (hg : PhysicalSpatialC1 I G) :
    PhysicalSpatialC1 I (fun t z => F t z - G t z) := by
  refine ⟨hf.value.sub hg.value, fun t ht z hz => (hf.diff t ht z hz).sub (hg.diff t ht z hz), ?_⟩
  refine (hf.deriv.sub hg.deriv).congr ?_
  intro q hq
  exact ((hf.diff q.1 hq.1 q.2 hq.2).hasFDerivAt.sub
    (hg.diff q.1 hq.1 q.2 hq.2).hasFDerivAt).fderiv

private theorem PhysicalSpatialC1.const_mul {I : Set ℝ} {F : ℝ → E → ℝ}
    (hf : PhysicalSpatialC1 I F) (c : ℝ) :
    PhysicalSpatialC1 I (fun t z => c * F t z) := by
  refine ⟨continuousOn_const.mul hf.value, fun t ht z hz => (hf.diff t ht z hz).const_mul c, ?_⟩
  refine ((continuousOn_const (c := c)).smul hf.deriv).congr ?_
  intro q hq
  exact ((hf.diff q.1 hq.1 q.2 hq.2).hasFDerivAt.const_mul c).fderiv

private theorem PhysicalSpatialC1.sum {I : Set ℝ} {ι : Type*} [Fintype ι]
    {F : ι → ℝ → E → ℝ} (hf : ∀ j, PhysicalSpatialC1 I (F j)) :
    PhysicalSpatialC1 I (fun t z => ∑ j, F j t z) := by
  refine ⟨continuousOn_finsetSum Finset.univ (fun j _ => (hf j).value), ?_, ?_⟩
  · intro t ht z hz
    exact (HasFDerivAt.fun_sum (fun j _ => ((hf j).diff t ht z hz).hasFDerivAt)).differentiableAt
  · refine (continuousOn_finsetSum Finset.univ (fun j _ => (hf j).deriv)).congr ?_
    intro q hq
    exact (HasFDerivAt.fun_sum (fun j _ => ((hf j).diff q.1 hq.1 q.2 hq.2).hasFDerivAt)).fderiv

private theorem PhysicalSpatialC1.of_ambient {I : Set ℝ} {F : P → ℝ} (hf : ContDiff ℝ ∞ F) :
    PhysicalSpatialC1 I (fun t z => F (t, z)) := by
  have hd (q : P) : fderiv ℝ (fun z => F (q.1, z)) q.2 =
      (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    ((hf.differentiable (by simp) q).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  refine ⟨hf.continuous.continuousOn, fun t _ z _ =>
    (hf.differentiable (by simp) (t, z)).comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).differentiableAt, ?_⟩
  refine (((hf.continuous_fderiv (by simp)).clm_comp
    (continuous_const (y := ContinuousLinearMap.inr ℝ ℝ E))).continuousOn).congr ?_
  exact fun q _ => hd q

private theorem PhysicalSpatialC1.of_spatial {I : Set ℝ} {F : E → ℝ}
    (hf : ContDiffOn ℝ ∞ F {x : E | x.2 ≠ 0}) :
    PhysicalSpatialC1 I (fun _ z => F z) := by
  have hmaps : MapsTo (Prod.snd : ℝ × E → E) (I ×ˢ {z : E | z.2 ≠ 0})
      {z : E | z.2 ≠ 0} := fun _ hq => hq.2
  refine ⟨hf.continuousOn.comp continuous_snd.continuousOn hmaps, fun _ _ z hz => ?_, ?_⟩
  · exact (hf.contDiffAt (isOpen_ambientDomain.mem_nhds hz)).differentiableAt (by simp)
  · exact (hf.continuousOn_fderiv_of_isOpen isOpen_ambientDomain (by simp)).comp
      continuous_snd.continuousOn hmaps

private theorem continuousOn_physicalAmbient_value (g : ℝ → C(X, Vec)) (hc : Continuous g)
    (I : Set ℝ) :
    ContinuousOn (fun q : ℝ × E => finiteAcousticAmbientLift (g q.1) q.2)
      (I ×ˢ {x : E | x.2 ≠ 0}) := by
  intro q hq
  exact (continuous_eval.continuousAt.comp
    (((hc.comp continuous_fst).continuousAt).prodMk
      ((continuousAt_ambientProjection hq.2).comp continuous_snd.continuousAt))).continuousWithinAt

private theorem physicalSpatialC1_component_of_words {J : ℝ} (hJ : J ≠ 0)
    (I : Set ℝ) (g : ℝ → C(X, Vec)) (d : Letter → ℝ → C(X, Vec))
    (hgc : Continuous g) (hdc : ∀ j, Continuous (d j))
    (hd : ∀ t ∈ I, ∀ j,
      HasDerivAt (fun u => (g t).comp (finiteAcousticTangentialFlow J j u)) (d j t) 0)
    (k : Fin 6) : PhysicalSpatialC1 I (fun t z => finiteAcousticAmbientLift (g t) z k) := by
  let L : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hF (t : ℝ) (ht : t ∈ I) (z : E) (hz : z.2 ≠ 0) :
      HasFDerivAt (fun w => finiteAcousticAmbientLift (g t) w k)
        (∑ j : Letter, finiteAcousticAmbientLift (d j t) z k • finiteAcousticFlowCoeff J z j) z := by
    have h := L.hasFDerivAt.comp z (hasFDerivAt_finiteAcousticAmbientLift hJ hz (hd t ht))
    have he : L.comp (∑ j : Letter, (finiteAcousticFlowCoeff J z j).smulRight
        (finiteAcousticAmbientLift (d j t) z)) =
        ∑ j : Letter, finiteAcousticAmbientLift (d j t) z k • finiteAcousticFlowCoeff J z j := by
      apply ContinuousLinearMap.ext
      intro w
      change L ((∑ j : Letter, (finiteAcousticFlowCoeff J z j).smulRight
        (finiteAcousticAmbientLift (d j t) z)) w) = _
      rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) w, map_sum, map_sum]
      simp [L, smul_eq_mul, mul_comm]
    rw [he] at h
    simpa only [L, Function.comp_def, ContinuousLinearMap.proj_apply] using h
  refine ⟨L.continuous.comp_continuousOn (continuousOn_physicalAmbient_value g hgc I),
    fun t ht z hz => (hF t ht z hz).differentiableAt, ?_⟩
  have hmaps : MapsTo (Prod.snd : ℝ × E → E) (I ×ˢ {z : E | z.2 ≠ 0})
      {z : E | z.2 ≠ 0} := fun _ hq => hq.2
  refine (continuousOn_finsetSum Finset.univ (fun j _ =>
    (L.continuous.comp_continuousOn (continuousOn_physicalAmbient_value (d j) (hdc j) I)).smul
      ((contDiffOn_flowCoeff J j ∞).continuousOn.comp continuous_snd.continuousOn hmaps))).congr ?_
  exact fun q hq => (hF q.1 hq.1 q.2 hq.2).fderiv

private theorem finiteAcousticPhysical_initial_lift_gradient {ε : ℝ} (hε : ε ≠ 0)
    (J : ℝ) (Ω : ℝ × ℝ) (mode : FiniteGraphNormalization) (a : ℝ)
    (potential velocity : P → ℝ) (hp : ContDiff ℝ ∞ potential)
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
    ((hp.differentiable (by simp) (a, c 0)).hasFDerivAt.comp_hasDerivAt 0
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

private theorem PhysicalSpatialC1.congr {I : Set ℝ} {F G : ℝ → E → ℝ} (hF : PhysicalSpatialC1 I F)
    (h : ∀ t ∈ I, ∀ z : E, z.2 ≠ 0 → G t z = F t z) : PhysicalSpatialC1 I G := by
  have he (t : ℝ) (ht : t ∈ I) (z : E) (hz : z.2 ≠ 0) : G t =ᶠ[𝓝 z] F t := by
    filter_upwards [isOpen_ambientDomain.mem_nhds hz] with w hw
    exact h t ht w hw
  refine ⟨hF.value.congr (fun q hq => h q.1 hq.1 q.2 hq.2),
    fun t ht z hz => (hF.diff t ht z hz).congr_of_eventuallyEq (he t ht z hz), ?_⟩
  exact hF.deriv.congr (fun q hq => (he q.1 hq.1 q.2 hq.2).fderiv_eq)

private theorem physicalSpatialC1_gradient_of_words {J : ℝ} (hJ : J ≠ 0) (Ω : ℝ × ℝ)
    (I : Set ℝ) (g : ℝ → C(X, Vec)) (d : Letter → ℝ → C(X, Vec))
    (hd : ∀ t ∈ I, ∀ j,
      HasDerivAt (fun u => (g t).comp (finiteAcousticTangentialFlow J j u)) (d j t) 0)
    (hd1 : ∀ j, PhysicalSpatialC1 I (fun t z => finiteAcousticAmbientLift (d j t) z 0))
    (i : Fin 4) :
    PhysicalSpatialC1 I (fun t z =>
      fderiv ℝ (fun w => finiteAcousticAmbientLift (g t) w 0) z
        (acousticPhysicalSectionGenerators J Ω z.2 i.succ).2) := by
  let Y (z : E) := (acousticPhysicalSectionGenerators J Ω z.2 i.succ).2
  have hY : ContDiff ℝ ∞ Y :=
    ((contDiff_acousticPhysicalSectionGenerators J Ω i.succ).comp
      (contDiff_const (c := (0 : ℝ)) |>.prodMk (show ContDiff ℝ ∞ (id : E → E) from contDiff_id))).snd
  let C (j : Letter) (z : E) := finiteAcousticFlowCoeff J z j (Y z)
  have hC (j : Letter) : PhysicalSpatialC1 I (fun _ z => C j z) :=
    PhysicalSpatialC1.of_spatial ((contDiffOn_flowCoeff J j ∞).clm_apply hY.contDiffOn)
  refine (PhysicalSpatialC1.sum (fun j => (hC j).mul (hd1 j))).congr ?_
  intro t ht z hz
  let L : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hh := hasFDerivAt_finiteAcousticAmbientLift hJ hz (hd t ht)
  have hf : fderiv ℝ (fun w => finiteAcousticAmbientLift (g t) w 0) z =
      L.comp (∑ j : Letter, (finiteAcousticFlowCoeff J z j).smulRight
        (finiteAcousticAmbientLift (d j t) z)) :=
    (L.hasFDerivAt.comp z hh).fderiv
  rw [hf]
  change L ((∑ j : Letter, (finiteAcousticFlowCoeff J z j).smulRight
        (finiteAcousticAmbientLift (d j t) z)) (Y z)) = _
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (Y z), map_sum, map_sum]
  simp [L, C, smul_eq_mul]

/-- The actual glued nonlinear array has the four physical derivatives of
its potential on the whole closed lifespan. Two tangential words suffice.
The assumptions are the glued equation, word identities, and the
prescribed scalar initial trace. -/
theorem finiteAcousticPhysical_gradient_eq_of_glued
    {J ε : ℝ} (hJ : J ≠ 0) (hε : ε ≠ 0) (Ω : ℝ × ℝ)
    (mode : FiniteGraphNormalization) (α ℓ δ : ℝ) {a T : ℝ} (ha : a ≤ T)
    (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hpotential : ContDiff ℝ ∞ potential)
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
    finiteAcousticPhysical_initial_lift_gradient hε J Ω mode a potential velocity hpotential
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
