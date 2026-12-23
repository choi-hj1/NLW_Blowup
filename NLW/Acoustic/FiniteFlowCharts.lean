module

public import NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteNonlinearCauchy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Ordinary spatial regularity from acoustic flow words

Real phase coordinates and radial projection give an ambient extension of a torus–sphere
section. Centered compositions of the five flows and a radial dilation give local coordinates
for this extension.
-/

public section

namespace NLW

open Filter Set Asymptotics
open scoped ContDiff Topology BigOperators InnerProductSpace

local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "Y" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem hasFDerivAt_eval_flow_step {g g' : C(X, Y)} {J : ℝ} {j : Letter}
    (h : HasDerivAt (fun t => g.comp (finiteAcousticTangentialFlow J j t)) g' 0)
    (l : E →L[ℝ] ℝ) {z : E → X} (hz : ContinuousAt z 0)
    {D : E →L[ℝ] Y} (hd : HasFDerivAt (fun v => g (z v)) D 0) :
    HasFDerivAt (fun v => g (finiteAcousticTangentialFlow J j (l v) (z v)))
      (D + l.smulRight (g' (z 0))) 0 := by
  have hl : HasFDerivAt (fun v : E => l v) l 0 := l.hasFDerivAt
  have hO : HasFDerivAt
      (fun v => g.comp (finiteAcousticTangentialFlow J j (l v)))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp l) 0 := by
    have hh : HasDerivAt (fun t => g.comp (finiteAcousticTangentialFlow J j t)) g' (l 0) := by
      simpa only [map_zero] using h
    exact hh.hasFDerivAt.comp (0 : E) hl
  let R (v : E) := g.comp (finiteAcousticTangentialFlow J j (l v)) - g - l v • g'
  have hR : R =o[𝓝 0] fun v => v := by
    simpa [R, Function.comp_def, finiteAcousticTangentialFlow_zero] using hO.isLittleO
  have he : (fun v => R v (z v)) =o[𝓝 0] fun v => v := by
    rw [isLittleO_iff] at hR ⊢
    intro c hc
    filter_upwards [hR hc] with v hv using ((R v).norm_coe_le_norm (z v)).trans hv
  have hg' : ContinuousAt (fun v => g' (z v)) 0 := g'.continuous.continuousAt.comp hz
  have ht : Tendsto (fun v => g' (z v) - g' (z 0)) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self] using hg'.tendsto.sub
      (tendsto_const_nhds (x := g' (z 0)))
  have hv : (fun v => l v • (g' (z v) - g' (z 0))) =o[𝓝 0] fun v => v := by
    have h' := (l.isBigO_id (l := 𝓝 (0 : E))).norm_right.smul_isLittleO
      ((isLittleO_one_iff ℝ).2 ht)
    have h'' : (fun v => l v • (g' (z v) - g' (z 0))) =o[𝓝 0] fun v => ‖v‖ := by
      simpa only [smul_eq_mul, mul_one] using h'
    exact h''.of_norm_right
  have hd' : (fun v => g (z v) - g (z 0) - D v) =o[𝓝 0] fun v => v := by
    simpa using hd.isLittleO
  apply hasFDerivAt_iff_isLittleO.mpr
  simp only [sub_zero, map_zero, finiteAcousticTangentialFlow_zero, ContinuousMap.id_apply,
    add_apply, ContinuousLinearMap.smulRight_apply]
  refine (he.add (hv.add hd')).congr_left (fun v => ?_)
  simp only [R, sub_apply, smul_apply, ContinuousMap.comp_apply,
    smul_sub]
  abel

/-- Radial projection to the unit sphere, with a fixed value at the origin. -/
@[expose] noncomputable def finiteAcousticDirection (y : Space) : UnitSphere :=
  if hy : y = 0 then ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0)⟩
  else ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩

private theorem finiteAcousticDirection_coe {y : Space} (hy : y ≠ 0) :
    (finiteAcousticDirection y : Space) = ‖y‖⁻¹ • y := by
  simp [finiteAcousticDirection, hy]

private theorem finiteAcousticDirection_eq (y : UnitSphere) :
    finiteAcousticDirection (y : Space) = y := by
  have hn := mem_sphere_zero_iff_norm.mp y.property
  have hy : (y : Space) ≠ 0 := by intro he; simp [he] at hn
  apply Subtype.ext
  rw [finiteAcousticDirection_coe hy, hn, inv_one, one_smul]

/-- Lift the phases to real coordinates and extend the sphere section radially. -/
@[expose] noncomputable def finiteAcousticAmbientLift (g : C(X, Y)) (p : E) : Y :=
  g (((p.1.1 : UnitAddCircle), (p.1.2 : UnitAddCircle)), finiteAcousticDirection p.2)

/-- The ambient lift agrees with the original section on unit vectors. -/
theorem finiteAcousticAmbientLift_unit (g : C(X, Y)) (θ : ℝ × ℝ) (y : UnitSphere) :
    finiteAcousticAmbientLift g (θ, y) = g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
  rw [finiteAcousticAmbientLift, finiteAcousticDirection_eq]

private noncomputable def ambientProjection (p : E) : X := traceCoverMap (p.1, finiteAcousticDirection p.2)

private theorem isOpen_ambientDomain : IsOpen {p : E | p.2 ≠ 0} :=
  isClosed_singleton.isOpen_compl.preimage continuous_snd

private theorem continuousAt_ambientProjection {p : E} (hp : p.2 ≠ 0) :
    ContinuousAt ambientProjection p := by
  have hc : ContinuousAt (fun y : Space => (finiteAcousticDirection y : Space)) p.2 := by
    apply ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hp)).smul
      continuousAt_id).congr
    filter_upwards [isOpen_ne.mem_nhds hp] with y hy using (finiteAcousticDirection_coe hy).symm
  have h : Continuous traceCoverMap :=
    ((QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk).prodMap
      IsOpenQuotientMap.id).continuous
  exact h.continuousAt.comp (continuous_fst.continuousAt.prodMk
    ((show ContinuousAt finiteAcousticDirection p.2 from
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hc).comp continuous_snd.continuousAt))

private theorem ambientProjection_flow (J : ℝ) (j : Letter) (t : ℝ) {p : E}
    (hp : p.2 ≠ 0) :
    ambientProjection (traceAmbientFlow J j t p) =
      finiteAcousticTangentialFlow J j t (ambientProjection p) := by
  rw [show finiteAcousticTangentialFlow J j t = traceFlow J j t from rfl]
  rw [ambientProjection, ambientProjection, ← traceCoverMap_flow]
  congr 1
  apply Prod.ext
  · rfl
  · let Q := shiftedAcousticTangentialRotation J j t
    have hq : Q p.2 ≠ 0 := fun he => hp (Q.injective (he.trans (map_zero Q).symm))
    apply Subtype.ext
    change (finiteAcousticDirection (Q p.2) : Space) = Q (finiteAcousticDirection p.2)
    rw [finiteAcousticDirection_coe hq, finiteAcousticDirection_coe hp, Q.norm_map, map_smul]

private noncomputable def flowVelocity (J : ℝ) (p : E) : Letter → E
  | .inl i => (tracePhaseVelocity i, 0)
  | .inr i => (0, J⁻¹ • (p.2 i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
      p.2 (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem hasDerivAt_ambientFlow (J : ℝ) (p : E) (j : Letter) :
    HasDerivAt (fun t => traceAmbientFlow J j t p) (flowVelocity J p j) 0 := by
  cases j with
  | inl i =>
    have h₁ := ((hasDerivAt_id (0 : ℝ)).const_mul (tracePhaseVelocity i).1).const_add p.1.1
    have h₂ := ((hasDerivAt_id (0 : ℝ)).const_mul (tracePhaseVelocity i).2).const_add p.1.2
    change HasDerivAt (fun t => ((p.1.1 + (tracePhaseVelocity i).1 * t,
      p.1.2 + (tracePhaseVelocity i).2 * t), p.2)) (tracePhaseVelocity i, 0) 0
    simpa only [id_eq, mul_one, Prod.mk.eta] using
      (h₁.prodMk h₂).prodMk (hasDerivAt_const (0 : ℝ) p.2)
  | inr i =>
    have hscale : HasDerivAt (fun t : ℝ => J⁻¹ * t) J⁻¹ 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul J⁻¹
    have h := (hasDerivAt_rot_plane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * 0) p.2).scomp 0 hscale
    simpa [traceAmbientFlow, tracePhaseDisplacement, flowVelocity, shiftedAcousticTangentialRotation,
      Function.comp_def, smul_eq_mul] using (hasDerivAt_const (0 : ℝ) p.1).prodMk h

private theorem hasFDerivAt_ambientFlow_step {J : ℝ} {j : Letter} {p : E}
    (l : E →L[ℝ] ℝ) {q : E → E} (hq : q 0 = p)
    {D : E →L[ℝ] E} (hd : HasFDerivAt q D 0) :
    HasFDerivAt (fun v => traceAmbientFlow J j (l v) (q v))
      (D + l.smulRight (flowVelocity J p j)) 0 := by
  let F := Function.uncurry (traceAmbientFlow J j)
  have hF := ((contDiff_traceAmbientFlow J j).differentiable (by simp) (0, p)).hasFDerivAt
  let A := fderiv ℝ F (0, p)
  have ha (s : ℝ) : A (s, 0) = s • flowVelocity J p j := by
    have hv := hF.comp_hasDerivAt (f := fun t : ℝ => (t, p)) 0
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 p))
    have he := hv.unique (hasDerivAt_ambientFlow J p j)
    change A (1, 0) = _ at he
    rw [show (s, (0 : E)) = s • ((1 : ℝ), (0 : E)) by simp, map_smul, he]
  have hb (v : E) : A (0, v) = v := by
    have hv := hF.comp p (hasFDerivAt_prodMk_right (0 : ℝ) p)
    have hv' : HasFDerivAt (fun v : E => v)
        (A.comp (ContinuousLinearMap.inr ℝ ℝ E)) p := by
      simpa only [F, Function.comp_def, Function.uncurry, traceAmbientFlow_zero] using hv
    have he := hv'.unique (hasFDerivAt_id p)
    exact DFunLike.congr_fun he v
  have hf : HasFDerivAt F A (l 0, q 0) := by simpa only [map_zero, hq] using hF
  have hC := hf.comp (0 : E) (l.hasFDerivAt.prodMk hd)
  apply hC.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change A (l v, D v) = _
  rw [show (l v, D v) = (l v, 0) + (0, D v) by simp, map_add, ha, hb]
  simp [add_comm]

private abbrev FlowStep := Letter × (E →L[ℝ] ℝ)

private noncomputable def flowProduct (J : ℝ) (p : E) : List FlowStep → E → E
  | [], _ => p
  | a :: steps, v => traceAmbientFlow J a.1 (a.2 v) (flowProduct J p steps v)

private theorem flowProduct_zero (J : ℝ) (p : E) (steps : List FlowStep) :
    flowProduct J p steps 0 = p := by
  induction steps with
  | nil => rfl
  | cons a steps ih =>
    rw [flowProduct, map_zero, traceAmbientFlow_zero, ih]

private theorem flowProduct_ne_zero (J : ℝ) {p : E} (hp : p.2 ≠ 0)
    (steps : List FlowStep) (v : E) : (flowProduct J p steps v).2 ≠ 0 := by
  induction steps with
  | nil => exact hp
  | cons a steps ih =>
    let Q := shiftedAcousticTangentialRotation J a.1 (a.2 v)
    exact fun h => ih (Q.injective (h.trans (map_zero Q).symm))

private theorem contDiff_flowProduct (J : ℝ) (p : E) (steps : List FlowStep) :
    ContDiff ℝ ∞ (flowProduct J p steps) := by
  induction steps with
  | nil => exact contDiff_const
  | cons a steps ih =>
    exact (contDiff_traceAmbientFlow J a.1).comp (a.2.contDiff.prodMk ih)

private theorem hasFDerivAt_flowProduct (J : ℝ) (p : E) (steps : List FlowStep) :
    HasFDerivAt (flowProduct J p steps)
      (steps.map (fun a => a.2.smulRight (flowVelocity J p a.1))).sum 0 := by
  induction steps with
  | nil => exact hasFDerivAt_const p 0
  | cons a steps ih =>
    rw [List.map_cons, List.sum_cons, add_comm]
    exact hasFDerivAt_ambientFlow_step (j := a.1) a.2 (flowProduct_zero J p steps) ih

private theorem hasFDerivAt_lift_flowProduct {J : ℝ} {p : E} (hp : p.2 ≠ 0)
    {g : C(X, Y)} {d : Letter → C(X, Y)}
    (hd : ∀ j, HasDerivAt (fun t => g.comp (finiteAcousticTangentialFlow J j t)) (d j) 0)
    (steps : List FlowStep) :
    HasFDerivAt (fun v => finiteAcousticAmbientLift g (flowProduct J p steps v))
      (steps.map (fun a => a.2.smulRight (finiteAcousticAmbientLift (d a.1) p))).sum 0 := by
  induction steps with
  | nil => exact hasFDerivAt_const (finiteAcousticAmbientLift g p) (0 : E)
  | cons a steps ih =>
    let q := flowProduct J p steps
    have hq : q 0 = p := flowProduct_zero J p steps
    have hc : ContinuousAt (fun v => ambientProjection (q v)) 0 :=
      (continuousAt_ambientProjection (hq ▸ hp)).comp
        (contDiff_flowProduct J p steps).continuous.continuousAt
    have hi : HasFDerivAt (fun v => g (ambientProjection (q v)))
        (steps.map (fun b => b.2.smulRight (finiteAcousticAmbientLift (d b.1) p))).sum 0 := by
      unfold ambientProjection traceCoverMap
      exact ih
    have h := hasFDerivAt_eval_flow_step (hd a.1) a.2 hc hi
    have he (v : E) : ambientProjection (flowProduct J p (a :: steps) v) =
        finiteAcousticTangentialFlow J a.1 (a.2 v) (ambientProjection (q v)) :=
      ambientProjection_flow J a.1 _ (flowProduct_ne_zero J hp steps v)
    rw [List.map_cons, List.sum_cons, add_comm]
    have hbase : ambientProjection (q 0) = ambientProjection p := congrArg _ hq
    rw [hbase] at h
    simp only [← he] at h
    unfold ambientProjection traceCoverMap at h
    exact h

private noncomputable def spaceCoord (i : Fin 3) : E →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space)

/-- Coefficients of the five tangential velocities in an ambient displacement.
The omitted radial term acts trivially on the radial extension. -/
noncomputable def finiteAcousticFlowCoeff (J : ℝ) (p : E) : Letter → E →L[ℝ] ℝ
  | .inl i => (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else
      ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space)
  | .inr i => (J / ‖p.2‖ ^ 2) •
      (p.2 i • spaceCoord (i + 1) - p.2 (i + 1) • spaceCoord i)

/-- Phase components of the ambient displacement are the translation coefficients. -/
theorem finiteAcousticFlowCoeff_phase (J : ℝ) (p v : E) (i : Fin 2) :
    finiteAcousticFlowCoeff J p (.inl i) v = if i = 0 then v.1.1 else v.1.2 := by
  by_cases hi : i = 0 <;> simp [finiteAcousticFlowCoeff, hi]

/-- The rotational coefficient is the corresponding skew coordinate product
scaled by the radius parameter and the squared norm of the ambient point. -/
theorem finiteAcousticFlowCoeff_rotation (J : ℝ) (p v : E) (i : Fin 3) :
    finiteAcousticFlowCoeff J p (.inr i) v =
      (J / ‖p.2‖ ^ 2) * (p.2 i * v.2 (i + 1) - p.2 (i + 1) * v.2 i) := by
  rfl

private noncomputable def radialCoeff (p : E) : E →L[ℝ] ℝ :=
  (‖p.2‖ ^ 2)⁻¹ • (p.2 0 • spaceCoord 0 + p.2 1 • spaceCoord 1 + p.2 2 • spaceCoord 2)

private def flowLetters : List Letter := [.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]

private noncomputable def centeredSteps (J : ℝ) (p : E) : List FlowStep :=
  flowLetters.map (fun j => (j, finiteAcousticFlowCoeff J p j))

private theorem flowVelocity_sum (J : ℝ) (hJ : J ≠ 0) (p : E) (hp : p.2 ≠ 0) (v : E) :
    (flowLetters.map (fun j => finiteAcousticFlowCoeff J p j v • flowVelocity J p j)).sum +
      (0, radialCoeff p v • p.2) = v := by
  have hn : ‖p.2‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hp)
  have hsq : p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 = ‖p.2‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  apply Prod.ext
  · apply Prod.ext <;>
      simp [flowLetters, finiteAcousticFlowCoeff, flowVelocity, tracePhaseVelocity]
  · apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [flowLetters, finiteAcousticFlowCoeff, flowVelocity, radialCoeff, spaceCoord,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
        smul_eq_mul, show (2 : Fin 3) + 1 = 0 by decide,
        show (1 : Fin 3) + 1 = 2 by decide] <;>
      rw [← hsq] <;>
      field_simp [hJ, hsq.trans_ne hn] <;> ring

private noncomputable def ambientFlowChart (J : ℝ) (p v : E) : E :=
  let q := flowProduct J p (centeredSteps J p) v
  (q.1, (1 + radialCoeff p v) • q.2)

private theorem ambientFlowChart_zero (J : ℝ) (p : E) : ambientFlowChart J p 0 = p := by
  simp only [ambientFlowChart, flowProduct_zero, map_zero, add_zero, one_smul]

private theorem contDiff_ambientFlowChart (J : ℝ) (p : E) :
    ContDiff ℝ ∞ (ambientFlowChart J p) := by
  have h := contDiff_flowProduct J p (centeredSteps J p)
  exact h.fst.prodMk ((contDiff_const.add (radialCoeff p).contDiff).smul h.snd)

private theorem hasFDerivAt_ambientFlowChart (J : ℝ) (hJ : J ≠ 0) {p : E} (hp : p.2 ≠ 0) :
    HasFDerivAt (ambientFlowChart J p) (ContinuousLinearMap.id ℝ E) 0 := by
  have h := hasFDerivAt_flowProduct J p (centeredSteps J p)
  have hr := (hasFDerivAt_const (1 : ℝ) (0 : E)).add (radialCoeff p).hasFDerivAt
  apply (h.fst.prodMk (hr.smul h.snd)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hs := flowVelocity_sum J hJ p hp v
  simp only [flowProduct_zero]
  exact Prod.ext
    (by simpa [centeredSteps, flowLetters, add_assoc] using congrArg Prod.fst hs)
    (by simpa [centeredSteps, flowLetters, add_assoc] using congrArg Prod.snd hs)

private theorem finiteAcousticDirection_smul {c : ℝ} (hc : 0 < c) {y : Space} (hy : y ≠ 0) :
    finiteAcousticDirection (c • y) = finiteAcousticDirection y := by
  apply Subtype.ext
  rw [finiteAcousticDirection_coe (smul_ne_zero hc.ne' hy), finiteAcousticDirection_coe hy,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

private theorem hasFDerivAt_lift_centeredChart {J : ℝ} {p : E} (hp : p.2 ≠ 0)
    {g : C(X, Y)} {d : Letter → C(X, Y)}
    (hd : ∀ j, HasDerivAt (fun t => g.comp (finiteAcousticTangentialFlow J j t)) (d j) 0) :
    HasFDerivAt (fun v => finiteAcousticAmbientLift g (ambientFlowChart J p v))
      (flowLetters.map (fun j => (finiteAcousticFlowCoeff J p j).smulRight
        (finiteAcousticAmbientLift (d j) p))).sum 0 := by
  have h := hasFDerivAt_lift_flowProduct hp hd (centeredSteps J p)
  simp only [centeredSteps, List.map_map, Function.comp_def] at h
  apply h.congr_of_eventuallyEq
  have hc : ContinuousAt (fun v => (1 : ℝ) + radialCoeff p v) (0 : E) :=
    (continuous_const.add (radialCoeff p).continuous).continuousAt
  have he : ∀ᶠ v : E in 𝓝 0, 0 < 1 + radialCoeff p v :=
    hc.preimage_mem_nhds (Ioi_mem_nhds (by simp))
  filter_upwards [he] with v hv
  change finiteAcousticAmbientLift g (ambientFlowChart J p v) =
    finiteAcousticAmbientLift g (flowProduct J p (centeredSteps J p) v)
  simp only [ambientFlowChart, finiteAcousticAmbientLift,
    finiteAcousticDirection_smul hv (flowProduct_ne_zero J hp (centeredSteps J p) v)]

/-- The ambient first derivative is the sum of the five flow derivatives with the
phase and rotational coefficients of the ambient displacement. -/
theorem hasFDerivAt_finiteAcousticAmbientLift {J : ℝ} (hJ : J ≠ 0) {p : E} (hp : p.2 ≠ 0)
    {g : C(X, Y)} {d : Letter → C(X, Y)}
    (hd : ∀ j, HasDerivAt (fun t => g.comp (finiteAcousticTangentialFlow J j t)) (d j) 0) :
    HasFDerivAt (finiteAcousticAmbientLift g)
      (∑ j : Letter, (finiteAcousticFlowCoeff J p j).smulRight
        (finiteAcousticAmbientLift (d j) p)) p := by
  let F := ambientFlowChart J p
  let D := (flowLetters.map (fun j => (finiteAcousticFlowCoeff J p j).smulRight
    (finiteAcousticAmbientLift (d j) p))).sum
  have hF : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) 0 :=
    hasFDerivAt_ambientFlowChart J hJ hp
  have hs := (contDiff_ambientFlowChart J p).contDiffAt.hasStrictFDerivAt hF (by simp)
  let inv := hs.localInverse F (ContinuousLinearEquiv.refl ℝ E) 0
  have hInv : HasFDerivAt inv (ContinuousLinearMap.id ℝ E) p := by
    have h := hs.to_localInverse.hasFDerivAt
    rw [ambientFlowChart_zero J p] at h
    exact h
  have hInv0 : inv p = 0 := by
    have h := hs.localInverse_apply_image
    rw [ambientFlowChart_zero J p] at h
    exact h
  have hInvR : ∀ᶠ z in 𝓝 p, F (inv z) = z := by
    have h := hs.eventually_right_inverse
    rw [ambientFlowChart_zero J p] at h
    exact h
  have hLift : HasFDerivAt (fun v => finiteAcousticAmbientLift g (F v)) D (inv p) := by
    rw [hInv0]
    exact hasFDerivAt_lift_centeredChart hp hd
  have h := (hLift.comp p hInv).congr_of_eventuallyEq
    (hInvR.mono fun z hz => congrArg (finiteAcousticAmbientLift g) hz.symm)
  rw [ContinuousLinearMap.comp_id] at h
  simpa [D, flowLetters, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, add_assoc]
    using h

private theorem contDiffOn_flowCoeff (J : ℝ) (j : Letter) (n : ℕ∞ω) :
    ContDiffOn ℝ n (fun p : E => finiteAcousticFlowCoeff J p j) {p | p.2 ≠ 0} := by
  cases j with
  | inl i =>
    exact contDiffOn_const
  | inr i =>
    have hnorm : ContDiff ℝ n (fun p : E => ‖p.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_snd
    have hscale : ContDiffOn ℝ n (fun p : E => J / ‖p.2‖ ^ 2) {p | p.2 ≠ 0} :=
      contDiffOn_const.div hnorm.contDiffOn
        (fun p (hp : p.2 ≠ 0) => pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
    have hcoord (k : Fin 3) : ContDiff ℝ n (fun p : E => p.2 k) :=
      (spaceCoord k).contDiff
    exact hscale.smul (((hcoord i).smul contDiff_const).sub
      ((hcoord (i + 1)).smul contDiff_const)).contDiffOn

/-- Continuous uniform-norm word derivatives give ordinary spatial derivatives
of the same order on the lifted phase coordinates and the punctured sphere ambient space. -/
theorem contDiffOn_finiteAcousticAmbientLift_of_words {J : ℝ} (hJ : J ≠ 0)
    {r : ℕ} (G : List Letter → C(X, Y))
    (hG : ∀ w : List Letter, w.length < r → ∀ j : Letter,
      HasDerivAt (fun t => (G w).comp (finiteAcousticTangentialFlow J j t)) (G (j :: w)) 0) :
    ContDiffOn ℝ r (finiteAcousticAmbientLift (G [])) {p : E | p.2 ≠ 0} := by
  suffices h : ∀ (n : ℕ) (w : List Letter), w.length + n ≤ r →
      ContDiffOn ℝ n (finiteAcousticAmbientLift (G w)) {p : E | p.2 ≠ 0} by
    exact h r [] (by simp)
  intro n
  induction n with
  | zero =>
    intro w _
    apply contDiffOn_zero.mpr
    intro p hp
    exact ((G w).continuous.continuousAt.comp (continuousAt_ambientProjection hp)).continuousWithinAt
  | succ n ih =>
    intro w hw
    have hD (p : E) (hp : p.2 ≠ 0) :=
      hasFDerivAt_finiteAcousticAmbientLift hJ hp (hG w (by omega))
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ambientDomain]
    refine ⟨fun p hp => (hD p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ContDiffOn.sum (s := Finset.univ) (fun j _ =>
      (contDiffOn_flowCoeff J j n).smulRight (ih (j :: w) (by simp; omega)))).congr ?_
    intro p hp
    exact (hD p hp).fderiv

/-- The uniform-norm word identities of the nonlinear Cauchy limit give spatial
regularity on each time slice, including an endpoint of the time interval. -/
theorem contDiffOn_finiteAcousticAmbientLift_cauchy_words {J : ℝ} (hJ : J ≠ 0)
    {r : ℕ} {I : Set ℝ} (G : List Letter → ℝ → C(X, Y))
    (hG : ∀ t ∈ I, ∀ w : List Letter, w.length < r → ∀ (j : Letter) (s : ℝ),
      HasDerivAt (fun u => (G w t).comp (finiteAcousticTangentialFlow J j u))
        ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j s)) s) :
    ∀ t ∈ I, ContDiffOn ℝ r (finiteAcousticAmbientLift (G [] t)) {p : E | p.2 ≠ 0} := by
  intro t ht
  apply contDiffOn_finiteAcousticAmbientLift_of_words hJ (fun w => G w t)
  intro w hw j
  simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using hG t ht w hw j 0

/-- Composing the ambient lift with smooth real angles and a smooth spherical
parameterization gives ordinary chart regularity of the torus–sphere section. -/
theorem contDiffOn_finiteAcoustic_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} {g : C(X, Y)} {U : Set V} {θ : V → ℝ × ℝ} {y : V → UnitSphere}
    (hg : ContDiffOn ℝ r (finiteAcousticAmbientLift g) {p : E | p.2 ≠ 0})
    (hθ : ContDiffOn ℝ r θ U) (hy : ContDiffOn ℝ r (fun z => (y z : Space)) U) :
    ContDiffOn ℝ r (fun z => g ((((θ z).1 : UnitAddCircle), ((θ z).2 : UnitAddCircle)), y z)) U := by
  refine (hg.comp (hθ.prodMk hy) (fun z _ => ?_)).congr (fun z _ =>
    (finiteAcousticAmbientLift_unit g (θ z) (y z)).symm)
  have hn := mem_sphere_zero_iff_norm.mp (y z).property
  exact fun h : (y z : Space) = 0 => by simp [h] at hn

/-- The inverse coordinates of the open hemisphere centered at a unit vector,
obtained by radially projecting the affine tangent plane. -/
@[expose] noncomputable def finiteAcousticHemisphere (y : UnitSphere)
    (v : (ℝ ∙ (y : Space))ᗮ) : UnitSphere :=
  finiteAcousticDirection ((y : Space) + (v : Space))

private theorem hemisphere_affine_ne_zero (y : UnitSphere) (v : (ℝ ∙ (y : Space))ᗮ) :
    (y : Space) + (v : Space) ≠ 0 := by
  have hn := mem_sphere_zero_iff_norm.mp y.property
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  intro h
  have he := congrArg (fun z : Space => ⟪(y : Space), z⟫_ℝ) h
  simp [inner_add_right, hn, hv] at he

private theorem inner_finiteAcousticHemisphere (y : UnitSphere) (v : (ℝ ∙ (y : Space))ᗮ) :
    ⟪(y : Space), (finiteAcousticHemisphere y v : Space)⟫_ℝ = ‖(y : Space) + (v : Space)‖⁻¹ := by
  have hn := mem_sphere_zero_iff_norm.mp y.property
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  rw [finiteAcousticHemisphere, finiteAcousticDirection_coe (hemisphere_affine_ne_zero y v),
    real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hn, hv,
    one_pow, add_zero, mul_one]

/-- Each point of the open hemisphere has at most one affine tangent coordinate. -/
theorem injective_finiteAcousticHemisphere (y : UnitSphere) :
    Function.Injective (finiteAcousticHemisphere y) := by
  intro v w h
  have he := congrArg (fun u : UnitSphere => ⟪(y : Space), (u : Space)⟫_ℝ) h
  rw [inner_finiteAcousticHemisphere, inner_finiteAcousticHemisphere] at he
  have hc := congrArg (fun u : UnitSphere => (u : Space)) h
  change (finiteAcousticDirection ((y : Space) + (v : Space)) : Space) =
    (finiteAcousticDirection ((y : Space) + (w : Space)) : Space) at hc
  rw [finiteAcousticDirection_coe (hemisphere_affine_ne_zero y v),
    finiteAcousticDirection_coe (hemisphere_affine_ne_zero y w), ← he] at hc
  have hne := norm_ne_zero_iff.mpr (hemisphere_affine_ne_zero y v)
  have hh := congrArg (fun u : Space => ‖(y : Space) + (v : Space)‖ • u) hc
  simp only [smul_smul, mul_inv_cancel₀ hne, one_smul] at hh
  exact Subtype.ext (add_left_cancel hh)

/-- The affine tangent coordinates based at any unit vector cover its entire open hemisphere. -/
theorem range_finiteAcousticHemisphere (y : UnitSphere) :
    Set.range (finiteAcousticHemisphere y) =
      ({u : UnitSphere | 0 < ⟪(y : Space), (u : Space)⟫_ℝ} : Set UnitSphere) := by
  apply Set.ext
  intro u
  change (∃ v, finiteAcousticHemisphere y v = u) ↔ 0 < ⟪(y : Space), (u : Space)⟫_ℝ
  constructor
  · rintro ⟨v, rfl⟩
    rw [inner_finiteAcousticHemisphere]
    exact inv_pos.mpr (norm_pos_iff.mpr (hemisphere_affine_ne_zero y v))
  · intro hu
    let c := ⟪(y : Space), (u : Space)⟫_ℝ
    have hc : 0 < c := hu
    have hn := mem_sphere_zero_iff_norm.mp y.property
    let v : (ℝ ∙ (y : Space))ᗮ := ⟨c⁻¹ • (u : Space) - (y : Space), by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hc.ne')⟩
    have hsum : (y : Space) + (v : Space) = c⁻¹ • (u : Space) := by
      change (y : Space) + (c⁻¹ • (u : Space) - (y : Space)) = _
      abel
    have hu' : (u : Space) ≠ 0 := by
      intro h
      simp [c, h] at hc
    exact ⟨v, by
      rw [finiteAcousticHemisphere, hsum, finiteAcousticDirection_smul (inv_pos.mpr hc) hu',
        finiteAcousticDirection_eq]⟩

/-- Ordinary spatial derivatives on real phase coordinates and the open hemisphere
chart centered at any unit vector. -/
theorem contDiff_finiteAcoustic_hemisphere {r : ℕ} {g : C(X, Y)}
    (hg : ContDiffOn ℝ r (finiteAcousticAmbientLift g) {p : E | p.2 ≠ 0}) (y : UnitSphere) :
    ContDiff ℝ r (fun p : (ℝ × ℝ) × (ℝ ∙ (y : Space))ᗮ =>
      g (((p.1.1 : UnitAddCircle), (p.1.2 : UnitAddCircle)), finiteAcousticHemisphere y p.2)) := by
  rw [← contDiffOn_univ]
  have hθ : ContDiffOn ℝ r (fun p : (ℝ × ℝ) × (ℝ ∙ (y : Space))ᗮ => p.1) univ :=
    contDiff_fst.contDiffOn
  have ha : ContDiff ℝ r (fun p : (ℝ × ℝ) × (ℝ ∙ (y : Space))ᗮ =>
      (y : Space) + (p.2 : Space)) :=
    contDiff_const.add (((ℝ ∙ (y : Space))ᗮ.subtypeL.contDiff).comp contDiff_snd)
  exact hg.comp (hθ.prodMk ha.contDiffOn) (fun p _ => hemisphere_affine_ne_zero y p.2)

end NLW
