module

public import NLW.Acoustic.LogFacePathClass
public import NLW.Acoustic.LogFaceFiniteClass
public import NLW.Acoustic.GraphJoinTransportField
public import NLW.Acoustic.LogFaceMeasureIdentification
import NLW.Scalar.HighMagnitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Ray coordinates and intertwining on the logarithmic face

Steps 1 and 2 of the proof of Proposition 8.1, and Corollary 7.2.

`NLW.Acoustic.LogFacePathClass` and `NLW.Acoustic.LogFaceFiniteClass` assume a
`C¹` intertwining map `Φ : (Fin 11 → ℝ) → TorusRayPhase Space` from the
11-dimensional carrier ray coordinates of `LogFaceMeasureIdentification` to
the torus ray coordinates of `torusBandPathGeometry`, satisfying
`fderiv ℝ Φ r (A r w).1 = Z (Φ r) w`.

This module constructs `Φ` and proves the intertwining identity for the actual
limiting joined-graph symbols (`graphJoinLimitMagnitude`,
`graphJoinLimitMomentum`):

* `logFaceRayToResolved` and `logFaceResolvedToRay`: mutually inverse
  continuous linear maps identifying `Fin 11 → ℝ` with `ResolvedRayPhase Space`
  and agreeing with `graphJoinCarrierChart` on `graphJoinRayCoordinates`.
* `logFaceRayToTorus`: the coordinate change `Φ` restoring the covector of
  metric magnitude `r 10` via `highRayWithMagnitude` and `resolvedRayBlowDown`.
* `logFaceRayField`: the controlled affine field in `Fin 11 → ℝ` whose phase,
  position, and direction velocities match `graphJoinCarrierTransport` and
  whose magnitude coordinate obeys the multiplicative rate law
  `r 10' = ((δ + e) * w) * r 10`.
* `fderiv_logFaceRayToTorus_logFaceRayField`: the exact intertwining identity
  `hZ` at every point with positive magnitude and positive homogeneous symbol.
* `logFace_class_of_graphJoin_torusBandPathGeometry`: applies
  `logFace_class_of_torusBandPathGeometry_of_fixedSign` with `hΦ` and `hZ`
  discharged for the joined-graph field.
* `finiteMagnitudeVelocityDefect_logFaceRayToTorus_of_eq_proj` and
  `finiteMagnitudeVelocityDefect_graphJoinCompactRayField`: explicit formula
  for `finiteMagnitudeVelocityDefect` at finite magnitude when slot `10`
  carries a different velocity (in particular, the compactified carrier field
  `graphJoinCompactRayField`).
* `logFaceCompactToTorus` and `finiteMagnitudeVelocityDefect_logFaceCompactToTorus`:
  for the compactified coordinate `u ∈ (0, 1)`, uncompactifying slot `10` by
  `u ↦ u / (1 - u)` yields zero velocity defect for `graphJoinCompactRayField`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology NNReal

namespace NLW

section Coordinates

/-- Position coordinates `(r 4, r 5, r 6)` extracted from carrier ray coordinates. -/
@[expose] def logFaceRayPosCLM : (Fin 11 → ℝ) →L[ℝ] Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      ContinuousLinearMap.proj (R := ℝ) ⟨i.val + 4, by omega⟩)

/-- Direction coordinates `(r 7, r 8, r 9)` extracted from carrier ray coordinates. -/
@[expose] def logFaceRayDirCLM : (Fin 11 → ℝ) →L[ℝ] Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      ContinuousLinearMap.proj (R := ℝ) ⟨i.val + 7, by omega⟩)

/-- Phase coordinates `((r 1, r 0), (r 3, r 2))` matching `graphJoinChartPhase`. -/
@[expose] def logFaceRayPhaseCLM : (Fin 11 → ℝ) →L[ℝ] TorusPhase :=
  ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 11)).prod
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 11))).prod
  ((ContinuousLinearMap.proj (R := ℝ) (3 : Fin 11)).prod
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 11)))

/-- Continuous linear map from the 11 carrier ray coordinates to
`ResolvedRayPhase Space = TorusPhase × Space × ℝ × Space`. -/
@[expose] def logFaceRayToResolved : (Fin 11 → ℝ) →L[ℝ] ResolvedRayPhase Space :=
  logFaceRayPhaseCLM.prod (logFaceRayPosCLM.prod
    ((ContinuousLinearMap.proj (R := ℝ) (10 : Fin 11)).prod logFaceRayDirCLM))

/-- Inverse continuous linear map from `ResolvedRayPhase Space` to `Fin 11 → ℝ`. -/
@[expose] def logFaceResolvedToRay : ResolvedRayPhase Space →L[ℝ] (Fin 11 → ℝ) :=
  let ph := ContinuousLinearMap.fst ℝ TorusPhase (Space × ℝ × Space)
  let rest := ContinuousLinearMap.snd ℝ TorusPhase (Space × ℝ × Space)
  let pos := (ContinuousLinearMap.fst ℝ Space (ℝ × Space)).comp rest
  let ru := (ContinuousLinearMap.snd ℝ Space (ℝ × Space)).comp rest
  let mag := (ContinuousLinearMap.fst ℝ ℝ Space).comp ru
  let dir := (ContinuousLinearMap.snd ℝ ℝ Space).comp ru
  ContinuousLinearMap.pi fun i : Fin 11 ↦
    match i with
    | ⟨0, _⟩ => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp ph)
    | ⟨1, _⟩ => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp ph)
    | ⟨2, _⟩ => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp ph)
    | ⟨3, _⟩ => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp ph)
    | ⟨4, _⟩ => (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).comp pos
    | ⟨5, _⟩ => (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).comp pos
    | ⟨6, _⟩ => (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).comp pos
    | ⟨7, _⟩ => (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).comp dir
    | ⟨8, _⟩ => (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).comp dir
    | ⟨9, _⟩ => (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).comp dir
    | ⟨10, _⟩ => mag

theorem logFaceRayToResolved_resolvedToRay (q : ResolvedRayPhase Space) :
    logFaceRayToResolved (logFaceResolvedToRay q) = q := by
  refine Prod.ext (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)) (Prod.ext ?_ (Prod.ext rfl ?_))
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl

theorem logFaceResolvedToRay_rayToResolved (r : Fin 11 → ℝ) :
    logFaceResolvedToRay (logFaceRayToResolved r) = r := by
  funext i; fin_cases i <;> rfl

/-- On carrier points, `logFaceRayToResolved ∘ graphJoinRayCoordinates κ` recovers
the chart phase, position, magnitude slot `κ w`, and normalized direction. -/
theorem logFaceRayToResolved_graphJoinRayCoordinates
    (κ : WeylTestAmbient → ℝ) (w : WeylTestAmbient) :
    logFaceRayToResolved (graphJoinRayCoordinates κ w) =
      (graphJoinChartPhase w.1, w.2.1, κ w, ‖w.2.2.1‖⁻¹ • w.2.2.1) := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl

/-- For unit-direction carrier points, `logFaceRayToResolved` agrees with
`graphJoinCarrierChart` when the magnitude slot holds `w.2.2.2.2`. -/
theorem logFaceRayToResolved_eq_carrierChart {w : WeylTestAmbient} (hu : ‖w.2.2.1‖ = 1) :
    logFaceRayToResolved (graphJoinRayCoordinates (fun z ↦ z.2.2.2.2) w) =
      graphJoinCarrierChart w := by
  rw [logFaceRayToResolved_graphJoinRayCoordinates, hu, inv_one, one_smul,
    graphJoinCarrierChart_apply]

/-- The coordinate change `Φ` from 11-dimensional carrier ray coordinates to torus
ray coordinates `TorusRayPhase Space`, restoring the covector of metric magnitude
`r 10` via `highRayWithMagnitude` and `resolvedRayBlowDown`. -/
@[expose] def logFaceRayToTorus (k : TorusRayPhase Space → ℝ)
    (r : Fin 11 → ℝ) : TorusRayPhase Space :=
  let q := logFaceRayToResolved r
  resolvedRayBlowDown (highRayWithMagnitude k q (r 10))

theorem logFaceRayToTorus_apply (k : TorusRayPhase Space → ℝ) (r : Fin 11 → ℝ) :
    logFaceRayToTorus k r =
      let q := logFaceRayToResolved r
      (q.1, q.2.1, (r 10 / k (resolvedRayUnit q)) • q.2.2.2) := rfl

theorem logFaceRayToTorus_magnitude {k : TorusRayPhase Space → ℝ} {r : Fin 11 → ℝ}
    (hkh : torus_ray_pos_homogeneous k)
    (hp : 0 < k (resolvedRayUnit (logFaceRayToResolved r))) (hl : 0 < r 10) :
    k (logFaceRayToTorus k r) = r 10 :=
  high_ray_withMagnitude_magnitude hkh hp hl

theorem contDiffAt_logFaceRayToTorus {n : ℕ∞ω} {k : TorusRayPhase Space → ℝ}
    {r : Fin 11 → ℝ}
    (hk : ContDiffAt ℝ n k (resolvedRayUnit (logFaceRayToResolved r)))
    (hne : k (resolvedRayUnit (logFaceRayToResolved r)) ≠ 0) :
    ContDiffAt ℝ n (logFaceRayToTorus k) r := by
  have hq : ContDiffAt ℝ n logFaceRayToResolved r := logFaceRayToResolved.contDiff.contDiffAt
  have hr10 : ContDiffAt ℝ n (fun x : Fin 11 → ℝ ↦ x 10) r :=
    (ContinuousLinearMap.proj (R := ℝ) (10 : Fin 11) : (Fin 11 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  have hunit : ContDiffAt ℝ n (fun x : Fin 11 → ℝ ↦
      resolvedRayUnit (logFaceRayToResolved x)) r :=
    ((resolvedRayUnit (E := Space)).comp logFaceRayToResolved).contDiff.contDiffAt
  have hrad : ContDiffAt ℝ n (fun x : Fin 11 → ℝ ↦
      x 10 / k (resolvedRayUnit (logFaceRayToResolved x))) r :=
    hr10.div (hk.comp r hunit) hne
  exact hq.fst.prodMk (hq.snd.fst.prodMk (hrad.smul hq.snd.snd.snd))

theorem differentiableAt_logFaceRayToTorus {k : TorusRayPhase Space → ℝ}
    {r : Fin 11 → ℝ}
    (hk : DifferentiableAt ℝ k (resolvedRayUnit (logFaceRayToResolved r)))
    (hne : k (resolvedRayUnit (logFaceRayToResolved r)) ≠ 0) :
    DifferentiableAt ℝ (logFaceRayToTorus k) r := by
  have hq : DifferentiableAt ℝ logFaceRayToResolved r := logFaceRayToResolved.differentiableAt
  have hr10 : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦ x 10) r :=
    (ContinuousLinearMap.proj (R := ℝ) (10 : Fin 11) : (Fin 11 → ℝ) →L[ℝ] ℝ).differentiableAt
  have hunit : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦
      resolvedRayUnit (logFaceRayToResolved x)) r :=
    ((resolvedRayUnit (E := Space)).comp logFaceRayToResolved).differentiableAt
  have hden : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦
      k (resolvedRayUnit (logFaceRayToResolved x))) r :=
    DifferentiableAt.comp r hk hunit
  have hrad : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦
      x 10 / k (resolvedRayUnit (logFaceRayToResolved x))) r := by
    rw [show (fun x : Fin 11 → ℝ ↦ x 10 / k (resolvedRayUnit (logFaceRayToResolved x))) =
        (fun x ↦ x 10) * (fun x ↦ (k (resolvedRayUnit (logFaceRayToResolved x)))⁻¹) by
      funext x
      simp only [Pi.mul_apply, div_eq_mul_inv]]
    exact hr10.mul (hden.inv hne)
  exact hq.fst.prodMk (hq.snd.fst.prodMk (hrad.smul hq.snd.snd.snd))

/-- Uncompactifying coordinate change from `(phase, position, u, direction)` with
`u ∈ (0, 1)` to torus ray coordinates via `k = u / (1 - u)`. -/
@[expose] def logFaceCompactToTorus (k : TorusRayPhase Space → ℝ)
    (r : Fin 11 → ℝ) : TorusRayPhase Space :=
  logFaceRayToTorus k (Function.update r 10 (r 10 / (1 - r 10)))

theorem logFaceCompactToTorus_apply (k : TorusRayPhase Space → ℝ) (r : Fin 11 → ℝ) :
    logFaceCompactToTorus k r =
      let q := logFaceRayToResolved r
      (q.1, q.2.1, ((r 10 / (1 - r 10)) / k (resolvedRayUnit q)) • q.2.2.2) := by
  have hupd : logFaceRayToResolved (Function.update r 10 (r 10 / (1 - r 10))) =
      ((logFaceRayToResolved r).1, (logFaceRayToResolved r).2.1,
        r 10 / (1 - r 10), (logFaceRayToResolved r).2.2.2) := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [logFaceRayToResolved, logFaceRayPhaseCLM]
    · simp [logFaceRayToResolved, logFaceRayPhaseCLM]
    · simp [logFaceRayToResolved, logFaceRayPhaseCLM]
    · simp [logFaceRayToResolved, logFaceRayPhaseCLM]
    · ext i; fin_cases i <;> simp [logFaceRayToResolved, logFaceRayPosCLM]
    · simp [logFaceRayToResolved]
    · ext i; fin_cases i <;> simp [logFaceRayToResolved, logFaceRayDirCLM]
  simp only [logFaceCompactToTorus, logFaceRayToTorus_apply, hupd,
    Function.update_self, resolvedRayUnit]
  rfl

theorem differentiableAt_logFaceCompactToTorus {k : TorusRayPhase Space → ℝ}
    {r : Fin 11 → ℝ}
    (hk : DifferentiableAt ℝ k (resolvedRayUnit (logFaceRayToResolved r)))
    (hne : k (resolvedRayUnit (logFaceRayToResolved r)) ≠ 0) (hu : r 10 < 1) :
    DifferentiableAt ℝ (logFaceCompactToTorus k) r := by
  have hq : DifferentiableAt ℝ logFaceRayToResolved r := logFaceRayToResolved.differentiableAt
  have hr10 : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦ x 10) r :=
    (ContinuousLinearMap.proj (R := ℝ) (10 : Fin 11) : (Fin 11 → ℝ) →L[ℝ] ℝ).differentiableAt
  have hunc : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦ x 10 / (1 - x 10)) r := by
    rw [show (fun x : Fin 11 → ℝ ↦ x 10 / (1 - x 10)) =
        (fun x ↦ x 10) * (fun x ↦ (1 - x 10)⁻¹) by
      funext x
      simp only [Pi.mul_apply, div_eq_mul_inv]]
    exact hr10.mul ((hr10.const_sub 1).inv (sub_pos.mpr hu).ne')
  have hunit : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦
      resolvedRayUnit (logFaceRayToResolved x)) r :=
    ((resolvedRayUnit (E := Space)).comp logFaceRayToResolved).differentiableAt
  have hden : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦
      k (resolvedRayUnit (logFaceRayToResolved x))) r :=
    DifferentiableAt.comp r hk hunit
  have hrad : DifferentiableAt ℝ (fun x : Fin 11 → ℝ ↦
      (x 10 / (1 - x 10)) / k (resolvedRayUnit (logFaceRayToResolved x))) r := by
    rw [show (fun x : Fin 11 → ℝ ↦
        (x 10 / (1 - x 10)) / k (resolvedRayUnit (logFaceRayToResolved x))) =
        (fun x ↦ x 10 / (1 - x 10)) *
          (fun x ↦ (k (resolvedRayUnit (logFaceRayToResolved x)))⁻¹) by
      funext x
      simp only [Pi.mul_apply, div_eq_mul_inv]]
    exact hunc.mul (hden.inv hne)
  have hfun : logFaceCompactToTorus k = fun x : Fin 11 → ℝ ↦
      let q := logFaceRayToResolved x
      (q.1, q.2.1, ((x 10 / (1 - x 10)) / k (resolvedRayUnit q)) • q.2.2.2) :=
    funext (logFaceCompactToTorus_apply k)
  rw [hfun]
  exact hq.fst.prodMk (hq.snd.fst.prodMk (hrad.smul hq.snd.snd.snd))

end Coordinates

section Fields

/-- The controlled affine field in 11-dimensional ray coordinates for the rescaled
magnitude `l = r 10` on the logarithmic face at infinite magnitude: its phase,
position, and unit-direction velocities are those of `resolvedRayVelocity` (hence
of `graphJoinCarrierTransport`), its magnitude velocity is `((δ + e) * v) * r 10`,
and its action velocity is `(2 * c + e) * v`. -/
@[expose] def logFaceRayField (k m : TorusRayPhase Space → ℝ)
    (Ω : ℝ × ℝ) (δ c : ℝ) (r : Fin 11 → ℝ) : ℝ →ᵃ[ℝ] ((Fin 11 → ℝ) × ℝ) :=
  let q := logFaceRayToResolved r
  let W := resolvedRayVelocity k m Ω δ q
  let e := resolvedRayError k m Ω q
  AffineMap.lineMap
    (logFaceResolvedToRay ((W 0).1, (W 0).2.1, 0, (W 0).2.2.2), 0)
    (logFaceResolvedToRay ((W 1).1, (W 1).2.1, (δ + e) * r 10, (W 1).2.2.2), 2 * c + e)

theorem logFaceRayField_apply (k m : TorusRayPhase Space → ℝ)
    (Ω : ℝ × ℝ) (δ c : ℝ) (r : Fin 11 → ℝ) (v : ℝ) :
    logFaceRayField k m Ω δ c r v =
      let q := logFaceRayToResolved r
      let W := resolvedRayVelocity k m Ω δ q v
      let e := resolvedRayError k m Ω q
      (logFaceResolvedToRay (W.1, W.2.1, ((δ + e) * v) * r 10, W.2.2.2),
        (2 * c + e) * v) := by
  let q := logFaceRayToResolved r
  let W := resolvedRayVelocity k m Ω δ q
  have hW : W v = (1 - v) • W 0 + v • W 1 := by
    have h := W.apply_lineMap (0 : ℝ) 1 v
    simpa only [AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_module,
      mul_zero, zero_add, mul_one] using h
  dsimp only [logFaceRayField]
  rw [AffineMap.lineMap_apply_module]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
  rw [Prod.mk.injEq]
  refine ⟨?_, by ring⟩
  rw [← map_smul, ← map_smul, ← map_add]
  apply congrArg logFaceResolvedToRay
  change _ = ((W v).1, (W v).2.1, _, (W v).2.2.2)
  rw [hW]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.mk_add_mk,
    Prod.smul_mk, smul_eq_mul]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) rfl))

theorem logFaceRayField_magnitude (k m : TorusRayPhase Space → ℝ)
    (Ω : ℝ × ℝ) (δ c : ℝ) (r : Fin 11 → ℝ) (v : ℝ) :
    (logFaceRayField k m Ω δ c r v).1 10 =
      r 10 * ((δ + resolvedRayError k m Ω (logFaceRayToResolved r)) * v) := by
  rw [logFaceRayField_apply]
  change ((δ + resolvedRayError k m Ω (logFaceRayToResolved r)) * v) * r 10 = _
  ring

theorem logFaceRayField_action (k m : TorusRayPhase Space → ℝ)
    (Ω : ℝ × ℝ) (δ c : ℝ) (r : Fin 11 → ℝ) (v : ℝ) :
    (logFaceRayField k m Ω δ c r v).2 =
      (2 * c + resolvedRayError k m Ω (logFaceRayToResolved r)) * v := by
  rw [logFaceRayField_apply]

/-- Intertwining identity `hZ` for `logFaceRayToTorus` and `logFaceRayField` (steps 1 and 2 of the
proof of Proposition 8.1, Corollary 7.2). -/
theorem fderiv_logFaceRayToTorus_logFaceRayField
    {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ) (δ c v : ℝ)
    {r : Fin 11 → ℝ}
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : DifferentiableAt ℝ k (resolvedRayUnit (logFaceRayToResolved r)))
    (hm : DifferentiableAt ℝ m (resolvedRayUnit (logFaceRayToResolved r)))
    (hp : 0 < k (resolvedRayUnit (logFaceRayToResolved r)))
    (hl : 0 < r 10) :
    fderiv ℝ (logFaceRayToTorus k) r (logFaceRayField k m Ω δ c r v).1 =
      torusRayVelocity k m Ω δ (logFaceRayToTorus k r) v := by
  let u : Fin 11 → ℝ := (logFaceRayField k m Ω δ c r v).1
  let p : ℝ → (Fin 11 → ℝ) := fun t ↦ r + t • u
  let q := logFaceRayToResolved r
  let W := resolvedRayVelocity k m Ω δ q v
  let e := resolvedRayError k m Ω q
  let x₀ : ℝ → ResolvedRayPhase Space := fun t ↦
    ((logFaceRayToResolved (p t)).1, (logFaceRayToResolved (p t)).2.1,
      (0 : ℝ), (logFaceRayToResolved (p t)).2.2.2)
  let l : ℝ → ℝ := fun t ↦ p t 10
  have hp0 : p 0 = r := by simp [p]
  have hres0 : resolvedRayUnit (x₀ 0) = resolvedRayUnit q := by
    simp only [x₀, hp0, q]
    rfl
  have hpd : HasDerivAt p u 0 := by
    simpa only [p, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add r
  have hx_d : HasDerivAt (fun t ↦ logFaceRayToResolved (p t))
      (logFaceRayToResolved u) 0 :=
    logFaceRayToResolved.hasFDerivAt.comp_hasDerivAt 0 hpd
  have hu_res : logFaceRayToResolved u =
      (W.1, W.2.1, ((δ + e) * v) * r 10, W.2.2.2) := by
    dsimp only [u]
    rw [logFaceRayField_apply, logFaceRayToResolved_resolvedToRay]
  rw [hu_res] at hx_d
  have hx₀_d : HasDerivAt x₀ (highCompactRayVelocity k m Ω δ (x₀ 0) v) 0 := by
    have hphase := hx_d.hasFDerivAt.fst.hasDerivAt
    have hbase := hx_d.hasFDerivAt.snd.fst.hasDerivAt
    have hdir := hx_d.hasFDerivAt.snd.snd.snd.hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hphase hbase hdir
    have hvel : highCompactRayVelocity k m Ω δ (x₀ 0) v = (W.1, W.2.1, 0, W.2.2.2) := by
      have hr0 : highCompactRadius (x₀ 0) = 0 := rfl
      have hu0 : (x₀ 0).2.2.2 = q.2.2.2 := by simp [x₀, hp0, q]
      unfold highCompactRayVelocity
      rw [hr0]
      dsimp only
      rw [zero_mul, zero_mul, zero_mul]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
      · change (resolvedRaySplit (x₀ 0) (torusRayVelocity k m Ω δ (resolvedRayUnit (x₀ 0)) v)).1 =
          (resolvedRaySplit q (torusRayVelocity k m Ω δ (resolvedRayUnit q) v)).1
        rw [hres0]; rfl
      · change (resolvedRaySplit (x₀ 0) (torusRayVelocity k m Ω δ (resolvedRayUnit (x₀ 0)) v)).2.1 =
          (resolvedRaySplit q (torusRayVelocity k m Ω δ (resolvedRayUnit q) v)).2.1
        rw [hres0]; rfl
      · change (resolvedRaySplit (x₀ 0)
            (torusRayVelocity k m Ω δ (resolvedRayUnit (x₀ 0)) v)).2.2.2 =
          (resolvedRaySplit q (torusRayVelocity k m Ω δ (resolvedRayUnit q) v)).2.2.2
        rw [resolved_raySplit_apply, resolved_raySplit_apply, hres0, hu0]
    rw [hvel]
    exact hphase.prodMk (hbase.prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hdir))
  have hl_d : HasDerivAt l (((δ + resolvedRayError k m Ω (x₀ 0)) * v) * l 0) 0 := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (10 : Fin 11) :
      (Fin 11 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hpd
    change HasDerivAt l (u 10) 0 at h
    have hu10 : u 10 = ((δ + resolvedRayError k m Ω (x₀ 0)) * v) * l 0 := by
      change (logFaceRayField k m Ω δ c r v).1 10 = _
      rw [logFaceRayField_magnitude]
      change r 10 * ((δ + torusRayError k m Ω (resolvedRayUnit q)) * v) =
        ((δ + torusRayError k m Ω (resolvedRayUnit (x₀ 0))) * v) * p 0 10
      rw [hres0, hp0]
      ring
    rwa [hu10] at h
  have hbd := hasDerivAt_high_ray_blowDown hkh hmh
    (hres0.symm ▸ hk) (hres0.symm ▸ hm) (hres0.symm ▸ hp)
    (by simpa [l, hp0] using hl) hx₀_d hl_d
  have heq : (fun t ↦ resolvedRayBlowDown (highRayWithMagnitude k (x₀ t) (l t))) =
      logFaceRayToTorus k ∘ p := rfl
  rw [heq] at hbd
  have hpt0 : resolvedRayBlowDown (highRayWithMagnitude k (x₀ 0) (l 0)) =
      logFaceRayToTorus k r := by
    change resolvedRayBlowDown (highRayWithMagnitude k (x₀ 0) (p 0 10)) = _
    dsimp only [logFaceRayToTorus, x₀, resolvedRayBlowDown, highRayWithMagnitude]
    rw [hp0]
    rfl
  rw [hpt0] at hbd
  have hcomp : HasDerivAt (logFaceRayToTorus k ∘ p)
      (fderiv ℝ (logFaceRayToTorus k) r u) 0 := by
    have hf := (differentiableAt_logFaceRayToTorus hk hp.ne').hasFDerivAt
    rw [← hp0] at hf
    simpa only [hp0] using hf.comp_hasDerivAt 0 hpd
  exact hcomp.unique hbd

section JoinedGraph

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
  {B : P × (TorusPhase × Space) → Space}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The phase, position, and unit-direction velocities of `logFaceRayField` for the
limiting joined-graph symbols equal those of `graphJoinCarrierTransport`. -/
theorem logFaceRayField_resolved_eq_carrierTransport
    (p : P) (Ω : ℝ × ℝ) (δ c v : ℝ) {w : WeylTestAmbient} (κ : WeylTestAmbient → ℝ)
    (hu : ‖w.2.2.1‖ = 1) :
    let q := logFaceRayToResolved (logFaceRayField
      (graphJoinLimitMagnitude b p) (graphJoinLimitMomentum B p) Ω δ c
      (graphJoinRayCoordinates κ w) v).1
    let q' := graphJoinCarrierChart (graphJoinCarrierTransport b B p Ω δ w v)
    q.1 = q'.1 ∧ q.2.1 = q'.2.1 ∧ q.2.2.2 = q'.2.2.2 := by
  intro q q'
  let r₁ := logFaceRayToResolved (graphJoinRayCoordinates κ w)
  let r₂ := graphJoinCarrierChart w
  have hr : resolvedRayUnit r₁ = resolvedRayUnit r₂ := by
    dsimp only [r₁, r₂]
    rw [logFaceRayToResolved_graphJoinRayCoordinates, graphJoinCarrierChart_apply,
      hu, inv_one, one_smul]
    rfl
  have hdir : r₁.2.2.2 = r₂.2.2.2 := by
    dsimp only [r₁, r₂]
    rw [logFaceRayToResolved_graphJoinRayCoordinates, graphJoinCarrierChart_apply,
      hu, inv_one, one_smul]
  dsimp only [q, q']
  rw [logFaceRayField_apply, logFaceRayToResolved_resolvedToRay,
    graphJoinCarrierChart_carrierTransport]
  refine ⟨?_, ?_, ?_⟩
  · change (resolvedRaySplit r₁ (torusRayVelocity (graphJoinLimitMagnitude b p)
        (graphJoinLimitMomentum B p) Ω δ (resolvedRayUnit r₁) v)).1 =
      (resolvedRaySplit r₂ (torusRayVelocity (graphJoinLimitMagnitude b p)
        (graphJoinLimitMomentum B p) Ω δ (resolvedRayUnit r₂) v)).1
    rw [hr]; rfl
  · change (resolvedRaySplit r₁ (torusRayVelocity (graphJoinLimitMagnitude b p)
        (graphJoinLimitMomentum B p) Ω δ (resolvedRayUnit r₁) v)).2.1 =
      (resolvedRaySplit r₂ (torusRayVelocity (graphJoinLimitMagnitude b p)
        (graphJoinLimitMomentum B p) Ω δ (resolvedRayUnit r₂) v)).2.1
    rw [hr]; rfl
  · change (resolvedRaySplit r₁ (torusRayVelocity (graphJoinLimitMagnitude b p)
        (graphJoinLimitMomentum B p) Ω δ (resolvedRayUnit r₁) v)).2.2.2 =
      (resolvedRaySplit r₂ (torusRayVelocity (graphJoinLimitMagnitude b p)
        (graphJoinLimitMomentum B p) Ω δ (resolvedRayUnit r₂) v)).2.2.2
    rw [resolved_raySplit_apply, resolved_raySplit_apply, hr, hdir]

/-- `C¹` regularity of `logFaceRayToTorus` for the limiting joined-graph magnitude
wherever the limiting metric is positive on the direction. -/
theorem contDiffAt_logFaceRayToTorus_graphJoin
    {n : ℕ∞ω} (p : P) (hb : ContDiff ℝ n b) {r : Fin 11 → ℝ}
    (hs : 0 < ⟪b (p, (logFaceRayToResolved r).1, (logFaceRayToResolved r).2.1)
      (logFaceRayToResolved r).2.2.2, (logFaceRayToResolved r).2.2.2⟫_ℝ) :
    ContDiffAt ℝ n (logFaceRayToTorus (graphJoinLimitMagnitude b p)) r := by
  have hb₀ : ContDiff ℝ n (fun u : TorusPhase × Space ↦ b (p, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  exact contDiffAt_logFaceRayToTorus
    (contDiffAt_graph_hamiltonianK hb₀.contDiffAt hs)
    (graph_hamiltonianK_pos hs).ne'

/-- Intertwining identity `hZ` for the actual limiting joined-graph symbols on the logarithmic face
at infinite magnitude (step 2 of the proof of Proposition 8.1 and Corollary 7.2). -/
theorem fderiv_logFaceRayToTorus_graphJoin
    (p : P) (Ω : ℝ × ℝ) (δ c v : ℝ)
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {r : Fin 11 → ℝ}
    (hs : 0 < ⟪b (p, (logFaceRayToResolved r).1, (logFaceRayToResolved r).2.1)
      (logFaceRayToResolved r).2.2.2, (logFaceRayToResolved r).2.2.2⟫_ℝ)
    (hl : 0 < r 10) :
    fderiv ℝ (logFaceRayToTorus (graphJoinLimitMagnitude b p)) r
        (logFaceRayField (graphJoinLimitMagnitude b p) (graphJoinLimitMomentum B p)
          Ω δ c r v).1 =
      torusRayVelocity (graphJoinLimitMagnitude b p) (graphJoinLimitMomentum B p) Ω δ
        (logFaceRayToTorus (graphJoinLimitMagnitude b p) r) v := by
  have hb₀ : ContDiff ℝ 1 (fun u : TorusPhase × Space ↦ b (p, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ 1 (fun u : TorusPhase × Space ↦ B (p, u)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  exact fderiv_logFaceRayToTorus_logFaceRayField Ω δ c v
    (graph_hamiltonianK_pos_homogeneous _)
    (graph_hamiltonianM_pos_homogeneous _)
    ((contDiffAt_graph_hamiltonianK hb₀.contDiffAt hs).differentiableAt one_ne_zero)
    ((contDiffAt_graph_hamiltonianM hB₀.contDiffAt).differentiableAt one_ne_zero)
    (graph_hamiltonianK_pos hs) hl

/-- Class (i) growth from `torusBandPathGeometry` on the logarithmic face at infinite magnitude with
`Φ` and `hZ` discharged for the joined-graph field (step 2 of the proof of Proposition 8.1 and
Corollary 7.2). -/
theorem logFace_class_of_graphJoin_torusBandPathGeometry
    (p : P) (Ω : ℝ × ℝ) (δ c : ℝ)
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {K : Set (Fin 11 → ℝ)} (hK : IsCompact K)
    {S : Set (TorusRayPhase Space)} {Cp M : ℝ}
    (hs : ∀ r ∈ K, 0 < ⟪b (p, (logFaceRayToResolved r).1, (logFaceRayToResolved r).2.1)
      (logFaceRayToResolved r).2.2.2, (logFaceRayToResolved r).2.2.2⟫_ℝ)
    (hΦS : MapsTo (logFaceRayToTorus (graphJoinLimitMagnitude b p)) K S)
    (hCp : ∀ r ∈ K, r 10 ∈ Icc 1 Cp)
    (g : torusBandPathGeometry S (graphJoinLimitMagnitude b p)
      (torusRayVelocity (graphJoinLimitMagnitude b p) (graphJoinLimitMomentum B p) Ω δ) M)
    {L : ℝ≥0} {x : ℝ → (Fin 11 → ℝ)} {w : ℝ → ℝ}
    (hlip : LipschitzWith L x) (hx : MapsTo x univ K) (hw : Measurable w)
    (hd : ∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x
      (logFaceRayField (graphJoinLimitMagnitude b p) (graphJoinLimitMomentum B p)
        Ω δ c (x t) (w t)).1 t)
    (hsign : rayFixedSignAbove
      (graphJoinLimitMagnitude b p ∘
        fun t ↦ logFaceRayToTorus (graphJoinLimitMagnitude b p) (x t)) w M) :
    0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop :=
  logFace_class_of_torusBandPathGeometry_of_fixedSign (Cp := Cp) hK
    (fun r hr ↦ contDiffAt_logFaceRayToTorus_graphJoin p hb (hs r hr))
    hΦS
    (fun r hr ↦ by
      have hmag := logFaceRayToTorus_magnitude (k := graphJoinLimitMagnitude b p) (r := r)
        (graph_hamiltonianK_pos_homogeneous _)
        (graph_hamiltonianK_pos (hs r hr)) (zero_lt_one.trans_le (hCp r hr).1)
      rw [hmag]
      exact hCp r hr)
    (fun r hr w _ ↦ fderiv_logFaceRayToTorus_graphJoin p Ω δ c w hb hB (hs r hr)
      (zero_lt_one.trans_le (hCp r hr).1))
    g hlip hx hw hd hsign

/-- The compactified carrier transport field written directly in the 11 ray
coordinates: `graphJoinCarrierTransport` conjugated by `logFaceRayToResolved`
and `logFaceResolvedToRay`. -/
@[expose] def graphJoinCompactRayField
    (b : P × (TorusPhase × Space) → Space →L[ℝ] Space)
    (B : P × (TorusPhase × Space) → Space) (p : P) (Ω : ℝ × ℝ) (δ c : ℝ)
    (r : Fin 11 → ℝ) : ℝ →ᵃ[ℝ] ((Fin 11 → ℝ) × ℝ) :=
  let e := resolvedRayError (graphJoinLimitMagnitude b p)
    (graphJoinLimitMomentum B p) Ω (logFaceRayToResolved r)
  AffineMap.lineMap
    (logFaceResolvedToRay (highCompactRayVelocity (graphJoinLimitMagnitude b p)
      (graphJoinLimitMomentum B p) Ω δ (logFaceRayToResolved r) 0), 0)
    (logFaceResolvedToRay (highCompactRayVelocity (graphJoinLimitMagnitude b p)
      (graphJoinLimitMomentum B p) Ω δ (logFaceRayToResolved r) 1), 2 * c + e)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem graphJoinCompactRayField_apply (p : P) (Ω : ℝ × ℝ) (δ c : ℝ)
    (r : Fin 11 → ℝ) (v : ℝ) :
    graphJoinCompactRayField b B p Ω δ c r v =
      (logFaceResolvedToRay (highCompactRayVelocity (graphJoinLimitMagnitude b p)
        (graphJoinLimitMomentum B p) Ω δ (logFaceRayToResolved r) v),
      (2 * c + resolvedRayError (graphJoinLimitMagnitude b p)
        (graphJoinLimitMomentum B p) Ω (logFaceRayToResolved r)) * v) := by
  let k := graphJoinLimitMagnitude b p
  let m := graphJoinLimitMomentum B p
  let q := logFaceRayToResolved r
  let W := resolvedRayVelocity k m Ω δ q
  have hW : W v = (1 - v) • W 0 + v • W 1 := by
    have h := W.apply_lineMap (0 : ℝ) 1 v
    simpa only [AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_module,
      mul_zero, zero_add, mul_one] using h
  dsimp only [graphJoinCompactRayField]
  rw [AffineMap.lineMap_apply_module]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
  rw [Prod.mk.injEq]
  refine ⟨?_, by ring⟩
  rw [← map_smul, ← map_smul, ← map_add]
  apply congrArg logFaceResolvedToRay
  unfold highCompactRayVelocity
  dsimp only
  change _ = ((W v).1, (W v).2.1, _, (W v).2.2.2)
  rw [hW]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.mk_add_mk,
    Prod.smul_mk, smul_eq_mul]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) rfl))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- For unit-direction carrier points, `graphJoinCompactRayField` equals the
push-forward of `graphJoinCarrierTransport` into ray coordinates. -/
theorem graphJoinCompactRayField_eq_carrierTransport
    (p : P) (Ω : ℝ × ℝ) (δ c v : ℝ) {w : WeylTestAmbient} (hu : ‖w.2.2.1‖ = 1) :
    (graphJoinCompactRayField b B p Ω δ c
      (graphJoinRayCoordinates (fun z ↦ z.2.2.2.2) w) v).1 =
    logFaceResolvedToRay (graphJoinCarrierChart (graphJoinCarrierTransport b B p Ω δ w v)) := by
  rw [graphJoinCompactRayField_apply, logFaceRayToResolved_eq_carrierChart hu,
    graphJoinCarrierChart_carrierTransport]

end JoinedGraph

end Fields

section Defect

/-- Derivative of `logFaceRayToTorus k` in the magnitude coordinate `r 10`. -/
theorem fderiv_logFaceRayToTorus_single_ten
    {k : TorusRayPhase Space → ℝ} {r : Fin 11 → ℝ}
    (hk : DifferentiableAt ℝ k (resolvedRayUnit (logFaceRayToResolved r)))
    (hne : k (resolvedRayUnit (logFaceRayToResolved r)) ≠ 0) :
    fderiv ℝ (logFaceRayToTorus k) r (Pi.single 10 (1 : ℝ)) =
      (0, 0, (1 / k (resolvedRayUnit (logFaceRayToResolved r))) •
        (logFaceRayToResolved r).2.2.2) := by
  let q := logFaceRayToResolved r
  let H := k (resolvedRayUnit q)
  let p : ℝ → (Fin 11 → ℝ) := fun t ↦ r + t • Pi.single 10 (1 : ℝ)
  have hp0 : p 0 = r := by simp [p]
  have hpd : HasDerivAt p (Pi.single 10 (1 : ℝ)) 0 := by
    simpa only [p, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 10 (1 : ℝ))).const_add r
  have hqeq (t : ℝ) : logFaceRayToResolved (p t) = (q.1, q.2.1, r 10 + t, q.2.2.2) := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [p, q, logFaceRayToResolved, logFaceRayPhaseCLM]
    · simp [p, q, logFaceRayToResolved, logFaceRayPhaseCLM]
    · simp [p, q, logFaceRayToResolved, logFaceRayPhaseCLM]
    · simp [p, q, logFaceRayToResolved, logFaceRayPhaseCLM]
    · ext i; fin_cases i <;> simp [p, q, logFaceRayToResolved, logFaceRayPosCLM]
    · simp [p, logFaceRayToResolved]
    · ext i; fin_cases i <;> simp [p, q, logFaceRayToResolved, logFaceRayDirCLM]
  have hfun : logFaceRayToTorus k ∘ p = fun t : ℝ ↦ (q.1, q.2.1, ((r 10 + t) / H) • q.2.2.2) := by
    funext t
    simp only [Function.comp_apply, logFaceRayToTorus_apply, hqeq, resolvedRayUnit, H]
    have hp10 : p t 10 = r 10 + t := by simp [p]
    rw [hp10]
    rfl
  have hlin : HasDerivAt (fun t : ℝ ↦ (q.1, q.2.1, ((r 10 + t) / H) • q.2.2.2))
      (0, 0, (1 / H) • q.2.2.2) 0 := by
    have hrad : HasDerivAt (fun t : ℝ ↦ (r 10 + t) / H) (1 / H) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (r 10)).div_const H
    exact (hasDerivAt_const (0 : ℝ) q.1).prodMk
      ((hasDerivAt_const (0 : ℝ) q.2.1).prodMk (hrad.smul_const q.2.2.2))
  have hcomp : HasDerivAt (logFaceRayToTorus k ∘ p)
      (fderiv ℝ (logFaceRayToTorus k) r (Pi.single 10 (1 : ℝ))) 0 := by
    have hf := (differentiableAt_logFaceRayToTorus hk hne).hasFDerivAt
    rw [← hp0] at hf
    simpa only [hp0] using hf.comp_hasDerivAt 0 hpd
  rw [hfun] at hcomp
  exact hcomp.unique hlin

/-- Explicit formula for `finiteMagnitudeVelocityDefect` under `logFaceRayToTorus`:
for any affine field `A` matching `logFaceRayField` on coordinates `i ≠ 10`, the
velocity defect is purely radial in the covector slot and proportional to the
difference between `(A r w).1 10` and `((δ + e) * w) * r 10`. -/
theorem finiteMagnitudeVelocityDefect_logFaceRayToTorus_of_eq_proj
    {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ) (δ c w : ℝ)
    {A : (Fin 11 → ℝ) → ℝ →ᵃ[ℝ] ((Fin 11 → ℝ) × ℝ)}
    {r : Fin 11 → ℝ}
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : DifferentiableAt ℝ k (resolvedRayUnit (logFaceRayToResolved r)))
    (hm : DifferentiableAt ℝ m (resolvedRayUnit (logFaceRayToResolved r)))
    (hp : 0 < k (resolvedRayUnit (logFaceRayToResolved r)))
    (hl : 0 < r 10)
    (hproj : ∀ i : Fin 11, i ≠ 10 →
      (A r w).1 i = (logFaceRayField k m Ω δ c r w).1 i) :
    finiteMagnitudeVelocityDefect (logFaceRayToTorus k) A
        (torusRayVelocity k m Ω δ) r w =
      (0, 0, (((A r w).1 10 -
          ((δ + resolvedRayError k m Ω (logFaceRayToResolved r)) * w) * r 10) /
          k (resolvedRayUnit (logFaceRayToResolved r))) •
        (logFaceRayToResolved r).2.2.2) := by
  let q := logFaceRayToResolved r
  let e := resolvedRayError k m Ω q
  let diff := (A r w).1 10 - ((δ + e) * w) * r 10
  have hsplit : (A r w).1 =
      (logFaceRayField k m Ω δ c r w).1 + diff • Pi.single 10 (1 : ℝ) := by
    funext i
    by_cases hi : i = 10
    · subst hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        diff, logFaceRayField_magnitude]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_eq_mul, mul_zero,
        add_zero, hproj i hi]
  unfold finiteMagnitudeVelocityDefect
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul,
    fderiv_logFaceRayToTorus_logFaceRayField Ω δ c w hkh hmh hk hm hp hl,
    fderiv_logFaceRayToTorus_single_ten hk hp.ne',
    add_sub_cancel_left]
  simp only [Prod.smul_mk, smul_zero, smul_smul, mul_one_div, diff, e, q]

/-- Explicit finite-magnitude velocity defect of the compactified carrier field
`graphJoinCompactRayField` under `logFaceRayToTorus`: because slot `10` evolves
by `r 10 * (1 - r 10) * (δ + e) * w` instead of `r 10 * (δ + e) * w`, the defect
is `-(r 10 ^ 2 * (δ + e) * w) / k` in the unit covector direction. -/
theorem finiteMagnitudeVelocityDefect_graphJoinCompactRayField
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space}
    (p : P) (Ω : ℝ × ℝ) (δ c w : ℝ)
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {r : Fin 11 → ℝ}
    (hs : 0 < ⟪b (p, (logFaceRayToResolved r).1, (logFaceRayToResolved r).2.1)
      (logFaceRayToResolved r).2.2.2, (logFaceRayToResolved r).2.2.2⟫_ℝ)
    (hl : 0 < r 10) :
    let k := graphJoinLimitMagnitude b p
    let m := graphJoinLimitMomentum B p
    let q := logFaceRayToResolved r
    finiteMagnitudeVelocityDefect (logFaceRayToTorus k)
        (graphJoinCompactRayField b B p Ω δ c) (torusRayVelocity k m Ω δ) r w =
      (0, 0, (-(r 10 ^ 2 * (δ + resolvedRayError k m Ω q) * w) /
        k (resolvedRayUnit q)) • q.2.2.2) := by
  intro k m q
  have hb₀ : ContDiff ℝ 1 (fun u : TorusPhase × Space ↦ b (p, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ 1 (fun u : TorusPhase × Space ↦ B (p, u)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hproj : ∀ i : Fin 11, i ≠ 10 →
      (graphJoinCompactRayField b B p Ω δ c r w).1 i =
        (logFaceRayField k m Ω δ c r w).1 i := by
    intro i hi
    rw [graphJoinCompactRayField_apply, logFaceRayField_apply]
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hi
  rw [finiteMagnitudeVelocityDefect_logFaceRayToTorus_of_eq_proj (k := k) (m := m) Ω δ c w
    (graph_hamiltonianK_pos_homogeneous _)
    (graph_hamiltonianM_pos_homogeneous _)
    ((contDiffAt_graph_hamiltonianK hb₀.contDiffAt hs).differentiableAt one_ne_zero)
    ((contDiffAt_graph_hamiltonianM hB₀.contDiffAt).differentiableAt one_ne_zero)
    (graph_hamiltonianK_pos hs) hl hproj]
  have h10 : (graphJoinCompactRayField b B p Ω δ c r w).1 10 =
      r 10 * (1 - r 10) * (δ + resolvedRayError k m Ω q) * w := by
    rw [graphJoinCompactRayField_apply]
    rfl
  rw [h10]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (_ • q.2.2.2) = (_ • q.2.2.2)
  congr 1
  ring

/-- On the finite-magnitude region `0 < r 10 < 1`, the uncompactifying coordinate
change `logFaceCompactToTorus` intertwines `graphJoinCompactRayField` with
`torusRayVelocity` with zero velocity defect. -/
theorem finiteMagnitudeVelocityDefect_logFaceCompactToTorus
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space}
    (p : P) (Ω : ℝ × ℝ) (δ c w : ℝ)
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {r : Fin 11 → ℝ}
    (hs : 0 < ⟪b (p, (logFaceRayToResolved r).1, (logFaceRayToResolved r).2.1)
      (logFaceRayToResolved r).2.2.2, (logFaceRayToResolved r).2.2.2⟫_ℝ)
    (hlo : 0 < r 10) (hhi : r 10 < 1) :
    let k := graphJoinLimitMagnitude b p
    let m := graphJoinLimitMomentum B p
    finiteMagnitudeVelocityDefect (logFaceCompactToTorus k)
      (graphJoinCompactRayField b B p Ω δ c) (torusRayVelocity k m Ω δ) r w = 0 := by
  intro k m
  have hb₀ : ContDiff ℝ 1 (fun u : TorusPhase × Space ↦ b (p, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ 1 (fun u : TorusPhase × Space ↦ B (p, u)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hkh : torus_ray_pos_homogeneous k := graph_hamiltonianK_pos_homogeneous _
  have hmh : torus_ray_pos_homogeneous m := graph_hamiltonianM_pos_homogeneous _
  have hk : DifferentiableAt ℝ k (resolvedRayUnit (logFaceRayToResolved r)) :=
    (contDiffAt_graph_hamiltonianK (b := fun u : TorusPhase × Space ↦ b (p, u))
      hb₀.contDiffAt hs).differentiableAt one_ne_zero
  have hm : DifferentiableAt ℝ m (resolvedRayUnit (logFaceRayToResolved r)) :=
    (contDiffAt_graph_hamiltonianM (B := fun u : TorusPhase × Space ↦ B (p, u))
      hB₀.contDiffAt).differentiableAt one_ne_zero
  have hp : 0 < k (resolvedRayUnit (logFaceRayToResolved r)) :=
    graph_hamiltonianK_pos (b := fun u : TorusPhase × Space ↦ b (p, u)) hs
  let u : Fin 11 → ℝ := (graphJoinCompactRayField b B p Ω δ c r w).1
  let pt : ℝ → (Fin 11 → ℝ) := fun t ↦ r + t • u
  let q := logFaceRayToResolved r
  let x₀ : ℝ → ResolvedRayPhase Space := fun t ↦
    ((logFaceRayToResolved (pt t)).1, (logFaceRayToResolved (pt t)).2.1,
      (0 : ℝ), (logFaceRayToResolved (pt t)).2.2.2)
  let l : ℝ → ℝ := fun t ↦ pt t 10 / (1 - pt t 10)
  have hp0 : pt 0 = r := by simp [pt]
  have hres0 : resolvedRayUnit (x₀ 0) = resolvedRayUnit q := by
    simp only [x₀, hp0, q]
    rfl
  have hpd : HasDerivAt pt u 0 := by
    simpa only [pt, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add r
  have hx_d : HasDerivAt (fun t ↦ logFaceRayToResolved (pt t))
      (highCompactRayVelocity k m Ω δ q w) 0 := by
    have h := logFaceRayToResolved.hasFDerivAt.comp_hasDerivAt 0 hpd
    have hu_res : logFaceRayToResolved u = highCompactRayVelocity k m Ω δ q w := by
      dsimp only [u]
      rw [graphJoinCompactRayField_apply, logFaceRayToResolved_resolvedToRay]
    rw [hu_res] at h
    exact h
  have hx₀_d : HasDerivAt x₀ (highCompactRayVelocity k m Ω δ (x₀ 0) w) 0 := by
    have hphase := hx_d.hasFDerivAt.fst.hasDerivAt
    have hbase := hx_d.hasFDerivAt.snd.fst.hasDerivAt
    have hdir := hx_d.hasFDerivAt.snd.snd.snd.hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hphase hbase hdir
    have hvel : highCompactRayVelocity k m Ω δ (x₀ 0) w =
        ((highCompactRayVelocity k m Ω δ q w).1,
         (highCompactRayVelocity k m Ω δ q w).2.1,
         0,
         (highCompactRayVelocity k m Ω δ q w).2.2.2) := by
      have hr0 : highCompactRadius (x₀ 0) = 0 := rfl
      have hu0 : (x₀ 0).2.2.2 = q.2.2.2 := by simp [x₀, hp0, q]
      unfold highCompactRayVelocity
      rw [hr0]
      dsimp only
      rw [zero_mul, zero_mul, zero_mul]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
      · change (resolvedRaySplit (x₀ 0) (torusRayVelocity k m Ω δ (resolvedRayUnit (x₀ 0)) w)).1 =
          (resolvedRaySplit q (torusRayVelocity k m Ω δ (resolvedRayUnit q) w)).1
        rw [hres0]; rfl
      · change (resolvedRaySplit (x₀ 0) (torusRayVelocity k m Ω δ (resolvedRayUnit (x₀ 0)) w)).2.1 =
          (resolvedRaySplit q (torusRayVelocity k m Ω δ (resolvedRayUnit q) w)).2.1
        rw [hres0]; rfl
      · change (resolvedRaySplit (x₀ 0)
            (torusRayVelocity k m Ω δ (resolvedRayUnit (x₀ 0)) w)).2.2.2 =
          (resolvedRaySplit q (torusRayVelocity k m Ω δ (resolvedRayUnit q) w)).2.2.2
        rw [resolved_raySplit_apply, resolved_raySplit_apply, hres0, hu0]
    rw [hvel]
    exact hphase.prodMk (hbase.prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hdir))
  have hl_d : HasDerivAt l (((δ + resolvedRayError k m Ω (x₀ 0)) * w) * l 0) 0 := by
    have hraw := (ContinuousLinearMap.proj (R := ℝ) (10 : Fin 11) :
      (Fin 11 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hpd
    change HasDerivAt (fun t ↦ pt t 10) (u 10) 0 at hraw
    have hu10 : u 10 =
        pt 0 10 * (1 - pt 0 10) * ((δ + resolvedRayError k m Ω (x₀ 0)) * w) := by
      rw [hp0]
      change (graphJoinCompactRayField b B p Ω δ c r w).1 10 = _
      rw [graphJoinCompactRayField_apply]
      change r 10 * (1 - r 10) * (δ + torusRayError k m Ω (resolvedRayUnit q)) * w =
        r 10 * (1 - r 10) * ((δ + torusRayError k m Ω (resolvedRayUnit (x₀ 0))) * w)
      rw [hres0]
      ring
    rw [hu10] at hraw
    exact hasDerivAt_uncompact_magnitude hraw (by simpa [hp0] using hhi)
  have hl0 : 0 < l 0 := by
    change 0 < pt 0 10 / (1 - pt 0 10)
    rw [hp0]
    exact div_pos hlo (sub_pos.mpr hhi)
  have hbd := hasDerivAt_high_ray_blowDown hkh hmh
    (hres0.symm ▸ hk) (hres0.symm ▸ hm) (hres0.symm ▸ hp)
    hl0 hx₀_d hl_d
  have heq : (fun t ↦ resolvedRayBlowDown (highRayWithMagnitude k (x₀ t) (l t))) =
      logFaceCompactToTorus k ∘ pt := by
    funext t
    exact (logFaceCompactToTorus_apply k (pt t)).symm
  rw [heq] at hbd
  have hpt0 : resolvedRayBlowDown (highRayWithMagnitude k (x₀ 0) (l 0)) =
      logFaceCompactToTorus k r := by
    rw [logFaceCompactToTorus_apply]
    dsimp only [l, x₀, resolvedRayBlowDown, highRayWithMagnitude]
    rw [hp0]
    rfl
  rw [hpt0] at hbd
  have hcomp : HasDerivAt (logFaceCompactToTorus k ∘ pt)
      (fderiv ℝ (logFaceCompactToTorus k) r u) 0 := by
    have hf := (differentiableAt_logFaceCompactToTorus hk hp.ne' hhi).hasFDerivAt
    rw [← hp0] at hf
    simpa only [hp0] using hf.comp_hasDerivAt 0 hpd
  have hZ := hcomp.unique hbd
  unfold finiteMagnitudeVelocityDefect
  change fderiv ℝ (logFaceCompactToTorus k) r u -
    torusRayVelocity k m Ω δ (logFaceCompactToTorus k r) w = 0
  rw [hZ, sub_self]

end Defect

end NLW
