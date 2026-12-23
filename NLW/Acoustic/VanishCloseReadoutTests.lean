module

public import NLW.Acoustic.VanishCloseLawReadouts
import NLW.Scalar.CurrentDomination
import Mathlib.Analysis.InnerProductSpace.Calculus
import all NLW.Scalar.WeylPolynomialTests

/-! # Smooth tests carrying ray-field readouts for smooth symbols

(8.34) and (8.13).

The Weyl extraction evaluates pairings of smooth ambient tests. The transport
of a ray test along the actual joined-graph field is not such a test: the field
is discontinuous where the direction coordinates vanish. It is however smooth
on the open set where the limiting metric is positive on the direction,
provided the symbols are infinitely differentiable, and the unit-direction
carrier points stay in a compact subset of that set. Under these smoothness
hypotheses a smooth compactly supported cutoff produces smooth tests with the
same values on every extracted limit. The actual symbols have only finite
regularity, so no exact smooth test is claimed for the actual field; it is
treated by approximation
(`GraphJoinFailureSequence.vanishClose_band_readout_eq_zero`,
`GraphJoinFailureSequence.vanishCloseSignedLaw_band_of_approx`).

* `contDiffAt_logFaceRayField`, `GraphJoinPlateauLimitSymbols.contDiffAt_transport`:
  smoothness of the ray field and of the transports where the metric is positive,
  for infinitely differentiable symbols.
* `exists_contDiff_eqOn_of_contDiffAt`: a function smooth on an open set agrees
  on a compact subset with a smooth compactly supported function, which vanishes
  wherever the original function does.
* `contDiffAt_graphJoinRayCoordinates`: the ray chart is smooth off the zero
  direction.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)

section Cutoff

/-- A function which is smooth at every point of an open set agrees on a compact
subset with a globally smooth compactly supported function. The extension
vanishes wherever the function does. -/
theorem exists_contDiff_eqOn_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {G : E → F}
    (hG : ∀ x ∈ U, ContDiffAt ℝ ∞ G x) :
    ∃ G' : E → F, ContDiff ℝ ∞ G' ∧ HasCompactSupport G' ∧ EqOn G' G K ∧
      ∀ x, G x = 0 → G' x = 0 := by
  obtain ⟨χ, hχ, hχc, hχU, -, hχ₁⟩ := exists_contDiff_cutoff_of_isCompact_subset hK hU hKU
  refine ⟨fun x ↦ χ x • G x, ?_, hχc.smul_right, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hG x hx)
    · have he := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hχU h)
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [he] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  · change χ x • G x = G x
    rw [hχ₁ hx, Pi.one_apply, one_smul]
  · change χ x • G x = 0
    rw [hx, smul_zero]

end Cutoff

section Field

/-- The covector gradient of a smooth symbol is smooth. -/
theorem contDiffAt_torusRayFiberGrad {f : TorusRayPhase Space → ℝ} {u : TorusRayPhase Space}
    (hf : ContDiffAt ℝ ∞ f u) : ContDiffAt ℝ ∞ (torusRayFiberGrad f) u :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp u
    ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)

/-- The position gradient of a smooth symbol is smooth. -/
theorem contDiffAt_torusRayBaseGrad {f : TorusRayPhase Space → ℝ} {u : TorusRayPhase Space}
    (hf : ContDiffAt ℝ ∞ f u) : ContDiffAt ℝ ∞ (torusRayBaseGrad f) u :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp u
    ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)

/-- The angular velocity of the time phases is smooth. -/
theorem contDiff_torusAngularVelocity (Ω : ℝ × ℝ) : ContDiff ℝ ∞ (torusAngularVelocity Ω) := by
  unfold torusAngularVelocity
  fun_prop

/-- The controlled torus ray field of smooth symbols is smooth. -/
theorem contDiffAt_torusRayVelocity {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ) (δ v : ℝ)
    {u : TorusRayPhase Space} (hk : ContDiffAt ℝ ∞ k u) (hm : ContDiffAt ℝ ∞ m u) :
    ContDiffAt ℝ ∞ (fun q ↦ torusRayVelocity k m Ω δ q v) u := by
  have hfun : (fun q ↦ torusRayVelocity k m Ω δ q v) = fun q ↦
      (-v • torusAngularVelocity Ω q.1, torusRayFiberGrad k q - v • torusRayFiberGrad m q,
        -torusRayBaseGrad k q + v • torusRayBaseGrad m q + (δ * v) • q.2.2) := by
    funext q
    exact torusRayVelocity_apply k m Ω δ v q
  rw [hfun]
  have ha : ContDiffAt ℝ ∞ (fun q : TorusRayPhase Space ↦ torusAngularVelocity Ω q.1) u :=
    ((contDiff_torusAngularVelocity Ω).comp contDiff_fst).contDiffAt
  have hz : ContDiffAt ℝ ∞ (fun q : TorusRayPhase Space ↦ q.2.2) u :=
    contDiff_snd.snd.contDiffAt
  exact (ha.const_smul (-v)).prodMk
    (((contDiffAt_torusRayFiberGrad hk).sub ((contDiffAt_torusRayFiberGrad hm).const_smul v)).prodMk
      (((contDiffAt_torusRayBaseGrad hk).neg.add
        ((contDiffAt_torusRayBaseGrad hm).const_smul v)).add (hz.const_smul (δ * v))))

/-- The logarithmic rate of smooth symbols is smooth where the magnitude does
not vanish. -/
theorem contDiffAt_torusRayError {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ)
    {u : TorusRayPhase Space} (hk : ContDiffAt ℝ ∞ k u) (hm : ContDiffAt ℝ ∞ m u)
    (hk₀ : k u ≠ 0) : ContDiffAt ℝ ∞ (torusRayError k m Ω) u := by
  have hbr : ContDiffAt ℝ ∞ (torusRayBracket k m) u :=
    ((contDiffAt_torusRayBaseGrad hm).inner ℝ (contDiffAt_torusRayFiberGrad hk)).sub
      ((contDiffAt_torusRayFiberGrad hm).inner ℝ (contDiffAt_torusRayBaseGrad hk))
  have htd : ContDiffAt ℝ ∞ (torusRayTimeDeriv k Ω) u := by
    have hv : ContDiff ℝ ∞ (fun q : TorusRayPhase Space ↦
        ((torusAngularVelocity Ω q.1, 0, 0) : TorusRayPhase Space)) :=
      ((contDiff_torusAngularVelocity Ω).comp contDiff_fst).prodMk contDiff_const
    exact (hk.fderiv_right (m := ∞) (by simp)).clm_apply hv.contDiffAt
  exact (hbr.sub htd).div hk hk₀

/-- The fields (8.9): the ray field on the logarithmic face is smooth in the state wherever both
symbols are smooth at the unit direction and the magnitude does not vanish there. -/
theorem contDiffAt_logFaceRayField {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ) (δ c v : ℝ)
    {r₀ : Ray} (hk : ContDiffAt ℝ ∞ k (resolvedRayUnit (logFaceRayToResolved r₀)))
    (hm : ContDiffAt ℝ ∞ m (resolvedRayUnit (logFaceRayToResolved r₀)))
    (hk₀ : k (resolvedRayUnit (logFaceRayToResolved r₀)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun r ↦ logFaceRayField k m Ω δ c r v) r₀ := by
  let U : Ray → TorusRayPhase Space := fun r ↦ resolvedRayUnit (logFaceRayToResolved r)
  have hU : ContDiff ℝ ∞ U := resolvedRayUnit.contDiff.comp logFaceRayToResolved.contDiff
  have hT : ContDiffAt ℝ ∞ (fun r ↦ torusRayVelocity k m Ω δ (U r) v) r₀ :=
    (contDiffAt_torusRayVelocity Ω δ v hk hm).comp (f := U) r₀ hU.contDiffAt
  have he : ContDiffAt ℝ ∞ (fun r ↦ torusRayError k m Ω (U r)) r₀ :=
    (contDiffAt_torusRayError Ω hk hm hk₀).comp (f := U) r₀ hU.contDiffAt
  have hfun : (fun r ↦ logFaceRayField k m Ω δ c r v) = fun r ↦
      (logFaceResolvedToRay ((torusRayVelocity k m Ω δ (U r) v).1,
        (torusRayVelocity k m Ω δ (U r) v).2.1,
        ((δ + torusRayError k m Ω (U r)) * v) * r 10,
        (torusRayVelocity k m Ω δ (U r) v).2.2 -
          ⟪(logFaceRayToResolved r).2.2.2, (torusRayVelocity k m Ω δ (U r) v).2.2⟫_ℝ •
            (logFaceRayToResolved r).2.2.2), (2 * c + torusRayError k m Ω (U r)) * v) := by
    funext r
    rw [logFaceRayField_apply]
    rfl
  rw [hfun]
  have hq : ContDiffAt ℝ ∞ (fun r : Ray ↦ (logFaceRayToResolved r).2.2.2) r₀ :=
    (logFaceRayToResolved.contDiff.snd.snd.snd).contDiffAt
  have h10 : ContDiffAt ℝ ∞ (fun r : Ray ↦ r 10) r₀ := 
    (contDiff_apply ℝ (fun _ : Fin 11 ↦ ℝ) 10).contDiffAt
  have hmag := ((contDiffAt_const (c := δ)).add he).mul (contDiffAt_const (c := v)) |>.mul h10
  have hdir := hT.snd.snd.sub ((hq.inner ℝ hT.snd.snd).smul hq)
  exact (logFaceResolvedToRay.contDiff.contDiffAt.comp r₀
    (hT.fst.prodMk (hT.snd.fst.prodMk (hmag.prodMk hdir)))).prodMk
    (((contDiffAt_const (c := 2 * c)).add he).mul (contDiffAt_const (c := v)))

variable {R : ℝ}

/-- The states at which the limiting metric is positive on the direction. -/
@[expose] def GraphJoinPlateauLimitSymbols.positiveStates (L : GraphJoinPlateauLimitSymbols R) :
    Set Ray :=
  {r | 0 < ⟪L.b (L.p₀, (logFaceRayToResolved r).1, (logFaceRayToResolved r).2.1)
    (logFaceRayToResolved r).2.2.2, (logFaceRayToResolved r).2.2.2⟫_ℝ}

theorem GraphJoinPlateauLimitSymbols.isOpen_positiveStates (L : GraphJoinPlateauLimitSymbols R) :
    IsOpen L.positiveStates := by
  have hq := logFaceRayToResolved.continuous
  have hd : Continuous fun r : Ray ↦ (logFaceRayToResolved r).2.2.2 := hq.snd.snd.snd
  exact isOpen_lt continuous_const (((L.smooth_metric.continuous.comp
    (continuous_const.prodMk (hq.fst.prodMk hq.snd.fst))).clm_apply hd).inner hd)

theorem GraphJoinPlateauLimitSymbols.rayBox_subset_positiveStates
    (L : GraphJoinPlateauLimitSymbols R) (lo hi : ℝ) :
    vanishCloseRayBox R lo hi ⊆ L.positiveStates :=
  fun _ hx ↦ L.metric_pos_box hx

/-- The fields (8.9): for smooth limiting symbols the transport of a smooth ray test along the
actual field is smooth at every state of positive metric. -/
theorem GraphJoinPlateauLimitSymbols.contDiffAt_transport (L : GraphJoinPlateauLimitSymbols R)
    (hb : ContDiff ℝ ∞ L.b) (hB : ContDiff ℝ ∞ L.B) (δ c : ℝ) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) (w : ℝ) {r : Ray} (hr : r ∈ L.positiveStates) :
    ContDiffAt ℝ ∞ (fun x ↦ vanishCloseTransport (L.field δ c) f x w) r := by
  have hb₀ : ContDiff ℝ ∞ (fun u : TorusPhase × Space ↦ L.b (L.p₀, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ ∞ (fun u : TorusPhase × Space ↦ L.B (L.p₀, u)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hk : ContDiffAt ℝ ∞ L.k (resolvedRayUnit (logFaceRayToResolved r)) :=
    contDiffAt_graph_hamiltonianK hb₀.contDiffAt hr
  have hm : ContDiff ℝ ∞ L.mom := contDiff_graph_hamiltonianM hB₀
  have hA := contDiffAt_logFaceRayField L.Ω δ c w hk hm.contDiffAt (graph_hamiltonianK_pos hr).ne'
  exact (((hf.fderiv_right (m := ∞) (by simp)).contDiffAt).clm_apply hA.fst).add
    (hA.snd.mul hf.contDiffAt)

/-- The readout matrix of the transports at controls `0` and `1` is smooth at
every state of positive metric. -/
theorem GraphJoinPlateauLimitSymbols.contDiffAt_readoutMatrix (L : GraphJoinPlateauLimitSymbols R)
    (hb : ContDiff ℝ ∞ L.b) (hB : ContDiff ℝ ∞ L.B) (δ c : ℝ) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) {r : Ray} (hr : r ∈ L.positiveStates) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseTransport (L.field δ c) f x 0)
      (vanishCloseTransport (L.field δ c) f x 1 - vanishCloseTransport (L.field δ c) f x 0) i j)
      r := by
  have h₀ := L.contDiffAt_transport hb hB δ c hf 0 hr
  have h₁ := L.contDiffAt_transport hb hB δ c hf 1 hr
  have hc₀ := Complex.ofRealCLM.contDiff.contDiffAt.comp r (h₀.div_const 2)
  have hc₁ := Complex.ofRealCLM.contDiff.contDiffAt.comp r (h₁.sub h₀)
  simp only [graphJoinCurrentReadoutMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (hc₀.mul contDiffAt_const).add (hc₁.mul contDiffAt_const)

end Field

section Chart

/-- The ray chart of a carrier point is smooth off the zero direction, for every
smooth magnitude slot. -/
theorem contDiffAt_graphJoinRayCoordinates {κ : WeylTestAmbient → ℝ} {x : WeylTestAmbient}
    (hκ : ContDiffAt ℝ ∞ κ x) (hx : x.2.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphJoinRayCoordinates κ) x := by
  have hfun : graphJoinRayCoordinates κ = fun y ↦ logFaceResolvedToRay
      (graphJoinChartPhaseCLM y.1, y.2.1, κ y, ‖y.2.2.1‖⁻¹ • y.2.2.1) := by
    funext y
    rw [graphJoinChartPhaseCLM_apply, ← logFaceRayToResolved_graphJoinRayCoordinates κ y,
      logFaceResolvedToRay_rayToResolved]
  rw [hfun]
  have hd : ContDiffAt ℝ ∞ (fun y : WeylTestAmbient ↦ y.2.2.1) x :=
    contDiff_snd.snd.fst.contDiffAt
  have hp : ContDiffAt ℝ ∞ (fun y : WeylTestAmbient ↦ graphJoinChartPhaseCLM y.1) x :=
    (graphJoinChartPhaseCLM.contDiff.comp contDiff_fst).contDiffAt
  have hy : ContDiffAt ℝ ∞ (fun y : WeylTestAmbient ↦ y.2.1) x := contDiff_snd.fst.contDiffAt
  exact logFaceResolvedToRay.contDiff.contDiffAt.comp x (hp.prodMk (hy.prodMk (hκ.prodMk
    (((hd.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul hd))))

/-- The magnitude slot of the finite logarithmic face is smooth below the
infinite-frequency end. -/
theorem contDiffAt_graphJoinCompactMagnitude {x : WeylTestAmbient} (hx : x.2.2.2.1 < 1) :
    ContDiffAt ℝ ∞ graphJoinCompactMagnitude x := by
  have hu : ContDiffAt ℝ ∞ (fun y : WeylTestAmbient ↦ y.2.2.2.1) x :=
    contDiff_snd.snd.snd.fst.contDiffAt
  exact hu.div (contDiffAt_const.sub hu) (sub_pos.mpr hx).ne'

end Chart

end NLW
