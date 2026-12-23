module

public import NLW.Acoustic.TimeLineUniformBallPassage

import all NLW.Acoustic.GraphCarrierPairingAssembly
import all NLW.Acoustic.TimeLineTransference
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Ring

/-! # Perturbed coefficient bounds for the acoustic time-line right inverse

Theorem 3(ii). For the base-zero jet map `graphTrialAcousticJetMap α δ z`, the factor `Real.exp (z.1
+ ψ z)` cancels from the normalized jet map. The resulting ordered coefficients depend on the
spatial point and on the first and second spacetime derivatives of the graph.

Compactness gives essential boundedness of each coefficient on the open
cylinder and preserves the absolute lower bounds on the slope and mass
square for all sufficiently small perturbation sizes. Localization gives
measurable coefficients on the whole space. Directional tube solves for
perturbations of a `C⁴⁸` reference profile give the time-line right inverse
by time and spatial exhaustion.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "State" => ST × ℝ × (Fin 4 → ℝ)
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "UnitJet" => Space × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)
local notation "μ[" R "]" => volume.restrict (Ω[R])
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)
local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

section ScaleFreeAcoustic

/-- Scale-free inverse-chart velocity, independent of the time coordinate and
the phase value. -/
def unitAcousticVelocity (v : ST) (yp : Space × (Fin 4 → ℝ)) : ST :=
  let w := v.2 + v.1 • yp.1
  ((v.1 - ∑ i, boxCoordinates (0, w) i * yp.2 i) / (1 + yp.2 0), w)

/-- Scale-free acoustic mass square. -/
def unitAcousticMassSq (yp : Space × (Fin 4 → ℝ)) : ℝ :=
  graphWaveTrace (fun v ↦ (unitAcousticVelocity v yp).1 ^ 2)

/-- The scale-free acoustic mass square in closed form. -/
theorem unitAcousticMassSq_eq (y : Space) (q : Fin 4 → ℝ) :
    unitAcousticMassSq (y, q) = graphWaveTrace (fun v : ST ↦
      ((v.1 - ∑ i, boxCoordinates (0, v.2 + v.1 • y) i * q i) / (1 + q 0)) ^ 2) := by
  unfold unitAcousticMassSq unitAcousticVelocity
  rfl

/-- Scale-free acoustic jet direction valued in the full state space. -/
def unitAcousticJetDirection (yp : Space × (Fin 4 → ℝ)) (K : Fin 4 → Fin 4 → ℝ)
    (v : ST) : State :=
  ∑ i, boxCoordinates (unitAcousticVelocity v yp) i •
    (spacetimeBasisDirection i, yp.2 i, K i)

/-- Scale-free acoustic jet map, depending only on the spatial coordinate and
the first and second spacetime derivatives of the graph. -/
def unitAcousticJetMap (α δ : ℝ) (ypK : UnitJet) : ℝ :=
  let yp : Space × (Fin 4 → ℝ) := (ypK.1, ypK.2.1)
  let u := fun v ↦ unitAcousticVelocity v yp
  let D := fun v ↦ unitAcousticJetDirection yp ypK.2.2 v
  let m := unitAcousticMassSq yp
  (graphWaveTrace (fun v ↦
      ((D v).1.1 + (D v).2.1) * (u v).1 +
        fderiv ℝ (fun q ↦ (unitAcousticVelocity v q).1) yp ((D v).1.2, (D v).2.2)) +
    α * graphWaveTrace (fun v ↦ (u v).1 *
      (2 * ((D v).1.1 + (D v).2.1) +
        fderiv ℝ unitAcousticMassSq yp ((D v).1.2, (D v).2.2) / m))) / m +
    (1 + 2 * α) * δ

/-- The full acoustic velocity factors out `Real.exp (s.1.1 + s.2.1)`. -/
theorem trialAcousticVelocity_eq_exp_smul_unit (v : ST) (s : State) :
    trialAcousticVelocity v s =
      Real.exp (s.1.1 + s.2.1) • unitAcousticVelocity v (s.1.2, s.2.2) := by
  unfold trialAcousticVelocity unitAcousticVelocity
  dsimp only
  apply Prod.ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul,
      mul_comm _ (Real.exp _), mul_div_assoc]
  · change (Real.exp (-(s.1.1 + s.2.1)))⁻¹ • (v.2 + v.1 • s.1.2) =
      Real.exp (s.1.1 + s.2.1) • (v.2 + v.1 • s.1.2)
    rw [Real.exp_neg, inv_inv]

/-- The full acoustic mass square factors out `Real.exp (s.1.1 + s.2.1) ^ 2`. -/
theorem trialAcousticMassSq_eq_exp_sq_mul_unit (s : State) :
    trialAcousticMassSq s =
      Real.exp (s.1.1 + s.2.1) ^ 2 * unitAcousticMassSq (s.1.2, s.2.2) := by
  have h (v : ST) : (trialAcousticVelocity v s).1 ^ 2 =
      Real.exp (s.1.1 + s.2.1) ^ 2 * (unitAcousticVelocity v (s.1.2, s.2.2)).1 ^ 2 := by
    rw [trialAcousticVelocity_eq_exp_smul_unit, Prod.smul_fst, smul_eq_mul, mul_pow]
  change (trialAcousticVelocity (1, 0) s).1 ^ 2 -
      ∑ i : Fin 3, (trialAcousticVelocity (0, EuclideanSpace.basisFun (Fin 3) ℝ i) s).1 ^ 2 =
    Real.exp (s.1.1 + s.2.1) ^ 2 *
      ((unitAcousticVelocity (1, 0) (s.1.2, s.2.2)).1 ^ 2 -
        ∑ i : Fin 3, (unitAcousticVelocity (0, EuclideanSpace.basisFun (Fin 3) ℝ i)
          (s.1.2, s.2.2)).1 ^ 2)
  rw [h (1, 0), mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ h _

/-- The full acoustic jet direction factors out `Real.exp (s.1.1 + s.2.1)`. -/
theorem trialAcousticJetDirection_eq_exp_smul_unit (s : State) (K : Fin 4 → Fin 4 → ℝ)
    (v : ST) :
    trialAcousticJetDirection s K v =
      Real.exp (s.1.1 + s.2.1) • unitAcousticJetDirection (s.1.2, s.2.2) K v := by
  unfold trialAcousticJetDirection unitAcousticJetDirection
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trialAcousticVelocity_eq_exp_smul_unit, map_smul, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Analyticity of the scale-free acoustic velocity away from `1 + p 0 = 0`. -/
theorem analyticAt_unitAcousticVelocity {yp : Space × (Fin 4 → ℝ)} (hs : 1 + yp.2 0 ≠ 0)
    (v : ST) : AnalyticAt ℝ (unitAcousticVelocity v) yp := by
  let w : Space × (Fin 4 → ℝ) → Space := fun t ↦ v.2 + v.1 • t.1
  have hw : AnalyticAt ℝ w yp := analyticAt_const.add (analyticAt_const.fun_smul analyticAt_fst)
  have hp (i : Fin 4) : AnalyticAt ℝ (fun t : Space × (Fin 4 → ℝ) ↦ t.2 i) yp :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt _).comp
      analyticAt_snd
  have hb (i : Fin 4) : AnalyticAt ℝ (fun t : Space × (Fin 4 → ℝ) ↦ boxCoordinates (0, w t) i) yp :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).analyticAt _).comp (analyticAt_const.prod hw)
  exact ((analyticAt_const.sub (Finset.analyticAt_fun_sum _ (fun i _ ↦ (hb i).mul (hp i)))).div
    (analyticAt_const.add (hp 0)) hs).prod hw

/-- Analyticity of the scale-free acoustic mass square away from `1 + p 0 = 0`. -/
theorem analyticAt_unitAcousticMassSq {yp : Space × (Fin 4 → ℝ)} (hs : 1 + yp.2 0 ≠ 0) :
    AnalyticAt ℝ unitAcousticMassSq yp := by
  have hv (v : ST) := (analyticAt_fst.comp (analyticAt_unitAcousticVelocity hs v)).pow 2
  exact (hv (1, 0)).sub
    (Finset.analyticAt_fun_sum _ fun i _ ↦ hv (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

/-- Continuity of the scale-free acoustic mass square on `{1 + p 0 ≠ 0}`. -/
theorem continuousAt_unitAcousticMassSq {yp : Space × (Fin 4 → ℝ)} (hs : 1 + yp.2 0 ≠ 0) :
    ContinuousAt unitAcousticMassSq yp :=
  (analyticAt_unitAcousticMassSq hs).continuousAt

private theorem unit_analyticAt_trace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : W} {F : ST → W → ℝ} (hF : ∀ v, AnalyticAt ℝ (F v) w) :
    AnalyticAt ℝ (fun q ↦ graphWaveTrace (fun v ↦ F v q)) w :=
  (hF (1, 0)).sub (Finset.analyticAt_fun_sum _ fun i _ ↦ hF (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem unit_analyticAt_clm_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : W} {L : W → (Space × (Fin 4 → ℝ)) →L[ℝ] ℝ} {V : W → Space × (Fin 4 → ℝ)}
    (hL : AnalyticAt ℝ L w) (hV : AnalyticAt ℝ V w) :
    AnalyticAt ℝ (fun q ↦ L q (V q)) w :=
  ((ContinuousLinearMap.apply ℝ ℝ (E' := Space × (Fin 4 → ℝ))).analyticAt_bilinear _).comp₂ hV hL

/-- Analyticity of the scale-free acoustic jet map on the nondegenerate region. -/
theorem analyticAt_unitAcousticJetMap (α δ : ℝ) {ypK : UnitJet}
    (hs : 1 + ypK.2.1 0 ≠ 0) (hm : unitAcousticMassSq (ypK.1, ypK.2.1) ≠ 0) :
    AnalyticAt ℝ (unitAcousticJetMap α δ) ypK := by
  let S : UnitJet → Space × (Fin 4 → ℝ) := fun j ↦ (j.1, j.2.1)
  let V : ST → UnitJet → ST := fun v j ↦ unitAcousticVelocity v (S j)
  let D : ST → UnitJet → State := fun v j ↦ unitAcousticJetDirection (S j) j.2.2 v
  let D' : ST → UnitJet → Space × (Fin 4 → ℝ) := fun v j ↦ ((D v j).1.2, (D v j).2.2)
  have hS : AnalyticAt ℝ S ypK := analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hV (v : ST) : AnalyticAt ℝ (V v) ypK := (analyticAt_unitAcousticVelocity hs v).comp hS
  have hD (v : ST) : AnalyticAt ℝ (D v) ypK := by
    apply Finset.analyticAt_fun_sum
    intro i _
    have hC := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).analyticAt _).comp (hV v)
    have hp : AnalyticAt ℝ (fun j : UnitJet ↦ j.2.1 i) ypK :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt _).comp
        (analyticAt_fst.comp analyticAt_snd)
    have hK : AnalyticAt ℝ (fun j : UnitJet ↦ j.2.2 i) ypK :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 4 → ℝ) i).analyticAt _).comp
        (analyticAt_snd.comp analyticAt_snd)
    exact hC.fun_smul (analyticAt_const.prod (hp.prod hK))
  have hD' (v : ST) : AnalyticAt ℝ (D' v) ypK :=
    (analyticAt_snd.comp (analyticAt_fst.comp (hD v))).prod
      (analyticAt_snd.comp (analyticAt_snd.comp (hD v)))
  have hsum (v : ST) : AnalyticAt ℝ (fun j : UnitJet ↦ (D v j).1.1 + (D v j).2.1) ypK :=
    (analyticAt_fst.comp (analyticAt_fst.comp (hD v))).add
      (analyticAt_fst.comp (analyticAt_snd.comp (hD v)))
  have hM := analyticAt_unitAcousticMassSq (yp := S ypK) hs
  have hMs := hM.comp hS
  have hAcc (v : ST) := ((hsum v).mul (analyticAt_fst.comp (hV v))).add
    (unit_analyticAt_clm_apply
      ((analyticAt_fst.comp (analyticAt_unitAcousticVelocity hs v)).fderiv.comp hS) (hD' v))
  have hLog (v : ST) := (analyticAt_fst.comp (hV v)).mul
    (((analyticAt_const (v := (2 : ℝ))).mul (hsum v)).add
      ((unit_analyticAt_clm_apply (hM.fderiv.comp hS) (hD' v)).div hMs hm))
  exact (((unit_analyticAt_trace hAcc).add
    (analyticAt_const.mul (unit_analyticAt_trace hLog))).div hMs hm).add analyticAt_const

private theorem continuousAt_fderiv_unitAcousticJetMap_apply (α δ : ℝ) {ypK : UnitJet}
    (hs : 1 + ypK.2.1 0 ≠ 0) (hm : unitAcousticMassSq (ypK.1, ypK.2.1) ≠ 0)
    (w : UnitJet) :
    ContinuousAt (fun x : UnitJet ↦ fderiv ℝ (unitAcousticJetMap α δ) x w) ypK :=
  (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp
    (analyticAt_unitAcousticJetMap α δ hs hm).fderiv.continuousAt

private theorem fderiv_exp_k_mul_factor (k : ℝ) {f : Space × (Fin 4 → ℝ) → ℝ} {s : State}
    (hf : DifferentiableAt ℝ f (s.1.2, s.2.2)) (d : State) :
    fderiv ℝ (fun t : State ↦ Real.exp (k * (t.1.1 + t.2.1)) * f (t.1.2, t.2.2)) s d =
      Real.exp (k * (s.1.1 + s.2.1)) *
        (k * (d.1.1 + d.2.1) * f (s.1.2, s.2.2) +
          fderiv ℝ f (s.1.2, s.2.2) (d.1.2, d.2.2)) := by
  let L : State →L[ℝ] ℝ :=
    k • ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.fst ℝ ST (ℝ × (Fin 4 → ℝ)))
      + (ContinuousLinearMap.fst ℝ ℝ (Fin 4 → ℝ)).comp (ContinuousLinearMap.snd ℝ ST (ℝ × (Fin 4 → ℝ))))
  let P : State →L[ℝ] Space × (Fin 4 → ℝ) :=
    ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.fst ℝ ST (ℝ × (Fin 4 → ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ)).comp (ContinuousLinearMap.snd ℝ ST (ℝ × (Fin 4 → ℝ))))
  have hexp : HasFDerivAt (fun t : State ↦ Real.exp (k * (t.1.1 + t.2.1)))
      (Real.exp (k * (s.1.1 + s.2.1)) • L) s :=
    (Real.hasDerivAt_exp (L s)).comp_hasFDerivAt s L.hasFDerivAt
  have hcomp : HasFDerivAt (fun t : State ↦ f (t.1.2, t.2.2))
      ((fderiv ℝ f (s.1.2, s.2.2)).comp P) s :=
    hf.hasFDerivAt.comp s P.hasFDerivAt
  have hprod := (hexp.mul hcomp).fderiv
  change fderiv ℝ ((fun t : State ↦ Real.exp (k * (t.1.1 + t.2.1))) *
      (fun t : State ↦ f (t.1.2, t.2.2))) s d = _
  rw [hprod]
  change Real.exp (k * (s.1.1 + s.2.1)) * fderiv ℝ f (s.1.2, s.2.2) (d.1.2, d.2.2) +
      f (s.1.2, s.2.2) * (Real.exp (k * (s.1.1 + s.2.1)) * (k * (d.1.1 + d.2.1))) = _
  ring

/-- The exponential scaling cancels identically from `graphTrialAcousticJetMap`. -/
theorem graphTrialAcousticJetMap_eq_unit (α δ : ℝ) (z : ST) (J : Jet)
    (hs : 1 + J.2.1 0 ≠ 0) (hm : unitAcousticMassSq (z.2, J.2.1) ≠ 0) :
    graphTrialAcousticJetMap α δ z J = unitAcousticJetMap α δ (z.2, J.2.1, J.2.2) := by
  let s : State := (z, J.1, J.2.1)
  let yp : Space × (Fin 4 → ℝ) := (z.2, J.2.1)
  let e : ℝ := Real.exp (z.1 + J.1)
  have he : e ≠ 0 := Real.exp_ne_zero _
  have hm' : unitAcousticMassSq yp ≠ 0 := hm
  have hD (v : ST) : trialAcousticJetDirection s J.2.2 v =
      e • unitAcousticJetDirection yp J.2.2 v :=
    trialAcousticJetDirection_eq_exp_smul_unit s J.2.2 v
  have hV (v : ST) : (trialAcousticVelocity v s).1 = e * (unitAcousticVelocity v yp).1 := by
    simpa only [Prod.smul_fst, smul_eq_mul] using
      congrArg Prod.fst (trialAcousticVelocity_eq_exp_smul_unit v s)
  have hM : trialAcousticMassSq s = e ^ 2 * unitAcousticMassSq yp :=
    trialAcousticMassSq_eq_exp_sq_mul_unit s
  have hAcc (v : ST) :
      fderiv ℝ (fun t : State ↦ (trialAcousticVelocity v t).1) s
          (trialAcousticJetDirection s J.2.2 v) =
        e ^ 2 * (((unitAcousticJetDirection yp J.2.2 v).1.1 +
            (unitAcousticJetDirection yp J.2.2 v).2.1) * (unitAcousticVelocity v yp).1 +
          fderiv ℝ (fun q ↦ (unitAcousticVelocity v q).1) yp
            ((unitAcousticJetDirection yp J.2.2 v).1.2,
              (unitAcousticJetDirection yp J.2.2 v).2.2)) := by
    have hfun : (fun t : State ↦ (trialAcousticVelocity v t).1) =
        fun t : State ↦ Real.exp (1 * (t.1.1 + t.2.1)) * (unitAcousticVelocity v (t.1.2, t.2.2)).1 := by
      funext t
      simpa only [one_mul, Prod.smul_fst, smul_eq_mul] using
        congrArg Prod.fst (trialAcousticVelocity_eq_exp_smul_unit v t)
    have hdv : DifferentiableAt ℝ (fun q ↦ (unitAcousticVelocity v q).1) yp :=
      (analyticAt_fst.comp (analyticAt_unitAcousticVelocity hs v)).differentiableAt
    rw [hfun, fderiv_exp_k_mul_factor 1 (f := fun q ↦ (unitAcousticVelocity v q).1) (s := s) hdv,
      hD v]
    simp only [one_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (e • (unitAcousticJetDirection yp J.2.2 v).1.2,
        e • (unitAcousticJetDirection yp J.2.2 v).2.2) =
      e • ((unitAcousticJetDirection yp J.2.2 v).1.2,
        (unitAcousticJetDirection yp J.2.2 v).2.2) from rfl, map_smul, smul_eq_mul]
    change e * ((e * (unitAcousticJetDirection yp J.2.2 v).1.1 +
        e * (unitAcousticJetDirection yp J.2.2 v).2.1) * (unitAcousticVelocity v yp).1 +
      e * fderiv ℝ (fun q ↦ (unitAcousticVelocity v q).1) yp
        ((unitAcousticJetDirection yp J.2.2 v).1.2,
          (unitAcousticJetDirection yp J.2.2 v).2.2)) = _
    ring
  have hLog (v : ST) :
      (trialAcousticVelocity v s).1 *
          (fderiv ℝ trialAcousticMassSq s (trialAcousticJetDirection s J.2.2 v) /
            trialAcousticMassSq s) =
        e ^ 2 * ((unitAcousticVelocity v yp).1 *
          (2 * ((unitAcousticJetDirection yp J.2.2 v).1.1 +
              (unitAcousticJetDirection yp J.2.2 v).2.1) +
            fderiv ℝ unitAcousticMassSq yp
              ((unitAcousticJetDirection yp J.2.2 v).1.2,
                (unitAcousticJetDirection yp J.2.2 v).2.2) / unitAcousticMassSq yp)) := by
    have hfun : trialAcousticMassSq =
        fun t : State ↦ Real.exp (2 * (t.1.1 + t.2.1)) * unitAcousticMassSq (t.1.2, t.2.2) := by
      funext t
      rw [trialAcousticMassSq_eq_exp_sq_mul_unit, ← Real.exp_natCast_mul]
      norm_cast
    have hdM0 : DifferentiableAt ℝ unitAcousticMassSq yp :=
      (analyticAt_unitAcousticMassSq hs).differentiableAt
    have hdM : fderiv ℝ trialAcousticMassSq s (trialAcousticJetDirection s J.2.2 v) =
        e ^ 2 * (e * (2 * ((unitAcousticJetDirection yp J.2.2 v).1.1 +
            (unitAcousticJetDirection yp J.2.2 v).2.1) * unitAcousticMassSq yp +
          fderiv ℝ unitAcousticMassSq yp
            ((unitAcousticJetDirection yp J.2.2 v).1.2,
              (unitAcousticJetDirection yp J.2.2 v).2.2))) := by
      rw [hfun, fderiv_exp_k_mul_factor 2 (f := unitAcousticMassSq) (s := s) hdM0, hD v]
      have he2 : Real.exp (2 * (z.1 + J.1)) = e ^ 2 := by
        change Real.exp (((2 : ℕ) : ℝ) * (z.1 + J.1)) = Real.exp (z.1 + J.1) ^ 2
        rw [Real.exp_natCast_mul]
      rw [he2]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (e • (unitAcousticJetDirection yp J.2.2 v).1.2,
          e • (unitAcousticJetDirection yp J.2.2 v).2.2) =
        e • ((unitAcousticJetDirection yp J.2.2 v).1.2,
          (unitAcousticJetDirection yp J.2.2 v).2.2) from rfl, map_smul, smul_eq_mul]
      change e ^ 2 * (2 * (e * (unitAcousticJetDirection yp J.2.2 v).1.1 +
          e * (unitAcousticJetDirection yp J.2.2 v).2.1) * unitAcousticMassSq yp +
        e * fderiv ℝ unitAcousticMassSq yp
          ((unitAcousticJetDirection yp J.2.2 v).1.2,
            (unitAcousticJetDirection yp J.2.2 v).2.2)) = _
      ring
    rw [hV v, hdM, hM]
    field_simp [he, hm']
  have htr (F : ST → ℝ) :
      graphWaveTrace (fun v ↦ e ^ 2 * F v) = e ^ 2 * graphWaveTrace F := by
    have h : (fun v ↦ e ^ 2 * F v) = (e ^ 2) • F := by
      funext v
      simp [smul_eq_mul]
    rw [h, map_smul, smul_eq_mul]
  have hdiv (A B m : ℝ) (hm0 : m ≠ 0) :
      (e ^ 2 * A + α * (e ^ 2 * B)) / (e ^ 2 * m) + (1 + 2 * α) * δ =
        (A + α * B) / m + (1 + 2 * α) * δ := by
    field_simp [he, hm0]
  unfold graphTrialAcousticJetMap unitAcousticJetMap
  change (graphWaveTrace (fun v ↦ fderiv ℝ (fun t : State ↦ (trialAcousticVelocity v t).1) s
      (trialAcousticJetDirection s J.2.2 v)) +
    α * graphWaveTrace (fun v ↦ (trialAcousticVelocity v s).1 *
      (fderiv ℝ trialAcousticMassSq s (trialAcousticJetDirection s J.2.2 v) /
        trialAcousticMassSq s))) / trialAcousticMassSq s + (1 + 2 * α) * δ = _
  simp_rw [hAcc, hLog, hM, htr]
  exact hdiv _ _ _ hm'

private theorem isOpen_jet_nondeg (z : ST) :
    IsOpen {j : Jet | 1 + j.2.1 0 ≠ 0 ∧ unitAcousticMassSq (z.2, j.2.1) ≠ 0} := by
  refine isOpen_iff_mem_nhds.mpr fun j hj ↦ ?_
  have hc1 : ContinuousAt (fun j' : Jet ↦ 1 + j'.2.1 0) j :=
    continuousAt_const.add
      ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).continuousAt
  have hc2 : ContinuousAt (fun j' : Jet ↦ unitAcousticMassSq (z.2, j'.2.1)) j :=
    (continuousAt_unitAcousticMassSq hj.1).comp
      ((continuous_const.prodMk (continuous_fst.comp continuous_snd)).continuousAt :
        ContinuousAt (fun j' : Jet ↦ (z.2, j'.2.1)) j)
  exact (hc1.eventually_ne hj.1).and (hc2.eventually_ne hj.2)

private theorem fderiv_graphTrialAcousticJetMap_eq_unit (α δ : ℝ) (z : ST) (J dJ : Jet)
    (hs : 1 + J.2.1 0 ≠ 0) (hm : unitAcousticMassSq (z.2, J.2.1) ≠ 0) :
    fderiv ℝ (graphTrialAcousticJetMap α δ z) J dJ =
      fderiv ℝ (unitAcousticJetMap α δ) (z.2, J.2.1, J.2.2) (0, dJ.2.1, dJ.2.2) := by
  let proj : Jet →L[ℝ] UnitJet :=
    (0 : Jet →L[ℝ] Space).prod
      (((ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → Fin 4 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)).prod
        ((ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → Fin 4 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)))
  let G : Jet → UnitJet := fun j ↦ (z.2, j.2.1, j.2.2)
  have hG : HasFDerivAt G proj J :=
    (hasFDerivAt_const z.2 J).prodMk
      (hasFDerivAt_snd.fst.prodMk hasFDerivAt_snd.snd)
  have hU : HasFDerivAt (unitAcousticJetMap α δ) (fderiv ℝ (unitAcousticJetMap α δ) (G J))
      (G J) :=
    (analyticAt_unitAcousticJetMap (ypK := G J) α δ hs hm).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun j ↦ unitAcousticJetMap α δ (G j))
      ((fderiv ℝ (unitAcousticJetMap α δ) (G J)).comp proj) J :=
    hU.comp J hG
  have hev : ∀ᶠ j in 𝓝 J, graphTrialAcousticJetMap α δ z j = unitAcousticJetMap α δ (G j) :=
    Filter.eventually_of_mem ((isOpen_jet_nondeg z).mem_nhds ⟨hs, hm⟩) fun j hj ↦
      graphTrialAcousticJetMap_eq_unit α δ z j hj.1 hj.2
  have hfin : HasFDerivAt (graphTrialAcousticJetMap α δ z)
      ((fderiv ℝ (unitAcousticJetMap α δ) (G J)).comp proj) J :=
    hcomp.congr_of_eventuallyEq hev
  rw [hfin.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ (unitAcousticJetMap α δ) (G J)) (by
    ext <;> simp [proj])

/-- The scale-free jet consists of the spatial point and the first and
second derivatives of `ψ` in the base-zero chart. -/
def timeLineUnitJet (δ : ℝ) (ψ : ST → ℝ) (z : ST) : UnitJet :=
  (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1,
    (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.2)

/-- The scale-free direction of the shifted derivative basis vector `q`. -/
def timeLineUnitDirection (γ : ℝ) (q : Q) : UnitJet :=
  (0, (shiftedAcousticTubeJetBasis γ q).2.1, (shiftedAcousticTubeJetBasis γ q).2.2)

/-- At any nondegenerate jet, `graphTrialTimeLineCoefficient` equals the
derivative of `unitAcousticJetMap` along the shifted derivative basis vector. -/
theorem graphTrialTimeLineCoefficient_eq_unit (α δ γ : ℝ) (ψ : ST → ℝ) (q : Q) (z : ST)
    (hs : 1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0)
    (hm : unitAcousticMassSq
      (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1) ≠ 0) :
    graphTrialTimeLineCoefficient α δ γ ψ q z =
      fderiv ℝ (unitAcousticJetMap α δ) (timeLineUnitJet δ ψ z) (timeLineUnitDirection γ q) :=
  fderiv_graphTrialAcousticJetMap_eq_unit α δ z _ _ hs hm

end ScaleFreeAcoustic

section JetBounds

private theorem trialDegreeJet_zero_fst_eq_fderiv (δ : ℝ) (ψ : ST → ℝ) (z : ST) (i : Fin 4) :
    (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 i =
      fderiv ℝ ψ z (spacetimeBasisDirection i) := by
  simp [trialDegreeJet, trialDegreeField, acousticFieldDeriv, trialChartDirection]

private theorem trialDegreeJet_zero_snd_eq_fderiv (δ : ℝ) (ψ : ST → ℝ) (z : ST) (i j : Fin 4) :
    (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.2 i j =
      fderiv ℝ (fun x ↦ fderiv ℝ ψ x (spacetimeBasisDirection j)) z
        (spacetimeBasisDirection i) := by
  have he : trialDegreeField δ (spacetimeBasisDirection j).1 (trialChartDirection j) 0 ψ =
      fun x ↦ fderiv ℝ ψ x (spacetimeBasisDirection j) := by
    funext x
    simp [trialDegreeField, acousticFieldDeriv, trialChartDirection]
  simp only [trialDegreeJet, trialDegreeField, acousticFieldDeriv, trialChartDirection,
    Nat.cast_zero, zero_mul, sub_zero, he]

private theorem norm_spacetimeBasisDirection (i : Fin 4) :
    ‖spacetimeBasisDirection i‖ = 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [spacetimeBasisDirection_zero]
  · rw [spacetimeBasisDirection_succ, Prod.norm_def, norm_zero]
    simp

private theorem norm_trialDegreeJet_fst_le (δ : ℝ) (ψ : ST → ℝ) (z : ST) :
    ‖(trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1‖ ≤ ‖fderiv ℝ ψ z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [trialDegreeJet_zero_fst_eq_fderiv]
  calc
    ‖fderiv ℝ ψ z (spacetimeBasisDirection i)‖
      ≤ ‖fderiv ℝ ψ z‖ * ‖spacetimeBasisDirection i‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ ψ z‖ := by rw [norm_spacetimeBasisDirection, mul_one]

private theorem norm_trialDegreeJet_snd_le (δ : ℝ) {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ (2 : ℕ) ψ z) :
    ‖(trialDegreeJet δ rate trialChartDirection 0 ψ z).2.2‖ ≤ ‖iteratedFDeriv ℝ 2 ψ z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
  rw [trialDegreeJet_zero_snd_eq_fderiv]
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ.fderiv_right_succ (n := 1)).differentiableAt_one
  have he : fderiv ℝ (fun x ↦ fderiv ℝ ψ x (spacetimeBasisDirection j)) z
      (spacetimeBasisDirection i) =
      fderiv ℝ (fderiv ℝ ψ) z (spacetimeBasisDirection i) (spacetimeBasisDirection j) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection j)).hasFDerivAt.comp z
      hd.hasFDerivAt
    exact DFunLike.congr_fun h.fderiv (spacetimeBasisDirection i)
  rw [he]
  calc
    ‖fderiv ℝ (fderiv ℝ ψ) z (spacetimeBasisDirection i) (spacetimeBasisDirection j)‖
      ≤ ‖fderiv ℝ (fderiv ℝ ψ) z (spacetimeBasisDirection i)‖ * ‖spacetimeBasisDirection j‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) z‖ * ‖spacetimeBasisDirection i‖) *
        ‖spacetimeBasisDirection j‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ (fderiv ℝ ψ) z‖ := by
        simp [norm_spacetimeBasisDirection]
    _ = ‖iteratedFDeriv ℝ 2 ψ z‖ := by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

private theorem norm_fderiv_sub_le_of_iteratedFDerivWithin {R ε : ℝ} {ψ p : ST → ℝ}
    (hψ : ContDiffOn ℝ (48 : ℕ) ψ (Ω[R])) (hp : ContDiffOn ℝ (2 : ℕ) p (Ω[R]))
    (hclose : ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[R], ‖iteratedFDerivWithin ℝ j (ψ - p) (Ω[R]) z‖ ≤ ε)
    {z : ST} (hz : z ∈ Ω[R]) :
    ‖fderiv ℝ ψ z - fderiv ℝ p z‖ ≤ ε := by
  have hopen : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hψd : DifferentiableAt ℝ ψ z :=
    (hψ.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by decide)
  have hpd : DifferentiableAt ℝ p z :=
    (hp.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by decide)
  rw [← fderiv_sub hψd hpd, ← norm_iteratedFDeriv_one,
    ← iteratedFDerivWithin_of_isOpen 1 hopen hz]
  exact hclose 1 (by decide) z hz

private theorem norm_iteratedFDeriv_two_sub_le_of_iteratedFDerivWithin {R ε : ℝ} {ψ p : ST → ℝ}
    (hψ : ContDiffOn ℝ (48 : ℕ) ψ (Ω[R])) (hp : ContDiffOn ℝ (2 : ℕ) p (Ω[R]))
    (hclose : ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[R], ‖iteratedFDerivWithin ℝ j (ψ - p) (Ω[R]) z‖ ≤ ε)
    {z : ST} (hz : z ∈ Ω[R]) :
    ‖iteratedFDeriv ℝ 2 ψ z - iteratedFDeriv ℝ 2 p z‖ ≤ ε := by
  have hopen : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hψ2 : ContDiffAt ℝ (2 : ℕ) ψ z :=
    (hψ.contDiffAt (hopen.mem_nhds hz)).of_le (by exact_mod_cast (show 2 ≤ 48 by decide))
  have hp2 : ContDiffAt ℝ (2 : ℕ) p z := hp.contDiffAt (hopen.mem_nhds hz)
  rw [← iteratedFDeriv_sub_apply hψ2 hp2, ← iteratedFDerivWithin_of_isOpen 2 hopen hz]
  exact hclose 2 (by decide) z hz

private theorem continuousOn_trialDegreeJet_unit (δ : ℝ) {R : ℝ} {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ (2 : ℕ) ψ (Ω[R])) :
    ContinuousOn (timeLineUnitJet δ ψ) (Ω[R]) := by
  have hopen : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  unfold timeLineUnitJet
  refine continuousOn_snd.prodMk (ContinuousOn.prodMk ?_ ?_)
  · refine continuousOn_pi.mpr fun i ↦ ?_
    intro z hz
    have hψz := hψ.contDiffAt (hopen.mem_nhds hz)
    have hc : ContinuousAt (fun x ↦ fderiv ℝ ψ x (spacetimeBasisDirection i)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)).continuous.continuousAt.comp
        (hψz.fderiv_right_succ (n := 1)).continuousAt
    exact (hc.congr (.of_forall fun x ↦ (trialDegreeJet_zero_fst_eq_fderiv δ ψ x i).symm)).continuousWithinAt
  · refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    intro z hz
    have hψz := hψ.contDiffAt (hopen.mem_nhds hz)
    have h1 : ContDiffAt ℝ (1 : ℕ) (fun x ↦ fderiv ℝ ψ x (spacetimeBasisDirection j)) z :=
      (hψz.fderiv_right_succ (n := 1)).clm_apply contDiffAt_const
    have hc : ContinuousAt (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (spacetimeBasisDirection j)) x
        (spacetimeBasisDirection i)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)).continuous.continuousAt.comp
        (h1.fderiv_right (m := 0) (by simp)).continuousAt
    exact (hc.congr (.of_forall fun x ↦ (trialDegreeJet_zero_snd_eq_fderiv δ ψ x i j).symm)).continuousWithinAt

/-- Continuity of `graphTrialTimeLineCoefficient` on the open cylinder
`univ ×ˢ Metric.ball 0 R` when the jet stays on the nondegenerate region. -/
theorem continuousOn_graphTrialTimeLineCoefficient {R : ℝ} (α δ γ : ℝ) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ (2 : ℕ) ψ (Ω[R]))
    (hs : ∀ z ∈ Ω[R], 1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0)
    (hm : ∀ z ∈ Ω[R], unitAcousticMassSq
      (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1) ≠ 0)
    (q : Q) :
    ContinuousOn (graphTrialTimeLineCoefficient α δ γ ψ q) (Ω[R]) := by
  have hg : ContinuousOn (timeLineUnitJet δ ψ) (Ω[R]) := continuousOn_trialDegreeJet_unit δ hψ
  have hcomp : ContinuousOn (fun z : ST ↦ fderiv ℝ (unitAcousticJetMap α δ)
      (timeLineUnitJet δ ψ z) (timeLineUnitDirection γ q)) (Ω[R]) := fun z hz ↦
    ContinuousAt.comp_continuousWithinAt
      (continuousAt_fderiv_unitAcousticJetMap_apply α δ (ypK := timeLineUnitJet δ ψ z)
        (hs z hz) (hm z hz) (timeLineUnitDirection γ q)) (hg z hz)
  exact hcomp.congr fun z hz ↦
    graphTrialTimeLineCoefficient_eq_unit α δ γ ψ q z (hs z hz) (hm z hz)

end JetBounds

section LocalizationAndBounds

/-- Measurable localization of `graphTrialTimeLineCoefficient` to the open
cylinder `univ ×ˢ Metric.ball 0 R`. It equals the coefficient on the cylinder
and vanishes outside it. -/
def timeLineLocalizedCoefficient (R α δ γ : ℝ) (ψ : ST → ℝ) (q : Q) (z : ST) : ℝ :=
  (Ω[R]).indicator (graphTrialTimeLineCoefficient α δ γ ψ q) z

/-- Inside the open cylinder, `timeLineLocalizedCoefficient` agrees pointwise
with `graphTrialTimeLineCoefficient`. -/
theorem timeLineLocalizedCoefficient_eq_of_mem {R α δ γ : ℝ} {ψ : ST → ℝ} {q : Q} {z : ST}
    (hz : z ∈ Ω[R]) :
    timeLineLocalizedCoefficient R α δ γ ψ q z =
      graphTrialTimeLineCoefficient α δ γ ψ q z :=
  indicator_of_mem hz _

/-- Global Borel measurability of `timeLineLocalizedCoefficient` from
open-cylinder continuity alone. -/
theorem measurable_timeLineLocalizedCoefficient {R α δ γ : ℝ} {ψ : ST → ℝ} {q : Q}
    (hcont : ContinuousOn (graphTrialTimeLineCoefficient α δ γ ψ q) (Ω[R])) :
    Measurable (timeLineLocalizedCoefficient R α δ γ ψ q) := by
  have hopen : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  apply measurable_of_isOpen
  intro s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : timeLineLocalizedCoefficient R α δ γ ψ q ⁻¹' s =
        (Ω[R] ∩ graphTrialTimeLineCoefficient α δ γ ψ q ⁻¹' s) ∪ (Ω[R])ᶜ := by
      ext z
      by_cases hz : z ∈ Ω[R]
      · simp [timeLineLocalizedCoefficient, hz]
      · simp [timeLineLocalizedCoefficient, hz, h0]
    rw [hpre]
    exact (hcont.isOpen_inter_preimage hopen hs).measurableSet.union
      hopen.measurableSet.compl
  · have hpre : timeLineLocalizedCoefficient R α δ γ ψ q ⁻¹' s =
        Ω[R] ∩ graphTrialTimeLineCoefficient α δ γ ψ q ⁻¹' s := by
      ext z
      by_cases hz : z ∈ Ω[R]
      · simp [timeLineLocalizedCoefficient, hz]
      · simp [timeLineLocalizedCoefficient, hz, h0]
    rw [hpre]
    exact (hcont.isOpen_inter_preimage hopen hs).measurableSet

/-- Open-cylinder continuity of `timeLineLocalizedCoefficient`. -/
theorem continuousOn_timeLineLocalizedCoefficient {R α δ γ : ℝ} {ψ : ST → ℝ} {q : Q}
    (hcont : ContinuousOn (graphTrialTimeLineCoefficient α δ γ ψ q) (Ω[R])) :
    ContinuousOn (timeLineLocalizedCoefficient R α δ γ ψ q) (Ω[R]) :=
  hcont.congr fun _ hz ↦ timeLineLocalizedCoefficient_eq_of_mem hz

/-- Theorem 3(ii). Uniform first and second derivative bounds and absolute lower bounds on the
reference slope and scale-free mass square give a common perturbation threshold `ε₀`. For each
admissible perturbation with `ε ∈ Ioo 0 ε₀`, the raw and localized coefficients are continuous and
individually essentially bounded on the cylinder. The localized coefficients are globally
measurable, and the absolute slope and mass square are bounded below by `m₁ / 2` and `m₂ / 2`,
respectively. -/
theorem exists_eps_perturbed_timeLine_coefficient_bounds
    {α R δmax γmax : ℝ}
    {profile : ℝ → ST → ℝ} {P₁ P₂ m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hprof_reg : ∀ δ ∈ Icc 0 δmax, ContDiffOn ℝ (2 : ℕ) (profile δ) (Ω[R]))
    (hprof_d1 : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R], ‖fderiv ℝ (profile δ) z‖ ≤ P₁)
    (hprof_d2 : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ 2 (profile δ) z‖ ≤ P₂)
    (hprof_slope : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R],
      m₁ ≤ |1 + fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)|)
    (hprof_mass : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))|) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
        ContDiffOn ℝ (48 : ℕ) ψ (Ω[R]) →
        (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[R],
          ‖iteratedFDerivWithin ℝ j (ψ - profile δ) (Ω[R]) z‖ ≤ ε) →
        let c := graphTrialTimeLineCoefficient α δ γ ψ
        let cLoc := timeLineLocalizedCoefficient R α δ γ ψ
        (∀ q, Measurable (cLoc q)) ∧
        (∀ q, ContinuousOn (c q) (Ω[R])) ∧
        (∀ q, ContinuousOn (cLoc q) (Ω[R])) ∧
        (∀ q, MemLp (c q) ∞ (μ[R])) ∧
        (∀ q, MemLp (cLoc q) ∞ (μ[R])) ∧
        (∀ z ∈ Ω[R],
          m₁ / 2 ≤ |1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0| ∧
          m₂ / 2 ≤ |unitAcousticMassSq
            (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1)|) := by
  let S_mass : Set (Space × (Fin 4 → ℝ)) :=
    (Metric.closedBall (0 : Space) R ×ˢ Metric.closedBall (0 : Fin 4 → ℝ) (P₁ + 1)) ∩
      {yp | m₁ / 2 ≤ |1 + yp.2 0|}
  have hS_mass_compact : IsCompact S_mass :=
    ((isCompact_closedBall (0 : Space) R).prod
      (isCompact_closedBall (0 : Fin 4 → ℝ) (P₁ + 1))).inter_right
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.add ((continuous_apply 0).comp continuous_snd))))
  have hS_mass_cont : ContinuousOn unitAcousticMassSq S_mass := by
    intro yp hyp
    have hne : 1 + yp.2 0 ≠ 0 := by
      intro hz
      have hle : m₁ / 2 ≤ 0 := by simpa [hz] using hyp.2
      linarith
    exact (continuousAt_unitAcousticMassSq hne).continuousWithinAt
  have hS_mass_uc : UniformContinuousOn unitAcousticMassSq S_mass :=
    hS_mass_compact.uniformContinuousOn_of_continuous hS_mass_cont
  obtain ⟨η, hη_pos, hη_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hS_mass_uc (m₂ / 2) (by positivity)
  let ε₀ : ℝ := min 1 (min (m₁ / 2) η)
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (lt_min (by positivity) hη_pos)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε δ hδ' γ _ ψ hψ hclose
  have hε_one : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hε_m₁ : ε ≤ m₁ / 2 := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_η : ε < η := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hopen : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hψ2 : ContDiffOn ℝ (2 : ℕ) ψ (Ω[R]) :=
    hψ.of_le (by exact_mod_cast (show 2 ≤ 48 by decide))
  have hnondeg : ∀ z ∈ Ω[R],
      m₁ / 2 ≤ |1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0| ∧
      m₂ / 2 ≤ |unitAcousticMassSq
        (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1)| := by
    intro z hz
    have hd1_diff : ‖fderiv ℝ ψ z - fderiv ℝ (profile δ) z‖ ≤ ε :=
      norm_fderiv_sub_le_of_iteratedFDerivWithin hψ (hprof_reg δ hδ') hclose hz
    have hp_val (i : Fin 4) :
        |(trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 i -
          fderiv ℝ (profile δ) z (spacetimeBasisDirection i)| ≤ ε := by
      rw [trialDegreeJet_zero_fst_eq_fderiv]
      change ‖(fderiv ℝ ψ z - fderiv ℝ (profile δ) z) (spacetimeBasisDirection i)‖ ≤ ε
      calc
        ‖(fderiv ℝ ψ z - fderiv ℝ (profile δ) z) (spacetimeBasisDirection i)‖
          ≤ ‖fderiv ℝ ψ z - fderiv ℝ (profile δ) z‖ * ‖spacetimeBasisDirection i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ ψ z - fderiv ℝ (profile δ) z‖ := by
            rw [norm_spacetimeBasisDirection, mul_one]
        _ ≤ ε := hd1_diff
    have hslope : m₁ / 2 ≤ |1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0| := by
      have hp0 := hp_val 0
      have hbase := hprof_slope δ hδ' z hz
      have htri : |1 + fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)| -
          |(trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 -
            fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)| ≤
          |1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0| := by
        calc
          _ = |(1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0) -
                ((trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 -
                  fderiv ℝ (profile δ) z (spacetimeBasisDirection 0))| -
              |(trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 -
                fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)| := by ring_nf
          _ ≤ _ := sub_le_iff_le_add.mpr (abs_sub _ _)
      linarith
    have hψ_d1_norm : ‖fderiv ℝ ψ z‖ ≤ P₁ + 1 := by
      have h := norm_le_norm_sub_add (fderiv ℝ ψ z) (fderiv ℝ (profile δ) z)
      linarith [hprof_d1 δ hδ' z hz]
    have hmem_ψ : (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1) ∈ S_mass := by
      refine ⟨⟨Metric.ball_subset_closedBall hz.2, ?_⟩, hslope⟩
      exact Metric.mem_closedBall.mpr
        (by simpa [dist_zero_right] using (norm_trialDegreeJet_fst_le δ ψ z).trans hψ_d1_norm)
    have hmem_p : (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i)) ∈ S_mass := by
      refine ⟨⟨Metric.ball_subset_closedBall hz.2, ?_⟩, ?_⟩
      · refine Metric.mem_closedBall.mpr ?_
        rw [dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg (by
          have := (norm_nonneg _).trans (hprof_d1 δ hδ' z hz); linarith)).mpr fun i ↦ ?_
        calc
          ‖fderiv ℝ (profile δ) z (spacetimeBasisDirection i)‖
            ≤ ‖fderiv ℝ (profile δ) z‖ * ‖spacetimeBasisDirection i‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (profile δ) z‖ := by rw [norm_spacetimeBasisDirection, mul_one]
          _ ≤ P₁ + 1 := by linarith [hprof_d1 δ hδ' z hz]
      · exact (by linarith : m₁ / 2 ≤ m₁).trans (hprof_slope δ hδ' z hz)
    have hdist : dist (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1)
        (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i)) < η := by
      have hle : dist (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1)
          (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i)) ≤ ε := by
        rw [Prod.dist_eq, dist_self]
        refine max_le hε.1.le ?_
        rw [dist_eq_norm]
        exact (pi_norm_le_iff_of_nonneg hε.1.le).mpr hp_val
      exact hle.trans_lt hε_η
    have hm_diff : |unitAcousticMassSq (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1) -
        unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))| <
        m₂ / 2 := by
      simpa [Real.dist_eq] using hη_uc _ hmem_ψ _ hmem_p hdist
    have hmass : m₂ / 2 ≤
        |unitAcousticMassSq (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1)| := by
      have hbase := hprof_mass δ hδ' z hz
      have htri : |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))| -
          |unitAcousticMassSq (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1) -
            unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))| ≤
          |unitAcousticMassSq (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1)| := by
        have h := abs_sub_abs_le_abs_sub
          (unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i)))
          (unitAcousticMassSq (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1))
        rw [abs_sub_comm] at h
        linarith
      linarith
    exact ⟨hslope, hmass⟩
  have hs_ne : ∀ z ∈ Ω[R], 1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0 := by
    intro z hz h0
    have hle : m₁ / 2 ≤ 0 := by simpa [h0] using (hnondeg z hz).1
    linarith
  have hm_ne : ∀ z ∈ Ω[R], unitAcousticMassSq
      (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1) ≠ 0 := by
    intro z hz h0
    have hle : m₂ / 2 ≤ 0 := by simpa [h0] using (hnondeg z hz).2
    linarith
  have hcont : ∀ q, ContinuousOn (graphTrialTimeLineCoefficient α δ γ ψ q) (Ω[R]) :=
    fun q ↦ continuousOn_graphTrialTimeLineCoefficient α δ γ hψ2 hs_ne hm_ne q
  have hmeas : ∀ q, Measurable (timeLineLocalizedCoefficient R α δ γ ψ q) :=
    fun q ↦ measurable_timeLineLocalizedCoefficient (hcont q)
  have hcontLoc : ∀ q, ContinuousOn (timeLineLocalizedCoefficient R α δ γ ψ q) (Ω[R]) :=
    fun q ↦ continuousOn_timeLineLocalizedCoefficient (hcont q)
  let K_unit : Set UnitJet :=
    (Metric.closedBall (0 : Space) R ×ˢ
      Metric.closedBall (0 : Fin 4 → ℝ) (P₁ + 1) ×ˢ
      Metric.closedBall (0 : Fin 4 → Fin 4 → ℝ) (P₂ + 1)) ∩
      {ypK | m₁ / 2 ≤ |1 + ypK.2.1 0| ∧ m₂ / 2 ≤ |unitAcousticMassSq (ypK.1, ypK.2.1)|}
  have hK_compact : IsCompact K_unit := by
    refine ((isCompact_closedBall (0 : Space) R).prod
      ((isCompact_closedBall (0 : Fin 4 → ℝ) (P₁ + 1)).prod
        (isCompact_closedBall (0 : Fin 4 → Fin 4 → ℝ) (P₂ + 1)))).inter_right ?_
    refine IsSeqClosed.isClosed fun u ypK hu hlim ↦ ?_
    have h1 : m₁ / 2 ≤ |1 + ypK.2.1 0| :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.add
          ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))))).mem_of_tendsto hlim
        (Eventually.of_forall fun n ↦ (hu n).1)
    have hne : 1 + ypK.2.1 0 ≠ 0 := by
      intro h0
      have hle : m₁ / 2 ≤ 0 := by simpa [h0] using h1
      linarith
    have hc : ContinuousAt (fun x : UnitJet ↦ |unitAcousticMassSq (x.1, x.2.1)|) ypK :=
      continuous_abs.continuousAt.comp
        ((continuousAt_unitAcousticMassSq hne).comp
          ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt :
            ContinuousAt (fun x : UnitJet ↦ (x.1, x.2.1)) ypK))
    have h2 : m₂ / 2 ≤ |unitAcousticMassSq (ypK.1, ypK.2.1)| :=
      ge_of_tendsto (hc.tendsto.comp hlim) (Eventually.of_forall fun n ↦ (hu n).2)
    exact ⟨h1, h2⟩
  have hbound : ∀ q, MemLp (graphTrialTimeLineCoefficient α δ γ ψ q) ∞ (μ[R]) := by
    intro q
    let w : UnitJet := (0, (shiftedAcousticTubeJetBasis γ q).2.1,
      (shiftedAcousticTubeJetBasis γ q).2.2)
    have hcf : ContinuousOn (fun ypK : UnitJet ↦ ‖fderiv ℝ (unitAcousticJetMap α δ) ypK w‖) K_unit := by
      intro ypK hypK
      have hs' : 1 + ypK.2.1 0 ≠ 0 := by
        intro h0
        have hle : m₁ / 2 ≤ 0 := by simpa [h0] using hypK.2.1
        linarith
      have hm' : unitAcousticMassSq (ypK.1, ypK.2.1) ≠ 0 := by
        intro h0
        have hle : m₂ / 2 ≤ 0 := by simpa [h0] using hypK.2.2
        linarith
      exact ((continuousAt_fderiv_unitAcousticJetMap_apply α δ hs' hm' w).norm).continuousWithinAt
    obtain ⟨M, hM⟩ := (hK_compact.image_of_continuousOn hcf).bddAbove
    refine memLp_top_of_bound ((hcont q).aestronglyMeasurable hopen.measurableSet) M ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    have hψ_d1_norm : ‖fderiv ℝ ψ z‖ ≤ P₁ + 1 := by
      have hd1_diff := norm_fderiv_sub_le_of_iteratedFDerivWithin hψ (hprof_reg δ hδ') hclose hz
      have h := norm_le_norm_sub_add (fderiv ℝ ψ z) (fderiv ℝ (profile δ) z)
      linarith [hprof_d1 δ hδ' z hz]
    have hψ_d2_norm : ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ P₂ + 1 := by
      have hd2_diff := norm_iteratedFDeriv_two_sub_le_of_iteratedFDerivWithin hψ (hprof_reg δ hδ') hclose hz
      have h := norm_le_norm_sub_add (iteratedFDeriv ℝ 2 ψ z) (iteratedFDeriv ℝ 2 (profile δ) z)
      linarith [hprof_d2 δ hδ' z hz]
    have hψz2 : ContDiffAt ℝ (2 : ℕ) ψ z := hψ2.contDiffAt (hopen.mem_nhds hz)
    have hmem_K : (z.2, (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1,
        (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.2) ∈ K_unit :=
      ⟨⟨Metric.ball_subset_closedBall hz.2,
        Metric.mem_closedBall.mpr
          (by simpa [dist_zero_right] using (norm_trialDegreeJet_fst_le δ ψ z).trans hψ_d1_norm),
        Metric.mem_closedBall.mpr
          (by simpa [dist_zero_right] using (norm_trialDegreeJet_snd_le δ hψz2).trans hψ_d2_norm)⟩,
        hnondeg z hz⟩
    rw [graphTrialTimeLineCoefficient_eq_unit α δ γ ψ q z (hs_ne z hz) (hm_ne z hz)]
    exact hM ⟨_, hmem_K, rfl⟩
  have hboundLoc : ∀ q, MemLp (timeLineLocalizedCoefficient R α δ γ ψ q) ∞ (μ[R]) := fun q ↦
    (hbound q).ae_eq (by
      filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
      exact (timeLineLocalizedCoefficient_eq_of_mem hz).symm)
  exact ⟨hmeas, hcont, hcontLoc, hbound, hboundLoc, hnondeg⟩

end LocalizationAndBounds

section Consumer

private theorem acousticSegmentOperator_eq_ordered_sum_ae_local
    {k : ℕ} (hk : 2 ≤ k) {I : Set ℝ} {B : Set Space}
    (c : Q → ST → ℝ) (b : AcousticMultiIndex k → Lp ℝ ∞ (volume.restrict (I ×ˢ B)))
    (hb : ∀ a, (b a : ST → ℝ) =ᵐ[volume.restrict (I ×ˢ B)]
      acousticTubeCentralCoefficient hk (fun q (z : ST × ℝ) ↦ c q z.1) a)
    (u : AcousticSegmentJet k I B) :
    (acousticSegmentOperator b u : ST → ℝ) =ᵐ[volume.restrict (I ×ˢ B)]
      fun z ↦ ∑ q, c q z * u (acousticTubeJetMultiIndex hk q) z := by
  classical
  filter_upwards [acousticSegmentOperator_apply_ae b u, ae_all_iff.mpr hb] with z hz hbz
  rw [hz]
  simp_rw [hbz, acousticTubeCentralCoefficient, Finset.sum_mul]
  let f := acousticTubeJetMultiIndex hk
  let S := Finset.univ.filter (fun a : AcousticMultiIndex k ↦ a.order ≤ 2)
  have hf (q : Q) (_ : q ∈ (Finset.univ : Finset Q)) : f q ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, acousticTubeJetMultiIndex_order_le hk q⟩
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun q ↦ c q z * u (f q) z)]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun q hq ↦ by
    rw [(Finset.mem_filter.mp hq).2]

private theorem exists_localized_timeLine_solution_on_exhaustion_balls
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1))
    (he : planarDet v e ≠ 0) {R : ℝ} (hR : 0 < R)
    {m : ℕ} (hm : 2 ≤ m + 1) (c : Q → ST → ℝ)
    (F : ∀ k : ℕ, AcousticSegmentJet m univ (Metric.ball (0 : Space) (timeLineExhaustionRadius R k)))
    (hmeas : ∀ q, Measurable (c q))
    (hcont : ∀ q, ContinuousOn (c q) (Ω[R]))
    (hbound : ∀ q, MemLp (c q) ∞ (μ[R]))
    {C : ℝ} (hC : 0 ≤ C)
    (hSolve : ∀ (k n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
      let D := Metric.ball (0 : Space) (timeLineExhaustionRadius R k)
      let ν := (ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]
      ∃ U : AcousticWeakTubeJet (m + 1) I[n] D ν,
        IsAcousticDirichletTubeJet chart[r] U ∧
        (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ D)).prod ν,
          |z.2| < r / 2 →
          ∑ q, torusCoefficientInsertion v e ((n : ℝ) + 1) r (c q)
              (torusTube v e (z.1.1, z.2)) z.1.2 *
              U (acousticTubeJetMultiIndex hm q) z =
            χ z.2 * acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet (F k)
              (AcousticMultiIndex.zero m) z.1) ∧
        ‖U‖ ≤ C * ‖acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet (F k)‖) :
    ∀ k : ℕ, ∃ u : AcousticSegmentJet (m + 1) univ
        (Metric.ball (0 : Space) (timeLineExhaustionRadius R k)),
      IsAcousticDirichletJet u ∧ ‖u‖ ≤ C * ‖F k‖ ∧
      (∀ᵐ z ∂volume.restrict ((univ : Set ℝ) ×ˢ
          Metric.ball (0 : Space) (timeLineExhaustionRadius R k)),
        ∑ q, c q z * u (acousticTubeJetMultiIndex hm q) z = F k (AcousticMultiIndex.zero m) z) := by
  classical
  intro k
  let ρ := timeLineExhaustionRadius R k
  have hρR : ρ < R := timeLineExhaustionRadius_lt hR k
  let c₀ := timeLineLocalizedBaseZero (0 : Space) ρ R c
  let d₁ (q : Q) (z : ST) := c q z - c₀ q (z, 0)
  let μ := volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball (0 : Space) ρ)
  let g := acousticTubeCentralCoefficient hm (fun q (z : ST × ℝ) ↦ c q z.1)
  have hg (a : AcousticMultiIndex (m + 1)) : MemLp (g a) ∞ μ :=
    memLp_finsetSum _ (fun q _ ↦ memLp_restrict_ball_of_lt hρR.le (hbound q))
  let b (a : AcousticMultiIndex (m + 1)) := (hg a).toLp (g a)
  have hbg (a : AcousticMultiIndex (m + 1)) : (b a : ST → ℝ) =ᵐ[μ] g a :=
    MemLp.coeFn_toLp _
  have hcenter : ∀ a, (b a : ST → ℝ) =ᵐ[μ]
      acousticTubeCentralCoefficient hm (fun q z ↦ c₀ q z + d₁ q z.1) a := by
    intro a
    refine (hbg a).trans (.of_forall fun z ↦ ?_)
    simp only [g, acousticTubeCentralCoefficient, d₁, add_sub_cancel]
  obtain ⟨u, hu, hEq, hnorm⟩ := exists_acoustic_line_solution_of_continuous_weak_jacobian_tubes
    hv hirr he hm b (F k) c₀
    (measurable_timeLineLocalizedBaseZero (0 : Space) ρ R hmeas)
    (continuousOn_timeLineLocalizedBaseZero hρR c)
    d₁
    (fun q ↦ continuous_sub_timeLineLocalizedBaseZero hρR (hcont q))
    hcenter hC (by
      intro n r χ hr hi hχ hcompact hs hn
      obtain ⟨U, hU, hUeq, hUnorm⟩ := hSolve k n r χ hr hi hχ hcompact hs hn
      refine ⟨U, hU, ?_, hUnorm⟩
      let D := Metric.ball (0 : Space) ρ
      let ν := (ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]
      have hmem : ∀ᵐ z ∂(volume.restrict (I[n] ×ˢ D)).prod ν, z.1 ∈ I[n] ×ˢ D :=
        Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet))
      filter_upwards [hUeq, hmem] with z hz hzm hzη
      have ha : |z.1.1| ≤ (n : ℝ) + 1 := by
        have hat : z.1.1 ∈ I[n] := hzm.1
        exact (show |z.1.1| < (n : ℝ) + 1 from by
          simpa [Metric.mem_ball, Real.dist_eq] using hat).le
      rw [← hz hzη]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [acousticTubeCoefficientWithInsertion_timeLineLocalizedBaseZero_eq_baseZero
          (by positivity) hr hi hρR c q ha hzη.le hzm.2])
  refine ⟨u, hu, hnorm, ?_⟩
  have h := acousticSegmentOperator_eq_ordered_sum_ae_local hm c b hbg u
  rw [hEq] at h
  exact h.symm

/-- Theorem 3(ii). The directional tube solves at order 40 give a Dirichlet 41-jet solution for each
perturbation within `ε` in `C⁴⁸`, each compatible source, each exhaustion ball, and each injective
torus chart with a normalized bump. The bound uses one constant `C` for all these choices.
-/
@[expose] def TimeLineCloseTubeSolves (v e : ℝ × ℝ) (α R : ℝ) (hR : 0 < R) (profile : ℝ → ST → ℝ)
    (δmax γmax ε C : ℝ) : Prop :=
  let B := Metric.ball (0 : Space) R
  ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
    ContDiffOn ℝ (48 : ℕ) ψ (Ω[R]) →
    (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[R],
      ‖iteratedFDerivWithin ℝ j (ψ - profile δ) (Ω[R]) z‖ ≤ ε) →
    let c := timeLineLocalizedCoefficient R α δ γ ψ
    ∀ F : AcousticSegmentJet 40 univ B,
      (∀ (a b : AcousticMultiIndex 40) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[R]) i (F a) (F b)) →
      ∀ (k n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
        InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
        eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
        let D := Metric.ball (0 : Space) (timeLineExhaustionRadius R k)
        let ν := (ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]
        let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet
          (timeLineExhaustionSourceJet hR k F)
        ∃ U : AcousticWeakTubeJet 41 I[n] D ν,
          IsAcousticDirichletTubeJet chart[r] U ∧
          (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ D)).prod ν,
            |z.2| < r / 2 →
            ∑ q, torusCoefficientInsertion v e ((n : ℝ) + 1) r (c q)
                (torusTube v e (z.1.1, z.2)) z.1.2 *
                U (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) q) z =
              χ z.2 * Fs (AcousticMultiIndex.zero 40) z.1) ∧
          ‖U‖ ≤ C * ‖Fs‖

/-- Shrinking the perturbation size keeps the tube solves. -/
theorem TimeLineCloseTubeSolves.mono {v e : ℝ × ℝ} {α R : ℝ} {hR : 0 < R}
    {profile : ℝ → ST → ℝ} {δmax γmax ε ε' C : ℝ}
    (h : TimeLineCloseTubeSolves v e α R hR profile δmax γmax ε C) (hε : ε' ≤ ε) :
    TimeLineCloseTubeSolves v e α R hR profile δmax γmax ε' C :=
  fun δ hδ γ hγ ψ hψ hclose ↦
    h δ hδ γ hγ ψ hψ fun j hj z hz ↦ (hclose j hj z hz).trans hε

/-- Theorem 3(ii), at order 40. For a `C⁴⁸` reference profile on the cylinder with uniform first and
second derivative bounds and uniform absolute lower bounds on the slope and scale-free mass square,
directional tube solves for all perturbations within some `ε₁ > 0` give the graph carrier time-line
right inverse. For each admitted `δ`, the perturbation class contains `profile δ` itself.
-/
theorem graphCarrierTimeLineRightInverse_of_profile_bounds_and_tube_solves
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} (hR : 0 < R) {profile : ℝ → ST → ℝ}
    {δmax γmax P₁ P₂ m₁ m₂ : ℝ}
    (hδ : 0 < δmax) (hγ : 0 < γmax) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hprof_reg : ∀ δ ∈ Icc 0 δmax, ContDiffOn ℝ (48 : ℕ) (profile δ) (Ω[R]))
    (hprof_d1 : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R], ‖fderiv ℝ (profile δ) z‖ ≤ P₁)
    (hprof_d2 : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ 2 (profile δ) z‖ ≤ P₂)
    (hprof_slope : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R],
      m₁ ≤ |1 + fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)|)
    (hprof_mass : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))|)
    (hTube : ∃ ε₁ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      TimeLineCloseTubeSolves v e α R hR profile δmax γmax ε₁ C) :
    GraphCarrierTimeLineRightInverse α R profile := by
  have hprof_reg₂ : ∀ δ ∈ Icc 0 δmax, ContDiffOn ℝ (2 : ℕ) (profile δ) (Ω[R]) :=
    fun δ hδ' ↦ (hprof_reg δ hδ').of_le (by exact_mod_cast (show 2 ≤ 48 by decide))
  obtain ⟨ε₁, hε₁, C, hC, hsolve⟩ := hTube
  obtain ⟨ε₀, hε₀, hcoeff⟩ := exists_eps_perturbed_timeLine_coefficient_bounds
    (α := α) (γmax := γmax) hm₁ hm₂ hprof_reg₂ hprof_d1 hprof_d2 hprof_slope hprof_mass
  let ε : ℝ := min (ε₀ / 2) ε₁
  have hε : ε ∈ Ioo 0 ε₀ :=
    ⟨lt_min (half_pos hε₀) hε₁, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
  refine ⟨δmax, hδ, γmax, hγ, ε, hε.1, C, hC, ?_⟩
  intro δ hδ' γ hγ' ψ hψ hclose F hF
  obtain ⟨hmeas, _, hcontLoc, _, hboundLoc, _⟩ := hcoeff ε hε δ hδ' γ hγ' ψ hψ hclose
  let cLoc := timeLineLocalizedCoefficient R α δ γ ψ
  obtain ⟨x, hx, hnorm, heq⟩ := exists_timeLine_fullBall_solution_of_exhaustion
    (by decide : 2 ≤ 40 + 1) hR cLoc hboundLoc F hC
    (exists_localized_timeLine_solution_on_exhaustion_balls hv hirr he hR
      (by decide : 2 ≤ 40 + 1) cLoc
      (fun k ↦ timeLineExhaustionSourceJet hR k F)
      hmeas hcontLoc hboundLoc hC
      ((hsolve.mono (min_le_right _ _)) δ hδ' γ hγ' ψ hψ hclose F hF))
  have hopen : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  refine ⟨x, hx.1, ?_, hnorm⟩
  filter_upwards [heq, ae_restrict_mem hopen.measurableSet] with z hz hzΩ
  rw [← hz]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [show cLoc q z = graphTrialTimeLineCoefficient α δ γ ψ q z from
      timeLineLocalizedCoefficient_eq_of_mem hzΩ]

end Consumer

end NLW
