module

public import NLW.Acoustic.VanishCloseReadoutWindow
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.FieldSimp

/-! # The frozen magnitude slot on the finite face

(8.8) and (8.13), for step 1 of the proof of Proposition 8.1.

The extraction records magnitudes for a smooth comparison metric `Bcomp`, while the rays of (8.13)
use the limiting graph metric. The slot `vanishCloseFrozenMagnitude` multiplies the recorded
magnitude by the ratio of the two lengths of the direction (`VanishCloseSymbolsCompare`).

* `logFaceRayToTorus_frozenMagnitude`: with this slot the ray state projects to
  the covector which was extracted, independently of the limiting metric.
* `GraphJoinPlateauLimitSymbols.exists_smooth_window_readout`: for every windowed
  ray test there are smooth symbols uniformly close to the readout of the actual
  field on the finite face and uniformly small on the infinite-frequency face.
  Only the `C²` symbols are used.
* `GraphJoinFailureSequence.vanishClose_positionWindowLaw_of_pairings`: the
  windowed two-measure identity from the finite-scale pairings alone.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology NNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Slot

/-- The magnitude of the extracted covector in the limiting graph metric, on the
finite face. -/
@[expose] def vanishCloseFrozenMagnitude {Rad : ℝ} (L : GraphJoinPlateauLimitSymbols Rad)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (x : WeylTestAmbient) : ℝ :=
  vanishCloseFactor L Bcomp x * graphJoinCompactMagnitude x

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

theorem measurable_vanishCloseFrozenMagnitude (hB : Continuous Bcomp) :
    Measurable (vanishCloseFrozenMagnitude L Bcomp) := by
  have hd : Continuous fun x : WeylTestAmbient ↦ x.2.2.1 := continuous_snd.snd.fst
  have hq {A : WeylTestAmbient → Space →L[ℝ] Space} (hA : Continuous A) :
      Continuous fun x ↦ vanishCloseQuad (A x) x.2.2.1 :=
    ((hA.clm_apply hd).inner hd).add (continuous_const.sub (hd.norm.pow 2))
  have hb := hq (A := fun x ↦ L.b (L.p₀, graphJoinChartPhase x.1, x.2.1))
    (L.smooth_metric.continuous.comp (continuous_const.prodMk
      ((graphJoinChartPhaseCLM.continuous.comp continuous_fst).prodMk continuous_snd.fst)))
  have hc := hq (A := fun x ↦ Bcomp (x.1, x.2.1))
    (hB.comp (continuous_fst.prodMk continuous_snd.fst))
  have hr : Measurable (vanishCloseRatio L Bcomp) :=
    Real.continuous_sqrt.measurable.comp (hb.measurable.div hc.measurable)
  exact (Measurable.ite (measurableSet_lt measurable_const hr) hr measurable_const).mul
    measurable_graphJoinCompactMagnitude

/-- At infinite frequency the frozen slot takes the junk value zero, which lies in
no window. -/
theorem vanishCloseFrozenMagnitude_of_infinite {x : WeylTestAmbient} (hx : x.2.2.2.1 = 1) :
    vanishCloseFrozenMagnitude L Bcomp x = 0 := by
  rw [vanishCloseFrozenMagnitude, graphJoinCompactMagnitude, hx, sub_self, div_zero, mul_zero]

variable {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
  (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))

include hκ₀ hell

private theorem frozen_forms_pos (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) :
    0 < ⟪L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ ∧
      0 < ⟪Bcomp (x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ := by
  have hmem : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  refine ⟨L.metric_pos _ (vanishClose_chartPhase_mem x) _ hmem.2.1 _
    (mem_sphere_zero_iff_norm.mpr hx), ?_⟩
  have h := hell x.val.1 hmem.1 x.val.2.1 x.val.2.2.1
  rw [hx, one_pow, mul_one, real_inner_comm] at h
  exact hκ₀.trans_le h

/-- (8.8): with the frozen magnitude slot, the ray state of a unit-direction carrier point projects
to the covector of comparison length `graphJoinCompactMagnitude` in that direction. The limiting
metric has dropped out, so this is the covector seen by the extraction. -/
theorem logFaceRayToTorus_frozenMagnitude (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) :
    logFaceRayToTorus L.k (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) =
      (graphJoinChartPhase x.val.1, x.val.2.1,
        (graphJoinCompactMagnitude x.val /
          Real.sqrt ⟪Bcomp (x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ) • x.val.2.2.1) := by
  obtain ⟨h₁, h₂⟩ := frozen_forms_pos L hκ₀ hell x hx
  rw [logFaceRayToTorus_apply, logFaceRayToResolved_graphJoinRayCoordinates,
    graphJoinRayCoordinates_magnitude, hx, inv_one, one_smul, vanishCloseFrozenMagnitude,
    vanishCloseFactor_eq L Bcomp hκ₀ hell x hx, Real.sqrt_div h₁.le]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change ((Real.sqrt _ / Real.sqrt _ * _) / Real.sqrt _) • x.val.2.2.1 = _
  congr 1
  have key {s t m : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) : s / t * m / s = m / t := by
    field_simp
  exact key (Real.sqrt_pos.mpr h₁).ne' (Real.sqrt_pos.mpr h₂).ne'

private theorem continuousOn_factor (hB : Continuous Bcomp) :
    ContinuousOn (vanishCloseFactor L Bcomp)
      {x : WeylTestAmbient | x ∈ (Carrier outer) ∧ ‖x.2.2.1‖ = 1} := by
  have hd : Continuous fun x : WeylTestAmbient ↦ x.2.2.1 := continuous_snd.snd.fst
  have hb : Continuous fun x : WeylTestAmbient ↦
      ⟪L.b (L.p₀, graphJoinChartPhase x.1, x.2.1) x.2.2.1, x.2.2.1⟫_ℝ :=
    ((L.smooth_metric.continuous.comp (continuous_const.prodMk
      ((graphJoinChartPhaseCLM.continuous.comp continuous_fst).prodMk
        continuous_snd.fst))).clm_apply hd).inner hd
  have hc : Continuous fun x : WeylTestAmbient ↦ ⟪Bcomp (x.1, x.2.1) x.2.2.1, x.2.2.1⟫_ℝ :=
    ((hB.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply hd).inner hd
  refine ContinuousOn.congr (Real.continuous_sqrt.comp_continuousOn
    (hb.continuousOn.div hc.continuousOn fun x hx ↦
      (frozen_forms_pos L hκ₀ hell ⟨x, hx.1⟩ hx.2).2.ne')) fun x hx ↦ ?_
  exact vanishCloseFactor_eq L Bcomp hκ₀ hell ⟨x, hx.1⟩ hx.2

/-- (8.13): for a ray test supported in a compact magnitude window of `(0, ∞)` and every `η > 0`
there is a smooth compactly supported symbol within `η` of the position readout of the actual field
at all unit-direction points of the carrier. The readout is zero at infinite frequency, so the
symbol is at most `η` there. The symbols of the field are only `C²`. -/
theorem GraphJoinPlateauLimitSymbols.exists_smooth_window_readout (hB : Continuous Bcomp)
    (δ c : ℝ) {a d : ℝ} (ha : 0 < a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0) {η : ℝ} (hη : 0 < η) :
    let r (x : WeylTestAmbient) := graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x
    ∃ Q : WeylTestAmbient → Mat₂, (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) ∧
      (∀ i j, HasCompactSupport fun x ↦ Q x i j) ∧
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → ∀ i j,
        ‖Q x.val i j - vanishClosePositionReadoutMatrix
          (vanishCloseTransport (L.field δ c) f (r x.val) 0)
          (vanishCloseTransport (L.field δ c) f (r x.val) 1 -
            vanishCloseTransport (L.field δ c) f (r x.val) 0) i j‖ ≤ η) ∧
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x.val.2.2.2.1 = 1 → ∀ i j, ‖Q x.val i j‖ ≤ η) := by
  intro r
  let K₀ : Set WeylTestAmbient := {x | x ∈ (Carrier outer) ∧ ‖x.2.2.1‖ = 1}
  have hK₀ : IsCompact K₀ := isCompact_vanishClose_unitCarrier outer
  have hfac := continuousOn_factor L hκ₀ hell hB
  have hr₁₀ (x : WeylTestAmbient) : r x 10 = vanishCloseFrozenMagnitude L Bcomp x := rfl
  have hzero (x : WeylTestAmbient) (hx : vanishCloseFrozenMagnitude L Bcomp x ∉ Icc a d) (w : ℝ) :
      vanishCloseTransport (L.field δ c) f (r x) w = 0 :=
    vanishCloseTransport_eq_zero_of_window _ hf₀ (by rwa [hr₁₀]) w
  have hinf (x : WeylTestAmbient) (hx : x.2.2.2.1 = 1) :
      vanishCloseFrozenMagnitude L Bcomp x ∉ Icc a d := by
    rw [vanishCloseFrozenMagnitude_of_infinite L hx]
    exact fun h ↦ ha.not_ge h.1
  have hT (w : ℝ) : ContinuousOn (fun x ↦ vanishCloseTransport (L.field δ c) f (r x) w) K₀ := by
    intro x hx
    have hu1 : x.2.2.2.1 ≤ 1 := (show x ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) from hx.1).2.2.2.1.2
    rcases hu1.lt_or_eq with hu | hu
    · -- finite frequency: the field is continuous at the ray state
      have hd : x.2.2.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hx.2]; exact one_ne_zero)
      have hκc : ContinuousWithinAt (vanishCloseFrozenMagnitude L Bcomp) K₀ x :=
        (hfac x hx).mul (contDiffAt_graphJoinCompactMagnitude hu).continuousAt.continuousWithinAt
      have hrfun : r = fun y ↦ logFaceResolvedToRay (graphJoinChartPhaseCLM y.1, y.2.1,
          vanishCloseFrozenMagnitude L Bcomp y, ‖y.2.2.1‖⁻¹ • y.2.2.1) := by
        funext y
        rw [graphJoinChartPhaseCLM_apply, ← logFaceRayToResolved_graphJoinRayCoordinates _ y,
          logFaceResolvedToRay_rayToResolved]
      have hdc : ContinuousAt (fun y : WeylTestAmbient ↦ y.2.2.1) x :=
        continuous_snd.snd.fst.continuousAt
      have hrc : ContinuousWithinAt r K₀ x := by
        rw [hrfun]
        refine logFaceResolvedToRay.continuous.continuousAt.comp_continuousWithinAt ?_
        exact (graphJoinChartPhaseCLM.continuous.comp continuous_fst).continuousWithinAt.prodMk
          (continuous_snd.fst.continuousWithinAt.prodMk (hκc.prodMk
            ((hdc.norm.inv₀ (norm_ne_zero_iff.mpr hd)).smul hdc).continuousWithinAt))
      have hbox : r x ∈ vanishCloseRayBox (outer + 1) (vanishCloseFrozenMagnitude L Bcomp x)
          (vanishCloseFrozenMagnitude L Bcomp x) :=
        graphJoinRayCoordinates_mem_vanishCloseRayBox (x := ⟨x, hx.1⟩) hx.2 ⟨le_rfl, le_rfl⟩
      have hA := continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c w L.smooth_metric
        L.smooth_drift (L.metric_pos_box hbox)
      have hTr : ContinuousAt (fun y ↦ vanishCloseTransport (L.field δ c) f y w) (r x) :=
        ((hf.continuous_fderiv (by simp)).continuousAt.clm_apply hA.fst).add
          (hA.snd.mul hf.continuous.continuousAt)
      exact hTr.comp_continuousWithinAt hrc
    · -- infinite frequency: the magnitudes nearby lie above the window
      obtain ⟨z, hz, hzmin⟩ := hK₀.exists_isMinOn ⟨x, hx⟩ hfac
      have hm : 0 < vanishCloseFactor L Bcomp z := vanishCloseFactor_pos L Bcomp z
      have hopen : IsOpen {y : WeylTestAmbient |
          d * (1 - y.2.2.2.1) < vanishCloseFactor L Bcomp z * y.2.2.2.1} :=
        isOpen_lt (continuous_const.mul (continuous_const.sub continuous_snd.snd.snd.fst))
          (continuous_const.mul continuous_snd.snd.snd.fst)
      have hxm : x ∈ {y : WeylTestAmbient |
          d * (1 - y.2.2.2.1) < vanishCloseFactor L Bcomp z * y.2.2.2.1} := by
        change d * (1 - x.2.2.2.1) < vanishCloseFactor L Bcomp z * x.2.2.2.1
        rw [hu, sub_self, mul_zero, mul_one]
        exact hm
      have hev : (fun y ↦ vanishCloseTransport (L.field δ c) f (r y) w) =ᶠ[𝓝[K₀] x] fun _ ↦ 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hxm), self_mem_nhdsWithin]
          with y hy hyK
        have hyI := (show y ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
          (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) from hyK.1).2.2.2.1
        refine hzero y ?_ w
        rcases hyI.2.lt_or_eq with hy1 | hy1
        · have hpos : 0 < 1 - y.2.2.2.1 := sub_pos.mpr hy1
          have h₁ : d < vanishCloseFactor L Bcomp z * (y.2.2.2.1 / (1 - y.2.2.2.1)) := by
            rw [← mul_div_assoc, lt_div_iff₀ hpos]
            exact hy
          have h₂ : vanishCloseFactor L Bcomp z * (y.2.2.2.1 / (1 - y.2.2.2.1)) ≤
              vanishCloseFrozenMagnitude L Bcomp y :=
            mul_le_mul_of_nonneg_right (hzmin hyK) (div_nonneg hyI.1 hpos.le)
          exact fun h ↦ (h₁.trans_le h₂).not_ge h.2
        · exact hinf y hy1
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (hzero x (hinf x hu) w)
  let G (x : WeylTestAmbient) : Mat₂ := vanishClosePositionReadoutMatrix
    (vanishCloseTransport (L.field δ c) f (r x) 0)
    (vanishCloseTransport (L.field δ c) f (r x) 1 - vanishCloseTransport (L.field δ c) f (r x) 0)
  have hG (i j : Fin 2) : ContinuousOn (fun x ↦ G x i j) K₀ := by
    simp only [G, vanishClosePositionReadoutMatrix, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact ((Complex.continuous_ofReal.comp_continuousOn (hT 0)).mul continuousOn_const).add
      ((Complex.continuous_ofReal.comp_continuousOn ((hT 1).sub (hT 0))).mul continuousOn_const)
  choose q hq hqc hqK using fun i j ↦ exists_contDiff_norm_sub_le_of_continuousOn hK₀ (hG i j) hη
  refine ⟨fun x ↦ Matrix.of fun i j ↦ q i j x, hq, hqc,
    fun x hx i j ↦ hqK i j x.val ⟨x.property, hx⟩, fun x hx hu i j ↦ ?_⟩
  have h := hqK i j x.val ⟨x.property, hx⟩
  have hG₀ : G x.val i j = 0 := by
    simp only [G, hzero x.val (hinf x.val hu), vanishClosePositionReadoutMatrix, sub_self,
      Complex.ofReal_zero, zero_smul, add_zero, Matrix.zero_apply]
  rw [hG₀, sub_zero] at h
  exact h

end Slot

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The unweighted finite face in ray coordinates with the frozen magnitude slot. -/
local notation "FrozenFace" L:max μ:max =>
  logFaceRescaledMeasure μ (graphJoinFiniteLogFace outer)
    (fun x : Carrier outer ↦ graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val)
    (fun _ ↦ 1)

/-- (8.13), from finite scales. The only hypothesis is on the finite-scale pairings: for a windowed
ray test, every smooth symbol which is within `η` of the readout of the actual field on the
unit-direction points has pairings with limiting size at most `C η`, with `C` depending on the test
only. The existence of such symbols, the slot of the frozen metric and the limit are proved. -/
theorem vanishClose_positionWindowLaw_of_pairings (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hB : Continuous Bcomp) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) {δ' c' : ℝ}
    (hpair : ∀ a d : ℝ, 0 < a → ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      (∀ x, x 10 ∉ Icc a d → f x = 0) → ∃ C > (0 : ℝ), ∀ η > (0 : ℝ), ∀ Q : WeylTestAmbient → Mat₂,
        (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) → (∀ i j, HasCompactSupport fun x ↦ Q x i j) →
        (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → ∀ i j,
          ‖Q x.val i j - vanishClosePositionReadoutMatrix
            (vanishCloseTransport (L.field δ' c') f
              (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 0)
            (vanishCloseTransport (L.field δ' c') f
              (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 1 -
              vanishCloseTransport (L.field δ' c') f
                (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 0) i j‖
                  ≤ η) →
        ∀ᶠ m in atTop, |(S.vanishClosePairing Q m).re| ≤ C * η) :
    vanishCloseWindowSignedLaw (L.field δ' c') (FrozenFace L (S.μ 0)) (FrozenFace L S.μPlus)
      (FrozenFace L S.μMinus) := by
  refine S.vanishClose_positionWindowLaw_of_approx L (measurable_vanishCloseFrozenMagnitude L hB)
    fun a d ha f hf hf₀ η hη ↦ ?_
  obtain ⟨C, hC, hCp⟩ := hpair a d ha f hf hf₀
  have hη' : 0 < min η (η / C) := lt_min hη (div_pos hη hC)
  obtain ⟨Q, hQ, hQc, hQr, hQi⟩ :=
    L.exists_smooth_window_readout hκ₀ hell hB δ' c' ha hf hf₀ hη'
  refine ⟨Q, hQ, fun x hx _ i j ↦ (hQr x hx i j).trans (min_le_left _ _),
    fun x hx hu i j ↦ (hQi x hx hu i j).trans (min_le_left _ _), ?_⟩
  refine (hCp _ hη' Q hQ hQc hQr).mono fun m hm ↦ hm.trans ?_
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans (mul_div_cancel₀ _ hC.ne').le

end GraphJoinFailureSequence

end NLW
