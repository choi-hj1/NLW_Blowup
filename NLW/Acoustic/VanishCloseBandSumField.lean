module

public import NLW.Acoustic.VanishCloseBandSumFaceApprox

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseHighFaceHigh
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The field `band` of the finite-scale statements

Section 8.9, (8.14) and (8.34): the transport on the bands between the gaps for the failure
sequence, in the form of the field `band` of `VanishCloseInfiniteBalances`, with the strip factor `τ
= 2 π a`, where `a` is the half-width of the strip of the potential. It is proved under the
hypotheses of `infiniteApprox_band`, among them the forms on the gaps of the potential.

* `VanishCloseBandSumCoefficients.infiniteApprox_band`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The cutoff on the carrier is continuous on the unit carrier. -/
theorem continuousOn_vanishCloseBandSumTopWeight {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hp₀ : L.p₀ = 0) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous B) {c : ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {τ : ℝ}
    (hτ : 0 < τ) : ContinuousOn (vanishCloseBandSumTopWeight L B τ) (highUnitCarrier (outer + 1)) := by
  have hl : Continuous fun x : WeylTestAmbient ↦ x.2.2.2.2 := continuous_snd.snd.snd.snd
  have hm := hl.continuousOn.mul (continuousOn_vanishCloseFactor L hp₀ hB hc hEll)
  exact (contDiff_vanishCloseTopProfile hτ).continuous.comp_continuousOn
    (hm.div ((continuous_const.sub hl).continuousOn.add hm) fun x hx ↦
      (compactScaleMul_pos_denominator hx.2.2.2.2 (vanishCloseFactor_pos L B x)).ne')

/-- The cutoff on the carrier is the cutoff of the strip at the rescaled slot. -/
theorem vanishCloseBandSumTopWeight_eq {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (τ : ℝ) (x : Carrier outer) :
    vanishCloseBandSumTopWeight L B τ x =
      (vanishCloseStripCutoff τ (vanishCloseRescale L B x).val.2.2.2.2 : ℝ) :=
  (coe_vanishCloseStripCutoff τ _).symm

/-- The ray coordinates of a rescaled point with unit direction, at relative magnitude one. -/
private theorem rayCoordinates_eq {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) :
    graphJoinRayCoordinates (fun _ ↦ 1) (vanishCloseRescale L B x).val =
      logFaceResolvedToRay (graphJoinChartPhase x.val.1, x.val.2.1, 1, x.val.2.2.1) := by
  rw [← logFaceResolvedToRay_rayToResolved (graphJoinRayCoordinates _ _),
    logFaceRayToResolved_graphJoinRayCoordinates]
  change logFaceResolvedToRay (graphJoinChartPhase x.val.1, x.val.2.1, 1,
    ‖x.val.2.2.1‖⁻¹ • x.val.2.2.1) = _
  rw [hx, inv_one, one_smul]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} (hL : S.VanishCloseHighSymbols L)
  {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)
  (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c₃ : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c₃ J₀ c' C') {θ₀ : ℕ → ℝ}
  (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t))

include hS hL hc hB hEll hball hA hθ

/-- Section 8.9, (8.14) and (8.34): the field `band` of `VanishCloseInfiniteBalances` for the
failure sequence, with the strip factor `2 π α`, the damping `δ` and the shift `cStar`. The
hypotheses are the uniform bounds on the coefficients, their description by the symbols of the
graph, the comparison metric, the support of the sign measures in the ball of the tests, and the
forms on the gaps of the potential `V` in the rapid angle, which hold for the oscillator of every
sufficiently large odd power by `exists_vanishCloseBandSumForms`. -/
theorem infiniteApprox_band {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) :
    S.VanishCloseInfiniteApprox fun x ↦
      ((vanishCloseStripCutoff (2 * Real.pi * α) (vanishCloseRescale L Bcomp x).val.2.2.2.2 : ℝ) : ℂ) •
        L.readout δ S.cStar f
          (graphJoinRayCoordinates (fun _ ↦ 1) (vanishCloseRescale L Bcomp x).val) := by
  have hS' := hS.mono (hS.isCompact.union (isCompact_closedBall (0 : Space) (outer + 1)))
    subset_union_left
  have hτ : 0 < 2 * Real.pi * α := mul_pos Real.two_pi_pos hA.strip_pos
  let f₀ := vanishCloseBandRayTest f
  have hf₀ : ContDiff ℝ ∞ f₀ := contDiff_vanishCloseBandRayTest hf
  let T := vanishCloseBandSumTopWeight L Bcomp (2 * Real.pi * α)
  let r := vanishCloseBandSumValue L δ (highChartRoot 1 f₀)
  let s := vanishCloseBandSumValue L δ (highChartSlow 1 L.Ω δ S.cStar f₀)
  have hlaw := hS'.face_law hc hB hEll subset_union_right hL hA hθ hball (r₀ := 1 / 4) (by norm_num) hf₀
    fun q hq ↦ vanishCloseBandRayTest_radius f hq
  have hTc : ContinuousOn T (highUnitCarrier (outer + 1)) :=
    continuousOn_vanishCloseBandSumTopWeight L hL.frozen hB.continuous hc hEll hτ
  have hrc : ContinuousOn r (highUnitCarrier (outer + 1)) := continuousOn_vanishCloseBandSumValue L
    hL.frozen δ fun x hx ↦ (contDiffAt_highChartRoot hx hf₀).continuousAt
  have hsc : ContinuousOn s (highUnitCarrier (outer + 1)) := continuousOn_vanishCloseBandSumValue L
    hL.frozen δ fun x hx ↦ (contDiffAt_highChartSlow hx hf₀ L.Ω δ S.cStar).continuousAt
  obtain ⟨C, h⟩ := S.approx_of_face_law (r := fun x ↦ T x * r x) (s := fun x ↦ -(T x * s x))
    (hTc.mul hrc) (hTc.mul hsc).neg (by
      rw [integral_neg, integral_neg]
      dsimp only at hlaw
      linarith only [hlaw])
  refine ⟨C, fun η hη N ↦ ?_⟩
  obtain ⟨Q, h₁, h₂, h₃, h₄⟩ := h η hη N
  refine ⟨Q, h₁, fun x hx hface i j ↦ ?_, h₃, h₄⟩
  -- the two forms of the limit agree at unit directions
  have hmem : x.val ∈ highUnitCarrier (outer + 1) :=
    ⟨x.property.1, x.property.2.1, mem_sphere_zero_iff_norm.mpr hx, x.property.2.2.2⟩
  obtain ⟨e₁, e₂⟩ := vanishCloseBandSumValue_eq_transport L hL.frozen δ S.cStar f₀ hmem
  let t (v : ℝ) := vanishCloseTransport (L.field δ S.cStar) f
    (graphJoinRayCoordinates (fun _ ↦ 1) (vanishCloseRescale L Bcomp x).val) v
  have ht (v : ℝ) : t v = vanishCloseHighTransport L δ S.cStar f₀
      (graphJoinChartPhase x.val.1, x.val.2.1, 1 / 2, x.val.2.2.1) v := by
    simp only [t]
    rw [rayCoordinates_eq L Bcomp x hx]
    exact vanishCloseTransport_bandRayTest hf L δ S.cStar _ _ _ v
  have hr : r x = t 0 := by
    rw [ht 0]
    exact e₁
  have hs : s x = -(t 1 - t 0) := by
    rw [ht 0, ht 1]
    exact e₂
  have he : graphJoinCurrentReadoutMatrix (T x * r x) (-(T x * s x)) i j =
      (((vanishCloseStripCutoff (2 * Real.pi * α) (vanishCloseRescale L Bcomp x).val.2.2.2.2 : ℝ) : ℂ) •
        L.readout δ S.cStar f
          (graphJoinRayCoordinates (fun _ ↦ 1) (vanishCloseRescale L Bcomp x).val)) i j := by
    change _ = ((_ : ℝ) : ℂ) * graphJoinCurrentReadoutMatrix (t 0) (t 1 - t 0) i j
    rw [readout_entry, readout_entry, hr, hs, ← vanishCloseBandSumTopWeight_eq]
    push_cast
    ring
  have h₅ := h₂ x hx hface i j
  change ‖Q x.val i j - graphJoinCurrentReadoutMatrix (T x * r x) (-(T x * s x)) i j‖ ≤ η at h₅
  rwa [he] at h₅

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
