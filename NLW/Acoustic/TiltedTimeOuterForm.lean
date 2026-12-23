module

public import NLW.Acoustic.TiltedTimeRankOne
public import NLW.Acoustic.TiltedTimeLevel
import all NLW.Acoustic.TimeLineClosePerturbed
import NLW.Acoustic.BaseFamilyInteriorShell
import NLW.Acoustic.NullCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The principal form in the outer chart

Section 6.2, (6.6). At a point off the axis the principal form of the linearized acoustic operator
at the outer similarity graph of a profile `G`, evaluated on the differential of a function of the
chart coordinates, is the contraction of the principal tensor of the scaled equation with the tensor
square of the chart differential, multiplied by `acousticOuterPrefactor / α`. It is assumed that `0
< α`, `0 < L`, `α L < 1`, that the point is off the axis, that the first frame vector is its radial
direction, that `G` and `f` are `C²` at the chart point and `f` vanishes there, and the two graph
nondegeneracy conditions: positivity of the phase slope and of the metric numerator at the point. No
equation for the profile is used.
-/

public section

noncomputable section

open Filter InnerProductSpace Set
open scoped ContDiff Topology Matrix

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Chart" => ℝ × ℝ × Space
local notation "rateST" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

/-- The outer chart coordinates `(a, κ, ω)` of a point off the axis. -/
@[expose] def tiltedOuterPoint (l : ℝ) (w : ST) : Chart :=
  (w.1, tiltedNullHeight l w.2, (sphereNormalize w.2 : Space))

theorem contDiffAt_tiltedOuterPoint {l : ℝ} (hl : 0 < l) {z : ST} (hy : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (tiltedOuterPoint l) z := by
  have h₁ : ContDiffAt ℝ ∞ (fun w : ST ↦ tiltedNullHeight l w.2) z :=
    ContDiffAt.comp z (g := tiltedNullHeight l) (f := fun w : ST ↦ w.2)
      (contDiffAt_tiltedNullHeight hl hy) contDiffAt_snd
  have h₂ : ContDiffAt ℝ ∞ (fun w : ST ↦ (sphereNormalize w.2 : Space)) z :=
    ContDiffAt.comp z (g := fun y : Space ↦ (sphereNormalize y : Space)) (f := fun w : ST ↦ w.2)
      (contDiffAt_sphereNormalize hy) contDiffAt_snd
  exact contDiffAt_fst.prodMk (h₁.prodMk h₂)

theorem contDiffAt_outerSimilarityGraph_two {α L : ℝ} (hl : 0 < α * L) {G : Chart → ℝ} {z : ST}
    (hy : z.2 ≠ 0) (hG : ContDiffAt ℝ 2 G (tiltedOuterPoint (α * L) z)) :
    ContDiffAt ℝ 2 (outerSimilarityGraph α L G) z := by
  have hn : ContDiffAt ℝ 2 (fun w : ST ↦ ‖w.2‖) z :=
    (contDiffAt_norm ℝ hy).comp z contDiffAt_snd
  exact (contDiffAt_const.mul (hG.comp z ((contDiffAt_tiltedOuterPoint hl hy).of_le
    (by simp)))).add ((contDiffAt_const.add hn).log (by positivity))

/-- The mass square of the graph derivative is the physical radicand divided
by the square of the phase slope. -/
theorem outwardFoliationMass_mul_slope_sq {ψ : ST → ℝ} {z : ST} (hψ : DifferentiableAt ℝ ψ z)
    {p : Fin 4 → ℝ} (hp : ∀ i, p i = fderiv ℝ ψ z (spacetimeBasisDirection i))
    (hs : 1 + p 0 ≠ 0) :
    outwardFoliationMass z.2 p * (1 + p 0) ^ 2 = physicalGraphRadicand ψ z := by
  have hs' : HasFDerivAt (fun y ↦ ψ (z.1, y))
      ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ Space)) z.2 :=
    HasFDerivAt.comp z.2 (f := fun y : Space ↦ (z.1, y)) hψ.hasFDerivAt
      (hasFDerivAt_prodMk_right z.1 z.2)
  set g := gradient (fun y ↦ ψ (z.1, y)) z.2 with hg
  have hin (v : Space) : ⟪g, v⟫_ℝ = fderiv ℝ ψ z (0, v) := by
    rw [hg, gradient, hs'.fderiv, InnerProductSpace.toDual_symm_apply]
    rfl
  have hc (j : Fin 3) : g j = p j.succ := by
    rw [hp, spacetimeBasisDirection_succ, ← hin]
    simp [EuclideanSpace.inner_single_right]
  have h₁ : ⟪g, z.2⟫_ℝ = ∑ j : Fin 3, z.2 j * p j.succ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hc]
    simp
  have h₂ : ‖g‖ ^ 2 = ∑ j : Fin 3, p j.succ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hc]
  rw [outwardFoliationMass_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
  unfold physicalGraphRadicand
  dsimp only
  rw [← hg, h₁, h₂]

/-- Section 6.2, (6.6): the linearized acoustic operator at an outer similarity graph, applied to
the square of a function of the chart coordinates which vanishes at the point. -/
theorem graphTrialShiftedPhaseLinearization_outer_sq {α L δ : ℝ} {G f : Chart → ℝ} {z : ST}
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1) (hy : z.2 ≠ 0) :
    let q := tiltedOuterPoint (α * L) z
    let κ := tiltedNullHeight (α * L) z.2
    let ang := sphereNormalize z.2
    let J := nullSphereRadius (α * L)
    let p := acousticOuterFirst (scaledAcousticGraphJet J G z.1 κ ang e)
    let σ := tiltedOuterCovector J f z.1 κ ang e
    ContDiffAt ℝ 2 G q → ContDiffAt ℝ 2 f q → f q = 0 →
    0 < phaseGraphSlope α G q → 0 < phaseGraphMetricNumerator α L G z.1 κ ang →
    graphTrialShiftedPhaseLinearization α δ 0 (outerSimilarityGraph α L G)
        (fun w ↦ f (tiltedOuterPoint (α * L) w) ^ 2) z =
      2 * (α⁻¹ * acousticOuterPrefactor α L κ p *
        finiteGraphContract (acousticOuterPhysicalTensor α L κ p) (Matrix.vecMulVec σ σ)) := by
  intro q κ ang J p σ hG hf hf₀ hw hN
  have hl : 0 < α * L := mul_pos hα hL
  set ψ := outerSimilarityGraph α L G with hψd
  have hψ : ContDiffAt ℝ 2 ψ z := contDiffAt_outerSimilarityGraph_two hl hy hG
  have hu : ContDiffAt ℝ 2 (fun w ↦ f (tiltedOuterPoint (α * L) w) ^ 2) z :=
    (hf.comp z ((contDiffAt_tiltedOuterPoint hl hy).of_le (by simp))).pow 2
  -- nondegeneracy of the graph at the point
  have hslope : phaseGraphSlope 1 ψ z = phaseGraphSlope α G q :=
    phaseGraphSlope_one_outerSimilarityGraph hy hl.ne' (hG.differentiableAt (by simp))
  have hP (i : Fin 4) : (trialDegreeJet δ rateST trialChartDirection 0 ψ z).2.1 i =
      fderiv ℝ ψ z (spacetimeBasisDirection i) := trialDegreeJet_zero_fst_eq_fderiv δ ψ z i
  have hs : 0 < 1 + (trialDegreeJet δ rateST trialChartDirection 0 ψ z).2.1 0 := by
    rw [hP, spacetimeBasisDirection_zero]
    rw [← hslope, phaseGraphSlope, one_mul] at hw
    exact hw
  have hrad : 0 < physicalGraphRadicand ψ z := by
    have h : physicalGraphRadicand ψ z = _ :=
      physicalGraphRadicand_outerSimilarityGraph hy hα hL hlam (hG.differentiableAt (by simp))
    rw [h]
    exact div_pos hN (by positivity)
  have hm : let j := trialDegreeJet δ rateST trialChartDirection 0 ψ z
      trialAcousticMassSq (z, j.1, j.2.1) ≠ 0 := by
    intro j
    rw [trialAcousticMassSq_eq_exp_sq_mul_unit]
    refine mul_ne_zero (pow_ne_zero 2 (Real.exp_ne_zero _)) fun h₀ ↦ ?_
    have h := outwardFoliationMass_mul_slope_sq (hψ.differentiableAt (by simp)) hP hs.ne'
    change unitAcousticMassSq (z.2, j.2.1) * _ = _ at h
    rw [h₀, zero_mul] at h
    exact hrad.ne h
  -- the derivative of the operator along the affine path of graphs
  have hd := hasDerivAt_graphTrialAcoustic_affine (α := α) hψ hu hs.ne' hm
  refine hd.unique ?_
  have hsq : ContDiffAt ℝ 2 (fun x ↦ f x ^ 2) q := hf.pow 2
  obtain ⟨hK₁, hK₂⟩ := acousticOuter_scaledAcousticGraphJet_sq (J := J) e hf hf₀
  set K : AcousticOuterSecondJet := ![2 * Matrix.vecMulVec σ σ 0 0, 2 * Matrix.vecMulVec σ σ 1 0,
    Matrix.vecMulVec σ σ 1 1, Matrix.vecMulVec σ σ 0 2, Matrix.vecMulVec σ σ 0 3,
    Matrix.vecMulVec σ σ 1 2, Matrix.vecMulVec σ σ 1 3, Matrix.vecMulVec σ σ 2 2,
    Matrix.vecMulVec σ σ 2 3, Matrix.vecMulVec σ σ 3 3] with hK
  have hden : ScaledAcousticJet.chartDenom α L κ ≠ 0 := by
    have h := one_sub_mul_nullPlaneCoords_snd (T := 1) (r := ‖z.2‖) hl.ne'
      (by positivity : (1 : ℝ) + ‖z.2‖ ≠ 0)
    change 1 - α * L * κ ≠ 0
    rw [show 1 - α * L * κ = 2 * ‖z.2‖ / (1 + ‖z.2‖) from h]
    have := norm_pos_iff.2 hy
    positivity
  have hval (u : ℝ) : graphTrialAcoustic α δ
      (fun w : Point ↦ ψ w.1 + u * f (tiltedOuterPoint (α * L) w.1) ^ 2) (z, 0) =
      acousticOuterPrefactor α L κ p * (acousticOuterResidual α L κ δ p
        (acousticOuterSecond (scaledAcousticGraphJet J G z.1 κ ang e)) +
          u * (2 * α⁻¹) * acousticOuterPrincipal α L κ p K) := by
    let Gu : Chart → ℝ := fun x ↦ G x + u / α * f x ^ 2
    have hGu : ContDiffAt ℝ 2 Gu q := hG.add (contDiffAt_const.mul hsq)
    obtain ⟨h₁, h₂⟩ := acousticOuter_scaledAcousticGraphJet_add_mul (J := J) e hG hsq (u / α)
    have h₁' : acousticOuterFirst (scaledAcousticGraphJet J Gu z.1 κ ang e) = p := by
      rw [h₁, hK₁, smul_zero, add_zero]
    have hfun : (fun w : Point ↦ ψ w.1 + u * f (tiltedOuterPoint (α * L) w.1) ^ 2) =
        fun w ↦ outerSimilarityGraph α L Gu w.1 := by
      funext w
      change α * G (tiltedOuterPoint (α * L) w.1) + Real.log (1 + ‖w.1.2‖) + _ =
        α * (G (tiltedOuterPoint (α * L) w.1) +
          u / α * f (tiltedOuterPoint (α * L) w.1) ^ 2) + Real.log (1 + ‖w.1.2‖)
      field_simp
      ring
    have hwu : 0 < phaseGraphSlope α Gu q := by
      have h₃ : phaseGraphSlope α Gu q = acousticOuterSlope α
          (acousticOuterFirst (scaledAcousticGraphJet J Gu z.1 κ ang e)) := rfl
      rw [h₃, h₁']
      exact hw
    have hNu : 0 < phaseGraphMetricNumerator α L Gu z.1 κ ang := by
      have h₃ : acousticOuterNumerator α L κ
          (acousticOuterFirst (scaledAcousticGraphJet J Gu z.1 κ ang e)) =
          phaseGraphMetricNumerator α L Gu z.1 κ ang :=
        scaledAcousticGraphJet_numerator_eq he (hGu.differentiableAt (by simp))
      have h₄ : acousticOuterNumerator α L κ p = phaseGraphMetricNumerator α L G z.1 κ ang :=
        scaledAcousticGraphJet_numerator_eq he (hG.differentiableAt (by simp))
      rw [← h₃, h₁', h₄]
      exact hN
    have hop := graphTrialAcoustic_eq_outerPhaseOperator_at (δ := δ) he hα hL hlam hy hGu
      (contDiffAt_outerSimilarityGraph_two hl hy hGu) hwu hNu
    rw [hfun]
    refine hop.trans ?_
    change acousticOuterPrefactor α L κ
      (acousticOuterFirst (scaledAcousticGraphJet J Gu z.1 κ ang e)) *
        scaledAcousticGraphRhs α L δ Gu z.1 κ ang = _
    rw [h₁', ← scaledAcousticGraphJet_scaledRhs_eq he hGu hden hwu.ne']
    congr 1
    have h₃ : (scaledAcousticGraphJet J Gu z.1 κ ang e).scaledRhs α L κ δ =
        acousticOuterResidual α L κ δ
          (acousticOuterFirst (scaledAcousticGraphJet J Gu z.1 κ ang e))
          (acousticOuterSecond (scaledAcousticGraphJet J Gu z.1 κ ang e)) := by
      rw [acousticOuterResidual, acousticOuterJet_split]
    have h₂' : acousticOuterSecond (scaledAcousticGraphJet J Gu z.1 κ ang e) =
        acousticOuterSecond (scaledAcousticGraphJet J G z.1 κ ang e) +
          (u * (2 * α⁻¹)) • K := by
      rw [h₂, hK₂, smul_smul]
      congr 2
      ring
    rw [h₃, h₁', h₂', acousticOuterResidual_add_smul]
  have hK' : acousticOuterPrincipal α L κ p K =
      finiteGraphContract (acousticOuterPhysicalTensor α L κ p) (Matrix.vecMulVec σ σ) :=
    acoustic_outer_principal_eq_contract α L κ p _ (Matrix.IsSymm.ext fun i j ↦ by
      rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, mul_comm])
  simp only [hval, hK']
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * α⁻¹)).mul_const
    (finiteGraphContract (acousticOuterPhysicalTensor α L κ p) (Matrix.vecMulVec σ σ))).const_add
      (acousticOuterResidual α L κ δ p
        (acousticOuterSecond (scaledAcousticGraphJet J G z.1 κ ang e)))).const_mul
          (acousticOuterPrefactor α L κ p)
  exact h.congr_deriv (by ring)

end NLW
