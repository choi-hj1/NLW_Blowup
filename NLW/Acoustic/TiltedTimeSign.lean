module

public import NLW.Acoustic.TiltedTimeSection
public import NLW.Acoustic.OutwardFoliationCoefficients
import all NLW.Acoustic.TiltedTimeLevel
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.ShiftedCloseInterior
import NLW.Acoustic.ShiftedCartesianAssembly
import NLW.Angular.ConeSurface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sign of the principal form on the tilted graphs

Section 4.1, (4.1), and Section 6.2, (6.6). Let `s(z)` be the parameter of the graph `κ = B(s)`
through the point `z`. If the base graph is the outer similarity graph of a profile `G` near `z`,
then the principal form of the shifted operator on `ds` is a negative multiple of the time
coefficient `A' = 𝒜(R)` of the outgoing system on the graph. The levels of `s` are thus spacelike
exactly where `A'` is positive.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "rateST" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

/-- The derivative of the restriction to the orbit in the four directions. -/
theorem fderiv_ballSlowSlice {rate : Angles} {f : Slow → ℝ} {z : Slow}
    (hf : DifferentiableAt ℝ f z) (i : Fin 4) :
    fderiv ℝ (graphTrialBallSlowSlice rate z.1 f) (0, z.2) (spacetimeBasisDirection i) =
      outwardFoliationGradient rate f z i := by
  have hT : HasFDerivAt (fun p : ST ↦ (p.1 • rate + z.1, p.2))
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
        (ContinuousLinearMap.snd ℝ ℝ Space)) (0, z.2) :=
    (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).hasFDerivAt.add_const z.1).prodMk
      (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt
  have hz0 : (((0 : ℝ), z.2).1 • rate + z.1, ((0 : ℝ), z.2).2) = z := by simp
  have h₂ : HasFDerivAt (graphTrialBallSlowSlice rate z.1 f) _ (0, z.2) :=
    HasFDerivAt.comp (0, z.2) (f := fun p : ST ↦ (p.1 • rate + z.1, p.2))
      (hz0.symm ▸ hf.hasFDerivAt) hT
  rw [h₂.fderiv, hz0]
  rfl

private theorem tendsto_orbit (rate : Angles) (z : Slow) :
    Tendsto (fun p : ST ↦ ((p.1 • rate + z.1, p.2) : Slow)) (𝓝 (0, z.2)) (𝓝 z) := by
  have hT : ContinuousAt (fun p : ST ↦ ((p.1 • rate + z.1, p.2) : Slow)) (0, z.2) := by fun_prop
  have hz : (((0 : ℝ), z.2).1 • rate + z.1, ((0 : ℝ), z.2).2) = z := by simp
  simpa only [ContinuousAt, hz] using hT

/-- The principal form of the shifted operator on `dτ`, computed on germs of
the base graph and of `τ` along the orbit. -/
theorem shiftedCloseGraphSymbol_eq_linearization {α δ : ℝ} {rate : Angles} {base τ : Slow → ℝ}
    {z : Slow} {ψ g : ST → ℝ} (hbase : graphTrialBallSlowSlice rate z.1 base =ᶠ[𝓝 (0, z.2)] ψ)
    (hg : ContDiffAt ℝ 2 g (0, z.2)) (h₀ : g (0, z.2) = 0) {c : ℝ}
    (hτ : graphTrialBallSlowSlice rate z.1 τ =ᶠ[𝓝 (0, z.2)] fun w ↦ g w + c) :
    2 * shiftedCloseGraphSymbol α δ rate base τ z =
      graphTrialShiftedPhaseLinearization α δ 0 ψ (fun x ↦ g x ^ 2) (0, z.2) := by
  rw [graphTrialShiftedPhaseLinearization_sq α δ ψ hg h₀]
  have hd (i : Fin 4) : acousticFieldDeriv (trialChartDirection i)
      (graphTrialBallSlowSlice rate z.1 τ) (0, z.2) =
        fderiv ℝ g (0, z.2) (spacetimeBasisDirection i) := by
    change fderiv ℝ _ _ _ = _
    rw [hτ.fderiv_eq, fderiv_add_const]
    rfl
  unfold shiftedCloseGraphSymbol
  simp only [hd]
  rw [trialDegreeJet_congr_of_eventuallyEq _ _ _ _ hbase]

variable {height : Phys → ℝ} {ε α L J s₁ : ℝ} {Ω : Angles} {G : Cover → ℝ} {base : Slow → ℝ}
  {z : Slow}

/-- Section 4.1, (4.1), and Section 6.2: on a tilted graph the principal form of the shifted
operator on the differential of the graph parameter is a negative multiple of the time coefficient
`A'`. The base is the outer similarity graph of `G` near the point, with positive slope and timelike
gradient; no equation is assumed. -/
theorem exists_shiftedCloseGraphSymbol_eq_neg_time {δ : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hL : 0 < L) (hlam : α * L < 1) (hJ : nullSphereRadius (α * L) = ε * J)
    (hsm : ContDiff ℝ ∞ height)
    (hsp : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) < 0) (hs₁ : s₁ ≤ 3 / 2)
    (hz : z ∈ tiltedLevelDomain height (α * L) s₁)
    (hbase : base =ᶠ[𝓝 z] fun x ↦ α * G (x.1, tiltedNullHeight (α * L) x.2,
      (sphereNormalize x.2 : Space)) + Real.log (1 + ‖x.2‖))
    (hG : ContDiffAt ℝ 2 G (z.1, tiltedNullHeight (α * L) z.2, (sphereNormalize z.2 : Space)))
    (hadm : z ∈ outwardFoliationAdmissible (ε⁻¹ • Ω) base) (pole : UnitSphere)
    (hy : (sphereNormalize z.2 : Space) ∈ acousticSphericalCap pole (1 / 4)) :
    let x : Phys := (tiltedLevel height (α * L) s₁ z, z.1, (sphereNormalize z.2 : Space))
    let jet := scaledAcousticGraphJet (nullSphereRadius (α * L))
      (fun q : Chart ↦ G (q.1 • (ε⁻¹ • Ω) + z.1, q.2)) 0 (height x) (sphereNormalize z.2)
        (acousticCapBasis pole (sphereNormalize z.2) hy)
    ∃ c > 0, shiftedCloseGraphSymbol α δ (ε⁻¹ • Ω) base (tiltedLevel height (α * L) s₁) z =
      -(c * (acousticOuterPhysicalSignedPrincipal .outgoing ε
        (acousticPhysicalHeightSpeed .outgoing ε height x) α L (height x)
        (acousticOuterFirst jet) (acousticPhysicalSectionGradient J Ω height x)
        (acousticCapRotationCoordinates pole (sphereNormalize z.2))).1) := by
  intro x jet
  have hl : 0 < α * L := mul_pos hα hL
  obtain ⟨ht, he⟩ := tiltedLevel_spec hsm hs₁ hz
  set t₀ := tiltedLevel height (α * L) s₁ z with ht₀
  set y := sphereNormalize z.2 with hyd
  set rate : Angles := ε⁻¹ • Ω with hrate
  set Gs : Chart → ℝ := fun q ↦ G (q.1 • rate + z.1, q.2) with hGsd
  set κ := tiltedNullHeight (α * L) z.2 with hκ
  have hκx : height x = κ := he
  have hneg := hsp t₀ (Ioo_subset_Icc_self ht) z.1 y
  obtain ⟨S, hS₀, hS, hSe, hSd⟩ := exists_tiltedSection (ε := ε) (Ω := Ω) hsm hneg.ne he
  have hpt : tiltedOuterPoint (α * L) (0, z.2) = (0, κ, (y : Space)) := rfl
  -- the germs along the orbit
  have hψ : graphTrialBallSlowSlice rate z.1 base =ᶠ[𝓝 (0, z.2)] outerSimilarityGraph α L Gs :=
    (tendsto_orbit rate z).eventually hbase
  have hGs : ContDiffAt ℝ 2 Gs (tiltedOuterPoint (α * L) (0, z.2)) := by
    have h₁ : ContDiffAt ℝ 2 (fun q : Chart ↦ ((q.1 • rate + z.1, q.2) : Cover))
        (0, κ, (y : Space)) :=
      ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd
    rw [hpt]
    refine ContDiffAt.comp ((0, κ, (y : Space)) : Chart) ?_ h₁
    have h₂ : ((((0, κ, (y : Space)) : Chart).1 • rate + z.1, ((0, κ, (y : Space)) : Chart).2) :
        Cover) = (z.1, κ, (y : Space)) := by simp
    rw [h₂]
    exact hG
  let f : Chart → ℝ := fun q ↦ S q - t₀
  have hf : ContDiffAt ℝ 2 f (tiltedOuterPoint (α * L) (0, z.2)) := by
    rw [hpt]
    exact (hS.of_le (by simp)).sub contDiffAt_const
  have hf₀ : f (tiltedOuterPoint (α * L) (0, z.2)) = 0 := by
    rw [hpt]
    exact sub_eq_zero.2 hS₀
  have hPt := contDiffAt_tiltedOuterPoint hl (z := ((0 : ℝ), z.2)) hz.1
  have hg : ContDiffAt ℝ 2 (fun w : ST ↦ f (tiltedOuterPoint (α * L) w)) (0, z.2) :=
    hf.comp _ (hPt.of_le (by simp))
  have hτ : graphTrialBallSlowSlice rate z.1 (tiltedLevel height (α * L) s₁) =ᶠ[𝓝 (0, z.2)]
      fun w ↦ f (tiltedOuterPoint (α * L) w) + t₀ := by
    have h₁ : Tendsto (tiltedOuterPoint (α * L)) (𝓝 (0, z.2)) (𝓝 (0, κ, (y : Space))) :=
      hPt.continuousAt
    have h₂ : ∀ᶠ q in 𝓝 ((0, κ, (y : Space)) : Chart), S q ∈ Ioo s₁ (3 / 2) :=
      hS.continuousAt.eventually_mem (hS₀.symm ▸ isOpen_Ioo.mem_nhds ht)
    filter_upwards [h₁.eventually hSe, h₁.eventually h₂] with w hw₁ hw₂
    rw [show f (tiltedOuterPoint (α * L) w) + t₀ = S (tiltedOuterPoint (α * L) w) from
      sub_add_cancel _ _]
    exact tiltedLevel_eq hsm hsp hw₂ hw₁
  have hsym := shiftedCloseGraphSymbol_eq_linearization (α := α) (δ := δ) hψ hg hf₀ hτ
  -- nondegeneracy
  have hψd : DifferentiableAt ℝ (outerSimilarityGraph α L Gs) (0, z.2) :=
    (contDiffAt_outerSimilarityGraph_two hl (z := ((0 : ℝ), z.2)) hz.1 hGs).differentiableAt
      (by simp)
  have hbd : DifferentiableAt ℝ base z := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hbase
    have hn : ContDiffAt ℝ 2 (fun x : Slow ↦ ‖x.2‖) z :=
      (contDiffAt_norm ℝ hz.1).comp z contDiffAt_snd
    have h₁ : ContDiffAt ℝ 2 (fun x : Slow ↦ tiltedNullHeight (α * L) x.2) z :=
      ContDiffAt.comp z (g := tiltedNullHeight (α * L)) (f := fun w : Slow ↦ w.2)
        ((contDiffAt_tiltedNullHeight hl hz.1).of_le (by simp)) contDiffAt_snd
    have h₂ : ContDiffAt ℝ 2 (fun x : Slow ↦ (sphereNormalize x.2 : Space)) z :=
      ContDiffAt.comp z (g := fun y : Space ↦ (sphereNormalize y : Space))
        (f := fun w : Slow ↦ w.2) ((contDiffAt_sphereNormalize hz.1).of_le (by simp))
          contDiffAt_snd
    have h₃ : ContDiffAt ℝ 2 (fun x : Slow ↦ G (x.1, tiltedNullHeight (α * L) x.2,
        (sphereNormalize x.2 : Space))) z :=
      ContDiffAt.comp z (g := G) (f := fun x : Slow ↦ (x.1, tiltedNullHeight (α * L) x.2,
        (sphereNormalize x.2 : Space))) hG (contDiffAt_fst.prodMk (h₁.prodMk h₂))
    exact ((contDiffAt_const.mul h₃).add
      ((contDiffAt_const.add hn).log (by positivity))).differentiableAt (by simp)
  have hgrad (i : Fin 4) : outwardFoliationGradient rate base z i =
      fderiv ℝ (outerSimilarityGraph α L Gs) (0, z.2) (spacetimeBasisDirection i) := by
    rw [← fderiv_ballSlowSlice hbd, hψ.fderiv_eq]
  have hw : 0 < phaseGraphSlope α Gs (tiltedOuterPoint (α * L) (0, z.2)) := by
    have h₁ : phaseGraphSlope 1 (outerSimilarityGraph α L Gs) (0, z.2) =
        phaseGraphSlope α Gs (tiltedOuterPoint (α * L) (0, z.2)) :=
      phaseGraphSlope_one_outerSimilarityGraph hz.1 hl.ne' (hGs.differentiableAt (by simp))
    rw [← h₁, phaseGraphSlope, one_mul, ← spacetimeBasisDirection_zero, ← hgrad]
    exact hadm.1
  have hN : 0 < phaseGraphMetricNumerator α L Gs 0 κ y := by
    have h₁ : physicalGraphRadicand (outerSimilarityGraph α L Gs) (0, z.2) =
        phaseGraphMetricNumerator α L Gs 0 κ y / (L * (1 + ‖z.2‖) ^ 2) :=
      physicalGraphRadicand_outerSimilarityGraph hz.1 hα hL hlam
        (hGs.differentiableAt (by simp))
    have h₂ := outwardFoliationMass_mul_slope_sq hψd hgrad hadm.1.ne'
    rw [h₁] at h₂
    have h₃ : 0 < phaseGraphMetricNumerator α L Gs 0 κ y / (L * (1 + ‖z.2‖) ^ 2) := by
      rw [← h₂]
      exact mul_pos hadm.2 (pow_pos hadm.1 2)
    exact (div_pos_iff_of_pos_right (by positivity)).1 h₃
  -- the two expressions of the form
  have he0 : acousticCapBasis pole y hy 0 = (y : Space) := acousticCapBasis_apply pole y hy 0
  have hmain := graphTrialShiftedPhaseLinearization_outer_sq (δ := δ) (z := ((0 : ℝ), z.2))
    (f := f) he0 hα hL hlam hz.1 hGs hf hf₀ hw hN
  have hcov : tiltedOuterCovector (nullSphereRadius (α * L)) f 0 κ y
      (acousticCapBasis pole y hy) =
      tiltedNormalColumn ε (acousticPhysicalHeightSpeed .outgoing ε height x)
        (acousticPhysicalSectionGradient J Ω height x) (acousticCapRotationCoordinates pole y) := by
    rw [hJ, ← tiltedOuterCovector_eq_normalColumn hy hneg.ne hSd]
    unfold tiltedOuterCovector
    simp only [f, fderiv_sub_const]
  have hpre : 0 < acousticOuterPrefactor α L κ (acousticOuterFirst
      (scaledAcousticGraphJet (nullSphereRadius (α * L)) Gs 0 κ y (acousticCapBasis pole y hy))) := by
    have h₁ : acousticOuterNumerator α L κ (acousticOuterFirst (scaledAcousticGraphJet
        (nullSphereRadius (α * L)) Gs 0 κ y (acousticCapBasis pole y hy))) =
          phaseGraphMetricNumerator α L Gs 0 κ y :=
      scaledAcousticGraphJet_numerator_eq he0 (hGs.differentiableAt (by simp))
    have h₂ : 0 < acousticOuterSlope α (acousticOuterFirst (scaledAcousticGraphJet
        (nullSphereRadius (α * L)) Gs 0 κ y (acousticCapBasis pole y hy))) := hw
    unfold acousticOuterPrefactor
    rw [h₁]
    exact div_pos (mul_pos two_pos h₂) hN
  have hspeed : 0 < acousticPhysicalHeightSpeed .outgoing ε height x := neg_pos.2 hneg
  have hsym' := hsym.trans hmain
  change 2 * _ = 2 * (α⁻¹ * acousticOuterPrefactor α L κ (acousticOuterFirst
    (scaledAcousticGraphJet (nullSphereRadius (α * L)) Gs 0 κ y (acousticCapBasis pole y hy))) *
      finiteGraphContract (acousticOuterPhysicalTensor α L κ (acousticOuterFirst
        (scaledAcousticGraphJet (nullSphereRadius (α * L)) Gs 0 κ y (acousticCapBasis pole y hy))))
        (Matrix.vecMulVec (tiltedOuterCovector (nullSphereRadius (α * L)) f 0 κ y
          (acousticCapBasis pole y hy)) (tiltedOuterCovector (nullSphereRadius (α * L)) f 0 κ y
          (acousticCapBasis pole y hy)))) at hsym'
  rw [hcov] at hsym'
  rw [acousticOuterPhysicalSignedPrincipal_outgoing_fst hε.ne']
  dsimp only [jet]
  rw [hκx]
  generalize finiteGraphContract _ _ = Q at hsym' ⊢
  generalize acousticOuterPrefactor α L κ _ = P at hsym' hpre
  generalize acousticPhysicalHeightSpeed .outgoing ε height x = d at hspeed ⊢
  refine ⟨2 * (α⁻¹ * P) / d ^ 2, by positivity, ?_⟩
  field_simp
  field_simp at hsym'
  linear_combination hsym'

end NLW
