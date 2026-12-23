module

public import NLW.Acoustic.BaseFamilySeedInputsLimit
public import NLW.Acoustic.BaseFamilySeedEstSource
import all NLW.Acoustic.SeedChirpEstimate
import Mathlib.Tactic.Linarith

/-! # Continuity of the two prescriptions in the trial field

The operator (6.1), with the damping `δ`. Both prescriptions, the physical one in the variables of
the ball and the outer one for the scaled equation (3.5), depend on the trial field `f` at a point
only through its first derivatives there. Let the segment of `f` be nondegenerate at the point, and
let the first derivatives of a sequence `f k` of `C²` functions converge there to those of the `C²`
function `f`; for the outer prescription the convergence of the second derivatives is assumed too,
although it is not needed. Then the segments of `f k` are nondegenerate for large `k`, and the
prescriptions of `f k`, applied to a fixed argument, converge to the prescription of `f`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

section Average

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The averaged derivative is continuous in the direction of the segment. -/
private theorem tendsto_average {U : Set T} (hU : IsOpen U) {F : T → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {c : ℝ} {p v₀ : T} {v : ℕ → T} (hz : (p, v₀) ∈ seedChirpSegmentDomain U c)
    (hv : Tendsto v atTop (𝓝 v₀)) (q : T) :
    Tendsto (fun k => seedChirpAverage F c (p, v k) q) atTop
        (𝓝 (seedChirpAverage F c (p, v₀) q)) := by
  have h₁ : ContinuousAt (seedChirpAverage F c) (p, v₀) :=
    ((contDiffOn_seedChirpAverage hU hF c).contDiffAt
      ((isOpen_seedChirpSegmentDomain hU c).mem_nhds hz)).continuousAt
  have h₂ : Tendsto (fun k => seedChirpAverage F c (p, v k)) atTop
      (𝓝 (seedChirpAverage F c (p, v₀))) :=
    h₁.tendsto.comp (tendsto_const_nhds.prodMk_nhds hv)
  exact ((ContinuousLinearMap.apply ℝ ℝ q).continuous.tendsto _).comp h₂

/-- Nearby segments are nondegenerate. -/
private theorem eventually_segment {U : Set T} (hU : IsOpen U) {c : ℝ} {p v₀ : T} {v : ℕ → T}
    (hz : (p, v₀) ∈ seedChirpSegmentDomain U c) (hv : Tendsto v atTop (𝓝 v₀)) :
    ∀ᶠ k in atTop, (p, v k) ∈ seedChirpSegmentDomain U c :=
  (tendsto_const_nhds.prodMk_nhds hv).eventually ((isOpen_seedChirpSegmentDomain hU c).mem_nhds hz)

end Average

section Ball

variable {α ε δ : ℝ} {Ω : Angles} {g : ℝ → ℝ} (b : OrthonormalBasis (Fin 3) ℝ Space)
  {f : Slow → ℝ} {F : ℕ → Slow → ℝ} {z : Slow}

/-- The first derivatives of the trial fields along the orbit through the point. -/
private theorem tendsto_ball_first (hF : ∀ k, ContDiffAt ℝ 2 (F k) z) (hf : ContDiffAt ℝ 2 f z)
    (h₁ : Tendsto (fun k => fderiv ℝ (F k) z) atTop (𝓝 (fderiv ℝ f z))) :
    Tendsto (fun k => acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (F k) z.1)
        (0, z.2)) atTop
      (𝓝 (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2))) := by
  refine seedInputs_tendsto_interior_first b tendsto_const_nhds ?_
  rw [(seedInputsOrbit_jet hf).1]
  simp only [fun k => (seedInputsOrbit_jet (ε := ε) (Ω := Ω) (hF k)).1]
  exact ((ContinuousLinearMap.compL ℝ ST Slow ℝ).flip (seedInputsOrbitMap ε Ω)).continuous.tendsto _
    |>.comp h₁

variable (hseg : (acousticInteriorCartesianFirst b
    (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2),
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2)) ∈
        seedChirpSegmentDomain seedInputsDomain (α * ε / 2))
  (hF : ∀ k, ContDiffAt ℝ 2 (F k) z) (hf : ContDiffAt ℝ 2 f z)
  (h₁ : Tendsto (fun k => fderiv ℝ (F k) z) atTop (𝓝 (fderiv ℝ f z)))

include hseg hF hf h₁

/-- Section 6.1: the physical prescription, applied to a fixed argument, is continuous in the first
derivatives of the trial field at a point at which the segment is nondegenerate. -/
theorem seedResidual_tendsto_ballTrial (h : Slow → ℝ) :
    Tendsto (fun k => seedInputsBallTrial α ε δ Ω g b (F k) h z) atTop
      (𝓝 (seedInputsBallTrial α ε δ Ω g b f h z)) := by
  set c := α * ε / 2 with hc
  set p := acousticInteriorCartesianFirst b (fun q : ST => hyperboloidReferenceHeight g q.2)
      (0, z.2)
  set H := acousticInteriorCartesianSecond b (fun q : ST => hyperboloidReferenceHeight g q.2)
      (0, z.2)
  set q := acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω h z.1) (0, z.2)
  set K := acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω h z.1) (0, z.2)
  set v₀ := acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2)
  let v : ℕ → SeedFirstJet 3 := fun k =>
    acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (F k) z.1) (0, z.2)
  have hv : Tendsto v atTop (𝓝 v₀) := tendsto_ball_first b hF hf h₁
  let R : SeedFirstJet 3 → ℝ := fun p => seedContract H (seedTensor α p)
  have hR : ContDiffOn ℝ ∞ R seedInputsDomain :=
    (seedContract H).contDiff.comp_contDiffOn (contDiffOn_seedTensor α)
  -- the averaged variation of the tensor
  have he {v : SeedFirstJet 3} (hs : (p, v) ∈ seedChirpSegmentDomain seedInputsDomain c) :
      (∫ t in (0 : ℝ)..1, seedContract H (seedTensorVariation α (seedJetSegment p v c t) q)) =
        seedChirpAverage R c (p, v) q := by
    rw [seedChirpAverage_apply isOpen_seedInputsDomain hR hs]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨hW, hw⟩ := hs t ht
    have hd := ((contDiffOn_seedTensor α).contDiffAt
      (isOpen_seedInputsDomain.mem_nhds (hs t ht))).differentiableAt (by simp)
    change seedContract H (seedTensorVariation α (p + t • (c • v)) q) =
        fderiv ℝ R (p + t • (c • v)) q
    rw [show fderiv ℝ R (p + t • (c • v)) = _ from
      ((seedContract H).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_seedTensor_apply hW hw]
  have hevent := eventually_segment isOpen_seedInputsDomain hseg hv
  have hend : ContinuousAt (seedTensor (n := 3) α) (seedJetSegment p v₀ c 1) :=
    ((contDiffOn_seedTensor α).contDiffAt
      (isOpen_seedInputsDomain.mem_nhds (hseg 1 ⟨zero_le_one, le_rfl⟩))).continuousAt
  have hsegc : Tendsto (fun k => seedJetSegment p (v k) c 1) atTop (𝓝 (seedJetSegment p v₀ c 1)) :=
    tendsto_const_nhds.add ((hv.const_smul c).const_smul (1 : ℝ))
  have t₁ : Tendsto (fun k => seedContract K (seedTensor α (seedJetSegment p (v k) c 1))) atTop
      (𝓝 (seedContract K (seedTensor α (seedJetSegment p v₀ c 1)))) :=
    ((seedContract K).continuous.tendsto _).comp (hend.tendsto.comp hsegc)
  have t₂ := tendsto_average isOpen_seedInputsDomain hR hseg hv q
  have hslope : (p, v₀) ∈ seedChirpSegmentDomain {q : SeedFirstJet 3 | seedSlope q ≠ 0} c :=
    fun t ht => (hseg t ht).2
  have t₃ := tendsto_average isOpen_interiorSeedChirpDomain (contDiffOn_interiorSeedChirp α)
      hslope hv q
  have hval {v : SeedFirstJet 3} (hs : (p, v) ∈ seedChirpSegmentDomain seedInputsDomain c) :
      seedTrialOperator α c p v q H K + δ * seedChirpCoefficient (interiorSeedChirp α) c 1 1 p v q =
        seedContract K (seedTensor α (seedJetSegment p v c 1)) + seedChirpAverage R c (p, v) q +
          δ * seedChirpAverage (interiorSeedChirp α) c (p, v) q := by
    rw [seedTrialOperator, he hs, seedChirpCoefficient, one_smul, one_smul]
  have hlim := (t₁.add t₂).add (t₃.const_mul δ)
  rw [← hval hseg] at hlim
  exact hlim.congr' (hevent.mono fun k hk => (hval hk).symm)

/-- The segments of nearby trial fields are nondegenerate for the physical prescription. -/
theorem seedResidual_eventually_ball_segment : ∀ᶠ k in atTop, (acousticInteriorCartesianFirst b
    (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2),
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (F k) z.1) (0, z.2)) ∈
        seedChirpSegmentDomain seedInputsDomain (α * ε / 2) :=
  eventually_segment isOpen_seedInputsDomain hseg (tendsto_ball_first b hF hf h₁)

end Ball

section OuterOperator

variable {α L κ c δ : ℝ} {p q v₀ : AcousticOuterFirstJet} {v : ℕ → AcousticOuterFirstJet}

/-- The scaled residual is continuous in the first derivatives where the denominators do not vanish.
-/
private theorem tendsto_residual (H : AcousticOuterSecondJet) {x₀ : ℝ × AcousticOuterFirstJet}
    (hx : x₀ ∈ outerSeedChirpDomain α L) {x : ℕ → ℝ × AcousticOuterFirstJet}
    (h : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun k =>
        acousticOuterResidual α L (x k).1 0 (x k).2 H) atTop
      (𝓝 (acousticOuterResidual α L x₀.1 0 x₀.2 H)) := by
  have h₁ := ((contDiffOn_outerSeedResidual α L H).contDiffAt
    ((isOpen_outerSeedChirpDomain α L).mem_nhds hx)).continuousAt
  exact h₁.tendsto.comp h

/-- The outer trial operator is continuous in the first derivatives of the trial field. -/
private theorem tendsto_outerOperator (H N : AcousticOuterSecondJet)
    (hs : ((κ, p), ((0 : ℝ), v₀)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c)
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k => outerSeedTrialOperator α L κ c p (v k) q H N) atTop
      (𝓝 (outerSeedTrialOperator α L κ c p v₀ q H N)) := by
  have hend : ((κ, p + c • v₀) : ℝ × AcousticOuterFirstJet) ∈ outerSeedChirpDomain α L := by
    have h := hs 1 ⟨zero_le_one, le_rfl⟩
    simpa only [one_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using h
  have hx : Tendsto (fun k => ((κ, p + c • v k) : ℝ × AcousticOuterFirstJet)) atTop
      (𝓝 (κ, p + c • v₀)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.add (hv.const_smul c))
  have hv' : Tendsto (fun k => ((0 : ℝ), v k)) atTop (𝓝 ((0 : ℝ), v₀)) :=
    tendsto_const_nhds.prodMk_nhds hv
  exact ((tendsto_residual N hend hx).sub (tendsto_residual 0 hend hx)).add
    (tendsto_average (isOpen_outerSeedChirpDomain α L) (contDiffOn_outerSeedResidual α L H) hs hv'
      ((0 : ℝ), q))

/-- The damping coefficient is continuous in the first derivatives of the trial field. -/
private theorem tendsto_outerChirp
    (hs : ((κ, p), ((0 : ℝ), v₀)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c)
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k => seedChirpCoefficient (outerSeedChirp α L) c 1 1 (κ, p) (0, v k) (0, q)) atTop
      (𝓝 (seedChirpCoefficient (outerSeedChirp α L) c 1 1 (κ, p) (0, v₀) (0, q))) := by
  have hv' : Tendsto (fun k => ((0 : ℝ), v k)) atTop (𝓝 ((0 : ℝ), v₀)) :=
    tendsto_const_nhds.prodMk_nhds hv
  have h := tendsto_average (isOpen_outerSeedChirpDomain α L) (contDiffOn_outerSeedChirp α L) hs hv'
    ((0 : ℝ), q)
  simp only [seedChirpCoefficient, one_smul]
  exact h

end OuterOperator

section Outer

variable {α L K ε δ : ℝ} {Ω : Angles} (hα : 0 < α) (hL : 0 < L)
    (e : OrthonormalBasis (Fin 3) ℝ Space)
  {f : Slow → ℝ} {F : ℕ → Slow → ℝ} {z : Slow} (hz : z.2 ≠ 0)
  (hF : ∀ k, ContDiffAt ℝ 2 (F k) z) (hf : ContDiffAt ℝ 2 f z)
  (h₁ : Tendsto (fun k => fderiv ℝ (F k) z) atTop (𝓝 (fderiv ℝ f z)))
  (h₂ : Tendsto (fun k => fderiv ℝ (fderiv ℝ (F k)) z) atTop (𝓝 (fderiv ℝ (fderiv ℝ f) z)))

include hα hL hz hF hf h₁ h₂

/-- The first derivatives of the trial fields in the null chart. -/
private theorem tendsto_outer_first : Tendsto (fun k => acousticOuterFirst (scaledAcousticGraphJet
    (nullSphereRadius (α * L)) (seedInputsNullField α L ε Ω (F k) z.1) 0 (seedInputsHeight α L z.2)
      (sphereNormalize z.2) e)) atTop (𝓝 (acousticOuterFirst (scaledAcousticGraphJet
        (nullSphereRadius (α * L)) (seedInputsNullField α L ε Ω f z.1) 0 (seedInputsHeight α L z.2)
          (sphereNormalize z.2) e))) := by
  let κ := seedInputsHeight α L z.2
  let q₀ : Chart := (0, κ, (sphereNormalize z.2 : Space))
  let Φ : Chart → Slow := fun q =>
    (q.1 • (ε⁻¹ • Ω) + z.1, Real.sinh (radialXi α L q.2.1) • q.2.2)
  have hκ : 0 < κ := seedInputsHeight_pos hα hL z.2
  have hq : Φ q₀ = z := by
    change ((0 : ℝ) • (ε⁻¹ • Ω) + z.1, Real.sinh (radialXi α L (seedInputsHeight α L z.2)) •
      (sphereNormalize z.2 : Space)) = z
    rw [zero_smul, zero_add, sinh_radialXi_seedInputsHeight_smul hα hL hz]
  have hΦ : ContDiffAt ℝ 2 Φ q₀ := by
    have hξ : ContDiffAt ℝ 2 (fun q : Chart => radialXi α L q.2.1) q₀ :=
      ContDiffAt.comp (g := radialXi α L) q₀
        ((contDiffAt_radial_xi hα hL hκ).of_le (by simp)) contDiffAt_snd.fst
    exact ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk
      (hξ.sinh.smul contDiffAt_snd.snd)
  obtain ⟨o1, o2⟩ := seedInputs_tendsto_comp_jet (h := F) (h₀ := f) (Φ := Φ) (q := q₀)
    (fun k => hq.symm ▸ hF k) (hq.symm ▸ hf) hΦ (hq.symm ▸ h₁) (hq.symm ▸ h₂)
  exact (seedInputs_tendsto_outer_jet (J := nullSphereRadius (α * L)) (a := 0) (κ := κ)
    (y := sphereNormalize z.2) e o1 o2).1

variable {Gb : ℝ → ℝ} {P : Cover → ℝ} (hseg : let κ := seedInputsHeight α L z.2
  let jet := fun G : Chart → ℝ =>
    scaledAcousticGraphJet (nullSphereRadius (α * L)) G 0 κ (sphereNormalize z.2) e
  ((κ, acousticOuterFirst (jet (seedShellBase K ε Ω Gb P z.1))),
    ((0 : ℝ), acousticOuterFirst (jet (seedInputsNullField α L ε Ω f z.1)))) ∈
      seedChirpSegmentDomain (outerSeedChirpDomain α L) (ε / 2))

include hseg

/-- Section 6.1: the outer prescription, applied to a fixed argument, is continuous in the trial
field at a point at which the segment is nondegenerate. It depends on the first derivatives of the
trial field only; the convergence of the first two derivatives is assumed. -/
theorem seedResidual_tendsto_outerTrial (h : Slow → ℝ) :
    Tendsto (fun k => seedInputsOuterTrial α L K ε δ Ω Gb P e (F k) h z) atTop
      (𝓝 (seedInputsOuterTrial α L K ε δ Ω Gb P e f h z)) := by
  have hv := tendsto_outer_first (ε := ε) (Ω := Ω) hα hL e hz hF hf h₁ h₂
  exact ((tendsto_outerOperator _ _ hseg hv).add
    ((tendsto_outerChirp hseg hv).const_mul δ)).const_mul (ε / 2)

/-- The segments of nearby trial fields are nondegenerate for the outer prescription. -/
theorem seedResidual_eventually_outer_segment : ∀ᶠ k in atTop, let κ := seedInputsHeight α L z.2
    let jet := fun G : Chart → ℝ =>
      scaledAcousticGraphJet (nullSphereRadius (α * L)) G 0 κ (sphereNormalize z.2) e
    ((κ, acousticOuterFirst (jet (seedShellBase K ε Ω Gb P z.1))),
      ((0 : ℝ), acousticOuterFirst (jet (seedInputsNullField α L ε Ω (F k) z.1)))) ∈
        seedChirpSegmentDomain (outerSeedChirpDomain α L) (ε / 2) :=
  eventually_segment (isOpen_outerSeedChirpDomain α L) hseg
    (tendsto_const_nhds.prodMk_nhds (tendsto_outer_first hα hL e hz hF hf h₁ h₂))

end Outer

end NLW
