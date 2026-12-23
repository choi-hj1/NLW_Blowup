module

public import NLW.Acoustic.BaseFamilySeedInputsRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical prescription between `K / 2` and the interface

Section 6.1. The nonradial approximation is switched off for `κ ≥ K / 2`. There the graph of the
outer prescription is the graph of the physical one, so, if the segment of the trial field is
nondegenerate in the null chart, it is also nondegenerate in the physical chart. Hence the exact
difference formula of the physical prescription holds for `K / 2 < κ` under the condition on the
segment in the null chart. No smallness of the trial field in the physical chart is needed.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

variable {α L K ε δ : ℝ} {Ω : Angles} {g : ℝ → ℝ} {P : Cover → ℝ} {f : Slow → ℝ}

/-- Section 6.1: the physical prescription on the diagonal differs from its source by the interior
residual divided by the scale, if the segment of the trial field is nondegenerate. -/
theorem seedResidual_ball_sub_source (hα : 0 < α) (hε : 0 < ε) (hg : ContDiff ℝ ∞ g)
    (hge : Function.Even g) (hf : ContDiff ℝ 2 f) (b : OrthonormalBasis (Fin 3) ℝ Space) {z : Slow}
    (hseg : (acousticInteriorCartesianFirst b (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2),
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2)) ∈
        seedChirpSegmentDomain seedInputsDomain (α * ε / 2)) :
    let G := seedBallGraph α ε (hyperboloidReferenceHeight g) (seedInputsOrbit ε Ω f z.1)
    acousticInteriorCartesianFirst b G (0, z.2) ∈ seedInputsDomain ∧
      seedInputsBallTrial α ε δ Ω g b f f z - seedInputsBallSource α ε δ g b z =
        acousticInteriorResidual α δ (acousticInteriorCartesianFirst b G (0, z.2))
          (acousticInteriorCartesianSecond b G (0, z.2)) / (α * ε / 2) := by
  intro G
  let w : ST := (0, z.2)
  let g₀ : ST → ℝ := fun q => hyperboloidReferenceHeight g q.2
  let corr := seedInputsOrbit ε Ω f z.1
  let t := α * ε / 2
  have ht : t ≠ 0 := by positivity
  have hcorr : ContDiffAt ℝ 2 corr w := (contDiff_seedInputsOrbit hf z.1).contDiffAt
  have hgb : ContDiffAt ℝ 2 (hyperboloidReferenceHeight g) z.2 :=
    ((contDiff_hyperboloidReferenceHeight hg hge).of_le (by simp)).contDiffAt
  have hg₀ : ContDiffAt ℝ 2 g₀ w := hgb.fun_comp w contDiffAt_snd
  let p := acousticInteriorCartesianFirst b g₀ w
  let v := acousticInteriorCartesianFirst b corr w
  have hfirst : acousticInteriorCartesianFirst b G w = seedJetSegment p v t 1 := by
    have h := acousticInteriorCartesianFirst_seed_segment b
      (hg₀.differentiableAt (by simp)) (hcorr.differentiableAt (by simp)) t 1
    rw [one_mul] at h
    exact h
  have hsecond : acousticInteriorCartesianSecond b G w =
      acousticInteriorCartesianSecond b g₀ w + t • acousticInteriorCartesianSecond b corr w :=
    acousticInteriorCartesianSecond_seed_add b hg₀ hcorr t
  have hW : ∀ s ∈ Icc (0 : ℝ) 1, seedSpacelike (seedJetSegment p v t s) ≠ 0 := fun s hs => (hseg s hs).1
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, seedSlope (seedJetSegment p v t s) ≠ 0 := fun s hs => (hseg s hs).2
  have hz : (p, v) ∈ seedChirpSegmentDomain {q | seedSlope q ≠ 0} t := hw
  have h₁ := seed_normalized_difference (α := α) (acousticInteriorCartesianSecond b g₀ w)
    (acousticInteriorCartesianSecond b corr w) ht hW hw
  have h₂ := seedChirpAverage_eq_div isOpen_interiorSeedChirpDomain (contDiffOn_interiorSeedChirp α) ht hz
  have hend : seedJetSegment p v t 1 = p + t • v := by simp only [seedJetSegment, one_smul]
  refine ⟨by
    rw [show acousticInteriorCartesianFirst b G (0, z.2) = _ from hfirst]
    exact hseg 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  change (seedTrialOperator α t p v v (acousticInteriorCartesianSecond b g₀ w)
        (acousticInteriorCartesianSecond b corr w) +
        δ * seedChirpCoefficient (interiorSeedChirp α) t 1 1 p v v) -
      (-seedResidual α p (acousticInteriorCartesianSecond b g₀ w) / t +
        δ * seedChirpSource (interiorSeedChirp α) 1 (1 / t) p) =
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b G w)
        (acousticInteriorCartesianSecond b G w) / t
  have h₃ : seedChirpCoefficient (interiorSeedChirp α) t 1 1 p v v =
      seedChirpAverage (interiorSeedChirp α) t (p, v) v := by
    rw [seedChirpCoefficient, one_smul, one_smul]
  have h₄ : seedChirpSource (interiorSeedChirp α) 1 (1 / t) p = -(1 / t) * interiorSeedChirp α p :=
    one_smul ℝ _
  rw [h₃, h₄, h₂, ← h₁, acousticInteriorResidual_eq_add_chirp, hfirst, hsecond, hend]
  field_simp
  ring

/-- Section 6.1: at a point off the axis at which the outer prescription is nondegenerate, the first
derivative of the graph of the whole seed is nondegenerate in the physical chart, and its interior
residual is `2 α κ` times the scaled residual. -/
theorem seedResidual_common (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (hf : ContDiff ℝ 2 f)
    (b : OrthonormalBasis (Fin 3) ℝ Space) {z : Slow} (hz : z.2 ≠ 0)
    (hP : seedInputsHeight α L z.2 < K →
      ContDiffAt ℝ 2 P (z.1, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)))
    (hnd : (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (seedInputsGraph α L K ε g P f) z.1)
        (0, z.2) ∈ seedInputsDomain) ∨ ∃ e : OrthonormalBasis (Fin 3) ℝ Space,
          e 0 = (sphereNormalize z.2 : Space) ∧
          let p := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
            (seedInputsNullGraph α L K ε Ω g P f z.1) 0 (seedInputsHeight α L z.2) (sphereNormalize z.2) e)
          acousticOuterNumerator α L (seedInputsHeight α L z.2) p ≠ 0 ∧ acousticOuterSlope α p ≠ 0) :
    acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (seedInputsGraph α L K ε g P f) z.1)
        (0, z.2) ∈ seedInputsDomain ∧
      seedInputsResidual α ε δ Ω b (seedInputsGraph α L K ε g P f) z =
        2 * α * seedInputsHeight α L z.2 * scaledAcousticGraphRhs α L δ
          (seedInputsNullGraph α L K ε Ω g P f z.1) 0 (seedInputsHeight α L z.2) (sphereNormalize z.2) := by
  set Gr := seedInputsGraph α L K ε g P f with hGrd
  have hκ := seedInputsHeight_pos hα hL z.2
  have hb := mul_seedInputsHeight_lt_one hα hL hz
  have hx := sinh_radialXi_seedInputsHeight_smul hα hL hz
  have hGr : ContDiffAt ℝ 2 Gr z := contDiffAt_seedInputsGraph hK hg hge hf hz hP
  have hU : ContDiffAt ℝ 2 (seedInputsNullGraph α L K ε Ω g P f z.1)
      (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)) :=
    (contDiffAt_seedShellBase hα hL hK hg z.1 hκ hP).add
      (contDiffAt_const.mul (contDiffAt_seedInputsNullField hα hL Ω (by simp) hf z.1 hκ))
  have hO : ContDiffAt ℝ 2 (seedInputsOrbit ε Ω Gr z.1) (0, z.2) := by
    have hG' : ContDiffAt ℝ 2 Gr ((0 : ℝ) • (ε⁻¹ • Ω) + z.1, z.2) := by
      rw [zero_smul, zero_add]
      exact hGr
    exact ContDiffAt.comp (g := Gr) (f := fun q : ST => ((q.1 • (ε⁻¹ • Ω) + z.1, q.2) : Slow))
      (0, z.2) hG'
      (((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd)
  have hev : ∀ᶠ q : Chart in 𝓝 (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)),
      seedInputsOrbit ε Ω Gr z.1
          (q.1, Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) =
        radialXi α L q.2.1 + α * seedInputsNullGraph α L K ε Ω g P f z.1
          (q.1, q.2.1, (sphereNormalize q.2.2 : Space)) := by
    have hc : Continuous fun q : Chart => q.2.1 := continuous_fst.comp continuous_snd
    have h1 := (hc.continuousAt (x := (0, seedInputsHeight α L z.2,
      (sphereNormalize z.2 : Space)))).eventually (Ioi_mem_nhds hκ)
    have h2 := ((continuous_const.mul hc).continuousAt (x := (0, seedInputsHeight α L z.2,
      (sphereNormalize z.2 : Space)))).eventually (Iio_mem_nhds hb)
    filter_upwards [h1, h2] with q hq1 hq2
    exact seedInputsGraph_eq_nullGraph hα hL hge z.1 hq1 hq2 q.1 (sphereNormalize q.2.2)
  have hmain := seedInputs_cartesian_residual_eq (δ := δ) (a := 0)
    (κ := seedInputsHeight α L z.2) (y := sphereNormalize z.2) b hα hL hαL hκ hb hU
    (by rw [hx]; exact hO) hev (by rw [hx]; exact hnd.imp (fun h => ⟨h.2, h.1⟩) id)
  rw [hx] at hmain
  exact ⟨⟨hmain.2.1, hmain.1⟩, hmain.2.2⟩

/-- For `κ > K / 2` the graph of the whole seed has the derivatives of the graph of the physical
prescription, because the factor `1 - χ` of the approximation in the graph vanishes there. -/
theorem seedResidual_graph_ball (hK : 0 < K) (b : OrthonormalBasis (Fin 3) ℝ Space) {z : Slow}
    (hz : z.2 ≠ 0) (hκ : K / 2 < seedInputsHeight α L z.2) :
    acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (seedInputsGraph α L K ε g P f) z.1) (0, z.2) =
        acousticInteriorCartesianFirst b (seedBallGraph α ε (hyperboloidReferenceHeight g)
          (seedInputsOrbit ε Ω f z.1)) (0, z.2) ∧
      acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω (seedInputsGraph α L K ε g P f) z.1)
          (0, z.2) =
        acousticInteriorCartesianSecond b (seedBallGraph α ε (hyperboloidReferenceHeight g)
          (seedInputsOrbit ε Ω f z.1)) (0, z.2) := by
  have he := seedInputsGraph_eventuallyEq_ball (α := α) (L := L) (ε := ε) (Ω := Ω) (g := g) (P := P)
    (f := f) hK z.1 hz hκ 0
  simp only [acousticInteriorCartesianFirst, acousticInteriorCartesianSecond, he.fderiv_eq,
    he.fderiv.fderiv_eq, and_self]

/-- Section 6.1: for `κ > K / 2` a nondegenerate segment of the outer prescription is nondegenerate
for the physical prescription. -/
theorem seedResidual_ball_segment (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (hf : ContDiff ℝ 2 f)
    (b : OrthonormalBasis (Fin 3) ℝ Space) {z : Slow} (hz : z.2 ≠ 0)
    (hκ : K / 2 < seedInputsHeight α L z.2)
    (hP : seedInputsHeight α L z.2 < K →
      ContDiffAt ℝ 2 P (z.1, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)))
    (hseg : ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize z.2 : Space) →
      let jt := fun U : Chart → ℝ =>
        scaledAcousticGraphJet (nullSphereRadius (α * L)) U 0 (seedInputsHeight α L z.2) (sphereNormalize z.2) e
      ((seedInputsHeight α L z.2,
          acousticOuterFirst (jt (seedShellBase K ε Ω (seedRadialPotential α L g) P z.1))),
        ((0 : ℝ), acousticOuterFirst (jt (seedInputsNullField α L ε Ω f z.1)))) ∈
          seedChirpSegmentDomain (outerSeedChirpDomain α L) (ε / 2)) :
    (acousticInteriorCartesianFirst b (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2),
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2)) ∈
        seedChirpSegmentDomain seedInputsDomain (α * ε / 2) := by
  intro t ht
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial (sphereNormalize z.2)
  let f' : Slow → ℝ := fun y => t * f y
  have hf' : ContDiff ℝ 2 f' := contDiff_const.mul hf
  have hκ₀ := seedInputsHeight_pos hα hL z.2
  have hbase := contDiffAt_seedShellBase (K := K) (ε := ε) (Ω := Ω) hα hL hK hg z.1 hκ₀ hP
  have hcorr := contDiffAt_seedInputsNullField (ε := ε) hα hL Ω (n := 2) (by simp) hf z.1
    (q := (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space))) hκ₀
  have hG : seedInputsNullGraph α L K ε Ω g P f' z.1 = fun q =>
      seedShellBase K ε Ω (seedRadialPotential α L g) P z.1 q +
        (t * (ε / 2)) * seedInputsNullField α L ε Ω f z.1 q := by
    funext q
    change seedShellBase K ε Ω (seedRadialPotential α L g) P z.1 q +
      ε / 2 * (t * seedInputsNullField α L ε Ω f z.1 q) = _
    ring
  have hjet := (acousticOuter_scaledAcousticGraphJet_add_mul
    (J := nullSphereRadius (α * L)) e hbase hcorr (t * (ε / 2))).1
  have hout := hseg e he t ht
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, smul_smul] at hout
  have hcommon := (seedResidual_common (δ := 0) (ε := ε) (Ω := Ω) hα hL hαL hK hg hge hf' b hz hP
    (Or.inr ⟨e, he, by
      rw [hG]
      dsimp only
      rw [hjet]
      exact hout.2⟩)).1
  rw [(seedResidual_graph_ball hK b hz hκ).1] at hcommon
  have hgb : ContDiffAt ℝ 2 (hyperboloidReferenceHeight g) z.2 :=
    ((contDiff_hyperboloidReferenceHeight hg hge).of_le (by simp)).contDiffAt
  have hg₀ : ContDiffAt ℝ 2 (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2) :=
    hgb.fun_comp ((0, z.2) : ST) contDiffAt_snd
  have hc : ContDiffAt ℝ 2 (seedInputsOrbit ε Ω f z.1) (0, z.2) :=
    (contDiff_seedInputsOrbit hf z.1).contDiffAt
  have hline := acousticInteriorCartesianFirst_seed_segment b (hg₀.differentiableAt (by simp))
    (hc.differentiableAt (by simp)) (α * ε / 2) t
  have hsame : seedBallGraph α ε (hyperboloidReferenceHeight g) (seedInputsOrbit ε Ω f' z.1) =
      fun q : ST => hyperboloidReferenceHeight g q.2 + t * (α * ε / 2) * seedInputsOrbit ε Ω f z.1 q := by
    funext q
    change hyperboloidReferenceHeight g q.2 + α * ε / 2 * (t * seedInputsOrbit ε Ω f z.1 q) = _
    ring
  rw [hsame, hline] at hcommon
  exact hcommon

end NLW
