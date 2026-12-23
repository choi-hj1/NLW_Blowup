module

public import NLW.Acoustic.SeedResidualFinalSegment
public import NLW.Acoustic.BaseFamilySeedEstSource
import NLW.Acoustic.BaseFamilySeedInputsField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two sources of the seed where both prescriptions are used

Section 6.1, with the damping `δ`. The source of each prescription is the negative residual of the
base graph, with the damping included, in the normalization of the prescription. For `κ > K / 2` the
base graphs of the two prescriptions agree. So the source of the physical prescription is `4 κ / ε`
times the source of the outer one, if the base graph is nondegenerate at the point.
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

variable {α L K ε δ : ℝ} {Ω : Angles} {g : ℝ → ℝ} {P : Cover → ℝ}

/-- The source of the outer prescription is the undamped one plus `δ` times the damping part. -/
theorem seedResidual_outerSource_split (Gb : ℝ → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (z : Slow) :
    seedInputsOuterSource α L K ε δ Ω Gb P e z =
      seedInputsOuterSource α L K ε 0 Ω Gb P e z + δ * seedEstOuterChirp α L K ε Ω Gb P e z := by
  simp only [seedInputsOuterSource, seedEstOuterChirp, zero_mul, add_zero]

/-- The source of the physical prescription is the undamped one plus `δ` times the damping part. -/
theorem seedResidual_ballSource_split (b : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) :
    seedInputsBallSource α ε δ g b z =
      seedInputsBallSource α ε 0 g b z + δ * seedEstBallChirp α ε g b z := by
  simp only [seedInputsBallSource, seedEstBallChirp, zero_mul, add_zero]

/-- The source of the outer prescription is the negative residual of the base graph with the
damping. At the point the base is assumed nondegenerate, and for `κ < K` the approximation `P` is
assumed twice continuously differentiable. -/
theorem seedResidual_outerSource_eq (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hg : ContDiff ℝ ∞ g)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {z : Slow} (he : e 0 = (sphereNormalize z.2 : Space))
    (hP : seedInputsHeight α L z.2 < K →
      ContDiffAt ℝ 2 P (z.1, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)))
    (hnd : (seedInputsHeight α L z.2,
        acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedShellBase K ε Ω (seedRadialPotential α L g) P z.1) 0 (seedInputsHeight α L z.2)
        (sphereNormalize z.2) e)) ∈ outerSeedChirpDomain α L) :
    seedInputsOuterSource α L K ε δ Ω (seedRadialPotential α L g) P e z =
      -scaledAcousticGraphRhs α L δ (seedShellBase K ε Ω (seedRadialPotential α L g) P z.1) 0
        (seedInputsHeight α L z.2) (sphereNormalize z.2) := by
  have hκ := seedInputsHeight_pos hα hL z.2
  have hbase := contDiffAt_seedShellBase (K := K) (ε := ε) (Ω := Ω) hα hL hK hg z.1 hκ hP
  rw [← scaledAcousticGraphJet_scaledRhs_eq he hbase hnd.1 hnd.2.2]
  let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
    (seedShellBase K ε Ω (seedRadialPotential α L g) P z.1) 0 (seedInputsHeight α L z.2)
      (sphereNormalize z.2) e
  have h := acousticOuterResidual_eq_add_chirp α L (seedInputsHeight α L z.2) δ
    (acousticOuterFirst j) (acousticOuterSecond j)
  have h₀ : acousticOuterResidual α L (seedInputsHeight α L z.2) δ (acousticOuterFirst j)
      (acousticOuterSecond j) = j.scaledRhs α L (seedInputsHeight α L z.2) δ := by
    change (acousticOuterJet (acousticOuterFirst j) (acousticOuterSecond j)).scaledRhs α L _ δ = _
    rw [acousticOuterJet_split]
  change -acousticOuterResidual α L (seedInputsHeight α L z.2) 0 (acousticOuterFirst j)
      (acousticOuterSecond j) + δ * seedChirpSource (outerSeedChirp α L) 1 1
        (seedInputsHeight α L z.2, acousticOuterFirst j) =
    -j.scaledRhs α L (seedInputsHeight α L z.2) δ
  rw [← h₀, h, seedChirpSource, one_smul]
  ring

/-- For `κ > K / 2` and off the axis the source of the physical prescription is `4 κ / ε` times the
source of the outer one. At the point the base is assumed nondegenerate in the null chart, and for
`κ < K` the approximation `P` is assumed twice continuously differentiable. -/
theorem seedResidual_source_match (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hε : 0 < ε)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (b e : OrthonormalBasis (Fin 3) ℝ Space)
        {z : Slow}
    (hz : z.2 ≠ 0) (he : e 0 = (sphereNormalize z.2 : Space))
        (hκ : K / 2 < seedInputsHeight α L z.2)
    (hP : seedInputsHeight α L z.2 < K →
      ContDiffAt ℝ 2 P (z.1, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)))
    (hnd : (seedInputsHeight α L z.2,
        acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedShellBase K ε Ω (seedRadialPotential α L g) P z.1) 0 (seedInputsHeight α L z.2)
        (sphereNormalize z.2) e)) ∈ outerSeedChirpDomain α L) :
    seedInputsBallSource α ε δ g b z = 4 * seedInputsHeight α L z.2 / ε *
      seedInputsOuterSource α L K ε δ Ω (seedRadialPotential α L g) P e z := by
  let f₀ : Slow → ℝ := fun _ => 0
  have hf₀ : ContDiff ℝ 2 f₀ := contDiff_const
  have hnull : seedInputsNullGraph α L K ε Ω g P f₀ z.1 =
      seedShellBase K ε Ω (seedRadialPotential α L g) P z.1 := by
    funext q
    change seedShellBase K ε Ω (seedRadialPotential α L g) P z.1 q + ε / 2 * (0 : ℝ) = _
    rw [mul_zero, add_zero]
  have hball : seedBallGraph α ε (hyperboloidReferenceHeight g) (seedInputsOrbit ε Ω f₀ z.1) =
      fun q : ST => hyperboloidReferenceHeight g q.2 := by
    funext q
    change hyperboloidReferenceHeight g q.2 + α * ε / 2 * (0 : ℝ) = _
    rw [mul_zero, add_zero]
  have hcommon := (seedResidual_common (δ := δ) (ε := ε) (Ω := Ω) hα hL hαL hK hg hge hf₀ b hz hP
    (Or.inr ⟨e, he, by rw [hnull]; exact hnd.2⟩)).2
  rw [hnull] at hcommon
  obtain ⟨g₁, g₂⟩ := seedResidual_graph_ball (ε := ε) (Ω := Ω) (g := g) (P := P) (f :=
      f₀) hK b hz hκ
  rw [hball] at g₁ g₂
  simp only [seedInputsResidual, g₁, g₂] at hcommon
  have hsrc : seedInputsBallSource α ε δ g b z = -(acousticInteriorResidual α δ
      (acousticInteriorCartesianFirst b (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2))
      (acousticInteriorCartesianSecond b (fun q : ST => hyperboloidReferenceHeight g q.2)
          (0, z.2)) /
        (α * ε / 2)) := by
    rw [acousticInteriorResidual_eq_add_chirp]
    simp only [seedInputsBallSource, seedChirpSource, one_smul]
    ring
  rw [hsrc, hcommon, seedResidual_outerSource_eq hα hL hK hg e he hP hnd]
  field_simp
  ring

/-- The outer prescription at a point off the axis depends only on the two fields near the point. -/
theorem seedResidual_outerTrial_congr (hα : 0 < α) (hL : 0 < L) (Gb : ℝ → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {f f' h h' : Slow → ℝ} {z : Slow} (hz : z.2 ≠ 0)
    (hf : f =ᶠ[𝓝 z] f') (hh : h =ᶠ[𝓝 z] h') :
    seedInputsOuterTrial α L K ε δ Ω Gb P e f h z =
        seedInputsOuterTrial α L K ε δ Ω Gb P e f' h' z := by
  let q₀ : Chart := (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space))
  let Φ : Chart → Slow := fun q =>
    (q.1 • (ε⁻¹ • Ω) + z.1, Real.sinh (radialXi α L q.2.1) • q.2.2)
  have hκ : 0 < seedInputsHeight α L z.2 := seedInputsHeight_pos hα hL z.2
  have hq : Φ q₀ = z := by
    change ((0 : ℝ) • (ε⁻¹ • Ω) + z.1, Real.sinh (radialXi α L (seedInputsHeight α L z.2)) •
      (sphereNormalize z.2 : Space)) = z
    rw [zero_smul, zero_add, sinh_radialXi_seedInputsHeight_smul hα hL hz]
  have hΦ : ContinuousAt Φ q₀ := by
    have hξ : ContDiffAt ℝ 2 (fun q : Chart => radialXi α L q.2.1) q₀ :=
      ContDiffAt.comp (g := radialXi α L) q₀
        ((contDiffAt_radial_xi hα hL hκ).of_le (by simp)) contDiffAt_snd.fst
    exact (((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk
      (hξ.sinh.smul contDiffAt_snd.snd)).continuousAt
  rw [ContinuousAt, hq] at hΦ
  have k {u u' : Slow → ℝ} (hu : u =ᶠ[𝓝 z] u') :
      seedInputsNullField α L ε Ω u z.1 =ᶠ[𝓝 q₀] seedInputsNullField α L ε Ω u' z.1 :=
          hΦ.eventually hu
  have j {G G' : Chart → ℝ} (hG : G =ᶠ[𝓝 q₀] G') : scaledAcousticGraphJet
      (nullSphereRadius (α * L)) G 0
      (seedInputsHeight α L z.2) (sphereNormalize z.2) e = scaledAcousticGraphJet
        (nullSphereRadius (α * L)) G' 0 (seedInputsHeight α L z.2) (sphereNormalize z.2) e := by
    have d₁ : fderiv ℝ G (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)) =
        fderiv ℝ G' (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)) := hG.fderiv_eq
    have d₂ : fderiv ℝ (fderiv ℝ G) (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)) =
        fderiv ℝ (fderiv ℝ G') (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)) :=
      hG.fderiv.fderiv_eq
    simp only [scaledAcousticGraphJet, phaseGraphRadial, d₁, d₂]
  simp only [seedInputsOuterTrial, j (k hf), j (k hh)]

end NLW
