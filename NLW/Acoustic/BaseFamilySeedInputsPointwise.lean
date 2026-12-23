module

public import NLW.Acoustic.BaseFamilySeedInputsField
import NLW.Angular.ConeSurface
import NLW.Radial.JetBox
import NLW.Radial.RatioExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The blended trial equation at one point of the seed

Section 6.1, equations of the trial operator. The interior trial operator is the physical
prescription with weight one for `κ ≥ 1.3 K`, the outer prescription for `κ ≤ 1.1 K`, and a
combination with nonnegative weights between. On the diagonal each prescription is the exact
normalized difference of the same residual. The interior residual is `2 α κ` times the scaled one.
Thus the blended equation at the fixed point gives the uncut equation wherever the total weight is
positive.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

section Height

/-- The null height of a point of the hyperboloid. -/
@[expose] def seedInputsHeight (α L : ℝ) (x : Space) : ℝ :=
  radialKappa α L (Real.arsinh ‖x‖)

theorem seedInputsHeight_pos {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (x : Space) :
    0 < seedInputsHeight α L x := radial_kappa_pos hα hL

theorem radialXi_seedInputsHeight {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (x : Space) :
    radialXi α L (seedInputsHeight α L x) = Real.arsinh ‖x‖ := radialXi_radialKappa hα hL _

theorem mul_seedInputsHeight_lt_one {α L : ℝ} (hα : 0 < α) (hL : 0 < L) {x : Space}
    (hx : x ≠ 0) : α * L * seedInputsHeight α L x < 1 := by
  rw [seedInputsHeight, mul_radial_kappa_eq_exp hα.ne' hL.ne', Real.exp_lt_one_iff]
  have := Real.arsinh_pos_iff.mpr (norm_pos_iff.mpr hx)
  linarith only [this]

/-- Polar coordinates by null height and direction. -/
theorem sinh_radialXi_seedInputsHeight_smul {α L : ℝ} (hα : 0 < α) (hL : 0 < L) {x : Space}
    (hx : x ≠ 0) :
    Real.sinh (radialXi α L (seedInputsHeight α L x)) • (sphereNormalize x : Space) = x := by
  rw [radialXi_seedInputsHeight hα hL, Real.sinh_arsinh, coe_sphereNormalize_of_ne_zero hx,
    smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem radialXi_pos {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) (hb : α * L * κ < 1) :
    0 < radialXi α L κ := by
  rw [radialXi_eq_neg_log_div_two hα hL hκ]
  exact half_pos (neg_pos.mpr (Real.log_neg (mul_pos (mul_pos hα hL) hκ) hb))

theorem seedInputsHeight_sinh_smul {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (hb : α * L * κ < 1) (y : UnitSphere) :
    seedInputsHeight α L (Real.sinh (radialXi α L κ) • (y : Space)) = κ := by
  have hs := Real.sinh_pos_iff.mpr (radialXi_pos hα hL hκ hb)
  rw [seedInputsHeight, norm_smul, mem_sphere_zero_iff_norm.mp y.property, mul_one,
    Real.norm_of_nonneg hs.le, Real.arsinh_sinh, radialKappa_radialXi hα hL hκ]

/-- The region above a null height is an open ball of the hyperboloid. -/
theorem lt_seedInputsHeight {α L low : ℝ} (hα : 0 < α) (hL : 0 < L) {x : Space}
    (hx : ‖x‖ < Real.sinh (radialXi α L low)) : low < seedInputsHeight α L x := by
  by_contra hn
  have hp := seedInputsHeight_pos hα hL x
  have he : Real.sinh (radialXi α L (seedInputsHeight α L x)) = ‖x‖ := by
    rw [radialXi_seedInputsHeight hα hL, Real.sinh_arsinh]
  rcases (not_lt.mp hn).eq_or_lt with h | h
  · rw [h] at he
    exact (he ▸ hx).false
  · exact (hx.trans (he ▸ sinh_radialXi_lt hα hL hp h)).false

/-- The null height is regular off the axis. -/
theorem contDiffAt_seedInputsHeight {α L : ℝ} {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (seedInputsHeight α L) x := by
  have h : ContDiffAt ℝ ∞ (fun y : Space ↦ Real.arsinh ‖y‖) x :=
    ((Real.contDiff_arsinh (n := ∞)).contDiffAt).comp x (contDiffAt_norm ℝ hx)
  exact ((contDiffAt_const.mul h).exp).div_const _

end Height

section Conjugation

/-- Lemma 3.2: the interior residual of `g = ξ + α U` is `2 α κ` times the scaled residual of `U`.
The nondegeneracy may be known in either chart. -/
theorem seedInputs_cartesian_residual_eq
    {α L δ a κ : ℝ} {y : UnitSphere} {U : Chart → ℝ} {g : ST → ℝ}
    (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hκ : 0 < κ) (hb : α * L * κ < 1)
    (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space)))
    (hg : ContDiffAt ℝ 2 g (a, Real.sinh (radialXi α L κ) • (y : Space)))
    (heq : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)),
      g (q.1, Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) =
        radialXi α L q.2.1 + α * U (q.1, q.2.1, (sphereNormalize q.2.2 : Space)))
    (hnd : (seedSlope (acousticInteriorCartesianFirst b g
          (a, Real.sinh (radialXi α L κ) • (y : Space))) ≠ 0 ∧
        seedSpacelike (acousticInteriorCartesianFirst b g
          (a, Real.sinh (radialXi α L κ) • (y : Space))) ≠ 0) ∨
      ∃ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (y : Space) ∧
        let p := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e)
        acousticOuterNumerator α L κ p ≠ 0 ∧ acousticOuterSlope α p ≠ 0) :
    let z : ST := (a, Real.sinh (radialXi α L κ) • (y : Space))
    seedSlope (acousticInteriorCartesianFirst b g z) ≠ 0 ∧
      seedSpacelike (acousticInteriorCartesianFirst b g z) ≠ 0 ∧
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g z)
        (acousticInteriorCartesianSecond b g z) =
          2 * α * κ * scaledAcousticGraphRhs α L δ U a κ y := by
  have hp : 0 < α * L * κ := mul_pos (mul_pos hα hL) hκ
  have hJ := nullSphereRadius_pos (mul_pos hα hL) hαL
  have hd : ScaledAcousticJet.chartDenom α L κ ≠ 0 := (sub_pos.mpr hb).ne'
  rw [radialXi_eq_neg_log_div_two hα hL hκ] at hg hnd ⊢
  have hξ : 0 < -Real.log (α * L * κ) / 2 := half_pos (neg_pos.mpr (Real.log_neg hp hb))
  obtain ⟨hσ, hC⟩ := acousticInteriorNull_scales_at_height hα hL hκ hb
  have hV : ContDiffAt ℝ 2 (acousticInteriorNullProfile α L g) (a, κ, (y : Space)) := by
    have hξ' : ContDiffAt ℝ 2 (fun q : Chart ↦ -Real.log (α * L * q.2.1) / 2)
        (a, κ, (y : Space)) :=
      (((contDiffAt_const.mul contDiffAt_snd.fst).log hp.ne').neg).div_const 2
    have hY : ContDiffAt ℝ 2 (fun q : Chart ↦
        ((q.1, Real.sinh (-Real.log (α * L * q.2.1) / 2) • q.2.2) : ST)) (a, κ, (y : Space)) :=
      contDiffAt_fst.prodMk (hξ'.sinh.smul contDiffAt_snd.snd)
    exact ((ContDiffAt.comp (a, κ, (y : Space)) (g := g) hg hY).sub hξ').div_const α
  -- Read both residuals in one radial frame.
  have hframe (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space)) :
      let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e
      let σ := nullSphereRadius (α * L) / Real.sinh (-Real.log (α * L * κ) / 2)
      acousticInteriorCartesianFirst e g
          (a, Real.sinh (-Real.log (α * L * κ) / 2) • (y : Space)) =
        acousticOverlapBallFirst α κ σ j ∧
      acousticInteriorCartesianSecond e g
          (a, Real.sinh (-Real.log (α * L * κ) / 2) • (y : Space)) =
        acousticOverlapBallSecond α κ σ (Real.cosh (-Real.log (α * L * κ) / 2) /
          Real.sinh (-Real.log (α * L * κ) / 2)) j := by
    have hj : scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e =
        scaledAcousticGraphJet (nullSphereRadius (α * L))
          (acousticInteriorNullProfile α L g) a κ y e := by
      apply scaledAcousticGraphJet_congr_normalized e he hU hV
      have hpos : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)), 0 < q.2.1 :=
        continuousAt_const.eventually_lt (continuousAt_fst.comp continuousAt_snd) hκ
      filter_upwards [heq, hpos] with q hq hqκ
      rw [radialXi_eq_neg_log_div_two hα hL hqκ] at hq
      change _ = (g (q.1, Real.sinh (-Real.log (α * L * q.2.1) / 2) •
        (sphereNormalize q.2.2 : Space)) - -Real.log (α * L * q.2.1) / 2) / α
      rw [hq, add_sub_cancel_left, mul_div_cancel_left₀ _ hα.ne']
    have hfirst := acousticInteriorCartesianFirst_eq_nullProfile g e he hα.ne' hL.ne' hκ.ne'
      hJ.ne' hξ (hg.differentiableAt (by simp))
    have hsecond := acousticInteriorCartesianSecond_eq_nullProfile e he hα.ne' hL.ne' hκ.ne'
      hJ.ne' hξ hg
    dsimp only at hfirst hsecond
    rw [← hj] at hfirst hsecond
    exact ⟨hfirst, hsecond⟩
  have hακ : α * κ ≠ 0 := (mul_pos hα hκ).ne'
  have hex : ∃ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (y : Space) ∧
      (scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e).numerator α L κ ≠ 0 ∧
      (scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e).slope α ≠ 0 := by
    rcases hnd with ⟨hw, hW⟩ | ⟨e, he, hN, hw⟩
    · obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial y
      obtain ⟨hfirst, -⟩ := hframe e he
      refine ⟨e, he, ?_, ?_⟩
      · rw [seedSpacelike_acousticInteriorCartesianFirst_basis_eq b e, hfirst,
          acoustic_overlap_ball_spacelike _ hσ] at hW
        exact right_ne_zero_of_mul hW
      · have h : seedSlope (acousticInteriorCartesianFirst e g
            (a, Real.sinh (-Real.log (α * L * κ) / 2) • (y : Space))) ≠ 0 := hw
        rw [hfirst] at h
        exact h
    · exact ⟨e, he, hN, hw⟩
  obtain ⟨e, he, hN, hw⟩ := hex
  obtain ⟨hfirst, hsecond⟩ := hframe e he
  refine ⟨?_, ?_, ?_⟩
  · change seedSlope (acousticInteriorCartesianFirst e g
      (a, Real.sinh (-Real.log (α * L * κ) / 2) • (y : Space))) ≠ 0
    rw [hfirst]
    exact hw
  · rw [seedSpacelike_acousticInteriorCartesianFirst_basis_eq b e, hfirst,
      acoustic_overlap_ball_spacelike _ hσ]
    exact mul_ne_zero hακ hN
  · rw [acousticInteriorResidual_cartesian_basis_eq α δ b e, hfirst, hsecond,
      acoustic_overlap_residual _ hα.ne' hκ.ne' hd hσ hC hN hw,
      scaledAcousticGraphJet_scaledRhs_eq he hU hd hw]

end Conjugation

section Prescriptions

/-- The correction on the clock orbit through a point of the angle cover. -/
@[expose] def seedInputsOrbit (ε : ℝ) (Ω : Angles) (f : Slow → ℝ) (θ : Angles) (q : ST) : ℝ :=
  f (q.1 • (ε⁻¹ • Ω) + θ, q.2)

/-- Section 6.1, (6.1): the physical prescription of the trial operator at a point, with
coefficients at the trial field `f` and argument `h`. The base graph is the radial background, since
the nonradial approximation is switched off there. The last term is the one with the damping `δ`. -/
@[expose] def seedInputsBallTrial (α ε δ : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (f h : Slow → ℝ) (z : Slow) : ℝ :=
  let g₀ : ST → ℝ := fun q ↦ hyperboloidReferenceHeight g q.2
  let p := acousticInteriorCartesianFirst b g₀ (0, z.2)
  let H := acousticInteriorCartesianSecond b g₀ (0, z.2)
  let v := acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω f z.1) (0, z.2)
  let q := acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω h z.1) (0, z.2)
  let K := acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω h z.1) (0, z.2)
  seedTrialOperator α (α * ε / 2) p v q H K +
    δ * seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1 p v q

/-- Section 6.1: the normalized source of the physical prescription. -/
@[expose] def seedInputsBallSource (α ε δ : ℝ) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) : ℝ :=
  let g₀ : ST → ℝ := fun q ↦ hyperboloidReferenceHeight g q.2
  let p := acousticInteriorCartesianFirst b g₀ (0, z.2)
  let H := acousticInteriorCartesianSecond b g₀ (0, z.2)
  (-seedResidual α p H / (α * ε / 2) +
    δ * seedChirpSource (interiorSeedChirp α) 1 (1 / (α * ε / 2)) p)

/-- Section 6.1, (6.1): the outer prescription of the trial operator at a point, with the
approximation `G^app` as base graph. The coefficients are evaluated at the trial endpoint and their
derivatives are averaged on the trial segment. -/
@[expose] def seedInputsOuterTrial (α L K ε δ : ℝ) (Ω : Angles) (Gb : ℝ → ℝ) (P : Cover → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (f h : Slow → ℝ) (z : Slow) : ℝ :=
  let J := nullSphereRadius (α * L)
  let κ := seedInputsHeight α L z.2
  let y := sphereNormalize z.2
  let jet := fun G : Chart → ℝ ↦ scaledAcousticGraphJet J G 0 κ y e
  let p := acousticOuterFirst (jet (seedShellBase K ε Ω Gb P z.1))
  let H := acousticOuterSecond (jet (seedShellBase K ε Ω Gb P z.1))
  let v := acousticOuterFirst (jet (seedInputsNullField α L ε Ω f z.1))
  let q := acousticOuterFirst (jet (seedInputsNullField α L ε Ω h z.1))
  let N := acousticOuterSecond (jet (seedInputsNullField α L ε Ω h z.1))
  (ε / 2) * (outerSeedTrialOperator α L κ (ε / 2) p v q H N +
    δ * seedChirpCoefficient (outerSeedChirp α L) (ε / 2) 1 1 (κ, p) (0, v) (0, q))

/-- Section 6.1: the source of the outer prescription. -/
@[expose] def seedInputsOuterSource (α L K ε δ : ℝ) (Ω : Angles) (Gb : ℝ → ℝ) (P : Cover → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) : ℝ :=
  let κ := seedInputsHeight α L z.2
  let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
    (seedShellBase K ε Ω Gb P z.1) 0 κ (sphereNormalize z.2) e
  (-acousticOuterResidual α L κ 0 (acousticOuterFirst j) (acousticOuterSecond j) +
    δ * seedChirpSource (outerSeedChirp α L) 1 1 (κ, acousticOuterFirst j))

/-- The interior graph of the whole seed: background, tapered nonradial
approximation and scaled correction. -/
@[expose] def seedInputsGraph (α L K ε : ℝ) (g : ℝ → ℝ) (P : Cover → ℝ) (f : Slow → ℝ)
    (z : Slow) : ℝ :=
  hyperboloidReferenceHeight g z.2 +
    α * ((1 - acousticRamp (K / 4) (K / 2) (seedInputsHeight α L z.2)) *
      P (z.1, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space))) +
    (α * ε / 2) * f z

/-- The null profile of the whole seed on an orbit. -/
@[expose] def seedInputsNullGraph (α L K ε : ℝ) (Ω : Angles) (g : ℝ → ℝ) (P : Cover → ℝ)
    (f : Slow → ℝ) (θ : Angles) (q : Chart) : ℝ :=
  seedShellBase K ε Ω (seedRadialPotential α L g) P θ q +
    (ε / 2) * seedInputsNullField α L ε Ω f θ q

variable {α L K ε : ℝ} {Ω : Angles} {g : ℝ → ℝ} {P : Cover → ℝ} {f : Slow → ℝ}

/-- On the spheres of constant height the interior graph is `ξ + α G`. -/
theorem seedInputsGraph_eq_nullGraph (hα : 0 < α) (hL : 0 < L) (hge : Function.Even g)
    (θ : Angles) {κ : ℝ} (hκ : 0 < κ) (hb : α * L * κ < 1) (a : ℝ) (y : UnitSphere) :
    seedInputsOrbit ε Ω (seedInputsGraph α L K ε g P f) θ
        (a, Real.sinh (radialXi α L κ) • (y : Space)) =
      radialXi α L κ + α * seedInputsNullGraph α L K ε Ω g P f θ (a, κ, (y : Space)) := by
  have hs := Real.sinh_pos_iff.mpr (radialXi_pos hα hL hκ hb)
  simp only [seedInputsOrbit, seedInputsGraph, seedInputsNullGraph, seedShellBase,
    seedInputsNullField, seedInputsHeight_sinh_smul hα hL hκ hb, sphereNormalize_pos_smul y hs,
    seedRadialPotential_match hα hge]
  ring

/-- Above `K/2` the nonradial approximation is absent. -/
theorem seedInputsGraph_eventuallyEq_ball (hK : 0 < K) (θ : Angles) {x : Space} (hx : x ≠ 0)
    (hκ : K / 2 < seedInputsHeight α L x) (a : ℝ) :
    seedInputsOrbit ε Ω (seedInputsGraph α L K ε g P f) θ =ᶠ[𝓝 (a, x)]
      seedBallGraph α ε (hyperboloidReferenceHeight g) (seedInputsOrbit ε Ω f θ) := by
  have hc : ContinuousAt (fun q : ST ↦ seedInputsHeight α L q.2) (a, x) :=
    ContinuousAt.comp (g := seedInputsHeight α L) (contDiffAt_seedInputsHeight hx).continuousAt
      continuousAt_snd
  filter_upwards [hc.eventually (Ioi_mem_nhds hκ)] with q hq
  have hq' : K / 2 < seedInputsHeight α L q.2 := hq
  simp only [seedInputsOrbit, seedInputsGraph, seedBallGraph,
    acousticRamp_eq_one (by linarith only [hK] : K / 4 < K / 2) hq'.le,
    sub_self, zero_mul, mul_zero, add_zero]

/-- The interior graph is regular off the axis. The approximation has to be
regular only below the height `K`, since it is switched off above `K/2`. -/
theorem contDiffAt_seedInputsGraph (hK : 0 < K) (hg : ContDiff ℝ ∞ g)
    (hge : Function.Even g) (hf : ContDiff ℝ 2 f) {z : Slow} (hz : z.2 ≠ 0)
    (hP : seedInputsHeight α L z.2 < K →
      ContDiffAt ℝ 2 P (z.1, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space))) :
    ContDiffAt ℝ 2 (seedInputsGraph α L K ε g P f) z := by
  have hg' : ContDiffAt ℝ 2 (fun w : Slow ↦ hyperboloidReferenceHeight g w.2) z :=
    ContDiffAt.comp (g := hyperboloidReferenceHeight g) z
      (((contDiff_hyperboloidReferenceHeight hg hge).of_le (by simp)).contDiffAt) contDiffAt_snd
  by_cases hκ : K ≤ seedInputsHeight α L z.2
  · have hc : ContinuousAt (fun w : Slow ↦ seedInputsHeight α L w.2) z :=
      ContinuousAt.comp (g := seedInputsHeight α L) (contDiffAt_seedInputsHeight hz).continuousAt
        continuousAt_snd
    have he : seedInputsGraph α L K ε g P f =ᶠ[𝓝 z]
        fun w ↦ hyperboloidReferenceHeight g w.2 + (α * ε / 2) * f w := by
      filter_upwards [hc.eventually (Ioi_mem_nhds
        (show K / 2 < seedInputsHeight α L z.2 by linarith only [hK, hκ]))] with w hw
      have hw' : K / 2 < seedInputsHeight α L w.2 := hw
      simp only [seedInputsGraph, acousticRamp_eq_one (by linarith only [hK] : K / 4 < K / 2) hw'.le,
        sub_self, zero_mul, mul_zero, add_zero]
    exact (hg'.add (contDiffAt_const.mul hf.contDiffAt)).congr_of_eventuallyEq he
  replace hP := hP (not_le.mp hκ)
  have hh : ContDiffAt ℝ 2 (fun w : Slow ↦ seedInputsHeight α L w.2) z :=
    ContDiffAt.comp (g := seedInputsHeight α L) z
      ((contDiffAt_seedInputsHeight hz).of_le (by simp)) contDiffAt_snd
  have hy : ContDiffAt ℝ 2 (fun w : Slow ↦ (sphereNormalize w.2 : Space)) z :=
    ContDiffAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space)) z
      ((contDiffAt_sphereNormalize hz).of_le (by simp)) contDiffAt_snd
  have hr : ContDiffAt ℝ 2
      (fun w : Slow ↦ acousticRamp (K / 4) (K / 2) (seedInputsHeight α L w.2)) z :=
    ContDiffAt.comp (g := acousticRamp (K / 4) (K / 2)) z
      ((contDiff_acousticRamp _ _).of_le (by simp)).contDiffAt hh
  have hP' : ContDiffAt ℝ 2 (fun w : Slow ↦
      P (w.1, seedInputsHeight α L w.2, (sphereNormalize w.2 : Space))) z :=
    ContDiffAt.comp (g := P) (f := fun w : Slow ↦
      ((w.1, seedInputsHeight α L w.2, (sphereNormalize w.2 : Space)) : Cover)) z hP
      (contDiffAt_fst.prodMk (hh.prodMk hy))
  exact (hg'.add (contDiffAt_const.mul ((contDiffAt_const.sub hr).mul hP'))).add
    (contDiffAt_const.mul hf.contDiffAt)

/-- The tapered approximation is regular in the null chart if `P` is regular
below the height `K`. -/
theorem contDiffAt_seedShellBase (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hg : ContDiff ℝ ∞ g)
    (θ : Angles) {κ : ℝ} (hκ : 0 < κ) {y : Space} (hP : κ < K → ContDiffAt ℝ 2 P (θ, κ, y)) :
    ContDiffAt ℝ 2 (seedShellBase K ε Ω (seedRadialPotential α L g) P θ) (0, κ, y) := by
  have hb : ContDiffAt ℝ 2 (fun q : Chart ↦ seedRadialPotential α L g q.2.1) (0, κ, y) :=
    ContDiffAt.comp (g := seedRadialPotential α L g) (0, κ, y)
      ((contDiffAt_seedRadialPotential hα hL hκ hg).of_le (by simp)) contDiffAt_snd.fst
  by_cases hκK : K ≤ κ
  · have hc : ContinuousAt (fun q : Chart ↦ q.2.1) (0, κ, y) := by fun_prop
    refine hb.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (Ioi_mem_nhds
      (show K / 2 < κ by linarith only [hK, hκK]))] with q hq
    have hq' : K / 2 < q.2.1 := hq
    simp only [seedShellBase, acousticRamp_eq_one (by linarith only [hK] : K / 4 < K / 2) hq'.le,
      sub_self, zero_mul, add_zero]
  replace hP := hP (not_le.mp hκK)
  have hr : ContDiffAt ℝ 2 (fun q : Chart ↦ acousticRamp (K / 4) (K / 2) q.2.1) (0, κ, y) :=
    ContDiffAt.comp (g := acousticRamp (K / 4) (K / 2)) (0, κ, y)
      ((contDiff_acousticRamp _ _).of_le (by simp)).contDiffAt contDiffAt_snd.fst
  have hφ : ContDiffAt ℝ 2 (fun q : Chart ↦ ((q.1 • (ε⁻¹ • Ω) + θ, q.2) : Cover)) (0, κ, y) :=
    ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd
  have hP' : ContDiffAt ℝ 2 P ((0 : ℝ) • (ε⁻¹ • Ω) + θ, κ, y) := by
    rwa [zero_smul, zero_add]
  exact hb.add ((contDiffAt_const.sub hr).mul
    (ContDiffAt.comp (g := P) (0, κ, y) hP' hφ))

/-- The orbit of a regular correction is regular. -/
theorem contDiff_seedInputsOrbit {n : ℕ∞ω} (hf : ContDiff ℝ n f) (θ : Angles) :
    ContDiff ℝ n (seedInputsOrbit ε Ω f θ) :=
  hf.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)

end Prescriptions

section Diagonal

variable {α L K ε δ : ℝ} {Ω : Angles} {g : ℝ → ℝ} {P : Cover → ℝ} {f : Slow → ℝ}

/-- Section 6.1, the outer prescription on the diagonal: it differs from its source by the scaled
residual of the whole seed. -/
theorem seedInputsOuterTrial_sub_source (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hε : 0 < ε)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ 2 f) (e : OrthonormalBasis (Fin 3) ℝ Space) {z : Slow}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hP : seedInputsHeight α L z.2 < K →
      ContDiffAt ℝ 2 P (z.1, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)))
    (hseg : let κ := seedInputsHeight α L z.2
      let jet := fun G : Chart → ℝ ↦
        scaledAcousticGraphJet (nullSphereRadius (α * L)) G 0 κ (sphereNormalize z.2) e
      ((κ, acousticOuterFirst (jet (seedShellBase K ε Ω (seedRadialPotential α L g) P z.1))),
        ((0 : ℝ), acousticOuterFirst (jet (seedInputsNullField α L ε Ω f z.1)))) ∈
          seedChirpSegmentDomain (outerSeedChirpDomain α L) (ε / 2)) :
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedInputsNullGraph α L K ε Ω g P f z.1) 0 (seedInputsHeight α L z.2)
        (sphereNormalize z.2) e
    (acousticOuterNumerator α L (seedInputsHeight α L z.2) (acousticOuterFirst j) ≠ 0 ∧
      acousticOuterSlope α (acousticOuterFirst j) ≠ 0) ∧
    seedInputsOuterTrial α L K ε δ Ω (seedRadialPotential α L g) P e f f z -
        seedInputsOuterSource α L K ε δ Ω (seedRadialPotential α L g) P e z =
      scaledAcousticGraphRhs α L δ (seedInputsNullGraph α L K ε Ω g P f z.1) 0
        (seedInputsHeight α L z.2) (sphereNormalize z.2) := by
  intro j
  have hκ := seedInputsHeight_pos hα hL z.2
  have hbase := contDiffAt_seedShellBase (K := K) (ε := ε) (Ω := Ω) hα hL hK hg z.1 hκ hP
  have hcorr := contDiffAt_seedInputsNullField (ε := ε) hα hL Ω (n := 2) (by simp) hf z.1
    (q := (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space))) hκ
  obtain ⟨hfirst, hsecond⟩ := acousticOuter_scaledAcousticGraphJet_add_mul
    (J := nullSphereRadius (α * L)) e hbase hcorr (ε / 2)
  have hend := hseg 1 ⟨zero_le_one, le_rfl⟩
  have hj₁ : acousticOuterFirst j = _ := hfirst
  have hj₂ : acousticOuterSecond j = _ := hsecond
  simp only [one_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at hend
  rw [← hj₁] at hend
  refine ⟨hend.2, ?_⟩
  have hdiff := acousticOuter_seed_chirp_normalized_difference (μ := 1) (δ := δ)
    (acousticOuterSecond (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedShellBase K ε Ω (seedRadialPotential α L g) P z.1) 0 (seedInputsHeight α L z.2)
        (sphereNormalize z.2) e))
    (acousticOuterSecond (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedInputsNullField α L ε Ω f z.1) 0 (seedInputsHeight α L z.2)
        (sphereNormalize z.2) e)) (half_pos hε).ne' hseg
  rw [← hj₁, ← hj₂] at hdiff
  have hrhs : acousticOuterResidual α L (seedInputsHeight α L z.2) δ (acousticOuterFirst j)
      (acousticOuterSecond j) = scaledAcousticGraphRhs α L δ
        (seedInputsNullGraph α L K ε Ω g P f z.1) 0 (seedInputsHeight α L z.2)
          (sphereNormalize z.2) := by
    change (acousticOuterJet (acousticOuterFirst j) (acousticOuterSecond j)).scaledRhs
      α L _ δ = _
    rw [acousticOuterJet_split]
    exact scaledAcousticGraphJet_scaledRhs_eq he (hbase.add (contDiffAt_const.mul hcorr))
      hend.1 hend.2.2
  rw [← hrhs]
  rw [acousticOuterResidual_eq_add_chirp α L _ δ (acousticOuterFirst (scaledAcousticGraphJet
    (nullSphereRadius (α * L)) (seedShellBase K ε Ω (seedRadialPotential α L g) P z.1) 0
      (seedInputsHeight α L z.2) (sphereNormalize z.2) e))] at hdiff
  simp only [seedInputsOuterTrial, seedInputsOuterSource, seedChirpSource, seedChirpCoefficient,
    one_smul, smul_apply, smul_eq_mul, one_mul, neg_mul] at hdiff ⊢
  linear_combination -hdiff

/-- Section 6.1, the physical prescription on the diagonal: above `K/2` it differs from its source
by the interior residual divided by the scale. -/
theorem seedInputsBallTrial_sub_source {B : ℝ} (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B)
    (hsmall : ε * B ≤ 1 / 3) (hbudget : α * ε * B ≤ 1) (hg : ContDiff ℝ ∞ g)
    (hge : Function.Even g) (hf : ContDiff ℝ 2 f) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {z : Slow} (hgap : α ≤ 1 -
      ‖hyperboloidDualVector z.2 (gradient (hyperboloidReferenceHeight g) z.2)‖ ^ 2)
    (hgrad : ‖hyperboloidDualVector z.2
      (gradient (fun w ↦ seedInputsOrbit ε Ω f z.1 (0, w)) z.2)‖ ≤ B)
    (htime : |fderiv ℝ (seedInputsOrbit ε Ω f z.1) (0, z.2) (1, 0)| ≤ B) :
    let G := seedBallGraph α ε (hyperboloidReferenceHeight g) (seedInputsOrbit ε Ω f z.1)
    (seedSlope (acousticInteriorCartesianFirst b G (0, z.2)) ≠ 0 ∧
      seedSpacelike (acousticInteriorCartesianFirst b G (0, z.2)) ≠ 0) ∧
    seedInputsBallTrial α ε δ Ω g b f f z - seedInputsBallSource α ε δ g b z =
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b G (0, z.2))
        (acousticInteriorCartesianSecond b G (0, z.2)) / (α * ε / 2) := by
  intro G
  let w : ST := (0, z.2)
  let g₀ : ST → ℝ := fun q ↦ hyperboloidReferenceHeight g q.2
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
  have hw : 1 ≤ seedSlope p := by
    have hD := (hgb.differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
    simp only [p, seedSlope, acousticInteriorCartesianFirst,
      show fderiv ℝ g₀ w = _ from hD.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', map_zero, add_zero, le_refl]
  have hW : 1 * α ≤ seedSpacelike p := by
    rw [one_mul]
    exact (seedSpacelike_acousticInteriorCartesianFirst_eq_dual b
      (hg₀.differentiableAt (by simp))).symm ▸ hgap
  have hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2 := by
    have hh := seedSpacelike_acousticInteriorCartesianFirst_eq_dual b
      (hcorr.differentiableAt (by simp))
    change 1 - (∑ i, v.2 i ^ 2) =
      1 - ‖hyperboloidDualVector z.2 (gradient (fun w ↦ corr (0, w)) z.2)‖ ^ 2 at hh
    rw [sub_right_inj] at hh
    rw [hh]
    exact (sq_le_sq₀ (norm_nonneg _) hB).2 hgrad
  obtain ⟨hbw, hbW⟩ := seed_segment_budgets_of_radial hα.le hε.le hB (le_refl (1 * α)) hsmall
    (le_min hbudget (hbudget.trans (by norm_num)))
  obtain ⟨hs, hS⟩ := seed_segment_denominator_lower_bounds hw hW (by positivity) hB htime hv
    hbw hbW (t := 1) ⟨zero_le_one, le_rfl⟩
  have hdiff := acousticInterior_seed_chirp_normalized_difference (α := α) (δ := δ) (p := p)
    (v := v) (acousticInteriorCartesianSecond b g₀ w) (acousticInteriorCartesianSecond b corr w)
    ht hw hW one_pos (by positivity) hB htime hv hbw hbW
  rw [← hfirst, ← hsecond, acousticInteriorResidual_eq_add_chirp α δ p] at hdiff
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change seedSlope (acousticInteriorCartesianFirst b G w) ≠ 0
    rw [hfirst]
    exact ((half_pos zero_lt_one).trans_le hs).ne'
  · change seedSpacelike (acousticInteriorCartesianFirst b G w) ≠ 0
    rw [hfirst]
    exact ((half_pos (mul_pos zero_lt_one hα)).trans_le hS).ne'
  · change (seedTrialOperator α t p v v (acousticInteriorCartesianSecond b g₀ w)
        (acousticInteriorCartesianSecond b corr w) +
        δ * seedChirpCoefficient (interiorSeedChirp α) t 1 1 p v v) -
      (-seedResidual α p (acousticInteriorCartesianSecond b g₀ w) / t +
        δ * seedChirpSource (interiorSeedChirp α) 1 (1 / t) p) =
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b G w)
        (acousticInteriorCartesianSecond b G w) / t
    simp only [seedChirpSource, seedChirpCoefficient, one_smul, smul_apply, smul_eq_mul, one_mul,
      neg_mul] at hdiff ⊢
    field_simp at hdiff ⊢
    linear_combination -hdiff

end Diagonal

end NLW
