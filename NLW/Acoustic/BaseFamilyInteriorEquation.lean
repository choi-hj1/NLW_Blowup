module

public import NLW.Acoustic.GraphTrialSeedFixedPoint
public import NLW.Acoustic.GraphTrialSeedBackground
import NLW.Radial.JoinedKernelSupports
import NLW.Radial.RatioExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interior equation in the outer null chart

Section 3.1, (3.3) and Lemma 3.2: on the radial overlap the interior graph `g` over the hyperboloid
and the outer graph `G` describe the same phase through `g = ξ + α G`, where `ξ` is the hyperbolic
distance (`ρ` in the paper) at the null height `κ`. The interior residual of `g` equals `2 α κ`
times the scaled residual of `G`. Therefore the Cartesian equation for the seed at a point of null
height `κ` gives the scaled graph equation at that height, for every outer profile with the same
restriction to the unit sphere.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

/-- The hyperbolic distance at null height `κ` as a logarithm. -/
theorem radialXi_eq_neg_log_div_two {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) :
    radialXi α L κ = -Real.log (α * L * κ) / 2 := by
  have h := mul_radial_kappa_eq_exp (ξ := radialXi α L κ) hα.ne' hL.ne'
  rw [radialKappa_radialXi hα hL hκ] at h
  rw [h, Real.log_exp]
  ring

/-- The angular and connection scales of the hyperbolic frame at null height
`κ`, with the distance `ξ` written through the height. -/
theorem acousticInteriorNull_scales_at_height {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hκ : 0 < κ) (hb : α * L * κ < 1) :
    (nullSphereRadius (α * L) / Real.sinh (-Real.log (α * L * κ) / 2)) ^ 2 =
        κ * ScaledAcousticJet.angularCoeff α L κ ∧
      Real.cosh (-Real.log (α * L * κ) / 2) / Real.sinh (-Real.log (α * L * κ) / 2) =
        1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ := by
  have hp : 0 < α * L * κ := mul_pos (mul_pos hα hL) hκ
  have hd : 0 < 1 + α * L * κ := by positivity
  let r := (1 - α * L * κ) / (1 + α * L * κ)
  have hr₀ : 0 < r := div_pos (sub_pos.mpr hb) hd
  have hr₁ : r < 1 := (div_lt_one hd).2 (by linarith only [hp])
  let ang : Space := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hang : ‖ang‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0
  have hn : ‖r • ang‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, hang, mul_one]
  have hy : r • ang ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr₀.ne')
  have h := acousticInteriorNull_scales_at_similarity hα hL hy (hn.trans_lt hr₁)
  have hk : (nullPlaneCoords (α * L) 1 ‖r • ang‖).2 = κ := by
    rw [hn]
    change (1 - r) / (α * L * (1 + r)) = κ
    have h₁ : 1 - r = 2 * (α * L * κ) / (1 + α * L * κ) := by
      dsimp only [r]
      field_simp
      ring
    have h₂ : 1 + r = 2 / (1 + α * L * κ) := by
      dsimp only [r]
      field_simp
      ring
    rw [h₁, h₂]
    field_simp
  simpa only [hk] using h

/-- Lemma 3.2: transfer of the equation from the interior chart to the null chart at one point. If
`g = ξ + α U` on the unit sphere of directions near `(a, κ, y)`, the Cartesian residual of `g`
vanishes, and its slope and spacelike factor are nonzero, then `U` solves the scaled graph equation.
-/
theorem scaledAcousticGraphRhs_eq_zero_of_cartesian_residual
    {α L δ a κ : ℝ} {y : UnitSphere} {U : Chart → ℝ} {g : ST → ℝ}
    (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hκ : 0 < κ) (hb : α * L * κ < 1)
    (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space)))
    (hg : ContDiffAt ℝ 2 g (a, Real.sinh (radialXi α L κ) • (y : Space)))
    (heq : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)),
      g (q.1, Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) =
        radialXi α L q.2.1 + α * U (q.1, q.2.1, (sphereNormalize q.2.2 : Space)))
    (hslope : seedSlope (acousticInteriorCartesianFirst b g
      (a, Real.sinh (radialXi α L κ) • (y : Space))) ≠ 0)
    (hspace : seedSpacelike (acousticInteriorCartesianFirst b g
      (a, Real.sinh (radialXi α L κ) • (y : Space))) ≠ 0)
    (hres : acousticInteriorResidual α δ
      (acousticInteriorCartesianFirst b g (a, Real.sinh (radialXi α L κ) • (y : Space)))
      (acousticInteriorCartesianSecond b g
        (a, Real.sinh (radialXi α L κ) • (y : Space))) = 0) :
    scaledAcousticGraphRhs α L δ U a κ y = 0 := by
  have hp : 0 < α * L * κ := mul_pos (mul_pos hα hL) hκ
  have hJ := nullSphereRadius_pos (mul_pos hα hL) hαL
  have hd : ScaledAcousticJet.chartDenom α L κ ≠ 0 := (sub_pos.mpr hb).ne'
  rw [radialXi_eq_neg_log_div_two hα hL hκ] at hg hslope hspace hres
  have hξ : 0 < -Real.log (α * L * κ) / 2 := half_pos (neg_pos.mpr (Real.log_neg hp hb))
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial y
  obtain ⟨hσ, hC⟩ := acousticInteriorNull_scales_at_height hα hL hκ hb
  have hV : ContDiffAt ℝ 2 (acousticInteriorNullProfile α L g) (a, κ, (y : Space)) := by
    have hξ' : ContDiffAt ℝ 2 (fun q : Chart ↦ -Real.log (α * L * q.2.1) / 2)
        (a, κ, (y : Space)) :=
      (((contDiffAt_const.mul contDiffAt_snd.fst).log hp.ne').neg).div_const 2
    have hY : ContDiffAt ℝ 2 (fun q : Chart ↦
        ((q.1, Real.sinh (-Real.log (α * L * q.2.1) / 2) • q.2.2) : ST)) (a, κ, (y : Space)) :=
      contDiffAt_fst.prodMk (hξ'.sinh.smul contDiffAt_snd.snd)
    exact ((ContDiffAt.comp (a, κ, (y : Space)) (g := g) hg hY).sub hξ').div_const α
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
  let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e
  have hw : j.slope α ≠ 0 := by
    have h : seedSlope (acousticInteriorCartesianFirst e g
        (a, Real.sinh (-Real.log (α * L * κ) / 2) • (y : Space))) ≠ 0 := hslope
    rw [hfirst] at h
    exact h
  have hN : j.numerator α L κ ≠ 0 := by
    rw [seedSpacelike_acousticInteriorCartesianFirst_basis_eq b e, hfirst,
      acoustic_overlap_ball_spacelike _ hσ] at hspace
    exact right_ne_zero_of_mul hspace
  rw [acousticInteriorResidual_cartesian_basis_eq α δ b e, hfirst, hsecond,
    acoustic_overlap_residual _ hα.ne' hκ.ne' hd hσ hC hN hw] at hres
  have hzero : j.scaledRhs α L κ δ = 0 :=
    (mul_eq_zero.mp hres).resolve_left (by positivity)
  rw [← hzero]
  exact (scaledAcousticGraphJet_scaledRhs_eq he hU hd hw).symm

/-- Lemma 3.1 and Lemma 3.2, for the seed of Section 6.1 on the overlap: the graph `Gb(κ) + (ε/2)
f(θ, x)` over the null chart solves the scaled equation at a height `κ` where the Cartesian residual
of the seed vanishes. The radial gap and the first-derivative budget of the correction give the
nonzero slope and spacelike factor. The time variable moves along the clock orbit through `θ`. -/
theorem scaledAcousticGraphRhs_seed_eq_zero_of_cartesian_residual
    {α L ε δ B κ : ℝ} {Ω θ : Angles} {g : ℝ → ℝ} {f : Angles × Space → ℝ}
    {U : Angles × ℝ × Space → ℝ} {y : UnitSphere} (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hε : 0 < ε) (hκ : 0 < κ)
    (hb : α * L * κ < 1) (hB : 0 ≤ B) (hsmall : ε * B ≤ 1 / 3) (hbudget : α * ε * B ≤ 1)
    (hg : ContDiff ℝ ∞ g) (heven : Function.Even g)
    (hf : ContDiffAt ℝ 2 f (θ, Real.sinh (radialXi α L κ) • (y : Space)))
    (hU : ∀ᶠ k in 𝓝 κ, ∀ (φ : Angles) (z : UnitSphere), U (φ, k, (z : Space)) =
      seedRadialPotential α L g k +
        (ε / 2) * f (φ, Real.sinh (radialXi α L k) • (z : Space)))
    (hUs : ContDiffAt ℝ 2 U (θ, κ, (y : Space))) :
    let x := Real.sinh (radialXi α L κ) • (y : Space)
    let corr := fun q : ST ↦ f (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    let graph := seedBallGraph α ε (hyperboloidReferenceHeight g) corr
    let G := fun q : Chart ↦ U (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2 →
    ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B →
    |fderiv ℝ corr (0, x) (1, 0)| ≤ B →
    acousticInteriorResidual α δ (acousticInteriorCartesianFirst b graph (0, x))
      (acousticInteriorCartesianSecond b graph (0, x)) = 0 →
    ContDiffAt ℝ 2 G (0, κ, (y : Space)) ∧ scaledAcousticGraphRhs α L δ G 0 κ y = 0 := by
  intro x corr graph G hgap hgrad htime hres
  let z : ST := (0, x)
  let g₀ : ST → ℝ := fun q ↦ hyperboloidReferenceHeight g q.2
  let t := α * ε / 2
  have hclock : ContDiff ℝ 2 (fun s : ℝ ↦ s • (ε⁻¹ • Ω) + θ) :=
    (contDiff_id.smul contDiff_const).add contDiff_const
  have hclock₀ : (0 : ℝ) • (ε⁻¹ • Ω) + θ = θ := by rw [zero_smul, zero_add]
  have hG : ContDiffAt ℝ 2 G (0, κ, (y : Space)) := by
    have h : ContDiffAt ℝ 2 U ((0 : ℝ) • (ε⁻¹ • Ω) + θ, κ, (y : Space)) := by rwa [hclock₀]
    exact ContDiffAt.comp (0, κ, (y : Space)) (g := U)
      (f := fun q : Chart ↦ (q.1 • (ε⁻¹ • Ω) + θ, q.2)) h
      ((hclock.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hcorr : ContDiffAt ℝ 2 corr z := by
    have h : ContDiffAt ℝ 2 f ((0 : ℝ) • (ε⁻¹ • Ω) + θ, x) := by rwa [hclock₀]
    exact ContDiffAt.comp z (g := f) (f := fun q : ST ↦ (q.1 • (ε⁻¹ • Ω) + θ, q.2)) h
      ((hclock.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hgb : ContDiffAt ℝ 2 (hyperboloidReferenceHeight g) x :=
    ((contDiff_hyperboloidReferenceHeight hg heven).of_le (by simp)).contDiffAt
  have hg₀ : ContDiffAt ℝ 2 g₀ z := hgb.fun_comp z contDiffAt_snd
  have hgraph : ContDiffAt ℝ 2 graph z := hg₀.add (contDiffAt_const.mul hcorr)
  refine ⟨hG, ?_⟩
  let p := acousticInteriorCartesianFirst b g₀ z
  let v := acousticInteriorCartesianFirst b corr z
  have hfirst : acousticInteriorCartesianFirst b graph z = seedJetSegment p v t 1 := by
    have h := acousticInteriorCartesianFirst_seed_segment b
      (hg₀.differentiableAt (by simp)) (hcorr.differentiableAt (by simp)) t 1
    rw [one_mul] at h
    exact h
  have hw : 1 ≤ seedSlope p := by
    have hD := (hgb.differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    simp only [p, seedSlope, acousticInteriorCartesianFirst,
      show fderiv ℝ g₀ z = _ from hD.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', map_zero, add_zero, le_refl]
  have hW : 1 * α ≤ seedSpacelike p := by
    rw [one_mul]
    exact (seedSpacelike_acousticInteriorCartesianFirst_eq_dual b
      (hg₀.differentiableAt (by simp))).symm ▸ hgap
  have hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2 := by
    have hh := seedSpacelike_acousticInteriorCartesianFirst_eq_dual b
      (hcorr.differentiableAt (by simp))
    change 1 - (∑ i, v.2 i ^ 2) =
      1 - ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ^ 2 at hh
    rw [sub_right_inj] at hh
    rw [hh]
    exact (sq_le_sq₀ (norm_nonneg _) hB).2 hgrad
  obtain ⟨hbw, hbW⟩ := seed_segment_budgets_of_radial hα.le hε.le hB (le_refl (1 * α)) hsmall
    (le_min hbudget (hbudget.trans (by norm_num)))
  obtain ⟨hs, hS⟩ := seed_segment_denominator_lower_bounds hw hW (by positivity) hB htime hv
    hbw hbW (t := 1) ⟨zero_le_one, le_rfl⟩
  apply scaledAcousticGraphRhs_eq_zero_of_cartesian_residual b hα hL hαL hκ hb hG hgraph
  · have hnear : ∀ᶠ q : Chart in 𝓝 ((0 : ℝ), κ, (y : Space)),
        ∀ (φ : Angles) (w : UnitSphere), U (φ, q.2.1, (w : Space)) =
          seedRadialPotential α L g q.2.1 +
            (ε / 2) * f (φ, Real.sinh (radialXi α L q.2.1) • (w : Space)) :=
      (continuousAt_fst.comp continuousAt_snd : ContinuousAt (fun q : Chart ↦ q.2.1)
        ((0 : ℝ), κ, (y : Space))).eventually hU
    filter_upwards [hnear] with q hq
    change hyperboloidReferenceHeight g
        (Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) +
      (α * ε / 2) * f (q.1 • (ε⁻¹ • Ω) + θ,
        Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) =
      radialXi α L q.2.1 + α * U (q.1 • (ε⁻¹ • Ω) + θ, q.2.1, (sphereNormalize q.2.2 : Space))
    rw [seedRadialPotential_match hα heven, hq]
    ring
  · change seedSlope (acousticInteriorCartesianFirst b graph z) ≠ 0
    rw [hfirst]
    exact ((half_pos zero_lt_one).trans_le hs).ne'
  · change seedSpacelike (acousticInteriorCartesianFirst b graph z) ≠ 0
    rw [hfirst]
    exact ((half_pos (mul_pos zero_lt_one hα)).trans_le hS).ne'
  · exact hres

end NLW
