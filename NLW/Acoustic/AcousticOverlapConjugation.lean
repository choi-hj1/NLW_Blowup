module

public import NLW.Acoustic.AcousticEndpointPatch
public import NLW.Acoustic.GraphFullConeMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Conjugation on the acoustic radial overlap

The ball and outer expressions use different normalizations of the same
inverse graph. The radial source factor follows by differentiating before
conjugating the trial field.
-/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

/-- The physical displacement agrees in the two charts when the interior
profile differs from the scaled outer profile by the hyperbolic radius. -/
theorem interiorSimilarityGraph_eq_outerSimilarityGraph {α L a : ℝ} {y : Space}
    {g : ℝ × Space → ℝ} {G : ℝ × ℝ × Space → ℝ}
    (hy : ‖y‖ < 1)
    (hg : g (a, similarityToHyperboloid y) =
      α * G (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)) +
        (Real.log (1 + ‖y‖) - Real.log (1 - ‖y‖)) / 2) :
    interiorSimilarityGraph g (a, y) = outerSimilarityGraph α L G (a, y) := by
  have h₁ : 0 < 1 + ‖y‖ := by positivity
  have h₂ : 0 < 1 - ‖y‖ := sub_pos.mpr hy
  rw [interiorSimilarityGraph, outerSimilarityGraph, hg,
    show 1 - ‖y‖ ^ 2 = (1 + ‖y‖) * (1 - ‖y‖) by ring, Real.log_mul h₁.ne' h₂.ne']
  ring

/-- Equality of the physical graph germs gives both the spacelike factor
`W = α κ ℋ` and equality of the phase slopes on the overlap. -/
theorem acoustic_overlap_spacelike_slope {α L a : ℝ} {y : Space}
    {g : ℝ × Space → ℝ} {G : ℝ × ℝ × Space → ℝ}
    (hy₀ : y ≠ 0) (hy₁ : ‖y‖ < 1) (hα : 0 < α) (hL : 0 < L)
    (hlam : α * L < 1) (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y))
    (hm : interiorSimilarityGraph g =ᶠ[𝓝 (a, y)] outerSimilarityGraph α L G)
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let x := similarityToHyperboloid y
    1 - ‖hyperboloidDualVector x (gradient (fun u => g (a, u)) x)‖ ^ 2 =
        α * κ * phaseGraphMetricNumerator α L G a κ (sphereNormalize y) ∧
      phaseGraphSlope 1 g (a, x) =
        phaseGraphSlope α G (a, κ, (sphereNormalize y : Space)) := by
  dsimp only
  have hrad : physicalGraphRadicand (interiorSimilarityGraph g) (a, y) =
      physicalGraphRadicand (outerSimilarityGraph α L G) (a, y) := by
    have hs : (fun u => interiorSimilarityGraph g (a, u)) =ᶠ[𝓝 y]
        (fun u => outerSimilarityGraph α L G (a, u)) := hm.comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := y) :
        ContinuousAt (fun u : Space => (a, u)) y)
    dsimp [physicalGraphRadicand]
    rw [hs.gradient_eq]
  rw [(interiorSimilarityGraph_numerator_radicand hy₁ hg).2,
    physicalGraphRadicand_outerSimilarityGraph hy₀ hα hL hlam hG] at hrad
  have hs : 0 < 1 - ‖y‖ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hy₁) (show 0 < 1 + ‖y‖ by positivity)]
  have hden : (1 + ‖y‖) ≠ 0 := by positivity
  have hsl := phaseGraphSlope_one_outerSimilarityGraph hy₀ (mul_ne_zero hα.ne' hL.ne') hG
  have hmatch : phaseGraphSlope 1 (interiorSimilarityGraph g) (a, y) =
      phaseGraphSlope 1 (outerSimilarityGraph α L G) (a, y) := by
    unfold phaseGraphSlope
    rw [hm.fderiv_eq]
  have hψ : DifferentiableAt ℝ (outerSimilarityGraph α L G) (a, y) := by
    let z : ℝ × Space := (a, y)
    have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
    have hnorm := (hasFDerivAt_norm_eq_innerSL_sphereNormalize hy₀).comp z hsnd
    have hpos : 0 < 1 + ‖y‖ := by positivity
    have hk := (hasDerivAt_nullPlaneCoords_snd_unit (mul_ne_zero hα.ne' hL.ne')
      hpos.ne').comp_hasFDerivAt z hnorm
    have hang := (hasFDerivAt_sphereNormalize hy₀).comp z hsnd
    have harg := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (hk.prodMk hang)
    have hlog := (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt z (hnorm.const_add 1)
    exact (((hG.hasFDerivAt.comp z harg).const_mul α).add hlog).differentiableAt
  refine ⟨?_, (phaseGraphSlope_one_interiorSimilarityGraph hg
    (hm.differentiableAt_iff.mpr hψ)).symm.trans (hmatch.trans hsl)⟩
  rw [eq_div_iff (mul_ne_zero hL.ne' (pow_ne_zero 2 hden))] at hrad
  rw [div_mul_eq_mul_div, div_eq_iff hs.ne'] at hrad
  change _ = α * ((1 - ‖y‖) / (α * L * (1 + ‖y‖))) * _
  field_simp [hα.ne', hL.ne', hden] at hrad ⊢
  apply (mul_right_cancel₀ hden)
  linear_combination hrad

/-- First hyperbolic jet of `g = ξ + α G` in the radial-adapted orthonormal
frame. The angular frame is rescaled by `σ = J / sinh ξ`. -/
@[expose] noncomputable def acousticOverlapBallFirst (α κ σ : ℝ)
    (j : ScaledAcousticJet) : SeedFirstJet 3 :=
  (α * j.Ga, ![1 - α * κ * j.R, α * σ * j.G₁, α * σ * j.G₂])

/-- Covariant second hyperbolic jet of `g = ξ + α G`. The radial derivative
of the outer coordinate is `-2κ`. The connection terms in the spatial
Hessian use `C = coth ξ`. -/
@[expose] noncomputable def acousticOverlapBallSecond (α κ σ C : ℝ)
    (j : ScaledAcousticJet) : SeedHessianJet 3 :=
  let u := 1 - α * κ * j.R
  let r₁ := -(α * σ) * (2 * κ * j.Gκ₁ + C * j.G₁)
  let r₂ := -(α * σ) * (2 * κ * j.Gκ₂ + C * j.G₂)
  let b := α * σ ^ 2
  (![![2 * α * κ * (j.R + κ * j.Rκ), r₁, r₂],
     ![r₁, b * j.G₁₁ + C * u, b * j.G₁₂],
     ![r₂, b * j.G₁₂, b * j.G₂₂ + C * u]],
   ![-(α * κ) * j.Ra, α * σ * j.Ga₁, α * σ * j.Ga₂], α * j.Gaa)

open ScaledAcousticJet

private theorem overlap_vec_apply_two {E : Type*} (a b c : E) :
    (![a, b, c] : Fin 3 → E) 2 = c := rfl

/-- In the radial frame the interior spacelike factor is the scaled numerator
times `ακ`. The squared angular scale is `κ b_J`. -/
theorem acoustic_overlap_ball_spacelike {α L κ σ : ℝ} (j : ScaledAcousticJet)
    (hσ : σ ^ 2 = κ * angularCoeff α L κ) :
    seedSpacelike (acousticOverlapBallFirst α κ σ j) = α * κ * j.numerator α L κ := by
  simp only [seedSpacelike, acousticOverlapBallFirst, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, overlap_vec_apply_two]
  simp only [numerator, gradSq, mul_pow, hσ]
  ring

/-- The two undifferentiated residuals agree up to the factor `2ακ` after
the radial change of first and covariant second jets. -/
theorem acoustic_overlap_residual {α L κ σ C δ : ℝ} (j : ScaledAcousticJet)
    (hα : α ≠ 0) (hκ : κ ≠ 0) (hd : chartDenom α L κ ≠ 0)
    (hσ : σ ^ 2 = κ * angularCoeff α L κ)
    (hC : C = 1 + 2 * α * L * κ / chartDenom α L κ)
    (hN : j.numerator α L κ ≠ 0) (hw : j.slope α ≠ 0) :
    acousticInteriorResidual α δ (acousticOverlapBallFirst α κ σ j)
      (acousticOverlapBallSecond α κ σ C j) = 2 * α * κ * j.scaledRhs α L κ δ := by
  let p := acousticOverlapBallFirst α κ σ j
  let H := acousticOverlapBallSecond α κ σ C j
  let b := angularCoeff α L κ
  let N := j.numerator α L κ
  let w := j.slope α
  let u := 1 - α * κ * j.R
  have hslope : seedSlope p = w := rfl
  have hW : seedSpacelike p = α * κ * N := acoustic_overlap_ball_spacelike j hσ
  have htrace : (∑ i, H.1 i i) =
      2 * α * κ * (j.R + κ * j.Rκ) + α * σ ^ 2 * j.lapG + 2 * C * u := by
    simp only [H, acousticOverlapBallSecond, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, overlap_vec_apply_two, lapG, u]
    ring
  have ht : seedSpacelikeVariation p (H.2.2, H.2.1) = α * κ * j.numeratorA α L κ := by
    simp only [p, H, acousticOverlapBallFirst, acousticOverlapBallSecond,
      seedSpacelikeVariation, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, overlap_vec_apply_two, numeratorA, gradGa]
    linear_combination (-2 * α ^ 2 * (j.G₁ * j.Ga₁ + j.G₂ * j.Ga₂)) * hσ
  have hr : seedSpacelikeVariation p (H.2.1 0, H.1 0) =
      -2 * α * κ * (N + κ * j.numeratorκ α L κ) := by
    calc
      _ = -4 * α * κ * u * (j.R + κ * j.Rκ) +
          2 * α ^ 2 * σ ^ 2 * (2 * κ * j.gradGκ + C * j.gradSq) := by
        simp only [p, H, acousticOverlapBallFirst, acousticOverlapBallSecond,
          seedSpacelikeVariation, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, overlap_vec_apply_two, u, gradGκ, gradSq]
        ring
      _ = _ := by
        rw [hσ, hC]
        dsimp only [N, u, numerator, numeratorκ, angularCoeffκ]
        ring
  have ha : p.2 1 * seedSpacelikeVariation p (H.2.1 1, H.1 1) +
      p.2 2 * seedSpacelikeVariation p (H.2.1 2, H.1 2) =
        α ^ 2 * κ * σ ^ 2 * j.gradGNumerator α L κ := by
    calc
      _ = 4 * α ^ 2 * σ ^ 2 * u * κ * j.gradGκ -
          2 * α ^ 3 * (σ ^ 2) ^ 2 * j.hessGG := by
        simp only [p, H, acousticOverlapBallFirst, acousticOverlapBallSecond,
          seedSpacelikeVariation, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, overlap_vec_apply_two, u, gradGκ, hessGG]
        ring
      _ = _ := by
        rw [hσ]
        dsimp only [gradGNumerator, u]
        ring
  have hspace : (∑ i, p.2 i * (seedSpacelikeVariation p (H.2.1 i, H.1 i) /
          seedSpacelike p)) =
      -2 * u * (1 + κ * (j.numeratorκ α L κ / N)) +
        α * κ * b * (j.gradGNumerator α L κ / N) := by
    rw [Fin.sum_univ_three, hW, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
      add_assoc, ← add_div, hr, ha, hσ]
    change u * _ / _ + _ = _
    dsimp only [b]
    field_simp [hα, hκ, show N ≠ 0 from hN]
  have hconstant : 2 * C * u - 2 * α * u - 2 * (1 - α) + 2 * α * κ * j.R =
      2 * α * κ * (2 * L / chartDenom α L κ +
        (α - 2 * α * L * κ / chartDenom α L κ) * j.R) := by
    rw [hC]
    dsimp only [u]
    ring
  change acousticInteriorResidual α δ p H = _
  rw [acousticInteriorResidual, seedResidual_eq_inverse α p H (hslope.trans_ne hw),
    htrace, hspace, ht, hW, hslope, hσ]
  have htime : H.2.2 = α * j.Gaa := rfl
  rw [htime]
  dsimp only [b]
  calc
    _ = 2 * α * κ * j.scaledRhs α L κ δ +
        (2 * C * u - 2 * α * u - 2 * (1 - α) + 2 * α * κ * j.R -
          2 * α * κ * (2 * L / chartDenom α L κ +
            (α - 2 * α * L * κ / chartDenom α L κ) * j.R)) := by
      unfold scaledRhs
      change _ = 2 * α * κ * (_ + _ + _ + _ - u * (_ / N) + _ +
        (1 + 2 * α) / 2 * (_ / w - N * (α * j.Gaa) / w ^ 2 + δ * (N / w))) + _
      field_simp [show w ≠ 0 from hw, show N ≠ 0 from hN, hd]
      ring
    _ = _ := by rw [hconstant, sub_self, add_zero]


/-- Linearization along a common graph variation. The ball jet curve is the
radial pullback of the same outer graph curve, including its corrected
Hessian at the point of differentiation. -/
theorem acoustic_overlap_endpoint_variation {α L κ σ C δ a t : ℝ} {ang : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {G : ℝ → ℝ × ℝ × Space → ℝ}
    (he : e 0 = (ang : Space))
    (hG : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 (G s) (a, κ, (ang : Space)))
    (hα : α ≠ 0) (hκ : κ ≠ 0) (hd : chartDenom α L κ ≠ 0)
    (hσ : σ ^ 2 = κ * angularCoeff α L κ)
    (hC : C = 1 + 2 * α * L * κ / chartDenom α L κ)
    (hslope : ∀ᶠ s in 𝓝 t, phaseGraphSlope α (G s) (a, κ, (ang : Space)) ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet}
    {vb : SeedFirstJet 3} {Kb : SeedHessianJet 3} :
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (G s) a κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    let pb := acousticOverlapBallFirst α κ σ ∘ j
    let Hb := acousticOverlapBallSecond α κ σ C ∘ j
    HasDerivAt p v t → HasDerivAt H K t → HasDerivAt pb vb t → HasDerivAt Hb Kb t →
    (j t).numerator α L κ ≠ 0 → (j t).slope α ≠ 0 →
    acousticInteriorVariation α δ (pb t) vb (Hb t) Kb =
      (2 * α * κ) * (acousticOuterPrincipal α L κ (p t) K +
        fderiv ℝ (fun q => acousticOuterResidual α L κ δ q (H t)) (p t) v) := by
  intro j p H pb Hb hp hH hpb hHb hN hw
  have hNo : acousticOuterNumerator α L κ (p t) ≠ 0 := hN
  have hwo : acousticOuterSlope α (p t) ≠ 0 := hw
  have hWb : seedSpacelike (pb t) ≠ 0 := by
    change seedSpacelike (acousticOverlapBallFirst α κ σ (j t)) ≠ 0
    rw [acoustic_overlap_ball_spacelike _ hσ]
    exact mul_ne_zero (mul_ne_zero hα hκ) hN
  have hwb : seedSlope (pb t) ≠ 0 := hw
  have hnearN : ∀ᶠ s in 𝓝 t, (j s).numerator α L κ ≠ 0 := by
    have hc : ContinuousAt (acousticOuterNumerator α L κ) (p t) := by
      change ContinuousAt (fun q : AcousticOuterFirstJet =>
        2 * q.1 - α * κ * q.1 ^ 2 - α * angularCoeff α L κ *
          (q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2)) (p t)
      fun_prop
    exact (hc.comp hp.continuousAt).eventually_ne hNo
  have hBall := hasDerivAt_acousticInteriorResidual (α := α) (δ := δ) hpb hHb hWb hwb
  have hOuter := hasDerivAt_scaledAcousticGraphRhs (δ := δ)
    he hG hd hslope hp hH hNo hwo
  apply hBall.unique ((hOuter.const_mul (2 * α * κ)).congr_of_eventuallyEq ?_)
  filter_upwards [hG, hslope, hnearN] with s hGs hws hNs
  change acousticInteriorResidual α δ (acousticOverlapBallFirst α κ σ (j s))
    (acousticOverlapBallSecond α κ σ C (j s)) = _
  rw [acoustic_overlap_residual (j s) hα hκ hd hσ hC hNs hws]
  rw [scaledAcousticGraphJet_scaledRhs_eq he hGs hd hws]

/-- The ball source uses division by the interior perturbation scale
`αε/2`. The outer source multiplies the scaled residual by `d_b ε`. -/
theorem acoustic_overlap_source_factor {α ε κ d B O : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (hκ : κ ≠ 0)
    (h : B = (2 * α * κ) * O) :
    d * ε * O = (d * ε ^ 2 / (4 * κ)) * (B / (α * ε / 2)) := by
  rw [h]
  field_simp [hα, hε, hκ]
  ring

/-- The torus derivative is evaluated on the line in the physical time
direction through the given point of the lift. -/
@[expose] noncomputable def acousticOverlapTimeDeriv {A : Type} (Ω : ℝ × ℝ) (ε : ℝ)
    (F : ((ℝ × ℝ) × ℝ × A) → ℝ) (z : (ℝ × ℝ) × ℝ × A) : ℝ :=
  deriv (fun s : ℝ => F (z.1 + (s / ε) • Ω, z.2)) 0

/-- The radial amplitude and the fixed-at-each-radius time translation
intertwine the time derivative with a constant shift on the variation. -/
theorem acoustic_overlap_shifted_time_field {A : Type}
    (Ω : ℝ × ℝ) (ε γ : ℝ) (x H d : ℝ → ℝ)
    (F : ((ℝ × ℝ) × ℝ × A) → ℝ) (z : (ℝ × ℝ) × ℝ × A) :
    acousticOverlapTimeDeriv Ω ε (acousticOuterFieldToBall Ω ε x H d F) z -
        γ * acousticOuterFieldToBall Ω ε x H d F z =
      acousticOuterFieldToBall Ω ε x H d
        (fun u => acousticOverlapTimeDeriv Ω ε F u - γ * F u) z := by
  have hline : (fun s : ℝ => acousticOuterFieldToBall Ω ε x H d F
      (z.1 + (s / ε) • Ω, z.2)) =
      (fun s : ℝ => (d (x z.2.1))⁻¹ *
        F (z.1 + (H (x z.2.1) / ε) • Ω + (s / ε) • Ω, x z.2.1, z.2.2)) := by
    funext s
    simp only [acousticOuterFieldToBall]
    rw [add_right_comm z.1]
  rw [acousticOverlapTimeDeriv, hline, deriv_const_mul_field]
  simp only [acousticOuterFieldToBall, acousticOverlapTimeDeriv]
  ring

/-- Output multiplication by the radius-dependent source factor also
commutes with the shifted time derivative. -/
theorem acoustic_overlap_shifted_time_source {A : Type}
    (Ω : ℝ × ℝ) (ε γ : ℝ) (ξ H d κ : ℝ → ℝ)
    (F : ((ℝ × ℝ) × ℝ × A) → ℝ) (z : (ℝ × ℝ) × ℝ × A) :
    acousticOverlapTimeDeriv Ω ε (acousticBallToOuterSource Ω ε ξ H d κ F) z -
        γ * acousticBallToOuterSource Ω ε ξ H d κ F z =
      acousticBallToOuterSource Ω ε ξ H d κ
        (fun u => acousticOverlapTimeDeriv Ω ε F u - γ * F u) z := by
  have hline : (fun s : ℝ => acousticBallToOuterSource Ω ε ξ H d κ F
      (z.1 + (s / ε) • Ω, z.2)) =
      (fun s : ℝ => (d z.2.1 * ε ^ 2 / (4 * κ z.2.1)) *
        F ((z.1 - (H z.2.1 / ε) • Ω) + (s / ε) • Ω, ξ z.2.1, z.2.2)) := by
    funext s
    simp only [acousticBallToOuterSource, acousticOuterToBallChart]
    rw [add_sub_right_comm]
  rw [acousticOverlapTimeDeriv, hline, deriv_const_mul_field]
  simp only [acousticBallToOuterSource, acousticOuterToBallChart, acousticOverlapTimeDeriv]
  ring


/-- The physical phase expression itself is independent of the choice of
radial chart, with its respective scalar prefactors. -/
theorem acoustic_overlap_phase_residual {α L κ σ C δ : ℝ} (j : ScaledAcousticJet)
    (hα : α ≠ 0) (hκ : κ ≠ 0) (hd : chartDenom α L κ ≠ 0)
    (hσ : σ ^ 2 = κ * angularCoeff α L κ)
    (hC : C = 1 + 2 * α * L * κ / chartDenom α L κ)
    (hN : j.numerator α L κ ≠ 0) (hw : j.slope α ≠ 0) :
    let p := acousticOverlapBallFirst α κ σ j
    let H := acousticOverlapBallSecond α κ σ C j
    (seedSlope p / seedSpacelike p) * acousticInteriorResidual α δ p H =
      acousticOuterPrefactor α L κ (acousticOuterFirst j) * j.scaledRhs α L κ δ := by
  dsimp only
  rw [acoustic_overlap_residual j hα hκ hd hσ hC hN hw,
    acoustic_overlap_ball_spacelike j hσ]
  change (j.slope α / (α * κ * j.numerator α L κ)) * (2 * α * κ * _) =
    (2 * j.slope α / j.numerator α L κ) * _
  field_simp [hα, hκ, hN]

/-- The common phase linearization on any curve of graph jets. At a solution
this is also the residual linearization with the corresponding frozen
prefactor. The curve may carry the shifted trial derivatives. -/
theorem acoustic_overlap_phase_linearization {α L κ σ C δ t : ℝ}
    (j : ℝ → ScaledAcousticJet)
    (hα : α ≠ 0) (hκ : κ ≠ 0) (hd : chartDenom α L κ ≠ 0)
    (hσ : σ ^ 2 = κ * angularCoeff α L κ)
    (hC : C = 1 + 2 * α * L * κ / chartDenom α L κ)
    (hN : ∀ᶠ s in 𝓝 t, (j s).numerator α L κ ≠ 0)
    (hw : ∀ᶠ s in 𝓝 t, (j s).slope α ≠ 0) :
    deriv (fun s =>
      let p := acousticOverlapBallFirst α κ σ (j s)
      let H := acousticOverlapBallSecond α κ σ C (j s)
      (seedSlope p / seedSpacelike p) * acousticInteriorResidual α δ p H) t =
    deriv (fun s =>
      acousticOuterPrefactor α L κ (acousticOuterFirst (j s)) * (j s).scaledRhs α L κ δ) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hN, hw] with s hNs hws
  exact acoustic_overlap_phase_residual (j s) hα hκ hd hσ hC hNs hws

/-- The shifted trial profile along the physical phase coordinate. Its
exponential is normalized to one at the evaluation time. The factor
`ε/2` converts a physical trial field to an outer graph increment. -/
@[expose] noncomputable def acousticOverlapTrialGraph (Ω : ℝ × ℝ) (ε γ a : ℝ)
    (ξ : ℝ → ℝ) (G : ℝ × ℝ × Space → ℝ)
    (f : ((ℝ × ℝ) × ℝ × Space) → ℝ) (Θ : ℝ × ℝ) (s : ℝ) :
    ℝ × ℝ × Space → ℝ :=
  fun q => G q + s * (ε / 2) * Real.exp (-γ * (q.1 - a)) *
    f (Θ + ((q.1 - a) / ε) • Ω, ξ q.2.1, q.2.2)

/-- On the physical overlap, the normalized ball source evaluated on the
transported trial field is exactly the normalized outer source. For a
nonzero shift both sides use the same exponential in physical phase time. -/
theorem acoustic_overlap_source {α L ε γ a δ : ℝ}
    (Ω : ℝ × ℝ) (x ξ H d κ rOfκ σ C : ℝ → ℝ)
    (G : ℝ × ℝ × Space → ℝ) (F : ((ℝ × ℝ) × ℝ × Space) → ℝ)
    (Θ : ℝ × ℝ) (r : ℝ) {ang : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (ang : Space))
    (hα : α ≠ 0) (hε : ε ≠ 0) (hκ : κ r ≠ 0)
    (hd : chartDenom α L (κ r) ≠ 0)
    (hσ : σ r ^ 2 = κ r * angularCoeff α L (κ r))
    (hC : C r = 1 + 2 * α * L * κ r / chartDenom α L (κ r)) :
    let f := acousticOuterFieldToBall Ω ε x H d F
    let z := (Θ, r, (ang : Space))
    let P := fun b s => acousticOverlapTrialGraph Ω ε γ a (ξ ∘ rOfκ) G f b.1 s
    let j := fun b s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (P b s)
      a (κ (x b.2.1)) (sphereNormalize b.2.2) e
    let b := acousticOuterToBallChart Ω ε ξ H z
    x (ξ r) = r →
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (P b s) (a, κ r, (ang : Space))) →
    (∀ᶠ s in 𝓝 (0 : ℝ), phaseGraphSlope α (P b s) (a, κ r, (ang : Space)) ≠ 0) →
    (∀ᶠ s in 𝓝 (0 : ℝ), (j b s).numerator α L (κ r) ≠ 0) →
    d r * ε * deriv (fun s => scaledAcousticGraphRhs α L δ (P b s) a (κ r) ang) 0 =
      acousticBallToOuterSource Ω ε ξ H d κ (fun u =>
        deriv (fun s => acousticInteriorResidual α δ
          (acousticOverlapBallFirst α (κ (x u.2.1)) (σ (x u.2.1)) (j u s))
          (acousticOverlapBallSecond α (κ (x u.2.1)) (σ (x u.2.1)) (C (x u.2.1))
            (j u s))) 0 / (α * ε / 2)) z := by
  intro f z P j b hx hP hw hN
  have hangle := sphereNormalize_coe ang
  have hb : x b.2.1 = r := hx
  have hj (s : ℝ) : j b s =
      scaledAcousticGraphJet (nullSphereRadius (α * L)) (P b s) a (κ r) ang e := by
    change scaledAcousticGraphJet _ _ _ (κ (x b.2.1)) (sphereNormalize (ang : Space)) _ = _
    rw [hb, hangle]
  change _ = (d r * ε ^ 2 / (4 * κ r)) *
    (deriv (fun s => acousticInteriorResidual α δ
      (acousticOverlapBallFirst α (κ (x b.2.1)) (σ (x b.2.1)) (j b s))
      (acousticOverlapBallSecond α (κ (x b.2.1)) (σ (x b.2.1)) (C (x b.2.1)) (j b s))) 0 /
        (α * ε / 2))
  rw [hb]
  apply acoustic_overlap_source_factor hα hε hκ
  rw [← deriv_const_mul_field]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hP, hw, hN] with s hPs hws hNs
  rw [acoustic_overlap_residual (j b s) hα hκ hd hσ hC hNs (by rw [hj]; exact hws),
    hj, scaledAcousticGraphJet_scaledRhs_eq he hPs hd hws]

/-- The two evaluations of the coefficient change give the common value
on the interval where the departure taper is one. Take the curve in a
common chart along a coordinate-jet direction to read a coefficient slot. -/
theorem acoustic_patched_phase_coefficient_eq {α L κ σ C δ t K r₁ r base previous : ℝ}
    (j : ℝ → ScaledAcousticJet) (hr : r ≤ r₁ + 1 / 8)
    (hα : α ≠ 0) (hκ : κ ≠ 0) (hd : chartDenom α L κ ≠ 0)
    (hσ : σ ^ 2 = κ * angularCoeff α L κ)
    (hC : C = 1 + 2 * α * L * κ / chartDenom α L κ)
    (hN : ∀ᶠ s in 𝓝 t, (j s).numerator α L κ ≠ 0)
    (hw : ∀ᶠ s in 𝓝 t, (j s).slope α ≠ 0) :
    let ball := deriv (fun s =>
      let p := acousticOverlapBallFirst α κ σ (j s)
      let H := acousticOverlapBallSecond α κ σ C (j s)
      (seedSlope p / seedSpacelike p) * acousticInteriorResidual α δ p H) t
    let outer := deriv (fun s =>
      acousticOuterPrefactor α L κ (acousticOuterFirst (j s)) * (j s).scaledRhs α L κ δ) t
    acousticPatchedCoefficient K r₁ κ r base (ball - previous) (outer - previous) =
      base + (outer - previous) :=
  acousticPatchedCoefficient_eq_of_overlap hr
    (congrArg (fun c => c - previous)
      (acoustic_overlap_phase_linearization j hα hκ hd hσ hC hN hw))


/-- In the outer lift the same physical graph increment is read from the
trial field with the relative time translation between the two radii. -/
theorem acousticOverlapTrialGraph_transport_apply
    (Ω : ℝ × ℝ) (ε γ a : ℝ) (x ξ H d rOfκ : ℝ → ℝ)
    (G : ℝ × ℝ × Space → ℝ) (F : ((ℝ × ℝ) × ℝ × Space) → ℝ)
    (Θ : ℝ × ℝ) (r s : ℝ) (q : ℝ × ℝ × Space)
    (hx : x (ξ (rOfκ q.2.1)) = rOfκ q.2.1) :
    acousticOverlapTrialGraph Ω ε γ a (ξ ∘ rOfκ) G
        (acousticOuterFieldToBall Ω ε x H d F) (Θ - (H r / ε) • Ω) s q =
      G q + s * (ε / 2) * Real.exp (-γ * (q.1 - a)) *
        ((d (rOfκ q.2.1))⁻¹ * F
          (Θ - (H r / ε) • Ω + ((q.1 - a) / ε) • Ω +
            (H (rOfκ q.2.1) / ε) • Ω, rOfκ q.2.1, q.2.2)) := by
  simp only [acousticOverlapTrialGraph, acousticOuterFieldToBall, Function.comp_apply, hx]

/-- At the evaluation point the normalized increment uses the same outer
trial value with exactly the inverse radial amplitude. -/
theorem acousticOverlapTrialGraph_apply_at_overlap
    (Ω : ℝ × ℝ) (ε γ a : ℝ) (x ξ H d κ rOfκ : ℝ → ℝ)
    (G : ℝ × ℝ × Space → ℝ) (F : ((ℝ × ℝ) × ℝ × Space) → ℝ)
    (z : (ℝ × ℝ) × ℝ × Space) (s : ℝ)
    (hx : x (ξ z.2.1) = z.2.1) (hr : rOfκ (κ z.2.1) = z.2.1) :
    let q := (a, κ z.2.1, z.2.2)
    let b := acousticOuterToBallChart Ω ε ξ H z
    acousticOverlapTrialGraph Ω ε γ a (ξ ∘ rOfκ) G
        (acousticOuterFieldToBall Ω ε x H d F) b.1 s q =
      G q + s * (ε / 2) * ((d z.2.1)⁻¹ * F z) := by
  dsimp only [acousticOverlapTrialGraph, Function.comp_apply]
  rw [hr, sub_self, zero_div, zero_smul, add_zero, mul_zero, Real.exp_zero, mul_one]
  change _ + _ * acousticOuterFieldToBall Ω ε x H d F
    (acousticOuterToBallChart Ω ε ξ H z) = _
  rw [acousticOuterFieldToBall_apply_outerToBallChart Ω ε x ξ H d F z hx]

/-- Differentiating the exponentially weighted trial field at the center of
its physical time coordinate implements the constant shift. -/
theorem hasDerivAt_acoustic_overlap_shift {f : ℝ → ℝ} {v a γ : ℝ}
    (hf : HasDerivAt f v a) :
    HasDerivAt (fun u => Real.exp (-γ * (u - a)) * f u) (v - γ * f a) a := by
  have he := (((hasDerivAt_id' a).sub_const a).const_mul (-γ)).exp
  convert he.fun_mul hf using 1
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, one_mul]
  ring

end NLW
