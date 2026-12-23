module

public import NLW.Acoustic.SeedLinearizedOuterPoint
import NLW.Acoustic.AcousticOverlapConjugation
import NLW.Acoustic.BaseFamilySeedInputsPointwise
import NLW.Acoustic.SeedLinearizedOuterSum
import NLW.Radial.JetBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The denominators of the seed in the two charts

Section 3.1, (3.5) and Section 6.5. At a point with `0.85 < κ < κ_+` the spacelike factor `W = 1 -
|∇g|²` of the graph `g_b + α A` is `α κ Ŵ`, where `Ŵ` is the numerator (3.3) in the scaled equation,
and the slope `1 + ∂_τ g` is the same in the two charts.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "ST" => ℝ × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The denominators of a graph `ξ + α U` in the two charts. -/
private theorem first_denominators {α L a κ : ℝ} {y : UnitSphere} {U : Chart → ℝ} {g : ST → ℝ}
    (b e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space)) (hα : 0 < α) (hL : 0 < L)
    (hαL : α * L < 1) (hκ : 0 < κ) (hb : α * L * κ < 1) (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space)))
    (hg : ContDiffAt ℝ 2 g (a, Real.sinh (radialXi α L κ) • (y : Space)))
    (heq : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)),
      g (q.1, Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) =
        radialXi α L q.2.1 + α * U (q.1, q.2.1, (sphereNormalize q.2.2 : Space))) :
    let z : ST := (a, Real.sinh (radialXi α L κ) • (y : Space))
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e
    seedSpacelike (acousticInteriorCartesianFirst b g z) = α * κ * j.numerator α L κ ∧
      seedSlope (acousticInteriorCartesianFirst b g z) = j.slope α := by
  have hp : 0 < α * L * κ := mul_pos (mul_pos hα hL) hκ
  have hJ := nullSphereRadius_pos (mul_pos hα hL) hαL
  rw [radialXi_eq_neg_log_div_two hα hL hκ] at hg ⊢
  have hξ : 0 < -Real.log (α * L * κ) / 2 := half_pos (neg_pos.mpr (Real.log_neg hp hb))
  obtain ⟨hσ, -⟩ := acousticInteriorNull_scales_at_height hα hL hκ hb
  have hV : ContDiffAt ℝ 2 (acousticInteriorNullProfile α L g) (a, κ, (y : Space)) := by
    have hξ' : ContDiffAt ℝ 2 (fun q : Chart ↦ -Real.log (α * L * q.2.1) / 2)
        (a, κ, (y : Space)) :=
      (((contDiffAt_const.mul contDiffAt_snd.fst).log hp.ne').neg).div_const 2
    have hY : ContDiffAt ℝ 2 (fun q : Chart ↦
        ((q.1, Real.sinh (-Real.log (α * L * q.2.1) / 2) • q.2.2) : ST)) (a, κ, (y : Space)) :=
      contDiffAt_fst.prodMk (hξ'.sinh.smul contDiffAt_snd.snd)
    exact ((ContDiffAt.comp (a, κ, (y : Space)) (g := g) hg hY).sub hξ').div_const α
  have hj : scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e =
      scaledAcousticGraphJet (nullSphereRadius (α * L)) (acousticInteriorNullProfile α L g) a κ y e := by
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
  dsimp only at hfirst
  rw [← hj] at hfirst
  refine ⟨?_, ?_⟩
  · rw [seedSpacelike_acousticInteriorCartesianFirst_basis_eq b e, hfirst, acoustic_overlap_ball_spacelike _ hσ]
  · change seedSlope (acousticInteriorCartesianFirst e g
      (a, Real.sinh (-Real.log (α * L * κ) / 2) • (y : Space))) = _
    rw [hfirst]
    rfl

/-- Section 3.1, (3.5): the denominators of the seed at a point with `0.85 < κ < κ_+` near which the
graph is `g_b + α A`, with a smooth function `A` of the outer variables. -/
theorem seedLinearized_denominators {q : JoinedParams} {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g) {M : ℕ}
    (hq : SeedTrialOpFarAll (M + 1) q) (b : OrthonormalBasis (Fin 3) ℝ Space) {A : Smooth}
    {graph : Slow → ℝ} {y : Slow} (hy : SeedLinearizedHeight q (q.ballKappa y.2))
    (hgraph : ∀ᶠ y' in 𝓝 y, graph y' =
      hyperboloidReferenceHeight g y'.2 + q.α * (A : Outer → ℝ) (q.readPoint y')) :
    let u := seedTrialOpInvOf (seedTrialOpFirstAt q A (q.readPoint y)) 0
    seedSpacelike (seedTrialOpBallFirst q.ε q.Ω b graph y) =
        q.α * q.ballKappa y.2 * u.numerator q.α q.L (q.ballKappa y.2) ∧
      seedSlope (seedTrialOpBallFirst q.ε q.Ω b graph y) = u.slope q.α := by
  have hα := q.alpha_pos
  have hL := q.L_pos
  have hκ := hy.pos
  have hK := q.K_pos
  set κ := q.ballKappa y.2 with hκdef
  have hb {κ : ℝ} (h : SeedLinearizedHeight q κ) : q.α * q.L * κ < 1 :=
    q.mul_L_mul_lt (by linarith only [h.upper, hK])
  have hαL : q.α * q.L < 1 := by
    have h := q.mul_L_mul_lt (κ := 1) (by linarith only [q.one_le_K])
    rwa [mul_one] at h
  have hY : y.2 ≠ 0 := by
    intro h
    have h₁ := q.three_mul_K_lt_ballKappa_zero
    rw [← h] at h₁
    linarith only [h₁, hy.upper, hK, hκdef]
  let ν : UnitSphere := sphereNormalize y.2
  let p₀ : Chart := (0, κ, (ν : Space))
  have hp₀ : SeedLinearizedHeight q p₀.2.1 := hy
  have hpol : Real.sinh (radialXi q.α q.L κ) • (ν : Space) = y.2 :=
    sinh_radialXi_seedInputsHeight_smul hα hL hY
  have hz : seedLinearizedPoint q y.1 p₀ = q.readPoint y := by
    rw [← seedLinearized_readPoint_polar y.1 0 hκ (hb hy) ν, hpol, zero_smul, zero_add]
  have hν : sphereNormalize (ν : Space) = ν := sphereNormalize_coe ν
  let P : Chart → Slow := fun p => (p.1 • (q.ε⁻¹ • q.Ω) + y.1,
    Real.sinh (radialXi q.α q.L p.2.1) • (sphereNormalize p.2.2 : Space))
  have hP₀ : P p₀ = y := by
    change ((0 : ℝ) • (q.ε⁻¹ • q.Ω) + y.1, Real.sinh _ • (sphereNormalize (ν : Space) : Space)) = y
    rw [hν, hpol, zero_smul, zero_add]
  have hPc : ContinuousAt P p₀ := seedLinearized_continuousAt_polar q y.1 hκ ν
  have hnear : ∀ᶠ p : Chart in 𝓝 p₀, SeedLinearizedHeight q p.2.1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually hy.eventually
  let U : Chart → ℝ := fun p => seedRadialPotential q.α q.L g p.2.1 + seedLinearizedLift q y.1 0 A p
  obtain ⟨hU, hU₁, -⟩ := seedLinearized_graph_jets_outer hq hp₀ y.1 hg.smooth hg.slope A
  let G : ST → ℝ := graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) y.1 graph
  let s₀ : ST := (0, y.2)
  have hs₀ : ((0 : ℝ), Real.sinh (radialXi q.α q.L κ) • (ν : Space)) = s₀ := by rw [hpol]
  have hslice : ContDiff ℝ ∞ fun s : ST => ((s.1 • (q.ε⁻¹ • q.Ω) + y.1, s.2) : Slow) := by fun_prop
  have hsl₀ : ((s₀.1 • (q.ε⁻¹ • q.Ω) + y.1, s₀.2) : Slow) = y := by
    change ((0 : ℝ) • (q.ε⁻¹ • q.Ω) + y.1, y.2) = y
    rw [zero_smul, zero_add]
  have hGc : ContDiffAt ℝ 2 G s₀ := by
    have h₁ : ContDiffAt ℝ 2 graph y := by
      have h₂ : ContDiffAt ℝ ∞ (fun y' : Slow => hyperboloidReferenceHeight g y'.2 +
          q.α * (A : Outer → ℝ) (q.readPoint y')) y :=
        (((contDiff_hyperboloidReferenceHeight hg.smooth hg.even).comp contDiff_snd).contDiffAt).add
          (contDiffAt_const.mul ((joinedSmoothAlgebra_contDiff A).contDiffAt.comp y
            (q.contDiffAt_readPoint hY)))
      exact (h₂.congr_of_eventuallyEq hgraph).of_le (by simp)
    refine ContDiffAt.comp (g := graph) s₀ ?_ (hslice.of_le (by simp)).contDiffAt
    rw [hsl₀]
    exact h₁
  have hgU : ∀ᶠ p : Chart in 𝓝 (0, κ, (ν : Space)),
      G (p.1, Real.sinh (radialXi q.α q.L p.2.1) • (sphereNormalize p.2.2 : Space)) =
        radialXi q.α q.L p.2.1 + q.α * U (p.1, p.2.1, (sphereNormalize p.2.2 : Space)) := by
    have h₁ : ∀ᶠ p in 𝓝 p₀, graph (P p) = hyperboloidReferenceHeight g (P p).2 +
        q.α * (A : Outer → ℝ) (q.readPoint (P p)) := hPc.eventually (by rw [hP₀]; exact hgraph)
    filter_upwards [h₁, hnear] with p h₁ h₂
    refine h₁.trans ?_
    rw [show q.readPoint (P p) = _ from seedLinearized_readPoint_polar y.1 p.1 h₂.pos (hb h₂) _,
      show hyperboloidReferenceHeight g (P p).2 = _ from
        seedRadialPotential_match hα hg.even p.2.1 (sphereNormalize p.2.2)]
    simp only [U, seedLinearizedLift, zero_mul, neg_zero, Real.exp_zero, one_mul]
    ring
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial ν
  have hu₀ : seedLinearizedFirst (q.ε * q.S) U 0 κ (ν : Space) = seedTrialOpFirstAt q A (q.readPoint y) := by
    funext k
    refine (hU₁ k).trans ?_
    rw [seedLinearizedLift, hz, zero_mul, neg_zero, Real.exp_zero, one_mul]
    rfl
  have hJ := seedLinearized_nullSphereRadius_eq q
  have hden := first_denominators (g := G) b e he hα hL hαL hκ (hb hy) hU (by rw [hs₀]; exact hGc) hgU
  dsimp only at hden
  rw [hs₀, hJ] at hden
  refine ⟨hden.1.trans ?_, hden.2.trans ?_⟩
  · refine congrArg (q.α * κ * ·) ?_
    have h := seedLinearized_numerator_eq (J := q.ε * q.S) q.α q.L he hU
    rw [hu₀] at h
    exact h.symm
  · rw [← hu₀]
    rfl

end NLW
