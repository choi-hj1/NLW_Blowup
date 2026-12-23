module

public import NLW.Acoustic.SeedLinearizedOuterJet
public import NLW.Acoustic.ShiftedWeakToClassical
import NLW.Acoustic.BaseFamilySeedInputsPointwise
import NLW.Acoustic.SeedLinearizedChart
import NLW.Acoustic.SeedLinearizedOuterOperator
import NLW.Acoustic.ShiftedCloseInterior
import NLW.Radial.JetBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The shifted linearization in the outer variables

(3.5), (5.3), (2.12) and Section 6.5. Let `0.85 < κ < K` at a point, and let the graph be `g_b + α
A` near it, with a smooth function `A` of the outer variables. The shifted linearization of the
damped equation at this graph, applied to `d_b⁻¹ F` and multiplied by the source factor `d_b ε² / (4
κ)`, is the operator with the coefficients of the outer prescription at the base `G_b + A` in the
fields `ε ∂_κ`, `ε ∂_a - ε γ`, `ε J⁻¹ X_i`, where `a` is the slow time (`τ` in the paper), plus `δ`
times a first-order operator.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "ST" => ℝ × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

/-- The shifted and damped linearization at the base `G_b + A` in the outer variables, at a point. -/
@[expose] noncomputable def seedLinearizedFarShift (q : JoinedParams) (δ γ : ℝ) (A F : Smooth)
    (z : Outer) : ℝ :=
  1 / 2 * ∑ k, ∑ l, seedTrialOpFarC₂ q q.α A 0 k l z *
      (seedLinearizedHatApply q γ k (seedLinearizedHatApply q γ l F) : Outer → ℝ) z +
    q.ε / 2 * ∑ k, (seedTrialOpFarC₁ q q.α A 0 k z +
      δ * seedLinearizedFarDamp q.α q.L (1 + q.ε * z.1) (seedTrialOpFirstAt q A z) k) *
        (seedLinearizedHatApply q γ k F : Outer → ℝ) z

section Polar

variable {q : JoinedParams}

/-- The outer variables of a point in polar coordinates. -/
theorem seedLinearized_readPoint_polar (Θ : Angles) (a : ℝ) {κ : ℝ} (hκ : 0 < κ) (hb : q.α * q.L * κ < 1)
    (n : UnitSphere) :
    q.readPoint (a • (q.ε⁻¹ • q.Ω) + Θ, Real.sinh (radialXi q.α q.L κ) • (n : Space)) =
      seedLinearizedPoint q Θ (a, κ, (n : Space)) := by
  have hξ := NLW.radialXi_pos q.alpha_pos q.L_pos hκ hb
  have hs := Real.sinh_pos_iff.2 hξ
  have hn : ‖(n : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 n.2
  have hnorm : ‖Real.sinh (radialXi q.α q.L κ) • (n : Space)‖ = Real.sinh (radialXi q.α q.L κ) := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hs.le]
  have hr : hyperbolicRadius (Real.sinh (radialXi q.α q.L κ) • (n : Space)) = radialXi q.α q.L κ := by
    rw [hyperbolicRadius, hnorm, Real.arsinh_sinh]
  have hk : q.ballKappa (Real.sinh (radialXi q.α q.L κ) • (n : Space)) = κ :=
    seedInputsHeight_sinh_smul q.alpha_pos q.L_pos hκ hb n
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (q.ballKappa _ - 1) / q.ε = (κ - 1) / q.ε
    rw [hk]
  · change a • (q.ε⁻¹ • q.Ω) + Θ - q.phaseAt (hyperbolicRadius _) • q.Ω =
      Θ + a • (q.ε⁻¹ • q.Ω) - q.phaseAt (radialXi q.α q.L κ) • q.Ω
    rw [hr, add_comm Θ]
  · change ‖Real.sinh _ • (n : Space)‖⁻¹ • Real.sinh _ • (n : Space) = n
    rw [hnorm, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- The polar coordinates along an orbit are continuous at a point of the unit sphere. -/
theorem seedLinearized_continuousAt_polar (q : JoinedParams) (Θ : Angles) {κ : ℝ} (hκ : 0 < κ) (n : UnitSphere) :
    ContinuousAt (fun p : Chart => ((p.1 • (q.ε⁻¹ • q.Ω) + Θ,
      Real.sinh (radialXi q.α q.L p.2.1) • (sphereNormalize p.2.2 : Space)) : Slow)) (0, κ, (n : Space)) := by
  have hn : (n : Space) ≠ 0 := by
    intro h
    have := mem_sphere_zero_iff_norm.1 n.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h₁ : ContinuousAt (fun p : Chart => Real.sinh (radialXi q.α q.L p.2.1)) (0, κ, (n : Space)) :=
    Real.continuous_sinh.continuousAt.comp
      ((hasDerivAt_radial_xi q.alpha_pos q.L_pos hκ).continuousAt.comp (f := fun p : Chart => p.2.1)
        (by fun_prop : ContinuousAt (fun p : Chart => p.2.1) (0, κ, (n : Space))))
  have h₂ : ContinuousAt (fun p : Chart => (sphereNormalize p.2.2 : Space)) (0, κ, (n : Space)) :=
    ContinuousAt.comp (g := fun x : Space => (sphereNormalize x : Space))
      (f := fun p : Chart => p.2.2) (contDiffAt_sphereNormalize hn).continuousAt
      (by fun_prop : ContinuousAt (fun p : Chart => p.2.2) (0, κ, (n : Space)))
  exact (by fun_prop : ContinuousAt (fun p : Chart => p.1 • (q.ε⁻¹ • q.Ω) + Θ) (0, κ, (n : Space))).prodMk
    (h₁.smul h₂)

end Polar

/-- (2.12) and Section 6.5: the shifted linearization in the outer variables at a point with `0.85 <
κ < K` near which the graph is `g_b + α A`. The coefficients of the radial background are assumed to
be controlled on the outer interval, and the numerator and the slope of the scaled equation at the
graph do not vanish at the point. No equation is assumed for the graph.
-/
theorem seedLinearized_shifted_outer {q : JoinedParams} {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g) {M : ℕ}
    (hq : SeedTrialOpFarAll (M + 1) q) (b : OrthonormalBasis (Fin 3) ℝ Space) (δ γ : ℝ) {A F : Smooth}
    {graph : Slow → ℝ} {y : Slow} (hy : SeedLinearizedHeight q (q.ballKappa y.2))
    (hgraph : ∀ᶠ y' in 𝓝 y, graph y' =
      hyperboloidReferenceHeight g y'.2 + q.α * (A : Outer → ℝ) (q.readPoint y'))
    (hN : (seedTrialOpInvOf (seedTrialOpFirstAt q A (q.readPoint y)) 0).numerator q.α q.L
      (q.ballKappa y.2) ≠ 0)
    (hw : (seedTrialOpInvOf (seedTrialOpFirstAt q A (q.readPoint y)) 0).slope q.α ≠ 0) :
    q.sourceFactorAt y.2 * shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) b
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (q.readOuter F) y =
      seedLinearizedFarShift q δ γ A F (q.readPoint y) := by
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
  have hν₀ : (ν : Space) ≠ 0 := by
    intro h
    have := mem_sphere_zero_iff_norm.1 ν.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hPc : ContinuousAt P p₀ := seedLinearized_continuousAt_polar q y.1 hκ ν
  have hnear : ∀ᶠ p : Chart in 𝓝 p₀, SeedLinearizedHeight q p.2.1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually hy.eventually
  -- the two functions of the chart
  let U : Chart → ℝ := fun p => seedRadialPotential q.α q.L g p.2.1 + seedLinearizedLift q y.1 0 A p
  let V : Chart → ℝ := seedLinearizedLift q y.1 γ (seedTrialOpDampField q * q.α⁻¹ • F)
  obtain ⟨hU, hU₁, hU₂⟩ := seedLinearized_graph_jets_outer hq hp₀ y.1 hg.smooth hg.slope A
  obtain ⟨hV₁, hV₂⟩ := seedLinearized_lift_jets hq hp₀ y.1 γ (q.α⁻¹ • F)
  have hV : ContDiffAt ℝ 2 V p₀ := (contDiffAt_seedLinearizedLift hp₀ γ _).of_le (by simp)
  -- the graph and the argument on the orbit
  let G : ST → ℝ := graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) y.1 graph
  let u : ST → ℝ := graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) y.1 (q.readOuter F)
  let h : ST → ℝ := acousticInteriorCenteredVariation γ 0 u
  let s₀ : ST := (0, y.2)
  have hs₀ : ((0 : ℝ), Real.sinh (radialXi q.α q.L κ) • (ν : Space)) = s₀ := by rw [hpol]
  have hslice : ContDiff ℝ ∞ fun s : ST => ((s.1 • (q.ε⁻¹ • q.Ω) + y.1, s.2) : Slow) := by fun_prop
  have hsl₀ : ((s₀.1 • (q.ε⁻¹ • q.Ω) + y.1, s₀.2) : Slow) = y := by
    change ((0 : ℝ) • (q.ε⁻¹ • q.Ω) + y.1, y.2) = y
    rw [zero_smul, zero_add]
  have hu : ContDiffAt ℝ 2 u s₀ := ((joinedSmoothAlgebra_contDiff (q.readOuter F)).comp
    hslice).contDiffAt.of_le (by simp)
  have hh : ContDiffAt ℝ 2 h s₀ := contDiffAt_acousticInteriorCenteredVariation hu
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
  have hhV : ∀ᶠ p : Chart in 𝓝 (0, κ, (ν : Space)),
      h (p.1, Real.sinh (radialXi q.α q.L p.2.1) • (sphereNormalize p.2.2 : Space)) =
        q.α * V (p.1, p.2.1, (sphereNormalize p.2.2 : Space)) := by
    filter_upwards [hnear] with p h₂
    have hk : q.ballKappa (P p).2 = p.2.1 := seedInputsHeight_sinh_smul hα hL h₂.pos (hb h₂) _
    have hr : hyperbolicRadius (P p).2 = radialXi q.α q.L p.2.1 := by
      have h₃ : radialXi q.α q.L (q.ballKappa (P p).2) = hyperbolicRadius (P p).2 :=
        radialXi_radialKappa hα hL _
      rw [← h₃, hk]
    have h₃ : (q.readOuter F : Slow → ℝ) (P p) = (q.amplitudeAt (radialXi q.α q.L p.2.1))⁻¹ *
        (F : Outer → ℝ) (seedLinearizedPoint q y.1 (p.1, p.2.1, (sphereNormalize p.2.2 : Space))) := by
      rw [q.readOuter_eq F (by rw [hk]; linarith only [h₂.upper, hK]), hr,
        show q.readPoint (P p) = _ from seedLinearized_readPoint_polar y.1 p.1 h₂.pos (hb h₂) _]
    have h₄ : (seedTrialOpDampField q : Outer → ℝ)
        (seedLinearizedPoint q y.1 (p.1, p.2.1, (sphereNormalize p.2.2 : Space))) =
          (q.amplitudeAt (radialXi q.α q.L p.2.1))⁻¹ :=
      (coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarDamp hq) _).trans
        (seedTrialOpFarDamp_eq hq h₂.lower h₂.upper.le)
    change Real.exp (-γ * (p.1 - 0)) * (q.readOuter F : Slow → ℝ) (P p) = q.α *
      (Real.exp (-(γ * p.1)) * ((seedTrialOpDampField q : Outer → ℝ) _ *
        (q.α⁻¹ * (F : Outer → ℝ) _)))
    rw [h₃, h₄, sub_zero, neg_mul]
    field_simp
  -- the variation in the two charts
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial ν
  have hd : ScaledAcousticJet.chartDenom q.α q.L κ ≠ 0 := by
    have := hb hy
    exact (by linarith only [this] : (0 : ℝ) < 1 - q.α * q.L * κ).ne'
  have hu₀ : seedLinearizedFirst (q.ε * q.S) U 0 κ (ν : Space) = seedTrialOpFirstAt q A (q.readPoint y) := by
    funext k
    refine (hU₁ k).trans ?_
    rw [seedLinearizedLift, hz, zero_mul, neg_zero, Real.exp_zero, one_mul]
    rfl
  have hH₀ : seedLinearizedIterated (q.ε * q.S) U 0 κ (ν : Space) =
      seedTrialOpSecondAt q A (q.readPoint y) := by
    funext k l
    refine (hU₂ k l).trans ?_
    rw [seedLinearizedLift, hz, zero_mul, neg_zero, Real.exp_zero, one_mul]
    rfl
  have hJ := seedLinearized_nullSphereRadius_eq q
  have hN' : acousticOuterNumerator q.α q.L κ (acousticOuterFirst
      (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) U 0 κ ν e)) ≠ 0 := by
    rw [hJ, ← seedLinearized_numerator_eq q.α q.L he hU, hu₀]
    exact hN
  have hw' : acousticOuterSlope q.α (acousticOuterFirst
      (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) U 0 κ ν e)) ≠ 0 := by
    rw [hJ]
    change (seedTrialOpInvOf (seedLinearizedFirst (q.ε * q.S) U 0 κ (ν : Space)) 0).slope q.α ≠ 0
    rw [hu₀]
    exact hw
  have hvar := acousticInteriorVariation_eq_seedLinearizedOuter (δ := δ) b e he hα hL hαL hκ (hb hy)
    hU hV (by rw [hs₀]; exact hGc) (by rw [hs₀]; exact hh) hgU hhV hN' hw'
  dsimp only at hvar
  rw [hs₀, hJ, seedLinearizedOuter_eq_sum q.α q.L δ he hU hV hd (by rw [← hJ]; exact hN')
    (by rw [← hJ]; exact hw'), hu₀, hH₀] at hvar
  -- the shifted operator is the variation
  obtain ⟨x, hx⟩ : ∃ x, similarityToHyperboloid x = y.2 :=
    ⟨_, similarityToHyperboloid_acousticHyperboloidToSimilarity y.2⟩
  have hshift : shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) b
      (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (q.readOuter F) y =
        acousticInteriorVariation q.α δ (acousticInteriorCartesianFirst b G s₀)
          (acousticInteriorCartesianFirst b h s₀) (acousticInteriorCartesianSecond b G s₀)
            (acousticInteriorCartesianSecond b h s₀) := by
    have h₁ := shiftedInteriorChartOperator_eq_normalized (δ := δ) (γ := γ) (ε := 2 / q.α)
      (u := (q.readOuter F : Slow → ℝ)) (η := y.1) (y := x) hα.ne' (div_ne_zero two_ne_zero hα.ne')
        (q.ε⁻¹ • q.Ω) b (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph)
          ((joinedSmoothAlgebra_contDiff (q.readOuter F)).contDiffAt.of_le (by simp))
    rw [shiftedInteriorNormalizedOperator] at h₁
    dsimp only at h₁
    rw [hx, show q.α * (2 / q.α) / 2 = 1 by field_simp, one_smul, one_smul, div_one] at h₁
    exact h₁
  have hVl (W : Smooth) : seedLinearizedLift q y.1 γ (seedTrialOpDampField q * W) p₀ =
      (q.amplitudeAt (radialXi q.α q.L κ))⁻¹ * (W : Outer → ℝ) (q.readPoint y) := by
    have h₄ : (seedTrialOpDampField q : Outer → ℝ) (seedLinearizedPoint q y.1 p₀) =
        (q.amplitudeAt (radialXi q.α q.L κ))⁻¹ :=
      (coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarDamp hq) _).trans
        (seedTrialOpFarDamp_eq hq hy.lower hy.upper.le)
    change Real.exp (-(γ * 0)) * ((seedTrialOpDampField q : Outer → ℝ) _ * (W : Outer → ℝ) _) = _
    rw [h₄, hz, mul_zero, neg_zero, Real.exp_zero, one_mul]
  have hVf (k : Frame) : seedLinearizedFirst (q.ε * q.S) V 0 κ (ν : Space) k =
      q.ε⁻¹ * ((q.amplitudeAt (radialXi q.α q.L κ))⁻¹ * (q.α⁻¹ *
        (seedLinearizedHatApply q γ k F : Outer → ℝ) (q.readPoint y))) := by
    refine (hV₁ k).trans ?_
    rw [hVl, seedLinearizedHatApply_smul]
    rfl
  have hVi (k l : Frame) : seedLinearizedIterated (q.ε * q.S) V 0 κ (ν : Space) k l =
      q.ε⁻¹ * (q.ε⁻¹ * ((q.amplitudeAt (radialXi q.α q.L κ))⁻¹ * (q.α⁻¹ *
        (seedLinearizedHatApply q γ k (seedLinearizedHatApply q γ l F) : Outer → ℝ)
          (q.readPoint y)))) := by
    refine (hV₂ k l).trans ?_
    rw [hVl, seedLinearizedHatApply_smul, seedLinearizedHatApply_smul]
    rfl
  have hamp : q.sourceFactorAt y.2 = q.amplitudeAt (radialXi q.α q.L κ) * (q.ε ^ 2 / (4 * κ)) := by
    have h₃ : radialXi q.α q.L κ = hyperbolicRadius y.2 := radialXi_radialKappa hα hL _
    rw [h₃]
    rfl
  have hw₀ : seedTrialOpTrialAt q 0 (q.readPoint y) = 0 := by
    funext n
    rw [seedTrialOpTrialAt, seedTrialOpShellTrial_zero]
    rfl
  have hκ₀ : 1 + q.ε * (q.readPoint y).1 = κ := by
    change 1 + q.ε * ((q.ballKappa y.2 - 1) / q.ε) = κ
    rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have hA := (q.amplitudeAt_pos (radialXi q.α q.L κ)).ne'
  have hε := q.eps_pos.ne'
  have hκ' := hκ.ne'
  have hα' := hα.ne'
  have s₂ (C : Frame → Frame → ℝ) : ∑ k, ∑ l, C k l *
      seedLinearizedIterated (q.ε * q.S) V 0 κ (ν : Space) k l =
        (q.ε⁻¹ * q.ε⁻¹ * (q.amplitudeAt (radialXi q.α q.L κ))⁻¹ * q.α⁻¹) * ∑ k, ∑ l, C k l *
          (seedLinearizedHatApply q γ k (seedLinearizedHatApply q γ l F) : Outer → ℝ)
            (q.readPoint y) := by
    simp only [mul_sum, hVi]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have s₁ (C : Frame → ℝ) : ∑ k, C k * seedLinearizedFirst (q.ε * q.S) V 0 κ (ν : Space) k =
      (q.ε⁻¹ * (q.amplitudeAt (radialXi q.α q.L κ))⁻¹ * q.α⁻¹) * ∑ k, C k *
        (seedLinearizedHatApply q γ k F : Outer → ℝ) (q.readPoint y) := by
    simp only [mul_sum, hVf]
    exact sum_congr rfl fun k _ => by ring
  rw [hshift, hvar, s₂, s₁, hamp, seedLinearizedFarShift]
  simp only [seedTrialOpFarC₂, seedTrialOpFarC₁, hw₀, add_zero, hκ₀]
  field_simp
  ring

end NLW
