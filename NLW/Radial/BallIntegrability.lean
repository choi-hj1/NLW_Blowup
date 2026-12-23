module

public import NLW.Radial.BallIntegrated

import NLW.Angular.InverseWords
import NLW.Angular.MixedLaplacian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrability at the center of the ball

The radial cutoff removes the radial bulk near zero. Each singular coefficient
in the remaining pairing and bulk is accompanied by two factors vanishing
linearly. The estimates use the product measure of the integrated identity.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

namespace NLW

/-- A vanishing radial jet with bounded derivative on the closed interval
satisfies the linear Taylor bound uniformly in the transverse parameter. -/
theorem norm_radial_jet_le_mul_of_hasDerivWithinAt {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R M : ℝ} {g g' : Ω → ℝ → E}
    (h₀ : ∀ z, g z 0 = 0)
    (hd : ∀ z r, r ∈ Icc 0 R → HasDerivWithinAt (g z) (g' z r) (Icc 0 R) r)
    (hM : ∀ z r, r ∈ Ico 0 R → ‖g' z r‖ ≤ M) :
    ∀ z r, r ∈ Icc 0 R → ‖g z r‖ ≤ M * r := by
  intro z r hr
  simpa only [h₀ z, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' (hd z) (hM z) r hr

/-- The scalar conjugating amplitude transfers its linear center bound to
each bounded physical jet, including the angular gradient and Laplacian. -/
theorem norm_smul_radial_jet_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d r D M : ℝ} {g : E} (hd : ‖d‖ ≤ D * r) (hg : ‖g‖ ≤ M) :
    ‖d • g‖ ≤ (D * M) * r := by
  rw [norm_smul]
  exact (mul_le_mul hd hg (norm_nonneg _) ((norm_nonneg _).trans hd)).trans_eq
    (mul_right_comm D r M)

private theorem sphereLaplacian_const_mul_eq (d : ℝ) (g : UnitSphere → ℝ) (y : UnitSphere) :
    sphereLaplacian (fun x => d * g x) y = d * sphereLaplacian g y := by
  simp only [sphereLaplacian, sphereAngularDerivative_const_mul, ← Finset.mul_sum]
  ring

private theorem outerRotationGradient_const_mul_eq {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (d : ℝ) (y : Space) :
    outerRotationGradient 1 (fun x => d * g x) y = d • outerRotationGradient 1 g y := by
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.smul_apply, PiLp.toLp_apply,
    scaledAngularWord_const_mul 1 d [ij] hg, smul_eq_mul]
  ring

/-- The actual angular gradient and Laplacian of the conjugated field have
linear center bounds when the corresponding physical jets are bounded.
The conjugating amplitude depends only on radius. -/
theorem norm_ball_angular_jets_le_mul_of_conjugation
    {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (y : UnitSphere)
    {d r D M : ℝ} (hd : ‖d‖ ≤ D * r)
    (hG : ‖outerRotationGradient 1 g y‖ ≤ M)
    (hL : ‖sphereLaplacian (fun x => g (x : Space)) y‖ ≤ M) :
    ‖outerRotationGradient 1 (fun x => d * g x) y‖ ≤ (D * M) * r ∧
    ‖sphereLaplacian (fun x : UnitSphere => d * g x) y‖ ≤ (D * M) * r := by
  rw [outerRotationGradient_const_mul_eq hg, sphereLaplacian_const_mul_eq]
  exact ⟨norm_smul_radial_jet_le_mul hd hG, norm_smul_radial_jet_le_mul hd hL⟩

/-- A lower bound for the clock derivative yields a linear lower bound for
the hyperbolic radius measured from the center. -/
theorem mul_le_ball_clock_of_hasDerivAt {ξ v : ℝ → ℝ} {α m R : ℝ}
    (hξ₀ : ξ 0 = 0) (hξ : ContinuousOn ξ (Icc 0 R))
    (hd : ∀ r ∈ Ioo 0 R, HasDerivAt ξ (radialA α (v r)) r)
    (hmin : ∀ r ∈ Ioo 0 R, m ≤ radialA α (v r)) :
    ∀ r ∈ Icc 0 R, m * r ≤ ξ r := by
  intro r hr
  have hd' : ∀ x ∈ interior (Icc 0 R), HasDerivAt ξ (radialA α (v x)) x := by
    simpa only [interior_Icc] using hd
  have hmin' (x : ℝ) (hx : x ∈ interior (Icc 0 R)) : m ≤ deriv ξ x := by
    rw [(hd' x hx).deriv]
    rw [interior_Icc] at hx
    exact hmin x hx
  simpa only [hξ₀, sub_zero] using (convex_Icc (0 : ℝ) R).mul_sub_le_image_sub_of_le_deriv hξ
    (fun x hx => (hd' x hx).differentiableAt.differentiableWithinAt)
    hmin' 0 ⟨le_rfl, hr.1.trans hr.2⟩ r hr hr.1

/-- The actual angular coefficient and potential have inverse-square bounds.
A positive lower bound for the radial clock gives `m * r ≤ ξ`. -/
theorem norm_ball_conjugation_coefficients_le_div_sq
    {α v ξ m r R A : ℝ} (hm : 0 < m) (hr : 0 < r) (hrR : r ≤ R)
    (hξ : m * r ≤ ξ) (hA : ‖radialA α v‖ ≤ A) :
    ‖radialA α v / Real.sinh ξ ^ 2‖ ≤ (A / m ^ 2) / r ^ 2 ∧
    ‖radialConjugationQ α v ξ‖ ≤
      ((1 + A) / m ^ 2 + ‖α ^ 2 * (3 - 2 * α)‖ * R ^ 2) / r ^ 2 := by
  have hξpos : 0 < ξ := (mul_pos hm hr).trans_le hξ
  have hs : m * r ≤ Real.sinh ξ := hξ.trans (Real.self_le_sinh_iff.mpr hξpos.le)
  have hden : ‖Real.sinh ξ ^ 2‖ = Real.sinh ξ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
  have hinv : (Real.sinh ξ ^ 2)⁻¹ ≤ ((m * r) ^ 2)⁻¹ := by
    apply inv_anti₀ (sq_pos_of_pos (mul_pos hm hr))
    gcongr
  have bound (x N : ℝ) (hN : ‖x‖ ≤ N) :
      ‖x / Real.sinh ξ ^ 2‖ ≤ (N / m ^ 2) / r ^ 2 := by
    rw [norm_div, hden]
    calc
      ‖x‖ / Real.sinh ξ ^ 2 ≤ N / (m * r) ^ 2 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul hN hinv (by positivity) ((norm_nonneg _).trans hN)
      _ = (N / m ^ 2) / r ^ 2 := by rw [mul_pow, div_div]
  refine ⟨bound _ _ hA, ?_⟩
  unfold radialConjugationQ
  have hsub : ‖1 - radialA α v‖ ≤ 1 + A :=
    norm_sub_le_of_le (by simp) hA
  have hR : r ^ 2 ≤ R ^ 2 := by gcongr
  apply (norm_add_le_of_le (bound _ _ hsub) le_rfl).trans
  rw [add_div ((1 + A) / m ^ 2)]
  apply add_le_add_right
  exact (le_div_iff₀ (sq_pos_of_pos hr)).2 (mul_le_mul_of_nonneg_left hR (norm_nonneg _))

private theorem outerRotationGradient_const_eq_zero (b : ℝ) (y : Space) :
    outerRotationGradient 1 (fun _ => b) y = 0 := by
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.toLp_apply, PiLp.zero_apply,
    scaledAngularWord, angularDerivative, fderiv_const_apply, zero_apply, mul_zero]

/-- At a radius where the temporal weight is constant in angle and the
radial cutoff vanishes, both angular weight gradients vanish. -/
theorem ballAngularWeights_gradients_eq_zero_of_const
    {w a : ℝ → Space → ℝ} {r b : ℝ} (y : UnitSphere)
    (hw : w r = fun _ => b) (ha : a r = fun _ => 0) :
    (ballAngularWeights w a y).Gw r = 0 ∧ (ballAngularWeights w a y).Ga r = 0 := by
  change outerRotationGradient 1 (w r) y = 0 ∧ outerRotationGradient 1 (a r) y = 0
  rw [hw, ha, outerRotationGradient_const_eq_zero, outerRotationGradient_const_eq_zero]
  exact ⟨rfl, rfl⟩

/-- A multiplier supported away from the center gives identically zero radial
bulk at every point where it vanishes locally and its angular gradient is zero. -/
theorem BallCoefficients.radialBulk_eq_zero_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) {r τ : ℝ}
    (ha : p.a =ᶠ[nhds r] (fun _ => 0)) (hGa : p.Ga r = 0) :
    c.radialBulk f p r τ = 0 := by
  have hprod (k : ℝ → ℝ) : (fun x => p.a x * k x) =ᶠ[nhds r] (fun _ => 0) :=
    ha.mono fun x hx => by simp only [hx, zero_mul]
  simp [BallCoefficients.radialBulk, ha.eq_of_nhds, ha.deriv_eq,
    (hprod c.C).deriv_eq, (hprod c.Q).deriv_eq, hGa]

private theorem norm_mul_mul_le_of_inv_sq {r K M : ℝ} (hr : 0 < r)
    {b x y : ℝ} (hb : ‖b‖ ≤ K / r ^ 2) (hx : ‖x‖ ≤ M * r) (hy : ‖y‖ ≤ M * r) :
    ‖b * x * y‖ ≤ K * M ^ 2 := by
  calc
    ‖b * x * y‖ ≤ K / r ^ 2 * (M * r) * (M * r) :=
      norm_mul_le_of_le (norm_mul_le_of_le hb hx) hy
    _ = K * M ^ 2 := by field_simp

private theorem norm_sq_le_sq {x M : ℝ} (hx : ‖x‖ ≤ M) : ‖x ^ 2‖ ≤ M ^ 2 := by
  simpa only [pow_two] using norm_mul_le_of_le hx hx

/-- Uniform pointwise bounds for the actual pairing and bulk on a center strip
with radius at most one. The Laplacian jet also vanishes linearly, as it is
the angular Laplacian of the conjugated field. -/
theorem BallCoefficients.norm_multiplier_pairing_and_bulk_le_near_center
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E)
    {r τ K M : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hM : 0 ≤ M)
    (hC : ‖c.C r‖ ≤ K / r ^ 2) (hQ : ‖c.Q r‖ ≤ K / r ^ 2)
    (hF : ‖f.F r τ‖ ≤ M * r) (hV : ‖f.V r τ‖ ≤ M * r)
    (hG : ‖f.G r τ‖ ≤ M * r) (hL : ‖f.lap r τ‖ ≤ M * r)
    (hU : ‖f.U r τ‖ ≤ M) (hUr : ‖deriv (fun y => f.U y τ) r‖ ≤ M)
    (hUt : ‖deriv (f.U r) τ‖ ≤ M)
    (hw : ‖p.w r‖ ≤ M) (hdw : ‖deriv p.w r‖ ≤ M)
    (hddw : ‖deriv (deriv p.w) r‖ ≤ M)
    (ha : p.a =ᶠ[nhds r] (fun _ => 0)) (hGa : p.Ga r = 0) (hGw : p.Gw r = 0) :
    ‖c.multiplierPairing f p r τ‖ ≤
      2 * M ^ 3 * (1 + 2 * ‖c.B‖ + 2 * ‖c.s‖ + 2 * K) ∧
    ‖c.multiplierBulk f p r τ‖ ≤
      M ^ 3 * (1 + ‖c.s‖ + (2 * ‖c.B‖ + 2 * ‖c.s‖ + 1) +
        2 * K + ‖c.B‖ + 1 / 2) := by
  have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  have hreg :
      ‖deriv (fun y => f.U y τ) r + 2 * c.B * f.U r τ - 2 * c.s * deriv (f.U r) τ‖ ≤
        M + 2 * ‖c.B‖ * M + 2 * ‖c.s‖ * M := by
    have hB : ‖2 * c.B‖ ≤ 2 * ‖c.B‖ := by rw [norm_mul, h2]
    have hs : ‖2 * c.s‖ ≤ 2 * ‖c.s‖ := by rw [norm_mul, h2]
    exact norm_sub_le_of_le (norm_add_le_of_le hUr (norm_mul_le_of_le hB hU))
      (norm_mul_le_of_le hs hUt)
  have hsmall : M * r ≤ M := mul_le_of_le_one_right hM hr₁
  have hF' := hF.trans hsmall
  have hV' := hV.trans hsmall
  have hL' : ‖p.w r * (f.V r τ - f.F r τ) * (c.C r * f.lap r τ)‖ ≤
      M * (K * M ^ 2 + K * M ^ 2) := by
    rw [mul_assoc, ← mul_assoc (f.V r τ - f.F r τ), mul_comm (f.V r τ - f.F r τ), mul_sub, sub_mul]
    exact norm_mul_le_of_le hw (norm_sub_le_of_le
      (norm_mul_mul_le_of_inv_sq hr hC hV hL) (norm_mul_mul_le_of_inv_sq hr hC hF hL))
  have hQ' : ‖p.w r * (f.V r τ - f.F r τ) * (c.Q r * f.F r τ)‖ ≤
      M * (K * M ^ 2 + K * M ^ 2) := by
    rw [mul_assoc, ← mul_assoc (f.V r τ - f.F r τ), mul_comm (f.V r τ - f.F r τ), mul_sub, sub_mul]
    exact norm_mul_le_of_le hw (norm_sub_le_of_le
      (norm_mul_mul_le_of_inv_sq hr hQ hV hF) (norm_mul_mul_le_of_inv_sq hr hQ hF hF))
  constructor
  · unfold BallCoefficients.multiplierPairing BallCoefficients.operator
    rw [ha.eq_of_nhds, zero_mul, zero_add, mul_sub, mul_add]
    refine (norm_sub_le_of_le (norm_add_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le hw (norm_sub_le_of_le hV' hF')) hreg) hL') hQ').trans_eq ?_
    ring
  · rw [BallCoefficients.multiplierBulk, c.radialBulk_eq_zero_of_eventuallyEq f p ha hGa, zero_add]
    simp only [BallCoefficients.temporalBulk, hGw, inner_zero_left, mul_zero, zero_mul, add_zero]
    have hcross := norm_sub_le_of_le
      (norm_mul_le_of_le (norm_sub_le_of_le
        (norm_mul_le_of_le (show ‖(2 : ℝ)‖ ≤ 2 by rw [h2]) (le_refl ‖c.B‖))
        (norm_mul_le_of_le (show ‖(2 : ℝ)‖ ≤ 2 by rw [h2]) (le_refl ‖c.s‖))) hw) hdw
    have hpot : ‖c.B * deriv p.w r - deriv (deriv p.w) r / 2‖ ≤ ‖c.B‖ * M + M / 2 := by
      apply norm_sub_le_of_le (norm_mul_le_of_le le_rfl hdw)
      rw [norm_div, h2]
      exact div_le_div_of_nonneg_right hddw (by norm_num)
    have hG' : ‖‖f.G r τ‖‖ ≤ M * r := by rwa [norm_norm]
    have hCterm : ‖p.w r * c.C r * ‖f.G r τ‖ ^ 2‖ ≤ M * (K * M ^ 2) := by
      rw [mul_assoc, pow_two, ← mul_assoc (c.C r)]
      exact norm_mul_le_of_le hw (norm_mul_mul_le_of_inv_sq hr hC
        hG' hG')
    have hQterm : ‖p.w r * c.Q r * f.F r τ ^ 2‖ ≤ M * (K * M ^ 2) := by
      rw [mul_assoc, pow_two, ← mul_assoc (c.Q r)]
      exact norm_mul_le_of_le hw (norm_mul_mul_le_of_inv_sq hr hQ hF hF)
    rw [add_mul]
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_mul_le_of_le hw (norm_sq_le_sq hU))
        (norm_mul_le_of_le (norm_mul_le_of_le (le_refl ‖c.s‖) hdw) (norm_sq_le_sq hV')))
      (norm_mul_le_of_le (norm_mul_le_of_le hcross hU) hV')) hCterm)
      (norm_add_le_of_le (norm_mul_le_of_le hpot (norm_sq_le_sq hF')) hQterm)).trans_eq ?_
    ring

/-- A uniform bound on a positive radial strip gives integrability and an
absolute integral bound proportional to the strip length. -/
theorem integrable_ball_strip_and_integral_norm_le
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : ℝ × Ω → ℝ} {R M : ℝ}
    (hR : 0 ≤ R) (hg : ContinuousOn g (Ioc 0 R ×ˢ univ))
    (hM : ∀ r ∈ Ioc 0 R, ∀ z, ‖g (r, z)‖ ≤ M) :
    Integrable g ((volume.restrict (Ioc 0 R)).prod μ) ∧
    (∫ q, ‖g q‖ ∂((volume.restrict (Ioc 0 R)).prod μ)) ≤ M * R := by
  have hs : MeasurableSet (Ioc (0 : ℝ) R ×ˢ (univ : Set Ω)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  rw [Measure.restrict_prod_eq_prod_univ]
  let ν := (volume.prod μ).restrict (Ioc (0 : ℝ) R ×ˢ univ)
  have hbound : ∀ᵐ q ∂ν, ‖g q‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ := volume.prod μ) hs] with q hq
    exact hM q.1 hq.1 q.2
  have hmeasure : ν univ = ENNReal.ofReal R := by
    simp [ν, Measure.restrict_apply, Real.volume_Ioc]
  let _ : IsFiniteMeasure ν := ⟨hmeasure ▸ ENNReal.ofReal_lt_top⟩
  have hi : Integrable g ν := (integrable_const M).mono'
    (hg.aestronglyMeasurable hs) hbound
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _ : ℝ × Ω, M ∂ν :=
      integral_mono_ae hi.norm (integrable_const M) hbound
    _ = M * R := by
      rw [integral_const, measureReal_def, hmeasure, ENNReal.toReal_ofReal hR, smul_eq_mul,
        mul_comm]

/-- A center-strip bound and continuity on positive radii give an absolute
integral bound on the full ball. Compactness bounds the remaining annulus. -/
theorem exists_integrable_ball_strip_and_integral_norm_le
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ℝ × Ω → ℝ} {δ R M : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ R) (hg : ContinuousOn g (Ioc 0 R ×ˢ univ))
    (hM : ∀ r ∈ Ioc 0 δ, ∀ z, ‖g (r, z)‖ ≤ M) :
    ∃ N, Integrable g ((volume.restrict (Ioc 0 R)).prod μ) ∧
      (∫ q, ‖g q‖ ∂((volume.restrict (Ioc 0 R)).prod μ)) ≤ N * R := by
  have hsub : Icc δ R ×ˢ (univ : Set Ω) ⊆ Ioc 0 R ×ˢ univ :=
    fun _ h => ⟨⟨hδ.trans_le h.1.1, h.1.2⟩, h.2⟩
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image (hg.mono hsub).norm
  refine ⟨max M N, integrable_ball_strip_and_integral_norm_le (hδ.le.trans hδR) hg ?_⟩
  intro r hr z
  rcases le_or_gt r δ with h | h
  · exact (hM r ⟨hr.1, h⟩ z).trans (le_max_left _ _)
  · exact (hN (mem_image_of_mem _ ⟨⟨h.le, hr.2⟩, mem_univ z⟩)).trans (le_max_right _ _)

/-- The two multiplier densities are continuous on positive radii when their
scalar and angular jets and the differentiated weight coefficients are
continuous there. -/
theorem BallCoefficients.continuousOn_multiplier_pairing_and_bulk
    {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : Ω → BallFields E) (p : Ω → BallWeights E)
    (τ : ℝ) (S : Set (ℝ × Ω))
    (hC : ContinuousOn (fun q : ℝ × Ω => c.C q.1) S)
    (hQ : ContinuousOn (fun q : ℝ × Ω => c.Q q.1) S)
    (hF : ContinuousOn (fun q : ℝ × Ω => (f q.2).F q.1 τ) S)
    (hU : ContinuousOn (fun q : ℝ × Ω => (f q.2).U q.1 τ) S)
    (hV : ContinuousOn (fun q : ℝ × Ω => (f q.2).V q.1 τ) S)
    (hG : ContinuousOn (fun q : ℝ × Ω => (f q.2).G q.1 τ) S)
    (hL : ContinuousOn (fun q : ℝ × Ω => (f q.2).lap q.1 τ) S)
    (hUr : ContinuousOn (fun q : ℝ × Ω => deriv (fun y => (f q.2).U y τ) q.1) S)
    (hUt : ContinuousOn (fun q : ℝ × Ω => deriv ((f q.2).U q.1) τ) S)
    (hw : ContinuousOn (fun q : ℝ × Ω => (p q.2).w q.1) S)
    (hdw : ContinuousOn (fun q : ℝ × Ω => deriv (p q.2).w q.1) S)
    (hddw : ContinuousOn (fun q : ℝ × Ω => deriv (deriv (p q.2).w) q.1) S)
    (ha : ContinuousOn (fun q : ℝ × Ω => (p q.2).a q.1) S)
    (hda : ContinuousOn (fun q : ℝ × Ω => deriv (p q.2).a q.1) S)
    (haC : ContinuousOn (fun q : ℝ × Ω => deriv (fun y => (p q.2).a y * c.C y) q.1) S)
    (haQ : ContinuousOn (fun q : ℝ × Ω => deriv (fun y => (p q.2).a y * c.Q y) q.1) S)
    (hGw : ContinuousOn (fun q : ℝ × Ω => (p q.2).Gw q.1) S)
    (hGa : ContinuousOn (fun q : ℝ × Ω => (p q.2).Ga q.1) S) :
    ContinuousOn (fun q : ℝ × Ω => c.multiplierPairing (f q.2) (p q.2) q.1 τ) S ∧
    ContinuousOn (fun q : ℝ × Ω => c.multiplierBulk (f q.2) (p q.2) q.1 τ) S := by
  unfold BallCoefficients.multiplierPairing BallCoefficients.operator
    BallCoefficients.multiplierBulk BallCoefficients.radialBulk BallCoefficients.temporalBulk
  constructor
  · exact ((ha.mul hU).add (hw.mul (hV.sub hF))).mul
      ((((hUr.add (hU.const_mul _)).sub (hUt.const_mul _)).add (hC.mul hL)).sub (hQ.mul hF))
  · apply ContinuousOn.add
    · exact (((((ha.const_mul _).sub (hda.div_const _)).mul (hU.pow 2)).add
        ((haC.div_const _).mul (hG.norm.pow 2))).add ((haQ.div_const _).mul (hF.pow 2))).sub
        ((hC.mul (hGa.inner hG)).mul hU)
    · have hprincipal := (((hw.mul (hU.pow 2)).add ((hdw.const_mul c.s).mul (hV.pow 2))).add
        ((((hw.const_mul (2 * c.B - 2 * c.s)).sub hdw).mul hU).mul hV)).add
        ((hw.mul hC).mul (hG.norm.pow 2))
      have hpotential := (((hdw.const_mul c.B).sub (hddw.div_const 2)).add
        (hw.mul hQ)).mul (hF.pow 2)
      exact (hprincipal.add hpotential).add ((hC.mul (hGw.inner hG)).mul (hF.sub hV))

/-- The actual ball pairing and bulk meet the product integrability premises
of the integrated multiplier identity. Taylor and coefficient bounds are
needed only on the center strip. The transverse probability measure may be
`outerTransverseMeasure`, with the temporal flow parameter fixed at zero. -/
theorem BallCoefficients.integrable_multiplier_pairing_and_bulk
    {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (c : BallCoefficients) (f : Ω → BallFields E) (p : Ω → BallWeights E)
    (τ : ℝ) {δ R K M : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδR : δ ≤ R) (hM : 0 ≤ M)
    (hC : ∀ r ∈ Ioc 0 δ, ‖c.C r‖ ≤ K / r ^ 2)
    (hQ : ∀ r ∈ Ioc 0 δ, ‖c.Q r‖ ≤ K / r ^ 2)
    (hF : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).F r τ‖ ≤ M * r)
    (hV : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).V r τ‖ ≤ M * r)
    (hG : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).G r τ‖ ≤ M * r)
    (hL : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).lap r τ‖ ≤ M * r)
    (hU : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).U r τ‖ ≤ M)
    (hUr : ∀ r ∈ Ioc 0 δ, ∀ z, ‖deriv (fun y => (f z).U y τ) r‖ ≤ M)
    (hUt : ∀ r ∈ Ioc 0 δ, ∀ z, ‖deriv ((f z).U r) τ‖ ≤ M)
    (hw : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(p z).w r‖ ≤ M)
    (hdw : ∀ r ∈ Ioc 0 δ, ∀ z, ‖deriv (p z).w r‖ ≤ M)
    (hddw : ∀ r ∈ Ioc 0 δ, ∀ z, ‖deriv (deriv (p z).w) r‖ ≤ M)
    (ha : ∀ r ∈ Ioc 0 δ, ∀ z, (p z).a =ᶠ[nhds r] fun _ => 0)
    (hGa : ∀ r ∈ Ioc 0 δ, ∀ z, (p z).Ga r = 0)
    (hGw : ∀ r ∈ Ioc 0 δ, ∀ z, (p z).Gw r = 0)
    (hp : ContinuousOn (fun q : ℝ × Ω => c.multiplierPairing (f q.2) (p q.2) q.1 τ)
      (Ioc 0 R ×ˢ univ))
    (hb : ContinuousOn (fun q : ℝ × Ω => c.multiplierBulk (f q.2) (p q.2) q.1 τ)
      (Ioc 0 R ×ˢ univ)) :
    let pairing := fun q : ℝ × Ω => c.multiplierPairing (f q.2) (p q.2) q.1 τ
    let bulk := fun q : ℝ × Ω => c.multiplierBulk (f q.2) (p q.2) q.1 τ
    let ν := (volume.restrict (Ioc 0 R)).prod μ
    ∃ Mp Mb, Integrable pairing ν ∧ Integrable bulk ν ∧
      (∫ q, ‖pairing q‖ ∂ν) ≤ Mp * R ∧ (∫ q, ‖bulk q‖ ∂ν) ≤ Mb * R := by
  have hbound (r : ℝ) (hr : r ∈ Ioc 0 δ) (z : Ω) :=
    c.norm_multiplier_pairing_and_bulk_le_near_center (f z) (p z) hr.1 (hr.2.trans hδ₁) hM
      (hC r hr) (hQ r hr) (hF r hr z) (hV r hr z) (hG r hr z) (hL r hr z) (hU r hr z)
      (hUr r hr z) (hUt r hr z) (hw r hr z) (hdw r hr z) (hddw r hr z)
      (ha r hr z) (hGa r hr z) (hGw r hr z)
  obtain ⟨Mp, hip, hnormp⟩ := exists_integrable_ball_strip_and_integral_norm_le (μ := μ)
    hδ hδR hp (fun r hr z => (hbound r hr z).1)
  obtain ⟨Mb, hib, hnormb⟩ := exists_integrable_ball_strip_and_integral_norm_le (μ := μ)
    hδ hδR hb (fun r hr z => (hbound r hr z).2)
  exact ⟨Mp, Mb, hip, hib, hnormp, hnormb⟩

/-- Integrability on the product strip gives the interval integrability of
the transverse mean used in the ball identity. Fubini also identifies the
absolute integral of the density with the iterated absolute integral. -/
theorem intervalIntegrable_ball_transverse_mean
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : ℝ × Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : Integrable g ((volume.restrict (Ioc 0 R)).prod μ)) :
    IntervalIntegrable (fun r => ∫ z, g (r, z) ∂μ) volume 0 R ∧
    (∫ r in 0..R, ∫ z, ‖g (r, z)‖ ∂μ) =
      ∫ q, ‖g q‖ ∂((volume.restrict (Ioc 0 R)).prod μ) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hg.integral_prod_left, ?_⟩
  rw [intervalIntegral.integral_of_le hR]
  exact (integral_prod _ hg.norm).symm

end NLW
