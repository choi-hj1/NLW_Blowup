module

public import NLW.Acoustic.GraphOuterConeMargin
import NLW.Acoustic.SeedSegment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Timelike margins from the interior and outer phase estimates -/

public section

open ContinuousLinearMap Filter InnerProductSpace Metric Set
open scoped RealInnerProductSpace Topology

namespace NLW

/-- The spatial hyperboloid coordinate `x = sinh ξ • ω` in terms of the
similarity coordinate `y = tanh ξ • ω`. It is regular at the axis. -/
@[expose] noncomputable def similarityToHyperboloid (y : Space) : Space :=
  (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y

/-- The graph displacement in similarity variables obtained from the interior graph. -/
@[expose] noncomputable def interiorSimilarityGraph (g : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  g (z.1, similarityToHyperboloid z.2) + Real.log (1 - ‖z.2‖ ^ 2) / 2

/-- A Euclidean representation of the hyperbolic dual norm in spatial
hyperboloid coordinates. The inverse spatial metric is `I + x xᵀ`. -/
@[expose] noncomputable def hyperboloidDualVector (x f : Space) : WithLp 2 (Space × ℝ) :=
  WithLp.toLp 2 (f, ⟪f, x⟫)

/-- The squared hyperbolic dual norm in spatial hyperboloid coordinates. -/
theorem norm_hyperboloidDualVector_sq (x f : Space) :
    ‖hyperboloidDualVector x f‖ ^ 2 = ‖f‖ ^ 2 + ⟪f, x⟫ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [hyperboloidDualVector, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]

private theorem interiorSimilarityGraph_gradient {g : ℝ × Space → ℝ} {a : ℝ} {y : Space}
    (hy : ‖y‖ < 1) (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y)) :
    let s := 1 - ‖y‖ ^ 2
    let d := Real.sqrt s
    let f := gradient (fun x => g (a, x)) (similarityToHyperboloid y)
    let N := (1 - ⟪f, similarityToHyperboloid y⟫) / s
    gradient (fun u => interiorSimilarityGraph g (a, u)) y = d⁻¹ • f - N • y := by
  intro s d f N
  have hs : 0 < s := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg y) zero_le_one).2 hy |>.trans_le (by norm_num))
  have hd : 0 < d := Real.sqrt_pos.2 hs
  have hd2 : d ^ 2 = s := Real.sq_sqrt hs.le
  have hsder := (hasFDerivAt_const (1 : ℝ) y).sub (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hdder := hsder.sqrt hs.ne'
  have hider := (hasDerivAt_inv hd.ne').comp_hasFDerivAt y hdder
  have hx := hider.smul (hasFDerivAt_id y)
  change HasFDerivAt similarityToHyperboloid _ y at hx
  have hslice := hg.hasFDerivAt.comp (similarityToHyperboloid y)
    ((hasFDerivAt_const a (similarityToHyperboloid y)).prodMk (hasFDerivAt_id _))
  have hlog := ((Real.hasDerivAt_log hs.ne').comp_hasFDerivAt y hsder).mul_const (2 : ℝ)⁻¹
  have h := (hslice.comp y hx).add hlog
  change HasFDerivAt (fun u => interiorSimilarityGraph g (a, u)) _ y at h
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, h.fderiv, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have heval (w : Space) :
      fderiv ℝ g (a, similarityToHyperboloid y) (0, w) = ⟪f, w⟫ := by
    change HasFDerivAt (fun u => g (a, u)) _ (similarityToHyperboloid y) at hslice
    rw [inner_gradient_left, hslice.fderiv]
    rfl
  simp only [add_apply, comp_apply, ContinuousLinearMap.prod_apply, smulRight_apply, sub_apply, zero_apply,
    smul_apply, id_apply, innerSL_apply_apply, smul_eq_mul, two_smul]
  change fderiv ℝ g (a, similarityToHyperboloid y)
    (0, d⁻¹ • v + (-(d ^ 2)⁻¹ * ((1 / (2 * d)) * (0 - (⟪y, v⟫ + ⟪y, v⟫)))) • y) +
    (2 : ℝ)⁻¹ * (s⁻¹ * (0 - (⟪y, v⟫ + ⟪y, v⟫))) = d⁻¹ * ⟪f, v⟫ - N * ⟪y, v⟫
  rw [heval, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change _ = _ - ((1 - ⟪f, d⁻¹ • y⟫) / s) * _
  rw [real_inner_smul_right, ← hd2]
  field_simp [hd.ne']
  ring

/-- The interior graph slope uses the phase partial at fixed hyperboloid point. -/
theorem phaseGraphSlope_one_interiorSimilarityGraph {g : ℝ × Space → ℝ} {a : ℝ} {y : Space}
    (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y))
    (hψ : DifferentiableAt ℝ (interiorSimilarityGraph g) (a, y)) :
    phaseGraphSlope 1 (interiorSimilarityGraph g) (a, y) =
      phaseGraphSlope 1 g (a, similarityToHyperboloid y) := by
  rw [phaseGraphSlope_one_eq_one_add_deriv hψ, phaseGraphSlope_one_eq_one_add_deriv hg]
  have hs := hg.hasFDerivAt.comp a ((hasFDerivAt_id a).prodMk
    (hasFDerivAt_const (similarityToHyperboloid y) a))
  change HasFDerivAt (fun u => g (u, similarityToHyperboloid y)) _ a at hs
  have h := hs.add (hasFDerivAt_const (Real.log (1 - ‖y‖ ^ 2) / 2) a)
  change HasFDerivAt (fun u => interiorSimilarityGraph g (u, y)) _ a at h
  rw [h.hasDerivAt.deriv, hs.hasDerivAt.deriv]
  simp

/-- In the interior chart the physical time numerator and Lorentz square are
the corresponding hyperboloid expressions divided by `1 - ‖y‖ ^ 2`. -/
theorem interiorSimilarityGraph_numerator_radicand {g : ℝ × Space → ℝ} {a : ℝ} {y : Space}
    (hy : ‖y‖ < 1) (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y)) :
    let x := similarityToHyperboloid y
    let f := gradient (fun u => g (a, u)) x
    let p := gradient (fun u => interiorSimilarityGraph g (a, u)) y
    1 - ⟪p, y⟫ = (1 - ⟪f, x⟫) / (1 - ‖y‖ ^ 2) ∧
      physicalGraphRadicand (interiorSimilarityGraph g) (a, y) =
        (1 - ‖hyperboloidDualVector x f‖ ^ 2) / (1 - ‖y‖ ^ 2) := by
  intro x f p
  let s := 1 - ‖y‖ ^ 2
  let d := Real.sqrt s
  let b := ⟪f, x⟫
  let N := (1 - b) / s
  have hs : 0 < s := by
    have hr := (sq_lt_sq₀ (norm_nonneg y) zero_le_one).2 hy
    dsimp [s]
    linarith only [hr]
  have hd : 0 < d := Real.sqrt_pos.2 hs
  have hd2 : d ^ 2 = s := Real.sq_sqrt hs.le
  have hp : p = d⁻¹ • f - N • y := interiorSimilarityGraph_gradient hy hg
  have hb : d⁻¹ * ⟪f, y⟫ = b := by
    change _ = ⟪f, d⁻¹ • y⟫
    rw [real_inner_smul_right]
  have hN : 1 - ⟪p, y⟫ = N := by
    rw [hp, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hb]
    have hNs : N * s = 1 - b := div_mul_cancel₀ _ hs.ne'
    dsimp [s] at hNs
    linarith only [hNs]
  refine ⟨hN, ?_⟩
  change (1 - ⟪p, y⟫) ^ 2 - ‖p‖ ^ 2 = _
  rw [hN, hp, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, inv_pow, hd2, norm_hyperboloidDualVector_sq]
  change N ^ 2 - (s⁻¹ * ‖f‖ ^ 2 - 2 * (d⁻¹ * (N * ⟪f, y⟫)) + N ^ 2 * ‖y‖ ^ 2) =
    (1 - (‖f‖ ^ 2 + b ^ 2)) / s
  rw [show d⁻¹ * (N * ⟪f, y⟫) = N * b by rw [← hb]; ring]
  have hs' : ‖y‖ ^ 2 = 1 - s := by dsimp [s]; ring
  rw [hs']
  dsimp only [N, b]
  field_simp [hs.ne']
  ring

/-- A uniform hyperbolic spacelike factor `W ≥ W₀` gives the physical
timelike gap `W₀ / 4`, including at the center. -/
theorem interiorSimilarityGraph_gap {g : ℝ × Space → ℝ} {a W₀ : ℝ} {y : Space}
    (hy : ‖y‖ < 1) (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y))
    (hW₀ : 0 < W₀)
    (hW : let x := similarityToHyperboloid y
      W₀ ≤ 1 - ‖hyperboloidDualVector x (gradient (fun u => g (a, u)) x)‖ ^ 2) :
    let p := gradient (fun u => interiorSimilarityGraph g (a, u)) y
    ‖p‖ + W₀ / 4 ≤ 1 - ⟪p, y⟫ := by
  intro p
  let x := similarityToHyperboloid y
  let f := gradient (fun u => g (a, u)) x
  let s := 1 - ‖y‖ ^ 2
  let b := ⟪f, x⟫
  let N := 1 - ⟪p, y⟫
  have hs : 0 < s := by
    have hr := (sq_lt_sq₀ (norm_nonneg y) zero_le_one).2 hy
    dsimp [s]
    linarith only [hr]
  obtain ⟨hN, hrad⟩ := interiorSimilarityGraph_numerator_radicand hy hg
  change N = (1 - b) / s at hN
  change N ^ 2 - ‖p‖ ^ 2 = (1 - ‖hyperboloidDualVector x f‖ ^ 2) / s at hrad
  change W₀ ≤ 1 - ‖hyperboloidDualVector x f‖ ^ 2 at hW
  rw [norm_hyperboloidDualVector_sq] at hW
  have hb : |b| < 1 := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).1 (by
    rw [sq_abs]
    nlinarith only [hW₀, hW, sq_nonneg ‖f‖])
  obtain ⟨hbl, hbu⟩ := abs_lt.mp hb
  have hNpos : 0 < N := by rw [hN]; exact div_pos (sub_pos.mpr hbu) hs
  have hNs : N * s = 1 - b := by rw [hN, div_mul_cancel₀ _ hs.ne']
  have hradLower : W₀ / s ≤ N ^ 2 - ‖p‖ ^ 2 := by
    rw [hrad, norm_hyperboloidDualVector_sq]
    exact div_le_div_of_nonneg_right hW hs.le
  have hpN : ‖p‖ < N := (sq_lt_sq₀ (norm_nonneg _) hNpos.le).1 (by
    linarith only [div_pos hW₀ hs, hradLower])
  have hsum : (N + ‖p‖) * s ≤ 4 := by
    have hple := mul_le_mul_of_nonneg_right hpN.le hs.le
    linarith only [hple, hNs, hbl]
  have hgap := (div_le_iff₀ hs).1 hradLower
  have hfactor : (N ^ 2 - ‖p‖ ^ 2) * s = (N - ‖p‖) * ((N + ‖p‖) * s) := by ring
  rw [hfactor] at hgap
  have h := hgap.trans (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hpN.le))
  change ‖p‖ + W₀ / 4 ≤ N
  linarith only [h]


/-- The radial spacelike factor controls an interior correction of size
`α * ε / 2` in the hyperbolic first derivative norm. -/
theorem hyperboloid_spacelike_lower_of_radial {α ε B c : ℝ} {x f v : Space}
    (hα : 0 < α) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hrad : c * α ≤ 1 - ‖hyperboloidDualVector x f‖ ^ 2)
    (hpert : ‖hyperboloidDualVector x v‖ ≤ B)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1) :
    c * α / 2 ≤ 1 - ‖hyperboloidDualVector x (f + (α * ε / 2) • v)‖ ^ 2 := by
  let t := α * ε / 2
  obtain ⟨_, hbudgetSpace⟩ := seed_segment_budgets_of_radial (W₀ := c * α) hα.le hε hB le_rfl hsmall
    (le_min hbudget (hbudget.trans (by norm_num : (1 : ℝ) ≤ 2)))
  have hf : ‖hyperboloidDualVector x f‖ ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by
      nlinarith only [hrad, (mul_pos hc hα).le])
  have hadd : hyperboloidDualVector x (f + t • v) =
      hyperboloidDualVector x f + t • hyperboloidDualVector x v := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · rfl
    · change ⟪f + t • v, x⟫ = ⟪f, x⟫ + t * ⟪v, x⟫
      rw [inner_add_left, real_inner_smul_left]
  have htB : 0 ≤ |t| * B := mul_nonneg (abs_nonneg _) hB
  have hnorm : ‖hyperboloidDualVector x (f + t • v)‖ ≤ ‖hyperboloidDualVector x f‖ + |t| * B := by
    rw [hadd]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hpert (abs_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcross := mul_le_mul_of_nonneg_right hf htB
  change 2 * (|t| * B) + (|t| * B) ^ 2 ≤ c * α / 2 at hbudgetSpace
  change c * α / 2 ≤ 1 - ‖hyperboloidDualVector x (f + t • v)‖ ^ 2
  nlinarith only [hsq, hcross, hrad, hbudgetSpace]

/-- At a point of the interior, radial and correction bounds give both the
physical timelike margin and the two-sided phase-slope bound. -/
theorem interiorSimilarityGraph_gap_slope_of_radial
    {α ε B c a : ℝ} {y : Space} {gb : Space → ℝ} {v : ℝ × Space → ℝ}
    (hy : ‖y‖ < 1) (hα : 0 < α) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hb : DifferentiableAt ℝ gb (similarityToHyperboloid y))
    (hv : DifferentiableAt ℝ v (a, similarityToHyperboloid y))
    (hrad : let x := similarityToHyperboloid y
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2)
    (hspace : let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun u => v (a, u)) x)‖ ≤ B)
    (htime : |fderiv ℝ v (a, similarityToHyperboloid y) (1, 0)| ≤ B)
    (hψ : DifferentiableAt ℝ (interiorSimilarityGraph
      (fun z => gb z.2 + (α * ε / 2) * v z)) (a, y)) :
    let ψ := interiorSimilarityGraph (fun z => gb z.2 + (α * ε / 2) * v z)
    let p := gradient (fun u => ψ (a, u)) y
    (‖p‖ + c * α / 8 ≤ 1 - ⟪p, y⟫) ∧
      1 / 2 ≤ phaseGraphSlope 1 ψ (a, y) ∧ phaseGraphSlope 1 ψ (a, y) ≤ 3 / 2 := by
  intro ψ p
  let x := similarityToHyperboloid y
  let t := α * ε / 2
  let g : ℝ × Space → ℝ := fun z => gb z.2 + t * v z
  have hgb := hb.hasFDerivAt.comp (a, x) hasFDerivAt_snd
  have hg := hgb.add (hv.hasFDerivAt.const_mul t)
  have hslice := hv.hasFDerivAt.comp x ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
  have hgrad : gradient (fun u => g (a, u)) x =
      gradient gb x + t • gradient (fun u => v (a, u)) x := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left, inner_add_left, real_inner_smul_left, inner_gradient_left,
      inner_gradient_left]
    have hs := hb.hasFDerivAt.add (hslice.const_mul t)
    change HasFDerivAt (fun u => g (a, u)) _ x at hs
    change HasFDerivAt (fun u => v (a, u)) _ x at hslice
    rw [hs.fderiv, hslice.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rfl
  have hW : c * α / 2 ≤ 1 - ‖hyperboloidDualVector x (gradient (fun u => g (a, u)) x)‖ ^ 2 := by
    rw [hgrad]
    exact hyperboloid_spacelike_lower_of_radial hα hε hB hc hrad hspace hsmall hbudget
  have hg' : DifferentiableAt ℝ g (a, x) := hg.differentiableAt
  refine ⟨?_, ?_⟩
  · have h := interiorSimilarityGraph_gap hy hg' (by positivity : 0 < c * α / 2) hW
    change ‖p‖ + (c * α / 2) / 4 ≤ 1 - ⟪p, y⟫ at h
    simpa only [div_div, show (2 : ℝ) * 4 = 8 by norm_num] using h
  · change _ ≤ phaseGraphSlope 1 (interiorSimilarityGraph g) (a, y) ∧ _
    have heq : phaseGraphSlope 1 (interiorSimilarityGraph g) (a, y) =
        1 + t * fderiv ℝ v (a, x) (1, 0) := by
      rw [phaseGraphSlope_one_interiorSimilarityGraph hg' hψ, phaseGraphSlope]
      change HasFDerivAt g _ (a, x) at hg
      rw [hg.fderiv]
      simp only [one_mul, add_apply, comp_apply, coe_snd', map_zero, zero_add,
        smul_apply, smul_eq_mul]
      rfl
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hprod : |t * fderiv ℝ v (a, x) (1, 0)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left htime ht).trans (by
        dsimp [t]
        linarith only [hbudget])
    change _ ≤ phaseGraphSlope 1 (interiorSimilarityGraph g) (a, y) ∧
      phaseGraphSlope 1 (interiorSimilarityGraph g) (a, y) ≤ _
    rw [heq]
    obtain ⟨hl, hu⟩ := abs_le.mp hprod
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- The bounds on the radial coefficient and the angular and phase derivatives
give quantitative lower bounds on the outer numerator and graph slope. -/
theorem phaseGraphMetricNumerator_slope_of_bounds
    {α L K m M A a κ : ℝ} {G : ℝ × ℝ × Space → ℝ} {ang : UnitSphere}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 ≤ K) (hαLK : α * L * K ≤ 1 / 2)
    (hαL : α * L < 1) (hm : 0 < m)
    (hκ : κ ≤ K)
    (hlo : m ≤ phaseGraphRadial G (a, κ, (ang : Space)))
    (hhi : phaseGraphRadial G (a, κ, (ang : Space)) ≤ M)
    (hangle : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang‖ ≤ A)
    (htime : α * |fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hsmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) :
    m ≤ phaseGraphMetricNumerator α L G a κ ang ∧
      1 / 2 ≤ phaseGraphSlope α G (a, κ, (ang : Space)) ∧
      phaseGraphSlope α G (a, κ, (ang : Space)) ≤ 3 / 2 := by
  let R := phaseGraphRadial G (a, κ, (ang : Space))
  let V := ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang‖
  have hd : 1 / 2 ≤ 1 - α * L * κ := by
    have h := mul_le_mul_of_nonneg_left hκ (mul_pos hα hL).le
    linarith only [h, hαLK]
  have hcoef : nullAngularCoefficient (α * L) κ ≤ 4 := by
    rw [nullAngularCoefficient]
    apply (div_le_iff₀ (by positivity : 0 < (1 - α * L * κ) ^ 2)).2
    have h₁ := (sq_le_sq₀ (sub_pos.mpr hαL).le zero_le_one).2
      (sub_le_self 1 (mul_pos hα hL).le)
    have h₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [hd])).2 hd
    linarith only [h₁, h₂]
  have hR : κ * R ^ 2 ≤ K * M ^ 2 :=
    (mul_le_mul_of_nonneg_right hκ (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hm.le.trans hlo) hhi 2) hK)
  have hV : nullAngularCoefficient (α * L) κ * V ^ 2 ≤ 4 * A ^ 2 :=
    mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) hangle 2) (sq_nonneg _) (by norm_num)
  have hcost := mul_le_mul_of_nonneg_left (add_le_add hR hV) hα.le
  have ht : |α * fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2 := by
    rwa [abs_mul, abs_of_nonneg hα.le]
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  refine ⟨?_, ?_, ?_⟩
  · change m ≤ 2 * R - α * κ * R ^ 2 - α * nullAngularCoefficient (α * L) κ * V ^ 2
    change m ≤ R at hlo
    linarith only [hcost, hsmall, hlo]
  · change _ ≤ 1 + α * fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0)
    linarith only [htl]
  · change 1 + α * fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0) ≤ _
    linarith only [htu]


/-- The similarity radius of the interface with null coordinate `K`. -/
@[expose] noncomputable def interiorSimilarityRadius (α L K : ℝ) : ℝ :=
  (1 - α * L * K) / (1 + α * L * K)

/-- The similarity radius of the outer endpoint at null coordinate `-1/4`. -/
@[expose] noncomputable def fullConeSimilarityRadius (α L : ℝ) : ℝ :=
  (1 + α * L / 4) / (1 - α * L / 4)

/-- The outer endpoint at null coordinate `-1/4` is strictly beyond the light cone. -/
theorem one_lt_fullConeSimilarityRadius {α L : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) :
    1 < fullConeSimilarityRadius α L := by
  have hd : 0 < 1 - α * L / 4 := by linarith only [hαL]
  rw [fullConeSimilarityRadius, lt_div_iff₀ hd]
  linarith only [mul_pos hα hL]

private theorem null_mem_of_similarity_radii {α L K r : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hlo : interiorSimilarityRadius α L K ≤ r)
    (hhi : r ≤ fullConeSimilarityRadius α L) :
    (nullPlaneCoords (α * L) 1 r).2 ∈ Icc (-(1 / 4 : ℝ)) K := by
  have hd : 0 < α * L * (1 + r) := by positivity
  have hdc : 0 < 1 + α * L * K := by positivity
  have hdo : 0 < 1 - α * L / 4 := by linarith only [hαL]
  rw [interiorSimilarityRadius, div_le_iff₀ hdc] at hlo
  rw [fullConeSimilarityRadius, le_div_iff₀ hdo] at hhi
  change -(1 / 4 : ℝ) ≤ (1 - r) / (α * L * (1 + r)) ∧
    (1 - r) / (α * L * (1 + r)) ≤ K
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

/-- On the full cylinder through the light cone, the radial first derivative
budget in the regular interior chart and the phase bounds on the outer
profile give the gap and slope data for physical Cauchy closure. The graph
representations agree locally with the same graph on their respective parts,
so the closed interior side includes the interface and the central axis. -/
theorem graph_full_cone_margin_of_phase_bounds
    {a₀ α L K ε B c m M A : ℝ} {ψ v : ℝ × Space → ℝ} {gb : Space → ℝ}
    {G : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1)
    (hK : 0 < K) (hαLK : α * L * K ≤ 1 / 2)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m)
    (houterSmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m)
    (hM : 0 ≤ M)
    (hψ : ∀ z ∈ Ioi a₀ ×ˢ ball (0 : Space) (fullConeSimilarityRadius α L),
      DifferentiableAt ℝ ψ z)
    (hinterior : ∀ a > a₀, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ v (a, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u => v (a, u)) x)‖ ≤ B ∧
      |fderiv ℝ v (a, x) (1, 0)| ≤ B ∧
      ψ =ᶠ[𝓝 (a, y)] interiorSimilarityGraph (fun z => gb z.2 + (α * ε / 2) * v z))
    (hmatch : ∀ a > a₀, ∀ y : Space,
      interiorSimilarityRadius α L K < ‖y‖ → ‖y‖ < fullConeSimilarityRadius α L →
      ψ =ᶠ[𝓝 (a, y)] outerSimilarityGraph α L G)
    (houter : ∀ a > a₀, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      DifferentiableAt ℝ G (a, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (a, κ, (ang : Space)) ∧
      phaseGraphRadial G (a, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2) :
    let R := fullConeSimilarityRadius α L
    let η := min (c * α / 8) (m / (L * (1 + R) ^ 2 * (2 * (1 + M / L))))
    1 < R ∧ 0 < η ∧ ∀ z ∈ Ioi a₀ ×ˢ ball (0 : Space) R,
      (let p := gradient (fun u => ψ (z.1, u)) z.2
       ‖p‖ + η ≤ 1 - ⟪p, z.2⟫) ∧
      1 / 2 ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ 3 / 2 := by
  intro R η
  let r := interiorSimilarityRadius α L K
  let Ω : Set (ℝ × Space) := {z | a₀ < z.1 ∧ r < ‖z.2‖ ∧ ‖z.2‖ < R}
  have hR : 1 < R := one_lt_fullConeSimilarityRadius hα hL hαL
  have hr : 0 ≤ r := by
    unfold r interiorSimilarityRadius
    exact div_nonneg (by linarith only [hαLK]) (by positivity)
  have hr₁ : r < 1 := by
    unfold r interiorSimilarityRadius
    rw [div_lt_iff₀ (by positivity : 0 < 1 + α * L * K)]
    linarith only [mul_pos (mul_pos hα hL) hK]
  have hchart (z : ℝ × Space) (hz : z ∈ Ω) :=
    houter z.1 hz.1 (nullPlaneCoords (α * L) 1 ‖z.2‖).2
      (null_mem_of_similarity_radii hα hL hαL hK.le (norm_nonneg _) hz.2.1.le hz.2.2.le)
      (sphereNormalize z.2)
  have houterBounds (z : ℝ × Space) (hz : z ∈ Ω) :=
    phaseGraphMetricNumerator_slope_of_bounds hα hL hK.le hαLK hαL hm
      (null_mem_of_similarity_radii hα hL hαL hK.le (norm_nonneg _) hz.2.1.le hz.2.2.le).2
      (hchart z hz).2.1 (hchart z hz).2.2.1 (hchart z hz).2.2.2.1
      (hchart z hz).2.2.2.2 houterSmall
  have hspace (z : ℝ × Space) (hz : z ∈ Ω) : z.2 ≠ 0 ∧ ‖z.2‖ ≤ R :=
    ⟨norm_pos_iff.mp (hr.trans_lt hz.2.1), hz.2.2.le⟩
  have hG (z : ℝ × Space) (hz : z ∈ Ω) :=
    (hchart z hz).1
  obtain ⟨hηouter, hgapOuter⟩ := outerSimilarityGraph_uniform_gap_of_eventuallyEq
    hα hL hαL (one_pos.trans hR).le hM hm hspace hG
    (fun z hz => ⟨hm.trans_le (hchart z hz).2.1, (hchart z hz).2.2.1, (houterBounds z hz).1⟩)
    (fun z hz => hmatch z.1 hz.1 z.2 hz.2.1 hz.2.2)
  refine ⟨hR, lt_min (by positivity) hηouter, ?_⟩
  rintro ⟨a, y⟩ hz
  have ha : a₀ < a := hz.1
  have hy : ‖y‖ < R := by simpa only [mem_ball_zero_iff] using hz.2
  by_cases hyr : ‖y‖ ≤ r
  · obtain ⟨hb, hv, hrad, hspace', htime, heq⟩ := hinterior a ha y hyr
    have hψ' := (heq.differentiableAt_iff).mp (hψ (a, y) hz)
    obtain ⟨hgap, hslope⟩ := interiorSimilarityGraph_gap_slope_of_radial
      (hyr.trans_lt hr₁) hα hε hB hc hsmall hbudget hb hv hrad hspace' htime hψ'
    have hs : (fun u => ψ (a, u)) =ᶠ[𝓝 y]
        (fun u => interiorSimilarityGraph (fun z => gb z.2 + (α * ε / 2) * v z) (a, u)) :=
      heq.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt (x := y))
    have hsl : phaseGraphSlope 1 ψ (a, y) =
        phaseGraphSlope 1 (interiorSimilarityGraph (fun z => gb z.2 + (α * ε / 2) * v z)) (a, y) := by
      unfold phaseGraphSlope
      rw [heq.fderiv_eq]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hs.gradient_eq]
      exact (add_le_add_right (min_le_left _ _) _).trans hgap
    · rw [hsl]
      exact hslope
  · have ho : (a, y) ∈ Ω := ⟨ha, lt_of_not_ge hyr, hy⟩
    have hsl : phaseGraphSlope 1 ψ (a, y) =
        phaseGraphSlope 1 (outerSimilarityGraph α L G) (a, y) := by
      unfold phaseGraphSlope
      rw [(hmatch a ha y ho.2.1 hy).fderiv_eq]
    refine ⟨(add_le_add_right (min_le_right _ _) _).trans (hgapOuter (a, y) ho), ?_⟩
    rw [hsl, phaseGraphSlope_one_outerSimilarityGraph (hspace (a, y) ho).1
      (mul_ne_zero hα.ne' hL.ne') (hG (a, y) ho)]
    exact (houterBounds (a, y) ho).2

end NLW
