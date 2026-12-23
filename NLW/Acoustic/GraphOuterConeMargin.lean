module

public import NLW.Acoustic.PhaseGraphMetric
public import NLW.Acoustic.PhysicalGraphMetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The timelike margin of the outer similarity graph -/

public section

open ContinuousLinearMap Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace NLW

/-- The outer graph in similarity coordinates, using the regular null coordinate at unit scale. -/
@[expose] noncomputable def outerSimilarityGraph (α L : ℝ) (G : ℝ × ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  α * G (z.1, (nullPlaneCoords (α * L) 1 ‖z.2‖).2, (sphereNormalize z.2 : Space)) +
    Real.log (1 + ‖z.2‖)

/-- Radial differentiation of the regular null coordinate at unit scale. -/
theorem hasDerivAt_nullPlaneCoords_snd_unit {lam r : ℝ}
    (hlam : lam ≠ 0) (hr : 1 + r ≠ 0) :
    HasDerivAt (fun u => (nullPlaneCoords lam 1 u).2)
      (-2 / (lam * (1 + r) ^ 2)) r := by
  have hnum := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)
  have hden := ((hasDerivAt_id' r).const_add 1).const_mul lam
  have h := hnum.div hden (mul_ne_zero hlam hr)
  change HasDerivAt (fun u => (nullPlaneCoords lam 1 u).2) _ r at h
  convert h using 1
  change -2 / (lam * (1 + r) ^ 2) =
    ((0 - 1) * (lam * (1 + r)) - (1 - r) * (lam * 1)) / (lam * (1 + r)) ^ 2
  field_simp [hlam, hr]
  ring

private theorem outerSimilarityGraph_differential {α L J a : ℝ} {y : Space}
    {G : ℝ × ℝ × Space → ℝ} (hy : y ≠ 0) (hlam : α * L ≠ 0) (hJ : J ≠ 0)
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    DifferentiableAt ℝ (outerSimilarityGraph α L G) (a, y) ∧
      ∀ v : ℝ × Space,
        fderiv ℝ (outerSimilarityGraph α L G) (a, y) v =
          α * (v.1 * fderiv ℝ G (a, κ, (sphereNormalize y : Space)) (1, 0, 0) +
            (-2 / (α * L * (1 + ‖y‖) ^ 2)) *
              ⟪(sphereNormalize y : Space), v.2⟫ *
                fderiv ℝ G (a, κ, (sphereNormalize y : Space)) (0, 1, 0) +
            (J / ‖y‖) * ⟪phaseGraphAngularGradient J G a κ (sphereNormalize y), v.2⟫) +
          (1 + ‖y‖)⁻¹ * ⟪(sphereNormalize y : Space), v.2⟫ := by
  let z : ℝ × Space := (a, y)
  let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
  let q : ℝ × ℝ × Space := (a, κ, y)
  let F : ℝ × ℝ × Space → ℝ :=
    fun p => G (p.1, p.2.1, (sphereNormalize p.2.2 : Space))
  have hF : DifferentiableAt ℝ F q := by
    have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
    have hang := (hasFDerivAt_sphereNormalize hy).comp q (hasFDerivAt_snd.comp q hsnd)
    exact (hG.hasFDerivAt.comp q (hasFDerivAt_fst.prodMk
      ((hasFDerivAt_fst.comp q hsnd).prodMk hang))).differentiableAt
  have hnorm := (hasFDerivAt_norm_eq_innerSL_sphereNormalize hy).comp z hasFDerivAt_snd
  have hpos : 0 < 1 + ‖y‖ := by positivity
  have hκ := (hasDerivAt_nullPlaneCoords_snd_unit hlam hpos.ne').comp_hasFDerivAt z hnorm
  have hlog := (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt z (hnorm.const_add 1)
  have harg := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (hκ.prodMk hasFDerivAt_snd)
  have hψ := ((hF.hasFDerivAt.comp z harg).const_mul α).add hlog
  change HasFDerivAt (outerSimilarityGraph α L G) _ z at hψ
  refine ⟨hψ.differentiableAt, fun v => ?_⟩
  rw [hψ.fderiv]
  let b := (-2 / (α * L * (1 + ‖y‖) ^ 2)) * ⟪(sphereNormalize y : Space), v.2⟫
  change α * fderiv ℝ F q (v.1, b, v.2) + (1 + ‖y‖)⁻¹ * ⟪(sphereNormalize y : Space), v.2⟫ = _
  have hsplit : (v.1, b, v.2) =
      v.1 • ((1, 0, 0) : ℝ × ℝ × Space) + b • ((0, 1, 0) : ℝ × ℝ × Space) +
        (0, 0, v.2) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_zero, mul_one, mul_zero,
      add_zero, zero_add]
  rw [hsplit, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    fderiv_phase_graph_normalized_angular_apply hy hJ hG v.2]
  have ha : fderiv ℝ F q (1, 0, 0) =
      fderiv ℝ G (a, κ, (sphereNormalize y : Space)) (1, 0, 0) := by
    rw [fderiv_phase_graph_sphereNormalize_apply hy hG]
    simp only [map_zero, κ]
  have hk : fderiv ℝ F q (0, 1, 0) =
      fderiv ℝ G (a, κ, (sphereNormalize y : Space)) (0, 1, 0) := by
    rw [fderiv_phase_graph_sphereNormalize_apply hy hG]
    simp only [map_zero, κ]
  rw [ha, hk]

/-- In similarity coordinates the phase slope is one plus the scaled phase partial of the profile. -/
theorem phaseGraphSlope_one_outerSimilarityGraph {α L a : ℝ} {y : Space}
    {G : ℝ × ℝ × Space → ℝ} (hy : y ≠ 0) (hlam : α * L ≠ 0)
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))) :
    phaseGraphSlope 1 (outerSimilarityGraph α L G) (a, y) =
      phaseGraphSlope α G
        (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)) := by
  have hd := (outerSimilarityGraph_differential hy hlam one_ne_zero hG).2 (1, 0)
  simp only [phaseGraphSlope, one_mul, inner_zero_right, mul_zero, zero_mul, add_zero] at hd ⊢
  rw [hd]
  rfl

/-- The spatial gradient splits into its radial component and the rescaled
angular gradient of the outer profile. -/
theorem gradient_outerSimilarityGraph {α L J a : ℝ} {y : Space}
    {G : ℝ × ℝ × Space → ℝ} (hy : y ≠ 0) (hα : α ≠ 0) (hL : L ≠ 0) (hJ : J ≠ 0)
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let R := phaseGraphRadial G (a, κ, (sphereNormalize y : Space))
    gradient (fun u => outerSimilarityGraph α L G (a, u)) y =
      ((1 + ‖y‖)⁻¹ - R / (L * (1 + ‖y‖) ^ 2)) • (sphereNormalize y : Space) +
        (α * (J / ‖y‖)) • phaseGraphAngularGradient J G a κ (sphereNormalize y) := by
  dsimp only
  obtain ⟨hdiff, hd⟩ := outerSimilarityGraph_differential hy (mul_ne_zero hα hL) hJ hG
  have hs := hdiff.hasFDerivAt.comp y
    ((hasFDerivAt_const a y).prodMk (hasFDerivAt_id y))
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change fderiv ℝ (outerSimilarityGraph α L G ∘ Prod.mk a) y v = _
  rw [hs.fderiv]
  change fderiv ℝ (outerSimilarityGraph α L G) (a, y) (0, v) = _
  rw [hd]
  simp only [zero_mul, zero_add, phaseGraphRadial]
  have hs₀ : 1 + ‖y‖ ≠ 0 := by positivity
  field_simp [hα, hL, hs₀]
  ring

private theorem inner_phaseGraphAngularGradient_radial (J : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (a κ : ℝ) (ang : UnitSphere) :
    ⟪phaseGraphAngularGradient J G a κ ang, (ang : Space)⟫ = 0 := by
  rw [phaseGraphAngularGradient, sphericalGradientAtRadius, real_inner_smul_left,
    inner_sphericalGradientAt_self, mul_zero]

/-- The physical time numerator in the outer chart has a positive radial correction
when the radial graph coefficient is positive. -/
theorem one_sub_inner_gradient_outerSimilarityGraph {α L a : ℝ} {y : Space}
    {G : ℝ × ℝ × Space → ℝ} (hy : y ≠ 0) (hα : α ≠ 0) (hL : L ≠ 0)
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let R := phaseGraphRadial G (a, κ, (sphereNormalize y : Space))
    1 - ⟪gradient (fun u => outerSimilarityGraph α L G (a, u)) y, y⟫ =
      1 / (1 + ‖y‖) + ‖y‖ * R / (L * (1 + ‖y‖) ^ 2) := by
  dsimp only
  have hy' : ‖y‖ • (sphereNormalize y : Space) = y := by
    rw [coe_sphereNormalize_of_ne_zero hy, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  have hpair (v : Space) : ⟪v, y⟫ = ‖y‖ * ⟪v, (sphereNormalize y : Space)⟫ := by
    rw [← real_inner_smul_right, hy']
  rw [hpair, gradient_outerSimilarityGraph hy hα hL one_ne_zero hG]
  simp only [inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_sphereNormalize, one_pow, mul_one,
    inner_phaseGraphAngularGradient_radial, mul_zero, add_zero]
  have hs : 1 + ‖y‖ ≠ 0 := by positivity
  field_simp [hs, hL]
  ring

private theorem outer_radial_square (α L r R : ℝ) (hα : α ≠ 0) (hL : L ≠ 0)
    (hr : 1 + r ≠ 0) :
    (1 / (1 + r) + r * R / (L * (1 + r) ^ 2)) ^ 2 -
      ((1 + r)⁻¹ - R / (L * (1 + r) ^ 2)) ^ 2 =
      (2 * R - α * (nullPlaneCoords (α * L) 1 r).2 * R ^ 2) / (L * (1 + r) ^ 2) := by
  unfold nullPlaneCoords
  dsimp only
  field_simp [hα, hL, hr]
  ring

private theorem outer_angular_square (α L r : ℝ) (hα : 0 < α) (hL : 0 < L)
    (hr : 0 < r) :
    (α * (nullSphereRadius (α * L) / r)) ^ 2 =
      α * nullAngularCoefficient (α * L) (nullPlaneCoords (α * L) 1 r).2 /
        (L * (1 + r) ^ 2) := by
  have hs : 1 + r ≠ 0 := by positivity
  have hrel : 1 - α * L * (nullPlaneCoords (α * L) 1 r).2 = 2 * r / (1 + r) := by
    unfold nullPlaneCoords
    dsimp only
    field_simp [hα.ne', hL.ne', hs]
    ring
  unfold nullAngularCoefficient nullSphereRadius
  rw [hrel]
  have hq := Real.sq_sqrt (mul_nonneg hα.le hL.le)
  rw [mul_pow, div_pow, div_pow, mul_pow, hq, div_pow]
  field_simp [hα.ne', hL.ne', hr.ne', hs]

/-- The physical graph radicand equals the regular null numerator divided by
the squared similarity radius factor and the scale L. The identity holds
on both sides of the light cone and on the cone itself. -/
theorem physicalGraphRadicand_outerSimilarityGraph {α L a : ℝ} {y : Space}
    {G : ℝ × ℝ × Space → ℝ} (hy : y ≠ 0) (hα : 0 < α) (hL : 0 < L)
    (hlam : α * L < 1)
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    physicalGraphRadicand (outerSimilarityGraph α L G) (a, y) =
      phaseGraphMetricNumerator α L G a κ (sphereNormalize y) / (L * (1 + ‖y‖) ^ 2) := by
  let J := nullSphereRadius (α * L)
  have hJ : J ≠ 0 := div_ne_zero (sub_pos.mpr hlam).ne'
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (mul_pos hα hL)).ne')
  unfold physicalGraphRadicand
  dsimp only
  rw [one_sub_inner_gradient_outerSimilarityGraph hy hα.ne' hL.ne' hG,
    gradient_outerSimilarityGraph hy hα.ne' hL.ne' hJ hG]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm (sphereNormalize y : Space), inner_phaseGraphAngularGradient_radial]
  simp only [mul_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sphereNormalize, mul_one, ← sub_sub]
  rw [← mul_pow α (J / ‖y‖)]
  rw [outer_radial_square _ _ _ _ hα.ne' hL.ne' (by positivity),
    outer_angular_square _ _ _ hα hL (norm_pos_iff.mpr hy)]
  unfold phaseGraphMetricNumerator
  change _ = (_ - α * nullAngularCoefficient (α * L) (nullPlaneCoords (α * L) 1 ‖y‖).2 *
    ‖phaseGraphAngularGradient J G a (nullPlaneCoords (α * L) 1 ‖y‖).2 (sphereNormalize y)‖ ^ 2) /
      (L * (1 + ‖y‖) ^ 2)
  ring

/-- A uniform timelike gap on every bounded set of outer chart points away from
the axis. In particular the set may be a collar crossing the light cone. The
gap is the lower bound for the radicand divided by twice the upper bound for
the time numerator. -/
theorem outerSimilarityGraph_uniform_gap {α L ρ Rmax Hmin : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {Ω : Set (ℝ × Space)}
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1) (hρ : 0 ≤ ρ)
    (hRmax : 0 ≤ Rmax) (hHmin : 0 < Hmin)
    (hspace : ∀ z ∈ Ω, z.2 ≠ 0 ∧ ‖z.2‖ ≤ ρ)
    (hG : ∀ z ∈ Ω,
      let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
      DifferentiableAt ℝ G (z.1, κ, (sphereNormalize z.2 : Space)))
    (hcoeff : ∀ z ∈ Ω,
      let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
      let R := phaseGraphRadial G (z.1, κ, (sphereNormalize z.2 : Space))
      0 < R ∧ R ≤ Rmax ∧ Hmin ≤ phaseGraphMetricNumerator α L G z.1 κ (sphereNormalize z.2)) :
    let ε := Hmin / (L * (1 + ρ) ^ 2 * (2 * (1 + Rmax / L)))
    0 < ε ∧ ∀ z ∈ Ω,
      let g := gradient (fun y => outerSimilarityGraph α L G (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫ := by
  let D := L * (1 + ρ) ^ 2
  let M := 1 + Rmax / L
  have hD : 0 < D := by dsimp [D]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < Hmin / D := div_pos hHmin hD
  change 0 < Hmin / (D * (2 * M)) ∧ _
  refine ⟨by positivity, ?_⟩
  rintro ⟨a, y⟩ hz
  obtain ⟨hy, hyρ⟩ := hspace (a, y) hz
  obtain ⟨hR, hRle, hH⟩ := hcoeff (a, y) hz
  let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
  let R := phaseGraphRadial G (a, κ, (sphereNormalize y : Space))
  let g := gradient (fun u => outerSimilarityGraph α L G (a, u)) y
  let N := 1 - ⟪g, y⟫
  have htime : N = 1 / (1 + ‖y‖) + ‖y‖ * R / (L * (1 + ‖y‖) ^ 2) :=
    one_sub_inner_gradient_outerSimilarityGraph hy hα.ne' hL.ne' (hG (a, y) hz)
  have hRpos : 0 < R := hR
  have hN : 0 < N := by rw [htime]; positivity
  have hden : 0 < L * (1 + ‖y‖) ^ 2 := by positivity
  have hNle : N ≤ M := by
    have hinv : 1 / (1 + ‖y‖) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by
      simpa only [one_mul] using le_add_of_nonneg_right (norm_nonneg y))
    have hrr : ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by
      nlinarith only [norm_nonneg y, sq_nonneg ‖y‖]
    have hterm : ‖y‖ * R / (L * (1 + ‖y‖) ^ 2) ≤ Rmax / L := by
      calc
        _ ≤ ((1 + ‖y‖) ^ 2 * Rmax) / (L * (1 + ‖y‖) ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hrr hRle hRpos.le (sq_nonneg _)) hden.le
        _ = _ := by
          field_simp [hL.ne', show 1 + ‖y‖ ≠ 0 by positivity]
    rw [htime]
    exact add_le_add hinv hterm
  have hrad : Hmin / D ≤ N ^ 2 - ‖g‖ ^ 2 := by
    change Hmin / D ≤ physicalGraphRadicand (outerSimilarityGraph α L G) (a, y)
    rw [physicalGraphRadicand_outerSimilarityGraph hy hα hL hlam (hG (a, y) hz)]
    have hden_le : L * (1 + ‖y‖) ^ 2 ≤ D := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      exact (sq_le_sq₀ (by positivity) (by positivity)).2 (add_le_add_right hyρ 1)
    exact (div_le_div_of_nonneg_left hHmin.le hden hden_le).trans
      (div_le_div_of_nonneg_right hH hden.le)
  have hgn : ‖g‖ < N := (sq_lt_sq₀ (norm_nonneg _) hN.le).1 (by
    linarith only [hδ, hrad])
  have hfactor : N ^ 2 - ‖g‖ ^ 2 = (N - ‖g‖) * (N + ‖g‖) := by ring
  rw [hfactor] at hrad
  have hsum : N + ‖g‖ ≤ 2 * M := by linarith only [hgn, hNle]
  have hgap := hrad.trans (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hgn.le))
  have hgap' : Hmin / (D * (2 * M)) ≤ N - ‖g‖ := by
    rw [← div_div]
    exact (div_le_iff₀ (by positivity)).2 hgap
  change ‖g‖ + Hmin / (D * (2 * M)) ≤ N
  linarith only [hgap']

/-- The outer gap transfers to a graph that agrees with the outer formula on
an open neighborhood of the collar. The agreement can be local at each
point, as for a graph defined in distinct charts near and away from the axis. -/
theorem outerSimilarityGraph_uniform_gap_of_eventuallyEq {α L ρ Rmax Hmin : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {ψ : ℝ × Space → ℝ} {Ω : Set (ℝ × Space)}
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1) (hρ : 0 ≤ ρ)
    (hRmax : 0 ≤ Rmax) (hHmin : 0 < Hmin)
    (hspace : ∀ z ∈ Ω, z.2 ≠ 0 ∧ ‖z.2‖ ≤ ρ)
    (hG : ∀ z ∈ Ω,
      let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
      DifferentiableAt ℝ G (z.1, κ, (sphereNormalize z.2 : Space)))
    (hcoeff : ∀ z ∈ Ω,
      let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
      let R := phaseGraphRadial G (z.1, κ, (sphereNormalize z.2 : Space))
      0 < R ∧ R ≤ Rmax ∧ Hmin ≤ phaseGraphMetricNumerator α L G z.1 κ (sphereNormalize z.2))
    (hψ : ∀ z ∈ Ω, ψ =ᶠ[𝓝 z] outerSimilarityGraph α L G) :
    let ε := Hmin / (L * (1 + ρ) ^ 2 * (2 * (1 + Rmax / L)))
    0 < ε ∧ ∀ z ∈ Ω,
      let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫ := by
  obtain ⟨hε, hgap⟩ := outerSimilarityGraph_uniform_gap hα hL hlam hρ hRmax hHmin hspace hG hcoeff
  refine ⟨hε, ?_⟩
  rintro ⟨a, y⟩ hz
  have hslice : (fun u => ψ (a, u)) =ᶠ[𝓝 y] (fun u => outerSimilarityGraph α L G (a, u)) :=
    (hψ (a, y) hz).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  dsimp only
  rw [hslice.gradient_eq]
  exact hgap (a, y) hz

end NLW
