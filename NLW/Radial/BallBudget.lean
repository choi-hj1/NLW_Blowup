module

public import NLW.Radial.PhysicalComparison
public import NLW.Radial.BallRadialCutoff
public import NLW.Radial.BallAverage

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coefficient budget for the localized ball multipliers -/

public section

open Filter Set MeasureTheory
open scoped BigOperators InnerProductSpace Topology

namespace NLW

/-- On the unit sphere the squared chord distance is the angular factor in the
localized weight. -/
theorem ball_chord_sq_eq (y ystar : UnitSphere) :
    ‖(y : Space) - (ystar : Space)‖ ^ 2 = 2 * (1 - ⟪(y : Space), (ystar : Space)⟫_ℝ) := by
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp y.property,
    mem_sphere_zero_iff_norm.mp ystar.property]
  ring

/-- The first multiplier with the squared chord distance as the angular localization. -/
@[expose] noncomputable def localizedBallWeight (ε rc : ℝ) (N : ℕ)
    (ψ ξ γ₀ : ℝ → ℝ) (ystar : Space) (r : ℝ) (y : Space) : ℝ :=
  radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc
    (radialWeightCutoff (ε ^ (2 * N) * ‖y - ystar‖ ^ 2) ε ψ ξ) γ₀ r

/-- The second multiplier with the same localization evaluated at the interface. -/
@[expose] noncomputable def localizedBallRadialWeight (ε P rc ξc : ℝ) (N : ℕ)
    (ystar : Space) (r : ℝ) (y : Space) : ℝ :=
  ballRadialMultiplier ε P (ballInterfaceRho ε N ξc y ystar) rc r

/-- The coefficients expressed in the radial clock and its Jacobian. -/
@[expose] noncomputable def localizedBallCoefficients (α : ℝ) (ξ A : ℝ → ℝ) :
    BallCoefficients where
  s := Real.sqrt (1 + 2 * α)
  B := radialConjugationB α
  C := fun r => A r / Real.sinh (ξ r) ^ 2
  Q := fun r => (1 - A r) / Real.sinh (ξ r) ^ 2 + α ^ 2 * (3 - 2 * α)

/-- The center weight is bounded between its value at zero and a fixed multiple
of that value when localization vanishes and the radial interval has length at most one. -/
theorem radialWeight_center_ratio {c rc δ B : ℝ} {z γ₀ : ℝ → ℝ}
    (hc : 0 < c) (hδ : δ ≤ 1) (hB : B ≤ 1) (hg : Continuous γ₀)
    (hz : ∀ r ∈ Icc 0 δ, z r = 0)
    (hg₀ : ∀ r ∈ Icc 0 δ, γ₀ r ∈ Icc (0 : ℝ) (2 * B))
    {r : ℝ} (hr : r ∈ Icc 0 δ) :
    0 < radialWeight c rc z γ₀ 0 ∧
      radialWeight c rc z γ₀ 0 ≤ radialWeight c rc z γ₀ r ∧
      radialWeight c rc z γ₀ r ≤ Real.exp 2 * radialWeight c rc z γ₀ 0 := by
  have hzero : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hr.1.trans hr.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 r) (hg.intervalIntegrable r rc)
  have hlow : 0 ≤ ∫ x in 0..r, γ₀ x :=
    intervalIntegral.integral_nonneg hr.1 fun x hx => (hg₀ x ⟨hx.1, hx.2.trans hr.2⟩).1
  have hhigh : (∫ x in 0..r, γ₀ x) ≤ 2 := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) hr.1
      (hg.intervalIntegrable 0 r) (continuous_const.intervalIntegrable 0 r)
      (fun x hx => (hg₀ x ⟨hx.1, hx.2.trans hr.2⟩).2.trans
        (show 2 * B ≤ 2 by linarith only [hB]))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact hle.trans (by linarith only [hr.2, hδ])
  have hm := radial_weight_pos (rc := rc) (γ₀ := γ₀) hc (hz 0 hzero).ge
  have heq : radialWeight c rc z γ₀ r =
      Real.exp (∫ x in 0..r, γ₀ x) * radialWeight c rc z γ₀ 0 := by
    unfold radialWeight radialWeightRho
    rw [hz 0 hzero, hz r hr]
    calc
      _ = c * (1 + 0)⁻¹ * (Real.exp (∫ x in 0..r, γ₀ x) *
          Real.exp (-(∫ x in 0..rc, γ₀ x))) := by
        rw [← Real.exp_add]
        congr 2
        linarith only [hsplit]
      _ = _ := by ring
  rw [heq]
  exact ⟨hm, le_mul_of_one_le_left hm.le (Real.one_le_exp_iff.mpr hlow),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hhigh) hm.le⟩

private theorem ballPotential_eq_logarithmic {E : Type*} (c : BallCoefficients)
    (p : BallWeights E) {r : ℝ} (hw : p.w r ≠ 0) (hd : DifferentiableAt ℝ p.w r)
    (hdd : DifferentiableAt ℝ (deriv p.w) r) :
    c.ballPotential p r = c.B * (deriv p.w r / p.w r) -
      (deriv p.w r / p.w r) ^ 2 / 2 -
      deriv (fun x => deriv p.w x / p.w x) r / 2 + c.Q r := by
  rw [(hdd.hasDerivAt.fun_div hd.hasDerivAt hw).deriv, BallCoefficients.ballPotential]
  field_simp [hw]
  ring

private theorem radialWeight_differentiableAt {c rc r : ℝ} {z γ₀ : ℝ → ℝ}
    (hz : 0 ≤ z r) (hd : DifferentiableAt ℝ z r) (hg : Continuous γ₀) :
    DifferentiableAt ℝ (radialWeight c rc z γ₀) r := by
  have hI := intervalIntegral.integral_hasDerivAt_left
    (hg.intervalIntegrable r rc) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  exact (((hd.hasDerivAt.const_add 1).inv (by linarith)).const_mul c).mul
    hI.neg.exp |>.differentiableAt

private theorem radialWeight_deriv_differentiableAt {c rc r : ℝ} {z γ₀ : ℝ → ℝ}
    (hc : 0 < c) (hz : ∀ x, 0 ≤ z x) (hd : Differentiable ℝ z)
    (hdd : DifferentiableAt ℝ (deriv z) r) (hg : Continuous γ₀)
    (hgd : DifferentiableAt ℝ γ₀ r) :
    DifferentiableAt ℝ (deriv (radialWeight c rc z γ₀)) r := by
  have ht := radialWeight_differentiableAt (c := c) (rc := rc) (hz r) (hd r) hg
  have hγ := hasDerivAt_radial_weight_gamma (rc := rc) hc hz hd hdd.hasDerivAt hg hgd.hasDerivAt
  have hm := hγ.differentiableAt.mul ht
  convert hm using 1
  funext x
  exact (div_mul_cancel₀ _ (radial_weight_pos hc (hz x)).ne').symm

private theorem ball_weight_gamma_below_cutoff {c rc ε d r : ℝ} {ψ ξ γ₀ : ℝ → ℝ}
    (hc : 0 < c) (hξ : Continuous ξ) (hψ : ∀ x ≤ 1, ψ x = 0)
    (hr : ξ r < 1) (hg : Continuous γ₀) :
    radialWeightGamma c rc (radialWeightCutoff d ε ψ ξ) γ₀ =ᶠ[𝓝 r] γ₀ := by
  have hnear : ∀ᶠ x in 𝓝 r, ξ x < 1 := hξ.continuousAt.eventually_lt continuousAt_const hr
  filter_upwards [hnear] with x hx
  have hz : radialWeightCutoff d ε ψ ξ =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hξ.continuousAt.eventually_lt continuousAt_const hx] with u hu
    simp only [radialWeightCutoff, hψ _ hu.le, zero_mul, mul_zero]
  rw [radial_weight_gamma_eq hc (by rw [hz.eq_of_nhds])
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hz) hg, zero_div, sub_zero]

/-- The actual logarithmic slope has a uniform lower bound and its potential is
nonnegative. Outside the center Hardy interval the potential gains eight powers
of the small parameter. The size condition controls the fixed cutoff derivatives
on the transition between hyperbolic radii one and two. -/
theorem localized_ball_weight_slope_potential
    {c rc ε B p r L : ℝ} {ψ ξ A γ₀ Q : ℝ → ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hB : 2 - ε ^ 3 / 4 ≤ 2 * B)
    (hc : 0 < c) (hp : 0 ≤ p) (hξ : ∀ x, HasDerivAt ξ (A x) x)
    (ha : A r ∈ Icc (0 : ℝ) 1) (hA : DifferentiableAt ℝ A r)
    (hAr : deriv A r ≤ 0) (hψ : Differentiable ℝ ψ)
    (hψ₂ : DifferentiableAt ℝ (deriv ψ) (ξ r))
    (hψrange : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (hψzero : ∀ x ≤ 1, ψ x = 0) (hψone : ∀ x ≥ 2, ψ x = 1)
    (hL : 1 ≤ L) (hAL : |deriv A r| ≤ L)
    (hψL : |deriv ψ (ξ r)| ≤ L) (hψ₂L : |deriv (deriv ψ) (ξ r)| ≤ L)
    (hg : Continuous γ₀) (hgd : DifferentiableAt ℝ γ₀ r) (hgmono : Antitone γ₀)
    (hg_range : γ₀ r ∈ Icc (ε ^ 5) (2 * B))
    (hg_tail : ∀ x, 1 / 2 ≤ ξ x → γ₀ x = (2 - ε ^ 3) * A x + ε ^ 5)
    {α : ℝ} (hα : α ≤ 3 / 2)
    (hQ : Q r = (1 - A r) / Real.sinh (ξ r) ^ 2 + α ^ 2 * (3 - 2 * α))
    (hsmall : 12 * Real.exp 4 * L ^ 2 * p ≤ ε ^ 8 / 32) :
    let γ := radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀
    let pot := B * γ r - (γ r) ^ 2 / 2 - deriv γ r / 2 + Q r
    γ r ∈ Icc (ε ^ 5 / 2) (2 * B) ∧ 0 ≤ pot ∧ (1 / 2 ≤ ξ r → ε ^ 8 / 32 ≤ pot) := by
  dsimp only
  have hQ₀ : 0 ≤ Q r := hQ ▸ radial_weight_background_potential_nonneg ha.2 hα
  have he₅ : 0 ≤ ε ^ 5 := pow_nonneg hε.le _
  have he₈ : 0 ≤ ε ^ 8 := pow_nonneg hε.le _
  by_cases ht : 2 ≤ ξ r
  · obtain ⟨hγ, hpot⟩ := radial_weight_tail_positive (rc := rc) hε hεmax hB hc hp ht hξ
      hA.hasDerivAt ha hAr hα hψ hψ₂ (fun x => (hψrange x).1) hψone hg hg_tail
    rw [← hQ] at hpot
    exact ⟨⟨by linarith only [hγ.1, he₅], by linarith only [hγ.2, pow_nonneg hε.le 3]⟩,
      by linarith only [hpot, he₈], fun _ => by linarith only [hpot, he₈]⟩
  by_cases hm : 1 ≤ ξ r
  · obtain ⟨hγ, _, hpot⟩ := radial_weight_transition_estimates (rc := rc)
      hε hεmax hB hc hp ⟨hm, (lt_of_not_ge ht).le⟩ hξ ha hψ hψ₂ hψrange hA hL hAL hψL hψ₂L
      hg (hg_tail r (by linarith only [hm])) hgd.hasDerivAt hgmono.deriv_nonpos hQ₀ hsmall
    exact ⟨⟨hγ.1, by linarith only [hγ.2, pow_nonneg hε.le 3]⟩,
      by linarith only [hpot, he₈], fun _ => hpot⟩
  have hloc := ball_weight_gamma_below_cutoff (rc := rc) (ε := ε) (d := p) hc
    (continuous_iff_continuousAt.mpr fun x => (hξ x).continuousAt) hψzero (lt_of_not_ge hm) hg
  rw [hloc.eq_of_nhds, hloc.deriv_eq]
  have h₀ : 0 ≤ B * γ₀ r - (γ₀ r) ^ 2 / 2 - deriv γ₀ r / 2 + Q r := by
    have hprod := mul_nonneg (he₅.trans hg_range.1) (sub_nonneg.mpr hg_range.2)
    linarith only [hprod, hgmono.deriv_nonpos (x := r), hQ₀]
  refine ⟨⟨by linarith only [he₅, hg_range.1], hg_range.2⟩, h₀, fun hfar => ?_⟩
  have hε2 : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hεmax 2
  have hε5 : ε ^ 5 ≤ ε ^ 3 / 4 := by
    nlinarith only [mul_nonneg (pow_nonneg hε.le 3) (sub_nonneg.mpr hε2)]
  have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le (by linarith only [hεmax])
  have hgap : γ₀ r ≤ 2 * B - ε ^ 3 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ 2 - ε ^ 3 by linarith only [hε3])
    rw [hg_tail r hfar]
    linarith only [hmul, hB, hε5]
  have hpot := radial_weight_tail_potential hε.le ⟨hg_range.1, hgap⟩
    (hgmono.deriv_nonpos (x := r)) hQ₀
  linarith only [hpot, he₈]

/-- The normalized rotation gradient of a squared-chord localization has size
at most six times its angular frequency. This bound also holds at the cap center. -/
theorem norm_outerRotationGradient_chord_le {H k : ℝ} (hH : 0 ≤ H) (hk : 0 ≤ k)
    (y : UnitSphere) (ystar : Space) :
    let w := fun z : Space => k * (1 + H ^ 2 * ‖z - ystar‖ ^ 2)⁻¹
    ‖outerRotationGradient 1 w y‖ ≤ 6 * H * w y := by
  dsimp only
  let w := fun z : Space => k * (1 + H ^ 2 * ‖z - ystar‖ ^ 2)⁻¹
  let d := ‖(y : Space) - ystar‖
  let D := 1 + H ^ 2 * d ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hw : 0 ≤ w y := by dsimp only [w]; positivity
  have hinv : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2))
  have hfrac : H ^ 2 * (2 * d) / D ≤ H := by
    apply (div_le_iff₀ hD).mpr
    dsimp only [D]
    nlinarith only [mul_nonneg hH (sq_nonneg (H * d - 1))]
  have hcomp (ij : Fin 3 × Fin 3) : |outerRotationGradient 1 w y ij| ≤ 2 * H * w y := by
    let v : Space := (y : Space) ij.1 • EuclideanSpace.basisFun (Fin 3) ℝ ij.2 -
      (y : Space) ij.2 • EuclideanSpace.basisFun (Fin 3) ℝ ij.1
    have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have hv : ‖v‖ ≤ 2 := by
      have hcoord (i : Fin 3) : |(y : Space) i| ≤ 1 := by
        simpa only [hy, Real.norm_eq_abs] using PiLp.norm_apply_le (y : Space) i
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
        (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith only [hcoord ij.1, hcoord ij.2]
    have hline : HasDerivAt (fun t : ℝ => (y : Space) + t • v) v 0 :=
      by simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const v).const_add (y : Space)
    have hinner := (((hline.sub_const ystar).norm_sq.const_mul (H ^ 2)).const_add 1)
    simp only [zero_smul, add_zero] at hinner
    have hd := ((hinner.inv (by simpa only [zero_smul, add_zero] using hD.ne')).const_mul k).deriv
    simp only [zero_smul, add_zero] at hd
    have hdiff : DifferentiableAt ℝ w (y : Space) := by
      have hdif : DifferentiableAt ℝ (fun z : Space => z - ystar) (y : Space) :=
        differentiableAt_id.sub_const ystar
      exact ((((hdif.norm_sq ℝ).const_mul (H ^ 2)).const_add 1).inv hD.ne').const_mul k
    have hF : HasFDerivAt w (fderiv ℝ w y) ((y : Space) + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hline' := (hF.comp_hasDerivAt 0 hline).deriv
    have hvalue : outerRotationGradient 1 w y ij =
        (Real.sqrt 2)⁻¹ * (k * (-(H ^ 2 * (2 * ⟪(y : Space) - ystar, v⟫_ℝ)) / D ^ 2)) := by
      simp only [outerRotationGradient, PiLp.toLp_apply, scaledAngularWord, inv_one,
        one_mul, angularDerivative]
      rw [show fderiv ℝ w y v = _ from hline'.symm.trans hd]
    rw [hvalue, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      abs_mul, abs_of_nonneg hk, abs_div, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg H), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg D)]
    have hh : |⟪(y : Space) - ystar, v⟫_ℝ| ≤ d * 2 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    calc
      _ ≤ 1 * (k * (H ^ 2 * (2 * (d * 2)) / D ^ 2)) := by
        gcongr
      _ = (2 * (H ^ 2 * (2 * d) / D)) * w y := by
        change _ = _ * (k * D⁻¹)
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by norm_num)) hw
  change ‖outerRotationGradient 1 w y‖ ≤ 6 * H * w y
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 3 × Fin 3, (2 * H * w y) ^ 2 := by
      apply Finset.sum_le_sum
      intro ij _
      rw [← sq_abs (outerRotationGradient 1 w y ij)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcomp ij)
    _ = _ := by simp [Fintype.card_prod]; ring

private theorem sqrt_ball_angular_coeff_le {ξ A : ℝ} (hξ : 0 < ξ) (hA : A ≤ 1) :
    Real.sqrt (A / Real.sinh ξ ^ 2) ≤ 1 / Real.sinh ξ := by
  have hs := Real.sinh_pos_iff.mpr hξ
  calc
    _ ≤ Real.sqrt (1 / Real.sinh ξ ^ 2) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hA (sq_nonneg _))
    _ = _ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hs.le]

private theorem exp_ball_div_sinh_le {ε ξ η : ℝ} (hε : 0 ≤ ε) (hξ : 1 ≤ ξ)
    (hη : 0 ≤ η) (hnear : η - ξ ≤ 1) :
    Real.exp ((1 - ε ^ 3) * η) / Real.sinh ξ ≤ 4 * Real.exp 1 := by
  have hs := Real.sinh_pos_iff.mpr (zero_lt_one.trans_le hξ)
  have he : Real.exp ((1 - ε ^ 3) * η) ≤ Real.exp ξ * Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hnear, mul_nonneg (pow_nonneg hε 3) hη])
  have hn : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hξ])
  have hp : 2 ≤ Real.exp ξ := by linarith only [Real.add_one_le_exp ξ, hξ]
  have hS : Real.exp ξ ≤ 4 * Real.sinh ξ := by
    rw [Real.sinh_eq]
    linarith only [hp, hn]
  exact (div_le_iff₀ hs).mpr (by
    linarith only [he, mul_le_mul_of_nonneg_right hS (Real.exp_nonneg 1)])

private theorem scaled_chord_gradient_le {ε ξ η A b k : ℝ} {N : ℕ}
    (hε : 0 ≤ ε) (hξ : 1 ≤ ξ) (hη : 0 ≤ η) (hnear : η - ξ ≤ 1)
    (hA : A ≤ 1) (hb : b ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) (y : UnitSphere) (ystar : Space) :
    let H := ε ^ N * Real.sqrt b * Real.exp ((1 - ε ^ 3) * η)
    let w := fun z : Space => k * (1 + H ^ 2 * ‖z - ystar‖ ^ 2)⁻¹
    Real.sqrt (A / Real.sinh ξ ^ 2) * ‖outerRotationGradient 1 w y‖ ≤
      (24 * Real.exp 1 * ε ^ N) * w y := by
  dsimp only
  let H := ε ^ N * Real.sqrt b * Real.exp ((1 - ε ^ 3) * η)
  let w := fun z : Space => k * (1 + H ^ 2 * ‖z - ystar‖ ^ 2)⁻¹
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hw : 0 ≤ w y := by dsimp only [w]; positivity
  have hb₁ : Real.sqrt b ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb.2
  have hH₁ : H ≤ ε ^ N * Real.exp ((1 - ε ^ 3) * η) := by
    dsimp only [H]
    gcongr
    exact mul_le_of_le_one_right (pow_nonneg hε _) hb₁
  have hs := Real.sinh_pos_iff.mpr (zero_lt_one.trans_le hξ)
  calc
    _ ≤ (1 / Real.sinh ξ) * (6 * H * w y) :=
      mul_le_mul (sqrt_ball_angular_coeff_le (zero_lt_one.trans_le hξ) hA)
        (norm_outerRotationGradient_chord_le hH hk y ystar) (norm_nonneg _) (by positivity)
    _ ≤ (1 / Real.sinh ξ) * (6 * (ε ^ N * Real.exp ((1 - ε ^ 3) * η)) * w y) := by
      gcongr
    _ = (6 * ε ^ N * (Real.exp ((1 - ε ^ 3) * η) / Real.sinh ξ)) * w y := by ring
    _ ≤ (6 * ε ^ N * (4 * Real.exp 1)) * w y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_ball_div_sinh_le hε hξ hη hnear) (by positivity)) hw
    _ = _ := by ring

/-- The angular derivative of the first localized multiplier vanishes through
hyperbolic radius one and has a uniform normalized bound everywhere. -/
theorem localizedBallWeight_gradient_le {ε rc r A : ℝ} {N : ℕ} {ψ ξ γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hA : A ≤ 1) (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (hψzero : ∀ x ≤ 1, ψ x = 0) (y : UnitSphere) (ystar : Space) :
    let w := localizedBallWeight ε rc N ψ ξ γ₀ ystar r
    Real.sqrt (A / Real.sinh (ξ r) ^ 2) * ‖outerRotationGradient 1 w y‖ ≤
      (24 * Real.exp 1 * ε ^ N) * w y ∧
      (ξ r ≤ 1 → outerRotationGradient 1 w y = 0) := by
  dsimp only
  let c := ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2
  let k := c * Real.exp (-(∫ x in r..rc, γ₀ x))
  let H := ε ^ N * Real.sqrt (ψ (ξ r)) * Real.exp ((1 - ε ^ 3) * ξ r)
  have heq : localizedBallWeight ε rc N ψ ξ γ₀ ystar r =
      fun z => k * (1 + H ^ 2 * ‖z - ystar‖ ^ 2)⁻¹ := by
    funext z
    unfold localizedBallWeight radialWeight radialWeightRho radialWeightCutoff H k c
    rw [mul_pow, mul_pow, Real.sq_sqrt (hψ _).1, ← Real.exp_natCast_mul, Nat.cast_ofNat,
      show (2 : ℝ) * ((1 - ε ^ 3) * ξ r) = (2 - 2 * ε ^ 3) * ξ r by ring,
      show ε ^ (2 * N) = (ε ^ N) ^ 2 by rw [Nat.mul_comm 2 N, pow_mul]]
    ring
  have hzero (hr : ξ r ≤ 1) :
      outerRotationGradient 1 (localizedBallWeight ε rc N ψ ξ γ₀ ystar r) y = 0 := by
    have hH : H = 0 := by simp [H, hψzero _ hr]
    rw [heq, hH]
    ext ij
    simp [outerRotationGradient, scaledAngularWord, angularDerivative]
  refine ⟨?_, hzero⟩
  by_cases hr : ξ r ≤ 1
  · rw [hzero hr, norm_zero, mul_zero, heq]
    dsimp only [k, c]
    positivity
  rw [heq]
  exact scaled_chord_gradient_le hε.le (le_of_lt (lt_of_not_ge hr))
    (by linarith only [lt_of_not_ge hr]) (by simp) hA (hψ _) (by dsimp [k, c]; positivity) y ystar

private theorem localizedBallRadialWeight_gradient_le {ε P rc r ξc ξ A : ℝ} {N : ℕ}
    (hε : 0 < ε) (hP : 0 < P) (hA : A ≤ 1) (hξ : 1 ≤ ξ)
    (hξc : 0 ≤ ξc) (hnear : ξc - ξ ≤ 1) (y : UnitSphere) (ystar : Space) :
    let a := localizedBallRadialWeight ε P rc ξc N ystar r
    Real.sqrt (A / Real.sinh ξ ^ 2) * ‖outerRotationGradient 1 a y‖ ≤
      (24 * Real.exp 1 * ε ^ N) * a y := by
  dsimp only
  let k := ε ^ 2 / (4 * P) * Real.exp (3 * (r - rc)) * ballRadialCutoff ε (r - rc)
  have hk : 0 ≤ k := by
    have hχ := (ballRadialCutoff_mem_Icc ε (r - rc)).1
    dsimp only [k]
    positivity
  have heq : localizedBallRadialWeight ε P rc ξc N ystar r =
      fun z => k * (1 + (ε ^ N * Real.sqrt 1 * Real.exp ((1 - ε ^ 3) * ξc)) ^ 2 *
        ‖z - ystar‖ ^ 2)⁻¹ := by
    funext z
    unfold localizedBallRadialWeight ballRadialMultiplier ballRadialEnvelope ballInterfaceRho k
    rw [Real.sqrt_one, mul_one]
    ring
  rw [heq]
  exact scaled_chord_gradient_le hε.le hξ hξc hnear hA ⟨zero_le_one, le_rfl⟩ hk y ystar

private theorem ball_small_damping_bounds {ε α : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hα : 0 ≤ α) (hαsmall : α ≤ ε ^ 5 / 100) :
    α ≤ 1 / 4 ∧ 2 - ε ^ 3 / 4 ≤ 2 * radialConjugationB α ∧
      (radialConjugationB α - Real.sqrt (1 + 2 * α)) ^ 2 ≤ ε ^ 5 / 2000 := by
  have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
  have h53 : ε ^ 5 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε₁ (by decide)
  have hα₁ : α ≤ 1 / 4 := by linarith only [h5, hαsmall]
  have hαsq : α ^ 2 ≤ ε ^ 5 / 10000 := by
    have h := mul_le_mul hαsmall (show α ≤ 1 / 100 by linarith only [hαsmall, h5]) hα
      (show 0 ≤ ε ^ 5 / 100 by positivity)
    nlinarith only [h]
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 2 * α by positivity)
  have hB := radialConjugationB_le_one hα hα₁
  have hB₀ := three_div_four_le_radialConjugationB hα hα₁
  have hBsq : radialConjugationB α ^ 2 = 1 - α ^ 2 * (3 - 2 * α) := by
    rw [radialConjugationB, mul_pow, hs]
    ring
  have hloss : 1 - radialConjugationB α ≤ 3 * α ^ 2 := by
    nlinarith only [hBsq, mul_nonneg (sub_nonneg.mpr hB)
      (show 0 ≤ radialConjugationB α by linarith only [hB₀]), mul_nonneg (sq_nonneg α) hα]
  refine ⟨hα₁, by linarith only [hloss, hαsq, h53, pow_nonneg hε.le 3], ?_⟩
  rw [radialConjugationB, show Real.sqrt (1 + 2 * α) * (1 - α) -
    Real.sqrt (1 + 2 * α) = -(Real.sqrt (1 + 2 * α) * α) by ring, neg_sq, mul_pow, hs]
  nlinarith only [hαsq, mul_nonneg (sq_nonneg α) (show 0 ≤ 2 - (1 + 2 * α) by
    linarith only [hα₁]), pow_nonneg hε.le 5]

private theorem ball_coeff_deriv_lower {r : ℝ} {A ξ : ℝ → ℝ}
    (hA : DifferentiableAt ℝ A r) (hξ : HasDerivAt ξ (A r) r) (hξpos : 0 < ξ r)
    (hA₀ : 0 < A r)
    (hlog : -3 ≤ deriv A r / A r - 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r))) :
    -3 * (A r / Real.sinh (ξ r) ^ 2) ≤ deriv (fun u => A u / Real.sinh (ξ u) ^ 2) r := by
  have hs := (Real.sinh_pos_iff.mpr hξpos).ne'
  have hd := (hA.hasDerivAt.div (hξ.sinh.pow 2) (pow_ne_zero _ hs)).deriv
  have heq : deriv (fun u => A u / Real.sinh (ξ u) ^ 2) r =
      (deriv A r - 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) * A r) /
        Real.sinh (ξ r) ^ 2 := by
    change deriv (fun u => A u / Real.sinh (ξ u) ^ 2) r = _ at hd
    rw [hd]
    simp only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one]
    field_simp
  rw [heq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hlog hA₀.le
  rw [sub_mul, div_mul_cancel₀ _ hA₀.ne'] at hm
  exact hm

private theorem localizedBallRadialWeight_eq_zero {ε P rc ξc r : ℝ} {N : ℕ}
    {ystar : Space} (hlog : 0 < Real.log ε⁻¹ ^ 2)
    (hr : r - rc ≤ -2 * Real.log ε⁻¹ ^ 2) :
    localizedBallRadialWeight ε P rc ξc N ystar r = fun _ => 0 := by
  funext y
  simp only [localizedBallRadialWeight, ballRadialMultiplier, ballRadialCutoff_eq_zero hlog hr,
    mul_zero]

/-- The pointwise budget for the two actual ball multipliers. The geometric
inputs concern the radial clock, the reference slope and the matching strip.
The constant supplied by this theorem occurs only in the smallness condition
for the derivative of the interface cutoff. -/
theorem exists_localized_ball_budget_cutoff_constant :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {ε α P c rc δ L : ℝ} {N : ℕ} {ψ ξ A γ₀ : ℝ → ℝ},
    0 < ε → ε ≤ 1 / 2 → 4 ≤ Real.log ε⁻¹ →
    0 ≤ α → α ≤ ε ^ 5 / 100 →
    0 < c → c * ε ^ 2 ≤ P → 5 ≤ N →
    0 < δ → δ ≤ rc → δ ≤ 1 → ξ 0 = 0 → ξ δ = 1 / 2 → 2 ≤ ξ rc →
    (∀ x, HasDerivAt ξ (A x) x) → (∀ x, 0 < A x) →
    Differentiable ℝ A → (∀ x ∈ Ioc 0 rc, A x ≤ 1 ∧ deriv A x ≤ 0 ∧ |deriv A x| ≤ L) →
    Differentiable ℝ ψ → Differentiable ℝ (deriv ψ) → Monotone ψ →
    (∀ x, ψ x ∈ Icc (0 : ℝ) 1) → (∀ x ≤ 1, ψ x = 0) → (∀ x ≥ 2, ψ x = 1) →
    1 ≤ L → (∀ x, |deriv ψ x| ≤ L) → (∀ x, |deriv (deriv ψ) x| ≤ L) →
    Differentiable ℝ γ₀ → Antitone γ₀ → γ₀ 0 = 2 * radialConjugationB α →
    (∀ x, 1 / 2 ≤ ξ x → γ₀ x = (2 - ε ^ 3) * A x + ε ^ 5) →
    (∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc →
      1 ≤ ξ r ∧ ξ rc - ξ r ≤ 1 ∧
      -3 ≤ deriv A r / A r - 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ∧
      2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 3) →
    48 * Real.exp 4 * L ^ 2 * ε ^ (2 * N) ≤ ε ^ 8 / 32 →
    4 * (24 * Real.exp 1) ^ 2 * ε ^ 2 ≤ 1 / 32 →
    (24 * Real.exp 1) * (2 * c)⁻¹ * ε ^ 2 ≤ 1 / 5 →
    D * (2 * c)⁻¹ * ε ≤ 1 / 20 →
    ∀ ystar : UnitSphere,
    let M := (32 + Real.exp 2) / ε ^ 8
    let b := localizedBallCoefficients α ξ A
    let p := ballAngularWeights (localizedBallWeight ε rc N ψ ξ γ₀ ystar)
      (localizedBallRadialWeight ε P rc (ξ rc) N ystar)
    let m := fun y : UnitSphere => (p y).w 0
    1 ≤ M ∧ δ ≤ M ∧ b.B ≤ 11 / 10 ∧ 9 / 10 ≤ b.s ∧
    (∀ y, ContinuousOn (p y).w (Icc 0 δ)) ∧ (∀ y, 0 < m y) ∧
    (∀ r ∈ Icc 0 δ, ∀ y, m y ≤ (p y).w r ∧ (p y).w r ≤ M * m y) ∧
    (∀ r ∈ Ioc 0 rc, ∀ y,
      let t := (p y).w
      let a := (p y).a
      let γ := deriv t r / t r
      let pot := b.ballPotential (p y) r
      let W := (Real.sqrt (b.C r) / t r) • (p y).Gw r
      let Z := (Real.sqrt (b.C r) / t r) • (p y).Ga r
      0 < t r ∧ 0 ≤ b.C r ∧ 1 ≤ M * γ ∧ γ ≤ 2 * b.B ∧
      (b.B - b.s) ^ 2 ≤ γ / 1000 ∧ 40 * ‖W‖ ^ 2 ≤ γ ∧
      4 * ‖W‖ ^ 2 ≤ pot ∧ ‖Z‖ ^ 2 ≤ 1 / 20 ∧
      -(t r / 20) ≤ 2 * b.B * a r - deriv a r / 2 ∧
      0 ≤ deriv (fun x => a x * b.C x) r ∧
      0 ≤ deriv (fun x => a x * b.Q x) r ∧ (δ < r → 1 ≤ M * pot)) := by
  obtain ⟨D, hD, hcut⟩ := exists_ball_radial_cutoff_loss_le_of_matching 1
  refine ⟨D, hD, ?_⟩
  intro ε α P c rc δ L N ψ ξ A γ₀ hε hε₂ hlog hα hαsmall hc hP hN
    hδ hδc hδ₁ hξzero hξδ hξc hξ hA₀ hA hAb hψ hψ₂ hψmono hψrange hψzero hψone
    hL hψL hψ₂L hg hgmono hgzero hgtail hstrip hsmall hsmallW hsmallZ hsmallD ystar
  dsimp only
  let M := (32 + Real.exp 2) / ε ^ 8
  let b := localizedBallCoefficients α ξ A
  let w := localizedBallWeight ε rc N ψ ξ γ₀ ystar
  let a := localizedBallRadialWeight ε P rc (ξ rc) N ystar
  let p := ballAngularWeights w a
  let l := ε ^ (3 / 64 : ℝ)
  let k := l * ε ^ 2 / 2
  let j := 24 * Real.exp 1
  let z (y : UnitSphere) := radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ
  have hε₁ : ε ≤ 1 := by linarith only [hε₂]
  have he₈ : 0 < ε ^ 8 := pow_pos hε _
  have hε8₁ : ε ^ 8 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hMC : 32 ≤ M * ε ^ 8 := by
    dsimp only [M]
    rw [div_mul_cancel₀ _ he₈.ne']
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  have hMexp : Real.exp 2 ≤ M := by
    apply (le_div_iff₀ he₈).mpr
    have h := mul_le_mul_of_nonneg_left hε8₁ (Real.exp_nonneg 2)
    linarith only [h]
  have hM₀ : 0 ≤ M := (Real.exp_nonneg 2).trans hMexp
  have hM : 1 ≤ M := by
    have h := mul_le_of_le_one_right hM₀ hε8₁
    linarith only [h, hMC]
  have hl_pos : 0 < l := Real.rpow_pos_of_pos hε _
  have hk : 0 < k := by dsimp [k]; positivity
  have hP₀ : 0 < P := (mul_pos hc (pow_pos hε 2)).trans_le hP
  obtain ⟨hα₁, hBgap, hclose⟩ := ball_small_damping_bounds hε hε₁ hα hαsmall
  have hB : b.B ≤ 1 := radialConjugationB_le_one hα hα₁
  have hs : 1 ≤ b.s := by
    change 1 ≤ Real.sqrt (1 + 2 * α)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith only [hα] : 1 ≤ 1 + 2 * α)
  have hξmono : StrictMono ξ := strictMono_of_deriv_pos fun x => by rw [(hξ x).deriv]; exact hA₀ x
  have hg₀ := hg.continuous
  have hz (y : UnitSphere) (r : ℝ) : 0 ≤ z y r := by
    have hψ₀ := (hψrange (ξ r)).1
    unfold z radialWeightCutoff
    positivity
  have hzmono (y : UnitSphere) : Monotone (z y) :=
    monotone_radialWeightCutoff (by positivity) hε₁ hε.le (fun x => (hψrange x).1)
      hψmono hξmono.monotone
  have hzd (y : UnitSphere) (r : ℝ) := hasDerivAt_radial_weight_cutoff
    (p := ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) (ε := ε) (hξ r) (hψ (ξ r))
  have hgdlo : ε ^ 5 ≤ γ₀ rc := by
    rw [hgtail rc (by linarith only [hξc])]
    have ht : 0 ≤ (2 - ε ^ 3) * A rc :=
      mul_nonneg (by linarith only [pow_le_one₀ hε.le hε₁ (n := 3)]) (hA₀ rc).le
    linarith only [ht]
  have hg_range (r : ℝ) (hr : r ∈ Icc 0 rc) : γ₀ r ∈ Icc (ε ^ 5) (2 * b.B) :=
    ⟨hgdlo.trans (hgmono hr.2), (hgmono hr.1).trans_eq hgzero⟩
  have hw (y : UnitSphere) : (p y).w = radialWeight k rc (z y) γ₀ := rfl
  have hweight (y : UnitSphere) (r : ℝ) : 0 < (p y).w r := radial_weight_pos hk (hz y r)
  have hwd (y : UnitSphere) (r : ℝ) : DifferentiableAt ℝ (p y).w r :=
    radialWeight_differentiableAt (hz y r) (hzd y r).differentiableAt hg₀
  have hcenter (r : ℝ) (hr : r ∈ Icc 0 δ) (y : UnitSphere) :
      (p y).w 0 ≤ (p y).w r ∧ (p y).w r ≤ M * (p y).w 0 := by
    have hvan (x : ℝ) (hx : x ∈ Icc 0 δ) : z y x = 0 := by
      have hx' := (hξmono.monotone hx.2).trans_eq hξδ
      simp only [z, radialWeightCutoff, hψzero _ (by linarith only [hx']), zero_mul, mul_zero]
    obtain ⟨hm, hlo, hhi⟩ := radialWeight_center_ratio hk hδ₁ hB hg₀ hvan
      (fun x hx => ⟨(pow_nonneg hε.le _).trans (hg_range x ⟨hx.1, hx.2.trans hδc⟩).1,
        (hg_range x ⟨hx.1, hx.2.trans hδc⟩).2⟩) hr
    exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right hMexp hm.le)⟩
  refine ⟨hM, hδ₁.trans hM, hB.trans (by norm_num), (by linarith only [hs]),
    fun y r _ => (hwd y r).continuousAt.continuousWithinAt, fun y => hweight y 0, hcenter, ?_⟩
  intro r hr y
  change let t := (p y).w; let a' := (p y).a
    let γ := deriv t r / t r
    let pot := b.ballPotential (p y) r
    let W := (Real.sqrt (b.C r) / t r) • (p y).Gw r
    let Z := (Real.sqrt (b.C r) / t r) • (p y).Ga r
    0 < t r ∧ 0 ≤ b.C r ∧ 1 ≤ M * γ ∧ γ ≤ 2 * b.B ∧
    (b.B - b.s) ^ 2 ≤ γ / 1000 ∧ 40 * ‖W‖ ^ 2 ≤ γ ∧
    4 * ‖W‖ ^ 2 ≤ pot ∧ ‖Z‖ ^ 2 ≤ 1 / 20 ∧
    -(t r / 20) ≤ 2 * b.B * a' r - deriv a' r / 2 ∧
    0 ≤ deriv (fun x => a' x * b.C x) r ∧
    0 ≤ deriv (fun x => a' x * b.Q x) r ∧ (δ < r → 1 ≤ M * pot)
  intro t a' γ pot W Z
  have ht := hweight y r
  have hξpos : 0 < ξ r := hξzero ▸ hξmono hr.1
  have har := hAb r hr
  have hC : 0 ≤ b.C r := div_nonneg (hA₀ r).le (sq_nonneg _)
  have hQ : 0 ≤ b.Q r := radial_weight_background_potential_nonneg har.1 (by linarith only [hα₁])
  have hp0 : 0 ≤ ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2 := by positivity
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hy' : ‖(ystar : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp ystar.property
  have hy₂ : ‖(y : Space) - ystar‖ ≤ 2 := by linarith only [norm_sub_le (y : Space) ystar, hy, hy']
  have hpChord : ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2 ≤ ε ^ (2 * N) * 4 :=
    mul_le_mul_of_nonneg_left
      (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hy₂)
      (pow_nonneg hε.le _)
  have hpS : 12 * Real.exp 4 * L ^ 2 * (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ≤ ε ^ 8 / 32 := by
    have hh := mul_le_mul_of_nonneg_left hpChord (show 0 ≤ 12 * Real.exp 4 * L ^ 2 by positivity)
    linarith only [hh, hsmall]
  have hzdd : DifferentiableAt ℝ (deriv (z y)) r :=
    (hasDerivAt_deriv_radial_weight_cutoff (p := ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2)
      (ε := ε) hξ (hA r).hasDerivAt hψ (hψ₂ (ξ r))).differentiableAt
  have hpoteq := ballPotential_eq_logarithmic b (p y) ht.ne' (hwd y r)
    (radialWeight_deriv_differentiableAt hk (hz y) (fun x => (hzd y x).differentiableAt)
      hzdd hg₀ (hg r))
  obtain ⟨hγ, hpot, hpotFar⟩ := localized_ball_weight_slope_potential
    (rc := rc) (Q := b.Q) hε hε₂ hBgap hk hp0 hξ ⟨(hA₀ r).le, har.1⟩ (hA r)
    har.2.1 hψ (hψ₂ (ξ r)) hψrange hψzero hψone hL har.2.2 (hψL _) (hψ₂L _) hg₀
    (hg r) hgmono (hg_range r ⟨hr.1.le, hr.2⟩) hgtail (by linarith only [hα₁]) rfl hpS
  change γ ∈ Icc (ε ^ 5 / 2) (2 * b.B) at hγ
  change 0 ≤ b.B * γ - γ ^ 2 / 2 - deriv (fun x => deriv (p y).w x / (p y).w x) r / 2 + b.Q r at hpot
  change 1 / 2 ≤ ξ r → ε ^ 8 / 32 ≤ b.B * γ - γ ^ 2 / 2 -
    deriv (fun x => deriv (p y).w x / (p y).w x) r / 2 + b.Q r at hpotFar
  change pot = b.B * γ - γ ^ 2 / 2 - deriv (fun x => deriv (p y).w x / (p y).w x) r / 2 + b.Q r at hpoteq
  rw [← hpoteq] at hpot hpotFar
  have hpot₀ : 0 ≤ pot := hpot
  have hγM : 1 ≤ M * γ := by
    have he85 := pow_le_pow_of_le_one hε.le hε₁ (show 5 ≤ 8 by decide)
    have h := mul_le_mul_of_nonneg_left (show ε ^ 8 / 2 ≤ γ by linarith only [he85, hγ.1]) hM₀
    linarith only [hMC, h]
  have hclose' : (b.B - b.s) ^ 2 ≤ γ / 1000 := by
    change (b.B - b.s) ^ 2 ≤ ε ^ 5 / 2000 at hclose
    linarith only [hclose, hγ.1]
  have hpotM (hfar : δ < r) : 1 ≤ M * pot := by
    have hh := hpotFar (hξδ ▸ (hξmono hfar).le)
    have hm := mul_le_mul_of_nonneg_left hh hM₀
    change M * (ε ^ 8 / 32) ≤ M * pot at hm
    linarith only [hm, hMC]
  have hW_grad := localizedBallWeight_gradient_le hε har.1 hψrange hψzero y ystar
    (rc := rc) (N := N) (γ₀ := γ₀) (ξ := ξ) (r := r)
  have hW_norm : ‖W‖ ≤ j * ε ^ N := by
    have h := hW_grad.1
    change Real.sqrt (b.C r) * ‖(p y).Gw r‖ ≤ (j * ε ^ N) * t r at h
    dsimp only [W]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) ht.le),
      div_mul_eq_mul_div]
    exact (div_le_iff₀ ht).mpr h
  have hW_sq : ‖W‖ ^ 2 ≤ j ^ 2 * ε ^ 10 := by
    have hp := pow_le_pow_of_le_one hε.le hε₁ hN
    have hh := hW_norm.trans (mul_le_mul_of_nonneg_left hp (by dsimp [j]; positivity))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ j * ε ^ 5 by dsimp [j]; positivity)).mpr hh
    nlinarith only [hsq]
  have hWγ : 40 * ‖W‖ ^ 2 ≤ γ := by
    have h := mul_le_mul_of_nonneg_right hsmallW he₈.le
    change 4 * j ^ 2 * ε ^ 2 * ε ^ 8 ≤ 1 / 32 * ε ^ 8 at h
    have he85 := pow_le_pow_of_le_one hε.le hε₁ (show 5 ≤ 8 by decide)
    nlinarith only [h, hW_sq, he85, hγ.1, he₈.le]
  have hWpot : 4 * ‖W‖ ^ 2 ≤ pot := by
    by_cases hx : ξ r ≤ 1
    · have hh := hW_grad.2 hx
      change (p y).Gw r = 0 at hh
      simpa only [W, hh, smul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using hpot₀
    · have h := mul_le_mul_of_nonneg_right hsmallW he₈.le
      change 4 * j ^ 2 * ε ^ 2 * ε ^ 8 ≤ 1 / 32 * ε ^ 8 at h
      have hh := hpotFar (by linarith only [lt_of_not_ge hx])
      change ε ^ 8 / 32 ≤ pot at hh
      nlinarith only [h, hW_sq, hh]
  have hρ : ballInterfaceRho ε N (ξ rc) (y : Space) (ystar : Space) = radialWeightRho (z y) rc :=
    ballInterfaceRho_eq_radialWeightRho ε rc N (y : Space) (ystar : Space) (hψone _ hξc)
  have hae : a' = ballRadialMultiplier ε P (radialWeightRho (z y) rc) rc := by
    change (fun x => localizedBallRadialWeight ε P rc (ξ rc) N ystar x y) = _
    simp only [localizedBallRadialWeight, hρ]
  have hγB (x : ℝ) (hx : x ∈ Icc r rc) : γ₀ x ≤ 2 * b.B :=
    (hg_range x ⟨hr.1.le.trans hx.1, hx.2⟩).2
  have hLoss := hcut hε hε₁ (by simpa using hlog) hα hα₁ hc hP hr.2
    (hz y r) (hzmono y hr.2) hg₀ hγB
  have ha' : -(t r / 20) ≤ 2 * b.B * a' r - deriv a' r / 2 := by
    rw [hae]
    rw [pow_one] at hLoss
    change -(D * (2 * c)⁻¹ * ε * t r) ≤ _ at hLoss
    have hbound : -(t r / 20) ≤ -(D * (2 * c)⁻¹ * ε * t r) := by
      linarith only [mul_le_mul_of_nonneg_right hsmallD ht.le]
    exact hbound.trans hLoss
  have hoff (u : ℝ) (hu : u - rc ≤ -2 * Real.log ε⁻¹ ^ 2) : a u = fun _ => 0 :=
    localizedBallRadialWeight_eq_zero (sq_pos_of_pos (by linarith only [hlog])) hu
  have hoffDeriv (hstrip' : r - rc < -2 * Real.log ε⁻¹ ^ 2) (g : ℝ → ℝ) :
      deriv (fun u => a' u * g u) r = 0 := by
    have hcont : Continuous (fun u : ℝ => u - rc) := continuous_id.sub continuous_const
    have heq : (fun u => a' u * g u) =ᶠ[𝓝 r] (fun _ => 0) := by
      filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hstrip'] with u hu
      have hzero : a' u = 0 := congrFun (hoff u hu.le) y
      rw [hzero, zero_mul]
    rw [heq.deriv_eq, deriv_const]
  refine ⟨ht, hC, hγM, hγ.2, hclose', hWγ, hWpot, ?_, ha', ?_, ?_, hpotM⟩
  · by_cases hstrip' : -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc
    · obtain ⟨hx, hnear, _, _⟩ := hstrip r hr hstrip'
      have hh := localizedBallRadialWeight_gradient_le (N := N) hε hP₀ har.1 hx
        (zero_le_two.trans hξc) hnear y ystar (rc := rc) (r := r)
      change Real.sqrt (b.C r) * ‖(p y).Ga r‖ ≤ (j * ε ^ N) * a' r at hh
      have haratio := ball_radial_multiplier_div_weight_le hε hP₀ hl_pos hr.2 hB
        (hz y r) (hzmono y hr.2) hg₀ hγB
      rw [← hae] at haratio
      change a' r / t r ≤ (2 * l * P)⁻¹ at haratio
      have hpref := ball_radial_prefactor_le hε hε₁ hc hP
      change (2 * l * P)⁻¹ ≤ (2 * c * ε ^ 3)⁻¹ at hpref
      have hZn : ‖Z‖ ≤ j * (2 * c)⁻¹ * ε ^ 2 := by
        dsimp only [Z]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) ht.le),
          div_mul_eq_mul_div]
        calc
          _ ≤ (j * ε ^ N) * (a' r / t r) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hh ht.le
          _ ≤ (j * ε ^ 5) * (2 * c * ε ^ 3)⁻¹ := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε₁ hN)
                (by dsimp [j]; positivity)
            · exact haratio.trans hpref
            · apply div_nonneg _ ht.le
              rw [hae]
              exact ballRadialMultiplier_nonneg hP₀.le
                (inv_nonneg.mpr (by linarith only [hz y rc]))
            · dsimp [j]; positivity
          _ = _ := by field_simp
      have hzn := hZn.trans hsmallZ
      exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hzn).trans (by norm_num)
    · have hgzero' : (p y).Ga r = 0 := by
        change outerRotationGradient 1 (a r) y = 0
        rw [hoff r (lt_of_not_ge hstrip').le]
        ext ij
        simp [outerRotationGradient, scaledAngularWord, angularDerivative]
      norm_num [Z, hgzero']
  · by_cases hstrip' : -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc
    · obtain ⟨_, _, hdecayC, _⟩ := hstrip r hr hstrip'
      rw [hae]
      exact deriv_ballRadialMultiplier_mul_nonneg hP₀.le
        (inv_nonneg.mpr (by linarith only [hz y rc]))
        ((hA r).div ((hξ r).sinh.pow 2).differentiableAt
          (pow_ne_zero _ (Real.sinh_pos_iff.mpr hξpos).ne')) hC
        (ball_coeff_deriv_lower (hA r) (hξ r) hξpos (hA₀ r) hdecayC)
    · rw [hoffDeriv (lt_of_not_ge hstrip') b.C]
  · by_cases hstrip' : -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc
    · obtain ⟨_, _, _, hdecayQ⟩ := hstrip r hr hstrip'
      rw [hae]
      have hmass : 0 ≤ α ^ 2 * (3 - 2 * α) :=
        mul_nonneg (sq_nonneg _) (by linarith only [hα₁])
      exact deriv_ballRadialMultiplier_mul_nonneg hP₀.le
        (inv_nonneg.mpr (by linarith only [hz y rc]))
        ((((hA r).const_sub 1).div ((hξ r).sinh.pow 2).differentiableAt
          (pow_ne_zero _ (Real.sinh_pos_iff.mpr hξpos).ne')).add_const _) hQ
        (neg_three_mul_le_deriv_ball_potential (hA r).hasDerivAt (hξ r) hξpos har.2.1 har.1
          hmass hdecayQ)
    · rw [hoffDeriv (lt_of_not_ge hstrip') b.Q]

/-- The center Hardy interval ends where the hyperbolic radius reaches one half.
A Jacobian of at least one half in the center gives a radial length at most one. -/
theorem exists_ball_center_radius {ξ A : ℝ → ℝ} {rc : ℝ} (hrc : 0 ≤ rc)
    (hξ₀ : ξ 0 = 0) (hξc : 1 / 2 ≤ ξ rc)
    (hξ : ∀ x, HasDerivAt ξ (A x) x)
    (hA : ∀ x ∈ Ioc 0 rc, 0 < A x)
    (hcenter : ∀ x ∈ Ioc 0 rc, ξ x ≤ 1 / 2 → 1 / 2 ≤ A x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ rc ∧ δ ≤ 1 ∧ ξ δ = 1 / 2 := by
  have hcont : Continuous ξ :=
    continuous_iff_continuousAt.mpr fun x => (hξ x).continuousAt
  have hmono : StrictMonoOn ξ (Icc 0 rc) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 rc) hcont.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(hξ x).deriv]
    exact hA x ⟨hx.1, hx.2.le⟩
  have hmem : (1 / 2 : ℝ) ∈ Icc (ξ 0) (ξ rc) :=
    ⟨by rw [hξ₀]; norm_num, hξc⟩
  obtain ⟨δ, hδ, heq⟩ := intermediate_value_Icc hrc hcont.continuousOn hmem
  have hδ₀ : 0 < δ := by
    by_contra! hn
    have hzero := le_antisymm hn hδ.1
    rw [hzero, hξ₀] at heq
    norm_num at heq
  have hlower (x : ℝ) (hx : x ∈ interior (Icc 0 δ)) : 1 / 2 ≤ deriv ξ x := by
    rw [interior_Icc] at hx
    rw [(hξ x).deriv]
    exact hcenter x ⟨hx.1, hx.2.le.trans hδ.2⟩
      ((hmono.monotoneOn ⟨hx.1.le, hx.2.le.trans hδ.2⟩ hδ hx.2.le).trans_eq heq)
  have hdiff : DifferentiableOn ℝ ξ (interior (Icc 0 δ)) :=
    fun x _ => (hξ x).differentiableAt.differentiableWithinAt
  have h := (convex_Icc 0 δ).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn hdiff hlower
    0 ⟨le_rfl, hδ₀.le⟩ δ ⟨hδ₀.le, le_rfl⟩ hδ₀.le
  rw [heq, hξ₀, sub_zero, sub_zero] at h
  exact ⟨δ, hδ₀, hδ.2, by linarith only [h], heq⟩

end NLW
