module

public import NLW.Radial.ModeContinuation
public import NLW.Radial.ModeForcingParity
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Group.FunctionSeries

import NLW.Angular.SpectralDecay
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import NLW.Angular.SourceTime
import NLW.Radial.HarmonicCenter
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp

/-! # Regular radial solutions for smooth projected forcing -/

public section

open Set MeasureTheory
open scoped ContDiff

namespace NLW

private theorem mode_mem_signed {R x : ℝ} (hR : 0 ≤ R) (hx : x ∈ Icc 0 R) :
    x ∈ Icc (-R) R :=
  ⟨(neg_nonpos.mpr hR).trans hx.1, hx.2⟩

/-- An arbitrary central quotient determines a regular solution for the actual
Legendre coefficient of smooth forcing on the ball. The central derivative
and curvature are recovered alongside the signed radial mode. -/
theorem exists_regularModeSolution_projected_forcing
    (l : ℕ) {p : Space} (hp : ‖p‖ = 1) {R S : ℝ} (hR : 0 < R) (hRS : R < S)
    {h : Space → ℝ} (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S)) (a : ℝ)
    {c₀ c₁ : ℝ → ℝ}
    (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-R) R)) (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-R) R))
    (e₀ : ∀ x ∈ Icc (-R) R, c₀ (-x) = c₀ x)
    (e₁ : ∀ x ∈ Icc (-R) R, c₁ (-x) = -c₁ x) :
    ∃ f u : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Even f ∧
      (∀ x ∈ Icc (-R) R, projectedModeForcing l p h x = x ^ l * f x) ∧
      RegularModeSolution l R c₀ c₁ f u ∧
      u 0 = a ∧ deriv u 0 = 0 ∧
      deriv (deriv u) 0 = (f 0 + c₀ 0 * a) / (2 * (l : ℝ) + 3) ∧
      ContDiffOn ℝ ∞ (fun x => x ^ l * u x) (Icc (-R) R) ∧
      (∀ x ∈ Icc (-R) R, (-x) ^ l * u (-x) = (-1 : ℝ) ^ l * (x ^ l * u x)) := by
  obtain ⟨f, hf, ef, hfactor⟩ := exists_even_projectedModeForcing_quotient_on_Icc l hp hR hRS hh
  obtain ⟨u, v, hs, _⟩ := exists_regularCenterSolution_on_Icc l hR a
    hf.continuous.continuousOn h₁.continuousOn h₀.continuousOn
  obtain ⟨hd, hdd, _, _⟩ := hs.deriv_deriv_eqs hR
    hf.continuous.continuousOn h₁.continuousOn h₀.continuousOn
  have he (x : ℝ) (_ : x ∈ Icc (-R) R) := ef x
  refine ⟨f, u, hf, ef, hfactor, hs.regularModeSolution hR hf.contDiffOn h₁ h₀ he e₁ e₀,
    hs.value_zero, hd, ?_, hs.contDiffOn_signedMode hR hf.contDiffOn h₁ h₀ he e₁ e₀⟩
  rw [hdd]
  push_cast
  ring_nf

/-- The unweighted Legendre projection is bounded by the spherical L¹ norm
of the actual forcing at that radius. -/
theorem abs_projectedModeForcing_le_integral_abs (l : ℕ) {p : Space} (hp : ‖p‖ = 1)
    {h : Space → ℝ} {x : ℝ}
    (hx : Integrable (fun η : UnitSphere => h (x • (η : Space))) sphereProb) :
    |projectedModeForcing l p h x| ≤ ∫ η : UnitSphere, |h (x • (η : Space))| ∂sphereProb := by
  unfold projectedModeForcing
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (by simpa only [Real.norm_eq_abs] using hx.norm)
    (Filter.Eventually.of_forall fun η => ?_)
  have hη : ‖(η : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp η.property
  have hin := abs_real_inner_le_norm p (η : Space)
  rw [hp, hη, one_mul] at hin
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_legendre_le_one l hin)

/-- The original radial unknown solves the equation with the indicial term and
the actual projected forcing. The derivatives at the outer radius are taken from inside the ball. -/
theorem RegularModeSolution.projected_forcing_equation
    {l : ℕ} {R : ℝ} (hR : 0 < R) {c₀ c₁ f u : ℝ → ℝ} {p : Space} {h : Space → ℝ}
    (hu : RegularModeSolution l R c₀ c₁ f u)
    (hf : ∀ x ∈ Icc (-R) R, projectedModeForcing l p h x = x ^ l * f x) :
    ∃ w : ℝ → ℝ,
      (∀ x ∈ Icc 0 R, HasDerivWithinAt (fun y => y ^ l * u y) (w x) (Icc 0 R) x) ∧
      ∀ x ∈ Ioc 0 R, HasDerivWithinAt w
        (projectedModeForcing l p h x + (c₁ x - 2 / x) * w x +
          (c₀ x + (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 - (l : ℝ) * c₁ x / x) *
            (x ^ l * u x)) (Icc 0 R) x := by
  obtain ⟨v, hv, hd⟩ := hu.equation
  let w (x : ℝ) := (l : ℝ) * x ^ (l - 1) * u x + x ^ l * v x
  refine ⟨w, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((hasDerivAt_pow l x).hasDerivWithinAt.mul (hv x hx))
  · have hx' : x ∈ Icc 0 R := Ioc_subset_Icc_self hx
    have d := (((hasDerivAt_pow (l - 1) x).hasDerivWithinAt.const_mul (l : ℝ)).mul
      (hv x hx')).add ((hasDerivAt_pow l x).hasDerivWithinAt.mul (hd x hx))
    refine d.congr_deriv ?_
    rw [hf x (mode_mem_signed hR.le hx')]
    simp only [w, Algebra.algebraMap_self, RingHom.id_apply]
    rcases l with _ | _ | k
    · norm_num
    · norm_num
      field_simp [hx.1.ne']
      ring
    · simp only [Nat.add_one_sub_one, Nat.cast_succ, pow_succ]
      field_simp [hx.1.ne']
      ring

open scoped Topology in
/-- A regular shot is controlled by its initial value and the supremum bound
for its forcing quotient. The estimate is uniform in the degree for fixed
bounds on the quotient equation's coefficients. -/
theorem IsRegularCenterSolution.abs_le_forcing_gronwall
    {l : ℕ} {R a B M : ℝ} (hR : 0 < R) {f c₁ c₀ u v : ℝ → ℝ}
    (hs : IsRegularCenterSolution l R a f c₁ c₀ u v)
    (hf : ContinuousOn f (Icc (-R) R))
    (h₁ : ContinuousOn c₁ (Icc (-R) R)) (h₀ : ContinuousOn c₀ (Icc (-R) R))
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc 0 R, |c₁ x| ≤ B ∧ |c₀ x| ≤ B)
    (hm : ∀ x ∈ Icc 0 R, |f x| ≤ M) :
    ∀ x ∈ Icc 0 R, |u x| ≤ gronwallBound |a| (1 + 2 * B) M R ∧
      |v x| ≤ gronwallBound |a| (1 + 2 * B) M R := by
  let g := regularCenterSource f c₁ c₀ u v
  let E (x : ℝ) := |a| + ∫ t in (0 : ℝ)..x, (|v t| + |g t|)
  have sub : Icc 0 R ⊆ Icc (-R) R := fun _ hx => mode_mem_signed hR.le hx
  have hv := hs.continuous_velocity.mono sub
  have hu := (HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position).mono sub
  have hg : ContinuousOn g (Icc 0 R) :=
    (hf.mono sub).add ((h₁.mono sub).mul hv) |>.add ((h₀.mono sub).mul hu)
  have hsum : ContinuousOn (fun t => |v t| + |g t|) (Icc 0 R) := hv.abs.add hg.abs
  have bounds (x : ℝ) (hx : x ∈ Icc 0 R) : |u x| ≤ E x ∧ |v x| ≤ E x := by
    have hsub : Icc 0 x ⊆ Icc 0 R := Icc_subset_Icc_right hx.2
    have hvi := (hv.abs.mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.1
    have hgi := (hg.abs.mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.1
    have hnv := intervalIntegral.integral_nonneg_of_forall (μ := volume) hx.1 (fun t => abs_nonneg (v t))
    have hng := intervalIntegral.integral_nonneg_of_forall (μ := volume) hx.1 (fun t => abs_nonneg (g t))
    have he : E x = |a| + (∫ t in (0 : ℝ)..x, |v t|) + (∫ t in (0 : ℝ)..x, |g t|) := by
      dsimp only [E]
      rw [intervalIntegral.integral_add hvi hgi, add_assoc]
    have hvb : |v x| ≤ ∫ t in (0 : ℝ)..x, |g t| := by
      by_cases hx0 : x = 0
      · simp [hx0, hs.velocity_zero]
      have hvEq : v x = modeIntegral l g x := (hs.integral_eqs hR.le hf h₁ h₀).2 (sub hx)
      rw [hvEq, modeIntegral_eq_inv_pow_smul l g hx0]
      change |(x ^ (2 * l + 2))⁻¹ * (∫ t in (0 : ℝ)..x, t ^ (2 * l + 2) * g t)| ≤ _
      have hweight : 0 ≤ (x ^ (2 * l + 2))⁻¹ := inv_nonneg.mpr (pow_nonneg hx.1 _)
      rw [abs_mul, abs_of_nonneg hweight]
      calc
        _ ≤ (x ^ (2 * l + 2))⁻¹ * (∫ t in (0 : ℝ)..x, |t ^ (2 * l + 2) * g t|) :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hx.1) hweight
        _ ≤ (x ^ (2 * l + 2))⁻¹ * (∫ t in (0 : ℝ)..x, x ^ (2 * l + 2) * |g t|) := by
          apply mul_le_mul_of_nonneg_left _ hweight
          apply intervalIntegral.integral_mono_on hx.1
            (((continuousOn_id.pow _).mul (hg.mono hsub)).abs.intervalIntegrable_of_Icc (μ := volume) hx.1)
            (hgi.const_mul _)
          intro t ht
          change |t ^ (2 * l + 2) * g t| ≤ _
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) (abs_nonneg _)
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
    refine ⟨?_, by linarith only [he, hvb, hnv, abs_nonneg a]⟩
    rw [(hs.integral_eqs hR.le hf h₁ h₀).1 (sub hx)]
    calc
      _ ≤ |a| + |∫ t in (0 : ℝ)..x, v t| := abs_add_le _ _
      _ ≤ |a| + ∫ t in (0 : ℝ)..x, |v t| :=
        add_le_add_right (intervalIntegral.abs_integral_le_integral_abs hx.1) _
      _ ≤ E x := by linarith only [he, hng]
  have hed (x : ℝ) (hx : x ∈ Icc 0 R) :
      HasDerivWithinAt E (|v x| + |g x|) (Icc 0 R) x := by
    let _ : Fact (x ∈ Icc (0 : ℝ) R) := ⟨hx⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_right
      ((hsum.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1)
      (hsum.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hsum x hx)).const_add _
  have heg := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivWithinAt.continuousOn hed)
    (fun x (hx : x ∈ Ico 0 R) => (hed x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)))
    (show ‖E 0‖ ≤ |a| by simp [E, Real.norm_eq_abs])
    (K := 1 + 2 * B) (ε := M) (by
      intro x hx
      have hx' : x ∈ Icc 0 R := ⟨hx.1, hx.2.le⟩
      obtain ⟨bu, bv⟩ := bounds x hx'
      obtain ⟨b₁, b₀⟩ := hb x hx'
      have bg : |g x| ≤ M + B * E x + B * E x := calc
        _ ≤ |f x| + |c₁ x * v x| + |c₀ x * u x| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ _ := by
          rw [abs_mul, abs_mul]
          exact add_le_add (add_le_add (hm x hx')
            (mul_le_mul b₁ bv (abs_nonneg _) hB)) (mul_le_mul b₀ bu (abs_nonneg _) hB)
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans bu)]
      linarith only [bg, bv])
  intro x hx
  obtain ⟨bu, bv⟩ := bounds x hx
  have he := heg x hx
  rw [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans bu), sub_zero] at he
  have h := he.trans (gronwallBound_mono (abs_nonneg a) hM (by positivity) hx.2)
  exact ⟨bu.trans h, bv.trans h⟩

private theorem exists_smooth_agrees_on_closedBall {R S : ℝ}
    (hR : 0 < R) (hRS : R < S) {h : Space → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S)) :
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ EqOn h g (Metric.closedBall 0 R) := by
  let b : ContDiffBump (0 : Space) := ⟨R, (R + S) / 2, hR, by linarith⟩
  have hbS : b.rOut < S := by change (R + S) / 2 < S; linarith
  let g (y : Space) := b y * h y
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun y => by
    by_cases hy : y ∈ Metric.ball (0 : Space) S
    · exact b.contDiffAt.mul (hh.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    · have hy' : y ∈ (Metric.closedBall (0 : Space) b.rOut)ᶜ :=
        fun hm => hy (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hm).trans_lt hbS))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with z hz
      have hz' : b.rOut ≤ dist z 0 :=
        le_of_lt (lt_of_not_ge (fun hle => hz (Metric.mem_closedBall.mpr hle)))
      simp only [g, b.zero_of_le_dist hz', zero_mul]
  exact ⟨g, hg, fun y hy => by
    simp only [g, b.one_of_mem_closedBall hy, one_mul]⟩

private theorem exists_uniform_bound_projectedModeForcing_mul_pow_of_contDiff
    {R : ℝ} {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) {p : Space}, ‖p‖ = 1 → ∀ x ∈ Icc (-R) R,
      |projectedModeForcing l p g x| * (1 + (l : ℝ)) ^ j ≤ C := by
  let G (x : ℝ) (y : Space) := g (x • y)
  have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
    hg.comp (contDiff_fst.smul contDiff_snd)
  have hc : IsCompact (Icc (-R) R ×ˢ Metric.sphere (0 : Space) 1) :=
    isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨A, hA⟩ := hc.bddAbove_image (f := fun z : ℝ × Space => |G z.1 z.2|)
    hG.continuous.abs.continuousOn
  have hΔ := contDiff_uncurry_iterate_sphericalLaplaceAt hG j
  obtain ⟨B, hB⟩ := hc.bddAbove_image
    (f := fun z : ℝ × Space => |(sphericalLaplaceAt^[j]) (G z.1) z.2|)
    hΔ.continuous.abs.continuousOn
  refine ⟨max 0 (max A B), le_max_left _ _, fun l p hp x hx => ?_⟩
  have hslice : ContDiff ℝ ∞ (G x) := hG.comp (contDiff_const.prodMk contDiff_id)
  change |zonalIntegral (legendre l) (G x) p| * (1 + (l : ℝ)) ^ j ≤ _
  exact (abs_zonalIntegral_legendre_mul_pow_le hslice j
    (fun η => hA (mem_image_of_mem _ (show (x, (η : Space)) ∈
      Icc (-R) R ×ˢ Metric.sphere (0 : Space) 1 from ⟨hx, η.property⟩)))
    (fun η => hB (mem_image_of_mem _ (show (x, (η : Space)) ∈
      Icc (-R) R ×ˢ Metric.sphere (0 : Space) 1 from ⟨hx, η.property⟩))) l hp).trans (le_max_right _ _)

/-- Uniform rapid decay of the actual forcing coefficients on the closed radial
interval, simultaneously for every degree and every unit projection axis. -/
theorem exists_uniform_bound_projectedModeForcing_mul_pow {R S : ℝ}
    (hR : 0 < R) (hRS : R < S) {h : Space → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) {p : Space}, ‖p‖ = 1 → ∀ x ∈ Icc (-R) R,
      |projectedModeForcing l p h x| * (1 + (l : ℝ)) ^ j ≤ C := by
  obtain ⟨g, hg, he⟩ := exists_smooth_agrees_on_closedBall hR hRS hh
  obtain ⟨C, hC, hb⟩ := exists_uniform_bound_projectedModeForcing_mul_pow_of_contDiff
    (R := R) hg j
  refine ⟨C, hC, fun l p hp x hx => ?_⟩
  have hproj : projectedModeForcing l p h x = projectedModeForcing l p g x := by
    unfold projectedModeForcing
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    have hη : ‖(η : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp η.property
    have hm : x • (η : Space) ∈ Metric.closedBall (0 : Space) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hη, mul_one, Real.norm_eq_abs]
      exact abs_le.mpr hx
    dsimp only
    rw [he hm]
  rw [hproj]
  exact hb l hp x hx

private theorem IsRegularCenterSolution.add_scaled_homogeneous
    {l : ℕ} {R a : ℝ} {f c₁ c₀ u v U V : ℝ → ℝ}
    (hs : IsRegularCenterSolution l R a f c₁ c₀ u v)
    (hH : IsRegularCenterSolution l R 1 0 c₁ c₀ U V) (k : ℝ) :
    IsRegularCenterSolution l R (a + k) f c₁ c₀
      (fun x => u x + k * U x) (fun x => v x + k * V x) := by
  refine ⟨by simp only [hs.value_zero, hH.value_zero, mul_one],
    by simp only [hs.velocity_zero, hH.velocity_zero, mul_zero, add_zero],
    hs.continuous_velocity.add (continuousOn_const.mul hH.continuous_velocity),
    fun x hx => (hs.hasDerivWithinAt_position x hx).add
      ((hH.hasDerivWithinAt_position x hx).const_mul k), ?_⟩
  intro x hx hx0
  refine ((hs.hasDerivWithinAt_velocity x hx hx0).add
    ((hH.hasDerivWithinAt_velocity x hx hx0).const_mul k)).congr_deriv ?_
  simp only [regularCenterSource, Pi.zero_apply]
  ring

/-- The central-value-one homogeneous mode supplies the boundary correction.
Its outer trace is the nonresonance condition. The forcing size bounds
the actual projected forcing divided by the degree power on positive radii.
The resulting bound controls both the quotient and its velocity up to the axis. -/
theorem exists_dirichlet_regularModeSolution_projected_forcing
    (l : ℕ) {p : Space} (hp : ‖p‖ = 1) {R S : ℝ} (hR : 0 < R) (hRS : R < S)
    {h : Space → ℝ} (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S))
    {c₀ c₁ U V : ℝ → ℝ} (hH : IsRegularCenterSolution l R 1 0 c₁ c₀ U V)
    (htrace : U R ≠ 0)
    (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-R) R)) (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-R) R))
    (e₀ : ∀ x ∈ Icc (-R) R, c₀ (-x) = c₀ x)
    (e₁ : ∀ x ∈ Icc (-R) R, c₁ (-x) = -c₁ x)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc 0 R, |c₁ x| ≤ B ∧ |c₀ x| ≤ B)
    (hm : ∀ x ∈ Ioc 0 R, |projectedModeForcing l p h x| ≤ x ^ l * M) :
    ∃ (f u v : ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ f ∧ Function.Even f ∧
      (∀ x ∈ Icc (-R) R, projectedModeForcing l p h x = x ^ l * f x) ∧
      IsRegularCenterSolution l R a f c₁ c₀ u v ∧ RegularModeSolution l R c₀ c₁ f u ∧
      u R = 0 ∧
      (∀ (a' : ℝ) (u' v' : ℝ → ℝ), IsRegularCenterSolution l R a' f c₁ c₀ u' v' →
        u' R = 0 → a' = a ∧ EqOn u' u (Icc (-R) R) ∧ EqOn v' v (Icc (-R) R)) ∧
      (∀ x ∈ Icc 0 R,
        |u x| ≤ (1 + |U x| / |U R|) * gronwallBound 0 (1 + 2 * B) M R ∧
        |v x| ≤ (1 + |V x| / |U R|) * gronwallBound 0 (1 + 2 * B) M R) := by
  obtain ⟨f, hf, ef, hfactor⟩ := exists_even_projectedModeForcing_quotient_on_Icc l hp hR hRS hh
  obtain ⟨u₀, v₀, hs₀, _⟩ := exists_regularCenterSolution_on_Icc l hR 0
    hf.continuous.continuousOn h₁.continuousOn h₀.continuousOn
  have hfM (x : ℝ) (hx : x ∈ Icc 0 R) : |f x| ≤ M := by
    have hpos (z : ℝ) (hz : z ∈ Ioc 0 R) : |f z| ≤ M := by
      have hzpow := pow_pos hz.1 l
      have hhM := hm z hz
      rw [hfactor z (mode_mem_signed hR.le (Ioc_subset_Icc_self hz)), abs_mul,
        abs_of_pos hzpow] at hhM
      exact le_of_mul_le_mul_left hhM hzpow
    exact ContinuousWithinAt.closure_le (by simpa only [closure_Ioc hR.ne] using hx)
      hf.continuous.abs.continuousWithinAt continuousWithinAt_const hpos
  have hshot := hs₀.abs_le_forcing_gronwall hR hf.continuous.continuousOn
    h₁.continuousOn h₀.continuousOn hB hM hb hfM
  let k := -u₀ R / U R
  have hs := hs₀.add_scaled_homogeneous hH k
  have hk : u₀ R + k * U R = 0 := by
    dsimp only [k]
    rw [div_mul_cancel₀ _ htrace, add_neg_cancel]
  have hfix : |u₀ R| ≤ gronwallBound 0 (1 + 2 * B) M R := by
    simpa only [abs_zero] using (hshot R ⟨hR.le, le_rfl⟩).1
  have hBnd (y z : ℝ) (hy : |y| ≤ gronwallBound 0 (1 + 2 * B) M R) :
      |y + k * z| ≤ (1 + |z| / |U R|) * gronwallBound 0 (1 + 2 * B) M R := calc
    _ ≤ |y| + |k| * |z| := by simpa only [abs_mul] using abs_add_le y (k * z)
    _ = |y| + (|z| / |U R|) * |u₀ R| := by
      dsimp only [k]
      rw [abs_div, abs_neg]
      ring
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add hy (mul_le_mul_of_nonneg_left hfix (by positivity))
  refine ⟨f, _, _, 0 + k, hf, ef, hfactor, hs,
    hs.regularModeSolution hR hf.contDiffOn h₁ h₀ (fun x _ => ef x) e₁ e₀, hk, ?_, ?_⟩
  · intro a' u' v' hs' houter
    have hsA : IsRegularCenterSolution l R a' f c₁ c₀
        (fun x => u₀ x + a' * U x) (fun x => v₀ x + a' * V x) := by
      simpa only [zero_add] using hs₀.add_scaled_homogeneous hH a'
    have eqA := hs'.eqOn hsA hR hf.continuous.continuousOn h₁.continuousOn h₀.continuousOn
    have he := eqA.1 (show R ∈ Icc (-R) R from mode_mem_signed hR.le ⟨hR.le, le_rfl⟩)
    change u' R = u₀ R + a' * U R at he
    have ha : a' = k := mul_right_cancel₀ htrace (by linarith only [he, houter, hk])
    simpa only [ha, zero_add] using
      (show a' = k ∧ EqOn u' (fun x => u₀ x + a' * U x) (Icc (-R) R) ∧
        EqOn v' (fun x => v₀ x + a' * V x) (Icc (-R) R) from ⟨ha, eqA⟩)
  · intro x hx
    obtain ⟨bu, bv⟩ := hshot x hx
    rw [abs_zero] at bu bv
    exact ⟨hBnd (u₀ x) (U x) bu, hBnd (v₀ x) (V x) bv⟩

/-- The regular quotient reconstructs a smooth Cartesian mode for any smooth
solid harmonic, including at the center of the ball. -/
theorem RegularModeSolution.contDiffOn_solid_mode
    {l : ℕ} {R : ℝ} (hR : 0 < R) {c₀ c₁ f u : ℝ → ℝ}
    (hu : RegularModeSolution l R c₀ c₁ f u)
    {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiffOn ℝ ∞ (fun x : Space => P x * u ‖x‖) (Metric.ball 0 R) := by
  apply contDiffOn_solid_mul_even_comp_norm hR hP (hu.smooth.mono Ioo_subset_Icc_self)
  intro x hx
  rcases le_total 0 x with hx₀ | hx₀
  · exact hu.even x ⟨hx₀, hx.2.le⟩
  · simpa only [neg_neg] using (hu.even (-x) ⟨neg_nonneg.mpr hx₀,
      neg_le.mp hx.1.le⟩).symm

private theorem summable_inv_succ_sq : Summable (fun l : ℕ => ((1 + (l : ℝ)) ^ 2)⁻¹) := by
  have hp₂ := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
  refine (hp₂.comp_injective Nat.succ_injective).congr fun n => ?_
  change ((↑(n.succ) : ℝ) ^ 2)⁻¹ = ((1 + (n : ℝ)) ^ 2)⁻¹
  rw [Nat.cast_succ, add_comm]

/-- Even after inserting the degree multiplicity, partial sums of the projected
forcing coefficients converge uniformly on the signed radial interval. -/
theorem tendstoUniformlyOn_sum_projectedModeForcing {R S : ℝ}
    (hR : 0 < R) (hRS : R < S) {h : Space → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S)) {p : Space} (hp : ‖p‖ = 1) :
    TendstoUniformlyOn
      (fun N x => ∑ l ∈ Finset.range N, (2 * (l : ℝ) + 1) * projectedModeForcing l p h x)
      (fun x => ∑' l : ℕ, (2 * (l : ℝ) + 1) * projectedModeForcing l p h x)
      Filter.atTop (Icc (-R) R) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_bound_projectedModeForcing_mul_pow hR hRS hh 3
  apply tendstoUniformlyOn_tsum_nat (summable_inv_succ_sq.mul_left (2 * C))
  intro l x hx
  have hpos : 0 < 1 + (l : ℝ) := by positivity
  have hdeg : 0 ≤ 2 * (l : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdeg]
  have hbound := hb l hp x hx
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hpos 2)).mpr
  change (2 * (l : ℝ) + 1) * |projectedModeForcing l p h x| * (1 + (l : ℝ)) ^ 2 ≤ 2 * C
  calc
    _ ≤ (2 * (1 + (l : ℝ))) * |projectedModeForcing l p h x| * (1 + (l : ℝ)) ^ 2 := by
      gcongr
      linarith
    _ = 2 * (|projectedModeForcing l p h x| * (1 + (l : ℝ)) ^ 3) := by ring
    _ ≤ 2 * C := by gcongr

open scoped Topology in
private theorem second_deriv_nonpos_at_mode_max {R x d : ℝ} {w v : ℝ → ℝ}
    (hx : x ∈ Ioo 0 R) (hm : IsMaxOn w (Icc 0 R) x)
    (hw : ContinuousOn w (Icc 0 R)) (hd : ∀ y ∈ Ioo 0 R, HasDerivAt w (v y) y)
    (hv : HasDerivAt v d x) : d ≤ 0 := by
  by_contra! hpos
  have hmem : Icc (0 : ℝ) R ∈ 𝓝 x :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  have hz := (hm.isLocalMax hmem).hasDerivAt_eq_zero (hd x hx)
  have hnear : ∀ᶠ y in 𝓝[>] x, 0 < v y := by
    have hsubset : Ioi x ⊆ ({x} : Set ℝ)ᶜ := fun y hy => ne_of_gt hy
    filter_upwards [(hv.tendsto_slope.eventually (eventually_gt_nhds hpos)).filter_mono
      (nhdsWithin_mono _ hsubset), self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field, hz, sub_zero] at hy
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hy
  obtain ⟨b, hb, hsub⟩ := (nhdsGT_basis x).mem_iff.mp hnear
  let z := (x + min b R) / 2
  have hmin : x < min b R := lt_min hb hx.2
  have hxz : x < z := by dsimp only [z]; linarith
  have hzb : z < min b R := by dsimp only [z]; linarith
  have hzR := hzb.trans_le (min_le_right b R)
  have hzz : Icc x z ⊆ Icc 0 R := Icc_subset_Icc hx.1.le hzR.le
  obtain ⟨y, hy, hdy⟩ := exists_hasDerivAt_eq_slope w v hxz (hw.mono hzz)
    (fun y hy => hd y ⟨hx.1.trans hy.1, hy.2.trans hzR⟩)
  have hpy : 0 < v y := hsub ⟨hy.1, hy.2.trans (hzb.trans_le (min_le_left b R))⟩
  have hn : w z - w x ≤ 0 := sub_nonpos.mpr (hm (hzz ⟨hxz.le, le_rfl⟩))
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hxz.le))) (hdy ▸ hpy)

open scoped Topology in
private theorem mode_le_of_positive_potential
    {R μ M : ℝ} (hR : 0 < R) (hμ : 0 < μ) (hM : 0 ≤ M)
    {w v forcing drift potential : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 R)) (hzero : w 0 = 0) (htrace : w R = 0)
    (hd : ∀ y ∈ Ioo 0 R, HasDerivAt w (v y) y)
    (hv : ∀ y ∈ Ioo 0 R, HasDerivAt v
      (forcing y + drift y * v y + potential y * w y) y)
    (hpot : ∀ y ∈ Ioo 0 R, μ ≤ potential y)
    (hforce : ∀ y ∈ Ioo 0 R, -M ≤ forcing y) :
    ∀ x ∈ Icc 0 R, w x ≤ M / μ := by
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hR.le⟩ hw
  suffices hbound : w y ≤ M / μ from fun x hx => (hm hx).trans hbound
  by_contra! hylarge
  have hypos := (div_nonneg hM hμ.le).trans_lt hylarge
  have hyint : y ∈ Ioo 0 R := ⟨hy.1.lt_of_ne (fun h => by rw [← h, hzero] at hypos; exact (lt_irrefl _ hypos)),
    hy.2.lt_of_ne (fun h => by rw [h, htrace] at hypos; exact (lt_irrefl _ hypos))⟩
  have hmem : Icc (0 : ℝ) R ∈ 𝓝 y :=
    Filter.mem_of_superset (Ioo_mem_nhds hyint.1 hyint.2) Ioo_subset_Icc_self
  have hz := (hm.isLocalMax hmem).hasDerivAt_eq_zero (hd y hyint)
  have hdd := second_deriv_nonpos_at_mode_max hyint hm hw hd (hv y hyint)
  rw [hz, mul_zero, add_zero] at hdd
  have hbig : M < μ * w y := by rw [mul_comm]; exact (div_lt_iff₀ hμ).mp hylarge
  have hle := mul_le_mul_of_nonneg_right (hpot y hyint) hypos.le
  linarith only [hdd, hle, hbig, hforce y hyint]

open scoped Topology in
/-- A positive lower bound on the physical mode potential gives a Dirichlet
supremum estimate directly in terms of the projected forcing. This applies
in every positive degree and uses no norm of the divided forcing. -/
theorem RegularModeSolution.abs_mode_le_of_positive_potential
    {l : ℕ} (hl : 0 < l) {R μ M : ℝ} (hR : 0 < R) (hμ : 0 < μ) (hM : 0 ≤ M)
    {c₀ c₁ f u : ℝ → ℝ} {p : Space} {h : Space → ℝ}
    (hu : RegularModeSolution l R c₀ c₁ f u) (htrace : u R = 0)
    (hf : ∀ x ∈ Icc (-R) R, projectedModeForcing l p h x = x ^ l * f x)
    (hpot : ∀ x ∈ Ioo 0 R,
      μ ≤ c₀ x + (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 - (l : ℝ) * c₁ x / x)
    (hm : ∀ x ∈ Ioo 0 R, |projectedModeForcing l p h x| ≤ M) :
    ∀ x ∈ Icc 0 R, |x ^ l * u x| ≤ M / μ := by
  obtain ⟨v, hd, hv⟩ := hu.projected_forcing_equation hR hf
  let w (x : ℝ) := x ^ l * u x
  have hzero : w 0 = 0 := by simp only [w, zero_pow hl.ne', zero_mul]
  have houter : w R = 0 := by simp only [w, htrace, mul_zero]
  have hw : ContinuousOn w (Icc 0 R) := HasDerivWithinAt.continuousOn hd
  have hn (x : ℝ) (hx : x ∈ Ioo 0 R) : Icc (0 : ℝ) R ∈ 𝓝 x :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  have hd' (x : ℝ) (hx : x ∈ Ioo 0 R) := (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (hn x hx)
  have hv' (x : ℝ) (hx : x ∈ Ioo 0 R) := (hv x ⟨hx.1, hx.2.le⟩).hasDerivAt (hn x hx)
  have hupp := mode_le_of_positive_potential hR hμ hM hw hzero houter hd' hv' hpot
    (fun x hx => (abs_le.mp (hm x hx)).1)
  have hlow := mode_le_of_positive_potential hR hμ hM hw.neg
    (neg_eq_zero.mpr hzero) (neg_eq_zero.mpr houter) (fun x hx => (hd' x hx).neg)
    (forcing := fun x => -projectedModeForcing l p h x)
    (drift := fun x => c₁ x - 2 / x)
    (potential := fun x => c₀ x + (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 - (l : ℝ) * c₁ x / x)
    (fun x hx => (hv' x hx).neg.congr_deriv (by simp only [Pi.neg_apply, w]; ring)) hpot
    (fun x hx => neg_le_neg (abs_le.mp (hm x hx)).2)
  exact fun x hx => abs_le.mpr ⟨neg_le.mp (hlow x hx), hupp x hx⟩

/-- Positivity of the physical mode potential rules out a zero outer trace of the
center-normalized homogeneous solution in every positive degree. -/
theorem IsRegularCenterSolution.outer_ne_zero_of_positive_potential
    {l : ℕ} (hl : 0 < l) {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    {c₀ c₁ U V : ℝ → ℝ} (hs : IsRegularCenterSolution l R 1 0 c₁ c₀ U V)
    (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-R) R)) (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-R) R))
    (e₀ : ∀ x ∈ Icc (-R) R, c₀ (-x) = c₀ x)
    (e₁ : ∀ x ∈ Icc (-R) R, c₁ (-x) = -c₁ x)
    (hpot : ∀ x ∈ Ioo 0 R,
      μ ≤ c₀ x + (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 - (l : ℝ) * c₁ x / x) :
    U R ≠ 0 := by
  intro htrace
  have hu := hs.regularModeSolution hR contDiffOn_const h₁ h₀ (fun _ _ => rfl) e₁ e₀
  have hz (x : ℝ) : projectedModeForcing l (0 : Space) (0 : Space → ℝ) x = 0 := by
    simp only [projectedModeForcing, Pi.zero_apply, mul_zero, integral_zero]
  have hb := hu.abs_mode_le_of_positive_potential hl hR hμ (M := 0) le_rfl (p := 0) (h := 0) htrace
    (fun x _ => by simp only [hz, Pi.zero_apply, mul_zero]) hpot
    (fun x _ => by rw [hz, abs_zero])
  have he (x : ℝ) (hx : x ∈ Ioc 0 R) : U x = 0 := by
    have h := hb x (Ioc_subset_Icc_self hx)
    rw [zero_div, abs_nonpos_iff] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx.1.ne')
  have hc := hu.smooth.continuousOn.mono (fun _ hx => mode_mem_signed hR.le hx)
  have hcl : (0 : ℝ) ∈ closure (Ioc 0 R) := by
    rw [closure_Ioc hR.ne]
    exact ⟨le_rfl, hR.le⟩
  have hc₀ : ContinuousWithinAt U (Ioc 0 R) 0 :=
    (hc 0 ⟨le_rfl, hR.le⟩).mono Ioc_subset_Icc_self
  have hle := ContinuousWithinAt.closure_le hcl hc₀
    (continuousWithinAt_const (b := (0 : ℝ))) (fun x hx => (he x hx).le)
  rw [hs.value_zero] at hle
  exact (not_le_of_gt zero_lt_one) hle

/-- A degree-independent positive potential bound transfers rapid forcing decay
to the boundary-normalized physical modes. The estimate is uniform down to
the axis and supplies a summable majorant after any fixed polynomial weighting. -/
theorem exists_uniform_bound_dirichlet_mode_mul_pow
    {R S μ : ℝ} (hR : 0 < R) (hRS : R < S) (hμ : 0 < μ)
    {p : Space} (hp : ‖p‖ = 1) {h : Space → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S)) (j L : ℕ)
    {c₀ c₁ f u : ℕ → ℝ → ℝ}
    (hL : 0 < L)
    (hu : ∀ l ≥ L, RegularModeSolution l R (c₀ l) (c₁ l) (f l) (u l))
    (htrace : ∀ l ≥ L, u l R = 0)
    (hf : ∀ l ≥ L, ∀ x ∈ Icc (-R) R, projectedModeForcing l p h x = x ^ l * f l x)
    (hpot : ∀ l ≥ L, ∀ x ∈ Ioo 0 R,
      μ ≤ c₀ l x + (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 - (l : ℝ) * c₁ l x / x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l ≥ L, ∀ x ∈ Icc 0 R,
      |x ^ l * u l x| * (1 + (l : ℝ)) ^ j ≤ C := by
  obtain ⟨C, hC, hc⟩ := exists_uniform_bound_projectedModeForcing_mul_pow hR hRS hh j
  refine ⟨C / μ, div_nonneg hC hμ.le, fun l hl x hx => ?_⟩
  have hd : 0 < (1 + (l : ℝ)) ^ j := by positivity
  have hm (y : ℝ) (hy : y ∈ Ioo 0 R) :
      |projectedModeForcing l p h y| ≤ C / (1 + (l : ℝ)) ^ j :=
    (le_div_iff₀ hd).mpr (hc l hp y (mode_mem_signed hR.le (Ioo_subset_Icc_self hy)))
  have hsol := (hu l hl).abs_mode_le_of_positive_potential (hL.trans_le hl) hR hμ
    (div_nonneg hC hd.le) (htrace l hl) (hf l hl) (hpot l hl) hm x hx
  calc
    _ ≤ (C / (1 + (l : ℝ)) ^ j / μ) * (1 + (l : ℝ)) ^ j :=
      mul_le_mul_of_nonneg_right hsol hd.le
    _ = C / μ := by field_simp

/-- The physical Dirichlet modes in a positive-potential tail sum uniformly on
the closed radial interval after multiplication by any fixed degree power. -/
theorem tendstoUniformlyOn_sum_dirichlet_modes
    {R S μ : ℝ} (hR : 0 < R) (hRS : R < S) (hμ : 0 < μ)
    {p : Space} (hp : ‖p‖ = 1) {h : Space → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S)) (j L : ℕ)
    {c₀ c₁ f u : ℕ → ℝ → ℝ}
    (hL : 0 < L)
    (hu : ∀ l ≥ L, RegularModeSolution l R (c₀ l) (c₁ l) (f l) (u l))
    (htrace : ∀ l ≥ L, u l R = 0)
    (hf : ∀ l ≥ L, ∀ x ∈ Icc (-R) R, projectedModeForcing l p h x = x ^ l * f l x)
    (hpot : ∀ l ≥ L, ∀ x ∈ Ioo 0 R,
      μ ≤ c₀ l x + (l : ℝ) * ((l : ℝ) + 1) / x ^ 2 - (l : ℝ) * c₁ l x / x) :
    TendstoUniformlyOn
      (fun N x => ∑ n ∈ Finset.range N, (1 + ((n + L : ℕ) : ℝ)) ^ j * (x ^ (n + L) * u (n + L) x))
      (fun x => ∑' n : ℕ, (1 + ((n + L : ℕ) : ℝ)) ^ j * (x ^ (n + L) * u (n + L) x))
      Filter.atTop (Icc 0 R) := by
  obtain ⟨C, _, hb⟩ := exists_uniform_bound_dirichlet_mode_mul_pow hR hRS hμ hp hh
    (j + 2) L hL hu htrace hf hpot
  have hinj : Function.Injective (fun n : ℕ => n + L) :=
    fun _ _ h => Nat.add_right_cancel h
  have hsum := summable_inv_succ_sq.comp_injective hinj
  apply tendstoUniformlyOn_tsum_nat (hsum.mul_left C)
  intro n x hx
  have hpos : 0 < 1 + ((n + L : ℕ) : ℝ) := by positivity
  have h := hb (n + L) (Nat.le_add_left L n) x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hpos.le _)]
  change _ ≤ C * ((1 + ((n + L : ℕ) : ℝ)) ^ 2)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hpos 2)).mpr
  rw [mul_comm ((1 + ((n + L : ℕ) : ℝ)) ^ j), mul_assoc, ← pow_add]
  exact h

end NLW
