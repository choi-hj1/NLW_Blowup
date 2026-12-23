module

public import NLW.Angular.HeatDuhamel
public import NLW.Angular.SourceProjection

import NLW.Angular.MeanTimeDecay
import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fubini for a single Legendre heat mode -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff

namespace NLW

private theorem integrableOn_inverse_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => ((1 + t / b) ^ 2)⁻¹) (Ioi a) := by
  let w (t : ℝ) := ((1 + max t 0 / b) ^ 2)⁻¹
  have hw : Continuous w :=
    ((continuous_const.add ((continuous_id.max continuous_const).div_const b)).pow 2).inv₀
      (fun t => pow_ne_zero _ (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (le_max_right t 0) hb.le)).ne')
  have heq (t : ℝ) (ht : t ∈ Ioi a) : w t = ((1 + t / b) ^ 2)⁻¹ := by
    dsimp only [w]
    rw [max_eq_left (ha.trans ht.le)]
  have hi := (integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay hb ha hw 0
    (M := 1) (fun t ht => by
      rw [Nat.zero_add, one_mul, heq t ht, abs_of_nonneg (by positivity)])).1
  exact hi.congr_fun heq measurableSet_Ioi

private theorem dominated_sphere_integral {ν : Measure ℝ} [SFinite ν]
    {F : ℝ → UnitSphere → ℝ} {K : UnitSphere → ℝ} {W : ℝ → ℝ}
    (hF : Continuous (uncurry F)) (hK : Continuous K) (hK₁ : ∀ z, |K z| ≤ 1)
    (hW : Integrable W ν) (hbound : ∀ᵐ t ∂ν, ∀ z, ‖F t z‖ ≤ W t) :
    Continuous (fun z => ∫ t, F t z ∂ν) ∧
      Integrable (fun z => K z * ∫ t, F t z ∂ν) sphereProb ∧
      (∫ t, ∫ z, K z * F t z ∂sphereProb ∂ν) =
        ∫ z, K z * (∫ t, F t z ∂ν) ∂sphereProb := by
  have hprod : Integrable (uncurry fun t z => K z * F t z) (ν.prod sphereProb) := by
    refine (hW.comp_fst sphereProb).mono'
      ((hK.comp continuous_snd).mul hF).aestronglyMeasurable ?_
    have hae := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := sphereProb)).ae hbound
    filter_upwards [hae] with p hp
    change ‖K p.2 * F p.1 p.2‖ ≤ W p.1
    rw [norm_mul, Real.norm_eq_abs (K p.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hK₁ p.2)).trans (hp p.2)
  have hcont := continuous_of_dominated (F := fun z t => F t z)
    (fun z => (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (fun z => hbound.mono fun _ ht => ht z) hW
    (Eventually.of_forall fun t => hF.comp (continuous_const.prodMk continuous_id))
  refine ⟨hcont, ?_, ?_⟩
  · simpa only [uncurry_apply_pair, integral_const_mul] using hprod.integral_prod_right
  · simpa only [integral_const_mul] using integral_integral_swap hprod

private theorem heat_mode_inverse_sphere_integral
    {f : ℝ → Space → ℝ} {μ b a x A : ℝ} {K : UnitSphere → ℝ}
    (hf : Continuous (uncurry f)) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hsize : ∀ t, a ≤ t → ∀ z : UnitSphere, |f t (z : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hK : Continuous K) (hK₁ : ∀ z, |K z| ≤ 1) :
    Continuous (fun z : UnitSphere => heatModeInverse μ b a (fun t => f t (z : Space)) x) ∧
      heatModeInverse μ b a (fun t => ∫ z : UnitSphere, K z * f t (z : Space) ∂sphereProb) x =
        ∫ z : UnitSphere, K z * heatModeInverse μ b a (fun t => f t (z : Space)) x ∂sphereProb := by
  let W (t : ℝ) := A * ((1 + t / b) ^ 2)⁻¹
  let p (t : ℝ) := Real.exp (μ * t)
  let q (t : ℝ) := p t * spectralCutoff ((b + t) * μ)
  have hW : IntegrableOn W (Ioi a) :=
    (integrableOn_inverse_square ha (zero_lt_one.trans_le hb)).const_mul A
  have hp : Continuous p := (continuous_const.mul continuous_id).rexp
  have hq : Continuous q := hp.mul
    (contDiff_spectralCutoff.continuous.comp ((continuous_const.add continuous_id).mul_const μ))
  have hfs : Continuous (uncurry (fun t (z : UnitSphere) => f t (z : Space))) :=
    hf.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hq₀ (t : ℝ) : 0 ≤ q t :=
    mul_nonneg (Real.exp_pos _).le (spectralCutoff_mem_Icc _).1
  have hqbound (t : ℝ) : q t ≤ Real.exp (2 - μ * b) := by
    by_cases ht : 2 ≤ |(b + t) * μ|
    · simp only [q, spectralCutoff_eq_zero ht, mul_zero]
      exact (Real.exp_pos _).le
    · have hu := (le_abs_self ((b + t) * μ)).trans (lt_of_not_ge ht).le
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (spectralCutoff_mem_Icc _).2).trans
        (Real.exp_le_exp.mpr (by linarith only [hu]))
  obtain ⟨hpc, hpi, hps⟩ := dominated_sphere_integral
    (F := fun t z => p t * f t (z : Space)) ((hp.comp continuous_fst).mul hfs) hK hK₁
    ((hW.mono_set (show Ioc a x ⊆ Ioi a from fun _ ht => ht.1)).const_mul (p x))
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ))
        (hsize t ht.1.le z) (abs_nonneg _) (Real.exp_pos _).le)
  obtain ⟨hqc, hqi, hqs⟩ := dominated_sphere_integral
    (F := fun t z => q t * f t (z : Space)) ((hq.comp continuous_fst).mul hfs) hK hK₁
    (hW.const_mul (Real.exp (2 - μ * b)))
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq₀ t)]
      exact mul_le_mul (hqbound t) (hsize t ht.le z) (abs_nonneg _) (Real.exp_pos _).le)
  have move_weight (c t : ℝ) :
      c * (∫ z : UnitSphere, K z * f t (z : Space) ∂sphereProb) =
        ∫ z : UnitSphere, K z * (c * f t (z : Space)) ∂sphereProb := by
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  refine ⟨?_, ?_⟩
  · simpa only [heatModeInverse, intervalIntegral.integral_of_le hx, Pi.sub_apply, p, q] using
      (hpc.sub hqc).const_mul (Real.exp (-μ * x))
  · simp only [heatModeInverse, intervalIntegral.integral_of_le hx]
    change Real.exp (-μ * x) *
        ((∫ t in Ioc a x, p t * (∫ z : UnitSphere, K z * f t (z : Space) ∂sphereProb)) -
          ∫ t in Ioi a, q t * (∫ z : UnitSphere, K z * f t (z : Space) ∂sphereProb)) =
      ∫ z : UnitSphere, K z * (Real.exp (-μ * x) *
        ((∫ t in Ioc a x, p t * f t (z : Space)) - ∫ t in Ioi a, q t * f t (z : Space))) ∂sphereProb
    simp_rw [move_weight, hps, hqs]
    rw [← integral_sub hpi hqi, ← integral_const_mul]
    congr 1
    funext z
    ring

/-- A jointly continuous source with uniform quadratic time decay gives a continuous
sphere input after application of the scalar heat inverse. -/
theorem continuous_heatModeInverse_unitSphere
    {f : ℝ → Space → ℝ} {μ b a x A : ℝ}
    (hf : Continuous (uncurry f)) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hsize : ∀ t, a ≤ t → ∀ z : UnitSphere, |f t (z : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹) :
    Continuous (fun z : UnitSphere => heatModeInverse μ b a (fun t => f t (z : Space)) x) :=
  (heat_mode_inverse_sphere_integral hf hμ ha hb hx hsize
    (K := fun _ => 1) continuous_const (fun _ => by rw [abs_one])).1

/-- For a single Legendre degree, the scalar heat inverse commutes with the angular
projection of a jointly continuous source with uniform quadratic time decay. -/
theorem heatModeInverse_heatSourceMode_eq_zonalIntegral
    {f : ℝ → Space → ℝ} {r b a x A : ℝ} (l : ℕ) (y : UnitSphere)
    (hf : Continuous (uncurry f)) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hsize : ∀ t, a ≤ t → ∀ z : UnitSphere, |f t (z : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹) :
    heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x =
      (2 * (l : ℝ) + 1) * zonalIntegral (legendre l)
        (fun z => heatModeInverse (zonalEigen r l) b a (fun t => f t z) x) (y : Space) := by
  let K (z : UnitSphere) := legendre l (inner ℝ (y : Space) (z : Space))
  have hK : Continuous K :=
    (contDiff_legendre l).continuous.comp ((innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal)
  have hK₁ (z : UnitSphere) : |K z| ≤ 1 := by
    apply abs_legendre_le_one
    have h := abs_real_inner_le_norm (y : Space) (z : Space)
    rwa [mem_sphere_zero_iff_norm.mp y.property, mem_sphere_zero_iff_norm.mp z.property, mul_one] at h
  have hμ : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  have hs := (heat_mode_inverse_sphere_integral hf hμ ha hb hx hsize hK hK₁).2
  change heatModeInverse (zonalEigen r l) b a
      (fun t => (2 * (l : ℝ) + 1) * ∫ z : UnitSphere, K z * f t (z : Space) ∂sphereProb) x = _
  rw [show zonalIntegral (legendre l)
        (fun z => heatModeInverse (zonalEigen r l) b a (fun t => f t z) x) (y : Space) =
        ∫ z : UnitSphere, K z * heatModeInverse (zonalEigen r l) b a (fun t => f t (z : Space)) x
          ∂sphereProb from rfl, ← hs]
  simp only [heatModeInverse]
  simp_rw [mul_left_comm _ (2 * (l : ℝ) + 1), intervalIntegral.integral_const_mul, integral_const_mul]
  ring

/-- The sphere input to the zonal integral is integrable for the sphere probability measure. -/
theorem integrable_heatModeInverse_unitSphere
    {f : ℝ → Space → ℝ} {μ b a x A : ℝ}
    (hf : Continuous (uncurry f)) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hsize : ∀ t, a ≤ t → ∀ z : UnitSphere, |f t (z : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹) :
    Integrable (fun z : UnitSphere => heatModeInverse μ b a (fun t => f t (z : Space)) x)
      sphereProb := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact (continuous_heatModeInverse_unitSphere hf hμ ha hb hx hsize).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- A smooth zonal kernel gives a smooth ambient output whenever the input is
continuous on the sphere. -/
theorem contDiff_zonalIntegral_of_continuous_unitSphere
    {k : ℝ → ℝ} {g : Space → ℝ} (hk : ContDiff ℝ ∞ k)
    (hg : Continuous (fun z : UnitSphere => g (z : Space))) :
    ContDiff ℝ ∞ (zonalIntegral k g) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let A (z : UnitSphere) : Space × ℝ := (z, g (z : Space))
  have hA : Continuous A := continuous_subtypeVal.prodMk hg
  have hinner : ContDiff ℝ ∞ (fun p : Space × (Space × ℝ) => inner ℝ p.1 p.2.1) :=
    contDiff_fst.inner ℝ (contDiff_fst.comp contDiff_snd)
  exact contDiff_compact_integral_image (μ := sphereProb) (A := A)
    (F := fun x z => k (inner ℝ x z.1) * z.2) hA
    ((hk.comp hinner).mul (contDiff_snd.comp contDiff_snd))

/-- The zonal formula for a single heat mode defines a smooth function of the
ambient center, including when the source is only jointly continuous. -/
theorem contDiff_zonalIntegral_heatModeInverse
    {f : ℝ → Space → ℝ} {r b a x A : ℝ} (l : ℕ)
    (hf : Continuous (uncurry f)) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hsize : ∀ t, a ≤ t → ∀ z : UnitSphere, |f t (z : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹) :
    ContDiff ℝ ∞ (fun y : Space => (2 * (l : ℝ) + 1) * zonalIntegral (legendre l)
      (fun z => heatModeInverse (zonalEigen r l) b a (fun t => f t z) x) y) := by
  have hμ : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  exact contDiff_const.mul (contDiff_zonalIntegral_of_continuous_unitSphere
    (contDiff_legendre l) (continuous_heatModeInverse_unitSphere hf hμ ha hb hx hsize))

end NLW
