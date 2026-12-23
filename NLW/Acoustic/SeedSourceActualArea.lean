module

public import NLW.Radial.JoinedLinearDefsMeasure
public import NLW.Acoustic.OddExponentParameter
import NLW.Radial.JoinedHighOrderActualFinal
import NLW.Radial.CutScale
import NLW.Angular.ZonalLaw
import all NLW.Radial.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted area of the outer interval

Lemma 5.2(ii). The area integral of a localized weight over the sphere is computed in the squared
chord distance `d_*²`, which is `|ω - ω_*|² / J²` in the paper. The localized weights are not
integrated against a small constant: the total mass of the outer interval for each of them is at
most a power of `1/ε`, while the area of the sphere is exponentially large.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell

section Sphere

/-- The integral of `1 / (1 + c (2 - 2 t))` over `[-1, 1]`. -/
private theorem integral_weight {c : ℝ} (hc : 0 < c) :
    ∫ t in (-1 : ℝ)..1, (1 + c * (2 - 2 * t))⁻¹ = Real.log (1 + 4 * c) / (2 * c) := by
  have hpos {t : ℝ} (ht : t ∈ uIcc (-1 : ℝ) 1) : 0 < 1 + c * (2 - 2 * t) := by
    rw [uIcc_of_le (by norm_num)] at ht
    have h := mul_nonneg hc.le (by linarith only [ht.2] : 0 ≤ 2 - 2 * t)
    linarith only [h]
  have hd (t : ℝ) (ht : t ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun t => -(Real.log (1 + c * (2 - 2 * t)) / (2 * c)))
        (1 + c * (2 - 2 * t))⁻¹ t := by
    have h₁ : HasDerivAt (fun t : ℝ => 1 + c * (2 - 2 * t)) (c * -(2 * 1)) t :=
      ((((hasDerivAt_id' t).const_mul 2).const_sub 2).const_mul c).const_add 1
    refine ((h₁.log (hpos ht).ne').div_const (2 * c)).fun_neg.congr_deriv ?_
    have := (hpos ht).ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · rw [show 1 + c * (2 - 2 * 1) = 1 by ring, show 1 + c * (2 - 2 * -1) = 1 + 4 * c by ring,
      Real.log_one]
    ring
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
    exact (hpos ht).ne'

/-- The integral of a localized weight over the unit sphere with its probability measure. -/
theorem lintegral_seedSource_weight {c : ℝ} (hc : 0 < c) (y : UnitSphere) :
    ∫⁻ z : UnitSphere, ENNReal.ofReal ((1 + c * ‖(z : Space) - y‖ ^ 2)⁻¹) ∂sphereProb =
      ENNReal.ofReal (Real.log (1 + 4 * c) / (4 * c)) := by
  have hn (z : UnitSphere) : ‖(z : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 z.property
  let g : ℝ → ℝ := fun t => (1 + c * (2 - 2 * t))⁻¹
  have hg : Measurable fun t => ENNReal.ofReal (g t) := by
    refine Measurable.ennreal_ofReal ?_
    fun_prop
  have hπ : Continuous fun z : UnitSphere => inner ℝ (y : Space) (z : Space) :=
    (innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal
  have h₁ : ∫⁻ z : UnitSphere, ENNReal.ofReal ((1 + c * ‖(z : Space) - y‖ ^ 2)⁻¹) ∂sphereProb =
      ∫⁻ t, ENNReal.ofReal (g t)
        ∂(Measure.map (fun z : UnitSphere => inner ℝ (y : Space) (z : Space)) sphereProb) := by
    rw [lintegral_map hg hπ.measurable]
    refine lintegral_congr fun z => ?_
    rw [norm_sub_sq_real, hn, hn, real_inner_comm]
    change _ = ENNReal.ofReal ((1 + c * (2 - 2 * inner ℝ (y : Space) (z : Space)))⁻¹)
    congr 4
    ring
  have hpos {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < 1 + c * (2 - 2 * t) := by
    have h := mul_nonneg hc.le (by linarith only [ht.2] : 0 ≤ 2 - 2 * t)
    linarith only [h]
  have hcont : ContinuousOn g (Icc (-1) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht => (hpos ht).ne'
  rw [h₁, map_inner_sphereProb_eq_uniform _ (hn y), lintegral_smul_measure,
    ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact isCompact_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (inv_pos.2 (hpos ht)).le),
    smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_weight hc]
  congr 1
  field_simp
  ring

end Sphere

section Mass

/-- The mass of a localized weight on the outer interval as a product. -/
private theorem outerMass_eq (q : JoinedParams) (y : UnitSphere) :
    q.outerMeasure (some y) univ = ENNReal.ofReal (q.right - q.left) *
      (ENNReal.ofReal (4 * Real.pi * q.S ^ 2) * ENNReal.ofReal (Real.log (1 + 4 *
        (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2) /
          (4 * (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2))) := by
  have hc : 0 < (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2 :=
    pow_pos (mul_pos (pow_pos q.eps_pos _) (Real.exp_pos _)) 2
  set c := (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2 with hc'
  let w : Space → ℝ≥0∞ := fun Y => ENNReal.ofReal (radialOuterRho q.ε q.ℓ q.α q.N₀ y Y)
  have hw : Measurable w :=
    (contDiff_radialOuterRho q.ε q.ℓ q.α q.N₀ y).continuous.measurable.ennreal_ofReal
  have hsphere : ∫⁻ Y, w Y ∂smallSphereMeasure q.S =
      ENNReal.ofReal (4 * Real.pi * q.S ^ 2) * ENNReal.ofReal (Real.log (1 + 4 * c) / (4 * c)) := by
    rw [smallSphereMeasure, lintegral_map hw measurable_subtypeVal, physicalSphereArea,
      lintegral_smul_measure, smul_eq_mul, ← lintegral_seedSource_weight hc y]
    rfl
  have hcell : ∫⁻ u, w u.2 ∂smallCellMeasure q.S = ∫⁻ Y, w Y ∂smallSphereMeasure q.S := by
    have h : AEMeasurable (fun u : Cell => w u.2) (smallCellMeasure q.S) :=
      (hw.comp measurable_snd).aemeasurable
    refine (lintegral_prod_symm (fun u : Cell => w u.2) h).trans (lintegral_congr fun Y => ?_)
    change ∫⁻ _ : ℝ × ℝ, w Y ∂_ = w Y
    rw [lintegral_const, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Real.volume_Icc]
    simp
  rw [JoinedParams.outerMeasure, joinedOuterMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← Measure.prod_restrict, Measure.restrict_univ]
  have h : AEMeasurable (fun z : Outer => w z.2.2)
      ((volume.restrict (Icc q.left q.right)).prod (smallCellMeasure q.S)) :=
    (hw.comp measurable_snd.snd).aemeasurable
  refine (lintegral_prod (fun z : Outer => w z.2.2) h).trans ?_
  change ∫⁻ _ in Icc q.left q.right, ∫⁻ u, w u.2 ∂smallCellMeasure q.S = _
  rw [hcell, hsphere, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_comm]

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h₁ := Real.add_one_le_exp (-(1 / 2) : ℝ)
  have h₂ : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have h₃ : 1 / 4 ≤ Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by
    nlinarith only [h₁]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos 1).le
  linarith only [h₂, h₄]

/-- The radius of the outer sphere and a localized weight at the interface. -/
private theorem sphere_div_le {q : JoinedParams} (hε : q.ε ≤ 1 / 4) (hK : q.K ≤ q.ε⁻¹)
    (hlog : 2 * q.xiCut ≤ 1 / q.ε + 1) (h₀ : 0 ≤ q.xiCut) :
    4 * Real.pi * q.S ^ 2 * (Real.log (1 + 4 *
        (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2) /
          (4 * (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2)) ≤
      48 * q.ε⁻¹ ^ (2 * q.N₀ + 4) := by
  have hε₀ := q.eps_pos
  have hα := q.alpha_pos
  have hL := q.L_pos
  have h1 : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε₀).2 (by linarith only [hε])
  set t := q.xiCut with ht
  set E := Real.exp (2 * t) with hE
  have hE₁ : 1 ≤ E := Real.one_le_exp (by linarith only [h₀])
  have hE₀ : 0 < E := Real.exp_pos _
  -- the loss in the exponent of the weight
  have hloss : 2 * q.ε ^ 3 * t ≤ 1 := by
    have h₂ : q.ε ^ 3 ≤ q.ε * (1 / 16) := by
      rw [pow_succ', mul_comm (q.ε)]
      nlinarith only [hε, hε₀, mul_pos hε₀ hε₀]
    have h₃ : q.ε ^ 3 * (2 * t) ≤ q.ε * (1 / 16) * (1 / q.ε + 1) :=
      mul_le_mul h₂ hlog (by linarith only [h₀]) (by positivity)
    have h₄ : q.ε * (1 / 16) * (1 / q.ε + 1) = (1 + q.ε) / 16 := by
      field_simp
    linarith only [h₃, h₄, hε]
  set c := (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * t)) ^ 2 with hc
  have hc₀ : 0 < c := pow_pos (mul_pos (pow_pos hε₀ _) (Real.exp_pos _)) 2
  have hc₁ : c = q.ε ^ (2 * q.N₀) * (E * Real.exp (-(2 * q.ε ^ 3 * t))) := by
    rw [hc, mul_pow, ← pow_mul, mul_comm q.N₀, hE, ← Real.exp_add, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hc₂ : c ≤ E := by
    rw [hc₁]
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hε₀.le (by linarith only [hε]))).trans
      (mul_le_of_le_one_right hE₀.le (Real.exp_le_one_iff.2 ?_))
    have := mul_nonneg (pow_pos hε₀ 3).le h₀
    linarith only [this]
  have hc₃ : q.ε ^ (2 * q.N₀) * E ≤ 4 * c := by
    have h₂ : Real.exp (2 * q.ε ^ 3 * t) ≤ 4 := (Real.exp_le_exp.2 hloss).trans exp_one_le_four
    have h₃ : Real.exp (-(2 * q.ε ^ 3 * t)) * Real.exp (2 * q.ε ^ 3 * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h₄ : 1 ≤ 4 * Real.exp (-(2 * q.ε ^ 3 * t)) := by
      have := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-(2 * q.ε ^ 3 * t))).le
      linarith only [this, h₃]
    rw [hc₁]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_pos (pow_pos hε₀ (2 * q.N₀)) hE₀).le
    linarith only [h₅]
  -- the logarithm
  have hlog₁ : Real.log (1 + 4 * c) ≤ 4 * q.ε⁻¹ := by
    have h₂ : Real.log (1 + 4 * c) ≤ Real.log (5 * E) :=
      Real.log_le_log (by positivity) (by linarith only [hc₂, hE₁])
    have h₃ : Real.log (5 * E) = Real.log 5 + 2 * t := by
      rw [Real.log_mul (by norm_num) hE₀.ne', hE, Real.log_exp]
    have h₄ : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h₅ : 4 ≤ q.ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε₀]
      linarith only [hε]
    rw [one_div] at hlog
    linarith only [h₂, h₃, h₄, h₅, hlog]
  -- the radius
  have hS : q.S ^ 2 ≤ q.ε⁻¹ ^ 3 * E / 4 := by
    have hκ (κ : ℝ) (h : 0 < κ) : Real.exp (2 * radialXi q.α q.L κ) = (q.α * q.L * κ)⁻¹ := by
      have h₂ := mul_radial_kappa_eq_exp (ξ := radialXi q.α q.L κ) hα.ne' hL.ne'
      rw [radialKappa_radialXi hα hL h] at h₂
      rw [h₂, ← Real.exp_neg]
      congr 1
      ring
    have h₂ : Real.exp (2 * radialXi q.α q.L 1) = q.K * E := by
      have h₃ := hκ q.K q.K_pos
      rw [hκ 1 one_pos, hE, ht, JoinedParams.xiCut, h₃, mul_one]
      have := q.K_pos.ne'
      have := hα.ne'
      have := hL.ne'
      field_simp
    have hpos : 0 < radialXi q.α q.L 1 := q.radialXi_pos one_pos (by linarith only [q.one_le_K])
    have h₃ : q.S ≤ Real.exp (radialXi q.α q.L 1) / 2 / q.ε := by
      change Real.sinh (radialXi q.α q.L 1) / q.ε ≤ _
      refine div_le_div_of_nonneg_right ?_ hε₀.le
      rw [Real.sinh_eq]
      linarith only [Real.exp_pos (-radialXi q.α q.L 1)]
    have h₄ : (Real.exp (radialXi q.α q.L 1) / 2 / q.ε) ^ 2 = q.ε⁻¹ ^ 2 * (q.K * E) / 4 := by
      rw [← h₂, two_mul, Real.exp_add]
      field_simp
      norm_num
    refine (pow_le_pow_left₀ q.S_pos.le h₃ 2).trans (h₄.trans_le ?_)
    have h₅ : q.ε⁻¹ ^ 2 * (q.K * E) ≤ q.ε⁻¹ ^ 2 * (q.ε⁻¹ * E) := by gcongr
    have h₆ : q.ε⁻¹ ^ 3 * E = q.ε⁻¹ ^ 2 * (q.ε⁻¹ * E) := by ring
    rw [h₆]
    linarith only [h₅]
  -- the product
  have hE₂ : E / c ≤ 4 * q.ε⁻¹ ^ (2 * q.N₀) := by
    rw [div_le_iff₀ hc₀]
    have h₂ : q.ε⁻¹ ^ (2 * q.N₀) * (q.ε ^ (2 * q.N₀) * E) = E := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε₀.ne', one_pow, one_mul]
    have h₃ := mul_le_mul_of_nonneg_left hc₃ (pow_pos (inv_pos.2 hε₀) (2 * q.N₀)).le
    rw [h₂] at h₃
    linarith only [h₃]
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hlog₀ : 0 ≤ Real.log (1 + 4 * c) := Real.log_nonneg (by linarith only [hc₀])
  calc 4 * Real.pi * q.S ^ 2 * (Real.log (1 + 4 * c) / (4 * c))
      ≤ 4 * 4 * (q.ε⁻¹ ^ 3 * E / 4) * (4 * q.ε⁻¹ / (4 * c)) := by gcongr
    _ = 4 * q.ε⁻¹ ^ 4 * (E / c) := by
        have := hc₀.ne'
        field_simp
    _ ≤ 4 * q.ε⁻¹ ^ 4 * (4 * q.ε⁻¹ ^ (2 * q.N₀)) := by gcongr
    _ = 16 * q.ε⁻¹ ^ (2 * q.N₀ + 4) := by ring
    _ ≤ _ := by
        have := pow_pos (inv_pos.2 hε₀) (2 * q.N₀ + 4)
        linarith only [this]

/-- Lemma 5.2(ii): for all small `ε`, every odd exponent in the rounding interval and all parameters
`q` with the weight exponent `N₀`, the total mass of the outer interval for the weight with any
center `ω_*` is at most `ε ^ (-(2 N₀ + 10))`. The weight one is not included. -/
theorem eventually_seedSource_outerMass {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
    |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
      q.α = 2 / ((p : ℝ) - 1) → ∀ y : UnitSphere,
        q.outerMeasure (some y) univ ≤ ENNReal.ofReal (q.ε⁻¹ ^ (2 * q.N₀ + 10)) := by
  filter_upwards [eventually_joinedActual_rounding hℓ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hround hε₄
  rintro p hodd hp q rfl rfl hα y
  obtain ⟨hα₀, hα₁, -, hr⟩ := hround p hodd hp
  rw [← hα] at hα₀ hα₁ hr
  have hε := q.eps_pos
  have hε₄ : q.ε ≤ 1 / 4 := hε₄.2.le
  have h4 : 4 ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith only [hε₄]
  have hK : q.K ≤ q.ε⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε q.eps_lt_one.le (by norm_num)
  have hX : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hxi : 2 * q.xiCut ≤ 1 / q.ε + 1 := by
    have h₁ : 2 * q.xiCut = Real.log (1 / (q.α * q.L * q.K)) := by
      change 2 * (Real.log (1 / (q.α * q.L * q.K)) / 2) = _
      ring
    have h₂ : Real.log (1 / (q.α * q.L * q.K)) ≤ Real.log (1 / (q.α * q.L)) := by
      refine Real.log_le_log (by have := q.K_pos; positivity) ?_
      exact one_div_le_one_div_of_le hX (le_mul_of_one_le_right hX.le q.one_le_K)
    have h₃ := (abs_le.1 hr).2
    change Real.log (1 / (q.α * q.L)) - 1 / q.ε ≤ q.α at h₃
    linarith only [h₁, h₂, h₃, hα₁]
  rw [outerMass_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (sub_nonneg.2 q.left_lt_right.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : q.right - q.left ≤ 4 * q.ε⁻¹ ^ 2 := by
    have h₂ : q.right - q.left = (4 * q.K - 1) * q.ε⁻¹ := by
      rw [JoinedParams.right, JoinedParams.left]
      field_simp
      ring
    have h₃ : (4 * q.K - 1) * q.ε⁻¹ ≤ 4 * q.ε⁻¹ * q.ε⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith only [hK]) (inv_pos.2 hε).le
    rw [h₂]
    exact h₃.trans (le_of_eq (by ring))
  have h₂ := sphere_div_le hε₄ hK hxi q.xiCut_pos.le
  have hp₀ : 0 < q.ε⁻¹ ^ (2 * q.N₀ + 6) := pow_pos (inv_pos.2 hε) _
  refine (mul_le_mul h₁ h₂ (mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_right (by positivity))) (by positivity))) (by positivity)).trans ?_
  calc 4 * q.ε⁻¹ ^ 2 * (48 * q.ε⁻¹ ^ (2 * q.N₀ + 4)) = 192 * q.ε⁻¹ ^ (2 * q.N₀ + 6) := by ring
    _ ≤ q.ε⁻¹ ^ 4 * q.ε⁻¹ ^ (2 * q.N₀ + 6) := by
        refine mul_le_mul_of_nonneg_right ?_ hp₀.le
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 4
        linarith only [this]
    _ = _ := by ring

end Mass

end NLW
