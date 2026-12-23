module

public import NLW.Acoustic.VanishCloseFixedRowsLowSlice
public import NLW.Acoustic.VanishCloseRowsEvolution

import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import NLW.Scalar.AdjointLowPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equipartition at low frequencies: the integration by parts in time

Lemmas 8.2 and 8.8. For a cutoff `ψ (H Λ)` supported in `H Λ ≤ 2` the time derivative of `ψ (H Λ) ŵ
(D w)^*` has integral zero. The velocity `D w` behind the cutoff is therefore controlled by `H⁻¹ ŵ`
at low frequencies, by the drift of `w` behind the cutoff, and by the time derivative of `D w`.
There is one more term, `|δ| ℓ ‖w‖ ‖D w‖` with `ℓ` a bound of `ψ` and `s ψ' s`, from the time
derivative of the scale in `ψ (H Λ)`.

* `fixedRows_norm_integral_mul_star_le`: Cauchy–Schwarz.
* `fixedRows_low_time`: the integration by parts.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- Cauchy–Schwarz for two square integrable functions. -/
theorem fixedRows_norm_integral_mul_star_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * star (g x) ∂μ‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have hi : (∫ x, f x * star (g x) ∂μ) = inner ℂ (hg.toLp g) (hf.toLp f) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  rw [hi, mul_comm (lpNorm f 2 μ)]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm]

variable {δ h : ℝ} {D : Fin 3 → CT → ℝ} {v : CT → ℂ}

/-- The multiplier `if H Λ ≤ 2 then H⁻¹ else 0` of the low norm keeps the transform of a test
square integrable. -/
theorem memLp_fixedRows_low (δ : ℝ) (hh : 0 < h) (hv : Continuous v) (hc : HasCompactSupport v) :
    let L := fun z : ST ↦ (if carrierScale h δ z.1 * Λ z.2 ≤ 2 then (carrierScale h δ z.1)⁻¹ else 0) •
      scalarSpatialFourier v z
    Measurable L ∧ MemLp L 2 MST ∧ lpNorm L 2 MST = adjointLowNorm (carrierScale h δ) v := by
  intro L
  have hHc : Continuous (carrierScale h δ) := continuous_scale h δ
  have hs : MeasurableSet {z : ST | carrierScale h δ z.1 * Λ z.2 ≤ 2} :=
    measurableSet_le ((hHc.measurable.comp measurable_fst).mul rowsMultiplier_bracket.measurable)
      measurable_const
  have h₁ := memLp_time_mul_scalarSpatialFourier hv hc
    (hHc.inv₀ fun t ↦ (scale_positive hh δ t).ne')
    (m := fun z : ST ↦ {z : ST | carrierScale h δ z.1 * Λ z.2 ≤ 2}.indicator (fun _ ↦ 1) z)
    (measurable_const.indicator hs) (C := 1) fun z ↦ by
      by_cases hz : z ∈ {z : ST | carrierScale h δ z.1 * Λ z.2 ≤ 2}
      · rw [indicator_of_mem hz, abs_one]
      · rw [indicator_of_notMem hz, abs_zero]
        exact zero_le_one
  have e : (fun z : ST ↦ ((carrierScale h δ z.1)⁻¹ *
      {z : ST | carrierScale h δ z.1 * Λ z.2 ≤ 2}.indicator (fun _ ↦ 1) z) •
        scalarSpatialFourier v z) = L := by
    funext z
    by_cases hz : carrierScale h δ z.1 * Λ z.2 ≤ 2
    · rw [indicator_of_mem (by exact hz), mul_one]
      simp only [L, ite_eq_left hz]
    · rw [indicator_of_notMem (by exact hz), mul_zero]
      simp only [L, ite_eq_right hz]
  have m₁ : Measurable L := by
    rw [← e]
    exact h₁.1
  have m₂ : MemLp L 2 MST := by
    rw [← e]
    exact h₁.2.2
  exact ⟨m₁, m₂, (scalarL2Norm_eq_lpNorm m₂.aestronglyMeasurable).symm⟩

/-- Lemma 8.2: the velocity behind a low-frequency cutoff, by an integration by parts in time. No
equation is used. -/
theorem fixedRows_low_time {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {ℓ : ℝ}
    (hb : ∀ s, |ψ s| ≤ ℓ ∧ |deriv ψ s * s| ≤ ℓ) (hz : ∀ s, 2 < s → ψ s = 0) (δ : ℝ) (hh : 0 < h)
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∫ z, ψ (carrierScale h δ z.1 * Λ z.2) * ‖scalarSpatialFourier (scalarTransport D v) z‖ ^ 2 ∂MST ≤
      (lpNorm (fun z : ST ↦ ψ (carrierScale h δ z.1 * Λ z.2) • scalarSpatialFourier (rowsDrift D v) z)
          2 MST + |δ| * ℓ * scalarL2Norm v) * scalarL2Norm (scalarTransport D v) +
        adjointLowNorm (carrierScale h δ) v *
          lpNorm (fun z : ST ↦ (carrierScale h δ z.1 * ψ (carrierScale h δ z.1 * Λ z.2)) •
            scalarSpatialFourier (scalarTimeDeriv (scalarTransport D v)) z) 2 MST := by
  let H := carrierScale h δ
  have hHc : Continuous H := continuous_scale h δ
  have hH (t : ℝ) : 0 < H t := scale_positive hh δ t
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hTt : IsTest (scalarTimeDeriv (scalarTransport D v)) := hT.direction (1, 0)
  have hvt : IsTest (scalarTimeDeriv v) := IsTest.direction ⟨hv, hc⟩ (1, 0)
  have hr := isTest_rowsDrift hD hv hc
  have hpm : Measurable fun z : ST ↦ H z.1 * Λ z.2 :=
    (hHc.measurable.comp measurable_fst).mul rowsMultiplier_bracket.measurable
  have hψm : Measurable fun z : ST ↦ ψ (H z.1 * Λ z.2) := hψ.continuous.measurable.comp hpm
  have hψm' : Measurable fun z : ST ↦ deriv ψ (H z.1 * Λ z.2) * (H z.1 * Λ z.2) :=
    ((hψ.continuous_deriv (by simp)).measurable.comp hpm).mul hpm
  have hone : Continuous fun _ : ℝ ↦ (1 : ℝ) := continuous_const
  have hℓ : 0 ≤ ℓ := (abs_nonneg _).trans (hb 0).1
  let q (z : ST) : ℝ := ψ (H z.1 * Λ z.2)
  let Tf := scalarSpatialFourier (scalarTransport D v)
  let Tt := scalarSpatialFourier (scalarTimeDeriv (scalarTransport D v))
  let U (z : ST) : ℂ := q z • scalarSpatialFourier v z
  let Ut (z : ST) : ℂ := q z • scalarSpatialFourier (scalarTimeDeriv v) z +
    (deriv ψ (H z.1 * Λ z.2) * (-δ * (H z.1 * Λ z.2))) • scalarSpatialFourier v z
  -- the fields are square integrable
  have a₁ := memLp_time_mul_scalarSpatialFourier hv.continuous hc hone hψm fun z ↦ (hb _).1
  have a₂ := memLp_time_mul_scalarSpatialFourier hvt.1.continuous hvt.2 hone hψm fun z ↦ (hb _).1
  have a₃ := memLp_time_mul_scalarSpatialFourier hv.continuous hc
    (continuous_const (y := -δ)) hψm' fun z ↦ (hb _).2
  have a₄ := memLp_time_mul_scalarSpatialFourier hr.1.continuous hr.2 hone hψm fun z ↦ (hb _).1
  have a₅ := memLp_time_mul_scalarSpatialFourier hTt.1.continuous hTt.2 hHc hψm fun z ↦ (hb _).1
  have a₆ := memLp_time_mul_scalarSpatialFourier hT.1.continuous hT.2 hone hψm fun z ↦ (hb _).1
  simp only [one_mul] at a₁ a₂ a₄ a₆
  obtain ⟨-, -, hT₂, hTn⟩ := memLp_scalarSpatialFourier_of_continuous hT.1.continuous hT.2
  obtain ⟨-, -, hTt₂, -⟩ := memLp_scalarSpatialFourier_of_continuous hTt.1.continuous hTt.2
  obtain ⟨-, -, hv₂, hvn⟩ := memLp_scalarSpatialFourier_of_continuous hv.continuous hc
  let E (z : ST) : ℂ := (-δ * (deriv ψ (H z.1 * Λ z.2) * (H z.1 * Λ z.2))) • scalarSpatialFourier v z
  have hE : MemLp E 2 MST := a₃.2.2
  have hUt : MemLp Ut 2 MST := by
    refine (a₂.2.2.add hE).ae_eq (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Ut, E, q]
    congr 2
    ring
  -- the integration by parts
  have hdH (t : ℝ) : HasDerivAt H (-δ * H t) t := by
    refine ((((hasDerivAt_id t).const_mul (-δ)).exp).const_mul h).congr_deriv ?_
    change h * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (h * Real.exp (-δ * t))
    ring
  have hparts : (∫ z, Ut z * star (Tf z) ∂MST) = -∫ z, U z * star (Tt z) ∂MST := by
    refine integral_fourier_time_mul_conj_eq_neg a₁.2.2 hT₂ hUt hTt₂ (fun a ξ ↦ ?_)
      fun a ξ ↦ hasDerivAt_scalarSpatialFourier_time hT.1 hT.2 a ξ
    have h₁ : HasDerivAt (fun t ↦ ψ (H t * Λ ξ)) (deriv ψ (H a * Λ ξ) * (-δ * H a * Λ ξ)) a :=
      ((hψ.differentiable (by simp) (H a * Λ ξ)).hasDerivAt).comp a ((hdH a).mul_const (Λ ξ))
    refine (h₁.smul (hasDerivAt_scalarSpatialFourier_time hv hc a ξ)).congr_deriv ?_
    simp only [Ut, q]
    congr 2
    ring
  -- the splitting of the velocity
  have hsplit (z : ST) : Tf z = scalarSpatialFourier (scalarTimeDeriv v) z +
      scalarSpatialFourier (rowsDrift D v) z := by
    have := congrFun (spatial_fourier_add hvt.1.continuous hvt.2 hr.1.continuous hr.2) z
    rwa [← scalarTransport_eq_rowsDrift] at this
  let G (z : ST) : ℂ := q z • scalarSpatialFourier (rowsDrift D v) z
  have hG : MemLp G 2 MST := a₄.2.2
  have hT₂' : MemLp (fun z ↦ star (Tf z)) 2 MST := hT₂.star
  have hTt₂' : MemLp (fun z ↦ star (Tt z)) 2 MST := hTt₂.star
  have i₁ : Integrable (fun z ↦ G z * star (Tf z)) MST := hG.integrable_mul hT₂'
  have i₂ : Integrable (fun z ↦ E z * star (Tf z)) MST := hE.integrable_mul hT₂'
  have i₃ : Integrable (fun z ↦ Ut z * star (Tf z)) MST := hUt.integrable_mul hT₂'
  have hid (z : ST) : ((q z * ‖Tf z‖ ^ 2 : ℝ) : ℂ) =
      G z * star (Tf z) - E z * star (Tf z) + Ut z * star (Tf z) := by
    have h₁ : ((‖Tf z‖ ^ 2 : ℝ) : ℂ) = Tf z * star (Tf z) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h₂ : Ut z = q z • Tf z - G z + E z := by
      simp only [Ut, G, E, hsplit z, smul_add]
      rw [add_sub_cancel_right]
      congr 2
      ring
    rw [Complex.ofReal_mul, h₁, h₂, Complex.real_smul]
    ring
  have hint : ((∫ z, q z * ‖Tf z‖ ^ 2 ∂MST : ℝ) : ℂ) = (∫ z, G z * star (Tf z) ∂MST) -
      (∫ z, E z * star (Tf z) ∂MST) - ∫ z, U z * star (Tt z) ∂MST := by
    rw [← integral_complex_ofReal]
    simp only [hid]
    refine (integral_add (i₁.sub i₂) i₃).trans ((congrArg₂ (· + ·) (integral_sub i₁ i₂) hparts).trans ?_)
    ring
  -- the low part
  obtain ⟨-, hL₂, hLn⟩ := memLp_fixedRows_low δ hh hv.continuous hc
  have hlow : (∫ z, U z * star (Tt z) ∂MST) = ∫ z, ((if H z.1 * Λ z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
      scalarSpatialFourier v z) * star ((H z.1 * q z) • Tt z) ∂MST := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hle : H z.1 * Λ z.2 ≤ 2
    · have hne : (H z.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hH z.1).ne'
      simp only [U, ite_eq_left hle, Complex.real_smul, star_mul', Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
      field_simp
    · have h₀ : q z = 0 := hz _ (not_le.mp hle)
      simp only [U, h₀, zero_smul, mul_zero, star_zero, zero_mul]
  have b₁ := fixedRows_norm_integral_mul_star_le hG hT₂
  have b₂ := fixedRows_norm_integral_mul_star_le hE hT₂
  have b₃ := fixedRows_norm_integral_mul_star_le hL₂ a₅.2.2
  have hEn : lpNorm E 2 MST ≤ |δ| * ℓ * scalarL2Norm v := by
    have hm : MemLp ((|δ| * ℓ) • fun z ↦ ‖scalarSpatialFourier v z‖) 2 MST := hv₂.norm.const_smul _
    refine (lpNorm_mono_real hm fun z ↦ ?_).trans_eq ?_
    · rw [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _).2 (abs_nonneg _))
        (norm_nonneg _)
    · rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by positivity),
        lpNorm_norm hv₂.aestronglyMeasurable, hvn]
  rw [hlow] at hint
  have hfin := (le_abs_self _).trans_eq (Complex.norm_real (∫ z, q z * ‖Tf z‖ ^ 2 ∂MST)).symm
  rw [hint] at hfin
  refine hfin.trans ((norm_sub_le _ _).trans ?_)
  rw [← hLn, ← hTn, add_mul]
  have hTn₀ : 0 ≤ lpNorm Tf 2 MST := lpNorm_nonneg
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add b₁
    (b₂.trans (mul_le_mul_of_nonneg_right hEn hTn₀)))) b₃

end NLW
