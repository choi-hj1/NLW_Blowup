module

public import NLW.Acoustic.VanishCloseLowActualAngle
public import NLW.Acoustic.VanishCloseLowActualCycle
public import NLW.Acoustic.VanishCloseLowActualFrozen

import all NLW.Acoustic.VanishCloseLowActualFrozen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairings with the fast angle and symbols of the member

(8.8) and Lemma 8.11. The pairing of the extraction with a test of the fast angle, in the frozen
metric at cycle frequencies, differs from the real part of the midpoint pairing with the symbol of
the member at angular frequencies by a sequence which tends to zero. The fields are forward and
escape bounded frequencies. The frozen metric has six derivatives.

* `vanishCloseLowAngleProfile`: the function of the parameters, the position, the direction and the
  scaled length.
* `tendsto_vanishCloseLowAngle_sub`: the comparison.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

/-- The test at the fast angle and the slow phase, with the cutoff of the extraction, as a function
of the position, the direction and the angular magnitude. -/
@[expose] def vanishCloseLowAngleProfile {outer : ℝ} (ho : 0 < outer) (f : ℝ × Ray → ℝ)
    (x : (ℝ × WeylPhaseAmbient) × Space × Space × ℝ) : ℂ :=
  ((graphSourceCutoff ho (lt_add_one outer) x.2.1 *
    f (x.1.1, vanishCloseLowRayPoint x.1.2 x.2.1 x.2.2.1 ((2 * Real.pi)⁻¹ * x.2.2.2)) : ℝ) : ℂ)

variable {outer c D : ℝ} {ho : 0 < outer} {f : ℝ × Ray → ℝ}

/-- The profile is smooth, it vanishes outside the ball and beyond the low window. -/
theorem vanishCloseLowAngleProfile_spec (ho : 0 < outer) (hf : VanishCloseLowAngleFunction f) :
    ContDiff ℝ ∞ (vanishCloseLowAngleProfile ho f) ∧
      (∀ x : (ℝ × WeylPhaseAmbient) × Space × Space × ℝ,
        x.2.1 ∉ closedBall (0 : Space) (outer + 1) → vanishCloseLowAngleProfile ho f x = 0) ∧
      ∀ x : (ℝ × WeylPhaseAmbient) × Space × Space × ℝ,
        1 / 8 < x.2.2.2 → vanishCloseLowAngleProfile ho f x = 0 := by
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h₁ : ContDiff ℝ ∞ fun x : (ℝ × WeylPhaseAmbient) × Space × Space × ℝ ↦
        ((x.1.2, x.2.1, x.2.2.1, (2 * Real.pi)⁻¹ * x.2.2.2) :
          WeylPhaseAmbient × Space × Space × ℝ) := by fun_prop
    have h₂ : ContDiff ℝ ∞ fun x : (ℝ × WeylPhaseAmbient) × Space × Space × ℝ ↦
        ((x.1.1, vanishCloseLowRayPoint x.1.2 x.2.1 x.2.2.1 ((2 * Real.pi)⁻¹ * x.2.2.2)) : ℝ × Ray) :=
      (contDiff_fst.comp contDiff_fst).prodMk (contDiff_vanishCloseLowRayPoint.comp h₁)
    exact Complex.ofRealCLM.contDiff.comp
      ((hχs.comp (contDiff_fst.comp contDiff_snd)).mul (hf.smooth.comp h₂))
  · have h : graphSourceCutoff ho (lt_add_one outer) x.2.1 = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (ball_subset_closedBall (hχK h))
    rw [vanishCloseLowAngleProfile, h, zero_mul, Complex.ofReal_zero]
  · rw [vanishCloseLowAngleProfile, hf.support, mul_zero, Complex.ofReal_zero]
    change 1 / 8 ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * x.2.2.2)
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
    exact hx.le

variable {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient} {A : ℕ → ℝ → Space → Mat}
  {H Θ : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}

/-- The high frequency cutoff of the extraction, squared, at angular frequencies. -/
private def angleCut (η : Space) : ℂ :=
  ((1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • η) : ℝ) : ℂ) ^ 2

private theorem angleCut_spec : Continuous angleCut ∧ (∀ η, ‖angleCut η‖ ≤ 1) ∧
    ∀ η, 1 + 4 * Real.pi ≤ J η → angleCut η = 1 := by
  obtain ⟨hs, _, hK, hb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  refine ⟨?_, fun η ↦ ?_, fun η hη ↦ ?_⟩
  · exact (Complex.continuous_ofReal.comp (continuous_const.sub
      (hs.continuous.comp (continuous_const_smul _)))).pow 2
  · rw [angleCut, norm_pow, Complex.norm_real]
    have h := hb ((2 * Real.pi)⁻¹ • η)
    refine pow_le_one₀ (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · linarith only [h.2]
    · linarith only [h.1]
  · have h₁ : J η ≤ 1 + ‖η‖ :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [norm_nonneg η]⟩
    have h₂ : (2 * Real.pi)⁻¹ • η ∉ ball (0 : Space) 2 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 Real.two_pi_pos).le, not_lt,
        inv_mul_eq_div, le_div_iff₀ Real.two_pi_pos]
      linarith only [h₁, hη]
    rw [angleCut, image_eq_zero_of_notMem_tsupport fun h ↦ h₂ (hK h), sub_zero, Complex.ofReal_one,
      one_pow]

private theorem frozen_length (M : Mat) (H : ℝ) (η : Space) :
    (2 * Real.pi)⁻¹ * (H * √((2 * Real.pi) ^ 2 + ⟪η, M η⟫_ℝ)) =
      H * √(1 + ⟪(2 * Real.pi)⁻¹ • η, M ((2 * Real.pi)⁻¹ • η)⟫_ℝ) := by
  have hc : 0 < 2 * Real.pi := Real.two_pi_pos
  have h : (2 * Real.pi) ^ 2 + ⟪η, M η⟫_ℝ =
      (2 * Real.pi) ^ 2 * (1 + ⟪(2 * Real.pi)⁻¹ • η, M ((2 * Real.pi)⁻¹ • η)⟫_ℝ) := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  field_simp

/-- The evaluated test of the extraction is the symbol of the frozen metric. -/
private theorem evaluated_eq (hf : VanishCloseLowAngleFunction f)
    (hH : ∀ k t, 0 < H k t) (N : ℝ → ℝ) (k : ℕ) (t : ℝ) (η y : Space) :
    compactWeylTestWithDirection (fun x : (Circle × WeylPhaseAmbient) × Space ↦ B (x.1.2, x.2))
        (fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ))
        (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2)
        (fun x ↦ (vanishCloseLowAngleTest f (x.1.1, x.1.2, x.2) : ℂ)) (θ k t, phase k t) (H k t)
        (N t) ((2 * Real.pi)⁻¹ • η) y =
      vanishCloseLowFrozenSymbol (vanishCloseLowAngleProfile ho f) angleCut B phase H
        (fun k t _ ↦ (Complex.arg (θ k t), phase k t)) k t η y := by
  have hc : 0 < 2 * Real.pi := Real.two_pi_pos
  have hd : ‖(2 * Real.pi)⁻¹ • η‖⁻¹ • ((2 * Real.pi)⁻¹ • η) = ‖η‖⁻¹ • η := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ (inv_pos.2 hc).ne', one_mul]
  have h := vanishCloseLowAngleTest_scales hf (Complex.arg (θ k t)) (phase k t) y (‖η‖⁻¹ • η)
    (mul_nonneg (hH k t).le (Real.sqrt_nonneg (1 + ⟪(2 * Real.pi)⁻¹ • η,
      B (phase k t, y) ((2 * Real.pi)⁻¹ • η)⟫_ℝ))) (N t)
  rw [Circle.exp_arg] at h
  simp only [compactWeylTestWithDirection, compactWeylTest, hd, vanishCloseLowFrozenSymbol,
    vanishCloseLowAngleProfile, frozen_length, h, Complex.ofReal_mul]
  rfl

/-- (8.8) and Lemma 8.11. For forward fields `u k` which escape bounded frequencies, the pairing of
the extraction in the frozen metric with a test of the fast angle differs from the midpoint pairing
with the symbol of the member by a sequence which tends to zero. The metrics of the members converge
to the frozen metric, whose regularity is six derivatives. -/
theorem tendsto_vanishCloseLowAngle_sub (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hc : 0 < c) (hB : ContDiff ℝ 6 B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hp : ∀ k t, phase k t ∈ weylPhaseTorus) (hpm : ∀ k, Measurable (phase k))
    (hH : ∀ k t, 0 < H k t) (hHm : ∀ k, Measurable (H k)) (hΘm : ∀ k, Measurable (Θ k))
    (hθ : ∀ k t, θ k t = Circle.exp (Θ k t)) (hf : VanishCloseLowAngleFunction f) (N : ℕ → ℝ → ℝ)
    {u : ℕ → FT → ℂ} (hum : ∀ k, Measurable (u k)) (hu₀ : ∀ k t, t < 0 → ∀ x, u k (t, x) = 0)
    (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun k ↦ evaluatedFastWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseLowAngleTest f) (θ k)
        (phase k) (H k) (N k) (vanishCloseLowTwoPi (u k)) -
      (∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0 fun y η ↦
        vanishCloseLowAngleProfile ho f ((Θ k t, phase k t), y, (J η)⁻¹ • η,
          H k t * vanishCloseLowActualRoot (A k t y) η)) (u k) (u k) x ∂(Measure.prod ν₀ MFT)).re)
      atTop (𝓝 0) := by
  have hK := isCompact_closedBall (0 : Space) (outer + 1)
  obtain ⟨hF, hFK, hFΛ⟩ := vanishCloseLowAngleProfile_spec ho hf
  obtain ⟨hρc, hρ, hρ₁⟩ := angleCut_spec
  let w (k : ℕ) (t : ℝ) (_ : Space) : ℝ × WeylPhaseAmbient := (Complex.arg (θ k t), phase k t)
  let T : Set (ℝ × WeylPhaseAmbient) := Icc (-Real.pi) Real.pi ×ˢ weylPhaseTorus
  have hT : IsCompact T := isCompact_Icc.prod isCompact_weylPhaseTorus
  have hw : VanishCloseLowActualParameter outer T w w :=
    vanishCloseLowActualParameter_const hT fun k t ↦
      ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, hp k t⟩
  obtain ⟨hs₁, hs₂, D', hD₁, hD₂, hsmall⟩ := exists_vanishCloseLow_symbol_close hA hc hB hEll hp hH hT
    hw (hF.of_le (by simp)) hFK hFΛ hρ hρ₁
  -- measurability
  have hargm (k : ℕ) : Measurable fun t ↦ Complex.arg (θ k t) := by
    simp only [hθ]
    have h : Continuous fun a : ℝ ↦ (Circle.exp a : ℂ) :=
      continuous_subtypeVal.comp Circle.exp.continuous
    exact Complex.measurable_arg.comp (h.measurable.comp (hΘm k))
  have hFm := hF.continuous.measurable
  have hJ : Measurable (J : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hη : Measurable fun x : ℝ × Space × Space ↦ x.2.1 := measurable_snd.fst
  have hy : Measurable fun x : ℝ × Space × Space ↦ x.2.2 := measurable_snd.snd
  have hwm (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ w k x.1 x.2.2 :=
    ((hargm k).comp measurable_fst).prodMk ((hpm k).comp measurable_fst)
  have hform {M : ℝ × Space × Space → Mat} (hM : Measurable M) :
      Measurable fun x : ℝ × Space × Space ↦ ⟪x.2.1, M x x.2.1⟫_ℝ :=
    continuous_inner.measurable.comp (hη.prodMk (isBoundedBilinearMap_apply.continuous.measurable.comp
      (hM.prodMk hη)))
  have hm₁ (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ vanishCloseLowFrozenSymbol
      (vanishCloseLowAngleProfile ho f) angleCut B phase H w k x.1 x.2.1 x.2.2 := by
    refine (hρc.measurable.comp hη).mul (hFm.comp ((hwm k).prodMk (hy.prodMk
      ((hη.norm.inv.smul hη).prodMk (((hHm k).comp measurable_fst).mul
        (Measurable.sqrt (measurable_const.add (hform (M := fun x ↦ B (phase k x.1, x.2.2)) ?_))))))))
    exact hB.continuous.measurable.comp (((hpm k).comp measurable_fst).prodMk hy)
  have hm₂ (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ vanishCloseLowMemberSymbol
      (vanishCloseLowAngleProfile ho f) A H w k x.1 x.2.1 x.2.2 := by
    refine hFm.comp ((hwm k).prodMk (hy.prodMk (((hJ.comp hη).inv.smul hη).prodMk
      (((hHm k).comp measurable_fst).mul
        (Measurable.sqrt (measurable_const.add (hform (M := fun x ↦ A k x.1 x.2.2) ?_)))))))
    exact (hA.measurable k).comp (measurable_fst.prodMk hy)
  obtain ⟨M, hM⟩ := hu.2.1
  have hlim := (tendsto_integral_midpoint_sub hK hm₁ hm₂ hs₁ hs₂ hD₁ hD₂ hsmall hum hum hu₀ hu
    hu.1 hM hM).2.2
  have hre := (Complex.continuous_re.tendsto 0).comp hlim
  rw [Complex.zero_re] at hre
  refine hre.congr fun k ↦ ?_
  have h₁ := evaluatedWeylPairing_twoPi
    (evaluated_eq (ho := ho) (B := B) (phase := phase) (θ := θ) hf hH (N k) k) hK (hm₁ k) (hs₁ k)
    (hD₁ k) (hum k) (hu.1 k)
  have h₂ (t : ℝ) (y η : Space) : vanishCloseLowMemberSymbol (vanishCloseLowAngleProfile ho f) A H w
      k t η y = vanishCloseLowAngleProfile ho f ((Θ k t, phase k t), y, (J η)⁻¹ • η,
        H k t * vanishCloseLowActualRoot (A k t y) η) := by
    have h := hf.eq_of_exp (a := Complex.arg (θ k t)) (b := Θ k t)
      (by rw [Circle.exp_arg, hθ]) (vanishCloseLowRayPoint (phase k t) y ((J η)⁻¹ • η)
        ((2 * Real.pi)⁻¹ * (H k t * vanishCloseLowActualRoot (A k t y) η)))
    simp only [vanishCloseLowMemberSymbol, vanishCloseLowAngleProfile, w, h]
  simp only [comp_apply, Complex.sub_re, h₂]
  exact congrArg (· - _) h₁.symm

end NLW
