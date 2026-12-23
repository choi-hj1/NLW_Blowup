module

public import NLW.Scalar.LevelGapNeighborAssembly

import all NLW.Scalar.LevelGapPrincipalSynthesis
import all NLW.Scalar.LevelGapFreeInsertion
import all NLW.Scalar.LevelGapOperatorAssembly
import all NLW.Scalar.AdjointDriftMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matching physical neighboring rows to the Hill insertion -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => ((volume : Measure Space) + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

universe u

private def midpointSumMeasure {I J : Type u} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) : Measure (I ⊕ J) :=
  Measure.map Sum.inl μ + Measure.map Sum.inr ν

private instance midpointSumMeasure_sFinite {I J : Type u} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : Measure J) [SFinite μ] [SFinite ν] : SFinite (midpointSumMeasure μ ν) := by
  unfold midpointSumMeasure
  infer_instance

private theorem midpoint_integrable_sumElim {I J : Type u} [MeasurableSpace I] [MeasurableSpace J]
    {μ : Measure I} {ν : Measure J} {A : I → ℝ} {B : J → ℝ}
    (hA : Integrable A μ) (hB : Integrable B ν) :
    Integrable (Sum.elim A B) (midpointSumMeasure μ ν) := by
  let he₁ : MeasurableEmbedding (Sum.inl : I → I ⊕ J) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ h ↦ h.inl_image⟩
  let he₂ : MeasurableEmbedding (Sum.inr : J → I ⊕ J) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ h ↦ h.inr_image⟩
  exact ((he₁.integrable_map_iff (g := Sum.elim A B)).2 hA).add_measure
    ((he₂.integrable_map_iff (g := Sum.elim A B)).2 hB)

private theorem midpoint_integral_sum {I J : Type u} [MeasurableSpace I] [MeasurableSpace J]
    {μ : Measure I} {ν : Measure J} (f : I ⊕ J → ℂ)
    (h₁ : Integrable (f ∘ Sum.inl) μ) (h₂ : Integrable (f ∘ Sum.inr) ν) :
    (∫ p, f p ∂midpointSumMeasure μ ν) =
      (∫ p, f (Sum.inl p) ∂μ) + ∫ p, f (Sum.inr p) ∂ν := by
  let he₁ : MeasurableEmbedding (Sum.inl : I → I ⊕ J) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ h ↦ h.inl_image⟩
  let he₂ : MeasurableEmbedding (Sum.inr : J → I ⊕ J) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ h ↦ h.inr_image⟩
  rw [midpointSumMeasure, integral_add_measure ((he₁.integrable_map_iff).2 h₁)
    ((he₂.integrable_map_iff).2 h₂), he₁.integral_map, he₂.integral_map]

private theorem measurable_midpoint_sumElim
    {I J : Type u} [MeasurableSpace I] [MeasurableSpace J]
    {a : I → Space → ℂ} {b : J → Space → ℂ}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry (Sum.elim a b)) := by
  have heq : Function.uncurry (Sum.elim a b) =
      Sum.elim (Function.uncurry a) (Function.uncurry b) ∘ MeasurableEquiv.sumProdDistrib I J Space := by
    funext p
    rcases p with ⟨p | p, ξ⟩ <;> rfl
  rw [heq]
  exact (ha.sumElim hb).comp (MeasurableEquiv.sumProdDistrib I J Space).measurable

private theorem midpoint_norm_sumElim_bound {I J : Type u}
    {a : I → Space → ℂ} {b : J → Space → ℂ} {A : I → ℝ} {B : J → ℝ}
    (ha : ∀ p ξ, ‖a p ξ‖ ≤ A p) (hb : ∀ p ξ, ‖b p ξ‖ ≤ B p) :
    ∀ p ξ, ‖Sum.elim a b p ξ‖ ≤ Sum.elim A B p := by
  intro p ξ
  cases p with
  | inl p => exact ha p ξ
  | inr p => exact hb p ξ

private theorem midpoint_phase_integrable {I : Type*} [MeasurableSpace I] {μ : Measure I}
    {s : I → Space} {a : I → Space → ℂ} {A : I → ℝ}
    (hs : Measurable s) (ha : Measurable (Function.uncurry a))
    (hAi : Integrable A μ) (hA : ∀ p ξ, ‖a p ξ‖ ≤ A p) (y ξ : Space) :
    Integrable (fun p ↦ radianPhase y (s p) * a p ξ) μ := by
  have hphase : Continuous (fun z : Space ↦ radianPhase y z) := by
    unfold radianPhase
    fun_prop
  refine hAi.mono' ((hphase.measurable.comp hs).mul
    (ha.comp measurable_prodMk_right)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_radianPhase, one_mul]
  exact hA p ξ

private theorem midpoint_action_integrable {I : Type*} [MeasurableSpace I] {μ : Measure I}
    {s : I → Space} {a : I → Space → ℂ} {A : I → ℝ}
    (hs : Measurable s) (ha : Measurable (Function.uncurry a))
    (hAi : Integrable A μ) (hA : ∀ p ξ, ‖a p ξ‖ ≤ A p) (u : Sc) (x : Space) :
    Integrable (fun p ↦ a p (x - (1 / 2 : ℝ) • s p) * u (x - s p)) μ := by
  refine (hAi.mul_const (SchwartzMap.seminorm ℝ 0 0 u)).mono'
    ((ha.comp (measurable_id.prodMk (measurable_const.sub (hs.fun_const_smul (1 / 2 : ℝ))))).mul
      (u.continuous.measurable.comp (measurable_const.sub hs))).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hA p _) (u.norm_le_seminorm ℝ _) (norm_nonneg _) ((norm_nonneg _).trans (hA p x))

private theorem midpoint_phase_sumElim {I J : Type u} [MeasurableSpace I] [MeasurableSpace J]
    {μ : Measure I} {ν : Measure J} {s : I → Space} {t : J → Space}
    {a : I → Space → ℂ} {b : J → Space → ℂ} {A : I → ℝ} {B : J → ℝ}
    (hs : Measurable s) (ht : Measurable t) (ha : Measurable (Function.uncurry a))
    (hb : Measurable (Function.uncurry b)) (hAi : Integrable A μ) (hBi : Integrable B ν)
    (hA : ∀ p ξ, ‖a p ξ‖ ≤ A p) (hB : ∀ p ξ, ‖b p ξ‖ ≤ B p) (y ξ : Space) :
    (∫ p, radianPhase y (Sum.elim s t p) * Sum.elim a b p ξ ∂midpointSumMeasure μ ν) =
      (∫ p, radianPhase y (s p) * a p ξ ∂μ) + (∫ p, radianPhase y (t p) * b p ξ ∂ν) :=
  midpoint_integral_sum _ (midpoint_phase_integrable hs ha hAi hA y ξ)
    (midpoint_phase_integrable ht hb hBi hB y ξ)

private theorem midpoint_action_sumElim {I J : Type u} [MeasurableSpace I] [MeasurableSpace J]
    {μ : Measure I} {ν : Measure J} {s : I → Space} {t : J → Space}
    {a : I → Space → ℂ} {b : J → Space → ℂ} {A : I → ℝ} {B : J → ℝ}
    (hs : Measurable s) (ht : Measurable t) (ha : Measurable (Function.uncurry a))
    (hb : Measurable (Function.uncurry b)) (hAi : Integrable A μ) (hBi : Integrable B ν)
    (hA : ∀ p ξ, ‖a p ξ‖ ≤ A p) (hB : ∀ p ξ, ‖b p ξ‖ ≤ B p) (u : Sc) (x : Space) :
    levelMidpointShiftIntegral (midpointSumMeasure μ ν) (Sum.elim s t) (Sum.elim a b) u x =
      levelMidpointShiftIntegral μ s a u x + levelMidpointShiftIntegral ν t b u x :=
  midpoint_integral_sum _ (midpoint_action_integrable hs ha hAi hA u x)
    (midpoint_action_integrable ht hb hBi hB u x)

private theorem ae_neighbor_midpoint_add
    {I J : Type u} {K : Type*} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace K]
    {μ : Measure I} {ν : Measure J} {τ : Measure K} [SFinite μ] [SFinite ν] [SFinite τ]
    {s : I → Space} {t : J → Space} {r : K → Space}
    {a : I → Space → ℂ} {b : J → Space → ℂ} {c : K → Space → ℂ}
    {A : I → ℝ} {B : J → ℝ} {C : K → ℝ}
    (hs : Measurable s) (ht : Measurable t) (hr : Measurable r)
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hAi : Integrable A μ) (hBi : Integrable B ν) (hCi : Integrable C τ)
    (hA : ∀ p ξ, ‖a p ξ‖ ≤ A p) (hB : ∀ p ξ, ‖b p ξ‖ ≤ B p) (hC : ∀ p ξ, ‖c p ξ‖ ≤ C p)
    (he : ∀ ξ y, (∫ p, radianPhase y (s p) * a p ξ ∂μ) +
      (∫ p, radianPhase y (t p) * b p ξ ∂ν) = ∫ p, radianPhase y (r p) * c p ξ ∂τ)
    (u : Sc) :
    (levelMidpointShiftIntegral μ s a u + levelMidpointShiftIntegral ν t b u) =ᵐ[volume]
      levelMidpointShiftIntegral τ r c u := by
  have hY (ξ y : Space) :
      (∫ p, radianPhase y (Sum.elim s t p) * Sum.elim a b p ξ ∂midpointSumMeasure μ ν) =
        ∫ p, radianPhase y (r p) * c p ξ ∂τ :=
    (midpoint_phase_sumElim hs ht ha hb hAi hBi hA hB y ξ).trans (he ξ y)
  have h := ae_level_gap_midpoint_action_eq_of_radian_synthesis (hs.sumElim ht) hr
    (measurable_midpoint_sumElim ha hb) hc (hAm.sumElim hBm) hCm
    (midpoint_integrable_sumElim hAi hBi) hCi (midpoint_norm_sumElim_bound hA hB) hC hY u
  filter_upwards [h] with x hx
  exact (midpoint_action_sumElim hs ht ha hb hAi hBi hA hB u x).symm.trans hx

private theorem fderiv_midpoint_complex_mul
    {f : Space → ℂ} {x : Space} (hf : DifferentiableAt ℝ f x) (c : ℂ) :
    fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x :=
  (hf.hasFDerivAt.const_smul c).fderiv

private theorem poisson_amplitude_scale_right
    (q f : Space → Space → ℂ) (hf : ∀ z, Differentiable ℝ (f z))
    (c : ℂ) (p : Space × Space) (ξ : Space) :
    weylPairPoissonAmplitude q (fun z η ↦ c * f z η) p ξ =
      c * weylPairPoissonAmplitude q f p ξ := by
  rw [weylPairPoissonAmplitude, weylPairPoissonAmplitude,
    fderiv_midpoint_complex_mul ((hf p.2) ξ) c]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem poisson_amplitude_divide
    (q f : Space → Space → ℂ) (hq : ∀ z, Differentiable ℝ (q z))
    (hf : ∀ z, Differentiable ℝ (f z)) (J N : Space → ℝ) (p : Space × Space) (ξ : Space) :
    weylPairPoissonAmplitude (fun z η ↦ q z η / (J z : ℂ))
      (fun z η ↦ f z η / (N z : ℂ)) p ξ =
      weylPairPoissonAmplitude q f p ξ / ((J p.1 : ℂ) * (N p.2 : ℂ)) := by
  simp_rw [div_eq_mul_inv, mul_comm _ ((J _ : ℂ)⁻¹), mul_comm _ ((N _ : ℂ)⁻¹)]
  rw [weylPairPoissonAmplitude, weylPairPoissonAmplitude,
    fderiv_midpoint_complex_mul ((hq p.1) ξ), fderiv_midpoint_complex_mul ((hf p.2) ξ)]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev]
  ring

/-- The positive shift densities cancel in the synthesized Poisson
amplitude, including when either measure contains its zero-shift atom. -/
theorem weyl_pair_shift_poisson_normalize_neighbor
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (J N : Space → ℝ) (hJm : Measurable J) (hNm : Measurable N)
    (hJ : ∀ z, 0 < J z) (hN : ∀ z, 0 < N z)
    (q f : Space → Space → ℂ) (hq : ∀ z, Differentiable ℝ (q z))
    (hf : ∀ z, Differentiable ℝ (f z)) (y ξ : Space) :
    weylPairShiftSymbol (μ.withDensity fun z ↦ ENNReal.ofReal (J z))
      (ν.withDensity fun z ↦ ENNReal.ofReal (N z))
      (weylPairPoissonAmplitude (fun z η ↦ q z η / (J z : ℂ))
        (fun z η ↦ f z η / (N z : ℂ))) y ξ =
      weylPairShiftSymbol μ ν (weylPairPoissonAmplitude q f) y ξ := by
  unfold weylPairShiftSymbol
  have hm : Measurable (fun z : Space × Space ↦ ENNReal.ofReal (J z.1) * ENNReal.ofReal (N z.2)) :=
    (hJm.ennreal_ofReal.comp measurable_fst).mul (hNm.ennreal_ofReal.comp measurable_snd)
  rw [prod_withDensity hJm.ennreal_ofReal hNm.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun p ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [poisson_amplitude_divide q f hq hf J N, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hJ p.1).le, ENNReal.toReal_ofReal (hN p.2).le, Complex.real_smul,
    Complex.ofReal_mul]
  have hz : ((J p.1 : ℂ) * (N p.2 : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hJ p.1).ne') (Complex.ofReal_ne_zero.mpr (hN p.2).ne')
  rw [mul_left_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ hz]

private theorem weyl_pair_shift_poisson_scale_right
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (q f : Space → Space → ℂ) (hf : ∀ z, Differentiable ℝ (f z))
    (c : ℂ) (y ξ : Space) :
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude q (fun z η ↦ c * f z η)) y ξ =
      c * weylPairShiftSymbol μ ν (weylPairPoissonAmplitude q f) y ξ := by
  simp only [weylPairShiftSymbol, poisson_amplitude_scale_right q f hf, mul_left_comm (radianPhase y _),
    integral_const_mul]

private theorem midpoint_phase_const_mul {I : Type*} [MeasurableSpace I] {μ : Measure I}
    (s : I → Space) (a : I → Space → ℂ) (c : ℂ) (y ξ : Space) :
    (∫ p, radianPhase y (s p) * (c * a p ξ) ∂μ) =
      c * ∫ p, radianPhase y (s p) * a p ξ ∂μ := by
  simp only [mul_left_comm (radianPhase y _) c, integral_const_mul]

private theorem midpoint_action_const_mul {I : Type*} [MeasurableSpace I] {μ : Measure I}
    (s : I → Space) (a : I → Space → ℂ) (c : ℂ) (u : Sc) (ξ : Space) :
    levelMidpointShiftIntegral μ s (fun p η ↦ c * a p η) u ξ =
      c * levelMidpointShiftIntegral μ s a u ξ := by
  simp only [levelMidpointShiftIntegral, mul_assoc, integral_const_mul]

/-- Multiplying the synthesized velocity by the scaled drift at the
common midpoint is exactly the difference of the ordered time-jet
product and the three-shift Poisson product. -/
theorem ae_level_gap_velocity_drift_midpoint_of_synthesis
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (q d v : Space → Space → ℂ) (pD : Space × Space → Space → ℂ)
    (A C : Space × Space → ℝ) (B : (Space × Space) × Space → ℝ)
    (hqm : Measurable (Function.uncurry q)) (hdm : Measurable (Function.uncurry d))
    (hvm : Measurable (Function.uncurry v)) (hpm : Measurable (Function.uncurry pD))
    (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hAi : Integrable A (μ.prod ν)) (hBi : Integrable B ((μ.prod ν).prod ν))
    (hCi : Integrable C (μ.prod ν))
    (hA : ∀ p ξ, ‖(2 : ℂ) * (q p.1 ξ * d p.2 ξ)‖ ≤ A p)
    (hB : ∀ p ξ, ‖(-2 : ℂ) * (pD p.1 ξ * d p.2 ξ)‖ ≤ B p)
    (hC : ∀ p ξ, ‖v p.1 ξ * d p.2 ξ‖ ≤ C p)
    (hv : ∀ y ξ, weylShiftSymbol μ v y ξ =
      2 * (weylShiftSymbol μ q y ξ - weylPairShiftSymbol μ ν pD y ξ))
    (u : Sc) :
    (fun ξ ↦ 2 * (weylPairIntegral μ ν (fun p x ↦ q p.1 x * d p.2 x) u ξ -
      levelMidpointShiftIntegral ((μ.prod ν).prod ν)
        (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
        (fun p x ↦ pD p.1 x * d p.2 x) u ξ)) =ᵐ[volume]
      weylPairIntegral μ ν (fun p ξ ↦ v p.1 ξ * d p.2 ξ) u := by
  let s (p : Space × Space) := p.1 + p.2
  let t (p : (Space × Space) × Space) := p.1.1 + p.1.2 + p.2
  let a (p : Space × Space) (x : Space) := q p.1 x * d p.2 x
  let b (p : (Space × Space) × Space) (x : Space) := pD p.1 x * d p.2 x
  let c (p : Space × Space) (x : Space) := v p.1 x * d p.2 x
  have hs : Measurable s := measurable_fst.add measurable_snd
  have ht : Measurable t := (measurable_fst.fst.add measurable_fst.snd).add measurable_snd
  have hm₁ : Measurable (Function.uncurry (fun p x ↦ 2 * a p x)) :=
    measurable_const.mul ((hqm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hdm.comp (measurable_fst.snd.prodMk measurable_snd)))
  have hm₂ : Measurable (Function.uncurry (fun p x ↦ (-2) * b p x)) :=
    measurable_const.mul ((hpm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hdm.comp (measurable_fst.snd.prodMk measurable_snd)))
  have hm₃ : Measurable (Function.uncurry c) :=
    (hvm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hdm.comp (measurable_fst.snd.prodMk measurable_snd))
  have he (ξ y : Space) :
      (∫ p, radianPhase y (s p) * (2 * a p ξ) ∂(μ.prod ν)) +
      (∫ p, radianPhase y (t p) * ((-2) * b p ξ) ∂((μ.prod ν).prod ν)) =
        ∫ p, radianPhase y (s p) * c p ξ ∂(μ.prod ν) := by
    rw [midpoint_phase_const_mul, midpoint_phase_const_mul]
    change 2 * weylPairShiftSymbol μ ν a y ξ +
      (-2) * (∫ p, radianPhase y (t p) * (pD p.1 ξ * d p.2 ξ) ∂((μ.prod ν).prod ν)) =
      weylPairShiftSymbol μ ν c y ξ
    rw [level_gap_drift_midpoint_synthesis pD d y ξ]
    dsimp only [a, c]
    rw [weyl_pair_shift_symbol_mul, weyl_pair_shift_symbol_mul, hv]
    ring
  have hh := ae_neighbor_midpoint_add hs ht hs hm₁ hm₂ hm₃ hAm hBm hCm hAi hBi hCi hA hB hC he u
  filter_upwards [hh] with ξ hξ
  change levelMidpointShiftIntegral (μ.prod ν) s (fun p x ↦ 2 * a p x) u ξ +
    levelMidpointShiftIntegral ((μ.prod ν).prod ν) t (fun p x ↦ (-2) * b p x) u ξ = _ at hξ
  rw [midpoint_action_const_mul, midpoint_action_const_mul] at hξ
  change 2 * (weylPairIntegral μ ν a u ξ - levelMidpointShiftIntegral ((μ.prod ν).prod ν) t b u ξ) =
    _
  rw [mul_sub, sub_eq_add_neg, ← neg_mul]
  exact hξ

private theorem physical_velocity_poisson_eq_scaled_drift
    (B : Fin 3 → ST → ℝ) (a b H : ℝ) (hH : H ≠ 0)
    (q : Space → Space → ℂ) (p : Space × Space) (ξ : Space) :
    let f := fun z x ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z x
    let d := levelScaledGraphDriftAmplitude B a H
    weylPairPoissonAmplitude q f p ξ / Complex.I =
      if p.2 = 0 then 0 else 2 * levelScaledWeylPoissonAmplitude H q d p ξ := by
  intro f d
  by_cases hp : p.2 = 0
  · have hf : f p.2 = fun _ ↦ (2 : ℂ) * (b : ℂ) := by
      funext x
      simp only [f, levelGapDriftSynthesisAmplitude, hp, ite_true, Complex.ofReal_one, one_mul]
    have hd : fderiv ℝ (f p.2) ξ = 0 := by
      rw [hf]
      exact (hasFDerivAt_const (𝕜 := ℝ) (x := ξ) ((2 : ℂ) * (b : ℂ))).fderiv
    rw [weylPairPoissonAmplitude, hd, hp]
    simp
  · let L : Space →L[ℝ] ℂ := (H : ℂ) •
      ((adjointGraphDriftMidpointCLM B a (adjointAngularFrequency p.2)).comp
        ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space))
    have hL : (L : Space → ℂ) = d p.2 := by
      funext x
      simp only [L, d, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, adjointGraphDriftMidpointCLM_apply,
        levelScaledGraphDriftAmplitude, adjointAngularFrequency_apply]
    have hEq : f p.2 = fun x ↦ ((2 : ℂ) * (H : ℂ)⁻¹) * d p.2 x := by
      funext x
      simp only [f, d, levelGapDriftSynthesisAmplitude, ite_eq_right hp, levelScaledGraphDriftAmplitude,
        Complex.ofReal_one, one_mul, mul_assoc, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hH)]
    have hdiff : DifferentiableAt ℝ (d p.2) ξ := by rw [← hL]; exact L.differentiableAt
    simp only [ite_eq_right hp, levelScaledWeylPoissonAmplitude]
    rw [weylPairPoissonAmplitude, hEq, fderiv_midpoint_complex_mul hdiff, weylPairPoissonAmplitude]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

private theorem midpoint_phase_eq_volume_of_zero_atom
    {μ : Measure Space} [SFinite μ] {a : Space × Space → Space → ℂ}
    (ha : ∀ z ξ, a (z, 0) ξ = 0) (y ξ : Space) :
    weylPairShiftSymbol μ Σ a y ξ = weylPairShiftSymbol μ volume a y ξ := by
  let f (p : Space × Space) := radianPhase y (p.1 + p.2) * a p ξ
  let emb (z : Space) : Space × Space := (z, 0)
  have hEmb : MeasurableEmbedding emb := MeasurableEmbedding.id.prodMk_right 0
  have hzero : f ∘ emb = 0 := by
    funext z
    simp only [f, emb, Function.comp_apply, ha, mul_zero, Pi.zero_apply]
  have hdir : Integrable f (μ.prod (Measure.dirac (0 : Space))) := by
    rw [Measure.prod_dirac]
    exact (hEmb.integrable_map_iff (g := f)).2 (hzero ▸ integrable_zero _ _ _)
  have hz : ∫ p, f p ∂(μ.prod (Measure.dirac (0 : Space))) = 0 := by
    rw [Measure.prod_dirac, hEmb.integral_map]
    change ∫ z, (f ∘ emb) z ∂μ = 0
    simp only [hzero, Pi.zero_apply, integral_zero]
  change (∫ p, f p ∂μ.prod Σ) = ∫ p, f p ∂μ.prod volume
  rw [Measure.prod_add]
  by_cases hf : Integrable f (μ.prod volume)
  · rw [integral_add_measure hf hdir, hz, add_zero]
  · rw [integral_undef (fun h ↦ hf h.left_of_add_measure), integral_undef hf]

private theorem scaled_drift_symbol_volume_eq_atom
    (B : Fin 3 → ST → ℝ) (a H : ℝ) (y ξ : Space) :
    weylShiftSymbol Σ (levelGapDriftSynthesisAmplitude B a H 0) y ξ =
      weylShiftSymbol volume (levelScaledGraphDriftAmplitude B a H) y ξ := by
  let a₀ := levelGapDriftSynthesisAmplitude B a H 0
  let f (z : Space) := radianPhase y z * a₀ z ξ
  have hz : f 0 = 0 := by simp only [f, a₀, levelGapDriftSynthesisAmplitude, ite_true,
    Complex.ofReal_zero, mul_zero]
  have he : f =ᵐ[volume] fun z ↦ radianPhase y z * levelScaledGraphDriftAmplitude B a H z ξ :=
    (Measure.ae_ne volume (0 : Space)).mono fun z h ↦ by simp only [f, a₀,
      levelGapDriftSynthesisAmplitude, ite_eq_right h]
  change (∫ z, f z ∂Σ) = ∫ z, radianPhase y z * levelScaledGraphDriftAmplitude B a H z ξ ∂volume
  rw [← integral_congr_ae he]
  by_cases hi : Integrable f volume
  · rw [integral_add_measure hi (integrable_dirac eNorm_lt_top), integral_dirac, hz, add_zero]
  · rw [integral_undef (fun h ↦ hi h.left_of_add_measure), integral_undef hi]

/-- The reconstructed Hill row symbols are exactly the two physical
principal midpoint symbols. The drift Poisson symbol uses volume,
whereas the quadratic Poisson symbol retains the exterior metric atom. -/
theorem level_gap_neighbor_principal_phase_symbols
    {H : ℝ → ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    (lo hi a b : ℝ) (x₀ : Space) (hHa : H a ≠ 0)
    (bs : Fin 3 → Sc) (hbs : ∀ j x, bs j x = (B j (a, x) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ)
    (J N : Space → ℝ) (hJm : Measurable J) (hNm : Measurable N)
    (hJ : ∀ z, 0 < J z) (hN : ∀ z, 0 < N z) (hJi : Integrable J Σ) (hNi : Integrable N Σ) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    let ν := Σ.withDensity fun z ↦ ENNReal.ofReal (N z)
    let v := fun z ξ ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ
    let k := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1
    let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
    let d := levelScaledGraphDriftAmplitude B a (H a)
    let d₀ := levelGapDriftSynthesisAmplitude B a (H a) 0
    let F (p : Space × Space) := weylShiftSymbol Σ v p.1 p.2
    let G (p : Space × Space) := weylShiftSymbol Σ k p.1 p.2
    let D (p : Space × Space) := weylShiftSymbol Σ d₀ p.1 p.2
    let q j := levelMetricComplementTimeJetAmplitude H g lo hi a x₀ j
    let jphys := fun j y ξ ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ)
    let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
    let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) f
    let bnd (h : Space → Space → ℂ) (M : Space → ℝ) := fun z ξ ↦ h z ξ / (M z : ℂ)
    Differentiable ℝ F → Differentiable ℝ G →
    WeylAmplitudeBounds (bnd (q 0) J) 0 →
    WeylAmplitudeBounds (bnd v N) 1 →
    WeylAmplitudeBounds (bnd k N) 2 →
    Integrable (fun z : Space ↦ ‖z‖) μ → Integrable (fun z : Space ↦ ‖z‖) ν →
    (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun y ↦ jphys j y ξ - jphys j x₀ ξ) ∧
      HasCompactSupport (fun y ↦ jphys j y ξ - jphys j x₀ ξ)) →
    ∀ x ξ,
      let y := κ • x
      let jet := fun j ↦ weylShiftSymbol Σ (q j) y ξ
      let dval := weylShiftSymbol volume d y ξ
      let Pd := weylPairShiftSymbol Σ volume pD y ξ
      let Pf := weylPairShiftSymbol Σ Σ pF y ξ
      let vel := 2 * (jet 1 - Pd)
      let disp := vel * dval - (H a : ℂ) * jet 2 -
        2 * (jet 1 * dval) - ((H a : ℂ) * (2 * (b : ℂ))) * jet 1 + Pf
      (vel, disp) = levelGapPrincipalRowSymbols H g lo hi a F G D y ξ := by
  intro μ ν v k f d d₀ F G D q jphys pD pF bnd hF hG hqB hvB hkB hμ hν hdata x ξ y jet dval Pd Pf vel disp
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hJi.hasFiniteIntegral
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hNi.hasFiniteIntegral
  have hFrec (y ξ : Space) :
      weylShiftSymbol ν (bnd v N) y ξ = F (y, ξ) :=
    weyl_shift_symbol_normalize_gap_shift N hNm hN v y ξ
  have hGrec (y ξ : Space) :
      weylShiftSymbol ν (bnd k N) y ξ = G (y, ξ) :=
    weyl_shift_symbol_normalize_gap_shift N hNm hN k y ξ
  have hDrec (y ξ : Space) :
      weylShiftSymbol ν (bnd d₀ N) y ξ = D (y, ξ) :=
    weyl_shift_symbol_normalize_gap_shift N hNm hN d₀ y ξ
  have hdiff (r : Space → Space → ℂ) (w : Space → ℝ) {j : ℝ}
      (hb : WeylAmplitudeBounds (bnd r w) j) (hw : ∀ z, 0 < w z) (z : Space) :
      Differentiable ℝ (r z) := by
    have he : r z = fun x ↦ (w z : ℂ) * bnd r w z x := by
      funext x
      dsimp only [bnd]
      rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hw z).ne')]
    rw [he]
    exact (contDiff_const.mul (hb.contDiff z)).differentiable (by norm_num)
  have hpv : weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (bnd (q 0) J) (bnd v N)) y ξ /
      Complex.I = 2 * Pd := by
    rw [weyl_pair_shift_poisson_normalize_neighbor J N hJm hNm hJ hN
      (q 0) v (hdiff (q 0) J hqB hJ) (hdiff v N hvB hN)]
    have hm : weylPairShiftSymbol Σ Σ (weylPairPoissonAmplitude (q 0) v) y ξ / Complex.I =
        weylPairShiftSymbol Σ Σ (fun p x ↦ if p.2 = 0 then 0 else 2 * pD p x) y ξ := by
      unfold weylPairShiftSymbol
      rw [div_eq_mul_inv, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      rw [mul_assoc, ← div_eq_mul_inv, physical_velocity_poisson_eq_scaled_drift B a b (H a) hHa]
    rw [hm, midpoint_phase_eq_volume_of_zero_atom (fun z x ↦ by simp)]
    unfold weylPairShiftSymbol Pd
    have hz : ∀ᵐ p : Space × Space ∂(Σ.prod (volume : Measure Space)), p.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : Space))
    exact (integral_congr_ae (hz.mono fun p hp ↦ by simp only [ite_eq_right hp])).trans
      (midpoint_phase_const_mul (fun p : Space × Space ↦ p.1 + p.2) pD 2 y ξ)
  have hpk : (H a : ℂ) *
      (weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (bnd (q 0) J) (bnd k N)) y ξ / Complex.I) = Pf := by
    rw [weyl_pair_shift_poisson_normalize_neighbor J N hJm hNm hJ hN
      (q 0) k (hdiff (q 0) J hqB hJ) (hdiff k N hkB hN)]
    have hf : f = fun z η ↦ (H a : ℂ) ^ 2 * k z η := by
      funext z η
      exact level_gap_displacement_synthesis_amplitude_scale q₂ q₁ q₀ g₀ b (H a) z η
    have hHc := Complex.ofReal_ne_zero.mpr hHa
    have he (p : Space × Space) (η : Space) : pF p η = (H a : ℂ) *
        (weylPairPoissonAmplitude (q 0) k p η / Complex.I) := by
      simp only [pF, levelScaledWeylPoissonAmplitude, hf,
        poisson_amplitude_scale_right (q 0) k (hdiff k N hkB hN)]
      field_simp
    dsimp only [Pf]
    unfold weylPairShiftSymbol
    rw [div_eq_mul_inv, ← integral_mul_const, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by
      dsimp only
      rw [he, div_eq_mul_inv]
      ring
  have hDval : D (y, ξ) = dval := scaled_drift_symbol_volume_eq_atom B a (H a) y ξ
  have hFval : F (y, ξ) = 2 * ((H a : ℂ)⁻¹ * dval + (b : ℂ)) := by
    have hf₀ := (level_gap_scheduled_drift_synthesis (fun _ ↦ 1) B b a bs hbs x ξ).2
    have hd₀ := (level_gap_scheduled_drift_synthesis H B 0 a bs hbs x ξ).2
    have hd₀' : weylShiftSymbol Σ d₀ y ξ = levelGapScaledDriftPolynomial H B 0 a (x, H a • ξ) := hd₀
    have hf₀' : weylShiftSymbol Σ (levelGapDriftSynthesisAmplitude B a 1 b) y ξ =
        levelGapScaledDriftPolynomial (fun _ ↦ 1) B b a (x, (1 : ℝ) • ξ) := hf₀
    rw [← hDval, show D (y, ξ) = weylShiftSymbol Σ d₀ y ξ from rfl, hd₀']
    change weylShiftSymbol Σ v y ξ = _
    rw [show v = fun z η ↦ (2 : ℂ) * levelGapDriftSynthesisAmplitude B a 1 b z η from rfl,
      weyl_shift_symbol_gap_const_mul, hf₀']
    let L : ℂ := ∑ i : Fin 3, (B i (a, x) : ℂ) * ((κ : ℂ) * (ξ i : ℂ) * Complex.I)
    have hbase : levelGapScaledDriftPolynomial (fun _ ↦ 1) B b a (x, (1 : ℝ) • ξ) =
        L + (b : ℂ) := by
      simp only [levelGapScaledDriftPolynomial, L, one_smul, Complex.ofReal_one, one_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hscaled : levelGapScaledDriftPolynomial H B 0 a (x, H a • ξ) = (H a : ℂ) * L := by
      simp only [levelGapScaledDriftPolynomial, L, Complex.ofReal_zero, mul_zero, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [hbase, hscaled, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hHa)]
  have hs := levelGapPrincipalRowSymbols_eq_synthesis hH hg lo hi a x₀ hJm hJ hJi
    hvB hkB hν hF hG hFrec hGrec hDrec hdata hqB hμ x ξ
  change (2 * weylShiftSymbol μ (bnd (q 1) J) y ξ -
      weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (bnd (q 0) J) (bnd v N)) y ξ / Complex.I,
    (2 * weylShiftSymbol μ (bnd (q 1) J) y ξ -
      weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (bnd (q 0) J) (bnd v N)) y ξ / Complex.I) *
        weylShiftSymbol ν (bnd d₀ N) y ξ - (H a : ℂ) *
          (weylShiftSymbol μ (bnd (q 2) J) y ξ +
            weylPairShiftSymbol μ ν (fun p η ↦ bnd (q 1) J p.1 η * bnd v N p.2 η) y ξ -
              weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (bnd (q 0) J) (bnd k N)) y ξ / Complex.I)) =
        _ at hs
  have hj (j : ℕ) : weylShiftSymbol μ (bnd (q j) J) y ξ = jet j :=
    weyl_shift_symbol_normalize_gap_shift J hJm hJ (q j) y ξ
  rw [weyl_pair_shift_symbol_mul, hj, hj, hpv, hFrec, hDrec, hDval, hFval] at hs
  rw [← hs]
  apply Prod.ext
  · dsimp only [vel]
    ring
  · dsimp only [disp, vel]
    have hi : (H a : ℂ) * (H a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hHa)
    linear_combination -hpk + (2 * jet 1 * dval) * hi

/-- On the physical velocity slice the ordered time-jet and Poisson
terms act by the synthesized principal Hill row. -/
theorem ae_level_gap_neighbor_velocity_principal_row
    {H : ℝ → ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    (lo hi a b : ℝ) (x₀ : Space) (hHa : H a ≠ 0)
    (bs : Fin 3 → Sc) (hbs : ∀ j x, bs j x = (B j (a, x) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ)
    (J N : Space → ℝ) (hJm : Measurable J) (hNm : Measurable N)
    (hJ : ∀ z, 0 < J z) (hN : ∀ z, 0 < N z) (hJi : Integrable J Σ) (hNi : Integrable N Σ) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    let ν := Σ.withDensity fun z ↦ ENNReal.ofReal (N z)
    let v := fun z ξ ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ
    let k := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1
    let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
    let d := levelScaledGraphDriftAmplitude B a (H a)
    let d₀ := levelGapDriftSynthesisAmplitude B a (H a) 0
    let F (p : Space × Space) := weylShiftSymbol Σ v p.1 p.2
    let G (p : Space × Space) := weylShiftSymbol Σ k p.1 p.2
    let D (p : Space × Space) := weylShiftSymbol Σ d₀ p.1 p.2
    let q j := levelMetricComplementTimeJetAmplitude H g lo hi a x₀ j
    let jphys := fun j y ξ ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ)
    let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
    let _pF := levelScaledWeylPoissonAmplitude (H a) (q 0) f
    let bnd (h : Space → Space → ℂ) (M : Space → ℝ) := fun z ξ ↦ h z ξ / (M z : ℂ)
    Differentiable ℝ F → Differentiable ℝ G →
    WeylAmplitudeBounds (bnd (q 0) J) 0 →
    WeylAmplitudeBounds (bnd v N) 1 →
    WeylAmplitudeBounds (bnd k N) 2 →
    Integrable (fun z : Space ↦ ‖z‖) μ → Integrable (fun z : Space ↦ ‖z‖) ν →
    (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun y ↦ jphys j y ξ - jphys j x₀ ξ) ∧
      HasCompactSupport (fun y ↦ jphys j y ξ - jphys j x₀ ξ)) →
    let row (x ξ : Space) := (levelGapPrincipalRowSymbols H g lo hi a F G D (κ • x) ξ).1
    let w := levelGapShiftAmplitude row (row x₀)
    (∀ ξ, ContDiff ℝ 8 (fun x ↦ row x ξ - row x₀ ξ) ∧
      HasCompactSupport (fun x ↦ row x ξ - row x₀ ξ)) →
    Measurable (Function.uncurry (q 1)) → Measurable (Function.uncurry pD) →
    Measurable (Function.uncurry w) →
    ∀ (A C : Space → ℝ) (B : Space × Space → ℝ),
      Measurable A → Measurable B → Measurable C →
      Integrable A Σ → Integrable B (Σ.prod volume) → Integrable C Σ →
      (∀ z ξ, ‖q 1 z ξ‖ ≤ A z) → (∀ p ξ, ‖pD p ξ‖ ≤ B p) →
      (∀ z ξ, ‖w z ξ‖ ≤ C z) →
      ∀ u : Sc,
        (fun ξ ↦ 2 * (weylFourierOp Σ (q 1) u ξ - weylPairIntegral Σ volume pD u ξ)) =ᵐ[volume]
          weylFourierOp Σ w u := by
  intro μ ν v k f d d₀ F G D q jphys pD pF bnd hF hG hqB hvB hkB hμ hν hdata
    row w hw hqm hpm hwm A C B hAm hBm hCm hAi hBi hCi hA hB hC u
  have hκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hphase (Y ξ : Space) : weylShiftSymbol Σ w Y ξ =
      2 * (weylShiftSymbol Σ (q 1) Y ξ - weylPairShiftSymbol Σ volume pD Y ξ) := by
    let y := κ⁻¹ • Y
    have he : κ • y = Y := by dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
    have hx : weylShiftSymbol Σ w (κ • y) ξ = row y ξ := by
      have h := weylShiftSymbol_weighted_levelGapShiftAmplitude (W := fun _ : Space ↦ 1)
        measurable_const (fun _ ↦ one_pos) y ξ (hw ξ).1 (hw ξ).2
      simpa only [ENNReal.ofReal_one, withDensity_const, one_smul, Complex.ofReal_one, div_one] using h
    have hh := congrArg Prod.fst (level_gap_neighbor_principal_phase_symbols hH hg lo hi a b x₀ hHa
      bs hbs q₂ q₁ q₀ g₀ J N hJm hNm hJ hN hJi hNi hF hG hqB hvB hkB hμ hν hdata y ξ)
    rw [← he, hx]
    exact hh.symm
  let a (z ξ : Space) := (2 : ℂ) * q 1 z ξ
  let b₀ (p : Space × Space) (ξ : Space) := (-2 : ℂ) * pD p ξ
  let s (p : Space × Space) := p.1 + p.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  have ham : Measurable (Function.uncurry a) := measurable_const.mul hqm
  have hbm : Measurable (Function.uncurry b₀) := measurable_const.mul hpm
  have ha (z ξ : Space) : ‖a z ξ‖ ≤ 2 * A z := by
    simp only [a, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hA z ξ) two_pos.le
  have hb₀ (p ξ) : ‖b₀ p ξ‖ ≤ 2 * B p := by
    simp only [b₀, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hB p ξ) two_pos.le
  have hsynth (ξ y : Space) : (∫ z, radianPhase y z * a z ξ ∂Σ) +
      (∫ p, radianPhase y (s p) * b₀ p ξ ∂(Σ.prod volume)) = ∫ z, radianPhase y z * w z ξ ∂Σ := by
    change (∫ z, radianPhase y (id z) * (2 * q 1 z ξ) ∂Σ) +
      (∫ p, radianPhase y (s p) * ((-2) * pD p ξ) ∂(Σ.prod volume)) = _
    rw [midpoint_phase_const_mul, midpoint_phase_const_mul]
    change 2 * weylShiftSymbol Σ (q 1) y ξ + (-2) * weylPairShiftSymbol Σ volume pD y ξ =
      weylShiftSymbol Σ w y ξ
    rw [hphase]
    ring
  have he := ae_neighbor_midpoint_add measurable_id hs measurable_id ham hbm hwm
    (measurable_const.mul hAm) (measurable_const.mul hBm) hCm (hAi.const_mul 2) (hBi.const_mul 2)
    hCi ha hb₀ hC hsynth u
  filter_upwards [he] with ξ hξ
  change levelMidpointShiftIntegral Σ id (fun z x ↦ 2 * q 1 z x) u ξ +
    levelMidpointShiftIntegral (Σ.prod volume) s (fun p x ↦ (-2) * pD p x) u ξ =
      weylFourierOp Σ w u ξ at hξ
  rw [midpoint_action_const_mul, midpoint_action_const_mul] at hξ
  change 2 * (levelMidpointShiftIntegral Σ id (q 1) u ξ -
    levelMidpointShiftIntegral (Σ.prod volume) s pD u ξ) = _
  rw [mul_sub, sub_eq_add_neg, ← neg_mul]
  exact hξ

private theorem neighbor_midpoint_product_swap
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] (q d : Space → Space → ℂ)
    (v : Space → ℂ) (ξ : Space) :
    weylPairIntegral μ ν (fun p x ↦ q p.1 x * d p.2 x) v ξ =
      weylPairIntegral ν μ (fun p x ↦ d p.1 x * q p.2 x) v ξ := by
  unfold weylPairIntegral
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, mul_comm (d _ _)]

/-- The unmerged physical displacement row and the synthesized Hill
row have the same action. The two ordered drift/time-jet midpoint
products cancel exactly after interchanging their shift variables. -/
theorem ae_level_gap_neighbor_displacement_principal_row
    {H : ℝ → ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    (lo hi a b : ℝ) (x₀ : Space) (hHa : H a ≠ 0)
    (bs : Fin 3 → Sc) (hbs : ∀ j x, bs j x = (B j (a, x) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ)
    (J N : Space → ℝ) (hJm : Measurable J) (hNm : Measurable N)
    (hJ : ∀ z, 0 < J z) (hN : ∀ z, 0 < N z) (hJi : Integrable J Σ) (hNi : Integrable N Σ) :
    let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
    let ν := Σ.withDensity fun z ↦ ENNReal.ofReal (N z)
    let v := fun z ξ ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ
    let k := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1
    let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
    let d := levelScaledGraphDriftAmplitude B a (H a)
    let d₀ := levelGapDriftSynthesisAmplitude B a (H a) 0
    let F (p : Space × Space) := weylShiftSymbol Σ v p.1 p.2
    let G (p : Space × Space) := weylShiftSymbol Σ k p.1 p.2
    let D (p : Space × Space) := weylShiftSymbol Σ d₀ p.1 p.2
    let q j := levelMetricComplementTimeJetAmplitude H g lo hi a x₀ j
    let jphys := fun j y ξ ↦ ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ)
    let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
    let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) f
    let bnd (h : Space → Space → ℂ) (M : Space → ℝ) := fun z ξ ↦ h z ξ / (M z : ℂ)
    Differentiable ℝ F → Differentiable ℝ G →
    WeylAmplitudeBounds (bnd (q 0) J) 0 →
    WeylAmplitudeBounds (bnd v N) 1 →
    WeylAmplitudeBounds (bnd k N) 2 →
    Integrable (fun z : Space ↦ ‖z‖) μ → Integrable (fun z : Space ↦ ‖z‖) ν →
    (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun y ↦ jphys j y ξ - jphys j x₀ ξ) ∧
      HasCompactSupport (fun y ↦ jphys j y ξ - jphys j x₀ ξ)) →
    let row (x ξ : Space) := (levelGapPrincipalRowSymbols H g lo hi a F G D (κ • x) ξ).2
    let w := levelGapShiftAmplitude row (row x₀)
    let _s (p : Space × Space) := p.1 + p.2
    let t (p : (Space × Space) × Space) := p.1.1 + p.1.2 + p.2
    let a₀ (z ξ : Space) := -(H a : ℂ) * q 2 z ξ - ((H a : ℂ) * (2 * (b : ℂ))) * q 1 z ξ
    let a₁ (p : (Space × Space) × Space) (ξ : Space) := (-2 : ℂ) * (pD p.1 ξ * d p.2 ξ)
    (∀ ξ, ContDiff ℝ 8 (fun x ↦ row x ξ - row x₀ ξ) ∧
      HasCompactSupport (fun x ↦ row x ξ - row x₀ ξ)) →
    Measurable (Function.uncurry a₀) → Measurable (Function.uncurry a₁) →
    Measurable (Function.uncurry pF) → Measurable (Function.uncurry w) →
    ∀ (A C Q : Space → ℝ) (B : (Space × Space) × Space → ℝ) (E : Space × Space → ℝ),
      Measurable (Function.uncurry (q 1)) → Measurable (Function.uncurry (q 2)) →
      Integrable Q Σ → (∀ z ξ, ‖q 1 z ξ‖ ≤ Q z) → (∀ z ξ, ‖q 2 z ξ‖ ≤ Q z) →
      Measurable A → Measurable B → Measurable E → Measurable C →
      Integrable A Σ → Integrable B ((Σ.prod volume).prod volume) →
      Integrable E (Σ.prod Σ) → Integrable C Σ →
      (∀ z ξ, ‖a₀ z ξ‖ ≤ A z) → (∀ p ξ, ‖a₁ p ξ‖ ≤ B p) →
      (∀ p ξ, ‖pF p ξ‖ ≤ E p) → (∀ z ξ, ‖w z ξ‖ ≤ C z) →
      ∀ u : Sc,
        (fun ξ ↦
          2 * (weylPairIntegral Σ volume (fun p x ↦ q 1 p.1 x * d p.2 x) u ξ -
            levelMidpointShiftIntegral ((Σ.prod volume).prod volume) t
              (fun p x ↦ pD p.1 x * d p.2 x) u ξ) -
          (H a : ℂ) * weylFourierOp Σ (q 2) u ξ -
          2 * weylPairIntegral volume Σ (fun p x ↦ d p.1 x * q 1 p.2 x) u ξ -
          ((H a : ℂ) * (2 * (b : ℂ))) * weylFourierOp Σ (q 1) u ξ +
          weylPairIntegral Σ Σ pF u ξ) =ᵐ[volume] weylFourierOp Σ w u := by
  intro μ ν v k f d d₀ F G D q jphys pD pF bnd hF hG hqB hvB hkB hμ hν hdata
    row w s t a₀ a₁ hw h₀m h₁m hFm hwm A C Q B E hQ₁m hQ₂m hQi hQ₁ hQ₂ hAm hBm hEm hCm hAi hBi hEi hCi hA hB hE hC u
  have hκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hs : Measurable s := measurable_fst.add measurable_snd
  have ht : Measurable t := (measurable_fst.fst.add measurable_fst.snd).add measurable_snd
  have hphase (Y ξ : Space) : weylShiftSymbol Σ w Y ξ =
      (-2) * (weylPairShiftSymbol Σ volume pD Y ξ * weylShiftSymbol volume d Y ξ) -
      (H a : ℂ) * weylShiftSymbol Σ (q 2) Y ξ -
      ((H a : ℂ) * (2 * (b : ℂ))) * weylShiftSymbol Σ (q 1) Y ξ +
      weylPairShiftSymbol Σ Σ pF Y ξ := by
    let y := κ⁻¹ • Y
    have he : κ • y = Y := by dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
    have hx : weylShiftSymbol Σ w (κ • y) ξ = row y ξ := by
      have h := weylShiftSymbol_weighted_levelGapShiftAmplitude (W := fun _ : Space ↦ 1)
        measurable_const (fun _ ↦ one_pos) y ξ (hw ξ).1 (hw ξ).2
      simpa only [ENNReal.ofReal_one, withDensity_const, one_smul, Complex.ofReal_one, div_one] using h
    have hh := congrArg Prod.snd (level_gap_neighbor_principal_phase_symbols hH hg lo hi a b x₀ hHa
      bs hbs q₂ q₁ q₀ g₀ J N hJm hNm hJ hN hJi hNi hF hG hqB hvB hkB hμ hν hdata y ξ)
    rw [← he, hx]
    dsimp only [row]
    rw [← hh]
    dsimp only
    ring
  let M := midpointSumMeasure ((Σ.prod (volume : Measure Space)).prod (volume : Measure Space)) (Σ.prod Σ)
  let : SFinite M := midpointSumMeasure_sFinite _ _
  let shift := Sum.elim t s
  let amp := Sum.elim a₁ pF
  have hshape (x ξ : Space) :
      (∫ z, radianPhase x z * a₀ z ξ ∂Σ) +
        (∫ p, radianPhase x (shift p) * amp p ξ ∂M) = ∫ z, radianPhase x z * w z ξ ∂Σ := by
    rw [show _ = (∫ p, radianPhase x (t p) * a₁ p ξ ∂((Σ.prod volume).prod volume)) +
        ∫ p, radianPhase x (s p) * pF p ξ ∂(Σ.prod Σ) from
      midpoint_phase_sumElim ht hs h₁m hFm hBi hEi hB hE x ξ]
    change (∫ z, radianPhase x z * a₀ z ξ ∂Σ) +
      ((∫ p, radianPhase x (t p) * a₁ p ξ ∂((Σ.prod volume).prod volume)) +
        weylPairShiftSymbol Σ Σ pF x ξ) = weylShiftSymbol Σ w x ξ
    rw [hphase]
    have ha (z : Space) : radianPhase x z * a₀ z ξ =
        -(H a : ℂ) * (radianPhase x z * q 2 z ξ) -
          ((H a : ℂ) * (2 * (b : ℂ))) * (radianPhase x z * q 1 z ξ) := by
      dsimp only [a₀]
      ring
    have hi₁ := midpoint_phase_integrable (s := id) measurable_id hQ₁m hQi hQ₁ x ξ
    have hi₂ := midpoint_phase_integrable (s := id) measurable_id hQ₂m hQi hQ₂ x ξ
    simp only [id_eq] at hi₁ hi₂
    simp_rw [ha]
    dsimp only [a₁]
    rw [integral_sub (hi₂.const_mul _) (hi₁.const_mul _),
      integral_const_mul, integral_const_mul,
      midpoint_phase_const_mul (μ := ((Σ.prod volume).prod volume)) t
        (fun p η ↦ pD p.1 η * d p.2 η) (-2) x ξ]
    have hprod : (∫ p, radianPhase x (t p) * (pD p.1 ξ * d p.2 ξ) ∂((Σ.prod volume).prod volume)) =
        weylPairShiftSymbol Σ volume pD x ξ * weylShiftSymbol volume d x ξ :=
      level_gap_drift_midpoint_synthesis pD d x ξ
    rw [hprod]
    unfold weylShiftSymbol weylPairShiftSymbol
    ring
  have he := ae_neighbor_midpoint_add (μ := Σ) (ν := M) (τ := Σ)
    measurable_id (ht.sumElim hs) measurable_id
    h₀m (measurable_midpoint_sumElim h₁m hFm) hwm hAm (hBm.sumElim hEm) hCm
    hAi (midpoint_integrable_sumElim hBi hEi) hCi hA (midpoint_norm_sumElim_bound hB hE) hC (fun ξ y ↦ hshape y ξ) u
  filter_upwards [he] with ξ hξ
  change levelMidpointShiftIntegral Σ id a₀ u ξ + levelMidpointShiftIntegral M shift amp u ξ =
    weylFourierOp Σ w u ξ at hξ
  rw [show _ = levelMidpointShiftIntegral ((Σ.prod volume).prod volume) t a₁ u ξ +
      levelMidpointShiftIntegral (Σ.prod Σ) s pF u ξ from
    midpoint_action_sumElim ht hs h₁m hFm hBi hEi hB hE u ξ] at hξ
  have hshift := midpoint_action_const_mul (μ := ((Σ.prod volume).prod volume)) t
    (fun p η ↦ pD p.1 η * d p.2 η) (-2) u ξ
  change levelMidpointShiftIntegral ((Σ.prod volume).prod volume) t a₁ u ξ = _ at hshift
  rw [hshift] at hξ
  have hswap := neighbor_midpoint_product_swap (μ := Σ) (ν := volume) (q 1) d u ξ
  have hs₀ : levelMidpointShiftIntegral Σ id a₀ u ξ =
      -(H a : ℂ) * weylFourierOp Σ (q 2) u ξ -
        ((H a : ℂ) * (2 * (b : ℂ))) * weylFourierOp Σ (q 1) u ξ := by
    unfold levelMidpointShiftIntegral weylFourierOp
    have ht₁ := midpoint_action_integrable (s := id) measurable_id hQ₁m hQi hQ₁ u ξ
    have ht₂ := midpoint_action_integrable (s := id) measurable_id hQ₂m hQi hQ₂ u ξ
    simp only [id_eq] at ht₁ ht₂
    have hmul (z : Space) : a₀ z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z) =
        -(H a : ℂ) * (q 2 z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) -
          ((H a : ℂ) * (2 * (b : ℂ))) * (q 1 z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) := by
      dsimp only [a₀]
      ring
    simp_rw [id_eq, hmul]
    rw [integral_sub (ht₂.const_mul _) (ht₁.const_mul _),
      integral_const_mul, integral_const_mul]
  have hpF : levelMidpointShiftIntegral (Σ.prod Σ) s pF u ξ =
      weylPairIntegral Σ Σ pF u ξ := rfl
  rw [hs₀, hpF] at hξ
  rw [← hξ, ← hswap]
  ring

end NLW
