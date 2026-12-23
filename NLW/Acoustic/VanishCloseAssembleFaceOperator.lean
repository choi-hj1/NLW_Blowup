module

public import NLW.Acoustic.VanishCloseAssembleFaceBalance
public import NLW.Acoustic.VanishCloseFixedRowsOperators

import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time derivative of the operator of a test

Lemma 8.9, the derivative in time of a pairing. Along the scales `H' = - δ H` and a rotating phase
the operator of a test is differentiable in the operator norm, and its derivative is the operator of
the time derivative of the test.

* `assembleClm`: the operator on `L²`.
* `hasDerivAt_assembleAmp`: the derivative of the amplitude.
* `hasDerivAt_assembleClm`: the derivative of the operator.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- The operator of a test on `L²`. -/
@[expose] def assembleClm (G : PS × Space → ℝ) (H : ℝ) (θ : WeylPhaseAmbient) : L² →L[ℂ] L² :=
  fixedRowsOperator (assembleAmp G H θ)

/-- Scales and phases which follow the flow `H' = - δ H`, `θ' = i Ω θ`. -/
structure AssembleFlow (δ : ℝ) (Ω : ℝ × ℝ) (H : ℝ → ℝ) (θ : ℝ → WeylPhaseAmbient) : Prop where
  scale : ∀ t, HasDerivAt H (-δ * H t) t
  phase : ∀ t, HasDerivAt θ (slotCovPhaseField Ω (θ t)) t

variable {G : PS × Space → ℝ} {δ : ℝ} {Ω : ℝ × ℝ} {H : ℝ → ℝ} {θ : ℝ → WeylPhaseAmbient}

theorem assembleClm_ae (hG : AssembleTest G) (h : ℝ) (ϑ : WeylPhaseAmbient) (u : L²) :
    assembleClm G h ϑ u =ᵐ[volume] assembleOp G h ϑ u := by
  obtain ⟨_, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  exact fixedRowsOperator_ae (hq h ϑ) u

/-- The derivative of the amplitude along the flow. -/
theorem hasDerivAt_assembleAmp (hG : AssembleTest G) (hF : AssembleFlow δ Ω H θ) (z ξ : Space) (t : ℝ) :
    HasDerivAt (fun s ↦ assembleAmp G (H s) (θ s) z ξ)
      (assembleAmp (assembleTimeSymbol δ Ω G) (H t) (θ t) z ξ) t := by
  let v : PS := (-δ * H t, slotCovPhaseField Ω (θ t), (-δ) • (H t • ξ))
  have hγ : HasDerivAt (fun s ↦ ((H s, θ s, H s • ξ) : PS)) v t := by
    refine (hF.scale t).prodMk ((hF.phase t).prodMk ?_)
    exact ((hF.scale t).smul_const ξ).congr_deriv (by rw [smul_smul])
  have h := hasDerivAt_assembleFourier hG.toAssembleSmooth hγ z
  refine h.congr_deriv ?_
  unfold assembleAmp assembleFourier assembleTimeSymbol
  rfl

private theorem amp_second_order (hG : AssembleTest G) (hF : AssembleFlow δ Ω H θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z ξ : Space) (t s : ℝ), ‖assembleAmp G (H s) (θ s) z ξ -
      assembleAmp G (H t) (θ t) z ξ - (s - t) • assembleAmp (assembleTimeSymbol δ Ω G) (H t) (θ t) z ξ‖ ≤
        C * |s - t| ^ 2 * (J z ^ (8 : ℕ))⁻¹ := by
  have hG' := hG.timeSymbol δ Ω
  obtain ⟨C, hC, hq⟩ := exists_assembleAmp_le (hG'.timeSymbol δ Ω).toAssembleSmooth
  refine ⟨C, hC, fun z ξ t s ↦ ?_⟩
  let q (r : ℝ) := assembleAmp G (H r) (θ r) z ξ
  let q' (r : ℝ) := assembleAmp (assembleTimeSymbol δ Ω G) (H r) (θ r) z ξ
  let M := C * (J z ^ (8 : ℕ))⁻¹
  have hM : 0 ≤ M := mul_nonneg hC (fixedRows_inv_nonneg z 8)
  have h₁ (r : ℝ) : ‖q' r - q' t‖ ≤ M * |r - t| := by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := q')
      (fun x _ ↦ (hasDerivAt_assembleAmp hG' hF z ξ x).hasDerivWithinAt)
      (fun x _ ↦ (hq (H x) (θ x)).norm_le z ξ) (mem_univ t) (mem_univ r)
    rwa [Real.norm_eq_abs] at h
  have h₂ := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun r ↦ q r - (r - t) • q' t) (f' := fun r ↦ q' r - q' t) (C := M * |s - t|)
    (fun x _ ↦ (((hasDerivAt_assembleAmp hG hF z ξ x).sub
      (((hasDerivAt_id x).sub_const t).smul_const (q' t))).congr_deriv (by rw [one_smul])).hasDerivWithinAt)
    (fun x hx ↦ (h₁ x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hM))
    left_mem_uIcc right_mem_uIcc
  rw [sub_self, zero_smul, sub_zero, Real.norm_eq_abs] at h₂
  calc _ = ‖q s - (s - t) • q' t - q t‖ := by congr 1; abel
    _ ≤ M * |s - t| * |s - t| := h₂
    _ = _ := by simp only [M]; ring

/-- The operator of a test is differentiable along the flow, in the operator norm. -/
theorem hasDerivAt_assembleClm (hG : AssembleTest G) (hF : AssembleFlow δ Ω H θ) (t : ℝ) :
    HasDerivAt (fun s ↦ assembleClm G (H s) (θ s))
      (assembleClm (assembleTimeSymbol δ Ω G) (H t) (θ t)) t := by
  have hG' := hG.timeSymbol δ Ω
  obtain ⟨C, hC, h⟩ := amp_second_order hG hF
  obtain ⟨_, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  obtain ⟨_, -, hq'⟩ := exists_assembleAmp_le hG'.toAssembleSmooth
  have hb (s : ℝ) : ‖assembleClm G (H s) (θ s) - assembleClm G (H t) (θ t) -
      (s - t) • assembleClm (assembleTimeSymbol δ Ω G) (H t) (θ t)‖ ≤ fixedRowsMass * C * ‖s - t‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := fixedRowsMass_nonneg; positivity) fun u ↦ ?_
    let r (z ξ : Space) : ℂ := assembleAmp G (H s) (θ s) z ξ - assembleAmp G (H t) (θ t) z ξ -
      (s - t) • assembleAmp (assembleTimeSymbol δ Ω G) (H t) (θ t) z ξ
    have hr : FixedRowsAmp (C * |s - t| ^ 2) r :=
      ⟨((hq _ _).measurable.sub (hq _ _).measurable).sub ((hq' _ _).measurable.const_smul (s - t)),
        fun z ξ ↦ h z ξ t s⟩
    have hum : Measurable u := (Lp.stronglyMeasurable u).measurable
    have hul := fixedRowsLe_coe u
    have e : (assembleClm G (H s) (θ s) - assembleClm G (H t) (θ t) -
        (s - t) • assembleClm (assembleTimeSymbol δ Ω G) (H t) (θ t)) u = fixedRowsOperator r u := by
      refine Lp.ext ?_
      have i₁ := ((hq (H s) (θ s)).op_le hum hul).1
      have i₂ := ((hq (H t) (θ t)).op_le hum hul).1
      have i₃ := ((hq' (H t) (θ t)).op_le hum hul).1
      rw [sub_apply, sub_apply, smul_apply]
      filter_upwards [Lp.coeFn_sub (assembleClm G (H s) (θ s) u - assembleClm G (H t) (θ t) u)
          ((s - t) • assembleClm (assembleTimeSymbol δ Ω G) (H t) (θ t) u),
        Lp.coeFn_sub (assembleClm G (H s) (θ s) u) (assembleClm G (H t) (θ t) u),
        Lp.coeFn_smul (s - t) (assembleClm (assembleTimeSymbol δ Ω G) (H t) (θ t) u),
        assembleClm_ae hG (H s) (θ s) u, assembleClm_ae hG (H t) (θ t) u,
        assembleClm_ae hG' (H t) (θ t) u, fixedRowsOperator_ae hr u, i₁, i₂, i₃]
        with x e₁ e₂ e₃ e₄ e₅ e₆ e₇ i₁ i₂ i₃
      rw [e₁, Pi.sub_apply, e₂, Pi.sub_apply, e₃, Pi.smul_apply, e₄, e₅, e₆, e₇]
      let f₁ (z : Space) : ℂ := assembleAmp G (H s) (θ s) z (x - (1 / 2 : ℝ) • z) * u (x - z)
      let f₂ (z : Space) : ℂ := assembleAmp G (H t) (θ t) z (x - (1 / 2 : ℝ) • z) * u (x - z)
      let f₃ (z : Space) : ℂ :=
        assembleAmp (assembleTimeSymbol δ Ω G) (H t) (θ t) z (x - (1 / 2 : ℝ) • z) * u (x - z)
      have k₁ : Integrable fun z ↦ f₁ z - f₂ z := i₁.sub i₂
      have k₂ : Integrable fun z ↦ (s - t) • f₃ z := i₃.smul (s - t)
      have e₈ : ∫ z, (f₁ z - f₂ z - (s - t) • f₃ z) =
          (∫ z, f₁ z) - (∫ z, f₂ z) - (s - t) • ∫ z, f₃ z := by
        rw [integral_sub k₁ k₂, integral_sub i₁ i₂, integral_smul]
      refine e₈.symm.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
      simp only [r, f₁, f₂, f₃, Complex.real_smul]
      ring
    rw [e]
    refine (norm_fixedRowsOperator_le hr u).trans_eq ?_
    rw [Real.norm_eq_abs]
    ring
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound (fixedRowsMass * C) (.of_forall fun s ↦ ?_)).trans_isLittleO
    (g := fun s : ℝ ↦ ‖s - t‖ ^ 2) ?_
  · rw [norm_pow, norm_norm]
    exact hb s
  · have h₀ : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 0) := by
      have h₁ : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 (t - t)) := tendsto_id.sub_const t
      rwa [sub_self] at h₁
    have h₁ := (Asymptotics.isLittleO_norm_pow_id (E' := ℝ) one_lt_two).comp_tendsto h₀
    exact h₁

end NLW
