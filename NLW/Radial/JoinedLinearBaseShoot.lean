module

public import NLW.Radial.JoinedLinearBaseField
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The boundary condition for one mode

Proposition 5.3, step 1 of the proof (the inverse of the radial operator). If the unperturbed joined
operator is injective on the smooth joined fields, the regular homogeneous solution of a mode with
value one at the center does not vanish at `x_-`. Hence the Dirichlet condition at `x_-` can be met,
and every smooth source of one mode, with the change of representation between its two radial
functions, is attained. The injectivity is a hypothesis of this file; `JoinedLinearBaseExists`
obtains it from the estimate of order zero.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- Two continuous functions with the same mode agree on the ball `ξ < T`, including the center. -/
theorem IsJoinedLinearBaseBallMode.eq_of_lt {m : ℤ × ℤ} {H : Space → ℝ} {T : ℝ} {w : ℝ → ℂ}
    {f f' : Cell → ℝ} (h : IsJoinedLinearBaseBallMode m H T w f)
    (h' : IsJoinedLinearBaseBallMode m H T w f') (hf : Continuous f) (hf' : Continuous f')
    (hT : 0 < T) {y : Cell} (hy : Real.arsinh ‖y.2‖ < T) : f y = f' y := by
  obtain ⟨Θ, Y⟩ := y
  change Real.arsinh ‖Y‖ < T at hy
  have key (y : Space) (hy : ‖y‖ = 1) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      f (Θ, Real.sinh s • y) = f' (Θ, Real.sinh s • y) := (h Θ y hy s hs).trans (h' Θ y hy s
          hs).symm
  by_cases hY : Y = 0
  · let y : Space := EuclideanSpace.single 0 1
    have hy₁ : ‖y‖ = 1 := by simp [y]
    have hc : Continuous fun s : ℝ => ((Θ, Real.sinh s • y) : Cell) :=
      continuous_const.prodMk (Real.continuous_sinh.smul continuous_const)
    have h₁ : Tendsto (fun s : ℝ => f (Θ, Real.sinh s • y)) (𝓝[>] 0) (𝓝 (f (Θ, Y))) := by
      have h₂ := (hf.comp hc).tendsto 0
      simp only [Function.comp_apply, Real.sinh_zero, zero_smul, ← hY] at h₂
      exact h₂.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun s : ℝ => f' (Θ, Real.sinh s • y)) (𝓝[>] 0) (𝓝 (f' (Θ, Y))) := by
      have h₂ := (hf'.comp hc).tendsto 0
      simp only [Function.comp_apply, Real.sinh_zero, zero_smul, ← hY] at h₂
      exact h₂.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    exact key y hy₁ s hs
  · have hY' : 0 < ‖Y‖ := norm_pos_iff.2 hY
    have h₁ := key (‖Y‖⁻¹ • Y) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hY'.ne'])
      (Real.arsinh ‖Y‖) ⟨Real.arsinh_pos_iff.2 hY', hy⟩
    rwa [Real.sinh_arsinh, smul_inv_smul₀ hY'.ne'] at h₁

namespace JoinedParams

variable (q : JoinedParams)

/-- The points of the ball carry the measure of the ball. -/
theorem ae_ballMeasure_arsinh (i : Option UnitSphere) :
    ∀ᵐ y ∂q.ballMeasure i, Real.arsinh ‖y.2‖ ≤ q.xiCut := by
  refine (withDensity_absolutelyContinuous _ _).ae_le (q.ballBaseMeasure_ae_mem.mono fun y hy => ?_)
  have h : hyperbolicChartDist y.2 0 ≤ q.xiCut := hy.2
  rwa [hyperbolicChartDist, joinedHyperboloidBoost_zero] at h

theorem ae_outerMeasure_mem (i : Option UnitSphere) :
    ∀ᵐ z ∂q.outerMeasure i, z.1 ∈ Icc q.left q.right ∧ ‖z.2.2‖ = 1 :=
  (joinedOuterMeasure_ae_mem (ae_smallCellMeasure q.S)).mono fun _ hz =>
    ⟨hz.1, mem_sphere_zero_iff_norm.1 hz.2.2⟩

/-- A continuous function which vanishes almost everywhere in the measure of the ball vanishes at
the points of the interior of the ball with torus variables in `(0, 1)`. -/
theorem eq_zero_of_ae_ballMeasure {g : Cell → ℝ} (hg : Continuous g)
    (h : ∀ᵐ y ∂q.ballMeasure none, g y = 0) {y : Cell} (h₁ : y.1.1 ∈ Ioo (0 : ℝ) 1)
    (h₂ : y.1.2 ∈ Ioo (0 : ℝ) 1) (h₃ : Real.arsinh ‖y.2‖ < q.xiCut) : g y = 0 := by
  let B := hyperbolicChartClosedBall 0 q.xiCut
  have hB : MeasurableSet B := measurableSet_hyperbolicChartClosedBall 0 _
  have hbase : ∀ᵐ y ∂q.ballBaseMeasure, g y = 0 := by
    refine (withDensity_absolutelyContinuous' ?_ ?_).ae_le h
    · exact (measurable_const : Measurable fun _ : Cell => ENNReal.ofReal 1).aemeasurable
    · exact ae_of_all _ fun _ => by
        change ENNReal.ofReal 1 ≠ 0
        simp
  have : SFinite hyperbolicChartVolume := by
    unfold hyperbolicChartVolume
    infer_instance
  have hac : (volume : Measure Space).restrict B ≪ hyperbolicChartVolume.restrict B := by
    refine Measure.AbsolutelyContinuous.restrict (withDensity_absolutelyContinuous' ?_ ?_) B
    · have hT : Continuous joinedHyperboloidTime :=
        (continuous_const.add (continuous_norm.pow 2)).sqrt
      exact hT.measurable.inv.ennreal_ofReal.aemeasurable
    · refine ae_of_all _ fun x => ?_
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hvol : ∀ᵐ y ∂(volume : Measure Cell).restrict ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ B), g y = 0 := by
    have h₄ : (volume : Measure Cell).restrict ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ B) =
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).prod
          (volume.restrict B) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      rfl
    rw [h₄]
    exact (Measure.AbsolutelyContinuous.rfl.prod hac).ae_le hbase
  let U : Set Cell := (Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ {Y | Real.arsinh ‖Y‖ < q.xiCut}
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).prod
    (isOpen_lt (Real.continuous_arsinh.comp continuous_norm) continuous_const)
  have hUB : U ⊆ (Icc 0 1 ×ˢ Icc 0 1) ×ˢ B := by
    refine prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) fun Y hY => ?_
    change hyperbolicChartDist Y 0 ≤ q.xiCut
    rw [hyperbolicChartDist, joinedHyperboloidBoost_zero]
    exact le_of_lt hY
  have h₅ : g =ᵐ[(volume : Measure Cell).restrict U] fun _ => 0 :=
    ae_restrict_of_ae_restrict_of_subset hUB hvol
  exact Measure.eqOn_open_of_ae_eq h₅ hU hg.continuousOn continuousOn_const ⟨⟨h₁, h₂⟩, h₃⟩

/-- The assertion that the unperturbed joined operator is injective on the smooth joined fields. It
follows from the estimate at order zero (`BaseEstimate.injective`). -/
@[expose] def BaseInjective : Prop :=
  ∀ z ∈ q.fieldSpace, (∀ᵐ y ∂q.ballMeasure none, ((q.baseOperator z).1 : Cell → ℝ) y = 0) →
    (∀ᵐ w ∂q.outerMeasure none, ((q.baseOperator z).2 : Outer → ℝ) w = 0) →
      ∀ᵐ y ∂q.ballMeasure none, (z.1 : Cell → ℝ) y = 0

variable {q} {m : ℤ × ℤ} {l : ℕ} {H : Space → ℝ} {β g w X : ℝ → ℂ}

/-- The regular homogeneous solution with value one at the center does not vanish at `x_-`. -/
theorem IsModePair.left_ne_zero (hinj : q.BaseInjective) (hH : IsSolidHarmonic l H) {y : Space}
    (hy : ‖y‖ = 1) (hHy : H y ≠ 0)
    (h : q.IsModePair m l (fun _ => 0) (fun _ => 0) w X) (hw : w 0 = 1) : X q.left ≠ 0 := by
  intro hleft
  obtain ⟨z, hz, hf, hb, ho⟩ := h.exists_field hH hleft
  have hz₀ : ∀ᵐ y ∂q.ballMeasure none, (z.1 : Cell → ℝ) y = 0 := by
    refine hinj z hz ((q.ae_ballMeasure_arsinh none).mono fun y hy => ?_)
      ((q.ae_outerMeasure_mem none).mono fun x hx => ?_)
    · have h₀ : IsJoinedLinearBaseBallMode m H q.modeRadius (fun _ => 0) (fun _ : Cell => (0 : ℝ))
        :=
        fun Θ y _ s _ => by simp
      exact hb.eq_of_lt h₀ (joinedSmoothAlgebra_contDiff _).continuous continuous_const
        q.modeRadius_pos (hy.trans_lt q.xiCut_lt_modeRadius)
    · have h₁ := ho x.2.1 x.2.2 hx.2 x.1 (q.Icc_subset_shellInterval hx.1)
      rw [zero_mul, Complex.zero_re, zero_mul] at h₁
      exact h₁
  let Θ : ℝ × ℝ := (1 / 2, 1 / 2)
  set p := joinedLinearBasePhase m Θ with hp
  have h₁ : ∀ s ∈ Ioo 0 q.xiCut, (w s * p).re = 0 := fun s hs => by
    have hS : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs.1
    have h₂ := q.eq_zero_of_ae_ballMeasure (joinedSmoothAlgebra_contDiff z.1).continuous hz₀
      (y := (Θ, Real.sinh s • y)) (by constructor <;> norm_num [Θ]) (by constructor <;> norm_num
          [Θ])
      (by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hS.le, Real.arsinh_sinh]; exact hs.2)
    rw [hf Θ y hy s ⟨hs.1, hs.2.trans q.xiCut_lt_modeRadius⟩, hH.homogeneous] at h₂
    exact (mul_eq_zero.1 h₂).resolve_right (mul_ne_zero (pow_pos hS l).ne' hHy)
  have h₂ : p.re = 0 := by
    have hc : Continuous fun s => (w s * p).re :=
      Complex.continuous_re.comp (h.smooth_ball.continuous.mul continuous_const)
    have h₃ : Tendsto (fun s => (w s * p).re) (𝓝[>] 0) (𝓝 p.re) := by
      have h₄ := hc.tendsto 0
      rw [hw, one_mul] at h₄
      exact h₄.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h₃ (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT q.xiCut_pos] with s hs
    exact (h₁ s hs).symm
  have h₃ : p.re ≠ 0 := by
    have h₄ : p = Complex.exp (((m.1 + m.2 : ℤ) : ℂ) * (Real.pi * Complex.I)) := by
      rw [hp, joinedLinearBasePhase]
      congr 1
      push_cast [Θ]
      ring
    rw [h₄, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    rcases Int.even_or_odd (m.1 + m.2) with h₅ | h₅
    · rw [h₅.neg_one_zpow]
      norm_num
    · rw [h₅.neg_one_zpow]
      norm_num
  exact h₃ h₂

/-- Proposition 5.3, step 1 of the proof (the inverse of the radial operator): every smooth source
of one mode is attained by a smooth joined field. -/
theorem exists_field_of_mode (hinj : q.BaseInjective) (hH : IsSolidHarmonic l H)
    (hβ : ContDiff ℝ ∞ β) (heven : Function.Even β) (hg : ContDiff ℝ ∞ g)
    (hβg : ∀ x ∈ q.clampInterval, g x = q.modeTransition m l q.sourceFactor β x) :
    ∃ z ∈ q.fieldSpace,
      IsJoinedLinearBaseBallMode m H q.modeRadius β ((q.baseOperator z).1 : Cell → ℝ) ∧
      IsJoinedLinearBaseOuterMode m H q.shellInterval g ((q.baseOperator z).2 : Outer → ℝ) := by
  by_cases hH₀ : ∃ y : Space, ‖y‖ = 1 ∧ H y ≠ 0
  · obtain ⟨y, hy, hHy⟩ := hH₀
    obtain ⟨w₀, X₀, h₀, -⟩ := exists_isModePair (m := m) hH hy hHy hβ heven hg hβg 0
    obtain ⟨w₁, X₁, h₁, hw₁⟩ := exists_isModePair (q := q) (m := m) hH hy hHy
      (β := fun _ => 0) (g := fun _ => 0) contDiff_const (fun _ => rfl) contDiff_const
        (fun x _ => by rw [modeTransition, mul_zero]) 1
    have hne := h₁.left_ne_zero hinj hH hy hHy hw₁
    have h := h₀.add_mul h₁ (-X₀ q.left / X₁ q.left)
    simp only [mul_zero, add_zero] at h
    obtain ⟨z, hz, -, hb, ho⟩ := h.exists_field hH (by
      rw [div_mul_cancel₀ _ hne, add_neg_cancel])
    exact ⟨z, hz, hb, ho⟩
  · have hH₁ (y : Space) (hy : ‖y‖ = 1) : H y = 0 := by
      by_contra h
      exact hH₀ ⟨y, hy, h⟩
    refine ⟨0, zero_mem _, fun Θ y hy s _ => ?_, fun Θ y hy x _ => ?_⟩
    · rw [map_zero, hH.homogeneous, hH₁ y hy, mul_zero, mul_zero]
      rfl
    · rw [map_zero, hH₁ y hy, mul_zero]
      rfl

end JoinedParams

end NLW
