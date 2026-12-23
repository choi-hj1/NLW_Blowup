module

public import NLW.Acoustic.SeedLinearizedFrame
public import NLW.Acoustic.ShiftedWeakToClassical
import NLW.Acoustic.SeedTrialOpChart
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # The shifted linearization depends continuously on two derivatives of the graph

Section 6.5. The coefficients of the shifted linearization at a point are rational functions of the
first and second derivatives of the graph at this point, with the denominators `W = 1 - |∇g|²` and
`w = 1 + ∂_τ g` (`w` is `t̂_τ` in the paper). If the derivatives of a sequence of graphs converge at
the point and the two denominators are bounded below uniformly, the values of the operators on a
fixed function converge.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

section Jets

variable {n : ℕ} {P : ℕ → SeedFirstJet n} {H : ℕ → SeedHessianJet n} {p : SeedFirstJet n}
  {h : SeedHessianJet n}

/-- The variation of the interior expression depends continuously on the jets of the graph. -/
theorem seedLinearized_tendsto_variation (hP : Tendsto P atTop (𝓝 p)) (hH : Tendsto H atTop (𝓝 h))
    (hW : seedSpacelike p ≠ 0) (hw : seedSlope p ≠ 0) (α δ : ℝ) (v : SeedFirstJet n) (K : SeedHessianJet n) :
    Tendsto (fun k => acousticInteriorVariation α δ (P k) v (H k) K) atTop
      (𝓝 (acousticInteriorVariation α δ p v h K)) := by
  have p₁ : Tendsto (fun k => (P k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hP
  have p₂ (i : Fin n) : Tendsto (fun k => (P k).2 i) atTop (𝓝 (p.2 i)) :=
    ((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto p).comp hP)
  have h₁ (i j : Fin n) : Tendsto (fun k => (H k).1 i j) atTop (𝓝 (h.1 i j)) :=
    ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp
      ((continuous_fst.tendsto h).comp hH))
  have h₂ (i : Fin n) : Tendsto (fun k => (H k).2.1 i) atTop (𝓝 (h.2.1 i)) :=
    ((continuous_apply i).tendsto _).comp (((continuous_fst.comp continuous_snd).tendsto h).comp hH)
  have h₃ : Tendsto (fun k => (H k).2.2) atTop (𝓝 h.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto h).comp hH
  have hs : Tendsto (fun k => seedSlope (P k)) atTop (𝓝 (seedSlope p)) := p₁.const_add 1
  have hS : Tendsto (fun k => seedSpacelike (P k)) atTop (𝓝 (seedSpacelike p)) :=
    (tendsto_finsetSum _ fun i _ => (p₂ i).pow 2).const_sub 1
  have hd : Tendsto (fun k => seedSpacelikeVariation (P k) v) atTop (𝓝 (seedSpacelikeVariation p v)) :=
    (tendsto_finsetSum _ fun i _ => ((p₂ i).const_mul 2).mul_const (v.2 i)).neg
  -- the tensor
  have t₁ (i j : Fin n) : Tendsto (fun k => (seedTensor α (P k)).1 i j) atTop (𝓝 ((seedTensor α p).1 i j)) :=
    ((((p₂ i).mul (p₂ j)).const_mul (2 * α)).div hS hW).const_sub _
  have t₂ (i : Fin n) : Tendsto (fun k => (seedTensor α (P k)).2.1 i) atTop (𝓝 ((seedTensor α p).2.1 i)) :=
    ((p₂ i).const_mul _).div hs hw
  have t₃ : Tendsto (fun k => (seedTensor α (P k)).2.2) atTop (𝓝 ((seedTensor α p).2.2)) :=
    (hS.const_mul _).div (hs.pow 2) (pow_ne_zero 2 hw)
  -- its variation
  have v₁ (i j : Fin n) : Tendsto (fun k => (seedTensorVariation α (P k) v).1 i j) atTop
      (𝓝 ((seedTensorVariation α p v).1 i j)) :=
    (((((((p₂ j).const_mul (v.2 i)).add ((p₂ i).mul_const (v.2 j))).mul hS).sub
      (((p₂ i).mul (p₂ j)).mul hd)).const_mul (-(2 * α))).div (hS.pow 2) (pow_ne_zero 2 hW))
  have v₂ (i : Fin n) : Tendsto (fun k => (seedTensorVariation α (P k) v).2.1 i) atTop
      (𝓝 ((seedTensorVariation α p v).2.1 i)) :=
    (((hs.const_mul (v.2 i)).sub ((p₂ i).mul_const v.1)).const_mul _).div (hs.pow 2) (pow_ne_zero 2 hw)
  have v₃ : Tendsto (fun k => (seedTensorVariation α (P k) v).2.2) atTop
      (𝓝 ((seedTensorVariation α p v).2.2)) :=
    (((hd.mul (hs.pow 2)).sub (hS.mul ((hs.const_mul 2).mul_const v.1))).const_mul _).div
      ((hs.pow 2).pow 2) (pow_ne_zero 2 (pow_ne_zero 2 hw))
  simp only [acousticInteriorVariation, seedContract_apply]
  refine ((((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (t₁ i j).const_mul _).add
    (tendsto_finsetSum _ fun i _ => (t₂ i).const_mul _)).add (t₃.const_mul _)).add
      (((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h₁ i j).mul (v₁ i j)).add
        (tendsto_finsetSum _ fun i _ => ((h₂ i).const_mul 2).mul (v₂ i))).add (h₃.mul v₃))).add ?_
  exact (((hd.mul hs).sub (hS.mul_const v.1)).div (hs.pow 2) (pow_ne_zero 2 hw)).const_mul _

end Jets

/-- The first jets of the graphs `B + c v_k` at a point converge to the one of `B + c f`, if the first derivatives of the
functions `v_k` converge at the point to the one of `f`. -/
theorem seedLinearized_tendsto_ballFirst (ε c : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {B f : Slow → ℝ} {v : ℕ → Slow → ℝ} (hB : ContDiff ℝ 2 B) (hf : ContDiff ℝ 2 f) (hv : ∀ k, ContDiff ℝ 2 (v k))
    {y : Slow} (h₁ : Tendsto (fun k => fderiv ℝ (v k) y) atTop (𝓝 (fderiv ℝ f y))) :
    Tendsto (fun k => seedTrialOpBallFirst ε Ω b (fun y => B y + c * v k y) y) atTop
      (𝓝 (seedTrialOpBallFirst ε Ω b (fun y => B y + c * f y) y)) := by
  have hdiff {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (x : Slow) : DifferentiableAt ℝ u x :=
    hu.differentiable (by norm_num) x
  have t₁ (a : Slow) : Tendsto (fun k => fderiv ℝ (fun y => B y + c * v k y) y a) atTop
      (𝓝 (fderiv ℝ (fun y => B y + c * f y) y a)) := by
    have h₃ : Tendsto (fun k => fderiv ℝ (v k) y a) atTop (𝓝 (fderiv ℝ f y a)) :=
      ((ContinuousLinearMap.apply ℝ ℝ a).continuous.tendsto _).comp h₁
    have h₄ {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) : fderiv ℝ (fun y => B y + c * u y) y a =
        fderiv ℝ B y a + c * fderiv ℝ u y a := by
      rw [fderiv_fun_add (hdiff hB y) ((hdiff hu y).const_mul c), fderiv_const_mul (hdiff hu y)]
      rfl
    simp only [h₄ hf, h₄ (hv _)]
    exact (h₃.const_mul c).const_add _
  have e {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) := acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω
    ((hB.add (contDiff_const.mul hu) : ContDiff ℝ 2 fun y => B y + c * u y).of_le one_le_two) y
  simp only [seedTrialOpBallFirst, e hf, e (hv _)]
  exact (t₁ _).prodMk_nhds (tendsto_pi_nhds.2 fun i => t₁ _)

/-- Section 6.5, (2.12): the values of the shifted linearization at the graphs `B + c v_k` on a
function `h` of class `C²` converge to those at the graph `B + c f`, if the first and second
derivatives of the functions `v_k` converge at the point to those of `f` and the denominators of the
graphs `B + c v_k` are bounded below at the point. The functions `B`, `v_k` and `f` are of class
`C²`. -/
theorem seedLinearized_tendsto_shiftedOperator {α : ℝ} (hα : α ≠ 0) (δ γ ε c : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) {B f h : Slow → ℝ} {v : ℕ → Slow → ℝ} (hB : ContDiff ℝ 2 B)
    (hf : ContDiff ℝ 2 f) (hv : ∀ k, ContDiff ℝ 2 (v k)) (hh : ContDiff ℝ 2 h) {y : Slow}
    (h₁ : Tendsto (fun k => fderiv ℝ (v k) y) atTop (𝓝 (fderiv ℝ f y)))
    (h₂ : Tendsto (fun k => fderiv ℝ (fderiv ℝ (v k)) y) atTop (𝓝 (fderiv ℝ (fderiv ℝ f) y))) {d : ℝ} (hd : 0 < d)
    (hW : ∀ k, d ≤ |seedSpacelike (seedTrialOpBallFirst ε Ω b (fun y => B y + c * v k y) y)|)
    (hw : ∀ k, d ≤ |seedSlope (seedTrialOpBallFirst ε Ω b (fun y => B y + c * v k y) y)|) :
    Tendsto (fun k => shiftedInteriorChartOperator α δ γ (ε⁻¹ • Ω) b
        (fun η => graphTrialBallSlowSlice (ε⁻¹ • Ω) η fun y => B y + c * v k y) h y) atTop
      (𝓝 (shiftedInteriorChartOperator α δ γ (ε⁻¹ • Ω) b
        (fun η => graphTrialBallSlowSlice (ε⁻¹ • Ω) η fun y => B y + c * f y) h y)) := by
  have hG {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 fun y => B y + c * u y :=
    hB.add (contDiff_const.mul hu)
  have hdiff {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (x : Slow) : DifferentiableAt ℝ u x :=
    hu.differentiable (by norm_num) x
  have hdiff₂ {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (x : Slow) : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have e₁ {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (x : Slow) : fderiv ℝ (fun y => B y + c * u y) x =
      fderiv ℝ B x + c • fderiv ℝ u x := by
    rw [fderiv_fun_add (hdiff hB x) ((hdiff hu x).const_mul c), fderiv_const_mul (hdiff hu x)]
  have e₂ {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (x a a' : Slow) :
      fderiv ℝ (fderiv ℝ fun y => B y + c * u y) x a a' =
        fderiv ℝ (fderiv ℝ B) x a a' + c * fderiv ℝ (fderiv ℝ u) x a a' := by
    have hc : DifferentiableAt ℝ (fun x => c • fderiv ℝ u x) x := (hdiff₂ hu x).const_smul c
    have h₃ : fderiv ℝ (fderiv ℝ fun y => B y + c * u y) x =
        fderiv ℝ (fderiv ℝ B) x + c • fderiv ℝ (fderiv ℝ u) x := by
      rw [show fderiv ℝ (fun y => B y + c * u y) = fun x => fderiv ℝ B x + c • fderiv ℝ u x from
        funext (e₁ hu)]
      exact (fderiv_fun_add (hdiff₂ hB x) hc).trans (congrArg _ (fderiv_fun_const_smul (hdiff₂ hu x) c))
    rw [h₃]
    rfl
  -- the derivatives of the graphs
  have t₁ (a : Slow) : Tendsto (fun k => fderiv ℝ (fun y => B y + c * v k y) y a) atTop
      (𝓝 (fderiv ℝ (fun y => B y + c * f y) y a)) := by
    have h₃ : Tendsto (fun k => fderiv ℝ (v k) y a) atTop (𝓝 (fderiv ℝ f y a)) :=
      ((ContinuousLinearMap.apply ℝ ℝ a).continuous.tendsto _).comp h₁
    have h₄ {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) : fderiv ℝ (fun y => B y + c * u y) y a =
        fderiv ℝ B y a + c * fderiv ℝ u y a := by
      rw [e₁ hu]
      rfl
    simp only [h₄ hf, h₄ (hv _)]
    exact (h₃.const_mul c).const_add _
  have t₂ (a a' : Slow) : Tendsto (fun k => fderiv ℝ (fderiv ℝ fun y => B y + c * v k y) y a a') atTop
      (𝓝 (fderiv ℝ (fderiv ℝ fun y => B y + c * f y) y a a')) := by
    have h₃ : Tendsto (fun k => fderiv ℝ (fderiv ℝ (v k)) y a) atTop (𝓝 (fderiv ℝ (fderiv ℝ f) y a)) :=
      ((ContinuousLinearMap.apply ℝ (Slow →L[ℝ] ℝ) a).continuous.tendsto _).comp h₂
    have h₄ : Tendsto (fun k => fderiv ℝ (fderiv ℝ (v k)) y a a') atTop (𝓝 (fderiv ℝ (fderiv ℝ f) y a a')) :=
      ((ContinuousLinearMap.apply ℝ ℝ a').continuous.tendsto _).comp h₃
    simp only [e₂ hf, e₂ (hv _)]
    exact (h₄.const_mul c).const_add _
  have hP := seedLinearized_tendsto_ballFirst ε c Ω b hB hf hv h₁
  have hH : Tendsto (fun k => seedTrialOpBallSecond ε Ω b (fun y => B y + c * v k y) y) atTop
      (𝓝 (seedTrialOpBallSecond ε Ω b (fun y => B y + c * f y) y)) := by
    have e {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) := acousticInteriorCartesianSecond_seedInputsOrbit b ε Ω
      (hG hu) y
    simp only [seedTrialOpBallSecond, e hf, e (hv _)]
    exact (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (t₂ _ _).add
      ((t₁ _).const_mul _)).prodMk_nhds ((tendsto_pi_nhds.2 fun i => t₂ _ _).prodMk_nhds (t₂ _ _))
  -- the denominators of the limit
  have hcW : Continuous fun p : SeedFirstJet 3 => |seedSpacelike p| := by
    unfold seedSpacelike
    fun_prop
  have hcw : Continuous fun p : SeedFirstJet 3 => |seedSlope p| := by
    unfold seedSlope
    fun_prop
  have lW := ge_of_tendsto' ((hcW.tendsto _).comp hP) hW
  have lw := ge_of_tendsto' ((hcw.tendsto _).comp hP) hw
  have nW : seedSpacelike (seedTrialOpBallFirst ε Ω b (fun y => B y + c * f y) y) ≠ 0 :=
    abs_pos.1 (hd.trans_le lW)
  have nw : seedSlope (seedTrialOpBallFirst ε Ω b (fun y => B y + c * f y) y) ≠ 0 :=
    abs_pos.1 (hd.trans_le lw)
  have key (p : SeedFirstJet 3) (K : SeedHessianJet 3) :=
    seedLinearized_tendsto_variation hP hH nW nw α δ p K
  simp only [seedLinearized_shiftedOperator_eq_sum hα δ γ ε Ω b _ hh, seedLinearizedShift₁,
    seedLinearizedShift₀, seedLinearizedCoeff₂, seedLinearizedCoeff₁]
  exact ((tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => (key _ _).mul_const _).add
    (tendsto_finsetSum _ fun k _ => ((key _ _).sub (((key _ _).add (key _ _)).const_mul γ)).mul_const _)).add
      ((((key _ _).const_mul _).sub ((key _ _).const_mul _)).mul_const _)

end NLW
