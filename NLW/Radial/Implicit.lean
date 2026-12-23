module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # A smooth implicit branch with identity derivative at the origin -/

public section

open Filter Function Metric
open scoped ContDiff Topology

namespace NLW

private theorem mem_ball_prod_zero_iff {E : Type*} [NormedAddCommGroup E]
    {x r : ℝ} {y c : E} :
    (x, y) ∈ ball ((0 : ℝ), c) r ↔ |x| < r ∧ ‖y - c‖ < r := by
  rw [Metric.mem_ball, Prod.dist_eq]
  change max (dist x (0 : ℝ)) (dist y c) < r ↔ _
  rw [Real.dist_eq, sub_zero, dist_eq_norm, max_lt_iff]

/-- If the parameter-zero equation is exactly translation by a fixed vector,
there is a smooth local branch through that vector, unique among nearby zeros. -/
theorem exists_smooth_implicit_of_identity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ × E → E}
    (hF : ContDiff ℝ ∞ F) (c : E) (h0 : ∀ y : E, F (0, y) = y - c) :
    ∃ u : ℝ → E, u 0 = c ∧ (∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ u x) ∧
      ∃ ε > 0, ∀ x : ℝ, |x| < ε →
        F (x, u x) = 0 ∧ ∀ y : E, ‖y - c‖ < ε → F (x, y) = 0 → u x = y := by
  have hbase : F (0, c) = 0 := (h0 c).trans (sub_self c)
  let i := ContinuousLinearMap.inr ℝ ℝ E
  have hD : fderiv ℝ F ((0 : ℝ), c) ∘L i = ContinuousLinearMap.id ℝ E := by
    have hcomp : HasFDerivAt (fun y : E ↦ F (0, y)) (fderiv ℝ F (0, c) ∘L i) c :=
      ((hF.differentiable (by simp) (0, c)).hasFDerivAt.comp c i.hasFDerivAt)
    rw [funext h0] at hcomp
    exact hcomp.fderiv.symm.trans (hasFDerivAt_sub_const (𝕜 := ℝ) c).fderiv
  have hinv : (fderiv ℝ F ((0 : ℝ), c) ∘L i).IsInvertible := by
    rw [hD]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have horder : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hAt : ContDiffAt ℝ ∞ F ((0 : ℝ), c) := hF.contDiffAt
  let u := hAt.implicitFunction horder hinv
  have hu0 : u 0 = c := hAt.implicitFunction_apply_self horder hinv
  have hucont : ContinuousAt u 0 := (hAt.contDiffAt_implicitFunction horder hinv).continuousAt
  have hroot : ∀ᶠ x in 𝓝 (0 : ℝ), F (x, u x) = 0 :=
    (hAt.eventually_apply_implicitFunction horder hinv).mono fun _ hx ↦ hx.trans hbase
  have huniq : ∀ᶠ z in 𝓝 ((0 : ℝ), c), F z = 0 ↔ u z.1 = z.2 :=
    (hAt.eventually_apply_eq_iff_implicitFunction horder hinv).mono fun _ hz ↦
      hbase ▸ hz
  obtain ⟨ε₁, hε₁, hrootBall⟩ := Metric.mem_nhds_iff.mp hroot
  obtain ⟨ε₂, hε₂, huniqBall⟩ := Metric.mem_nhds_iff.mp huniq
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hlocal (x : ℝ) (hx : |x| < ε) :
      F (x, u x) = 0 ∧ ∀ y : E, ‖y - c‖ < ε → F (x, y) = 0 → u x = y := by
    refine ⟨hrootBall ?_, ?_⟩
    · simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx.trans_le (min_le_left ε₁ ε₂)
    · intro y hy hf
      have hxy : (x, y) ∈ ball ((0 : ℝ), c) ε₂ := by
        exact mem_ball_prod_zero_iff.mpr
          ⟨hx.trans_le (min_le_right ε₁ ε₂), hy.trans_le (min_le_right ε₁ ε₂)⟩
      exact (huniqBall hxy).mp hf
  have hpair : Tendsto (fun x : ℝ ↦ (x, u x)) (𝓝 0) (𝓝 ((0 : ℝ), c)) := by
    rw [← hu0]
    exact (continuous_id.continuousAt.prodMk hucont).tendsto
  have hpartial : Continuous (fun z : ℝ × E ↦ fderiv ℝ F z ∘L i) :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip i).continuous.comp
      (hF.continuous_fderiv horder)
  have hclose : ∀ᶠ x in 𝓝 (0 : ℝ), (x, u x) ∈ ball ((0 : ℝ), c) ε :=
    hpair.eventually (ball_mem_nhds _ hε)
  have hinvertible : ∀ᶠ x in 𝓝 (0 : ℝ), (fderiv ℝ F (x, u x) ∘L i).IsInvertible :=
    (hpartial.continuousAt.tendsto.comp hpair).eventually hinv.eventually_nhds
  refine ⟨u, hu0, ?_, ε, hε, hlocal⟩
  filter_upwards [hclose, hinvertible] with x hx hxi
  have hxsmall : |x| < ε := (mem_ball_prod_zero_iff.mp hx).1
  have hxAt : ContDiffAt ℝ ∞ F (x, u x) := hF.contDiffAt
  let v := hxAt.implicitFunction horder hxi
  have hvx : v x = u x := hxAt.implicitFunction_apply_self horder hxi
  have hv : ContDiffAt ℝ ∞ v x := hxAt.contDiffAt_implicitFunction horder hxi
  have hvroot : ∀ᶠ y in 𝓝 x, F (y, v y) = 0 :=
    (hxAt.eventually_apply_implicitFunction horder hxi).mono fun _ hy ↦ hy.trans (hlocal x hxsmall).1
  have hvpair : Tendsto (fun y : ℝ ↦ (y, v y)) (𝓝 x) (𝓝 (x, u x)) := by
    rw [← hvx]
    exact (continuous_id.continuousAt.prodMk hv.continuousAt).tendsto
  have hvclose : ∀ᶠ y in 𝓝 x, (y, v y) ∈ ball ((0 : ℝ), c) ε :=
    hvpair.eventually (isOpen_ball.mem_nhds hx)
  apply hv.congr_of_eventuallyEq
  filter_upwards [hvclose, hvroot] with y hy hyroot
  obtain ⟨hy₁, hy₂⟩ := mem_ball_prod_zero_iff.mp hy
  exact (hlocal y hy₁).2 (v y) hy₂ hyroot

end NLW
