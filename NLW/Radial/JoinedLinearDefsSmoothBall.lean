module

public import NLW.Radial.JoinedLinearDefsSmoothOuter
import all NLW.Radial.JoinedHighOrderActualAverage
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedRegularizationCompact
import NLW.Radial.HyperbolicWeightedRegularization
import NLW.Radial.JoinedLinearDefsBallField
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The average on the ball is smoothing

Lemma B.1(iv) (the average on hyperbolic space). For `τ ≠ 0` the average on the ball is an operator
with smooth kernel along the family `(Θ + τ p₁, B(τ p₂, -Y))`, where `B(·, -Y)` is the boost which
takes the origin to `Y`. The torus derivatives and the frame lift to the parameters. Hence all
derivatives of the average of `f` are bounded by the supremum of `f` at the points of the family.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Family

/-- The family `(Θ + τ p₁, B(τ p₂, -Y))` of points in the average on the ball. -/
@[expose] noncomputable def joinedLinearBallFamily (τ : ℝ) (q : Cell × Cell) : Cell :=
  (q.2.1 + τ • q.1.1, joinedHyperboloidBoost (τ • q.1.2) (-q.2.2))

/-- The parameters of the average on the ball: `|p₁| ≤ 1` and `|p₂| ≤ 1`. -/
@[expose] noncomputable def joinedLinearBallParameters : Set Cell :=
  (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Metric.closedBall (0 : Space) 1

theorem isCompact_joinedLinearBallParameters : IsCompact joinedLinearBallParameters :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)

theorem contDiff_joinedLinearBallFamily (τ : ℝ) : ContDiff ℝ ∞ (joinedLinearBallFamily τ) := by
  have h₁ : ContDiff ℝ ∞ fun q : Cell × Cell => q.1 := contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun q : Cell × Cell => q.2 := contDiff_snd
  exact (h₂.fst.add (h₁.fst.const_smul τ)).prodMk (contDiff_joinedHyperboloidBoost.comp
    ((h₁.snd.const_smul τ).prodMk h₂.snd.neg))

variable {τ : ℝ}

/-- The boosts at `Y` and `-Y` are inverse to each other. -/
private theorem boost_boost (x Y : Space) :
    joinedHyperboloidBoost (joinedHyperboloidBoost x (-Y)) Y = x := by
  simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse x (-Y)

/-- The vector field on the parameters which lifts a direction `x` at the point `Y`. -/
private noncomputable def boostLift (τ : ℝ) (q Y x : Space) : Space :=
  -(τ⁻¹ • fderiv ℝ (fun z : Space × Space => joinedHyperboloidBoost z.1 z.2)
    (joinedHyperboloidBoost (τ • q) (-Y), Y) (0, x))

private theorem fderiv_boost_lift (hτ : τ ≠ 0) (q Y x : Space) :
    fderiv ℝ (fun z : Space × Space => joinedHyperboloidBoost (τ • z.1) (-z.2)) (q, Y) (0, x) =
      fderiv ℝ (fun z : Space × Space => joinedHyperboloidBoost (τ • z.1) (-z.2)) (q, Y)
        (boostLift τ q Y x, 0) := by
  set φ : Space × Space → Space := fun z => joinedHyperboloidBoost (τ • z.1) (-z.2) with hφ
  have hφc : ContDiff ℝ ∞ φ := contDiff_joinedHyperboloidBoost.comp
    ((contDiff_fst.const_smul τ).prodMk contDiff_snd.neg)
  set Z := joinedHyperboloidBoost (τ • q) (-Y) with hZ
  -- the parameter of the fixed point `Z` along the curve `Y + t x`
  let γ : ℝ → Space := fun t => τ⁻¹ • joinedHyperboloidBoost Z (Y + t • x)
  have h₀ : γ 0 = q := by
    change τ⁻¹ • joinedHyperboloidBoost Z (Y + (0 : ℝ) • x) = q
    rw [zero_smul, add_zero, hZ, boost_boost, inv_smul_smul₀ hτ]
  have hline : HasDerivAt (fun t : ℝ => Y + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add Y
  have hγ : HasDerivAt γ (-boostLift τ q Y x) 0 := by
    have h₁ := (contDiff_joinedHyperboloidBoost.differentiable (by simp) (Z, Y)).hasFDerivAt
    have h₂ : HasDerivAt (fun t : ℝ => ((Z, Y + t • x) : Space × Space)) (0, x) 0 :=
      (hasDerivAt_const _ _).prodMk hline
    have h₃ := (h₁.comp_hasDerivAt_of_eq (0 : ℝ) h₂ (by simp)).const_smul τ⁻¹
    exact h₃.congr_deriv (neg_neg _).symm
  have hconst (t : ℝ) : φ (γ t, Y + t • x) = Z := by
    change joinedHyperboloidBoost (τ • τ⁻¹ • joinedHyperboloidBoost Z (Y + t • x)) (-(Y + t • x)) = Z
    rw [smul_inv_smul₀ hτ]
    exact joinedHyperboloidBoost_neg_inverse Z (Y + t • x)
  have hd := (hφc.differentiable (by simp) (q, Y)).hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) (hγ.prodMk hline)
    (Prod.ext h₀.symm (by simp))
  have hz := h.unique ((hasDerivAt_const (0 : ℝ) Z).congr_of_eventuallyEq
    (Eventually.of_forall hconst))
  have hsplit : ((-boostLift τ q Y x, x) : Space × Space) = (0, x) - (boostLift τ q Y x, 0) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [hsplit, map_sub] at hz
  exact sub_eq_zero.1 hz

private theorem fderiv_family (p r : Cell × Cell) :
    fderiv ℝ (joinedLinearBallFamily τ) p r = (r.2.1 + τ • r.1.1,
      fderiv ℝ (fun z : Space × Space => joinedHyperboloidBoost (τ • z.1) (-z.2)) (p.1.2, p.2.2)
        (r.1.2, r.2.2)) := by
  have hφc : ContDiff ℝ ∞ fun z : Space × Space => joinedHyperboloidBoost (τ • z.1) (-z.2) :=
    contDiff_joinedHyperboloidBoost.comp ((contDiff_fst.const_smul τ).prodMk contDiff_snd.neg)
  have hd := (hφc.differentiable (by simp) (p.1.2, p.2.2)).hasFDerivAt
  have hf := ((contDiff_joinedLinearBallFamily τ).differentiable (by simp) p).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => p + t • r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add p
  have h₁ := hf.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h₂ : HasDerivAt (fun t : ℝ => (p + t • r).2.1 + τ • (p + t • r).1.1) (r.2.1 + τ • r.1.1) 0 :=
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.snd ℝ Cell Cell +
      τ • (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.fst ℝ Cell
        Cell)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline)
  have h₃ : HasDerivAt (fun t : ℝ => (((p + t • r).1.2, (p + t • r).2.2) : Space × Space))
      (r.1.2, r.2.2) 0 :=
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.fst ℝ Cell Cell).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.snd ℝ Cell
        Cell)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have h₄ := h₂.prodMk (hd.comp_hasDerivAt_of_eq (0 : ℝ) h₃ (by simp))
  exact h₁.unique h₄

/-- The torus derivatives and the frame of the ball lift to the parameters of the average. -/
theorem joinedLinearLift_ballLetter (hτ : τ ≠ 0) (j : Letters) :
    JoinedLinearLift (joinedLinearBallFamily τ) (joinedLinearBallLetter j) := by
  cases j with
  | inl i =>
    refine ⟨fun _ => joinedLinearTorusUnit i, fun _ => (τ⁻¹ • (joinedLinearTorusUnit i).1, 0),
      contDiff_const, contDiff_const, fun u w => ?_, fun p w => ?_⟩
    · change fderiv ℝ (u : Cell → ℝ) w (joinedLinearTorusUnit i + 0) = _
      rw [add_zero]
    · rw [fderiv_family, fderiv_family]
      refine Prod.ext ?_ rfl
      change (joinedLinearTorusUnit i).1 + τ • (0 : ℝ × ℝ) = 0 + τ • τ⁻¹ • (joinedLinearTorusUnit i).1
      rw [smul_zero, add_zero, zero_add, smul_inv_smul₀ hτ]
  | inr i =>
    let X : Cell → Space := fun w => ballFrame i +
      (joinedLinearFrameCoefficient i : Cell → ℝ) w • w.2
    have hX : ContDiff ℝ ∞ X := contDiff_const.add
      ((joinedSmoothAlgebra_contDiff (joinedLinearFrameCoefficient i)).smul contDiff_snd)
    have hL : ContDiff ℝ ∞ fun q : Cell × Cell => boostLift τ q.1.2 q.2.2 (X q.2) := by
      unfold boostLift
      have hd : ContDiff ℝ ∞ (fderiv ℝ fun z : Space × Space => joinedHyperboloidBoost z.1 z.2) :=
        contDiff_joinedHyperboloidBoost.fderiv_right (m := ∞) (by simp)
      have hb : ContDiff ℝ ∞ fun q : Cell × Cell => (joinedHyperboloidBoost (τ • q.1.2) (-q.2.2), q.2.2) :=
        (contDiff_joinedLinearBallFamily τ).snd.prodMk contDiff_snd.snd
      exact (((hd.comp hb).clm_apply (contDiff_const.prodMk (hX.comp contDiff_snd))).const_smul
        τ⁻¹).neg
    refine ⟨fun w => (0, X w), fun q => (0, boostLift τ q.1.2 q.2.2 (X q.2)),
      contDiff_const.prodMk hX, contDiff_const.prodMk hL, fun u w => ?_, fun p w => ?_⟩
    · change fderiv ℝ (u : Cell → ℝ) w ((0, ballFrame i) + 0) +
        (joinedLinearFrameCoefficient i : Cell → ℝ) w * fderiv ℝ (u : Cell → ℝ) w (0 + (0, w.2)) = _
      rw [add_zero, zero_add, ← smul_eq_mul, ← map_smul, ← map_add]
      refine congrArg _ (Prod.ext ?_ rfl)
      change (0 : ℝ × ℝ) + _ • (0 : ℝ × ℝ) = 0
      rw [smul_zero, add_zero]
    · rw [fderiv_family, fderiv_family]
      exact Prod.ext rfl (fderiv_boost_lift hτ p.2 w.2 (X w))

end Family

section Kernel

/-- The kernel of the average on the ball. -/
private noncomputable def ballKernel (p : Cell) : ℝ :=
  joinedShellKernel p.1.1 * (joinedShellKernel p.1.2 * joinedLinearDensity p.2)

private theorem contDiff_ballKernel : ContDiff ℝ ∞ ballKernel :=
  (contDiff_joinedShellKernel'.comp contDiff_fst.fst).mul
    ((contDiff_joinedShellKernel'.comp contDiff_fst.snd).mul
      (contDiff_joinedLinearDensity.comp contDiff_snd))

private theorem ballKernel_eq_zero {p : Cell} (hp : p ∉ joinedLinearBallParameters) :
    ballKernel p = 0 := by
  by_cases h₂ : p.1.1 ∈ Set.Icc (-1 : ℝ) 1
  · by_cases h₃ : p.1.2 ∈ Set.Icc (-1 : ℝ) 1
    · have h₄ : p.2 ∉ Metric.closedBall (0 : Space) 1 := fun h₄ => hp ⟨⟨h₂, h₃⟩, h₄⟩
      rw [ballKernel, joinedLinearDensity_eq_zero h₄, mul_zero, mul_zero]
    · rw [ballKernel, kernel_eq_zero h₃, zero_mul, mul_zero]
  · rw [ballKernel, kernel_eq_zero h₂, zero_mul]

private theorem ballAverage_iterated (τ : ℝ) (f : Ball) (w : Cell) :
    (joinedLinearBallAverage τ f : Cell → ℝ) w = ∫ v₂ : ℝ, joinedShellKernel v₂ *
      ∫ v₃ : ℝ, joinedShellKernel v₃ * ∫ q : Space, joinedLinearDensity q *
        (f : Cell → ℝ) (joinedLinearBallFamily τ (((v₂, v₃), q), w)) := by
  change (joinedSmoothAverage (joinedLinearTorusUnit 0) τ (joinedSmoothAverage
    (joinedLinearTorusUnit 1) τ (joinedLinearBoostAverage τ f)) : Cell → ℝ) w = _
  rw [joinedSmoothAverage_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v₂ => congrArg (joinedShellKernel v₂ * ·) ?_)
  rw [joinedSmoothAverage_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v₃ => congrArg (joinedShellKernel v₃ * ·) ?_)
  rw [joinedLinearBoostAverage_apply]
  refine (integral_joinedLinearKernel fun q => (f : Cell → ℝ) (_, joinedHyperboloidBoost (τ • q)
    (-(w + (τ * v₂) • joinedLinearTorusUnit 0 + (τ * v₃) • joinedLinearTorusUnit 1).2))).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun q => congrArg (fun z =>
    joinedLinearDensity q * (f : Cell → ℝ) z) ?_)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change w.1.1 + τ * v₂ * 1 + τ * v₃ * 0 = w.1.1 + τ * v₂
    ring
  · change w.1.2 + τ * v₂ * 0 + τ * v₃ * 1 = w.1.2 + τ * v₃
    ring
  · change joinedHyperboloidBoost (τ • q) (-(w.2 + (τ * v₂) • (0 : Space) + (τ * v₃) • (0 : Space))) =
      joinedHyperboloidBoost (τ • q) (-w.2)
    rw [smul_zero, smul_zero, add_zero, add_zero]

/-- The average on the ball as an integral over the parameters. The kernel does not depend on `τ`. -/
theorem exists_joinedLinearBallAverage_eq_integral : ∃ m : Cell → ℝ, ContDiff ℝ ∞ m ∧
    (∀ p ∉ joinedLinearBallParameters, m p = 0) ∧ ∀ (τ : ℝ) (f : Ball) (w : Cell),
      (joinedLinearBallAverage τ f : Cell → ℝ) w = ∫ p in joinedLinearBallParameters,
        m p * (f : Cell → ℝ) (joinedLinearBallFamily τ (p, w)) := by
  refine ⟨ballKernel, contDiff_ballKernel, fun p hp => ballKernel_eq_zero hp, fun τ f w => ?_⟩
  let g : Cell → ℝ := fun p => ballKernel p * (f : Cell → ℝ) (joinedLinearBallFamily τ (p, w))
  have hg : Continuous g := contDiff_ballKernel.continuous.mul
    ((joinedSmoothAlgebra_contDiff f).continuous.comp ((contDiff_joinedLinearBallFamily
      τ).continuous.comp (continuous_id.prodMk continuous_const)))
  have hg₀ (p) (hp : p ∉ joinedLinearBallParameters) : g p = 0 := by
    change ballKernel p * _ = 0
    rw [ballKernel_eq_zero hp, zero_mul]
  have hi : Integrable g (volume : Measure Cell) := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_joinedLinearBallParameters hg₀)
  rw [ballAverage_iterated, setIntegral_eq_integral_of_forall_compl_eq_zero hg₀]
  refine Eq.trans ?_ (integral_prod g hi).symm
  refine Eq.trans ?_ (integral_prod (fun θ : ℝ × ℝ => ∫ q : Space, g (θ, q))
    hi.integral_prod_left).symm
  refine integral_congr_ae (Eventually.of_forall fun v₂ => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v₃ => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change joinedShellKernel v₂ * (joinedShellKernel v₃ * (joinedLinearDensity q * _)) =
    joinedShellKernel v₂ * (joinedShellKernel v₃ * joinedLinearDensity q) * _
  ring

/-- The average on the ball is an operator with smooth kernel. -/
theorem joinedLinearBallAverage_eq_kernelOp (τ : ℝ) :
    ∃ (m : Cell × Cell → ℝ) (hm : ContDiff ℝ ∞ m),
      (∀ p ∉ joinedLinearBallParameters, ∀ w, m (p, w) = 0) ∧ joinedLinearBallAverage τ =
        joinedLinearKernelOp volume (contDiff_joinedLinearBallFamily τ)
          isCompact_joinedLinearBallParameters hm := by
  obtain ⟨m, hm, hm₀, h⟩ := exists_joinedLinearBallAverage_eq_integral
  exact ⟨fun q => m q.1, hm.comp contDiff_fst, fun p hp _ => hm₀ p hp,
    LinearMap.ext fun f => Subtype.ext <| funext fun w => h τ f w⟩

/-- Lemma B.1(iv): for `τ ≠ 0` all derivatives of the average on the ball along the letters are
bounded by the supremum of the function on the points of the family. -/
theorem exists_joinedLinearBallAverage_jet_le {τ : ℝ} (hτ : τ ≠ 0) {Q : Set Cell} (hQ : IsCompact Q)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Ball), ∀ w ∈ Q, ∀ B : ℝ, 0 ≤ B →
      (∀ p ∈ joinedLinearBallParameters,
        |(f : Cell → ℝ) (joinedLinearBallFamily τ (p, w))| ≤ B) →
      smallJet (joinedLinearPoint w) joinedLinearBallLetter k (joinedLinearBallAverage τ f) ≤
        C * B := by
  obtain ⟨m, hm, hmK, h⟩ := joinedLinearBallAverage_eq_kernelOp τ
  have h₂ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h₃ : (volume : Measure Cell).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [h]
  exact exists_joinedLinearKernelOp_jet_le _ _ hm (fun j => joinedLinearLift_ballLetter hτ j) hQ k hmK

end Kernel

end NLW
