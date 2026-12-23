module

public import NLW.Radial.JoinedHighOrderActualMeasure
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joined fields: the change of representation and integration from `x_-`

Section 5.1 and Section 5.2, (5.28). A field in the ball is a smooth function of the torus variables
and of the spatial variable. Its outer representation is `d(x) f(Θ + s(x) Ω, r(x) y)`. The two
tangential families correspond exactly under this change. A joined field is a pair of
representations which agree on the overlap, with zero values at `x_-`. For a weight independent of
`x`, integration from `x_-` bounds the field by its radial derivative.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Letters

/-- The rotation field on the spatial variable in the ball, divided by `S`. -/
noncomputable def joinedBallRotation (S : ℝ) (i : Fin 3) : Cell →L[ℝ] Cell :=
  S⁻¹ • (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space₃ ∘L joinedRotation i ∘L
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space₃)

theorem joinedBallRotation_apply (S : ℝ) (i : Fin 3) (y : Cell) :
    joinedBallRotation S i y = (0, S⁻¹ • joinedRotation i y.2) := by
  simp [joinedBallRotation]

/-- The tangential letters in the ball: the torus derivatives and the
rotations about the origin divided by the radius `S`. -/
@[expose] noncomputable def joinedBallLetter (S : ℝ) : Fin 2 ⊕ Fin 3 → Derivation ℝ Ball Ball
  | Sum.inl i => joinedAffineDerivation ((if i = 0 then (1, 0) else (0, 1)), 0) 0
  | Sum.inr i => joinedAffineDerivation 0 (joinedBallRotation S i)

/-- The direction of a letter in the ball. -/
private noncomputable def ballDir (S : ℝ) (j : Fin 2 ⊕ Fin 3) (y : Cell) : Cell :=
  Sum.elim (fun i => ((if i = 0 then (1, 0) else (0, 1)), 0))
    (fun i => (0, S⁻¹ • joinedRotation i y.2)) j

private theorem lineDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : joinedSmoothAlgebra E) (z v : E) :
    fderiv ℝ (f : E → ℝ) z v = deriv (fun t : ℝ => (f : E → ℝ) (z + t • v)) 0 :=
  (((joinedSmoothAlgebra_contDiff f).differentiable (by simp)) z).lineDeriv_eq_fderiv.symm

private theorem ballLetter_apply (S : ℝ) (j : Fin 2 ⊕ Fin 3) (f : Ball) (y : Cell) :
    (joinedBallLetter S j f : Cell → ℝ) y =
      deriv (fun t : ℝ => (f : Cell → ℝ) (y + t • ballDir S j y)) 0 := by
  rw [← lineDeriv_eq]
  cases j with
  | inl i =>
    change fderiv ℝ (f : Cell → ℝ) y (_ + 0) = _
    rw [add_zero]
    rfl
  | inr i =>
    change fderiv ℝ (f : Cell → ℝ) y (0 + joinedBallRotation S i y) = _
    rw [zero_add, joinedBallRotation_apply]
    rfl

private theorem smoothLetter_apply (S : ℝ) (j : Fin 2 ⊕ Fin 3) (f : Smooth) (z : Outer) :
    (joinedSmoothLetter S j f : Outer → ℝ) z =
      deriv (fun t : ℝ => (f : Outer → ℝ) (z + t • ((0 : ℝ), ballDir S j z.2))) 0 := by
  rw [← lineDeriv_eq]
  cases j with
  | inl i =>
    change fderiv ℝ (f : Outer → ℝ) z (_ + 0) = _
    rw [add_zero]
    rfl
  | inr i =>
    change fderiv ℝ (f : Outer → ℝ) z (0 + joinedOuterRotation S i z) = _
    rw [zero_add, joinedOuterRotation_apply]
    rfl

/-- The outer representation `d(x) f(Θ + s(x) Ω, r(x) y)` of a field in the
ball. -/
@[expose] noncomputable def joinedTransition {d s r : ℝ → ℝ} (hd : ContDiff ℝ ∞ d)
    (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r) (Ω : ℝ × ℝ) : Ball →ₗ[ℝ] Smooth where
  toFun f := ⟨fun z => d z.1 * (f : Cell → ℝ) (z.2.1 + s z.1 • Ω, r z.1 • z.2.2),
    mem_joinedSmoothAlgebra ((hd.comp contDiff_fst).mul ((joinedSmoothAlgebra_contDiff f).comp
      (((contDiff_fst.comp contDiff_snd).add ((hs.comp contDiff_fst).smul contDiff_const)).prodMk
        ((hr.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd)))))⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => mul_add _ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => mul_left_comm _ _ _

variable {d s r : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r)
  (Ω : ℝ × ℝ)

theorem joinedTransition_apply (f : Ball) (z : Outer) :
    (joinedTransition hd hs hr Ω f : Outer → ℝ) z =
      d z.1 * (f : Cell → ℝ) (z.2.1 + s z.1 • Ω, r z.1 • z.2.2) := rfl

/-- Section 5.1: the tangential fields correspond under the change of representation.
-/
theorem joinedSmoothLetter_transition (S : ℝ) (j : Fin 2 ⊕ Fin 3) (f : Ball) :
    joinedSmoothLetter S j (joinedTransition hd hs hr Ω f) =
      joinedTransition hd hs hr Ω (joinedBallLetter S j f) := by
  refine Subtype.ext <| funext fun z => ?_
  rw [smoothLetter_apply, joinedTransition_apply, ballLetter_apply]
  have h (t : ℝ) : (joinedTransition hd hs hr Ω f : Outer → ℝ)
      (z + t • ((0 : ℝ), ballDir S j z.2)) = d z.1 * (f : Cell → ℝ)
        ((z.2.1 + s z.1 • Ω, r z.1 • z.2.2) +
          t • ballDir S j (z.2.1 + s z.1 • Ω, r z.1 • z.2.2)) := by
    rw [joinedTransition_apply]
    have h₁ : (z + t • ((0 : ℝ), ballDir S j z.2)).1 = z.1 := by simp
    rw [h₁]
    refine congrArg (fun q : Cell => d z.1 * (f : Cell → ℝ) q) ?_
    cases j with
    | inl i =>
      refine Prod.ext ?_ ?_
      · change z.2.1 + t • _ + s z.1 • Ω = z.2.1 + s z.1 • Ω + t • _
        exact add_right_comm _ _ _
      · change r z.1 • (z.2.2 + t • (0 : Space₃)) = r z.1 • z.2.2 + t • (0 : Space₃)
        rw [smul_zero, add_zero, add_zero]
    | inr i =>
      refine Prod.ext ?_ ?_
      · change z.2.1 + t • (0 : ℝ × ℝ) + s z.1 • Ω = z.2.1 + s z.1 • Ω + t • (0 : ℝ × ℝ)
        exact add_right_comm _ _ _
      · change r z.1 • (z.2.2 + t • S⁻¹ • joinedRotation i z.2.2) =
          r z.1 • z.2.2 + t • S⁻¹ • joinedRotation i (r z.1 • z.2.2)
        rw [map_smul]
        module
  simp only [h]
  have hg : DifferentiableAt ℝ (fun t : ℝ => (f : Cell → ℝ)
      ((z.2.1 + s z.1 • Ω, r z.1 • z.2.2) +
        t • ballDir S j (z.2.1 + s z.1 • Ω, r z.1 • z.2.2))) 0 :=
    (((joinedSmoothAlgebra_contDiff f).differentiable (by simp)).comp
      ((differentiable_const _).add (differentiable_id.smul_const _))) 0
  exact deriv_const_mul _ hg

/-- A tangential field preserves zero values on a sphere `x = x₀`. -/
theorem joinedSmoothLetter_eq_zero_at {x₀ : ℝ} {f : Smooth}
    (hf : ∀ y : Cell, (f : Outer → ℝ) (x₀, y) = 0) (S : ℝ) (j : Fin 2 ⊕ Fin 3) (y : Cell) :
    (joinedSmoothLetter S j f : Outer → ℝ) (x₀, y) = 0 := by
  rw [smoothLetter_apply]
  have h (t : ℝ) : (f : Outer → ℝ) ((x₀, y) + t • ((0 : ℝ), ballDir S j y)) = 0 := by
    have h₁ : ((x₀, y) + t • ((0 : ℝ), ballDir S j y) : Outer) =
        (x₀, y + t • ballDir S j y) := by
      refine Prod.ext ?_ rfl
      change x₀ + t • (0 : ℝ) = x₀
      rw [smul_zero, add_zero]
    rw [h₁, hf]
  simp only [h, deriv_const]

/-- Section 5.1: the joined fields. The two representations agree on the radial set `I`, which is a
neighborhood of the interface, and the outer one has zero values at `x₀ = x_-`. -/
@[expose] def joinedAdmissible (x₀ : ℝ) (I : Set ℝ) (J : Ball →ₗ[ℝ] Smooth) : Set (Ball × Smooth) :=
  {z | (∀ y : Cell, (z.2 : Outer → ℝ) (x₀, y) = 0) ∧ JoinedRadialSupport Iᶜ (z.2 - J z.1)}

end Letters

section Value

private theorem eLpNorm_two_rpow {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using h

/-- Section 5.2, (5.28): integration from the left endpoint and the Cauchy--Schwarz inequality. -/
theorem enorm_sq_le_of_eq_zero {a b : ℝ} {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (ha : g a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (b - a) * ∫⁻ t in Icc a b, ‖g' t‖ₑ ^ (2 : ℝ) := by
  have hm : AEStronglyMeasurable g' (volume.restrict (Icc a b)) := hg'.aestronglyMeasurable
  have h₁ : ‖g x‖ₑ ≤ ∫⁻ t in Icc a b, ‖g' t‖ₑ := by
    have h₂ : ∫ t in a..x, g' t = g x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
        (hg'.intervalIntegrable _ _), ha, sub_zero]
    rw [← h₂, intervalIntegral.integral_of_le hx.1]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)))
  have h₃ : ∫⁻ t in Icc a b, ‖g' t‖ₑ ≤ eLpNorm g' 2 (volume.restrict (Icc a b)) *
      ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hm]
    have h₄ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hm
    rw [Measure.restrict_apply_univ, Real.volume_Icc] at h₄
    convert h₄ using 3
    norm_num
  refine (ENNReal.rpow_le_rpow (h₁.trans h₃) (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), eLpNorm_two_rpow hm,
    ← ENNReal.rpow_mul, mul_comm]
  norm_num

variable {a b : ℝ} {ν : Measure Cell} {w : Cell → ℝ}

private theorem lintegral_outerMeasure [IsFiniteMeasure ν] (hw : Continuous w) {φ : Outer → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂joinedOuterMeasure a b ν (fun z => w z.2) =
      ∫⁻ y, ENNReal.ofReal (w y) * (∫⁻ x in Icc a b, φ (x, y)) ∂ν := by
  have hwm : Measurable fun z : Outer => ENNReal.ofReal (w z.2) :=
    (hw.comp continuous_snd).measurable.ennreal_ofReal
  rw [joinedOuterMeasure, lintegral_withDensity_eq_lintegral_mul _ hwm hφ, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod_symm _ (hwm.mul hφ).aemeasurable]
  refine lintegral_congr fun y => ?_
  have hm : Measurable fun x : ℝ => φ (x, y) := hφ.comp measurable_prodMk_right
  exact lintegral_const_mul (μ := volume.restrict (Icc a b)) (ENNReal.ofReal (w y)) hm

/-- Section 5.2, (5.28): for a weight independent of `x`, a field with zero values at `x_-` is
bounded by the length of the interval times its radial derivative. -/
theorem joinedWeightedSeminorm_le_radial [IsFiniteMeasure ν] (hab : a ≤ b) (hw : Continuous w)
    (hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 (joinedOuterMeasure a b ν fun z => w z.2))
    {f : Smooth} (hf : ∀ y : Cell, (f : Outer → ℝ) (a, y) = 0) :
    joinedWeightedSeminorm hμ f ≤ (b - a) * joinedWeightedSeminorm hμ (joinedSmoothRadial f) := by
  have hm (g : Smooth) : Measurable fun z => ‖(g : Outer → ℝ) z‖ₑ ^ (2 : ℝ) :=
    (joinedSmoothAlgebra_contDiff g).continuous.measurable.eNorm.pow_const _
  refine joinedWeightedSeminorm_le_of_lintegral hμ (sub_nonneg.2 hab) ?_
  rw [lintegral_outerMeasure hw (hm f), lintegral_outerMeasure hw (hm (joinedSmoothRadial f)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun y => ?_
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => (f : Outer → ℝ) (t, y))
      ((joinedSmoothRadial f : Outer → ℝ) (x, y)) x := by
    have h₁ := (((joinedSmoothAlgebra_contDiff f).differentiable (by simp)) (x, y)).hasFDerivAt
    have h₂ : HasDerivAt (fun t : ℝ => ((t, y) : Outer)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have h₃ := h₁.comp_hasDerivAt x h₂
    change HasDerivAt _ (fderiv ℝ (f : Outer → ℝ) (x, y) ((1, 0, 0) + 0)) x
    rw [add_zero]
    exact h₃
  have hc : Continuous fun x : ℝ => (joinedSmoothRadial f : Outer → ℝ) (x, y) :=
    (joinedSmoothAlgebra_contDiff _).continuous.comp (continuous_id.prodMk continuous_const)
  set A := ∫⁻ x in Icc a b, ‖(joinedSmoothRadial f : Outer → ℝ) (x, y)‖ₑ ^ (2 : ℝ) with hA
  have h₁ : ∫⁻ x in Icc a b, ‖(f : Outer → ℝ) (x, y)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (b - a) ^ (2 : ℝ) * A := by
    calc
      _ ≤ ∫⁻ _x in Icc a b, ENNReal.ofReal (b - a) * A :=
        setLIntegral_mono' measurableSet_Icc fun x hx => enorm_sq_le_of_eq_zero hder hc (hf y) hx
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.rpow_two]
        ring
  calc
    _ ≤ ENNReal.ofReal (w y) * (ENNReal.ofReal (b - a) ^ (2 : ℝ) * A) := mul_le_mul_right h₁ _
    _ = _ := mul_left_comm _ _ _

end Value

end NLW
