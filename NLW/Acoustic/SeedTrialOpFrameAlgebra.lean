module

public import NLW.Acoustic.SeedTrialOpBallSmooth
import NLW.Acoustic.SeedTrialOpChart
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Traces and iterated gradients in the frame of the ball

Sections 5.1 and 6.1. In the coordinates `Y = sinh ξ ω` the trace of the covariant Hessian is `∑
∂_i² + (Y · ∂_Y)² + 2 Y · ∂_Y`. For a function `G` with the frame gradient `P` and Hessian `H`,
where `H P = w P`, the covariant Hessian of `u` applied twice to `P` is `V V u - w V u`, where `V =
∑ P_i E_i`.
-/

public section

open Finset Set
open scoped BigOperators ContDiff RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

private theorem two_le_infty : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := cast_le_infty 2

variable (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space) {u G : Slow → ℝ}

/-- The spatial part of the second jet as a second derivative. -/
theorem seedTrialOpBallSecond_space (hu : ContDiff ℝ 2 u) (z : Slow) (i j : Fin 3) :
    (seedTrialOpBallSecond ε Ω b u z).1 i j =
      fderiv ℝ (fderiv ℝ u) z (0, interiorHyperbolicFrameMap z.2 (b i))
        (0, interiorHyperbolicFrameMap z.2 (b j)) +
          (if i = j then 1 else 0) * fderiv ℝ u z (0, z.2) :=
  congrFun (congrFun (congrArg Prod.fst
    (acousticInteriorCartesianSecond_seedInputsOrbit b ε Ω hu z)) i) j

theorem seedTrialOpBallSecond_symm (hu : ContDiff ℝ 2 u) (z : Slow) (i j : Fin 3) :
    (seedTrialOpBallSecond ε Ω b u z).1 i j = (seedTrialOpBallSecond ε Ω b u z).1 j i := by
  rw [seedTrialOpBallSecond_space ε Ω b hu, seedTrialOpBallSecond_space ε Ω b hu,
    (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
  simp only [eq_comm]

/-- The trace of the covariant Hessian in the coordinates `Y`. -/
theorem sum_seedTrialOpBallSecond_diag (hu : ContDiff ℝ 2 u) (z : Slow) :
    ∑ i, (seedTrialOpBallSecond ε Ω b u z).1 i i =
      ∑ i, fderiv ℝ (fderiv ℝ u) z (0, b i) (0, b i) +
        fderiv ℝ (fderiv ℝ u) z (0, z.2) (0, z.2) + 3 * fderiv ℝ u z (0, z.2) := by
  set B := fderiv ℝ (fderiv ℝ u) z
  set T := joinedHyperboloidTime z.2
  have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
  have hT₂ : T ^ 2 = 1 + ‖z.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsymm (x y : Slow) : B x y = B y x := (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq x y
  have hE (i : Fin 3) : ((0 : Angles), interiorHyperbolicFrameMap z.2 (b i)) =
      ((0, b i) : Slow) + (⟪b i, z.2⟫ * (1 + T)⁻¹) • ((0, z.2) : Slow) := by
    rw [interiorHyperbolicFrameMap_apply, real_inner_comm]
    exact Prod.ext (by simp) (by simp [div_eq_mul_inv, T, joinedHyperboloidTime])
  have hB (i : Fin 3) : (seedTrialOpBallSecond ε Ω b u z).1 i i = B (0, b i) (0, b i) +
      (2 * (1 + T)⁻¹ * (⟪b i, z.2⟫ * B (0, b i) (0, z.2)) +
        (⟪b i, z.2⟫ ^ 2 * ((1 + T)⁻¹ ^ 2 * B (0, z.2) (0, z.2)))) + fderiv ℝ u z (0, z.2) := by
    rw [seedTrialOpBallSecond_space ε Ω b hu, hE]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ite_true]
    rw [hsymm (0, z.2) (0, b i)]
    ring
  have h₁ : ∑ i, ⟪b i, z.2⟫ * B (0, b i) (0, z.2) = B (0, z.2) (0, z.2) := by
    have h : ((0, z.2) : Slow) = ∑ i, ⟪b i, z.2⟫ • ((0, b i) : Slow) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      simpa [Prod.snd_sum] using (b.sum_repr' z.2).symm
    have h' : B (∑ i, ⟪b i, z.2⟫ • ((0, b i) : Slow)) (0, z.2) =
        ∑ i, ⟪b i, z.2⟫ * B (0, b i) (0, z.2) := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    rw [← h', ← h]
  have h₂ : ∑ i, ⟪b i, z.2⟫ ^ 2 = ‖z.2‖ ^ 2 := b.sum_sq_inner_right z.2
  simp only [hB, sum_add_distrib, ← mul_sum, ← sum_mul, h₁, h₂, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h₃ : ‖z.2‖ ^ 2 = T ^ 2 - 1 := by rw [hT₂]; ring
  rw [h₃]
  push_cast
  field_simp
  ring

section Gradient

/-- The derivative along the frame of a product. -/
theorem seedTrialOpDeriv_mul (k : Option (Fin 3)) {f h : Slow → ℝ} {z : Slow}
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    seedTrialOpDeriv ε Ω b k (fun y => f y * h y) z =
      f z * seedTrialOpDeriv ε Ω b k h z + seedTrialOpDeriv ε Ω b k f z * h z := by
  have h₁ := congrArg (fun L => L (seedTrialOpVector ε Ω b k z)) (hf.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  refine h₁.trans ?_
  change f z * _ + h z * _ = _
  rw [mul_comm (h z)]
  rfl

theorem seedTrialOpDeriv_sum (k : Option (Fin 3)) {ι : Type*} (s : Finset ι) {f : ι → Slow → ℝ}
    {z : Slow} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    seedTrialOpDeriv ε Ω b k (fun y => ∑ i ∈ s, f i y) z =
      ∑ i ∈ s, seedTrialOpDeriv ε Ω b k (f i) z := by
  change fderiv ℝ (fun y => ∑ i ∈ s, f i y) z _ = _
  rw [fderiv_fun_sum hf, sum_apply]
  rfl

/-- The derivative of `u` along the frame gradient of `G`. -/
@[expose] noncomputable def seedTrialOpAlong (G u : Slow → ℝ) (z : Slow) : ℝ :=
  ∑ i, seedTrialOpDeriv ε Ω b (some i) G z * seedTrialOpDeriv ε Ω b (some i) u z

variable (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u)
include hG hu

theorem contDiff_seedTrialOpAlong : ContDiff ℝ ∞ (seedTrialOpAlong ε Ω b G u) :=
  ContDiff.sum fun i _ => (contDiff_seedTrialOpDeriv ε Ω b (some i) hG).mul
    (contDiff_seedTrialOpDeriv ε Ω b (some i) hu)

/-- The covariant Hessian of `u` applied to the gradient of `G`, when this gradient is an
eigenvector of the Hessian of `G` with the eigenvalue `w`. -/
theorem seedTrialOpAlong_along {z : Slow} {w : ℝ}
    (hw : ∀ j, ∑ i, (seedTrialOpBallSecond ε Ω b G z).1 i j * seedTrialOpDeriv ε Ω b (some i) G z =
      w * seedTrialOpDeriv ε Ω b (some j) G z) :
    seedTrialOpAlong ε Ω b G (seedTrialOpAlong ε Ω b G u) z =
      ∑ i, ∑ j, (seedTrialOpBallSecond ε Ω b u z).1 i j *
        (seedTrialOpDeriv ε Ω b (some i) G z * seedTrialOpDeriv ε Ω b (some j) G z) +
          w * seedTrialOpAlong ε Ω b G u z := by
  have hd {f : Slow → ℝ} (hf : ContDiff ℝ ∞ f) : DifferentiableAt ℝ f z :=
    hf.differentiable (by simp) z
  have hD (i : Fin 3) : seedTrialOpDeriv ε Ω b (some i) (seedTrialOpAlong ε Ω b G u) z =
      ∑ j, (seedTrialOpDeriv ε Ω b (some j) G z *
        seedTrialOpDeriv ε Ω b (some i) (seedTrialOpDeriv ε Ω b (some j) u) z +
          seedTrialOpDeriv ε Ω b (some i) (seedTrialOpDeriv ε Ω b (some j) G) z *
            seedTrialOpDeriv ε Ω b (some j) u z) := by
    have h₁ (j : Fin 3) := hd (contDiff_seedTrialOpDeriv ε Ω b (some j) hG)
    have h₂ (j : Fin 3) := hd (contDiff_seedTrialOpDeriv ε Ω b (some j) hu)
    refine (seedTrialOpDeriv_sum ε Ω b (some i) univ fun j _ => (h₁ j).mul (h₂ j)).trans ?_
    exact sum_congr rfl fun j _ => seedTrialOpDeriv_mul ε Ω b (some i) (h₁ j) (h₂ j)
  have h2 {f : Slow → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := hf.of_le two_le_infty
  have h₀ := hw 0
  have h₁ := hw 1
  have h₂ := hw 2
  rw [seedTrialOpAlong]
  simp only [hD, seedTrialOpBallSecond_eq ε Ω b (h2 hG), seedTrialOpBallSecond_eq ε Ω b (h2 hu),
    seedTrialOpAlong, Fin.sum_univ_three, Fin.isValue, reduceIte, Fin.reduceEq] at h₀ h₁ h₂ ⊢
  linear_combination seedTrialOpDeriv ε Ω b (some 0) u z * h₀ +
    seedTrialOpDeriv ε Ω b (some 1) u z * h₁ + seedTrialOpDeriv ε Ω b (some 2) u z * h₂

omit hu in
/-- The Hessian of `G` applied to its gradient is half the gradient of the square of the
gradient. -/
theorem sum_seedTrialOpBallSecond_mul_gradient (z : Slow) (j : Fin 3) :
    2 * ∑ i, (seedTrialOpBallSecond ε Ω b G z).1 i j * seedTrialOpDeriv ε Ω b (some i) G z =
      seedTrialOpDeriv ε Ω b (some j) (fun y => ∑ i, seedTrialOpDeriv ε Ω b (some i) G y *
        seedTrialOpDeriv ε Ω b (some i) G y) z := by
  have hG₂ : ContDiff ℝ 2 G := hG.of_le two_le_infty
  have hd (i : Fin 3) : DifferentiableAt ℝ (seedTrialOpDeriv ε Ω b (some i) G) z :=
    (contDiff_seedTrialOpDeriv ε Ω b (some i) hG).differentiable (by simp) z
  have h : seedTrialOpDeriv ε Ω b (some j) (fun y => ∑ i, seedTrialOpDeriv ε Ω b (some i) G y *
      seedTrialOpDeriv ε Ω b (some i) G y) z = ∑ i, (seedTrialOpDeriv ε Ω b (some i) G z *
        seedTrialOpDeriv ε Ω b (some j) (seedTrialOpDeriv ε Ω b (some i) G) z +
          seedTrialOpDeriv ε Ω b (some j) (seedTrialOpDeriv ε Ω b (some i) G) z *
            seedTrialOpDeriv ε Ω b (some i) G z) :=
    (seedTrialOpDeriv_sum ε Ω b (some j) univ fun i _ => (hd i).mul (hd i)).trans
      (sum_congr rfl fun i _ => seedTrialOpDeriv_mul ε Ω b (some j) (hd i) (hd i))
  rw [h]
  simp only [fun i => seedTrialOpBallSecond_symm ε Ω b hG₂ z i j]
  simp only [seedTrialOpBallSecond_eq ε Ω b hG₂, Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

end Gradient

end NLW
