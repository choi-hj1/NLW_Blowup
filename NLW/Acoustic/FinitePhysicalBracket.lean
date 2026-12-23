module

public import NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

public section

namespace NLW

noncomputable section

open Finset Matrix
open scoped BigOperators Matrix

variable {E D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A velocity field with fixed direction and moving frame coefficients. -/
def acousticMovingFrameVelocity
    (Z : Fin 5 → E → E) (W : Fin 5 → E → D →L[ℝ] ℝ) (a : D) (y : E) : E :=
  ∑ k, W k y a • Z k y

/-- The product rule for the frame columns and their moving coefficients. -/
theorem acousticMovingFrameVelocity_fderiv_apply
    (Z : Fin 5 → E → E) (W : Fin 5 → E → D →L[ℝ] ℝ) (x : E)
    (hZ : ∀ k, DifferentiableAt ℝ (Z k) x)
    (hW : ∀ k, DifferentiableAt ℝ (W k) x)
    (a : D) (u : E) :
    fderiv ℝ (acousticMovingFrameVelocity Z W a) x u =
      ∑ k, (fderiv ℝ (W k) x u a • Z k x +
        W k x a • fderiv ℝ (Z k) x u) := by
  have hconst : HasFDerivAt (fun _ : E => a) (0 : E →L[ℝ] D) x :=
    hasFDerivAt_const _ _
  have hterm (k : Fin 5) :
      ∃ A : E →L[ℝ] E,
        HasFDerivAt (fun y => W k y a • Z k y) A x ∧
          ∀ t : E, A t = fderiv ℝ (W k) x t a • Z k x +
            W k x a • fderiv ℝ (Z k) x t := by
    have hk := ((hW k).hasFDerivAt.clm_apply hconst).smul (hZ k).hasFDerivAt
    refine ⟨_, hk, ?_⟩
    intro t
    simp [add_comm]
  have hsum (s : Finset (Fin 5)) :
      ∃ A : E →L[ℝ] E,
        HasFDerivAt (fun y => ∑ k ∈ s, W k y a • Z k y) A x ∧
          ∀ t : E, A t = ∑ k ∈ s, (fderiv ℝ (W k) x t a • Z k x +
            W k x a • fderiv ℝ (Z k) x t) := by
    induction s using Finset.induction_on with
    | empty =>
        have hzero : HasFDerivAt (fun _ : E => (0 : E)) (0 : E →L[ℝ] E) x :=
          hasFDerivAt_const _ _
        refine ⟨0, ?_, ?_⟩
        · simpa only [Finset.sum_empty] using hzero
        · intro t
          simp
    | @insert k s hks ih =>
        obtain ⟨A, hA, hAt⟩ := ih
        obtain ⟨B, hB, hBt⟩ := hterm k
        refine ⟨B + A, ?_, ?_⟩
        · simpa only [Finset.sum_insert hks, Pi.add_apply] using! hB.fun_add hA
        · intro t
          rw [show (B + A) t = B t + A t from rfl, hBt t, hAt t, Finset.sum_insert hks]
  obtain ⟨A, hA, hAt⟩ := hsum Finset.univ
  exact (congrArg (fun L : E →L[ℝ] E => L u) hA.fderiv).trans (hAt u)

/-- The first index of `B` selects the differentiating frame column; the
second selects the frame column being differentiated. -/
theorem acousticMovingFrameOrderedContraction
    (Z : Fin 5 → E → E) (W : Fin 5 → E → D →L[ℝ] ℝ) (x : E)
    (df : E →L[ℝ] ℝ) (d : Fin 4 → D)
    (hZ : ∀ k, DifferentiableAt ℝ (Z k) x)
    (hW : ∀ k, DifferentiableAt ℝ (W k) x)
    (i j : Fin 4) :
    let V := acousticMovingFrameVelocity Z W
    let S : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun p k => W k x (d p)
    let B : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of fun k l => df (fderiv ℝ (Z l) x (Z k x))
    let v : Fin 5 → ℝ := fun k => df (Z k x)
    let Γ : Fin 4 → Fin 4 → Fin 5 → ℝ :=
      fun p q k => fderiv ℝ (W k) x (V (d p) x) (d q)
    df (fderiv ℝ (V (d j)) x (V (d i) x)) =
      (S * B * Sᵀ) i j + (Γ i j ⬝ᵥ v) := by
  dsimp only
  rw [acousticMovingFrameVelocity_fderiv_apply Z W x hZ hW]
  simp only [acousticMovingFrameVelocity, map_sum, map_add, map_smul, smul_eq_mul,
    Finset.sum_add_distrib, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, dotProduct]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- Commuting physical velocities make the ordered Hessian with its moving
coefficient correction symmetric. -/
theorem acousticMovingFrameBracket_isSymm
    (Z : Fin 5 → E → E) (W : Fin 5 → E → D →L[ℝ] ℝ) (x : E)
    (df : E →L[ℝ] ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ) (d : Fin 4 → D)
    (hZ : ∀ k, DifferentiableAt ℝ (Z k) x)
    (hW : ∀ k, DifferentiableAt ℝ (W k) x)
    (hH : ∀ k l, H k l - H l k =
      df (fderiv ℝ (Z l) x (Z k x) - fderiv ℝ (Z k) x (Z l x)))
    (hcomm : ∀ i j,
      fderiv ℝ (acousticMovingFrameVelocity Z W (d j)) x
          (acousticMovingFrameVelocity Z W (d i) x) =
        fderiv ℝ (acousticMovingFrameVelocity Z W (d i)) x
          (acousticMovingFrameVelocity Z W (d j) x)) :
    let V := acousticMovingFrameVelocity Z W
    let S : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i k => W k x (d i)
    let v : Fin 5 → ℝ := fun k => df (Z k x)
    let Γ : Fin 4 → Fin 4 → Fin 5 → ℝ :=
      fun i j k => fderiv ℝ (W k) x (V (d i) x) (d j)
    (S * H * Sᵀ + Matrix.of (fun i j => Γ i j ⬝ᵥ v)).IsSymm := by
  let V := acousticMovingFrameVelocity Z W
  let S : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i k => W k x (d i)
  let B : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun k l => df (fderiv ℝ (Z l) x (Z k x))
  let v : Fin 5 → ℝ := fun k => df (Z k x)
  let Γ : Fin 4 → Fin 4 → Fin 5 → ℝ :=
    fun i j k => fderiv ℝ (W k) x (V (d i) x) (d j)
  have hskew : H - Hᵀ = B - Bᵀ := by
    apply Matrix.ext
    intro k l
    simpa only [B, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply, map_sub]
      using hH k l
  have hconj (A : Matrix (Fin 5) (Fin 5) ℝ) :
      S * A * Sᵀ - (S * A * Sᵀ)ᵀ = S * (A - Aᵀ) * Sᵀ := by
    have ht : (S * A * Sᵀ)ᵀ = S * Aᵀ * Sᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [ht]
    apply Matrix.ext
    intro i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
  have hskew' : S * H * Sᵀ - (S * H * Sᵀ)ᵀ =
      S * B * Sᵀ - (S * B * Sᵀ)ᵀ := calc
    _ = S * (H - Hᵀ) * Sᵀ := hconj H
    _ = S * (B - Bᵀ) * Sᵀ :=
      congrArg (fun A : Matrix (Fin 5) (Fin 5) ℝ => S * A * Sᵀ) hskew
    _ = _ := (hconj B).symm
  have hpair (i j : Fin 4) :
      (S * H * Sᵀ) i j - (S * H * Sᵀ) j i =
        (S * B * Sᵀ) i j - (S * B * Sᵀ) j i := by
    simpa only [Matrix.sub_apply, Matrix.transpose_apply] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hskew'
  have hordered (i j : Fin 4) :
      df (fderiv ℝ (V (d j)) x (V (d i) x)) =
        (S * B * Sᵀ) i j + (Γ i j ⬝ᵥ v) :=
    acousticMovingFrameOrderedContraction Z W x df d hZ hW i j
  change (S * H * Sᵀ + Matrix.of (fun i j => Γ i j ⬝ᵥ v))ᵀ =
    S * H * Sᵀ + Matrix.of (fun i j => Γ i j ⬝ᵥ v)
  apply Matrix.ext
  intro i j
  change (S * H * Sᵀ) j i + (Γ j i ⬝ᵥ v) =
    (S * H * Sᵀ) i j + (Γ i j ⬝ᵥ v)
  have he : df (fderiv ℝ (V (d j)) x (V (d i) x)) =
      df (fderiv ℝ (V (d i)) x (V (d j) x)) :=
    congrArg (fun z : E => df z) (hcomm i j)
  rw [hordered i j, hordered j i] at he
  apply sub_eq_zero.mp
  calc
    _ = ((S * H * Sᵀ) j i - (S * H * Sᵀ) i j) +
        ((Γ j i ⬝ᵥ v) - (Γ i j ⬝ᵥ v)) := by rw [add_sub_add_comm]
    _ = ((S * B * Sᵀ) j i + (Γ j i ⬝ᵥ v)) -
        ((S * B * Sᵀ) i j + (Γ i j ⬝ᵥ v)) := by
      rw [hpair j i, add_sub_add_comm]
    _ = 0 := sub_eq_zero.mpr he.symm

end

end NLW
