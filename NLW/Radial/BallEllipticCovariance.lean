module

public import NLW.Radial.HyperbolicBallOperatorPullback
public import NLW.Radial.BallEllipticStep

import all NLW.Radial.HyperbolicBallCover
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The hyperbolic Laplacian in the boosted charts

Section 5.1, (5.1), and Section 5.5 (the elliptic part of (5.44)). In the spatial hyperboloid
coordinates the Laplacian of hyperbolic space is `Δ f + D² f (x, x) + 3 D f (x)`. This expression is
the same in every chart recentered by a boost.
-/

public section

open Filter Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

/-- The hyperbolic Laplacian in the spatial hyperboloid coordinates. -/
@[expose] noncomputable def ballLaplacian (g : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, fderiv ℝ (fderiv ℝ g) x (ballFrame i) (ballFrame i) + fderiv ℝ (fderiv ℝ g) x x x +
    3 * fderiv ℝ g x x

private theorem time_pos' (x : Space) : 0 < joinedHyperboloidTime x :=
  Real.sqrt_pos.2 (by positivity)

private theorem time_sq' (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Two finite families of vectors with the same squares of pairings have the
same traces of every bilinear form. -/
theorem sum_bilinear_eq_of_sum_inner_sq {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Space)
    (c : κ → Space) (h : ∀ p : Space, ∑ i, ⟪a i, p⟫ ^ 2 = ∑ j, ⟪c j, p⟫ ^ 2)
    (b : Space →L[ℝ] Space →L[ℝ] ℝ) : ∑ i, b (a i) (a i) = ∑ j, b (c j) (c j) := by
  have hpol (p q : Space) : ∑ i, ⟪a i, p⟫ * ⟪a i, q⟫ = ∑ j, ⟪c j, p⟫ * ⟪c j, q⟫ := by
    have h₁ := h (p + q)
    simp only [inner_add_right, add_sq, Finset.sum_add_distrib, h p, h q, mul_assoc,
      ← Finset.mul_sum] at h₁
    linarith only [h₁]
  have hb (u : Space) : b u u = ∑ k, ∑ l, ⟪u, ballFrame k⟫ * ⟪u, ballFrame l⟫ *
      b (ballFrame k) (ballFrame l) := by
    have hu : u = ∑ k, ⟪u, ballFrame k⟫ • ballFrame k := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u
      simpa [ballFrame, PiLp.inner_apply] using this.symm
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hs {τ : Type} [Fintype τ] (f : τ → Space) : ∑ i, b (f i) (f i) =
      ∑ k, ∑ l, (∑ i, ⟪f i, ballFrame k⟫ * ⟪f i, ballFrame l⟫) * b (ballFrame k) (ballFrame l) := by
    simp only [hb, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hs, hs]
  simp only [hpol]

/-- The differential of the boost. -/
theorem fderiv_joinedHyperboloidBoost_apply (x c q : Space) :
    fderiv ℝ (fun z => joinedHyperboloidBoost z c) x q =
      q + ((1 + joinedHyperboloidTime c)⁻¹ * ⟪c, q⟫ - (joinedHyperboloidTime x)⁻¹ * ⟪x, q⟫) • c := by
  rw [(boost_hasFDerivAt x c).fderiv]
  rfl

private theorem hasFDerivAt_time_inv (x : Space) :
    HasFDerivAt (fun z => (joinedHyperboloidTime z)⁻¹)
      (-((joinedHyperboloidTime x)⁻¹ ^ 3) • innerSL ℝ x) x := by
  have hT := (time_pos' x).ne'
  have ht : HasFDerivAt joinedHyperboloidTime ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x) x := by
    have h := ((hasFDerivAt_id x).norm_sq.const_add 1).sqrt (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)
    refine h.congr_fderiv ?_
    ext q
    change 1 / (2 * joinedHyperboloidTime x) * _ = (joinedHyperboloidTime x)⁻¹ * ⟪x, q⟫
    simp
    field_simp
  refine ((hasDerivAt_inv hT).comp_hasFDerivAt x ht).congr_fderiv ?_
  rw [smul_smul]
  congr 1
  field_simp

/-- The second differential of the boost. -/
theorem fderiv_fderiv_joinedHyperboloidBoost_apply (x c p q : Space) :
    fderiv ℝ (fderiv ℝ fun z => joinedHyperboloidBoost z c) x p q =
      ((joinedHyperboloidTime x)⁻¹ ^ 3 * ⟪x, p⟫ * ⟪x, q⟫ -
        (joinedHyperboloidTime x)⁻¹ * ⟪p, q⟫) • c := by
  let B : Space → Space := fun z => joinedHyperboloidBoost z c
  have hB : ContDiff ℝ ∞ B := contDiff_joinedHyperboloidBoost_fixed c
  have hd : DifferentiableAt ℝ (fderiv ℝ B) x :=
    (hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h₁ : fderiv ℝ (fderiv ℝ B) x p q = fderiv ℝ (fun z => fderiv ℝ B z q) x p := by
    rw [fderiv_clm_apply hd (differentiableAt_const q)]
    simp
  have h₂ : (fun z => fderiv ℝ B z q) = fun z =>
      q + ((1 + joinedHyperboloidTime c)⁻¹ * ⟪c, q⟫ - (joinedHyperboloidTime z)⁻¹ * ⟪z, q⟫) • c :=
    funext fun z => fderiv_joinedHyperboloidBoost_apply z c q
  have h₃ : HasFDerivAt (fun z : Space => (⟪z, q⟫ : ℝ)) ((innerSL ℝ).flip q) x :=
    ((innerSL ℝ).flip q).hasFDerivAt
  have h₄ := ((((hasFDerivAt_time_inv x).mul h₃).const_sub
    ((1 + joinedHyperboloidTime c)⁻¹ * ⟪c, q⟫)).smul_const c).const_add q
  change fderiv ℝ (fderiv ℝ B) x p q = _
  rw [h₁, h₂]
  refine (congrArg (fun L : Space →L[ℝ] Space => L p) h₄.fderiv).trans ?_
  change (-((joinedHyperboloidTime x)⁻¹ * ⟪p, q⟫ +
    ⟪x, q⟫ * (-((joinedHyperboloidTime x)⁻¹ ^ 3) * ⟪x, p⟫))) • c = _
  congr 1
  ring

/-- The hyperboloid coordinates are eigenfunctions of the hyperbolic Laplacian. -/
theorem ballLaplacian_boost_components (x c : Space) :
    ∑ i, fderiv ℝ (fderiv ℝ fun z => joinedHyperboloidBoost z c) x (ballFrame i) (ballFrame i) +
      fderiv ℝ (fderiv ℝ fun z => joinedHyperboloidBoost z c) x x x +
      (3 : ℝ) • fderiv ℝ (fun z => joinedHyperboloidBoost z c) x x =
        (3 : ℝ) • joinedHyperboloidBoost x c := by
  have hT := (time_pos' x).ne'
  have hT₂ := time_sq' x
  have hsq : ∑ i, ⟪x, ballFrame i⟫ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by simp [ballFrame, PiLp.inner_apply]
  have hone (i : Fin 3) : ⟪ballFrame i, ballFrame i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_ballFrame, one_pow]
  simp only [fderiv_fderiv_joinedHyperboloidBoost_apply, fderiv_joinedHyperboloidBoost_apply,
    ← Finset.sum_smul, hone, Finset.sum_sub_distrib, real_inner_self_eq_norm_sq, mul_assoc,
    ← Finset.mul_sum, ← sq, hsq]
  rw [joinedHyperboloidBoost, smul_add, smul_add, add_left_comm, ← add_smul, smul_smul, smul_smul,
    ← add_smul, real_inner_comm x c]
  congr 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hx : ‖x‖ ^ 2 = joinedHyperboloidTime x ^ 2 - 1 := by linarith only [hT₂]
  rw [hx]
  have h1 : 1 + joinedHyperboloidTime c ≠ 0 := by linarith only [time_pos' c]
  field_simp
  push_cast
  ring

/-- The differential of the boost carries the inverse metric to itself. -/
theorem sum_fderiv_boost_bilinear (b : Space →L[ℝ] Space →L[ℝ] ℝ) (x c : Space) :
    let M := fderiv ℝ (fun z => joinedHyperboloidBoost z c) x
    let z := joinedHyperboloidBoost x c
    ∑ i, b (M (ballFrame i)) (M (ballFrame i)) + b (M x) (M x) =
      ∑ i, b (ballFrame i) (ballFrame i) + b z z := by
  intro M z
  have hsq (p : Space) : ∑ i, ⟪ballFrame i, p⟫ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by simp [ballFrame, PiLp.inner_apply]
  have h := sum_bilinear_eq_of_sum_inner_sq (ι := Option (Fin 3)) (κ := Option (Fin 3))
    (fun i => i.elim (M x) fun i => M (ballFrame i)) (fun i => i.elim z ballFrame) (fun p => by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
      simp only [M, inner_fderiv_joinedHyperboloidBoost, hsq]
      rw [add_comm, boostPullbackCovector_cometric x c p, add_comm]) b
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at h
  rw [add_comm, h, add_comm]

/-- The chain rule for the second derivative. -/
theorem fderiv_fderiv_comp_apply {g : Space → ℝ} {B : Space → Space} (hg : ContDiff ℝ ∞ g)
    (hB : ContDiff ℝ ∞ B) (x p q : Space) :
    fderiv ℝ (fderiv ℝ fun z => g (B z)) x p q =
      fderiv ℝ (fderiv ℝ g) (B x) (fderiv ℝ B x p) (fderiv ℝ B x q) +
        fderiv ℝ g (B x) (fderiv ℝ (fderiv ℝ B) x p q) := by
  have h := iteratedFDeriv_two_comp_apply_of_contDiff (hg.of_le (by simp) : ContDiff ℝ 2 g)
    (hB.of_le (by simp)) x p q
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

/-- The hyperbolic Laplacian is the same in every boosted chart. -/
theorem ballLaplacian_comp_boost {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (c x : Space) :
    ballLaplacian (fun z => g (joinedHyperboloidBoost z c)) x =
      ballLaplacian g (joinedHyperboloidBoost x c) := by
  have hB := contDiff_joinedHyperboloidBoost_fixed c
  have h₁ : fderiv ℝ (fun z => g (joinedHyperboloidBoost z c)) x x =
      fderiv ℝ g (joinedHyperboloidBoost x c) (fderiv ℝ (fun z => joinedHyperboloidBoost z c) x x) := by
    have := fderiv_comp x (hg.differentiable (by simp) _) (hB.differentiable (by simp) x)
    exact congrArg (fun L : Space →L[ℝ] ℝ => L x) this
  have h₂ := sum_fderiv_boost_bilinear (fderiv ℝ (fderiv ℝ g) (joinedHyperboloidBoost x c)) x c
  have h₃ := congrArg (fderiv ℝ g (joinedHyperboloidBoost x c)) (ballLaplacian_boost_components x c)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at h₃
  simp only [ballLaplacian, fderiv_fderiv_comp_apply hg hB, Finset.sum_add_distrib, h₁]
  linear_combination h₂ + h₃

end NLW
