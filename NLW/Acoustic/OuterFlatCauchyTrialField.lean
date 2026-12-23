module

public import NLW.Acoustic.OuterFlatCauchyEnergy
public import NLW.Acoustic.OuterFlatCauchyIntegral
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Galerkin system in coordinates

Appendix B.2: in a finite dimensional space of smooth periodic functions the tested equations
determine the time derivative as a smooth function of time and of the coordinates, since the matrix
of `A⁰` is positive definite.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff Matrix

/-- Smooth dependence of an integral over the period cell on parameters. -/
theorem contDiff_flat_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → FlatPoint → ℝ} (hF : ContDiff ℝ ∞ fun p : H × FlatPoint ↦ F p.1 p.2) :
    ContDiff ℝ ∞ fun p ↦ ∫ x, F p x ∂flatMeasure :=
  ContDiff.parametric_integral (𝕜 := ℝ) (f := F) isCompact_flatCube Subset.rfl
    isCompact_flatCube.measure_ne_top hF

private theorem contDiff_matrix_det {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype ι] [DecidableEq ι] {M : H → Matrix ι ι ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun p ↦ M p i j) :
    ContDiff ℝ ∞ fun p ↦ (M p).det := by
  simp only [Matrix.det_apply]
  exact ContDiff.sum fun σ _ ↦ (contDiff_prod fun i _ ↦ hM (σ i) i).const_smul _

private theorem contDiff_matrix_inv {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype ι] [DecidableEq ι] {M : H → Matrix ι ι ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun p ↦ M p i j)
    (hd : ∀ p, (M p).det ≠ 0) (i j : ι) : ContDiff ℝ ∞ fun p ↦ (M p)⁻¹ i j := by
  have e : (fun p ↦ (M p)⁻¹ i j) = fun p ↦ ((M p).det)⁻¹ * (M p).adjugate i j := by
    funext p
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]
  refine ((contDiff_matrix_det hM).inv hd).mul ?_
  simp only [Matrix.adjugate_apply]
  refine contDiff_matrix_det fun a b ↦ ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : a = j
  · simp only [h, ite_true]
    exact contDiff_const
  · simp only [h, ite_false]
    exact hM a b

variable {A : Type*} [Fintype A] {d : ℕ} {e : Fin d → FlatPoint → ℝ}

/-- The functions with given coordinates. -/
@[expose] def trialField (e : Fin d → FlatPoint → ℝ) (z : A × Fin d → ℝ) (a : A) (x : FlatPoint) : ℝ :=
  ∑ k, z (a, k) * e k x

omit [Fintype A] in
theorem isFlat_trialField (he : ∀ k, IsFlat (e k)) (z : A × Fin d → ℝ) (a : A) :
    IsFlat (trialField e z a) := IsFlat.sum _ fun k ↦ (he k).const_mul _

omit [Fintype A] in
theorem flatWord_trialField (he : ∀ k, IsFlat (e k)) (z : A × Fin d → ℝ) (a : A)
    (w : List BootLetter) :
    flatWord w (trialField e z a) = trialField (fun k ↦ flatWord w (e k)) z a := by
  unfold trialField
  rw [flatWord_sum _ fun k ↦ (he k).const_mul _]
  funext x
  exact Finset.sum_congr rfl fun k _ ↦ congrFun (flatWord_const_mul _ (he k) w) x

theorem contDiff_trialField (he : ∀ k, IsFlat (e k)) (a : A) :
    ContDiff ℝ ∞ fun p : (A × Fin d → ℝ) × FlatPoint ↦ trialField e p.1 a p.2 :=
  ContDiff.sum fun k _ ↦ (contDiff_pi.mp (contDiff_fst :
    ContDiff ℝ ∞ fun p : (A × Fin d → ℝ) × FlatPoint ↦ p.1) (a, k)).mul
      ((he k).smooth.comp contDiff_snd)

omit [Fintype A] in
theorem trialField_mem {V : Submodule ℝ (FlatPoint → ℝ)} (he : ∀ k, e k ∈ V) (z : A × Fin d → ℝ)
    (a : A) : trialField e z a ∈ V := by
  have h : trialField e z a = ∑ k, z (a, k) • e k := by
    funext x
    simp [trialField, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (he k)

private theorem contDiff_subst (he : ∀ k, IsFlat (e k)) {Φ : ℝ × FlatPoint × (A → ℝ) → ℝ}
    (hΦ : IsFlatCoefficient Φ) : ContDiff ℝ ∞ fun p : (ℝ × (A × Fin d → ℝ)) × FlatPoint ↦
      flatSubst Φ p.1.1 (trialField e p.1.2) p.2 :=
  hΦ.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.prodMk
    (contDiff_pi.mpr fun a ↦ (contDiff_trialField he a).comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))))

private theorem contDiff_word (he : ∀ k, IsFlat (e k)) (a : A) (w : List BootLetter) :
    ContDiff ℝ ∞ fun p : (ℝ × (A × Fin d → ℝ)) × FlatPoint ↦
      flatWord w (trialField e p.1.2 a) p.2 := by
  simp only [flatWord_trialField he]
  exact (contDiff_trialField (fun k ↦ (he k).word w) a).comp
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)

namespace FlatSystem

variable {S : FlatSystem A} {c : ℝ}

/-- The matrix of `A⁰` in coordinates. -/
@[expose] noncomputable def trialMass (S : FlatSystem A) (e : Fin d → FlatPoint → ℝ) (a : A)
    (p : ℝ × (A × Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ := fun l k ↦
  ∫ x, flatSubst (S.mass a) p.1 (trialField e p.2) x * e k x * e l x ∂flatMeasure

/-- The terms without time derivative in coordinates. -/
@[expose] noncomputable def trialForce (S : FlatSystem A) (e : Fin d → FlatPoint → ℝ) (a : A)
    (p : ℝ × (A × Fin d → ℝ)) : Fin d → ℝ := fun l ↦
  ∫ x, S.force p.1 (trialField e p.2) a x * e l x ∂flatMeasure

/-- The time derivative of the coordinates. -/
@[expose] noncomputable def trialRate (S : FlatSystem A) (e : Fin d → FlatPoint → ℝ)
    (p : ℝ × (A × Fin d → ℝ)) : A × Fin d → ℝ := fun i ↦
  ((S.trialMass e i.1 p)⁻¹ *ᵥ S.trialForce e i.1 p) i.2

private theorem mass_quadratic (hS : S.IsRegular c) (he : ∀ k, IsFlat (e k)) (a : A)
    (p : ℝ × (A × Fin d → ℝ)) (v : Fin d → ℝ) (l : Fin d) :
    (S.trialMass e a p *ᵥ v) l = ∫ x, flatSubst (S.mass a) p.1 (trialField e p.2) x *
      (∑ k, v k * e k x) * e l x ∂flatMeasure := by
  have hm := (hS.mass a).isFlat_subst (isFlat_trialField he p.2) p.1
  have h : ∫ x, ∑ k, flatSubst (S.mass a) p.1 (trialField e p.2) x * e k x * e l x * v k
      ∂flatMeasure = ∑ k, ∫ x, flatSubst (S.mass a) p.1 (trialField e p.2) x * e k x * e l x * v k
        ∂flatMeasure := integral_finsetSum _ fun k _ ↦
    integrable_flat ((((hm.mul (he k)).mul (he l)).continuous).mul continuous_const)
  have h' : (S.trialMass e a p *ᵥ v) l = ∑ k, ∫ x, flatSubst (S.mass a) p.1 (trialField e p.2) x *
      e k x * e l x * v k ∂flatMeasure := by
    change ∑ k, S.trialMass e a p l k * v k = _
    exact Finset.sum_congr rfl fun k _ ↦ (integral_mul_const _ _).symm
  rw [h', ← h]
  congr 1
  funext x
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem trialMass_det_ne_zero (hS : S.IsRegular c) (he : ∀ k, IsFlat (e k))
    (hli : LinearIndependent ℝ e) (a : A) (p : ℝ × (A × Fin d → ℝ)) :
    (S.trialMass e a p).det ≠ 0 := by
  have hinj : Function.Injective (S.trialMass e a p).mulVec := by
    refine (injective_iff_map_eq_zero (S.trialMass e a p).mulVecLin).mpr fun v hv ↦ ?_
    rw [Matrix.mulVecLin_apply] at hv
    set f : FlatPoint → ℝ := fun x ↦ ∑ k, v k * e k x with hf
    have hff : IsFlat f := IsFlat.sum _ fun k ↦ (he k).const_mul _
    have hm := (hS.mass a).isFlat_subst (isFlat_trialField he p.2) p.1
    have h₁ : ∫ x, flatSubst (S.mass a) p.1 (trialField e p.2) x * f x * f x ∂flatMeasure = 0 := by
      have h₂ : ∫ x, ∑ l, flatSubst (S.mass a) p.1 (trialField e p.2) x * f x * e l x * v l
          ∂flatMeasure = ∑ l, ∫ x, flatSubst (S.mass a) p.1 (trialField e p.2) x * f x * e l x * v l
            ∂flatMeasure := integral_finsetSum _ fun l _ ↦
        integrable_flat ((((hm.mul hff).mul (he l)).continuous).mul continuous_const)
      have h₃ : ∫ x, flatSubst (S.mass a) p.1 (trialField e p.2) x * f x * f x ∂flatMeasure =
          ∫ x, ∑ l, flatSubst (S.mass a) p.1 (trialField e p.2) x * f x * e l x * v l
            ∂flatMeasure := by
        congr 1
        funext x
        conv_lhs => rw [hf]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [h₃, h₂]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [integral_mul_const, ← mass_quadratic hS he, hv, Pi.zero_apply, zero_mul]
    have h₄ : c * flatNorm f ^ 2 ≤ 0 := by
      rw [← h₁, sq_flatNorm, ← integral_const_mul]
      refine integral_mono (integrable_flat ((hff.continuous.pow 2).const_mul c))
        (integrable_flat ((hm.mul hff).mul hff).continuous) fun x ↦ ?_
      have := mul_le_mul_of_nonneg_right (hS.le_mass a (p.1, x, fun b ↦ trialField e p.2 b x))
        (sq_nonneg (f x))
      exact this.trans_eq (by rw [flatSubst]; ring)
    have h₅ : flatNorm f = 0 := by
      have h₆ : flatNorm f ^ 2 ≤ 0 := by
        by_contra h
        exact absurd h₄ (not_le.mpr (mul_pos hS.pos (not_le.mp h)))
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h₆ (sq_nonneg _))
    have h₇ : ∑ k, v k • e k = 0 := by
      funext x
      have := hff.eq_zero h₅ x
      simpa [hf, Finset.sum_apply] using this
    funext k
    exact Fintype.linearIndependent_iff.mp hli v h₇ k
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj) |>.ne_zero

/-- The rate is a smooth function of time and the coordinates. -/
theorem contDiff_trialRate (hS : S.IsRegular c) (he : ∀ k, IsFlat (e k))
    (hli : LinearIndependent ℝ e) : ContDiff ℝ ∞ (S.trialRate (d := d) e) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hm (l k : Fin d) : ContDiff ℝ ∞ fun p : ℝ × (A × Fin d → ℝ) ↦ S.trialMass e i.1 p l k :=
    contDiff_flat_integral (F := fun (p : ℝ × (A × Fin d → ℝ)) x ↦ flatSubst (S.mass i.1) p.1 (trialField e p.2) x *
      e k x * e l x) (((contDiff_subst he (hS.mass i.1)).mul
        ((he k).smooth.comp contDiff_snd)).mul ((he l).smooth.comp contDiff_snd))
  have hf (l : Fin d) : ContDiff ℝ ∞ fun p : ℝ × (A × Fin d → ℝ) ↦ S.trialForce e i.1 p l := by
    refine contDiff_flat_integral (F := fun (p : ℝ × (A × Fin d → ℝ)) x ↦ S.force p.1 (trialField e p.2) i.1 x * e l x) ?_
    refine ContDiff.mul (ContDiff.sub (contDiff_subst he (hS.source i.1)) ?_)
      ((he l).smooth.comp contDiff_snd)
    exact ContDiff.sum fun j _ ↦ ContDiff.sum fun b _ ↦
      (contDiff_subst he (hS.flux j i.1 b)).mul (contDiff_word he b [j])
  have hinv := contDiff_matrix_inv hm fun p ↦ trialMass_det_ne_zero hS he hli i.1 p
  simp only [trialRate, Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun l _ ↦ (hinv i.2 l).mul (hf l)

/-- The coordinates satisfy the tested equations. -/
theorem isWeak_trialRate (hS : S.IsRegular c) (he : ∀ k, IsFlat (e k))
    (hli : LinearIndependent ℝ e) {V : Submodule ℝ (FlatPoint → ℝ)}
    (hV : V ≤ Submodule.span ℝ (range e)) (p : ℝ × (A × Fin d → ℝ)) :
    S.IsWeak V p.1 (trialField e p.2) (trialField e (S.trialRate e p)) := by
  intro a φ hφ
  have hu := isFlat_trialField (A := A) he p.2
  have hq := isFlat_trialField (A := A) he (S.trialRate e p)
  have hr := isFlat_defect hS hu hq p.1 a
  have hspan := hV hφ
  clear hφ
  induction hspan using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hf
    have h₁ := mass_quadratic hS he a p (fun k ↦ S.trialRate e p (a, k)) l
    have h₂ : S.trialMass e a p *ᵥ (fun k ↦ S.trialRate e p (a, k)) = S.trialForce e a p := by
      change S.trialMass e a p *ᵥ ((S.trialMass e a p)⁻¹ *ᵥ S.trialForce e a p) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (trialMass_det_ne_zero hS he hli a p).isUnit, Matrix.one_mulVec]
    rw [h₂] at h₁
    have h₃ : ∫ x, (flatSubst (S.mass a) p.1 (trialField e p.2) x *
        trialField e (S.trialRate e p) a x * e l x - S.force p.1 (trialField e p.2) a x * e l x)
          ∂flatMeasure = _ :=
      integral_sub (integrable_flat ((((hS.mass a).isFlat_subst hu p.1).mul (hq a)).mul
        (he l)).continuous) (integrable_flat ((S.isFlat_force hS hu p.1 a).mul (he l)).continuous)
    simp only [sub_mul]
    rw [h₃]
    exact sub_eq_zero.mpr h₁.symm
  | zero => simp
  | add f g hf hg hf₀ hg₀ =>
    have flat (f : FlatPoint → ℝ) (hf : f ∈ Submodule.span ℝ (range e)) : Continuous f := by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨l, rfl⟩ := hf
        exact (he l).continuous
      | zero => exact continuous_const
      | add f g _ _ hf hg => exact hf.add hg
      | smul r f _ hf => exact hf.const_smul r
    have h₄ : ∫ x, ((flatSubst (S.mass a) p.1 (trialField e p.2) x *
        trialField e (S.trialRate e p) a x - S.force p.1 (trialField e p.2) a x) * f x +
          (flatSubst (S.mass a) p.1 (trialField e p.2) x *
            trialField e (S.trialRate e p) a x - S.force p.1 (trialField e p.2) a x) * g x)
          ∂flatMeasure = _ :=
      integral_add (integrable_flat (hr.continuous.mul (flat f hf)))
        (integrable_flat (hr.continuous.mul (flat g hg)))
    rw [hf₀, hg₀, add_zero] at h₄
    simpa only [Pi.add_apply, mul_add] using h₄
  | smul r f _ hf₀ =>
    have h₅ : ∫ x, r * ((flatSubst (S.mass a) p.1 (trialField e p.2) x *
        trialField e (S.trialRate e p) a x - S.force p.1 (trialField e p.2) a x) * f x)
          ∂flatMeasure = 0 := by rw [integral_const_mul, hf₀, mul_zero]
    refine Eq.trans ?_ h₅
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end FlatSystem

end NLW
