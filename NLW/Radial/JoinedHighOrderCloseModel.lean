module

public import NLW.Radial.JoinedHighOrderCloseOuter
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The outer calculus on smooth functions

Sections 5.1 and 5.5. The abstract calculus of the commuted equations is realized on the smooth
functions of the radial variable `x`, the two torus variables on their cover and the spatial
variable. The letters are the two torus derivatives and the three rotation fields divided by the
radius. The commutation relations, including those of the angular Laplacian with the rotations, are
proved. The average is any linear map commuting with these fields, in particular the identity, which
corresponds to the unregularized equation.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

section Affine

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The algebra of smooth functions. -/
@[expose] def joinedSmoothAlgebra : Subalgebra ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    exact hf.mul hg
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    exact hf.add hg
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq]
    exact (contDiff_const : ContDiff ℝ ∞ fun _ : E => c)

variable {E}

theorem joinedSmoothAlgebra_contDiff (f : joinedSmoothAlgebra E) :
    ContDiff ℝ ∞ (f : E → ℝ) := by
  have h : (f : E → ℝ) ∈ {f : E → ℝ | ContDiff ℝ ∞ f} := f.2
  rwa [Set.mem_ofPred_eq] at h

theorem mem_joinedSmoothAlgebra {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : f ∈ joinedSmoothAlgebra E := by
  change f ∈ {f : E → ℝ | ContDiff ℝ ∞ f}
  rwa [Set.mem_ofPred_eq]

private theorem differentiable (f : joinedSmoothAlgebra E) : Differentiable ℝ (f : E → ℝ) :=
  (joinedSmoothAlgebra_contDiff f).differentiable (by simp)

theorem joinedSmoothAlgebra_directional (f : joinedSmoothAlgebra E) (v : E) (L : E →L[ℝ] E) :
    (fun z => fderiv ℝ (f : E → ℝ) z (v + L z)) ∈ joinedSmoothAlgebra E :=
  mem_joinedSmoothAlgebra (((joinedSmoothAlgebra_contDiff f).fderiv_right (m := ∞)
    (by simp)).clm_apply (contDiff_const.add L.contDiff))

/-- The derivation along the affine vector field `z ↦ v + L z`. -/
@[expose] noncomputable def joinedAffineDerivation (v : E) (L : E →L[ℝ] E) :
    Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E) :=
  Derivation.mk'
    { toFun := fun f => ⟨fun z => fderiv ℝ (f : E → ℝ) z (v + L z), 
        joinedSmoothAlgebra_directional f v L⟩
      map_add' := fun f g => Subtype.ext <| funext fun z => by
        change fderiv ℝ ((f : E → ℝ) + (g : E → ℝ)) z (v + L z) = _
        rw [fderiv_add (differentiable f z) (differentiable g z)]
        rfl
      map_smul' := fun c f => Subtype.ext <| funext fun z => by
        change fderiv ℝ (c • (f : E → ℝ)) z (v + L z) = _
        rw [fderiv_const_smul (differentiable f z)]
        rfl }
    fun f g => Subtype.ext <| funext fun z => by
      change fderiv ℝ ((f : E → ℝ) * (g : E → ℝ)) z (v + L z) = _
      rw [fderiv_mul (differentiable f z) (differentiable g z)]
      rfl

theorem joinedAffineDerivation_apply (v : E) (L : E →L[ℝ] E) (f : joinedSmoothAlgebra E) (z : E) :
    (joinedAffineDerivation v L f : E → ℝ) z = fderiv ℝ (f : E → ℝ) z (v + L z) := rfl

/-- The commutator of two affine vector fields. -/
theorem joinedAffineDerivation_comm (v w : E) (L M : E →L[ℝ] E) (f : joinedSmoothAlgebra E) :
    joinedAffineDerivation v L (joinedAffineDerivation w M f) -
      joinedAffineDerivation w M (joinedAffineDerivation v L f) =
      joinedAffineDerivation (M v - L w) (M ∘L L - L ∘L M) f := by
  refine Subtype.ext <| funext fun z => ?_
  have hd : Differentiable ℝ (fderiv ℝ (f : E → ℝ)) :=
    ((joinedSmoothAlgebra_contDiff f).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h (w : E) (M : E →L[ℝ] E) (u : E) :
      fderiv ℝ (fun y => fderiv ℝ (f : E → ℝ) y (w + M y)) z u =
        fderiv ℝ (fderiv ℝ (f : E → ℝ)) z u (w + M z) + fderiv ℝ (f : E → ℝ) z (M u) := by
    have h₁ := ((hd z).hasFDerivAt.clm_apply (M.hasFDerivAt.const_add w)).fderiv
    rw [h₁]
    simp [add_comm]
  have hsymm : IsSymmSndFDerivAt ℝ (f : E → ℝ) z :=
    (joinedSmoothAlgebra_contDiff f).contDiffAt.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ (f : E → ℝ) y (w + M y)) z (v + L z) -
    fderiv ℝ (fun y => fderiv ℝ (f : E → ℝ) y (v + L y)) z (w + M z) =
    fderiv ℝ (f : E → ℝ) z (M v - L w + (M ∘L L - L ∘L M) z)
  rw [h, h, hsymm.eq (v + L z) (w + M z), add_sub_add_left_eq_sub, ← map_sub]
  congr 1
  change M (v + L z) - L (w + M z) = M v - L w + (M (L z) - L (M z))
  rw [map_add, map_add]
  abel

theorem joinedAffineDerivation_eq_zero {v : E} {L : E →L[ℝ] E} (hv : v = 0) (hL : L = 0)
    (f : joinedSmoothAlgebra E) : joinedAffineDerivation v L f = 0 :=
  Subtype.ext <| funext fun z => by
    subst hv hL
    change fderiv ℝ (f : E → ℝ) z (0 + 0) = 0
    rw [add_zero, map_zero]

theorem joinedAffineDerivation_smul (c : ℝ) (L : E →L[ℝ] E) (f : joinedSmoothAlgebra E) :
    joinedAffineDerivation 0 (c • L) f = c • joinedAffineDerivation 0 L f :=
  Subtype.ext <| funext fun z => by
    change fderiv ℝ (f : E → ℝ) z (0 + c • L z) = c • fderiv ℝ (f : E → ℝ) z (0 + L z)
    rw [zero_add, zero_add, map_smul]

end Affine

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Outer" => ℝ × (ℝ × ℝ) × Space₃
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The rotation generator in the plane of the coordinates `i` and `i + 1`. -/
noncomputable def joinedRotation (i : Fin 3) : Space₃ →L[ℝ] Space₃ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space₃ →L[ℝ] ℝ).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ (i + 1)) -
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (i + 1) : Space₃ →L[ℝ] ℝ).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- The commutation relations of the rotation generators. -/
theorem joinedRotation_comm (i : Fin 3) :
    joinedRotation (i + 1) ∘L joinedRotation i - joinedRotation i ∘L joinedRotation (i + 1) =
      -joinedRotation (i + 2) := by
  ext y j
  fin_cases i <;> fin_cases j <;> simp [joinedRotation]

/-- The rotation field acting on the spatial variable, divided by the radius. -/
noncomputable def joinedOuterRotation (S : ℝ) (i : Fin 3) : Outer →L[ℝ] Outer :=
  S⁻¹ • ((ContinuousLinearMap.inr ℝ ℝ ((ℝ × ℝ) × Space₃) ∘L
    ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space₃) ∘L joinedRotation i ∘L
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space₃ ∘L
      ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × Space₃)))

theorem joinedOuterRotation_apply (S : ℝ) (i : Fin 3) (z : Outer) :
    joinedOuterRotation S i z = (0, 0, S⁻¹ • joinedRotation i z.2.2) := by
  simp [joinedOuterRotation]

theorem joinedOuterRotation_eq_zero (S : ℝ) (i : Fin 3) {z : Outer} (hz : z.2.2 = 0) :
    joinedOuterRotation S i z = 0 := by
  rw [joinedOuterRotation_apply, hz, map_zero, smul_zero]
  rfl

theorem joinedOuterRotation_comm (S : ℝ) (i : Fin 3) :
    joinedOuterRotation S (i + 1) ∘L joinedOuterRotation S i -
      joinedOuterRotation S i ∘L joinedOuterRotation S (i + 1) =
      (-S⁻¹) • joinedOuterRotation S (i + 2) := by
  refine ContinuousLinearMap.ext fun z => ?_
  have h : joinedRotation (i + 1) (joinedRotation i z.2.2) -
      joinedRotation i (joinedRotation (i + 1) z.2.2) = -joinedRotation (i + 2) z.2.2 :=
    congrArg (fun L : Space₃ →L[ℝ] Space₃ => L z.2.2) (joinedRotation_comm i)
  change joinedOuterRotation S (i + 1) (joinedOuterRotation S i z) -
    joinedOuterRotation S i (joinedOuterRotation S (i + 1) z) =
      (-S⁻¹) • joinedOuterRotation S (i + 2) z
  simp only [joinedOuterRotation_apply, map_smul, Prod.mk_sub_mk,
    sub_zero, Prod.smul_mk, smul_zero, ← smul_sub, h, smul_neg, neg_smul,
    Prod.neg_mk, neg_zero]

/-- The radial derivative on smooth functions. -/
@[expose] noncomputable def joinedSmoothRadial : Derivation ℝ Smooth Smooth :=
  joinedAffineDerivation (1, 0, 0) 0

/-- The letters: the two torus derivatives and the scaled rotations. -/
@[expose] noncomputable def joinedSmoothLetter (S : ℝ) : Fin 2 ⊕ Fin 3 → Derivation ℝ Smooth Smooth
  | Sum.inl i => joinedAffineDerivation (0, (if i = 0 then (1, 0) else (0, 1)), 0) 0
  | Sum.inr i => joinedAffineDerivation 0 (joinedOuterRotation S i)

theorem joinedSmoothRadial_letter (S : ℝ) (j : Fin 2 ⊕ Fin 3) (f : Smooth) :
    joinedSmoothRadial (joinedSmoothLetter S j f) = joinedSmoothLetter S j (joinedSmoothRadial f) := by
  rw [← sub_eq_zero]
  cases j with
  | inl i =>
    exact (joinedAffineDerivation_comm _ _ _ _ f).trans
      (joinedAffineDerivation_eq_zero (sub_self 0) (by simp) f)
  | inr i =>
    refine (joinedAffineDerivation_comm _ _ _ _ f).trans
      (joinedAffineDerivation_eq_zero ?_ (by simp) f)
    rw [joinedOuterRotation_eq_zero S i rfl]
    exact sub_self 0

theorem joinedSmoothLetter_torus (S : ℝ) (i : Fin 2) (j : Fin 2 ⊕ Fin 3) (f : Smooth) :
    joinedSmoothLetter S j (joinedSmoothLetter S (Sum.inl i) f) =
      joinedSmoothLetter S (Sum.inl i) (joinedSmoothLetter S j f) := by
  rw [← sub_eq_zero]
  cases j with
  | inl k =>
    exact (joinedAffineDerivation_comm _ _ _ _ f).trans
      (joinedAffineDerivation_eq_zero (sub_self 0) (by simp) f)
  | inr k =>
    refine (joinedAffineDerivation_comm _ _ _ _ f).trans
      (joinedAffineDerivation_eq_zero ?_ (by simp) f)
    rw [joinedOuterRotation_eq_zero S k rfl]
    exact sub_self 0

theorem joinedSmoothLetter_rotation_comm (S : ℝ) (i : Fin 3) (f : Smooth) :
    joinedSmoothLetter S (Sum.inr i) (joinedSmoothLetter S (Sum.inr (i + 1)) f) -
      joinedSmoothLetter S (Sum.inr (i + 1)) (joinedSmoothLetter S (Sum.inr i) f) =
      (-S⁻¹) • joinedSmoothLetter S (Sum.inr (i + 2)) f := by
  refine (joinedAffineDerivation_comm _ _ _ _ f).trans ?_
  rw [joinedOuterRotation_comm, map_zero, map_zero, sub_zero, joinedAffineDerivation_smul]
  rfl

/-- The rotations commute with the angular Laplacian. -/
theorem joinedSmoothLetter_casimir (S : ℝ) (j : Fin 3) (f : Smooth) :
    joinedSmoothLetter S (Sum.inr j) (∑ i : Fin 3,
        joinedSmoothLetter S (Sum.inr i) (joinedSmoothLetter S (Sum.inr i) f)) =
      ∑ i : Fin 3, joinedSmoothLetter S (Sum.inr i) (joinedSmoothLetter S (Sum.inr i)
        (joinedSmoothLetter S (Sum.inr j) f)) := by
  set X : Fin 3 → Derivation ℝ Smooth Smooth := fun i => joinedSmoothLetter S (Sum.inr i)
  have h (i : Fin 3) (g : Smooth) : X i (X (i + 1) g) - X (i + 1) (X i g) =
      (-S⁻¹) • X (i + 2) g := joinedSmoothLetter_rotation_comm S i g
  have hs (i : Fin 3) (g : Smooth) : X i (X (i + 1) g) =
      X (i + 1) (X i g) + (-S⁻¹) • X (i + 2) g := by rw [← h, add_sub_cancel]
  have h01 := hs 0
  have h12 := hs 1
  have h20 := hs 2
  simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h01 h12 h20
  change X j (∑ i, X i (X i f)) = ∑ i, X i (X i (X j f))
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, map_add, h01, h20, Derivation.map_smul]
    module
  · simp only [Fin.mk_one, Fin.isValue, map_add, h01, h12, Derivation.map_smul]
    module
  · simp only [Fin.reduceFinMk, Fin.isValue, map_add, h12, h20, Derivation.map_smul]
    module

/-- A smooth function of the radial variable. -/
@[expose] noncomputable def joinedSmoothRadialFunction (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : Smooth :=
  ⟨fun z => g z.1, mem_joinedSmoothAlgebra (hg.comp contDiff_fst)⟩

theorem joinedSmoothLetter_radialFunction (S : ℝ) (j : Fin 2 ⊕ Fin 3) (g : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) : joinedSmoothLetter S j (joinedSmoothRadialFunction g hg) = 0 := by
  have h (v z : Outer) (hv : v.1 = 0) : fderiv ℝ (fun y : Outer => g y.1) z v = 0 := by
    have h₁ : HasFDerivAt (fun y : Outer => g y.1)
        ((fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × Space₃))) z :=
      ((hg.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
    rw [h₁.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ g z.1 v.1 = 0
    rw [hv, map_zero]
  refine Subtype.ext <| funext fun z => ?_
  cases j with
  | inl i => exact h _ z (by simp)
  | inr i => exact h _ z (by simp [joinedOuterRotation_apply])

/-- Section 5.5: the calculus of the commuted equations on smooth functions, with radius `S`, time
derivative `∂_Ω = Ω · ∂_Θ`, radial coefficients `P, b, q, θ`, large perturbation `P₁` and any
average commuting with the fields. The unregularized equation is the case where `av` is the
identity. -/
@[expose] noncomputable def joinedSmoothCalculus (S : ℝ) (Ω : ℝ × ℝ) (k e : ℝ) {P b q θ : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hb : ContDiff ℝ ∞ b) (hq : ContDiff ℝ ∞ q) (hθ : ContDiff ℝ ∞ θ)
    (P₁ : Smooth) (av : Smooth →ₗ[ℝ] Smooth)
    (hdx : ∀ f, joinedSmoothRadial (av f) = av (joinedSmoothRadial f))
    (hY : ∀ j f, joinedSmoothLetter S j (av f) = av (joinedSmoothLetter S j f)) :
    JoinedOuterCalculus (Fin 2 ⊕ Fin 3) Smooth where
  dx := joinedSmoothRadial
  Y := joinedSmoothLetter S
  time := Sum.elim (fun i => if i = 0 then Ω.1 else Ω.2) fun _ => 0
  rot := Sum.elim (fun _ => 0) fun _ => 1
  av := av
  k := k
  e := e
  P := joinedSmoothRadialFunction P hP
  b := joinedSmoothRadialFunction b hb
  q := joinedSmoothRadialFunction q hq
  P₁ := P₁
  θ := joinedSmoothRadialFunction θ hθ
  dx_Y := joinedSmoothRadial_letter S
  Y_time j a := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul, sum_const_zero,
      add_zero, map_sum, Derivation.map_smul, joinedSmoothLetter_torus S _ j]
  Y_lap j a := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul, sum_const_zero,
      zero_add, one_smul]
    cases j with
    | inl i => simp only [map_sum, ← joinedSmoothLetter_torus S i]
    | inr i => exact joinedSmoothLetter_casimir S i a
  dx_av := hdx
  Y_av := hY
  Y_P j := joinedSmoothLetter_radialFunction S j P hP
  Y_b j := joinedSmoothLetter_radialFunction S j b hb
  Y_q j := joinedSmoothLetter_radialFunction S j q hq
  Y_θ j := joinedSmoothLetter_radialFunction S j θ hθ

end NLW
