module

public import NLW.Acoustic.FiniteNonlinearCauchy
public import NLW.Angular.InverseEquation
public import NLW.Cauchy.AngularAverage
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.ShiftedTorusContinuation
import NLW.Cauchy.Rotation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time and rotation derivatives on a closed time slab

Tools for the energy of (4.39) in Lemma 4.7 (Section 4.5). Functions are defined on spacetime with
an ambient spatial variable and have finitely many derivatives up to both ends of a time interval.
The three rotations are divided by the radius `J`. The sum of their squares is the round Laplacian
`Δ_y`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow

/-- The closed time slab over the whole ambient space. -/
@[expose] def outerSlowSlab (a b : ℝ) : Set (ℝ × Space) := Icc a b ×ˢ univ

/-- The infinitesimal rotation in the plane `(i, i + 1)`, as a linear map. -/
@[expose] noncomputable def outerSlowGenerator (i : Fin 3) : Space →L[ℝ] Space :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ (i + 1)) -
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (i + 1)).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- The time derivative on the slab, one sided at the ends. -/
@[expose] noncomputable def outerSlowTime (a b : ℝ) (F : ℝ × Space → ℝ) (p : ℝ × Space) : ℝ :=
  fderivWithin ℝ F (outerSlowSlab a b) p (1, 0)

/-- The rotation derivative in the plane `(i, i + 1)`, divided by `J`. -/
@[expose] noncomputable def outerSlowRotate (a b J : ℝ) (i : Fin 3) (F : ℝ × Space → ℝ)
    (p : ℝ × Space) : ℝ :=
  J⁻¹ * fderivWithin ℝ F (outerSlowSlab a b) p (0, outerSlowGenerator i p.2)

variable {a b J : ℝ} {F G : ℝ × Space → ℝ}

theorem uniqueDiffOn_outerSlowSlab (hab : a < b) : UniqueDiffOn ℝ (outerSlowSlab a b) :=
  (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ

theorem outerSlowSlab_mem_nhds {p : ℝ × Space} (hp : p.1 ∈ Ioo a b) :
    outerSlowSlab a b ∈ 𝓝 p :=
  prod_mem_nhds (Icc_mem_nhds hp.1 hp.2) univ_mem

theorem ContDiffOn.outerSlowTime {n : ℕ} (hab : a < b)
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F (outerSlowSlab a b)) :
    ContDiffOn ℝ n (outerSlowTime a b F) (outerSlowSlab a b) :=
  (hF.fderivWithin (uniqueDiffOn_outerSlowSlab hab) (by simp)).clm_apply contDiffOn_const

theorem ContDiffOn.outerSlowRotate {n : ℕ} (hab : a < b) (J : ℝ) (i : Fin 3)
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F (outerSlowSlab a b)) :
    ContDiffOn ℝ n (outerSlowRotate a b J i F) (outerSlowSlab a b) :=
  contDiffOn_const.mul ((hF.fderivWithin (uniqueDiffOn_outerSlowSlab hab) (by simp)).clm_apply
    (contDiffOn_const.prodMk ((outerSlowGenerator i).contDiff.comp contDiff_snd).contDiffOn))

/-- The time derivative at an interior time. -/
theorem hasDerivAt_outerSlowTime (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) {t : ℝ}
    (ht : t ∈ Ioo a b) (x : Space) :
    HasDerivAt (fun s => F (s, x)) (outerSlowTime a b F (t, x)) t := by
  have h := (hF (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩).hasFDerivWithinAt.hasFDerivAt
    (outerSlowSlab_mem_nhds (p := (t, x)) ht)
  exact h.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- The spatial derivative at a fixed time, including the ends. -/
theorem hasFDerivAt_outerSlow_space (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) {t : ℝ}
    (ht : t ∈ Icc a b) (x : Space) :
    HasFDerivAt (fun z => F (t, z)) ((fderivWithin ℝ F (outerSlowSlab a b) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ Space)) x := by
  have h := (hF (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hg : HasFDerivWithinAt (fun z : Space => (t, z)) (ContinuousLinearMap.inr ℝ ℝ Space)
      univ x := (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
  rw [← hasFDerivWithinAt_univ]
  exact h.comp x hg fun z _ => ⟨ht, mem_univ _⟩

/-- The rotation derivative is the derivative of the restriction to the
sphere along the tangential flow. -/
theorem hasDerivAt_outerSlowRotate_flow (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) {t : ℝ}
    (ht : t ∈ Icc a b) (i : Fin 3) (s : ℝ) (x : X) :
    HasDerivAt (fun r => F (t, ((flow J (.inr i) r x).2 : Space)))
      (outerSlowRotate a b J i F (t, ((flow J (.inr i) s x).2 : Space))) s := by
  have hs : HasDerivAt (fun r : ℝ => J⁻¹ * r) J⁻¹ s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul J⁻¹
  have hr := (hasDerivAt_rot_plane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * s)
    (x.2 : Space)).scomp s hs
  have h := (hasFDerivAt_outerSlow_space hF ht _).comp_hasDerivAt s hr
  refine h.congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, smul_eq_mul]
  rfl

theorem outerSlow_flow_inl (i : Fin 2) (s : ℝ) (x : X) :
    ((flow J (.inl i) s x).2 : Space) = x.2 := by
  rfl

private theorem sphereAngularDerivative_slab (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) {t : ℝ}
    (ht : t ∈ Icc a b) {i j : Fin 3} (hij : i ≠ j) (y : UnitSphere) :
    sphereAngularDerivative i j (fun z => F (t, (z : Space))) y =
      fderivWithin ℝ F (outerSlowSlab a b) (t, (y : Space)) (0, (y : Space) i •
        EuclideanSpace.basisFun (Fin 3) ℝ j - (y : Space) j • EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rw [sphereAngularDerivative, dite_eq_left hij]
  have hr := hasDerivAt_rot_plane i j hij 0 (y : Space)
  have h := (hasFDerivAt_outerSlow_space hF ht _).comp_hasDerivAt (0 : ℝ) hr
  rw [rot_plane_zero_apply] at h
  exact h.deriv

/-- The intrinsic rotation derivative of the restriction to the sphere. -/
theorem sphereAngularDerivative_outerSlow (hJ : J ≠ 0)
    (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) {t : ℝ}
    (ht : t ∈ Icc a b) (i : Fin 3) (y : UnitSphere) :
    sphereAngularDerivative i (i + 1) (fun z => F (t, (z : Space))) y =
      J * outerSlowRotate a b J i F (t, (y : Space)) := by
  rw [sphereAngularDerivative_slab hF ht (ne_fin_three_succ i), outerSlowRotate, ← mul_assoc,
    mul_inv_cancel₀ hJ, one_mul]
  rfl

private theorem sphereAngularDerivative_swap (hJ : J ≠ 0)
    (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) {t : ℝ}
    (ht : t ∈ Icc a b) (i : Fin 3) (y : UnitSphere) :
    sphereAngularDerivative (i + 1) i (fun z => F (t, (z : Space))) y =
      -J * outerSlowRotate a b J i F (t, (y : Space)) := by
  rw [neg_mul, ← sphereAngularDerivative_outerSlow hJ hF ht i y,
    sphereAngularDerivative_slab hF ht (ne_fin_three_succ i),
    sphereAngularDerivative_slab hF ht (ne_fin_three_succ i).symm, ← map_neg, Prod.neg_mk, neg_zero,
    neg_sub]

/-- The round Laplacian of radius `J` is the sum of the squares of the three
divided rotations. -/
theorem sphereLaplacian_outerSlow (hab : a < b) (hJ : J ≠ 0)
    (hF : ContDiffOn ℝ 2 F (outerSlowSlab a b)) {t : ℝ} (ht : t ∈ Icc a b) (y : UnitSphere) :
    (J ^ 2)⁻¹ * sphereLaplacian (fun z => F (t, (z : Space))) y =
      ∑ i : Fin 3, outerSlowRotate a b J i (outerSlowRotate a b J i F) (t, (y : Space)) := by
  have hF₁ : DifferentiableOn ℝ F (outerSlowSlab a b) := hF.differentiableOn (by norm_num)
  have hR (i : Fin 3) : DifferentiableOn ℝ (outerSlowRotate a b J i F) (outerSlowSlab a b) :=
    (ContDiffOn.outerSlowRotate (n := 1) hab J i (by simpa using hF)).differentiableOn (by simp)
  have hcR (c : ℝ) (i : Fin 3) : DifferentiableOn ℝ (fun p => c * outerSlowRotate a b J i F p)
      (outerSlowSlab a b) := (hR i).const_mul c
  have hconst (c : ℝ) (i : Fin 3) : outerSlowRotate a b J i
      (fun p => c * outerSlowRotate a b J i F p) (t, (y : Space)) =
        c * outerSlowRotate a b J i (outerSlowRotate a b J i F) (t, (y : Space)) := by
    have hd := (((hR i) (t, (y : Space)) ⟨ht, mem_univ _⟩).hasFDerivWithinAt.const_mul
      c).fderivWithin ((uniqueDiffOn_outerSlowSlab hab) (t, (y : Space)) ⟨ht, mem_univ _⟩)
    rw [outerSlowRotate, hd, outerSlowRotate]
    simp only [smul_apply, smul_eq_mul]
    ring
  have h₁ (i : Fin 3) : sphereAngularDerivative i (i + 1)
      (sphereAngularDerivative i (i + 1) (fun z => F (t, (z : Space)))) y =
        J ^ 2 * outerSlowRotate a b J i (outerSlowRotate a b J i F) (t, (y : Space)) := by
    rw [funext (sphereAngularDerivative_outerSlow hJ hF₁ ht i),
      sphereAngularDerivative_outerSlow (F := fun p => J * outerSlowRotate a b J i F p) hJ
        (hcR J i) ht i y, hconst]
    ring
  have h₂ (i : Fin 3) : sphereAngularDerivative (i + 1) i
      (sphereAngularDerivative (i + 1) i (fun z => F (t, (z : Space)))) y =
        J ^ 2 * outerSlowRotate a b J i (outerSlowRotate a b J i F) (t, (y : Space)) := by
    rw [funext (sphereAngularDerivative_swap hJ hF₁ ht i),
      sphereAngularDerivative_swap (F := fun p => -J * outerSlowRotate a b J i F p) hJ
        (hcR (-J) i) ht i y, hconst]
    ring
  have h₃ (i : Fin 3) (u : UnitSphere → ℝ) (z : UnitSphere) : sphereAngularDerivative i i u z = 0 := by
    rw [sphereAngularDerivative, dite_eq_right (not_not.mpr rfl)]
  have e₁ : (1 : Fin 3) + 1 = 2 := rfl
  have e₂ : (2 : Fin 3) + 1 = 0 := rfl
  have a₀ := h₁ 0
  have a₁ := h₁ 1
  have a₂ := h₁ 2
  have b₀ := h₂ 0
  have b₁ := h₂ 1
  have b₂ := h₂ 2
  simp only [zero_add, e₁, e₂] at a₀ a₁ a₂ b₀ b₁ b₂
  rw [sphereLaplacian]
  simp only [Fin.sum_univ_three, h₃, a₀, a₁, a₂, b₀, b₁, b₂]
  field_simp
  ring

/-- The time derivative commutes with the rotations at interior times. -/
theorem outerSlowTime_rotate (hF : ContDiffOn ℝ 2 F (outerSlowSlab a b)) {p : ℝ × Space}
    (hp : p.1 ∈ Ioo a b) (i : Fin 3) :
    outerSlowTime a b (outerSlowRotate a b J i F) p =
      outerSlowRotate a b J i (outerSlowTime a b F) p := by
  have hS := outerSlowSlab_mem_nhds (a := a) (b := b) hp
  have hF' : ContDiffAt ℝ 2 F p := hF.contDiffAt hS
  have hev : fderivWithin ℝ F (outerSlowSlab a b) =ᶠ[𝓝 p] fderiv ℝ F := by
    have hO : {q : ℝ × Space | q.1 ∈ Ioo a b} ∈ 𝓝 p :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds hp
    filter_upwards [hO] with q hq
    exact fderivWithin_of_mem_nhds (outerSlowSlab_mem_nhds hq)
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    ((hF'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hsymm := hF'.isSymmSndFDerivAt (by simp)
  let Z : ℝ × Space →L[ℝ] ℝ × Space :=
    (ContinuousLinearMap.inr ℝ ℝ Space).comp ((outerSlowGenerator i).comp
      (ContinuousLinearMap.snd ℝ ℝ Space))
  have hrot : HasFDerivAt (outerSlowRotate a b J i F)
      (J⁻¹ • ((fderiv ℝ F p).comp Z + (fderiv ℝ (fderiv ℝ F) p).flip (Z p))) p := by
    have h := (hd.clm_apply Z.hasFDerivAt).const_mul J⁻¹
    refine h.congr_of_eventuallyEq (hev.mono fun q hq => ?_)
    change J⁻¹ * fderivWithin ℝ F (outerSlowSlab a b) q (Z q) = J⁻¹ * fderiv ℝ F q (Z q)
    rw [hq]
  have htime : HasFDerivAt (outerSlowTime a b F)
      ((fderiv ℝ (fderiv ℝ F) p).flip (1, 0)) p := by
    have h := hd.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × Space) p)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h.congr_of_eventuallyEq (hev.mono fun q hq => congrArg (fun D => D (1, 0)) hq)
  have hZ : Z (1, 0) = 0 := by
    change ((0 : ℝ), outerSlowGenerator i 0) = 0
    rw [map_zero]
    rfl
  rw [outerSlowTime, outerSlowRotate, hrot.hasFDerivWithinAt.fderivWithin
      ((uniqueDiffOn_outerSlowSlab (hp.1.trans hp.2)) p ⟨Ioo_subset_Icc_self hp, mem_univ _⟩),
    htime.hasFDerivWithinAt.fderivWithin
      ((uniqueDiffOn_outerSlowSlab (hp.1.trans hp.2)) p ⟨Ioo_subset_Icc_self hp, mem_univ _⟩)]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, hZ, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    smul_eq_mul]
  exact congrArg (J⁻¹ * ·) (hsymm (1, 0) (Z p))

end NLW
