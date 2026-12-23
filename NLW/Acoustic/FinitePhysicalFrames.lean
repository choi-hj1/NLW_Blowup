module

public import NLW.Acoustic.FiniteNonlinearGluing
public import NLW.Acoustic.FiniteNonlinearPatch
public import NLW.Acoustic.ShiftedOuterSystemRealization
import all NLW.Acoustic.FiniteFrameCovariance
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Physical frame data on spherical caps

A fixed vector perpendicular to the pole gives a smooth frame on the
positive hemisphere. The overlap maps are the tangent blocks of changes
between ambient orthonormal bases.
-/

public section

namespace NLW

noncomputable section

open Finset Matrix Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem capPole_norm (p : UnitSphere) : ‖(p : Space)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.property

/-- A fixed unit anchor in the tangent plane at the pole. -/
def acousticCapAnchor (pole : UnitSphere) : Space :=
  letI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (show (pole : Space) ≠ 0 from norm_ne_zero_iff.mp (by simp [capPole_norm pole]))
  (b 0 : Space)

private theorem acousticCapAnchor_inner (pole : UnitSphere) :
    ⟪(pole : Space), acousticCapAnchor pole⟫_ℝ = 0 := by
  let _ : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (show (pole : Space) ≠ 0 from norm_ne_zero_iff.mp (by simp [capPole_norm pole]))
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_singleton (pole : Space))) (b 0).property

private theorem acousticCapAnchor_norm (pole : UnitSphere) : ‖acousticCapAnchor pole‖ = 1 := by
  let _ : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (show (pole : Space) ≠ 0 from norm_ne_zero_iff.mp (by simp [capPole_norm pole]))
  change ‖b 0‖ = 1
  exact b.orthonormal.norm_eq_one _

private def acousticAnchorProjection (pole : UnitSphere) (y : Space) : Space :=
  acousticCapAnchor pole - (⟪y, acousticCapAnchor pole⟫_ℝ / ‖y‖ ^ 2) • y

private theorem acousticAnchorProjection_ne_zero (pole : UnitSphere) {y : Space}
    (hy : 0 < ⟪(pole : Space), y⟫_ℝ) : acousticAnchorProjection pole y ≠ 0 := by
  intro h
  have hproj := sub_eq_zero.mp h
  let c := ⟪y, acousticCapAnchor pole⟫_ℝ / ‖y‖ ^ 2
  have hc : c = 0 := by
    have hz := congrArg (fun x : Space => ⟪(pole : Space), x⟫_ℝ) hproj
    simp only [acousticCapAnchor_inner, real_inner_smul_right] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_right hy.ne'
  have ha : acousticCapAnchor pole = 0 := by
    change acousticCapAnchor pole = c • y at hproj
    simpa [hc] using hproj
  have hn := acousticCapAnchor_norm pole
  rw [ha, norm_zero] at hn
  exact zero_ne_one hn

private def euclideanCross (x y : Space) : Space :=
  WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private theorem euclideanCross_inner_left (x y : Space) : ⟪x, euclideanCross x y⟫_ℝ = 0 := by
  simp [euclideanCross, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
  ring

private theorem euclideanCross_inner_right (x y : Space) : ⟪y, euclideanCross x y⟫_ℝ = 0 := by
  simp [euclideanCross, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
  ring

private theorem euclideanCross_inner_self (x y : Space) :
    ⟪euclideanCross x y, euclideanCross x y⟫_ℝ =
      ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ ^ 2 := by
  simp only [euclideanCross, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem euclideanCross_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {x y : E → Space} {U : Set E} (hx : ContDiffOn ℝ n x U)
    (hy : ContDiffOn ℝ n y U) : ContDiffOn ℝ n (fun p => euclideanCross (x p) (y p)) U := by
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp_contDiffOn)
  apply contDiffOn_pi.2
  intro i
  have hx' (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hx
  have hy' (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hy
  fin_cases i
  · exact ((hx' 1).mul (hy' 2)).sub ((hx' 2).mul (hy' 1))
  · exact ((hx' 2).mul (hy' 0)).sub ((hx' 0).mul (hy' 2))
  · exact ((hx' 0).mul (hy' 1)).sub ((hx' 1).mul (hy' 0))

/-- Tangent frame fields extended to the ambient open hemisphere. -/
def acousticCapFrame (pole : UnitSphere) (y : Space) : Fin 2 → Space :=
  let w := acousticAnchorProjection pole y
  let e := ‖w‖⁻¹ • w
  ![e, euclideanCross y e]

theorem contDiffOn_acousticCapFrame (pole : UnitSphere) (r : ℝ) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => acousticCapFrame pole y i) (acousticSphericalCap pole r) := by
  let U := acousticSphericalCap pole r
  have hproj : ContDiffOn ℝ ∞ (acousticAnchorProjection pole) U := by
    apply contDiffOn_const.sub
    have hnorm : ContDiffOn ℝ ∞ (fun y : Space => ‖y‖ ^ 2) U := contDiffOn_id.norm_sq ℝ
    have hn (y : Space) (hy : y ∈ U) : ‖y‖ ^ 2 ≠ 0 := by
      have hz : y ≠ 0 := by
        rintro rfl
        exact (lt_irrefl (0 : ℝ)) (by simpa using (show 0 < ⟪(pole : Space), (0 : Space)⟫_ℝ from hy.1))
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    exact ((contDiffOn_id.inner ℝ contDiffOn_const).div hnorm hn).smul contDiffOn_id
  have he : ContDiffOn ℝ ∞
      (fun y => ‖acousticAnchorProjection pole y‖⁻¹ • acousticAnchorProjection pole y) U := by
    have hn (y : Space) (hy : y ∈ U) := acousticAnchorProjection_ne_zero pole hy.1
    exact ((hproj.norm ℝ hn).inv (fun y hy => norm_ne_zero_iff.mpr (hn y hy))).smul hproj
  fin_cases i
  · exact he
  · exact euclideanCross_contDiff contDiffOn_id he

/-- The normal and the two cap fields are an orthonormal triple on the unit sphere. -/
theorem acousticCapFrame_orthonormal (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) :
    Orthonormal ℝ (Fin.cases (y : Space) (acousticCapFrame pole y)) := by
  let w := acousticAnchorProjection pole y
  let e : Space := ‖w‖⁻¹ • w
  have hw : w ≠ 0 := acousticAnchorProjection_ne_zero pole hy.1
  have hne : ‖e‖ = 1 := by
    rw [show ‖e‖ = ‖‖w‖⁻¹‖ * ‖w‖ from norm_smul _ _, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hye : ⟪(y : Space), e⟫_ℝ = 0 := by
    simp [e, w, acousticAnchorProjection, inner_sub_right, real_inner_smul_right]
  have hyc := euclideanCross_inner_left (y : Space) e
  have hec := euclideanCross_inner_right (y : Space) e
  have hcc := euclideanCross_inner_self (y : Space) e
  have hcc' : ⟪euclideanCross (y : Space) e, euclideanCross (y : Space) e⟫_ℝ = 1 := by
    rw [hcc]
    simp [hne, hye]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact hcc'
    | exact hye
    | exact hyc
    | exact hec
    | exact (real_inner_comm _ _).trans hye
    | exact (real_inner_comm _ _).trans hyc
    | exact (real_inner_comm _ _).trans hec
    | change ⟪(y : Space), (y : Space)⟫_ℝ = 1
      simp
    | change ⟪e, e⟫_ℝ = 1
      simp [hne]

/-- The radial vector and the cap frame as an ambient orthonormal basis. -/
def acousticCapBasis (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) : OrthonormalBasis (Fin 3) ℝ Space :=
  let hon := acousticCapFrame_orthonormal pole y hy
  OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Space])).ge

theorem acousticCapBasis_apply (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (i : Fin 3) :
    acousticCapBasis pole y hy i = Fin.cases (y : Space) (acousticCapFrame pole y) i :=
  congrFun (OrthonormalBasis.coe_mk (acousticCapFrame_orthonormal pole y hy) _) i

/-- The local frame coefficients in the three global rotation directions. -/
def acousticCapRotationCoordinates (pole : UnitSphere) (y : Space) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j => ⟪acousticOuterRotationVector y j, acousticCapFrame pole y i⟫_ℝ

theorem acousticCapRotationCoordinates_resolve (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (J : ℝ) (i : Fin 2) :
    (∑ j, acousticCapRotationCoordinates pole y i j •
      (J⁻¹ • acousticOuterRotationVector (y : Space) j)) = J⁻¹ • acousticCapFrame pole y i := by
  let b := acousticCapBasis pole y hy
  have hb : b 0 = (y : Space) := acousticCapBasis_apply pole y hy 0
  simpa only [acousticCapRotationCoordinates, acousticOuterRotationCoordinates,
    b, acousticCapBasis_apply, Fin.cases_succ] using
    (acoustic_outer_rotation_coordinates_eq hb J i)

/-- The coefficients expanding the frame at pole `p` in the frame at pole `q`. -/
def acousticCapFrameTransition (p q : UnitSphere) (y : Space) : Mat₂ :=
  Matrix.of fun i j => ⟪acousticCapFrame q y j, acousticCapFrame p y i⟫_ℝ

theorem contDiffOn_acousticCapFrameTransition (p q : UnitSphere) (r s : ℝ) :
    ContDiffOn ℝ ∞ (fun y => fun i j => acousticCapFrameTransition p q y i j)
      (acousticSphericalCap p r ∩ acousticSphericalCap q s) := by
  apply contDiffOn_pi.2
  intro i
  apply contDiffOn_pi.2
  intro j
  exact ((contDiffOn_acousticCapFrame q s j).mono inter_subset_right).inner ℝ
    ((contDiffOn_acousticCapFrame p r i).mono inter_subset_left)

theorem acousticCapFrameTransition_sum (p q y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s) (i : Fin 2) :
    (∑ j, acousticCapFrameTransition p q y i j • acousticCapFrame q y j) =
      acousticCapFrame p y i := by
  let b := acousticCapBasis q y hq
  have ht := (acousticCapFrame_orthonormal p y hp).inner_eq_zero (Fin.succ_ne_zero i).symm
  have h := b.sum_repr' (acousticCapFrame p y i)
  rw [Fin.sum_univ_succ] at h
  simp only [b, acousticCapBasis_apply, Fin.cases_zero, Fin.cases_succ] at h
  rw [show ⟪(y : Space), acousticCapFrame p y i⟫_ℝ = 0 from ht, zero_smul, zero_add] at h
  exact h

theorem acousticCapFrameTransition_orthogonal (p q y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s) :
    (acousticCapFrameTransition p q y)ᵀ * acousticCapFrameTransition p q y = 1 := by
  let b := acousticCapBasis p y hp
  ext i j
  have hi := (acousticCapFrame_orthonormal q y hq).inner_eq_zero (Fin.succ_ne_zero i).symm
  have h := b.sum_inner_mul_inner (acousticCapFrame q y i) (acousticCapFrame q y j)
  rw [Fin.sum_univ_succ] at h
  simp only [b, acousticCapBasis_apply, Fin.cases_zero, Fin.cases_succ] at h
  have hi' : ⟪acousticCapFrame q y i, (y : Space)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans hi
  rw [hi', zero_mul, zero_add] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, acousticCapFrameTransition, Matrix.of_apply,
    Matrix.one_apply]
  have hj := orthonormal_iff_ite.mp (acousticCapFrame_orthonormal q y hq) i.succ j.succ
  simpa only [Fin.cases_succ, Fin.succ_inj, real_inner_comm (acousticCapFrame p y _) (acousticCapFrame q y j)]
    using h.trans hj

theorem acousticCapRotationCoordinates_transition (p q y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s) :
    acousticCapRotationCoordinates p y =
      acousticCapFrameTransition p q y * acousticCapRotationCoordinates q y := by
  ext i j
  nth_rw 1 [acousticCapRotationCoordinates, Matrix.of_apply, ← acousticCapFrameTransition_sum p q y hp hq i]
  simp only [inner_sum, real_inner_smul_right, Matrix.mul_apply, acousticCapRotationCoordinates, Matrix.of_apply]

/-- The first two physical derivative slots are frame independent. -/
abbrev AcousticPhysicalDirection := (ℝ × ℝ) × Space

/-- The ordered radial, clock and angular directions of a cap. -/
@[expose] def acousticCapPhysicalDirections (pole : UnitSphere) (y : Space) :
    Fin 4 → AcousticPhysicalDirection :=
  Fin.cases ((1, 0), 0) (Fin.cases ((0, 1), 0) (fun i => ((0, 0), acousticCapFrame pole y i)))

@[simp] theorem acousticCapPhysicalDirections_radial (pole : UnitSphere) (y : Space) :
    acousticCapPhysicalDirections pole y 0 = ((1, 0), 0) := rfl

@[simp] theorem acousticCapPhysicalDirections_clock (pole : UnitSphere) (y : Space) :
    acousticCapPhysicalDirections pole y 1 = ((0, 1), 0) := rfl

@[simp] theorem acousticCapPhysicalDirections_angular (pole : UnitSphere) (y : Space) (i : Fin 2) :
    acousticCapPhysicalDirections pole y i.succ.succ = ((0, 0), acousticCapFrame pole y i) := rfl

theorem acousticCapPhysicalDirections_transition (p q y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s) (i : Fin 4) :
    (∑ j, acousticOuterFrameAction (acousticCapFrameTransition p q y) i j •
      acousticCapPhysicalDirections q y j) = acousticCapPhysicalDirections p y i := by
  have h := acousticCapFrameTransition_sum p q y hp hq
  have h₂ (p : UnitSphere) : acousticCapPhysicalDirections p y 2 = ((0, 0), acousticCapFrame p y 0) := rfl
  have h₃ (p : UnitSphere) : acousticCapPhysicalDirections p y 3 = ((0, 0), acousticCapFrame p y 1) := rfl
  fin_cases i
  · simp [Fin.sum_univ_four, acousticOuterFrameAction]
  · simp [Fin.sum_univ_four, acousticOuterFrameAction]
  · simp [Fin.sum_univ_four, acousticOuterFrameAction, h₂, h₃, Prod.smul_mk, Prod.mk_add_mk]
    simpa only [Fin.sum_univ_two] using h 0
  · simp [Fin.sum_univ_four, acousticOuterFrameAction, h₂, h₃, Prod.smul_mk, Prod.mk_add_mk]
    simpa only [Fin.sum_univ_two] using h 1

/-- Evaluating a covariant two-tensor on the physical derivative directions
commutes with change of the cap frame. -/
theorem acousticCapTensor_transition (p q y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s)
    (A : AcousticPhysicalDirection →L[ℝ] AcousticPhysicalDirection →L[ℝ] ℝ) :
    let Q := acousticOuterFrameAction (acousticCapFrameTransition p q y)
    Matrix.of (fun i j => A (acousticCapPhysicalDirections p y i) (acousticCapPhysicalDirections p y j)) =
      Q * Matrix.of (fun i j => A (acousticCapPhysicalDirections q y i) (acousticCapPhysicalDirections q y j)) * Qᵀ := by
  intro Q
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← acousticCapPhysicalDirections_transition p q y hp hq i,
    ← acousticCapPhysicalDirections_transition p q y hp hq j]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Global coefficient derivatives, evaluated in the two physical slots
of the covariant connection column. -/
def acousticPhysicalConnectionTensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → AcousticPhysicalDirection →L[ℝ] ℝ) (x : E)
    (V : AcousticPhysicalDirection →L[ℝ] E) :
    AcousticPhysicalDirection →L[ℝ] AcousticPhysicalDirection →L[ℝ] ℝ :=
  (fderiv ℝ F x).comp V

/-- The projected frame derivative is exactly the correction in the five
section columns. The part of the ambient derivative normal to the sphere
is in the kernel of the physical section coefficient. -/
theorem acousticPhysicalConnectionTensor_eq_sectionCorrection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {y : UnitSphere} {pole : UnitSphere} {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r)
    {F : E → AcousticPhysicalDirection →L[ℝ] ℝ} (hF : DifferentiableAt ℝ F x)
    {e : Fin 4 → E → AcousticPhysicalDirection} (he : ∀ i, DifferentiableAt ℝ (e i) x)
    (hev : ∀ i, e i x = acousticCapPhysicalDirections pole y i)
    (hder : ∀ j u, (fderiv ℝ (e j) x u).1 = 0)
    (hFn : F x ((0, 0), (y : Space)) = 0)
    (V : AcousticPhysicalDirection →L[ℝ] E) (i j : Fin 4) :
    let v := V (e i x)
    let w := fderiv ℝ (e j) x v
    fderiv ℝ (fun z => F z (e j z)) x v -
      ∑ k : Fin 2, ⟪acousticCapFrame pole y k, w.2⟫_ℝ * F x (e k.succ.succ x) =
      acousticPhysicalConnectionTensor F x V (e i x) (e j x) := by
  intro v w
  rw [(hF.hasFDerivAt.clm_apply (he j).hasFDerivAt).fderiv]
  change F x w + fderiv ℝ F x v (e j x) - _ = fderiv ℝ F x v (e j x)
  have hw : w = ((0, 0), w.2) := Prod.ext (hder j v) rfl
  let b := acousticCapBasis pole y hy
  have hexpand := b.sum_repr' w.2
  rw [Fin.sum_univ_succ] at hexpand
  simp only [b, acousticCapBasis_apply, Fin.cases_zero, Fin.cases_succ] at hexpand
  let L : Space →L[ℝ] AcousticPhysicalDirection :=
    (0 : Space →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.id ℝ Space)
  have hL := congrArg (fun d => F x (L d)) hexpand
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at hL
  change ⟪(y : Space), w.2⟫_ℝ * F x ((0, 0), (y : Space)) +
    (∑ k : Fin 2, ⟪acousticCapFrame pole y k, w.2⟫_ℝ * F x ((0, 0), acousticCapFrame pole y k)) =
      F x ((0, 0), w.2) at hL
  rw [hFn, mul_zero, zero_add, ← hw] at hL
  simp only [hev, acousticCapPhysicalDirections_angular]
  rw [hL]
  ring

/-- The four tangential columns before subtracting height shear. -/
def acousticPhysicalTangentialColumns (ε : ℝ) (y : Space) :
    Fin 4 → AcousticPhysicalDirection →L[ℝ] ℝ :=
  let angle := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space)
  let space := ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space
  Fin.cases (ε⁻¹ • angle)
    (fun k => ε⁻¹ • ((innerSL ℝ (acousticOuterRotationVector y k)).comp space))

/-- Frame-free fixed-height section coefficients. Their angular restriction
uses the three global rotations with the physical inverse-radius scale. -/
def acousticPhysicalSignedColumns (mode : FiniteGraphNormalization)
    (ε speed : ℝ) (shear : Fin 4 → ℝ) (y : Space) :
    Fin 5 → AcousticPhysicalDirection →L[ℝ] ℝ :=
  let W := acousticPhysicalTangentialColumns ε y
  let radial := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space)
  Fin.cases ((mode.heightRate ε speed)⁻¹ • (radial - ∑ k, shear k • W k)) W

theorem acousticPhysicalSignedColumns_cap (mode : FiniteGraphNormalization)
    (ε speed : ℝ) (shear : Fin 4 → ℝ) (pole : UnitSphere) (y : Space) :
    Matrix.of (fun i j =>
      acousticPhysicalSignedColumns mode ε speed shear y j (acousticCapPhysicalDirections pole y i)) =
      acousticOuterSignedFrame mode ε speed shear (ε⁻¹ • acousticCapRotationCoordinates pole y) := by
  let W := acousticPhysicalTangentialColumns ε y
  let W' := Matrix.of (Fin.cases (ε⁻¹ • finiteGraphE0)
    (fun i => Fin.cases 0 ((ε⁻¹ • acousticCapRotationCoordinates pole y) i)))
  have hrad (k : Fin 4) : W k (acousticCapPhysicalDirections pole y 0) = 0 := by
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [W, acousticPhysicalTangentialColumns]
    · simp [W, acousticPhysicalTangentialColumns]
  have hcol (i : Fin 3) (k : Fin 4) :
      W k (acousticCapPhysicalDirections pole y i.succ) = W' i k := by
    refine Fin.cases ?_ (fun l => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) k
      · simp [W, W', acousticPhysicalTangentialColumns, finiteGraphE0]
      · simp [W, W', acousticPhysicalTangentialColumns, finiteGraphE0,
          Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun j => ?_) k
      · simp [W, W', acousticPhysicalTangentialColumns]
      · rw [acousticCapPhysicalDirections_angular]
        rfl
  ext i j
  change acousticPhysicalSignedColumns mode ε speed shear y j (acousticCapPhysicalDirections pole y i) =
    acousticOuterSectionFrame (mode.heightRate ε speed) shear W' i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · change (mode.heightRate ε speed)⁻¹ *
        (1 - ∑ k, shear k * W k (acousticCapPhysicalDirections pole y 0)) =
          (mode.heightRate ε speed)⁻¹
      simp only [hrad, mul_zero, Finset.sum_const_zero, sub_zero, mul_one]
    · exact hrad j
  · refine Fin.cases ?_ (fun j => ?_) j
    · have h₀ : (acousticCapPhysicalDirections pole y i.succ).1.1 = 0 := by
        fin_cases i <;> rfl
      simp [acousticPhysicalSignedColumns, acousticOuterSectionFrame, h₀, W, ← hcol,
        dotProduct, div_eq_mul_inv, mul_comm]
    · exact hcol i j

theorem acousticPhysicalSignedColumns_normal (mode : FiniteGraphNormalization)
    (ε speed : ℝ) (shear : Fin 4 → ℝ) (y : Space) (b : Fin 5) :
    acousticPhysicalSignedColumns mode ε speed shear y b ((0, 0), y) = 0 := by
  have hrot (j : Fin 3) : ⟪acousticOuterRotationVector y j, y⟫_ℝ = 0 := by
    simp [acousticOuterRotationVector, inner_sub_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left]
    ring
  have htan (k : Fin 4) : acousticPhysicalTangentialColumns ε y k ((0, 0), y) = 0 := by
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [acousticPhysicalTangentialColumns]
    · simp [acousticPhysicalTangentialColumns, hrot]
  refine Fin.cases ?_ (fun j => htan j) b
  simp [acousticPhysicalSignedColumns, htan]

/-- The geometric data that do not depend on the two angular frame vectors. -/
structure AcousticPhysicalBackgroundPoint where
  speed : ℝ
  height : ℝ
  shear : Fin 4 → ℝ
  weightGrad : Fin 4 → ℝ
  weightTime : ℝ
  undoShift : ℝ
  prevDifferential : AcousticPhysicalDirection →L[ℝ] ℝ
  prevHessian : AcousticPhysicalDirection →L[ℝ] AcousticPhysicalDirection →L[ℝ] ℝ
  connection : Fin 5 → AcousticPhysicalDirection →L[ℝ] AcousticPhysicalDirection →L[ℝ] ℝ

/-- The differential in the four physical directions, with the radial
normalization used by the scaled scalar jet. -/
def acousticCapComparisonFirst (pole : UnitSphere) (y : Space)
    (D : AcousticPhysicalDirection →L[ℝ] ℝ) : AcousticOuterFirstJet :=
  let e := acousticCapPhysicalDirections pole y
  (2 * D (e 0), D (e 1), D (e 2), D (e 3))

local notation "Mat₄" => Matrix (Fin 4) (Fin 4) ℝ

private def acousticComparisonSecondEntries (A : Mat₄) : AcousticOuterSecondJet :=
  ![2 * A 0 0, 2 * A 1 0, A 1 1, A 0 2, A 0 3, A 1 2, A 1 3, A 2 2, A 2 3, A 3 3]

private theorem acousticComparisonSecondEntries_transition (Q : Mat₂) (A : Mat₄)
    (hA : A 3 2 = A 2 3) :
    acousticComparisonSecondEntries (acousticOuterFrameAction Q * A * (acousticOuterFrameAction Q)ᵀ) =
      acousticOuterSecondChangeFrame Q (acousticComparisonSecondEntries A) := by
  funext k
  fin_cases k <;>
    simp [acousticComparisonSecondEntries, acousticOuterSecondChangeFrame, acousticOuterSecond,
      acousticOuterJet, ScaledAcousticJet.changeAngularFrame, acousticOuterFrameAction,
      Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, Matrix.cons_val, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two, hA] <;> ring

/-- The ten retained Hessian entries in the order used by the scalar jet. -/
def acousticCapComparisonSecond (pole : UnitSphere) (y : Space)
    (H : AcousticPhysicalDirection →L[ℝ] AcousticPhysicalDirection →L[ℝ] ℝ) : AcousticOuterSecondJet :=
  let e := acousticCapPhysicalDirections pole y
  acousticComparisonSecondEntries (Matrix.of fun i j => H (e i) (e j))

/-- Read a common tensor background in one of the cap frames. -/
def acousticCapBackground (p : UnitSphere) (y : Space) (B : AcousticPhysicalBackgroundPoint) :
    FiniteAcousticBackground :=
  ((((B.speed, B.height), (B.shear, acousticCapRotationCoordinates p y)),
    ((B.weightGrad, B.weightTime), ((fun i j b =>
      B.connection b (acousticCapPhysicalDirections p y i) (acousticCapPhysicalDirections p y j)), y))),
    ((acousticCapComparisonFirst p y B.prevDifferential,
      acousticCapComparisonSecond p y B.prevHessian), B.undoShift))

private theorem acousticCapComparisonFirst_transition (p q y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s)
    (D : AcousticPhysicalDirection →L[ℝ] ℝ) :
    acousticCapComparisonFirst p y D =
      acousticOuterFirstChangeFrame (acousticCapFrameTransition p q y) (acousticCapComparisonFirst q y D) := by
  let ep := acousticCapPhysicalDirections p y
  let eq := acousticCapPhysicalDirections q y
  let Q := acousticCapFrameTransition p q y
  have h (i : Fin 4) := congrArg D (acousticCapPhysicalDirections_transition p q y hp hq i)
  have h₂ : D (ep 2) = Q 0 0 * D (eq 2) + Q 0 1 * D (eq 3) := by
    simpa [ep, eq, Q, acousticOuterFrameAction, Fin.sum_univ_four] using (h 2).symm
  have h₃ : D (ep 3) = Q 1 0 * D (eq 2) + Q 1 1 * D (eq 3) := by
    simpa [ep, eq, Q, acousticOuterFrameAction, Fin.sum_univ_four] using (h 3).symm
  rw [acousticOuterFirstChangeFrame_apply]
  change (2 * D (ep 0), D (ep 1), D (ep 2), D (ep 3)) =
    (2 * D (eq 0), D (eq 1), (Q *ᵥ ![D (eq 2), D (eq 3)]) 0, (Q *ᵥ ![D (eq 2), D (eq 3)]) 1)
  rw [h₂, h₃]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ep, eq, acousticCapPhysicalDirections_radial, acousticCapPhysicalDirections_clock]

private theorem acousticCapComparisonSecond_transition (p q y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s)
    (H : AcousticPhysicalDirection →L[ℝ] AcousticPhysicalDirection →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) :
    acousticCapComparisonSecond p y H =
      acousticOuterSecondChangeFrame (acousticCapFrameTransition p q y) (acousticCapComparisonSecond q y H) := by
  simp only [acousticCapComparisonSecond]
  rw [acousticCapTensor_transition p q y hp hq H]
  exact acousticComparisonSecondEntries_transition _ _ (hH _ _)

/-- All frame-dependent coefficient arguments transform together, including
each covariant connection column and both comparison jets. -/
theorem acousticCapBackground_transition (p q y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s)
    (B : AcousticPhysicalBackgroundPoint) (hB : ∀ u v, B.prevHessian u v = B.prevHessian v u)
    (z : Fin 6 → ℝ) :
    (acousticCapBackground p y B, z) =
      finiteAcousticPointChangeFrame (acousticCapFrameTransition p q y) (acousticCapBackground q y B, z) := by
  have hΓ : (fun i j b => B.connection b (acousticCapPhysicalDirections p y i)
      (acousticCapPhysicalDirections p y j)) =
      (fun i j b => (acousticOuterFrameAction (acousticCapFrameTransition p q y) *
        Matrix.of (fun k l => B.connection b (acousticCapPhysicalDirections q y k)
          (acousticCapPhysicalDirections q y l)) *
        (acousticOuterFrameAction (acousticCapFrameTransition p q y))ᵀ) i j) := by
    funext i j b
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j)
      (acousticCapTensor_transition p q y hp hq (B.connection b))
  have hframe := acousticCapRotationCoordinates_transition p q y hp hq
  unfold acousticCapBackground finiteAcousticPointChangeFrame
  simp only [FiniteAcousticPoint.frame, FiniteAcousticPoint.speed, FiniteAcousticPoint.height,
    FiniteAcousticPoint.shear, FiniteAcousticPoint.weightGrad, FiniteAcousticPoint.weightTime,
    FiniteAcousticPoint.connection, FiniteAcousticPoint.sphere, FiniteAcousticPoint.prevFirst,
    FiniteAcousticPoint.prevSecond, FiniteAcousticPoint.undoShift]
  rw [acousticCapComparisonFirst_transition p q y hp hq,
    acousticCapComparisonSecond_transition p q y hp hq _ hB, hΓ]
  exact congrArg (fun X : Matrix (Fin 2) (Fin 3) ℝ =>
    show FiniteAcousticPoint from (((((B.speed, B.height), (B.shear, (fun i j => X i j))),
      ((B.weightGrad, B.weightTime), ((fun i j b =>
        (acousticOuterFrameAction (acousticCapFrameTransition p q y) *
          Matrix.of (fun k l => B.connection b (acousticCapPhysicalDirections q y k)
            (acousticCapPhysicalDirections q y l)) *
          (acousticOuterFrameAction (acousticCapFrameTransition p q y))ᵀ) i j), (y : Space)))),
      ((acousticOuterFirstChangeFrame (acousticCapFrameTransition p q y) (acousticCapComparisonFirst q y B.prevDifferential),
        acousticOuterSecondChangeFrame (acousticCapFrameTransition p q y) (acousticCapComparisonSecond q y B.prevHessian)),
        B.undoShift)), z)) hframe

/-- Coordinates for a lifted time, torus and sphere point. -/
abbrev AcousticPhysicalSectionPoint := ℝ × (ℝ × ℝ) × Space

/-- Time, clock, and the three divided cyclic rotation vectors in the
lifted section. The two clock frequencies are measured in period-one angles. -/
def acousticPhysicalSectionGenerators (J : ℝ) (Ω : ℝ × ℝ) (y : Space) :
    Fin 5 → AcousticPhysicalSectionPoint :=
  Fin.cases (1, (0, 0), 0) (Fin.cases (0, Ω, 0)
    (fun j => (0, (0, 0), J⁻¹ • acousticOuterRotationVector y j)))

/-- The differential of the moving section in a physical direction. -/
def acousticPhysicalSectionVelocity (mode : FiniteGraphNormalization)
    (ε J : ℝ) (Ω : ℝ × ℝ) (speed : ℝ) (shear : Fin 4 → ℝ) (y : Space) :
    AcousticPhysicalDirection →L[ℝ] AcousticPhysicalSectionPoint :=
  ∑ b, (acousticPhysicalSignedColumns mode ε speed shear y b).smulRight
    (acousticPhysicalSectionGenerators J Ω y b)

/-- Every connection column from the fixed-height map, before inserting a
local frame. -/
def acousticPhysicalConnection (mode : FiniteGraphNormalization)
    (ε J : ℝ) (Ω : ℝ × ℝ) (speed : AcousticPhysicalSectionPoint → ℝ)
    (shear : AcousticPhysicalSectionPoint → Fin 4 → ℝ) (x : AcousticPhysicalSectionPoint)
    (b : Fin 5) : AcousticPhysicalDirection →L[ℝ] AcousticPhysicalDirection →L[ℝ] ℝ :=
  acousticPhysicalConnectionTensor
    (fun v => acousticPhysicalSignedColumns mode ε (speed v) (shear v) v.2.2 b) x
    (acousticPhysicalSectionVelocity mode ε J Ω (speed x) (shear x) x.2.2)

private theorem acousticCapPhysicalDirections_const_pair
    (pole : UnitSphere) (i : Fin 4) (y z : Space) :
    (acousticCapPhysicalDirections pole y i).1 = (acousticCapPhysicalDirections pole z i).1 := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp only [acousticCapPhysicalDirections_radial]
  · rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      acousticCapPhysicalDirections_clock, acousticCapPhysicalDirections_clock]
  · simp only [acousticCapPhysicalDirections_angular]

private theorem differentiableAt_acousticCapPhysicalDirections
    (pole : UnitSphere) {x : AcousticPhysicalSectionPoint} {r : ℝ}
    (hx : x.2.2 ∈ acousticSphericalCap pole r) (i : Fin 4) :
    DifferentiableAt ℝ (fun v : AcousticPhysicalSectionPoint => acousticCapPhysicalDirections pole v.2.2 i) x := by
  have h (j : Fin 2) : DifferentiableAt ℝ (fun y => acousticCapFrame pole y j) x.2.2 :=
    ((contDiffOn_acousticCapFrame pole r j).contDiffAt
      ((isOpen_acousticSphericalCap pole r).mem_nhds hx)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun v : AcousticPhysicalSectionPoint => v.2.2) x := by fun_prop
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · change DifferentiableAt ℝ (fun v : AcousticPhysicalSectionPoint =>
      (((0, 0) : ℝ × ℝ), acousticCapFrame pole v.2.2 k)) x
    have h' : DifferentiableAt ℝ (fun v : AcousticPhysicalSectionPoint => acousticCapFrame pole v.2.2 k) x := by
      change DifferentiableAt ℝ ((fun y : Space => acousticCapFrame pole y k) ∘
        (fun v : AcousticPhysicalSectionPoint => v.2.2)) x
      exact (h k).comp x hs
    exact (differentiableAt_const ((0, 0) : ℝ × ℝ)).prodMk h'

/-- In the actual signed section frame the local expression is the derivative
of its coefficient row along that frame, with the tangential connection
subtracted. This identity holds for each of the five columns separately. -/
theorem acousticPhysicalConnection_eq_capCorrection
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ)
    (speed : AcousticPhysicalSectionPoint → ℝ) (shear : AcousticPhysicalSectionPoint → Fin 4 → ℝ)
    (t : ℝ) (θ : ℝ × ℝ) (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r)
    (b : Fin 5)
    (hF : DifferentiableAt ℝ
      (fun v : AcousticPhysicalSectionPoint => acousticPhysicalSignedColumns mode ε (speed v) (shear v) v.2.2 b)
      (t, θ, y)) (i j : Fin 4) :
    let x : AcousticPhysicalSectionPoint := (t, θ, y)
    let e := fun i (v : AcousticPhysicalSectionPoint) => acousticCapPhysicalDirections pole v.2.2 i
    let S := fun (v : AcousticPhysicalSectionPoint) =>
      acousticOuterSignedFrame mode ε (speed v) (shear v) (ε⁻¹ • acousticCapRotationCoordinates pole v.2.2)
    let Z := acousticPhysicalSectionGenerators J Ω (y : Space)
    let w := ∑ a, S x i a • Z a
    let coeff :=  fun k : Fin 2 => ⟪acousticCapFrame pole y k, (fderiv ℝ (e j) x w).2⟫_ℝ
    acousticPhysicalConnection mode ε J Ω speed shear x b (e i x) (e j x) =
      (∑ a, S x i a * fderiv ℝ (fun v => S v j b) x (Z a)) -
        ∑ k : Fin 2, coeff k * S x k.succ.succ b := by
  intro x e S Z w coeff
  let F := fun v : AcousticPhysicalSectionPoint =>
    acousticPhysicalSignedColumns mode ε (speed v) (shear v) v.2.2 b
  let V := acousticPhysicalSectionVelocity mode ε J Ω (speed x) (shear x) x.2.2
  have hS (j b) :
      (fun v : AcousticPhysicalSectionPoint =>
        acousticPhysicalSignedColumns mode ε (speed v) (shear v) v.2.2 b (e j v)) =
        (fun v => S v j b) := by
    funext v
    exact congrArg (fun M : Matrix (Fin 4) (Fin 5) ℝ => M j b)
      (acousticPhysicalSignedColumns_cap mode ε (speed v) (shear v) pole v.2.2)
  have hv : V (e i x) = w := by
    simp only [V, acousticPhysicalSectionVelocity, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun a : ℝ => a • Z k) (congrFun (hS i k) x)
  have he := differentiableAt_acousticCapPhysicalDirections pole (x := x) hy
  have hfderiv (j : Fin 4) (u : AcousticPhysicalSectionPoint) : (fderiv ℝ (e j) x u).1 = 0 := by
    let P := ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space
    have hcomp := (P.hasFDerivAt.comp x (he j).hasFDerivAt).fderiv
    have hconst : (P ∘ e j) = fun _ => (e j x).1 := by
      funext v
      exact acousticCapPhysicalDirections_const_pair pole j v.2.2 x.2.2
    change fderiv ℝ (P ∘ e j) x = P.comp (fderiv ℝ (e j) x) at hcomp
    rw [hconst, fderiv_const_apply] at hcomp
    exact (congrArg (fun L : AcousticPhysicalSectionPoint →L[ℝ] ℝ × ℝ => L u) hcomp).symm
  have h := acousticPhysicalConnectionTensor_eq_sectionCorrection hy hF he (fun _ => rfl)
    hfderiv (acousticPhysicalSignedColumns_normal mode ε (speed x) (shear x) (y : Space) b) V i j
  change acousticPhysicalConnectionTensor F x V (e i x) (e j x) = _
  rw [← h]
  dsimp only
  rw [hv, hS]
  congr 1
  · change fderiv ℝ (fun v => S v j b) x (∑ a, S x i a • Z a) = _
    simp only [map_sum, map_smul, smul_eq_mul]
  · apply Finset.sum_congr rfl
    intro k _
    rw [congrFun (hS k.succ.succ b) x]

/-- A divided rotation column is the derivative of the actual cyclic flow. -/
theorem hasDerivAt_acousticPhysicalRotation (J : ℝ) (y : Space) (j : Fin 3) :
    HasDerivAt (fun s => shiftedAcousticTangentialRotation J (.inr j) s y)
      (J⁻¹ • acousticOuterRotationVector y j) 0 := by
  have hin : HasDerivAt (fun s : ℝ => J⁻¹ * s) J⁻¹ 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id 0).const_mul J⁻¹
  have h := (hasDerivAt_rot_plane j (j + 1) (ne_fin_three_succ j) (J⁻¹ * 0) y).scomp 0 hin
  rw [mul_zero, rot_plane_zero_apply] at h
  change HasDerivAt ((fun s : ℝ => rotPlane j (j + 1) (ne_fin_three_succ j) s y) ∘
    (fun s : ℝ => J⁻¹ * s)) (J⁻¹ • acousticOuterRotationVector y j) 0
  exact h

/-- The transition hypothesis needed by the global gluing theorem follows
pointwise from a single global family of tensor data. -/
theorem acousticCapBackground_overlap (B : AcousticPhysicalSectionPoint → AcousticPhysicalBackgroundPoint)
    (hB : ∀ x u v, (B x).prevHessian u v = (B x).prevHessian v u)
    (p q : UnitSphere) (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s) (z : Fin 6 → ℝ) :
    ∃ Q : Mat₂, Qᵀ * Q = 1 ∧
      (acousticCapBackground p y (B (t, θ, y)), z) =
        finiteAcousticPointChangeFrame Q (acousticCapBackground q y (B (t, θ, y)), z) :=
  ⟨acousticCapFrameTransition p q y, acousticCapFrameTransition_orthogonal p q y hp hq,
    acousticCapBackground_transition p q y hp hq _ (hB _) z⟩

/-- Every pole lies in its own cap of any positive radius. -/
theorem acousticPole_mem_cap (pole : UnitSphere) {r : ℝ} (hr : 0 < r) :
    (pole : Space) ∈ acousticSphericalCap pole r := by
  have h : ⟪(pole : Space), (pole : Space)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, capPole_norm, one_pow]
  change 0 < ⟪(pole : Space), (pole : Space)⟫_ℝ ∧ ‖acousticCapTangent pole pole‖ < r
  unfold acousticCapTangent
  rw [h, one_smul, sub_self, norm_zero]
  exact ⟨zero_lt_one, hr⟩

theorem contDiff_acousticOuterRotationVector (j : Fin 3) :
    ContDiff ℝ ∞ (fun y : Space => acousticOuterRotationVector y j) := by
  exact (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).smul contDiff_const).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) (j + 1)).contDiff).smul contDiff_const)

/-- Smooth global tensor components give smooth ambient readbacks on each cap. -/
theorem contDiffOn_acousticCapBackground
    (p : UnitSphere) (r : ℝ) (B : AcousticPhysicalSectionPoint → AcousticPhysicalBackgroundPoint)
    (hd : ContDiff ℝ ∞ (fun x => (B x).speed))
    (hh : ContDiff ℝ ∞ (fun x => (B x).height))
    (hs : ContDiff ℝ ∞ (fun x => (B x).shear))
    (hg : ContDiff ℝ ∞ (fun x => (B x).weightGrad))
    (ht : ContDiff ℝ ∞ (fun x => (B x).weightTime))
    (hu : ContDiff ℝ ∞ (fun x => (B x).undoShift))
    (hD : ContDiff ℝ ∞ (fun x => (B x).prevDifferential))
    (hH : ContDiff ℝ ∞ (fun x => (B x).prevHessian))
    (hΓ : ∀ b, ContDiff ℝ ∞ (fun x => (B x).connection b)) :
    ContDiffOn ℝ ∞ (fun x => acousticCapBackground p x.2.2 (B x))
      {x | x.2.2 ∈ acousticSphericalCap p r} := by
  let U : Set AcousticPhysicalSectionPoint := {x | x.2.2 ∈ acousticSphericalCap p r}
  have hy : ContDiff ℝ ∞ (fun x : AcousticPhysicalSectionPoint => x.2.2) :=
    contDiff_snd.snd
  have he (i : Fin 4) : ContDiffOn ℝ ∞
      (fun x : AcousticPhysicalSectionPoint => acousticCapPhysicalDirections p x.2.2 i) U := by
    have hf (j : Fin 2) := (contDiffOn_acousticCapFrame p r j).comp hy.contDiffOn
      (fun x (hx : x ∈ U) => hx)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact contDiffOn_const
    · exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun v : AcousticPhysicalSectionPoint =>
        (((0, 0) : ℝ × ℝ), acousticCapFrame p v.2.2 k)) U
      have h' : ContDiffOn ℝ ∞ (fun v : AcousticPhysicalSectionPoint => acousticCapFrame p v.2.2 k) U :=
        hf k
      exact contDiffOn_const.prodMk h'
  have hframe : ContDiffOn ℝ ∞
      (fun x : AcousticPhysicalSectionPoint => fun i j => acousticCapRotationCoordinates p x.2.2 i j) U := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    exact ((contDiff_acousticOuterRotationVector j).comp hy).contDiffOn.inner ℝ
      ((contDiffOn_acousticCapFrame p r i).comp hy.contDiffOn (fun _ hx => hx))
  have hf₁ (i : Fin 4) := hD.contDiffOn.clm_apply (he i)
  have hf₂ (i j : Fin 4) := (hH.contDiffOn.clm_apply (he i)).clm_apply (he j)
  have hfirst : ContDiffOn ℝ ∞ (fun x : AcousticPhysicalSectionPoint =>
      acousticCapComparisonFirst p x.2.2 (B x).prevDifferential) U :=
    (contDiffOn_const.mul (hf₁ 0)).prodMk ((hf₁ 1).prodMk ((hf₁ 2).prodMk (hf₁ 3)))
  have hsecond : ContDiffOn ℝ ∞ (fun x : AcousticPhysicalSectionPoint =>
      acousticCapComparisonSecond p x.2.2 (B x).prevHessian) U := by
    apply contDiffOn_pi.2
    intro k
    fin_cases k
    exacts [contDiffOn_const.mul (hf₂ 0 0), contDiffOn_const.mul (hf₂ 1 0), hf₂ 1 1,
      hf₂ 0 2, hf₂ 0 3, hf₂ 1 2, hf₂ 1 3, hf₂ 2 2, hf₂ 2 3, hf₂ 3 3]
  have hconnect : ContDiffOn ℝ ∞ (fun x : AcousticPhysicalSectionPoint => fun i j b =>
      (B x).connection b (acousticCapPhysicalDirections p x.2.2 i)
        (acousticCapPhysicalDirections p x.2.2 j)) U := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    apply contDiffOn_pi.2
    intro b
    exact ((hΓ b).contDiffOn.clm_apply (he i)).clm_apply (he j)
  exact ((((hd.contDiffOn.prodMk hh.contDiffOn).prodMk (hs.contDiffOn.prodMk hframe)).prodMk
    ((hg.contDiffOn.prodMk ht.contDiffOn).prodMk (hconnect.prodMk hy.contDiffOn))).prodMk
    ((hfirst.prodMk hsecond).prodMk hu.contDiffOn))

/-- The full family of physical charts and its overlap law for one global
background and one lifted initial trace. The prescribed initial domain and
mass conditions are the physical ones on the larger caps. -/
theorem exists_finiteAcousticPhysicalCharts_of_tensorData
    (mode : FiniteGraphNormalization) (ε α ℓ δ γ a : ℝ)
    (B : AcousticPhysicalSectionPoint → AcousticPhysicalBackgroundPoint)
    (g : C(OuterTorus × UnitSphere, Fin 6 → ℝ))
    (f : (ℝ × ℝ) × Space → Fin 6 → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hinit : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y))
    (hd : ContDiff ℝ ∞ (fun x => (B x).speed))
    (hh : ContDiff ℝ ∞ (fun x => (B x).height))
    (hs : ContDiff ℝ ∞ (fun x => (B x).shear))
    (hg : ContDiff ℝ ∞ (fun x => (B x).weightGrad))
    (ht : ContDiff ℝ ∞ (fun x => (B x).weightTime))
    (hu : ContDiff ℝ ∞ (fun x => (B x).undoShift))
    (hD : ContDiff ℝ ∞ (fun x => (B x).prevDifferential))
    (hH : ContDiff ℝ ∞ (fun x => (B x).prevHessian))
    (hΓ : ∀ b, ContDiff ℝ ∞ (fun x => (B x).connection b))
    (hHsymm : ∀ x u v, (B x).prevHessian u v = (B x).prevHessian v u)
    (hper₁ : ∀ (t v : ℝ) (y : UnitSphere), Function.Periodic (fun u => B (t, (u, v), y)) 1)
    (hper₂ : ∀ (t u : ℝ) (y : UnitSphere), Function.Periodic (fun v => B (t, (u, v), y)) 1)
    (hdom : ∀ (pole : UnitSphere) (θ : ℝ × ℝ) (y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
      (acousticCapBackground pole y (B (a, θ, y)), f (θ, y)) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (c : ℝ) (hc : 0 < c)
    (hM : ∀ (pole : UnitSphere) (θ : ℝ × ℝ) (y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap pole (1 / 2) → ∀ z : Fin 6 → ℝ,
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ
          (acousticCapBackground pole y (B (a, θ, y)), f (θ, y)) y).1 *ᵥ z)) :
    ∃ A : ∀ pole : UnitSphere, FiniteAcousticPhysicalChart mode ε α ℓ δ γ a g pole,
      (∀ p x, (A p).background x = acousticCapBackground p x.2.2 (B x)) ∧
      (∀ p, (A p).innerRadius = 1 / 4 ∧ (A p).outerRadius = 1 / 2) ∧
      ∀ (p q : UnitSphere) (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        (y : Space) ∈ acousticSphericalCap p (A p).innerRadius →
        (y : Space) ∈ acousticSphericalCap q (A q).innerRadius →
        ∀ z : Fin 6 → ℝ, ∃ Q : Mat₂, Qᵀ * Q = 1 ∧
          ((A p).background (t, (θ, y)), z) =
            finiteAcousticPointChangeFrame Q ((A q).background (t, (θ, y)), z) := by
  let A (pole : UnitSphere) : FiniteAcousticPhysicalChart mode ε α ℓ δ γ a g pole :=
    { innerRadius := 1 / 4
      outerRadius := 1 / 2
      inner_pos := by norm_num
      inner_lt_outer := by norm_num
      outer_lt_one := by norm_num
      background := fun x => acousticCapBackground pole x.2.2 (B x)
      smooth_background := contDiffOn_acousticCapBackground pole _ B hd hh hs hg ht hu hD hH hΓ
      background_periodic₁ := fun t v y _ u => congrArg (acousticCapBackground pole y) (hper₁ t v y u)
      background_periodic₂ := fun t u y _ v => congrArg (acousticCapBackground pole y) (hper₂ t u y v)
      direction := fun _ _ _ _ => rfl
      initial := f
      smooth_initial := hf.contDiffOn
      initial_eq := fun θ y _ => hinit θ y
      admissible := hdom pole
      mass := c
      mass_pos := hc
      initial_mass := hM pole }
  refine ⟨A, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro p q t θ y hp hq z
  exact acousticCapBackground_overlap B hHsymm p q t θ y hp hq z

/-- The signed section coefficients are smooth wherever the height rate
stays nonzero. -/
theorem contDiffOn_acousticPhysicalSignedColumns
    (mode : FiniteGraphNormalization) (ε : ℝ)
    {speed : AcousticPhysicalSectionPoint → ℝ} {shear : AcousticPhysicalSectionPoint → Fin 4 → ℝ}
    {U : Set AcousticPhysicalSectionPoint}
    (hspeed : ContDiffOn ℝ ∞ speed U) (hshear : ContDiffOn ℝ ∞ shear U)
    (hrate : ∀ x ∈ U, mode.heightRate ε (speed x) ≠ 0) (b : Fin 5) :
    ContDiffOn ℝ ∞
      (fun x => acousticPhysicalSignedColumns mode ε (speed x) (shear x) x.2.2 b) U := by
  have hY : ContDiff ℝ ∞ (fun x : AcousticPhysicalSectionPoint => x.2.2) := contDiff_snd.snd
  have hW (k : Fin 4) : ContDiffOn ℝ ∞
      (fun x : AcousticPhysicalSectionPoint => acousticPhysicalTangentialColumns ε x.2.2 k) U := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact contDiffOn_const
    · have hrot := (contDiff_acousticOuterRotationVector j).comp hY
      have hinner := (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).contDiff.comp hrot
      let P := ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space
      have hP : ContDiffOn ℝ ∞ (fun _ : AcousticPhysicalSectionPoint => P) U := contDiffOn_const
      exact (contDiffOn_const (c := ε⁻¹)).smul (hinner.contDiffOn.clm_comp hP)
  have hinv : ContDiffOn ℝ ∞ (fun x => (mode.heightRate ε (speed x))⁻¹) U := by
    have hr : ContDiffOn ℝ ∞ (fun x => mode.heightRate ε (speed x)) U := by
      cases mode <;> simp only [FiniteGraphNormalization.heightRate] <;> fun_prop
    exact hr.inv hrate
  refine Fin.cases ?_ (fun j => hW j) b
  have hh := contDiffOn_pi.1 hshear
  exact hinv.smul (contDiffOn_const.sub
    (ContDiffOn.sum (fun k _ => (hh k).smul (hW k))))

/-- All five moving-section connection tensors are smooth on the same
height-rate domain. -/
theorem contDiffOn_acousticPhysicalConnection
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ)
    {speed : AcousticPhysicalSectionPoint → ℝ} {shear : AcousticPhysicalSectionPoint → Fin 4 → ℝ}
    {U : Set AcousticPhysicalSectionPoint} (hU : IsOpen U)
    (hspeed : ContDiffOn ℝ ∞ speed U) (hshear : ContDiffOn ℝ ∞ shear U)
    (hrate : ∀ x ∈ U, mode.heightRate ε (speed x) ≠ 0) (b : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => acousticPhysicalConnection mode ε J Ω speed shear x b) U := by
  have hY : ContDiff ℝ ∞ (fun x : AcousticPhysicalSectionPoint => x.2.2) := contDiff_snd.snd
  have hZ (k : Fin 5) : ContDiffOn ℝ ∞
      (fun x : AcousticPhysicalSectionPoint => acousticPhysicalSectionGenerators J Ω x.2.2 k) U := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) k
    · exact contDiffOn_const
    · exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun x : AcousticPhysicalSectionPoint =>
        ((0 : ℝ), ((0, 0) : ℝ × ℝ), J⁻¹ • acousticOuterRotationVector x.2.2 j)) U
      have hrot : ContDiffOn ℝ ∞ (fun x : AcousticPhysicalSectionPoint =>
          acousticOuterRotationVector x.2.2 j) U :=
        ((contDiff_acousticOuterRotationVector j).comp hY).contDiffOn
      exact contDiffOn_const.prodMk (contDiffOn_const.prodMk
        ((contDiffOn_const (c := J⁻¹)).smul hrot))
  have hF := contDiffOn_acousticPhysicalSignedColumns mode ε hspeed hshear hrate
  have hV : ContDiffOn ℝ ∞
      (fun x => acousticPhysicalSectionVelocity mode ε J Ω (speed x) (shear x) x.2.2) U :=
    ContDiffOn.sum (fun k _ => (hF k).smulRight (hZ k))
  exact ((hF b).fderiv_of_isOpen hU (by simp)).clm_comp hV

end

end NLW
