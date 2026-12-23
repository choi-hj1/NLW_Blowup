module

public import NLW.Acoustic.OuterChartRefTraces
import all NLW.Acoustic.OuterChartRefTraces
import all NLW.Acoustic.OuterChartRefConnection
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The connection of the section of a height

Section 6.3, for the proof of (6.9). Every entry of the connection of the section of a height `h`,
in the frame of a cap, is a polynomial in the reciprocal of the rate of `h`, in its shears, in their
first derivatives along the generators and in functions of the direction which do not depend on `h`.
-/

public section

open Set
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Dir" => AcousticPhysicalDirection
local notation "Angles" => ℝ × ℝ

/-- The rate of a height. -/
@[expose] noncomputable def outerChartRefRate (h : Phys → ℝ) (z : Phys) : ℝ := fderiv ℝ h z (1, (0, 0), 0)

/-- The derivative along a generator of the section. -/
@[expose] noncomputable def outerChartRefGen (J : ℝ) (Ω : Angles) (f : Phys → ℝ) (a : Fin 5) (z : Phys) : ℝ :=
  fderiv ℝ f z (acousticPhysicalSectionGenerators J Ω z.2.2 a)

/-- The shears of a height: its derivatives along the clock and the rotations. -/
@[expose] noncomputable def outerChartRefShear (J : ℝ) (Ω : Angles) (h : Phys → ℝ) (k : Fin 4) : Phys → ℝ :=
  outerChartRefGen J Ω h k.succ

/-- The coefficient of the rotation `l` in a frame direction. -/
@[expose] noncomputable def outerChartRefAngle (pole : UnitSphere) (i : Fin 4) (l : Fin 3) (y : Space) : ℝ :=
  ⟪acousticOuterRotationVector y l, (acousticCapPhysicalDirections pole y i).2⟫_ℝ

/-- The rotation `l` between two frame directions. -/
@[expose] noncomputable def outerChartRefTurn (pole : UnitSphere) (i j : Fin 4) (l : Fin 3) (y : Space) : ℝ :=
  ⟪acousticOuterRotationVector (acousticCapPhysicalDirections pole y i).2 l,
    (acousticCapPhysicalDirections pole y j).2⟫_ℝ

/-- The derivative of the product of the reciprocal rate and a shear. -/
@[expose] noncomputable def outerChartRefShearRate (J : ℝ) (Ω : Angles) (h : Phys → ℝ) (k : Fin 4) (a : Fin 5)
    (z : Phys) : ℝ :=
  (outerChartRefRate h z)⁻¹ * outerChartRefGen J Ω (outerChartRefShear J Ω h k) a z -
    (outerChartRefRate h z)⁻¹ * (outerChartRefRate h z)⁻¹ * outerChartRefGen J Ω (outerChartRefRate h) a z *
      outerChartRefShear J Ω h k z

/-- The components of the velocity of the section in a frame direction. -/
@[expose] noncomputable def outerChartRefFlow (ε J : ℝ) (Ω : Angles) (h : Phys → ℝ) (pole : UnitSphere)
    (i : Fin 4) (a : Fin 5) (z : Phys) : ℝ :=
  Fin.cases (motive := fun _ ↦ ℝ) ((outerChartRefRate h z)⁻¹ * (if i = 0 then 1 else 0) -
    ε⁻¹ * ((outerChartRefRate h z)⁻¹ * outerChartRefShear J Ω h 0 z) * (if i = 1 then 1 else 0) -
      ε⁻¹ * ∑ l : Fin 3, (outerChartRefRate h z)⁻¹ * outerChartRefShear J Ω h l.succ z *
        outerChartRefAngle pole i l z.2.2)
    (Fin.cases (ε⁻¹ * (if i = 1 then 1 else 0)) fun l ↦ ε⁻¹ * outerChartRefAngle pole i l z.2.2) a

/-- The derivative along a generator of the first column at a frame direction. -/
@[expose] noncomputable def outerChartRefColumn (ε J : ℝ) (Ω : Angles) (h : Phys → ℝ) (pole : UnitSphere)
    (j : Fin 4) (a : Fin 5) (z : Phys) : ℝ :=
  -((outerChartRefRate h z)⁻¹ * (outerChartRefRate h z)⁻¹ * outerChartRefGen J Ω (outerChartRefRate h) a z) *
      (if j = 0 then 1 else 0) -
    ε⁻¹ * outerChartRefShearRate J Ω h 0 a z * (if j = 1 then 1 else 0) -
      ε⁻¹ * ∑ l : Fin 3, outerChartRefShearRate J Ω h l.succ a z * outerChartRefAngle pole j l z.2.2

/-- The entries of the connection. -/
@[expose] noncomputable def outerChartRefGamma (ε J : ℝ) (Ω : Angles) (h : Phys → ℝ) (pole : UnitSphere)
    (i j : Fin 4) (b : Fin 5) (z : Phys) : ℝ :=
  Fin.cases (motive := fun _ ↦ ℝ) ((∑ a, outerChartRefFlow ε J Ω h pole i a z *
      outerChartRefColumn ε J Ω h pole j a z) - ε⁻¹ * (ε⁻¹ * J⁻¹) *
        ∑ l : Fin 3, (outerChartRefRate h z)⁻¹ * outerChartRefShear J Ω h l.succ z *
          outerChartRefTurn pole i j l z.2.2)
    (Fin.cases 0 fun l ↦ ε⁻¹ * (ε⁻¹ * J⁻¹) * outerChartRefTurn pole i j l z.2.2) b

variable {ε J : ℝ} {Ω : Angles} {h : Phys → ℝ}

theorem contDiff_outerChartRefRate (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (outerChartRefRate h) :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_outerChartRefGen (J : ℝ) (Ω : Angles) (hh : ContDiff ℝ ∞ h) (a : Fin 5) :
    ContDiff ℝ ∞ (outerChartRefGen J Ω h a) :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_acousticPhysicalSectionGenerators J Ω a)

/-- Section 6.3, for the proof of (6.9): the entries of the connection of the section of a height.
-/
theorem outerChartRef_connection_eq (hh : ContDiff ℝ ∞ h) (hrate : ∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0)
    (pole y : UnitSphere) {r : ℝ} (hy : (y : Space) ∈ acousticSphericalCap pole r) (t : ℝ) (θ : Angles)
    (i j : Fin 4) (b : Fin 5) :
    acousticPhysicalConnection .outgoing ε J Ω (acousticPhysicalHeightSpeed .outgoing ε h)
      (acousticPhysicalSectionGradient J Ω h) (t, θ, (y : Space)) b
        (acousticCapPhysicalDirections pole (y : Space) i) (acousticCapPhysicalDirections pole (y : Space) j) =
      outerChartRefGamma ε J Ω h pole i j b (t, θ, (y : Space)) := by
  let x : Phys := (t, θ, (y : Space))
  let speed := acousticPhysicalHeightSpeed .outgoing ε h
  let shear := acousticPhysicalSectionGradient J Ω h
  let P := outerChartRefRate h
  let e := acousticCapPhysicalDirections pole (y : Space)
  have hP : ContDiff ℝ ∞ P := contDiff_outerChartRefRate hh
  have hs : ContDiff ℝ ∞ speed := hP.neg
  have hsh : ContDiff ℝ ∞ shear := contDiff_acousticPhysicalSectionGradient J Ω hh
  have hne (z : Phys) : speed z ≠ 0 := neg_ne_zero.mpr (hrate z)
  have hP₀ : P x ≠ 0 := hrate x
  have hPd : DifferentiableAt ℝ P x := hP.contDiffAt.differentiableAt (by simp)
  have hshd (k : Fin 4) : DifferentiableAt ℝ (fun z ↦ shear z k) x :=
    (contDiff_pi.mp hsh k).contDiffAt.differentiableAt (by simp)
  have er : (fun z ↦ (-speed z)⁻¹) = fun z ↦ (P z)⁻¹ := funext fun z ↦ congrArg (·⁻¹) (neg_neg (P z))
  have er' (z : Phys) : (-speed z)⁻¹ = (P z)⁻¹ := congrFun er z
  have hinv : HasFDerivAt (fun z ↦ (P z)⁻¹) (-(P x ^ 2)⁻¹ • fderiv ℝ P x) x :=
    (hasDerivAt_inv hP₀).comp_hasFDerivAt x hPd.hasFDerivAt
  have hr (w : Phys) : fderiv ℝ (fun z ↦ (P z)⁻¹) x w = -((P x)⁻¹ * (P x)⁻¹ * fderiv ℝ P x w) := by
    rw [hinv.fderiv, smul_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hS (k : Fin 4) (w : Phys) : fderiv ℝ (fun z ↦ (P z)⁻¹ * shear z k) x w =
      (P x)⁻¹ * fderiv ℝ (fun z ↦ shear z k) x w - (P x)⁻¹ * (P x)⁻¹ * fderiv ℝ P x w * shear x k := by
    have h₁ := (hinv.mul (hshd k).hasFDerivAt).fderiv
    refine (congrArg (fun T : Phys →L[ℝ] ℝ ↦ T w) h₁).trans ?_
    simp only [add_apply, smul_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hF (b : Fin 5) : DifferentiableAt ℝ (fun v : Phys ↦
      acousticPhysicalSignedColumns .outgoing ε (speed v) (shear v) v.2.2 b) x :=
    ((contDiffOn_acousticPhysicalSignedColumns .outgoing ε (U := univ) hs.contDiffOn hsh.contDiffOn
      (fun z _ ↦ neg_ne_zero.mpr (hne z)) b).contDiffAt Filter.univ_mem).differentiableAt (by simp)
  let V := acousticPhysicalSectionVelocity .outgoing ε J Ω (speed x) (shear x) (y : Space)
  have hΓ := connection_apply (J := J) (Ω := Ω) b (hF b) (e i) (e j)
  refine hΓ.trans ?_
  have hu₁ (i : Fin 4) : (e i).1.1 = if i = 0 then 1 else 0 :=
    Fin.cases rfl (fun i ↦ Fin.cases rfl (fun i ↦ rfl) i) i
  have hu₂ (i : Fin 4) : (e i).1.2 = if i = 1 then 1 else 0 :=
    Fin.cases rfl (fun i ↦ Fin.cases rfl (fun i ↦ rfl) i) i
  -- The sphere direction of the velocity.
  have hspace : (V (e i)).2.2 = (ε⁻¹ * J⁻¹) • (e i).2 := by
    have h₀ (u : Dir) (hu : u.2 = 0) : (V u).2.2 = (ε⁻¹ * J⁻¹) • u.2 := by
      have h₁ : V u = _ := velocity_apply (speed x) (shear x) (y : Space) u
      rw [h₁, hu, smul_zero]
      simp only [inner_zero_right, mul_zero, zero_smul, Finset.sum_const_zero, add_zero]
      change _ • (0 : Space) + _ • (0 : Space) = 0
      rw [smul_zero, smul_zero, add_zero]
    refine Fin.cases (h₀ _ rfl) (fun i ↦ Fin.cases (h₀ _ rfl) (fun k ↦ ?_) i) i
    exact velocity_space (speed x) (shear x) y (frame_tangent pole y hy k)
  have hturn (l : Fin 3) : ⟪acousticOuterRotationVector (V (e i)).2.2 l, (e j).2⟫_ℝ =
      (ε⁻¹ * J⁻¹) * outerChartRefTurn pole i j l (y : Space) := by
    rw [hspace]
    have h₂ : acousticOuterRotationVector ((ε⁻¹ * J⁻¹) • (e i).2) l =
        (ε⁻¹ * J⁻¹) • acousticOuterRotationVector (e i).2 l := by
      simp only [acousticOuterRotationVector, PiLp.smul_apply, smul_eq_mul, smul_sub, smul_smul]
    rw [h₂, real_inner_smul_left]
    rfl
  refine Fin.cases ?_ (fun b ↦ Fin.cases ?_ (fun l ↦ ?_) b) b
  · have hrd : DifferentiableAt ℝ (fun z ↦ (-speed z)⁻¹) x := er ▸ hinv.differentiableAt
    have hSd (k : Fin 4) : DifferentiableAt ℝ (fun z ↦ (-speed z)⁻¹ * shear z k) x := hrd.mul (hshd k)
    -- The derivative along a vector.
    let T : Phys → ℝ := fun w ↦ -((P x)⁻¹ * (P x)⁻¹ * fderiv ℝ P x w) * (e j).1.1 -
      ε⁻¹ * ((P x)⁻¹ * fderiv ℝ (fun z ↦ shear z 0) x w - (P x)⁻¹ * (P x)⁻¹ * fderiv ℝ P x w * shear x 0) *
        (e j).1.2 - ε⁻¹ * ∑ l : Fin 3, ((P x)⁻¹ * fderiv ℝ (fun z ↦ shear z l.succ) x w -
          (P x)⁻¹ * (P x)⁻¹ * fderiv ℝ P x w * shear x l.succ) *
            ⟪acousticOuterRotationVector (y : Space) l, (e j).2⟫_ℝ
    have h₁ (w : Phys) : fderiv ℝ (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z)
        (shear z) z.2.2 0 (e j)) x w = T w - ε⁻¹ * ∑ l : Fin 3, (P x)⁻¹ * shear x l.succ *
          ⟪acousticOuterRotationVector w.2.2 l, (e j).2⟫_ℝ := by
      rw [fderiv_column_zero hrd hSd]
      simp only [er', hr, hS, Finset.sum_add_distrib, T]
      ring
    have hTadd (a b : Phys) : T (a + b) = T a + T b := by
      simp only [T, map_add, Fin.sum_univ_three]
      ring
    have hTsmul (c : ℝ) (a : Phys) : T (c • a) = c * T a := by
      simp only [T, map_smul, smul_eq_mul, Fin.sum_univ_three]
      ring
    have h₂ : T (V (e i)) = ∑ a, outerChartRefFlow ε J Ω h pole i a x * outerChartRefColumn ε J Ω h pole j a x := by
      have h₃ : V (e i) = _ := velocity_apply (speed x) (shear x) (y : Space) (e i)
      have h₄ : acousticPhysicalSignedColumns .outgoing ε (speed x) (shear x) (y : Space) 0 (e i) =
          outerChartRefFlow ε J Ω h pole i 0 x := by
        refine (column_zero (e i) x).trans ?_
        rw [er', hu₁, hu₂]
        rfl
      have h₅ (a : Fin 5) : T (acousticPhysicalSectionGenerators J Ω (y : Space) a) =
          outerChartRefColumn ε J Ω h pole j a x := by
        simp only [T, hu₁, hu₂]
        rfl
      rw [h₃, hTadd, hTadd, hTsmul, hTsmul, h₄, h₅, h₅, Fin.sum_univ_three, hTadd, hTadd, hTsmul, hTsmul,
        hTsmul, h₅, h₅, h₅, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_three, hu₂]
      rfl
    change fderiv ℝ _ x (V (e i)) = _
    rw [h₁, h₂]
    simp only [hturn]
    change _ = (∑ a, outerChartRefFlow ε J Ω h pole i a x * outerChartRefColumn ε J Ω h pole j a x) -
      ε⁻¹ * (ε⁻¹ * J⁻¹) * ∑ l : Fin 3, (P x)⁻¹ * shear x l.succ * outerChartRefTurn pole i j l (y : Space)
    simp only [Fin.sum_univ_three]
    ring
  · have h₁ : (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2 1 (e j)) =
        fun _ ↦ ε⁻¹ * (e j).1.2 := rfl
    change fderiv ℝ (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2 1
      (e j)) x _ = 0
    rw [h₁, fderiv_const_apply]
    rfl
  · have h₁ : (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2
        l.succ.succ (e j)) = fun z ↦ ε⁻¹ * ⟪acousticOuterRotationVector z.2.2 l, (e j).2⟫_ℝ := rfl
    change fderiv ℝ (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2
        l.succ.succ (e j)) x (V (e i)) = ε⁻¹ * (ε⁻¹ * J⁻¹) * outerChartRefTurn pole i j l (y : Space)
    rw [h₁, fderiv_const_mul ((hasFDerivAt_rotation_inner l _ x).differentiableAt)]
    change ε⁻¹ * fderiv ℝ _ x _ = _
    rw [fderiv_rotation_inner, hturn]
    ring

end NLW
