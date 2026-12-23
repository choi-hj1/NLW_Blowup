module

public import NLW.Acoustic.OuterChartRefConnection
import all NLW.Acoustic.OuterChartRefConnection
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterSlowPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The traces of the connection

Section 6.3, for the proof of (6.9). The traces of the connection of a moving graph with the
coefficients of the leading equation: if the shear is orthogonal to the kernel of the rotations, the
four tangential ones vanish, and the first one is a sum of derivatives of the height rate and of the
shear. -/

public section

open Set Matrix
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Dir" => AcousticPhysicalDirection
local notation "Angles" => ℝ × ℝ

variable {ε J : ℝ} {Ω : Angles} {speed : Phys → ℝ} {shear : Phys → Fin 4 → ℝ}

/-- The gram matrix of the frame in the rotations. -/
theorem outerChartRef_frame_gram (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (j l : Fin 3) :
    ∑ k : Fin 2, ⟪acousticOuterRotationVector y j, acousticCapFrame pole y k⟫_ℝ *
      ⟪acousticOuterRotationVector y l, acousticCapFrame pole y k⟫_ℝ =
        (if j = l then 1 else 0) - shiftedRotationKernel y j * shiftedRotationKernel y l := by
  have h := outerSlowFrame_capBackground pole y hy
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have h₁ := congrFun (congrFun h j) l
  change (∑ k : Fin 2, ⟪acousticOuterRotationVector y j, acousticCapFrame pole y k⟫_ℝ *
    ⟪acousticOuterRotationVector y l, acousticCapFrame pole y k⟫_ℝ) +
      shiftedRotationKernel y j * shiftedRotationKernel y l = (1 : Matrix (Fin 3) (Fin 3) ℝ) j l at h₁
  rw [Matrix.one_apply] at h₁
  linarith only [h₁]

/-- The frame is tangent to the sphere. -/
private theorem frame_tangent (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (k : Fin 2) :
    ⟪(y : Space), acousticCapFrame pole y k⟫_ℝ = 0 :=
  (acousticCapFrame_orthonormal pole y hy).inner_eq_zero (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm

/-- The direction of the sphere in the velocity of a frame field. -/
private theorem velocity_space (d : ℝ) (sh : Fin 4 → ℝ) (y : UnitSphere) {f : Space}
    (hf : ⟪(y : Space), f⟫_ℝ = 0) :
    (acousticPhysicalSectionVelocity .outgoing ε J Ω d sh (y : Space) ((0, 0), f)).2.2 =
      (ε⁻¹ * J⁻¹) • f := by
  rw [velocity_apply]
  have h := acoustic_outer_rotation_resolution (y : Space) f
  rw [mem_sphere_zero_iff_norm.mp y.2, one_pow, one_smul, hf, zero_smul, sub_zero] at h
  have h₁ : (∑ j : Fin 3, (ε⁻¹ * ⟪acousticOuterRotationVector (y : Space) j, f⟫_ℝ) •
      acousticPhysicalSectionGenerators J Ω (y : Space) j.succ.succ).2.2 = (ε⁻¹ * J⁻¹) • f := by
    rw [Prod.snd_sum, Prod.snd_sum]
    change ∑ j : Fin 3, (ε⁻¹ * ⟪acousticOuterRotationVector (y : Space) j, f⟫_ℝ) •
      (J⁻¹ • acousticOuterRotationVector (y : Space) j) = _
    conv_rhs => rw [← h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_smul]
    congr 1
    ring
  change _ • (0 : Space) + ((ε⁻¹ * (0 : ℝ)) • (0 : Space) + _) = _
  rw [h₁, smul_zero, smul_zero, zero_add, zero_add]

/-- The sum over the frame, from the gram matrix of the frame in the rotations. -/
private theorem frame_sum {X : Fin 2 → Fin 3 → ℝ} {n s a : Fin 3 → ℝ} {m : Fin 3 → Fin 3 → ℝ}
    (hG : ∀ j l, ∑ k, X k j * X k l = (if j = l then 1 else 0) - n j * n l) (hs : ∑ l, n l * s l = 0)
    (hm : ∀ j, ∑ l, n l * m j l = 0) :
    ∑ k, ∑ j, (-(∑ l, s l * X k l) * a j + ∑ l, X k l * m j l) * X k j = ∑ j, (m j j - s j * a j) := by
  have h₁ : ∑ k, ∑ j, (-(∑ l, s l * X k l) * a j + ∑ l, X k l * m j l) * X k j =
      ∑ j, ∑ l, (∑ k, X k j * X k l) * (m j l - s l * a j) := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  rw [h₁]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h₂ : ∑ l, (∑ k, X k j * X k l) * (m j l - s l * a j) =
      ∑ l, (if j = l then 1 else 0) * (m j l - s l * a j) - n j * (∑ l, n l * m j l) +
        n j * a j * ∑ l, n l * s l := by
    simp only [hG, Fin.sum_univ_three]
    ring
  rw [h₂, hs, hm]
  simp

/-- Section 6.3, for the proof of (6.9): the traces of the connection of a moving graph. The
tangential ones vanish. The first one is expressed by derivatives along the generators of the
reciprocal `r` of the height rate and of the products of `r` with the shear. -/
theorem outerChartRef_trace_connection (hs : ContDiff ℝ ∞ speed) (hsh : ContDiff ℝ ∞ shear)
    (hne : ∀ z, speed z ≠ 0) (pole y : UnitSphere) {ρ : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole ρ) (t : ℝ) (θ : Angles)
    (hker : ∑ j : Fin 3, shiftedRotationKernel y j * shear (t, θ, (y : Space)) j.succ = 0) (κ R : ℝ) :
    let x : Phys := (t, θ, (y : Space))
    let e := acousticCapPhysicalDirections pole (y : Space)
    let Γ : Fin 4 → Fin 4 → Fin 5 → ℝ := fun i j b ↦
      acousticPhysicalConnection .outgoing ε J Ω speed shear x b (e i) (e j)
    let r : Phys → ℝ := fun z ↦ (-speed z)⁻¹
    let S : Fin 4 → Phys → ℝ := fun k z ↦ (-speed z)⁻¹ * shear z k
    let D : (Phys → ℝ) → Fin 5 → ℝ := fun f i ↦
      fderiv ℝ f x (acousticPhysicalSectionGenerators J Ω (y : Space) i)
    (∀ i : Fin 4, outerChartRefTrace κ R Γ i.succ = 0) ∧
      outerChartRefTrace κ R Γ 0 = 2 * (κ - 1 / R) * (r x * D r 0) +
        (-(ε⁻¹ * (r x * D (S 0) 0)) + (-(ε⁻¹ * (S 0 x * D r 0)) + ε⁻¹ * D r 1)) -
          ε⁻¹ ^ 2 / 2 * ∑ j : Fin 3, (D (S j.succ) j.succ.succ - S j.succ x * D (S j.succ) 0) := by
  intro x e Γ r S D
  have hr : ContDiff ℝ ∞ r := hs.neg.inv fun z ↦ neg_ne_zero.mpr (hne z)
  have hS (k : Fin 4) : ContDiff ℝ ∞ (S k) := hr.mul (contDiff_pi.mp hsh k)
  have hrd : DifferentiableAt ℝ r x := hr.contDiffAt.differentiableAt (by simp)
  have hSd (k : Fin 4) : DifferentiableAt ℝ (S k) x := (hS k).contDiffAt.differentiableAt (by simp)
  have hF (b : Fin 5) : DifferentiableAt ℝ (fun v : Phys ↦
      acousticPhysicalSignedColumns .outgoing ε (speed v) (shear v) v.2.2 b) x :=
    ((contDiffOn_acousticPhysicalSignedColumns .outgoing ε (U := univ) hs.contDiffOn hsh.contDiffOn
      (fun z _ ↦ neg_ne_zero.mpr (hne z)) b).contDiffAt Filter.univ_mem).differentiableAt (by simp)
  let V := acousticPhysicalSectionVelocity .outgoing ε J Ω (speed x) (shear x) (y : Space)
  have hΓ (i j : Fin 4) (b : Fin 5) : Γ i j b = fderiv ℝ (fun z : Phys ↦
      acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2 b (e j)) x (V (e i)) :=
    connection_apply b (hF b) (e i) (e j)
  have hrot (k : Fin 2) (j : Fin 3) : ⟪acousticOuterRotationVector (V (e k.succ.succ)).2.2 j,
      acousticCapFrame pole y k⟫_ℝ = 0 := by
    have h₁ : (V (e k.succ.succ)).2.2 = (ε⁻¹ * J⁻¹) • acousticCapFrame pole y k :=
      velocity_space (speed x) (shear x) y (frame_tangent pole y hy k)
    rw [h₁]
    have h₂ : acousticOuterRotationVector ((ε⁻¹ * J⁻¹) • acousticCapFrame pole y k) j =
        (ε⁻¹ * J⁻¹) • acousticOuterRotationVector (acousticCapFrame pole y k) j := by
      simp only [acousticOuterRotationVector, PiLp.smul_apply, smul_eq_mul, smul_sub, smul_smul]
    rw [h₂, real_inner_smul_left, outerChartRef_rotation_self, mul_zero]
  constructor
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h (i j : Fin 4) : Γ i j 1 = 0 := by
        rw [hΓ]
        have h₁ : (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2 1 (e j)) =
            fun _ ↦ ε⁻¹ * (e j).1.2 := rfl
        rw [h₁, fderiv_const_apply]
        rfl
      change 2 * (κ - 1 / R) * Γ 0 0 1 + (Γ 0 1 1 + Γ 1 0 1) + (Γ 2 2 1 + Γ 3 3 1) / 2 = 0
      simp only [h]
      ring
    · have h (i k : Fin 4) : Γ i k j.succ.succ = ε⁻¹ *
          ⟪acousticOuterRotationVector (V (e i)).2.2 j, (e k).2⟫_ℝ := by
        rw [hΓ]
        have h₁ : (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2
            j.succ.succ (e k)) = fun z ↦ ε⁻¹ * ⟪acousticOuterRotationVector z.2.2 j, (e k).2⟫_ℝ := rfl
        rw [h₁, fderiv_const_mul ((hasFDerivAt_rotation_inner j _ x).differentiableAt)]
        change ε⁻¹ * fderiv ℝ _ x _ = _
        rw [fderiv_rotation_inner]
      have h₀ (i : Fin 4) : Γ i 0 j.succ.succ = 0 := by
        rw [h]
        change ε⁻¹ * ⟪_, (0 : Space)⟫_ℝ = 0
        rw [inner_zero_right, mul_zero]
      have h₁ (i : Fin 4) : Γ i 1 j.succ.succ = 0 := by
        rw [h]
        change ε⁻¹ * ⟪_, (0 : Space)⟫_ℝ = 0
        rw [inner_zero_right, mul_zero]
      have h₂ (k : Fin 2) : Γ k.succ.succ k.succ.succ j.succ.succ = 0 := by
        rw [h]
        exact (congrArg (ε⁻¹ * ·) (hrot k j)).trans (mul_zero _)
      change 2 * (κ - 1 / R) * Γ 0 0 j.succ.succ + (Γ 0 1 j.succ.succ + Γ 1 0 j.succ.succ) +
        (Γ 2 2 j.succ.succ + Γ 3 3 j.succ.succ) / 2 = 0
      rw [h₀, h₁, h₀, show Γ 2 2 j.succ.succ = 0 from h₂ 0, show Γ 3 3 j.succ.succ = 0 from h₂ 1]
      ring
  · let G : Fin 5 → Phys := acousticPhysicalSectionGenerators J Ω (y : Space)
    let X : Fin 2 → Fin 3 → ℝ := fun k j ↦
      ⟪acousticOuterRotationVector (y : Space) j, acousticCapFrame pole y k⟫_ℝ
    have hcol (v : Dir) : acousticPhysicalSignedColumns .outgoing ε (speed x) (shear x) (y : Space) 0 v =
        r x * v.1.1 - ε⁻¹ * S 0 x * v.1.2 -
          ε⁻¹ * ∑ j : Fin 3, S j.succ x * ⟪acousticOuterRotationVector (y : Space) j, v.2⟫_ℝ :=
      column_zero v x
    have hV (u : Dir) (T : Phys →L[ℝ] ℝ) : T (V u) =
        acousticPhysicalSignedColumns .outgoing ε (speed x) (shear x) (y : Space) 0 u * T (G 0) +
          (ε⁻¹ * u.1.2 * T (G 1) + ∑ j : Fin 3, ε⁻¹ * ⟪acousticOuterRotationVector (y : Space) j, u.2⟫_ℝ *
            T (G j.succ.succ)) := by
      simp only [V, velocity_apply, map_add, map_smul, map_sum, smul_eq_mul]
      rfl
    have hV₀ (T : Phys →L[ℝ] ℝ) : T (V (e 0)) = r x * T (G 0) := by
      rw [hV, hcol]
      simp [e]
    have hV₁ (T : Phys →L[ℝ] ℝ) : T (V (e 1)) = -(ε⁻¹ * S 0 x) * T (G 0) + ε⁻¹ * T (G 1) := by
      rw [hV, hcol]
      simp [e]
    have hV₂ (k : Fin 2) (T : Phys →L[ℝ] ℝ) : T (V (e k.succ.succ)) =
        ε⁻¹ * (-(∑ l, S l.succ x * X k l) * T (G 0) + ∑ l, X k l * T (G l.succ.succ)) := by
      rw [hV, hcol]
      change (r x * 0 - ε⁻¹ * S 0 x * 0 - ε⁻¹ * ∑ j : Fin 3, S j.succ x * X k j) * T (G 0) +
        (ε⁻¹ * 0 * T (G 1) + ∑ j : Fin 3, ε⁻¹ * X k j * T (G j.succ.succ)) = _
      have h₁ : ∑ j : Fin 3, ε⁻¹ * X k j * T (G j.succ.succ) = ε⁻¹ * ∑ l, X k l * T (G l.succ.succ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      rw [h₁]
      ring
    have h₀₀ : Γ 0 0 0 = r x * D r 0 := by
      rw [hΓ, fderiv_column_zero hrd hSd, ← hV₀]
      simp [e, r]
    have h₀₁ : Γ 0 1 0 = -(ε⁻¹ * (r x * D (S 0) 0)) := by
      rw [hΓ, fderiv_column_zero hrd hSd, ← hV₀]
      simp [e, S]
    have h₁₀ : Γ 1 0 0 = -(ε⁻¹ * (S 0 x * D r 0)) + ε⁻¹ * D r 1 := by
      have h : -(ε⁻¹ * (S 0 x * D r 0)) + ε⁻¹ * D r 1 = fderiv ℝ r x (V (e 1)) := by
        rw [hV₁]
        change _ = -(ε⁻¹ * S 0 x) * D r 0 + ε⁻¹ * D r 1
        ring
      rw [hΓ, fderiv_column_zero hrd hSd, h]
      simp [e, r]
    have hkk (k : Fin 2) : Γ k.succ.succ k.succ.succ 0 = -(ε⁻¹ ^ 2 * ∑ j,
        (-(∑ l, S l.succ x * X k l) * D (S j.succ) 0 + ∑ l, X k l * D (S j.succ) l.succ.succ) * X k j) := by
      rw [hΓ, fderiv_column_zero hrd hSd]
      have h₁ (j : Fin 3) : fderiv ℝ (fun z ↦ (-speed z)⁻¹ * shear z j.succ) x (V (e k.succ.succ)) *
          ⟪acousticOuterRotationVector x.2.2 j, (e k.succ.succ).2⟫_ℝ +
            ((-speed x)⁻¹ * shear x j.succ) *
              ⟪acousticOuterRotationVector (V (e k.succ.succ)).2.2 j, (e k.succ.succ).2⟫_ℝ =
          ε⁻¹ * ((-(∑ l, S l.succ x * X k l) * D (S j.succ) 0 +
            ∑ l, X k l * D (S j.succ) l.succ.succ) * X k j) := by
        have h₂ : ⟪acousticOuterRotationVector (V (e k.succ.succ)).2.2 j, (e k.succ.succ).2⟫_ℝ = 0 := hrot k j
        rw [h₂, mul_zero, add_zero]
        change fderiv ℝ (S j.succ) x (V (e k.succ.succ)) * X k j = _
        rw [hV₂, mul_assoc]
      rw [Finset.sum_congr rfl fun j _ ↦ h₁ j, ← Finset.mul_sum]
      change _ * (0 : ℝ) - ε⁻¹ * _ * (0 : ℝ) - _ = _
      ring
    have hsum := frame_sum (X := X) (n := shiftedRotationKernel (y : Space)) (s := fun j ↦ S j.succ x)
      (a := fun j ↦ D (S j.succ) 0) (m := fun j l ↦ D (S j.succ) l.succ.succ)
      (fun j l ↦ outerChartRef_frame_gram pole y hy j l) (by
        have h₁ : ∑ l, shiftedRotationKernel (y : Space) l * S l.succ x =
            (-speed x)⁻¹ * ∑ l, shiftedRotationKernel (y : Space) l * shear x l.succ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _
        rw [h₁, hker, mul_zero]) (fun j ↦ by
        have h₁ := congrArg (fderiv ℝ (S j.succ) x) (outerChartRef_kernel_generators J Ω (y : Space))
        rw [map_sum, map_zero] at h₁
        refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) h₁
        rw [map_smul]
        rfl)
    change 2 * (κ - 1 / R) * Γ 0 0 0 + (Γ 0 1 0 + Γ 1 0 0) + (Γ 2 2 0 + Γ 3 3 0) / 2 = _
    rw [h₀₀, h₀₁, h₁₀, show Γ 2 2 0 = _ from hkk 0, show Γ 3 3 0 = _ from hkk 1, ← hsum, Fin.sum_univ_two]
    ring

end NLW
