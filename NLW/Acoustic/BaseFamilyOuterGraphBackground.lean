module

public import NLW.Acoustic.BaseFamilyOuterGraphPointwise
public import NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The outgoing graph and its coefficient estimates

Section 4.1, (4.8) and (4.9), and Section 4.4, (4.20). The outgoing graph is `B = 1 - s + ε² (Q +
c₀) + ε³ H`, where `Q` is the clock primitive of the outgoing velocity on the undisplaced graph, and
the reference potential has radial velocity `1 + ε q + O(ε²)`. On `s ≥ ε² R` the height speed is `1
+ O(ε)`, and at all states in a tube of radius `ε⁴` about the reference three pointwise bounds of
the coefficients of (6.6) hold, at zero shift: the lower bound `t / 3` for the clock coefficient,
the upper bound for the spatial principal block and the bound for the slow transport. The upper
bound for the clock coefficient and the mixed derivative bounds are not proved here.
-/

public section

noncomputable section

open Set
open scoped BigOperators Matrix ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Vec" => Fin 6 → ℝ

/-- The outgoing moving graph of (4.8): `Q` is the outgoing clock primitive, `c₀` the constant and
`H` the stationary cubic height. -/
@[expose] def baseFamilyOuterHeight (ε c₀ : ℝ) (Q : Phys → ℝ) (H : Angles × Space → ℝ)
    (x : Phys) : ℝ :=
  1 - x.1 + ε ^ 2 * (Q x + c₀) + ε ^ 3 * H x.2

/-- The sizes of the outgoing graph data of Sections 4.1 and 4.3, with a common constant `M`. The
clock primitive `Q` has the velocity profile `q` on the undisplaced graph as its derivative along
the clock direction (`Q^out(s) = ∂_Ω⁻¹ q^out (1 - s)`), its derivatives are bounded in `ε ∂_s` and
in the angles at radius `J`, the profile `q` has radial derivative of size `1 / ε`, and the
reference potential has radial velocity `1 + ε q + O(ε²)` and small tangential gradient ((4.6),
(2.9)). -/
structure BaseFamilyOuterGraphData (M ε J c₀ : ℝ) (Ω : Angles) (Q : Phys → ℝ)
    (H : Angles × Space → ℝ) (profile q : Phys → ℝ) : Prop where
  Q_smooth : ContDiff ℝ ∞ Q
  H_smooth : ContDiff ℝ ∞ H
  c₀_bound : |c₀| ≤ M
  Q_bound : ∀ s ∈ Icc (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    |Q (s, θ, (y : Space))| ≤ M
  H_bound : ∀ (θ : Angles) (y : UnitSphere), |H (θ, (y : Space))| ≤ M
  Q_time : ∀ s ∈ Icc (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    |ε * fderiv ℝ Q (s, θ, (y : Space)) (1, (0, 0), 0)| ≤ M
  Q_clock : ∀ s ∈ Icc (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    fderiv ℝ Q (s, θ, (y : Space)) (0, Ω, 0) = q (1 - s, θ, (y : Space))
  H_clock : ∀ (θ : Angles) (y : UnitSphere), |fderiv ℝ H (θ, (y : Space)) (Ω, 0)| ≤ M
  Q_angle : ∀ s ∈ Icc (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere) (v : Space), ‖v‖ = 1 →
    |fderiv ℝ Q (s, θ, (y : Space)) (0, (0, 0), v)| ≤ M * J
  H_angle : ∀ (θ : Angles) (y : UnitSphere) (v : Space), ‖v‖ = 1 →
    |fderiv ℝ H (θ, (y : Space)) ((0, 0), v)| ≤ M * J
  q_bound : ∀ κ ∈ Icc (-2 : ℝ) 2, ∀ (θ : Angles) (y : UnitSphere),
    |q (κ, θ, (y : Space))| ≤ M
  q_radial : ∀ κ ∈ Icc (-2 : ℝ) 2, ∀ κ' ∈ Icc (-2 : ℝ) 2, ∀ (θ : Angles) (y : UnitSphere),
    ε * |q (κ, θ, (y : Space)) - q (κ', θ, (y : Space))| ≤ M * |κ - κ'|
  radial_velocity : ∀ κ ∈ Icc (-2 : ℝ) 2, ∀ (θ : Angles) (y : UnitSphere),
    |2 * fderiv ℝ profile (κ, θ, (y : Space)) (1, (0, 0), 0) - 1 -
      ε * q (κ, θ, (y : Space))| ≤ M * ε ^ 2
  clock_gradient : ∀ κ ∈ Icc (-2 : ℝ) 2, ∀ (θ : Angles) (y : UnitSphere),
    |fderiv ℝ profile (κ, θ, (y : Space)) (0, Ω, 0)| ≤ M * ε ^ 2
  angle_gradient : ∀ κ ∈ Icc (-2 : ℝ) 2, ∀ (θ : Angles) (y : UnitSphere) (v : Space), ‖v‖ = 1 →
    |fderiv ℝ profile (κ, θ, (y : Space)) (0, (0, 0), v)| ≤ M * ε ^ 2 * J

/-- The data hypotheses are satisfiable: the flat graph `B = 1 - s` with the
reference potential `κ / 2`, for which `R = 1`. -/
theorem baseFamilyOuterGraphData_flat {M ε J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (Ω : Angles) :
    BaseFamilyOuterGraphData M ε J 0 Ω (fun _ => 0) (fun _ => 0) (fun x => x.1 / 2)
      (fun _ => 0) := by
  have hd : ∀ (x v : Phys), fderiv ℝ (fun z : Phys => z.1 / 2) x v = v.1 / 2 := by
    intro x v
    have h : HasFDerivAt (fun z : Phys => z.1 / 2)
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × Space)) x := by
      simpa only [div_eq_inv_mul] using! (hasFDerivAt_fst (p := x)).const_mul (2 : ℝ)⁻¹
    rw [h.fderiv]
    simp [div_eq_inv_mul]
  have hMJ : 0 ≤ M * J := mul_nonneg hM hJ
  refine ⟨contDiff_const, contDiff_const, by simpa using hM, fun _ _ _ _ => by simpa using hM,
    fun _ _ => by simpa using hM, fun _ _ _ _ => by simpa using hM,
    fun _ _ _ _ => by simp, fun _ _ => by simpa using hM, fun _ _ _ _ _ _ => by simpa using hMJ,
    fun _ _ _ _ => by simpa using hMJ, fun _ _ _ _ => by simpa using hM,
    fun _ _ _ _ _ _ => by simpa using mul_nonneg hM (abs_nonneg _), fun _ _ _ _ => ?_,
    fun _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_⟩
  · rw [hd]
    norm_num
    exact mul_nonneg hM (sq_nonneg _)
  · rw [hd]
    norm_num
    exact mul_nonneg hM (sq_nonneg _)
  · rw [hd]
    norm_num
    exact mul_nonneg (mul_nonneg hM (sq_nonneg _)) hJ

/-- The graph is smooth. -/
theorem contDiff_baseFamilyOuterHeight (ε c₀ : ℝ) {Q : Phys → ℝ} {H : Angles × Space → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (baseFamilyOuterHeight ε c₀ Q H) := by
  unfold baseFamilyOuterHeight
  exact ((contDiff_const.sub contDiff_fst).add
    (contDiff_const.mul (hQ.add contDiff_const))).add
    (contDiff_const.mul (hH.comp contDiff_snd))

/-- The graph inherits the angle periods of `Q` and `H`. -/
theorem acousticPhysicalPeriodic_baseFamilyOuterHeight (ε c₀ : ℝ) {Q : Phys → ℝ}
    {H : Angles × Space → ℝ} (hQ : AcousticPhysicalPeriodic Q)
    (hH : AcousticPhysicalPeriodic (fun x : Phys => H x.2)) :
    AcousticPhysicalPeriodic (baseFamilyOuterHeight ε c₀ Q H) := by
  intro i x
  have h1 : (x + acousticPhysicalAnglePeriod i).1 = x.1 := by
    simp [acousticPhysicalAnglePeriod]
  have h2 := hQ i x
  have h3 := hH i x
  simp only at h3
  simp only [baseFamilyOuterHeight, h1, h2, h3]

/-- The derivative of the graph in an arbitrary direction. -/
theorem fderiv_baseFamilyOuterHeight (ε c₀ : ℝ) {Q : Phys → ℝ} {H : Angles × Space → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H) (x v : Phys) :
    fderiv ℝ (baseFamilyOuterHeight ε c₀ Q H) x v =
      -v.1 + ε ^ 2 * fderiv ℝ Q x v + ε ^ 3 * fderiv ℝ H x.2 v.2 := by
  have hq := (hQ.differentiable (by simp) x).hasFDerivAt
  have hh := ((hH.differentiable (by simp) x.2).hasFDerivAt).comp x (hasFDerivAt_snd (p := x))
  have h := (((hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_fst (p := x))).add
    ((hq.add_const c₀).const_mul (ε ^ 2))).add (hh.const_mul (ε ^ 3))
  have h' : HasFDerivAt (baseFamilyOuterHeight ε c₀ Q H)
      (0 - ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × Space) + ε ^ 2 • fderiv ℝ Q x +
        ε ^ 3 • (fderiv ℝ H x.2).comp (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × Space))) x := h
  rw [h'.fderiv]
  simp

namespace BaseFamilyOuterGraphData

variable {M ε J c₀ : ℝ} {Ω : Angles} {Q : Phys → ℝ} {H : Angles × Space → ℝ}
  {profile q : Phys → ℝ}

/-- The graph is within `3 M ε²` of the undisplaced graph `1 - s`. -/
theorem abs_height_sub_le (h : BaseFamilyOuterGraphData M ε J c₀ Ω Q H profile q)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (3 / 2)) (θ : Angles)
    (y : UnitSphere) :
    |baseFamilyOuterHeight ε c₀ Q H (s, θ, (y : Space)) - (1 - s)| ≤ 3 * M * ε ^ 2 := by
  have he : baseFamilyOuterHeight ε c₀ Q H (s, θ, (y : Space)) - (1 - s) =
      ε ^ 2 * (Q (s, θ, (y : Space)) + c₀ + ε * H (θ, (y : Space))) := by
    unfold baseFamilyOuterHeight
    ring
  have h1 : |Q (s, θ, (y : Space)) + c₀ + ε * H (θ, (y : Space))| ≤ 3 * M := by
    refine (abs_add_le _ _).trans ?_
    have h2 := (abs_add_le (Q (s, θ, (y : Space))) c₀).trans
      (add_le_add (h.Q_bound s hs θ y) h.c₀_bound)
    have h3 : |ε * H (θ, (y : Space))| ≤ M := by
      rw [abs_mul, abs_of_nonneg hε]
      exact (mul_le_of_le_one_left (abs_nonneg _) hε₁).trans (h.H_bound θ y)
    linarith only [h2, h3]
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)

/-- `d_B = -B_s = 1 + O(ε)`: the derivative of the graph in the evolution
parameter is within `M ε` of `-1`. -/
theorem abs_height_time_add_one_le (h : BaseFamilyOuterGraphData M ε J c₀ Ω Q H profile q)
    (hε : 0 ≤ ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (3 / 2)) (θ : Angles) (y : UnitSphere) :
    |fderiv ℝ (baseFamilyOuterHeight ε c₀ Q H) (s, θ, (y : Space)) (1, (0, 0), 0) + 1| ≤
      M * ε := by
  rw [fderiv_baseFamilyOuterHeight ε c₀ h.Q_smooth h.H_smooth]
  have h0 : fderiv ℝ H (s, θ, (y : Space)).2 ((1 : ℝ), ((0, 0) : Angles), (0 : Space)).2 = 0 := by
    change fderiv ℝ H (θ, (y : Space)) 0 = 0
    exact map_zero _
  rw [h0]
  have he : -((1 : ℝ), ((0, 0) : Angles), (0 : Space)).1 +
      ε ^ 2 * fderiv ℝ Q (s, θ, (y : Space)) (1, (0, 0), 0) + ε ^ 3 * 0 + 1 =
      ε * (ε * fderiv ℝ Q (s, θ, (y : Space)) (1, (0, 0), 0)) := by
    ring
  rw [he, abs_mul, abs_of_nonneg hε, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.Q_time s hs θ y) hε

end BaseFamilyOuterGraphData

/-- The three rotation coefficients of the cap frame together with the radial
kernel form a contraction: `∑ᵢ (Xᵢ · u)² + (n · u)² ≤ |u|²`. -/
theorem acousticCapRotationCoordinates_contraction (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (u : Fin 3 → ℝ) :
    (∑ i, acousticCapRotationCoordinates pole y 0 i * u i) ^ 2 +
      (∑ i, acousticCapRotationCoordinates pole y 1 i * u i) ^ 2 +
      (∑ i, shiftedRotationKernel y i * u i) ^ 2 ≤ ∑ i, u i ^ 2 := by
  set V : Space := ∑ j, u j • acousticOuterRotationVector (y : Space) j with hV
  have hZ : ∀ i : Fin 2, ∑ j, acousticCapRotationCoordinates pole y i j * u j =
      ⟪V, acousticCapFrame pole y i⟫_ℝ := by
    intro i
    rw [hV, sum_inner]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_left, mul_comm]
      rfl
  have hpars := (acousticCapBasis pole y hy).sum_sq_inner_right V
  rw [Fin.sum_univ_three] at hpars
  simp only [acousticCapBasis_apply] at hpars
  replace hpars : ⟪(y : Space), V⟫_ℝ ^ 2 + ⟪acousticCapFrame pole y 0, V⟫_ℝ ^ 2 +
      ⟪acousticCapFrame pole y 1, V⟫_ℝ ^ 2 = ‖V‖ ^ 2 := hpars
  rw [real_inner_comm V (acousticCapFrame pole y 0),
    real_inner_comm V (acousticCapFrame pole y 1), ← hZ, ← hZ] at hpars
  have hy₁ : (y : Space) 0 ^ 2 + (y : Space) 1 ^ 2 + (y : Space) 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (y : Space)
    rw [show ‖(y : Space)‖ = 1 by simp, Fin.sum_univ_three] at h
    linarith only [h]
  have hnorm : ‖V‖ ^ 2 + (∑ i, shiftedRotationKernel y i * u i) ^ 2 = ∑ i, u i ^ 2 := by
    have hc : V 0 = u 2 * (y : Space) 2 - u 0 * (y : Space) 1 ∧
        V 1 = u 0 * (y : Space) 0 - u 1 * (y : Space) 2 ∧
        V 2 = u 1 * (y : Space) 1 - u 2 * (y : Space) 0 := by
      have e2 : (2 : Fin 3) + 1 = 0 := by decide
      have e1 : (1 : Fin 3) + 1 = 2 := by decide
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [hV, Fin.sum_univ_three, acousticOuterRotationVector, e1, e2,
          EuclideanSpace.basisFun_apply] <;> ring
    have k0 : shiftedRotationKernel y 0 = (y : Space) 2 := rfl
    have k1 : shiftedRotationKernel y 1 = (y : Space) 0 := rfl
    have k2 : shiftedRotationKernel y 2 = (y : Space) 1 := rfl
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2, k0, k1, k2]
    linear_combination (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * hy₁
  have hr := sq_nonneg (⟪(y : Space), V⟫_ℝ)
  linarith only [hpars, hnorm, hr]

/-- Each coefficient of the cap frame on a rotation field has size at most
one. -/
theorem abs_acousticCapRotationCoordinates_le (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (i : Fin 2) (j : Fin 3) :
    |acousticCapRotationCoordinates pole y i j| ≤ 1 := by
  have h := acousticCapRotationCoordinates_contraction pole y hy (Pi.single j 1)
  have hs : ∀ f : Fin 3 → ℝ, ∑ k, f k * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k = f j := fun f => by
    simp [Pi.single_apply]
  have hone : ∑ k, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k ^ 2 = 1 := by
    simp [Pi.single_apply, ite_pow]
  rw [hs, hs, hs, hone] at h
  have hsq : acousticCapRotationCoordinates pole y i j ^ 2 ≤ 1 := by
    fin_cases i
    · change acousticCapRotationCoordinates pole y 0 j ^ 2 ≤ 1
      linarith only [h, sq_nonneg (acousticCapRotationCoordinates pole y 1 j),
        sq_nonneg (shiftedRotationKernel y j)]
    · change acousticCapRotationCoordinates pole y 1 j ^ 2 ≤ 1
      linarith only [h, sq_nonneg (acousticCapRotationCoordinates pole y 0 j),
        sq_nonneg (shiftedRotationKernel y j)]
  exact abs_le_one_iff_mul_self_le_one.mpr (by rwa [← pow_two])

/-- The height-speed bound of the outgoing slab: for all sufficiently small
`ε` the derivative of the graph in the evolution parameter lies in
`[-2, -1/2]`, hence is nonzero and at most `4` in absolute value. -/
theorem baseFamilyOuterHeight_speed {M ε J c₀ : ℝ} {Ω : Angles} {Q : Phys → ℝ}
    {H : Angles × Space → ℝ} {profile q : Phys → ℝ}
    (h : BaseFamilyOuterGraphData M ε J c₀ Ω Q H profile q) (hε : 0 ≤ ε)
    (hMε : M * ε ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (3 / 2)) (θ : Angles)
    (y : UnitSphere) :
    fderiv ℝ (baseFamilyOuterHeight ε c₀ Q H) (s, θ, (y : Space)) (1, (0, 0), 0) ∈
      Icc (-2 : ℝ) (-(1 / 2)) := by
  have h1 := abs_le.mp (h.abs_height_time_add_one_le hε hs θ y)
  constructor <;> linarith only [h1.1, h1.2, hMε]

/-- The height hypotheses of an outgoing slab: the speed is at most `4` in
absolute value on `[0, 3/2]`, the graph starts above
`1 - ε² R₀ - 3 M ε²` and ends below `-1/4`. -/
theorem baseFamilyOuterHeight_slab_bounds {M ε J c₀ R₀ : ℝ} {Ω : Angles} {Q : Phys → ℝ}
    {H : Angles × Space → ℝ} {profile q : Phys → ℝ}
    (h : BaseFamilyOuterGraphData M ε J c₀ Ω Q H profile q) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1 / 100) (hMε : M * ε ≤ 1 / 100) (hR : ε ^ 2 * R₀ ∈ Icc (0 : ℝ) (3 / 2)) :
    (∀ s ∈ Icc (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      |fderiv ℝ (baseFamilyOuterHeight ε c₀ Q H) (s, θ, (y : Space)) (1, (0, 0), 0)| ≤ 4) ∧
    (∀ (θ : Angles) (y : UnitSphere), 1 - ε ^ 2 * R₀ - 3 * M * ε ^ 2 ≤
      baseFamilyOuterHeight ε c₀ Q H (ε ^ 2 * R₀, θ, (y : Space))) ∧
    (∀ (θ : Angles) (y : UnitSphere),
      baseFamilyOuterHeight ε c₀ Q H (3 / 2, θ, (y : Space)) ≤ -(1 / 4 : ℝ)) := by
  have hε₁' : ε ≤ 1 := hε₁.trans (by norm_num)
  refine ⟨fun s hs θ y => ?_, fun θ y => ?_, fun θ y => ?_⟩
  · have h1 := baseFamilyOuterHeight_speed h hε (hMε.trans (by norm_num)) hs θ y
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2]
  · have h1 := (abs_le.mp (h.abs_height_sub_le hε hε₁' hR θ y)).1
    linarith only [h1]
  · have h32 : (3 / 2 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := by norm_num
    have h1 := (abs_le.mp (h.abs_height_sub_le hε hε₁' h32 θ y)).2
    have h2 : M * ε ^ 2 ≤ 1 / 100 * (1 / 100) := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul hMε hε₁ hε (by norm_num)
    linarith only [h1, h2]

/-- The everywhere nonvanishing of the height speed required by the slab, for
a clock primitive whose `ε ∂_s` derivative is bounded on the whole lifted
section. -/
theorem fderiv_baseFamilyOuterHeight_time_ne_zero {M ε c₀ : ℝ} {Q : Phys → ℝ}
    {H : Angles × Space → ℝ} (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H) (hε : 0 ≤ ε)
    (hMε : M * ε ≤ 1 / 2) (hQt : ∀ x : Phys, |ε * fderiv ℝ Q x (1, (0, 0), 0)| ≤ M)
    (x : Phys) : fderiv ℝ (baseFamilyOuterHeight ε c₀ Q H) x (1, (0, 0), 0) ≠ 0 := by
  have h0 : fderiv ℝ H x.2 ((1 : ℝ), ((0, 0) : Angles), (0 : Space)).2 = 0 := by
    change fderiv ℝ H x.2 0 = 0
    exact map_zero _
  have h1 : |ε ^ 2 * fderiv ℝ Q x (1, (0, 0), 0)| ≤ 1 / 2 := by
    rw [show ε ^ 2 * fderiv ℝ Q x (1, (0, 0), 0) = ε * (ε * fderiv ℝ Q x (1, (0, 0), 0)) by ring,
      abs_mul, abs_of_nonneg hε, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hQt x) hε).trans hMε
  rw [fderiv_baseFamilyOuterHeight ε c₀ hQ hH, h0]
  intro he
  change -(1 : ℝ) + ε ^ 2 * fderiv ℝ Q x (1, (0, 0), 0) + ε ^ 3 * 0 = 0 at he
  have := (abs_le.mp h1).2
  linarith only [he, this]

/-- Part of the bounds in Section 6.2 for the coefficients of (6.6), for the outgoing graph, at zero
shift: there are `R ≥ 1`, `εmax > 0` and a transport constant such that for `ε < εmax`, an exponent
`α ≤ ε⁵`, graph data with constant `M` and `R₀ ≥ R`, `FiniteAcousticOutgoingCoefficientEstimates`
holds on the caps at every parameter `t ∈ [ε² R₀, 3/2]` and every state of norm at most `ε⁴`: the
clock coefficient is at least `t / 3`, the spatial principal block is bounded above by `4`, and the
slow transport is bounded. No upper clock bound and no mixed derivative bound is included. -/
theorem exists_finiteAcousticOutgoingCoefficientEstimates_baseFamilyOuter (M : ℝ) (hM : 0 ≤ M) :
    ∃ Rmin ≥ (1 : ℝ), ∃ εmax > (0 : ℝ), ∃ Ctr ≥ (0 : ℝ),
    ∀ {ε α L J c₀ R₀ : ℝ} (Ω : Angles) (Q : Phys → ℝ) (H : Angles × Space → ℝ)
      (profile q : Phys → ℝ), 0 < ε → ε < εmax → 0 ≤ α → α ≤ ε ^ 5 → |L| ≤ 1 → 0 < J →
      Rmin ≤ R₀ → BaseFamilyOuterGraphData M ε J c₀ Ω Q H profile q →
    ∀ (pole y : UnitSphere) (θ : Angles), (y : Space) ∈ acousticSphericalCap pole (1 / 4) →
    ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ u : Vec, ‖u‖ ≤ ε ^ 4 →
      FiniteAcousticOutgoingCoefficientEstimates ε α L 0 Ctr t
        (acousticCapBackground pole y
          (acousticPhysicalTensorBackground .outgoing ε J Ω
            (baseFamilyOuterHeight ε c₀ Q H) profile (t, θ, (y : Space))), u) := by
  have hM₁ : 0 < M + 1 := by linarith only [hM]
  refine ⟨30 * (M + 1) ^ 2, by nlinarith only [hM], 1 / (100 * (M + 1)), by positivity,
    4 * (4 * M + 30), by positivity, ?_⟩
  intro ε α L J c₀ R₀ Ω Q H profile q hε hεm hα hαε hL hJ hR₀ h pole y θ hy t ht u hu
  have hsmall : ε * (100 * (M + 1)) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hεm
  have hMε : M * ε ≤ 1 / 100 := by nlinarith only [hsmall, hε, hM]
  have hε₁ : ε ≤ 1 / 100 := by nlinarith only [hsmall, hε, hM]
  have hε₁' : ε ≤ 1 := hε₁.trans (by norm_num)
  have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε, hε₁']
  have hε4 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε₁' (by norm_num)
  have htR : ε ^ 2 * (30 * (M + 1) ^ 2) ≤ t :=
    (mul_le_mul_of_nonneg_left hR₀ (sq_nonneg ε)).trans ht.1
  have hR1 : (1 : ℝ) ≤ 30 * (M + 1) ^ 2 := by nlinarith only [hM]
  have htε : ε ^ 2 ≤ t := by
    refine le_trans ?_ htR
    exact le_mul_of_one_le_right (sq_nonneg ε) hR1
  have hs : t ∈ Icc (0 : ℝ) (3 / 2) := ⟨(sq_nonneg ε).trans htε, ht.2⟩
  set B := baseFamilyOuterHeight ε c₀ Q H with hBd
  set x : Phys := (t, θ, (y : Space)) with hx
  set κ := B x with hκd
  have hBs : |κ - (1 - t)| ≤ 3 * M * ε ^ 2 := h.abs_height_sub_le hε.le hε₁' hs θ y
  have hMε2 : M * ε ^ 2 ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left hε2 hM).trans hMε
  have hκI : κ ∈ Icc (-2 : ℝ) 2 := by
    have := abs_le.mp hBs
    constructor <;> linarith only [this.1, this.2, hMε2, hs.1, hs.2]
  have h1t : (1 - t) ∈ Icc (-2 : ℝ) 2 := by
    constructor <;> linarith only [hs.1, hs.2]
  have hspeed := h.abs_height_time_add_one_le hε.le hs θ y
  set p : FiniteAcousticPoint := (acousticCapBackground pole y
    (acousticPhysicalTensorBackground .outgoing ε J Ω B profile x), u) with hp
  have hd : p.speed = -(fderiv ℝ B x (1, (0, 0), 0)) := rfl
  have hdI : p.speed ∈ Icc (1 / 2 : ℝ) 2 := by
    have := abs_le.mp hspeed
    rw [hd]
    constructor <;> linarith only [this.1, this.2, hMε]
  have hheight : p.height = κ := rfl
  have hsphere : p.sphere = y := rfl
  have hframe : p.frame = acousticCapRotationCoordinates pole y := rfl
  have hshear0 : p.shear 0 = fderiv ℝ B x (0, Ω, 0) := rfl
  have hshear : ∀ j : Fin 3, p.shear j.succ =
      fderiv ℝ B x (0, (0, 0), J⁻¹ • acousticOuterRotationVector (y : Space) j) := fun _ => rfl
  -- the graph gradient
  have hτ₀ : ε⁻¹ * p.shear 0 = ε * q (1 - t, θ, (y : Space)) +
      ε ^ 2 * fderiv ℝ H (θ, (y : Space)) (Ω, 0) := by
    rw [hshear0, hBd, fderiv_baseFamilyOuterHeight ε c₀ h.Q_smooth h.H_smooth, hx,
      h.Q_clock t hs θ y]
    change ε⁻¹ * (-0 + ε ^ 2 * q (1 - t, θ, (y : Space)) +
      ε ^ 3 * fderiv ℝ H (θ, (y : Space)) (Ω, 0)) = _
    field_simp
    ring
  have hτ₀b : |ε⁻¹ * p.shear 0| ≤ 4 * M * ε := by
    rw [hτ₀]
    have e1 : |ε * q (1 - t, θ, (y : Space))| ≤ ε * M := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (h.q_bound _ h1t θ y) hε.le
    have e2 : |ε ^ 2 * fderiv ℝ H (θ, (y : Space)) (Ω, 0)| ≤ ε * M := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul hε2 (h.H_clock θ y) (abs_nonneg _) hε.le
    have := abs_add_le (ε * q (1 - t, θ, (y : Space)))
      (ε ^ 2 * fderiv ℝ H (θ, (y : Space)) (Ω, 0))
    have := mul_nonneg hM hε.le
    linarith
  have hτ : ∀ i : Fin 2, |ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ| ≤ 4 * M * ε := by
    intro i
    set f := acousticCapFrame pole y i with hf
    have hfn : ‖f‖ = 1 := (acousticCapFrame_orthonormal pole y hy).1 i.succ
    have hsum : ∑ j : Fin 3, p.frame i j * p.shear j.succ =
        fderiv ℝ B x (0, (0, 0), J⁻¹ • f) := by
      rw [hf, ← acousticCapRotationCoordinates_resolve pole y hy J i]
      have he : ((0, (0, 0), ∑ j, acousticCapRotationCoordinates pole y i j •
            (J⁻¹ • acousticOuterRotationVector (y : Space) j)) : Phys) =
          ∑ j, acousticCapRotationCoordinates pole y i j •
            ((0, (0, 0), J⁻¹ • acousticOuterRotationVector (y : Space) j) : Phys) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [Prod.fst_sum, Prod.snd_sum]
      rw [he, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, smul_eq_mul, hshear, hframe]
    have hsmul : ((0, (0, 0), J⁻¹ • f) : Phys) = J⁻¹ • ((0, (0, 0), f) : Phys) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    have hval : ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ =
        ε * (J⁻¹ * fderiv ℝ Q x (0, (0, 0), f)) +
          ε ^ 2 * (J⁻¹ * fderiv ℝ H (θ, (y : Space)) ((0, 0), f)) := by
      rw [hsum, hsmul, map_smul, smul_eq_mul, hBd,
        fderiv_baseFamilyOuterHeight ε c₀ h.Q_smooth h.H_smooth]
      change ε⁻¹ * (J⁻¹ * (-0 + ε ^ 2 * fderiv ℝ Q x (0, (0, 0), f) +
        ε ^ 3 * fderiv ℝ H (θ, (y : Space)) ((0, 0), f))) = _
      field_simp
      ring
    have hJ' : ∀ z : ℝ, |z| ≤ M * J → |J⁻¹ * z| ≤ M := fun z hz => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hJ), inv_mul_le_iff₀ hJ, mul_comm J]
      exact hz
    have e1 : |ε * (J⁻¹ * fderiv ℝ Q x (0, (0, 0), f))| ≤ ε * M := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hJ' _ (h.Q_angle t hs θ y f hfn)) hε.le
    have e2 : |ε ^ 2 * (J⁻¹ * fderiv ℝ H (θ, (y : Space)) ((0, 0), f))| ≤ ε * M := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul hε2 (hJ' _ (h.H_angle θ y f hfn)) (abs_nonneg _) hε.le
    rw [hval]
    refine (abs_add_le _ _).trans ?_
    have := mul_nonneg hM hε.le
    linarith only [e1, e2, this]
  -- the trial state
  have hui : ∀ i, |u i| ≤ ε ^ 4 := fun i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm u i).trans hu
  set v := finiteGraphOrdinaryVelocity ε (FiniteGraphNormalization.outgoing.eta ε) (u 1)
    (fun i : Fin 4 => u i.succ.succ) with hv
  have hvb : |v| ≤ 2 * ε ^ 4 := by
    have he : v = u 1 - ε ^ 2 * u 2 := by
      rw [hv]
      unfold finiteGraphOrdinaryVelocity FiniteGraphNormalization.eta
      have hw : finiteGraphWeight ε 0 = ε ^ 2 := by simp [finiteGraphWeight]
      rw [hw]
      change u 1 - ε ^ 4 * (ε ^ 2)⁻¹ * u 2 = _
      field_simp
    rw [he]
    refine (abs_sub _ _).trans ?_
    have h2 : |ε ^ 2 * u 2| ≤ ε ^ 4 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ hε.le hε₁')).trans (hui 2)
    linarith only [h2, hui 1]
  have hjet := finiteAcousticPointJet_outgoing_eq hε.ne' p
    (lt_of_lt_of_le (by norm_num) hdI.1).ne' rfl
  dsimp only at hjet
  have hp2 : p.2 = u := rfl
  rw [hp2, ← hv] at hjet
  -- the reference jet
  have hdir0 : acousticPhysicalProfileDirections ε J Ω
      (acousticCapPhysicalDirections pole y 0) = ((1, (0, 0), 0) : Phys) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, Prod.ext_iff]
  have hdir1 : acousticPhysicalProfileDirections ε J Ω
      (acousticCapPhysicalDirections pole y 1) = ε⁻¹ • ((0, Ω, 0) : Phys) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection]
  have hdir2 : ∀ i : Fin 2, acousticPhysicalProfileDirections ε J Ω
      (acousticCapPhysicalDirections pole y i.succ.succ) =
      (ε * J)⁻¹ • ((0, (0, 0), acousticCapFrame pole y i) : Phys) := by
    intro i
    rw [acousticCapPhysicalDirections_angular]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, Prod.ext_iff]
  set z : Phys := (κ, θ, (y : Space)) with hz
  have hprev : ∀ w, acousticPhysicalProfileDifferential ε J Ω profile (B x, x.2) w =
      fderiv ℝ profile z (acousticPhysicalProfileDirections ε J Ω w) := fun _ => rfl
  have hR0 : p.prevFirst.1 = 2 * fderiv ℝ profile z (1, (0, 0), 0) := by
    change 2 * acousticPhysicalProfileDifferential ε J Ω profile (B x, x.2)
      (acousticCapPhysicalDirections pole y 0) = _
    rw [hprev, hdir0]
  have hGa0 : |p.prevFirst.2.1| ≤ M * ε := by
    change |acousticPhysicalProfileDifferential ε J Ω profile (B x, x.2)
      (acousticCapPhysicalDirections pole y 1)| ≤ _
    rw [hprev, hdir1, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hε),
      inv_mul_le_iff₀ hε]
    refine (h.clock_gradient κ hκI θ y).trans (le_of_eq ?_)
    ring
  have hG0 : ∀ i : Fin 2, |acousticPhysicalProfileDifferential ε J Ω profile (B x, x.2)
      (acousticCapPhysicalDirections pole y i.succ.succ)| ≤ M * ε := by
    intro i
    have hfn : ‖acousticCapFrame pole y i‖ = 1 :=
      (acousticCapFrame_orthonormal pole y hy).1 i.succ
    have hεJ : 0 < ε * J := mul_pos hε hJ
    rw [hprev, hdir2, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hεJ),
      inv_mul_le_iff₀ hεJ]
    refine (h.angle_gradient κ hκI θ y _ hfn).trans (le_of_eq ?_)
    ring
  have hG10 : |p.prevFirst.2.2.1| ≤ M * ε := hG0 0
  have hG20 : |p.prevFirst.2.2.2| ≤ M * ε := hG0 1
  -- the actual jet
  have hrad := h.radial_velocity κ hκI θ y
  rw [← hz, ← hR0] at hrad
  have hqκ : |ε * q z| ≤ 1 / 100 := by
    rw [abs_mul, abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_left (h.q_bound κ hκI θ y) hε.le).trans ?_
    rwa [mul_comm]
  have hv1 : 2 * ε ^ 4 ≤ 1 / 100 := by
    have h2 : ε ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hε.le hε₁ 4
    have h3 : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 200 := by norm_num
    linarith only [h2, h3]
  have hτv : ∀ a : ℝ, |a| ≤ 4 * M * ε → |a * v / 2| ≤ 1 / 100 := by
    intro a ha
    have h4 : |a| ≤ 1 := ha.trans (by linarith only [hMε])
    rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h5 := mul_le_mul h4 hvb (abs_nonneg _) zero_le_one
    linarith only [h5, hv1]
  have hXu : ∀ i : Fin 2, |∑ j : Fin 3, p.frame i j * u j.succ.succ.succ| ≤ 3 * ε ^ 4 := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]))
    rw [abs_mul, hframe]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_acousticCapRotationCoordinates_le pole y hy i j)).trans (hui _)
  have hjet1 : (finiteAcousticPointJet .outgoing ε 0 p).1 = p.prevFirst.1 + v := by rw [hjet]
  have hRδ : |(finiteAcousticPointJet .outgoing ε 0 p).1 - 1| ≤ 1 / 2 := by
    rw [hjet1]
    have h1 := abs_le.mp hrad
    have h2 := abs_le.mp hqκ
    have h3 := abs_le.mp hvb
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hv1, hMε2]
  have hRI : (finiteAcousticPointJet .outgoing ε 0 p).1 ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have := abs_le.mp hRδ
    constructor <;> linarith only [this.1, this.2]
  have hGa : |(finiteAcousticPointJet .outgoing ε 0 p).2.1| ≤ 1 := by
    rw [hjet]
    change |p.prevFirst.2.1 - (ε⁻¹ * p.shear 0) * v / 2 - (ε ^ 2)⁻¹ * u 2| ≤ 1
    have h2 : |(ε ^ 2)⁻¹ * u 2| ≤ 1 / 100 := by
      have hε20 : 0 < ε ^ 2 := pow_pos hε 2
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε20), inv_mul_le_iff₀ hε20]
      refine (hui 2).trans ?_
      have h6 : ε ^ 2 ≤ 1 / 100 := hε2.trans hε₁
      have := mul_le_mul_of_nonneg_left h6 (sq_nonneg ε)
      linarith only [this]
    refine (abs_sub _ _).trans ?_
    have := (abs_sub p.prevFirst.2.1 ((ε⁻¹ * p.shear 0) * v / 2))
    linarith only [this, hGa0, hτv _ hτ₀b, h2, hMε]
  have hGi : ∀ (i : Fin 2) (g : ℝ), |g| ≤ M * ε →
      |g - (ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ) * v / 2 -
        ∑ j : Fin 3, p.frame i j * u j.succ.succ.succ| ≤ 1 := by
    intro i g hg
    refine (abs_sub _ _).trans ?_
    have h1 := abs_sub g ((ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ) * v / 2)
    linarith only [h1, hg, hτv _ (hτ i), hXu i, hv1, hMε, pow_nonneg hε.le 4]
  have hG₁ : |(finiteAcousticPointJet .outgoing ε 0 p).2.2.1| ≤ 1 := by
    rw [hjet]; exact hGi 0 _ hG10
  have hG₂ : |(finiteAcousticPointJet .outgoing ε 0 p).2.2.2| ≤ 1 := by
    rw [hjet]; exact hGi 1 _ hG20
  -- the leading tilt
  have hlead : t / 2 ≤ 1 / (finiteAcousticPointJet .outgoing ε 0 p).1 - p.height +
      ε⁻¹ * p.shear 0 -
      ((ε⁻¹ * ∑ j : Fin 3, p.frame 0 j * p.shear j.succ) ^ 2 +
        (ε⁻¹ * ∑ j : Fin 3, p.frame 1 j * p.shear j.succ) ^ 2) / 4 := by
    set R := (finiteAcousticPointJet .outgoing ε 0 p).1 with hRd
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hRI.1
    have hinv : 2 - R ≤ 1 / R := by
      rw [le_div_iff₀ hRpos]
      nlinarith only [sq_nonneg (R - 1)]
    have hsq : ∀ i : Fin 2,
        (ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ) ^ 2 ≤ 16 * M ^ 2 * ε ^ 2 := by
      intro i
      have := pow_le_pow_left₀ (abs_nonneg _) (hτ i) 2
      rw [sq_abs] at this
      refine this.trans (le_of_eq ?_)
      ring
    have hqd : ε * |q (1 - t, θ, (y : Space)) - q z| ≤ 3 * M ^ 2 * ε ^ 2 := by
      refine (h.q_radial _ h1t κ hκI θ y).trans ?_
      rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hBs hM).trans (le_of_eq (by ring))
    have hqd' : |ε * q (1 - t, θ, (y : Space)) - ε * q z| ≤ 3 * M ^ 2 * ε ^ 2 := by
      rwa [← mul_sub, abs_mul, abs_of_pos hε]
    have hHc : |ε ^ 2 * fderiv ℝ H (θ, (y : Space)) (Ω, 0)| ≤ M * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm]
      exact mul_le_mul_of_nonneg_right (h.H_clock θ y) (sq_nonneg ε)
    have hvb' : |v| ≤ 2 * ε ^ 2 := hvb.trans (by linarith only [hε4])
    have e1 := (abs_le.mp hBs).2
    have e2 := (abs_le.mp hrad).2
    have e3 := (abs_le.mp hqd').1
    have e4 := (abs_le.mp hHc).1
    have e5 := (abs_le.mp hvb').2
    have hR1' : R = p.prevFirst.1 + v := hjet1
    have htR' : (22 * M ^ 2 + 10 * M + 4) * ε ^ 2 ≤ t := by
      refine le_trans ?_ htR
      rw [mul_comm (ε ^ 2)]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hM]) (sq_nonneg ε)
    rw [hheight, hτ₀]
    have h0 := hsq 0
    have h1 := hsq 1
    have hε20 := sq_nonneg ε
    have hMe := mul_nonneg hM hε20
    have hM2e := mul_nonneg (sq_nonneg M) hε20
    linarith only [hinv, e1, e2, e3, e4, e5, hR1', htR', h0, h1, hε20, hMe, hM2e]
  have hK : 0 ≤ 4 * M := by linarith only [hM]
  have hKε : 4 * M * ε ≤ 1 := by linarith only [hMε]
  refine finiteAcousticOutgoingCoefficientEstimates_of_jet hε hε₁ hα hαε hL hK hKε p hdI
    (abs_le.mpr hκI) (fun w => ?_) hRI hGa hG₁ hG₂ hτ₀b (hτ 0) (hτ 1) htε hlead
  rw [hframe, hsphere]
  exact acousticCapRotationCoordinates_contraction pole y hy w

end NLW
