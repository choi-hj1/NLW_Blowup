module

public import NLW.Acoustic.FinitePhysicalUniformVelocity
import all NLW.Acoustic.FinitePhysicalUniformVelocity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace NLW

open Filter Metric Set
open scoped BigOperators Matrix Topology

local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Array6" => Fin 6 → ℝ

private theorem norm_le_finiteAcoustic_mulVec_of_coercive
    {c : ℝ} (hc : 0 < c) {A : Matrix (Fin 6) (Fin 6) ℝ}
    (hMass : ∀ z : Array6, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (A *ᵥ z))
    {V R : Array6} (hEq : A *ᵥ V = R) :
    ‖V‖ ≤ 6 * ‖R‖ / c := by
  let Q : ℝ := ∑ i, V i ^ 2
  have hCoercive : c * Q ≤ V ⬝ᵥ R := by
    rw [← hEq]
    exact hMass V
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg (V i))
  have hNorm : ‖V‖ ≤ Real.sqrt Q := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg Q)).2
    intro i
    have hi : V i ^ 2 ≤ Q :=
      Finset.single_le_sum (fun j _ => sq_nonneg (V j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg Q)).mp
    simpa only [sq_abs, Real.sq_sqrt hQ] using hi
  have hNormSq : ‖V‖ ^ 2 ≤ Q := by
    rw [← Real.sq_sqrt hQ]
    exact (sq_le_sq₀ (norm_nonneg V) (Real.sqrt_nonneg Q)).mpr hNorm
  have hDot : V ⬝ᵥ R ≤ 6 * ‖V‖ * ‖R‖ := by
    calc
      V ⬝ᵥ R = ∑ i : Fin 6, V i * R i := rfl
      _ ≤ ∑ _i : Fin 6, ‖V‖ * ‖R‖ := by
        apply Finset.sum_le_sum
        intro i _
        have hi : |V i| ≤ ‖V‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm V i
        have hj : |R i| ≤ ‖R‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm R i
        calc
          V i * R i ≤ |V i * R i| := le_abs_self _
          _ = |V i| * |R i| := abs_mul _ _
          _ ≤ ‖V‖ * ‖R‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
      _ = 6 * ‖V‖ * ‖R‖ := by simp [nsmul_eq_mul, mul_assoc]
  by_cases hv : ‖V‖ = 0
  · rw [hv]
    exact div_nonneg (mul_nonneg (by norm_num) (norm_nonneg R)) hc.le
  · have hv' : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    apply (le_div_iff₀ hc).2
    apply (mul_le_mul_iff_left₀ hv').mp
    calc
      ‖V‖ * c * ‖V‖ = c * ‖V‖ ^ 2 := by ring
      _ ≤ c * Q := mul_le_mul_of_nonneg_left hNormSq hc.le
      _ ≤ V ⬝ᵥ R := hCoercive
      _ ≤ 6 * ‖V‖ * ‖R‖ := hDot
      _ = (6 * ‖R‖) * ‖V‖ := by ring

/-- Continuous point and tangential data give continuous point velocities on any
set where the point equation holds and the mass matrices are uniformly coercive. -/
theorem continuousOn_finiteAcousticPointVelocity
    {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ) {c : ℝ} (hc : 0 < c)
    {p : Y → FiniteAcousticPoint} {d : Y → Letter → Array6} {V : Y → Array6}
    (hp : ContinuousOn p S) (hd : ContinuousOn d S)
    (hDomain : ∀ y ∈ S, p y ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ y ∈ S, ∀ z : Array6, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p y)).1 *ᵥ z))
    (hEq : ∀ y ∈ S,
      let C := finiteAcousticPointCoefficients mode ε α ℓ δ γ (p y)
      (Matrix.of C.1 *ᵥ V y) +
        (∑ j, Matrix.of (C.2.1 j) *ᵥ finiteAcousticClockDirections Ω (d y) j) =
        (Matrix.of C.2.2.1 *ᵥ (p y).2) + C.2.2.2) :
    ContinuousOn V S := by
  let C := fun y : Y => finiteAcousticPointCoefficients mode ε α ℓ δ γ (p y)
  let R := fun y : Y =>
    (Matrix.of (C y).2.2.1 *ᵥ (p y).2) + (C y).2.2.2 -
      (∑ j, Matrix.of ((C y).2.1 j) *ᵥ finiteAcousticClockDirections Ω (d y) j)
  have hC : ContinuousOn C S :=
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).continuousOn.comp
      hp hDomain
  have hState : ContinuousOn (fun y : Y => (p y).2) S :=
    continuous_snd.comp_continuousOn hp
  have hFlux (j : Fin 4) :
      ContinuousOn (fun y : Y =>
        Matrix.of ((C y).2.1 j) *ᵥ finiteAcousticClockDirections Ω (d y) j) S :=
    continuousOn_finiteAcoustic_mulVec
      ((continuous_apply j).comp_continuousOn hC.snd.fst)
      ((continuous_finiteAcoustic_clockDirection Ω j).comp_continuousOn hd)
  have hR : ContinuousOn R S :=
    ((continuousOn_finiteAcoustic_mulVec hC.snd.snd.fst hState).add
      hC.snd.snd.snd).sub
      (continuousOn_finiteAcoustic_sum Finset.univ (fun j _ => hFlux j))
  have hEq' (y : Y) (hy : y ∈ S) : Matrix.of (C y).1 *ᵥ V y = R y :=
    eq_sub_iff_add_eq.mpr (hEq y hy)
  intro y₀ hy₀
  let W : Y → Array6 := fun y => R y - Matrix.of (C y).1 *ᵥ V y₀
  have hW : ContinuousOn W S :=
    hR.sub (continuousOn_finiteAcoustic_mulVec hC.fst continuousOn_const)
  have hW₀ : W y₀ = 0 := by
    change R y₀ - Matrix.of (C y₀).1 *ᵥ V y₀ = 0
    exact sub_eq_zero.mpr (hEq' y₀ hy₀).symm
  let b : Y → ℝ := fun y => 6 * ‖W y‖ / c
  have hb : ContinuousOn b S := by
    change ContinuousOn (fun y => 6 * ‖W y‖ / c) S
    simpa only [div_eq_mul_inv, Pi.mul_def, Function.comp_def] using
      (((continuousOn_const : ContinuousOn (fun _ : Y => (6 : ℝ)) S).mul
        (continuous_norm.comp_continuousOn hW)).mul
        (continuousOn_const : ContinuousOn (fun _ : Y => c⁻¹) S))
  have hb₀ : b y₀ = 0 := by
    change 6 * ‖W y₀‖ / c = 0
    rw [hW₀, norm_zero, mul_zero, zero_div]
  have hBound (y : Y) (hy : y ∈ S) : ‖V y - V y₀‖ ≤ b y := by
    have hDiff : Matrix.of (C y).1 *ᵥ (V y - V y₀) = W y := by
      change Matrix.of (C y).1 *ᵥ (V y - V y₀) =
        R y - Matrix.of (C y).1 *ᵥ V y₀
      rw [Matrix.mulVec_sub, hEq' y hy]
    exact norm_le_finiteAcoustic_mulVec_of_coercive hc (hMass y hy) hDiff
  have hbWithin : Tendsto b (𝓝[S] y₀) (𝓝 (b y₀)) := hb y₀ hy₀
  change Tendsto V (𝓝[S] y₀) (𝓝 (V y₀))
  apply Metric.tendsto_nhds.2
  intro η hη
  have hSmall : ∀ᶠ y in 𝓝[S] y₀, dist (b y) (b y₀) < η :=
    Metric.tendsto_nhds.1 hbWithin η hη
  have hMem : ∀ᶠ y in 𝓝[S] y₀, y ∈ S := self_mem_nhdsWithin
  refine (hMem.and hSmall).mono ?_
  intro y hy
  calc
    dist (V y) (V y₀) = ‖V y - V y₀‖ := dist_eq_norm _ _
    _ ≤ b y := hBound y hy.1
    _ ≤ ‖b y‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ = dist (b y) (b y₀) := by rw [hb₀, dist_zero_right]
    _ < η := hy.2

end NLW
