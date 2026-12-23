module

public import NLW.Acoustic.FiniteNonlinearTopOrder
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteClock
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

namespace NLW

open Metric Set
open scoped BigOperators Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Array6" => Fin 6 → ℝ

private theorem continuousOn_finiteAcoustic_sum
    {Y E ι : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {s : Set Y}
    (u : Finset ι) {f : ι → Y → E}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun y => ∑ i ∈ u, f i y) s := by
  classical
  induction u using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (continuousOn_const : ContinuousOn (fun _ : Y => (0 : E)) s)
  | @insert i u hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i u)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem continuousOn_finiteAcoustic_mulVec
    {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    {A : Y → Fin 6 → Fin 6 → ℝ} {z : Y → Array6}
    (hA : ContinuousOn A s) (hz : ContinuousOn z s) :
    ContinuousOn (fun y => Matrix.of (A y) *ᵥ z y) s := by
  apply continuousOn_pi.2
  intro i
  change ContinuousOn (fun y => ∑ j : Fin 6, A y i j * z y j) s
  apply continuousOn_finiteAcoustic_sum Finset.univ
  intro j _
  exact ((continuous_apply j).comp_continuousOn
    ((continuous_apply i).comp_continuousOn hA)).mul
    ((continuous_apply j).comp_continuousOn hz)

private theorem continuous_finiteAcoustic_clockDirection
    (Ω : ℝ × ℝ) (j : Fin 4) :
    Continuous (fun d : Letter → Array6 => finiteAcousticClockDirections Ω d j) := by
  have hd (i : Letter) : Continuous (fun d : Letter → Array6 => d i) :=
    continuous_apply i
  fin_cases j
  · exact ((hd (.inl 0)).const_smul Ω.1).add ((hd (.inl 1)).const_smul Ω.2)
  · exact hd (.inr 0)
  · exact hd (.inr 1)
  · exact hd (.inr 2)

/-- Compact point data and uniform mass coercivity bound every solution of the
point equation when the first tangential values are bounded. -/
theorem exists_finiteAcousticPointVelocity_uniformBound
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ) {c : ℝ} (hc : 0 < c)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Array6, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ K, ∀ d : Letter → Array6, (∀ j, ‖d j‖ ≤ L) →
        ∀ V : Array6,
          (let C := finiteAcousticPointCoefficients mode ε α ℓ δ γ p
           (Matrix.of C.1 *ᵥ V) +
             (∑ j, Matrix.of (C.2.1 j) *ᵥ finiteAcousticClockDirections Ω d j) =
             (Matrix.of C.2.2.1 *ᵥ p.2) + C.2.2.2) →
          ‖V‖ ≤ M := by
  let Y := FiniteAcousticPoint × (Letter → Array6)
  let S : Set Y := K ×ˢ closedBall (0 : Letter → Array6) L
  let C := fun q : Y => finiteAcousticPointCoefficients mode ε α ℓ δ γ q.1
  let R := fun q : Y =>
    (Matrix.of (C q).2.2.1 *ᵥ q.1.2) + (C q).2.2.2 -
      (∑ j, Matrix.of ((C q).2.1 j) *ᵥ finiteAcousticClockDirections Ω q.2 j)
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have hC : ContinuousOn C S :=
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).continuousOn.comp
      continuous_fst.continuousOn (fun _ hq => hKU hq.1)
  have hState : ContinuousOn (fun q : Y => q.1.2) S :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hFlux (j : Fin 4) :
      ContinuousOn (fun q : Y =>
        Matrix.of ((C q).2.1 j) *ᵥ finiteAcousticClockDirections Ω q.2 j) S :=
    continuousOn_finiteAcoustic_mulVec
      ((continuous_apply j).comp_continuousOn hC.snd.fst)
      (((continuous_finiteAcoustic_clockDirection Ω j).comp continuous_snd).continuousOn)
  have hR : ContinuousOn R S :=
    ((continuousOn_finiteAcoustic_mulVec hC.snd.snd.fst hState).add
      hC.snd.snd.snd).sub
      (continuousOn_finiteAcoustic_sum Finset.univ (fun j _ => hFlux j))
  obtain ⟨B, hB⟩ :=
    (hS.image_of_continuousOn (continuous_norm.comp_continuousOn hR)).bddAbove
  let D : ℝ := max 0 B
  have hD : 0 ≤ D := le_max_left 0 B
  have hM : 0 ≤ 6 * D / c := div_nonneg (mul_nonneg (by norm_num) hD) hc.le
  refine ⟨6 * D / c, hM, ?_⟩
  intro p hp d hd V hEq
  have hL : 0 ≤ L := (norm_nonneg (d (.inl 0))).trans (hd (.inl 0))
  have hpd : (p, d) ∈ S :=
    ⟨hp, by
      rw [mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hL).2 hd⟩
  have hRD : ‖R (p, d)‖ ≤ D :=
    (hB (Set.mem_image_of_mem (fun q : Y => ‖R q‖) hpd)).trans (le_max_right 0 B)
  have hEq' : Matrix.of (C (p, d)).1 *ᵥ V = R (p, d) :=
    eq_sub_iff_add_eq.mpr hEq
  let Q : ℝ := ∑ i, V i ^ 2
  have hCoercive : c * Q ≤ V ⬝ᵥ R (p, d) := by
    rw [← hEq']
    exact hMass p hp V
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
  have hDot : V ⬝ᵥ R (p, d) ≤ 6 * ‖V‖ * D := by
    calc
      V ⬝ᵥ R (p, d) = ∑ i : Fin 6, V i * R (p, d) i := rfl
      _ ≤ ∑ _i : Fin 6, ‖V‖ * D := by
        apply Finset.sum_le_sum
        intro i _
        have hi : |V i| ≤ ‖V‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm V i
        have hj : |R (p, d) i| ≤ D := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (R (p, d)) i).trans hRD
        calc
          V i * R (p, d) i ≤ |V i * R (p, d) i| := le_abs_self _
          _ = |V i| * |R (p, d) i| := abs_mul _ _
          _ ≤ ‖V‖ * D := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
      _ = 6 * ‖V‖ * D := by simp [nsmul_eq_mul, mul_assoc]
  by_cases hv : ‖V‖ = 0
  · simpa only [hv] using hM
  · have hv' : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    apply (le_div_iff₀ hc).2
    apply (mul_le_mul_iff_left₀ hv').mp
    calc
      ‖V‖ * c * ‖V‖ = c * ‖V‖ ^ 2 := by ring
      _ ≤ c * Q := mul_le_mul_of_nonneg_left hNormSq hc.le
      _ ≤ V ⬝ᵥ R (p, d) := hCoercive
      _ ≤ 6 * ‖V‖ * D := hDot
      _ = (6 * D) * ‖V‖ := by ring

/-- The same bound applies at every time and point of a local evolution where
the state belongs to the compact set and the first word values obey the bound. -/
theorem exists_finiteAcousticLocalEvolution_velocity_uniformBound
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) {c : ℝ} (hc : 0 < c)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Array6, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (B : ℝ → C(X, FiniteAcousticBackground)) (a b : ℝ) (k : ℕ)
        (g : C(X, Array6)) (G : List Letter → ℝ → C(X, Array6))
        (V : ℝ → C(X, Array6)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V →
        ∀ t ∈ Icc a b, ∀ x : X, (B t x, G [] t x) ∈ K →
          (∀ j : Letter, ‖G [j] t x‖ ≤ L) → ‖V t x‖ ≤ M := by
  obtain ⟨M, hM, hBound⟩ :=
    exists_finiteAcousticPointVelocity_uniformBound mode hε α ℓ δ γ Ω hc hK hKU hMass L
  refine ⟨M, hM, ?_⟩
  intro B a b k g G V hEvolution t ht x hx hd
  unfold FiniteAcousticLocalEvolution at hEvolution
  have ht' := hEvolution.2.2.2.2 t ht
  let p : C(X, FiniteAcousticPoint) := (B t).prodMk (G [] t)
  have hp (y : X) : p y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    (ht'.2 y).1
  let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p
  let A := finiteAcousticPointCoefficients mode ε α ℓ δ γ (p x)
  have hC : (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x) = A :=
    finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ p hp x
  have h₁ : C.1 x = A.1 := congrArg Prod.fst hC
  have h₂ : (fun j => C.2.1 j x) = A.2.1 := congrArg (fun a => a.2.1) hC
  have h₃ : C.2.2.1 x = A.2.2.1 := congrArg (fun a => a.2.2.1) hC
  have h₄ : C.2.2.2 x = A.2.2.2 := congrArg (fun a => a.2.2.2) hC
  apply hBound (p x) hx (fun j => G [j] t x) hd (V t x)
  change (Matrix.of A.1 *ᵥ V t x) +
    (∑ j, Matrix.of (A.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
    (Matrix.of A.2.2.1 *ᵥ G [] t x) + A.2.2.2
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  exact (ht'.2 x).2.2

end NLW
