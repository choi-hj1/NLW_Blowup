module

public import NLW.Oscillator.SmallGeneratorBounds
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Oscillator.LinearEvolution
import NLW.Oscillator.LinearJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Determinant and zero-frequency jet of a real matrix evolution

A trace-zero generator preserves the determinant of a two-dimensional fundamental
matrix. When the generator vanishes at zero parameter, the zero slice is the identity
and the first parameter derivative is the integral of the linearized generator.
-/

public section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private noncomputable def matrixEvolutionMul : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  (LinearMap.mul ℝ Mat).mkContinuous₂ 2 fun A M => by
    apply (Matrix.norm_le_iff (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (norm_nonneg _))).mpr
    intro i j
    change ‖(A * M) i j‖ ≤ _
    rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_mul] <;>
      exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm M)
        (norm_nonneg _) (norm_nonneg _)

/-- The derivative of a matrix-valued function gives the derivative of each entry. -/
theorem deriv_matrix_entry_of_hasDerivAt {M : ℝ → Mat} {D : Mat} {k : ℝ}
    (hM : HasDerivAt M D k) (i j : Fin 2) : deriv (fun u => M u i j) k = D i j :=
  (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).deriv

/-- The determinant derivative for a real two-by-two matrix evolving by left multiplication. -/
theorem hasDerivAt_det_of_matrix_ode {A : Mat} {M : ℝ → Mat} {t : ℝ}
    (hM : HasDerivAt M (A * M t) t) :
    HasDerivAt (fun s => (M s).det) (A.trace * (M t).det) t := by
  have he (i j : Fin 2) : HasDerivAt (fun s => M s i j) ((A * M t) i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j
  simp only [Matrix.det_fin_two]
  refine (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).congr_deriv ?_
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The identity-normalized evolution of a trace-zero generator has determinant one
at every time in the closed time interval. -/
theorem det_eq_one_of_matrix_ode {A M : ℝ → Mat} {a b : ℝ}
    (htrace : ∀ t ∈ Icc a b, (A t).trace = 0) (hinit : M a = 1)
    (hM : ∀ t ∈ Icc a b, HasDerivAt M (A t * M t) t) {t : ℝ} (ht : t ∈ Icc a b) :
    (M t).det = 1 := by
  have hd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt (fun r => (M r).det) 0 s := by
    simpa only [htrace s hs, zero_mul] using hasDerivAt_det_of_matrix_ode (hM s hs)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (HasDerivAt.continuousOn (fun s hs => hd s (hsub hs)))
    (fun s hs => hd s (hsub (Ioo_subset_Icc_self hs))) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hinit, Matrix.det_one] at h
  exact sub_eq_zero.mp h.symm

/-- A generator vanishing on the time interval gives the constant identity evolution there. -/
theorem matrix_evolution_eq_one_of_generator_eq_zero {A M : ℝ → Mat} {a b : ℝ}
    (hA : ∀ t ∈ Icc a b, A t = 0) (hinit : M a = 1)
    (hM : ∀ t ∈ Icc a b, HasDerivAt M (A t * M t) t) {t : ℝ} (ht : t ∈ Icc a b) :
    M t = 1 := by
  have hd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt M 0 s := by
    simpa only [hA s hs, zero_mul] using hM s hs
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (HasDerivAt.continuousOn (fun s hs => hd s (hsub hs)))
    (fun s hs => hd s (hsub (Ioo_subset_Icc_self hs))) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hinit] at h
  exact sub_eq_zero.mp h.symm

/-- Continuous time-dependent matrix coefficients give an identity-normalized
fundamental matrix at every parameter. -/
theorem exists_matrix_evolution {A : ℝ → ℝ → Mat} (hA : ∀ k, Continuous (A k)) (a : ℝ) :
    ∃ M : ℝ → ℝ → Mat, (∀ k, M k a = 1) ∧
      ∀ k t, HasDerivAt (M k) (A k t * M k t) t := by
  have h (k : ℝ) := existsUnique_global_affine_ode (matrixEvolutionMul.continuous.comp (hA k))
    (continuous_const (y := (0 : Mat))) a (1 : Mat)
  choose M hM _ using h
  exact ⟨M, fun k => (hM k).1, fun k t => by
    refine ((hM k).2 t).congr_deriv ?_
    change A k t * M k t + 0 = A k t * M k t
    exact add_zero _⟩

/-- Two matrix evolutions with the same initial matrix agree on the time interval. -/
theorem eqOn_matrix_evolution {A M N : ℝ → Mat} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hinit : M a = N a)
    (hM : ∀ t ∈ Icc a b, HasDerivWithinAt M (A t * M t) (Icc a b) t)
    (hN : ∀ t ∈ Icc a b, HasDerivWithinAt N (A t * N t) (Icc a b) t) :
    EqOn M N (Icc a b) := by
  apply eqOn_of_hasDerivWithinAt_affine_ode (g := fun _ => 0)
    (matrixEvolutionMul.continuous.comp_continuousOn hA) ⟨le_rfl, hab⟩
  · intro t ht
    refine (hM t ht).congr_deriv ?_
    change A t * M t = A t * M t + 0
    exact (add_zero _).symm
  · intro t ht
    refine (hN t ht).congr_deriv ?_
    change A t * N t = A t * N t + 0
    exact (add_zero _).symm
  · exact hinit

/-- At a parameter where the generator vanishes throughout the time interval,
the first parameter derivative of the evolution is the integral of the generator jet. -/
theorem hasDerivAt_matrix_evolution_of_generator_eq_zero
    {A A₁ M : ℝ → ℝ → Mat} {a b c d k : ℝ} (hab : a ≤ b) (hk : k ∈ Ioo c d)
    (hA : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hA₁ : ContinuousOn (fun p : ℝ × ℝ => A₁ p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hparam : ∀ u ∈ Ioo c d, ∀ s ∈ Icc a b,
      HasDerivAt (fun v => A v s) (A₁ u s) u)
    (hzero : ∀ s ∈ Icc a b, A k s = 0)
    (hinit : ∀ u ∈ Icc c d, M u a = 1)
    (hM : ∀ u ∈ Icc c d, ∀ s ∈ Icc a b, HasDerivAt (M u) (A u s * M u s) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun u => M u t) (∫ s in a..t, A₁ k s) k := by
  let G (n : ℕ) (u s : ℝ) := if n = 0 then A u s else A₁ u s
  let L (n : ℕ) (u s : ℝ) := matrixEvolutionMul (G n u s)
  have hL (n : ℕ) (_ : n ≤ 1) :
      ContinuousOn (fun p : ℝ × ℝ => L n p.1 p.2) (Icc c d ×ˢ Icc a b) := by
    by_cases hn : n = 0
    · simpa only [L, G, ite_eq_left hn, Function.comp_def] using matrixEvolutionMul.continuous.comp_continuousOn hA
    · simpa only [L, G, ite_eq_right hn, Function.comp_def] using matrixEvolutionMul.continuous.comp_continuousOn hA₁
  have hL' (n : ℕ) (hn : n < 1) (u : ℝ) (hu : u ∈ Ioo c d) (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun v => L n v s) (L (n + 1) u s) u := by
    have h : HasDerivAt (fun v => G n v s) (G (n + 1) u s) u := by
      obtain rfl := Nat.lt_one_iff.mp hn
      simpa only [G, ite_true, Nat.zero_add, ite_eq_right Nat.one_ne_zero] using hparam u hu s hs
    simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply_one] using
      (matrixEvolutionMul.hasFDerivAt.comp u h.hasFDerivAt).hasDerivAt
  obtain ⟨J, hJ₀, hJc, hJinit, hJtime, hJparam⟩ :=
    exists_linearParameterJet (Y := M) (g := fun _ _ _ => 0) hab 1 hL
      (fun _ _ => continuousOn_const) hL' (fun _ _ _ _ _ _ => hasDerivAt_const _ _)
      (fun u hu => HasDerivAt.continuousOn (hM u hu)) hinit
      (fun u hu s hs => (hM u hu s (Ioo_subset_Icc_self hs)).congr_deriv (by
        change A u s * M u s = A u s * M u s + 0
        exact (add_zero _).symm))
  have hk' := Ioo_subset_Icc_self hk
  have hidentity (s : ℝ) (hs : s ∈ Icc a b) : M k s = 1 :=
    matrix_evolution_eq_one_of_generator_eq_zero hzero (hinit k hk') (hM k hk') hs
  have htime (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (J 1 k) (A₁ k s) (Icc a b) s := by
    refine (hJtime 1 le_rfl k hk' s hs).congr_deriv ?_
    simp only [L, G, linearJetForcing, Finset.sum_range_one, Nat.choose_self,
      Nat.cast_one, one_smul, Nat.sub_self, ite_true, ite_eq_right Nat.one_ne_zero,
      hJ₀, add_zero]
    change A k s * J 1 k s + A₁ k s * M k s = A₁ k s
    rw [hzero s hs, hidentity s hs, zero_mul, mul_one, zero_add]
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hA₁k : ContinuousOn (A₁ k) (Icc a b) :=
    hA₁.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hk', hs⟩)
  have hJk : ContinuousOn (J 1 k) (Icc a b) :=
    (hJc 1 le_rfl).comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hk', hs⟩)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hJk.mono hsub)
    (fun s hs => (htime s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    ((hA₁k.mono hsub).intervalIntegrable_of_Icc ht.1)
  rw [hJinit 1 le_rfl k hk', ite_eq_right Nat.one_ne_zero, sub_zero] at heq
  have hd := (hJparam 0 Nat.zero_lt_one k hk' t ht).hasDerivAt (Icc_mem_nhds hk.1 hk.2)
  rw [hJ₀, Nat.zero_add] at hd
  exact hd.congr_deriv heq.symm

/-- For a generator with an explicit frequency factor, the zero-frequency derivative
of the evolution is the time integral of the reduced generator at zero. -/
theorem hasDerivAt_matrix_evolution_smul_zero
    {B B₁ M : ℝ → ℝ → Mat} {a b c d : ℝ} (hab : a ≤ b) (h₀ : (0 : ℝ) ∈ Ioo c d)
    (hB : ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hB₁ : ContinuousOn (fun p : ℝ × ℝ => B₁ p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hparam : ∀ u ∈ Ioo c d, ∀ s ∈ Icc a b,
      HasDerivAt (fun v => B v s) (B₁ u s) u)
    (hinit : ∀ u ∈ Icc c d, M u a = 1)
    (hM : ∀ u ∈ Icc c d, ∀ s ∈ Icc a b, HasDerivAt (M u) ((u • B u s) * M u s) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun u => M u t) (∫ s in a..t, B 0 s) 0 := by
  have hd := hasDerivAt_matrix_evolution_of_generator_eq_zero
    (A := fun u s => u • B u s) (A₁ := fun u s => u • B₁ u s + B u s) hab h₀
    (continuous_fst.continuousOn.smul hB)
    ((continuous_fst.continuousOn.smul hB₁).add hB)
    (fun u hu s hs => ((hasDerivAt_id u).smul (hparam u hu s hs)).congr_deriv (by
      rw [id_eq, one_smul]))
    (fun _ _ => zero_smul ℝ _) hinit hM ht
  simpa only [zero_smul, zero_add] using hd

/-- Jointly continuous generator jets give smooth parameter dependence, entry by entry,
at each fixed time of the closed evolution interval. -/
theorem contDiff_matrix_evolution_entry {A : ℕ → ℝ → ℝ → Mat} {M : ℝ → ℝ → Mat}
    {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ n, Continuous (fun p : ℝ × ℝ => A n p.1 p.2))
    (hparam : ∀ n u, ∀ s ∈ Icc a b, HasDerivAt (fun v => A n v s) (A (n + 1) u s) u)
    (hinit : ∀ u, M u a = 1)
    (hM : ∀ u, ∀ s ∈ Icc a b, HasDerivAt (M u) (A 0 u s * M u s) s)
    {t : ℝ} (ht : t ∈ Icc a b) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun u => M u t i j) := by
  let L (n : ℕ) (u s : ℝ) := matrixEvolutionMul (A n u s)
  apply contDiff_iff_contDiffAt.mpr
  intro k
  have hleft : k - 1 < k := sub_lt_self _ zero_lt_one
  have hright : k < k + 1 := lt_add_of_pos_right _ zero_lt_one
  have hc := contDiffOn_infty_of_hasDerivAt_affine_ode (Y := M)
    (L := L) (g := fun _ _ _ => 0) hab (hleft.trans hright)
    (fun n => (matrixEvolutionMul.continuous.comp (hA n)).continuousOn)
    (fun _ => continuousOn_const)
    (fun n u _ s hs => by
      have h := hparam n u s hs
      exact matrixEvolutionMul.hasFDerivAt.comp_hasDerivAt u h)
    (fun _ _ _ _ _ => hasDerivAt_const _ _)
    (fun u _ => HasDerivAt.continuousOn (hM u))
    (fun u _ => hinit u)
    (fun u _ s hs => (hM u s (Ioo_subset_Icc_self hs)).congr_deriv (by
      change A 0 u s * M u s = A 0 u s * M u s + 0
      exact (add_zero _).symm)) t ht
  have hk := hc.contDiffAt (Icc_mem_nhds hleft hright)
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp hk i) j)

/-- The fundamental matrix in the small-frequency coordinates has determinant one
throughout the time interval. Its zero-frequency slice is the identity. -/
theorem small_hill_evolution_det_and_zero {P g : ℝ → ℝ} {α E a b : ℝ}
    {M : ℝ → ℝ → Mat} (hinit : ∀ k, M k a = 1)
    (hM : ∀ k, ∀ t ∈ Icc a b,
      HasDerivAt (M k) (smallHillGenerator P g α E k t * M k t) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (∀ k, (M k t).det = 1) ∧ M 0 t = 1 := by
  constructor
  · intro k
    refine det_eq_one_of_matrix_ode (fun s _ => ?_) (hinit k) (hM k) ht
    rw [smallHillGenerator, Matrix.trace_smul, smallHillReducedGenerator,
      Matrix.trace_fin_two_of, add_neg_cancel, smul_zero]
  · exact matrix_evolution_eq_one_of_generator_eq_zero
      (fun s _ => smallHillGenerator_zero P g α E s) (hinit 0) (hM 0) ht

/-- The first frequency derivative of the small-frequency Hill evolution at zero
is the time integral of its reduced generator. -/
theorem hasDerivAt_small_hill_evolution_zero {P g : ℝ → ℝ} {α E a b : ℝ}
    {M : ℝ → ℝ → Mat} (hab : a ≤ b) (hP : Continuous P) (hg : Continuous g)
    (hinit : ∀ k, M k a = 1)
    (hM : ∀ k, ∀ t ∈ Icc a b,
      HasDerivAt (M k) (smallHillGenerator P g α E k t * M k t) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun k => M k t) (∫ s in a..t, smallHillReducedGenerator P g α E 0 s) 0 := by
  let B₁ (k s : ℝ) : Mat :=
    !![(α * P s) * g s / E, 2 * k * (α * P s) ^ 2 / E; 0, -((α * P s) * g s / E)]
  have hB : Continuous (fun p : ℝ × ℝ => smallHillReducedGenerator P g α E p.1 p.2) := by
    simp_rw [← smallHillGeneratorDefect_add_rotation]
    exact (continuous_smallHillGeneratorDefect hP hg α E).add continuous_const
  have hB₁ : Continuous (fun p : ℝ × ℝ => B₁ p.1 p.2) := by
    change Continuous (fun (p : ℝ × ℝ) i j => B₁ p.1 p.2 i j)
    simp only [continuous_pi_iff, Fin.forall_fin_two, B₁, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by fun_prop, by fun_prop⟩, ⟨continuous_const, by fun_prop⟩⟩
  refine hasDerivAt_matrix_evolution_smul_zero (B₁ := B₁) hab
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 from ⟨neg_lt_zero.mpr zero_lt_one, zero_lt_one⟩)
    hB.continuousOn hB₁.continuousOn ?_ (fun k _ => hinit k) (fun k _ => hM k) ht
  intro k _ s _
  simp_rw [← smallHillGeneratorDefect_add_rotation]
  exact (hasDerivAt_smallHillGeneratorDefect P g α E k s).add_const _

/-- For the oscillator normalization, the first jet of the period transfer
has upper-right entry `π`, lower-left entry `-π / (1 + 2 * α)`, and zero diagonal. -/
theorem hasDerivAt_small_hill_period_transfer_zero {p : ℕ} {P g : ℝ → ℝ}
    {M : ℝ → ℝ → Mat} (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi)
    (hinit : ∀ k, M k 0 = 1)
    (hM : ∀ k, ∀ t ∈ Icc 0 Real.pi, HasDerivAt (M k)
      (smallHillGenerator P g (oscillatorAlpha p) (smallHillEnergy p P g) k t * M k t) t) :
    HasDerivAt (fun k => M k Real.pi)
      !![0, Real.pi; -(Real.pi / (1 + 2 * oscillatorAlpha p)), 0] 0 := by
  have h := hasDerivAt_small_hill_evolution_zero Real.pi_pos.le
    (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt)
    hinit hM ⟨Real.pi_pos.le, le_rfl⟩
  apply h.congr_deriv
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let F (s : ℝ) : Mat := !![0, 1; -(g s ^ 2 / smallHillEnergy p P g), 0]
  have hF : Continuous F := by
    change Continuous (fun s i j => F s i j)
    simp only [continuous_pi_iff, Fin.forall_fin_two, F, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨continuous_const, continuous_const⟩,
      ⟨((hgcont.pow 2).div_const _).neg, continuous_const⟩⟩
  have hentry (i j : Fin 2) :
      (∫ s in (0 : ℝ)..Real.pi, F s) i j = ∫ s in (0 : ℝ)..Real.pi, F s i j := by
    let row : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj i
    let coordinate : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    let entry : Mat →L[ℝ] ℝ := coordinate.comp row
    exact (entry.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)).symm
  simp only [smallHillReducedGenerator, zero_mul, zero_div, zero_pow two_ne_zero,
    add_zero, neg_zero]
  change (∫ s in (0 : ℝ)..Real.pi, F s) = _
  apply Matrix.ext
  simp only [hentry, Fin.forall_fin_two, F, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, intervalIntegral.integral_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, intervalIntegral.integral_neg,
    integral_sq_velocity_div_smallHillEnergy hp hodd hP hg h₀ heven hanti, and_true]

end NLW
