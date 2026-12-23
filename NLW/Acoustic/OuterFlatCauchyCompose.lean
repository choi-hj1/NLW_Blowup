module

public import NLW.Acoustic.OuterFlatCauchyBounds

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth functions of the unknowns on the flat torus

Appendix B.2: a smooth function of the evolution variable, the point and the unknowns is estimated
with its derivatives linearly in the highest `L²` norm of the unknowns, by a constant depending on
half as many derivatives in supremum.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- A common constant for a finite family of monotone conditions. -/
theorem exists_common_constant {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (mono : ∀ i {C C' : ℝ}, C ≤ C' → P i C → P i C') (h : ∀ i, ∃ C, P i C) :
    ∃ C, 0 ≤ C ∧ ∀ i, P i C := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun i ↦
    mono i ((hC ⟨i, rfl⟩).trans (le_max_left _ _)) (hc i)⟩

variable {A : Type*} [Fintype A]

/-- Smooth functions of time, the point and the unknowns, periodic in the point. -/
structure IsFlatCoefficient (Φ : ℝ × FlatPoint × (A → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  periodic : ∀ t l x z, Φ (t, x + flatDir l, z) = Φ (t, x, z)

/-- The value of a function of the unknowns along given functions. -/
@[expose] def flatSubst (Φ : ℝ × FlatPoint × (A → ℝ) → ℝ) (t : ℝ) (u : A → FlatPoint → ℝ) :
    FlatPoint → ℝ := fun x ↦ Φ (t, x, fun a ↦ u a x)

namespace IsFlatCoefficient

variable {Φ : ℝ × FlatPoint × (A → ℝ) → ℝ} {u q : A → FlatPoint → ℝ} {t : ℝ}

theorem directional (hΦ : IsFlatCoefficient Φ) (v : ℝ × FlatPoint × (A → ℝ)) :
    IsFlatCoefficient (inwardTraceDirectional v Φ) := by
  refine ⟨contDiff_inwardTraceDirectional hΦ.smooth v, fun t l x z ↦ ?_⟩
  have h : (fun p ↦ Φ (p + (0, flatDir l, 0))) = Φ := by
    funext p
    obtain ⟨t, x, z⟩ := p
    have e : ((t, x, z) : ℝ × FlatPoint × (A → ℝ)) + (0, flatDir l, 0) = (t, x + flatDir l, z) := by
      simp
    rw [e, hΦ.periodic]
  have h₁ := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (x := (t, x, z)) (0, flatDir l, 0)
  rw [h] at h₁
  have e : ((t, x, z) : ℝ × FlatPoint × (A → ℝ)) + (0, flatDir l, 0) = (t, x + flatDir l, z) := by
    simp
  rw [e] at h₁
  exact congrArg (fun L : ℝ × FlatPoint × (A → ℝ) →L[ℝ] ℝ ↦ L v) h₁.symm

theorem isFlat_subst (hΦ : IsFlatCoefficient Φ) (hu : ∀ a, IsFlat (u a)) (t : ℝ) :
    IsFlat (flatSubst Φ t u) := by
  constructor
  · exact hΦ.smooth.comp (contDiff_const.prodMk (contDiff_id.prodMk
      (contDiff_pi.mpr fun a ↦ (hu a).smooth)))
  · intro l x
    simp only [flatSubst, (hu _).periodic, hΦ.periodic]

private theorem apply_split (L : ℝ × FlatPoint × (A → ℝ) →L[ℝ] ℝ) (s : ℝ) (x : FlatPoint)
    (z : A → ℝ) [DecidableEq A] :
    L (s, x, z) = L (s, x, 0) + ∑ a, L (0, 0, Pi.single a 1) * z a := by
  have e : ((s, x, z) : ℝ × FlatPoint × (A → ℝ)) =
      (s, x, 0) + ∑ a, z a • ((0, 0, Pi.single a 1) : ℝ × FlatPoint × (A → ℝ)) := by
    have hz : ∑ a, z a • (Pi.single a (1 : ℝ) : A → ℝ) = z := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, hz, zero_add]
  rw [e, map_add, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- The chain rule in a coordinate direction. -/
theorem flatWord_subst [DecidableEq A] (hΦ : IsFlatCoefficient Φ) (hu : ∀ a, IsFlat (u a)) (t : ℝ)
    (l : BootLetter) :
    flatWord [l] (flatSubst Φ t u) = fun x ↦
      flatSubst (inwardTraceDirectional (0, flatDir l, 0) Φ) t u x +
        ∑ a, flatSubst (inwardTraceDirectional (0, 0, Pi.single a 1) Φ) t u x *
          flatWord [l] (u a) x := by
  funext x
  have h₁ := (hΦ.smooth.differentiable (by simp) (t, x, fun a ↦ u a x)).hasFDerivAt
  have h₂ : HasFDerivAt (fun x ↦ ((t, x, fun a ↦ u a x) : ℝ × FlatPoint × (A → ℝ)))
      ((0 : FlatPoint →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ FlatPoint).prod
        (ContinuousLinearMap.pi fun a ↦ fderiv ℝ (u a) x))) x :=
    (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk
      (hasFDerivAt_pi.mpr fun a ↦ ((hu a).smooth.differentiable (by simp) x).hasFDerivAt))
  have h₃ := congrArg (fun L : FlatPoint →L[ℝ] ℝ ↦ L (flatDir l)) (h₁.comp x h₂).fderiv
  exact h₃.trans (apply_split _ 0 (flatDir l) fun a ↦ fderiv ℝ (u a) x (flatDir l))

/-- The chain rule in time at one point. -/
theorem hasDerivAt_subst [DecidableEq A] (hΦ : IsFlatCoefficient Φ) {z : ℝ → A → ℝ} {z' : A → ℝ}
    (x : FlatPoint) (hz : ∀ a, HasDerivAt (fun t ↦ z t a) (z' a) t) :
    HasDerivAt (fun t ↦ Φ (t, x, z t))
      (inwardTraceDirectional (1, 0, 0) Φ (t, x, z t) +
        ∑ a, inwardTraceDirectional (0, 0, Pi.single a 1) Φ (t, x, z t) * z' a) t := by
  have h₁ := (hΦ.smooth.differentiable (by simp) (t, x, z t)).hasFDerivAt
  have h₂ : HasDerivAt (fun t ↦ ((t, x, z t) : ℝ × FlatPoint × (A → ℝ))) (1, 0, z') t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_pi.mpr hz))
  exact (h₁.comp_hasDerivAt t h₂).congr_deriv (apply_split _ 1 0 z')

/-- Bounds in supremum. -/
theorem exists_sup (hΦ : IsFlatCoefficient Φ) (α β : ℝ) (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup k (u a) M) → FlatSup k (flatSubst Φ t u) C := by
  classical
  have base (Φ : ℝ × FlatPoint × (A → ℝ) → ℝ) (hΦ : IsFlatCoefficient Φ) : ∃ C, 0 ≤ C ∧
      ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a x, |u a x| ≤ M) →
        ∀ x, |flatSubst Φ t u x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_flatCube.prod
      (isCompact_closedBall (0 : A → ℝ) (max M 0)))).exists_bound_of_continuousOn
        (hΦ.smooth.continuous.continuousOn (s := Icc α β ×ˢ flatCube ×ˢ
          Metric.closedBall (0 : A → ℝ) (max M 0)))
    refine ⟨max C 0, le_max_right _ _, fun t ht u hu x ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := exists_flat_cell x
    have e : flatSubst Φ t u x = Φ (t, y, fun a ↦ u a x) :=
      hxy (fun x' ↦ Φ (t, x', fun a ↦ u a x)) fun l x' ↦ hΦ.periodic t l x' _
    rw [e]
    refine (hC (t, y, fun a ↦ u a x) ⟨ht, hy, ?_⟩).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun a ↦ (hu a x).trans (le_max_left _ _)
  induction k generalizing Φ with
  | zero =>
    obtain ⟨C, hC, h⟩ := base Φ hΦ
    refine ⟨C, hC, fun t ht u _ hM w hw x ↦ ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    exact h t ht u (fun a ↦ hM a [] le_rfl) x
  | succ k ih =>
    obtain ⟨C₀, hC₀, h₀⟩ := base Φ hΦ
    obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := BootLetter)
      (P := fun l C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
        (∀ a, FlatSup k (u a) M) →
          FlatSup k (flatSubst (inwardTraceDirectional (0, flatDir l, 0) Φ) t u) C)
      (fun l _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
      fun l ↦ (ih (hΦ.directional (0, flatDir l, 0))).imp fun _ h ↦ h.2
    obtain ⟨C₂, hC₂, h₂⟩ := exists_common_constant (ι := A)
      (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
        (∀ a, FlatSup k (u a) M) →
          FlatSup k (flatSubst (inwardTraceDirectional (0, 0, Pi.single a 1) Φ) t u) C)
      (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
      fun a ↦ (ih (hΦ.directional (0, 0, Pi.single a 1))).imp fun _ h ↦ h.2
    have hM₀ : 0 ≤ max M 0 := le_max_right _ _
    refine ⟨C₀ + (C₁ + (Finset.univ : Finset A).card * (2 ^ k * (C₂ * max M 0))), by positivity,
      fun t ht u hu hM ↦ FlatSup.succ (fun x ↦ ?_) fun l ↦ ?_⟩
    · refine (h₀ t ht u (fun a ↦ hM a [] (Nat.zero_le _)) x).trans (le_add_of_nonneg_right ?_)
      positivity
    · have hM' (a : A) := (hM a).lower (Nat.le_succ k)
      rw [hΦ.flatWord_subst hu]
      have hf (a : A) := (hΦ.directional (0, 0, Pi.single a 1)).isFlat_subst hu t
      refine FlatSup.mono (FlatSup.add ((hΦ.directional _).isFlat_subst hu t)
        (IsFlat.sum _ fun a ↦ (hf a).mul ((hu a).word [l])) (h₁ l t ht u hu hM')
        (FlatSup.sum _ (fun a ↦ (hf a).mul ((hu a).word [l])) fun a ↦
          (h₂ a t ht u hu hM').mul (hf a) ((hu a).word [l])
            (((hM a).word l).mono (le_max_left M 0)))) (le_add_of_nonneg_left hC₀)

/-- Bounds in `L²`, linear in the highest norm. -/
theorem exists_l2 (hΦ : IsFlatCoefficient Φ) (α β : ℝ) (k : ℕ) (M : ℝ) {n : ℕ} (hn : n ≤ 2 * k) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup k (u a) M) → ∀ X, 1 ≤ X → (∀ a, FlatL2 n (u a) X) →
        FlatL2 n (flatSubst Φ t u) (C * X) := by
  classical
  induction n generalizing Φ with
  | zero =>
    obtain ⟨C, hC, h⟩ := hΦ.exists_sup α β k M
    refine ⟨C, hC, fun t ht u hu hM X hX _ ↦ ?_⟩
    exact (((h t ht u hu hM).lower (Nat.zero_le k)).l2 (hΦ.isFlat_subst hu t)).mono
      (le_mul_of_one_le_right hC hX)
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨C₀, hC₀, h₀⟩ := hΦ.exists_sup α β (k + 1) M
    obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := BootLetter)
      (P := fun l C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
        (∀ a, FlatSup (k + 1) (u a) M) → ∀ X, 1 ≤ X → (∀ a, FlatL2 n (u a) X) →
          FlatL2 n (flatSubst (inwardTraceDirectional (0, flatDir l, 0) Φ) t u) (C * X))
      (fun l _ _ hC h t ht u hu hM X hX hL ↦ (h t ht u hu hM X hX hL).mono
        (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hX)))
      fun l ↦ (ih (hΦ.directional (0, flatDir l, 0)) (by omega)).imp fun _ h ↦ h.2
    obtain ⟨C₂, hC₂, h₂⟩ := exists_common_constant (ι := A)
      (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
        (∀ a, FlatSup (k + 1) (u a) M) → ∀ X, 1 ≤ X → (∀ a, FlatL2 n (u a) X) →
          FlatL2 n (flatSubst (inwardTraceDirectional (0, 0, Pi.single a 1) Φ) t u) (C * X))
      (fun a _ _ hC h t ht u hu hM X hX hL ↦ (h t ht u hu hM X hX hL).mono
        (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hX)))
      fun a ↦ (ih (hΦ.directional (0, 0, Pi.single a 1)) (by omega)).imp fun _ h ↦ h.2
    obtain ⟨C₃, hC₃, h₃⟩ := exists_common_constant (ι := A)
      (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
        (∀ a, FlatSup (k + 1) (u a) M) →
          FlatSup (k + 1) (flatSubst (inwardTraceDirectional (0, 0, Pi.single a 1) Φ) t u) C)
      (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
      fun a ↦ ((hΦ.directional (0, 0, Pi.single a 1)).exists_sup α β (k + 1) M).imp fun _ h ↦ h.2
    have hM₀ : 0 ≤ max M 0 := le_max_right _ _
    refine ⟨C₀ + (C₁ + (Finset.univ : Finset A).card * (2 ^ n * (C₃ + max M 0 * C₂))),
      by positivity, fun t ht u hu hM X hX hL ↦ ?_⟩
    have hX₀ : 0 ≤ X := zero_le_one.trans hX
    refine FlatL2.succ ?_ fun l ↦ ?_
    · refine (((h₀ t ht u hu hM).l2 (hΦ.isFlat_subst hu t)) [] (Nat.zero_le _)).trans ?_
      refine (le_mul_of_one_le_right hC₀ hX).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right ?_) hX₀)
      positivity
    · have hL' (a : A) := (hL a).lower (Nat.le_succ n)
      rw [hΦ.flatWord_subst hu]
      have hf (a : A) := (hΦ.directional (0, 0, Pi.single a 1)).isFlat_subst hu t
      have hsum := FlatL2.sum Finset.univ (fun a ↦ (hf a).mul ((hu a).word [l])) fun a ↦
        FlatL2.mul (hf a) ((hu a).word [l]) ((h₃ a t ht u hu hM).lower (Nat.le_succ k))
          (h₂ a t ht u hu hM X hX hL') (((hM a).word l).mono (le_max_left M 0))
          ((hL a).word l) (by omega)
      refine (FlatL2.add ((hΦ.directional _).isFlat_subst hu t)
        (IsFlat.sum _ fun a ↦ (hf a).mul ((hu a).word [l])) (h₁ l t ht u hu hM X hX hL') hsum).mono ?_
      have : 0 ≤ C₀ * X := mul_nonneg hC₀ hX₀
      linarith only [this]

end IsFlatCoefficient

end NLW
