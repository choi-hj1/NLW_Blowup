module

public import NLW.Acoustic.OuterFlatCauchySequence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The approximating sequence and its Cauchy property

Appendix B.2: Galerkin solutions with the averaged data. The interval and the bound for the solution
and its time derivative depend on the data only through a bound of its derivatives of order at most
nine.
-/

public section

namespace NLW

open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A sequence of Galerkin solutions with uniform bounds. The initial error and the defect tend to
zero in supremum, and the differences tend to zero with all spatial derivatives. -/
structure IsFlatApproximation (S : FlatSystem A) (t₀ δ M : ℝ) (u₀ : A → FlatPoint → ℝ)
    (u q : ℕ → ℝ → A → FlatPoint → ℝ) : Prop where
  trial : ∀ N, IsTrialSolution S (flatTrig (4 * (N + 1))) t₀ δ (u N) (q N)
  bound : ∀ N t, |t - t₀| ≤ δ → ∀ a x, |u N t a x| ≤ M ∧ |q N t a x| ≤ M
  initial : ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 0) ∧ ∀ N a x, |u N t₀ a x - u₀ a x| ≤ F N
  defect : ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 0) ∧ ∀ N t, |t - t₀| ≤ δ → ∀ a x,
    |S.defect t (u N t) (q N t) a x| ≤ F N
  cauchy_u : ∀ k, ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 0) ∧ ∀ N m, N ≤ m → ∀ t, |t - t₀| < δ → ∀ a,
    FlatSup k (fun x ↦ u m t a x - u N t a x) (F N)
  cauchy_q : ∀ k, ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 0) ∧ ∀ N m, N ≤ m → ∀ t, |t - t₀| < δ → ∀ a,
    FlatSup k (fun x ↦ q m t a x - q N t a x) (F N)

variable {S : FlatSystem A} {c : ℝ}

/-- Appendix B.2, local existence at the level of approximations. -/
theorem FlatSystem.IsRegular.exists_approximation (hS : S.IsRegular c) (α β K : ℝ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ M : ℝ, ∀ t₀ ∈ Icc α β, ∀ u₀ : A → FlatPoint → ℝ, (∀ a, IsFlat (u₀ a)) →
      (∀ a, FlatSup 9 (u₀ a) K) → ∃ u q, IsFlatApproximation S t₀ δ M u₀ u q := by
  obtain ⟨δ, hδ, hδ₁, K', hsol⟩ := hS.exists_trial_solution α β K
  obtain ⟨Cq, hCq, hrate⟩ := hS.exists_time_l2 (α - 1) (β + 1) 5 le_rfl (max K' (16 * K'))
    (l := 7) (by norm_num)
  refine ⟨δ, hδ, hδ₁, max (16 * K') (16 * Cq), ?_⟩
  set M := max (16 * K') (16 * Cq)
  intro t₀ ht₀ u₀ hu₀ hK
  have hself : |t₀ - t₀| ≤ δ := by rw [sub_self, abs_zero]; exact hδ.le
  have htime {t : ℝ} (ht : |t - t₀| ≤ δ) : t ∈ Icc (α - 1) (β + 1) := by
    have h₁ := abs_le.mp (ht.trans hδ₁)
    exact ⟨by linarith only [h₁.1, ht₀.1], by linarith only [h₁.2, ht₀.2]⟩
  -- The solutions.
  have hav (N : ℕ) (a : A) : IsFlat (flatAverage (N + 1) (u₀ a)) := isFlat_average (hu₀ a) _
  have hex (N : ℕ) := hsol t₀ ht₀ (isFlatTrial_trig (4 * (N + 1))) (finite_flatTrig _)
    (fun a ↦ flatAverage (N + 1) (u₀ a)) (fun a ↦ flatAverage_mem (hu₀ a) (N + 1))
    fun a ↦ ((hK a).average (hu₀ a) (N + 1)).l2 (hav N a)
  choose u q hinit htrial hu₉ using hex
  have fu (N : ℕ) (t : ℝ) (a : A) : IsFlat (u N t a) :=
    (isFlatTrial_trig _).flat _ ((htrial N).mem_u t a)
  have fq (N : ℕ) (t : ℝ) (a : A) : IsFlat (q N t a) :=
    (isFlatTrial_trig _).flat _ ((htrial N).mem_q t a)
  have hbound (N : ℕ) (t : ℝ) (ht : |t - t₀| ≤ δ) (a : A) (x : FlatPoint) :
      |u N t a x| ≤ M ∧ |q N t a x| ≤ M := by
    have h₁ := hrate t (htime ht) (isFlatTrial_trig _) ((htrial N).mem_u t) ((htrial N).mem_q t)
      ((htrial N).weak t ht)
      (fun a ↦ ((hu₉ N t ht a).sup (k := 5) (fu N t a)).mono (le_max_right _ _))
      (fun a ↦ ((hu₉ N t ht a).lower (by norm_num)).mono (le_max_left _ _)) a
    exact ⟨((hu₉ N t ht a).sup (k := 5) (fu N t a) [] (Nat.zero_le _) x).trans (le_max_left _ _),
      (h₁.sup (k := 3) (fq N t a) [] (Nat.zero_le _) x).trans (le_max_right _ _)⟩
  -- Bounds of all orders.
  have hdata (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a, FlatSup n (u₀ a) C := exists_common_constant
    (P := fun a C ↦ FlatSup n (u₀ a) C) (fun a _ _ hC h ↦ h.mono hC) fun a ↦ (hu₀ a).exists_sup n
  choose D hD₀ hD using hdata
  have hDN (N n : ℕ) (a : A) : FlatL2 n (u N t₀ a) (D n) := by
    rw [hinit N]
    exact ((hD n a).average (hu₀ a) (N + 1)).l2 (hav N a)
  have hBu (n : ℕ) : ∃ B, 0 ≤ B ∧ ∀ N t, |t - t₀| ≤ δ → ∀ a, FlatL2 n (u N t a) B := by
    obtain ⟨B, hB⟩ := hS.exists_higher_bounds α β K' D n
    exact ⟨max B 0, le_max_right _ _, fun N t ht a ↦ (hB t₀ ht₀ (isFlatTrial_trig _) hδ.le hδ₁
      (htrial N) (hu₉ N) (hDN N) t ht a).mono (le_max_left _ _)⟩
  have hBq (n : ℕ) : ∃ B, 0 ≤ B ∧ ∀ N t, |t - t₀| ≤ δ → ∀ a, FlatL2 n (q N t a) B := by
    obtain ⟨B, hB⟩ := hS.exists_higher_rate_bounds α β K' D n
    exact ⟨max B 0, le_max_right _ _, fun N t ht a ↦ (hB t₀ ht₀ (isFlatTrial_trig _) hδ.le hδ₁
      (htrial N) (hu₉ N) (hDN N) t ht a).mono (le_max_left _ _)⟩
  have hdf (N : ℕ) (t : ℝ) (a : A) : IsFlat (S.defect t (u N t) (q N t) a) :=
    isFlat_defect hS (fu N t) (fq N t) t a
  obtain ⟨R₀, hR₀, hdef⟩ : ∃ R, 0 ≤ R ∧ ∀ N t, |t - t₀| ≤ δ → ∀ a,
      FlatSup 8 (S.defect t (u N t) (q N t) a) R := by
    obtain ⟨B₁, _, hB₁⟩ := hBu 13
    obtain ⟨B₂, _, hB₂⟩ := hBq 12
    obtain ⟨R, hR, h⟩ := hS.exists_defect_sup (α - 1) (β + 1) 8 (max (16 * B₁) (16 * B₂))
    exact ⟨R, hR, fun N t ht ↦ h t (htime ht) _ _ (fu N t) (fq N t)
      (fun a ↦ ((hB₁ N t ht a).sup (k := 9) (fu N t a)).mono (le_max_left _ _))
      fun a ↦ ((hB₂ N t ht a).sup (k := 8) (fq N t a)).mono (le_max_right _ _)⟩
  -- The size of the defects and of the differences of the data.
  set R := max 1 (max R₀ (2 * max 1 (D 1)))
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hRd : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRu : 2 * max 1 (D 1) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  let ϱ (N : ℕ) : ℝ := 2 * R / √((N : ℝ) + 2)
  have hsq (N : ℕ) : 0 < √((N : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hϱ (N : ℕ) : 0 < ϱ N := div_pos (by linarith only [hR₁]) (hsq N)
  have hϱ₀ : Tendsto ϱ atTop (𝓝 0) := tendsto_flat_rate (2 * R)
  have hdefn (N : ℕ) (t : ℝ) (ht : |t - t₀| ≤ δ) (a : A) :
      flatNorm (S.defect t (u N t) (q N t) a) ≤ ϱ N :=
    FlatSystem.flatNorm_defect_le (hdf N t) ((htrial N).weak t ht)
      (fun a ↦ ((hdef N t ht a).lower (by norm_num)).mono hRd) hR₁ a
  have hstart (N : ℕ) (a : A) (x : FlatPoint) :
      |u N t₀ a x - u₀ a x| ≤ 2 * max 1 (D 1) / √((N : ℝ) + 2) := by
    rw [hinit N]
    exact abs_flatAverage_sub_le (hu₀ a) ((hD 1 a).mono (le_max_right _ _)) (le_max_left _ _) N x
  have hanti {N m : ℕ} (h : N ≤ m) {K : ℝ} (hK : 0 ≤ K) :
      K / √((m : ℝ) + 2) ≤ K / √((N : ℝ) + 2) :=
    div_le_div_of_nonneg_left hK (hsq N) (Real.sqrt_le_sqrt (by
      have : (N : ℝ) ≤ m := Nat.cast_le.mpr h
      linarith only [this]))
  have hstart₂ {N m : ℕ} (h : N ≤ m) (a : A) (x : FlatPoint) :
      |u m t₀ a x - u N t₀ a x| ≤ ϱ N := by
    have h₁ := (hstart m a x).trans (hanti h (by positivity))
    have h₂ := hstart N a x
    have h₃ : 2 * (2 * max 1 (D 1)) / √((N : ℝ) + 2) ≤ ϱ N :=
      div_le_div_of_nonneg_right (by linarith only [hRu]) (hsq N).le
    have e : 2 * (2 * max 1 (D 1)) / √((N : ℝ) + 2) =
        2 * max 1 (D 1) / √((N : ℝ) + 2) + 2 * max 1 (D 1) / √((N : ℝ) + 2) := by ring
    rw [e] at h₃
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃]
  -- The differences of the solutions.
  obtain ⟨C, hC, hcomp⟩ := hS.exists_compare α β M
  have hdiff {N m : ℕ} (h : N ≤ m) (t : ℝ) (ht : |t - t₀| < δ) (a : A) :
      flatNorm (fun x ↦ u m t a x - u N t a x) ≤ C * ϱ N :=
    hcomp t₀ ht₀ (isFlatTrial_trig _) (isFlatTrial_trig _) (flatTrig_mono (by omega)) hδ hδ₁
      (htrial N) (htrial m) (fun t ht a x ↦ ⟨(hbound N t ht a x).1, (hbound N t ht a x).2,
        (hbound m t ht a x).1, (hbound m t ht a x).2⟩) (ϱ N) (hϱ N) (hdefn N) (hstart₂ h) t ht a
  have hcu (k : ℕ) : ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 0) ∧ ∀ N m, N ≤ m → ∀ t, |t - t₀| < δ → ∀ a,
      FlatSup k (fun x ↦ u m t a x - u N t a x) (F N) := by
    obtain ⟨B, _, hB⟩ := hBu (2 * k + 8)
    refine ⟨fun N ↦ 16 * √(C * ϱ N * (B + B)), tendsto_sqrt_small (by
      simpa using hϱ₀.const_mul C) _, fun N m h t ht a ↦ ?_⟩
    exact FlatL2.sup_of_small ((fu m t a).sub (fu N t a))
      ((hB m t ht.le a).sub (fu m t a) (fu N t a) (hB N t ht.le a)) (hdiff h t ht a)
  have hds : ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 0) ∧ (∀ N m, N ≤ m → F m ≤ F N) ∧
      ∀ N t, |t - t₀| ≤ δ → ∀ a x, |S.defect t (u N t) (q N t) a x| ≤ F N := by
    refine ⟨fun N ↦ 16 * √(ϱ N * R₀), tendsto_sqrt_small hϱ₀ _, fun N m h ↦ ?_,
      fun N t ht a x ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (hanti h (by linarith only [hR₁])) hR₀)) (by norm_num)
    · exact FlatL2.sup_of_small (k := 0) (hdf N t a) ((hdef N t ht a).l2 (hdf N t a))
        (hdefn N t ht a) [] le_rfl x
  obtain ⟨Fd, hFd, hFda, hds'⟩ := hds
  refine ⟨u, q, htrial, hbound, ⟨_, tendsto_flat_rate (2 * max 1 (D 1)), hstart⟩,
    ⟨Fd, hFd, hds'⟩, hcu, fun k ↦ ?_⟩
  -- The time derivatives.
  obtain ⟨C', hC', hlip⟩ := hS.exists_rate_lipschitz (α - 1) (β + 1) M
  obtain ⟨F₁, hF₁, hu₁⟩ := hcu 1
  obtain ⟨B, _, hB⟩ := hBq (2 * k + 8)
  refine ⟨fun N ↦ 16 * √(C' * (|Fd N| + |F₁ N|) * (B + B)), tendsto_sqrt_small (by
    simpa using (hFd.abs.add hF₁.abs).const_mul C') _, fun N m h t ht a ↦ ?_⟩
  have hsup : ∀ x, |q m t a x - q N t a x| ≤ C' * (|Fd N| + |F₁ N|) := by
    refine hlip t (htime ht.le) (u N t) (q N t) (u m t) (q m t) (fu N t) (fu m t)
      (fun a x ↦ (hbound N t ht.le a x).1) (fun a x ↦ (hbound N t ht.le a x).2)
      (fun a x ↦ (hbound m t ht.le a x).1) _ (fun a x ↦ ?_) (fun a x ↦ ?_) (fun a ↦ ?_) a
    · exact (hds' N t ht.le a x).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · exact ((hds' m t ht.le a x).trans (hFda N m h)).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · exact (hu₁ N m h t ht a).mono ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  exact FlatL2.sup_of_small ((fq m t a).sub (fq N t a))
    ((hB m t ht.le a).sub (fq m t a) (fq N t a) (hB N t ht.le a))
    (flatNorm_le_of_abs_le ((fq m t a).sub (fq N t a)).continuous hsup)

end NLW
