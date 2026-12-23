module

public import NLW.Acoustic.OuterFlatCauchyLifespan

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Persistence of higher derivatives

Appendix B.2: the energy inequality is linear at each higher order, with constants bounded in terms
of the order below. So the Galerkin solutions satisfy bounds of every order on the same time
interval, uniformly in the finite dimensional space.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- A linear differential inequality in both directions of time. -/
theorem le_of_abs_deriv_le {g g' : ℝ → ℝ} {t₀ δ C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ t, |t - t₀| ≤ δ → HasDerivAt g (g' t) t)
    (hb : ∀ t, |t - t₀| ≤ δ → |g' t| ≤ C * (1 + g t)) (h₀ : 0 ≤ g t₀) {t : ℝ} (ht : |t - t₀| ≤ δ) :
    g t ≤ (1 + g t₀) * Real.exp (C * δ) := by
  have key (σ : ℝ) (hσ : |σ| = 1) : ∀ s ∈ Icc 0 δ,
      g (t₀ + σ * s) ≤ (1 + g t₀) * Real.exp (C * δ) := by
    intro s hs
    have habs (s : ℝ) (hs : 0 ≤ s) : |t₀ + σ * s - t₀| = s := by
      rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg hs]
    let h : ℝ → ℝ := fun s ↦ (1 + g (t₀ + σ * s)) * Real.exp (-C * s)
    have hd (s : ℝ) (hs : s ∈ Icc 0 δ) : HasDerivAt h (g' (t₀ + σ * s) * σ * Real.exp (-C * s) +
        (1 + g (t₀ + σ * s)) * (Real.exp (-C * s) * -C)) s := by
      have h₁ : HasDerivAt (fun s ↦ t₀ + σ * s) σ s := by
        simpa using ((hasDerivAt_id s).const_mul σ).const_add t₀
      have h₂ := (hg (t₀ + σ * s) (by rw [habs s hs.1]; exact hs.2)).comp s h₁
      have h₃ : HasDerivAt (fun s : ℝ ↦ -C * s) (-C) s := by
        simpa using (hasDerivAt_id s).const_mul (-C)
      exact (h₂.const_add 1).mul h₃.exp
    have hanti : AntitoneOn h (Icc 0 δ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
        (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      have hs' := interior_subset hs
      rw [(hd s hs').deriv]
      have h₄ := hb (t₀ + σ * s) (by rw [habs s hs'.1]; exact hs'.2)
      have h₅ : g' (t₀ + σ * s) * σ ≤ C * (1 + g (t₀ + σ * s)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ, mul_one]
        exact h₄
      have h₆ := mul_le_mul_of_nonneg_right h₅ (Real.exp_pos (-C * s)).le
      linarith only [h₆]
    have h₇ := hanti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
    simp only [h, mul_zero, add_zero, Real.exp_zero, mul_one] at h₇
    have h₈ : 1 + g (t₀ + σ * s) ≤ (1 + g t₀) * Real.exp (C * s) := by
      have h₉ := mul_le_mul_of_nonneg_right h₇ (Real.exp_pos (C * s)).le
      rw [mul_assoc, ← Real.exp_add] at h₉
      have e : -C * s + C * s = 0 := by ring
      rwa [e, Real.exp_zero, mul_one] at h₉
    have h₁₀ : Real.exp (C * s) ≤ Real.exp (C * δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC)
    have h₁₁ := mul_le_mul_of_nonneg_left h₁₀ (by linarith only [h₀] : 0 ≤ 1 + g t₀)
    linarith only [h₈, h₁₁]
  rcases le_total t₀ t with h | h
  · have := key 1 abs_one (t - t₀) ⟨by linarith only [h], (le_abs_self _).trans ht⟩
    rwa [one_mul, add_sub_cancel] at this
  · have := key (-1) (by rw [abs_neg, abs_one]) (t₀ - t)
      ⟨by linarith only [h], by rw [abs_sub_comm] at ht; exact (le_abs_self _).trans ht⟩
    have e : t₀ + -1 * (t₀ - t) = t := by ring
    rwa [e] at this

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace FlatSystem

variable {S : FlatSystem A} {c : ℝ}

/-- Appendix B.2, persistence: bounds of each order for the Galerkin solutions, uniform in the space
of test functions. -/
theorem IsRegular.exists_higher_bounds (hS : S.IsRegular c) (α β K : ℝ) (D : ℕ → ℝ) (n : ℕ) :
    ∃ B, ∀ t₀ ∈ Icc α β, ∀ {V : Submodule ℝ (FlatPoint → ℝ)}, IsFlatTrial V →
      ∀ {δ : ℝ} {u q : ℝ → A → FlatPoint → ℝ}, 0 ≤ δ → δ ≤ 1 → IsTrialSolution S V t₀ δ u q →
      (∀ t, |t - t₀| ≤ δ → ∀ a, FlatL2 9 (u t a) K) → (∀ n a, FlatL2 n (u t₀ a) (D n)) →
        ∀ t, |t - t₀| ≤ δ → ∀ a, FlatL2 n (u t a) B := by
  have hc := hS.pos
  have htime {t₀ t δ : ℝ} (ht₀ : t₀ ∈ Icc α β) (hδ : δ ≤ 1) (ht : |t - t₀| ≤ δ) :
      t ∈ Icc (α - 1) (β + 1) := by
    have h₁ := abs_le.mp (ht.trans hδ)
    exact ⟨by linarith only [h₁.1, ht₀.1], by linarith only [h₁.2, ht₀.2]⟩
  induction n with
  | zero => exact ⟨K, fun t₀ _ V _ δ u q _ _ _ h _ t ht a ↦ (h t ht a).lower (Nat.zero_le _)⟩
  | succ n ih =>
    rcases Nat.lt_or_ge n 9 with hn | hn
    · exact ⟨K, fun t₀ _ V _ δ u q _ _ _ h _ t ht a ↦ (h t ht a).lower hn⟩
    obtain ⟨B, hB⟩ := ih
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    obtain ⟨C, hC, hrate⟩ := hS.exists_rate_le (α - 1) (β + 1) (l - 3) (by omega)
      (max B (16 * B)) (l := l) (by omega) (by omega)
    obtain ⟨L, hL, hmass⟩ := exists_common_constant (ι := A)
      (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
        (∀ a, FlatSup 0 (u a) (16 * K)) → FlatSup 0 (flatSubst (S.mass a) t u) C)
      (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
      fun a ↦ ((hS.mass a).exists_sup α β 0 (16 * K)).imp fun _ h ↦ h.2
    set N : ℝ := ((flatWords (l + 2)).card : ℝ)
    set E₀ : ℝ := N * ((Finset.univ : Finset A).card * (L * D (l + 2) ^ 2))
    set C' : ℝ := N * (C * (1 + 1 / c))
    have hC' : 0 ≤ C' := by positivity
    refine ⟨√((1 + E₀) * Real.exp C' / c), ?_⟩
    intro t₀ ht₀ V hV δ u q hδ₀ hδ hsol hK hD t ht a
    have hself : |t₀ - t₀| ≤ δ := by rw [sub_self, abs_zero]; exact hδ₀
    have hu (t : ℝ) (a : A) : IsFlat (u t a) := hV.flat _ (hsol.mem_u t a)
    have hBt := hB t₀ ht₀ hV hδ₀ hδ hsol hK hD
    have hE₀ : S.flatEnergy (l + 2) t₀ (u t₀) ≤ E₀ :=
      flatEnergy_le hS (hu t₀) (fun a x ↦ (le_abs_self _).trans (hmass a t₀ ht₀ _ (hu t₀)
        (fun a ↦ ((hK t₀ hself a).lower (by norm_num)).sup (hu t₀ a)) [] le_rfl x)) (hD (l + 2))
    have hmain := le_of_abs_deriv_le (δ := δ) (t₀ := t₀) (t := t) hC'
      (fun s hs ↦ hsol.energy (l + 2) s hs) (fun s hs ↦ ?_) (flatEnergy_nonneg hS) ht
    · refine (flatL2_of_energy (t := t) hS (hu t) a).mono (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (hmain.trans ?_) hc.le))
      have h₁ : Real.exp (C' * δ) ≤ Real.exp C' :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right hC' hδ)
      exact mul_le_mul (by linarith only [hE₀]) h₁ (Real.exp_pos _).le
        (by have := (flatEnergy_nonneg (S := S) (n := l + 2) (t := t₀) (u := u t₀) hS).trans hE₀
            linarith only [this])
    · -- The rate at one time.
      set E := S.flatEnergy (l + 2) s (u s) with hE
      have hEn : 0 ≤ E := flatEnergy_nonneg hS
      set X := max 1 √(E / c)
      have hX : X ^ 2 ≤ 1 + E / c := by
        have hs₀ := Real.sq_sqrt (div_nonneg hEn hc.le)
        have hs₁ := div_nonneg hEn hc.le
        rcases max_cases 1 √(E / c) with ⟨h, _⟩ | ⟨h, _⟩
        · change (max 1 √(E / c)) ^ 2 ≤ _
          rw [h]
          linarith only [hs₁]
        · change (max 1 √(E / c)) ^ 2 ≤ _
          rw [h, hs₀]
          linarith only
      have h₁ := (hrate s (htime ht₀ hδ hs) hV (hsol.mem_u s) (hsol.mem_q s) (hsol.weak s hs)
        (fun a ↦ (((hBt s hs a).lower (by omega)).sup (hu s a)).mono (le_max_right _ _))
        (fun a ↦ (hBt s hs a).mono (le_max_left _ _)) X (le_max_left _ _)
        fun a ↦ (flatL2_of_energy hS (hu s) a).mono (le_max_right _ _)).2
      have h₂ : |∑ w ∈ flatWords (l + 2), S.energyRate s (u s) (q s) w| ≤ N * (C * X ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w hw ↦
          h₁ w (mem_flatWords.mp hw)).trans_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
      refine h₂.trans ?_
      have h₃ : X ^ 2 ≤ (1 + 1 / c) * (1 + E) := by
        refine hX.trans ?_
        have : 0 ≤ E + 1 / c := by positivity
        have e : (1 + 1 / c) * (1 + E) = 1 + E / c + (E + 1 / c) := by ring
        rw [e]
        linarith only [this]
      have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hC)
        (Nat.cast_nonneg _ : 0 ≤ N)
      refine h₄.trans_eq ?_
      ring

/-- Bounds of each order for the time derivative of the Galerkin solutions. -/
theorem IsRegular.exists_higher_rate_bounds (hS : S.IsRegular c) (α β K : ℝ) (D : ℕ → ℝ) (n : ℕ) :
    ∃ B, ∀ t₀ ∈ Icc α β, ∀ {V : Submodule ℝ (FlatPoint → ℝ)}, IsFlatTrial V →
      ∀ {δ : ℝ} {u q : ℝ → A → FlatPoint → ℝ}, 0 ≤ δ → δ ≤ 1 → IsTrialSolution S V t₀ δ u q →
      (∀ t, |t - t₀| ≤ δ → ∀ a, FlatL2 9 (u t a) K) → (∀ n a, FlatL2 n (u t₀ a) (D n)) →
        ∀ t, |t - t₀| ≤ δ → ∀ a, FlatL2 n (q t a) B := by
  obtain ⟨B, hB⟩ := hS.exists_higher_bounds α β K D (n + 9)
  obtain ⟨C, _, h⟩ := hS.exists_time_l2 (α - 1) (β + 1) (n + 5) (by omega) (max B (16 * B))
    (l := n) (by omega)
  refine ⟨C, ?_⟩
  intro t₀ ht₀ V hV δ u q hδ₀ hδ hsol hK hD t ht
  have hBt := hB t₀ ht₀ hV hδ₀ hδ hsol hK hD t ht
  have h₁ := abs_le.mp (ht.trans hδ)
  exact h t ⟨by linarith only [h₁.1, ht₀.1], by linarith only [h₁.2, ht₀.2]⟩ hV (hsol.mem_u t)
    (hsol.mem_q t) (hsol.weak t ht)
    (fun a ↦ ((hBt a).sup (hV.flat _ (hsol.mem_u t a))).mono (le_max_right _ _))
    fun a ↦ ((hBt a).lower (by omega)).mono (le_max_left _ _)

end FlatSystem

end NLW
