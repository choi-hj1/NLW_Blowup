module

public import NLW.Acoustic.OuterFlatCauchyCompose

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symmetric systems on the flat torus and their Galerkin equations

Appendix B.2: systems `A⁰(t, x, u) u_t + ∑ A^i(t, x) ∂_i u = F(t, x, u)` with diagonal positive `A⁰`
and symmetric `A^i` independent of the unknown, as in (4.19). The equation is tested only with the
functions of a space which is invariant under the derivatives. The time derivative of the solution
is estimated with one derivative less than the solution.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- The coefficients of a symmetric system with diagonal time matrix. -/
structure FlatSystem (A : Type*) where
  mass : A → ℝ × FlatPoint × (A → ℝ) → ℝ
  flux : BootLetter → A → A → ℝ × FlatPoint × (A → ℝ) → ℝ
  source : A → ℝ × FlatPoint × (A → ℝ) → ℝ

variable {A : Type*} [Fintype A]

/-- Smooth periodic coefficients, a lower bound for the time matrix, and
symmetric spatial matrices which do not depend on the unknown. -/
structure FlatSystem.IsRegular (S : FlatSystem A) (c : ℝ) : Prop where
  pos : 0 < c
  mass : ∀ a, IsFlatCoefficient (S.mass a)
  le_mass : ∀ a p, c ≤ S.mass a p
  flux : ∀ i a b, IsFlatCoefficient (S.flux i a b)
  flux_free : ∀ i a b t x z z', S.flux i a b (t, x, z) = S.flux i a b (t, x, z')
  flux_symm : ∀ i a b p, S.flux i a b p = S.flux i b a p
  source : ∀ a, IsFlatCoefficient (S.source a)

/-- A space of smooth periodic functions invariant under the derivatives. -/
structure IsFlatTrial (V : Submodule ℝ (FlatPoint → ℝ)) : Prop where
  flat : ∀ f ∈ V, IsFlat f
  word : ∀ f ∈ V, ∀ l, flatWord [l] f ∈ V

theorem IsFlatTrial.words {V : Submodule ℝ (FlatPoint → ℝ)} (hV : IsFlatTrial V)
    {f : FlatPoint → ℝ} (hf : f ∈ V) (w : List BootLetter) : flatWord w f ∈ V := by
  induction w with
  | nil => exact hf
  | cons l w ih => exact hV.word _ ih l

namespace FlatSystem

/-- The terms without time derivative. -/
@[expose] noncomputable def force (S : FlatSystem A) (t : ℝ) (u : A → FlatPoint → ℝ) (a : A) :
    FlatPoint → ℝ := fun x ↦ flatSubst (S.source a) t u x -
  ∑ i, ∑ b, flatSubst (S.flux i a b) t u x * flatWord [i] (u b) x

/-- The equations tested with the functions of `V`. -/
@[expose] def IsWeak (S : FlatSystem A) (V : Submodule ℝ (FlatPoint → ℝ)) (t : ℝ)
    (u q : A → FlatPoint → ℝ) : Prop :=
  ∀ a, ∀ φ ∈ V, ∫ x, (flatSubst (S.mass a) t u x * q a x - S.force t u a x) * φ x ∂flatMeasure = 0

variable {S : FlatSystem A} {c α β t : ℝ} {u q : A → FlatPoint → ℝ}
  {V : Submodule ℝ (FlatPoint → ℝ)}

theorem isFlat_force (hS : S.IsRegular c) (hu : ∀ a, IsFlat (u a)) (t : ℝ) (a : A) :
    IsFlat (S.force t u a) :=
  ((hS.source a).isFlat_subst hu t).sub (IsFlat.sum _ fun i ↦ IsFlat.sum _ fun b ↦
    ((hS.flux i a b).isFlat_subst hu t).mul ((hu b).word [i]))

/-- The spatial matrices are bounded with all derivatives. -/
theorem IsRegular.exists_flux_sup (hS : S.IsRegular c) (α β : ℝ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i a b, ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ,
      FlatSup n (flatSubst (S.flux i a b) t u) C := by
  obtain ⟨C, hC, h⟩ := exists_common_constant (ι := BootLetter × A × A)
    (P := fun p C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ,
      FlatSup n (flatSubst (S.flux p.1 p.2.1 p.2.2) t u) C)
    (fun p _ _ hC h t ht u ↦ (h t ht u).mono hC) fun p ↦ by
      obtain ⟨C, _, h⟩ := (hS.flux p.1 p.2.1 p.2.2).exists_sup α β n 0
      refine ⟨C, fun t ht u ↦ ?_⟩
      have e : flatSubst (S.flux p.1 p.2.1 p.2.2) t u =
          flatSubst (S.flux p.1 p.2.1 p.2.2) t fun _ _ ↦ 0 :=
        funext fun x ↦ hS.flux_free _ _ _ _ _ _ _
      rw [e]
      refine h t ht _ (fun _ ↦ IsFlat.const 0) fun _ w _ x ↦ ?_
      have h₀ := congrFun (flatWord_const_mul 0 (IsFlat.const 0) w) x
      simp only [zero_mul] at h₀
      rw [h₀, abs_zero]
  exact ⟨C, hC, fun i a b ↦ h (i, a, b)⟩

theorem _root_.NLW.FlatL2.sup_mul {f g : FlatPoint → ℝ} {n : ℕ} {M K : ℝ} (hf : IsFlat f)
    (hg : IsFlat g) (h : FlatSup n f M) (h' : FlatL2 n g K) :
    FlatL2 n (fun x ↦ f x * g x) (2 ^ n * (M * K)) := fun w hw ↦
  flatNorm_word_mul_le hf hg (fun u v huv ↦
    (flatNorm_mul_le (hf.word u).continuous (hg.word v).continuous (h u (by omega))).trans
      (mul_le_mul_of_nonneg_left (h' v (by omega)) h.nonneg))
    (mul_nonneg h.nonneg h'.nonneg) hw

/-- The terms without time derivative contain one derivative of the unknown. -/
theorem IsRegular.exists_force_l2 (hS : S.IsRegular c) (α β : ℝ) (k : ℕ) (M : ℝ) {n : ℕ}
    (hn : n ≤ 2 * k) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup k (u a) M) → ∀ X, 1 ≤ X → (∀ a, FlatL2 (n + 1) (u a) X) →
        ∀ a, FlatL2 n (S.force t u a) (C * X) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup k (u a) M) → ∀ X, 1 ≤ X → (∀ a, FlatL2 n (u a) X) →
        FlatL2 n (flatSubst (S.source a) t u) (C * X))
    (fun a _ _ hC h t ht u hu hM X hX hL ↦ (h t ht u hu hM X hX hL).mono
      (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hX)))
    fun a ↦ ((hS.source a).exists_l2 α β k M hn).imp fun _ h ↦ h.2
  obtain ⟨C₂, hC₂, h₂⟩ := hS.exists_flux_sup α β n
  refine ⟨C₁ + (Finset.univ : Finset BootLetter).card * ((Finset.univ : Finset A).card *
    (2 ^ n * C₂)), by positivity, fun t ht u hu hM X hX hL a ↦ ?_⟩
  have hf (i : BootLetter) (b : A) := ((hS.flux i a b).isFlat_subst hu t).mul ((hu b).word [i])
  have hsum := FlatL2.sum Finset.univ (fun i ↦ IsFlat.sum Finset.univ (hf i)) fun i ↦
    FlatL2.sum Finset.univ (hf i) fun b ↦
      FlatL2.sup_mul ((hS.flux i a b).isFlat_subst hu t) ((hu b).word [i]) (h₂ i a b t ht u)
        ((hL b).word i)
  refine (FlatL2.sub ((hS.source a).isFlat_subst hu t) (IsFlat.sum _ fun i ↦ IsFlat.sum _ (hf i))
    (h₁ a t ht u hu hM X hX fun b ↦ (hL b).lower (Nat.le_succ n)) hsum).mono (le_of_eq ?_)
  ring

theorem isFlat_defect (hS : S.IsRegular c) (hu : ∀ a, IsFlat (u a)) (hq : ∀ a, IsFlat (q a))
    (t : ℝ) (a : A) : IsFlat fun x ↦ flatSubst (S.mass a) t u x * q a x - S.force t u a x :=
  (((hS.mass a).isFlat_subst hu t).mul (hq a)).sub (S.isFlat_force hS hu t a)

/-- The differentiated equations tested with a function of `V`. -/
theorem IsWeak.word (h : S.IsWeak V t u q) (hS : S.IsRegular c) (hV : IsFlatTrial V)
    (hu : ∀ a, IsFlat (u a)) (hq : ∀ a, IsFlat (q a)) (a : A) (w : List BootLetter)
    {φ : FlatPoint → ℝ} (hφ : φ ∈ V) :
    ∫ x, flatWord w (fun x ↦ flatSubst (S.mass a) t u x * q a x) x * φ x ∂flatMeasure =
      ∫ x, flatWord w (S.force t u a) x * φ x ∂flatMeasure := by
  have hm := ((hS.mass a).isFlat_subst hu t).mul (hq a)
  have hf := S.isFlat_force hS hu t a
  have hφ' := hV.flat φ hφ
  have h₁ := integral_flatWord_mul (hm.sub hf) hφ' w
  rw [h a _ (hV.words hφ w), mul_zero, flatWord_sub hm hf] at h₁
  have h₂ : ∫ x, (flatWord w (fun x ↦ flatSubst (S.mass a) t u x * q a x) x * φ x -
      flatWord w (S.force t u a) x * φ x) ∂flatMeasure = _ :=
    integral_sub (integrable_flat ((hm.word w).continuous.mul hφ'.continuous))
      (integrable_flat ((hf.word w).continuous.mul hφ'.continuous))
  simp only [sub_mul] at h₁
  linarith only [h₁, h₂]

/-- The time derivative at one order from the lower orders. The commutator
with the time matrix has at most one derivative less on the time derivative. -/
theorem IsWeak.step (h : S.IsWeak V t u q) (hS : S.IsRegular c) (hV : IsFlatTrial V)
    (hu : ∀ a, u a ∈ V) (hq : ∀ a, q a ∈ V) (a : A) {k n : ℕ} {M K G B N : ℝ} (hB : 0 ≤ B)
    (hN : 0 ≤ N) (h₁ : FlatSup k (flatSubst (S.mass a) t u) M)
    (h₂ : FlatL2 n (flatSubst (S.mass a) t u) K) (h₃ : FlatL2 n (S.force t u a) G)
    (h₄ : ∀ v : List BootLetter, v.length + 1 ≤ n → flatNorm (flatWord v (q a)) ≤ B)
    (h₅ : ∀ v : List BootLetter, v.length + k + 1 ≤ n → ∀ x, |flatWord v (q a) x| ≤ N) :
    FlatL2 n (q a) ((G + 2 ^ n * (M * B + N * K)) / c) := by
  have hu' (a : A) := hV.flat _ (hu a)
  have hq' (a : A) := hV.flat _ (hq a)
  have hm := (hS.mass a).isFlat_subst hu' t
  intro w hw
  set Q := flatWord w (q a) with hQ
  have hQf : IsFlat Q := (hq' a).word w
  set R := fun x ↦ flatWord w (fun x ↦ flatSubst (S.mass a) t u x * q a x) x -
    flatSubst (S.mass a) t u x * Q x with hR
  have hRc : Continuous R := ((hm.mul (hq' a)).word w).continuous.sub (hm.mul hQf).continuous
  have hcomm : flatNorm R ≤ 2 ^ n * (M * B + N * K) := by
    refine flatNorm_comm_le hm (hq' a) (fun v v' hv hvv ↦ ?_)
      (add_nonneg (mul_nonneg h₁.nonneg hB) (mul_nonneg hN h₂.nonneg)) hw
    have p₁ := mul_nonneg h₁.nonneg hB
    have p₂ := mul_nonneg hN h₂.nonneg
    rcases le_or_gt v.length k with hk | hk
    · refine (flatNorm_mul_le (hm.word v).continuous ((hq' a).word v').continuous (h₁ v hk)).trans ?_
      exact (mul_le_mul_of_nonneg_left (h₄ v' (by omega)) h₁.nonneg).trans
        (le_add_of_nonneg_right p₂)
    · have e : (fun x ↦ flatWord v (flatSubst (S.mass a) t u) x * flatWord v' (q a) x) =
          fun x ↦ flatWord v' (q a) x * flatWord v (flatSubst (S.mass a) t u) x :=
        funext fun x ↦ mul_comm _ _
      rw [e]
      refine (flatNorm_mul_le ((hq' a).word v').continuous (hm.word v).continuous
        (h₅ v' (by omega))).trans ?_
      exact (mul_le_mul_of_nonneg_left (h₂ v (by omega)) hN).trans (le_add_of_nonneg_left p₁)
  have hweak := h.word hS hV hu' hq' a w (hV.words (hq a) w)
  rw [← hQ] at hweak
  have hsplit : ∫ x, flatSubst (S.mass a) t u x * Q x * Q x ∂flatMeasure =
      ∫ x, flatWord w (S.force t u a) x * Q x ∂flatMeasure - ∫ x, R x * Q x ∂flatMeasure := by
    have h₆ : ∫ x, (flatWord w (fun x ↦ flatSubst (S.mass a) t u x * q a x) x * Q x -
        R x * Q x) ∂flatMeasure = _ :=
      integral_sub (integrable_flat (((hm.mul (hq' a)).word w).continuous.mul hQf.continuous))
        (integrable_flat (hRc.mul hQf.continuous))
    rw [← hweak, ← h₆]
    congr 1
    funext x
    simp only [hR]
    ring
  have hlow : c * flatNorm Q ^ 2 ≤ ∫ x, flatSubst (S.mass a) t u x * Q x * Q x ∂flatMeasure := by
    rw [sq_flatNorm, ← integral_const_mul]
    refine integral_mono (integrable_flat ((hQf.continuous.pow 2).const_mul c))
      (integrable_flat ((hm.mul hQf).mul hQf).continuous) fun x ↦ ?_
    have := mul_le_mul_of_nonneg_right (hS.le_mass a (t, x, fun b ↦ u b x)) (sq_nonneg (Q x))
    exact this.trans_eq (by rw [flatSubst]; ring)
  have c₁ := (le_abs_self _).trans (abs_integral_mul_le_flatNorm
    ((S.isFlat_force hS hu' t a).word w).continuous hQf.continuous)
  have c₂ := (neg_le_abs _).trans (abs_integral_mul_le_flatNorm hRc hQf.continuous)
  have hQn := flatNorm_nonneg Q
  rw [le_div_iff₀ hS.pos]
  rcases hQn.eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul]
    exact add_nonneg h₃.nonneg ((flatNorm_nonneg _).trans hcomm)
  · refine le_of_mul_le_mul_right (a := flatNorm Q) ?_ h₀
    have b₁ := mul_le_mul_of_nonneg_right (h₃ w hw) hQn
    have b₂ := mul_le_mul_of_nonneg_right hcomm hQn
    linarith only [hsplit, hlow, c₁, c₂, b₁, b₂]

end FlatSystem

end NLW
