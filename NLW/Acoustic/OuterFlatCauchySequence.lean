module

public import NLW.Acoustic.OuterFlatCauchyCompare

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A convergent sequence of Galerkin solutions

Appendix B.2: estimates used for the convergence of the Galerkin solutions. The file bounds the
defect with its derivatives, bounds the difference of the time derivatives of two approximate
solutions, and proves two limits. The convergence is in `FlatSystem.IsRegular.exists_approximation`
of `OuterFlatCauchyApproximate`.
-/

public section

namespace NLW

open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {A : Type*} [Fintype A] {S : FlatSystem A} {c : ℝ}

namespace FlatSystem

/-- The defect is bounded with its derivatives. -/
theorem IsRegular.exists_defect_sup (hS : S.IsRegular c) (α β : ℝ) (n : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ u q : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, IsFlat (q a)) → (∀ a, FlatSup (n + 1) (u a) M) → (∀ a, FlatSup n (q a) M) →
        ∀ a, FlatSup n (S.defect t u q a) C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup n (u a) M) → FlatSup n (flatSubst (S.mass a) t u) C)
    (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun a ↦ ((hS.mass a).exists_sup α β n M).imp fun _ h ↦ h.2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup n (u a) M) → FlatSup n (flatSubst (S.source a) t u) C)
    (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun a ↦ ((hS.source a).exists_sup α β n M).imp fun _ h ↦ h.2
  obtain ⟨C₃, hC₃, h₃⟩ := hS.exists_flux_sup α β n
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  refine ⟨2 ^ n * (C₁ * M') + (C₂ + (Finset.univ : Finset BootLetter).card *
    ((Finset.univ : Finset A).card * (2 ^ n * (C₃ * M')))), by positivity, ?_⟩
  intro t ht u q hu hq hM hMq a
  have hf (i : BootLetter) (b : A) := ((hS.flux i a b).isFlat_subst hu t).mul ((hu b).word [i])
  have hM₀ (a : A) := (hM a).lower (Nat.le_succ n)
  have k₁ := FlatSup.mul ((hS.mass a).isFlat_subst hu t) (hq a) (h₁ a t ht u hu hM₀)
    ((hMq a).mono (le_max_left M 0))
  have k₂ := FlatSup.sum Finset.univ (fun i ↦ IsFlat.sum Finset.univ (hf i)) fun i ↦
    FlatSup.sum Finset.univ (hf i) fun b ↦
      FlatSup.mul ((hS.flux i a b).isFlat_subst hu t) ((hu b).word [i]) (h₃ i a b t ht u)
        (((hM b).word i).mono (le_max_left M 0))
  exact FlatSup.sub (((hS.mass a).isFlat_subst hu t).mul (hq a)) (S.isFlat_force hS hu t a) k₁
    (FlatSup.sub ((hS.source a).isFlat_subst hu t) (IsFlat.sum _ fun i ↦ IsFlat.sum _ (hf i))
      (h₂ a t ht u hu hM₀) k₂)

/-- The time derivatives at a point from the equations. -/
theorem IsRegular.exists_rate_lipschitz (hS : S.IsRegular c) (α β M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ u q v p : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, IsFlat (v a)) → (∀ a x, |u a x| ≤ M) → (∀ a x, |q a x| ≤ M) → (∀ a x, |v a x| ≤ M) →
      ∀ θ, (∀ a x, |S.defect t u q a x| ≤ θ) → (∀ a x, |S.defect t v p a x| ≤ θ) →
      (∀ a, FlatSup 1 (fun x ↦ v a x - u a x) θ) → ∀ a x, |p a x - q a x| ≤ C * θ := by
  have hc := hS.pos
  obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ x, ∀ z z' : A → ℝ, (∀ a, |z a| ≤ M) → (∀ a, |z' a| ≤ M) →
      |S.source a (t, x, z') - S.source a (t, x, z)| ≤ C * ∑ a, |z' a - z a|)
    (fun a _ _ hC h t ht x z z' hz hz' ↦ (h t ht x z z' hz hz').trans
      (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    fun a ↦ ((hS.source a).exists_lipschitz α β M).imp fun _ h ↦ h.2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ x, ∀ z z' : A → ℝ, (∀ a, |z a| ≤ M) → (∀ a, |z' a| ≤ M) →
      |S.mass a (t, x, z') - S.mass a (t, x, z)| ≤ C * ∑ a, |z' a - z a|)
    (fun a _ _ hC h t ht x z z' hz hz' ↦ (h t ht x z z' hz hz').trans
      (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    fun a ↦ ((hS.mass a).exists_lipschitz α β M).imp fun _ h ↦ h.2
  obtain ⟨C₃, hC₃, h₃⟩ := hS.exists_flux_sup α β 0
  set NA : ℝ := ((Finset.univ : Finset A).card : ℝ)
  set NB : ℝ := ((Finset.univ : Finset BootLetter).card : ℝ)
  have hNA : 0 ≤ NA := Nat.cast_nonneg _
  have hNB : 0 ≤ NB := Nat.cast_nonneg _
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  refine ⟨(2 + C₁ * NA + NB * (NA * C₃) + C₂ * NA * M') / c, by positivity, ?_⟩
  intro t ht u q v p hu hv hu₀ hq₀ hv₀ θ hdu hdv hθ a x
  have hθ₀ : 0 ≤ θ := (abs_nonneg _).trans (hdu a x)
  have hsum : ∑ b, |v b x - u b x| ≤ NA * θ := by
    refine (Finset.sum_le_sum fun b _ ↦ hθ b [] (Nat.zero_le _) x).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have e₁ : ∑ i, ∑ b, flatSubst (S.flux i a b) t v x * flatWord [i] (fun x ↦ v b x - u b x) x =
      ∑ i, ∑ b, flatSubst (S.flux i a b) t v x * flatWord [i] (v b) x -
        ∑ i, ∑ b, flatSubst (S.flux i a b) t u x * flatWord [i] (u b) x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [flatWord_sub (hv b) (hu b)]
    have : flatSubst (S.flux i a b) t u x = flatSubst (S.flux i a b) t v x :=
      hS.flux_free _ _ _ _ _ _ _
    rw [this]
    ring
  have e₂ : flatSubst (S.mass a) t v x * (p a x - q a x) =
      S.defect t v p a x - S.defect t u q a x +
        (flatSubst (S.source a) t v x - flatSubst (S.source a) t u x) -
        ∑ i, ∑ b, flatSubst (S.flux i a b) t v x * flatWord [i] (fun x ↦ v b x - u b x) x -
        (flatSubst (S.mass a) t v x - flatSubst (S.mass a) t u x) * q a x := by
    rw [e₁]
    unfold defect force
    ring
  have b₁ : |flatSubst (S.source a) t v x - flatSubst (S.source a) t u x| ≤ C₁ * (NA * θ) :=
    (h₁ a t ht x _ _ (fun b ↦ hu₀ b x) fun b ↦ hv₀ b x).trans (mul_le_mul_of_nonneg_left hsum hC₁)
  have b₂ : |(flatSubst (S.mass a) t v x - flatSubst (S.mass a) t u x) * q a x| ≤
      C₂ * (NA * θ) * M' := by
    rw [abs_mul]
    exact mul_le_mul ((h₂ a t ht x _ _ (fun b ↦ hu₀ b x) fun b ↦ hv₀ b x).trans
      (mul_le_mul_of_nonneg_left hsum hC₂)) ((hq₀ a x).trans (le_max_left _ _)) (abs_nonneg _)
      (by positivity)
  have b₃ : |∑ i, ∑ b, flatSubst (S.flux i a b) t v x *
      flatWord [i] (fun x ↦ v b x - u b x) x| ≤ NB * (NA * (C₃ * θ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [abs_mul]
    exact mul_le_mul (h₃ i a b t ht v [] le_rfl x) (hθ b [i] le_rfl x) (abs_nonneg _) hC₃
  have hm : c ≤ flatSubst (S.mass a) t v x := hS.le_mass a _
  have h₄ : c * |p a x - q a x| ≤ |flatSubst (S.mass a) t v x * (p a x - q a x)| := by
    rw [abs_mul, abs_of_nonneg (hc.le.trans hm)]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  rw [e₂] at h₄
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  refine h₄.trans ?_
  have c₁ := hdu a x
  have c₂ := hdv a x
  rw [abs_le] at b₁ b₂ b₃ c₁ c₂ ⊢
  constructor <;> linarith only [b₁.1, b₁.2, b₂.1, b₂.2, b₃.1, b₃.2, c₁.1, c₁.2, c₂.1, c₂.2]

end FlatSystem

/-- The quantity which measures the degree of the trigonometric polynomials. -/
theorem tendsto_flat_rate (K : ℝ) :
    Tendsto (fun N : ℕ ↦ K / √((N : ℝ) + 2)) atTop (𝓝 0) := by
  refine Tendsto.div_atTop tendsto_const_nhds ?_
  refine Real.tendsto_sqrt_atTop.comp ?_
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem tendsto_sqrt_small {F : ℕ → ℝ} (hF : Tendsto F atTop (𝓝 0)) (B : ℝ) :
    Tendsto (fun N ↦ 16 * √(F N * B)) atTop (𝓝 0) := by
  have h : Continuous fun y : ℝ ↦ 16 * √(y * B) := by fun_prop
  have h₁ := (h.tendsto 0).comp hF
  have e : 16 * √(0 * B) = 0 := by rw [zero_mul, Real.sqrt_zero, mul_zero]
  rw [e] at h₁
  exact h₁

end NLW
