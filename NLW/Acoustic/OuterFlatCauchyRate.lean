module

public import NLW.Acoustic.OuterFlatCauchySystem

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rate of change of the differentiated energies

Appendix B.2: preparations for the rate of change of the energy with the matrix `A⁰`. The file
defines this rate, proves that the principal terms cancel by symmetry, and bounds the time
derivative in `L²`; the space `V` of test functions does not enter the constant. The energy
inequality is `FlatSystem.IsRegular.exists_rate_le` in `OuterFlatCauchyEnergy`.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

variable {A : Type*} [Fintype A]

/-- Integration by parts in the principal terms of a symmetric system. -/
theorem symmetric_flux_eq (l : BootLetter) {G : A → A → FlatPoint → ℝ} {v : A → FlatPoint → ℝ}
    (hG : ∀ a b, IsFlat (G a b)) (hs : ∀ a b x, G a b x = G b a x) (hv : ∀ a, IsFlat (v a)) :
    2 * ∑ a, ∑ b, ∫ x, G a b x * flatWord [l] (v b) x * v a x ∂flatMeasure =
      -∑ a, ∑ b, ∫ x, flatWord [l] (G a b) x * (v b x * v a x) ∂flatMeasure := by
  let I (a b : A) : ℝ := ∫ x, G a b x * flatWord [l] (v b) x * v a x ∂flatMeasure
  let J (a b : A) : ℝ := ∫ x, flatWord [l] (G a b) x * (v b x * v a x) ∂flatMeasure
  have parts (a b : A) : I a b = -J a b - I b a := by
    have h₁ := integral_flatWord_single_mul (hG a b) ((hv b).mul (hv a)) l
    have e : flatWord [l] (fun x ↦ v b x * v a x) =
        fun x ↦ v b x * flatWord [l] (v a) x + flatWord [l] (v b) x * v a x := by
      rw [flatWord_mul (hv b) (hv a)]
      funext x
      simp [outerChartSplits]
    have h₂ : ∫ x, (G b a x * flatWord [l] (v a) x * v b x + G a b x * flatWord [l] (v b) x * v a x)
        ∂flatMeasure = I b a + I a b :=
      integral_add (integrable_flat (((hG b a).mul ((hv a).word [l])).mul (hv b)).continuous)
        (integrable_flat (((hG a b).mul ((hv b).word [l])).mul (hv a)).continuous)
    have h₃ : ∫ x, G a b x * flatWord [l] (fun x ↦ v b x * v a x) x ∂flatMeasure =
        I b a + I a b := by
      rw [← h₂, e]
      congr 1
      funext x
      rw [hs b a]
      ring
    rw [h₃] at h₁
    change J a b = _ at h₁
    linarith only [h₁]
  have hswap : ∑ a, ∑ b, I b a = ∑ a, ∑ b, I a b := Finset.sum_comm
  have h₁ : ∑ a, ∑ b, I a b = ∑ a, ∑ b, (-J a b - I b a) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ parts a b
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h₁
  change 2 * ∑ a, ∑ b, I a b = -∑ a, ∑ b, J a b
  linarith only [h₁, hswap]

/-- The principal terms of a symmetric system lose no derivative. -/
theorem abs_symmetric_flux_le (l : BootLetter) {G : A → A → FlatPoint → ℝ} {v : A → FlatPoint → ℝ}
    (hG : ∀ a b, IsFlat (G a b)) (hs : ∀ a b x, G a b x = G b a x) (hv : ∀ a, IsFlat (v a))
    {M X : ℝ} (hM : ∀ a b, FlatSup 1 (G a b) M) (hX : ∀ a, flatNorm (v a) ≤ X) :
    |∑ a, ∑ b, ∫ x, G a b x * flatWord [l] (v b) x * v a x ∂flatMeasure| ≤
      (Finset.univ : Finset A).card * ((Finset.univ : Finset A).card * (M * (X * X))) := by
  let I (a b : A) : ℝ := ∫ x, G a b x * flatWord [l] (v b) x * v a x ∂flatMeasure
  let J (a b : A) : ℝ := ∫ x, flatWord [l] (G a b) x * (v b x * v a x) ∂flatMeasure
  have hsum : 2 * ∑ a, ∑ b, I a b = -∑ a, ∑ b, J a b := symmetric_flux_eq l hG hs hv
  have hJ (a b : A) : |J a b| ≤ M * (X * X) := by
    have hX₀ : 0 ≤ X := (flatNorm_nonneg _).trans (hX a)
    have e : J a b = ∫ x, (flatWord [l] (G a b) x * v b x) * v a x ∂flatMeasure := by
      dsimp only [J]
      congr 1
      funext x
      ring
    rw [e]
    refine (abs_integral_mul_le_flatNorm (((hG a b).word [l]).mul (hv b)).continuous
      (hv a).continuous).trans ?_
    have h₁ := flatNorm_mul_le ((hG a b).word [l]).continuous (hv b).continuous
      ((hM a b) [l] le_rfl)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hX b) (hM a b).nonneg)
    exact (mul_le_mul h₂ (hX a) (flatNorm_nonneg _) (mul_nonneg (hM a b).nonneg hX₀)).trans_eq
      (mul_assoc _ _ _)
  have hJs : |∑ a, ∑ b, J a b| ≤
      (Finset.univ : Finset A).card * ((Finset.univ : Finset A).card * (M * (X * X))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ hJ a b)).trans_eq ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
  have h₂ : |2 * ∑ a, ∑ b, I a b| = |∑ a, ∑ b, J a b| := by rw [hsum, abs_neg]
  rw [abs_mul, abs_two] at h₂
  have h₃ := abs_nonneg (∑ a, ∑ b, I a b)
  change |∑ a, ∑ b, I a b| ≤ _
  linarith only [h₂, h₃, hJs]

namespace FlatSystem

variable {S : FlatSystem A} {c α β t : ℝ} {u q : A → FlatPoint → ℝ}
  {V : Submodule ℝ (FlatPoint → ℝ)}

/-- The time derivative of the time matrix along the solution. -/
@[expose] noncomputable def massRate [DecidableEq A] (S : FlatSystem A) (t : ℝ)
    (u q : A → FlatPoint → ℝ) (a : A) : FlatPoint → ℝ := fun x ↦
  flatSubst (inwardTraceDirectional (1, 0, 0) (S.mass a)) t u x +
    ∑ b, flatSubst (inwardTraceDirectional (0, 0, Pi.single b 1) (S.mass a)) t u x * q b x

/-- The rate of change of the energy of one word. -/
@[expose] noncomputable def energyRate [DecidableEq A] (S : FlatSystem A) (t : ℝ)
    (u q : A → FlatPoint → ℝ) (w : List BootLetter) : ℝ :=
  ∑ a, ∫ x, (S.massRate t u q a x * flatWord w (u a) x ^ 2 +
    2 * (flatSubst (S.mass a) t u x * flatWord w (q a) x * flatWord w (u a) x)) ∂flatMeasure

/-- The time derivative through all orders below the last one. -/
theorem IsRegular.exists_time_l2 (hS : S.IsRegular c) (α β : ℝ) (k : ℕ) (hk : 5 ≤ k) (M : ℝ)
    {l : ℕ} (hl : l + 2 ≤ 2 * k) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ {V : Submodule ℝ (FlatPoint → ℝ)}, IsFlatTrial V →
      ∀ {u q : A → FlatPoint → ℝ}, (∀ a, u a ∈ V) → (∀ a, q a ∈ V) → S.IsWeak V t u q →
      (∀ a, FlatSup k (u a) M) → (∀ a, FlatL2 (l + 1) (u a) M) →
        ∀ a, FlatL2 l (q a) C := by
  have hM₁ : 1 ≤ max M 1 := le_max_right _ _
  have main (j : ℕ) : j ≤ l + 1 → ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ {V : Submodule ℝ (FlatPoint → ℝ)},
      IsFlatTrial V → ∀ {u q : A → FlatPoint → ℝ}, (∀ a, u a ∈ V) → (∀ a, q a ∈ V) →
      S.IsWeak V t u q → (∀ a, FlatSup k (u a) M) → (∀ a, FlatL2 (l + 1) (u a) M) →
        ∀ a, ∀ v : List BootLetter, v.length + 1 ≤ j → flatNorm (flatWord v (q a)) ≤ C := by
    induction j with
    | zero => exact fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ v hv ↦ absurd hv (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨B, hB, h₀⟩ := ih (by omega)
      obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := A)
        (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
          (∀ a, FlatSup k (u a) M) → FlatSup k (flatSubst (S.mass a) t u) C)
        (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
        fun a ↦ ((hS.mass a).exists_sup α β k M).imp fun _ h ↦ h.2
      obtain ⟨C₂, hC₂, h₂⟩ := exists_common_constant (ι := A)
        (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
          (∀ a, FlatSup k (u a) M) → ∀ X, 1 ≤ X → (∀ a, FlatL2 j (u a) X) →
            FlatL2 j (flatSubst (S.mass a) t u) (C * X))
        (fun a _ _ hC h t ht u hu hM X hX hL ↦ (h t ht u hu hM X hX hL).mono
          (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hX)))
        fun a ↦ ((hS.mass a).exists_l2 α β k M (n := j) (by omega)).imp fun _ h ↦ h.2
      obtain ⟨C₃, hC₃, h₃⟩ := hS.exists_force_l2 α β k M (n := j) (by omega)
      have hc := hS.pos
      refine ⟨(C₃ * max M 1 + 2 ^ j * (C₁ * B + 16 * B * (C₂ * max M 1))) / c, by positivity, ?_⟩
      intro t ht V hV u q hu hq hw hsup hL a v hv
      have hu' (a : A) := hV.flat _ (hu a)
      have hq₀ := h₀ t ht hV hu hq hw hsup hL
      have hL' (n : ℕ) (hn : n ≤ l + 1) (a : A) : FlatL2 n (u a) (max M 1) :=
        ((hL a).lower hn).mono (le_max_left _ _)
      exact hw.step hS hV hu hq a hB (by positivity) (h₁ a t ht u hu' hsup)
        (h₂ a t ht u hu' hsup _ hM₁ (hL' j (by omega)))
        (h₃ t ht u hu' hsup _ hM₁ (hL' (j + 1) (by omega)) a) (hq₀ a)
        (fun v' hv' x ↦ ((hV.flat _ (hq a)).word v').abs_le (fun v'' hv'' ↦ by
          rw [← flatWord_append]
          exact hq₀ a _ (by rw [List.length_append]; omega)) x) v (by omega)
  obtain ⟨B, hB, h₀⟩ := main (l + 1) le_rfl
  exact ⟨B, hB, fun t ht _ hV _ _ hu hq hw hsup hL a v hv ↦
    h₀ t ht hV hu hq hw hsup hL a v (by omega)⟩

end FlatSystem

end NLW
