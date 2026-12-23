module

public import NLW.Acoustic.OuterFlatCauchyRate

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The differentiated energy inequality

Appendix B.2: the rate of change of the energy of each word of the highest order is at most a
constant times the square of the highest norm. The constant depends on the norm of one order less,
so the inequality is linear at each higher order.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

variable {A : Type*} [Fintype A]

namespace FlatSystem

variable {S : FlatSystem A} {c α β t : ℝ} {u q : A → FlatPoint → ℝ}
  {V : Submodule ℝ (FlatPoint → ℝ)}

/-- The terms with one spatial derivative, for one word. -/
private theorem flux_word_le (hS : S.IsRegular c) (hu : ∀ a, IsFlat (u a)) {n : ℕ} {M X : ℝ}
    (hF : ∀ i a b, FlatSup n (flatSubst (S.flux i a b) t u) M) (hn : 1 ≤ n) (hX₀ : 0 ≤ X)
    (hX : ∀ a, FlatL2 n (u a) X) {w : List BootLetter} (hw : w.length ≤ n) (i : BootLetter) :
    |∑ a, ∑ b, ∫ x, flatWord w (fun x ↦ flatSubst (S.flux i a b) t u x * flatWord [i] (u b) x) x *
      flatWord w (u a) x ∂flatMeasure| ≤ (Finset.univ : Finset A).card *
        ((Finset.univ : Finset A).card * ((1 + 2 ^ n) * (M * (X * X)))) := by
  have hf (a b : A) := (hS.flux i a b).isFlat_subst hu t
  have hv (a : A) := (hu a).word w
  set R : A → A → FlatPoint → ℝ := fun a b x ↦
    flatWord w (fun x ↦ flatSubst (S.flux i a b) t u x * flatWord [i] (u b) x) x -
      flatSubst (S.flux i a b) t u x * flatWord w (flatWord [i] (u b)) x with hR
  have hRc (a b : A) : Continuous (R a b) :=
    (((hf a b).mul ((hu b).word [i])).word w).continuous.sub
      ((hf a b).mul (((hu b).word [i]).word w)).continuous
  have hcomm (a b : A) : flatNorm (R a b) ≤ 2 ^ n * (M * X) := by
    refine flatNorm_comm_le (hf a b) ((hu b).word [i]) (fun v v' hv' hvv ↦ ?_)
      (mul_nonneg (hF i a b).nonneg hX₀) hw
    refine (flatNorm_mul_le ((hf a b).word v).continuous (((hu b).word [i]).word v').continuous
      (hF i a b v (by omega))).trans (mul_le_mul_of_nonneg_left ?_ (hF i a b).nonneg)
    rw [← flatWord_append]
    exact hX b _ (by simp only [List.length_append, List.length_singleton]; omega)
  have hmain := abs_symmetric_flux_le i (v := fun a ↦ flatWord w (u a)) hf
    (fun a b x ↦ hS.flux_symm i a b _) hv (fun a b ↦ (hF i a b).lower hn) fun a ↦ hX a w hw
  have hrest : |∑ a, ∑ b, ∫ x, R a b x * flatWord w (u a) x ∂flatMeasure| ≤
      (Finset.univ : Finset A).card * ((Finset.univ : Finset A).card *
        (2 ^ n * (M * X) * X)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
        (abs_integral_mul_le_flatNorm (hRc a b) (hv a).continuous).trans
          (mul_le_mul (hcomm a b) (hX a w hw) (flatNorm_nonneg _)
            ((flatNorm_nonneg _).trans (hcomm a b))))).trans_eq ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ a, ∑ b, ∫ x, flatWord w (fun x ↦ flatSubst (S.flux i a b) t u x *
      flatWord [i] (u b) x) x * flatWord w (u a) x ∂flatMeasure =
      ∑ a, ∑ b, ∫ x, flatSubst (S.flux i a b) t u x * flatWord [i] (flatWord w (u b)) x *
        flatWord w (u a) x ∂flatMeasure +
        ∑ a, ∑ b, ∫ x, R a b x * flatWord w (u a) x ∂flatMeasure := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h₁ : ∫ x, (flatSubst (S.flux i a b) t u x * flatWord [i] (flatWord w (u b)) x *
        flatWord w (u a) x + R a b x * flatWord w (u a) x) ∂flatMeasure = _ :=
      integral_add (integrable_flat (((hf a b).mul ((hv b).word [i])).mul (hv a)).continuous)
        (integrable_flat ((hRc a b).mul (hv a).continuous))
    rw [← h₁]
    congr 1
    funext x
    simp only [hR]
    rw [flatWord_comm (hu b) w [i]]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hmain hrest).trans_eq ?_)
  ring

/-- Appendix B.2, the energy inequality for the highest derivatives. The bounds of one order less
and of half as many derivatives in supremum enter only through the constant. -/
theorem IsRegular.exists_rate_le [DecidableEq A] (hS : S.IsRegular c) (α β : ℝ) (k : ℕ)
    (hk : 5 ≤ k) (M : ℝ) {l : ℕ} (hl₄ : 4 ≤ l) (hl : l + 2 ≤ 2 * k) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ {V : Submodule ℝ (FlatPoint → ℝ)}, IsFlatTrial V →
      ∀ {u q : A → FlatPoint → ℝ}, (∀ a, u a ∈ V) → (∀ a, q a ∈ V) → S.IsWeak V t u q →
      (∀ a, FlatSup k (u a) M) → (∀ a, FlatL2 (l + 1) (u a) M) → ∀ X, 1 ≤ X →
      (∀ a, FlatL2 (l + 2) (u a) X) → (∀ a, FlatL2 (l + 1) (q a) (C * X)) ∧
        ∀ w : List BootLetter, w.length ≤ l + 2 → |S.energyRate t u q w| ≤ C * X ^ 2 := by
  have hM₁ : 1 ≤ max M 1 := le_max_right _ _
  have hc := hS.pos
  -- The constants.
  obtain ⟨B, hB, h₀⟩ := hS.exists_time_l2 α β k hk M hl
  obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup k (u a) M) → FlatSup k (flatSubst (S.mass a) t u) C)
    (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun a ↦ ((hS.mass a).exists_sup α β k M).imp fun _ h ↦ h.2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup k (u a) M) → ∀ X, 1 ≤ X → (∀ a, FlatL2 (l + 2) (u a) X) →
        FlatL2 (l + 2) (flatSubst (S.mass a) t u) (C * X))
    (fun a _ _ hC h t ht u hu hM X hX hL ↦ (h t ht u hu hM X hX hL).mono
      (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hX)))
    fun a ↦ ((hS.mass a).exists_l2 α β k M hl).imp fun _ h ↦ h.2
  obtain ⟨C₃, hC₃, h₃⟩ := hS.exists_force_l2 α β k M (n := l + 1) (by omega)
  obtain ⟨C₄, hC₄, h₄⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup k (u a) M) → ∀ X, 1 ≤ X → (∀ a, FlatL2 (l + 2) (u a) X) →
        FlatL2 (l + 2) (flatSubst (S.source a) t u) (C * X))
    (fun a _ _ hC h t ht u hu hM X hX hL ↦ (h t ht u hu hM X hX hL).mono
      (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hX)))
    fun a ↦ ((hS.source a).exists_l2 α β k M hl).imp fun _ h ↦ h.2
  obtain ⟨C₅, hC₅, h₅⟩ := hS.exists_flux_sup α β (l + 2)
  obtain ⟨C₆, hC₆, h₆⟩ := exists_common_constant (ι := A × Option A)
    (P := fun p C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup k (u a) M) → FlatSup k (flatSubst (inwardTraceDirectional
        (p.2.elim (1, 0, 0) fun b ↦ (0, 0, Pi.single b 1)) (S.mass p.1)) t u) C)
    (fun p _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun p ↦ (((hS.mass p.1).directional _).exists_sup α β k M).imp fun _ h ↦ h.2
  set NA : ℝ := ((Finset.univ : Finset A).card : ℝ)
  set NB : ℝ := ((Finset.univ : Finset BootLetter).card : ℝ)
  have hNA : 0 ≤ NA := Nat.cast_nonneg _
  have hNB : 0 ≤ NB := Nat.cast_nonneg _
  -- The time derivative of the solution at the last order but one.
  let C₇ := (C₃ + 2 ^ (l + 1) * (C₁ * B + 16 * B * (C₂ * max M 1))) / c
  have hC₇ : 0 ≤ C₇ := by dsimp only [C₇]; positivity
  let Cm := 2 ^ (l + 2) * (C₁ * C₇ + 16 * B * C₂)
  have hCm : 0 ≤ Cm := by dsimp only [Cm]; positivity
  let Cr := NA * (C₆ + NA * (C₆ * (16 * B))) + 2 * (NA * C₄ + NB * (NA * (NA *
    ((1 + 2 ^ (l + 2)) * C₅))) + NA * Cm)
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  refine ⟨C₇ + Cr, by positivity, ?_⟩
  intro t ht V hV u q hu hq hweak hsup hL X hX hLX
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hu' (a : A) := hV.flat _ (hu a)
  have hq' (a : A) := hV.flat _ (hq a)
  have hm (a : A) := (hS.mass a).isFlat_subst hu' t
  have hqB := h₀ t ht hV hu hq hweak hsup hL
  have hqs (a : A) : FlatSup (l - 4) (q a) (16 * B) :=
    FlatL2.sup (hq' a) ((hqB a).lower (by omega))
  have hqX (a : A) : FlatL2 (l + 1) (q a) (C₇ * X) := by
    have hL' (a : A) : FlatL2 (l + 1) (u a) (max M 1) := (hL a).mono (le_max_left _ _)
    have hmass : FlatL2 (l + 1) (flatSubst (S.mass a) t u) (C₂ * max M 1 * X) := by
      refine ((h₂ a t ht u hu' hsup X hX hLX).lower (Nat.le_succ _)).mono ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₂ hM₁) hX₀
    refine (hweak.step hS hV hu hq a hB (by positivity : 0 ≤ 16 * B) (h₁ a t ht u hu' hsup)
      hmass (h₃ t ht u hu' hsup X hX hLX a) (fun v hv ↦ hqB a v (by omega))
      fun v hv ↦ hqs a v (by omega)).mono ?_
    dsimp only [C₇]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    have p₁ := mul_le_mul_of_nonneg_left hX
      (by positivity : 0 ≤ (2 : ℝ) ^ (l + 1) * (C₁ * B))
    linarith only [p₁]
  refine ⟨fun a ↦ (hqX a).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCr) hX₀),
    fun w hw ↦ ?_⟩
  have hv (a : A) := (hu' a).word w
  -- The commutator with the time matrix.
  set R : A → FlatPoint → ℝ := fun a x ↦ flatWord w (fun x ↦ flatSubst (S.mass a) t u x * q a x) x -
    flatSubst (S.mass a) t u x * flatWord w (q a) x with hR
  have hRc (a : A) : Continuous (R a) := (((hm a).mul (hq' a)).word w).continuous.sub
    ((hm a).mul ((hq' a).word w)).continuous
  have hcomm (a : A) : flatNorm (R a) ≤ Cm * X := by
    have p₁ : 0 ≤ C₁ * (C₇ * X) := by positivity
    have p₂ : 0 ≤ 16 * B * (C₂ * X) := by positivity
    refine (flatNorm_comm_le (hm a) (hq' a) (B := C₁ * (C₇ * X) + 16 * B * (C₂ * X))
      (fun v v' hv' hvv ↦ ?_) (add_nonneg p₁ p₂) hw).trans_eq (by dsimp only [Cm]; ring)
    rcases le_or_gt v.length k with hk' | hk'
    · refine (flatNorm_mul_le ((hm a).word v).continuous ((hq' a).word v').continuous
        (h₁ a t ht u hu' hsup v hk')).trans ?_
      exact (mul_le_mul_of_nonneg_left (hqX a v' (by omega)) hC₁).trans (le_add_of_nonneg_right p₂)
    · have e : (fun x ↦ flatWord v (flatSubst (S.mass a) t u) x * flatWord v' (q a) x) =
          fun x ↦ flatWord v' (q a) x * flatWord v (flatSubst (S.mass a) t u) x :=
        funext fun x ↦ mul_comm _ _
      rw [e]
      refine (flatNorm_mul_le ((hq' a).word v').continuous ((hm a).word v).continuous
        (hqs a v' (by omega))).trans ?_
      exact (mul_le_mul_of_nonneg_left (h₂ a t ht u hu' hsup X hX hLX v (by omega))
        (by positivity)).trans (le_add_of_nonneg_left p₁)
  -- The terms with the time derivative of the time matrix.
  have hrate (a : A) (x : FlatPoint) : |S.massRate t u q a x| ≤ C₆ + NA * (C₆ * (16 * B)) := by
    refine (abs_add_le _ _).trans (add_le_add (h₆ (a, none) t ht u hu' hsup [] (Nat.zero_le _) x) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [abs_mul]
    exact mul_le_mul (h₆ (a, some b) t ht u hu' hsup [] (Nat.zero_le _) x)
      (hqs b [] (Nat.zero_le _) x) (abs_nonneg _) hC₆
  have hrf (a : A) : IsFlat (S.massRate t u q a) :=
    (((hS.mass a).directional _).isFlat_subst hu' t).add (IsFlat.sum _ fun b ↦
      (((hS.mass a).directional _).isFlat_subst hu' t).mul (hq' b))
  have t₁ (a : A) : |∫ x, S.massRate t u q a x * flatWord w (u a) x ^ 2 ∂flatMeasure| ≤
      (C₆ + NA * (C₆ * (16 * B))) * X ^ 2 := by
    have e : ∫ x, S.massRate t u q a x * flatWord w (u a) x ^ 2 ∂flatMeasure =
        ∫ x, S.massRate t u q a x * flatWord w (u a) x * flatWord w (u a) x ∂flatMeasure := by
      congr 1
      funext x
      ring
    rw [e]
    have hn := hLX a w hw
    have h₇ := flatNorm_mul_le (hrf a).continuous (hv a).continuous (hrate a)
    have h₈ : 0 ≤ C₆ + NA * (C₆ * (16 * B)) := by positivity
    refine (abs_integral_mul_le_flatNorm ((hrf a).mul (hv a)).continuous (hv a).continuous).trans ?_
    refine (mul_le_mul (h₇.trans (mul_le_mul_of_nonneg_left hn h₈)) hn (flatNorm_nonneg _)
      (mul_nonneg h₈ hX₀)).trans_eq (by ring)
  -- The principal terms, by the equations.
  let J (a : A) : ℝ := ∫ x, flatSubst (S.mass a) t u x * flatWord w (q a) x * flatWord w (u a) x
    ∂flatMeasure
  let Js (a : A) : ℝ := ∫ x, flatWord w (flatSubst (S.source a) t u) x * flatWord w (u a) x
    ∂flatMeasure
  let Jf (i : BootLetter) (a b : A) : ℝ := ∫ x, flatWord w (fun x ↦
    flatSubst (S.flux i a b) t u x * flatWord [i] (u b) x) x * flatWord w (u a) x ∂flatMeasure
  let Jr (a : A) : ℝ := ∫ x, R a x * flatWord w (u a) x ∂flatMeasure
  have hJ (a : A) : J a = Js a - ∑ i, ∑ b, Jf i a b - Jr a := by
    have e₁ := hweak.word hS hV hu' hq' a w (hV.words (hu a) w)
    have hsf := (hS.source a).isFlat_subst hu' t
    have hff (i : BootLetter) (b : A) := ((hS.flux i a b).isFlat_subst hu' t).mul ((hu' b).word [i])
    have hfs (i : BootLetter) := IsFlat.sum Finset.univ (hff i)
    have e₂ : flatWord w (S.force t u a) = fun x ↦ flatWord w (flatSubst (S.source a) t u) x -
        ∑ i, ∑ b, flatWord w (fun x ↦ flatSubst (S.flux i a b) t u x * flatWord [i] (u b) x) x := by
      unfold force
      rw [flatWord_sub hsf (IsFlat.sum _ hfs), flatWord_sum _ hfs]
      funext x
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ congrFun (flatWord_sum _ (hff i) w) x
    have hi (i : BootLetter) (b : A) : Integrable (fun x ↦ flatWord w (fun x ↦
        flatSubst (S.flux i a b) t u x * flatWord [i] (u b) x) x * flatWord w (u a) x) flatMeasure :=
      integrable_flat (((hff i b).word w).mul (hv a)).continuous
    have e₃ : ∫ x, flatWord w (S.force t u a) x * flatWord w (u a) x ∂flatMeasure =
        Js a - ∑ i, ∑ b, Jf i a b := by
      rw [e₂]
      have e₄ : ∫ x, ∑ i, ∑ b, flatWord w (fun x ↦ flatSubst (S.flux i a b) t u x *
          flatWord [i] (u b) x) x * flatWord w (u a) x ∂flatMeasure = ∑ i, ∑ b, Jf i a b := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun b _ ↦ hi i b]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun b _ ↦ hi i b
      rw [← e₄]
      have e₅ : ∫ x, (flatWord w (flatSubst (S.source a) t u) x * flatWord w (u a) x -
          ∑ i, ∑ b, flatWord w (fun x ↦ flatSubst (S.flux i a b) t u x *
            flatWord [i] (u b) x) x * flatWord w (u a) x) ∂flatMeasure = _ :=
        integral_sub (integrable_flat ((hsf.word w).mul (hv a)).continuous)
          (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun b _ ↦ hi i b)
      rw [← e₅]
      congr 1
      funext x
      simp only [sub_mul, Finset.sum_mul]
    have e₆ : ∫ x, (flatWord w (fun x ↦ flatSubst (S.mass a) t u x * q a x) x * flatWord w (u a) x -
        R a x * flatWord w (u a) x) ∂flatMeasure = _ :=
      integral_sub (integrable_flat ((((hm a).mul (hq' a)).word w).mul (hv a)).continuous)
        (integrable_flat ((hRc a).mul (hv a).continuous))
    rw [e₁, e₃] at e₆
    refine Eq.trans ?_ e₆
    dsimp only [J]
    congr 1
    funext x
    simp only [hR]
    ring
  have t₂ : |∑ a, J a| ≤ (NA * C₄ + NB * (NA * (NA * ((1 + 2 ^ (l + 2)) * C₅))) + NA * Cm) * X ^ 2 := by
    have b₁ : |∑ a, Js a| ≤ NA * (C₄ * X * X) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
      refine (abs_integral_mul_le_flatNorm (((hS.source a).isFlat_subst hu' t).word w).continuous
        (hv a).continuous).trans ?_
      exact mul_le_mul (h₄ a t ht u hu' hsup X hX hLX w hw) (hLX a w hw) (flatNorm_nonneg _)
        (mul_nonneg hC₄ hX₀)
    have b₂ : |∑ i, ∑ a, ∑ b, Jf i a b| ≤
        NB * (NA * (NA * ((1 + 2 ^ (l + 2)) * (C₅ * (X * X))))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
      exact flux_word_le hS hu' (fun i a b ↦ h₅ i a b t ht u) (by omega) hX₀ hLX hw i
    have b₃ : |∑ a, Jr a| ≤ NA * (Cm * X * X) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
      refine (abs_integral_mul_le_flatNorm (hRc a) (hv a).continuous).trans ?_
      exact mul_le_mul (hcomm a) (hLX a w hw) (flatNorm_nonneg _) (mul_nonneg hCm hX₀)
    have e : ∑ a, J a = ∑ a, Js a - ∑ i, ∑ a, ∑ b, Jf i a b - ∑ a, Jr a := by
      rw [Finset.sum_congr rfl fun a _ ↦ hJ a, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      congr 2
      exact Finset.sum_comm
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b₁ b₂)) b₃).trans_eq ?_)
    ring
  have hE : S.energyRate t u q w = ∑ a, ∫ x, S.massRate t u q a x * flatWord w (u a) x ^ 2
      ∂flatMeasure + 2 * ∑ a, J a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h₇ := integral_add (integrable_flat ((hrf a).continuous.mul ((hv a).continuous.pow 2)))
      (integrable_flat ((((hm a).mul ((hq' a).word w)).mul (hv a)).continuous.const_mul 2))
    rw [integral_const_mul] at h₇
    exact h₇
  rw [hE]
  have b₄ : |∑ a, ∫ x, S.massRate t u q a x * flatWord w (u a) x ^ 2 ∂flatMeasure| ≤
      NA * ((C₆ + NA * (C₆ * (16 * B))) * X ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ t₁ a).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have b₅ : |2 * ∑ a, J a| ≤ 2 * ((NA * C₄ + NB * (NA * (NA * ((1 + 2 ^ (l + 2)) * C₅))) +
      NA * Cm) * X ^ 2) := by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left t₂ zero_le_two
  refine (abs_add_le _ _).trans ((add_le_add b₄ b₅).trans ?_)
  have b₆ := mul_nonneg hC₇ (sq_nonneg X)
  dsimp only [Cr]
  linarith only [b₆]

end FlatSystem

end NLW
