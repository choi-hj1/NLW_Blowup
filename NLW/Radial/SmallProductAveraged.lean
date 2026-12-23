module

public import NLW.Radial.SmallProductOperator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator between two averages on the outer interval

Proposition 5.8, step 3 of the proof (the operator `E`). The small perturbation is replaced by `Π E
Π`. The words `∂_x^l Y^b` commute with the averages. The commutator of `θ^l` with an average is used
only together with one derivative `∂_x`, which is moved to the kernel. It is available because `θ^l`
is one for `l = 0`. For the exterior average the derivative is taken from the operation applied to
`E Π F`, and for the interior average from the operation applied to `F`. Thus the commutator with
`θ^l ∂_x^l Y^b` involves at most `m + 1` derivatives of the field. The average is abstract here: the
structures `SmallAverage` and `SmallAverageComm` record the commutations and bounds which are
assumed.
-/

public section

open Finset

namespace NLW

namespace JoinedOuterCalculus

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The assumptions on an average `Q`: it commutes with the derivatives and is bounded for the
given seminorms, meant for successively enlarged domains. It preserves the class `P`, meant to
be the periodic functions, and the derivatives preserve `P` and the ideal `I`, meant for the
functions supported away from the left endpoint. -/
structure SmallAverage (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A) (Q : A →ₗ[ℝ] A)
    (P : Subalgebra ℝ A) (I : Ideal A) (N₀ N₁ N₂ N₃ : Seminorm ℝ A) (C : ℝ) : Prop where
  dx_av : ∀ u, d.dx (Q u) = Q (d.dx u)
  Y_av : ∀ j u, d.Y j (Q u) = Q (d.Y j u)
  dx_mem : ∀ u ∈ P, d.dx u ∈ P
  Y_mem : ∀ j, ∀ u ∈ P, d.Y j u ∈ P
  av_mem : ∀ u ∈ P, Q u ∈ P
  dx_ideal : ∀ u ∈ I, d.dx u ∈ I
  Y_ideal : ∀ j, ∀ u ∈ I, d.Y j u ∈ I
  outer_le : ∀ u ∈ P, u ∈ I → N₀ (Q u) ≤ C * N₁ u
  inner_le : ∀ u ∈ P, N₂ (Q u) ≤ C * N₃ u

/-- The assumed bounds, with the constant `C`, of the commutator of the average with a function
`t` after one derivative `∂_x`, and of the same commutator with `∂_x t` and `∂_x² t`. -/
structure SmallAverageComm (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A) (Q : A →ₗ[ℝ] A)
    (P : Subalgebra ℝ A) (I : Ideal A) (N₀ N₁ N₂ N₃ : Seminorm ℝ A) (C : ℝ) (t : A) : Prop where
  outer_le : ∀ u ∈ P, u ∈ I → N₀ (t * Q (d.dx u) - Q (t * d.dx u)) ≤ C * N₁ u
  inner_le : ∀ u ∈ P, N₂ (t * Q (d.dx u) - Q (t * d.dx u)) ≤ C * N₃ u
  inner_dx_le : ∀ u ∈ P, N₂ (d.dx t * Q (d.dx u) - Q (d.dx t * d.dx u)) ≤ C * N₃ u
  inner_dx_dx_le : ∀ u ∈ P,
    N₂ (d.dx (d.dx t) * Q (d.dx u) - Q (d.dx (d.dx t) * d.dx u)) ≤ C * N₃ u

variable {d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A} {Q : A →ₗ[ℝ] A} {P : Subalgebra ℝ A}
  {I : Ideal A} {N₀ N₁ N₂ N₃ : Seminorm ℝ A} {C : ℝ} {F : A} {m : ℕ}

namespace SmallAverage

theorem D_av (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (i : ℕ) (u : A) :
    d.D i (Q u) = Q (d.D i u) :=
  derivationPower_comm h.dx_av i u

theorem W_av (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (b : List (Fin 2 ⊕ Fin 3)) (u : A) :
    d.W b (Q u) = Q (d.W b u) :=
  derivationWord_comm h.Y_av b u

theorem D₀_av (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (u : A) : d.D₀ (Q u) = Q (d.D₀ u) := by
  simp only [D₀_apply, map_sum, map_smul, h.Y_av]

theorem frame_av (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (k : Option (Option (Fin 3))) (u : A) :
    d.frame k (Q u) = Q (d.frame k u) := by
  match k with
  | none => exact h.dx_av u
  | some none => exact h.D₀_av u
  | some (some r) => exact h.Y_av _ u

theorem D_mem (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (i : ℕ) {u : A} (hu : u ∈ P) :
    d.D i u ∈ P := by
  induction i with
  | zero => exact hu
  | succ i ih => exact h.dx_mem _ ih

theorem W_mem (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (b : List (Fin 2 ⊕ Fin 3)) {u : A}
    (hu : u ∈ P) : d.W b u ∈ P := by
  induction b with
  | nil => exact hu
  | cons j b ih => exact h.Y_mem j _ ih

theorem D₀_mem (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) {u : A} (hu : u ∈ P) : d.D₀ u ∈ P := by
  rw [D₀_apply]
  exact P.sum_mem fun j _ => P.smul_mem (h.Y_mem j u hu) _

theorem frame_mem (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (k : Option (Option (Fin 3))) {u : A}
    (hu : u ∈ P) : d.frame k u ∈ P := by
  match k with
  | none => exact h.dx_mem u hu
  | some none => exact h.D₀_mem hu
  | some (some r) => exact h.Y_mem _ u hu

theorem D_ideal (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (i : ℕ) {u : A} (hu : u ∈ I) :
    d.D i u ∈ I := by
  induction i with
  | zero => exact hu
  | succ i ih => exact h.dx_ideal _ ih

theorem W_ideal (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (b : List (Fin 2 ⊕ Fin 3)) {u : A}
    (hu : u ∈ I) : d.W b u ∈ I := by
  induction b with
  | nil => exact hu
  | cons j b ih => exact h.Y_ideal j _ ih

/-- The norm of order `m` of an average. -/
theorem orderNorm_le (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (hF : F ∈ P) :
    d.orderNorm N₂ m (Q F) ≤ C * d.orderNorm N₃ m F := by
  have hterm (i : ℕ) (b : List (Fin 2 ⊕ Fin 3)) :
      d.orderTerm N₂ (Q F) i b ≤ C * d.orderTerm N₃ F i b := by
    have hw := h.W_mem b hF
    have h₄ (j : Fin 2 ⊕ Fin 3) : |d.rot j| * N₂ (d.D i (d.Y j (d.W b (Q F)))) ≤
        C * (|d.rot j| * N₃ (d.D i (d.Y j (d.W b F)))) := by
      rw [h.W_av, h.Y_av, h.D_av, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h.inner_le _ (h.D_mem i (h.Y_mem j _ hw))) (abs_nonneg _)
    unfold orderTerm
    rw [mul_add, mul_add, mul_add, mul_sum]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (sum_le_sum fun j _ => h₄ j)
    · rw [h.W_av, h.D_av]
      exact h.inner_le _ (h.D_mem i hw)
    · rw [h.W_av, h.D_av]
      exact h.inner_le _ (h.D_mem _ hw)
    · rw [h.W_av, h.D₀_av, h.D_av]
      exact h.inner_le _ (h.D_mem i (h.D₀_mem hw))
  simp only [orderNorm, joinedLowSum, joinedOrderSum, joinedWordSum, mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => hterm _ _

variable {η : ℝ} {e₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → A}
  {e₁ : Option (Option (Fin 3)) → A} {e₀ : A}

/-- The small operator preserves the class and its values lie in the ideal of
its coefficients. -/
theorem smallOperator_mem (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (h₂ : ∀ k n, e₂ k n ∈ P)
    (h₁ : ∀ k, e₁ k ∈ P) (h₀ : e₀ ∈ P) {u : A} (hu : u ∈ P) :
    d.smallOperator e₂ e₁ e₀ u ∈ P := by
  rw [smallOperator_apply]
  exact P.add_mem (P.add_mem
    (P.sum_mem fun k _ => P.sum_mem fun n _ =>
      P.mul_mem (h₂ k n) (h.frame_mem k (h.frame_mem n hu)))
    (P.sum_mem fun k _ => P.mul_mem (h₁ k) (h.frame_mem k hu))) (P.mul_mem h₀ hu)

theorem _root_.NLW.JoinedOuterCalculus.smallOperator_ideal (h₂ : ∀ k n, e₂ k n ∈ I)
    (h₁ : ∀ k, e₁ k ∈ I) (h₀ : e₀ ∈ I) (u : A) : d.smallOperator e₂ e₁ e₀ u ∈ I := by
  rw [smallOperator_apply]
  exact I.add_mem (I.add_mem
    (I.sum_mem fun k _ => I.sum_mem fun n _ => I.mul_mem_right _ (h₂ k n))
    (I.sum_mem fun k _ => I.mul_mem_right _ (h₁ k))) (I.mul_mem_right _ h₀)

/-- The derivatives through order `m - 1` of the averaged small perturbation. -/
theorem averaged_le (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) (hr : d.LetterRelations)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (h₂ : ∀ k n, d.ProductCoefficient N₁ N₂ m η (e₂ k n))
    (h₁ : ∀ k, d.ProductCoefficient N₁ N₂ m η (e₁ k)) (h₀ : d.ProductCoefficient N₁ N₂ m η e₀)
    (p₂ : ∀ k n, e₂ k n ∈ P) (p₁ : ∀ k, e₁ k ∈ P) (p₀ : e₀ ∈ P) (i₂ : ∀ k n, e₂ k n ∈ I)
    (i₁ : ∀ k, e₁ k ∈ I) (i₀ : e₀ ∈ I) (hF : F ∈ P) {i : ℕ} {b : List (Fin 2 ⊕ Fin 3)}
    (hi : i + b.length < m) :
    N₀ (d.D i (d.W b (Q (d.smallOperator e₂ e₁ e₀ (Q F))))) ≤
      C ^ 2 * (31 * 2 ^ m * (1 + ∑ j, |d.time j|)) * (η * d.orderNorm N₃ m F) := by
  have hT : 0 ≤ ∑ j, |d.time j| := sum_nonneg fun _ _ => abs_nonneg _
  have hm := h.smallOperator_mem p₂ p₁ p₀ (h.av_mem F hF)
  have hI := smallOperator_ideal (d := d) i₂ i₁ i₀ (Q F)
  rw [h.W_av, h.D_av]
  refine (h.outer_le _ (h.D_mem i (h.W_mem b hm)) (h.D_ideal i (h.W_ideal b hI))).trans ?_
  have h₃ := (hr.smallOperator_product_le (F := Q F) hη h₂ h₁ h₀ hi).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.orderNorm_le (m := m) hF) (by positivity)) hη)
      (by positivity)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left h₃ hC).trans (le_of_eq ?_)
  ring

end SmallAverage

/-- The commutator of the average with a radial function. -/
private theorem frame_averageComm (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) {t : A}
    (ht : ∀ j, d.Y j t = 0) (k : Option (Option (Fin 3))) (u : A) :
    d.frame k (t * Q u - Q (t * u)) = (t * Q (d.frame k u) - Q (t * d.frame k u)) +
      (d.frameRadial t k * Q u - Q (d.frameRadial t k * u)) := by
  rw [map_sub, frame_mul ht, h.frame_av, h.frame_av, frame_mul ht, map_add]
  abel

private theorem frameRadial_radial {t : A} (ht : ∀ j, d.Y j t = 0)
    (k : Option (Option (Fin 3))) (j : Fin 2 ⊕ Fin 3) : d.Y j (d.frameRadial t k) = 0 := by
  cases k with
  | none => exact d.Y_dx ht j
  | some k => exact map_zero _

private theorem frame_dx (k : Option (Option (Fin 3))) (u : A) :
    d.frame k (d.dx u) = d.dx (d.frame k u) :=
  (D_frame 1 k u).symm

/-- Proposition 5.8, step 3 of the proof: two fields of the frame applied to the commutator of the
average with `t`, acting on `∂_x u`. -/
theorem SmallAverageComm.frame_frame_le (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C) {t : A}
    (hc : d.SmallAverageComm Q P I N₀ N₁ N₂ N₃ C t) (hC : 0 ≤ C) (ht : ∀ j, d.Y j t = 0)
    {u : A} (hu : u ∈ P) {X : ℝ} (hu₂ : ∀ k n, N₃ (d.frame k (d.frame n u)) ≤ X)
    (hu₁ : ∀ k, N₃ (d.frame k u) ≤ X) (hu₀ : N₃ u ≤ X) :
    (∀ k n, N₂ (d.frame k (d.frame n (t * Q (d.dx u) - Q (t * d.dx u)))) ≤ 4 * (C * X)) ∧
      (∀ k, N₂ (d.frame k (t * Q (d.dx u) - Q (t * d.dx u))) ≤ 4 * (C * X)) ∧
      N₂ (t * Q (d.dx u) - Q (t * d.dx u)) ≤ 4 * (C * X) := by
  have hX : 0 ≤ C * X := mul_nonneg hC ((apply_nonneg N₃ u).trans hu₀)
  have hz (w : A) : N₂ (0 * Q (d.dx w) - Q (0 * d.dx w)) ≤ C * N₃ w := by
    rw [zero_mul, zero_mul, map_zero, sub_self, map_zero]
    exact mul_nonneg hC (apply_nonneg N₃ w)
  -- the multipliers `t`, `t'` and `t''`
  have b₀ (w : A) (hw : w ∈ P) (hwX : N₃ w ≤ X) : N₂ (t * Q (d.dx w) - Q (t * d.dx w)) ≤ C * X :=
    (hc.inner_le w hw).trans (mul_le_mul_of_nonneg_left hwX hC)
  have b₁ (k : Option (Option (Fin 3))) (w : A) (hw : w ∈ P) (hwX : N₃ w ≤ X) :
      N₂ (d.frameRadial t k * Q (d.dx w) - Q (d.frameRadial t k * d.dx w)) ≤ C * X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hwX hC)
    cases k with
    | none => exact hc.inner_dx_le w hw
    | some k => exact hz w
  have b₂ (k n : Option (Option (Fin 3))) (w : A) (hw : w ∈ P) (hwX : N₃ w ≤ X) :
      N₂ (d.frameRadial (d.frameRadial t n) k * Q (d.dx w) -
        Q (d.frameRadial (d.frameRadial t n) k * d.dx w)) ≤ C * X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hwX hC)
    cases k with
    | some k => exact hz w
    | none =>
      cases n with
      | none => exact hc.inner_dx_dx_le w hw
      | some n =>
        change N₂ (d.dx 0 * Q (d.dx w) - Q (d.dx 0 * d.dx w)) ≤ _
        rw [map_zero]
        exact hz w
  have hadd {x y : A} {a b : ℝ} (hx : N₂ x ≤ a) (hy : N₂ y ≤ b) : N₂ (x + y) ≤ a + b :=
    (map_add_le_add N₂ x y).trans (add_le_add hx hy)
  refine ⟨fun k n => ?_, fun k => ?_, (b₀ u hu hu₀).trans (by linarith)⟩
  · rw [frame_averageComm h ht, map_add, frame_averageComm h ht,
      frame_averageComm h (frameRadial_radial ht n), frame_dx, frame_dx, frame_dx]
    refine (hadd (hadd (b₀ _ (h.frame_mem k (h.frame_mem n hu)) (hu₂ k n))
      (b₁ k _ (h.frame_mem n hu) (hu₁ n))) (hadd (b₁ n _ (h.frame_mem k hu) (hu₁ k))
      (b₂ k n u hu hu₀))).trans (le_of_eq ?_)
    ring
  · rw [frame_averageComm h ht, frame_dx]
    refine (hadd (b₀ _ (h.frame_mem k hu) (hu₁ k)) (b₁ k u hu hu₀)).trans ?_
    linarith

/-- The constant in the commutator estimate for the averaged perturbation. -/
@[expose] noncomputable def averagedConstant (m : ℕ) (T c C : ℝ) : ℝ :=
  C ^ 2 * (31 * 2 ^ m * (1 + T) + smallConstant m T c + 124 * (1 + T + 2 * m))

/-- Proposition 5.8, step 3 of the proof: the commutator of the averaged small perturbation `Q E Q`
with the operation `θ^l ∂_x^l Y^b`, for coefficients which satisfy the product estimate of order `m`
and an average with the assumed bounds. At most `m + 1` derivatives of the field occur. -/
theorem SmallAverage.averaged_comm_le {η : ℝ}
    {e₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → A}
    {e₁ : Option (Option (Fin 3)) → A} {e₀ : A} (h : d.SmallAverage Q P I N₀ N₁ N₂ N₃ C)
    (hr : d.LetterRelations) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (h₂ : ∀ k n, d.ProductCoefficient N₁ N₂ m η (e₂ k n))
    (h₁ : ∀ k, d.ProductCoefficient N₁ N₂ m η (e₁ k)) (h₀ : d.ProductCoefficient N₁ N₂ m η e₀)
    (p₂ : ∀ k n, e₂ k n ∈ P) (p₁ : ∀ k, e₁ k ∈ P) (p₀ : e₀ ∈ P) (i₂ : ∀ k n, e₂ k n ∈ I)
    (i₁ : ∀ k, e₁ k ∈ I) (i₀ : e₀ ∈ I) (hθP : d.θ ∈ P) (hF : F ∈ P) {c : ℝ} (hc : 0 ≤ c) {l : ℕ}
    {b : List (Fin 2 ⊕ Fin 3)} (hl : l + b.length ≤ m) (hθ₁ : ∀ u, N₁ (d.θ ^ l * u) ≤ N₁ u)
    (hθ : d.RadialMultiplier N₂ c (d.θ ^ l))
    (hcomm : l ≠ 0 → d.SmallAverageComm Q P I N₀ N₁ N₂ N₃ C (d.θ ^ l)) :
    N₀ (d.θ ^ l * d.D l (d.W b (Q (d.smallOperator e₂ e₁ e₀ (Q F)))) -
      Q (d.smallOperator e₂ e₁ e₀ (Q (d.θ ^ l * d.D l (d.W b F))))) ≤
      averagedConstant m (∑ j, |d.time j|) c C * (η * d.orderNorm N₃ m F) := by
  have hX := orderNorm_nonneg d N₃ m F
  have hT : 0 ≤ ∑ j, |d.time j| := sum_nonneg fun _ _ => abs_nonneg _
  set X := d.orderNorm N₃ m F with hXdef
  set T := ∑ j, |d.time j| with hTdef
  set E := d.smallOperator e₂ e₁ e₀ with hE
  set t := d.θ ^ l with ht
  have htP : t ∈ P := P.pow_mem hθP l
  have hEP {u : A} (hu : u ∈ P) : E u ∈ P := h.smallOperator_mem p₂ p₁ p₀ hu
  have hEI (u : A) : E u ∈ I := smallOperator_ideal i₂ i₁ i₀ u
  have hQF := h.av_mem F hF
  have hG : d.D l (d.W b F) ∈ P := h.D_mem l (h.W_mem b hF)
  have hV : d.D l (d.W b (E (Q F))) ∈ P := h.D_mem l (h.W_mem b (hEP hQF))
  have hVI : d.D l (d.W b (E (Q F))) ∈ I := h.D_ideal l (h.W_ideal b (hEI _))
  -- the commutator before the averages
  have s₁ : N₀ (Q (t * d.D l (d.W b (E (Q F))) - E (t * d.D l (d.W b (Q F))))) ≤
      C ^ 2 * smallConstant m T c * (η * X) := by
    have hK : 0 ≤ smallConstant m T c := by
      unfold smallConstant
      positivity
    refine (h.outer_le _ (P.sub_mem (P.mul_mem htP hV)
      (hEP (P.mul_mem htP (h.D_mem l (h.W_mem b hQF)))))
      (I.sub_mem (I.mul_mem_left _ hVI) (hEI _))).trans ?_
    have h₃ := (hr.smallOperator_product_comm_le (F := Q F) hη hc h₂ h₁ h₀ hl hθ₁ hθ).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.orderNorm_le (m := m) hF) hη) hK)
    refine (mul_le_mul_of_nonneg_left h₃ hC).trans (le_of_eq ?_)
    ring
  -- the commutators of the averages with the cutoff
  have s₂ : N₀ (t * Q (d.D l (d.W b (E (Q F)))) - Q (t * d.D l (d.W b (E (Q F))))) ≤
      C ^ 2 * (31 * 2 ^ m * (1 + T)) * (η * X) := by
    cases l with
    | zero =>
      rw [ht, pow_zero, one_mul, one_mul, sub_self, map_zero]
      positivity
    | succ r =>
      have hu : d.D r (d.W b (E (Q F))) ∈ P := h.D_mem r (h.W_mem b (hEP hQF))
      refine ((hcomm r.succ_ne_zero).outer_le _ hu (h.D_ideal r (h.W_ideal b (hEI _)))).trans ?_
      have h₃ := (hr.smallOperator_product_le (F := Q F) (i := r) (b := b) hη h₂ h₁ h₀
        (by omega)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.orderNorm_le (m := m) hF)
            (by positivity)) hη) (by positivity)) (by norm_num))
      refine (mul_le_mul_of_nonneg_left h₃ hC).trans (le_of_eq ?_)
      ring
  have s₃ : N₀ (Q (E (t * Q (d.D l (d.W b F)) - Q (t * d.D l (d.W b F))))) ≤
      C ^ 2 * (124 * (1 + T + 2 * m)) * (η * X) := by
    cases l with
    | zero =>
      rw [ht, pow_zero, one_mul, one_mul, sub_self, map_zero, map_zero, map_zero]
      positivity
    | succ r =>
      set u := d.D r (d.W b F) with hu
      have huP : u ∈ P := h.D_mem r (h.W_mem b hF)
      have hr' : r + b.length < m := by omega
      have hone : X ≤ (1 + T + 2 * m) * X :=
        le_mul_of_one_le_left hX (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hu₀ : N₃ u ≤ (1 + T + 2 * m) * X := (orderNorm_bounds hr'.le).1.trans hone
      have hu₁ (k) : N₃ (d.frame k u) ≤ (1 + T + 2 * m) * X := by
        rw [hu, ← D_frame]
        exact (hr.frame_word_le k hr'.le).trans hone
      have hu₂ (k n) : N₃ (d.frame k (d.frame n u)) ≤ (1 + T + 2 * m) * X := by
        have a₁ := hr.word_frame_frame_le (N := N₃) (F := F) k n hr'
        have a₂ := hr.comm_frame_frame_le (N := N₃) (F := F) k n hr'.le
        have a₃ := map_sub_rev N₃ (d.D r (d.W b (d.frame k (d.frame n F))))
          (d.frame k (d.frame n u))
        have a₄ := map_add_le_add N₃ (d.D r (d.W b (d.frame k (d.frame n F))))
          (d.frame k (d.frame n u) - d.D r (d.W b (d.frame k (d.frame n F))))
        rw [add_sub_cancel] at a₄
        rw [← hu, a₃] at a₂
        refine a₄.trans ((add_le_add a₁ a₂).trans (le_of_eq ?_))
        ring
      obtain ⟨c₂, c₁, c₀⟩ := (hcomm r.succ_ne_zero).frame_frame_le h hC hθ.radial huP hu₂ hu₁ hu₀
      have h₃ := smallOperator_le_of_frames h₂ h₁ h₀ hη c₂ c₁ c₀
      refine (h.outer_le _ (hEP (P.sub_mem (P.mul_mem htP (h.av_mem _ (h.dx_mem u huP)))
        (h.av_mem _ (P.mul_mem htP (h.dx_mem u huP))))) (hEI _)).trans
        ((mul_le_mul_of_nonneg_left h₃ hC).trans (le_of_eq ?_))
      ring
  have hsplit : t * d.D l (d.W b (Q (E (Q F)))) - Q (E (Q (t * d.D l (d.W b F)))) =
      (t * Q (d.D l (d.W b (E (Q F)))) - Q (t * d.D l (d.W b (E (Q F))))) +
        (Q (t * d.D l (d.W b (E (Q F))) - E (t * d.D l (d.W b (Q F)))) +
          Q (E (t * Q (d.D l (d.W b F)) - Q (t * d.D l (d.W b F))))) := by
    rw [h.W_av, h.D_av, h.W_av, h.D_av, map_sub, map_sub, map_sub]
    abel
  rw [hsplit]
  refine (map_add_le_add N₀ _ _).trans ((add_le_add s₂ ((map_add_le_add N₀ _ _).trans
    (add_le_add s₁ s₃))).trans (le_of_eq ?_))
  rw [averagedConstant]
  ring

end JoinedOuterCalculus

end NLW
