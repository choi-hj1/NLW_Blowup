module

public import NLW.Radial.JoinedHighOrderActualEnergy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutators with a small operator of second order

Section 5.4, (5.38), and Section 5.5. The small perturbation on the outer interval has order at most
two in the fields `∂_x, D₀` (`D₀` is `∂_Ω` in the paper) and the scaled rotations. For coefficients
whose derivatives through order `m` are at most `η` its derivatives through order `m - 1`, and its
commutators with the operations `θ^l ∂_x^l Y^b` of total order at most `m`, are bounded by `C η
𝓝_m`. No derivative of order `m + 2` of the field occurs. A word containing a rotation is a rotation
applied to a shorter word, since the torus derivatives commute with all letters. This is the part of
the estimates with bounded coefficients and without the averages.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff

namespace NLW

namespace JoinedOuterCalculus

section Product

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A] {d : JoinedOuterCalculus J A}
  {N : Seminorm ℝ A}

private theorem seminorm_sum_le {ι : Type*} (N : Seminorm ℝ A) (s : Finset ι) (f : ι → A) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) :=
  le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s f

theorem W_concat (b: List J) (j : J) (a : A) : d.W (b ++ [j]) a = d.W b (d.Y j a) := by
  induction b with
  | nil => rfl
  | cons k b ih =>
    change d.Y k (d.W (b ++ [j]) a) = d.Y k (d.W b (d.Y j a))
    rw [ih]

theorem D_succ_W (i : ℕ) (b : List J) (a : A) :
    d.D (i + 1) (d.W b a) = d.D i (d.W b (d.dx a)) := by
  rw [d.dx_W]
  exact derivationPower_succ' _ _ _

/-- The derivatives through order `m` of a coefficient are at most `η`. -/
@[expose] def CoefficientBound (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A) (m : ℕ) (η : ℝ)
    (e : A) : Prop :=
  ∀ i b, i + b.length ≤ m → ∀ u, N (d.D i (d.W b e) * u) ≤ η * N u

theorem CoefficientBound.dx {n : ℕ} {η : ℝ} {e : A} (h : d.CoefficientBound N (n + 1) η e) :
    d.CoefficientBound N n η (d.dx e) := fun i b hib u => by
  rw [← D_succ_W]
  exact h (i + 1) b (by omega) u

theorem CoefficientBound.letter {n : ℕ} {η : ℝ} {e : A} (h : d.CoefficientBound N (n + 1) η e)
    (j : J) : d.CoefficientBound N n η (d.Y j e) := fun i b hib u => by
  rw [← W_concat]
  exact h i (b ++ [j]) (by rw [List.length_append, List.length_singleton]; omega) u

theorem CoefficientBound.mono {n n' : ℕ} {η : ℝ} {e : A} (h : d.CoefficientBound N n' η e)
    (hn : n ≤ n') : d.CoefficientBound N n η e := fun i b hib => h i b (hib.trans hn)

/-- The Leibniz rule for a bounded coefficient. -/
theorem CoefficientBound.mul_le {η V : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    ∀ {e v : A}, d.CoefficientBound N n η e →
      (∀ i b, i + b.length ≤ n → N (d.D i (d.W b v)) ≤ V) →
      ∀ i b, i + b.length = n → N (d.D i (d.W b (e * v))) ≤ 2 ^ n * (η * V) := by
  induction n with
  | zero =>
    intro e v he hv i b hib
    obtain ⟨rfl, hb⟩ : i = 0 ∧ b.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.1 hb
    rw [pow_zero, one_mul]
    exact (he 0 [] le_rfl v).trans (mul_le_mul_of_nonneg_left (hv 0 [] le_rfl) hη)
  | succ n ih =>
    intro e v he hv i b hib
    have key {x y : A} (hx : N x ≤ 2 ^ n * (η * V)) (hy : N y ≤ 2 ^ n * (η * V)) :
        N (x + y) ≤ 2 ^ (n + 1) * (η * V) := by
      refine (map_add_le_add N x y).trans ((add_le_add hx hy).trans (le_of_eq ?_))
      ring
    cases i with
    | succ i =>
      have h : d.dx (e * v) = e * d.dx v + d.dx e * v := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v]
      rw [D_succ_W, h, map_add, map_add]
      refine key (ih (he.mono n.le_succ) (fun k c hkc => ?_) i b (by omega))
        (ih he.dx (fun k c hkc => hv k c (by omega)) i b (by omega))
      rw [← D_succ_W]
      exact hv (k + 1) c (by omega)
    | zero =>
      obtain ⟨c, j, rfl⟩ : ∃ c j, b = c ++ [j] := by
        have hb : b ≠ [] := by
          rintro rfl
          simp at hib
        exact ⟨b.dropLast, b.getLast hb, (List.dropLast_append_getLast hb).symm⟩
      have hc : c.length = n := by
        rw [List.length_append, List.length_singleton] at hib
        omega
      have h : d.Y j (e * v) = e * d.Y j v + d.Y j e * v := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v]
      rw [W_concat, h, map_add, map_add]
      refine key (ih (he.mono n.le_succ) (fun k c hkc => ?_) 0 c (by omega))
        (ih (he.letter j) (fun k c hkc => hv k c (by omega)) 0 c (by omega))
      rw [← W_concat]
      exact hv k (c ++ [j]) (by rw [List.length_append, List.length_singleton]; omega)

/-- The commutator with a bounded coefficient involves one derivative fewer of
the other factor. -/
theorem CoefficientBound.comm_le {η V : ℝ} (hη : 0 ≤ η) (hV : 0 ≤ V) (n : ℕ) :
    ∀ {e v : A}, d.CoefficientBound N n η e →
      (∀ i b, i + b.length < n → N (d.D i (d.W b v)) ≤ V) →
      ∀ i b, i + b.length = n →
        N (d.D i (d.W b (e * v)) - e * d.D i (d.W b v)) ≤ 2 ^ n * (η * V) := by
  induction n with
  | zero =>
    intro e v he hv i b hib
    obtain ⟨rfl, hb⟩ : i = 0 ∧ b.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.1 hb
    change N (e * v - e * v) ≤ _
    rw [sub_self, map_zero]
    positivity
  | succ n ih =>
    intro e v he hv i b hib
    have key {x y z : A} (hx : N (x - z) ≤ 2 ^ n * (η * V)) (hy : N y ≤ 2 ^ n * (η * V)) :
        N (x + y - z) ≤ 2 ^ (n + 1) * (η * V) := by
      rw [add_sub_right_comm]
      refine (map_add_le_add N _ y).trans ((add_le_add hx hy).trans (le_of_eq ?_))
      ring
    cases i with
    | succ i =>
      have h : d.dx (e * v) = e * d.dx v + d.dx e * v := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v]
      rw [D_succ_W, D_succ_W, h, map_add, map_add]
      refine key (ih (he.mono n.le_succ) (fun k c hkc => ?_) i b (by omega))
        (he.dx.mul_le hη n (fun k c hkc => hv k c (by omega)) i b (by omega))
      rw [← D_succ_W]
      exact hv (k + 1) c (by omega)
    | zero =>
      obtain ⟨c, j, rfl⟩ : ∃ c j, b = c ++ [j] := by
        have hb : b ≠ [] := by
          rintro rfl
          simp at hib
        exact ⟨b.dropLast, b.getLast hb, (List.dropLast_append_getLast hb).symm⟩
      have hc : c.length = n := by
        rw [List.length_append, List.length_singleton] at hib
        omega
      have h : d.Y j (e * v) = e * d.Y j v + d.Y j e * v := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v]
      rw [W_concat, W_concat, h, map_add, map_add]
      refine key (ih (he.mono n.le_succ) (fun k c hkc => ?_) 0 c (by omega))
        ((he.letter j).mul_le hη n (fun k c hkc => hv k c (by omega)) 0 c (by omega))
      rw [← W_concat]
      exact hv k (c ++ [j]) (by rw [List.length_append, List.length_singleton]; omega)

theorem orderTerm_le_orderNorm {F : A} {m i : ℕ} {b : List J} (h : i + b.length ≤ m) :
    d.orderTerm N F i b ≤ d.orderNorm N m F := by
  have h₀ := joinedWordSum_nonneg (d.orderTerm_nonneg N F)
  refine ((le_joinedWordSum (d.orderTerm_nonneg N F) i b).trans
    (le_joinedOrderSum h₀ i b.length)).trans ?_
  refine le_trans ?_ (joinedLowSum_mono h₀ (Nat.succ_le_succ h))
  rw [joinedLowSum_succ]
  exact le_add_of_nonneg_left (joinedLowSum_nonneg h₀ _)

theorem orderNorm_bounds {F : A} {m i : ℕ} {b : List J} (h : i + b.length ≤ m) :
    N (d.D i (d.W b F)) ≤ d.orderNorm N m F ∧ N (d.D (i + 1) (d.W b F)) ≤ d.orderNorm N m F ∧
      N (d.D i (d.D₀ (d.W b F))) ≤ d.orderNorm N m F ∧
      ∀ j, |d.rot j| * N (d.D i (d.Y j (d.W b F))) ≤ d.orderNorm N m F := by
  have h₁ := orderTerm_le_orderNorm (d := d) (N := N) (F := F) h
  have a₁ := apply_nonneg N (d.D i (d.W b F))
  have a₂ := apply_nonneg N (d.D (i + 1) (d.W b F))
  have a₃ := apply_nonneg N (d.D i (d.D₀ (d.W b F)))
  have a₄ (j : J) : 0 ≤ |d.rot j| * N (d.D i (d.Y j (d.W b F))) := by positivity
  have a₅ := sum_nonneg fun j (_ : j ∈ (univ : Finset J)) => a₄ j
  unfold orderTerm at h₁
  refine ⟨by linarith, by linarith, by linarith, fun j => ?_⟩
  have a₆ := single_le_sum (f := fun j => |d.rot j| * N (d.D i (d.Y j (d.W b F))))
    (fun j _ => a₄ j) (mem_univ j)
  linarith

end Product

section Frame

variable {A : Type*} [CommRing A] [Algebra ℝ A] {d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A}
  {N : Seminorm ℝ A} {F : A} {m : ℕ}

/-- The commutation relations of the letters: the torus derivatives commute
with every letter, and commutators of the scaled rotations are bounded
multiples of rotations. -/
structure LetterRelations (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A) : Prop where
  torus : ∀ (i : Fin 2) j a, d.Y j (d.Y (Sum.inl i) a) = d.Y (Sum.inl i) (d.Y j a)
  rotation : ∀ i k : Fin 3, ∃ (c : ℝ) (s : Fin 3), |c| ≤ 1 ∧ ∀ a,
    d.Y (Sum.inr i) (d.Y (Sum.inr k) a) =
      d.Y (Sum.inr k) (d.Y (Sum.inr i) a) + c • d.Y (Sum.inr s) a
  rot_eq_one : ∀ r : Fin 3, d.rot (Sum.inr r) = 1

/-- A word containing a rotation is a rotation applied to a shorter word. -/
theorem LetterRelations.exists_rotation_front (h : d.LetterRelations)
    {w : List (Fin 2 ⊕ Fin 3)} (hw : ∃ r : Fin 3, Sum.inr r ∈ w) :
    ∃ (r : Fin 3) (w' : List (Fin 2 ⊕ Fin 3)), w'.length + 1 = w.length ∧
      ∀ a, d.W w a = d.Y (Sum.inr r) (d.W w' a) := by
  induction w with
  | nil => simp at hw
  | cons j b ih =>
    cases j with
    | inr r => exact ⟨r, b, rfl, fun _ => rfl⟩
    | inl i =>
      obtain ⟨r, hr⟩ := hw
      obtain ⟨r', b', hb', hW⟩ := ih ⟨r, by simpa using hr⟩
      refine ⟨r', Sum.inl i :: b', by simp [hb'], fun a => ?_⟩
      change d.Y (Sum.inl i) (d.W b a) = d.Y (Sum.inr r') (d.Y (Sum.inl i) (d.W b' a))
      rw [hW, h.torus]

/-- The commutator of a word with a rotation is a sum of words of the same
length, each of which contains a rotation. -/
theorem LetterRelations.exists_word_rotation (h : d.LetterRelations) (r : Fin 3)
    (b : List (Fin 2 ⊕ Fin 3)) :
    ∃ L : List (ℝ × List (Fin 2 ⊕ Fin 3)), L.length ≤ b.length ∧
      (∀ z ∈ L, |z.1| ≤ 1 ∧ z.2.length = b.length ∧ ∃ s : Fin 3, Sum.inr s ∈ z.2) ∧
      ∀ a, d.W b (d.Y (Sum.inr r) a) =
        d.Y (Sum.inr r) (d.W b a) + (L.map fun z => z.1 • d.W z.2 a).sum := by
  induction b with
  | nil => exact ⟨[], le_rfl, by simp, fun a => by simp⟩
  | cons j b ih =>
    obtain ⟨L, hL, hz, hs⟩ := ih
    set L' := L.map fun z => (z.1, j :: z.2) with hL'
    have hlen : L'.length = L.length := List.length_map _
    have hz' : ∀ z ∈ L', |z.1| ≤ 1 ∧ z.2.length = (j :: b).length ∧
        ∃ s : Fin 3, Sum.inr s ∈ z.2 := by
      intro z hzL
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hzL
      obtain ⟨h₁, h₂, s, h₃⟩ := hz y hy
      exact ⟨h₁, by simp [h₂], s, List.mem_cons_of_mem _ h₃⟩
    have hsum (a : A) : d.Y j ((L.map fun z => z.1 • d.W z.2 a).sum) =
        (L'.map fun z => z.1 • d.W z.2 a).sum := by
      rw [map_list_sum, List.map_map, hL', List.map_map]
      refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
      exact Derivation.map_smul _ _ _
    have hstep (a : A) : d.W (j :: b) (d.Y (Sum.inr r) a) =
        d.Y j (d.Y (Sum.inr r) (d.W b a)) + (L'.map fun z => z.1 • d.W z.2 a).sum := by
      rw [← hsum, ← map_add, ← hs]
      rfl
    cases j with
    | inl i =>
      refine ⟨L', by rw [hlen, List.length_cons]; omega, hz', fun a => ?_⟩
      rw [hstep, ← h.torus]
      rfl
    | inr i =>
      obtain ⟨c, s, hc, hrel⟩ := h.rotation i r
      refine ⟨(c, Sum.inr s :: b) :: L', by simp only [List.length_cons, hlen]; omega, ?_,
        fun a => ?_⟩
      · intro z hzL
        rcases List.mem_cons.1 hzL with rfl | hzL
        · exact ⟨hc, rfl, s, List.mem_cons_self⟩
        · exact hz' z hzL
      · rw [hstep, hrel, List.map_cons, List.sum_cons, add_assoc]
        rfl

private theorem list_sum_le {L : List (ℝ × List (Fin 2 ⊕ Fin 3))} {f : List (Fin 2 ⊕ Fin 3) → A}
    {X : ℝ} (h : ∀ z ∈ L, |z.1| ≤ 1 ∧ N (f z.2) ≤ X) :
    N ((L.map fun z => z.1 • f z.2).sum) ≤ L.length * X := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨h₁, h₂⟩ := h z List.mem_cons_self
    have h₃ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h₄ : N (z.1 • f z.2) ≤ X := by
      rw [map_smul_eq_mul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (apply_nonneg N _) h₁).trans h₂
    refine (map_add_le_add N _ _).trans ((add_le_add h₄ h₃).trans (le_of_eq ?_))
    ring

/-- The fields in which the small perturbation is written on the outer
interval: `∂_x`, `D₀` and the scaled rotations. -/
@[expose] noncomputable def frame (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A) :
    Option (Option (Fin 3)) → A →ₗ[ℝ] A
  | none => d.dx.toLinearMap
  | some none => d.D₀
  | some (some r) => (d.Y (Sum.inr r)).toLinearMap

theorem D_frame (i : ℕ) (k : Option (Option (Fin 3))) (a : A) :
    d.D i (d.frame k a) = d.frame k (d.D i a) := by
  match k with
  | none => exact derivationPower_comm (f := d.dx.toLinearMap) (fun _ => rfl) i a
  | some none => exact d.D_D₀ i a
  | some (some r) => exact d.D_Y i _ a

/-- The commutator of a word with a field of the frame. -/
theorem LetterRelations.exists_word_frame (h : d.LetterRelations) (k : Option (Option (Fin 3)))
    (b : List (Fin 2 ⊕ Fin 3)) :
    ∃ L : List (ℝ × List (Fin 2 ⊕ Fin 3)), L.length ≤ b.length ∧
      (∀ z ∈ L, |z.1| ≤ 1 ∧ z.2.length = b.length ∧ ∃ s : Fin 3, Sum.inr s ∈ z.2) ∧
      ∀ a, d.W b (d.frame k a) = d.frame k (d.W b a) + (L.map fun z => z.1 • d.W z.2 a).sum := by
  match k with
  | none => exact ⟨[], Nat.zero_le _, by simp, fun a => by
      rw [List.map_nil, List.sum_nil, add_zero]; exact d.dx_W b a⟩
  | some none => exact ⟨[], Nat.zero_le _, by simp, fun a => by
      rw [List.map_nil, List.sum_nil, add_zero]; exact d.W_D₀ b a⟩
  | some (some r) => exact h.exists_word_rotation r b

theorem LetterRelations.rotation_word_le (h : d.LetterRelations) {i : ℕ}
    {w : List (Fin 2 ⊕ Fin 3)} (hw : ∃ r : Fin 3, Sum.inr r ∈ w) (hi : i + w.length ≤ m + 1) :
    N (d.D i (d.W w F)) ≤ d.orderNorm N m F := by
  obtain ⟨r, w', hw', hW⟩ := h.exists_rotation_front hw
  have h₁ := (orderNorm_bounds (d := d) (N := N) (F := F) (m := m) (i := i) (b := w')
    (by omega)).2.2.2 (Sum.inr r)
  rwa [h.rot_eq_one, abs_one, one_mul, ← hW] at h₁

/-- One field of the frame inside a word. -/
theorem LetterRelations.word_frame_le (h : d.LetterRelations) (k : Option (Option (Fin 3))) {i : ℕ}
    {b : List (Fin 2 ⊕ Fin 3)} (hi : i + b.length ≤ m) :
    N (d.D i (d.W b (d.frame k F))) ≤ d.orderNorm N m F := by
  match k with
  | none =>
    change N (d.D i (d.W b (d.dx F))) ≤ _
    rw [← D_succ_W]
    exact (orderNorm_bounds hi).2.1
  | some none =>
    change N (d.D i (d.W b (d.D₀ F))) ≤ _
    rw [d.W_D₀]
    exact (orderNorm_bounds hi).2.2.1
  | some (some r) =>
    change N (d.D i (d.W b (d.Y (Sum.inr r) F))) ≤ _
    rw [← W_concat]
    exact h.rotation_word_le ⟨r, by simp⟩
      (by rw [List.length_append, List.length_singleton]; omega)

/-- One field of the frame outside a word. -/
theorem LetterRelations.frame_word_le (h : d.LetterRelations) (k : Option (Option (Fin 3))) {i : ℕ}
    {b : List (Fin 2 ⊕ Fin 3)} (hi : i + b.length ≤ m) :
    N (d.D i (d.frame k (d.W b F))) ≤ d.orderNorm N m F := by
  match k with
  | none =>
    change N (d.D i (d.dx (d.W b F))) ≤ _
    rw [← d.dx_W, ← D_succ_W]
    exact (orderNorm_bounds hi).2.1
  | some none => exact (orderNorm_bounds hi).2.2.1
  | some (some r) =>
    exact h.rotation_word_le (w := Sum.inr r :: b) ⟨r, by simp⟩
      (by rw [List.length_cons]; omega)

/-- Two fields of the frame and derivatives of order at most `m - 1`. -/
theorem LetterRelations.word_frame_frame_le (h : d.LetterRelations)
    (k n : Option (Option (Fin 3))) {i : ℕ} {b : List (Fin 2 ⊕ Fin 3)} (hi : i + b.length < m) :
    N (d.D i (d.W b (d.frame k (d.frame n F)))) ≤
      (1 + ∑ j, |d.time j|) * d.orderNorm N m F := by
  have hX := orderNorm_nonneg d N m F
  have hT : 0 ≤ ∑ j, |d.time j| := sum_nonneg fun _ _ => abs_nonneg _
  have hone : d.orderNorm N m F ≤ (1 + ∑ j, |d.time j|) * d.orderNorm N m F :=
    le_mul_of_one_le_left hX (by linarith)
  have hletter (j : Fin 2 ⊕ Fin 3) :
      N (d.D i (d.W b (d.Y j (d.frame n F)))) ≤ d.orderNorm N m F := by
    rw [← W_concat]
    exact h.word_frame_le n (by rw [List.length_append, List.length_singleton]; omega)
  match k with
  | none =>
    change N (d.D i (d.W b (d.dx (d.frame n F)))) ≤ _
    rw [← D_succ_W]
    exact (h.word_frame_le n (by omega)).trans hone
  | some none =>
    change N (d.D i (d.W b (d.D₀ (d.frame n F)))) ≤ _
    rw [D₀_apply, map_sum, map_sum]
    calc
      _ ≤ ∑ j, N (d.D i (d.W b (d.time j • d.Y j (d.frame n F)))) := seminorm_sum_le N _ _
      _ ≤ ∑ j, |d.time j| * d.orderNorm N m F := sum_le_sum fun j _ => by
        rw [map_smul, map_smul, map_smul_eq_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hletter j) (abs_nonneg _)
      _ = (∑ j, |d.time j|) * d.orderNorm N m F := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX
  | some (some r) => exact (hletter (Sum.inr r)).trans hone

/-- The commutator of the operations of order at most `m` with one field. -/
theorem LetterRelations.comm_frame_le (h : d.LetterRelations) (k : Option (Option (Fin 3)))
    {i : ℕ} {b : List (Fin 2 ⊕ Fin 3)} (hi : i + b.length ≤ m) :
    N (d.D i (d.W b (d.frame k F)) - d.frame k (d.D i (d.W b F))) ≤ m * d.orderNorm N m F := by
  have hX := orderNorm_nonneg d N m F
  obtain ⟨L, hL, hz, hs⟩ := h.exists_word_frame k b
  have h₁ : d.D i (d.W b (d.frame k F)) - d.frame k (d.D i (d.W b F)) =
      (L.map fun z => z.1 • d.D i (d.W z.2 F)).sum := by
    rw [hs, map_add, D_frame, add_sub_cancel_left, map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z _ => map_smul _ _ _)
  rw [h₁]
  have hLm : (L.length : ℝ) ≤ m := by exact_mod_cast hL.trans (by omega)
  exact (list_sum_le (N := N) (L := L) (X := d.orderNorm N m F) (f := fun w => d.D i (d.W w F))
    fun z hzL => ⟨(hz z hzL).1, (orderNorm_bounds
      (show i + z.2.length ≤ m by rw [(hz z hzL).2.1]; exact hi)).1⟩).trans
    (mul_le_mul_of_nonneg_right hLm hX)

/-- The commutator of the operations of order at most `m` with two fields. It
involves at most `m + 1` derivatives of the field. -/
theorem LetterRelations.comm_frame_frame_le (h : d.LetterRelations)
    (k n : Option (Option (Fin 3))) {i : ℕ} {b : List (Fin 2 ⊕ Fin 3)} (hi : i + b.length ≤ m) :
    N (d.D i (d.W b (d.frame k (d.frame n F))) - d.frame k (d.frame n (d.D i (d.W b F)))) ≤
      2 * m * d.orderNorm N m F := by
  have hX := orderNorm_nonneg d N m F
  obtain ⟨L, hL, hz, hs⟩ := h.exists_word_frame k b
  obtain ⟨L', hL', hz', hs'⟩ := h.exists_word_frame n b
  have h₁ : d.D i (d.W b (d.frame k (d.frame n F))) - d.frame k (d.frame n (d.D i (d.W b F))) =
      (L.map fun z => z.1 • d.D i (d.W z.2 (d.frame n F))).sum +
        (L'.map fun z => z.1 • d.D i (d.frame k (d.W z.2 F))).sum := by
    have h₂ : d.D i ((L.map fun z => z.1 • d.W z.2 (d.frame n F)).sum) =
        (L.map fun z => z.1 • d.D i (d.W z.2 (d.frame n F))).sum := by
      rw [map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun z _ => map_smul _ _ _)
    have h₃ : d.D i (d.frame k ((L'.map fun z => z.1 • d.W z.2 F).sum)) =
        (L'.map fun z => z.1 • d.D i (d.frame k (d.W z.2 F))).sum := by
      rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
      change d.D i (d.frame k (z.1 • d.W z.2 F)) = _
      rw [map_smul, map_smul]
    rw [hs, hs', map_add, map_add, map_add, h₂, h₃, D_frame, D_frame]
    abel
  have hcard {l : ℕ} (hl : l ≤ b.length) :
      (l : ℝ) * d.orderNorm N m F ≤ m * d.orderNorm N m F :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hl.trans (by omega)) hX
  rw [h₁]
  refine (map_add_le_add N _ _).trans ?_
  have h₄ := (list_sum_le (N := N) (L := L) (f := fun w => d.D i (d.W w (d.frame n F)))
    fun z hzL => ⟨(hz z hzL).1,
      h.word_frame_le n (by rw [(hz z hzL).2.1]; exact hi)⟩).trans (hcard hL)
  have h₅ := (list_sum_le (N := N) (L := L') (f := fun w => d.D i (d.frame k (d.W w F)))
    fun z hzL => ⟨(hz' z hzL).1,
      h.frame_word_le k (by rw [(hz' z hzL).2.1]; exact hi)⟩).trans (hcard hL')
  linarith

/-- The radial derivative of a radial function when the field is `∂_x`. -/
@[expose] noncomputable def frameRadial (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A) (t : A) :
    Option (Option (Fin 3)) → A
  | none => d.dx t
  | some _ => 0

theorem frame_mul {t : A} (ht : ∀ j, d.Y j t = 0) (k : Option (Option (Fin 3))) (u : A) :
    d.frame k (t * u) = t * d.frame k u + d.frameRadial t k * u := by
  match k with
  | none =>
    change d.dx (t * u) = t * d.dx u + d.dx t * u
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm u]
  | some none =>
    change d.D₀ (t * u) = t * d.D₀ u + 0 * u
    rw [d.D₀_mul ht, zero_mul, add_zero]
  | some (some r) =>
    change d.Y _ (t * u) = t * d.Y _ u + 0 * u
    rw [Derivation.leibniz, ht, smul_zero, zero_mul, smul_eq_mul]

/-- Radial functions whose first two derivatives are at most `c`. -/
structure RadialMultiplier (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A) (N : Seminorm ℝ A) (c : ℝ)
    (t : A) : Prop where
  radial : ∀ j, d.Y j t = 0
  le_one : ∀ u, N (t * u) ≤ N u
  dx : ∀ u, N (d.dx t * u) ≤ c * N u
  dx_dx : ∀ u, N (d.dx (d.dx t) * u) ≤ c * N u

theorem RadialMultiplier.frameRadial_le {c : ℝ} {t : A} (h : d.RadialMultiplier N c t)
    (hc : 0 ≤ c) (k : Option (Option (Fin 3))) (u : A) :
    N (d.frameRadial t k * u) ≤ c * N u := by
  cases k with
  | none => exact h.dx u
  | some k =>
    change N (0 * u) ≤ _
    rw [zero_mul, map_zero]
    positivity

/-- The commutator of a radial function with two fields. -/
theorem RadialMultiplier.comm_le {c X : ℝ} {t u : A} (h : d.RadialMultiplier N c t) (hc : 0 ≤ c)
    (hu : N u ≤ X) (hZ : ∀ k, N (d.frame k u) ≤ X) (k n : Option (Option (Fin 3))) :
    N (t * d.frame k (d.frame n u) - d.frame k (d.frame n (t * u))) ≤ 3 * c * X := by
  have hrad : ∀ j, d.Y j (d.frameRadial t n) = 0 := fun j => by
    cases n with
    | none => exact d.Y_dx h.radial j
    | some n => exact map_zero _
  have hsecond : N (d.frameRadial (d.frameRadial t n) k * u) ≤ c * N u := by
    cases k with
    | some k =>
      change N (0 * u) ≤ _
      rw [zero_mul, map_zero]
      positivity
    | none =>
      cases n with
      | none => exact h.dx_dx u
      | some n =>
        change N (d.dx 0 * u) ≤ _
        rw [map_zero, zero_mul, map_zero]
        positivity
  have h₁ : t * d.frame k (d.frame n u) - d.frame k (d.frame n (t * u)) =
      -(d.frameRadial t k * d.frame n u + (d.frameRadial t n * d.frame k u +
        d.frameRadial (d.frameRadial t n) k * u)) := by
    rw [frame_mul h.radial, map_add, frame_mul h.radial, frame_mul hrad]
    abel
  rw [h₁, map_neg_eq_map]
  have h₂ := (h.frameRadial_le hc k (d.frame n u)).trans (mul_le_mul_of_nonneg_left (hZ n) hc)
  have h₃ := (h.frameRadial_le hc n (d.frame k u)).trans (mul_le_mul_of_nonneg_left (hZ k) hc)
  have h₄ := hsecond.trans (mul_le_mul_of_nonneg_left hu hc)
  have h₅ := map_add_le_add N (d.frameRadial t k * d.frame n u) (d.frameRadial t n * d.frame k u +
    d.frameRadial (d.frameRadial t n) k * u)
  have h₆ := map_add_le_add N (d.frameRadial t n * d.frame k u)
    (d.frameRadial (d.frameRadial t n) k * u)
  linarith

theorem RadialMultiplier.comm_first_le {c X : ℝ} {t u : A} (h : d.RadialMultiplier N c t)
    (hc : 0 ≤ c) (hu : N u ≤ X) (k : Option (Option (Fin 3))) :
    N (t * d.frame k u - d.frame k (t * u)) ≤ c * X := by
  rw [frame_mul h.radial, sub_add_cancel_left, map_neg_eq_map]
  exact (h.frameRadial_le hc k u).trans (mul_le_mul_of_nonneg_left hu hc)

/-- The powers of the cutoff are radial functions with bounded derivatives. -/
theorem radialMultiplier_pow {B : ℝ} (hB : 1 ≤ B) (h₀ : ∀ u, N (d.θ * u) ≤ N u)
    (h₁ : ∀ u, N (d.dx d.θ * u) ≤ B * N u) (h₂ : ∀ u, N (d.dx (d.dx d.θ) * u) ≤ B * N u)
    {l : ℕ} (hl : l ≤ m) : d.RadialMultiplier N (m ^ 2 * B ^ 2) (d.θ ^ l) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hpow (n : ℕ) (u : A) : N (d.θ ^ n * u) ≤ N u := by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (h₀ _).trans ih
  have hfirst (n : ℕ) (u : A) : N (d.dx (d.θ ^ n) * u) ≤ n * B * N u := by
    cases n with
    | zero =>
      rw [pow_zero, Derivation.map_one_eq_zero, zero_mul, map_zero, Nat.cast_zero, zero_mul,
        zero_mul]
    | succ n =>
      rw [dx_θ_pow, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, Real.norm_natCast,
        mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hpow n _).trans (h₁ u)) (Nat.cast_nonneg _)
  have hlm : (l : ℝ) ≤ m := by exact_mod_cast hl
  refine ⟨d.Y_pow d.Y_θ l, hpow l, fun u => (hfirst l u).trans ?_, fun u => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg N u)
    refine mul_le_mul ?_ (le_self_pow₀ hB two_ne_zero) hB₀ (by positivity)
    exact_mod_cast hl.trans (Nat.le_self_pow two_ne_zero m)
  · cases l with
    | zero =>
      rw [pow_zero, Derivation.map_one_eq_zero, map_zero, zero_mul, map_zero]
      positivity
    | succ n =>
      have h₃ : d.dx (d.dx (d.θ ^ (n + 1))) * u = ((n + 1 : ℕ) : ℝ) •
          (d.θ ^ n * (d.dx (d.dx d.θ) * u) + d.dx (d.θ ^ n) * (d.dx d.θ * u)) := by
        rw [dx_θ_pow, map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_mul_assoc,
          ← Nat.cast_smul_eq_nsmul ℝ]
        congr 1
        ring
      have hu := apply_nonneg N u
      have h₄ : N (d.θ ^ n * (d.dx (d.dx d.θ) * u) + d.dx (d.θ ^ n) * (d.dx d.θ * u)) ≤
          B * N u + n * B * (B * N u) :=
        (map_add_le_add N _ _).trans (add_le_add ((hpow n _).trans (h₂ u))
          ((hfirst n _).trans (mul_le_mul_of_nonneg_left (h₁ u) (by positivity))))
      have h₅ : B * N u + n * B * (B * N u) ≤ (n + 1) * B ^ 2 * N u := by
        have h₆ := mul_le_mul_of_nonneg_right (le_self_pow₀ hB two_ne_zero) hu
        calc
          _ = B * N u + n * B ^ 2 * N u := by ring
          _ ≤ B ^ 2 * N u + n * B ^ 2 * N u := by linarith
          _ = _ := by ring
      rw [h₃, map_smul_eq_mul, Real.norm_natCast]
      calc
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1) * B ^ 2 * N u) :=
          mul_le_mul_of_nonneg_left (h₄.trans h₅) (Nat.cast_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * N u := by push_cast; ring
        _ ≤ _ := by gcongr

/-- The small perturbation on the outer interval, of order at most two in the
fields `∂_x, D₀` and the scaled rotations. -/
@[expose] noncomputable def smallOperator (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A)
    (e₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → A)
    (e₁ : Option (Option (Fin 3)) → A) (e₀ : A) : A →ₗ[ℝ] A :=
  ∑ k, ∑ n, LinearMap.mulLeft ℝ (e₂ k n) ∘ₗ d.frame k ∘ₗ d.frame n +
    ∑ k, LinearMap.mulLeft ℝ (e₁ k) ∘ₗ d.frame k + LinearMap.mulLeft ℝ e₀

theorem smallOperator_apply (e₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → A)
    (e₁ : Option (Option (Fin 3)) → A) (e₀ F : A) :
    d.smallOperator e₂ e₁ e₀ F = ∑ k, ∑ n, e₂ k n * d.frame k (d.frame n F) +
      ∑ k, e₁ k * d.frame k F + e₀ * F := by
  simp [smallOperator]

/-- The constant in the commutator estimate for the small perturbation. -/
@[expose] noncomputable def smallConstant (m : ℕ) (T c : ℝ) : ℝ :=
  31 * (2 ^ m * (1 + T) + 2 * m + 3 * c)

/-- The derivatives through order `m - 1` of the small perturbation. -/
theorem LetterRelations.smallOperator_le (h : d.LetterRelations) {η : ℝ} (hη : 0 ≤ η)
    {e₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → A}
    {e₁ : Option (Option (Fin 3)) → A} {e₀ : A} (h₂ : ∀ k n, d.CoefficientBound N m η (e₂ k n))
    (h₁ : ∀ k, d.CoefficientBound N m η (e₁ k)) (h₀ : d.CoefficientBound N m η e₀) {i : ℕ}
    {b : List (Fin 2 ⊕ Fin 3)} (hi : i + b.length < m) :
    N (d.D i (d.W b (d.smallOperator e₂ e₁ e₀ F))) ≤
      31 * (2 ^ m * (1 + ∑ j, |d.time j|)) * (η * d.orderNorm N m F) := by
  have hX := orderNorm_nonneg d N m F
  have hT : 0 ≤ ∑ j, |d.time j| := sum_nonneg fun _ _ => abs_nonneg _
  set V := (1 + ∑ j, |d.time j|) * d.orderNorm N m F with hVdef
  have hV : 0 ≤ V := by positivity
  have hXV : d.orderNorm N m F ≤ V := le_mul_of_one_le_left hX (by linarith)
  have hterm {e v : A} (he : d.CoefficientBound N m η e)
      (hv : ∀ i b, i + b.length < m → N (d.D i (d.W b v)) ≤ V) :
      N (d.D i (d.W b (e * v))) ≤ 2 ^ m * (η * V) :=
    ((he.mono hi.le).mul_le hη _ (fun k c hkc => hv k c (by omega)) i b rfl).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi.le) (by positivity))
  have t₂ (k n) := hterm (h₂ k n) fun i b hib => h.word_frame_frame_le (N := N) (F := F) k n hib
  have t₁ (k) := hterm (h₁ k) fun i b hib => (h.word_frame_le (N := N) (F := F) k hib.le).trans hXV
  have t₀ := hterm h₀ fun i b hib => (orderNorm_bounds (N := N) (F := F) hib.le).1.trans hXV
  rw [smallOperator_apply]
  simp only [map_add, map_sum]
  calc
    _ ≤ (∑ k, ∑ n, N (d.D i (d.W b (e₂ k n * d.frame k (d.frame n F)))) +
        ∑ k, N (d.D i (d.W b (e₁ k * d.frame k F)))) + N (d.D i (d.W b (e₀ * F))) :=
      (map_add_le_add N _ _).trans (add_le_add_left ((map_add_le_add N _ _).trans (add_le_add
        ((seminorm_sum_le N _ _).trans (sum_le_sum fun k _ => seminorm_sum_le N _ _))
        (seminorm_sum_le N _ _))) _)
    _ ≤ (∑ _k : Option (Option (Fin 3)), ∑ _n : Option (Option (Fin 3)), 2 ^ m * (η * V) +
        ∑ _k : Option (Option (Fin 3)), 2 ^ m * (η * V)) + 2 ^ m * (η * V) :=
      add_le_add (add_le_add (sum_le_sum fun k _ => sum_le_sum fun n _ => t₂ k n)
        (sum_le_sum fun k _ => t₁ k)) t₀
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      rw [hVdef]
      push_cast
      ring

/-- Section 5.5: the commutator of the small perturbation with the operation `θ^l ∂_x^l Y^b`. All
derivatives of the operation act on the field in the commutator with the cutoff, so at most `m + 1`
derivatives of the field occur. -/
theorem LetterRelations.smallOperator_comm_le (h : d.LetterRelations) {η c : ℝ} (hη : 0 ≤ η)
    (hc : 0 ≤ c) {e₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → A}
    {e₁ : Option (Option (Fin 3)) → A} {e₀ : A} (h₂ : ∀ k n, d.CoefficientBound N m η (e₂ k n))
    (h₁ : ∀ k, d.CoefficientBound N m η (e₁ k)) (h₀ : d.CoefficientBound N m η e₀) {l : ℕ}
    {b : List (Fin 2 ⊕ Fin 3)} (hl : l + b.length ≤ m)
    (hθ : d.RadialMultiplier N c (d.θ ^ l)) :
    N (d.θ ^ l * d.D l (d.W b (d.smallOperator e₂ e₁ e₀ F)) -
      d.smallOperator e₂ e₁ e₀ (d.θ ^ l * d.D l (d.W b F))) ≤
      smallConstant m (∑ j, |d.time j|) c * (η * d.orderNorm N m F) := by
  have hX := orderNorm_nonneg d N m F
  have hT : 0 ≤ ∑ j, |d.time j| := sum_nonneg fun _ _ => abs_nonneg _
  set X := d.orderNorm N m F with hXdef
  set T := ∑ j, |d.time j| with hTdef
  set V := (1 + T) * X with hVdef
  have hV : 0 ≤ V := by positivity
  have hXV : X ≤ V := le_mul_of_one_le_left hX (by linarith)
  set G := η * ((2 ^ m * (1 + T) + 2 * m + 3 * c) * X) with hG
  set t := d.θ ^ l
  set u := d.D l (d.W b F)
  -- one term `e Z F` with a field `Z` of order at most two
  have hterm {e : A} (Z : A →ₗ[ℝ] A) (he : d.CoefficientBound N m η e)
      (hv : ∀ i b, i + b.length < m → N (d.D i (d.W b (Z F))) ≤ V)
      (hcomm : N (d.D l (d.W b (Z F)) - Z u) ≤ 2 * m * X)
      (hcut : N (t * Z u - Z (t * u)) ≤ 3 * c * X) :
      N (t * d.D l (d.W b (e * Z F)) - e * Z (t * u)) ≤ G := by
    have hmul (a : A) : N (e * a) ≤ η * N a := he 0 [] (Nat.zero_le _) a
    have e₁ : t * d.D l (d.W b (e * Z F)) - e * Z (t * u) =
        t * (d.D l (d.W b (e * Z F)) - e * d.D l (d.W b (Z F))) +
          (e * (t * (d.D l (d.W b (Z F)) - Z u)) + e * (t * Z u - Z (t * u))) := by ring
    have b₁ : N (t * (d.D l (d.W b (e * Z F)) - e * d.D l (d.W b (Z F)))) ≤ 2 ^ m * (η * V) :=
      ((hθ.le_one _).trans ((he.mono hl).comm_le hη hV _ (fun k c hkc => hv k c (by omega))
        l b rfl)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hl) (by positivity))
    have b₂ := (hmul (t * (d.D l (d.W b (Z F)) - Z u))).trans
      (mul_le_mul_of_nonneg_left ((hθ.le_one _).trans hcomm) hη)
    have b₃ := (hmul (t * Z u - Z (t * u))).trans (mul_le_mul_of_nonneg_left hcut hη)
    rw [e₁]
    refine (map_add_le_add N _ _).trans ((add_le_add b₁ ((map_add_le_add N _ _).trans
      (add_le_add b₂ b₃))).trans (le_of_eq ?_))
    rw [hG, hVdef]
    ring
  have hu : N u ≤ X := (orderNorm_bounds hl).1
  have hZu (k) : N (d.frame k u) ≤ X := by
    rw [← D_frame]
    exact h.frame_word_le k hl
  have hmX : (0 : ℝ) ≤ m * X := by positivity
  have hcX : 0 ≤ c * X := by positivity
  have t₂ (k n) := hterm (d.frame k ∘ₗ d.frame n) (h₂ k n)
    (fun i b hib => h.word_frame_frame_le k n hib) (h.comm_frame_frame_le k n hl)
    (hθ.comm_le hc hu hZu k n)
  have t₁ (k) := hterm (d.frame k) (h₁ k) (fun i b hib => (h.word_frame_le k hib.le).trans hXV)
    ((h.comm_frame_le k hl).trans (by linarith)) ((hθ.comm_first_le hc hu k).trans (by linarith))
  have t₀ := hterm LinearMap.id h₀ (fun i b hib => (orderNorm_bounds hib.le).1.trans hXV)
    (by
      change N (u - u) ≤ _
      rw [sub_self, map_zero]
      linarith)
    (by
      change N (t * u - t * u) ≤ _
      rw [sub_self, map_zero]
      linarith)
  have hsplit : t * d.D l (d.W b (d.smallOperator e₂ e₁ e₀ F)) -
      d.smallOperator e₂ e₁ e₀ (t * u) =
      ∑ k, ∑ n, (t * d.D l (d.W b (e₂ k n * d.frame k (d.frame n F))) -
        e₂ k n * d.frame k (d.frame n (t * u))) +
      ∑ k, (t * d.D l (d.W b (e₁ k * d.frame k F)) - e₁ k * d.frame k (t * u)) +
      (t * d.D l (d.W b (e₀ * F)) - e₀ * (t * u)) := by
    rw [smallOperator_apply, smallOperator_apply]
    simp only [map_add, map_sum, mul_add, mul_sum, sum_sub_distrib]
    abel
  rw [hsplit]
  calc
    _ ≤ (∑ k, ∑ n, N (t * d.D l (d.W b (e₂ k n * d.frame k (d.frame n F))) -
          e₂ k n * d.frame k (d.frame n (t * u))) +
        ∑ k, N (t * d.D l (d.W b (e₁ k * d.frame k F)) - e₁ k * d.frame k (t * u))) +
        N (t * d.D l (d.W b (e₀ * F)) - e₀ * (t * u)) :=
      (map_add_le_add N _ _).trans (add_le_add_left ((map_add_le_add N _ _).trans (add_le_add
        ((seminorm_sum_le N _ _).trans (sum_le_sum fun k _ => seminorm_sum_le N _ _))
        (seminorm_sum_le N _ _))) _)
    _ ≤ (∑ _k : Option (Option (Fin 3)), ∑ _n : Option (Option (Fin 3)), G +
        ∑ _k : Option (Option (Fin 3)), G) + G :=
      add_le_add (add_le_add (sum_le_sum fun k _ => sum_le_sum fun n _ => t₂ k n)
        (sum_le_sum fun k _ => t₁ k)) t₀
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      rw [hG, smallConstant]
      push_cast
      ring

end Frame

end JoinedOuterCalculus

end NLW
