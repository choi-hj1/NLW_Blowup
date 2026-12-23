module

public import NLW.Acoustic.OuterFlatCauchySobolev
public import NLW.Acoustic.OuterChartDataBounded

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of functions on the flat torus

Appendix B.2: in a product one factor has few derivatives and is estimated in supremum, the other
factor is estimated in `L²`.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- All derivatives through order `k` are bounded by `M`. -/
@[expose] def FlatSup (k : ℕ) (f : FlatPoint → ℝ) (M : ℝ) : Prop :=
  ∀ w : List BootLetter, w.length ≤ k → ∀ x, |flatWord w f x| ≤ M

/-- All derivatives through order `k` have norm at most `K` in `L²`. -/
@[expose] def FlatL2 (k : ℕ) (f : FlatPoint → ℝ) (K : ℝ) : Prop :=
  ∀ w : List BootLetter, w.length ≤ k → flatNorm (flatWord w f) ≤ K

variable {f g : FlatPoint → ℝ} {k n : ℕ} {M M' K K' B : ℝ}

theorem FlatSup.nonneg (h : FlatSup k f M) : 0 ≤ M :=
  (abs_nonneg _).trans (h [] (Nat.zero_le k) 0)

theorem FlatL2.nonneg (h : FlatL2 k f K) : 0 ≤ K :=
  (flatNorm_nonneg _).trans (h [] (Nat.zero_le k))

theorem FlatSup.mono (h : FlatSup k f M) (hM : M ≤ M') : FlatSup k f M' :=
  fun w hw x ↦ (h w hw x).trans hM

theorem FlatL2.mono (h : FlatL2 k f K) (hK : K ≤ K') : FlatL2 k f K' :=
  fun w hw ↦ (h w hw).trans hK

theorem FlatSup.lower (h : FlatSup k f M) (hn : n ≤ k) : FlatSup n f M :=
  fun w hw ↦ h w (hw.trans hn)

theorem FlatL2.lower (h : FlatL2 k f K) (hn : n ≤ k) : FlatL2 n f K :=
  fun w hw ↦ h w (hw.trans hn)

/-- Four derivatives give a bound in supremum. -/
theorem FlatL2.sup (hf : IsFlat f) (h : FlatL2 (k + 4) f K) : FlatSup k f (16 * K) := by
  refine fun w hw x ↦ (hf.word w).abs_le (fun v hv ↦ ?_) x
  rw [← flatWord_append]
  exact h _ (by rw [List.length_append]; omega)

theorem FlatSup.l2 (hf : IsFlat f) (h : FlatSup k f M) : FlatL2 k f M :=
  fun w hw ↦ flatNorm_le_of_abs_le (hf.word w).continuous (h w hw)

theorem FlatSup.word (h : FlatSup (k + 1) f M) (l : BootLetter) : FlatSup k (flatWord [l] f) M := by
  intro w hw x
  rw [← flatWord_append]
  exact h _ (by simpa using hw) x

theorem FlatL2.word (h : FlatL2 (k + 1) f K) (l : BootLetter) : FlatL2 k (flatWord [l] f) K := by
  intro w hw
  rw [← flatWord_append]
  exact h _ (by simpa using hw)

theorem FlatSup.succ (h₀ : ∀ x, |f x| ≤ M) (h : ∀ l, FlatSup k (flatWord [l] f) M) :
    FlatSup (k + 1) f M := by
  intro w hw x
  rcases List.eq_nil_or_concat w with rfl | ⟨v, l, rfl⟩
  · exact h₀ x
  · rw [List.concat_eq_append, flatWord_append]
    exact h l v (by simpa using hw) x

theorem FlatL2.succ (h₀ : flatNorm f ≤ K) (h : ∀ l, FlatL2 k (flatWord [l] f) K) :
    FlatL2 (k + 1) f K := by
  intro w hw
  rcases List.eq_nil_or_concat w with rfl | ⟨v, l, rfl⟩
  · exact h₀
  · rw [List.concat_eq_append, flatWord_append]
    exact h l v (by simpa using hw)

theorem FlatSup.add (hf : IsFlat f) (hg : IsFlat g) (h : FlatSup k f M) (h' : FlatSup k g M') :
    FlatSup k (fun x ↦ f x + g x) (M + M') := by
  intro w hw x
  rw [flatWord_add hf hg]
  exact (abs_add_le _ _).trans (add_le_add (h w hw x) (h' w hw x))

theorem FlatL2.add (hf : IsFlat f) (hg : IsFlat g) (h : FlatL2 k f K) (h' : FlatL2 k g K') :
    FlatL2 k (fun x ↦ f x + g x) (K + K') := by
  intro w hw
  rw [flatWord_add hf hg]
  exact (flatNorm_add_le (hf.word w).continuous (hg.word w).continuous).trans
    (add_le_add (h w hw) (h' w hw))

theorem FlatSup.const_mul (hf : IsFlat f) (h : FlatSup k f M) (c : ℝ) :
    FlatSup k (fun x ↦ c * f x) (|c| * M) := by
  intro w hw x
  rw [flatWord_const_mul c hf, abs_mul]
  exact mul_le_mul_of_nonneg_left (h w hw x) (abs_nonneg c)

theorem FlatL2.const_mul (hf : IsFlat f) (h : FlatL2 k f K) (c : ℝ) :
    FlatL2 k (fun x ↦ c * f x) (|c| * K) := by
  intro w hw
  rw [flatWord_const_mul c hf, flatNorm_const_mul]
  exact mul_le_mul_of_nonneg_left (h w hw) (abs_nonneg c)

theorem FlatSup.sub (hf : IsFlat f) (hg : IsFlat g) (h : FlatSup k f M) (h' : FlatSup k g M') :
    FlatSup k (fun x ↦ f x - g x) (M + M') := by
  intro w hw x
  rw [flatWord_sub hf hg]
  exact (abs_sub _ _).trans (add_le_add (h w hw x) (h' w hw x))

theorem FlatL2.sub (hf : IsFlat f) (hg : IsFlat g) (h : FlatL2 k f K) (h' : FlatL2 k g K') :
    FlatL2 k (fun x ↦ f x - g x) (K + K') := by
  have h₁ := h.add hf (hg.const_mul (-1)) (h'.const_mul hg (-1))
  rw [abs_neg, abs_one, one_mul] at h₁
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h₁

theorem FlatSup.sum {κ : Type*} (s : Finset κ) {F : κ → FlatPoint → ℝ} (hF : ∀ i, IsFlat (F i))
    (h : ∀ i, FlatSup k (F i) M) : FlatSup k (fun x ↦ ∑ i ∈ s, F i x) (s.card * M) := by
  intro w hw x
  rw [flatWord_sum s hF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i w hw x).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

theorem FlatL2.sum {κ : Type*} (s : Finset κ) {F : κ → FlatPoint → ℝ} (hF : ∀ i, IsFlat (F i))
    (h : ∀ i, FlatL2 k (F i) K) : FlatL2 k (fun x ↦ ∑ i ∈ s, F i x) (s.card * K) := by
  intro w hw
  rw [flatWord_sum s hF]
  refine (flatNorm_sum_le s fun i _ ↦ ((hF i).word w).continuous).trans
    ((Finset.sum_le_sum fun i _ ↦ h i w hw).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

private theorem splits_le (w : List BootLetter) (hw : w.length ≤ n) :
    ((outerChartSplits w).length : ℝ) + 1 ≤ 2 ^ n := by
  rw [← Nat.cast_one, ← Nat.cast_add, outerChartSplits_length, Nat.cast_pow, Nat.cast_two]
  exact pow_le_pow_right₀ one_le_two hw

private theorem splits_mem {w : List BootLetter} (hw : w.length ≤ n)
    {q : List BootLetter × List BootLetter} (hq : q ∈ outerChartSplits w) :
    1 ≤ q.1.length ∧ q.1.length + q.2.length ≤ n := by
  have h := (outerChartSplits_perm hq).1.length_eq
  rw [List.length_append] at h
  exact ⟨List.length_pos_iff.mpr (outerChartSplits_perm hq).2, by omega⟩

/-- Commutator of a word with a multiplication. -/
theorem flatNorm_comm_le (hf : IsFlat f) (hg : IsFlat g)
    (h : ∀ u v : List BootLetter, 1 ≤ u.length → u.length + v.length ≤ n →
      flatNorm (fun x ↦ flatWord u f x * flatWord v g x) ≤ B)
    (hB : 0 ≤ B) {w : List BootLetter} (hw : w.length ≤ n) :
    flatNorm (fun x ↦ flatWord w (fun x ↦ f x * g x) x - f x * flatWord w g x) ≤ 2 ^ n * B := by
  have e : (fun x ↦ flatWord w (fun x ↦ f x * g x) x - f x * flatWord w g x) = fun x ↦
      ((outerChartSplits w).map fun q ↦ flatWord q.1 f x * flatWord q.2 g x).sum := by
    funext x
    rw [flatWord_mul hf hg]
    ring
  rw [e]
  have h₁ := (flatNorm_list_sum_le (outerChartSplits w) (M := B)
    (F := fun q x ↦ flatWord q.1 f x * flatWord q.2 g x)
    (fun q _ ↦ (hf.word _).continuous.mul (hg.word _).continuous)
    fun q hq ↦ h _ _ (splits_mem hw hq).1 (splits_mem hw hq).2).2
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hB)
  linarith only [splits_le w hw]

/-- A word of a product. -/
theorem flatNorm_word_mul_le (hf : IsFlat f) (hg : IsFlat g)
    (h : ∀ u v : List BootLetter, u.length + v.length ≤ n →
      flatNorm (fun x ↦ flatWord u f x * flatWord v g x) ≤ B)
    (hB : 0 ≤ B) {w : List BootLetter} (hw : w.length ≤ n) :
    flatNorm (flatWord w fun x ↦ f x * g x) ≤ 2 ^ n * B := by
  rw [flatWord_mul hf hg]
  have h₁ := flatNorm_list_sum_le (outerChartSplits w) (M := B)
    (F := fun q x ↦ flatWord q.1 f x * flatWord q.2 g x)
    (fun q _ ↦ (hf.word _).continuous.mul (hg.word _).continuous)
    fun q hq ↦ h _ _ (splits_mem hw hq).2
  have h₂ := h [] w (by simpa using hw)
  refine (flatNorm_add_le (hf.continuous.mul (hg.word w).continuous) h₁.1).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right (splits_le w hw) hB
  have h₄ := h₁.2
  rw [flatWord_nil] at h₂
  exact (add_le_add h₂ h₄).trans ((by ring : B + (outerChartSplits w).length * B =
    ((outerChartSplits w).length + 1) * B).trans_le h₃)

theorem FlatSup.mul (hf : IsFlat f) (hg : IsFlat g) (h : FlatSup k f M) (h' : FlatSup k g M') :
    FlatSup k (fun x ↦ f x * g x) (2 ^ k * (M * M')) := by
  intro w hw x
  rw [flatWord_mul hf hg]
  have hM := h.nonneg
  have h₁ : |f x * flatWord w g x| ≤ M * M' := by
    rw [abs_mul]
    exact mul_le_mul (h [] (Nat.zero_le k) x) (h' w hw x) (abs_nonneg _) hM
  have h₂ := abs_list_sum_le (outerChartSplits w) (C := M * M')
    (g := fun q ↦ flatWord q.1 f x * flatWord q.2 g x) fun q hq ↦ by
      have hl := (splits_mem hw hq).2
      rw [abs_mul]
      exact mul_le_mul (h _ (by omega) x) (h' _ (by omega) x) (abs_nonneg _) hM
  have h₃ := mul_le_mul_of_nonneg_right (splits_le w hw) (mul_nonneg hM h'.nonneg)
  refine (abs_add_le _ _).trans ?_
  linarith only [h₁, h₂, h₃]

/-- In a product of total order at most `2 k + 1` one factor has order at most `k`. -/
theorem FlatL2.mul (hf : IsFlat f) (hg : IsFlat g) (h : FlatSup k f M) (h₂ : FlatL2 n f K)
    (h' : FlatSup k g M') (h₂' : FlatL2 n g K') (hn : n ≤ 2 * k + 1) :
    FlatL2 n (fun x ↦ f x * g x) (2 ^ n * (M * K' + M' * K)) := by
  have p₁ := mul_nonneg h.nonneg h₂'.nonneg
  have p₂ := mul_nonneg h'.nonneg h₂.nonneg
  refine fun w hw ↦ flatNorm_word_mul_le hf hg (fun u v huv ↦ ?_) (add_nonneg p₁ p₂) hw
  rcases le_or_gt u.length k with hu | hu
  · refine (flatNorm_mul_le (hf.word u).continuous (hg.word v).continuous (h u hu)).trans ?_
    exact (mul_le_mul_of_nonneg_left (h₂' v (by omega)) h.nonneg).trans
      (le_add_of_nonneg_right p₂)
  · have e : (fun x ↦ flatWord u f x * flatWord v g x) =
        fun x ↦ flatWord v g x * flatWord u f x := funext fun x ↦ mul_comm _ _
    rw [e]
    refine (flatNorm_mul_le (hg.word v).continuous (hf.word u).continuous
      (h' v (by omega))).trans ?_
    exact (mul_le_mul_of_nonneg_left (h₂ u (by omega)) h'.nonneg).trans
      (le_add_of_nonneg_left p₁)

/-- Interpolation between a function and its derivatives of twice the order. -/
theorem sq_flatNorm_word_le (hf : IsFlat f) (w : List BootLetter) :
    flatNorm (flatWord w f) ^ 2 ≤ flatNorm f * flatNorm (flatWord (w ++ w) f) := by
  have h₁ := integral_flatWord_mul hf (hf.word w) w
  have h₂ := abs_integral_mul_le_flatNorm hf.continuous ((hf.word w).word w).continuous
  rw [flatWord_append]
  have e : flatNorm (flatWord w f) ^ 2 = ∫ x, flatWord w f x * flatWord w f x ∂flatMeasure := by
    rw [sq_flatNorm]
    simp only [pow_two]
  rw [e, h₁]
  refine le_trans ?_ h₂
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The norm vanishes only for the zero function. -/
theorem IsFlat.eq_zero (hf : IsFlat f) (h : flatNorm f = 0) (x : FlatPoint) : f x = 0 := by
  have h₁ : FlatL2 4 f 0 := fun w _ ↦ by
    have h₂ := sq_flatNorm_word_le hf w
    rw [h, zero_mul] at h₂
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h₂ (sq_nonneg _)) |>.le
  have h₃ := hf.abs_le h₁ x
  rw [mul_zero] at h₃
  exact abs_nonpos_iff.mp h₃

/-- Every point has a representative in the period cell. -/
theorem exists_flat_cell (x : FlatPoint) :
    ∃ y ∈ flatCube, ∀ f : FlatPoint → ℝ, (∀ l x, f (x + flatDir l) = f x) → f x = f y := by
  have hc (a : ℝ) : Int.fract a ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩
  refine ⟨((Int.fract x.1.1, Int.fract x.1.2), (Int.fract x.2.1, Int.fract x.2.2)),
    ⟨⟨hc _, hc _⟩, ⟨hc _, hc _⟩⟩, fun f hf ↦ ?_⟩
  have p (l : BootLetter) (z : FlatPoint) (γ : ℝ → FlatPoint)
      (hγ : ∀ r, γ (r + 1) = γ r + flatDir l) (a : ℝ) : f (γ a) = f (γ (Int.fract a)) := by
    have hp : Function.Periodic (fun r ↦ f (γ r)) 1 := fun r ↦ by
      change f (γ (r + 1)) = f (γ r)
      rw [hγ, hf]
    have h := hp.sub_int_mul_eq (x := a) ⌊a⌋
    rw [mul_one] at h
    exact h.symm
  calc
    f x = f ((Int.fract x.1.1, x.1.2), x.2) :=
      p (Sum.inr 0) 0 (fun r ↦ ((r, x.1.2), x.2)) (fun r ↦ by simp [flatDir]) _
    _ = f ((Int.fract x.1.1, Int.fract x.1.2), x.2) :=
      p (Sum.inr 1) 0 (fun r ↦ ((Int.fract x.1.1, r), x.2)) (fun r ↦ by simp [flatDir]) _
    _ = f ((Int.fract x.1.1, Int.fract x.1.2), (Int.fract x.2.1, x.2.2)) :=
      p (Sum.inl 0) 0 (fun r ↦ ((Int.fract x.1.1, Int.fract x.1.2), (r, x.2.2)))
        (fun r ↦ by simp [flatDir]) _
    _ = _ := p (Sum.inl 1) 0 (fun r ↦ ((Int.fract x.1.1, Int.fract x.1.2), (Int.fract x.2.1, r)))
        (fun r ↦ by simp [flatDir]) _

/-- The words with at most `k` letters. -/
@[expose] def flatWords : ℕ → Finset (List BootLetter)
  | 0 => {[]}
  | k + 1 => insert [] ((Finset.univ ×ˢ flatWords k).image fun p ↦ p.1 :: p.2)

theorem mem_flatWords {k : ℕ} {w : List BootLetter} : w ∈ flatWords k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => cases w <;> simp [flatWords]
  | succ k ih =>
    cases w with
    | nil => simp [flatWords]
    | cons l w =>
      simp only [flatWords, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.exists, List.cons.injEq,
        List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨a, v, hv, rfl, rfl⟩
        exact ih.mp hv
      · exact fun h ↦ ⟨l, w, ih.mpr h, rfl, rfl⟩

/-- A smooth periodic function is bounded with its derivatives of each order. -/
theorem IsFlat.exists_sup (hf : IsFlat f) (k : ℕ) : ∃ M, FlatSup k f M := by
  have h₁ (w : List BootLetter) : ∃ M, ∀ x ∈ flatCube, |flatWord w f x| ≤ M :=
    isCompact_flatCube.exists_bound_of_continuousOn (hf.word w).continuous.continuousOn
  choose m hm using h₁
  obtain ⟨M, hM⟩ := ((flatWords k).image m).bddAbove
  refine ⟨M, fun w hw x ↦ ?_⟩
  obtain ⟨y, hy, h⟩ := exists_flat_cell x
  rw [h _ (hf.word w).periodic]
  exact (hm w y hy).trans (hM (Finset.mem_image_of_mem m (mem_flatWords.mpr hw)))

end NLW
