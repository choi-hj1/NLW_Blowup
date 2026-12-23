module

public import NLW.Acoustic.OuterChartBootProduct

import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partial sums in the rule of Leibniz on the outgoing charts

Section 4.4, (4.29): a differentiated product is split according to the derivatives falling on the
first factor. The terms with none, with one `ε² ∂ₛ`, and with one spatial derivative are identified;
all others are estimated term by term.
-/

public section

namespace NLW

open MeasureTheory Set Multiset

/-- The words with at most `j` letters. -/
@[expose] def chartWords (j : ℕ) : Finset (Multiset ChartMixed) :=
  (Finset.range (j + 1)).biUnion fun l ↦
    (Finset.univ : Finset (Sym ChartMixed l)).image fun s : Sym ChartMixed l ↦
      (s : Multiset ChartMixed)

theorem mem_chartWords {j : ℕ} {s : Multiset ChartMixed} : s ∈ chartWords j ↔ card s ≤ j := by
  unfold chartWords
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, s, rfl⟩
    have := s.2
    exact (le_of_eq this).trans (by omega)
  · exact fun h ↦ ⟨card s, by omega, ⟨s, rfl⟩, rfl⟩

namespace ChartJet

variable (P Q : Multiset ChartMixed → Prop) [DecidablePred P] [DecidablePred Q]

/-- The terms of the differentiated product `u v` with a condition on the
derivatives of `u`. -/
@[expose] noncomputable def part (u v : ChartJet) : ChartJet := fun s t x ↦
  (((antidiagonal s).filter fun p ↦ P p.1).map fun p ↦ u p.1 t x * v p.2 t x).sum

theorem mul_eq_part_add (u v : ChartJet) (s : Multiset ChartMixed) (t : ℝ) (x : BootPlane) :
    mul u v s t x = part P u v s t x + part (fun a ↦ ¬P a) u v s t x := by
  unfold mul part
  rw [← Multiset.sum_add, ← Multiset.map_add, filter_add_not]

variable {P Q}

theorem part_congr (h : ∀ a, P a ↔ Q a) (u v : ChartJet) : part P u v = part Q u v := by
  funext s t x
  unfold part
  rw [filter_congr fun p _ ↦ h p.1]

theorem part_split (u v : ChartJet) (s : Multiset ChartMixed) (t : ℝ) (x : BootPlane) :
    part P u v s t x = part (fun a ↦ P a ∧ Q a) u v s t x +
      part (fun a ↦ P a ∧ ¬Q a) u v s t x := by
  unfold part
  rw [← Multiset.sum_add, ← Multiset.map_add]
  congr 2
  have h := filter_add_not (fun p : Multiset ChartMixed × Multiset ChartMixed ↦ Q p.1)
    ((antidiagonal s).filter fun p ↦ P p.1)
  rw [filter_filter, filter_filter] at h
  rw [← h]
  congr 1 <;> exact filter_congr fun p _ ↦ and_comm

/-- The condition only matters for the possible derivatives of the first factor. -/
theorem part_congr_of_le {s : Multiset ChartMixed} (h : ∀ a ≤ s, P a ↔ Q a) (u v : ChartJet)
    (t : ℝ) (x : BootPlane) : part P u v s t x = part Q u v s t x := by
  unfold part
  rw [filter_congr fun p hp ↦ h p.1 ((mem_antidiagonal.mp hp) ▸ Multiset.le_add_right _ _)]

theorem part_zero (u v : ChartJet) (s : Multiset ChartMixed) (t : ℝ) (x : BootPlane) :
    part (fun a ↦ a = 0) u v s t x = u 0 t x * v s t x := by
  unfold part
  have h : (antidiagonal s).filter (fun p ↦ p.1 = 0) = {(0, s)} := by
    have h₁ : (s.map fun x ↦ (({x} : Multiset ChartMixed), s.erase x)).filter
        (fun p ↦ p.1 = 0) = 0 := filter_eq_nil.mpr fun p hp ↦ by
      obtain ⟨c, _, rfl⟩ := mem_map.mp hp
      simp
    have h₂ : ((antidiagonal s).filter fun p ↦ 2 ≤ card p.1).filter (fun p ↦ p.1 = 0) = 0 :=
      filter_eq_nil.mpr fun p hp h₀ ↦ by
        have := (mem_filter.mp hp).2
        rw [h₀, card_zero] at this
        omega
    rw [antidiagonal_eq_split, filter_cons_of_pos (p := fun p : Multiset ChartMixed ×
      Multiset ChartMixed ↦ p.1 = 0) _ rfl, filter_add, h₁, h₂]
    rfl
  rw [h]
  simp

private theorem part_single (u v : ChartJet) (s : Multiset ChartMixed) (t : ℝ) (x : BootPlane)
    (R : ChartMixed → Prop) [DecidablePred R] :
    (((antidiagonal s).filter fun p ↦ card p.1 = 1 ∧ ∀ c ∈ p.1, R c).map
      fun p ↦ u p.1 t x * v p.2 t x).sum =
      ((s.filter R).map fun c ↦ u {c} t x * v (s.erase c) t x).sum := by
  have h : (antidiagonal s).filter (fun p ↦ card p.1 = 1 ∧ ∀ c ∈ p.1, R c) =
      (s.filter R).map fun c ↦ ({c}, s.erase c) := by
    have h₂ : ((antidiagonal s).filter fun p ↦ 2 ≤ card p.1).filter
        (fun p ↦ card p.1 = 1 ∧ ∀ c ∈ p.1, R c) = 0 := filter_eq_nil.mpr fun p hp h₀ ↦ by
      have := (mem_filter.mp hp).2
      omega
    rw [antidiagonal_eq_split, filter_cons_of_neg (p := fun p : Multiset ChartMixed ×
      Multiset ChartMixed ↦ card p.1 = 1 ∧ ∀ c ∈ p.1, R c) _ (by simp), filter_add, filter_map, h₂,
      add_zero]
    congr 1
    exact filter_congr fun c _ ↦ by simp
  rw [h, Multiset.map_map]
  rfl

theorem part_none (u v : ChartJet) (m : ℕ) (σ : Multiset BootLetter) (t : ℝ) (x : BootPlane) :
    part (fun a ↦ a = {none}) u v (chartWord m σ) t x =
      m * (u {none} t x * v (chartWord (m - 1) σ) t x) := by
  have e : part (fun a ↦ a = {none}) u v (chartWord m σ) t x =
      (((antidiagonal (chartWord m σ)).filter fun p ↦ card p.1 = 1 ∧ ∀ c ∈ p.1, c = none).map
        fun p ↦ u p.1 t x * v p.2 t x).sum := by
    unfold part
    congr 2
    refine filter_congr fun p _ ↦ ⟨fun h ↦ by rw [h]; simp, fun h ↦ ?_⟩
    obtain ⟨c, hc⟩ := card_eq_one.mp h.1
    rw [hc, h.2 c (by rw [hc]; exact mem_singleton_self c)]
  rw [e, part_single]
  have hf : (chartWord m σ).filter (fun c ↦ c = none) = replicate m none := by
    have h₁ : (σ.map some).filter (fun c : ChartMixed ↦ c = none) = 0 :=
      filter_eq_nil.mpr fun c hc ↦ by
        obtain ⟨i, _, rfl⟩ := mem_map.mp hc
        simp
    rw [chartWord, filter_add, h₁, add_zero]
    exact filter_eq_self.mpr fun c hc ↦ eq_of_mem_replicate hc
  rw [hf, map_replicate, sum_replicate, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [← cons_none_chartWord, erase_cons_head, Nat.add_sub_cancel]

/-- One spatial derivative on the first factor. -/
@[expose] def IsSpatialLetter (a : Multiset ChartMixed) : Prop := card a = 1 ∧ ∀ c ∈ a, c ≠ none

instance instDecidableSpatialLetterOuterChartBootPart : DecidablePred IsSpatialLetter :=
  fun a ↦ inferInstanceAs (Decidable (card a = 1 ∧ ∀ c ∈ a, c ≠ none))

theorem part_spatial (u v : ChartJet) (m : ℕ) (σ : Multiset BootLetter) (t : ℝ) (x : BootPlane) :
    part IsSpatialLetter u v (chartWord m σ) t x =
      (σ.map fun i ↦ u {some i} t x * v (chartWord m (σ.erase i)) t x).sum := by
  have e : part IsSpatialLetter u v (chartWord m σ) t x =
      (((antidiagonal (chartWord m σ)).filter fun p ↦ card p.1 = 1 ∧ ∀ c ∈ p.1, c ≠ none).map
        fun p ↦ u p.1 t x * v p.2 t x).sum := by
    unfold part
    congr 2
  rw [e, part_single]
  have hf : (chartWord m σ).filter (fun c ↦ c ≠ none) = σ.map some := by
    have h₁ : (replicate m (none : ChartMixed)).filter (fun c ↦ c ≠ none) = 0 :=
      filter_eq_nil.mpr fun c hc ↦ by simp [eq_of_mem_replicate hc]
    rw [chartWord, filter_add, h₁, zero_add]
    exact filter_eq_self.mpr fun c hc ↦ by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hc
      simp
  rw [hf, Multiset.map_map]
  refine congrArg Multiset.sum (map_congr rfl fun i hi ↦ ?_)
  simp only [Function.comp_apply]
  rw [erase_some_chartWord m hi]

theorem isSpatialLetter_iff {a : Multiset ChartMixed} :
    IsSpatialLetter a ↔ chartRadial a = 0 ∧ chartSpatial a = 1 := by
  have h := chartRadial_add_spatial a
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₀ : chartRadial a = 0 := count_eq_zero.mpr fun hn ↦ h₂ none hn rfl
    exact ⟨h₀, by omega⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by omega, fun c hc hn ↦ (count_eq_zero.mp h₁) (hn ▸ hc)⟩

/-- Term by term estimate of a partial sum of the product rule. -/
theorem chartNorm_part_le {S : Set BootPlane} (hS : IsChartSet S) (y : ℝ × ℝ) {u v : ChartJet}
    {s : Multiset ChartMixed} {t X : ℝ} (hX : 0 ≤ X)
    (hu : ∀ a, card a ≤ card s → Continuous (u a t)) (hv : ∀ b, card b ≤ card s → Continuous (v b t))
    (h : ∀ a b, a + b = s → P a → chartNorm S y (fun x ↦ u a t x * v b t x) ≤ X) :
    Continuous (part P u v s t) ∧ chartNorm S y (part P u v s t) ≤ 2 ^ card s * X := by
  have hmem {p : Multiset ChartMixed × Multiset ChartMixed}
      (hp : p ∈ (antidiagonal s).filter fun p ↦ P p.1) :
      card p.1 ≤ card s ∧ card p.2 ≤ card s ∧ p.1 + p.2 = s ∧ P p.1 := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
    obtain ⟨c₁, c₂, _⟩ := card_le_of_mem_antidiagonal h₁
    exact ⟨c₁, c₂, mem_antidiagonal.mp h₁, h₂⟩
  obtain ⟨hc, hle⟩ := chartNorm_multiset_sum_le hS y ((antidiagonal s).filter fun p ↦ P p.1)
    (f := fun p x ↦ u p.1 t x * v p.2 t x)
    fun p hp ↦ (hu _ (hmem hp).1).mul (hv _ (hmem hp).2.1)
  refine ⟨hc, hle.trans ?_⟩
  have h₁ : (((antidiagonal s).filter fun p ↦ P p.1).map
      fun p ↦ chartNorm S y fun x ↦ u p.1 t x * v p.2 t x).sum ≤
      (((antidiagonal s).filter fun p ↦ P p.1).map fun _ ↦ X).sum :=
    sum_map_le_sum_map _ _ fun p hp ↦ h _ _ (hmem hp).2.2.1 (hmem hp).2.2.2
  refine h₁.trans ?_
  rw [map_const', sum_replicate, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hX
  have hc₂ : card ((antidiagonal s).filter fun p ↦ P p.1) ≤ 2 ^ card s :=
    (Multiset.card_le_card (filter_le _ _)).trans_eq (card_antidiagonal s)
  exact_mod_cast hc₂

end ChartJet

end NLW
