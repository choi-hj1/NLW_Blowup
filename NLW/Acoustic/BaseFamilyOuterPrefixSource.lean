module

public import NLW.Acoustic.FinitePhysicalMixedTame
public import NLW.Acoustic.ShiftedRotationBracket
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FiniteTrialCoefficientJets

/-! # Weighted commutators in the outgoing comparison system

Section 6.2, Proposition 6.3 and (6.9). A spatial letter has weight `lam` and a time letter has
weight `tau`. A nonempty weighted word on the mass of the reference gains `tau`, which pays for the
time derivative, and a nonempty word on a flux gains `lam`, which pays for the spatial derivative.
The commuted source is then linear in the weighted words with a word-order-dependent multiple
(`mixedCommutatorConstant l`) of the reference constant. The coefficients along the solution add a
quadratic term.
-/

public section

namespace NLW

open Set
open scoped Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedSource" => finiteAcousticMixedSource
local notation "βrot" =>
  fun J ↦ shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J)

/-- Section 6.2: the weight of a mixed word, `lam` for a tangential letter and `tau` for a time
letter. The paper takes `ε ^ (1 / 2)` and `ε ^ (9 / 4)`, see (6.8). -/
@[expose] noncomputable def mixedWordWeight (lam tau : ℝ) : List MixedLetter → ℝ
  | [] => 1
  | none :: w => tau * mixedWordWeight lam tau w
  | some _ :: w => lam * mixedWordWeight lam tau w

local notation "ω" => mixedWordWeight

theorem mixedWordWeight_pos {lam tau : ℝ} (hl : 0 < lam) (ht : 0 < tau) (w : List MixedLetter) :
    0 < ω lam tau w := by
  induction w with
  | nil => exact one_pos
  | cons j w ih =>
    cases j
    · exact mul_pos ht ih
    · exact mul_pos hl ih

theorem mixedWordWeight_le_one {lam tau : ℝ} (hl : 0 < lam) (ht : 0 < tau) (hl₁ : lam ≤ 1)
    (ht₁ : tau ≤ 1) (w : List MixedLetter) : ω lam tau w ≤ 1 := by
  induction w with
  | nil => exact le_rfl
  | cons j w ih =>
    cases j
    · exact (mul_le_mul ht₁ ih (mixedWordWeight_pos hl ht w).le zero_le_one).trans_eq (one_mul 1)
    · exact (mul_le_mul hl₁ ih (mixedWordWeight_pos hl ht w).le zero_le_one).trans_eq (one_mul 1)

/-- A word of length at most `l` has weight at least `s ^ l` when both
letters have weight at least `s`. -/
theorem pow_le_mixedWordWeight {lam tau s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hl : s ≤ lam)
    (ht : s ≤ tau) {l : ℕ} (w : List MixedLetter) (hw : w.length ≤ l) :
    s ^ l ≤ ω lam tau w := by
  have h (w : List MixedLetter) : s ^ w.length ≤ ω lam tau w := by
    induction w with
    | nil => exact le_rfl
    | cons j w ih =>
      rw [List.length_cons, pow_succ']
      cases j
      · exact mul_le_mul ht ih (pow_nonneg hs.le _) (hs.le.trans ht)
      · exact mul_le_mul hl ih (pow_nonneg hs.le _) (hs.le.trans hl)
  exact (pow_le_pow_of_le_one hs.le hs₁ hw).trans (h w)

theorem mixedWordWeight_append (lam tau : ℝ) (v w : List MixedLetter) :
    ω lam tau (v ++ w) = ω lam tau v * ω lam tau w := by
  induction v with
  | nil => simp [mixedWordWeight]
  | cons j v ih => cases j <;> simp only [List.cons_append, mixedWordWeight, ih, mul_assoc]

private theorem mixedWordWeight_splits (lam tau : ℝ) {w : List MixedLetter}
    {p : List MixedLetter × List MixedLetter} (hp : p ∈ graphWordSplits w) :
    ω lam tau p.1 * ω lam tau p.2 = ω lam tau w := by
  induction w generalizing p with
  | nil =>
    simp only [graphWordSplits, List.mem_singleton] at hp
    subst p
    exact one_mul 1
  | cons i w ih =>
    simp only [graphWordSplits, List.mem_append, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp <;> cases i <;>
      simp only [mixedWordWeight, ← ih hq] <;> ring

private theorem mem_splits_of_mem_tail {w : List MixedLetter}
    {p : List MixedLetter × List MixedLetter} (hp : p ∈ graphWordCoefficientSplits w) :
    p ∈ graphWordSplits w := by
  induction w generalizing p with
  | nil => simp [graphWordCoefficientSplits] at hp
  | cons i w ih =>
    simp only [graphWordCoefficientSplits, graphWordSplits, List.mem_append, List.mem_map] at hp ⊢
    exact hp.imp_right fun ⟨q, hq, he⟩ ↦ ⟨q, ih hq, he⟩

/-- Section 6.2, (6.9): weighted bounds at one point for the reference mass `A`, fluxes `S` and
reaction `R`. The last field is the size of the angular fluxes, of order `J`; the angular generators
have brackets of size `1 / J`. No bound is imposed on the undifferentiated torus fluxes. -/
structure OutgoingReferenceWordBounds (lam tau C J : ℝ) (l : ℕ) (A R : Jet Mat) (S : L → Jet Mat)
    (t : ℝ) (x : X) : Prop where
  mass : ∀ p, 0 < p.length → p.length ≤ l → ω lam tau p * ‖A p t x‖ ≤ C * tau
  flux : ∀ j p, 0 < p.length → p.length ≤ l → ω lam tau p * ‖S j p t x‖ ≤ C * lam
  reaction : ∀ p, p.length ≤ l → ω lam tau p * ‖R p t x‖ ≤ C
  rotation : ∀ j : Fin 3, J⁻¹ * ‖S (.inr j) [] t x‖ ≤ C

/-- Coefficient words along the solution minus those along the reference:
`D κ` through order `low` and `D N` through order `l`. -/
structure OutgoingCoefficientWordDifference (D κ N : ℝ) (low l : ℕ) (P Q : Jet Mat)
    (t : ℝ) (x : X) : Prop where
  low_le : ∀ p, p.length ≤ low → ‖P p t x - Q p t x‖ ≤ D * κ
  high_le : ∀ p, p.length ≤ l → ‖P p t x - Q p t x‖ ≤ D * N

section Tail

variable {lam tau C D κ N Y θ : ℝ} {low : ℕ} {A A₀ : Jet Mat} {u : Jet Vec}
  {w e : List MixedLetter} {t : ℝ} {x : X}

private theorem weighted_productTail_le (hl : 0 < lam) (ht : 0 < tau) (hl₁ : lam ≤ 1)
    (ht₁ : tau ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hN : 0 ≤ N)
    (hcount : w.length + 1 < 2 * (low + 1)) (he : e.length ≤ 1)
    (hA₀ : ∀ p, 0 < p.length → p.length ≤ w.length → ω lam tau p * ‖A₀ p t x‖ ≤ C * ω lam tau e)
    (hdiff : OutgoingCoefficientWordDifference D κ N low w.length A A₀ t x)
    (huY : ∀ p, p.length ≤ w.length → ω lam tau p * ‖u p t x‖ ≤ Y)
    (hul : ∀ p, p.length ≤ low → ‖u p t x‖ ≤ κ)
    (huh : ∀ p, p.length ≤ w.length → ‖u p t x‖ ≤ N) :
    ω lam tau w * ‖productTail A (fun p ↦ u (p ++ e)) w t x‖ ≤
      ((graphWordCoefficientSplits w).length : ℝ) * (6 * (C * Y + D * κ * N)) := by
  have hw := mixedWordWeight_pos hl ht w
  have hw₁ := mixedWordWeight_le_one hl ht hl₁ ht₁ w
  have hsum : ‖productTail A (fun p ↦ u (p ++ e)) w t x‖ ≤
      ((graphWordCoefficientSplits w).length : ℝ) *
        (6 * (C * Y + D * κ * N) / ω lam tau w) := by
    apply norm_listSum_le
    intro p hp
    have hh := graphWordCoefficientSplits_lengths hp
    have hs := coefficientSplit_order hp
    have hlen : (p.2 ++ e).length ≤ w.length := by rw [List.length_append]; omega
    have hω := mixedWordWeight_splits lam tau (mem_splits_of_mem_tail hp)
    have hω₂ := mixedWordWeight_append lam tau p.2 e
    refine (norm_mixed_mulVec_le _ _).trans ((le_div_iff₀ hw).mpr ?_)
    have hdir : ω lam tau w * (‖A₀ p.1 t x‖ * ‖u (p.2 ++ e) t x‖) ≤ C * Y := by
      calc
        _ = (ω lam tau p.1 * ‖A₀ p.1 t x‖) * (ω lam tau p.2 * ‖u (p.2 ++ e) t x‖) := by
          rw [← hω]; ring
        _ ≤ (C * ω lam tau e) * (ω lam tau p.2 * ‖u (p.2 ++ e) t x‖) :=
          mul_le_mul_of_nonneg_right (hA₀ _ (by omega) hh.1)
            (mul_nonneg (mixedWordWeight_pos hl ht _).le (norm_nonneg _))
        _ = C * (ω lam tau (p.2 ++ e) * ‖u (p.2 ++ e) t x‖) := by rw [hω₂]; ring
        _ ≤ C * Y := mul_le_mul_of_nonneg_left (huY _ hlen) hC
    have hquad : ‖A p.1 t x - A₀ p.1 t x‖ * ‖u (p.2 ++ e) t x‖ ≤ D * κ * N := by
      by_cases hs' : p.1.length ≤ low
      · exact mul_le_mul (hdiff.low_le _ hs') (huh _ hlen) (norm_nonneg _) (by positivity)
      · have h := mul_le_mul (hdiff.high_le _ hh.1)
          (hul (p.2 ++ e) (by rw [List.length_append]; omega)) (norm_nonneg _) (by positivity)
        exact h.trans_eq (by ring)
    have hquad' : ω lam tau w * (‖A p.1 t x - A₀ p.1 t x‖ * ‖u (p.2 ++ e) t x‖) ≤ D * κ * N :=
      (mul_le_of_le_one_left (by positivity) hw₁).trans hquad
    have hA : ‖A p.1 t x‖ ≤ ‖A₀ p.1 t x‖ + ‖A p.1 t x - A₀ p.1 t x‖ :=
      norm_le_norm_add_norm_sub' _ _
    calc
      6 * ‖A p.1 t x‖ * ‖u (p.2 ++ e) t x‖ * ω lam tau w ≤
          6 * (‖A₀ p.1 t x‖ + ‖A p.1 t x - A₀ p.1 t x‖) * ‖u (p.2 ++ e) t x‖ * ω lam tau w := by
        gcongr
      _ = 6 * (ω lam tau w * (‖A₀ p.1 t x‖ * ‖u (p.2 ++ e) t x‖) +
          ω lam tau w * (‖A p.1 t x - A₀ p.1 t x‖ * ‖u (p.2 ++ e) t x‖)) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ ω lam tau w * (((graphWordCoefficientSplits w).length : ℝ) *
        (6 * (C * Y + D * κ * N) / ω lam tau w)) := mul_le_mul_of_nonneg_left hsum hw.le
    _ = _ := by field_simp

end Tail

/-- Sum of the absolute structure constants with a fixed first generator, at
unit radius. It vanishes for the torus generators. -/
noncomputable def tangentialBracketSize (j : L) : ℝ := ∑ i : L, ∑ k : L, |βrot 1 j i k|

theorem tangentialBracketSize_nonneg (j : L) : 0 ≤ tangentialBracketSize j :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem tangentialBracketSize_inl (j : Fin 2) : tangentialBracketSize (.inl j) = 0 := by
  unfold tangentialBracketSize
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
    simp [shiftedAcousticTangentialBracket]

private theorem sum_abs_bracket_eq {J : ℝ} (hJ : 0 < J) (j : L) :
    (∑ i : L, ∑ k : L, |βrot J j i k|) = J⁻¹ * tangentialBracketSize j := by
  unfold tangentialBracketSize
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases j with j | j <;> rcases i with i | i <;> rcases k with k | k <;>
    simp [shiftedAcousticTangentialBracket, shiftedAcousticRotationBracket, abs_mul,
      abs_of_pos (inv_pos.mpr hJ)]

/-- The numerical constant of the weighted commutators through order `l`. -/
noncomputable def mixedCommutatorConstant (l : ℕ) : ℝ :=
  ∑ w ∈ graphWordsThrough MixedLetter l,
    ((2 + (Fintype.card L : ℝ)) * ((graphWordCoefficientSplits w).length : ℝ) * 6 +
      6 * (w.length : ℝ) * ∑ j : L, tangentialBracketSize j)

theorem mixedCommutatorConstant_nonneg (l : ℕ) : 0 ≤ mixedCommutatorConstant l := by
  have := fun j ↦ tangentialBracketSize_nonneg j
  exact Finset.sum_nonneg fun w _ ↦ add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ this j))

section Source

variable {lam tau C D κ N Y J : ℝ} {low l : ℕ} {A A₀ R R₀ : Jet Mat} {S S₀ : L → Jet Mat}
  {f u : Jet Vec} {w : List MixedLetter} {t : ℝ} {x : X}

/-- Section 6.2, Proposition 6.3: the weighted commuted source is the weighted source word plus a
term linear in the weighted words, with constant `mixedCommutatorConstant l * C`, a
word-order-dependent multiple of the reference constant `C`, and a term quadratic in the difference.
The parameter `ε` does not enter the numerical constant. -/
theorem weighted_mixedSource_le (hl : 0 < lam) (ht : 0 < tau) (hl₁ : lam ≤ 1) (ht₁ : tau ≤ 1)
    (hJ : 1 ≤ J) (hC : 0 ≤ C) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hN : 0 ≤ N) (hY : 0 ≤ Y)
    (hw : w.length ≤ l) (hcount : l + 1 < 2 * (low + 1))
    (href : OutgoingReferenceWordBounds lam tau C J l A₀ R₀ S₀ t x)
    (hA : OutgoingCoefficientWordDifference D κ N low l A A₀ t x)
    (hR : OutgoingCoefficientWordDifference D κ N low l R R₀ t x)
    (hS : ∀ j, OutgoingCoefficientWordDifference D κ N low l (S j) (S₀ j) t x)
    (huY : ∀ p, p.length ≤ l → ω lam tau p * ‖u p t x‖ ≤ Y)
    (hul : ∀ p, p.length ≤ low → ‖u p t x‖ ≤ κ)
    (huh : ∀ p, p.length ≤ l → ‖u p t x‖ ≤ N)
    (hr : ∀ M : ℝ, 0 ≤ M →
      (∀ q, q.length = w.length → ω lam tau q = ω lam tau w → ‖u q t x‖ ≤ M) →
      ∀ j, ‖u (some j :: w) t x - u (w ++ [some j]) t x‖ ≤
        (w.length : ℝ) * (J⁻¹ * tangentialBracketSize j) * M) :
    ω lam tau w * ‖mixedSource A R S f u w t x‖ ≤
      ω lam tau w * ‖f w t x‖ + mixedCommutatorConstant l * (C * Y + D * κ * N) := by
  have hω := mixedWordWeight_pos hl ht w
  have hω₁ := mixedWordWeight_le_one hl ht hl₁ ht₁ w
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hJi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
  have hJi₀ : 0 < J⁻¹ := inv_pos.mpr hJ₀
  set Z := C * Y + D * κ * N with hZ
  have hZ₀ : 0 ≤ Z := by positivity
  let T := ((graphWordCoefficientSplits w).length : ℝ) * (6 * Z)
  have hT : 0 ≤ T := by positivity
  have restrict {P Q : Jet Mat} (h : OutgoingCoefficientWordDifference D κ N low l P Q t x) :
      OutgoingCoefficientWordDifference D κ N low w.length P Q t x :=
    ⟨h.low_le, fun p hp ↦ h.high_le p (hp.trans hw)⟩
  have tail {P Q : Jet Mat} (h : OutgoingCoefficientWordDifference D κ N low l P Q t x)
      {e : List MixedLetter} (he : e.length ≤ 1)
      (h₀ : ∀ p, 0 < p.length → p.length ≤ w.length →
        ω lam tau p * ‖Q p t x‖ ≤ C * ω lam tau e) :
      ω lam tau w * ‖productTail P (fun p ↦ u (p ++ e)) w t x‖ ≤ T :=
    weighted_productTail_le hl ht hl₁ ht₁ hC hD hκ hN (by omega) he h₀ (restrict h)
      (fun p hp ↦ huY p (hp.trans hw)) hul (fun p hp ↦ huh p (hp.trans hw))
  have hRt : ω lam tau w * ‖productTail R u w t x‖ ≤ T := by
    have h := tail hR (e := []) (by simp) (fun p _ hp ↦ by
      simpa only [mixedWordWeight, mul_one] using href.reaction p (hp.trans hw))
    simpa only [List.append_nil] using h
  have hAt : ω lam tau w * ‖productTail A (fun p ↦ u (p ++ [none])) w t x‖ ≤ T :=
    tail hA (e := [none]) (by simp) (fun p hp₀ hp ↦ by
      simpa only [mixedWordWeight, mul_one] using href.mass p hp₀ (hp.trans hw))
  have hSt (j : L) : ω lam tau w * ‖productTail (S j) (fun p ↦ u (p ++ [some j])) w t x‖ ≤ T :=
    tail (hS j) (e := [some j]) (by simp) (fun p hp₀ hp ↦ by
      simpa only [mixedWordWeight, mul_one] using href.flux j p hp₀ (hp.trans hw))
  have hB (j : L) : ω lam tau w * ‖Matrix.of (S j [] t x) *ᵥ
      (u (some j :: w) t x - u (w ++ [some j]) t x)‖ ≤
      6 * (w.length : ℝ) * tangentialBracketSize j * Z := by
    let r := ‖u (some j :: w) t x - u (w ++ [some j]) t x‖
    let b := tangentialBracketSize j
    have hb : 0 ≤ b := tangentialBracketSize_nonneg j
    have hrY : ω lam tau w * r ≤ (w.length : ℝ) * (J⁻¹ * b) * Y := by
      have h := hr (Y / ω lam tau w) (by positivity) (fun q hq hqω ↦ by
        rw [le_div_iff₀ hω, mul_comm, ← hqω]
        exact huY q (hq.le.trans hw)) j
      calc
        _ ≤ ω lam tau w * ((w.length : ℝ) * (J⁻¹ * b) * (Y / ω lam tau w)) :=
          mul_le_mul_of_nonneg_left h hω.le
        _ = _ := by field_simp
    have hrN : r ≤ (w.length : ℝ) * (J⁻¹ * b) * N :=
      hr N hN (fun q hq _ ↦ huh q (hq.le.trans hw)) j
    have hS₀ : ‖S₀ j [] t x‖ * (J⁻¹ * b) ≤ C * b := by
      rcases j with j | j
      · simp only [b, tangentialBracketSize_inl, mul_zero, le_refl]
      · calc
          _ = (J⁻¹ * ‖S₀ (.inr j) [] t x‖) * b := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (href.rotation j) hb
    have hSd := (hS j).low_le [] (Nat.zero_le _)
    have hSn : ‖S j [] t x‖ ≤ ‖S₀ j [] t x‖ + D * κ :=
      (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl hSd)
    have hn : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    have h₁ : ‖S₀ j [] t x‖ * (ω lam tau w * r) ≤ (w.length : ℝ) * b * (C * Y) := by
      calc
        _ ≤ ‖S₀ j [] t x‖ * ((w.length : ℝ) * (J⁻¹ * b) * Y) :=
          mul_le_mul_of_nonneg_left hrY (norm_nonneg _)
        _ = (‖S₀ j [] t x‖ * (J⁻¹ * b)) * ((w.length : ℝ) * Y) := by ring
        _ ≤ (C * b) * ((w.length : ℝ) * Y) := mul_le_mul_of_nonneg_right hS₀ (by positivity)
        _ = _ := by ring
    have h₂ : D * κ * (ω lam tau w * r) ≤ (w.length : ℝ) * b * (D * κ * N) := by
      have hr' : ω lam tau w * r ≤ (w.length : ℝ) * b * N := by
        refine (mul_le_of_le_one_left (norm_nonneg _) hω₁).trans (hrN.trans ?_)
        have : J⁻¹ * b ≤ b := mul_le_of_le_one_left hb hJi
        gcongr
      calc
        _ ≤ D * κ * ((w.length : ℝ) * b * N) := mul_le_mul_of_nonneg_left hr' (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ω lam tau w * (6 * ‖S j [] t x‖ * r) :=
        mul_le_mul_of_nonneg_left (norm_mixed_mulVec_le _ _) hω.le
      _ ≤ ω lam tau w * (6 * (‖S₀ j [] t x‖ + D * κ) * r) := by gcongr
      _ = 6 * (‖S₀ j [] t x‖ * (ω lam tau w * r) + D * κ * (ω lam tau w * r)) := by ring
      _ ≤ 6 * ((w.length : ℝ) * b * (C * Y) + (w.length : ℝ) * b * (D * κ * N)) := by gcongr
      _ = _ := by rw [hZ]; ring
  have hsumS : ω lam tau w * ‖∑ j, productTail (S j) (fun p ↦ u (p ++ [some j])) w t x‖ ≤
      (Fintype.card L : ℝ) * T := by
    calc
      _ ≤ ω lam tau w * ∑ j, ‖productTail (S j) (fun p ↦ u (p ++ [some j])) w t x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hω.le
      _ = ∑ j, ω lam tau w * ‖productTail (S j) (fun p ↦ u (p ++ [some j])) w t x‖ :=
        Finset.mul_sum ..
      _ ≤ ∑ _j : L, T := Finset.sum_le_sum fun j _ ↦ hSt j
      _ = _ := by simp
  have hsumB : ω lam tau w * ‖∑ j, Matrix.of (S j [] t x) *ᵥ
      (u (some j :: w) t x - u (w ++ [some j]) t x)‖ ≤
      6 * (w.length : ℝ) * (∑ j : L, tangentialBracketSize j) * Z := by
    calc
      _ ≤ ω lam tau w * ∑ j, ‖Matrix.of (S j [] t x) *ᵥ
          (u (some j :: w) t x - u (w ++ [some j]) t x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hω.le
      _ = ∑ j, ω lam tau w * ‖Matrix.of (S j [] t x) *ᵥ
          (u (some j :: w) t x - u (w ++ [some j]) t x)‖ := Finset.mul_sum ..
      _ ≤ ∑ j : L, 6 * (w.length : ℝ) * tangentialBracketSize j * Z :=
        Finset.sum_le_sum fun j _ ↦ hB j
      _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]
  have hconst : (2 + (Fintype.card L : ℝ)) * ((graphWordCoefficientSplits w).length : ℝ) * 6 +
      6 * (w.length : ℝ) * ∑ j : L, tangentialBracketSize j ≤ mixedCommutatorConstant l :=
    Finset.single_le_sum (f := fun w : List MixedLetter ↦
      (2 + (Fintype.card L : ℝ)) * ((graphWordCoefficientSplits w).length : ℝ) * 6 +
        6 * (w.length : ℝ) * ∑ j : L, tangentialBracketSize j)
      (fun w _ ↦ add_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ tangentialBracketSize_nonneg j)))
      (mem_graphWordsThrough.mpr hw)
  have htri : ‖mixedSource A R S f u w t x‖ ≤ ‖f w t x‖ + ‖productTail R u w t x‖ +
      ‖productTail A (fun p ↦ u (p ++ [none])) w t x‖ +
      ‖∑ j, productTail (S j) (fun p ↦ u (p ++ [some j])) w t x‖ +
      ‖∑ j, Matrix.of (S j [] t x) *ᵥ (u (some j :: w) t x - u (w ++ [some j]) t x)‖ := by
    unfold finiteAcousticMixedSource
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have htri' := mul_le_mul_of_nonneg_left htri hω.le
  have hfin := mul_le_mul_of_nonneg_right hconst hZ₀
  dsimp only [T] at hRt hAt hsumS
  linarith only [htri', hRt, hAt, hsumS, hsumB, hfin]

end Source

end NLW
