module

public import NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FiniteTrialCoefficientJets
import Mathlib.Analysis.Calculus.MeanValue

/-! # Differences of mixed coefficient jets with explicit constants

Section 6.2, Proposition 6.3. The coefficients along the solution differ from the coefficients along
the reference by terms that are linear in the words of the difference, with at most one long word in
each product. The constant is an explicit power of the bounds for the reference words times a bound
for the derivatives of the coefficient function, so it does not depend on a compact set.
-/

public section

namespace NLW

open Set
open scoped ContDiff

local notation "X" => OuterTorus × UnitSphere
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet

private theorem prod_difference_le {n m : ℕ} (hn : n ≤ m) {P N : ℝ} (hP : 1 ≤ P) (hN : 0 ≤ N)
    {d v : Fin n → ℝ} (hd : ∀ j, 0 ≤ d j) (hv : ∀ j, 0 ≤ v j) (short : Fin n → Prop)
    (i : Fin n) (hdN : d i ≤ N) (hd₁ : short i → d i ≤ 1) (hvN : ∀ j, v j ≤ P + N)
    (hv₁ : ∀ j, short j → v j ≤ P + 1) (hone : ∀ j k, ¬ short j → ¬ short k → j = k) :
    (∏ j, if j = i then d i else v j) ≤ (P + 1) ^ m * N := by
  classical
  have hP₁ : 1 ≤ P + 1 := by linarith only [hP]
  have hP₀ : 0 ≤ P + 1 := zero_le_one.trans hP₁
  have hpow (s : Finset (Fin n)) (hs : ∀ j ∈ s, j ≠ i ∧ short j) {r : ℕ} (hr : s.card ≤ r) :
      (∏ j ∈ s, if j = i then d i else v j) ≤ (P + 1) ^ r := by
    calc
      _ ≤ ∏ _j ∈ s, (P + 1) := Finset.prod_le_prod₀
          (fun j _ ↦ by split_ifs; exacts [hd i, hv j])
          (fun j hj ↦ by rw [ite_eq_right (hs j hj).1]; exact hv₁ j (hs j hj).2)
      _ = (P + 1) ^ s.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ hP₁ hr
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hprod (s : Finset (Fin n)) : 0 ≤ ∏ j ∈ s, if j = i then d i else v j :=
    Finset.prod_nonneg fun j _ ↦ by split_ifs; exacts [hd i, hv j]
  by_cases hall : ∀ j, j ≠ i → short j
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, mul_comm]
    exact mul_le_mul (hpow _ (fun j hj ↦ ⟨Finset.ne_of_mem_erase hj,
      hall j (Finset.ne_of_mem_erase hj)⟩)
      ((Finset.card_le_card (Finset.erase_subset _ _)).trans (hcard.le.trans hn)))
      hdN (hd i) (pow_nonneg hP₀ _)
  · obtain ⟨q, hq⟩ := not_forall.mp hall
    obtain ⟨hqi, hqs⟩ := Classical.not_imp.mp hq
    have his : short i := by
      by_contra h
      exact hqi (hone q i hqs h)
    have hi : i ∈ (Finset.univ : Finset (Fin n)).erase q :=
      Finset.mem_erase.mpr ⟨Ne.symm hqi, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q), ite_eq_right hqi,
      ← Finset.mul_prod_erase _ _ hi, ite_eq_left rfl, ← mul_assoc]
    have hc₁ := Finset.card_erase_add_one (Finset.mem_univ q)
    have hc₂ := Finset.card_erase_add_one hi
    have hrest := hpow (((Finset.univ : Finset (Fin n)).erase q).erase i) (fun j hj ↦ by
      have hj' := Finset.mem_erase.mp hj
      refine ⟨hj'.1, ?_⟩
      by_contra h
      exact Finset.ne_of_mem_erase hj'.2 (hone j q h hqs)) (r := m - 1) (by omega)
    have hfirst : v q * d i ≤ (P + 1) * N := by
      have h₁ : v q * d i ≤ (P + N) * d i := mul_le_mul_of_nonneg_right (hvN q) (hd i)
      have h₂ : P * d i ≤ P * N := mul_le_mul_of_nonneg_left hdN (zero_le_one.trans hP)
      have h₃ : N * d i ≤ N * 1 := mul_le_mul_of_nonneg_left (hd₁ his) hN
      linarith only [h₁, h₂, h₃]
    calc
      _ ≤ ((P + 1) * N) * (P + 1) ^ (m - 1) := mul_le_mul hfirst hrest (hprod _)
        (mul_nonneg hP₀ hN)
      _ = (P + 1) ^ (m - 1 + 1) * N := by rw [pow_succ]; ring
      _ = _ := by rw [show m - 1 + 1 = m by omega]

variable {E F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

private theorem norm_mixedChainTerm_sub_le {f : E → F'} {u v : Jet E} {D P N : ℝ}
    (hD : 0 ≤ D) (hP : 1 ≤ P) (hN : 0 ≤ N) {low m : ℕ} (hcount : m < 2 * (low + 1))
    {p : MixedChainTerm} (hp : p.order ≤ m) (hpos : ∀ i, 0 < (p.word i).length)
    {t : ℝ} {x : X} (hd : ‖iteratedFDeriv ℝ p.arity f (u [] t x)‖ ≤ D)
    (hdd : ‖iteratedFDeriv ℝ p.arity f (u [] t x) -
      iteratedFDeriv ℝ p.arity f (v [] t x)‖ ≤ D * N)
    (hv : ∀ i, ‖v (p.word i) t x‖ ≤ P)
    (hlo : ∀ i, (p.word i).length ≤ low → ‖u (p.word i) t x - v (p.word i) t x‖ ≤ 1)
    (hhi : ∀ i, ‖u (p.word i) t x - v (p.word i) t x‖ ≤ N) :
    ‖p.eval f u t x - p.eval f v t x‖ ≤ (m + 1) * (D * (P + 1) ^ m * N) := by
  classical
  have har : p.arity ≤ m := (show p.arity ≤ p.order by
    simpa [MixedChainTerm.order] using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin p.arity ↦ (1 : ℕ)) fun i _ ↦ hpos i)).trans hp
  have hP₁ : 1 ≤ P + 1 := by linarith only [hP]
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  let U (i : Fin p.arity) := u (p.word i) t x
  let W (i : Fin p.arity) := v (p.word i) t x
  have hU (i : Fin p.arity) {r : ℝ} (h : ‖U i - W i‖ ≤ r) : max ‖U i‖ ‖W i‖ ≤ P + r := by
    have hr : 0 ≤ r := (norm_nonneg _).trans h
    have h' := norm_le_norm_add_norm_sub' (U i) (W i)
    exact max_le (by linarith only [h, h', hv i]) (by linarith only [hr, hv i])
  have hsplit : p.eval f u t x - p.eval f v t x =
      (iteratedFDeriv ℝ p.arity f (u [] t x) U - iteratedFDeriv ℝ p.arity f (u [] t x) W) +
      (iteratedFDeriv ℝ p.arity f (u [] t x) - iteratedFDeriv ℝ p.arity f (v [] t x)) W := by
    change iteratedFDeriv ℝ p.arity f (u [] t x) U - iteratedFDeriv ℝ p.arity f (v [] t x) W = _
    rw [sub_apply]
    abel
  have hterm (i : Fin p.arity) :
      (∏ j, if j = i then ‖U i - W i‖ else max ‖U j‖ ‖W j‖) ≤ (P + 1) ^ m * N :=
    prod_difference_le (d := fun j ↦ ‖U j - W j‖) (v := fun j ↦ max ‖U j‖ ‖W j‖) har hP hN
      (fun j ↦ norm_nonneg _) (fun j ↦ (norm_nonneg _).trans (le_max_left _ _))
      (fun j ↦ (p.word j).length ≤ low) i (hhi i) (hlo i) (fun j ↦ hU j (hhi j))
      (fun j hj ↦ hU j (hlo j hj)) (fun j k hj hk ↦ by
        by_contra hjk
        have hs := Finset.sum_erase_add Finset.univ (fun k ↦ (p.word k).length) (Finset.mem_univ j)
        have hk' := Finset.single_le_sum (f := fun k ↦ (p.word k).length)
          (fun k _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)
        change _ + _ = p.order at hs
        omega)
  have h₁ : ‖iteratedFDeriv ℝ p.arity f (u [] t x) U - iteratedFDeriv ℝ p.arity f (u [] t x) W‖ ≤
      D * (m * ((P + 1) ^ m * N)) := by
    refine (ContinuousMultilinearMap.norm_image_sub_le' _ U W).trans
      (mul_le_mul hd ?_ (Finset.sum_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ by
        split_ifs; exacts [norm_nonneg _, (norm_nonneg _).trans (le_max_left _ _)]) hD)
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast har) (by positivity)
  have h₂ : ‖(iteratedFDeriv ℝ p.arity f (u [] t x) - iteratedFDeriv ℝ p.arity f (v [] t x)) W‖ ≤
      D * N * (P + 1) ^ m := by
    refine (ContinuousMultilinearMap.le_opNorm _ W).trans
      (mul_le_mul hdd ?_ (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) (by positivity))
    calc
      _ ≤ ∏ _i : Fin p.arity, (P + 1) := Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
        fun i _ ↦ (hv i).trans (by linarith only)
      _ = (P + 1) ^ p.arity := by simp
      _ ≤ _ := pow_le_pow_right₀ hP₁ har
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The number of terms in the chain rules through a given order. -/
noncomputable def mixedCompositionCount (m : ℕ) : ℝ :=
  ∑ w ∈ graphWordsThrough MixedLetter m, ((mixedChainTerms w).length : ℝ)

theorem mixedCompositionCount_nonneg (m : ℕ) : 0 ≤ mixedCompositionCount m :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem mixedChainTerms_length_le {m : ℕ} {w : List MixedLetter} (hw : w.length ≤ m) :
    ((mixedChainTerms w).length : ℝ) ≤ mixedCompositionCount m :=
  Finset.single_le_sum (f := fun q ↦ ((mixedChainTerms q).length : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (mem_graphWordsThrough.mpr hw)

/-- Section 6.2, Proposition 6.3: the mixed coefficient jets along two point functions differ
linearly in the words of their difference. Only the derivatives of the coefficient function at the
two points enter, and at most one factor in each product has more than `low` letters. -/
theorem norm_finiteAcousticCompositionJet_sub_le {f : E → F'} {u v : Jet E} {D P N : ℝ}
    (hD : 0 ≤ D) (hP : 1 ≤ P) (hN : 0 ≤ N) {low m : ℕ} (hcount : m < 2 * (low + 1))
    {t : ℝ} {x : X}
    (hd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (u [] t x)‖ ≤ D)
    (hdd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (u [] t x) - iteratedFDeriv ℝ i f (v [] t x)‖ ≤ D * N)
    (hv : ∀ p, p.length ≤ m → ‖v p t x‖ ≤ P)
    (hlo : ∀ p, p.length ≤ low → ‖u p t x - v p t x‖ ≤ 1)
    (hhi : ∀ p, p.length ≤ m → ‖u p t x - v p t x‖ ≤ N)
    (w : List MixedLetter) (hw : w.length ≤ m) :
    ‖finiteAcousticCompositionJet f u w t x - finiteAcousticCompositionJet f v w t x‖ ≤
      mixedCompositionCount m * ((m + 1) * (D * (P + 1) ^ m * N)) := by
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have he : finiteAcousticCompositionJet f u w t x - finiteAcousticCompositionJet f v w t x =
      ((mixedChainTerms w).map fun p ↦ p.eval f u t x - p.eval f v t x).sum := by
    unfold finiteAcousticCompositionJet
    induction mixedChainTerms w with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      abel
  rw [he]
  refine (norm_listSum_le (mixedChainTerms w) (fun p ↦ p.eval f u t x - p.eval f v t x)
    (A := (m + 1) * (D * (P + 1) ^ m * N)) ?_).trans
    (mul_le_mul_of_nonneg_right (mixedChainTerms_length_le hw) (by positivity))
  intro p hp
  obtain ⟨ho, hpos⟩ := mixedChainTerm_order w hp
  have hlen (i : Fin p.arity) : (p.word i).length ≤ m := by
    apply le_trans _ (ho ▸ hw)
    exact Finset.single_le_sum (fun q _ ↦ Nat.zero_le (p.word q).length) (Finset.mem_univ i)
  have har : p.arity ≤ m := by
    apply le_trans _ (ho ▸ hw)
    simpa [MixedChainTerm.order] using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin p.arity ↦ (1 : ℕ)) fun i _ ↦ hpos i)
  exact norm_mixedChainTerm_sub_le hD hP hN hcount (ho ▸ hw) hpos (hd _ har) (hdd _ har)
    (fun i ↦ hv _ (hlen i)) (fun i hi ↦ hlo _ hi) (fun i ↦ hhi _ (hlen i))

/-- The order of a mixed word in which a time letter counts twice. The equation
trades one time letter for one tangential letter, so it lowers this order. -/
@[expose] def mixedParabolicOrder : List MixedLetter → ℕ
  | [] => 0
  | none :: w => mixedParabolicOrder w + 2
  | some _ :: w => mixedParabolicOrder w + 1

private theorem mixedParabolicOrder_cons (j : MixedLetter) (w : List MixedLetter) :
    mixedParabolicOrder (j :: w) = mixedParabolicOrder w + mixedParabolicOrder [j] := by
  cases j <;> rfl

theorem length_le_mixedParabolicOrder (w : List MixedLetter) :
    w.length ≤ mixedParabolicOrder w := by
  induction w with
  | nil => exact le_rfl
  | cons j w ih => cases j <;> simp only [List.length_cons, mixedParabolicOrder] <;> omega

theorem mixedParabolicOrder_le (w : List MixedLetter) :
    mixedParabolicOrder w ≤ 2 * w.length := by
  induction w with
  | nil => exact le_rfl
  | cons j w ih => cases j <;> simp only [List.length_cons, mixedParabolicOrder] <;> omega

theorem mixedParabolicOrder_append (v w : List MixedLetter) :
    mixedParabolicOrder (v ++ w) = mixedParabolicOrder v + mixedParabolicOrder w := by
  induction v with
  | nil => simp [mixedParabolicOrder]
  | cons j v ih =>
    rw [List.cons_append, mixedParabolicOrder_cons, ih, mixedParabolicOrder_cons j v]
    omega

private theorem mixedChainTerm_parabolicOrder (w : List MixedLetter) {t : MixedChainTerm}
    (ht : t ∈ mixedChainTerms w) :
    ∑ i, mixedParabolicOrder (t.word i) = mixedParabolicOrder w := by
  classical
  induction w generalizing t with
  | nil =>
    simp only [mixedChainTerms, List.mem_singleton] at ht
    subst t
    exact Finset.sum_of_isEmpty _
  | cons j w ih =>
    simp only [mixedChainTerms, List.mem_flatMap, List.mem_cons, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and] at ht
    obtain ⟨r, hr, rfl | ⟨i, rfl⟩⟩ := ht
    · have h := ih hr
      change (∑ i : Fin (r.arity + 1), mixedParabolicOrder
        (Fin.cons (α := fun _ ↦ List MixedLetter) [j] r.word i)) = _
      rw [Fin.sum_univ_succ, mixedParabolicOrder_cons, ← h]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact add_comm _ _
    · have h := ih hr
      change (∑ k : Fin r.arity, mixedParabolicOrder
        (Function.update r.word i (j :: r.word i) k)) = _
      rw [mixedParabolicOrder_cons, ← h, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add Finset.univ (fun k ↦ mixedParabolicOrder (r.word k))
          (Finset.mem_univ i), Function.update_self, mixedParabolicOrder_cons]
      have hrest : ∑ k ∈ Finset.univ.erase i, mixedParabolicOrder
          (Function.update r.word i (j :: r.word i) k) =
          ∑ k ∈ Finset.univ.erase i, mixedParabolicOrder (r.word k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]
      omega

/-- The composition jet at a word uses only argument words of at most the
same parabolic order. -/
theorem finiteAcousticCompositionJet_congr {f : E → F'} {u v : Jet E} {t : ℝ} {x : X}
    (w : List MixedLetter)
    (h : ∀ p, mixedParabolicOrder p ≤ mixedParabolicOrder w → u p t x = v p t x) :
    finiteAcousticCompositionJet f u w t x = finiteAcousticCompositionJet f v w t x := by
  unfold finiteAcousticCompositionJet
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  have hs := mixedChainTerm_parabolicOrder w hp
  have hw (i : Fin p.arity) : u (p.word i) t x = v (p.word i) t x :=
    h _ (hs ▸ Finset.single_le_sum (f := fun i ↦ mixedParabolicOrder (p.word i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  unfold MixedChainTerm.eval
  rw [h [] (Nat.zero_le _), funext hw]

/-- Derivatives of a smooth function at the two ends of a segment differ by
at most the next derivative bound times the distance. -/
theorem norm_iteratedFDeriv_sub_le_of_segment {f : E → F'} {p q : E} {D : ℝ} (i : ℕ)
    (hf : ∀ z ∈ segment ℝ p q, ContDiffAt ℝ ∞ f z)
    (hD : ∀ z ∈ segment ℝ p q, ‖iteratedFDeriv ℝ (i + 1) f z‖ ≤ D) :
    ‖iteratedFDeriv ℝ i f q - iteratedFDeriv ℝ i f p‖ ≤ D * ‖q - p‖ := by
  refine (convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun z ↦ fderiv ℝ (iteratedFDeriv ℝ i f) z) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  · exact (((hf z hz).iteratedFDeriv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  · rw [norm_fderiv_iteratedFDeriv]
    exact hD z hz

end NLW
