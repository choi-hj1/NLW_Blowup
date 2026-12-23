module

public import NLW.Acoustic.SeedInnerMap
import all NLW.Acoustic.SeedInnerMap
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The size of the change of the normalization

Sections 4.2 and 4.4. For `0 < ε ≤ 1` the linear changes between the outgoing system and that of the
transition cost at most fixed powers of `ε⁻¹`: at most `ε⁻²` for the coefficients and for the
background, and at most `ε⁻³` for the inverse change of the background. The factors of the fluxes
are at most one, and those of the reaction are at most the quotients of the weights of the
potential. -/

public section

open Matrix Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Coef" => Mat × (Letter → Mat) × Mat × Vec

variable {ε : ℝ}

theorem abs_seedInnerEntry_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (i j : Fin 6) :
    |seedInnerEntry ε i j| ≤ (ε ^ 2)⁻¹ := by
  have h : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hε 2)).mpr (pow_le_one₀ hε.le hε₁)
  unfold seedInnerEntry
  split_ifs
  · exact (abs_of_pos (by positivity)).le
  · rw [abs_one]
    exact h

theorem abs_seedInnerRow_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (i : Fin 6) : |seedInnerRow ε i| ≤ (ε ^ 2)⁻¹ := by
  unfold seedInnerRow
  split_ifs
  · rw [abs_neg, abs_of_pos (by positivity)]
  · rw [abs_neg, abs_of_pos (by positivity)]
    exact inv_anti₀ (pow_pos hε 2) ((pow_le_of_le_one hε.le hε₁ two_ne_zero))

/-- The factors of the reaction are at most the quotients of the weights of the potential. -/
theorem abs_seedInnerFactor_le_weight (hε : 0 < ε) (hε₁ : ε ≤ 1) (i j : Fin 6) :
    |seedInnerFactor ε i j| ≤ outgoingPotentialWeight ε i * (outgoingPotentialWeight ε j)⁻¹ := by
  have h₂ : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε₁ two_ne_zero
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have e₁ : ε⁻¹ * ε ^ 3 = ε ^ 2 := by field_simp
  have e₂ : (ε ^ 2)⁻¹ * ε ^ 3 = ε := by field_simp
  have e₃ : ε⁻¹ * ε ^ 2 = ε := by field_simp
  have e₄ : (ε ^ 2)⁻¹ * ε ^ 2 = 1 := by field_simp
  have hs : |seedInnerFactor ε i j| =
      (if i = 1 then (ε ^ 2)⁻¹ else ε⁻¹) * (if j = 1 then ε ^ 2 else ε ^ 3) := by
    unfold seedInnerFactor seedInnerRow outerExactRowFactor
    rw [abs_mul]
    split_ifs <;> rw [abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  rw [hs]
  unfold outgoingPotentialWeight
  by_cases hi₀ : i = 0
  · subst hi₀
    by_cases hj₀ : j = 0
    · subst hj₀
      simp only [Fin.reduceEq, ite_false, ite_true, mul_inv_cancel₀ hε.ne', e₁]
      linarith only [h₂, hε₁]
    · by_cases hj₁ : j = 1
      · simp only [Fin.reduceEq, ite_false, ite_true, hj₁, inv_one, mul_one, e₃]
        exact le_rfl
      · simp only [Fin.reduceEq, ite_false, ite_true, hj₀, hj₁, inv_one, mul_one, e₁]
        exact h₂
  · by_cases hi₁ : i = 1
    · subst hi₁
      by_cases hj₀ : j = 0
      · subst hj₀
        simp only [Fin.reduceEq, ite_false, ite_true, one_mul, e₂]
        linarith only [hi, hε₁]
      · by_cases hj₁ : j = 1
        · simp only [Fin.reduceEq, ite_false, ite_true, hj₁, inv_one, mul_one, e₄]
          exact le_rfl
        · simp only [Fin.reduceEq, ite_false, ite_true, hj₀, hj₁, inv_one, mul_one, e₂]
          exact hε₁
    · by_cases hj₀ : j = 0
      · subst hj₀
        simp only [Fin.reduceEq, hi₀, hi₁, ite_false, ite_true, one_mul, e₁]
        linarith only [hi, hε₁, h₂]
      · by_cases hj₁ : j = 1
        · simp only [Fin.reduceEq, hi₀, hi₁, ite_false, ite_true, hj₁, inv_one, mul_one, e₃]
          exact hε₁
        · simp only [hi₀, hi₁, ite_false, hj₀, hj₁, inv_one, mul_one, e₁]
          linarith only [h₂, hε₁]

theorem abs_seedInnerFactor_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (i j : Fin 6) : |seedInnerFactor ε i j| ≤ 1 := by
  have h₂ : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have e₁ : ε⁻¹ * ε ^ 3 = ε ^ 2 := by field_simp
  have e₂ : (ε ^ 2)⁻¹ * ε ^ 3 = ε := by field_simp
  have e₃ : ε⁻¹ * ε ^ 2 = ε := by field_simp
  have e₄ : (ε ^ 2)⁻¹ * ε ^ 2 = 1 := by field_simp
  unfold seedInnerFactor seedInnerRow outerExactRowFactor
  rw [abs_mul]
  split_ifs <;> rw [abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  · rw [e₄]
  · rwa [e₂]
  · rwa [e₃]
  · rwa [e₁]

/-- The map of the coefficients has norm at most `ε⁻²`. -/
theorem norm_seedInnerCoefMap_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (X : Coef) :
    ‖seedInnerCoefMap ε X‖ ≤ (ε ^ 2)⁻¹ * ‖X‖ := by
  have hi : 0 ≤ (ε ^ 2)⁻¹ := by positivity
  have h₁ : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hε 2)).mpr (pow_le_one₀ hε.le hε₁)
  have hX : 0 ≤ (ε ^ 2)⁻¹ * ‖X‖ := mul_nonneg hi (norm_nonneg _)
  have hf (Y : Mat) (hY : ‖Y‖ ≤ ‖X‖) : ‖seedInnerEntrywise (seedInnerFactor ε) Y‖ ≤ (ε ^ 2)⁻¹ * ‖X‖ :=
    (norm_seedInnerEntrywise_le zero_le_one (abs_seedInnerFactor_le hε hε₁) Y).trans
      (mul_le_mul h₁ hY (norm_nonneg _) hi)
  have k₁ : ‖X.2‖ ≤ ‖X‖ := norm_snd_le X
  have k₂ : ‖X.2.2‖ ≤ ‖X‖ := (norm_snd_le X.2).trans k₁
  rw [seedInnerCoefMap_apply]
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩
  · exact (norm_seedInnerEntrywise_le hi (abs_seedInnerEntry_le hε hε₁) X.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le X) hi)
  · exact (pi_norm_le_iff_of_nonneg hX).mpr fun l ↦
      hf _ ((norm_le_pi_norm X.2.1 l).trans ((norm_fst_le X.2).trans k₁))
  · exact hf _ ((norm_fst_le X.2.2).trans k₂)
  · refine (pi_norm_le_iff_of_nonneg hX).mpr fun i ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (abs_seedInnerRow_le hε hε₁ i) ((norm_le_pi_norm X.2.2.2 i).trans
      ((norm_snd_le X.2.2).trans k₂)) (norm_nonneg _) hi

/-- The background of the transition is at most `ε⁻²` times that of the outgoing system. -/
theorem norm_seedInnerBackground_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (b : Bg) :
    ‖seedInnerBackground ε b‖ ≤ (ε ^ 2)⁻¹ * ‖b‖ := by
  have hi : 0 ≤ (ε ^ 2)⁻¹ := by positivity
  have h₁ : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hε 2)).mpr (pow_le_one₀ hε.le hε₁)
  have hb : ‖b‖ ≤ (ε ^ 2)⁻¹ * ‖b‖ := le_mul_of_one_le_left (norm_nonneg _) h₁
  have hX : 0 ≤ (ε ^ 2)⁻¹ * ‖b‖ := mul_nonneg hi (norm_nonneg _)
  have k₁ : ‖b.1‖ ≤ ‖b‖ := norm_fst_le b
  have k₂ : ‖b.1.2‖ ≤ ‖b‖ := (norm_snd_le b.1).trans k₁
  have k₃ : ‖b.1.2.1‖ ≤ ‖b‖ := (norm_fst_le b.1.2).trans k₂
  have k₄ : ‖b.1.2.2‖ ≤ ‖b‖ := (norm_snd_le b.1.2).trans k₂
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨((norm_fst_le b.1).trans k₁).trans hb,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, ?_⟩, norm_prod_le_iff.mpr ⟨?_,
      ((norm_snd_le b.1.2.2).trans k₄).trans hb⟩⟩⟩, (norm_snd_le b).trans hb⟩
  · change ‖ε • b.1.2.1.1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul (hε₁.trans h₁) ((norm_fst_le b.1.2.1).trans k₃) (norm_nonneg _) hi
  · change ‖ε ^ 3 * b.1.2.1.2‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul ((pow_le_one₀ hε.le hε₁).trans h₁) ((norm_snd_le b.1.2.1).trans k₃) (norm_nonneg _) hi
  · refine (pi_norm_le_iff_of_nonneg hX).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hX).mpr fun j ↦
      (pi_norm_le_iff_of_nonneg hX).mpr fun a ↦ ?_
    change ‖seedInnerColumn ε a * b.1.2.2.1 i j a‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul ?_ ((((norm_le_pi_norm (b.1.2.2.1 i j) a).trans (norm_le_pi_norm (b.1.2.2.1 i) j)).trans
      (norm_le_pi_norm b.1.2.2.1 i)).trans ((norm_fst_le b.1.2.2).trans k₄)) (norm_nonneg _) hi
    refine Fin.cases ?_ (fun a ↦ ?_) a
    · exact (Real.norm_of_nonneg hi).le
    · change ‖(1 : ℝ)‖ ≤ _
      rwa [norm_one]

/-- The inverse change of the background has norm at most `ε⁻³`. -/
theorem norm_seedInnerUndo_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (b : Bg) :
    ‖seedInnerUndo ε b‖ ≤ (ε ^ 3)⁻¹ * ‖b‖ := by
  have hi : 0 ≤ (ε ^ 3)⁻¹ := by positivity
  have h₁ : 1 ≤ (ε ^ 3)⁻¹ := (one_le_inv₀ (pow_pos hε 3)).mpr (pow_le_one₀ hε.le hε₁)
  have hb : ‖b‖ ≤ (ε ^ 3)⁻¹ * ‖b‖ := le_mul_of_one_le_left (norm_nonneg _) h₁
  have hX : 0 ≤ (ε ^ 3)⁻¹ * ‖b‖ := mul_nonneg hi (norm_nonneg _)
  have k₁ : ‖b.1‖ ≤ ‖b‖ := norm_fst_le b
  have k₂ : ‖b.1.2‖ ≤ ‖b‖ := (norm_snd_le b.1).trans k₁
  have k₃ : ‖b.1.2.1‖ ≤ ‖b‖ := (norm_fst_le b.1.2).trans k₂
  have k₄ : ‖b.1.2.2‖ ≤ ‖b‖ := (norm_snd_le b.1.2).trans k₂
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨((norm_fst_le b.1).trans k₁).trans hb,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, ?_⟩, norm_prod_le_iff.mpr ⟨?_,
      ((norm_snd_le b.1.2.2).trans k₄).trans hb⟩⟩⟩, (norm_snd_le b).trans hb⟩
  · change ‖ε⁻¹ • b.1.2.1.1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    refine mul_le_mul ?_ ((norm_fst_le b.1.2.1).trans k₃) (norm_nonneg _) hi
    exact inv_anti₀ (pow_pos hε 3) (pow_le_of_le_one hε.le hε₁ three_ne_zero)
  · change ‖(ε ^ 3)⁻¹ * b.1.2.1.2‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hi]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le b.1.2.1).trans k₃) hi
  · refine (pi_norm_le_iff_of_nonneg hX).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hX).mpr fun j ↦
      (pi_norm_le_iff_of_nonneg hX).mpr fun a ↦ ?_
    change ‖(seedInnerColumn ε a)⁻¹ * b.1.2.2.1 i j a‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul ?_ ((((norm_le_pi_norm (b.1.2.2.1 i j) a).trans (norm_le_pi_norm (b.1.2.2.1 i) j)).trans
      (norm_le_pi_norm b.1.2.2.1 i)).trans ((norm_fst_le b.1.2.2).trans k₄)) (norm_nonneg _) hi
    refine Fin.cases ?_ (fun a ↦ ?_) a
    · change ‖((ε ^ 2)⁻¹)⁻¹‖ ≤ _
      rw [inv_inv, Real.norm_of_nonneg (by positivity)]
      exact (pow_le_one₀ hε.le hε₁).trans h₁
    · change ‖(1 : ℝ)⁻¹‖ ≤ _
      rwa [inv_one, norm_one]

theorem norm_seedInnerPointEquiv_le (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖(seedInnerPointEquiv hε.ne' : FiniteAcousticPoint →L[ℝ] FiniteAcousticPoint)‖ ≤ (ε ^ 3)⁻¹ := by
  have hi : 0 ≤ (ε ^ 3)⁻¹ := by positivity
  have h₁ : 1 ≤ (ε ^ 3)⁻¹ := (one_le_inv₀ (pow_pos hε 3)).mpr (pow_le_one₀ hε.le hε₁)
  refine ContinuousLinearMap.opNorm_le_bound _ hi fun p ↦ ?_
  change ‖(seedInnerUndo ε p.1, outerExactRowMap ε p.2)‖ ≤ _
  refine norm_prod_le_iff.mpr ⟨(norm_seedInnerUndo_le hε hε₁ p.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le p) hi), ?_⟩
  refine ((outerExactRowMap ε).le_opNorm p.2).trans ?_
  exact mul_le_mul ((norm_outerExactRowMap_le hε.le hε₁).trans h₁) (norm_snd_le p) (norm_nonneg _) hi

/-- The derivatives of a function after linear changes on both sides. -/
private theorem iteratedFDeriv_comp_le {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (S : F →L[ℝ] F') (T : E' ≃L[ℝ] E) {Φ : E → F} {p : E'} {a b : ℝ}
    (hS : ‖S‖ ≤ a) (hT : ‖(T : E' →L[ℝ] E)‖ ≤ b) (ha : 0 ≤ a) (hΦ : ContDiffAt ℝ ∞ Φ (T p)) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (S ∘ Φ ∘ T) p‖ ≤ a * (‖iteratedFDeriv ℝ i Φ (T p)‖ * b ^ i) := by
  have hc : ContDiffAt ℝ ∞ (Φ ∘ T) p := hΦ.comp p T.contDiff.contDiffAt
  have h₂ := T.iteratedFDerivWithin_comp_right Φ (s := univ) (x := p) uniqueDiffOn_univ (mem_univ _) i
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h₂
  have h₃ : ‖iteratedFDeriv ℝ i (Φ ∘ T) p‖ ≤ ‖iteratedFDeriv ℝ i Φ (T p)‖ * b ^ i := by
    rw [h₂]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT i) (norm_nonneg _)
  exact (S.norm_iteratedFDeriv_comp_left hc (n := i) (by exact_mod_cast le_top)).trans
    (mul_le_mul hS h₃ (norm_nonneg _) ha)

/-- The derivatives of the coefficients of the transition from those of the outgoing system. -/
theorem seedInner_iteratedFDeriv_le (hε : 0 < ε) (hε₁ : ε ≤ 1) {α L : ℝ} {Ω : ℝ × ℝ} {p : FiniteAcousticPoint}
    (hp : seedInnerPointEquiv hε.ne' p ∈ finiteAcousticPointDomain .outgoing ε α L 0) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (outerExactCoefficients .transition ε α L 0 0 Ω) p‖ ≤ (ε ^ 2)⁻¹ *
      (‖iteratedFDeriv ℝ i (outerExactCoefficients .outgoing ε α L 0 0 Ω) (seedInnerPointEquiv hε.ne' p)‖ *
        ((ε ^ 3)⁻¹) ^ i) := by
  have hΦ : ContDiffAt ℝ ∞ (outerExactCoefficients .outgoing ε α L 0 0 Ω) (seedInnerPointEquiv hε.ne' p) :=
    (contDiffOn_outerExactCoefficients (mode := .outgoing) (α := α) (ℓ := L) (δ := 0) (γ := 0)
      (Ω := Ω) hε.ne' _ hp).contDiffAt ((isOpen_finiteAcousticPointDomain .outgoing hε.ne' α L 0).mem_nhds hp)
  rw [seedInner_outerExactCoefficients hε.ne']
  exact iteratedFDeriv_comp_le (seedInnerCoefMap ε) (seedInnerPointEquiv hε.ne')
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_seedInnerCoefMap_le hε hε₁))
      (norm_seedInnerPointEquiv_le hε hε₁) (by positivity) hΦ i

end NLW
