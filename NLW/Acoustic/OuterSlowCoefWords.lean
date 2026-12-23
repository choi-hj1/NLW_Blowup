module

public import NLW.Acoustic.OuterSlowCoefEntry
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterExactReference
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteClock
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The word estimates of all coefficients on the slow disks

(6.9) (Section 6.3) for the outgoing normalization at one point, in the form of the first fields of
`OuterExactPointBounds`. The hypotheses are that the geometric entries of the background agree with
those of the flat graph up to `ε ^ N`, and the word estimates of the numbers `A = 1 / R - κ`, `c =
R_κ / R²` and of the residual of the model equation. The weights are `ε ^ (1 / 2)` for a tangential
letter, `ε ^ (9 / 4)` for a time letter and `ε` for the potential.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "L'" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "Coef" => Mat × (L' → Mat) × Mat × Vec
local notation "ω" => mixedWordWeight

/-- (6.9) at a point where the graph is flat up to `ε ^ N`. For every order `M`, power `q` and
accuracy `a ≥ 4` there are `N`, `ε₀` as follows. Let `ε < ε₀`, `|α| ≤ ε ^ N`, `|L| ≤ 1` and `ε⁻¹ ≤
J`. Let `F` be a smooth background with orthonormal rotation frame, whose words at `e` through order
`M` are at most `ε ^ (-q)`, with height speed at least `1 / 2` and velocity at least `2 / 3` there,
and such that these words are within `ε ^ N` of those of the flat part. If the weighted words at `e`
of the time entry of positive order are at most `C₁ ε ^ (9 / 4)`, those of the reaction entry at
most `C₁`, and the words of the model residual at most `ε ^ (a + 1)`, then the coefficient words
satisfy the first bounds of `OuterExactPointBounds` with a constant depending on `C₁` and `Ω` only,
and the forcing words are at most `ε ^ a`. -/
theorem exists_outerSlow_words (Ω : ℝ × ℝ) (M q : ℕ) {a : ℕ} (ha : 4 ≤ a) :
    ∃ (N : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ {ε α L J C₁ : ℝ} {F : ℝ × E → Bg} {e : ℝ × E},
      0 < ε → ε < ε₀ → |α| ≤ ε ^ N → |L| ≤ 1 → ε⁻¹ ≤ J → 0 ≤ C₁ → ContDiff ℝ ∞ F →
      (∀ z, OuterSlowFrame (F z)) →
      let b := fun p ↦ dampingAmbientWord J F p e
      let lam := ε ^ (1 / 2 : ℝ)
      let tau := ε ^ (9 / 4 : ℝ)
      let C := (1 + ‖Ω‖) * (C₁ + 2)
      (∀ w, w.length ≤ M → ‖b w‖ ≤ (ε ^ q)⁻¹) → 1 / 2 ≤ (F e).1.1.1.1 → 2 / 3 ≤ (F e).2.1.1.1 →
      (∀ w, w.length ≤ M → ‖b w - outerSlowFlatWord b w‖ ≤ ε ^ N) →
      (∀ w, 0 < w.length → w.length ≤ M →
        ω lam tau w * |dampingAmbientWord J (fun z ↦ outerSlowTimeEntry (F z)) w e| ≤ C₁ * tau) →
      (∀ w, w.length ≤ M →
        ω lam tau w * |dampingAmbientWord J (fun z ↦ outerSlowReactionEntry (F z)) w e| ≤ C₁) →
      (∀ w, w.length ≤ M →
        |dampingAmbientWord J (fun z ↦ outerSlowModelEntry L (F z)) w e| ≤ ε ^ (a + 1)) →
      (∀ p, 0 < p.length → p.length ≤ M →
        ω lam tau p * ‖(outerExactPointWord .outgoing ε α L Ω b p).1‖ ≤ C * tau) ∧
      (∀ j p, 0 < p.length → p.length ≤ M →
        ω lam tau p * ‖(outerExactPointWord .outgoing ε α L Ω b p).2.1 j‖ ≤ C * lam) ∧
      (∀ p, p.length ≤ M →
        ω lam tau p * ‖outgoingScaleMat ε (outerExactPointWord .outgoing ε α L Ω b p).2.2.1‖ ≤ C) ∧
      (∀ j : Fin 3, J⁻¹ * ‖(outerExactPointWord .outgoing ε α L Ω b []).2.1 (.inr j)‖ ≤ C) ∧
      (∀ j : Fin 3, ε * ‖(outerExactPointWord .outgoing ε α L Ω b []).2.1 (.inr j)‖ ≤ C) ∧
      ∀ p, p.length ≤ M → ‖(outerExactPointWord .outgoing ε α L Ω b p).2.2.2‖ ≤ ε ^ a := by
  obtain ⟨N, ε₁, hε₁₀, hε₁₂, hsub⟩ := exists_outerSlow_pointWord_sub Ω M q (a + 1)
  obtain ⟨K, ε₂, hε₂₀, -, hpt⟩ := exists_outerSlow_point_bounds Ω 0 q
  refine ⟨N, min ε₁ ε₂, lt_min hε₁₀ hε₂₀, (min_le_left _ _).trans hε₁₂, ?_⟩
  intro ε α L J C₁ F e hε hεm hα hL hJ hC₁ hF hX b lam tau C hbq hd hR hnear hAw hcw hrw
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hε₂ : ε ≤ 1 / 2 := hεm₁.le.trans hε₁₂
  have hε₁ : ε ≤ 1 := hε₂.trans (by norm_num)
  let W := outerExactPointWord .outgoing ε α L Ω b
  let A := fun w ↦ dampingAmbientWord J (fun z ↦ outerSlowTimeEntry (F z)) w e
  let c := fun w ↦ dampingAmbientWord J (fun z ↦ outerSlowReactionEntry (F z)) w e
  let r := fun w ↦ dampingAmbientWord J (fun z ↦ outerSlowModelEntry L (F z)) w e
  let V := outerExactPointWord .outgoing ε 0 L Ω (outerSlowFlatWord b)
  have hq1 : 1 ≤ (ε ^ q)⁻¹ := one_le_inv_iff₀.mpr ⟨pow_pos hε q, pow_le_one₀ hε.le hε₁⟩
  have hΦ : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ (outerExactCoefficients .outgoing ε 0 L 0 0 Ω)
      (outerSlowFlatten (F z), 0) := by
    have hpos : 0 < ε ^ K := pow_pos hε K
    have hdom : (outerSlowFlatten (F e), (0 : Vec)) ∈
        finiteAcousticPointDomain .outgoing ε 0 L 0 := by
      refine (hpt (β := outerSlowFlatten (F e)) hε (hεm.trans_le (min_le_right _ _))
        (by simpa using hpos.le) hL ?_ ?_ ?_ (by simpa using hpos.le)).1
      · have h := norm_outerSlowFlatWord_le b []
        rw [outerSlowFlatWord_nil] at h
        exact h.trans (by linarith only [hbq [] (Nat.zero_le _), hq1])
      · rw [show (outerSlowFlatten (F e)).1.1.1.1 = 1 from zero_add _]
        norm_num
      · rw [outerSlowFlatten_snd]
        exact hR
    have hcont : ContinuousAt (fun z ↦ ((outerSlowFlatten (F z), (0 : Vec)) : FiniteAcousticPoint)) e :=
      ((contDiff_outerSlowFlatten.comp hF).continuous.prodMk continuous_const).continuousAt
    have hop := isOpen_finiteAcousticPointDomain .outgoing hε.ne' 0 L 0
    filter_upwards [hcont.eventually (hop.mem_nhds hdom)] with z hz
    exact (contDiffOn_outerExactCoefficients (mode := .outgoing) (α := 0) (ℓ := L) (δ := 0) (γ := 0)
      (Ω := Ω) hε.ne' _ hz).contDiffAt (hop.mem_nhds hz)
  have hR₀ : (F e).2.1.1.1 ≠ 0 := ((by norm_num : (0 : ℝ) < 2 / 3).trans_le hR).ne'
  have hV (w : List MixedLetter) := outerSlow_flat_words hε.ne' L J Ω hF hX hR₀ hΦ w
  have hV₁ {w : List MixedLetter} (hw : w ≠ []) : (V w).1 = A w • outerSlowMassSlope ε := by
    refine (hV w).1.trans ?_
    rw [ite_eq_right hw, zero_add]
  have hV₂ {w : List MixedLetter} (hw : w ≠ []) :
      (V w).2.1 = A w • finiteAcousticGeneratorFlux Ω (outerSlowFluxSlope ε) := by
    refine (hV w).2.1.trans ?_
    rw [ite_eq_right hw, zero_add]
  have hV₂' : (V []).2.1 = finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε (A [])) := by
    refine (hV []).2.1.trans ?_
    rw [ite_eq_left rfl, ← outerSlowGeneratorFlux_eq]
  have hV₃ {w : List MixedLetter} (hw : w ≠ []) : (V w).2.2.1 = c w • outerSlowReactionSlope ε := by
    refine (hV w).2.2.1.trans ?_
    rw [ite_eq_right hw, zero_add]
  have hV₃' : (V []).2.2.1 = outerSlowReactionMatrix ε 0 + c [] • outerSlowReactionSlope ε := by
    refine (hV []).2.2.1.trans ?_
    rw [ite_eq_left rfl]
  have hV₄ (w : List MixedLetter) : (V w).2.2.2 = r w • Pi.single 1 (-1) := (hV w).2.2.2
  have herr (w : List MixedLetter) (hw : w.length ≤ M) :
      ‖(W w).1 - (V w).1‖ ≤ ε ^ (a + 1) ∧ (∀ j, ‖(W w).2.1 j - (V w).2.1 j‖ ≤ ε ^ (a + 1)) ∧
        ‖(W w).2.2.1 - (V w).2.2.1‖ ≤ ε ^ (a + 1) ∧ ‖(W w).2.2.2 - (V w).2.2.2‖ ≤ ε ^ (a + 1) := by
    have h : ‖W w - V w‖ ≤ ε ^ (a + 1) := hsub hε hεm₁ hα hL hbq hd hR hnear w hw
    have h₂ := (norm_snd_le _).trans h
    have h₃ := (norm_snd_le _).trans h₂
    exact ⟨(norm_fst_le _).trans h, fun j ↦ (norm_le_pi_norm (W w - V w).2.1 j).trans
      ((norm_fst_le _).trans h₂), (norm_fst_le _).trans h₃, (norm_snd_le _).trans h₃⟩
  have hl : 0 < lam := Real.rpow_pos_of_pos hε _
  have hτ : 0 < tau := Real.rpow_pos_of_pos hε _
  have hl₁ : lam ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hτ₁ : tau ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hω (w : List MixedLetter) : 0 < ω lam tau w := mixedWordWeight_pos hl hτ w
  have hω₁ (w : List MixedLetter) : ω lam tau w ≤ 1 := mixedWordWeight_le_one hl hτ hl₁ hτ₁ w
  have hnat (n : ℕ) (r : ℝ) (hr : r ≤ n) : ε ^ n ≤ ε ^ r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hr
  have hδ₀ : 0 ≤ ε ^ (a + 1) := by positivity
  have hδ4 : ε ^ (a + 1) ≤ ε ^ 4 := pow_le_pow_of_le_one hε.le hε₁ (by omega)
  have h4τ : ε ^ (a + 1) ≤ tau := hδ4.trans (hnat 4 _ (by norm_num))
  have h4l : ε ^ (a + 1) ≤ lam := hδ4.trans (hnat 4 _ (by norm_num))
  have h3l : ε ^ 3 ≤ lam := hnat 3 _ (by norm_num)
  have h4₁ : ε ^ (a + 1) ≤ 1 := pow_le_one₀ hε.le hε₁
  have hΩ : 0 ≤ ‖Ω‖ := norm_nonneg Ω
  have hbig : C₁ + 2 ≤ C :=
    le_mul_of_one_le_left (by linarith only [hC₁]) (by linarith only [hΩ])
  have hrot (j : Fin 3) : ‖(W []).2.1 (.inr j)‖ ≤ (2 * ε)⁻¹ + 1 := by
    have h₁ : ‖(V []).2.1 (.inr j)‖ ≤ (2 * ε)⁻¹ := by
      rw [hV₂']
      exact norm_outerSlowRotationFlux_le hε _ j
    have := norm_le_norm_add_norm_sub' ((W []).2.1 (.inr j)) ((V []).2.1 (.inr j))
    linarith only [this, h₁, (herr [] (Nat.zero_le _)).2.1 (.inr j), h4₁]
  have hrotε (j : Fin 3) : ε * ‖(W []).2.1 (.inr j)‖ ≤ C := by
    calc ε * ‖(W []).2.1 (.inr j)‖ ≤ ε * ((2 * ε)⁻¹ + 1) :=
          mul_le_mul_of_nonneg_left (hrot j) hε.le
      _ = 1 / 2 + ε := by field_simp
      _ ≤ _ := by linarith only [hbig, hε₁, hC₁]
  refine ⟨fun w hw₀ hw ↦ ?_, fun j w hw₀ hw ↦ ?_, fun w hw ↦ ?_, fun j ↦ ?_, hrotε, fun w hw ↦ ?_⟩
  · have hw' : w ≠ [] := List.ne_nil_of_length_pos hw₀
    have h₁ : ‖(V w).1‖ ≤ |A w| := by
      rw [hV₁ hw', norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_outerSlowMassSlope_le hε.le hε₁)
    have h₂ : ‖(W w).1‖ ≤ |A w| + ε ^ (a + 1) := by
      have := norm_le_norm_add_norm_sub' (W w).1 (V w).1
      linarith only [this, h₁, (herr w hw).1]
    calc ω lam tau w * ‖(W w).1‖ ≤ ω lam tau w * |A w| + ω lam tau w * ε ^ (a + 1) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left h₂ (hω w).le
      _ ≤ C₁ * tau + 1 * tau := add_le_add (hAw w hw₀ hw)
          (mul_le_mul (hω₁ w) h4τ hδ₀ zero_le_one)
      _ ≤ (C₁ + 2) * tau := by linarith only [hτ]
      _ ≤ _ := mul_le_mul_of_nonneg_right hbig hτ.le
  · have hw' : w ≠ [] := List.ne_nil_of_length_pos hw₀
    have h₁ : ‖(V w).2.1 j‖ ≤ |A w| * ((1 + ‖Ω‖) * ε ^ 3) := by
      rw [hV₂ hw']
      change ‖A w • finiteAcousticGeneratorFlux Ω (outerSlowFluxSlope ε) j‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_outerSlowGeneratorSlope_le hε.le hε₁ Ω j) (abs_nonneg _)
    have h₂ : ‖(W w).2.1 j‖ ≤ |A w| * ((1 + ‖Ω‖) * ε ^ 3) + ε ^ (a + 1) := by
      have := norm_le_norm_add_norm_sub' ((W w).2.1 j) ((V w).2.1 j)
      linarith only [this, h₁, (herr w hw).2.1 j]
    calc ω lam tau w * ‖(W w).2.1 j‖ ≤
          (ω lam tau w * |A w|) * ((1 + ‖Ω‖) * ε ^ 3) + ω lam tau w * ε ^ (a + 1) := by
          rw [mul_assoc, ← mul_add]
          exact mul_le_mul_of_nonneg_left h₂ (hω w).le
      _ ≤ (C₁ * 1) * ((1 + ‖Ω‖) * lam) + 1 * lam := by
          refine add_le_add (mul_le_mul ((hAw w hw₀ hw).trans
            (mul_le_mul_of_nonneg_left hτ₁ hC₁)) ?_ (by positivity) (by positivity))
              (mul_le_mul (hω₁ w) h4l hδ₀ zero_le_one)
          exact mul_le_mul_of_nonneg_left h3l (by positivity)
      _ ≤ (1 + ‖Ω‖) * (C₁ + 2) * lam := by
          have : 0 ≤ ‖Ω‖ * lam := by positivity
          linarith only [this, hl]
  · have hR₁ := norm_outerSlowReactionMatrix_zero_le hε hε₁ hε le_rfl
    have hR₂ := norm_outerSlowReactionSlope_le hε.le hε₁ ε
    have h₁ : ‖outgoingScaleMat ε (V w).2.2.1‖ ≤ 1 + |c w| := by
      by_cases hw' : w = []
      · subst hw'
        rw [hV₃', map_add, map_smul]
        refine (norm_add_le _ _).trans (add_le_add hR₁ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hR₂
      · rw [hV₃ hw', map_smul, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hR₂).trans (by linarith only)
    have h₂ : ‖outgoingScaleMat ε (W w).2.2.1 - outgoingScaleMat ε (V w).2.2.1‖ ≤ 1 := by
      rw [← map_sub]
      refine (norm_outgoingScaleMat_le hε hε₁ _).trans ?_
      calc _ ≤ ε⁻¹ * ε ^ (a + 1) := mul_le_mul_of_nonneg_left (herr w hw).2.2.1 (by positivity)
        _ = ε ^ a := by
          rw [pow_succ]
          field_simp
        _ ≤ 1 := pow_le_one₀ hε.le hε₁
    have h₃ : ‖outgoingScaleMat ε (W w).2.2.1‖ ≤ 2 + |c w| := by
      have := norm_le_norm_add_norm_sub' (outgoingScaleMat ε (W w).2.2.1)
        (outgoingScaleMat ε (V w).2.2.1)
      linarith only [this, h₁, h₂]
    calc _ ≤ ω lam tau w * (2 + |c w|) := mul_le_mul_of_nonneg_left h₃ (hω w).le
      _ = ω lam tau w * 2 + ω lam tau w * |c w| := mul_add _ _ _
      _ ≤ 1 * 2 + C₁ := add_le_add (mul_le_mul_of_nonneg_right (hω₁ w) zero_le_two) (hcw w hw)
      _ ≤ _ := by linarith only [hbig]
  · refine (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hε hJ) (norm_nonneg _)).trans (hrotε j)
  · have h₁ : ‖(V w).2.2.2‖ ≤ ε ^ (a + 1) := by
      rw [hV₄, norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_neg, norm_one, mul_one]
      exact hrw w hw
    have := norm_le_norm_add_norm_sub' (W w).2.2.2 (V w).2.2.2
    calc _ ≤ 2 * ε ^ (a + 1) := by linarith only [this, h₁, (herr w hw).2.2.2]
      _ = (2 * ε) * ε ^ a := by ring
      _ ≤ 1 * ε ^ a := mul_le_mul_of_nonneg_right (by linarith only [hε₂]) (by positivity)
      _ = _ := one_mul _

end NLW
