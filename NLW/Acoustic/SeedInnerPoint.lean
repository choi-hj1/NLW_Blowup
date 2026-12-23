module

public import NLW.Acoustic.SeedInnerMass
public import NLW.Acoustic.SeedInnerWords
import all NLW.Acoustic.SeedInnerMap
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import NLW.Acoustic.OuterSlowCoefWords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The point bounds of the comparison through the transition

Proposition 4.3, and Section 6.3, (6.9): the bounds of the coefficients of the transition system at
a point, in the form `OuterExactPointBounds .transition` with the weights `lam = 1` for the spatial
letters and `tau = ε` for the evolution parameter. They follow from bounds of the scalar functions
of the graph and of the comparison function. -/

public section

open Filter Set Matrix
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight
local notation "TwoJet" => AcousticOuterFirstJet × AcousticOuterSecondJet

/-- A weighted bound of a matrix after multiplication of the entries. -/
private theorem entrywise_le {c : Fin 6 → Fin 6 → ℝ} {X : Mat} {v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r)
    (h : ∀ i j, v * (|c i j| * |X i j|) ≤ r) : v * ‖seedInnerEntrywise c X‖ ≤ r := by
  rw [← le_div_iff₀' hv]
  have h₀ : 0 ≤ r / v := div_nonneg hr hv.le
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i ↦ (pi_norm_le_iff_of_nonneg h₀).mpr fun j ↦ ?_
  rw [le_div_iff₀' hv, seedInnerEntrywise_apply, Real.norm_eq_abs, abs_mul]
  exact h i j

private theorem abs_entry_le (X : Mat) (i j : Fin 6) : |X i j| ≤ ‖X‖ :=
  (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)

/-- The weighted words of the coefficients of the transition at `α = 0`. -/
private theorem flat_words {M : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {ε J : ℝ} {A f : ℝ × E → ℝ}
    {e : ℝ × E} {V : List MixedLetter → Mat × (ShiftedAcousticTangentialLetter → Mat) × Mat × Vec}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hAw : OuterChartRefTame J 1 ε ε M C₁ (fun z ↦ (ε ^ 2)⁻¹ * A z) e)
    (hAs : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ A z)
    (h₁ : ∀ w, (V w).1 1 1 = dampingAmbientWord J A w e)
    (h₂ : ∀ w, 0 < w.length → w.length ≤ M → ω 1 ε w * ‖(V w).1‖ ≤ C₂ * ε)
    (h₃ : ∀ j w, 0 < w.length → w.length ≤ M → ω 1 ε w * ‖(V w).2.1 j‖ ≤ C₂ * 1)
    (h₄ : ∀ j, ‖(V []).2.1 (.inr j)‖ ≤ 2 * ε⁻¹ + C₂)
    (h₅ : ∀ w, w.length ≤ M → ω 1 ε w * ‖outgoingScaleMat ε (V w).2.2.1‖ ≤ C₂)
    (h₆ : ∀ w, w.length ≤ M → ‖(V w).2.2.2‖ ≤ |dampingAmbientWord J f w e|) :
    (∀ w, 0 < w.length → w.length ≤ M →
        ω 1 ε w * ‖(seedInnerCoefMap ε (V w)).1‖ ≤ (C₁ + C₂) * ε) ∧
      (∀ j w, 0 < w.length → w.length ≤ M → ω 1 ε w * ‖(seedInnerCoefMap ε (V w)).2.1 j‖ ≤ C₂ * 1) ∧
      (∀ j, ‖(seedInnerCoefMap ε (V [])).2.1 (.inr j)‖ ≤ 2 * ε⁻¹ + C₂) ∧
      (∀ w, w.length ≤ M → ω 1 ε w * ‖(seedInnerCoefMap ε (V w)).2.2.1‖ ≤ C₂) ∧
      ∀ w, w.length ≤ M → ‖(seedInnerCoefMap ε (V w)).2.2.2‖ ≤ (ε ^ 2)⁻¹ * |dampingAmbientWord J f w e| := by
  have hω (w : List MixedLetter) : 0 < ω 1 ε w := mixedWordWeight_pos one_pos hε w
  have hfac (Y : Mat) : ‖seedInnerEntrywise (seedInnerFactor ε) Y‖ ≤ ‖Y‖ :=
    (norm_seedInnerEntrywise_le zero_le_one (abs_seedInnerFactor_le hε hε₁) Y).trans_eq (one_mul _)
  refine ⟨fun w hw₀ hw ↦ entrywise_le (hω w) (by positivity) fun i j ↦ ?_, fun j w hw₀ hw ↦ ?_, fun j ↦ ?_,
    fun w hw ↦ entrywise_le (hω w) hC₂ fun i j ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases h : i = 1 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      have hc : (fun z ↦ (ε ^ 2)⁻¹ * A z) = fun z ↦ (0 : ℝ) + A z • (ε ^ 2)⁻¹ := funext fun z ↦ by
        rw [zero_add, smul_eq_mul, mul_comm]
      have hw' : dampingAmbientWord J (fun z ↦ (ε ^ 2)⁻¹ * A z) w e = (ε ^ 2)⁻¹ * dampingAmbientWord J A w e := by
        rw [hc]
        refine (outerSlowWord_affine (J := J) hAs (0 : ℝ) (ε ^ 2)⁻¹ w).trans ?_
        rw [ite_self, zero_add, smul_eq_mul, mul_comm]
      have h := hAw.word w hw₀ hw
      rw [hw', abs_mul] at h
      change ω 1 ε w * (|(ε ^ 2)⁻¹| * |(V w).1 1 1|) ≤ _
      rw [h₁]
      refine h.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₂]) hε.le)
    · rw [seedInnerEntry, ite_eq_right h, abs_one, one_mul]
      refine (mul_le_mul_of_nonneg_left (abs_entry_le _ i j) (hω w).le).trans ((h₂ w hw₀ hw).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [hC₁]) hε.le
  · exact (mul_le_mul_of_nonneg_left (hfac _) (hω w).le).trans (h₃ j w hw₀ hw)
  · exact (hfac _).trans (h₄ j)
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (hω w).le) (h₅ w hw)
    refine le_trans ?_ (abs_entry_le (outgoingScaleMat ε (V w).2.2.1) i j)
    have hq : 0 ≤ outgoingPotentialWeight ε i * (outgoingPotentialWeight ε j)⁻¹ :=
      mul_nonneg (outgoingPotentialWeight_pos hε i).le (inv_nonneg.mpr (outgoingPotentialWeight_pos hε j).le)
    rw [outgoingScaleMat_apply, abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right (abs_seedInnerFactor_le_weight hε hε₁ i j) (abs_nonneg _)
  · have hi : 0 ≤ (ε ^ 2)⁻¹ := by positivity
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    change ‖seedInnerRow ε i * (V w).2.2.2 i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (abs_seedInnerRow_le hε hε₁ i) ((norm_le_pi_norm _ i).trans (h₆ w hw)) (norm_nonneg _) hi

/-- Proposition 4.3, and Section 6.3, (6.9), at a point `e` of the slab with the evolution parameter
`r = s / ε²`, in the form `OuterExactPointBounds .transition`. For every order `M` and power `q`
there is `p₀`, and for `C₁ ≥ 0` there is a constant `C`, chosen before the lower bound `μ`, the
radius `ε ^ p` and the accuracy `ε ^ a`. For `0 < μ ≤ 1 / 4`, `p ≥ p₀` and `a` there are `N` and
`ε₀` as follows. Let `0 < ε < ε₀`, `|α| ≤ ε ^ N`, `|L| ≤ 1` and `ε⁻¹ ≤ J`. Let `F` be a smooth
function with values in the backgrounds of the outgoing normalization which satisfies
`OuterChartRefGeometry` near `e`. At `e` its words through order `M` are at most `ε ^ (-q)`, the
height speed is in `[1 / 2, 4]`, the velocity is at least `3 / 4`, and the time coefficient `ε⁻² A`
is at least `2 μ`. The normalized speed and slopes of the graph, the derivatives of the multiplier,
`A` and the reaction have bounded weighted words with the constant `C₁`, the weighted words of
positive order of `ε⁻² A` are at most `C₁ ε`, and the words of the forcing are at most `ε ^ (a +
3)`. Then the bounds hold at `e` for the background `seedInnerBackground ε (F ·)` of the transition,
with the constant `C`, the lower bound `μ` of the time matrix, the radius `ε ^ p` and the residual
`ε ^ a`. -/
theorem exists_seedInner_pointBounds (Ω : ℝ × ℝ) (M q : ℕ) :
    ∃ p₀ : ℕ, ∀ C₁ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ > (0 : ℝ), μ ≤ 1 / 4 → ∀ p ≥ p₀, ∀ a : ℕ, ∃ N : ℕ,
      ∃ ε₀ > (0 : ℝ), ∀ {ε α L J : ℝ} {F : ℝ × E → Bg} {e : ℝ × E} {d₁ : ℝ × E → ℝ} {g₁ : Fin 3 → ℝ × E → ℝ},
      0 < ε → ε < ε₀ → |α| ≤ ε ^ N → |L| ≤ 1 → ε⁻¹ ≤ J →
      ContDiff ℝ ∞ F → (∀ᶠ z in 𝓝 e, OuterChartRefGeometry (F z)) →
      let b := fun w ↦ dampingAmbientWord J F w e
      (∀ w, w.length ≤ M → ‖b w‖ ≤ (ε ^ q)⁻¹) →
      1 / 2 ≤ (F e).1.1.1.1 → (F e).1.1.1.1 ≤ 4 → 3 / 4 ≤ (F e).2.1.1.1 →
      2 * μ ≤ (ε ^ 2)⁻¹ * outerChartRefTimeOf ε (F e) →
      OuterChartRefScalars J 1 ε 1 M ε C₁ (fun z ↦ outerChartRefTimeOf ε (F z))
        (fun z ↦ (F z).1.1.1.1) (fun z ↦ outerChartRefSlopeOf (F z)) (fun z ↦ (F z).1.2.1.1) d₁ g₁ e →
      OuterChartRefTame J 1 ε ε M C₁ (fun z ↦ (ε ^ 2)⁻¹ * outerChartRefTimeOf ε (F z)) e →
      OuterChartRefTame J 1 ε 1 M C₁ (fun z ↦ outerChartRefReactionOf ε (F z)) e →
      (∀ w, w.length ≤ M → |dampingAmbientWord J
        (fun z ↦ -(F z).1.1.1.1 * outerChartRefResidualOf L (F z)) w e| ≤ ε ^ (a + 3)) →
      OuterExactPointBounds .transition M C μ (ε ^ p)⁻¹ 1 ε 1 (ε ^ p) (ε ^ a) μ (6 * C₁ + 1) ε α L J Ω
        fun w ↦ seedInnerBackground ε (b w) := by
  obtain ⟨K, ε₁, hε₁₀, hε₁₄, hball⟩ := exists_outerChartRef_ball Ω (M + 1) q
  refine ⟨K + 5 + q + 2 + 3 * (M + 1), fun C₁ hC₁ ↦ ?_⟩
  obtain ⟨C₂, hC₂, hflat⟩ := exists_seedInner_words Ω M hC₁
  refine ⟨C₁ + C₂ + 3, by positivity, fun μ hμ hμ₁ p hp a ↦ ?_⟩
  obtain ⟨N, ε₂, hε₂₀, -, hsub⟩ := exists_outerChartRef_pointWord_sub Ω M q (a + 4)
  refine ⟨N + (K + 5), min ε₁ (min ε₂ (min (μ / 12) (μ / (16 * (C₁ + 1))))), by positivity, ?_⟩
  intro ε α L J F e d₁ g₁ hε hεm hα hL hJ hF hgeo b hbq hd hd₄ hR hA hS hAw hcw hrw
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hεm₂ := hεm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεm₃ := hεm.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₅ : 12 * ε ≤ μ := by linarith only [hεm₃.trans (min_le_left _ _)]
  have hε₆ : C₁ * ε ≤ μ / 16 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 16 * (C₁ + 1))).mp (hεm₃.trans (min_le_right _ _))
    linarith only [h₁, hε]
  have hε₁ : ε ≤ 1 := by linarith only [hε₅, hμ₁]
  have hpow {m n : ℕ} (h : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁ h
  have hαK : |α| ≤ ε ^ (K + 5) := hα.trans (hpow (Nat.le_add_left _ _))
  have hzero : ‖(0 : TwoJet)‖ ≤ ε ^ (K + 5) := by
    rw [norm_zero]
    positivity
  have hzero' : ‖(0 : Vec)‖ ≤ ε ^ (K + 5) := by
    rw [norm_zero]
    positivity
  have hdom₀ : (F e, (0 : Vec)) ∈ finiteAcousticPointDomain .outgoing ε 0 L 0 := by
    have h := (hball (α := 0) (β := F e) hε hεm₁ (by rw [abs_zero]; positivity) hL
      (hbq [] (Nat.zero_le _)) hd hR 0 0 hzero hzero').1
    rwa [map_zero, add_zero] at h
  have hb₀ := hball (β := F e) hε hεm₁ hαK hL (hbq [] (Nat.zero_le _)) hd hR
  have hdom : (F e, (0 : Vec)) ∈ finiteAcousticPointDomain .outgoing ε α L 0 := by
    have h := (hb₀ 0 0 hzero hzero').1
    rwa [map_zero, add_zero] at h
  -- The coefficients are smooth near the point.
  have hΦ : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ (outerExactCoefficients .outgoing ε 0 L 0 0 Ω) (F z, 0) := by
    have hcont : ContinuousAt (fun z ↦ ((F z, (0 : Vec)) : FiniteAcousticPoint)) e :=
      (hF.continuous.prodMk continuous_const).continuousAt
    have hop := isOpen_finiteAcousticPointDomain .outgoing hε.ne' 0 L 0
    filter_upwards [hcont.eventually (hop.mem_nhds hdom₀)] with z hz
    exact (contDiffOn_outerExactCoefficients (mode := .outgoing) (α := 0) (ℓ := L) (δ := 0) (γ := 0)
      (Ω := Ω) hε.ne' _ hz).contDiffAt (hop.mem_nhds hz)
  have hAt : OuterChartRefTame J 1 ε ε M C₁ (fun z ↦ outerChartRefTimeOf ε (F z)) e := by
    have h₁ := (hAw.const_mul (ε ^ 2)).mono (D := C₁) hε.le (by
      rw [abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_of_le_one_left hC₁ (pow_le_one₀ hε.le hε₁))
    refine h₁.congr (Eventually.of_forall fun z ↦ ?_)
    exact (mul_inv_cancel_left₀ (pow_ne_zero 2 hε.ne') _).symm
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ := hflat (L := L) (J := J) hε hε₁ one_pos le_rfl hε
    (pow_le_of_le_one hε.le hε₁ three_ne_zero) hF hgeo hΦ hS hAt hcw
  let V := outerExactPointWord .outgoing ε 0 L Ω b
  let W := outerExactPointWord .outgoing ε α L Ω b
  let b' : List MixedLetter → Bg := fun w ↦ seedInnerBackground ε (b w)
  have hundo : (fun w ↦ seedInnerUndo ε (b' w)) = b := funext fun w ↦ seedInnerUndo_background hε.ne' (b w)
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := flat_words (V := V) hC₁ hC₂ hε hε₁ hAw hAt.smooth v₁ v₂ v₃ v₄ v₅ v₆
  have hW (w : List MixedLetter) :
      outerExactPointWord .transition ε α L Ω b' w = seedInnerCoefMap ε (W w) := by
    have h := seedInner_pointWord (Ω := Ω) (b := b') hε.ne' (by
      change (seedInnerUndo ε (b' []), (0 : Vec)) ∈ _
      rw [show seedInnerUndo ε (b' []) = b [] from congrFun hundo []]
      exact hdom) w
    rw [hundo] at h
    exact h
  have herr (w : List MixedLetter) (hw : w.length ≤ M) :
      ‖(seedInnerCoefMap ε (W w)).1 - (seedInnerCoefMap ε (V w)).1‖ ≤ ε ^ (a + 2) ∧
        (∀ j, ‖(seedInnerCoefMap ε (W w)).2.1 j - (seedInnerCoefMap ε (V w)).2.1 j‖ ≤ ε ^ (a + 2)) ∧
        ‖(seedInnerCoefMap ε (W w)).2.2.1 - (seedInnerCoefMap ε (V w)).2.2.1‖ ≤ ε ^ (a + 2) ∧
        ‖(seedInnerCoefMap ε (W w)).2.2.2 - (seedInnerCoefMap ε (V w)).2.2.2‖ ≤ ε ^ (a + 2) := by
    have h₀ : ‖W w - V w‖ ≤ ε ^ (a + 4) := hsub (b := b) hε hεm₂ (hα.trans (hpow (Nat.le_add_right _ _))) hL
      hbq hd ((by norm_num : (2 : ℝ) / 3 ≤ 3 / 4).trans hR) w hw
    have h : ‖seedInnerCoefMap ε (W w) - seedInnerCoefMap ε (V w)‖ ≤ ε ^ (a + 2) := by
      rw [← map_sub]
      refine (norm_seedInnerCoefMap_le hε hε₁ _).trans ?_
      calc _ ≤ (ε ^ 2)⁻¹ * ε ^ (a + 4) := mul_le_mul_of_nonneg_left h₀ (by positivity)
        _ = ε ^ (a + 2) := by
          rw [show a + 4 = 2 + (a + 2) by omega, pow_add, inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne')]
    have h₂ := (norm_snd_le _).trans h
    have h₃ := (norm_snd_le _).trans h₂
    exact ⟨(norm_fst_le _).trans h, fun j ↦ (norm_le_pi_norm
      (seedInnerCoefMap ε (W w) - seedInnerCoefMap ε (V w)).2.1 j).trans
        ((norm_fst_le _).trans h₂), (norm_fst_le _).trans h₃, (norm_snd_le _).trans h₃⟩
  have hω (w : List MixedLetter) : 0 < ω 1 ε w := mixedWordWeight_pos one_pos hε w
  have hω₁ (w : List MixedLetter) : ω 1 ε w ≤ 1 := mixedWordWeight_le_one one_pos hε le_rfl hε₁ w
  have hδε : ε ^ (a + 2) ≤ ε := (hpow (by omega : 1 ≤ a + 2)).trans_eq (pow_one ε)
  have hδ₁ : ε ^ (a + 2) ≤ 1 := hδε.trans hε₁
  -- A weighted bound after the change in `α`.
  have key {F' : Type} [NormedAddCommGroup F'] {x y : F'} {v c r : ℝ} (hv : 0 ≤ v) (hv₁ : v ≤ 1)
      (hy : v * ‖y‖ ≤ c * r) (hxy : ‖x - y‖ ≤ r) : v * ‖x‖ ≤ (c + 1) * r := by
    have hr : 0 ≤ r := (norm_nonneg _).trans hxy
    have h₁ : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_norm_add_norm_sub' x y
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_right hxy ‖y‖)) hv
    have h₃ := mul_le_of_le_one_left hr hv₁
    linarith only [h₂, h₃, hy]
  have hrotε (j : Fin 3) : ε * ‖(outerExactPointWord .transition ε α L Ω b' []).2.1 (.inr j)‖ ≤ C₁ + C₂ + 3 := by
    rw [hW]
    have h₁ : ‖(seedInnerCoefMap ε (W [])).2.1 (.inr j)‖ ≤ 2 * ε⁻¹ + C₂ + 1 := by
      have := norm_le_norm_add_norm_sub' ((seedInnerCoefMap ε (W [])).2.1 (.inr j))
        ((seedInnerCoefMap ε (V [])).2.1 (.inr j))
      linarith only [this, w₃ j, (herr [] (Nat.zero_le _)).2.1 (.inr j), hδ₁]
    calc _ ≤ ε * (2 * ε⁻¹ + C₂ + 1) := mul_le_mul_of_nonneg_left h₁ hε.le
      _ = 2 + ε * (C₂ + 1) := by field_simp; ring
      _ ≤ 2 + 1 * (C₂ + 1) := by
        have := mul_le_mul_of_nonneg_right hε₁ (by positivity : 0 ≤ C₂ + 1)
        linarith only [this]
      _ ≤ _ := by linarith only [hC₁]
  have hr : ε ^ p ≤ ε ^ (K + 5) := hpow (by omega)
  have hΛ {n : ℕ} (hn : n ≤ p) : (ε ^ n)⁻¹ ≤ (ε ^ p)⁻¹ := inv_anti₀ (pow_pos hε p) (hpow hn)
  -- The point of the outgoing system which corresponds to a change of the comparison.
  have hpt (v : TwoJet) (u : Vec) : seedInnerPointEquiv hε.ne' (b' [] + outerExactShift v, u) =
      (F e + outerExactShift v, outerExactRowMap ε u) := by
    rw [seedInnerPointEquiv_apply]
    refine Prod.ext ?_ rfl
    have h₁ : seedInnerUndo ε (outerExactShift v) = outerExactShift v := by
      refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext (smul_zero _) (mul_zero _)) (Prod.ext ?_ rfl))) rfl
      funext i j a
      exact mul_zero _
    change seedInnerUndoEquiv hε.ne' (b' [] + outerExactShift v) = _
    rw [map_add, seedInnerUndoEquiv_apply, seedInnerUndoEquiv_apply, h₁]
    exact congrArg (· + outerExactShift v) (seedInnerUndo_background hε.ne' (F e))
  have hb₁ (v : TwoJet) (u : Vec) (hv : ‖v‖ ≤ ε ^ p) (hu : ‖u‖ ≤ ε ^ p) := hb₀ v (outerExactRowMap ε u)
    (hv.trans hr) (((outerExactRowMap ε).le_of_opNorm_le (norm_outerExactRowMap_le hε.le hε₁) u).trans
      ((one_mul ‖u‖).le.trans (hu.trans hr)))
  have hslope (j : Fin 3) : |outerChartRefSlopeOf (F e) j| ≤ C₁ * ε ^ 2 := by
    have h₁ : outerChartRefSlopeOf (F e) j = ε ^ 2 * g₁ j e := (hS.slope_eq j).self_of_nhds
    rw [h₁, abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm]
    exact mul_le_mul_of_nonneg_right (hS.slope j).value (sq_nonneg ε)
  have hspeed : |(F e).1.1.1.1| ≤ 4 := abs_le.mpr ⟨by linarith only [hd], hd₄⟩
  have hmp (v : TwoJet) (u : Vec) (hv : ‖v‖ ≤ ε ^ p) (hu : ‖u‖ ≤ ε ^ p) :=
    seedInner_mass_principal (α := α) (Ω := Ω) (K := C₁) (p := (b' [] + outerExactShift v, u)) hε hμ hμ₁ hε₅
      hgeo.self_of_nhds hA ((le_abs_self _).trans hAw.value) hC₁ hε₆ hslope (by
        change |(F e).1.1.1.1 + 0| ≤ 4
        rwa [add_zero]) hspeed (by rw [hpt]; exact (hb₁ v u hv hu).2.2)
  refine ⟨fun w hw ↦ ?_, fun w hw₀ hw ↦ ?_, fun j w hw₀ hw ↦ ?_, fun w hw ↦ ?_, fun j ↦ ?_, hrotε,
    fun w hw ↦ ?_, fun v u hv hu ↦ ?_, fun v u hv hu i hi ↦ ?_, fun v u hv hu ↦ (hmp v u hv hu).1,
    fun v u hv hu ↦ (hmp v u hv hu).2⟩
  · refine (norm_seedInnerBackground_le hε hε₁ (b w)).trans ?_
    calc _ ≤ (ε ^ 2)⁻¹ * (ε ^ q)⁻¹ := mul_le_mul_of_nonneg_left (hbq w hw) (by positivity)
      _ = (ε ^ (2 + q))⁻¹ := by rw [pow_add, mul_inv]
      _ ≤ _ := hΛ (by omega)
  · rw [hW]
    refine (key (hω w).le (hω₁ w) (w₁ w hw₀ hw) ((herr w hw).1.trans hδε)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only) hε.le
  · rw [hW]
    refine (key (hω w).le (hω₁ w) (w₂ j w hw₀ hw) (((herr w hw).2.1 j).trans hδ₁)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hC₁]) zero_le_one
  · have h₂ : ‖outgoingScaleMat 1 (outerExactPointWord .transition ε α L Ω b' w).2.2.1‖ =
        ‖(seedInnerCoefMap ε (W w)).2.2.1‖ := by
      rw [hW]
      congr 1
      funext i j
      rw [outgoingScaleMat_apply]
      simp [outgoingPotentialWeight]
    change ω 1 ε w * ‖outgoingScaleMat 1 (outerExactPointWord .transition ε α L Ω b' w).2.2.1‖ ≤ _
    rw [h₂]
    exact (key (c := C₂) (hω w).le (hω₁ w) ((w₄ w hw).trans_eq (mul_one _).symm)
      ((herr w hw).2.2.1.trans hδ₁)).trans (by linarith only [hC₁])
  · exact (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hε hJ) (norm_nonneg _)).trans (hrotε j)
  · have h₁ : ‖(seedInnerCoefMap ε (V w)).2.2.2‖ ≤ ε ^ (a + 1) := by
      refine (w₅ w hw).trans ?_
      calc _ ≤ (ε ^ 2)⁻¹ * ε ^ (a + 3) := mul_le_mul_of_nonneg_left (hrw w hw) (by positivity)
        _ = ε ^ (a + 1) := by
          rw [show a + 3 = 2 + (a + 1) by omega, pow_add, inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne')]
    change ‖(outerExactPointWord .transition ε α L Ω b' w).2.2.2‖ ≤ _
    rw [hW]
    have := norm_le_norm_add_norm_sub' (seedInnerCoefMap ε (W w)).2.2.2 (seedInnerCoefMap ε (V w)).2.2.2
    have h₂ : ε ^ (a + 2) ≤ ε ^ (a + 1) := hpow (by omega)
    calc _ ≤ 2 * ε ^ (a + 1) := by linarith only [this, h₁, h₂, (herr w hw).2.2.2]
      _ = (2 * ε) * ε ^ a := by ring
      _ ≤ 1 * ε ^ a := mul_le_mul_of_nonneg_right (by linarith only [hε₅, hμ₁, hε]) (by positivity)
      _ = _ := one_mul _
  · refine (seedInner_mem_domain hε.ne').mpr ?_
    change seedInnerPointEquiv hε.ne' (b' [] + outerExactShift v, u) ∈ _
    rw [hpt]
    exact (hb₁ v u hv hu).1
  · have hp' : seedInnerPointEquiv hε.ne' (b' [] + outerExactShift v, u) ∈
        finiteAcousticPointDomain .outgoing ε α L 0 := by
      rw [hpt]
      exact (hb₁ v u hv hu).1
    refine (seedInner_iteratedFDeriv_le hε hε₁ (Ω := Ω) hp' i).trans ?_
    rw [hpt]
    have h₁ := (hb₁ v u hv hu).2.1 i hi
    have h₂ : ((ε ^ 3)⁻¹) ^ i ≤ (ε ^ (3 * (M + 1)))⁻¹ := by
      rw [inv_pow, ← pow_mul]
      exact inv_anti₀ (pow_pos hε _) (hpow (Nat.mul_le_mul_left 3 hi))
    calc _ ≤ (ε ^ 2)⁻¹ * ((ε ^ K)⁻¹ * (ε ^ (3 * (M + 1)))⁻¹) := by gcongr
      _ = (ε ^ (2 + (K + 3 * (M + 1))))⁻¹ := by rw [pow_add, pow_add, mul_inv, mul_inv]
      _ ≤ _ := hΛ (by omega)

end NLW
