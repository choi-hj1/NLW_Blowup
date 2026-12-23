module

public import NLW.Acoustic.BaseFamilyOuterPrefixEstimate
import all NLW.Acoustic.BaseFamilyOuterPrefixEstimate
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.BaseFamilyOuterPrefixGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixReference
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import NLW.Acoustic.BaseFamilyOuterPrincipal

/-! # Auxiliary bounds for the word prefix estimate

Section 6.2, Proposition 6.3. Bounds for the explicit constants of the comparison in terms of one
master parameter, and the passage from small tangential derivatives of the initial section to a
small word norm. No prefix estimate for all small `ε` is stated: a polynomial bound `J ≤ ε⁻ᵖ` cannot
hold for the paper's exponentially large radius.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "ω" => mixedWordWeight
local notation "toL2" => shiftedAcousticArrayToL2
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereBaseFamilyOuterPrefixSmall :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

section Budget

variable {Λ C₀ m₀ w₀ c r J a Z ζ C : ℝ} {M l : ℕ}

private theorem differenceConstant_le (hZ : 24 ≤ Z) (hΛ₀ : 0 ≤ Λ) (hΛ : Λ ≤ Z) {n : ℕ}
    (hn : n ≤ M) (hcnt : mixedCompositionCount n ≤ Z) (hn₁ : (n : ℝ) + 1 ≤ Z) :
    outgoingDifferenceConstant Λ n ≤ Z ^ (2 * M + 3) := by
  have hZ₀ : 0 ≤ Z := by linarith only [hZ]
  have hZ₁ : 1 ≤ Z := by linarith only [hZ]
  have hb : (Λ + 1) ^ n ≤ (Z ^ 2) ^ M := by
    refine (pow_le_pow_left₀ (by positivity) (?_ : Λ + 1 ≤ Z ^ 2) n).trans
      (pow_le_pow_right₀ (one_le_pow₀ hZ₁) hn)
    nlinarith only [hΛ, hZ]
  have hc := mixedCompositionCount_nonneg n
  unfold outgoingDifferenceConstant
  calc
    _ ≤ Z * (Z * (Z * (Z ^ 2) ^ M)) := by gcongr
    _ = _ := by ring

private theorem coefficientSize_le (hZ : 24 ≤ Z) (hΛ₀ : 0 ≤ Λ) (hΛ : Λ ≤ Z) (hC₀ : C₀ ≤ Z)
    (hw : 0 < w₀) (hwZ : w₀⁻¹ ≤ Z) (hcnt : mixedCompositionCount M ≤ Z)
    (hM : (M : ℝ) + 1 ≤ Z) :
    outgoingCoefficientSize Λ C₀ w₀ M ≤ Z ^ (2 * M + 4) := by
  have hZ₀ : 0 ≤ Z := by linarith only [hZ]
  have hZ₁ : 1 ≤ Z := by linarith only [hZ]
  have hd := differenceConstant_le hZ hΛ₀ hΛ le_rfl hcnt hM
  have hq : C₀ * w₀⁻¹ ≤ Z ^ 2 := by
    calc
      _ ≤ Z * Z := mul_le_mul hC₀ hwZ (inv_nonneg.mpr hw.le) hZ₀
      _ = _ := by ring
  have h₁ : Z ^ 1 ≤ Z ^ (2 * M + 3) := pow_le_pow_right₀ hZ₁ (by omega)
  have h₂ : Z ^ 2 ≤ Z ^ (2 * M + 3) := pow_le_pow_right₀ hZ₁ (by omega)
  have h₃ : 3 * Z ^ (2 * M + 3) ≤ Z * Z ^ (2 * M + 3) :=
    mul_le_mul_of_nonneg_right (by linarith only [hZ]) (by positivity)
  have h₄ : Z ^ (2 * M + 4) = Z * Z ^ (2 * M + 3) := by ring
  rw [pow_one] at h₁
  unfold outgoingCoefficientSize
  linarith only [hd, hq, h₁, h₂, h₃, h₄, hΛ]

private theorem initialFactor_le (hZ : 24 ≤ Z) (hc : 0 < c) (hcZ : c⁻¹ ≤ Z)
    (hs₀ : 0 ≤ outgoingCoefficientSize Λ C₀ w₀ M)
    (hs : outgoingCoefficientSize Λ C₀ w₀ M ≤ Z ^ (2 * M + 4))
    (hcM : mixedCommutatorConstant M + 6 + 18 * (Fintype.card L : ℝ) ≤ Z) :
    outgoingInitialFactor Λ C₀ w₀ (c / 4) M ≤ Z ^ (2 * M + 8) := by
  have hZ₀ : 0 ≤ Z := by linarith only [hZ]
  have hZ₁ : 1 ≤ Z := by linarith only [hZ]
  have hcM₀ : 0 ≤ mixedCommutatorConstant M + 6 + 18 * (Fintype.card L : ℝ) := by
    have := mixedCommutatorConstant_nonneg M
    positivity
  have h₆ : 6 / (c / 4) ≤ Z ^ 2 := by
    calc
      _ = 24 * c⁻¹ := by field_simp; norm_num
      _ ≤ Z * Z := mul_le_mul hZ hcZ (inv_nonneg.mpr hc.le) hZ₀
      _ = _ := by ring
  have h₇ : 1 + outgoingCoefficientSize Λ C₀ w₀ M *
      (mixedCommutatorConstant M + 6 + 18 * (Fintype.card L : ℝ)) ≤ 1 + Z ^ (2 * M + 5) := by
    refine add_le_add le_rfl ((mul_le_mul hs hcM hcM₀ (by positivity)).trans_eq ?_)
    ring
  have h₈ := mul_le_mul h₆ h₇ (by positivity) (by positivity)
  have h₁ : (1 : ℝ) ≤ Z ^ (2 * M + 7) := one_le_pow₀ hZ₁
  have h₂ : Z ^ 2 ≤ Z ^ (2 * M + 7) := pow_le_pow_right₀ hZ₁ (by omega)
  have h₃ : 3 * Z ^ (2 * M + 7) ≤ Z * Z ^ (2 * M + 7) :=
    mul_le_mul_of_nonneg_right (by linarith only [hZ]) (by positivity)
  have h₄ : Z ^ (2 * M + 8) = Z * Z ^ (2 * M + 7) := by ring
  have h₅ : Z ^ 2 * (1 + Z ^ (2 * M + 5)) = Z ^ 2 + Z ^ (2 * M + 7) := by ring
  unfold outgoingInitialFactor
  linarith only [h₁, h₂, h₃, h₄, h₅, h₈]

/-- The exponent lost by the initial mixed words. -/
private def initialLoss (M : ℕ) : ℕ := (2 * M + 8) * M + 1

private theorem initialWords_le (hZ : 24 ≤ Z) (hζ : 0 ≤ ζ)
    (hΓ₀ : 0 ≤ outgoingInitialFactor Λ C₀ w₀ (c / 4) M)
    (hΓ : outgoingInitialFactor Λ C₀ w₀ (c / 4) M ≤ Z ^ (2 * M + 8)) :
    outgoingInitialFactor Λ C₀ w₀ (c / 4) M ^ M * (2 * ζ + ζ) ≤ Z ^ initialLoss M * ζ := by
  have hZ₀ : 0 ≤ Z := by linarith only [hZ]
  calc
    _ ≤ (Z ^ (2 * M + 8)) ^ M * (Z * ζ) := by
      refine mul_le_mul (pow_le_pow_left₀ hΓ₀ hΓ M) ?_ (by positivity) (by positivity)
      nlinarith only [hZ, hζ]
    _ = _ := by unfold initialLoss; ring

private theorem inv_le_of_inv_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x⁻¹ ≤ y) : y⁻¹ ≤ x :=
  (inv_le_comm₀ hx hy).mp h

end Budget

/-- Small tangential derivatives of the initial section give a small word
norm. -/
theorem finiteAcousticWordBound_of_small_words {J σ : ℝ} {l : ℕ}
    {g₀ : List L → C(X, Vec)}
    (hgd : ∀ q : List L, q.length < l → ∀ (j : L) (s : ℝ),
      HasDerivAt (fun r ↦ (g₀ q).comp (finiteAcousticTangentialFlow J j r))
        ((g₀ (j :: q)).comp (finiteAcousticTangentialFlow J j s)) s)
    (hgσ : ∀ q : List L, q.length ≤ l → ‖g₀ q‖ ≤ σ) :
    FiniteAcousticWordBound J l (toL2 (g₀ []))
      (√(((graphWordsThrough L l).card : ℝ) * (6 * σ ^ 2 * outerTransverseVolume))) := by
  refine ⟨fun w ↦ toL2 (g₀ w), fun w hw ↦ ?_, Real.sqrt_le_sqrt ?_⟩
  · induction w with
    | nil => rfl
    | cons j w ih =>
      have hw' : w.length < l := hw
      exact ⟨_, ih hw'.le, hasShiftedAcousticTangentialDeriv_of_flow fun r x ↦
        (ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
          (hgd w hw' j r)⟩
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [norm_sq_shiftedAcousticArrayToL2]
    refine (integral_mono (integrable_of_continuous_outerTransverse (by fun_prop))
      (integrable_const (6 * σ ^ 2)) fun x ↦ ?_).trans_eq ?_
    · have hx (i : Fin 6) : |g₀ w x i| ≤ σ :=
        ((norm_le_pi_norm (g₀ w x) i).trans ((g₀ w).norm_coe_le_norm x)).trans
          (hgσ w (mem_graphWordsThrough.mp hw))
      calc
        _ ≤ ∑ _i : Fin 6, σ ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (neg_le_of_abs_le (hx i)) ((le_abs_self _).trans (hx i))
        _ = _ := by simp
    · rw [integral_const, smul_eq_mul, outerTransverseVolume, mul_comm]

end NLW
