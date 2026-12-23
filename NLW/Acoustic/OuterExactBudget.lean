module

public import NLW.Acoustic.OuterExactApriori
import NLW.Acoustic.BaseFamilyOuterPrefixSmall
import all NLW.Acoustic.BaseFamilyOuterPrefixSmall
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.OuterExactInitial
import all NLW.Acoustic.OuterExactApriori

/-! # The scalar conditions of the comparison estimate

Section 6.2, Proposition 6.3: the choice of the exponent `K₀`, which absorbs all polynomial losses.
When every coefficient bound, every inverse weight and the growth factor are at most a master
parameter `Z`, data and residual below a fixed power of `Z⁻¹` satisfy the smallness conditions of
the comparison estimate. The radius of the sphere is not among these quantities.
-/

public section

namespace NLW

open Set

local notation "L" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "𝒲" => graphWordsThrough MixedLetter

/-- The exponent of the bootstrap size of the short words. -/
def outerExactShortExponent (M B₀ : ℕ) : ℕ := 2 * M + 8 + B₀

/-- The power of `Z⁻¹` which data and residual must beat. -/
def outerExactLoss (M B₀ : ℕ) : ℕ :=
  2 * M + 2 * ((2 * M + 8) * M + 1) + 2 * outerExactShortExponent M B₀ + 21

variable {ε Λ C w₀ c r θ Gr T K Z ζ : ℝ} {M l low : ℕ}

private theorem finalEnergy_le_budget (hZ : 24 ≤ Z) (hε : 0 < ε) (hεZ : ε⁻¹ ≤ Z)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hTZ : T ≤ Z) (hGrZ : Gr ≤ Z)
    (hs₀ : 0 ≤ outgoingCoefficientSize Λ C w₀ M)
    (hs : outgoingCoefficientSize Λ C w₀ M ≤ Z ^ (2 * M + 4))
    (hH₀ : 0 ≤ outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M)
    (hH : outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M ≤ Z ^ ((2 * M + 8) * M + 1) * ζ)
    (hcard : ((𝒲 l).card : ℝ) ≤ Z) (hrate : outerExactRate l C ≤ Z) :
    outerExactFinalEnergy ε Λ C w₀ (c / 4) ζ ζ Gr T M l ≤
      Z ^ (2 * M + 2 * ((2 * M + 8) * M + 1) + 11) * ζ ^ 2 := by
  have hZ₀ : 0 ≤ Z := by linarith only [hZ]
  have hZ₁ : 1 ≤ Z := by linarith only [hZ]
  have hr₀ := outerExactRate_nonneg l hC
  set iL := (2 * M + 8) * M + 1 with hiL
  have hε₂ : (ε ^ 2)⁻¹ / 2 ≤ Z ^ 2 := by
    have h : (ε ^ 2)⁻¹ ≤ Z ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hεZ 2
    have h₀ : 0 ≤ Z ^ 2 := by positivity
    linarith only [h, h₀]
  have hε₀ : 0 ≤ (ε ^ 2)⁻¹ / 2 := by positivity
  have h₁ : outerExactInitialEnergy ε Λ C w₀ M l (outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M) ≤
      Z ^ (2 * M + 2 * iL + 9) * ζ ^ 2 := by
    unfold outerExactInitialEnergy
    calc
      _ ≤ Z * (Z ^ 2 * Z ^ (2 * M + 4) * (Z ^ iL * ζ) ^ 2 * Z ^ 2) := by
        have h216 : (216 : ℝ) ≤ Z ^ 2 := by nlinarith only [hZ]
        gcongr
      _ = _ := by ring
  have h₂ : outerExactRate l C * ζ ^ 2 * ((ε ^ 2)⁻¹ / 2) * T ≤ Z ^ 4 * ζ ^ 2 := by
    calc
      _ ≤ Z * ζ ^ 2 * Z ^ 2 * Z := by gcongr
      _ = _ := by ring
  have h₃ : Z ^ 4 * ζ ^ 2 ≤ Z ^ (2 * M + 2 * iL + 9) * ζ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ₁ (by omega)) (sq_nonneg _)
  have h₄ : 2 * (Z ^ (2 * M + 2 * iL + 9) * ζ ^ 2) ≤ Z * (Z ^ (2 * M + 2 * iL + 9) * ζ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [hZ]) (by positivity)
  unfold outerExactFinalEnergy
  calc
    _ ≤ Z * (Z * (Z ^ (2 * M + 2 * iL + 9) * ζ ^ 2)) := by
      refine mul_le_mul hGrZ (by linarith only [h₁, h₂, h₃, h₄]) ?_ hZ₀
      refine add_nonneg ?_ (by positivity)
      unfold outerExactInitialEnergy
      positivity
    _ = _ := by ring

/-- Section 6.2, the smallness conditions of `exists_outerExact_evolution` with `σ = ρ = ζ` and `κ =
Z ^ (-q)`, when all other quantities are at most `Z` and `ζ` is at most `Z ^ (-outerExactLoss M
B₀)`. -/
theorem outerExact_budget {B₀ : ℕ} (hZ : 24 ≤ Z) (hε : 0 < ε) (hεZ : ε⁻¹ ≤ Z)
    (hΛ₀ : 0 ≤ Λ) (hΛ : Λ ≤ Z) (hC : 0 < C) (hCZ : C ≤ Z) (hCi : C⁻¹ ≤ Z)
    (hw : 0 < w₀) (hwZ : w₀⁻¹ ≤ Z) (hc : 0 < c) (hcZ : c⁻¹ ≤ Z) (hr : 0 < r) (hrZ : r⁻¹ ≤ Z)
    (hθ : 0 < θ) (hθZ : θ⁻¹ ≤ Z) (hT : 0 ≤ T) (hTZ : T ≤ Z) (hGrZ : Gr ≤ Z)
    (hK : 0 < K) (hKZ : K ≤ Z) (hlM : l ≤ M) (hlow : low ≤ M)
    (hcM : mixedCompositionCount M ≤ Z) (hcl : mixedCompositionCount l ≤ Z)
    (hclow : mixedCompositionCount low ≤ Z) (hMZ : (M : ℝ) + 1 ≤ Z)
    (hcomm : mixedCommutatorConstant M + 6 + 18 * (Fintype.card L : ℝ) ≤ Z)
    (hcard : ((𝒲 l).card : ℝ) ≤ Z) (hcard' : ((𝒲 low).card : ℝ) ≤ Z)
    (hrate : outerExactRate l C ≤ Z)
    (hζ : 0 ≤ ζ) (hζZ : ζ ≤ (Z ^ outerExactLoss M B₀)⁻¹) :
    let κ := (Z ^ outerExactShortExponent M B₀)⁻¹
    0 < κ ∧ κ ≤ 1 ∧ κ ≤ r ∧ κ ≤ (Z ^ B₀)⁻¹ ∧
      θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low) * κ ≤ C * w₀ ∧
      outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M ≤ 1 ∧
      outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M ≤ r ∧
      ((𝒲 low).card : ℝ) * outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M < κ * w₀ ∧
      K * outerExactFinalEnergy ε Λ C w₀ (c / 4) ζ ζ Gr T M l <
        c / 4 * (w₀ * (κ * w₀ / ((𝒲 low).card : ℝ))) ^ 2 := by
  intro κ
  set q := outerExactShortExponent M B₀ with hq
  set iL := (2 * M + 8) * M + 1 with hiL
  have hqd : q = 2 * M + 8 + B₀ := rfl
  have hloss : outerExactLoss M B₀ = 2 * M + 2 * iL + 2 * q + 21 := rfl
  have hZp : 0 < Z := by linarith only [hZ]
  have hZ₁ : 1 ≤ Z := by linarith only [hZ]
  have hZlt : 1 < Z := by linarith only [hZ]
  have hs₀ := outgoingCoefficientSize_nonneg hΛ₀ hC.le hw M
  have hs := coefficientSize_le hZ hΛ₀ hΛ hCZ hw hwZ hcM hMZ
  have hΓ₀ : 0 ≤ outgoingInitialFactor Λ C w₀ (c / 4) M :=
    zero_le_one.trans (one_le_outgoingInitialFactor hΛ₀ hC.le hw (by positivity) M)
  have hΓ := initialFactor_le hZ hc hcZ hs₀ hs hcomm
  have hH : outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M ≤ Z ^ iL * ζ :=
    initialWords_le hZ hζ hΓ₀ hΓ
  have hH₀ : 0 ≤ outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M := by
    unfold outerExactInitialSize
    positivity
  have hF := finalEnergy_le_budget (l := l) hZ hε hεZ hC.le hT hTZ hGrZ hs₀ hs hH₀ hH hcard
    hrate
  have hinv {i j : ℕ} (hij : i ≤ j) : (Z ^ j)⁻¹ ≤ (Z ^ i)⁻¹ :=
    inv_anti₀ (pow_pos hZp i) (pow_le_pow_right₀ hZ₁ hij)
  have hcancel {i j : ℕ} (hij : i ≤ j) : Z ^ i * (Z ^ j)⁻¹ = (Z ^ (j - i))⁻¹ := by
    have h : Z ^ j = Z ^ i * Z ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [h]
    field_simp
  have hri : Z⁻¹ ≤ r := inv_le_of_inv_le hr hZp hrZ
  have hci : Z⁻¹ ≤ c := inv_le_of_inv_le hc hZp hcZ
  have hwi : Z⁻¹ ≤ w₀ := inv_le_of_inv_le hw hZp hwZ
  have hCi' : Z⁻¹ ≤ C := inv_le_of_inv_le hC hZp hCi
  have hZi : 0 < Z⁻¹ := inv_pos.mpr hZp
  have hZi₁ : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ₁
  have hκ₀ : 0 < κ := inv_pos.mpr (pow_pos hZp _)
  have hκZ : κ ≤ Z⁻¹ := (hinv (by omega : 1 ≤ q)).trans_eq (by rw [pow_one])
  have hHs {j : ℕ} (hj : iL + j ≤ outerExactLoss M B₀) :
      outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M ≤ (Z ^ j)⁻¹ := by
    refine hH.trans ((mul_le_mul_of_nonneg_left hζZ (by positivity)).trans ?_)
    rw [hcancel (by omega)]
    exact hinv (by omega)
  have hH₁ : outerExactInitialSize Λ C w₀ (c / 4) ζ ζ M ≤ Z⁻¹ :=
    (hHs (j := 1) (by omega)).trans_eq (by rw [pow_one])
  have hκw : (Z ^ (q + 1))⁻¹ ≤ κ * w₀ := by
    rw [pow_succ, mul_inv]
    exact mul_le_mul_of_nonneg_left hwi hκ₀.le
  refine ⟨hκ₀, hκZ.trans hZi₁, hκZ.trans hri, hinv (by omega), ?_, hH₁.trans hZi₁, hH₁.trans hri,
    ?_, ?_⟩
  · have hl₁ : (l : ℝ) + 1 ≤ Z := (add_le_add (Nat.cast_le.mpr hlM) le_rfl).trans hMZ
    have hlow₁ : (low : ℝ) + 1 ≤ Z := (add_le_add (Nat.cast_le.mpr hlow) le_rfl).trans hMZ
    have hd := add_le_add (differenceConstant_le hZ hΛ₀ hΛ hlM hcl hl₁)
      (differenceConstant_le hZ hΛ₀ hΛ hlow hclow hlow₁)
    have hd' : outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low ≤
        Z ^ (2 * M + 4) := by
      have h₁ : 2 * Z ^ (2 * M + 3) ≤ Z * Z ^ (2 * M + 3) :=
        mul_le_mul_of_nonneg_right (by linarith only [hZ]) (by positivity)
      have h₂ : Z ^ (2 * M + 4) = Z * Z ^ (2 * M + 3) := by ring
      linarith only [hd, h₁, h₂]
    have hd₀ : 0 ≤ outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low :=
      add_nonneg (outgoingDifferenceConstant_nonneg hΛ₀ l)
        (outgoingDifferenceConstant_nonneg hΛ₀ low)
    have hθd : θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low) ≤
        Z ^ (2 * M + 6) :=
      (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hθ.le) hθZ 2) hd' hd₀
        (by positivity)).trans_eq (by ring)
    calc
      _ ≤ Z ^ (2 * M + 6) * (Z ^ q)⁻¹ := mul_le_mul_of_nonneg_right hθd hκ₀.le
      _ = (Z ^ (q - (2 * M + 6)))⁻¹ := hcancel (by omega)
      _ ≤ (Z ^ 2)⁻¹ := hinv (by omega)
      _ = Z⁻¹ * Z⁻¹ := by rw [pow_two, mul_inv]
      _ ≤ _ := mul_le_mul hCi' hwi hZi.le hC.le
  · refine lt_of_lt_of_le ?_ hκw
    calc
      _ ≤ Z * (Z ^ (q + 3))⁻¹ := mul_le_mul hcard' (hHs (by omega)) hH₀ hZp.le
      _ = Z ^ 1 * (Z ^ (q + 3))⁻¹ := by rw [pow_one]
      _ = (Z ^ (q + 3 - 1))⁻¹ := hcancel (by omega)
      _ < _ := inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ hZlt (by omega))
  · have hN₀ : (0 : ℝ) < ((𝒲 low).card : ℝ) := by
      have h : [] ∈ 𝒲 low := mem_graphWordsThrough.mpr (Nat.zero_le _)
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨[], h⟩)
    have hc₄ : (Z ^ 2)⁻¹ ≤ c / 4 := by
      have h₄ : Z⁻¹ ≤ 1 / 4 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by linarith only [hZ])
      have h := mul_le_mul hci h₄ hZi.le hc.le
      calc
        _ = Z⁻¹ * Z⁻¹ := by rw [pow_two, mul_inv]
        _ ≤ c * (1 / 4) := h
        _ = _ := by ring
    have hbase : (Z ^ (q + 3))⁻¹ ≤ w₀ * (κ * w₀ / ((𝒲 low).card : ℝ)) := by
      have h₁ : (Z ^ (q + 2))⁻¹ ≤ κ * w₀ / ((𝒲 low).card : ℝ) := by
        rw [le_div_iff₀ hN₀]
        calc
          _ ≤ (Z ^ (q + 2))⁻¹ * Z := mul_le_mul_of_nonneg_left hcard' (by positivity)
          _ = Z ^ 1 * (Z ^ (q + 2))⁻¹ := by rw [pow_one, mul_comm]
          _ = (Z ^ (q + 2 - 1))⁻¹ := hcancel (by omega)
          _ ≤ _ := hκw
      calc
        _ = Z⁻¹ * (Z ^ (q + 2))⁻¹ := by rw [← mul_inv]; ring_nf
        _ ≤ _ := mul_le_mul hwi h₁ (by positivity) hw.le
    have hζ₁ : ζ ≤ 1 := hζZ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hZ₁))
    have hsq : ζ ^ 2 ≤ (Z ^ outerExactLoss M B₀)⁻¹ := by
      refine le_trans ?_ hζZ
      nlinarith only [hζ, hζ₁]
    have hF₀ : 0 ≤ Z ^ (2 * M + 2 * iL + 11) * ζ ^ 2 := by positivity
    calc
      _ ≤ Z * (Z ^ (2 * M + 2 * iL + 11) * ζ ^ 2) :=
        (mul_le_mul_of_nonneg_left hF hK.le).trans (mul_le_mul_of_nonneg_right hKZ hF₀)
      _ = Z ^ (2 * M + 2 * iL + 12) * ζ ^ 2 := by ring
      _ ≤ Z ^ (2 * M + 2 * iL + 12) * (Z ^ outerExactLoss M B₀)⁻¹ :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Z ^ (outerExactLoss M B₀ - (2 * M + 2 * iL + 12)))⁻¹ := hcancel (by omega)
      _ < (Z ^ (2 * q + 8))⁻¹ :=
        inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ hZlt (by omega))
      _ = (Z ^ 2)⁻¹ * ((Z ^ (q + 3))⁻¹) ^ 2 := by
        rw [inv_pow, ← mul_inv, ← pow_mul, ← pow_add]
        congr 2
        omega
      _ ≤ _ := mul_le_mul hc₄ (pow_le_pow_left₀ (by positivity) hbase 2) (by positivity)
        (by positivity)

end NLW
