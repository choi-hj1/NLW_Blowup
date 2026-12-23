module

public import NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # The bulk of the summed weighted energies

Section 6.2, Proposition 6.3. At each point the bulk terms of the energies of all weighted mixed
words through order `l` are at most a constant times the sum of the squares of these words, plus the
squared residual. The constant depends only on `l` and on the constant of the reference coefficients
in (6.9).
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
local notation "ω" => mixedWordWeight
local notation "𝒲" => graphWordsThrough MixedLetter

private theorem abs_dotProduct_le_norm (u v : Vec) : |u ⬝ᵥ v| ≤ 6 * ‖u‖ * ‖v‖ := by
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 6, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

private theorem norm_sq_le_sum_sq (u : Vec) : ‖u‖ ^ 2 ≤ ∑ i, u i ^ 2 := by
  have h : ‖u‖ ≤ √(∑ i, u i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i ↦ u i ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i))
  calc
    _ ≤ √(∑ i, u i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Section 6.2: the constant in the differential inequality for the summed energy, in terms of the
order and the reference constant only. -/
noncomputable def outgoingPrefixRate (l : ℕ) (C : ℝ) : ℝ :=
  72 * C * (3 + (Fintype.card L : ℝ)) +
    ((𝒲 l).card : ℝ) * (24 * mixedCommutatorConstant l * C + 6) + 6

theorem six_le_outgoingPrefixRate (l : ℕ) {C : ℝ} (hC : 0 ≤ C) : 6 ≤ outgoingPrefixRate l C := by
  have := mixedCommutatorConstant_nonneg l
  unfold outgoingPrefixRate
  have h : 0 ≤ 72 * C * (3 + (Fintype.card L : ℝ)) +
    ((𝒲 l).card : ℝ) * (24 * mixedCommutatorConstant l * C + 6) := by positivity
  linarith only [h]

variable {lam tau C D κ ρ J w₀ : ℝ} {low l : ℕ} {A A₀ R R₀ : Jet Mat} {S S₀ : L → Jet Mat}
  {f u : Jet Vec} {t : ℝ} {x : X}

/-- Section 6.2, Proposition 6.3: the pointwise bulk estimate for the sum over all weighted mixed
words through order `l`. The coefficient difference enters only through the smallness condition `D *
κ ≤ C * w₀`, where `κ` bounds the short words of the solution and `w₀` the weights from below. -/
theorem sum_weighted_bulk_le (hl : 0 < lam) (ht : 0 < tau) (hl₁ : lam ≤ 1) (ht₁ : tau ≤ 1)
    (hJ : 1 ≤ J) (hC : 0 ≤ C) (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (hw₀ : 0 < w₀) (hw₁ : w₀ ≤ 1) (hω : ∀ p : List MixedLetter, p.length ≤ l → w₀ ≤ ω lam tau p)
    (hl₂ : 1 ≤ l) (hlow : 1 ≤ low) (hcount : l + 1 < 2 * (low + 1))
    (hsmall : D * κ ≤ C * w₀)
    (href : OutgoingReferenceWordBounds lam tau C J l A₀ R₀ S₀ t x)
    (hdiff : ∀ N : ℝ, 0 ≤ N → (∀ p, p.length ≤ l → ‖u p t x‖ ≤ N) →
      OutgoingCoefficientWordDifference D κ N low l A A₀ t x ∧
      OutgoingCoefficientWordDifference D κ N low l R R₀ t x ∧
      ∀ j, OutgoingCoefficientWordDifference D κ N low l (S j) (S₀ j) t x)
    (hul : ∀ p, p.length ≤ low → ‖u p t x‖ ≤ κ)
    (hf : ∀ p, p.length ≤ l → ‖f p t x‖ ≤ ρ)
    (hr : ∀ w : List MixedLetter, w.length ≤ l → ∀ M : ℝ, 0 ≤ M →
      (∀ q, q.length = w.length → ω lam tau q = ω lam tau w → ‖u q t x‖ ≤ M) →
      ∀ j, ‖u (some j :: w) t x - u (w ++ [some j]) t x‖ ≤
        (w.length : ℝ) * (J⁻¹ * tangentialBracketSize j) * M) :
    (∑ v ∈ 𝒲 l, (finiteAcousticDiskDensity (A [none] t x) (ω lam tau v • u v t x) +
      (∑ j, finiteAcousticDiskDensity (S j [some j] t x) (ω lam tau v • u v t x)) +
      2 * finiteAcousticDiskDensity (R [] t x) (ω lam tau v • u v t x) +
      2 * ((ω lam tau v • u v t x) ⬝ᵥ (ω lam tau v • mixedSource A R S f u v t x)))) ≤
    outgoingPrefixRate l C * (∑ v ∈ 𝒲 l, ∑ i, (ω lam tau v • u v t x) i ^ 2) +
      outgoingPrefixRate l C * ρ ^ 2 := by
  let U (v : List MixedLetter) : Vec := ω lam tau v • u v t x
  let Y := ∑ v ∈ 𝒲 l, ‖U v‖
  let Q := ∑ v ∈ 𝒲 l, ∑ i, U v i ^ 2
  let K := mixedCommutatorConstant l
  have hK : 0 ≤ K := mixedCommutatorConstant_nonneg l
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hQ₀ (v : List MixedLetter) : 0 ≤ ∑ i, U v i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun v _ ↦ hQ₀ v
  have hUn (v : List MixedLetter) : ‖U v‖ = ω lam tau v * ‖u v t x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mixedWordWeight_pos hl ht v)]
  have hUY (v : List MixedLetter) (hv : v.length ≤ l) : ‖U v‖ ≤ Y :=
    Finset.single_le_sum (f := fun v ↦ ‖U v‖) (fun _ _ ↦ norm_nonneg _)
      (mem_graphWordsThrough.mpr hv)
  let N := Y / w₀
  have hN : 0 ≤ N := div_nonneg hY hw₀.le
  have huN (p : List MixedLetter) (hp : p.length ≤ l) : ‖u p t x‖ ≤ N := by
    rw [le_div_iff₀ hw₀, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hω p hp) (norm_nonneg _)).trans
      ((hUn p).symm.le.trans (hUY p hp))
  obtain ⟨hA, hR, hS⟩ := hdiff N hN huN
  have hDC : D * κ ≤ C := hsmall.trans (mul_le_of_le_one_right hC hw₁)
  have hquad : D * κ * N ≤ C * Y := by
    calc
      _ ≤ C * w₀ * N := mul_le_mul_of_nonneg_right hsmall hN
      _ = _ := by dsimp only [N]; field_simp
  have hAt : ‖A [none] t x‖ ≤ 2 * C := by
    have h₀ := href.mass [none] (by simp) (by simpa using hl₂)
    simp only [mixedWordWeight, mul_one] at h₀
    have h₀' : ‖A₀ [none] t x‖ ≤ C := le_of_mul_le_mul_left (h₀.trans_eq (mul_comm _ _)) ht
    have h₁ := hA.low_le [none] (by simpa using hlow)
    have h₂ : ‖A [none] t x‖ ≤ ‖A₀ [none] t x‖ + ‖A [none] t x - A₀ [none] t x‖ :=
      norm_le_norm_add_norm_sub' _ _
    linarith only [h₀', h₁, h₂, hDC]
  have hSx (j : L) : ‖S j [some j] t x‖ ≤ 2 * C := by
    have h₀ := href.flux j [some j] (by simp) (by simpa using hl₂)
    simp only [mixedWordWeight, mul_one] at h₀
    have h₀' : ‖S₀ j [some j] t x‖ ≤ C := le_of_mul_le_mul_left (h₀.trans_eq (mul_comm _ _)) hl
    have h₁ := (hS j).low_le [some j] (by simpa using hlow)
    have h₂ : ‖S j [some j] t x‖ ≤ ‖S₀ j [some j] t x‖ +
      ‖S j [some j] t x - S₀ j [some j] t x‖ := norm_le_norm_add_norm_sub' _ _
    linarith only [h₀', h₁, h₂, hDC]
  have hR₂ : ‖R [] t x‖ ≤ 2 * C := by
    have h₀ := href.reaction [] (Nat.zero_le _)
    simp only [mixedWordWeight, one_mul] at h₀
    have h₁ := hR.low_le [] (Nat.zero_le _)
    have h₂ : ‖R [] t x‖ ≤ ‖R₀ [] t x‖ + ‖R [] t x - R₀ [] t x‖ :=
      norm_le_norm_add_norm_sub' _ _
    linarith only [h₀, h₁, h₂, hDC]
  have hdens {M : Mat} (hM : ‖M‖ ≤ 2 * C) (v : List MixedLetter) :
      finiteAcousticDiskDensity M (U v) ≤ 72 * C * ∑ i, U v i ^ 2 := by
    refine (disk_density_le_norm M (U v)).trans (mul_le_mul_of_nonneg_right ?_ (hQ₀ v))
    linarith only [hM]
  have hsrc (v : List MixedLetter) (hv : v.length ≤ l) :
      ‖ω lam tau v • mixedSource A R S f u v t x‖ ≤ ρ + K * (2 * C * Y) := by
    have h := weighted_mixedSource_le (f := f) hl ht hl₁ ht₁ hJ hC hD hκ hN hY hv hcount href hA hR
      hS (fun p hp ↦ (hUn p).symm.le.trans (hUY p hp)) hul huN (hr v hv)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mixedWordWeight_pos hl ht v)]
    refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (by linarith only [hquad]) hK))
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (mixedWordWeight_le_one hl ht hl₁ ht₁ v)).trans (hf v hv)
  have hword (v : List MixedLetter) (hv : v ∈ 𝒲 l) :
      finiteAcousticDiskDensity (A [none] t x) (U v) +
        (∑ j, finiteAcousticDiskDensity (S j [some j] t x) (U v)) +
        2 * finiteAcousticDiskDensity (R [] t x) (U v) +
        2 * (U v ⬝ᵥ (ω lam tau v • mixedSource A R S f u v t x)) ≤
      72 * C * (3 + (Fintype.card L : ℝ)) * (∑ i, U v i ^ 2) +
        12 * ‖U v‖ * (ρ + K * (2 * C * Y)) := by
    have hs : (∑ j, finiteAcousticDiskDensity (S j [some j] t x) (U v)) ≤
        (Fintype.card L : ℝ) * (72 * C * ∑ i, U v i ^ 2) := by
      refine (Finset.sum_le_sum fun j _ ↦ hdens (hSx j) v).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hd := (le_abs_self _).trans (abs_dotProduct_le_norm (U v)
      (ω lam tau v • mixedSource A R S f u v t x))
    have hd' := mul_le_mul_of_nonneg_left (hsrc v (mem_graphWordsThrough.mp hv))
      (by positivity : 0 ≤ 6 * ‖U v‖)
    linarith only [hdens hAt v, hs, hdens hR₂ v, hd, hd']
  have hYQ : Y ^ 2 ≤ ((𝒲 l).card : ℝ) * Q := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (𝒲 l) (fun _ ↦ (1 : ℝ)) (fun v ↦ ‖U v‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ norm_sq_le_sum_sq (U v))
      (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum hword
  have hrhs : (∑ v ∈ 𝒲 l, (72 * C * (3 + (Fintype.card L : ℝ)) * (∑ i, U v i ^ 2) +
      12 * ‖U v‖ * (ρ + K * (2 * C * Y)))) =
      72 * C * (3 + (Fintype.card L : ℝ)) * Q + 12 * Y * (ρ + K * (2 * C * Y)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hrhs] at hsum
  refine hsum.trans ?_
  change _ ≤ outgoingPrefixRate l C * Q + outgoingPrefixRate l C * ρ ^ 2
  have hcross : 12 * Y * ρ ≤ 6 * Y ^ 2 + 6 * ρ ^ 2 := by nlinarith only [sq_nonneg (Y - ρ)]
  have hYQ' := mul_le_mul_of_nonneg_left hYQ (by positivity : 0 ≤ 24 * K * C + 6)
  have hρ₆ := mul_le_mul_of_nonneg_right (six_le_outgoingPrefixRate l hC) (sq_nonneg ρ)
  have hrate : outgoingPrefixRate l C = 72 * C * (3 + (Fintype.card L : ℝ)) +
    ((𝒲 l).card : ℝ) * (24 * K * C + 6) + 6 := rfl
  have hmain : 72 * C * (3 + (Fintype.card L : ℝ)) * Q + (24 * K * C + 6) *
      (((𝒲 l).card : ℝ) * Q) ≤ outgoingPrefixRate l C * Q := by
    rw [hrate]
    nlinarith only [hQ]
  linarith only [hcross, hYQ', hρ₆, hmain]

end NLW
