module

public import NLW.Acoustic.LogFacePlateauRows
public import NLW.Scalar.NarrowActualWeyl

import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Scalar.NarrowActualWeyl
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positivity rule for matrix symbols on the time line

Lemma B.8(i): a positive semidefinite matrix symbol whose jets in the rescaled covector are at most
`L H^(-1/100)` has a quadratic form bounded below by `-C H^(1 - 1/100)`. Proved here is the
consequence: integrated over the times, where the scale is at most `h → 0`, the forms of states of
bounded norm are eventually bounded below by any negative number.

* `eventually_re_matrix_pairing_ge`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "νs" => highSignedShiftMeasure
local notation "MatC" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- Plancherel on almost every time slice, in the radian normalization. -/
private theorem slices_norm_sq {u : Fin 2 → FT → ℂ}
    (hu : ∀ j, Measurable (u j) ∧ MemLp (u j) 2 MFT) {Z : ℝ → PairL²}
    (hZ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j, (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x))
      =ᵐ[volume] (𝓕 (Z t j) : Lp ℂ 2 volume)) :
    Integrable (fun t ↦ ‖Z t‖ ^ 2) ∧
      (∫ t, ‖Z t‖ ^ 2) = ((2 * Real.pi) ^ (3 : ℕ))⁻¹ * ∑ j, lpNorm (u j) 2 MFT ^ 2 := by
  let c : ℝ := (2 * Real.pi) ^ (3 : ℕ)
  have hi (j : Fin 2) : Integrable (fun p : FT ↦ ‖u j p‖ ^ 2) MFT := (hu j).2.norm.integrable_sq
  have hslice : ∀ᵐ t ∂(volume : Measure ℝ), ‖Z t‖ ^ 2 =
      ∑ j, c⁻¹ * ∫ ξ : Space, ‖u j (t, ξ)‖ ^ 2 := by
    filter_upwards [hZ] with t ht
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h₁ : ‖Z t j‖ ^ 2 = ∫ x : Space, ‖u j (t, (2 * Real.pi : ℝ) • x)‖ ^ 2 := by
      rw [← Lp.norm_fourier_eq (Z t j)]
      let g : Lp ℂ 2 (volume : Measure Space) := 𝓕 (Z t j)
      have hg : ‖g‖ = lpNorm g 2 volume := by
        rw [Lp.norm_def, toReal_eLpNorm]
      change ‖g‖ ^ 2 = _
      rw [hg, lpNorm_sq_eq_integral (Lp.aestronglyMeasurable g)]
      exact integral_congr_ae ((ht j).mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx.symm)
    rw [h₁]
    have h₂ := Measure.integral_comp_smul_of_nonneg volume (fun ξ : Space ↦ ‖u j (t, ξ)‖ ^ 2)
      (2 * Real.pi) (hR := Real.two_pi_pos.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at h₂
    exact h₂
  have hint : Integrable (fun t ↦ ∑ j, c⁻¹ * ∫ ξ : Space, ‖u j (t, ξ)‖ ^ 2) :=
    integrable_finsetSum _ fun j _ ↦ (hi j).integral_prod_left.const_mul _
  refine ⟨hint.congr (hslice.mono fun t ht ↦ ht.symm), ?_⟩
  rw [integral_congr_ae hslice, integral_finsetSum _ fun j _ ↦
    (hi j).integral_prod_left.const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← integral_prod _ (hi j),
    lpNorm_sq_eq_integral (hu j).1.aestronglyMeasurable]

/-- Lemma B.8(i), the lower bound: matrix symbols `q` at the scales `H`, zero at the times outside
`T`, positive semidefinite, equal to zero for positions outside a compact set, with jets at most `L
H^(-1/100)`, and with integrable kernels against the states. If `H ≤ h → 0` on `T`, then the real
parts of their forms on states of bounded norm are eventually at least any negative number. -/
theorem eventually_re_matrix_pairing_ge {K : Set Space} (hK : IsCompact K) {y₀ : Space} {L : ℝ}
    (hL : 0 ≤ L) {T : ℕ → Set ℝ} {H : ℕ → ℝ → ℝ} {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ m, 0 ≤ h m)
    (hH : ∀ m, ∀ t ∈ T m, 0 < H m t ∧ H m t ≤ h m) {q : ℕ → ℝ → Space → Space → MatC}
    (hq₀ : ∀ m, ∀ t ∉ T m, ∀ y z, q m t y z = 0) (hqy : ∀ m t z, q m t y₀ z = 0)
    (hj : ∀ m, ∀ t ∈ T m,
      NarrowWindowSymbolJets K y₀ (L * H m t ^ (-(1 / 100 : ℝ))) (q m t))
    (hp : ∀ m t y z, (q m t y z).PosSemidef) {u : Fin 2 → ℕ → FT → ℂ}
    (hum : ∀ i m, Measurable (u i m)) (hu : ∀ i m, MemLp (u i m) 2 MFT) {B : ℝ}
    (hB : ∀ i m, lpNorm (u i m) 2 MFT ≤ B)
    (hi : ∀ m i j, Integrable (highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ q m t y (H m t • ξ) i j)) (u j m) (u i m))
        (Measure.prod νs MFT)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, -ε ≤ (∑ i : Fin 2, ∑ j : Fin 2, graphJoinMidpointPairing νs
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ q m t y (H m t • ξ) i j))
        (u j m) (u i m)).re := by
  classical
  obtain ⟨C, hC, hW⟩ := NarrowWindowSymbolJets.exists_weyl hK hL
  have hT (m : ℕ) (t : ℝ) (ht : t ∈ T m) := hW (hH m t ht).1 (hj m t ht)
  choose W hWr _ hWl using hT
  let G (m : ℕ) (t : ℝ) : PairL² →L[ℂ] PairL² := if ht : t ∈ T m then W m t ht else 0
  -- outside the slab the scale is replaced by one
  let H' (m : ℕ) (t : ℝ) : ℝ := if t ∈ T m then H m t else 1
  have hqH (m : ℕ) (i j : Fin 2) : (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ q m t y (H' m t • ξ) i j)) = fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ q m t y (H m t • ξ) i j) := by
    funext t
    by_cases ht : t ∈ T m
    · simp only [H', ht, ite_true]
    · simp only [hq₀ m t ht]
  have hrep (m : ℕ) (t : ℝ) : RepresentsNarrowWindowWeyl y₀ (H' m t) (q m t) (G m t) := by
    by_cases ht : t ∈ T m
    · simp only [H', G, ht, ite_true, dite_true]
      exact hWr m t ht
    · have he : q m t = fun _ _ ↦ 0 := funext fun y ↦ funext fun z ↦ hq₀ m t ht y z
      simp only [H', G, ht, ite_false, dite_false, he]
      exact RepresentsNarrowWindowWeyl.zero hK y₀ one_pos
  have hB₀ : 0 ≤ B := lpNorm_nonneg.trans (hB 0 0)
  let c : ℝ := (2 * Real.pi) ^ (3 : ℕ)
  have hc : 0 < c := pow_pos Real.two_pi_pos 3
  have hlim : Tendsto (fun m ↦ C * h m ^ (1 - 1 / 100 : ℝ) * (2 * B ^ 2)) atTop (𝓝 0) := by
    have h₁ := (hh.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100))).const_mul C
    rw [Real.zero_rpow (by norm_num), mul_zero] at h₁
    simpa only [zero_mul] using h₁.mul_const (2 * B ^ 2)
  filter_upwards [hlim.eventually_le_const hε] with m hm
  obtain ⟨Z, hZ⟩ := exists_fourier_slices_of_memLp (u := fun j ↦ u j m)
    fun j ↦ ⟨hum j m, hu j m⟩
  obtain ⟨hZi, hZn⟩ := slices_norm_sq (fun j ↦ ⟨hum j m, hu j m⟩) hZ
  obtain ⟨hpi, hpe⟩ := sum_graphJoinMidpointPairing_eq_integral_narrowWindow (H := H' m) (hqy m)
    (.of_forall (hrep m)) hZ (fun i j ↦ by rw [hqH]; exact hi m i j)
  simp only [hqH] at hpe
  have hre : (∫ t, ⟪Z t, G m t (Z t)⟫_ℂ).re = ∫ t, (⟪Z t, G m t (Z t)⟫_ℂ).re :=
    (integral_re hpi).symm
  rw [hpe, Complex.smul_re, smul_eq_mul, hre]
  have hlow (t : ℝ) : -(C * h m ^ (1 - 1 / 100 : ℝ)) * ‖Z t‖ ^ 2 ≤ (⟪Z t, G m t (Z t)⟫_ℂ).re := by
    by_cases ht : t ∈ T m
    · simp only [G, ht, dite_true]
      refine le_trans ?_ (hWl m t ht (hp m t) (Z t))
      refine mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hC)) (sq_nonneg _)
      exact Real.rpow_le_rpow (hH m t ht).1.le (hH m t ht).2 (by norm_num)
    · have hz : (⟪Z t, G m t (Z t)⟫_ℂ).re = 0 := by
        have h₀ : G m t (Z t) = 0 := by
          simp only [G, ht, dite_false]
          rfl
        rw [h₀, inner_zero_right, Complex.zero_re]
      rw [hz]
      have h₀ := Real.rpow_nonneg (hh₀ m) (1 - 1 / 100 : ℝ)
      have h₁ : 0 ≤ C * h m ^ (1 - 1 / 100 : ℝ) * ‖Z t‖ ^ 2 := by positivity
      linarith only [h₁]
  have hint := integral_mono (hZi.const_mul (-(C * h m ^ (1 - 1 / 100 : ℝ)))) hpi.re hlow
  rw [integral_const_mul, hZn] at hint
  have hsum : ∑ j, lpNorm (u j m) 2 MFT ^ 2 ≤ 2 * B ^ 2 := by
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (pow_le_pow_left₀ lpNorm_nonneg (hB 0 m) 2)
      (pow_le_pow_left₀ lpNorm_nonneg (hB 1 m) 2)
  have h₁ := mul_le_mul_of_nonneg_left hint hc.le
  have h₂ : c * (-(C * h m ^ (1 - 1 / 100 : ℝ)) * (c⁻¹ * ∑ j, lpNorm (u j m) 2 MFT ^ 2)) =
      -(C * h m ^ (1 - 1 / 100 : ℝ) * ∑ j, lpNorm (u j m) 2 MFT ^ 2) := by
    field_simp
  have h₃ : C * h m ^ (1 - 1 / 100 : ℝ) * ∑ j, lpNorm (u j m) 2 MFT ^ 2 ≤ ε :=
    (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (Real.rpow_nonneg (hh₀ m) _))).trans hm
  refine le_trans ?_ h₁
  rw [h₂]
  exact neg_le_neg h₃

end NLW
