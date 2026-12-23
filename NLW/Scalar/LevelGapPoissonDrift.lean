module

public import NLW.Scalar.LevelGapLowerRemainder

import all NLW.Scalar.AdjointDriftMoments
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelGapCommutatorDecomposition
import all NLW.Scalar.LevelGapDriftSlowBound
import all NLW.Scalar.LevelGapScheduledAction
import all NLW.Scalar.LevelGapPrincipalMoments
import all NLW.Scalar.LevelGapActualAnnulus
import all NLW.Scalar.LevelGapRealizedRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical Poisson row composed with the scaled graph drift -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))

private theorem fderiv_levelScaledGraphDriftAmplitude_apply
    (B : Fin 3 → ST → ℝ) (a H : ℝ) (z ξ v : Space) :
    fderiv ℝ (levelScaledGraphDriftAmplitude B a H z) ξ v =
      levelScaledGraphDriftAmplitude B a H z v := by
  let L : Space →L[ℝ] ℂ := (H : ℂ) •
    ((adjointGraphDriftMidpointCLM B a (adjointAngularFrequency z)).comp
      ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space))
  have hL : (L : Space → ℂ) = levelScaledGraphDriftAmplitude B a H z := by
    funext x
    simp only [L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, adjointGraphDriftMidpointCLM_apply,
      levelScaledGraphDriftAmplitude, adjointAngularFrequency_apply]
  rw [← hL, L.fderiv]

/-- The angular scaling belongs to the actual drift once. In cycles
frequency its midpoint derivative is the same scaled drift evaluated
on the covector increment. -/
theorem level_scaled_graph_poisson_amplitude_eq
    (B : Fin 3 → ST → ℝ) (a H : ℝ) (q : Space → Space → ℂ)
    (p : Space × Space) (ξ : Space) :
    let d := levelScaledGraphDriftAmplitude B a H
    levelScaledWeylPoissonAmplitude H q d p ξ = (H : ℂ)⁻¹ *
      (fderiv ℝ (q p.1) ξ p.2 * d p.2 ξ - q p.1 ξ * d p.2 p.1) := by
  intro d
  unfold levelScaledWeylPoissonAmplitude weylPairPoissonAmplitude
  rw [show fderiv ℝ (d p.2) ξ p.1 = d p.2 p.1 from
    fderiv_levelScaledGraphDriftAmplitude_apply B a H p.2 ξ p.1]
  congr 1
  field_simp [Complex.I_ne_zero]

private theorem fderiv_eq_zero_on_cutoff_exterior {H K : ℝ} {q : Space → ℂ}
    (hq : ∀ x, K < H * ‖x‖ → q x = 0) {x : Space} (hx : K < H * ‖x‖) :
    fderiv ℝ q x = 0 := by
  have he : q =ᶠ[nhds x] fun _ ↦ 0 := by
    have ho : IsOpen {y : Space | K < H * ‖y‖} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_norm)
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hq y hy
  rw [he.fderiv_eq]
  exact (hasFDerivAt_const (𝕜 := ℝ) (x := x) (0 : ℂ)).fderiv

/-- The physical Poisson factor is compact in its scaled covector.
A single shift envelope controls both its amplitude and increments
in that covector, including the atom of the metric complement. -/
theorem level_scaled_graph_poisson_amplitude_bounds
    (B : Fin 3 → ST → ℝ) (a : ℝ) {H K : ℝ} (hH : 0 < H) (hK : 0 ≤ K)
    (q : Space → Space → ℂ) (A : Space → ℝ) (hA : ∀ z, 0 ≤ A z)
    (hqS : ∀ z ξ, K < H * ‖ξ‖ → q z ξ = 0)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ A z)
    (hqL : ∀ z ξ η, ‖q z ξ - q z η‖ ≤ H * A z * ‖ξ - η‖)
    (hqd : ∀ z ξ, ‖fderiv ℝ (q z) ξ‖ ≤ H * A z)
    (hqdL : ∀ z ξ η, ‖fderiv ℝ (q z) ξ - fderiv ℝ (q z) η‖ ≤ H ^ 2 * A z * ‖ξ - η‖) :
    let d := levelScaledGraphDriftAmplitude B a H
    let D := levelGapDriftDensity B a
    let P := levelScaledWeylPoissonAmplitude H q d
    let W (p : Space × Space) := (2 + K) * A p.1 * D p.2 * (‖p.1‖ + ‖p.2‖)
    (∀ p ξ, K < H * ‖ξ‖ → P p ξ = 0) ∧
    (∀ p ξ, ‖P p ξ‖ ≤ W p) ∧
    (∀ p ξ η, ‖P p ξ - P p η‖ ≤ H * W p * ‖ξ - η‖) := by
  intro d D P W
  have hD (z : Space) : 0 ≤ D z := by dsimp only [D, levelGapDriftDensity]; positivity
  have hd₀ (z : Space) : d z 0 = 0 := by
    simp [d, levelScaledGraphDriftAmplitude, adjointGraphDriftAmplitude, adjointAngularFrequency_apply]
  have hdL (z ξ η : Space) : ‖d z ξ - d z η‖ ≤ H * D z * ‖ξ - η‖ :=
    norm_levelScaledGraphDriftAmplitude_sub_le B a hH.le z ξ η
  have hd (z ξ : Space) : ‖d z ξ‖ ≤ D z * (H * ‖ξ‖) := by
    simpa only [hd₀, sub_zero, mul_left_comm H, mul_assoc] using hdL z ξ 0
  have hP (p ξ) : P p ξ =
      (H : ℂ)⁻¹ * (fderiv ℝ (q p.1) ξ p.2 * d p.2 ξ - q p.1 ξ * d p.2 p.1) :=
    level_scaled_graph_poisson_amplitude_eq B a H q p ξ
  have hP₀ (p ξ) (hξ : K < H * ‖ξ‖) : P p ξ = 0 := by
    rw [hP, hqS _ _ hξ, fderiv_eq_zero_on_cutoff_exterior (hqS p.1) hξ]
    have hz : (0 : Space →L[ℝ] ℂ) p.2 = 0 := rfl
    simp only [hz, zero_mul, sub_zero, mul_zero]
  have hInv : ‖(H : ℂ)⁻¹‖ = H⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le]
  have hprec (p : Space × Space) (ξ : Space) :
      ‖fderiv ℝ (q p.1) ξ p.2‖ ≤ H * A p.1 * ‖p.2‖ :=
    ((fderiv ℝ (q p.1) ξ).le_opNorm p.2).trans
      (mul_le_mul_of_nonneg_right (hqd p.1 ξ) (norm_nonneg _))
  have hinc (p : Space × Space) (ξ η : Space) :
      ‖fderiv ℝ (q p.1) ξ p.2 - fderiv ℝ (q p.1) η p.2‖ ≤
        H ^ 2 * A p.1 * ‖ξ - η‖ * ‖p.2‖ := by
    change ‖(fderiv ℝ (q p.1) ξ - fderiv ℝ (q p.1) η) p.2‖ ≤ _
    exact ((fderiv ℝ (q p.1) ξ - fderiv ℝ (q p.1) η).le_opNorm p.2).trans
      (mul_le_mul_of_nonneg_right (hqdL p.1 ξ η) (norm_nonneg _))
  refine ⟨hP₀, ?_, ?_⟩
  · intro p ξ
    by_cases hξ : H * ‖ξ‖ ≤ K
    · rw [hP, norm_mul, hInv]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hH.le)).trans ?_
      simp only [norm_mul]
      have hs := add_le_add
        (mul_le_mul (hprec p ξ) ((hd p.2 ξ).trans (mul_le_mul_of_nonneg_left hξ (hD p.2)))
          (norm_nonneg (d p.2 ξ)) (mul_nonneg (mul_nonneg hH.le (hA p.1)) (norm_nonneg p.2)))
        (mul_le_mul (hq p.1 ξ) (hd p.2 p.1) (norm_nonneg (d p.2 p.1)) (hA p.1))
      refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hH.le)).trans ?_
      have he :
          H⁻¹ * (H * A p.1 * ‖p.2‖ * (D p.2 * K) + A p.1 * (D p.2 * (H * ‖p.1‖))) =
            (A p.1 * D p.2) * (K * ‖p.2‖ + ‖p.1‖) := by
        field_simp
      rw [he]
      have hp : 0 ≤ ‖p.1‖ := norm_nonneg _
      have ht : 0 ≤ ‖p.2‖ := norm_nonneg _
      refine (mul_le_mul_of_nonneg_left
        (show K * ‖p.2‖ + ‖p.1‖ ≤ (2 + K) * (‖p.1‖ + ‖p.2‖) by
          nlinarith only [hp, ht, mul_nonneg hK hp])
        (mul_nonneg (hA _) (hD _))).trans_eq (by dsimp only [W]; ring)
    · rw [hP₀ _ _ (lt_of_not_ge hξ), norm_zero]
      dsimp only [W]
      have ha := hA p.1
      have hb := hD p.2
      positivity
  · intro p ξ η
    let Q (x : Space) := fderiv ℝ (q p.1) x p.2
    let f := d p.2
    have hmain (x y : Space) :
        ‖Q x * f x - Q y * f y‖ ≤
          H ^ 2 * A p.1 * D p.2 * (1 + K) * ‖p.2‖ * ‖x - y‖ := by
      have hh (x y : Space) (hx : Q x ≠ 0) :
          ‖Q x * f x - Q y * f y‖ ≤
            H ^ 2 * A p.1 * D p.2 * (1 + K) * ‖p.2‖ * ‖x - y‖ := by
        have hx' : H * ‖x‖ ≤ K := le_of_not_gt fun h ↦ hx (by
          dsimp only [Q]
          rw [fderiv_eq_zero_on_cutoff_exterior (hqS p.1) h]
          rfl)
        rw [show Q x * f x - Q y * f y =
          (Q x - Q y) * f x + Q y * (f x - f y) by ring]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul]
        exact (add_le_add
          (mul_le_mul (hinc p x y) ((hd _ _).trans (mul_le_mul_of_nonneg_left hx' (hD _)))
            (norm_nonneg _) ((norm_nonneg _).trans (hinc p x y)))
          (mul_le_mul (hprec p y) (hdL _ _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (hprec p y)))).trans_eq (by ring)
      by_cases hx : Q x = 0
      · by_cases hy : Q y = 0
        · simp only [hx, hy, zero_mul, sub_zero, norm_zero]
          have ha := hA p.1
          have hb := hD p.2
          positivity
        · rw [norm_sub_rev]
          simpa only [norm_sub_rev y x] using hh y x hy
      · exact hh x y hx
    have hconst : ‖(q p.1 ξ - q p.1 η) * f p.1‖ ≤
        (H * A p.1 * ‖ξ - η‖) * (D p.2 * (H * ‖p.1‖)) := by
      rw [norm_mul]
      exact mul_le_mul (hqL _ _ _) (hd _ _) (norm_nonneg _) ((norm_nonneg _).trans (hqL _ _ _))
    rw [hP, hP, ← mul_sub, norm_mul, hInv]
    change H⁻¹ * ‖(Q ξ * f ξ - q p.1 ξ * f p.1) - (Q η * f η - q p.1 η * f p.1)‖ ≤ _
    rw [show (Q ξ * f ξ - q p.1 ξ * f p.1) - (Q η * f η - q p.1 η * f p.1) =
      (Q ξ * f ξ - Q η * f η) - (q p.1 ξ - q p.1 η) * f p.1 by ring]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hmain _ _) hconst))
      (inv_nonneg.mpr hH.le)).trans ?_
    have he :
        H⁻¹ * (H ^ 2 * A p.1 * D p.2 * (1 + K) * ‖p.2‖ * ‖ξ - η‖ +
          H * A p.1 * ‖ξ - η‖ * (D p.2 * (H * ‖p.1‖))) =
        ((H * A p.1 * D p.2) * ‖ξ - η‖) * ((1 + K) * ‖p.2‖ + ‖p.1‖) := by
      field_simp
    rw [he]
    have hp : 0 ≤ ‖p.1‖ := norm_nonneg _
    have ht : 0 ≤ ‖p.2‖ := norm_nonneg _
    refine (mul_le_mul_of_nonneg_left
      (show (1 + K) * ‖p.2‖ + ‖p.1‖ ≤ (2 + K) * (‖p.1‖ + ‖p.2‖) by
        nlinarith only [hp, ht, mul_nonneg hK hp])
      (mul_nonneg (mul_nonneg (mul_nonneg hH.le (hA _)) (hD _)) (norm_nonneg _))).trans_eq
      (by dsimp only [W]; ring)


/-- One high moment pays for a three-shift product. Only one of the
metric and drift factors needs its high moment in each summand. -/
theorem level_gap_triple_fifth_moment
    {μ ν τ : Measure Space} [SFinite μ] [SFinite ν] [SFinite τ]
    (A B C : Space → ℝ) (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z) (hC : ∀ z, 0 ≤ C z) (m : ℕ)
    (hA₀ : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) μ)
    (hB₀ : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 5) ν)
    (hC₀ : Integrable (fun z ↦ C z * (1 + ‖z‖) ^ 5) τ)
    (hAm' : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (m + 5)) μ)
    (hBm' : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ (m + 5)) ν)
    (hCm' : Integrable (fun z ↦ C z * (1 + ‖z‖) ^ (m + 5)) τ) :
    let s (p : (Space × Space) × Space) := ‖p.1.1‖ + ‖p.1.2‖ + ‖p.2‖
    let W (p : (Space × Space) × Space) := A p.1.1 * B p.1.2 * C p.2 * (1 + s p) ^ 5
    Integrable (fun p ↦ s p ^ m * W p) ((μ.prod ν).prod τ) ∧
      (∫ p, s p ^ m * W p ∂((μ.prod ν).prod τ)) ≤ (3 : ℝ) ^ m *
        (((∫ z, A z * (1 + ‖z‖) ^ (m + 5) ∂μ) * (∫ z, B z * (1 + ‖z‖) ^ 5 ∂ν)) *
            (∫ z, C z * (1 + ‖z‖) ^ 5 ∂τ) +
          ((∫ z, A z * (1 + ‖z‖) ^ 5 ∂μ) * (∫ z, B z * (1 + ‖z‖) ^ (m + 5) ∂ν)) *
            (∫ z, C z * (1 + ‖z‖) ^ 5 ∂τ) +
          ((∫ z, A z * (1 + ‖z‖) ^ 5 ∂μ) * (∫ z, B z * (1 + ‖z‖) ^ 5 ∂ν)) *
            (∫ z, C z * (1 + ‖z‖) ^ (m + 5) ∂τ)) := by
  intro s W
  let a (n : ℕ) (x : Space) := A x * (1 + ‖x‖) ^ n
  let b (n : ℕ) (x : Space) := B x * (1 + ‖x‖) ^ n
  let c (n : ℕ) (x : Space) := C x * (1 + ‖x‖) ^ n
  let S₁ (p : (Space × Space) × Space) := a (m + 5) p.1.1 * b 5 p.1.2 * c 5 p.2
  let S₂ (p : (Space × Space) × Space) := a 5 p.1.1 * b (m + 5) p.1.2 * c 5 p.2
  let S₃ (p : (Space × Space) × Space) := a 5 p.1.1 * b 5 p.1.2 * c (m + 5) p.2
  have hS₁ : Integrable S₁ ((μ.prod ν).prod τ) := (hAm'.mul_prod hB₀).mul_prod hC₀
  have hS₂ : Integrable S₂ ((μ.prod ν).prod τ) := (hA₀.mul_prod hBm').mul_prod hC₀
  have hS₃ : Integrable S₃ ((μ.prod ν).prod τ) := (hA₀.mul_prod hB₀).mul_prod hCm'
  have hSi : Integrable (fun p ↦ (3 : ℝ) ^ m * (S₁ p + S₂ p + S₃ p)) ((μ.prod ν).prod τ) :=
    ((hS₁.add hS₂).add hS₃).const_mul _
  have hs : Measurable s := (measurable_fst.fst.norm.add measurable_fst.snd.norm).add measurable_snd.norm
  have hWm : Measurable (fun p ↦ s p ^ m * W p) :=
    (hs.pow_const m).mul ((((hAm.comp measurable_fst.fst).mul (hBm.comp measurable_fst.snd)).mul
      (hCm.comp measurable_snd)).mul ((measurable_const.add hs).pow_const 5))
  have h₀ (p : (Space × Space) × Space) : 0 ≤ s p ^ m * W p := by
    have ha := hA p.1.1
    have hb := hB p.1.2
    have hc := hC p.2
    dsimp only [s, W]
    positivity
  have hle (p : (Space × Space) × Space) : s p ^ m * W p ≤ (3 : ℝ) ^ m * (S₁ p + S₂ p + S₃ p) := by
    let x := 1 + ‖p.1.1‖
    let y := 1 + ‖p.1.2‖
    let z := 1 + ‖p.2‖
    let L := max (max x y) z
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hy : 0 ≤ y := by dsimp only [y]; positivity
    have hz : 0 ≤ z := by dsimp only [z]; positivity
    have hp : 1 + s p ≤ x * y * z := by
      dsimp only [s, x, y, z]
      nlinarith only [mul_nonneg (norm_nonneg p.1.1) (norm_nonneg p.1.2),
        mul_nonneg (norm_nonneg p.1.1) (norm_nonneg p.2),
        mul_nonneg (norm_nonneg p.1.2) (norm_nonneg p.2),
        mul_nonneg (mul_nonneg (norm_nonneg p.1.1) (norm_nonneg p.1.2)) (norm_nonneg p.2)]
    have hL : s p ≤ 3 * L := by
      have h₁ : x ≤ L := (le_max_left x y).trans (le_max_left (max x y) z)
      have h₂ : y ≤ L := (le_max_right x y).trans (le_max_left (max x y) z)
      have h₃ : z ≤ L := le_max_right _ _
      dsimp only [x, y, z, s] at *
      linarith only [h₁, h₂, h₃]
    have hmax : L ^ m ≤ x ^ m + y ^ m + z ^ m := by
      dsimp only [L]
      rcases le_total (max x y) z with hl | hr
      · rw [max_eq_right hl]
        exact le_add_of_nonneg_left (add_nonneg (pow_nonneg hx _) (pow_nonneg hy _))
      · rw [max_eq_left hr]
        rcases le_total x y with hl | hr
        · rw [max_eq_right hl]
          exact (le_add_of_nonneg_left (pow_nonneg hx _)).trans (le_add_of_nonneg_right (pow_nonneg hz _))
        · rw [max_eq_left hr]
          exact (le_add_of_nonneg_right (pow_nonneg hy _)).trans (le_add_of_nonneg_right (pow_nonneg hz _))
    have hA₁ := hA p.1.1
    have hB₁ := hB p.1.2
    have hC₁ := hC p.2
    have hs₀ : 0 ≤ s p := by dsimp only [s]; positivity
    calc
      _ ≤ (3 * L) ^ m * (A p.1.1 * B p.1.2 * C p.2 * (x * y * z) ^ 5) :=
        mul_le_mul (pow_le_pow_left₀ hs₀ hL _) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hp _) (by positivity))
          (by positivity) (by positivity)
      _ ≤ (3 : ℝ) ^ m * (x ^ m + y ^ m + z ^ m) *
          (A p.1.1 * B p.1.2 * C p.2 * (x * y * z) ^ 5) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity)) (by positivity)
      _ = _ := by
        dsimp only [S₁, S₂, S₃, a, b, c]
        change _ = (3 : ℝ) ^ m * (A p.1.1 * x ^ (m + 5) * (B p.1.2 * y ^ 5) * (C p.2 * z ^ 5) +
          A p.1.1 * x ^ 5 * (B p.1.2 * y ^ (m + 5)) * (C p.2 * z ^ 5) +
          A p.1.1 * x ^ 5 * (B p.1.2 * y ^ 5) * (C p.2 * z ^ (m + 5)))
        rw [pow_add x, pow_add y, pow_add z, mul_pow, mul_pow]
        ring
  have hWi := hSi.mono_nonneg hWm.aestronglyMeasurable (.of_forall h₀) (.of_forall hle)
  refine ⟨hWi, (integral_mono hWi hSi hle).trans_eq ?_⟩
  have hS₁₂ : Integrable (fun p ↦ S₁ p + S₂ p) ((μ.prod ν).prod τ) := hS₁.add hS₂
  rw [integral_const_mul, integral_add hS₁₂ hS₃, integral_add hS₁ hS₂]
  have hInt (j k l : ℕ) :
      (∫ p : (Space × Space) × Space, a j p.1.1 * b k p.1.2 * c l p.2 ∂((μ.prod ν).prod τ)) =
        ((∫ x, a j x ∂μ) * (∫ x, b k x ∂ν)) * ∫ x, c l x ∂τ := by
    rw [integral_prod_mul (fun p : Space × Space ↦ a j p.1 * b k p.2) (c l), integral_prod_mul]
  dsimp only [S₁, S₂, S₃]
  rw [hInt, hInt, hInt]


private theorem poisson_drift_majorant
    {K u v w : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz : z ≤ u + v) :
    let s := u + v + w
    let b := (2 + K) * (u + v)
    (b * (K + (w + z) / 2) ≤ (2 + K) ^ 2 * (1 + s) ^ 5) ∧
      b * (w * (K + (w + z) / 2) + z) / 2 ≤ (2 + K) ^ 2 * (1 + s) ^ 5 := by
  intro s b
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hv₁ : 1 ≤ 1 + s := le_add_of_nonneg_right hs
  have hu' : u + v ≤ 1 + s := by dsimp only [s]; linarith only [hw]
  have hw' : w ≤ 1 + s := by dsimp only [s]; linarith only [hu, hv]
  have hz' : z ≤ 1 + s := hz.trans hu'
  have hb : b ≤ (2 + K) * (1 + s) :=
    mul_le_mul_of_nonneg_left hu' (by positivity)
  have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
  have hr : K + (w + z) / 2 ≤ K + (w + (u + v)) / 2 :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl hz) (by norm_num))
  have hr' : K + (w + z) / 2 ≤ (1 + K) * (1 + s) := by
    refine hr.trans ?_
    have hk := mul_nonneg hK hs
    have he : w + (u + v) = s := by dsimp only [s]; ring
    rw [he]
    nlinarith only [hs, hk, hK]
  have hrad : 0 ≤ K + (w + z) / 2 := by positivity
  have hpow (l : ℕ) (hl : l ≤ 5) : (1 + s) ^ l ≤ (1 + s) ^ 5 := pow_le_pow_right₀ hv₁ hl
  constructor
  · calc
      _ ≤ ((2 + K) * (1 + s)) * ((1 + K) * (1 + s)) :=
        mul_le_mul hb hr' hrad (by positivity)
      _ ≤ ((2 + K) * (1 + s)) * ((2 + K) * (1 + s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hK]) (by positivity))
          (by positivity)
      _ = (2 + K) ^ 2 * (1 + s) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow 2 (by decide)) (sq_nonneg _)
  · have hz'' : z ≤ (1 + s) ^ (2 : ℕ) := hz'.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hv₁ (show 1 ≤ (2 : ℕ) by decide))
    have hw'' : w * (K + (w + z) / 2) ≤ (1 + K) * (1 + s) ^ 2 := by
      exact (mul_le_mul hw' hr' hrad (by positivity)).trans_eq (by ring)
    have hsum : w * (K + (w + z) / 2) + z ≤ (2 + K) * (1 + s) ^ 2 := by
      exact (add_le_add hw'' hz'').trans_eq (by ring)
    calc
      _ ≤ b * (w * (K + (w + z) / 2) + z) :=
        div_le_self (by positivity) (by norm_num)
      _ ≤ ((2 + K) * (1 + s)) * ((2 + K) * (1 + s) ^ 2) :=
        mul_le_mul hb hsum (by positivity) (by positivity)
      _ = (2 + K) ^ 2 * (1 + s) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow 3 (by decide)) (sq_nonneg _)

private theorem measurable_linear_midpoint_poisson_amplitude
    {H : ℝ} {q d : Space → Space → ℂ}
    (hqm : Measurable (Function.uncurry q))
    (hqd : Measurable (fun zξ : Space × Space ↦ fderiv ℝ (q zξ.1) zξ.2))
    (hdm : Measurable (Function.uncurry d))
    (he : ∀ p ξ, levelScaledWeylPoissonAmplitude H q d p ξ = (H : ℂ)⁻¹ *
      (fderiv ℝ (q p.1) ξ p.2 * d p.2 ξ - q p.1 ξ * d p.2 p.1)) :
    Measurable (Function.uncurry (levelScaledWeylPoissonAmplitude H q d)) := by
  let zq := fun x : (Space × Space) × Space ↦ (x.1.1, x.2)
  let zd := fun x : (Space × Space) × Space ↦ (x.1.2, x.2)
  have hzq : Measurable zq := measurable_fst.fst.prodMk measurable_snd
  have hzd : Measurable zd := measurable_fst.snd.prodMk measurable_snd
  have hap : Measurable (fun x : (Space →L[ℝ] ℂ) × Space ↦ x.1 x.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have hv : Measurable (fun x : (Space × Space) × Space ↦ x.1.2) := measurable_fst.snd
  have h₁ : Measurable (fun x : (Space × Space) × Space ↦ fderiv ℝ (q x.1.1) x.2 x.1.2) :=
    hap.comp ((hqd.comp hzq).prodMk hv)
  have h₂ : Measurable (fun x : (Space × Space) × Space ↦ d x.1.2 x.2) := hdm.comp hzd
  have h₃ : Measurable (fun x : (Space × Space) × Space ↦ q x.1.1 x.2) := hqm.comp hzq
  have h₄ : Measurable (fun p : (Space × Space) × Space ↦ d p.1.2 p.1.1) :=
    hdm.comp (measurable_fst.snd.prodMk measurable_fst.fst)
  have h_eq : Function.uncurry (levelScaledWeylPoissonAmplitude H q d) =
      (fun p ↦ (H : ℂ)⁻¹ *
        (fderiv ℝ (q p.1.1) p.2 p.1.2 * d p.1.2 p.2 - q p.1.1 p.2 * d p.1.2 p.1.1)) :=
    funext fun p ↦ he p.1 p.2
  rw [h_eq]
  exact measurable_const.mul ((h₁.mul h₂).sub (h₃.mul h₄))

private theorem measurable_poisson_drift_product_error
    {pD : Space × Space → Space → ℂ} {d : Space → Space → ℂ}
    (hpm : Measurable (Function.uncurry pD))
    (hdm : Measurable (Function.uncurry d)) :
    Measurable (Function.uncurry (fun p : (Space × Space) × Space ↦
      weylPairCutoffProductRemainder pD d p.1 p.2)) := by
  have hP : Measurable (fun p : ((Space × Space) × Space) × Space ↦ p.1.1) := measurable_fst.fst
  have hZ : Measurable (fun p : ((Space × Space) × Space) × Space ↦ p.1.2) := measurable_fst.snd
  have hSum : Measurable (fun p : ((Space × Space) × Space) × Space ↦ p.1.1.1 + p.1.1.2) :=
    hP.fst.add hP.snd
  exact ((hpm.comp (hP.prodMk (measurable_snd.add (hZ.const_smul (1 / 2 : ℝ))))).mul
    (hdm.comp (hZ.prodMk (measurable_snd.sub (hSum.const_smul (1 / 2 : ℝ)))))).sub
      ((hpm.comp (hP.prodMk measurable_snd)).mul (hdm.comp (hZ.prodMk measurable_snd)))

/-- The ordered right drift on the realized Poisson factor has its exact
midpoint product and two square-integrable errors. The local operator
is of order (H) and the separated operator retains the active-count
reserve. All constants shown are moments of the cutoff and drift. -/
theorem exists_realized_gap_poisson_drift_remainder_rows
    {H : ℝ → ℝ} (hH : ∀ t, 0 < H t) (hHs : ContDiff ℝ ∞ H)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    {K width : ℕ → ℝ} (i : ℕ) {c M C : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < width i)
    (hEll : ∀ (a : ℝ) (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
      (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2) :
    ∃ ρ > (0 : ℝ), ∀ a, H a ≤ 1 → ∀ x₀,
      let lo := levelTransitionLo K width i
      let hi := levelTransitionHi K width i
      let K₀ := hi / Real.sqrt c
      let G := enlargedAnnularBand (H a) (K i) (C / 2)
      let q := levelMetricComplementWeylAmplitude H g lo hi a x₀
      Measurable (fun zξ : Space × Space ↦ fderiv ℝ (q zξ.1) zξ.2) →
      ∀ {B : Fin 3 → ST → ℝ} (b : Fin 3 → Sc) (_hb : ∀ j y, b j y = (B j (a, y) : ℂ)),
        let d := levelScaledGraphDriftAmplitude B a (H a)
        let D := levelGapDriftDensity B a
        let pD := levelScaledWeylPoissonAmplitude (H a) q d
        ∀ (A : Space → ℝ), Measurable A → (∀ z, 0 ≤ A z) →
        (∀ z ξ, ‖q z ξ‖ ≤ A z) →
        (∀ z ξ η, ‖q z ξ - q z η‖ ≤ H a * A z * ‖ξ - η‖) →
        (∀ z ξ, ‖fderiv ℝ (q z) ξ‖ ≤ H a * A z) →
        (∀ z ξ η, ‖fderiv ℝ (q z) ξ - fderiv ℝ (q z) η‖ ≤ H a ^ 2 * A z * ‖ξ - η‖) →
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
        Integrable (fun z ↦ D z * (1 + ‖z‖) ^ 5) volume →
        ∀ (n : ℕ),
        let m := 2 * (2 * n + 25)
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (m + 5)) Σ →
        Integrable (fun z ↦ D z * (1 + ‖z‖) ^ (m + 5)) volume →
        ∀ {L₀ L₁ D₀ D₁ : ℝ},
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₀ →
        (∫ z, D z * (1 + ‖z‖) ^ 5) ≤ L₁ →
        (∫ z, A z * (1 + ‖z‖) ^ (m + 5) ∂Σ) ≤ D₀ * (H a)⁻¹ ^ (2 * n + 25 + 6) →
        (∫ z, D z * (1 + ‖z‖) ^ (m + 5)) ≤ D₁ * (H a)⁻¹ ^ (2 * n + 25 + 6) →
        let μ := (Σ.prod volume).prod volume
        let s := fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2
        let principal (v : Space → ℂ) := levelMidpointShiftIntegral μ s (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) v
        ∃ R E : L² →L[ℂ] L²,
          ‖R‖ ≤ H a * (3 * (2 + K₀) ^ 2 * L₀ * L₁ ^ 2) ∧
          ‖E‖ ≤ (3 : ℝ) ^ m * ((2 + K₀) ^ 2 * (D₀ * L₁ ^ 2 + 2 * L₀ * L₁ * D₁)) *
            ρ⁻¹ ^ m * H a ^ (2 * n + 20) ∧
          (∀ u v : L², v =ᵐ[volume] G.indicator (⇑u) → R u = R v) ∧
          (∀ (v : Sc) (u : L²), u =ᵐ[volume] (v : Space → ℂ) →
            weylPairIntegral Σ volume pD (weylFourierOp volume d v) =ᵐ[volume]
              fun ξ ↦ principal v ξ + (R u + E u : L²) ξ) := by
  obtain ⟨ρ, hρ, hplateau⟩ :=
    exists_realized_gap_time_jet_poisson_buffer hH hHs.continuous i hc hM hcM hC hK hw hEll
  refine ⟨ρ, hρ, ?_⟩
  intro a hHa x₀ lo hi K₀ G q hqd B b hb d D pD A hAm hA hq hqL hq₁ hqdL
    hAi hDi n m hAmi hDmi L₀ L₁ D₀ D₁ hL₀ hL₁ hD₀ hD₁ μ s principal
  have hHp := hH a
  obtain ⟨hlo₀, hlo₁, hhi₀, _, _⟩ := levelTransition_bounds (zero_lt_one.trans_le hK) hw
  have hlo : 0 ≤ lo := (half_pos (zero_lt_one.trans_le hK)).le.trans hlo₀.le
  have hhi : lo < hi := hlo₁.trans hhi₀
  have hK₀ : 0 ≤ K₀ := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hqm : Measurable (Function.uncurry q) := measurable_scheduled_metric_amplitude hHs hg lo hi a x₀
  obtain ⟨hdm, hDm⟩ := measurable_level_gap_physical_drift (H := H a) b hb
  have hD (z : Space) : 0 ≤ D z := by dsimp only [D, levelGapDriftDensity]; positivity
  have hdz (z : Space) : d z 0 = 0 := by
    simp [d, levelScaledGraphDriftAmplitude, adjointGraphDriftAmplitude, adjointAngularFrequency_apply]
  have hdL (z ξ η : Space) : ‖d z ξ - d z η‖ ≤ H a * D z * ‖ξ - η‖ :=
    norm_levelScaledGraphDriftAmplitude_sub_le B a hHp.le z ξ η
  have hd (z ξ : Space) : ‖d z ξ‖ ≤ D z * (H a * ‖ξ‖) := by
    simpa only [hdz, sub_zero, mul_left_comm (H a), mul_assoc] using hdL z ξ 0
  have hqS (z ξ : Space) (h : K₀ < H a * ‖ξ‖) : q z ξ = 0 :=
    scheduled_metric_amplitude_eq_zero hc hlo hhi (fun y υ ↦ (hEll a y υ).1) x₀ z ξ h.le
  obtain ⟨hpS, hpB, hpL⟩ :=
    level_scaled_graph_poisson_amplitude_bounds B a hHp hK₀ q A hA hqS hq hqL hq₁ hqdL
  have hdm' : Measurable (Function.uncurry d) := hdm
  have hpm : Measurable (Function.uncurry pD) :=
    measurable_linear_midpoint_poisson_amplitude hqm hqd hdm'
      (level_scaled_graph_poisson_amplitude_eq B a (H a) q)
  let e (p : (Space × Space) × Space) := weylPairCutoffProductRemainder pD d p.1 p.2
  let size (p : (Space × Space) × Space) := ‖p.1.1‖ + ‖p.1.2‖ + ‖p.2‖
  let W (p : (Space × Space) × Space) := A p.1.1 * D p.1.2 * D p.2 * (1 + size p) ^ 5
  let J := (2 + K₀) ^ 2
  let B₀ (p : Space × Space) := (2 + K₀) * A p.1 * D p.2 * (‖p.1‖ + ‖p.2‖)
  have hJ : 0 ≤ J := sq_nonneg _
  have hs : Measurable s := (measurable_fst.fst.add measurable_fst.snd).add measurable_snd
  have hsize : Measurable size := (measurable_fst.fst.norm.add measurable_fst.snd.norm).add measurable_snd.norm
  have hWm : Measurable W :=
    (((hAm.comp measurable_fst.fst).mul (hDm.comp measurable_fst.snd)).mul
      (hDm.comp measurable_snd)).mul ((measurable_const.add hsize).pow_const 5)
  have hem : Measurable (Function.uncurry e) :=
    measurable_poisson_drift_product_error hpm hdm'
  have hsize₀ (p : (Space × Space) × Space) : 0 ≤ size p := by dsimp only [size]; positivity
  have hMa (p : (Space × Space) × Space) :=
    poisson_drift_majorant hK₀ (norm_nonneg p.1.1) (norm_nonneg p.1.2) (norm_nonneg p.2)
      (norm_nonneg (p.1.1 + p.1.2)) (norm_add_le p.1.1 p.1.2)
  have hweight (p : (Space × Space) × Space) :
      B₀ p.1 * D p.2 * (K₀ + (‖p.2‖ + ‖p.1.1 + p.1.2‖) / 2) ≤ J * W p := by
    have h := mul_le_mul_of_nonneg_left (hMa p).1
      (mul_nonneg (mul_nonneg (hA p.1.1) (hD p.1.2)) (hD p.2))
    exact (le_of_eq (by dsimp only [B₀]; ring)).trans (h.trans_eq (by dsimp only [J, W, size]; ring))
  have heB (p : (Space × Space) × Space) (ξ : Space) : ‖e p ξ‖ ≤ (H a * J) * W p := by
    have hh := norm_level_pair_scaled_drift_product_remainder_le hHp.le hHa hK₀ hD hpB hpL
      (fun p ξ h ↦ le_of_not_gt fun hξ ↦ h (hpS p ξ hξ)) hdz hdL p.1 p.2 ξ
    have h := mul_le_mul_of_nonneg_left (hMa p).2
      (mul_nonneg (mul_nonneg (mul_nonneg hHp.le (hA p.1.1)) (hD p.1.2)) (hD p.2))
    refine hh.trans ((le_of_eq ?_).trans (h.trans_eq ?_))
    · ring
    · dsimp only [J, W, size]
      ring
  have hflat (p : (Space × Space) × Space) (ξ : Space) (hsm : size p ≤ ρ / H a)
      (hx : ξ - (1 / 2 : ℝ) • s p ∉ G ∨ ξ + (1 / 2 : ℝ) • s p ∉ G) : e p ξ = 0 :=
    weyl_pair_cutoff_product_remainder_eq_zero_of_left_buffer
      (fun x hx p ξ hξ ↦ (hplateau a hHa x hx ξ hξ x₀).2 d p) p.1 p.2 ξ hsm hx
  obtain ⟨hWi, hW₀⟩ := level_gap_triple_fifth_moment A D D hAm hDm hDm hA hD hD 0
    hAi hDi hDi (by simpa only [Nat.zero_add] using hAi)
    (by simpa only [Nat.zero_add] using hDi) (by simpa only [Nat.zero_add] using hDi)
  obtain ⟨hWmi, hWmbound⟩ := level_gap_triple_fifth_moment A D D hAm hDm hDm hA hD hD m
    hAi hDi hDi hAmi hDmi hDmi
  have hWi' : Integrable W μ := by simpa only [pow_zero, one_mul] using hWi
  obtain ⟨R, E, hR, hE, hact, hIn, _⟩ := exists_level_midpoint_annular_split hHp hρ
    (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2)) hs hsize hsize₀ hem
      (measurable_const.mul hWm) (hWi'.const_mul (H a * J)) heB hflat
  have hA₀p (k : ℕ) : 0 ≤ ∫ z, A z * (1 + ‖z‖) ^ k ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (hA z) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg z)) k)
  have hD₀p (k : ℕ) : 0 ≤ ∫ z, D z * (1 + ‖z‖) ^ k :=
    integral_nonneg fun z ↦ mul_nonneg (hD z) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg z)) k)
  have hL₀p := (hA₀p 5).trans hL₀
  have hL₁p := (hD₀p 5).trans hL₁
  refine ⟨R, E, ?_, ?_, hIn, ?_⟩
  · simp only [Pi.mul_apply, integral_const_mul] at hR
    have h := mul_le_mul (mul_le_mul hL₀ hL₁ (hD₀p 5) hL₀p) hL₁ (hD₀p 5) (mul_nonneg hL₀p hL₁p)
    have hb := add_le_add (add_le_add h h) h
    simp only [pow_zero, one_mul, Nat.zero_add] at hW₀
    exact (hR.trans (mul_le_mul_of_nonneg_left (hW₀.trans hb) (mul_nonneg hHp.le hJ))).trans_eq
      (by dsimp only [J]; ring)
  · have hI : Integrable (fun p ↦ W p * size p ^ m) μ := by
      exact hWmi.congr (.of_forall fun p ↦ mul_comm (size p ^ m) (W p))
    have hEi : Integrable (fun p ↦ ((H a * J) * W p) * size p ^ m) μ := by
      simpa only [mul_assoc] using hI.const_mul (H a * J)
    have hbE := hE m hEi
    simp only [Pi.mul_apply, mul_assoc, integral_const_mul] at hbE
    let I := ∫ p, W p * size p ^ m ∂μ
    let reserve := (H a)⁻¹ ^ (2 * n + 25 + 6)
    have hA' := (hA₀p (m + 5)).trans hD₀
    have hD' := (hD₀p (m + 5)).trans hD₁
    have h₁ := mul_le_mul (mul_le_mul hD₀ hL₁ (hD₀p 5) hA') hL₁ (hD₀p 5) (mul_nonneg hA' hL₁p)
    have h₂ := mul_le_mul (mul_le_mul hL₀ hD₁ (hD₀p (m + 5)) hL₀p) hL₁ (hD₀p 5)
      (mul_nonneg hL₀p hD')
    have h₃ := mul_le_mul (mul_le_mul hL₀ hL₁ (hD₀p 5) hL₀p) hD₁ (hD₀p (m + 5)) (mul_nonneg hL₀p hL₁p)
    have hIeq : I = ∫ p, size p ^ m * W p ∂μ :=
      integral_congr_ae (.of_forall fun p ↦ mul_comm (W p) (size p ^ m))
    have hhigh : J * I ≤ (3 : ℝ) ^ m * (J * (D₀ * L₁ ^ 2 + 2 * L₀ * L₁ * D₁)) * reserve := by
      rw [hIeq]
      refine (mul_le_mul_of_nonneg_left (hWmbound.trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m))) hJ).trans_eq ?_
      change J * (3 ^ m * (D₀ * reserve * L₁ * L₁ + L₀ * (D₁ * reserve) * L₁ + L₀ * L₁ * (D₁ * reserve))) = _
      ring
    have heq : (H a / ρ) ^ m * (H a * (J * I)) = H a * ((H a / ρ) ^ m * (J * I)) := by
      rw [mul_left_comm]
    exact (hbE.trans_eq heq).trans (level_gap_principal_hill_active_exterior_power hHp hρ n hhigh)
  · intro v u hu
    have hBi : Integrable (fun p : (Space × Space) × Space ↦
        B₀ p.1 * D p.2 * (K₀ + (‖p.2‖ + ‖p.1.1 + p.1.2‖) / 2)) μ := by
      have hBm : Measurable B₀ :=
        (((measurable_const.mul (hAm.comp measurable_fst)).mul (hDm.comp measurable_snd)).mul
          (measurable_fst.norm.add measurable_snd.norm))
      have hrad : Measurable (fun p : (Space × Space) × Space ↦
          K₀ + (‖p.2‖ + ‖p.1.1 + p.1.2‖) / 2) :=
        measurable_const.add ((measurable_snd.norm.add (measurable_fst.fst.add measurable_fst.snd).norm).div_const _)
      refine (hWi'.const_mul J).mono_nonneg (((hBm.comp measurable_fst).mul (hDm.comp measurable_snd)).mul
        hrad).aestronglyMeasurable (.of_forall fun p ↦ ?_) (.of_forall hweight)
      have hA₁ := hA p.1.1
      have hD₁ := hD p.1.2
      have hD₂ := hD p.2
      dsimp only [B₀]
      positivity
    have hEl : (R u + E u : L²) =ᵐ[volume] levelMidpointShiftIntegral μ s e v :=
      (hact u).trans (level_midpoint_shift_integral_congr_ae hs (Lp.stronglyMeasurable u).measurable
        v.continuous.measurable hu)
    filter_upwards [hEl] with ξ hξ
    rw [hξ]
    exact weyl_pair_integral_comp_scaled_drift hHp.le hHa hK₀ hD hpm hdm
      v.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ v) hpB
      (fun p ξ h ↦ le_of_not_gt fun hξ ↦ h (hpS p ξ hξ)) hd hBi ξ

/-- The two ordered time-jet split operators act on the exact Schwartz
displacement. The right product enters the first free row and the left
product enters the third row of the ordered gap identity. -/
theorem realized_gap_time_jet_schwartz_remainders
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a : ℝ} {x₀ : Space}
    {B : Fin 3 → ST → ℝ} (hH : 0 < H a) (hH₁ : H a ≤ 1)
    (b : Fin 3 → Sc) (hb : ∀ j y, b j y = (B j (a, y) : ℂ))
    (A : Space → ℝ) (hA : ∀ z, 0 ≤ A z)
    (v : Sc) (u : L²) (hu : u =ᵐ[volume] (v : Space → ℂ))
    (R E : ℝ → L² →L[ℂ] L²) :
    let q := levelMetricComplementTimeJetAmplitude H g lo hi a x₀ 1
    let d := levelScaledGraphDriftAmplitude B a (H a)
    let D := levelGapDriftDensity B a
    let e (ε : ℝ) (p : Space × Space) (x : Space) :=
      q p.1 (x + (ε / 2) • p.2) * d p.2 (x - (ε / 2) • p.1) - q p.1 x * d p.2 x
    let M := weylPairIntegral Σ volume (fun p ξ ↦ q p.1 ξ * d p.2 ξ) v
    Measurable (Function.uncurry q) →
    (∀ z ξ, ‖q z ξ‖ ≤ A z) →
    Integrable (fun z ↦ A z * (1 + ‖z‖)) Σ →
    Integrable (fun z ↦ D z * (1 + ‖z‖)) volume →
    (∀ ε ∈ ({1, -1} : Set ℝ), (R ε u + E ε u : L²) =ᵐ[volume]
      weylPairIntegral Σ volume (e ε) u) →
    (weylFourierOp Σ q (weylFourierOp volume d v) =ᵐ[volume]
      fun ξ ↦ M ξ + (R 1 u + E 1 u : L²) ξ) ∧
    (weylFourierOp volume d (weylFourierOp Σ q v) =ᵐ[volume]
      fun ξ ↦ M ξ + (R (-1) u + E (-1) u : L²) ξ) := by
  intro q d D e M hqm hq hAi hDi he
  obtain ⟨hdm, hDm⟩ := measurable_level_gap_physical_drift (H := H a) b hb
  have hD (z : Space) : 0 ≤ D z := by dsimp only [D, levelGapDriftDensity]; positivity
  have hdz (z : Space) : d z 0 = 0 := by
    simp [d, levelScaledGraphDriftAmplitude, adjointGraphDriftAmplitude, adjointAngularFrequency_apply]
  have hd (z ξ : Space) : ‖d z ξ‖ ≤ D z * (H a * ‖ξ‖) := by
    have hl : ‖d z ξ - d z 0‖ ≤ H a * D z * ‖ξ - 0‖ :=
      norm_levelScaledGraphDriftAmplitude_sub_le B a hH.le z ξ 0
    simpa only [hdz, sub_zero, mul_left_comm (H a), mul_assoc] using hl
  have hov (ξ : Space) :=
    realized_gap_ordered_time_jet_drift_eq_midpoint_add_remainder hH.le hH₁ hqm hdm hA hD
      hq hd hAi hDi v ξ
  have hshift : Measurable (fun p : Space × Space ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hE (ε : ℝ) (hε : ε ∈ ({1, -1} : Set ℝ)) :
      (R ε u + E ε u : L²) =ᵐ[volume] weylPairIntegral Σ volume (e ε) v :=
    (he ε hε).trans (level_midpoint_shift_integral_congr_ae hshift
      (Lp.stronglyMeasurable u).measurable v.continuous.measurable hu)
  constructor
  · filter_upwards [hE 1 (mem_insert _ _)] with ξ hξ
    rw [hξ]
    exact (hov ξ).1
  · filter_upwards [hE (-1) (mem_insert_of_mem _ (mem_singleton _))] with ξ hξ
    rw [hξ]
    exact (hov ξ).2

/-- Insert the two ordered product splittings into the actual first
free row. The coefficients agree with the ordered gap identity, and the
annular projection acts on the Fourier displacement before either error. -/
theorem realized_gap_first_free_row_remainder
    {H K C : ℝ} {lo hi a : ℝ} {H₀ : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {x₀ : Space} {B : Fin 3 → ST → ℝ}
    (v : Sc) (u : L²) (Rjet Ejet Rpoisson Epoisson : L² →L[ℂ] L²) :
    let q₀ := levelMetricComplementWeylAmplitude H₀ g lo hi a x₀
    let q₁ := levelMetricComplementTimeJetAmplitude H₀ g lo hi a x₀ 1
    let d := levelScaledGraphDriftAmplitude B a (H₀ a)
    let pD := levelScaledWeylPoissonAmplitude (H₀ a) q₀ d
    let G := enlargedAnnularBand H K C
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    let jetDrift := weylPairIntegral Σ volume (fun p ξ ↦ q₁ p.1 ξ * d p.2 ξ) v
    let poissonDrift := levelMidpointShiftIntegral ((Σ.prod volume).prod volume)
      (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
      (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) v
    let jet := weylFourierOp Σ q₁ (weylFourierOp volume d v)
    let poisson := weylPairIntegral Σ volume pD (weylFourierOp volume d v)
    let error := fun ξ ↦ 2 * (jet ξ - poisson ξ) - 2 * (jetDrift ξ - poissonDrift ξ)
    (∀ w w' : L², w' =ᵐ[volume] G.indicator (⇑w) → Rjet w = Rjet w') →
    (∀ w w' : L², w' =ᵐ[volume] G.indicator (⇑w) → Rpoisson w = Rpoisson w') →
    (jet =ᵐ[volume] fun ξ ↦ jetDrift ξ + (Rjet u + Ejet u : L²) ξ) →
    (poisson =ᵐ[volume] fun ξ ↦ poissonDrift ξ + (Rpoisson u + Epoisson u : L²) ξ) →
    ∃ R E : L² →L[ℂ] L²,
      ‖R‖ ≤ 2 * (‖Rjet‖ + ‖Rpoisson‖) ∧
      ‖E‖ ≤ 2 * (‖Ejet‖ + ‖Epoisson‖) ∧
      error =ᵐ[volume] (R (P u) + E u : L²) ∧ MemLp error 2 volume := by
  intro q₀ q₁ d pD G P jetDrift poissonDrift jet poisson error hRj hRp hj hp
  let R : L² →L[ℂ] L² := (2 : ℂ) • (Rjet - Rpoisson)
  let E : L² →L[ℂ] L² := (2 : ℂ) • (Ejet - Epoisson)
  have hP : P u =ᵐ[volume] G.indicator (⇑u) :=
    levelGapFrequencyProjection_ae _ _
  have hRjet := hRj u (P u) hP
  have hRpoisson := hRp u (P u) hP
  have h₂ : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnorm (A B : L² →L[ℂ] L²) : ‖(2 : ℂ) • (A - B)‖ ≤ 2 * (‖A‖ + ‖B‖) := by
    rw [norm_smul, h₂]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
  have herror : error =ᵐ[volume] (R (P u) + E u : L²) := by
    change error =ᵐ[volume] ((2 : ℂ) • (Rjet (P u) - Rpoisson (P u)) +
      (2 : ℂ) • (Ejet u - Epoisson u) : L²)
    rw [← hRjet, ← hRpoisson]
    filter_upwards [hj, hp, Lp.coeFn_add (Rjet u) (Ejet u), Lp.coeFn_add (Rpoisson u) (Epoisson u),
      Lp.coeFn_add ((2 : ℂ) • (Rjet u - Rpoisson u)) ((2 : ℂ) • (Ejet u - Epoisson u)),
      Lp.coeFn_smul (2 : ℂ) (Rjet u - Rpoisson u), Lp.coeFn_sub (Rjet u) (Rpoisson u),
      Lp.coeFn_smul (2 : ℂ) (Ejet u - Epoisson u), Lp.coeFn_sub (Ejet u) (Epoisson u)] with
        ξ hjξ hpξ hja hpa hsum hRs hRd hEs hEd
    dsimp only [error]
    rw [hjξ, hpξ, hja, hpa, hsum]
    simp only [Pi.add_apply, hRs, hEs, Pi.smul_apply, hRd, hEd, Pi.sub_apply, smul_eq_mul]
    ring
  exact ⟨R, E, hnorm _ _, hnorm _ _, herror, (Lp.memLp _).ae_eq herror.symm⟩

/-- The two products in each cubic insertion are absolutely integrable
on the exact Schwartz input. This works for the linear drift and the
quadratic spatial differential coefficient with the same shift moments. -/
theorem realized_gap_schwartz_differential_composition_integrable
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ}
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    {A B : Space → ℝ} (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ A z)
    (hf : ∀ z ξ, ‖f z ξ‖ ≤ B z * (1 + ‖ξ‖ + ‖z‖) ^ 2)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 2) μ)
    (hBi : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 2) ν)
    (v : Sc) (ξ : Space) :
    let x (p : Space × Space) := ξ - (1 / 2 : ℝ) • (p.1 + p.2)
    let y (p : Space × Space) := ξ - (p.1 + p.2)
    Integrable (fun p ↦ weylComposeAmplitude q f p.1 p.2 (x p) * v (y p)) (μ.prod ν) ∧
    Integrable (fun p ↦ weylComposeAmplitude f q p.1 p.2 (x p) * v (y p)) (ν.prod μ) := by
  intro x y
  let U := SchwartzMap.seminorm ℝ 0 0 v
  have hU (z : Space) : ‖v z‖ ≤ U := SchwartzMap.norm_le_seminorm ℝ v z
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  have hs : Measurable (fun p : Space × Space ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hx : Measurable x := measurable_const.sub (hs.fun_const_smul (1 / 2 : ℝ))
  have hy : Measurable y := measurable_const.sub hs
  have hF (ε : ℝ) (hε : |ε| ≤ 1) : Integrable (fun p : Space × Space ↦
      q p.1 (x p + (ε / 2) • p.2) * f p.2 (x p - (ε / 2) • p.1) * v (y p)) (μ.prod ν) := by
    have hqm' := hqm.comp (measurable_fst.prodMk (hx.add (measurable_snd.const_smul (ε / 2))))
    have hfm' := hfm.comp (measurable_snd.prodMk (hx.sub (measurable_fst.const_smul (ε / 2))))
    refine ((hAi.mul_prod hBi).const_mul ((2 + ‖ξ‖) ^ 2 * U)).mono'
      ((hqm'.mul hfm').mul (v.continuous.measurable.comp hy)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hhalf (z : Space) : ‖(ε / 2) • z‖ ≤ ‖z‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hε) (by norm_num)
    have hx₀ : ‖x p‖ ≤ ‖ξ‖ + (‖p.1‖ + ‖p.2‖) / 2 := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq (by ring)
    have hrad : 1 + ‖x p - (ε / 2) • p.1‖ + ‖p.2‖ ≤
        (2 + ‖ξ‖) * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by
      have ht := (norm_sub_le (x p) ((ε / 2) • p.1)).trans (add_le_add hx₀ (hhalf p.1))
      have hh := mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
      nlinarith only [ht, norm_nonneg ξ, norm_nonneg p.1, norm_nonneg p.2, hh,
        mul_nonneg (norm_nonneg ξ) (norm_nonneg p.1), mul_nonneg (norm_nonneg ξ) (norm_nonneg p.2),
        mul_nonneg (norm_nonneg ξ) hh]
    have hf' := (hf p.2 (x p - (ε / 2) • p.1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad 2) (hB p.2))
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul (hq p.1 _) hf' (norm_nonneg _) (hA p.1))
      (hU (y p)) (norm_nonneg _) (mul_nonneg (hA p.1) (mul_nonneg (hB p.2) (sq_nonneg _)))).trans_eq
      (by ring)
  constructor
  · simpa only [weylComposeAmplitude] using hF 1 (by norm_num)
  · refine (hF (-1) (by norm_num)).swap.congr (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, weylComposeAmplitude, x, y, Prod.fst_swap, Prod.snd_swap, neg_div, neg_smul,
      sub_neg_eq_add, ← sub_eq_add_neg, add_comm p.2 p.1, mul_comm (q _ _)]

/-- The Poisson term in the same two differential insertions uses just
one extra shift power from the physical first spatial derivative. -/
theorem realized_gap_schwartz_differential_poisson_integrable
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {q f : Space → Space → ℂ}
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    (hqd : Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2))
    (hfd : Measurable (fun p : Space × Space ↦ fderiv ℝ (f p.1) p.2))
    {A B : Space → ℝ} (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ A z) (hq₁ : ∀ z ξ, ‖fderiv ℝ (q z) ξ‖ ≤ A z)
    (hf : ∀ z ξ, ‖f z ξ‖ ≤ B z * (1 + ‖ξ‖ + ‖z‖) ^ 2)
    (hf₁ : ∀ z ξ, ‖fderiv ℝ (f z) ξ‖ ≤ B z * (1 + ‖ξ‖ + ‖z‖) ^ 2)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 3) μ)
    (hBi : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 3) ν)
    (v : Sc) (ξ : Space) :
    let x (p : Space × Space) := ξ - (1 / 2 : ℝ) • (p.1 + p.2)
    let y (p : Space × Space) := ξ - (p.1 + p.2)
    Integrable (fun p ↦ (weylPairPoissonAmplitude q f p (x p) / Complex.I) * v (y p)) (μ.prod ν) := by
  intro x y
  let U := SchwartzMap.seminorm ℝ 0 0 v
  have hU (z : Space) : ‖v z‖ ≤ U := SchwartzMap.norm_le_seminorm ℝ v z
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  have hs : Measurable (fun p : Space × Space ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hx : Measurable x := measurable_const.sub (hs.fun_const_smul (1 / 2 : ℝ))
  have hy : Measurable y := measurable_const.sub hs
  have hqz : Measurable (fun p : Space × Space ↦ (p.1, x p)) := measurable_fst.prodMk hx
  have hfz : Measurable (fun p : Space × Space ↦ (p.2, x p)) := measurable_snd.prodMk hx
  have hap : Measurable (fun t : (Space →L[ℝ] ℂ) × Space ↦ t.1 t.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have hQ : Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) (x p) p.2) :=
    hap.comp ((hqd.comp hqz).prodMk measurable_snd)
  have hF : Measurable (fun p : Space × Space ↦ fderiv ℝ (f p.2) (x p) p.1) :=
    hap.comp ((hfd.comp hfz).prodMk measurable_fst)
  have hp : Measurable (fun p : Space × Space ↦ weylPairPoissonAmplitude q f p (x p) / Complex.I) :=
    ((hQ.mul (measurable_const.mul (hfm.comp hfz))).sub
      ((measurable_const.mul (hqm.comp hqz)).mul hF)).div_const _
  refine ((hAi.mul_prod hBi).const_mul ((2 + ‖ξ‖) ^ 2 * U)).mono'
    (hp.mul (v.continuous.measurable.comp hy)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  let L := (1 + ‖p.1‖) * (1 + ‖p.2‖)
  let W := B p.2 * (1 + ‖x p‖ + ‖p.2‖) ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hW : 0 ≤ W := by have := hB p.2; dsimp only [W]; positivity
  have hxx : ‖x p‖ ≤ ‖ξ‖ + (‖p.1‖ + ‖p.2‖) / 2 := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq (by ring)
  have hab := mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
  have hrad : 1 + ‖x p‖ + ‖p.2‖ ≤ (2 + ‖ξ‖) * L := by
    dsimp only [L]
    nlinarith only [hxx, norm_nonneg ξ, norm_nonneg p.1, norm_nonneg p.2, hab,
      mul_nonneg (norm_nonneg ξ) (norm_nonneg p.1), mul_nonneg (norm_nonneg ξ) (norm_nonneg p.2),
      mul_nonneg (norm_nonneg ξ) hab]
  have ht : ‖p.1‖ + ‖p.2‖ ≤ L := by dsimp only [L]; nlinarith only [hab]
  have hQp := ((fderiv ℝ (q p.1) (x p)).le_opNorm p.2).trans
    (mul_le_mul_of_nonneg_right (hq₁ p.1 (x p)) (norm_nonneg p.2))
  have hFp := ((fderiv ℝ (f p.2) (x p)).le_opNorm p.1).trans
    (mul_le_mul_of_nonneg_right (hf₁ p.2 (x p)) (norm_nonneg p.1))
  have hWb : W ≤ B p.2 * ((2 + ‖ξ‖) * L) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad 2) (hB p.2)
  have hw : ‖weylPairPoissonAmplitude q f p (x p) / Complex.I‖ ≤
      A p.1 * W * (‖p.1‖ + ‖p.2‖) := by
    rw [norm_div, Complex.norm_I, div_one, weylPairPoissonAmplitude]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul]
    exact (add_le_add (mul_le_mul hQp (hf p.2 (x p)) (norm_nonneg _) (mul_nonneg (hA p.1) (norm_nonneg p.2)))
      (mul_le_mul (hq p.1 (x p)) hFp (norm_nonneg _) (hA p.1))).trans_eq (by ring)
  rw [norm_mul]
  refine (mul_le_mul hw (hU (y p)) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (hA p.1) hW) (add_nonneg (norm_nonneg _) (norm_nonneg _)))).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hWb (hA p.1)) ht (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (hA p.1) (mul_nonneg (hB p.2) (sq_nonneg _)))) hU₀).trans_eq
      (by dsimp only [L]; ring)

/-- The cubic split from the realized metric acts on the exact Fourier
test. This identifies the drift rows at both inputs and the quadratic
row at displacement, using their ordinary symbol moments. -/
theorem realized_gap_differential_cubic_schwartz_remainder
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a : ℝ} {x₀ : Space}
    {ν : Measure Space} [SFinite ν] (f : Space → Space → ℂ)
    {A B : Space → ℝ} (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (v : Sc) (u : L²) (hu : u =ᵐ[volume] (v : Space → ℂ))
    (R E : L² →L[ℂ] L²) :
    let q := levelMetricComplementWeylAmplitude H g lo hi a x₀
    let pD := levelScaledWeylPoissonAmplitude (H a) q f
    let d (p : Space × Space) (ξ : Space) := (H a : ℂ)⁻¹ *
      (weylPairCommutatorAmplitude q f p ξ - weylPairPoissonAmplitude q f p ξ / Complex.I)
    Measurable (Function.uncurry q) →
    Measurable (Function.uncurry f) →
    Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2) →
    Measurable (fun p : Space × Space ↦ fderiv ℝ (f p.1) p.2) →
    (∀ z ξ, ‖q z ξ‖ ≤ A z) →
    (∀ z ξ, ‖fderiv ℝ (q z) ξ‖ ≤ A z) →
    (∀ z ξ, ‖f z ξ‖ ≤ B z * (1 + ‖ξ‖ + ‖z‖) ^ 2) →
    (∀ z ξ, ‖fderiv ℝ (f z) ξ‖ ≤ B z * (1 + ‖ξ‖ + ‖z‖) ^ 2) →
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 2) Σ →
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 3) Σ →
    Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 2) ν →
    Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 3) ν →
    (R u + E u : L²) =ᵐ[volume] weylPairIntegral Σ ν d u →
    (fun ξ ↦ (H a : ℂ)⁻¹ *
      (weylFourierOp Σ q (weylFourierOp ν f v) ξ - weylFourierOp ν f (weylFourierOp Σ q v) ξ) -
      weylPairIntegral Σ ν pD v ξ) =ᵐ[volume] (R u + E u : L²) := by
  intro q pD d hqm hfm hqd hfd hq hq₁ hf hf₁ hA₂ hA₃ hB₂ hB₃ he
  have hs : Measurable (fun p : Space × Space ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have he' : (R u + E u : L²) =ᵐ[volume] weylPairIntegral Σ ν d v :=
    he.trans (level_midpoint_shift_integral_congr_ae hs (Lp.stronglyMeasurable u).measurable
      v.continuous.measurable hu)
  filter_upwards [he'] with ξ hξ
  rw [hξ]
  have ⟨hl, hr⟩ := realized_gap_schwartz_differential_composition_integrable
    hqm hfm hA hB hq hf hA₂ hB₂ v ξ
  have hp := realized_gap_schwartz_differential_poisson_integrable
    hqm hfm hqd hfd hA hB hq hq₁ hf hf₁ hA₃ hB₃ v ξ
  exact realized_gap_divided_commutator_sub_poisson_eq_cubic lo hi a x₀ f v ξ hl hr hp

/-- The displacement, its scaled drift, and the covariant velocity
are the three Schwartz inputs used by the five annular split rows. -/
theorem realized_gap_ordered_schwartz_input_representatives
    (B : Fin 3 → ST → ℝ) (a H : ℝ) (hH : H ≠ 0)
    (b : Fin 3 → Sc) (hb : ∀ j y, b j y = (B j (a, y) : ℂ)) (s st : Sc) :
    let T := Lp.fourierTransformₗᵢ Space ℂ
    let s₁ : Sc := ((H : ℂ)⁻¹) • s
    let sd := adjointSpatialDriftSlice b s
    let s₂ := st + sd
    let w₁ : Sc := 𝓕 s₁
    let wd : Sc := 𝓕 sd
    let w₂ : Sc := 𝓕 s₂
    let d := levelScaledGraphDriftAmplitude B a H
    (T (s₁.toLp 2 volume) =ᵐ[volume] (w₁ : Space → ℂ)) ∧
    (T (sd.toLp 2 volume) =ᵐ[volume] (wd : Space → ℂ)) ∧
    (T (s₂.toLp 2 volume) =ᵐ[volume] (w₂ : Space → ℂ)) ∧
    (weylFourierOp volume d w₁ = (wd : Space → ℂ)) := by
  intro T s₁ sd s₂ w₁ wd w₂ d
  have hFourier (v : Sc) : T (v.toLp 2 volume) =ᵐ[volume] ((𝓕 v : Sc) : Space → ℂ) := by
    change ((𝓕 (v.toLp 2 volume) : L²) : Space → ℂ) =ᵐ[volume] _
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 v : Sc).coeFn_toLp two_ne_zero volume
  exact ⟨hFourier _, hFourier _, hFourier _, funext
    (fourier_realized_scaled_drift_on_displacement B a H hH b hb s)⟩

/-- Apply the weighted annular estimate to the first free row after the
two physical ordered products have been subtracted. The remaining
arguments are just the annular and exterior masses of the displacement. -/
theorem realized_gap_first_free_row_weighted_square
    {H K C F r L D Dlocal Dfar ρ : ℝ} {n : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (u : L²)
    (R E : L² →L[ℂ] L²) (hR : ‖R‖ ≤ H * L) (hE : ‖E‖ ≤ D * H ^ (2 * n + 20))
    (e : Space → ℂ) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    e =ᵐ[volume] (R (P u) + E u : L²) →
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * ‖P u‖ ^ 2 ≤ Dlocal * ρ →
    (Real.exp (-F) * H ^ (2 * n + 20) * ‖u‖) ^ 2 ≤ Dfar * ρ →
    ∃ w : L², e =ᵐ[volume] w ∧ MemLp e 2 volume ∧
      ‖(r * Real.exp (-F)) • w‖ ^ 2 ≤ (128 * (L ^ 2 * Dlocal + D ^ 2 * Dfar)) * ρ := by
  intro P he hlocal hfar
  let R' : Fin 5 → L² →L[ℂ] L² := ![R, 0, 0, 0, 0]
  let E' : Fin 5 → L² →L[ℂ] L² := ![E, 0, 0, 0, 0]
  let e' : Fin 5 → Space → ℂ := ![e, 0, 0, 0, 0]
  have hR' (i : Fin 5) : ‖R' i‖ ≤ H * L := by
    fin_cases i <;> first | exact hR | simpa [R'] using mul_nonneg hH.le hL
  have hE' (i : Fin 5) : ‖E' i‖ ≤ D * H ^ (2 * n + 20) := by
    fin_cases i <;> first | exact hE | simpa [E'] using mul_nonneg hD (pow_nonneg hH.le (2 * n + 20))
  have he' (k : Fin 5) : e' k =ᵐ[volume] (R' k (P (![u, 0, u, u, 0] k)) +
      E' k (![u, 0, u, u, 0] k) : L²) := by
    have hz : (0 : Space → ℂ) =ᵐ[volume] ((0 : L²) : Space → ℂ) := (Lp.coeFn_zero ℂ 2 (volume : Measure Space)).symm
    fin_cases k <;> first | exact he | simpa [e', R', E'] using hz
  have hP₀ : P 0 = 0 := by
    apply Lp.ext
    refine (levelGapFrequencyProjection_ae _ _).trans ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ hξ
    by_cases hG : ξ ∈ enlargedAnnularBand H K C
    · simp only [Set.indicator_of_mem hG]
    · simp only [Set.indicator_of_notMem hG, hξ, Pi.zero_apply]
  have h₁ : Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (‖P u‖ + ‖P 0‖ + ‖P 0‖) ^ 2 ≤ Dlocal * ρ := by
    simpa only [hP₀, norm_zero, add_zero] using hlocal
  have h₂ : (Real.exp (-F) * H ^ (2 * n + 20) * (‖u‖ + ‖(0 : L²)‖ + ‖(0 : L²)‖)) ^ 2 ≤
      Dfar * ρ := by simpa only [norm_zero, add_zero] using hfar
  obtain ⟨w, hw, hm, hn⟩ :=
    scheduled_gap_five_ordered_errors_sq_le hH hH₁ hr hL hD u 0 0 R' E' hR' hE' e' h₁ h₂ he'
  have heq : (fun ξ ↦ e' 0 ξ - 2 * e' 1 ξ - 2 * e' 2 ξ + e' 3 ξ + 2 * e' 4 ξ) = e := by
    funext ξ
    simp [e']
  exact ⟨w, heq ▸ hw, heq ▸ hm, hn⟩

end NLW
