module

public import NLW.Scalar.LevelGapScheduledDriftRows
public import NLW.Scalar.LevelGapIntegratedSquares
public import NLW.Scalar.LevelGapDriftSlowBound

import all NLW.Scalar.LevelGapStrongDerivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The drift commutator pairing of the physical level-gap rows

Proof of Lemma 9.4 (scalar level gap). The transport row of the signed density is `W t * ⟪z, BQz - Q
Bz⟫`, where `Bz` is the physical drift of the Hill pair `z` and `BQz` is the vector whose Fourier
rows are the drift kernel applied to the Fourier action of the cutoff block. Neither `B (Q z)` nor
`Q (B z)` is formed through an unbounded operator here: both are given by their Fourier rows. This
module proves that, for Schwartz rows `z`, the vector `BQz - Q Bz` is exactly `-L z`, where `L` is
any bounded block acting on Schwartz Fourier rows as the divided drift commutator `H⁻¹ (Q ∘ d_H -
d_H ∘ Q)`. Consequently `⟪z, BQz - Q Bz⟫ = -⟪z, L z⟫`, which is the identification required by
`exists_level_gap_transport_commutator_cost`.

The only analytic input is the linearity of the drift Weyl integral on the
bounded outputs of the cutoff block, which uses the integrable shift
envelope of the cutoff amplitude and the Schwartz moments of the drift
density.

The module also proves the drift-product envelope: a cutoff envelope with
an order-`n` moment and the drift density give the product density used
by the transport cost all moments of order at most `n - 5`, bounded by the
product of the two moments. Not proved here: the covector Lipschitz bound
of the physical cutoff amplitude, and bounds uniform in time for the drift
moments of order five (the uniform drift jets give only order one). -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- A Fourier-side Weyl action with jointly measurable amplitude maps
measurable profiles to measurable profiles. -/
theorem measurable_weylFourierOp {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} (hq : Measurable (Function.uncurry q))
    {u : Space → ℂ} (hu : Measurable u) : Measurable (weylFourierOp μ q u) := by
  have h₁ : Measurable (fun p : Space × Space ↦ q p.2 (p.1 - (1 / 2 : ℝ) • p.2)) :=
    hq.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_snd.const_smul (1 / 2 : ℝ))))
  have h₂ : Measurable (fun p : Space × Space ↦ u (p.1 - p.2)) :=
    hu.comp (measurable_fst.sub measurable_snd)
  have hF : Measurable (fun p : Space × Space ↦
      q p.2 (p.1 - (1 / 2 : ℝ) • p.2) * u (p.1 - p.2)) := h₁.mul h₂
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- A Weyl action whose amplitude has an integrable shift envelope is
bounded on bounded profiles. -/
theorem norm_weylFourierOp_le {μ : Measure Space} {q : Space → Space → ℂ}
    {E : Space → ℝ} (hE : Integrable E μ) (hq : ∀ z x, ‖q z x‖ ≤ E z)
    {u : Space → ℂ} {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C) (ξ : Space) :
    ‖weylFourierOp μ q u ξ‖ ≤ (∫ z, E z ∂μ) * C := by
  unfold weylFourierOp
  refine (norm_integral_le_of_norm_le (hE.mul_const C) (.of_forall fun z ↦ ?_)).trans_eq
    (integral_mul_const C E)
  rw [norm_mul]
  exact mul_le_mul (hq _ _) (hu _) (norm_nonneg _) ((norm_nonneg _).trans (hq z 0))

/-- At each time with Schwartz coefficient slices, the drift density has
integrable polynomial moments of every order. -/
theorem integrable_levelGapDriftDensity_one_add_pow
    {B : Fin 3 → ST → ℝ} {t : ℝ} (bs : Fin 3 → Sc)
    (hbs : ∀ i y, bs i y = (B i (t, y) : ℂ)) (n : ℕ) :
    Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ n) := by
  set D := levelGapDriftDensity B t with hDdef
  have hm : Measurable D := (measurable_level_gap_physical_drift (H := 1) bs hbs).2
  have hD (z : Space) : 0 ≤ D z := by
    rw [hDdef]
    unfold levelGapDriftDensity
    positivity
  have hw : Measurable (fun z : Space ↦ (1 + ‖z‖) ^ n) :=
    (measurable_const.add measurable_norm).pow_const n
  have hmw : Measurable (fun z ↦ D z * (1 + ‖z‖) ^ n) := hm.mul hw
  have hi : Integrable (fun z ↦ 2 ^ n * (D z * japaneseBracket z ^ n)) :=
    (integrable_levelGapDriftDensity_moment bs hbs n).const_mul _
  refine hi.mono' hmw.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hz0 : 0 ≤ D z * (1 + ‖z‖) ^ n := mul_nonneg (hD z) (by positivity)
  rw [Real.norm_of_nonneg hz0]
  have h₁ := norm_le_japaneseBracket z
  have h₂ := one_le_japaneseBracket z
  have hz : (1 + ‖z‖) ^ n ≤ 2 ^ n * japaneseBracket z ^ n := by
    have h : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by linarith
    calc
      _ ≤ (2 * japaneseBracket z) ^ n := pow_le_pow_left₀ (by positivity) h n
      _ = _ := by rw [mul_pow]
  calc
    _ ≤ D z * (2 ^ n * japaneseBracket z ^ n) := mul_le_mul_of_nonneg_left hz (hD z)
    _ = _ := by ring

/-- The drift density has an integrable quadratic moment. -/
theorem integrable_levelGapDriftDensity_one_add_sq
    {B : Fin 3 → ST → ℝ} {t : ℝ} (bs : Fin 3 → Sc)
    (hbs : ∀ i y, bs i y = (B i (t, y) : ℂ)) :
    Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ 2) :=
  integrable_levelGapDriftDensity_one_add_pow bs hbs 2

/-- Proof of Lemma 9.4 (scalar level gap), drift-product envelope. A shift envelope `A` of the
cutoff amplitude and a drift density `D`, each with an integrable moment of order `n`, give the
product density `A p.1 * D p.2 * (1 + ‖p.1‖ + ‖p.2‖) ^ 5` an integrable moment of every order `k ≤ n
- 5`, bounded by the product of the two order-`n` moments. -/
theorem level_gap_drift_product_moment_le {A D : Space → ℝ}
    (hAm : Measurable A) (hDm : Measurable D) (hA : ∀ z, 0 ≤ A z) (hD : ∀ z, 0 ≤ D z)
    {k n : ℕ} (hkn : k + 5 ≤ n)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ n) Σ)
    (hDi : Integrable (fun z ↦ D z * (1 + ‖z‖) ^ n)) :
    Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ k *
      (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) (Σ.prod volume) ∧
    (∫ p, (‖p.1‖ + ‖p.2‖) ^ k * (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)
        ∂(Σ.prod volume)) ≤
      (∫ z, A z * (1 + ‖z‖) ^ n ∂Σ) * ∫ z, D z * (1 + ‖z‖) ^ n := by
  have hR : Integrable (fun p : Space × Space ↦
      (A p.1 * (1 + ‖p.1‖) ^ n) * (D p.2 * (1 + ‖p.2‖) ^ n)) (Σ.prod volume) :=
    hAi.mul_prod hDi
  have hle (p : Space × Space) : (‖p.1‖ + ‖p.2‖) ^ k *
      (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) ≤
      (A p.1 * (1 + ‖p.1‖) ^ n) * (D p.2 * (1 + ‖p.2‖) ^ n) := by
    have ha := norm_nonneg p.1
    have hb := norm_nonneg p.2
    have hs : 0 ≤ ‖p.1‖ + ‖p.2‖ := add_nonneg ha hb
    have h₁ : (‖p.1‖ + ‖p.2‖) ^ k ≤ (1 + (‖p.1‖ + ‖p.2‖)) ^ k :=
      pow_le_pow_left₀ hs (by linarith) k
    have h₂ : (1 + (‖p.1‖ + ‖p.2‖)) ^ (k + 5) ≤ (1 + (‖p.1‖ + ‖p.2‖)) ^ n :=
      pow_le_pow_right₀ (by linarith) hkn
    have h₃ : 1 + (‖p.1‖ + ‖p.2‖) ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      have h₄ : (1 + ‖p.1‖) * (1 + ‖p.2‖) = 1 + (‖p.1‖ + ‖p.2‖) + ‖p.1‖ * ‖p.2‖ := by ring
      rw [h₄]
      linarith [mul_nonneg ha hb]
    have h₅ : (1 + (‖p.1‖ + ‖p.2‖)) ^ n ≤ (1 + ‖p.1‖) ^ n * (1 + ‖p.2‖) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) h₃ n
    have hw : (‖p.1‖ + ‖p.2‖) ^ k * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5 ≤
        (1 + ‖p.1‖) ^ n * (1 + ‖p.2‖) ^ n := by
      calc
        _ ≤ (1 + (‖p.1‖ + ‖p.2‖)) ^ k * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5 :=
          mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = (1 + (‖p.1‖ + ‖p.2‖)) ^ (k + 5) := by rw [pow_add]
        _ ≤ _ := h₂.trans h₅
    have hAD : 0 ≤ A p.1 * D p.2 := mul_nonneg (hA _) (hD _)
    calc
      _ = (A p.1 * D p.2) * ((‖p.1‖ + ‖p.2‖) ^ k * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) := by ring
      _ ≤ (A p.1 * D p.2) * ((1 + ‖p.1‖) ^ n * (1 + ‖p.2‖) ^ n) :=
        mul_le_mul_of_nonneg_left hw hAD
      _ = _ := by ring
  have hF0 (p : Space × Space) : 0 ≤ (‖p.1‖ + ‖p.2‖) ^ k *
      (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) := by
    have := hA p.1
    have := hD p.2
    positivity
  have hFm : Measurable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ k *
      (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) := by
    fun_prop
  have hFi := hR.mono' hFm.aestronglyMeasurable (.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (hF0 p)]
    exact hle p)
  refine ⟨hFi, (integral_mono hFi hR hle).trans_eq ?_⟩
  exact integral_prod_mul (fun z ↦ A z * (1 + ‖z‖) ^ n) (fun z ↦ D z * (1 + ‖z‖) ^ n)

/-- The drift-product envelope for the actual drift density at one time:
the product of a cutoff envelope with an order-`n` moment on `Σ` and the
drift density of Schwartz coefficient slices has all moments of order
`k ≤ n - 5`, bounded by the cutoff moment times the drift moment. -/
theorem level_gap_physical_drift_product_moment_le
    {B : Fin 3 → ST → ℝ} {t : ℝ} (bs : Fin 3 → Sc)
    (hbs : ∀ i y, bs i y = (B i (t, y) : ℂ))
    {A : Space → ℝ} (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    {k n : ℕ} (hkn : k + 5 ≤ n) (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ n) Σ) :
    Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ k *
      (A p.1 * levelGapDriftDensity B t p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) (Σ.prod volume) ∧
    (∫ p, (‖p.1‖ + ‖p.2‖) ^ k *
        (A p.1 * levelGapDriftDensity B t p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)
        ∂(Σ.prod volume)) ≤
      (∫ z, A z * (1 + ‖z‖) ^ n ∂Σ) * ∫ z, levelGapDriftDensity B t z * (1 + ‖z‖) ^ n := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = levelGapDriftDensity B t := ⟨_, rfl⟩
  rw [← hDdef]
  have hDm : Measurable D := by
    rw [hDdef]
    exact (measurable_level_gap_physical_drift (H := 1) bs hbs).2
  have hD (z : Space) : 0 ≤ D z := by
    rw [hDdef]
    unfold levelGapDriftDensity
    positivity
  have hDi : Integrable (fun z ↦ D z * (1 + ‖z‖) ^ n) := by
    rw [hDdef]
    exact integrable_levelGapDriftDensity_one_add_pow bs hbs n
  exact level_gap_drift_product_moment_le hAm hDm hA hD hkn hAi hDi

/-- The unit-scale drift Weyl integrand on a bounded measurable profile is
absolutely integrable at every output covector. -/
theorem integrable_level_gap_drift_weyl_integrand
    {B : Fin 3 → ST → ℝ} {t : ℝ} (bs : Fin 3 → Sc)
    (hbs : ∀ i y, bs i y = (B i (t, y) : ℂ))
    {g : Space → ℂ} (hg : Measurable g) {G : ℝ} (hG : ∀ y, ‖g y‖ ≤ G) (x : Space) :
    Integrable (fun z ↦ levelScaledGraphDriftAmplitude B t 1 z (x - (1 / 2 : ℝ) • z) *
      g (x - z)) := by
  obtain ⟨d, hddef⟩ : ∃ d, d = levelScaledGraphDriftAmplitude B t 1 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = levelGapDriftDensity B t := ⟨_, rfl⟩
  rw [← hddef]
  have hdM : Measurable (Function.uncurry d) := by
    rw [hddef]
    exact (measurable_level_gap_physical_drift (H := 1) bs hbs).1
  have hsym : ∀ z η, ‖d z η‖ ≤ D z * (1 + 1 * ‖η‖) ^ 2 := by
    rw [hddef, hDdef]
    exact (level_gap_scaled_drift_symbol_bounds B t zero_le_one).1
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hD (z : Space) : 0 ≤ D z := by
    rw [hDdef]
    unfold levelGapDriftDensity
    positivity
  have hDi : Integrable (fun z ↦ D z * (1 + ‖z‖) ^ 2) := by
    rw [hDdef]
    exact integrable_levelGapDriftDensity_one_add_sq bs hbs
  have hi : Integrable (fun z ↦ D z * (1 + ‖z‖) ^ 2 * ((1 + ‖x‖) ^ 2 * G)) :=
    hDi.mul_const _
  have hp : Measurable (fun z : Space ↦ (z, x - (1 / 2 : ℝ) • z)) := by fun_prop
  have hm₁ : Measurable (fun z : Space ↦ d z (x - (1 / 2 : ℝ) • z)) := hdM.comp hp
  have hp₂ : Measurable (fun z : Space ↦ x - z) := by fun_prop
  have hm₂ : Measurable (fun z : Space ↦ g (x - z)) := hg.comp hp₂
  have hm : Measurable (fun z ↦ d z (x - (1 / 2 : ℝ) • z) * g (x - z)) := hm₁.mul hm₂
  refine hi.mono' hm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  have hhalf : ‖(1 / 2 : ℝ) • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_nonneg z]
  have hη : 1 + 1 * ‖x - (1 / 2 : ℝ) • z‖ ≤ (1 + ‖z‖) * (1 + ‖x‖) := by
    have h₁ := norm_sub_le x ((1 / 2 : ℝ) • z)
    have h₂ := mul_nonneg (norm_nonneg z) (norm_nonneg x)
    have h₃ : (1 + ‖z‖) * (1 + ‖x‖) = 1 + ‖z‖ + ‖x‖ + ‖z‖ * ‖x‖ := by ring
    rw [h₃, one_mul]
    linarith
  have hsq : (1 + 1 * ‖x - (1 / 2 : ℝ) • z‖) ^ 2 ≤ (1 + ‖z‖) ^ 2 * (1 + ‖x‖) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hη 2
  have hDz := hD z
  calc
    _ ≤ (D z * (1 + 1 * ‖x - (1 / 2 : ℝ) • z‖) ^ 2) * G :=
      mul_le_mul (hsym _ _) (hG _) (norm_nonneg _) (by positivity)
    _ ≤ (D z * ((1 + ‖z‖) ^ 2 * (1 + ‖x‖) ^ 2)) * G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hDz) hG0
    _ = _ := by ring

/-- The physical transport kernel acts row by row with the unit-scale drift. -/
theorem levelGapTransportKernel_action_eq (B : Fin 3 → ST → ℝ) (t : ℝ)
    (u : Fin 2 → Space → ℂ) (i : Fin 2) :
    (levelGapTransportKernel B t).action u i =
      weylFourierOp volume (levelScaledGraphDriftAmplitude B t 1) (u i) := by
  funext ξ
  have hz (w : Space → ℂ) : weylFourierOp volume (fun _ _ ↦ 0) w ξ = 0 := by
    simp only [weylFourierOp, zero_mul, integral_zero]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp only [GapMatrixShiftKernel.action, levelGapTransportKernel, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one, Fin.sum_univ_two,
      smul_eq_mul, mul_one, mul_zero, hz, add_zero]
  · simp only [GapMatrixShiftKernel.action, levelGapTransportKernel, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm Fin.zero_ne_one), Fin.sum_univ_two,
      smul_eq_mul, mul_one, mul_zero, hz, zero_add]

/-- The Fourier rows of a physical block are the entrywise Fourier
operators applied to the Fourier rows of the input. -/
theorem fourier_row_levelGapWeylBlock (A : Fin 2 → Fin 2 → L² →L[ℂ] L²) (z : GapL²)
    (i : Fin 2) :
    T (physicalGapRow (levelGapWeylBlock A z) i) = ∑ j, A i j (T (physicalGapRow z j)) := by
  let u : Fin 2 → L² := fun j ↦ T (physicalGapRow z j)
  have hent (i j : Fin 2) :
      levelGapWeylBlockEntry i j (A i j) z =
        (WithLp.prodContinuousLinearEquiv 2 ℂ L² L²).symm
          (![ContinuousLinearMap.inl ℂ L² L², ContinuousLinearMap.inr ℂ L² L²] i
            ((T).symm (A i j (u j)))) := by
    fin_cases j <;> rfl
  have h₀ (j : Fin 2) : levelGapWeylBlockEntry 0 j (A 0 j) z =
      WithLp.toLp 2 ((T).symm (A 0 j (u j)), 0) := hent 0 j
  have h₁ (j : Fin 2) : levelGapWeylBlockEntry 1 j (A 1 j) z =
      WithLp.toLp 2 (0, (T).symm (A 1 j (u j))) := hent 1 j
  fin_cases i <;>
    simp only [levelGapWeylBlock, Fin.sum_univ_two, add_apply, h₀, h₁,
      physicalGapRow, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      zero_add, add_zero]
  · change T ((T).symm (A 0 0 (u 0)) + (T).symm (A 0 1 (u 1))) = A 0 0 (u 0) + A 0 1 (u 1)
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  · change T ((T).symm (A 1 0 (u 0)) + (T).symm (A 1 1 (u 1))) = A 1 0 (u 0) + A 1 1 (u 1)
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The Fourier-side Weyl action is additive over finite sums of profiles
whose integrands are integrable at the given covector. -/
theorem weylFourierOp_finsetSum {μ : Measure Space} {q : Space → Space → ℂ} {ι : Type*}
    (s : Finset ι) (g : ι → Space → ℂ) (x : Space)
    (hi : ∀ j ∈ s, Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * g j (x - z)) μ) :
    weylFourierOp μ q (fun y ↦ ∑ j ∈ s, g j y) x = ∑ j ∈ s, weylFourierOp μ q (g j) x := by
  unfold weylFourierOp
  simp only [Finset.mul_sum]
  exact integral_finsetSum s hi

/-- Proof of Lemma 9.4 (scalar level gap), transport commutator row. Let `z` have Schwartz rows `v`,
let `Bz` and `BQz` be the vectors whose Fourier rows are the physical drift kernel applied to the
Fourier rows of `z` and to the Fourier action of the cutoff kernel `a` on them, and let `Q` be the
Fourier block of `a`. If a bounded block `L` acts on Schwartz Fourier rows as the divided drift
commutator `H⁻¹ (Q ∘ d_H - d_H ∘ Q)`, then `BQz - Q Bz = -L z`. The cutoff amplitude only needs an
integrable shift envelope. -/
theorem level_gap_drift_commutator_rows_eq
    {B : Fin 3 → ST → ℝ} {t H : ℝ} (hH : H ≠ 0) (bs : Fin 3 → Sc)
    (hbs : ∀ i y, bs i y = (B i (t, y) : ℂ))
    (a : GapMatrixShiftKernel) (qa : Fin 2 → Fin 2 → Space → Space → ℂ)
    (ha : a.measure = Σ) (hqa : ∀ i j z ξ, a.amplitude z ξ i j = qa i j z ξ)
    (hqm : ∀ i j, Measurable (Function.uncurry (qa i j)))
    {E : Space → ℝ} (hE : Integrable E Σ) (hqE : ∀ i j z ξ, ‖qa i j z ξ‖ ≤ E z)
    (Q L : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j (u : L²), Q i j u =ᵐ[volume] weylFourierOp Σ (qa i j) u)
    (hL : ∀ i j (v : Sc), L i j (T (v.toLp 2)) =ᵐ[volume] fun x ↦ ((H : ℝ) : ℂ)⁻¹ *
      (weylFourierOp Σ (qa i j)
          (weylFourierOp volume (levelScaledGraphDriftAmplitude B t H) (𝓕 v : Sc)) x -
        weylFourierOp volume (levelScaledGraphDriftAmplitude B t H)
          (weylFourierOp Σ (qa i j) (𝓕 v : Sc)) x))
    (v : Fin 2 → Sc) (z Bz BQz : GapL²)
    (hz : ∀ j, physicalGapRow z j = (v j).toLp 2)
    (hBz : ∀ i, (T (physicalGapRow Bz i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (fun j ↦ ((𝓕 (v j) : Sc) : Space → ℂ)) i)
    (hBQz : ∀ i, (T (physicalGapRow BQz i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action
        (a.action (fun j ↦ ((𝓕 (v j) : Sc) : Space → ℂ))) i) :
    BQz - levelGapWeylBlock Q Bz = -levelGapWeylBlock L z := by
  obtain ⟨d₁, hd₁⟩ : ∃ d, d = levelScaledGraphDriftAmplitude B t 1 := ⟨_, rfl⟩
  have hH' : ((H : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  let s : Fin 2 → Sc := fun j ↦ adjointSpatialDriftSlice bs (v j)
  have hsF (u : Sc) (x : Space) : weylFourierOp volume d₁ (𝓕 u : Sc) x =
      (𝓕 (adjointSpatialDriftSlice bs u) : Sc) x := by
    have h := fourier_levelScaledGraphDriftAmplitude B t 1 bs hbs u x
    rw [Complex.ofReal_one, one_mul] at h
    rw [hd₁]
    exact h.symm
  have hscale (u : Space → ℂ) (x : Space) :
      weylFourierOp volume (levelScaledGraphDriftAmplitude B t H) u x =
        ((H : ℝ) : ℂ) * weylFourierOp volume d₁ u x := by
    rw [hd₁]
    simp only [weylFourierOp, levelScaledGraphDriftAmplitude, Complex.ofReal_one, one_mul,
      mul_assoc]
    exact integral_const_mul _ _
  have hQs (q : Space → Space → ℂ) (u : Space → ℂ) (x : Space) :
      weylFourierOp Σ q (fun y ↦ ((H : ℝ) : ℂ) * u y) x =
        ((H : ℝ) : ℂ) * weylFourierOp Σ q u x := by
    simp only [weylFourierOp, mul_left_comm _ ((H : ℝ) : ℂ)]
    exact integral_const_mul _ _
  let g : Fin 2 → Fin 2 → Space → ℂ := fun i j ↦ weylFourierOp Σ (qa i j) (𝓕 (v j) : Sc)
  have hgm (i j : Fin 2) : Measurable (g i j) :=
    measurable_weylFourierOp (hqm i j) (𝓕 (v j) : Sc).continuous.measurable
  have hgb (i j : Fin 2) (y : Space) :
      ‖g i j y‖ ≤ (∫ z, E z ∂Σ) * SchwartzMap.seminorm ℝ 0 0 (𝓕 (v j) : Sc) :=
    norm_weylFourierOp_le hE (hqE i j) (fun x ↦ SchwartzMap.norm_le_seminorm ℝ _ x) y
  -- the rows of `BQz`
  have hBQ (i : Fin 2) : (T (physicalGapRow BQz i) : Space → ℂ) =ᵐ[volume]
      fun x ↦ ∑ j, weylFourierOp volume d₁ (g i j) x := by
    refine (hBQz i).trans (.of_forall fun x ↦ ?_)
    have hact : a.action (fun j ↦ ((𝓕 (v j) : Sc) : Space → ℂ)) i =
        fun ξ ↦ ∑ j, g i j ξ := by
      funext ξ
      simp only [GapMatrixShiftKernel.action, ha, hqa, g]
    rw [levelGapTransportKernel_action_eq, hact, ← hd₁]
    refine weylFourierOp_finsetSum Finset.univ (g i) x fun j _ ↦ ?_
    rw [hd₁]
    exact integrable_level_gap_drift_weyl_integrand bs hbs (hgm i j) (hgb i j) x
  -- the rows of `Bz` and of `Q Bz`
  have hBzF (j : Fin 2) : (T (physicalGapRow Bz j) : Space → ℂ) =ᵐ[volume]
      ((𝓕 (s j) : Sc) : Space → ℂ) := by
    refine (hBz j).trans (.of_forall fun x ↦ ?_)
    rw [levelGapTransportKernel_action_eq, ← hd₁]
    exact hsF (v j) x
  have hQ' : ∀ i j (u : L²), Q i j u =ᵐ[volume]
      weylFourierOp a.measure (fun z ξ ↦ a.amplitude z ξ i j) u := by
    intro i j u
    simp only [ha, hqa]
    exact hQ i j u
  have hQB := fourier_physical_gap_weyl_block_rows a Q hQ' Bz
    (f := fun j ↦ ((𝓕 (s j) : Sc) : Space → ℂ))
    (fun j ↦ (𝓕 (s j) : Sc).continuous.measurable) hBzF
  have hQB' (i : Fin 2) : (T (physicalGapRow (levelGapWeylBlock Q Bz) i) : Space → ℂ)
      =ᵐ[volume] fun x ↦ ∑ j, weylFourierOp Σ (qa i j) (𝓕 (s j) : Sc) x :=
    (hQB i).trans (.of_forall fun x ↦ by simp only [GapMatrixShiftKernel.action, ha, hqa])
  -- the rows of `L z`
  have hLz (i : Fin 2) : (T (physicalGapRow (levelGapWeylBlock L z) i) : Space → ℂ)
      =ᵐ[volume] fun x ↦ ∑ j, (weylFourierOp Σ (qa i j) (𝓕 (s j) : Sc) x -
        weylFourierOp volume d₁ (g i j) x) := by
    rw [fourier_row_levelGapWeylBlock]
    have he (j : Fin 2) : (L i j (T (physicalGapRow z j)) : Space → ℂ) =ᵐ[volume]
        fun x ↦ weylFourierOp Σ (qa i j) (𝓕 (s j) : Sc) x -
          weylFourierOp volume d₁ (g i j) x := by
      rw [hz j]
      refine (hL i j (v j)).trans (.of_forall fun x ↦ ?_)
      have h₁ : weylFourierOp volume (levelScaledGraphDriftAmplitude B t H) (𝓕 (v j) : Sc) =
          fun y ↦ ((H : ℝ) : ℂ) * (𝓕 (s j) : Sc) y :=
        funext fun y ↦ by rw [hscale, hsF]
      simp only
      rw [h₁, hQs, hscale, ← mul_sub, inv_mul_cancel_left₀ hH']
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ L i j (T (physicalGapRow z j))),
      eventually_all.mpr he] with x hx hj
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hj j
  -- the row identity
  have hrow (i : Fin 2) : physicalGapRow BQz i =
      physicalGapRow (levelGapWeylBlock Q Bz) i - physicalGapRow (levelGapWeylBlock L z) i := by
    apply (T).injective
    rw [map_sub]
    apply Lp.ext
    filter_upwards [hBQ i, hQB' i, hLz i,
      Lp.coeFn_sub (T (physicalGapRow (levelGapWeylBlock Q Bz) i))
        (T (physicalGapRow (levelGapWeylBlock L z) i))] with x h₁ h₂ h₃ h₄
    rw [h₄, Pi.sub_apply, h₁, h₂, h₃, Finset.sum_sub_distrib, sub_sub_cancel]
  have h₀ : BQz.fst = (levelGapWeylBlock Q Bz).fst - (levelGapWeylBlock L z).fst := hrow 0
  have h₁ : BQz.snd = (levelGapWeylBlock Q Bz).snd - (levelGapWeylBlock L z).snd := hrow 1
  rw [WithLp.ext_iff]
  refine Prod.ext ?_ ?_
  · change (BQz - levelGapWeylBlock Q Bz).fst = (-levelGapWeylBlock L z).fst
    rw [WithLp.sub_fst, WithLp.neg_fst, h₀]
    abel
  · change (BQz - levelGapWeylBlock Q Bz).snd = (-levelGapWeylBlock L z).snd
    rw [WithLp.sub_snd, WithLp.neg_snd, h₁]
    abel

/-- Proof of Lemma 9.4 (scalar level gap): the transport pairing is minus the block pairing of the
divided drift commutator. -/
theorem inner_level_gap_drift_commutator_eq
    {B : Fin 3 → ST → ℝ} {t H : ℝ} (hH : H ≠ 0) (bs : Fin 3 → Sc)
    (hbs : ∀ i y, bs i y = (B i (t, y) : ℂ))
    (a : GapMatrixShiftKernel) (qa : Fin 2 → Fin 2 → Space → Space → ℂ)
    (ha : a.measure = Σ) (hqa : ∀ i j z ξ, a.amplitude z ξ i j = qa i j z ξ)
    (hqm : ∀ i j, Measurable (Function.uncurry (qa i j)))
    {E : Space → ℝ} (hE : Integrable E Σ) (hqE : ∀ i j z ξ, ‖qa i j z ξ‖ ≤ E z)
    (Q L : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j (u : L²), Q i j u =ᵐ[volume] weylFourierOp Σ (qa i j) u)
    (hL : ∀ i j (v : Sc), L i j (T (v.toLp 2)) =ᵐ[volume] fun x ↦ ((H : ℝ) : ℂ)⁻¹ *
      (weylFourierOp Σ (qa i j)
          (weylFourierOp volume (levelScaledGraphDriftAmplitude B t H) (𝓕 v : Sc)) x -
        weylFourierOp volume (levelScaledGraphDriftAmplitude B t H)
          (weylFourierOp Σ (qa i j) (𝓕 v : Sc)) x))
    (v : Fin 2 → Sc) (z Bz BQz : GapL²)
    (hz : ∀ j, physicalGapRow z j = (v j).toLp 2)
    (hBz : ∀ i, (T (physicalGapRow Bz i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (fun j ↦ ((𝓕 (v j) : Sc) : Space → ℂ)) i)
    (hBQz : ∀ i, (T (physicalGapRow BQz i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action
        (a.action (fun j ↦ ((𝓕 (v j) : Sc) : Space → ℂ))) i) :
    inner ℝ z (BQz - levelGapWeylBlock Q Bz) = -inner ℝ z (levelGapWeylBlock L z) := by
  rw [level_gap_drift_commutator_rows_eq hH bs hbs a qa ha hqa hqm hE hqE Q L hQ hL v z Bz
    BQz hz hBz hBQz, inner_neg_right]

/-- The spatial `L²` slice of a spacetime Schwartz function is the `L²`
class of its Schwartz slice. -/
theorem spacetimeSchwartzSliceL2_eq_toLp (p : 𝓢(ST, ℂ)) (t : ℝ) :
    spacetimeSchwartzSliceL2 p t = (physicalGapSchwartzSlice p t).toLp 2 volume := by
  apply Lp.ext
  exact (memLp_spacetimeSchwartz_slice p t).coeFn_toLp.trans
    (((physicalGapSchwartzSlice p t).coeFn_toLp two_ne_zero volume).trans
      (.of_forall (physicalGapSchwartzSlice_apply p t))).symm

/-- Proof of Lemma 9.4 (scalar level gap), transport row of the actual physical rows. For the Hill
pair `z` of two spacetime Schwartz rows, the drift rows `Bz = d` (given through
`annularPhysicalDrift`, as produced by the physical evolution), the vector `BQz` whose Fourier rows
are the drift kernel applied to the physical cutoff kernel action on `z` (as produced in
`LevelGapPhysicalPrincipalRows`), the physical Weyl block `Q` of the cutoff profile and any block
`L` acting on Schwartz rows as the divided drift commutator (as produced by
`exists_level_gap_transport_commutator_cost`), `⟪z, BQz - Q Bz⟫ = -⟪z, L z⟫`. -/
theorem inner_physical_gap_transport_row_eq
    {B : Fin 3 → ST → ℝ} {Z₁ Z₂ : ScalarCoordinates 3 → ℝ} {t : ℝ}
    {V₀ : ℝ → ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    {m : ST → LevelMetric} {H θ : ℝ → ℝ} {y₀ : Space} (hH : H t ≠ 0)
    (bs : Fin 3 → Sc) (hbs : ∀ i y, bs i y = (B i (t, y) : ℂ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ y, p₁ (t, y) = (Z₁ (scalarSliceMap t y) : ℂ))
    (hp₂ : ∀ y, p₂ (t, y) = (Z₂ (scalarSliceMap t y) : ℂ))
    (hB : ∀ i, Differentiable ℝ (B i ∘ levelPhysicalCoordinates))
    (hZ₁ : Differentiable ℝ Z₁) (hZ₂ : Differentiable ℝ Z₂)
    (d : L² × L²)
    (hd₁ : (d.1 : Space → ℂ) =ᵐ[volume] fun y ↦
      (annularPhysicalDrift (fun i ↦ B i ∘ levelPhysicalCoordinates) Z₁
        (scalarSliceMap t y) : ℂ))
    (hd₂ : (d.2 : Space → ℂ) =ᵐ[volume] fun y ↦
      (annularPhysicalDrift (fun i ↦ B i ∘ levelPhysicalCoordinates) Z₂
        (scalarSliceMap t y) : ℂ))
    (Q L : Fin 2 → Fin 2 → L² →L[ℂ] L²) {E : Space → ℝ} :
    let qa := fun i j ↦ levelGapPhysicalAmplitude V₀ P χ 0 m H θ y₀ i j t
    let W := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ P χ 0 m H θ t) y₀
    let f : Fin 2 → Sc := ![𝓕 (physicalGapSchwartzSlice p₁ t),
      𝓕 (physicalGapSchwartzSlice p₂ t)]
    let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    (∀ i j, Measurable (Function.uncurry (qa i j))) →
    Integrable E Σ → (∀ i j z ξ, ‖qa i j z ξ‖ ≤ E z) →
    (∀ i j (u : L²), Q i j u =ᵐ[volume] weylFourierOp Σ (qa i j) u) →
    (∀ i j (v : Sc), L i j (T (v.toLp 2)) =ᵐ[volume] fun x ↦ ((H t : ℝ) : ℂ)⁻¹ *
      (weylFourierOp Σ (qa i j)
          (weylFourierOp volume (levelScaledGraphDriftAmplitude B t (H t)) (𝓕 v : Sc)) x -
        weylFourierOp volume (levelScaledGraphDriftAmplitude B t (H t))
          (weylFourierOp Σ (qa i j) (𝓕 v : Sc)) x)) →
    ∀ BQz : GapL², (∀ i, (T (physicalGapRow BQz i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (W.action (fun j ↦ f j)) i) →
    inner ℝ z (BQz - levelGapWeylBlock Q (WithLp.toLp 2 d)) =
      -inner ℝ z (levelGapWeylBlock L z) := by
  intro qa W f z hqm hE hqE hQ hL BQz hBQz
  let v : Fin 2 → Sc := ![physicalGapSchwartzSlice p₁ t, physicalGapSchwartzSlice p₂ t]
  have hfv : (fun j ↦ ((f j : Sc) : Space → ℂ)) = fun j ↦ ((𝓕 (v j) : Sc) : Space → ℂ) := by
    funext j
    fin_cases j <;> rfl
  have hz (j : Fin 2) : physicalGapRow z j = (v j).toLp 2 := by
    fin_cases j
    · exact spacetimeSchwartzSliceL2_eq_toLp p₁ t
    · exact spacetimeSchwartzSliceL2_eq_toLp p₂ t
  have hBz := fourier_physical_gap_scheduled_drift_rows bs hbs p₁ p₂ hp₁ hp₂ hB hZ₁ hZ₂ d hd₁ hd₂
  have hBz' : ∀ i, (T (physicalGapRow (WithLp.toLp 2 d) i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (fun j ↦ ((𝓕 (v j) : Sc) : Space → ℂ)) i := by
    intro i
    rw [← hfv]
    exact hBz i
  have hBQz' : ∀ i, (T (physicalGapRow BQz i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action
        (W.action (fun j ↦ ((𝓕 (v j) : Sc) : Space → ℂ))) i := by
    intro i
    rw [← hfv]
    exact hBQz i
  exact inner_level_gap_drift_commutator_eq hH bs hbs W qa rfl (fun _ _ _ _ ↦ rfl) hqm hE hqE
    Q L hQ hL v z (WithLp.toLp 2 d) BQz hz hBz' hBQz'

end NLW
