module

public import NLW.Scalar.AnnularOperatorTail
public import NLW.Scalar.LevelMidpointKernel

import NLW.Scalar.WeightedProduct

import NLW.Scalar.ThresholdMonotone
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Separated terms in the weighted level estimate

The diagonal multiplier and the spatially varying annular symbol have
different roles in the reconstruction estimate. The velocity component
uses the time derivative of the full cutoff, including its ramp.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

local notation "λ₀" => (japaneseBracket : Space → ℝ)
local notation "norm₂" => fun {E : Type} [NormedAddCommGroup E] (f : Space → E) ↦
  lpNorm f 2 volume

/-- Fourier action of a cutoff split into its spatially constant multiplier and
its spatially compact Weyl symbol. The ramp can be included in both terms. -/
@[expose] noncomputable def levelWeylCutoff
    (p : Space → ℂ) (b : Space → Space → ℂ) (u : Space → ℂ) (ξ : Space) : ℂ :=
  weylFourierOp volume (windowSpatialFourier b) u ξ + p ξ * u ξ

/-- The field–velocity pair for a cut-off slice. The dotted entries describe
the slow time derivative of the cutoff, including the derivative of its ramp. -/
@[expose] noncomputable def levelWeylCutoffPair
    (H : ℝ) (p pDot : Space → ℂ) (b bDot : Space → Space → ℂ)
    (w wDot : Space → ℂ) (ξ : Space) : WithLp 2 (ℂ × ℂ) :=
  WithLp.toLp 2 (λ₀ ξ • levelWeylCutoff p b w ξ,
    min 1 (H * λ₀ ξ) • (levelWeylCutoff p b wDot ξ + levelWeylCutoff pDot bDot w ξ))

/-- The field–velocity pair at level zero uses the uncut displacement and velocity. -/
@[expose] noncomputable def levelIdentityPair
    (H : ℝ) (w wDot : Space → ℂ) (ξ : Space) : WithLp 2 (ℂ × ℂ) :=
  WithLp.toLp 2 (λ₀ ξ • w ξ, min 1 (H * λ₀ ξ) • wDot ξ)

/-- Finite spatial derivative bounds for the compact Weyl part of a high cutoff.
The spatially constant profile vanishes on the low side of its transition. -/
structure LevelWeylSymbolBounds (S : Set Space) (H K C B : ℝ) (d : ℕ)
    (p : Space → ℂ) (b : Space → Space → ℂ) : Prop where
  profile_zero : ∀ ξ, H * λ₀ ξ < K / C → p ξ = 0
  measurable : Measurable (Function.uncurry b)
  smooth : ∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ b y z)
  spatial_support : ∀ z, tsupport (fun y ↦ b y z) ⊆ S
  frequency_support : ∀ y z, z ∉ annularBand H K (C / 2) → b y z = 0
  derivative_bound : ∀ l ≤ 2 * d, ∀ y z,
    ‖iteratedFDeriv ℝ l (fun x ↦ b x z) y‖ ≤ B * H ^ (-(d : ℤ))

section FixedStage

variable {n : ℕ} {K : ℕ → ℝ} {C : ℝ}

local notation "levels" => Finset.Icc 1 n
local notation "plus[" H "," F₀ "," Δ "]" => (fun ξ : Space ↦ Real.log
    (thresholdWeightPlus levels K Δ F₀ C H (λ₀ ξ)))
local notation "F[" F₀ "," Δ "," j "]" => (F₀ + ∑ l ∈ Finset.Icc 1 j, Δ l)
local notation "bad[" H "," F₀ "," Δ "," j "]" =>
  levelBadOutput (Real.log H⁻¹) F[F₀, Δ, j] plus[H, F₀, Δ]

private theorem bad_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₀ F : ℝ} {G : Space → ℝ} (f g : Space → E) :
    levelBadOutput L₀ F G (fun ξ ↦ f ξ + g ξ) =
      fun ξ ↦ levelBadOutput L₀ F G f ξ + levelBadOutput L₀ F G g ξ := by
  funext ξ
  by_cases h : G ξ < F <;> simp [levelBadOutput, levelWeightedOutput, h, smul_add]

private theorem memLp_pair_and_bound {f g : Space → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    let q := fun ξ ↦ WithLp.toLp 2 (f ξ, g ξ)
    MemLp q 2 volume ∧ norm₂ q ≤ norm₂ f + norm₂ g := by
  intro q
  have hmeas : AEStronglyMeasurable q volume :=
    (WithLp.prod_continuous_toLp 2 ℂ ℂ).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hm : MemLp (fun ξ ↦ ‖f ξ‖ + ‖g ξ‖) 2 volume := hf.norm.add hg.norm
  have hpoint (ξ : Space) : ‖q ξ‖ ≤ ‖f ξ‖ + ‖g ξ‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖f ξ‖ ^ 2 + ‖g ξ‖ ^ 2 ≤ _
    nlinarith only [mul_nonneg (norm_nonneg (f ξ)) (norm_nonneg (g ξ))]
  refine ⟨hm.mono' hmeas (.of_forall hpoint), (lpNorm_mono_real hm hpoint).trans ?_⟩
  exact (lpNorm_add_le hf.norm (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq (by
    rw [lpNorm_norm hf.aestronglyMeasurable, lpNorm_norm hg.aestronglyMeasurable])

private theorem bad_pair {H F₀ : ℝ} {Δ : ℕ → ℝ} (j : ℕ) (f g : Space → ℂ) :
    bad[H, F₀, Δ, j] (fun ξ ↦ WithLp.toLp 2 (f ξ, g ξ)) =
      fun ξ ↦ WithLp.toLp 2 (bad[H, F₀, Δ, j] f ξ, bad[H, F₀, Δ, j] g ξ) := by
  funext ξ
  by_cases h : plus[H, F₀, Δ] ξ < F[F₀, Δ, j]
  · simp only [levelBadOutput, levelWeightedOutput, indicator_of_mem (show
      ξ ∈ {x | plus[H, F₀, Δ] x < F[F₀, Δ, j]} from h)]
    rfl
  · simp only [levelBadOutput, indicator_of_notMem (show
      ξ ∉ {x | plus[H, F₀, Δ] x < F[F₀, Δ, j]} from h)]
    rfl

/-- The bad output at level zero is empty, including for the uncut pair. -/
theorem level_bad_output_zero {H F₀ : ℝ} {Δ : ℕ → ℝ}
    (hΔ : ∀ l, 0 ≤ Δ l) (q : Space → WithLp 2 (ℂ × ℂ)) :
    bad[H, F₀, Δ, 0] q = 0 := by
  funext ξ
  have hbase : F[F₀, Δ, 0] ≤ plus[H, F₀, Δ] ξ := by
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, add_zero,
      thresholdWeightPlus, thresholdWeight, Real.log_exp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hΔ l)
  simp only [levelBadOutput, indicator_of_notMem (show ξ ∉ {x | plus[H, F₀, Δ] x < F[F₀, Δ, 0]} from
    not_lt_of_ge hbase), Pi.zero_apply]

/-- The separated bound for a single cutoff pair, including both terms
in the differentiated cutoff. The constant is fixed before the scale and the
level times, using derivatives through order 2(n + 11). -/
theorem physical_level_bad_output_single {S : Set Space} (hS : IsCompact S)
    {i : ℕ} (hK : Monotone K) (hiK : 0 < K i) (hC : 2 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B →
      ∀ {j : ℕ}, j ≤ n → j ≤ i →
      ∀ {Δ : ℕ → ℝ}, (∀ l, 0 ≤ Δ l) →
      (∀ l ∈ Finset.Icc 1 n, Δ l ≤ Real.log H⁻¹ / 32) →
      ∀ {p pDot b bDot},
      LevelWeylSymbolBounds S H (K i) C B (n + 11) p b →
      LevelWeylSymbolBounds S H (K i) C B (n + 11) pDot bDot →
      ∀ {w wDot U : Space → ℂ}, Measurable w → Measurable wDot →
      MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ C H ξ • (λ₀ ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ C H ξ • wDot ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ C H ξ • U ξ) 2 volume →
      let v := bad[H, F₀, Δ, j] (levelWeylCutoffPair H p pDot b bDot w wDot)
      MemLp v 2 volume ∧ norm₂ v ≤ D * B * H ^ 3 * (annularTailX levels K Δ F₀ C H w wDot + annularTailY levels K Δ F₀ C H U) := by
  obtain ⟨D₁, hD₁, tail₁⟩ := memLp_levelBadOutput_weyl (n := n) (s := 0) (t := 1)
    (k := 3) (d := n + 11) hS hK hiK hC (by omega)
  obtain ⟨D₀, hD₀, tail₀⟩ := memLp_levelBadOutput_weyl (n := n) (s := 0) (t := 0)
    (k := 3) (d := n + 11) hS hK hiK hC (by omega)
  refine ⟨2 * D₁ + 4 * D₀, by positivity, ?_⟩
  intro H B F₀ hH hsmall hB j hj hji Δ hΔ hcap p pDot b bDot hb hd w wDot U hw hv hw₂ hv₂ hU₂ v
  obtain ⟨hField, hvL, _, _⟩ := annular_tail_reweight (F := F₀) 3 hH hsmall le_rfl hcap hw₂ hv₂ hU₂
  have hwNorm (ξ : Space) : ‖w ξ‖ ≤ ‖λ₀ ξ • w ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ)
  have hwL : MemLp w 2 volume := hField.mono hw.aestronglyMeasurable (.of_forall hwNorm)
  have hwM : norm₂ w ≤ annularTailMass w wDot U := by
    have h := lpNorm_mono_real hField.norm hwNorm
    rw [lpNorm_norm hField.aestronglyMeasurable] at h
    unfold annularTailMass
    linarith only [h, lpNorm_nonneg (f := wDot) (p := 2) (μ := volume),
      lpNorm_nonneg (f := U) (p := 2) (μ := volume)]
  have hvM : norm₂ wDot ≤ annularTailMass w wDot U := by
    unfold annularTailMass
    linarith only [lpNorm_nonneg (f := fun ξ ↦ λ₀ ξ • w ξ) (p := 2) (μ := volume),
      lpNorm_nonneg (f := U) (p := 2) (μ := volume)]
  let r := fun ξ ↦ min 1 (H * λ₀ ξ)
  have hr : Measurable r := measurable_const.min
    (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable)
  have hrRange (ξ : Space) : 0 ≤ r ξ ∧ r ξ ≤ 1 :=
    ⟨le_min zero_le_one (mul_nonneg hH.le (japaneseBracket_pos ξ).le), min_le_left _ _⟩
  have h₁ := tail₁ hH hsmall hB hj hji hΔ hcap hb.measurable hb.smooth hb.spatial_support
    hb.frequency_support hb.derivative_bound hw hw₂ hv₂ hU₂
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hwL)
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hwM)
    (a := fun _ ↦ 1) measurable_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  have h₂ := tail₀ hH hsmall hB hj hji hΔ hcap hb.measurable hb.smooth hb.spatial_support
    hb.frequency_support hb.derivative_bound hv hw₂ hv₂ hU₂
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hvL)
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hvM) hr hrRange
  have h₃ := tail₀ hH hsmall hB hj hji hΔ hcap hd.measurable hd.smooth hd.spatial_support
    hd.frequency_support hd.derivative_bound hw hw₂ hv₂ hU₂
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hwL)
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hwM) hr hrRange
  simp only [pow_one, pow_zero, one_smul] at h₁ h₂ h₃
  have removeDiagonal (m : Space → ℝ) (u : Space → ℂ) {p₀ b₀}
      (hp : ∀ ξ, H * λ₀ ξ < K i / C → p₀ ξ = 0) :
      bad[H, F₀, Δ, j] (fun ξ ↦ m ξ • levelWeylCutoff p₀ b₀ u ξ) =
        bad[H, F₀, Δ, j] (fun ξ ↦ m ξ • weylFourierOp volume (windowSpatialFourier b₀) u ξ) := by
    simpa only [levelWeylCutoff, smul_add, smul_mul_assoc] using
      (levelBadOutput_add_high_multiplier (F₀ := F₀) (H := H) (L := Real.log H⁻¹) hj hji hK
        (by linarith only [hC] : 0 < C) hΔ (u := u)
        (v := fun ξ ↦ m ξ • weylFourierOp volume (windowSpatialFourier b₀) u ξ)
        (a := fun ξ ↦ m ξ • p₀ ξ) (fun ξ hx ↦ by rw [hp ξ hx, smul_zero]))
  dsimp only [v, levelWeylCutoffPair]
  rw [bad_pair]
  have hvelocity : (fun ξ ↦ r ξ • (levelWeylCutoff p b wDot ξ + levelWeylCutoff pDot bDot w ξ)) =
      (fun ξ ↦ r ξ • levelWeylCutoff p b wDot ξ + r ξ • levelWeylCutoff pDot bDot w ξ) :=
    funext fun ξ ↦ smul_add _ _ _
  let pair := fun ξ ↦ WithLp.toLp 2
    (bad[H, F₀, Δ, j] (fun ζ ↦ λ₀ ζ • levelWeylCutoff p b w ζ) ξ,
      bad[H, F₀, Δ, j] (fun ζ ↦ r ζ • (levelWeylCutoff p b wDot ζ +
        levelWeylCutoff pDot bDot w ζ)) ξ)
  change MemLp pair 2 volume ∧ norm₂ pair ≤ _
  dsimp only [pair]
  rw [hvelocity, bad_add, removeDiagonal λ₀ w hb.profile_zero,
    removeDiagonal r wDot hb.profile_zero, removeDiagonal r w hd.profile_zero]
  obtain ⟨hm, hn⟩ := memLp_pair_and_bound h₁.1 (h₂.1.add h₃.1)
  refine ⟨hm, hn.trans ?_⟩
  have hsum := lpNorm_add_le h₂.1 (g := bad[H, F₀, Δ, j] (fun ξ ↦ r ξ •
    weylFourierOp volume (windowSpatialFourier bDot) w ξ)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let X := annularTailX levels K Δ F₀ C H w wDot
  let Y := annularTailY levels K Δ F₀ C H U
  calc
    _ ≤ (2 * D₁ * B * H ^ 3 * (X + Y)) +
        (2 * D₀ * B * H ^ 3 * (X + Y) + 2 * D₀ * B * H ^ 3 * (X + Y)) :=
      add_le_add h₁.2.1 (hsum.trans (add_le_add h₂.2.1 h₃.2.1))
    _ = _ := by ring

/-- The two neighboring Fourier Weyl cutoff pairs have a common bad-output
bound at stage n. The constant is fixed from finitely many symbol orders
before any starting times, and the zeroth pair is exactly the uncut pair.
The physical diagonal truncation is estimated separately. -/
theorem physical_level_bad_output_bound {S : Set Space} (hS : IsCompact S)
    (hK : Monotone K) (hKpos : ∀ i, 0 < K i) (hC : 2 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B →
      ∀ {Δ : ℕ → ℝ}, (∀ l, 0 ≤ Δ l) →
      (∀ l ∈ Finset.Icc 1 n, Δ l ≤ Real.log H⁻¹ / 32) →
      ∀ {p pDot : ℕ → Space → ℂ} {b bDot : ℕ → Space → Space → ℂ},
      (∀ i ∈ Finset.Icc 1 (n + 1),
        LevelWeylSymbolBounds S H (K i) C B (n + 11) (p i) (b i)) →
      (∀ i ∈ Finset.Icc 1 (n + 1),
        LevelWeylSymbolBounds S H (K i) C B (n + 11) (pDot i) (bDot i)) →
      ∀ {w wDot U : Space → ℂ}, Measurable w → Measurable wDot →
      MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ C H ξ • (λ₀ ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ C H ξ • wDot ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ C H ξ • U ξ) 2 volume →
      let q : ℕ → Space → WithLp 2 (ℂ × ℂ) := fun i ↦
        if i = 0 then levelIdentityPair H w wDot else
          levelWeylCutoffPair H (p i) (pDot i) (b i) (bDot i) w wDot
      ∀ j ≤ n, norm₂ (bad[H, F₀, Δ, j] (q j)) + norm₂ (bad[H, F₀, Δ, j] (q (j + 1))) ≤
        D * B * H ^ 3 * (annularTailX levels K Δ F₀ C H w wDot + annularTailY levels K Δ F₀ C H U) := by
  classical
  choose D hD htail using fun i ↦
    physical_level_bad_output_single (n := n) hS hK (hKpos i) hC
  let M := ∑ i ∈ Finset.Icc 1 (n + 1), D i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hD i
  refine ⟨2 * M, by positivity, ?_⟩
  intro H B F₀ hH hsmall hB Δ hΔ hcap p pDot b bDot hb hd w wDot U hw hv hw₂ hv₂ hU₂ q j hj
  by_cases hj₀ : j = 0
  · subst j
    simp only [level_bad_output_zero hΔ, lpNorm_zero, add_zero]
    have hxy : 0 ≤ annularTailX levels K Δ F₀ C H w wDot + annularTailY levels K Δ F₀ C H U :=
      add_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
    positivity
  have hi : j ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hi' : j + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h₁ := (htail j hH hsmall hB hj le_rfl hΔ hcap (hb j hi) (hd j hi)
    hw hv hw₂ hv₂ hU₂).2
  have h₂ := (htail (j + 1) hH hsmall hB hj (Nat.le_succ j) hΔ hcap (hb _ hi') (hd _ hi')
    hw hv hw₂ hv₂ hU₂).2
  simp only [q, ite_eq_right hj₀, Nat.add_one_ne_zero, ite_false]
  let X := annularTailX levels K Δ F₀ C H w wDot
  let Y := annularTailY levels K Δ F₀ C H U
  have hxy : 0 ≤ X + Y := add_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
  have hsum : D j + D (j + 1) ≤ 2 * M := by
    have hm₁ := Finset.single_le_sum (f := D) (fun i _ ↦ hD i) hi
    have hm₂ := Finset.single_le_sum (f := D) (fun i _ ↦ hD i) hi'
    exact (add_le_add hm₁ hm₂).trans_eq (by ring)
  calc
    _ ≤ D j * B * H ^ 3 * (X + Y) + D (j + 1) * B * H ^ 3 * (X + Y) :=
      add_le_add h₁ h₂
    _ = (D j + D (j + 1)) * B * H ^ 3 * (X + Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hB) (by positivity)) hxy

end FixedStage

/-- The compact-frequency contribution to the physical kernel truncation
error. The inverse Fourier transform is in the scaled frequency variable. -/
@[expose] noncomputable def levelKernelTruncation
    (H : ℝ) (χ : Space → ℝ) (b : Space → Space → ℂ) (x y : Space) : ℂ :=
  ((χ (x - y) - 1) * (H ^ 3)⁻¹) •
    𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (H⁻¹ • (x - y))

/-- Rescaling the inverse Fourier transform identifies the error with
multiplication of the physical midpoint kernel by the diagonal cutoff minus one. -/
theorem levelKernelTruncation_eq_inverse_fourier {H : ℝ} (hH : 0 < H) (χ : Space → ℝ)
    (b : Space → Space → ℂ) (x y : Space) :
    levelKernelTruncation H χ b x y =
      (χ (x - y) - 1) •
        𝓕⁻ (fun ξ ↦ b ((1 / 2 : ℝ) • (x + y)) (H • ξ)) (x - y) := by
  let z := x - y
  let p := b ((1 / 2 : ℝ) • (x + y))
  let f := fun ξ : Space ↦ (Real.fourierChar (inner ℝ ξ (H⁻¹ • z))) • p ξ
  have heq (ξ : Space) :
      Real.fourierChar (inner ℝ ξ z) • p (H • ξ) = f (H • ξ) := by
    dsimp only [f]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
  have hi : (∫ ξ, f (H • ξ)) = (H ^ 3)⁻¹ • ∫ ξ, f ξ := by
    simpa only [finrank_euclideanSpace_fin] using
      (Measure.integral_comp_smul_of_nonneg (volume : Measure Space) f H (hR := hH.le))
  rw [levelKernelTruncation, Real.fourierInv_eq, Real.fourierInv_eq]
  change ((χ z - 1) * (H ^ 3)⁻¹) • (∫ ξ, f ξ) =
    (χ z - 1) • ∫ ξ, Real.fourierChar (inner ℝ ξ z) • p (H • ξ)
  simp only [heq, hi, smul_smul]

/-- Integrating by parts in scaled frequency yields both the requested
stage-dependent power of the scale and integrable relative-position decay.
The same estimate applies to derivative symbols with their own finite
seminorm bounds. -/
theorem norm_levelKernelTruncation_le {S : Set Space} (hS : IsCompact S)
    {H ρ B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hB : 0 ≤ B)
    {χ : Space → ℝ} (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hnear : ∀ x, ‖x‖ < ρ → χ x = 1)
    {b : Space → Space → ℂ} {m d : ℕ} (hm : m + 8 ≤ 2 * d)
    (hs : ∀ z, ContDiff ℝ (2 * d : ℕ) (b z))
    (hc : ∀ z, tsupport (b z) ⊆ S)
    (hb : ∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (b z) ξ‖ ≤ B)
    (x y : Space) :
    ‖levelKernelTruncation H χ b x y‖ ≤
      (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + 3)) *
        H ^ m * λ₀ (x - y) ^ (-5 : ℤ) := by
  let z := x - y
  let v := -(H⁻¹ • z)
  let c := min ρ 1
  have hc₀ : 0 < c := lt_min hρ zero_lt_one
  have hF : 0 ≤ compactFourierDecayConstant d S := by
    unfold compactFourierDecayConstant
    positivity
  by_cases hz : ‖z‖ < ρ
  · rw [levelKernelTruncation, show χ (x - y) = 1 from hnear z hz, sub_self,
      zero_mul, zero_smul, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hF hB)
      (pow_nonneg (inv_nonneg.mpr hc₀.le) _)) (pow_nonneg hH.le _))
      (zpow_nonneg (japaneseBracket_pos _).le _)
  have hscale : c / H ≤ λ₀ v := by
    calc
      c / H ≤ ‖z‖ / H := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (le_of_not_gt hz)) hH.le
      _ = ‖v‖ := by
        rw [show v = -(H⁻¹ • z) from rfl, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hH.le), div_eq_mul_inv, mul_comm]
      _ ≤ _ := norm_le_japaneseBracket _
  have hspace : λ₀ z ≤ λ₀ v := by
    apply Real.sqrt_le_sqrt
    rw [show ‖v‖ = H⁻¹ * ‖z‖ by
      rw [show v = -(H⁻¹ • z) from rfl, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hH).2 hH₁)) 2) _
  have hp : λ₀ v ^ (-(↑(2 * d) : ℤ)) ≤
      (H * c⁻¹) ^ (m + 3) * λ₀ z ^ (-5 : ℤ) := by
    calc
      _ ≤ λ₀ v ^ (-(↑(m + 3) : ℤ) + -5) :=
        zpow_le_zpow_right₀ (one_le_japaneseBracket _) (by omega)
      _ = (λ₀ v ^ (m + 3))⁻¹ * λ₀ v ^ (-5 : ℤ) := by
        rw [zpow_add₀ (japaneseBracket_pos v).ne', zpow_neg, zpow_natCast]
      _ ≤ (H * c⁻¹) ^ (m + 3) * λ₀ z ^ (-5 : ℤ) := by
        refine mul_le_mul ?_ ?_ (zpow_nonneg (japaneseBracket_pos v).le _) (by positivity)
        · rw [← inv_pow, ← div_eq_mul_inv, ← inv_div]
          exact pow_le_pow_left₀ (inv_nonneg.mpr (japaneseBracket_pos v).le)
            ((inv_le_inv₀ (japaneseBracket_pos v) (div_pos hc₀ hH)).2 hscale) _
        · rw [show (-5 : ℤ) = -(5 : ℤ) from rfl, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
          exact (inv_le_inv₀ (pow_pos (japaneseBracket_pos v) 5)
            (pow_pos (japaneseBracket_pos z) 5)).2
              (pow_le_pow_left₀ (japaneseBracket_pos z).le hspace _)
  have hcut : |χ z - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [(hχ z).1], by linarith only [(hχ z).2]⟩
  have hw := norm_fourier_le_compact_derivative_bound hS (hs ((1 / 2 : ℝ) • (x + y)))
    (hc _) (fun k hk ξ ↦ hb k hk _ ξ) v
  rw [levelKernelTruncation, Real.fourierInv_eq_fourier_neg, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hH.le _))]
  change |χ z - 1| * (H ^ 3)⁻¹ * ‖𝓕 (b ((1 / 2 : ℝ) • (x + y))) v‖ ≤ _
  calc
    _ ≤ (H ^ 3)⁻¹ * ((compactFourierDecayConstant d S * B) * λ₀ v ^ (-(↑(2 * d) : ℤ))) :=
      mul_le_mul ((mul_le_mul_of_nonneg_right hcut (by positivity)).trans_eq (one_mul _))
        hw (norm_nonneg _) (by positivity)
    _ ≤ (H ^ 3)⁻¹ * ((compactFourierDecayConstant d S * B) *
        ((H * c⁻¹) ^ (m + 3) * λ₀ z ^ (-5 : ℤ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_pow, pow_add H]
      field_simp [hH.ne']
      ring

private theorem sum_succ_interval (f : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, f (i - 1) = ∑ i ∈ Finset.range j, f i := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have he : (Finset.range j).map e = Finset.Icc 1 j := by
    ext i
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro hi
      exact ⟨i - 1, by omega, by omega⟩
  rw [← he, Finset.sum_map]
  rfl

/-- The smooth level exponent can be written with paper indices, which start at one for the
increments. -/
theorem smoothLevel_eq_sum_stageIncrements (γ δ : ℝ) (A t : ℕ → ℝ) (j : ℕ) (a : ℝ) :
    smoothLevel γ (δ / 32) A t j a =
      γ * a + ∑ i ∈ Finset.Icc 1 j, smoothStageIncrement A t δ (i - 1) a := by
  rw [sum_succ_interval (fun i ↦ smoothStageIncrement A t δ i a) j, smoothLevel, Finset.mul_sum]
  rfl

private theorem sum_threshold_le_of_zero_after {j : ℕ} {s : Finset ℕ} {Δ : ℕ → ℝ}
    (hΔ : ∀ i, 0 ≤ Δ i) (hz : ∀ i ∈ s, j ≤ i → Δ i = 0) :
    ∑ i ∈ s, Δ i ≤ ∑ i ∈ Finset.range j, Δ i := by
  classical
  let t := s ∩ Finset.range j
  have ht : ∑ i ∈ t, Δ i = ∑ i ∈ s, Δ i :=
    Finset.sum_subset Finset.inter_subset_left fun i hi hnot ↦
      hz i hi (le_of_not_gt fun hij ↦ hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_range.mpr hij⟩))
  rw [← ht]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ ↦ hΔ i

/-- A source frequency with weight above the current level has passed the
next frequency threshold and the end of the next time ramp. -/
theorem physical_level_source_excess {A t K : ℕ → ℝ}
    (hA : Monotone A) (ht : ∀ i, 0 < t i) (hK : Monotone K)
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (γ H a : ℝ) (s : Finset ℕ) (j : ℕ) (ξ : Space)
    (hx : smoothLevel γ (δ / 32) A t j a <
      Real.log (thresholdWeightMinus s K (fun i ↦ smoothStageIncrement A t δ i a)
        (γ * a) C H (λ₀ ξ))) :
    A j < a ∧ C * K j ≤ H * λ₀ ξ := by
  rw [thresholdWeightMinus, thresholdWeight, Real.log_exp, smoothLevel, Finset.mul_sum] at hx
  change γ * a + ∑ i ∈ Finset.range j, smoothStageIncrement A t δ i a < _ at hx
  have hΔ (i : ℕ) : 0 ≤ smoothStageIncrement A t δ i a :=
    mul_nonneg (div_nonneg hδ (by norm_num)) (levelActivation_nonneg (ht i) _)
  constructor
  · by_contra! ha
    apply (not_lt_of_ge (add_le_add_right (sum_threshold_le_of_zero_after hΔ ?_) _)) hx
    intro i _ hi
    unfold smoothStageIncrement
    rw [levelActivation_eq_zero (ht i) (sub_nonpos.mpr (ha.trans (hA hi))), mul_zero]
  · by_contra! hξ
    apply (not_lt_of_ge (add_le_add_right (sum_threshold_le_of_zero_after hΔ ?_) _)) hx
    intro i hi hij
    have hle := (mul_le_mul_of_nonneg_left (hK hij) hC).trans (mem_thresholdLevels.mp hi).2
    exact (not_lt_of_ge hle hξ).elim

/-- On the high-input part the two time cutoffs both equal one, and their
diagonal multipliers cancel. The left multiplier at level zero is the identity. -/
theorem physical_level_source_high_diagonal_eq_zero {A t K : ℕ → ℝ}
    (hA : Monotone A) (hApos : ∀ i, 0 < A i) (ht : ∀ i, 0 < t i)
    (hK : Monotone K) {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (γ H a : ℝ) (s : Finset ℕ) (j : ℕ) (ξ : Space) (p : ℕ → Space → ℂ)
    (hp : ∀ i η, C * K i ≤ H * λ₀ η → p i η = 1)
    (hx : smoothLevel γ (δ / 32) A t j a <
      Real.log (thresholdWeightMinus s K (fun i ↦ smoothStageIncrement A t δ i a)
        (γ * a) C H (λ₀ ξ))) :
    (if j = 0 then (1 : ℂ) else
      (Real.smoothTransition ((a - (A (j - 1) - Real.sqrt (A (j - 1)))) /
        Real.sqrt (A (j - 1))) : ℂ) * p (j - 1) ξ) -
      (Real.smoothTransition ((a - (A j - Real.sqrt (A j))) / Real.sqrt (A j)) : ℂ) *
        p j ξ = 0 := by
  obtain ⟨ha, hξ⟩ := physical_level_source_excess hA ht hK hδ hC γ H a s j ξ hx
  have hramp {i : ℕ} (hij : i ≤ j) :
      Real.smoothTransition ((a - (A i - Real.sqrt (A i))) / Real.sqrt (A i)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (hApos i))).2 (by
      linarith only [ha, hA hij])
  have hpLeft := hp (j - 1) ξ ((mul_le_mul_of_nonneg_left (hK (Nat.sub_le j 1)) hC).trans hξ)
  rw [hramp le_rfl, hp j ξ hξ, hramp (Nat.sub_le j 1), hpLeft]
  simp only [Complex.ofReal_one, mul_one, ite_self, sub_self]

/-- A positive high cutoff has a separated low-output tail, even after
multiplication by the reciprocal scale in the low-frequency coercivity term. -/
theorem physical_level_low_output_bound {S : Set Space} (hS : IsCompact S)
    {K₀ C : ℝ} (hK : 0 < K₀) (hC : 2 ≤ C) (hgap : 2 < K₀ / C) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F Cw : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F →
      ∀ {K Δ : ℕ → ℝ}, (∀ l ∈ Finset.Icc 1 n, Δ l ≤ Real.log H⁻¹ / 32) →
      ∀ {p b}, LevelWeylSymbolBounds S H K₀ C B (n + 11) p b →
      ∀ {w wDot U : Space → ℂ}, Measurable w →
      MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ Cw H ξ • (λ₀ ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ Cw H ξ • wDot ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ Cw H ξ • U ξ) 2 volume →
      let v := {ξ : Space | H * λ₀ ξ ≤ 2}.indicator (levelWeylCutoff p b w)
      MemLp v 2 volume ∧ Real.exp (-F) * H⁻¹ * norm₂ v ≤
        D * B * H ^ 3 * (annularTailX (Finset.Icc 1 n) K Δ F₀ Cw H w wDot +
          annularTailY (Finset.Icc 1 n) K Δ F₀ Cw H U) := by
  have hC' : 1 ≤ C / 2 := by linarith only [hC]
  obtain ⟨D, hD, htail⟩ := memLp_low_output_weyl (s := 0) (t := 0) (m := n + 6)
    (d := n + 11) hS hK hC' (by omega)
  refine ⟨2 * D, by positivity, ?_⟩
  intro H B F₀ F Cw hH hsmall hB hF K Δ hcap p b hb w wDot U hw hw₂ hv₂ hU₂ v
  let E : Set Space := {ξ | H * λ₀ ξ ≤ 2}
  have hE : MeasurableSet E := measurableSet_le
    (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable) measurable_const
  have hlow (ξ : Space) (hξ : ξ ∈ E) : H * λ₀ ξ < K₀ / (2 * (C / 2)) := by
    rw [show 2 * (C / 2) = C by ring]
    exact lt_of_le_of_lt hξ hgap
  obtain ⟨hField, _, _, hweight⟩ :=
    annular_tail_reweight 3 hH hsmall hF hcap hw₂ hv₂ hU₂
  have hwNorm (ξ : Space) : ‖w ξ‖ ≤ ‖λ₀ ξ • w ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ)
  have hwL : MemLp w 2 volume := hField.mono hw.aestronglyMeasurable (.of_forall hwNorm)
  have hwMass : norm₂ w ≤ annularTailMass w wDot U := by
    have hw' := lpNorm_mono_real hField.norm hwNorm
    rw [lpNorm_norm hField.aestronglyMeasurable] at hw'
    unfold annularTailMass
    linarith only [hw', lpNorm_nonneg (f := wDot) (p := 2) (μ := volume),
      lpNorm_nonneg (f := U) (p := 2) (μ := volume)]
  obtain ⟨_, hm, hnorm⟩ := htail hH hB hE hlow hb.measurable hb.smooth hb.spatial_support
    hb.frequency_support hb.derivative_bound hw
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hwL)
  simp only [pow_zero, one_smul, Nat.cast_zero, neg_zero, zpow_zero] at hm hnorm
  have hv : v = E.indicator (weylFourierOp volume (windowSpatialFourier b) w) := by
    funext ξ
    by_cases hξ : ξ ∈ E
    · have hp := hb.profile_zero ξ (lt_of_le_of_lt hξ hgap)
      simp only [v, show {x : Space | H * λ₀ x ≤ 2} = E from rfl, indicator_of_mem hξ,
        levelWeylCutoff, hp, zero_mul, add_zero]
    · simp only [v, show {x : Space | H * λ₀ x ≤ 2} = E from rfl, indicator_of_notMem hξ]
  rw [hv]
  refine ⟨hm, ?_⟩
  have hmass := hnorm.trans (mul_le_mul_of_nonneg_left hwMass (by positivity))
  have hc : (Finset.Icc 1 n).card = n := by simp [Nat.card_Icc]
  rw [hc] at hweight
  let X := annularTailX (Finset.Icc 1 n) K Δ F₀ Cw H w wDot
  let Y := annularTailY (Finset.Icc 1 n) K Δ F₀ Cw H U
  calc
    _ ≤ Real.exp (-F) * H⁻¹ * (D * B * H ^ (n + 6) * annularTailMass w wDot U) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = D * B * (Real.exp (-F) * H ^ (n + 2 + 3) * annularTailMass w wDot U) := by
      rw [show n + 6 = n + 2 + 3 + 1 by omega, pow_succ]
      field_simp [hH.ne']
    _ ≤ D * B * (2 * H ^ 3 * (X + Y)) :=
      mul_le_mul_of_nonneg_left hweight (mul_nonneg hD hB)
    _ = _ := by ring

/-- Reindex the zero-based implementation of the threshold sum by the
one-based cutoff labels in the separated estimates. -/
theorem thresholdWeight_range_eq_stage (n : ℕ) (K Δ : ℕ → ℝ) (F₀ s H f : ℝ) :
    thresholdWeight (Finset.range n) K Δ F₀ s H f =
      thresholdWeight (Finset.Icc 1 n) (fun i ↦ K (i - 1)) (fun i ↦ Δ (i - 1)) F₀ s H f := by
  classical
  unfold thresholdWeight thresholdLevels
  simp only [Finset.sum_filter]
  rw [sum_succ_interval (fun i ↦ if s * K i ≤ H * f then Δ i else 0) n]

/-- The scheduled frequency weight uses exactly the threshold set for the
current stage, with the standard one-based cutoff labels. -/
theorem weightedLevelFrequencyWeight_eq_stage
    {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (K : ℕ → ℝ) (γ h δ s a : ℝ) (ξ : Space) :
    weightedLevelFrequencyWeight hB t K γ h δ s (a, ξ) =
      thresholdWeight (Finset.Icc 1 (delayedLevelCount A hB a))
        (fun i ↦ K (i - 1)) (fun i ↦ smoothStageIncrement A t δ (i - 1) a)
        (γ * a) s (sourceScheduleScale h δ a) (λ₀ ξ) := by
  unfold weightedLevelFrequencyWeight
  change thresholdWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a)
    K (fun i ↦ smoothStageIncrement A t δ i a) (γ * a) s
      (sourceScheduleScale h δ a) (λ₀ ξ) = _
  rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hgap)]
  exact thresholdWeight_range_eq_stage _ _ _ _ _ _ _

/-- The reconstruction norm of the uncut pair equals the two-component
spatial norm used by the annular tail estimate. -/
theorem lpNorm_levelIdentityPair_weighted
    (s : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ C : ℝ) {H : ℝ} (hL : 0 ≤ Real.log H⁻¹)
    {w wDot : Space → ℂ}
    (hw : MemLp (fun ξ ↦ annularTailPlus s K Δ F₀ C H ξ • (λ₀ ξ • w ξ)) 2 volume)
    (hv : MemLp (fun ξ ↦ annularTailVelocity s K Δ F₀ C H ξ • wDot ξ) 2 volume) :
    norm₂ (levelWeightedOutput (Real.log H⁻¹)
      (fun ξ ↦ Real.log (thresholdWeightPlus s K Δ F₀ C H (λ₀ ξ)))
      (levelIdentityPair H w wDot)) = annularTailX s K Δ F₀ C H w wDot := by
  let f := fun ξ ↦ annularTailPlus s K Δ F₀ C H ξ • (λ₀ ξ • w ξ)
  let g := fun ξ ↦ annularTailVelocity s K Δ F₀ C H ξ • wDot ξ
  have heq : levelWeightedOutput (Real.log H⁻¹)
      (fun ξ ↦ Real.log (thresholdWeightPlus s K Δ F₀ C H (λ₀ ξ)))
      (levelIdentityPair H w wDot) = fun ξ ↦ WithLp.toLp 2 (f ξ, g ξ) := by
    funext ξ
    have hm : 0 < thresholdWeightPlus s K Δ F₀ C H (λ₀ ξ) := Real.exp_pos _
    unfold levelWeightedOutput levelIdentityPair f g annularTailVelocity annularTailPlus
    rw [Real.exp_neg, Real.exp_log hm, show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring,
      Real.rpow_neg hL, ← WithLp.toLp_smul, Prod.smul_mk]
    simp only [mul_smul]
  rw [heq]
  have hf := (memLp_pair_and_bound hw hv).1
  have hp := lpNorm_level_pair_sq hf
  change norm₂ (fun ξ ↦ WithLp.toLp 2 (f ξ, g ξ)) ^ 2 = norm₂ f ^ 2 + norm₂ g ^ 2 at hp
  unfold annularTailX
  rw [← hp, Real.sqrt_sq lpNorm_nonneg]

/-- The portion of the source at or below the current exponent can be passed
through any cutoff with an ordinary spatial L² bound. -/
theorem physical_level_source_good_bound
    (s : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ F C H : ℝ) {U : Space → ℂ}
    (hU : MemLp (fun ξ ↦ annularTailMinus s K Δ F₀ C H ξ • U ξ) 2 volume) :
    let good := {ξ : Space | Real.log (thresholdWeightMinus s K Δ F₀ C H (λ₀ ξ)) ≤ F}
    MemLp (good.indicator U) 2 volume ∧
      Real.exp (-F) * norm₂ (good.indicator U) ≤ annularTailY s K Δ F₀ C H U := by
  intro good
  let W := fun ξ : Space ↦ thresholdWeightMinus s K Δ F₀ C H (λ₀ ξ)
  let g := fun ξ ↦ (W ξ)⁻¹ • U ξ
  let f := good.indicator U
  have hW : Measurable W := (measurable_thresholdWeight s K Δ F₀ C H).comp
    lipschitzWith_japaneseBracket.continuous.measurable
  have hWpos (ξ : Space) : 0 < W ξ := Real.exp_pos _
  have hgood : MeasurableSet good :=
    measurableSet_le (Real.measurable_log.comp hW) measurable_const
  have hf : AEStronglyMeasurable f volume := by
    have heq : (fun ξ ↦ W ξ • g ξ) = U := by
      funext ξ
      dsimp only [g]
      rw [smul_smul, mul_inv_cancel₀ (hWpos ξ).ne', one_smul]
    have hmeas : AEStronglyMeasurable (fun ξ ↦ W ξ • g ξ) volume :=
      hW.aestronglyMeasurable.smul hU.aestronglyMeasurable
    exact (heq ▸ hmeas).indicator hgood
  have hdom (ξ : Space) : ‖(Real.exp (-F) • f) ξ‖ ≤ ‖g ξ‖ := by
    change ‖Real.exp (-F) • f ξ‖ ≤ ‖g ξ‖
    by_cases hξ : ξ ∈ good
    · have hs : W ξ ≤ Real.exp F := by
        have hlog : Real.log (W ξ) ≤ F := hξ
        rw [← Real.exp_log (hWpos ξ)]
        exact Real.exp_le_exp.mpr hlog
      have hcoeff : Real.exp (-F) ≤ (W ξ)⁻¹ := by
        rw [Real.exp_neg]
        exact (inv_le_inv₀ (Real.exp_pos _) (hWpos ξ)).2 hs
      rw [show f ξ = U ξ from indicator_of_mem hξ _, show g ξ = (W ξ)⁻¹ • U ξ from rfl,
        norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (inv_nonneg.mpr (hWpos ξ).le)]
      exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    · rw [show f ξ = 0 from indicator_of_notMem hξ _, smul_zero, norm_zero]
      exact norm_nonneg _
  have hscaled : MemLp (Real.exp (-F) • f) 2 volume :=
    hU.mono (hf.const_smul _) (.of_forall hdom)
  have hnorm := lpNorm_mono_real hU.norm hdom
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (Real.exp_pos _).le,
    lpNorm_norm hU.aestronglyMeasurable] at hnorm
  refine ⟨?_, hnorm⟩
  simpa only [smul_smul, inv_mul_cancel₀ (Real.exp_pos (-F)).ne', one_smul] using
    hscaled.const_smul (Real.exp (-F))⁻¹

/-- A measurable high input projection outside the enlarged annulus gives
an arbitrary scale gain for a spatially compact Weyl symbol. -/
theorem memLp_high_input_level_weyl {S : Set Space} (hS : IsCompact S)
    {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C) {m d : ℕ} (hd : m + 5 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B : ℝ}, 0 < H → 0 ≤ B →
      ∀ {E : Set Space}, MeasurableSet E →
      (∀ η ∈ E, 2 * C * K < H * λ₀ η) →
      ∀ {b : Space → Space → ℂ}, Measurable (Function.uncurry b) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ b y z)) →
      (∀ z, tsupport (fun y ↦ b y z) ⊆ S) →
      (∀ y z, z ∉ annularBand H K C → b y z = 0) →
      (∀ l ≤ 2 * d, ∀ y z, ‖iteratedFDeriv ℝ l (fun x ↦ b x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {U : Space → ℂ}, Measurable U → MemLp U 2 volume →
      let v := weylFourierOp volume (windowSpatialFourier b) (E.indicator U)
      MemLp v 2 volume ∧ norm₂ v ≤ D * B * H ^ m * norm₂ U := by
  obtain ⟨D, hD, htail⟩ := memLp_localizedWeylFourierKernel (s := 0) (t := 0)
    (m := m) hS hK hC (by omega : 0 + 0 + m + 5 ≤ d)
  refine ⟨D, hD, ?_⟩
  intro H B hH hB E hE hhigh b hb hs hc ha hbnd U hU hU₂ v
  let midpoint (ξ η : Space) := (1 / 2 : ℝ) • (ξ + η)
  let χ (ξ η : Space) := (E.indicator (fun _ ↦ (1 : ℂ)) η) *
    (annularBand H K C).indicator (fun _ ↦ (1 : ℂ)) (midpoint ξ η)
  have hmid : Measurable (Function.uncurry midpoint) :=
    (continuous_const_smul (1 / 2 : ℝ)).measurable.comp (measurable_fst.add measurable_snd)
  have hχ : Measurable (Function.uncurry χ) :=
    ((measurable_const.indicator hE).comp measurable_snd).mul
      ((measurable_const.indicator (measurableSet_annularBand H K C)).comp hmid)
  have hχ₁ (ξ η : Space) : ‖χ ξ η‖ ≤ 1 := by
    by_cases he : η ∈ E <;> by_cases hz : midpoint ξ η ∈ annularBand H K C <;>
      simp [χ, he, hz]
  have hsep (ξ η : Space) (h : χ ξ η ≠ 0) : AnnularlySeparated H K C ξ η := by
    have he : η ∈ E := by
      by_contra he
      exact h (by simp only [χ, indicator_of_notMem he, zero_mul])
    have hz : midpoint ξ η ∈ annularBand H K C := by
      by_contra hz
      exact h (by simp only [χ, indicator_of_notMem hz, mul_zero])
    exact Or.inr (Or.inr ⟨hz, Or.inr fun he' ↦ (not_lt_of_ge he'.2) (hhigh η he)⟩)
  obtain ⟨_, hm, hn⟩ := htail hH hB hχ hχ₁ hsep hb hs hc hbnd hU
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hU₂)
  have hkernel (ξ η : Space) :
      localizedWeylFourierKernel χ b ξ η * U η =
        windowSpatialFourier b (ξ - η) (midpoint ξ η) * E.indicator U η := by
    by_cases he : η ∈ E
    · by_cases hz : midpoint ξ η ∈ annularBand H K C
      · simp only [localizedWeylFourierKernel, χ, indicator_of_mem he, indicator_of_mem hz,
          mul_one, one_mul, midpoint]
      · have hz' : (fun y ↦ b y (midpoint ξ η)) = 0 := funext fun y ↦ ha y _ hz
        have hw : windowSpatialFourier b (ξ - η) (midpoint ξ η) = 0 := by
          rw [windowSpatialFourier, hz']
          simp only [Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
        simp only [localizedWeylFourierKernel, χ, indicator_of_notMem hz, mul_zero, zero_mul, hw]
    · simp only [localizedWeylFourierKernel, χ, indicator_of_notMem he, zero_mul, mul_zero]
  have heq : (fun ξ ↦ ∫ η, localizedWeylFourierKernel χ b ξ η * U η) = v := by
    funext ξ
    rw [show v ξ = weylFourierOp volume (windowSpatialFourier b) (E.indicator U) ξ from rfl,
      weylFourierOp_eq_integral_midpoint]
    exact integral_congr_ae (.of_forall (hkernel ξ))
  simp only [pow_zero, one_smul, Nat.cast_zero, neg_zero, zpow_zero, heq] at hm hn
  exact ⟨hm, hn⟩

/-- The physical truncation error is bounded on spatial L² at every
prescribed stage order. Here the shift is measured in physical space. -/
theorem memLp_levelKernelTruncation {S : Set Space} (hS : IsCompact S)
    {H ρ B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hB : 0 ≤ B)
    {χ : Space → ℝ} (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hnear : ∀ x, ‖x‖ < ρ → χ x = 1)
    {b : Space → Space → ℂ} {m d : ℕ} (hm : m + 8 ≤ 2 * d)
    (hs : ∀ z, ContDiff ℝ (2 * d : ℕ) (b z))
    (hc : ∀ z, tsupport (b z) ⊆ S)
    (hb : ∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (b z) ξ‖ ≤ B)
    (hkernel : Measurable (Function.uncurry (levelKernelTruncation H χ b)))
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let v := fun x ↦ ∫ y, levelKernelTruncation H χ b x y * u y
    MemLp v 2 volume ∧ norm₂ v ≤
      (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + 3) * weylMomentConstant) *
        H ^ m * norm₂ u := by
  intro v
  let A := (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + 3)) * H ^ m
  have hF : 0 ≤ compactFourierDecayConstant d S := by
    unfold compactFourierDecayConstant
    positivity
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hF hB)
      (pow_nonneg (inv_nonneg.mpr (lt_min hρ zero_lt_one).le) _)) (pow_nonneg hH.le _)
  let K := fun x z ↦ levelKernelTruncation H χ b x (x - z) * u (x - z)
  have hsub : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hK : Measurable (Function.uncurry K) :=
    (hkernel.comp (measurable_fst.prodMk hsub)).mul (hu.comp hsub)
  have hdom (x z : Space) : ‖K x z‖ ≤ (A * λ₀ z ^ (-5 : ℤ)) * ‖u (x - z)‖ := by
    have h := norm_levelKernelTruncation_le hS hH hH₁ hρ hB hχ hnear hm hs hc hb x (x - z)
    rw [sub_sub_cancel] at h
    rw [show K x z = levelKernelTruncation H χ b x (x - z) * u (x - z) from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  obtain ⟨_, hv, hn⟩ := memLp_integral_of_norm_le_shift (μ := (volume : Measure Space))
    hK.aestronglyMeasurable (integrable_weyl_moment_majorant.const_mul A)
    (.of_forall fun z ↦ mul_nonneg hA (zpow_nonneg (japaneseBracket_pos z).le _))
    hu₂ (.of_forall fun x ↦ .of_forall (hdom x))
  have heq : (fun x ↦ ∫ z, K x z) = v := by
    funext x
    exact integral_sub_left_eq_self (fun y ↦ levelKernelTruncation H χ b x y * u y) volume x
  rw [heq] at hv hn
  refine ⟨hv, hn.trans_eq ?_⟩
  rw [integral_const_mul]
  unfold A weylMomentConstant
  ring

/-- The actual physical cutoff kernel differs from its untruncated kernel
by the scaled truncation term for the compact complement. -/
theorem physicalLevelWeylKernel_sub_untruncated_eq {H : ℝ} (hH : 0 < H)
    (χ : Space → ℝ) {p : (ℝ × Space) × Space → ℝ}
    (hP : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (a : ℝ) (x y : Space) :
    (physicalLevelWeylKernel χ p ((a, x), y) : ℂ) -
      (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) =
        levelKernelTruncation H χ (fun z ξ ↦ (p ((a, z), H⁻¹ • ξ) : ℂ)) x y := by
  rw [physicalLevelWeylKernel_eq_inverse_fourier _ (hP _) hEven,
    physicalLevelWeylKernel_eq_inverse_fourier _ (hP _) hEven,
    levelKernelTruncation_eq_inverse_fourier hH]
  simp only [smul_smul, inv_mul_cancel₀ hH.ne', one_smul, Complex.ofReal_one, ← sub_mul,
    Complex.real_smul, Complex.ofReal_sub]

/-- The level-zero slice of the actual physical test family is exactly
the uncut pair used in the weighted annular estimates. -/
theorem physicalLevelTestPairs_zero_eq_identity (H : ℝ → ℝ)
    (A : ℕ → ℝ) (k : ℕ → (ℝ × Space) × Space → ℝ) (w : ℝ × Space → ℝ) (a : ℝ) :
    physicalLevelTestPairs H A k w 0 a = levelIdentityPair (H a)
      (fun ξ ↦ weightedLevelTestFourier w (a, ξ))
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)) := by
  rfl

/-- The two separated contributions of one compact Weyl symbol: the
high-input source and the low-output field with one reciprocal scale.
The spatially constant high cutoff contributes zero to the low term.
For a difference of high cutoffs, the high-input diagonal terms cancel
when the two ramps and high profiles are one. -/
theorem physical_level_source_and_low_bound {S : Set Space} (hS : IsCompact S)
    {K₀ C : ℝ} (hK : 0 < K₀) (hC : 2 ≤ C) (hgap : 2 < K₀ / C) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F Cw : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F →
      ∀ {K Δ : ℕ → ℝ}, (∀ l ∈ Finset.Icc 1 n, Δ l ≤ Real.log H⁻¹ / 32) →
      ∀ {p b}, LevelWeylSymbolBounds S H K₀ C B (n + 11) p b →
      ∀ {E : Set Space}, MeasurableSet E → (∀ ξ ∈ E, C * K₀ < H * λ₀ ξ) →
      ∀ {w wDot U : Space → ℂ}, Measurable w → Measurable U →
      MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ Cw H ξ • (λ₀ ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ Cw H ξ • wDot ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ Cw H ξ • U ξ) 2 volume →
      let src := weylFourierOp volume (windowSpatialFourier b) (E.indicator U)
      let low := {ξ : Space | H * λ₀ ξ ≤ 2}.indicator (levelWeylCutoff p b w)
      MemLp src 2 volume ∧ MemLp low 2 volume ∧
        Real.exp (-F) * norm₂ src + Real.exp (-F) * H⁻¹ * norm₂ low ≤
          D * B * H ^ 3 * (annularTailX (Finset.Icc 1 n) K Δ F₀ Cw H w wDot +
            annularTailY (Finset.Icc 1 n) K Δ F₀ Cw H U) := by
  have hC' : 1 ≤ C / 2 := by linarith only [hC]
  obtain ⟨Dlo, hDlo, lowBound⟩ := physical_level_low_output_bound hS hK hC hgap n
  obtain ⟨Dhi, hDhi, highBound⟩ := memLp_high_input_level_weyl (C := C / 2)
    (m := n + 5) (d := n + 11) hS hK hC' (by omega)
  refine ⟨Dlo + 2 * Dhi, by positivity, ?_⟩
  intro H B F₀ F Cw hH hsmall hB hF K Δ hcap p b hb E hE hhigh w wDot U hw hU hw₂ hv₂ hU₂ src low
  obtain ⟨hl, hln⟩ := lowBound hH hsmall hB hF hcap hb hw hw₂ hv₂ hU₂
  obtain ⟨_, _, hU₀, hreweight⟩ := annular_tail_reweight 3 hH hsmall hF hcap hw₂ hv₂ hU₂
  have hc : (Finset.Icc 1 n).card = n := by simp [Nat.card_Icc]
  rw [hc] at hreweight
  have hsep (ξ : Space) (hξ : ξ ∈ E) : 2 * (C / 2) * K₀ < H * λ₀ ξ := by
    rw [show 2 * (C / 2) = C by ring]
    exact hhigh ξ hξ
  obtain ⟨hm, hn⟩ := highBound hH hB hE hsep hb.measurable hb.smooth hb.spatial_support
    hb.frequency_support hb.derivative_bound hU hU₀
  have hmass : norm₂ U ≤ annularTailMass w wDot U :=
    le_add_of_nonneg_left (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  let X := annularTailX (Finset.Icc 1 n) K Δ F₀ Cw H w wDot
  let Y := annularTailY (Finset.Icc 1 n) K Δ F₀ Cw H U
  have hsrc : Real.exp (-F) * norm₂ src ≤ 2 * Dhi * B * H ^ 3 * (X + Y) := by
    calc
      _ ≤ Real.exp (-F) * (Dhi * B * H ^ (n + 5) * annularTailMass w wDot U) :=
        mul_le_mul_of_nonneg_left
          (hn.trans (mul_le_mul_of_nonneg_left hmass (by positivity))) (Real.exp_pos _).le
      _ = Dhi * B * (Real.exp (-F) * H ^ (n + 2 + 3) * annularTailMass w wDot U) := by ring
      _ ≤ Dhi * B * (2 * H ^ 3 * (X + Y)) :=
        mul_le_mul_of_nonneg_left hreweight (mul_nonneg hDhi hB)
      _ = _ := by ring
  exact ⟨hm, hl, (add_le_add hsrc hln).trans_eq (by ring)⟩

/-- At level zero both members of the actual physical cutoff family have
zero bad output, regardless of the midpoint kernel. -/
theorem physicalLevelTestPairs_bad_output_zero
    {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (K : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (γ h C a : ℝ)
    (k : ℕ → (ℝ × Space) × Space → ℝ) (w : ℝ × Space → ℝ) (i : ℕ) :
    levelBadOutput (levelDelayLog h δ a) (smoothLevel γ (δ / 32) A t 0 a)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hB t K γ h δ C⁻¹ (a, ξ)))
      (physicalLevelTestPairs (sourceScheduleScale h δ) A k w i a) = 0 := by
  rw [smoothLevel_eq_sum_stageIncrements]
  simp_rw [weightedLevelFrequencyWeight_eq_stage ht hgap hB]
  exact level_bad_output_zero
    (fun l ↦ mul_nonneg (div_nonneg hδ (by norm_num)) (levelActivation_nonneg (ht (l - 1)) _))
    (physicalLevelTestPairs (sourceScheduleScale h δ) A k w i a)

private theorem measurable_level_inner {X : Type*} [MeasurableSpace X]
    {f g : X → Space} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ inner ℝ (f x) (g x)) :=
  (continuous_inner (𝕜 := ℝ)).measurable.comp (hf.prodMk hg)

/-- The physical truncation is jointly measurable for a measurable diagonal
cutoff and a measurable scaled frequency symbol. -/
theorem measurable_levelKernelTruncation {H : ℝ} {χ : Space → ℝ}
    {b : Space → Space → ℂ} (hχ : Measurable χ) (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry (levelKernelTruncation H χ b)) := by
  let mid : Space × Space → Space := fun p ↦ (1 / 2 : ℝ) • (p.1 + p.2)
  let rel : Space × Space → Space := fun p ↦ p.1 - p.2
  have hrel : Measurable rel := measurable_fst.sub measurable_snd
  have hmid : Measurable mid :=
    (continuous_const_smul (1 / 2 : ℝ)).measurable.comp (measurable_fst.add measurable_snd)
  let amp : (Space × Space) × Space → ℂ := fun p ↦
    Real.fourierChar (inner ℝ p.2 (H⁻¹ • rel p.1)) • b (mid p.1) p.2
  have ha : Measurable amp :=
    have hphase : Measurable (fun r : ℝ ↦ (Real.fourierChar r : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).measurable
    (hphase.comp (measurable_level_inner measurable_snd ((continuous_const_smul H⁻¹).measurable.comp
      (hrel.comp measurable_fst)))).mul
      (hb.comp ((hmid.comp measurable_fst).prodMk measurable_snd))
  have hi : Measurable (fun p : Space × Space ↦ ∫ ξ, amp (p, ξ)) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right ha.stronglyMeasurable |>.measurable
  have hm : Measurable (fun p ↦ (χ (rel p) - 1) * (H ^ 3)⁻¹) :=
    ((hχ.comp hrel).sub_const 1).mul_const _
  change Measurable (fun p : Space × Space ↦ levelKernelTruncation H χ b p.1 p.2)
  simp only [levelKernelTruncation, Real.fourierInv_eq]
  exact hm.smul hi

/-- The physical midpoint formula for a compact Weyl part transforms to
the input-frequency Weyl action. The integrability hypotheses control the
ordinary Bochner integrals in the change of midpoint and relative position. -/
theorem fourier_level_midpoint_integral {b : Space → Space → ℂ} {u : Space → ℂ}
    (hb : ∀ m, Continuous (b m)) (hb₁ : ∀ m, Integrable (b m))
    (hbF : ∀ m, Integrable (𝓕 (b m)))
    (hk : Measurable (fun p : Space × Space ↦ 𝓕⁻ (b p.1) p.2))
    (hk₁ : Integrable (fun p : Space × Space ↦ 𝓕⁻ (b p.1) p.2)
      ((volume : Measure Space).prod volume))
    (hu : Continuous u) (hu₁ : Integrable u) (huF : Integrable (𝓕 u))
    {M : ℝ} (huB : ∀ x, ‖u x‖ ≤ M) (ξ : Space) :
    𝓕 (fun x ↦ ∫ y, 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y) ξ =
      weylFourierOp volume (windowSpatialFourier b) (𝓕 u) ξ := by
  let μ : Measure Space := volume
  let c (r : ℝ) := (Real.fourierChar r : ℂ)
  have hc : Continuous c := continuous_subtypeVal.comp Real.continuous_fourierChar
  have hcNorm (r : ℝ) : ‖c r‖ = 1 := Circle.norm_coe _
  let P (m d : Space) := 𝓕⁻ (b m) d
  let ψ (d x : Space) :=
    c (-inner ℝ x ξ) * P (x - (1 / 2 : ℝ) • d) d * u (x - d)
  have hshift : Measurable (fun p : Space × Space ↦ (p.2 - (1 / 2 : ℝ) • p.1, p.1)) :=
    (measurable_snd.sub ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp
      measurable_fst)).prodMk measurable_fst
  have hkShift : Integrable (fun p : Space × Space ↦ P (p.2 - (1 / 2 : ℝ) • p.1) p.1)
      (μ.prod μ) := by
    apply (integrable_prod_iff (hk.comp hshift).aestronglyMeasurable).2
    refine ⟨?_, ?_⟩
    · filter_upwards [hk₁.prod_left_ae] with d hd
      exact hd.comp_sub_right ((1 / 2 : ℝ) • d)
    · refine hk₁.integral_norm_prod_right.congr (.of_forall fun d ↦ ?_)
      exact (integral_sub_right_eq_self (fun x ↦ ‖P x d‖) ((1 / 2 : ℝ) • d)).symm
  have hψm : Measurable (Function.uncurry ψ) :=
    ((hc.measurable.comp ((measurable_level_inner measurable_snd (measurable_const (a := ξ))).neg)).mul
      (hk.comp hshift)).mul (hu.measurable.comp (measurable_snd.sub measurable_fst))
  have hψ : Integrable (Function.uncurry ψ) (μ.prod μ) :=
    (hkShift.norm.const_mul M).mono' hψm.aestronglyMeasurable (.of_forall fun p ↦ by
      simp only [Function.uncurry, ψ, norm_mul, hcNorm, one_mul]
      exact (mul_le_mul_of_nonneg_left (huB _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  let Φ (m d : Space) := c (-inner ℝ (m + (1 / 2 : ℝ) • d) ξ) * P m d *
    u (m - (1 / 2 : ℝ) • d)
  have hΦm : Measurable (Function.uncurry Φ) :=
    ((hc.measurable.comp ((measurable_level_inner (measurable_fst.add
      ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp measurable_snd))
      (measurable_const (a := ξ))).neg)).mul hk).mul
        (hu.measurable.comp (measurable_fst.sub ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp
          measurable_snd)))
  have hΦ : Integrable (Function.uncurry Φ) (μ.prod μ) :=
    (hk₁.norm.const_mul M).mono' hΦm.aestronglyMeasurable (.of_forall fun p ↦ by
      simp only [Function.uncurry, Φ, norm_mul, hcNorm, one_mul]
      exact (mul_le_mul_of_nonneg_left (huB _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  let Ψ (p : Space × Space) (η : Space) :=
    c (-inner ℝ (p.1 + (1 / 2 : ℝ) • p.2) ξ) * P p.1 p.2 *
      c (inner ℝ η (p.1 - (1 / 2 : ℝ) • p.2)) * 𝓕 u η
  have hcoords (f : Space × Space → Space) (hf : Measurable f) :
      Measurable (fun p : (Space × Space) × Space ↦ f p.1) := hf.comp measurable_fst
  have hadd : Measurable (fun p : Space × Space ↦ p.1 + (1 / 2 : ℝ) • p.2) :=
    measurable_fst.add ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp measurable_snd)
  have hsub : Measurable (fun p : Space × Space ↦ p.1 - (1 / 2 : ℝ) • p.2) :=
    measurable_fst.sub ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp measurable_snd)
  have hΨm : AEStronglyMeasurable (Function.uncurry Ψ) ((μ.prod μ).prod μ) :=
    (((hc.measurable.comp ((measurable_level_inner (hcoords _ hadd) (measurable_const (a := ξ))).neg)).mul
      (hk.comp measurable_fst)).mul
      (hc.measurable.comp (measurable_level_inner measurable_snd (hcoords _ hsub)))).aestronglyMeasurable.mul
        huF.aestronglyMeasurable.comp_snd
  have hΨ : Integrable (Function.uncurry Ψ) ((μ.prod μ).prod μ) :=
    (hk₁.norm.mul_prod huF.norm).mono' hΨm (.of_forall fun p ↦ by
      simp only [Function.uncurry, Ψ, norm_mul, hcNorm, one_mul, mul_one, P, le_refl])
  have hPhase (m d η : Space) :
      c (-inner ℝ (m + (1 / 2 : ℝ) • d) ξ) *
          c (inner ℝ η (m - (1 / 2 : ℝ) • d)) =
        c (-inner ℝ m (ξ - η)) * c (-inner ℝ d ((1 / 2 : ℝ) • (ξ + η))) := by
    simp only [c, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [real_inner_comm (m - (1 / 2 : ℝ) • d) η]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [Real.fourier_eq, weylFourierOp_eq_integral_midpoint]
  calc
    _ = ∫ x, ∫ d, ψ d x := by
      apply integral_congr_ae
      filter_upwards [] with x
      change c (-inner ℝ x ξ) *
        (∫ y, P ((1 / 2 : ℝ) • (x + y)) (x - y) * u y) = _
      rw [← integral_const_mul]
      rw [← integral_sub_left_eq_self
        (fun y ↦ c (-inner ℝ x ξ) * (P ((1 / 2 : ℝ) • (x + y)) (x - y) * u y)) μ x]
      apply integral_congr_ae
      filter_upwards [] with d
      have hm : (1 / 2 : ℝ) • (x + (x - d)) = x - (1 / 2 : ℝ) • d := by module
      simp only [ψ, hm, sub_sub_cancel, mul_assoc]
    _ = ∫ d, ∫ x, ψ d x := integral_integral_swap hψ.swap
    _ = ∫ d, ∫ m, Φ m d := by
      apply integral_congr_ae
      filter_upwards [] with d
      rw [← integral_add_right_eq_self (fun x ↦ ψ d x) ((1 / 2 : ℝ) • d)]
      apply integral_congr_ae
      filter_upwards [] with m
      have hm : m + (1 / 2 : ℝ) • d - d = m - (1 / 2 : ℝ) • d := by module
      simp only [ψ, Φ, add_sub_cancel_right, hm]
    _ = ∫ p, Φ p.1 p.2 ∂μ.prod μ := integral_integral_symm hΦ.swap
    _ = ∫ p, ∫ η, Ψ p η ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with p
      have h := congrFun (hu.fourierInv_fourier_eq hu₁ huF) (p.1 - (1 / 2 : ℝ) • p.2)
      rw [Real.fourierInv_eq] at h
      change c (-inner ℝ (p.1 + (1 / 2 : ℝ) • p.2) ξ) * P p.1 p.2 *
        u (p.1 - (1 / 2 : ℝ) • p.2) = _
      rw [← h, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with η
      change _ * (c (inner ℝ η (p.1 - (1 / 2 : ℝ) • p.2)) * 𝓕 u η) = Ψ p η
      simp only [Ψ, mul_assoc]
    _ = ∫ η, ∫ p, Ψ p η ∂μ.prod μ := integral_integral_swap hΨ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hΨ.prod_left_ae] with η hη
      rw [integral_prod (fun p ↦ Ψ p η) hη, windowSpatialFourier, Real.fourier_eq, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with m
      have hbInv := congrFun ((hb m).fourier_fourierInv_eq (hb₁ m) (hbF m))
        ((1 / 2 : ℝ) • (ξ + η))
      rw [← hbInv, Real.fourier_eq]
      change (∫ d, Ψ (m, d) η) = c (-inner ℝ m (ξ - η)) *
        (∫ d, c (-inner ℝ d ((1 / 2 : ℝ) • (ξ + η))) * P m d) * 𝓕 u η
      rw [← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with d
      calc
        Ψ (m, d) η = (c (-inner ℝ (m + (1 / 2 : ℝ) • d) ξ) *
            c (inner ℝ η (m - (1 / 2 : ℝ) • d))) * P m d * 𝓕 u η := by
          dsimp only [Ψ]
          ring
        _ = _ := by rw [hPhase, mul_assoc (c _) (c _) (P m d)]

/-- The actual real midpoint kernel has the stage-order L² truncation
bound on each spatial test slice. This estimate also applies to an
integrable real even differentiated symbol with the same seminorm bounds. -/
theorem physical_level_kernel_truncation_memLp {S : Set Space} (hS : IsCompact S)
    {H ρ B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hB : 0 ≤ B)
    {χ : Space → ℝ} (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hnear : ∀ x, ‖x‖ < ρ → χ x = 1)
    {p : (ℝ × Space) × Space → ℝ} (hP : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    {m d : ℕ} (hm : m + 8 ≤ 2 * d) (a : ℝ)
    (hpm : Measurable p) {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let b := fun z ξ ↦ (p ((a, z), H⁻¹ • ξ) : ℂ)
    (∀ z, ContDiff ℝ (2 * d : ℕ) (b z)) →
    (∀ z, tsupport (b z) ⊆ S) →
    (∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (b z) ξ‖ ≤ B) →
    let error := fun x ↦ ∫ y, ((physicalLevelWeylKernel χ p ((a, x), y) : ℂ) -
      (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ)) * u y
    MemLp error 2 volume ∧ norm₂ error ≤
      (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + 3) * weylMomentConstant) *
        H ^ m * norm₂ u := by
  intro b hs hc hb error
  have hparam : Measurable (fun t : Space × Space ↦ ((a, t.1), H⁻¹ • t.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk
      ((continuous_const_smul H⁻¹).measurable.comp measurable_snd)
  have hbM : Measurable (Function.uncurry b) :=
    Complex.continuous_ofReal.measurable.comp (hpm.comp hparam)
  have heq : error = fun x ↦ ∫ y, levelKernelTruncation H χ b x y * u y := by
    funext x
    apply integral_congr_ae
    exact .of_forall fun y ↦ congrArg (fun z : ℂ ↦ z * u y)
      (physicalLevelWeylKernel_sub_untruncated_eq hH χ hP hEven a x y)
  rw [heq]
  exact memLp_levelKernelTruncation hS hH hH₁ hρ hB hχ hnear hm hs hc hb
    (measurable_levelKernelTruncation hχm hbM) hu hu₂

/-- Differentiating the physical kernel test at fixed spatial position
differentiates the kernel and the input separately. -/
theorem physicalLevelTimeDerivative_kernelTest
    {k : (ℝ × Space) × Space → ℝ} {w : ℝ × Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    physicalLevelTimeDerivative (physicalLevelKernelTest k w) (a, x) =
      physicalLevelKernelTest (fun q ↦ fderiv ℝ k q ((1, 0), 0)) w (a, x) +
        physicalLevelKernelTest k (physicalLevelTimeDerivative w) (a, x) := by
  let S := Prod.snd '' tsupport w
  have hS : IsCompact S := hwc.image continuous_snd
  let kDot := fun q ↦ fderiv ℝ k q ((1, 0), 0)
  let wDot := physicalLevelTimeDerivative w
  have hkDot : Continuous kDot :=
    ((hk.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨hwDot, hsupport⟩ := physicalLevelTimeDerivative_test hw
  let f (t : ℝ) (y : Space) := k ((t, x), y) * w (t, y)
  let g₁ (t : ℝ) (y : Space) := kDot ((t, x), y) * w (t, y)
  let g₂ (t : ℝ) (y : Space) := k ((t, x), y) * wDot (t, y)
  let g (t : ℝ) (y : Space) := g₁ t y + g₂ t y
  have hf : Continuous (Function.uncurry f) :=
    (hk.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)).mul
      hw.continuous
  have hg₁ : Continuous (Function.uncurry g₁) :=
    (hkDot.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)).mul hw.continuous
  have hg₂ : Continuous (Function.uncurry g₂) :=
    (hk.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)).mul
      hwDot.continuous
  have hg : Continuous (Function.uncurry g) := hg₁.add hg₂
  have hc : IsCompact (Icc (a - 1) (a + 1) ×ˢ S) := isCompact_Icc.prod hS
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  let μ := (volume : Measure Space).restrict S
  have hi {v : ℝ → Space → ℝ} (hv : Continuous (Function.uncurry v)) (t : ℝ) :
      Integrable (v t) μ :=
    (hv.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hS
  have hd (t : ℝ) (y : Space) : HasDerivAt (fun b ↦ f b y) (g t y) t := by
    have hk' := (hk.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))
        (hasDerivAt_const t y))
    have hw' := (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y))
    exact hk'.mul hw'
  have hSae : ∀ᵐ y ∂μ, y ∈ S := ae_restrict_mem hS.measurableSet
  have hgn : ∀ᵐ y ∂μ, ∀ t ∈ Icc (a - 1) (a + 1), ‖g t y‖ ≤ M :=
    hSae.mono fun y hy t ht ↦ hM (t, y) ⟨ht, hy⟩
  have hconst : Integrable (fun _ : Space ↦ M) μ :=
    integrableOn_const (hS.measure_ne_top (μ := (volume : Measure Space)))
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith : a - 1 < a) (by linarith : a < a + 1))
    (.of_forall fun t ↦ (hi hf t).aestronglyMeasurable) (hi hf a)
    (hi hg a).aestronglyMeasurable hgn hconst (.of_forall fun y t _ ↦ hd t y)).2
  have hwZero (t : ℝ) (y : Space) (hy : y ∉ S) : w (t, y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(t, y), h, rfl⟩
  have he (t : ℝ) : (∫ y, f t y ∂μ) = physicalLevelKernelTest k w (t, x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun y hy ↦ mul_eq_zero_of_right _ (hwZero t y hy)
  have h₁ : (∫ y, g₁ a y ∂μ) = physicalLevelKernelTest kDot w (a, x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun y hy ↦ mul_eq_zero_of_right _ (hwZero a y hy)
  have h₂ : (∫ y, g₂ a y ∂μ) = physicalLevelKernelTest k wDot (a, x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h ↦
      hy ⟨(a, y), hsupport h, rfl⟩)
  rw [show (fun t ↦ ∫ y, f t y ∂μ) = fun t ↦ physicalLevelKernelTest k w (t, x) from
    funext he, show (∫ y, g a y ∂μ) = _ from integral_add (hi hg₁ a) (hi hg₂ a), h₁, h₂] at hder
  have ht := ((contDiff_physicalLevelKernelTest hk hw hwc).differentiable
    (by simp) (a, x)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a x)
  have ht' : HasDerivAt (fun t ↦ physicalLevelKernelTest k w (t, x))
      (physicalLevelTimeDerivative (physicalLevelKernelTest k w) (a, x)) a := by
    change HasDerivAt (physicalLevelKernelTest k w ∘ fun t : ℝ ↦ (t, x))
      (fderiv ℝ (physicalLevelKernelTest k w) (a, x) (1, 0)) a
    exact ht.comp_hasDerivAt_of_eq a hline rfl
  exact ht'.unique hder

/-- Plancherel for the pointwise Fourier slices of an integrable L²
function. In particular a physical truncation bound transfers to frequency
space without changing its power of the scale. -/
theorem memLp_fourier_and_lpNorm_eq {f : Space → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume ∧ norm₂ (𝓕 f) = norm₂ f := by
  let g : Lp ℂ 2 (volume : Measure Space) := 𝓕⁻ (hf₂.toLp f)
  have hg : MemLp (𝓕⁻ f) 2 volume :=
    (Lp.memLp g).ae_eq (fourierInv_toLp_ae_eq hf hf₂)
  have hgn : norm₂ (𝓕⁻ f) = ‖g‖ := by
    change lpNorm (𝓕⁻ f) 2 volume = ‖g‖
    rw [Lp.norm_def, ← toReal_eLpNorm, ← eLpNorm_congr_ae (fourierInv_toLp_ae_eq hf hf₂)]
  have hnorm : ‖g‖ = norm₂ f := by
    change ‖(Lp.fourierTransformₗᵢ Space ℂ).symm (hf₂.toLp f)‖ = norm₂ f
    rw [(Lp.fourierTransformₗᵢ Space ℂ).symm.norm_map, Lp.norm_toLp, toReal_eLpNorm]
  have hneg : MeasurePreserving (fun x : Space ↦ -x) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
  have hF : 𝓕 f = (𝓕⁻ f) ∘ Neg.neg := by
    funext ξ
    rw [Function.comp_apply, Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [hF]
  refine ⟨hg.comp_measurePreserving hneg, ?_⟩
  change lpNorm ((𝓕⁻ f) ∘ Neg.neg) 2 volume = lpNorm f 2 volume
  rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hneg,
    toReal_eLpNorm]
  exact hgn.trans hnorm

/-- A physical truncation error on the bad output region loses at most one
power of the scale in the displacement multiplier. The velocity multiplier
is bounded by one. -/
theorem lpNorm_levelBadOutput_truncation_pair {n j : ℕ} {K Δ : ℕ → ℝ}
    {H C F₀ : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hL : 1 ≤ Real.log H⁻¹)
    (hj : j ≤ n) (hK : Monotone K) (hC : 0 < C) (hΔ : ∀ i, 0 ≤ Δ i)
    {e eDot : Space → ℂ} (he : MemLp e 2 volume) (heDot : MemLp eDot 2 volume) :
    let Fplus := fun ξ ↦ Real.log (thresholdWeightPlus (Finset.Icc 1 n) K Δ F₀ C H (λ₀ ξ))
    let F := F₀ + ∑ l ∈ Finset.Icc 1 j, Δ l
    let q := levelBadOutput (Real.log H⁻¹) F Fplus (levelIdentityPair H e eDot)
    MemLp q 2 volume ∧ norm₂ q ≤
      (Real.exp (-F₀) * (max 1 (K j / C) / H)) * (norm₂ e + norm₂ eDot) := by
  intro Fplus F q
  let A := max 1 (K j / C) / H
  let B := Real.exp (-F₀) * A
  have hA : 1 ≤ A := (le_div_iff₀ hH).2 (by
    rw [one_mul]
    exact hH₁.trans (le_max_left _ _))
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (zero_le_one.trans hA)
  have hFp : Measurable Fplus := Real.measurable_log.comp
    ((measurable_thresholdWeight (Finset.Icc 1 n) K Δ F₀ C⁻¹ H).comp
      lipschitzWith_japaneseBracket.continuous.measurable)
  have hbase (ξ : Space) : F₀ ≤ Fplus ξ := by
    dsimp only [Fplus, thresholdWeightPlus, thresholdWeight]
    rw [Real.log_exp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hΔ l)
  have hlog : (Real.log H⁻¹) ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hlog₀ : 0 ≤ (Real.log H⁻¹) ^ (-1 / 4 : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans hL) _
  let r := fun ξ ↦ min 1 (H * λ₀ ξ)
  have hbracketBound (ξ : Space) (hξ : Fplus ξ < F) : λ₀ ξ ≤ A := by
    have h := (level_bad_output_below_threshold hj hK hC hΔ hξ).2
    exact (le_div_iff₀ hH).2 (by
      rw [mul_comm]
      exact h.le.trans (le_max_right _ _))
  have hmul {u : Space → ℂ} (hu : MemLp u 2 volume)
      {m : Space → ℝ} (hm : Measurable m) (hm₀ : ∀ ξ, 0 ≤ m ξ)
      (hmA : ∀ ξ, Fplus ξ < F → m ξ ≤ A) :
      let v := levelBadOutput (Real.log H⁻¹) F Fplus (fun ξ ↦ m ξ • u ξ)
      MemLp v 2 volume ∧ norm₂ v ≤ B * norm₂ u := by
    intro v
    have hv : AEStronglyMeasurable v volume :=
      (((measurable_const.mul (Real.measurable_exp.comp hFp.neg)).aestronglyMeasurable.smul
        (hm.aestronglyMeasurable.smul hu.aestronglyMeasurable))).indicator
        (measurableSet_lt hFp measurable_const)
    have hb (ξ : Space) : ‖v ξ‖ ≤ ‖(B • u) ξ‖ := by
      by_cases hξ : Fplus ξ < F
      · have hweight : (Real.log H⁻¹) ^ (-1 / 4 : ℝ) * Real.exp (-Fplus ξ) ≤ Real.exp (-F₀) :=
          (mul_le_of_le_one_left (Real.exp_pos _).le hlog).trans
            (Real.exp_le_exp.mpr (neg_le_neg (hbase ξ)))
        simp only [v, levelBadOutput, levelWeightedOutput,
          indicator_of_mem (show ξ ∈ {x | Fplus x < F} from hξ)]
        change ‖_ • (m ξ • u ξ)‖ ≤ ‖B • u ξ‖
        rw [smul_smul, norm_smul, norm_smul, Real.norm_of_nonneg hB,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlog₀ (Real.exp_pos _).le) (hm₀ ξ))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hweight (hmA ξ hξ) (hm₀ ξ)
          (Real.exp_pos _).le) (norm_nonneg _)
      · rw [show v ξ = 0 from indicator_of_notMem hξ _, norm_zero]
        exact norm_nonneg _
    have huB : MemLp (B • u) 2 volume := hu.const_smul B
    refine ⟨huB.mono hv (.of_forall hb), ?_⟩
    have hn := lpNorm_mono_real huB.norm hb
    rwa [lpNorm_norm huB.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm,
      Real.norm_of_nonneg hB] at hn
  obtain ⟨h₁, hn₁⟩ := hmul he lipschitzWith_japaneseBracket.continuous.measurable
    (fun ξ ↦ (japaneseBracket_pos ξ).le) hbracketBound
  obtain ⟨h₂, hn₂⟩ := hmul heDot (measurable_const.min
    (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable))
    (fun ξ ↦ le_min zero_le_one (mul_nonneg hH.le (japaneseBracket_pos ξ).le))
    (fun ξ _ ↦ (min_le_left (1 : ℝ) (H * λ₀ ξ)).trans hA)
  have hq : q = fun ξ ↦ WithLp.toLp 2
      (levelBadOutput (Real.log H⁻¹) F Fplus (fun ζ ↦ λ₀ ζ • e ζ) ξ,
        levelBadOutput (Real.log H⁻¹) F Fplus (fun ζ ↦ r ζ • eDot ζ) ξ) := by
    exact bad_pair j _ _
  rw [hq]
  obtain ⟨hm, hn⟩ := memLp_pair_and_bound h₁ h₂
  exact ⟨hm, hn.trans ((add_le_add hn₁ hn₂).trans_eq (mul_add _ _ _).symm)⟩

/-- A spatial truncation error of order n + 6 is sufficient for the
reconstruction budget at stage n. The order accounts for the one
displacement multiplier on the bad set. -/
theorem level_bad_output_truncation_reweight {n j : ℕ} {K Δ : ℕ → ℝ}
    {H C F₀ D : ℝ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hD : 0 ≤ D)
    (hj : j ≤ n) (hK : Monotone K) (hC : 0 < C) (hΔ : ∀ i, 0 ≤ Δ i)
    (hcap : ∀ i ∈ Finset.Icc 1 n, Δ i ≤ Real.log H⁻¹ / 32)
    {w wDot U e eDot : Space → ℂ}
    (hw : MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ C H ξ • (λ₀ ξ • w ξ)) 2 volume)
    (hv : MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ C H ξ • wDot ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ C H ξ • U ξ) 2 volume)
    (he : MemLp e 2 volume) (heDot : MemLp eDot 2 volume)
    (herror : norm₂ e + norm₂ eDot ≤ D * H ^ (n + 6) * annularTailMass w wDot U) :
    let Fplus := fun ξ ↦ Real.log (thresholdWeightPlus (Finset.Icc 1 n) K Δ F₀ C H (λ₀ ξ))
    let F := F₀ + ∑ l ∈ Finset.Icc 1 j, Δ l
    let q := levelBadOutput (Real.log H⁻¹) F Fplus (levelIdentityPair H e eDot)
    MemLp q 2 volume ∧ norm₂ q ≤
      2 * D * max 1 (K j / C) * H ^ 3 *
        (annularTailX (Finset.Icc 1 n) K Δ F₀ C H w wDot +
          annularTailY (Finset.Icc 1 n) K Δ F₀ C H U) := by
  intro Fplus F q
  have hH₁ := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hL : 1 ≤ Real.log H⁻¹ := by
    have h := Real.log_le_log hH hsmall
    rw [Real.log_exp] at h
    rw [Real.log_inv]
    linarith only [h]
  obtain ⟨hm, hq⟩ := lpNorm_levelBadOutput_truncation_pair hH hH₁ hL hj hK hC hΔ he heDot
  have hweight := annular_tail_weighted (F := F₀) hH hsmall le_rfl hcap hw hv hU
  rw [show (Finset.Icc 1 n).card = n by simp [Nat.card_Icc]] at hweight
  let A := max 1 (K j / C)
  let X := annularTailX (Finset.Icc 1 n) K Δ F₀ C H w wDot
  let Y := annularTailY (Finset.Icc 1 n) K Δ F₀ C H U
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  refine ⟨hm, hq.trans ?_⟩
  calc
    _ ≤ (Real.exp (-F₀) * (A / H)) * (D * H ^ (n + 6) * annularTailMass w wDot U) :=
      mul_le_mul_of_nonneg_left herror (mul_nonneg (Real.exp_pos _).le (div_nonneg hA hH.le))
    _ = D * A * (Real.exp (-F₀) * H ^ (n + 5) * annularTailMass w wDot U) := by
      rw [show n + 6 = n + 5 + 1 by omega, pow_succ]
      field_simp [hH.ne']
    _ ≤ D * A * (2 * H ^ 3 * (X + Y)) :=
      mul_le_mul_of_nonneg_left hweight (mul_nonneg hD hA)
    _ = _ := by ring

/-- The canonical properly supported metric kernel has a spatial L²
truncation bound at every order covered by its scaled frequency seminorms. -/
theorem levelMidpointLowKernel_truncation_memLp {S : Set Space} (hS : IsCompact S)
    {r B lo hi c : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ℝ × Space → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ℝ × Space) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) {m d : ℕ} (hm : m + 8 ≤ 2 * d)
    (a : ℝ) (hH₁ : H a ≤ 1) {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let p := physicalLevelMetricComplement H g lo hi
    let b := fun z ξ ↦ (p ((a, z), (H a)⁻¹ • ξ) : ℂ)
    (∀ z, tsupport (b z) ⊆ S) →
    (∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (b z) ξ‖ ≤ B) →
    let error := fun x ↦ ∫ y, ((levelMidpointLowKernel r H g lo hi ((a, x), y) : ℂ) -
      (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ)) * u y
    MemLp error 2 volume ∧ norm₂ error ≤
      (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant) *
        (H a) ^ m * norm₂ u := by
  intro p b hs hb error
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hiP := integrable_physicalLevelWeyl_slice hp.continuous
    (physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi)
  have hχ (x : Space) : levelMidpointDiagonal r x ∈ Icc (0 : ℝ) 1 := by
    unfold levelMidpointDiagonal
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hd (z : Space) : ContDiff ℝ (2 * d : ℕ) (b z) := by
    have hsmooth : ContDiff ℝ ∞ (b z) :=
      Complex.ofRealCLM.contDiff.comp
        (hp.comp (contDiff_const.prodMk (contDiff_id.const_smul (H a)⁻¹)))
    exact hsmooth.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * d : ℕ) : WithTop ℕ) ≤ ⊤))
  exact physical_level_kernel_truncation_memLp hS (hHp a) hH₁ (half_pos hr) hB
    (contDiff_levelMidpointDiagonal r).continuous.measurable hχ
    (fun x hx ↦ levelMidpointDiagonal_eq_one hr hx.le) hiP
    (physicalLevelMetricComplement_even H g lo hi) hm a hp.continuous.measurable
    hu hu₂ hd hs hb

end NLW
