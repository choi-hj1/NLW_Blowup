module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import NLW.Scalar.Thresholds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite level reconstruction

The cutoff differences and their derivatives telescope. The good outputs use
the finite inverse-square budget, and the bad outputs use the separated tails.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace NLW

section Telescope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The differences of the successive time-localized cutoffs reconstruct the test. -/
theorem sum_level_cutoff_sub (n : ℕ) (u : ℕ → E) (w : E)
    (h₀ : u 0 = w) (hEnd : u (n + 1) = 0) :
    (∑ j ∈ Finset.range (n + 1), (u j - u (j + 1))) = w := by
  calc
    _ = -(∑ j ∈ Finset.range (n + 1), (u (j + 1) - u j)) := by
      simp only [← Finset.sum_neg_distrib, neg_sub]
    _ = w := by rw [Finset.sum_range_sub, h₀, hEnd, zero_sub, neg_neg]

/-- The time derivative of one cutoff difference, with the time and operator
derivatives written before applying any output multiplier. -/
theorem hasDerivAt_level_cutoff_sub {a θ' η' : ℝ} {s t : ℝ → ℝ}
    {Q R : ℝ → E →L[ℝ] E} {Q' R' : E →L[ℝ] E}
    {w : ℝ → E} {v : E}
    (hs : HasDerivAt s θ' a) (ht : HasDerivAt t η' a)
    (hQ : HasDerivAt Q Q' a) (hR : HasDerivAt R R' a)
    (hw : HasDerivAt w v a) :
    HasDerivAt (fun b ↦ s b • Q b (w b) - t b • R b (w b))
      ((s a • (Q' (w a) + Q a v) + θ' • Q a (w a)) -
        (t a • (R' (w a) + R a v) + η' • R a (w a))) a := by
  change HasDerivAt ((s • (fun b ↦ Q b (w b))) - (t • (fun b ↦ R b (w b)))) _ a
  exact (hs.smul (hQ.clm_apply hw)).sub (ht.smul (hR.clm_apply hw))

/-- At a fixed time the derivatives of the finite cutoff differences telescope
to the derivative of the test. Local inactivity of the next cutoff gives
zero derivative there. -/
theorem sum_deriv_level_cutoff_sub (n : ℕ) {a : ℝ} (u : ℕ → ℝ → E)
    {w : ℝ → E} {v : E} (hw : HasDerivAt w v a)
    (h₀ : u 0 =ᶠ[nhds a] w) (hEnd : u (n + 1) =ᶠ[nhds a] 0)
    (hu : ∀ j ≤ n + 1, DifferentiableAt ℝ (u j) a) :
    (∑ j ∈ Finset.range (n + 1), deriv (fun b ↦ u j b - u (j + 1) b) a) = v := by
  have hdiff (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      deriv (fun b ↦ u j b - u (j + 1) b) a = deriv (u j) a - deriv (u (j + 1)) a := by
    have hj' := Finset.mem_range.mp hj
    exact ((hu j (Nat.le_of_lt hj')).hasDerivAt.sub
      (hu (j + 1) hj').hasDerivAt).deriv
  rw [Finset.sum_congr rfl hdiff]
  apply sum_level_cutoff_sub
  · exact (hw.congr_of_eventuallyEq h₀).deriv
  · exact ((hasDerivAt_const a (0 : E)).congr_of_eventuallyEq hEnd).deriv

end Telescope

/-- For the actual plus threshold weight, an output with exponent below
the level exponent has positive level index and lies below that threshold. -/
theorem level_bad_output_below_threshold {n j : ℕ} {K Δ : ℕ → ℝ}
    {F₀ C H freq : ℝ} (hj : j ≤ n) (hK : Monotone K) (hC : 0 < C)
    (hΔ : ∀ i, 0 ≤ Δ i)
    (hbad : Real.log (thresholdWeightPlus (Finset.Icc 1 n) K Δ F₀ C H freq) <
      F₀ + ∑ i ∈ Finset.Icc 1 j, Δ i) :
    0 < j ∧ H * freq < K j / C := by
  have hle (hsub : Finset.Icc 1 j ⊆
      thresholdLevels (Finset.Icc 1 n) K C⁻¹ (H * freq)) : False := by
    rw [thresholdWeightPlus, thresholdWeight, Real.log_exp] at hbad
    exact (not_lt_of_ge (add_le_add_right
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hΔ i)) F₀)) hbad
  constructor
  · by_contra! hz
    have hzero : j = 0 := Nat.eq_zero_of_le_zero hz
    apply hle
    simp [hzero]
  · by_contra! hreach
    apply hle
    intro i hi
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp hi
    exact mem_thresholdLevels.mpr ⟨Finset.mem_Icc.mpr ⟨hi₀, hi₁.trans hj⟩,
      (mul_le_mul_of_nonneg_left (hK hi₁) (inv_nonneg.mpr hC.le)).trans
        (by rwa [inv_mul_eq_div])⟩

/-- Weighted finite Cauchy–Schwarz with the inverse-square budget and the
quarter-power normalization from the reconstruction. -/
theorem level_good_sum_sq_le {ι : Type*} (s : Finset ι) {L : ℝ}
    {d b : ι → ℝ} (hL : 0 < L) (hd : ∀ j ∈ s, 0 < d j)
    (hbudget : L ^ (-1 / 2 : ℝ) * (∑ j ∈ s, (d j)⁻¹ ^ 2) ≤ 1) :
    (∑ j ∈ s, L ^ (-1 / 4 : ℝ) * b j) ^ 2 ≤ ∑ j ∈ s, d j ^ 2 * b j ^ 2 := by
  have hsquare : (L ^ (-1 / 4 : ℝ)) ^ 2 = L ^ (-1 / 2 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hL]
    norm_num
  calc
    _ = (∑ j ∈ s, (L ^ (-1 / 4 : ℝ) * (d j)⁻¹) * (d j * b j)) ^ 2 := by
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      field_simp [(hd j hj).ne']
    _ ≤ (∑ j ∈ s, (L ^ (-1 / 4 : ℝ) * (d j)⁻¹) ^ 2) *
        ∑ j ∈ s, (d j * b j) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      simp only [mul_pow, hsquare, ← Finset.mul_sum]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sq_nonneg (d j)) (sq_nonneg (b j))) hbudget

section Outputs

variable {β E : Type*} [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ν : Measure β}

/-- The output weight including the logarithmic normalization. -/
@[expose] noncomputable def levelWeightedOutput (L : ℝ) (Fplus : β → ℝ) (u : β → E) :
    β → E := fun ξ ↦ (L ^ (-1 / 4 : ℝ) * Real.exp (-Fplus ξ)) • u ξ

/-- The weighted output restricted to the set where the output exponent is
strictly below the level exponent. -/
@[expose] noncomputable def levelBadOutput (L F : ℝ) (Fplus : β → ℝ) (u : β → E) :
    β → E := {ξ | Fplus ξ < F}.indicator (levelWeightedOutput L Fplus u)

/-- On the bad output set, the difference of successive cutoffs is bounded
by the sum of the two separated tail norms. This also applies to a pair
whose velocity component includes the differentiated cutoffs. -/
theorem lpNorm_levelBadOutput_sub_le {L F : ℝ} {Fplus : β → ℝ} {u w : β → E}
    (hu : MemLp (levelBadOutput L F Fplus u) 2 ν) :
    lpNorm (levelBadOutput L F Fplus (u - w)) 2 ν ≤
      lpNorm (levelBadOutput L F Fplus u) 2 ν + lpNorm (levelBadOutput L F Fplus w) 2 ν := by
  have hsub : levelBadOutput L F Fplus (u - w) =
      levelBadOutput L F Fplus u - levelBadOutput L F Fplus w := by
    ext ξ
    by_cases hξ : Fplus ξ < F
    · simp [levelBadOutput, levelWeightedOutput, hξ, smul_sub]
    · simp [levelBadOutput, hξ]
  rw [hsub]
  exact lpNorm_sub_le hu (by norm_num)

private theorem memLp_and_lpNorm_le_of_mul_bound {u : β → E} {m : β → ℝ} {c : ℝ}
    (hu : MemLp u 2 ν) (hm : Measurable m) (hc : 0 ≤ c) (hle : ∀ ξ, |m ξ| ≤ c) :
    MemLp (fun ξ ↦ m ξ • u ξ) 2 ν ∧
      lpNorm (fun ξ ↦ m ξ • u ξ) 2 ν ≤ c * lpNorm u 2 ν := by
  have hv : MemLp (fun ξ ↦ c • u ξ) 2 ν := hu.const_smul c
  have hnorm (ξ : β) : ‖m ξ • u ξ‖ ≤ ‖c • u ξ‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] using
      mul_le_mul_of_nonneg_right (hle ξ) (norm_nonneg (u ξ))
  refine ⟨hv.of_le (hm.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (ae_of_all _ hnorm), ?_⟩
  have hh := lpNorm_mono_real hv.norm hnorm
  rwa [lpNorm_norm hv.aestronglyMeasurable, show (fun ξ ↦ c • u ξ) = c • u by rfl,
    lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hc] at hh

private theorem norm_level_good_le {u : β → E} {F L : ℝ} {Fplus : β → ℝ}
    (hL : 0 < L) (hFplus : Measurable Fplus) (hu : MemLp u 2 ν) :
    let good := {ξ | F ≤ Fplus ξ}.indicator (levelWeightedOutput L Fplus u)
    MemLp good 2 ν ∧
      lpNorm good 2 ν ≤ L ^ (-1 / 4 : ℝ) *
        lpNorm (fun ξ ↦ Real.exp (-F) • u ξ) 2 ν := by
  dsimp only
  let m : β → ℝ := {ξ | F ≤ Fplus ξ}.indicator
    (fun ξ ↦ L ^ (-1 / 4 : ℝ) * Real.exp (-Fplus ξ))
  have hm : Measurable m := (measurable_const.mul (Real.measurable_exp.comp hFplus.neg)).indicator
    (measurableSet_le measurable_const hFplus)
  have heq : {ξ | F ≤ Fplus ξ}.indicator (levelWeightedOutput L Fplus u) =
      fun ξ ↦ m ξ • u ξ := by
    ext ξ
    by_cases hξ : F ≤ Fplus ξ
    · simp [m, hξ, levelWeightedOutput]
    · simp [m, hξ]
  rw [heq]
  obtain ⟨hmLp, hnorm⟩ := memLp_and_lpNorm_le_of_mul_bound hu hm
    (c := L ^ (-1 / 4 : ℝ) * Real.exp (-F)) (by positivity) (fun ξ ↦ by
      by_cases hξ : F ≤ Fplus ξ
      · have h := Real.exp_le_exp.mpr (neg_le_neg hξ)
        simpa only [m, indicator_of_mem (show ξ ∈ {ξ | F ≤ Fplus ξ} from hξ),
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hL.le _) (Real.exp_pos _).le)] using
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hL.le (-1 / 4))
      · simpa only [m, indicator_of_notMem (show ξ ∉ {ξ | F ≤ Fplus ξ} from hξ), abs_zero]
          using (show 0 ≤ L ^ (-1 / 4 : ℝ) * Real.exp (-F) by positivity))
  refine ⟨hmLp, hnorm.trans_eq ?_⟩
  rw [show (fun ξ ↦ Real.exp (-F) • u ξ) = Real.exp (-F) • u by rfl,
    lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]

/-- Reconstruction at one time in spatial (L²). The vectors may be the
spatial field and velocity in an ℓ² pair. The separated estimates are
used on the bad output sets of the individual levels. -/
theorem level_reconstruction_spatial (n : ℕ) {L H C Y : ℝ} {F d : ℕ → ℝ}
    {Fplus : β → ℝ} {u : ℕ → β → E} (hL : 0 < L) (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (hd : ∀ j ≤ n, 0 < d j)
    (hbudget : L ^ (-1 / 2 : ℝ) * (∑ j ∈ Finset.range (n + 1), (d j)⁻¹ ^ 2) ≤ 1)
    (hFplus : Measurable Fplus) (hbase : ∀ ξ, F 0 ≤ Fplus ξ)
    (hu : ∀ j ≤ n, MemLp (u j) 2 ν)
    (hTail : let X := lpNorm (levelWeightedOutput L Fplus (∑ j ∈ Finset.range (n + 1), u j)) 2 ν
      ∀ j ≤ n, 0 < n →
        lpNorm (levelBadOutput L (F j) Fplus (u j)) 2 ν ≤ C * H ^ 3 * (X + Y)) :
    let X := lpNorm (levelWeightedOutput L Fplus (∑ j ∈ Finset.range (n + 1), u j)) 2 ν
    X ^ 2 ≤
      2 * (∑ j ∈ Finset.range (n + 1),
        d j ^ 2 * lpNorm (fun ξ ↦ Real.exp (-F j) • u j ξ) 2 ν ^ 2) +
      if 0 < n then 4 * ((n : ℝ) + 1) ^ 2 * C ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) else 0 := by
  dsimp only at hTail ⊢
  let s := Finset.range (n + 1)
  let X := lpNorm (levelWeightedOutput L Fplus (∑ j ∈ s, u j)) 2 ν
  let good (j : ℕ) := {ξ | F j ≤ Fplus ξ}.indicator (levelWeightedOutput L Fplus (u j))
  let bad (j : ℕ) := levelBadOutput L (F j) Fplus (u j)
  let b (j : ℕ) := lpNorm (fun ξ ↦ Real.exp (-F j) • u j ξ) 2 ν
  let g := ∑ j ∈ s, L ^ (-1 / 4 : ℝ) * b j
  let e := ∑ j ∈ s, lpNorm (bad j) 2 ν
  change X ^ 2 ≤ 2 * (∑ j ∈ s, d j ^ 2 * b j ^ 2) + _
  have hj (j : ℕ) (h : j ∈ s) : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  have hg (j : ℕ) (h : j ∈ s) :=
    norm_level_good_le (F := F j) hL hFplus (hu j (hj j h))
  have hbadMem (j : ℕ) (h : j ∈ s) : MemLp (bad j) 2 ν := by
    have hm : Measurable (fun ξ ↦ L ^ (-1 / 4 : ℝ) * Real.exp (-Fplus ξ)) :=
      measurable_const.mul (Real.measurable_exp.comp hFplus.neg)
    have hW := (memLp_and_lpNorm_le_of_mul_bound (hu j (hj j h)) hm
      (c := L ^ (-1 / 4 : ℝ) * Real.exp (-F 0)) (by positivity) (fun ξ ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hbase ξ)))
          (Real.rpow_nonneg hL.le _))).1
    have hset : MeasurableSet {ξ | Fplus ξ < F j} := measurableSet_lt hFplus measurable_const
    exact MemLp.indicator hset.nullMeasurableSet hW
  have hsplit : levelWeightedOutput L Fplus (∑ j ∈ s, u j) =
      (∑ j ∈ s, good j) + (∑ j ∈ s, bad j) := by
    ext ξ
    simp only [levelWeightedOutput, Pi.add_apply, Finset.sum_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hξ : F j ≤ Fplus ξ
    · simp [good, bad, levelBadOutput, levelWeightedOutput, hξ, not_lt_of_ge hξ]
    · simp [good, bad, levelBadOutput, levelWeightedOutput, hξ, lt_of_not_ge hξ]
  have hX : X ≤ g + e := by
    unfold X
    rw [hsplit]
    have hgood : MemLp (∑ j ∈ s, good j) 2 ν :=
      memLp_finsetSum' s fun j h ↦ (hg j h).1
    have htwo : (1 : ENNReal) ≤ 2 := by norm_num
    exact (lpNorm_add_le hgood htwo).trans (add_le_add
      ((lpNorm_sum_le (fun j h ↦ (hg j h).1) htwo).trans
        (Finset.sum_le_sum fun j h ↦ (hg j h).2))
      (lpNorm_sum_le (fun j h ↦ hbadMem j h) htwo))
  have hsq : X ^ 2 ≤ 2 * g ^ 2 + 2 * e ^ 2 :=
    (pow_le_pow_left₀ lpNorm_nonneg hX 2).trans (by nlinarith only [sq_nonneg (g - e)])
  have hgSq : g ^ 2 ≤ ∑ j ∈ s, d j ^ 2 * b j ^ 2 :=
    level_good_sum_sq_le s hL (fun j h ↦ hd j (hj j h)) hbudget
  suffices heSq : 2 * e ^ 2 ≤
      (if 0 < n then 4 * ((n : ℝ) + 1) ^ 2 * C ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) else 0) by
    exact hsq.trans (add_le_add (mul_le_mul_of_nonneg_left hgSq (by norm_num)) heSq)
  by_cases hn : 0 < n
  · rw [ite_eq_left hn]
    have he : e ≤ ((n : ℝ) + 1) * C * H ^ 3 * (X + Y) := by
      calc
        _ ≤ ∑ _j ∈ s, C * H ^ 3 * (X + Y) :=
          Finset.sum_le_sum fun j h ↦ hTail j (hj j h) hn
        _ = _ := by simp [s, nsmul_eq_mul]; ring
    have hHpow : H ^ 6 ≤ H ^ 2 := pow_le_pow_of_le_one hH hH₁ (by norm_num)
    have hXY : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by
      nlinarith only [sq_nonneg (X - Y)]
    calc
      _ ≤ 2 * (((n : ℝ) + 1) * C * H ^ 3 * (X + Y)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg) he 2) (by norm_num)
      _ = 2 * ((n : ℝ) + 1) ^ 2 * C ^ 2 * H ^ 6 * (X + Y) ^ 2 := by ring
      _ ≤ 2 * ((n : ℝ) + 1) ^ 2 * C ^ 2 * H ^ 2 * (2 * (X ^ 2 + Y ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hHpow (by positivity)) hXY
          (sq_nonneg _) (by positivity)
      _ = _ := by ring
  · have hn₀ : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [ite_eq_right hn]
    have hz : bad 0 = 0 := by
      ext ξ
      simp [bad, levelBadOutput, not_lt_of_ge (hbase ξ)]
    simp [e, s, hn₀, hz]

/-- The time-integral density of the reconstruction error, with an explicit
stage constant from the number of levels and the separated tail estimate. -/
@[expose] noncomputable def levelReconstructionError (n : ℕ) (C H X Y : ℝ) : ℝ :=
  if 0 < n then 4 * ((n : ℝ) + 1) ^ 2 * C ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) else 0

omit [NormedSpace ℝ E] in
private theorem lpNorm_two_sq_eq_integral {f : β → E} (hf : MemLp f 2 ν) :
    lpNorm f 2 ν ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 ∂ν := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

omit [NormedSpace ℝ E] in
/-- The norm of the spatial field-velocity pair has exactly the two spatial
energies in the definition of Xₐ. -/
theorem lpNorm_level_pair_sq {f : β → WithLp 2 (E × E)} (hf : MemLp f 2 ν) :
    lpNorm f 2 ν ^ 2 = lpNorm (fun ξ ↦ (f ξ).fst) 2 ν ^ 2 +
      lpNorm (fun ξ ↦ (f ξ).snd) 2 ν ^ 2 := by
  have hf₁ := hf.of_le (Continuous.comp_aestronglyMeasurable (WithLp.continuous_fst (p := 2) (α := E) (β := E))
      hf.aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ WithLp.norm_fst_le E (f ξ))
  have hf₂ := hf.of_le (Continuous.comp_aestronglyMeasurable (WithLp.continuous_snd (p := 2) (α := E) (β := E))
      hf.aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ WithLp.norm_snd_le E (f ξ))
  rw [lpNorm_two_sq_eq_integral hf, lpNorm_two_sq_eq_integral hf₁, lpNorm_two_sq_eq_integral hf₂]
  simp_rw [WithLp.prod_norm_sq_eq_of_L2]
  exact integral_add (hf₁.integrable_norm_pow two_ne_zero) (hf₂.integrable_norm_pow two_ne_zero)

section Time

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {m : ℕ} {N : α → ℕ} {L H Y : α → ℝ} {C d : ℕ → ℝ}
variable {F : ℕ → α → ℝ} {Fplus : α → β → ℝ} {u : ℕ → α → β → WithLp 2 (E × E)}

local notation "X" => (fun a ↦
  lpNorm (levelWeightedOutput (L a) (Fplus a) (∑ j ∈ Finset.range (m + 1), u j a)) 2 ν)
local notation "v" => (fun j a ξ ↦ Real.exp (-F j a) • u j a ξ)
local notation "b" => (fun j a ↦ lpNorm (v j a) 2 ν)
local notation "b₁" => (fun j a ↦ lpNorm (fun ξ ↦ WithLp.fst (v j a ξ)) 2 ν)
local notation "b₂" => (fun j a ↦ lpNorm (fun ξ ↦ WithLp.snd (v j a ξ)) 2 ν)
local notation "B" => (fun j ↦ Real.sqrt (∫ a, (b₁ j a) ^ 2 ∂μ) +
  Real.sqrt (∫ a, (b₂ j a) ^ 2 ∂μ))
local notation "err" => (fun a ↦ levelReconstructionError (N a) (C (N a)) (H a) (X a) (Y a))

/-- The integrated finite reconstruction estimate of Section 9.2. At each time only the levels
through N contribute to the inverse-square budget. The time measure may be restricted to the test
interval. -/
theorem level_reconstruction_integral
    (hN : ∀ a, N a ≤ m) (hInactive : ∀ a j, N a < j → u j a = 0)
    (hL : ∀ a, 0 < L a) (hH : ∀ a, 0 ≤ H a) (hH₁ : ∀ a, H a ≤ 1)
    (hd : ∀ j ≤ m, 0 < d j)
    (hbudget : ∀ a, L a ^ (-1 / 2 : ℝ) *
      (∑ j ∈ Finset.range (N a + 1), (d j)⁻¹ ^ 2) ≤ 1)
    (hFplus : ∀ a, Measurable (Fplus a)) (hbase : ∀ a ξ, F 0 a ≤ Fplus a ξ)
    (hu : ∀ a j, j ≤ N a → MemLp (u j a) 2 ν)
    (hTail : ∀ a j, j ≤ N a → 0 < N a →
      lpNorm (levelBadOutput (L a) (F j a) (Fplus a) (u j a)) 2 ν ≤
        C (N a) * H a ^ 3 * (X a + Y a))
    (hX : Integrable (fun a ↦ (X a) ^ 2) μ)
    (hb₁ : ∀ j ≤ m, Integrable (fun a ↦ (b₁ j a) ^ 2) μ)
    (hb₂ : ∀ j ≤ m, Integrable (fun a ↦ (b₂ j a) ^ 2) μ)
    (hErr : Integrable err μ) :
    (∫ a, (X a) ^ 2 ∂μ) ≤
      8 * (∑ j ∈ Finset.range (m + 1), d j ^ 2 * (B j) ^ 2) + ∫ a, err a ∂μ := by
  have hbEq (j : ℕ) (a : α) : (b j a) ^ 2 = (b₁ j a) ^ 2 + (b₂ j a) ^ 2 := by
    apply lpNorm_level_pair_sq
    by_cases hj : j ≤ N a
    · exact (hu a j hj).const_smul (Real.exp (-F j a))
    · simp [hInactive a j (Nat.lt_of_not_ge hj)]
  have hb (j : ℕ) (hj : j ≤ m) : Integrable (fun a ↦ (b j a) ^ 2) μ := by
    exact ((hb₁ j hj).add (hb₂ j hj)).congr (ae_of_all _ fun a ↦ (hbEq j a).symm)
  have hB (j : ℕ) (hj : j ≤ m) : (∫ a, (b j a) ^ 2 ∂μ) ≤ (B j) ^ 2 := by
    simp_rw [hbEq]
    rw [integral_add (hb₁ j hj) (hb₂ j hj)]
    have h₁ : 0 ≤ ∫ a, (b₁ j a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h₂ : 0 ≤ ∫ a, (b₂ j a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [add_sq, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
    have hcross : 0 ≤ Real.sqrt (∫ a, (b₁ j a) ^ 2 ∂μ) *
        Real.sqrt (∫ a, (b₂ j a) ^ 2 ∂μ) := by positivity
    linarith only [hcross]
  let s := Finset.range (m + 1)
  let e (j : ℕ) (a : α) := d j ^ 2 * (b j a) ^ 2
  have he (j : ℕ) (hj : j ∈ s) : Integrable (e j) μ :=
    (hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).const_mul _
  have hsum : Integrable (fun a ↦ ∑ j ∈ s, e j a) μ := integrable_finsetSum s he
  have hpoint (a : α) : (X a) ^ 2 ≤ 8 * (∑ j ∈ s, e j a) + err a := by
    have hsub : Finset.range (N a + 1) ⊆ s := fun j hj ↦
      Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ (hN a)))
    have hsame : (∑ j ∈ Finset.range (N a + 1), u j a) = ∑ j ∈ s, u j a :=
      Finset.sum_subset hsub fun j _ hj ↦ hInactive a j
        (Nat.lt_of_succ_le (Nat.le_of_not_gt fun h ↦ hj (Finset.mem_range.mpr h)))
    have hlocal := level_reconstruction_spatial (ν := ν) (N a) (hL a)
      (hH a) (hH₁ a) (fun j hj ↦ hd j (hj.trans (hN a))) (hbudget a)
      (hFplus a) (hbase a) (hu a) (by simpa only [hsame] using hTail a)
    dsimp only at hlocal
    rw [hsame] at hlocal
    have hsum_le : (∑ j ∈ Finset.range (N a + 1), e j a) ≤ ∑ j ∈ s, e j a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        mul_nonneg (sq_nonneg (d j)) (sq_nonneg (b j a))
    have hnonneg : 0 ≤ ∑ j ∈ s, e j a :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    change (X a) ^ 2 ≤ 2 * (∑ j ∈ Finset.range (N a + 1), e j a) + err a at hlocal
    exact hlocal.trans (add_le_add (by linarith only [hsum_le, hnonneg]) le_rfl)
  calc
    _ ≤ ∫ a, (8 * (∑ j ∈ s, e j a) + err a) ∂μ :=
      integral_mono hX ((hsum.const_mul _).add hErr) hpoint
    _ = 8 * (∑ j ∈ s, d j ^ 2 * ∫ a, (b j a) ^ 2 ∂μ) + ∫ a, err a ∂μ := by
      rw [integral_add (hsum.const_mul _) hErr, integral_const_mul, integral_finsetSum s he]
      simp only [e, integral_const_mul]
    _ ≤ _ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hB j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (sq_nonneg _)) (by norm_num)) le_rfl

end Time

end Outputs

end NLW
