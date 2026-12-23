module

public import NLW.Acoustic.VanishCloseLowActualQuadratic

import all NLW.Acoustic.VanishCloseLowActualForcing
import NLW.Acoustic.VanishCloseLowActualCoordinate
import NLW.Acoustic.VanishCloseLowActualRoot
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Operators with small symbols

Lemma 8.11: the symbols of the finite scale are replaced by symbols of the limiting metric. For a
bounded field the norm of the image is bounded through the supremum `ε` of the symbol, up to a term
with the norm of the field in the weight of order minus one.

* `exists_lowActual_symbol_apply`: a smooth function of a symbol of order zero is a symbol.
* `exists_lowActual_sup_le`: the bound by the supremum of the symbol.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

/-- A smooth function of a symbol of order zero is a symbol of order zero. -/
theorem exists_lowActual_symbol_apply (K : Set Space) (y₀ : Space) {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Sym}, VanishCloseLowActualSymbol K y₀ 0 M s →
      VanishCloseLowActualSymbol K y₀ 0 C fun t y ξ ↦ θ (s t y ξ) := by
  have hbd (n : ℕ) : ∃ B : ℝ, ∀ z ∈ closedBall (0 : ℂ) M, ‖iteratedFDeriv ℝ n θ z‖ ≤ B :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hθ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose B hB using hbd
  let B' : ℝ := ∑ n ∈ Finset.range 15, |B n|
  have hB' {n : ℕ} (hn : n ≤ 14) : B n ≤ B' := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun n ↦ |B n|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hB₀ : 0 ≤ B' := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨(Nat.factorial 14 : ℝ) * B' * (max 1 M) ^ 14, by positivity, fun {s} hs ↦
    ⟨fun t ↦ hθ.comp (hs.smooth t), hθ.continuous.measurable.comp hs.measurable, fun t y hy ↦ ?_,
      fun t n hn y ξ ↦ ?_⟩⟩
  · funext ξ
    rw [hs.exterior t y hy]
  · have hf : ContDiff ℝ ∞ fun x : Space × Space ↦ s t x.1 (J ξ • x.2) := hs.scaled_smooth t ξ
    have hj (i : ℕ) (hi : i ≤ 14) := hs.jets t i hi y ξ
    simp only [Real.rpow_zero, mul_one] at hj ⊢
    have h₀ : ‖s t y (J ξ • (J ξ)⁻¹ • ξ)‖ ≤ M := by
      have h := hj 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at h
    have h₁ := norm_iteratedFDeriv_comp_le hθ hf (n := n) (by exact_mod_cast le_top)
      (y, (J ξ)⁻¹ • ξ) (C := B') (D := max 1 M)
      (fun i hi ↦ (hB i _ (mem_closedBall_zero_iff.2 h₀)).trans (hB' (hi.trans hn)))
      fun i hi₁ hi ↦ (hj i (hi.trans hn)).trans ((le_max_right 1 M).trans
        (le_self_pow₀ (le_max_left 1 M) (by omega)))
    refine h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ hB₀)
      (pow_le_pow_right₀ (le_max_left 1 M) hn) (by positivity) (by positivity))
    exact_mod_cast Nat.factorial_le hn

private theorem inner_self (v : FT → ℂ) : ⟪v, v⟫ₗ = ((∫ x, ‖v x‖ ^ 2 ∂MFT : ℝ) : ℂ) := by
  rw [vanishCloseLowActualInner, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change v x * conj (v x) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem lpNorm_sq {v : FT → ℂ} (hv : AEStronglyMeasurable v MFT) :
    lpNorm v 2 MFT ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂MFT := by
  have h : lpNorm v 2 MFT = √(∫ x, ‖v x‖ ^ 2 ∂MFT) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  rw [h, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- The truncated square, equal to `x` for `x ≤ a` and at most `3 a / 2`. -/
private def truncate (a x : ℝ) : ℝ := x * (1 - Real.smoothTransition ((x - a) / (a / 2)))

private theorem truncate_eq {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) : truncate a x = x := by
  rw [truncate, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (by positivity)), sub_zero, mul_one]

private theorem truncate_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : truncate a x ≤ 3 / 2 * a := by
  rcases le_or_gt x (3 / 2 * a) with h | h
  · refine le_trans (mul_le_of_le_one_right hx ?_) h
    linarith only [Real.smoothTransition.nonneg ((x - a) / (a / 2))]
  · rw [truncate, Real.smoothTransition.one_of_one_le, sub_self, mul_zero]
    · positivity
    · rw [le_div_iff₀ (by positivity)]
      linarith only [h]

private theorem contDiff_truncate (a : ℝ) : ContDiff ℝ ∞ (truncate a) := by
  unfold truncate
  exact contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

/-- Let the symbol of order zero be at most `ε` and the field bounded, with norm `N` and with norm
`e` in the weight of order minus one. Then the image has norm at most `√(2 ε² N² + C e N)`. -/
theorem exists_lowActual_sup_le {K : Set Space} {y₀ : Space} (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Sym} {u : FT → ℂ} {N e : ℝ}, VanishCloseLowActualSymbol K y₀ 0 M s →
      (∀ t y ξ, ‖s t y ξ‖ ≤ ε) → VanishCloseLowActualBounded u → Le 0 u N → Le (-1) u e →
      Le 0 (Op y₀ s u) √(2 * ε ^ 2 * N ^ 2 + C * (e * N)) := by
  have hε₂ : 0 < ε ^ 2 := by positivity
  let θ (z : ℂ) : ℂ := (√(2 * ε ^ 2 - truncate (ε ^ 2) (‖z‖ ^ 2)) : ℝ)
  have hθ : ContDiff ℝ ∞ θ := by
    refine Complex.ofRealCLM.contDiff.comp (ContDiff.sqrt (contDiff_const.sub
      ((contDiff_truncate _).comp (contDiff_norm_sq ℝ))) fun z ↦ ?_)
    have h := truncate_le hε₂ (sq_nonneg ‖z‖)
    linarith only [h, hε₂]
  obtain ⟨M₁, hM₁, hs₁⟩ := exists_lowActual_symbol_apply K y₀ hθ M
  obtain ⟨C, hC, hq⟩ := exists_lowActual_quadratic_le hK hy₀ (M := M + M₁ + 1) (by positivity)
  refine ⟨2 * C, by positivity, fun {s u N e} hs hsε hub hu hue ↦ ?_⟩
  have hg := hs₁ hs
  let g : Sym := fun t y ξ ↦ θ (s t y ξ)
  have h1 : VanishCloseLowActualSymbol K y₀ 0 (M + M₁ + 1) fun _ _ _ ↦ 1 :=
    (vanishCloseLowActualSymbol_const K y₀ 1).mono (by rw [norm_one]; linarith only [hM, hM₁])
  have hs' := hs.mono (show M ≤ M + M₁ + 1 by linarith only [hM₁])
  have hg' : VanishCloseLowActualSymbol K y₀ 0 (M + M₁ + 1) g := hg.mono (by linarith only [hM])
  have hone (v : FT → ℂ) : Op y₀ (fun _ _ _ ↦ 1) v = v := by
    funext x
    rw [vanishCloseLowActualSymbolOp_multiplier y₀ (fun _ _ ↦ 1) v x, one_mul]
  have e₁ := hq h1 hs' hs' hub hu hue hu
  have e₂ := hq h1 hg' hg' hub hu hue hu
  simp only [hone, one_mul] at e₁ e₂
  obtain ⟨C₁, -, h₁⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  obtain ⟨C₂, -, h₂⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM₁
    (by norm_num) (by norm_num)
  obtain ⟨C₃, -, h₃⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0)
    (hs.mul hs.conj_symbol).nonneg (by norm_num) (by norm_num)
  obtain ⟨C₄, -, h₄⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0)
    (hg.mul hg.conj_symbol).nonneg (by norm_num) (by norm_num)
  have lu : Le (-0) u N := by rwa [neg_zero]
  have ss := hs.mul hs.conj_symbol
  have gg := hg.mul hg.conj_symbol
  rw [zero_add] at ss gg
  have hsum : ⟪Op y₀ (fun t y ξ ↦ s t y ξ * conj (s t y ξ)) u, u⟫ₗ +
      ⟪Op y₀ (fun t y ξ ↦ g t y ξ * conj (g t y ξ)) u, u⟫ₗ = ((2 * ε ^ 2 : ℝ) : ℂ) * ⟪u, u⟫ₗ := by
    rw [← vanishCloseLowActualInner_add_left (r := 0) (h₃ ss hu) (h₄ gg hu) lu]
    have he (x : FT) : Op y₀ (fun t y ξ ↦ s t y ξ * conj (s t y ξ)) u x +
        Op y₀ (fun t y ξ ↦ g t y ξ * conj (g t y ξ)) u x = ((2 * ε ^ 2 : ℝ) : ℂ) * u x := by
      rw [← op_amp_add ss gg hK hy₀ (by norm_num) (by norm_num) hub x,
        ← vanishCloseLowActualSymbolOp_multiplier y₀ (fun _ _ ↦ ((2 * ε ^ 2 : ℝ) : ℂ)) u x]
      refine congrArg (fun q ↦ Op y₀ q u x) (funext fun t ↦ funext fun y ↦ funext fun ξ ↦ ?_)
      have hb := hsε t y ξ
      have hb₂ : ‖s t y ξ‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      have hr := truncate_le hε₂ (sq_nonneg ‖s t y ξ‖)
      change s t y ξ * conj (s t y ξ) + θ (s t y ξ) * conj (θ (s t y ξ)) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by linarith only [hr, hε₂]), truncate_eq hε₂ hb₂, ← Complex.ofReal_add]
      norm_num
    unfold vanishCloseLowActualInner
    rw [← integral_const_mul (((2 * ε ^ 2 : ℝ) : ℂ)) fun x ↦ u x * conj (u x)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact (congrArg (· * conj (u x)) (he x)).trans (mul_assoc _ _ _)
  have hsu := h₁ hs hu
  have hgu := h₂ hg hu
  have m₁ : AEStronglyMeasurable (Op y₀ s u) MFT := hsu.measurable.aestronglyMeasurable
  have hreal : (∫ x, ‖Op y₀ s u x‖ ^ 2 ∂MFT) + (∫ x, ‖Op y₀ g u x‖ ^ 2 ∂MFT) -
      2 * ε ^ 2 * (∫ x, ‖u x‖ ^ 2 ∂MFT) ≤ 2 * C * (e * N) := by
    have h : ‖(⟪Op y₀ s u, Op y₀ s u⟫ₗ - ⟪Op y₀ (fun t y ξ ↦ s t y ξ * conj (s t y ξ)) u, u⟫ₗ) +
        (⟪Op y₀ g u, Op y₀ g u⟫ₗ - ⟪Op y₀ (fun t y ξ ↦ g t y ξ * conj (g t y ξ)) u, u⟫ₗ)‖ ≤
          C * (e * N) + C * (e * N) := (norm_add_le _ _).trans (add_le_add e₁ e₂)
    have h' : (⟪Op y₀ s u, Op y₀ s u⟫ₗ - ⟪Op y₀ (fun t y ξ ↦ s t y ξ * conj (s t y ξ)) u, u⟫ₗ) +
        (⟪Op y₀ g u, Op y₀ g u⟫ₗ - ⟪Op y₀ (fun t y ξ ↦ g t y ξ * conj (g t y ξ)) u, u⟫ₗ) =
      (((∫ x, ‖Op y₀ s u x‖ ^ 2 ∂MFT) + (∫ x, ‖Op y₀ g u x‖ ^ 2 ∂MFT) -
        2 * ε ^ 2 * (∫ x, ‖u x‖ ^ 2 ∂MFT) : ℝ) : ℂ) := by
      have h₅ : ⟪Op y₀ s u, Op y₀ s u⟫ₗ + ⟪Op y₀ g u, Op y₀ g u⟫ₗ -
          (⟪Op y₀ (fun t y ξ ↦ s t y ξ * conj (s t y ξ)) u, u⟫ₗ +
            ⟪Op y₀ (fun t y ξ ↦ g t y ξ * conj (g t y ξ)) u, u⟫ₗ) = _ :=
        congrArg (⟪Op y₀ s u, Op y₀ s u⟫ₗ + ⟪Op y₀ g u, Op y₀ g u⟫ₗ - ·) hsum
      rw [inner_self, inner_self, inner_self] at h₅
      rw [inner_self, inner_self]
      push_cast at h₅ ⊢
      linear_combination h₅
    rw [h', Complex.norm_real] at h
    linarith only [(le_abs_self _).trans h]
  have hg₀ : 0 ≤ ∫ x, ‖Op y₀ g u x‖ ^ 2 ∂MFT := integral_nonneg fun _ ↦ sq_nonneg _
  have hun : ∫ x, ‖u x‖ ^ 2 ∂MFT ≤ N ^ 2 := by
    rw [← lpNorm_sq hu.measurable.aestronglyMeasurable]
    have h := hu.le
    rw [spatialFourierWeight_zero] at h
    exact pow_le_pow_left₀ lpNorm_nonneg h 2
  refine ⟨hsu.measurable, hsu.memLp, Real.le_sqrt_of_sq_le ?_⟩
  rw [spatialFourierWeight_zero, lpNorm_sq m₁]
  have h₅ := mul_le_mul_of_nonneg_left hun (show 0 ≤ 2 * ε ^ 2 by positivity)
  linarith only [hreal, hg₀, h₅]

end NLW
