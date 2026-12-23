module

public import NLW.Angular.DyadicMoment
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rescaled symbol bounds on dyadic frequency blocks -/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap LineDeriv

/-- The order-normalized symbol at scale `2^m`, multiplied by the fixed cutoff. -/
@[expose] noncomputable def dyadicRescaledSymbol (A χ : Space → ℂ) (m d : ℝ) : Space → ℂ :=
  fun x ↦ (2 : ℝ) ^ (-m * d) • A ((2 : ℝ) ^ m • x) * χ x

private theorem contDiff_dyadicRescaledSymbol {A χ : Space → ℂ} {N : ℕ∞ω}
    (hA : ContDiff ℝ N A) (hχ : ContDiff ℝ N χ) (m d : ℝ) :
    ContDiff ℝ N (dyadicRescaledSymbol A χ m d) := by
  exact ((hA.comp (contDiff_id.const_smul _)).const_smul _).mul hχ

private theorem tsupport_dyadicRescaledSymbol_subset (A χ : Space → ℂ) (m d : ℝ) :
    tsupport (dyadicRescaledSymbol A χ m d) ⊆ tsupport χ :=
  tsupport_mul_subset_right

private theorem norm_iteratedFDeriv_rescaled_factor_le {A : Space → ℂ}
    (hA : ContDiff ℝ 3 A) {d C : ℝ} (hd₁ : -2 ≤ d) (hd₂ : d ≤ 0) (hC : 0 ≤ C)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ y : Space, ‖iteratedFDeriv ℝ j A y‖ ≤
      C * Real.sqrt (1 + ‖y‖ ^ 2) ^ (d - (j : ℝ)))
    {m : ℝ} {x : Space} (hx : m = 0 ∨ 1 / 8 ≤ ‖x‖) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun y : Space ↦ (2 : ℝ) ^ (-m * d) •
      A ((2 : ℝ) ^ m • y)) x‖ ≤ C * 8 ^ (5 : ℕ) := by
  let r : ℝ := (2 : ℝ) ^ m
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  let w := Real.sqrt (1 + ‖r • x‖ ^ 2)
  have hw : ‖r • x‖ ≤ w :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have hrw : r * 8⁻¹ ≤ w := by
    rcases hx with rfl | hx
    · have h₁ : 1 ≤ w :=
        (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith only [sq_nonneg ‖r • x‖])
      exact (show r * 8⁻¹ ≤ 1 by norm_num [r]).trans h₁
    · rw [norm_smul, Real.norm_of_nonneg hr.le] at hw
      exact (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hx) hr.le).trans hw
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have he : d - (j : ℝ) ≤ 0 := sub_nonpos.mpr (hd₂.trans (Nat.cast_nonneg j))
  have hp : (((2 : ℝ) ^ (-m * d)) * r ^ j) * w ^ (d - (j : ℝ)) ≤ 8 ^ (5 : ℕ) := by
    have hbase : (2 : ℝ) ^ (-m * d) = r ^ (-d) := by
      rw [show -m * d = m * (-d) by ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 : ℝ) ^ (-m * d) * r ^ j * (r * 8⁻¹) ^ (d - (j : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hrw he)
          (by positivity)
      _ = (8 : ℝ) ^ ((j : ℝ) - d) := by
        rw [hbase, ← Real.rpow_natCast, ← Real.rpow_add hr,
          Real.mul_rpow hr.le (by norm_num : (0 : ℝ) ≤ 8⁻¹), ← mul_assoc,
          ← Real.rpow_add hr, show -d + (j : ℝ) + (d - (j : ℝ)) = 0 by ring,
          Real.rpow_zero, one_mul, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 8),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), neg_sub]
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hj', hd₁])
  have hAj : ContDiff ℝ j A := hA.of_le (by exact_mod_cast hj)
  have hcomp : ContDiff ℝ j (fun y : Space ↦ A (r • y)) :=
    hAj.comp (contDiff_id.const_smul r)
  rw [iteratedFDeriv_const_smul_apply' hcomp.contDiffAt,
    iteratedFDeriv_comp_const_smul r hAj, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (-m * d)),
    Real.norm_of_nonneg (pow_nonneg hr.le _)]
  calc
    _ ≤ (2 : ℝ) ^ (-m * d) * (r ^ j * (C * w ^ (d - (j : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (horder j hj _) (by positivity))
        (by positivity)
    _ = C * (((2 : ℝ) ^ (-m * d) * r ^ j) * w ^ (d - (j : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hC

/-- The Fréchet derivatives of the localized rescaled symbol through order three
are uniformly bounded by the symbol seminorm bound and the cutoff derivative bound.
At scale one the cutoff can contain the origin. -/
theorem norm_iteratedFDeriv_dyadicRescaledSymbol_le {A χ : Space → ℂ}
    (hA : ContDiff ℝ 3 A) (hχ : ContDiff ℝ 3 χ)
    {d C D : ℝ} (hd₁ : -2 ≤ d) (hd₂ : d ≤ 0) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ y : Space, ‖iteratedFDeriv ℝ j A y‖ ≤
      C * Real.sqrt (1 + ‖y‖ ^ 2) ^ (d - (j : ℝ)))
    (hcut : ∀ j : ℕ, j ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ D)
    {m : ℝ} (hinner : m = 0 ∨ ∀ x ∈ tsupport χ, 1 / 8 ≤ ‖x‖)
    {j : ℕ} (hj : j ≤ 3) (x : Space) :
    ‖iteratedFDeriv ℝ j (dyadicRescaledSymbol A χ m d) x‖ ≤ 8 ^ (6 : ℕ) * C * D := by
  by_cases hx : x ∈ tsupport χ
  · let f : Space → ℂ := fun y ↦ (2 : ℝ) ^ (-m * d) • A ((2 : ℝ) ^ m • y)
    have hf : ContDiff ℝ 3 f := (hA.comp (contDiff_id.const_smul _)).const_smul _
    change ‖iteratedFDeriv ℝ j (fun y ↦ f y * χ y) x‖ ≤ _
    refine (norm_iteratedFDeriv_mul_le hf hχ x (by exact_mod_cast hj)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C * 8 ^ (5 : ℕ)) * D := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlocal : m = 0 ∨ 1 / 8 ≤ ‖x‖ := hinner.imp id (fun h ↦ h x hx)
        gcongr
        · exact norm_iteratedFDeriv_rescaled_factor_le hA hd₁ hd₂ hC horder hlocal (hi'.trans hj)
        · exact hcut _ ((Nat.sub_le j i).trans hj) x
      _ = (2 : ℝ) ^ j * (C * 8 ^ (5 : ℕ)) * D := by
        simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := calc
        _ ≤ 8 * (C * 8 ^ (5 : ℕ)) * D := by
          gcongr
          exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans_eq (by norm_num)
        _ = _ := by ring
  · have hz : iteratedFDeriv ℝ j (dyadicRescaledSymbol A χ m d) x = 0 := by
      by_contra hne
      exact hx (tsupport_dyadicRescaledSymbol_subset A χ m d
        (support_iteratedFDeriv_subset j hne))
    rw [hz, norm_zero]
    positivity

private theorem l2_le_of_norm_le_of_tsupport_subset {f : Space → ℂ} {R : ℝ}
    (hf : Continuous f) (hs : tsupport f ⊆ Metric.closedBall (0 : Space) R)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) ∧
      Real.sqrt (∫ x, ‖f x‖ ^ 2) ≤ Real.sqrt (volume.real (Metric.closedBall (0 : Space) R)) * B := by
  let s := Metric.closedBall (0 : Space) R
  have hscompact : IsCompact s := isCompact_closedBall _ _
  have hfc : HasCompactSupport f := hscompact.of_isClosed_subset isClosed_closure hs
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using hfc.norm.mul_left (f := fun x ↦ ‖f x‖))
  let : IsFiniteMeasure (volume.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hscompact.measure_lt_top⟩
  have hconst : Integrable (s.indicator (fun _ ↦ B ^ 2)) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrable_const _)
  have hle : (∫ x, ‖f x‖ ^ 2) ≤ volume.real s * B ^ 2 := by
    rw [← smul_eq_mul, ← integral_indicator_const _ Metric.isClosed_closedBall.measurableSet]
    refine integral_mono hint hconst fun x ↦ ?_
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) _
    · have hz : f x = 0 := by
        by_contra hne
        exact hx (hs (subset_tsupport _ hne))
      rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), indicator_of_notMem hx]
  refine ⟨hint, (Real.sqrt_le_sqrt hle).trans_eq ?_⟩
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB]

/-- A fixed smooth cutoff supported in a fixed closed ball gives uniform
(L^2) bounds for the rescaled symbol and each pure third coordinate derivative.
For any nonzero scale index the cutoff must also vanish in the ball of radius
one eighth. The constant depends only on the cutoff, and the symbol need only
be (C^3) with the indicated order estimates. -/
theorem dyadic_rescaled_symbol_l2_bounds {χ : Space → ℂ} {R : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (houter : tsupport χ ⊆ Metric.closedBall (0 : Space) R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {A : Space → ℂ} (hA : ContDiff ℝ 3 A)
      {d C : ℝ}, -2 ≤ d → d ≤ 0 → 0 ≤ C →
      (∀ j : ℕ, j ≤ 3 → ∀ y : Space, ‖iteratedFDeriv ℝ j A y‖ ≤
        C * Real.sqrt (1 + ‖y‖ ^ 2) ^ (d - (j : ℝ))) →
      ∀ {m : ℝ}, (m = 0 ∨ ∀ x ∈ tsupport χ, 1 / 8 ≤ ‖x‖) →
      let b := dyadicRescaledSymbol A χ m d
      (Integrable (fun x ↦ ‖b x‖ ^ 2) ∧ Real.sqrt (∫ x, ‖b x‖ ^ 2) ≤ L * C) ∧
      ∀ i : Fin 3,
        let g := fun x ↦ iteratedFDeriv ℝ 3 b x (fun _ ↦ EuclideanSpace.single i (1 : ℝ))
        Integrable (fun x ↦ ‖g x‖ ^ 2) ∧ Real.sqrt (∫ x, ‖g x‖ ^ 2) ≤ L * C := by
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset isClosed_closure houter
  obtain ⟨D, hD, hcut⟩ := hc.exists_bound_iteratedFDeriv hχ 3
  refine ⟨Real.sqrt (volume.real (Metric.closedBall (0 : Space) R)) * 8 ^ (6 : ℕ) * D,
    by positivity, ?_⟩
  intro A hA d C hd₁ hd₂ hC horder m hinner b
  have hχ₃ : ContDiff ℝ 3 χ := hχ.of_le (by simp)
  have hb : ContDiff ℝ 3 b := contDiff_dyadicRescaledSymbol hA hχ₃ m d
  have hs : tsupport b ⊆ Metric.closedBall (0 : Space) R :=
    (tsupport_dyadicRescaledSymbol_subset A χ m d).trans houter
  have hbound (j : ℕ) (hj : j ≤ 3) (x : Space) :
      ‖iteratedFDeriv ℝ j b x‖ ≤ 8 ^ (6 : ℕ) * C * D :=
    norm_iteratedFDeriv_dyadicRescaledSymbol_le hA hχ₃ hd₁ hd₂ hC hD horder hcut hinner hj x
  have hl2 {f : Space → ℂ} (hf : Continuous f)
      (hsf : tsupport f ⊆ Metric.closedBall (0 : Space) R)
      (hbf : ∀ x, ‖f x‖ ≤ 8 ^ (6 : ℕ) * C * D) :=
    l2_le_of_norm_le_of_tsupport_subset hf hsf (by positivity) hbf
  have hconstant :
      Real.sqrt (volume.real (Metric.closedBall (0 : Space) R)) * (8 ^ (6 : ℕ) * C * D) =
        Real.sqrt (volume.real (Metric.closedBall (0 : Space) R)) * 8 ^ (6 : ℕ) * D * C := by ring
  constructor
  · have hb' (x : Space) : ‖b x‖ ≤ 8 ^ (6 : ℕ) * C * D := by
      simpa only [norm_iteratedFDeriv_zero] using hbound 0 (by decide) x
    simpa only [hconstant] using hl2 hb.continuous hs hb'
  · intro i g
    have hg₀ : Continuous (iteratedFDeriv ℝ 3 b) := hb.continuous_iteratedFDeriv (by norm_num)
    have hg : Continuous g := by dsimp only [g]; fun_prop
    have hsg : tsupport g ⊆ Metric.closedBall (0 : Space) R := by
      refine (closure_minimal ?_ Metric.isClosed_closedBall)
      intro x hx
      apply hs
      have hx' : x ∈ Function.support (iteratedFDeriv ℝ 3 b) := by
        intro he
        exact hx (by change iteratedFDeriv ℝ 3 b x _ = 0; rw [he]; rfl)
      exact support_iteratedFDeriv_subset 3 hx'
    have hbg (x : Space) : ‖g x‖ ≤ 8 ^ (6 : ℕ) * C * D := by
      have hunit : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      simpa only [g, hunit, Finset.prod_const_one, mul_one] using
        ((iteratedFDeriv ℝ 3 b x).le_opNorm (fun _ ↦ EuclideanSpace.single i (1 : ℝ))).trans
          (by simpa only [hunit, Finset.prod_const_one, mul_one] using hbound 3 le_rfl x)
    simpa only [hconstant] using hl2 hg hsg hbg

private theorem schwartz_norm_toLp_two_eq_sqrt (b : 𝓢(Space, ℂ)) :
    ‖b.toLp 2‖ = Real.sqrt (∫ x : Space, ‖b x‖ ^ 2) := by
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

/-- The first absolute moment of the inverse Fourier kernel of the localized symbol
is bounded by a cutoff-dependent constant times the order seminorm bound and
`2^(m*(d-1))`. Only derivatives of the symbol through order three enter the bound.
A ball cutoff at scale one gives the fixed low-frequency estimate. -/
theorem first_moment_fourierInv_dyadic_symbol_le {χ : Space → ℂ} {R : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (houter : tsupport χ ⊆ Metric.closedBall (0 : Space) R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A : Space → ℂ}, ContDiff ℝ ∞ A →
      ∀ {d C : ℝ}, -2 ≤ d → d ≤ 0 → 0 ≤ C →
      (∀ j : ℕ, j ≤ 3 → ∀ y : Space, ‖iteratedFDeriv ℝ j A y‖ ≤
        C * Real.sqrt (1 + ‖y‖ ^ 2) ^ (d - (j : ℝ))) →
      ∀ {m : ℝ}, (m = 0 ∨ ∀ x ∈ tsupport χ, 1 / 8 ≤ ‖x‖) →
      let B := fun ξ : Space ↦ A ξ * χ ((2 : ℝ) ^ (-m) • ξ)
      Integrable (fun x : Space ↦ ‖x‖ * ‖𝓕⁻ B x‖) ∧
      (∫ x : Space, ‖x‖ * ‖𝓕⁻ B x‖) ≤ K * C * (2 : ℝ) ^ (m * (d - 1)) := by
  obtain ⟨L, hL, hL2⟩ := dyadic_rescaled_symbol_l2_bounds hχ houter
  let J : ℝ := 27 * Real.sqrt (∫ x : Space, ((1 + ‖x‖) ^ (4 : ℕ))⁻¹)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨J * (4 * L), by positivity, ?_⟩
  intro A hA d C hd₁ hd₂ hC horder m hinner B
  let f := dyadicRescaledSymbol A χ m d
  have hfc : HasCompactSupport f := (isCompact_closedBall (0 : Space) R).of_isClosed_subset
    isClosed_closure ((tsupport_dyadicRescaledSymbol_subset A χ m d).trans houter)
  let b : 𝓢(Space, ℂ) := hfc.toSchwartzMap (contDiff_dyadicRescaledSymbol hA hχ m d)
  have hb : (b : Space → ℂ) = f := rfl
  obtain ⟨h0, h3⟩ := hL2 (hA.of_le (by simp)) hd₁ hd₂ hC horder hinner
  have hb0 : ‖b.toLp 2‖ ≤ L * C := by
    rw [schwartz_norm_toLp_two_eq_sqrt, hb]
    exact h0.2
  have hb3 (i : Fin 3) :
      ‖(∂^{fun _ : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)} b).toLp 2‖ ≤ L * C := by
    rw [schwartz_norm_toLp_two_eq_sqrt]
    simp_rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, hb]
    exact (h3 i).2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦ hb3 i)
  have hmoment := schwartz_first_moment_le_fourier_derivatives (𝓕⁻ b)
  rw [FourierTransform.fourier_fourierInv_eq] at hmoment
  have hbound : (∫ x : Space, ‖x‖ * ‖𝓕⁻ (b : Space → ℂ) x‖) ≤ J * (4 * L * C) := by
    rw [← SchwartzMap.fourierInv_coe]
    refine hmoment.trans (mul_le_mul_of_nonneg_left ((add_le_add hb0 hsum).trans_eq ?_) hJ)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hrescale : (fun ξ : Space ↦ (2 : ℝ) ^ (m * d) • b ((2 : ℝ) ^ (-m) • ξ)) =
      fun ξ : Space ↦ A ξ * χ ((2 : ℝ) ^ (-m) • ξ) := by
    funext ξ
    rw [hb]
    dsimp only [f, dyadicRescaledSymbol]
    have hdilation : (2 : ℝ) ^ m * (2 : ℝ) ^ (-m) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    have hamplitude : (2 : ℝ) ^ (m * d) * (2 : ℝ) ^ (-m * d) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show m * d + -m * d = 0 by ring, Real.rpow_zero]
    rw [smul_mul_assoc, smul_smul, smul_smul, hdilation, hamplitude, one_smul, one_smul]
  constructor
  · have hχc : HasCompactSupport χ :=
      (isCompact_closedBall (0 : Space) R).of_isClosed_subset isClosed_closure houter
    have hscaled : HasCompactSupport (fun ξ : Space ↦ χ ((2 : ℝ) ^ (-m) • ξ)) :=
      hχc.comp_smul (by positivity : (2 : ℝ) ^ (-m) ≠ 0)
    have hB : ContDiff ℝ ∞ B := hA.mul (hχ.comp (contDiff_id.const_smul _))
    let Bₛ : 𝓢(Space, ℂ) := hscaled.mul_left.toSchwartzMap hB
    have hBₛ : (Bₛ : Space → ℂ) = B := rfl
    change Integrable (fun x : Space ↦ ‖x‖ * ‖𝓕⁻ B x‖)
    rw [← hBₛ, ← SchwartzMap.fourierInv_coe]
    refine ((𝓕⁻ Bₛ).integrable_pow_mul (volume : Measure Space) 1).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change ‖x‖ ^ (1 : ℕ) * ‖(𝓕⁻ Bₛ) x‖ = ‖x‖ * ‖(𝓕⁻ Bₛ) x‖
    rw [pow_one]
  · rw [show B = _ from hrescale.symm, first_moment_fourierInv_dyadic]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)

/-- The near-block localized kernels have first absolute moments of order
`2^(m*(d-1))`. The two lowest blocks use a single fixed ball cutoff.
All higher blocks use the same cutoff on the annulus from one eighth to four. -/
theorem first_moment_fourierInv_near_block_le {χ χ₀ : Space → ℂ} {R₀ : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ContDiff ℝ ∞ χ₀)
    (hinner : ∀ x ∈ tsupport χ, 1 / 8 ≤ ‖x‖)
    (houter : tsupport χ ⊆ Metric.closedBall (0 : Space) 4)
    (houter₀ : tsupport χ₀ ⊆ Metric.closedBall (0 : Space) R₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A : Space → ℂ}, ContDiff ℝ ∞ A →
      ∀ {d C : ℝ}, -2 ≤ d → d ≤ 0 → 0 ≤ C →
      (∀ j : ℕ, j ≤ 3 → ∀ y : Space, ‖iteratedFDeriv ℝ j A y‖ ≤
        C * Real.sqrt (1 + ‖y‖ ^ 2) ^ (d - (j : ℝ))) →
      ∀ m : ℕ,
        let B := if m ≤ 1 then fun ξ : Space ↦ A ξ * χ₀ ξ
          else fun ξ : Space ↦ A ξ * χ ((2 : ℝ) ^ (-(m : ℝ)) • ξ)
        Integrable (fun x : Space ↦ ‖x‖ * ‖𝓕⁻ B x‖) ∧
        (∫ x : Space, ‖x‖ * ‖𝓕⁻ B x‖) ≤ K * C * (2 : ℝ) ^ ((m : ℝ) * (d - 1)) := by
  obtain ⟨K, hK, hhigh⟩ := first_moment_fourierInv_dyadic_symbol_le hχ houter
  obtain ⟨K₀, hK₀, hlow⟩ := first_moment_fourierInv_dyadic_symbol_le hχ₀ houter₀
  refine ⟨max K (8 * K₀), hK.trans (le_max_left _ _), ?_⟩
  intro A hA d C hd₁ hd₂ hC horder m
  dsimp only
  split_ifs with hm
  · have hfixed := hlow hA hd₁ hd₂ hC horder (m := 0) (Or.inl rfl)
    simp only [neg_zero, Real.rpow_zero, one_smul, zero_mul, mul_one] at hfixed
    refine ⟨hfixed.1, hfixed.2.trans ?_⟩
    have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    have hpow : (8 : ℝ)⁻¹ ≤ (2 : ℝ) ^ ((m : ℝ) * (d - 1)) := by
      calc
        _ = (2 : ℝ) ^ (-3 : ℝ) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          calc
            -3 ≤ (m : ℝ) * (-3) := by linarith only [hm']
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hd₁]) (Nat.cast_nonneg m))
    calc
      K₀ * C = (8 * K₀) * C * (8 : ℝ)⁻¹ := by ring
      _ ≤ max K (8 * K₀) * C * (2 : ℝ) ^ ((m : ℝ) * (d - 1)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hC) hpow
          (by norm_num) (mul_nonneg (hK.trans (le_max_left _ _)) hC)
  · obtain ⟨hint, hmom⟩ := hhigh hA hd₁ hd₂ hC horder (m := m) (Or.inr hinner)
    exact ⟨hint, hmom.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hC) (by positivity))⟩

end NLW
