module

public import NLW.Scalar.AnnularGapSequence
public import NLW.Scalar.LevelGapSymbolCurves

import NLW.Scalar.OscillatorThresholdSchedule
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative positivity of a frozen Hill form at a level transition -/

public section

noncomputable section

open Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem frozen_normalized_quadratic_change (R D : Mat) (n v d : ℝ)
    (x : Fin 2 → ℝ) :
    let Q := fun u ↦ x ⬝ᵥ ((D + (scaledHillGenerator n u)ᵀ * R +
      R * scaledHillGenerator n u) *ᵥ x)
    Q (v + d) - Q v =
      -(d / n) * ((R 0 1 + R 1 0) * (x 0) ^ 2 +
        2 * R 1 1 * (x 0 * x 1)) := by
  simp only [scaledHillGenerator, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.add_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
  ring

private theorem abs_frozen_normalized_quadratic_change_le {R D : Mat} {n v d C : ℝ}
    (hC : 0 ≤ C) (hR : ∀ i j, |R i j| ≤ C) (x : Fin 2 → ℝ) :
    let Q := fun u ↦ x ⬝ᵥ ((D + (scaledHillGenerator n u)ᵀ * R +
      R * scaledHillGenerator n u) *ᵥ x)
    |Q (v + d) - Q v| ≤ |d / n| * (3 * C * ‖toLp 2 x‖ ^ 2) := by
  dsimp only
  rw [frozen_normalized_quadratic_change, abs_mul, abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h01 := (abs_add_le (R 0 1) (R 1 0)).trans (add_le_add (hR 0 1) (hR 1 0))
  have hx : 2 * |x 0 * x 1| ≤ x 0 ^ 2 + x 1 ^ 2 := by
    calc
      2 * |x 0 * x 1| = 2 * |x 0| * |x 1| := by rw [abs_mul, mul_assoc]
      _ ≤ |x 0| ^ 2 + |x 1| ^ 2 := two_mul_le_add_sq (|x 0|) (|x 1|)
      _ = _ := by rw [sq_abs, sq_abs]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  calc
    _ ≤ |(R 0 1 + R 1 0) * (x 0) ^ 2| + |2 * R 1 1 * (x 0 * x 1)| :=
      abs_add_le _ _
    _ ≤ (C + C) * (x 0) ^ 2 + (2 * C) * |x 0 * x 1| := by
      rw [abs_mul (R 0 1 + R 1 0), abs_of_nonneg (sq_nonneg (x 0)),
        abs_mul (2 * R 1 1), abs_mul (2 : ℝ), abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_right h01 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hR 1 1) zero_le_two) (abs_nonneg _))
    _ = C * (2 * (x 0) ^ 2 + 2 * |x 0 * x 1|) := by ring
    _ ≤ C * (2 * (x 0) ^ 2 + (x 0 ^ 2 + x 1 ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hx) hC
    _ ≤ 3 * C * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith only [mul_nonneg hC (sq_nonneg (x 0)), mul_nonneg hC (sq_nonneg (x 1))]

private theorem abs_frequency_square_div_le {k n w : ℝ}
    (hw : 0 < w) (hn : 4 * w < n) (hk : |k - n| ≤ 2 * w) :
    |(k ^ 2 - n ^ 2) / n| ≤ 3 * |k - n| := by
  have hn₀ : 0 < n := by linarith only [hw, hn]
  have hk' := abs_le.mp hk
  have hkn : 0 ≤ k + n := by linarith only [hk'.1, hw, hn]
  have hsum : k + n ≤ 3 * n := by linarith only [hk'.2, hw, hn]
  rw [show k ^ 2 - n ^ 2 = (k - n) * (k + n) by ring,
    mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg hkn hn₀.le), mul_comm 3]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hn₀).2 hsum) (abs_nonneg _)

/-- A uniform entry bound and the normalized spectral margin at the center
give a fixed fractional window for the frozen form. In center-normalized
coordinates the generator perturbation has size at most three times the
frequency displacement. The rescaled frozen form has covariant derivative
at least twice the identity on the interval of twice the reduced width. -/
theorem frozen_annular_gap_covariant_lower_bound
    {V : ℝ → ℝ} {R : ℝ → Mat} {n w c C : ℝ}
    (hw : 0 < w) (hn : 4 * w < n) (hc : 0 < c) (hC : 0 ≤ C)
    (hR : Differentiable ℝ R) (hentry : ∀ θ i j, |R θ i j| ≤ C)
    (hgap : ∀ θ (x : Fin 2 → ℝ),
      let A := scaledHillGenerator n (V θ)
      c * w * ‖toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv R θ + Aᵀ * R θ + R θ * A) *ᵥ x)) :
    let r := min 1 (c / (36 * (C + 1))) * w
    let S := fun θ ↦ annularGapForm (annularGapMultiplier n (c * w / 2)) n (R θ)
    ∀ k, |k - n| ≤ 2 * r → ∀ θ (x : Fin 2 → ℝ),
      let A := annularHillGenerator k (V θ)
      2 * ‖toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv S θ + Aᵀ * S θ + S θ * A) *ᵥ x) := by
  intro r S k hk θ x A
  have hn₀ : 0 < n := by linarith only [hw, hn]
  have hrw : r ≤ w := by
    dsimp only [r]
    exact mul_le_of_le_one_left hw.le (min_le_left _ _)
  have hrC : 36 * (C + 1) * r ≤ c * w := by
    have hd : 0 < 36 * (C + 1) := by positivity
    have h := (mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (c / (36 * (C + 1)))) hd.le)
    rw [mul_div_cancel₀ _ hd.ne'] at h
    dsimp only [r]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hw.le
  have hr₀ : 0 ≤ r := by
    dsimp only [r]
    exact mul_nonneg (le_min zero_le_one (by positivity)) hw.le
  have hsize : 9 * C * |k - n| ≤ c * w / 2 := by
    have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ 9 * C by positivity)
    nlinarith only [hrC, hr₀, h]
  have hk' : |k - n| ≤ 2 * w := hk.trans (mul_le_mul_of_nonneg_left hrw zero_le_two)
  have hshift (y : Fin 2 → ℝ) :
      let B := scaledHillGenerator n (V θ + (k ^ 2 - n ^ 2))
      c * w / 2 * ‖toLp 2 y‖ ^ 2 ≤
        y ⬝ᵥ ((deriv R θ + Bᵀ * R θ + R θ * B) *ᵥ y) := by
    let Q := fun u ↦ y ⬝ᵥ ((deriv R θ + (scaledHillGenerator n u)ᵀ * R θ +
      R θ * scaledHillGenerator n u) *ᵥ y)
    have habs : |Q (V θ + (k ^ 2 - n ^ 2)) - Q (V θ)| ≤
        c * w / 2 * ‖toLp 2 y‖ ^ 2 := by
      exact (abs_frozen_normalized_quadratic_change_le hC (hentry θ) y).trans (calc
        _ ≤ (3 * |k - n|) * (3 * C * ‖toLp 2 y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (abs_frequency_square_div_le hw hn hk') (by positivity)
        _ = (9 * C * |k - n|) * ‖toLp 2 y‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsize (sq_nonneg _))
    have hlo := (abs_le.mp habs).1
    have hcenter : c * w * ‖toLp 2 y‖ ^ 2 ≤ Q (V θ) := hgap θ y
    change _ ≤ Q (V θ + (k ^ 2 - n ^ 2))
    linarith only [hlo, hcenter]
  have hA : annularHillGenerator n (V θ + (k ^ 2 - n ^ 2)) = A := by
    simp only [A, annularHillGenerator,
      show n ^ 2 + (V θ + (k ^ 2 - n ^ 2)) = k ^ 2 + V θ by ring]
  change 2 * ‖toLp 2 x‖ ^ 2 ≤
    x ⬝ᵥ ((deriv S θ + Aᵀ * S θ + S θ * A) *ᵥ x)
  rw [← hA, annular_gap_form_covariant_deriv hn₀.ne' (hR θ)]
  simp only [annularGapForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    gap_pullback_quadratic]
  let μ := (c * w / 2) * min 1 n⁻¹ ^ 2
  have hμ : 0 < μ := by
    dsimp only [μ]
    exact mul_pos (half_pos (mul_pos hc hw)) (pow_pos (lt_min zero_lt_one (inv_pos.mpr hn₀)) 2)
  have hscale : μ * ‖toLp 2 x‖ ^ 2 ≤
      (c * w / 2) * ‖toLp 2 (annularHillInvScale n *ᵥ x)‖ ^ 2 := by
    dsimp only [μ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (annular_hill_inv_scale_norm_sq_lower hn₀ le_rfl x)
      (half_pos (mul_pos hc hw)).le
  calc
    2 * ‖toLp 2 x‖ ^ 2 = (2 / μ) * (μ * ‖toLp 2 x‖ ^ 2) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hscale.trans (hshift (annularHillInvScale n *ᵥ x))) (by positivity)

/-- The positive matrix used by the annular square factor follows from the
covariant lower bound for an angle-only form. -/
theorem posDef_annularEnergyMatrix_of_frozen_covariant_bound
    {V : ℝ → ℝ} {S : ℝ → Mat} {k θ : ℝ}
    (hS : DifferentiableAt ℝ S θ) (hsym : ∀ t, (S t).IsSymm)
    (hgap : ∀ x : Fin 2 → ℝ,
      let A := annularHillGenerator k (V θ)
      2 * ‖toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv S θ + Aᵀ * S θ + S θ * A) *ᵥ x)) :
    (annularEnergyMatrix (S ∘ Prod.snd)
      (levelGapGenerator V) (0, 1) (k, θ)).PosDef := by
  have hd := hS.hasFDerivAt.comp (k, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (S ∘ Prod.snd) _ (k, θ) at hd
  rw [annularEnergyMatrix, hd.fderiv]
  exact posDef_annular_covariant_deriv_sub_one hS hsym hgap

/-- Freeze the normalized form of a prescribed spectral stage. The result
applies to the centers of any previously selected subsequence with the same
uniform normalized entry bound and margin. -/
theorem frozen_annular_gap_form_spec
    {V : ℝ → ℝ} {R : ℝ → Mat} {n w c C : ℝ}
    (hw : 0 < w) (hn : 4 * w < n) (hc : 0 < c) (hC : 0 ≤ C)
    (hR : ContDiff ℝ ∞ R) (hper : Function.Periodic R Real.pi)
    (hsym : ∀ θ, (R θ).IsSymm) (hentry : ∀ θ i j, |R θ i j| ≤ C)
    (hgap : ∀ θ (x : Fin 2 → ℝ),
      let A := scaledHillGenerator n (V θ)
      c * w * ‖toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv R θ + Aᵀ * R θ + R θ * A) *ᵥ x)) :
    let r := min 1 (c / (36 * (C + 1))) * w
    let S := fun θ ↦ annularGapForm (annularGapMultiplier n (c * w / 2)) n (R θ)
    0 < r ∧ r ≤ w ∧ 0 < n - r ∧
      ContDiff ℝ ∞ S ∧ Function.Periodic S Real.pi ∧ (∀ θ, (S θ).IsSymm) ∧
      ∀ k, |k - n| ≤ 2 * r → ∀ θ,
        (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef := by
  intro r S
  have hn₀ : 0 < n := (mul_pos (by norm_num) hw).trans hn
  have hr : 0 < r := mul_pos (lt_min zero_lt_one (by positivity)) hw
  have hrw : r ≤ w := mul_le_of_le_one_left hw.le (min_le_left _ _)
  have hS : ContDiff ℝ ∞ S := contDiffOn_univ.mp
    (contDiffOn_annularGapForm _ contDiffOn_const (fun _ _ ↦ hn₀.ne') hR.contDiffOn)
  have hSper : Function.Periodic S Real.pi := by
    intro θ
    dsimp only [S]
    rw [hper θ]
  have hSsym : ∀ θ, (S θ).IsSymm := fun θ ↦ isSymm_annularGapForm (hsym θ) _ _
  refine ⟨hr, hrw, by linarith only [hw, hn, hrw], hS, hSper, hSsym, ?_⟩
  intro k hk θ
  exact posDef_annularEnergyMatrix_of_frozen_covariant_bound
    (hS.differentiable (by simp) θ) hSsym
    (frozen_annular_gap_covariant_lower_bound hw hn hc hC
      (hR.differentiable (by simp)) hentry hgap k hk θ)

/-- Both the center and reduced width are converted to cycle frequency at the
cutoff. Every point of the closed transition lies in the closed half-width
plateau in angular frequency, including when the transition width is capped. -/
theorem abs_angular_frequency_sub_le_of_levelTransition
    {n r : ℕ → ℝ} {i : ℕ} {s : ℝ}
    (hs : s ∈ Icc
      (levelTransitionLo (fun j ↦ n j / (2 * Real.pi)) (fun j ↦ r j / (2 * Real.pi)) i)
      (levelTransitionHi (fun j ↦ n j / (2 * Real.pi)) (fun j ↦ r j / (2 * Real.pi)) i)) :
    |(2 * Real.pi) * s - n i| ≤ r i / 2 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hlo : n i / (2 * Real.pi) - r i / (2 * Real.pi) / 2 ≤ s :=
    (sub_le_sub_left (min_le_left _ _) _).trans hs.1
  have hhi : s ≤ n i / (2 * Real.pi) + r i / (2 * Real.pi) / 2 :=
    hs.2.trans (add_le_add_right (min_le_left _ _) _)
  have hl : (n i - r i / 2) / (2 * Real.pi) ≤ s := by
    rwa [sub_div, div_right_comm (r i) 2 (2 * Real.pi)]
  have hu : s ≤ (n i + r i / 2) / (2 * Real.pi) := by
    rwa [add_div, div_right_comm (r i) 2 (2 * Real.pi)]
  have hlow := (div_le_iff₀ hp).mp hl
  have hupp := (le_div_iff₀ hp).mp hu
  rw [mul_comm (2 * Real.pi) s, abs_le]
  exact ⟨by linarith only [hlow], by linarith only [hupp]⟩

/-- On a selected physical transition the frozen form supplies a positive
annular energy matrix at the angular radius used by the Hill generator. -/
theorem posDef_annularEnergyMatrix_on_levelTransition
    {V : ℝ → ℝ} {S : ℝ → Mat} {n r : ℕ → ℝ} {i : ℕ} {θ H : ℝ}
    {B : LevelMetric} {ξ : Space} (hr : 0 < r i)
    (hpos : ∀ k, |k - n i| ≤ 2 * r i → ∀ t,
      (annularEnergyMatrix (S ∘ Prod.snd)
        (levelGapGenerator V) (0, 1) (k, t)).PosDef)
    (hξ : Real.sqrt (levelMetricSq B (H • ξ)) ∈ Icc
      (levelTransitionLo (fun j ↦ n j / (2 * Real.pi)) (fun j ↦ r j / (2 * Real.pi)) i)
      (levelTransitionHi (fun j ↦ n j / (2 * Real.pi)) (fun j ↦ r j / (2 * Real.pi)) i)) :
    (annularEnergyMatrix (S ∘ Prod.snd)
      (levelGapGenerator V) (0, 1)
      (levelGapAngularRadius B H ξ, θ)).PosDef :=
  hpos _ ((abs_angular_frequency_sub_le_of_levelTransition hξ).trans
    (by linarith only [hr])) θ

/-- Freezing the normalized oscillator form at each certified center gives
smooth periodic annular forms on windows of a uniform fraction of the
spectral widths. The original angular centers and strip exponent are retained,
and the same selection of centers can be used for the physical cutoffs. -/
theorem exists_oscillator_levelGapFrozenForms :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ θ, HasDerivAt P (v θ) θ) → (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) →
        0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
        let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        let a := stripWidth (pulseExponent p) / η
        ContDiff ℝ ∞ V ∧ Function.Periodic V Real.pi ∧ 0 < a ∧
        ∃ (n w r : ℕ → ℝ) (S : ℕ → ℝ → Mat) (c₀ C α : ℝ),
          0 < c₀ ∧ 0 < C ∧ 0 < α ∧ α ≤ 1 ∧
          StrictMono n ∧ Filter.Tendsto n Filter.atTop Filter.atTop ∧
          (∀ j, 2 / 3 ≤ n (j + 1) - n j ∧ n (j + 1) / n j ≤ M₀) ∧
          ∀ j, 0 < w j ∧ 4 * w j < n j ∧
            r j = α * w j ∧ c₀ * Real.exp (-2 * a * n j) ≤ r j ∧
            r j ≤ C / n j ∧
            ContDiff ℝ ∞ (S j) ∧ Function.Periodic (S j) Real.pi ∧
            (∀ θ, (S j θ).IsSymm) ∧
            ∀ k, |k - n j| ≤ 2 * r j → ∀ θ,
              (annularEnergyMatrix (S j ∘ Prod.snd)
                (levelGapGenerator V) (0, 1) (k, θ)).PosDef := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hgaps⟩ := exists_oscillator_annular_gap_forms_with_sequence
  refine ⟨M₀, hM₀, p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V η a
  obtain ⟨_, _, hV, hVper, ha, _, n, w, R, c, C, hc, hC, hmono, _, htop, _,
    hspacing, _, hgap, hmixed, hforms⟩ := hgaps hp hpmin hP hv hP₀ hv₀ hleast
  obtain ⟨D, hD, hDnorm⟩ := hmixed 0 0
  let α := min 1 (c / (36 * (D + 1)))
  have hα : 0 < α := lt_min zero_lt_one (by positivity)
  have hα₁ : α ≤ 1 := min_le_left _ _
  let S := fun j θ ↦ annularGapForm (annularGapMultiplier (n j) (c * w j / 2))
    (n j) (R j (n j) θ)
  refine ⟨hV, hVper, ha, n, w, fun j ↦ α * w j, S, α * c, C, α,
    mul_pos hα hc, hC, hα, hα₁, hmono, htop, hspacing, ?_⟩
  intro j
  obtain ⟨hw, hwlo, hwhi, _, _, _, hj⟩ := hgap j
  have hn : 4 * w j < n j := sub_pos.mp (hforms j).1
  have hcenter : n j ∈ Icc (n j - 4 * w j) (n j + 4 * w j) :=
    ⟨by linarith only [hw], by linarith only [hw]⟩
  obtain ⟨hRper, hRs, hRsmooth, hcov⟩ := hj (n j) hcenter
  have hRc : ContDiff ℝ ∞ (R j (n j)) := by
    simpa only [iteratedDeriv_zero] using hRsmooth 0
  have hentry (θ : ℝ) (i l : Fin 2) : |R j (n j) θ i l| ≤ D := by
    rw [← Real.norm_eq_abs]
    apply (Matrix.norm_apply_le_norm _).trans
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hDnorm j (n j) hcenter θ
  have hlow := mul_le_mul_of_nonneg_left hwlo hα.le
  rw [← mul_assoc] at hlow
  obtain ⟨_, hrw, _, hS, hSper, hSsym, hpos⟩ :=
    frozen_annular_gap_form_spec hw hn hc hD.le hRc hRper hRs hentry hcov
  exact ⟨hw, hn, rfl, hlow, hrw.trans hwhi, hS, hSper, hSsym, hpos⟩

/-- The frozen positive neighborhood supplies all three smooth profiles for
physical Weyl quantization. The cycle-frequency transition is inside the
plateau, and the whole cutoff support lies strictly inside the neighborhood. -/
theorem levelGapFrozenProfiles_spec
    {V : ℝ → ℝ} {S : ℝ → Mat} {n r : ℕ → ℝ} {i : ℕ}
    (hr : 0 < r i) (hV : ContDiff ℝ ∞ V) (hS : ContDiff ℝ ∞ S)
    (hVp : Function.Periodic V Real.pi) (hSp : Function.Periodic S Real.pi)
    (hpos : ∀ k, |k - n i| ≤ 2 * r i → ∀ θ,
      (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef) :
    let χ := levelGapRadialCutoff (n i) (r i)
    (∀ k ∉ Icc (n i - r i) (n i + r i), χ k = 0) ∧
    (∀ s ∈ Icc
      (levelTransitionLo (fun j ↦ n j / (2 * Real.pi)) (fun j ↦ r j / (2 * Real.pi)) i)
      (levelTransitionHi (fun j ↦ n j / (2 * Real.pi)) (fun j ↦ r j / (2 * Real.pi)) i),
      χ ((2 * Real.pi) * s) = 1) ∧
    (∀ k, χ k ≠ 0 → ∀ θ,
      (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef) ∧
    ∀ j, ContDiff ℝ ∞ (levelGapProfiles V S χ j) := by
  intro χ
  let U := Ioo (n i - 2 * r i) (n i + 2 * r i)
  have hsupport : tsupport χ ⊆ Icc (n i - r i) (n i + r i) :=
    tsupport_levelGapRadialCutoff_subset hr
  have hsub : Icc (n i - r i) (n i + r i) ⊆ U := by
    intro k hk
    exact ⟨by linarith only [hk.1, hr], by linarith only [hk.2, hr]⟩
  have hUpos (k : ℝ) (hk : k ∈ U) (θ : ℝ) :
      (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef := by
    apply hpos k _ θ
    rw [abs_le]
    exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  refine ⟨fun k hk ↦ image_eq_zero_of_notMem_tsupport (fun ht ↦ hk (hsupport ht)),
    fun _ hs ↦ levelGapRadialCutoff_eq_one_on_levelTransition hr hs, ?_, ?_⟩
  · intro k hk θ
    exact hUpos k (hsub (hsupport (subset_tsupport χ hk))) θ
  · intro j
    exact (levelGapProfiles_spec isOpen_Ioo hV hS hVp hSp (contDiff_levelGapRadialCutoff _ _)
      (hsupport.trans hsub) hUpos j).1

/-- The angular width bound pays for the narrowed physical cutoff at the same
logarithmic activation threshold. Conversion to cycle frequency contributes
one factor of two pi to the reciprocal width. -/
theorem inv_cycle_levelGapFrozenWidth_le_of_threshold_log
    {a K r c ε H : ℝ} (hH : 0 < H) (hc : 0 < c) (hε : 0 ≤ ε)
    (hr : c * Real.exp (-2 * a * K) ≤ r)
    (hcenter : 2 * a * K ≤ ε * K ^ 16) (hlog : K ^ 16 ≤ Real.log H⁻¹) :
    (r / (2 * Real.pi))⁻¹ ≤ (2 * Real.pi * c⁻¹) * H ^ (-ε) := by
  have h := inv_width_le_rpow_of_threshold_log hH hc hε hr hcenter hlog
  calc
    (r / (2 * Real.pi))⁻¹ = (2 * Real.pi) * r⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ (2 * Real.pi) * (c⁻¹ * H ^ (-ε)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := (mul_assoc (2 * Real.pi) c⁻¹ (H ^ (-ε))).symm

end NLW
