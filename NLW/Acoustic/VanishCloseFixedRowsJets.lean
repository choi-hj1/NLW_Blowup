module

public import NLW.Acoustic.VanishCloseFixedRowsLimit

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fields with eight bounded position derivatives

Appendix B.4. Position derivatives through order eight control the Fourier coefficients of a symbol.
They are estimated here for sums, products and compositions, and for the root `⟨A d, d⟩ ^ (1 / 2)`
of a metric in a direction `d`.

* `FixedRowsJets`: the bounds, with their elementary calculus.
* `exists_fixedRows_comp_jets`: composition with a smooth function.
* `fixedRowsRoot`: the root of the metric, and `exists_fixedRowsRoot_jets` its bounds.
* `exists_fixedRowsRoot_sub_jets`: it depends on the metric and on the direction in a Lipschitz way.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- Eight continuous derivatives with the bound `L`. -/
structure FixedRowsJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ) (f : Space → F) :
    Prop where
  smooth : ContDiff ℝ 8 f
  bound : ∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ L

namespace FixedRowsJets

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {L M : ℝ} {f g : Space → F}

theorem norm_le (hf : FixedRowsJets L f) (y : Space) : ‖f y‖ ≤ L := by
  have h := hf.bound 0 (by norm_num) y
  rwa [norm_iteratedFDeriv_zero] at h

theorem nonneg (hf : FixedRowsJets L f) : 0 ≤ L := (norm_nonneg _).trans (hf.norm_le 0)

theorem mono (hf : FixedRowsJets L f) (h : L ≤ M) : FixedRowsJets M f :=
  ⟨hf.smooth, fun n hn y ↦ (hf.bound n hn y).trans h⟩

theorem const (c : F) : FixedRowsJets ‖c‖ fun _ ↦ c :=
  ⟨contDiff_const, fun n _ y ↦ fixedRows_jet_const c y n⟩

theorem sub (hf : FixedRowsJets L f) (hg : FixedRowsJets M g) :
    FixedRowsJets (L + M) fun y ↦ f y - g y :=
  ⟨hf.smooth.sub hg.smooth, fun n hn y ↦ fixedRows_jet_sub hf.smooth hg.smooth hn (hf.bound n hn y)
    (hg.bound n hn y)⟩

theorem neg (hf : FixedRowsJets L f) : FixedRowsJets L fun y ↦ -f y := by
  refine ⟨hf.smooth.neg, fun n hn y ↦ ?_⟩
  have e : iteratedFDeriv ℝ n (fun y ↦ -f y) y = -iteratedFDeriv ℝ n f y := iteratedFDeriv_neg_apply
  rw [e, norm_neg]
  exact hf.bound n hn y

theorem add (hf : FixedRowsJets L f) (hg : FixedRowsJets M g) :
    FixedRowsJets (L + M) fun y ↦ f y + g y := by
  simpa only [sub_neg_eq_add] using hf.sub hg.neg

/-- A linear map applied to a field. -/
theorem clm (hf : FixedRowsJets L f) (ℓ : F →L[ℝ] G) {c : ℝ} (hℓ : ‖ℓ‖ ≤ c) :
    FixedRowsJets (c * L) fun y ↦ ℓ (f y) := by
  refine ⟨ℓ.contDiff.comp hf.smooth, fun n hn y ↦ ?_⟩
  refine (ℓ.norm_iteratedFDeriv_comp_left hf.smooth.contDiffAt (by exact_mod_cast hn)).trans ?_
  exact mul_le_mul hℓ (hf.bound n hn y) (norm_nonneg _) ((norm_nonneg _).trans hℓ)

theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : Space → A}
    (hf : FixedRowsJets L f) (hg : FixedRowsJets M g) :
    FixedRowsJets (2 ^ 8 * L * M) fun y ↦ f y * g y := by
  have hL := hf.nonneg
  have hM := hg.nonneg
  refine ⟨hf.smooth.mul hg.smooth, fun n hn y ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth y (by exact_mod_cast hn)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * L * M := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound i (by omega) y) (by positivity))
        (hg.bound (n - i) (by omega) y) (norm_nonneg _) (by positivity)
    _ = 2 ^ n * L * M := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose n
    _ ≤ _ := by
      have : (2 : ℝ) ^ n ≤ 2 ^ 8 := pow_le_pow_right₀ one_le_two hn
      gcongr

theorem prodMk {g : Space → G} (hf : FixedRowsJets L f) (hg : FixedRowsJets M g) :
    FixedRowsJets (max L M) fun y ↦ (f y, g y) := by
  refine ⟨hf.smooth.prodMk hg.smooth, fun n hn y ↦ ?_⟩
  have hn' : (n : ℕ∞ω) ≤ 8 := by exact_mod_cast hn
  rw [iteratedFDeriv_prodMk hf.smooth.contDiffAt hg.smooth.contDiffAt hn',
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hf.bound n hn y) (hg.bound n hn y)

end FixedRowsJets

/-- Composition with a smooth function: the bound depends on the function and on the bound of the field
only. -/
theorem exists_fixedRows_comp_jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Θ : E → F} (hΘ : ContDiff ℝ ∞ Θ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space → E, FixedRowsJets L f → FixedRowsJets C fun y ↦ Θ (f y) := by
  let L' := max L 1
  have hL' : 1 ≤ L' := le_max_right _ _
  have hbd (n : ℕ) : ∃ M, ∀ x ∈ closedBall (0 : E) L', ‖iteratedFDeriv ℝ n Θ x‖ ≤ M :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hΘ.continuous_iteratedFDeriv (by simp)).continuousOn
  choose M hM using hbd
  let M' := ∑ n ∈ Finset.range 9, |M n|
  have hM₀ : 0 ≤ M' := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨(Nat.factorial 8 : ℕ) * M' * L' ^ 8, by positivity, fun f hf ↦
    ⟨(hΘ.of_le (by simp)).comp hf.smooth, fun n hn y ↦ ?_⟩⟩
  have hn' : (n : ℕ∞ω) ≤ 8 := by exact_mod_cast hn
  refine (norm_iteratedFDeriv_comp_le (hΘ.of_le (by simp)) hf.smooth hn' y (C := M') (D := L')
    (fun i hi ↦ ?_) (fun i hi₁ hi ↦ ?_)).trans ?_
  · exact ((hM i _ (mem_closedBall_zero_iff.mpr ((hf.norm_le y).trans (le_max_left _ _)))).trans
      (le_abs_self _)).trans (Finset.single_le_sum (f := fun n ↦ |M n|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega)))
  · exact ((hf.bound i (hi.trans hn) y).trans (le_max_left _ _)).trans (le_self_pow₀ hL' (by omega))
  · refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hM₀) (pow_le_pow_right₀ hL' hn) (by positivity)
      (by positivity)
    exact_mod_cast Nat.factorial_le hn

section Root

/-- The root `⟨A d, d⟩ ^ (1 / 2)` of a field of matrices in the direction `d`, with the correction for
directions in the open unit ball. -/
@[expose] def fixedRowsRoot (κ : ℝ) (A : Space → Space →L[ℝ] Space) (d y : Space) : ℝ :=
  Real.sqrt (fixedRowsFloor κ (vanishCloseQuad (A y) d))

/-- The quadratic form as a linear function of the matrix. -/
private def fixedRowsQuadCLM (d : Space) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (innerSL ℝ d).comp (ContinuousLinearMap.apply ℝ Space d)

private theorem fixedRowsQuadCLM_apply (d : Space) (T : Space →L[ℝ] Space) :
    fixedRowsQuadCLM d T = ⟪T d, d⟫_ℝ := by
  rw [real_inner_comm, fixedRowsQuadCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply]

private theorem vanishCloseQuad_eq_clm (d : Space) (T : Space →L[ℝ] Space) :
    vanishCloseQuad T d = fixedRowsQuadCLM d T + (1 - ‖d‖ ^ 2) := by
  rw [vanishCloseQuad, fixedRowsQuadCLM_apply]

private theorem norm_fixedRowsQuadCLM_sub_le {d e : Space} (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    ‖fixedRowsQuadCLM d - fixedRowsQuadCLM e‖ ≤ 2 * ‖d - e‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ ?_
  have h : (fixedRowsQuadCLM d - fixedRowsQuadCLM e) T = ⟪T (d - e), d⟫_ℝ + ⟪T e, d - e⟫_ℝ := by
    rw [sub_apply, fixedRowsQuadCLM_apply, fixedRowsQuadCLM_apply, map_sub, inner_sub_left,
      inner_sub_right]
    ring
  have hT := norm_nonneg T
  have hn := norm_nonneg (d - e)
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  calc
    _ ≤ ‖T‖ * ‖d - e‖ * 1 + ‖T‖ * 1 * ‖d - e‖ := add_le_add
      (mul_le_mul (T.le_opNorm _) hd (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left he hT)) hn)
    _ = _ := by ring

private theorem norm_fixedRowsQuadCLM_le {d : Space} (hd : ‖d‖ ≤ 1) : ‖fixedRowsQuadCLM d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
  rw [fixedRowsQuadCLM_apply, one_mul]
  refine (norm_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖T‖ * 1 * 1 := mul_le_mul ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd
      (norm_nonneg _))) hd (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem abs_fixedRows_correction_le {d : Space} (hd : ‖d‖ ≤ 1) : ‖1 - ‖d‖ ^ 2‖ ≤ 1 := by
  have h₁ : ‖d‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hd
  rw [Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  exact sub_le_self _ (sq_nonneg _)

variable {κ L : ℝ} {A A' : Space → Space →L[ℝ] Space} {d e : Space}

/-- The quadratic form of a field of matrices. -/
theorem FixedRowsJets.quad (hA : FixedRowsJets L A) (hd : ‖d‖ ≤ 1) :
    FixedRowsJets (L + 1) fun y ↦ vanishCloseQuad (A y) d := by
  simp only [vanishCloseQuad_eq_clm]
  have h := (hA.clm (fixedRowsQuadCLM d) (norm_fixedRowsQuadCLM_le hd)).add
    (.const (1 - ‖d‖ ^ 2))
  exact h.mono (add_le_add (one_mul L).le (abs_fixedRows_correction_le hd))

/-- The difference of two quadratic forms. -/
theorem FixedRowsJets.quad_sub {ε : ℝ} (hA' : FixedRowsJets L A') (h : FixedRowsJets ε fun y ↦ A y - A' y)
    (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    FixedRowsJets (ε + (2 * L + 2) * ‖d - e‖) fun y ↦
      vanishCloseQuad (A y) d - vanishCloseQuad (A' y) e := by
  have h₁ := h.clm (fixedRowsQuadCLM d) (norm_fixedRowsQuadCLM_le hd)
  have h₂ := hA'.clm (fixedRowsQuadCLM d - fixedRowsQuadCLM e) (norm_fixedRowsQuadCLM_sub_le hd he)
  have h₃ : ‖‖e‖ ^ 2 - ‖d‖ ^ 2‖ ≤ 2 * ‖d - e‖ := by
    have h₄ : ‖e‖ ^ 2 - ‖d‖ ^ 2 = (‖e‖ - ‖d‖) * (‖e‖ + ‖d‖) := by ring
    rw [h₄, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ‖e‖ + ‖d‖), mul_comm]
    refine mul_le_mul (by linarith) ?_ (abs_nonneg _) zero_le_two
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le _ _
  have h₅ := ((h₁.add h₂).add (.const (‖e‖ ^ 2 - ‖d‖ ^ 2))).mono
    (M := ε + (2 * L + 2) * ‖d - e‖) (by linarith)
  have e₀ : (fun y ↦ vanishCloseQuad (A y) d - vanishCloseQuad (A' y) e) = fun y ↦
      fixedRowsQuadCLM d (A y - A' y) + (fixedRowsQuadCLM d - fixedRowsQuadCLM e) (A' y) +
        (‖e‖ ^ 2 - ‖d‖ ^ 2) := by
    funext y
    simp only [vanishCloseQuad_eq_clm, map_sub, sub_apply]
    ring
  rw [e₀]
  exact h₅

/-- A smooth function of the root of a metric has bounded position derivatives, uniformly over metrics
with a given bound. This is used for the powers of the root. -/
theorem exists_fixedRowsRoot_jets (hκ : 0 < κ) (L : ℝ) {Θ : ℝ → ℝ}
    (hΘ : ∀ t, 0 < t → ContDiffAt ℝ ∞ Θ t) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : Space → Space →L[ℝ] Space, FixedRowsJets L A → ∀ d : Space, ‖d‖ ≤ 1 →
        FixedRowsJets C fun y ↦ Θ (fixedRowsRoot κ A d y) := by
  have hs : ContDiff ℝ ∞ fun t ↦ Θ (Real.sqrt (fixedRowsFloor κ t)) := contDiff_iff_contDiffAt.mpr
    fun t ↦ (hΘ _ (Real.sqrt_pos.mpr (fixedRowsFloor_pos hκ t))).comp t
      ((contDiff_fixedRowsFloor κ).sqrt fun t ↦ (fixedRowsFloor_pos hκ t).ne').contDiffAt
  obtain ⟨C, hC, h⟩ := exists_fixedRows_comp_jets hs (L + 1)
  exact ⟨C, hC, fun A hA d hd ↦ h _ (hA.quad hd)⟩

/-- The root depends on the metric and on the direction in a Lipschitz way, with all position
derivatives. -/
theorem exists_fixedRowsRoot_sub_jets (hκ : 0 < κ) (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ A A' : Space → Space →L[ℝ] Space, FixedRowsJets L A → FixedRowsJets L A' → ∀ ε : ℝ,
      FixedRowsJets ε (fun y ↦ A y - A' y) → ∀ d e : Space, ‖d‖ ≤ 1 → ‖e‖ ≤ 1 →
        (∀ y, κ / 2 ≤ vanishCloseQuad (A y) d) → (∀ y, κ / 2 ≤ vanishCloseQuad (A' y) e) →
          FixedRowsJets (C * (ε + ‖d - e‖)) fun y ↦ fixedRowsRoot κ A d y - fixedRowsRoot κ A' e y := by
  have hr (t : ℝ) : 0 < Real.sqrt (fixedRowsFloor κ t) := Real.sqrt_pos.mpr (fixedRowsFloor_pos hκ t)
  have hr' : ContDiff ℝ ∞ fun t ↦ Real.sqrt (fixedRowsFloor κ t) :=
    (contDiff_fixedRowsFloor κ).sqrt fun t ↦ (fixedRowsFloor_pos hκ t).ne'
  have hs : ContDiff ℝ ∞ fun w : ℝ × ℝ ↦
      (Real.sqrt (fixedRowsFloor κ w.1) + Real.sqrt (fixedRowsFloor κ w.2))⁻¹ :=
    ((hr'.comp contDiff_fst).add (hr'.comp contDiff_snd)).inv
      fun w ↦ (add_pos (hr w.1) (hr w.2)).ne'
  obtain ⟨C, hC, h⟩ := exists_fixedRows_comp_jets hs (L + 1)
  refine ⟨2 ^ 8 * (2 * |L| + 2) * C, by positivity, fun A A' hA hA' ε hAA d e hd he hAd hAe ↦ ?_⟩
  have h₁ := hA'.quad_sub hAA hd he
  have h₂ := h _ (((hA.quad hd).prodMk (hA'.quad he)).mono (max_self _).le)
  have hε := hAA.nonneg
  have hn := norm_nonneg (d - e)
  have e₀ : (fun y ↦ fixedRowsRoot κ A d y - fixedRowsRoot κ A' e y) = fun y ↦
      (vanishCloseQuad (A y) d - vanishCloseQuad (A' y) e) *
        (Real.sqrt (fixedRowsFloor κ (vanishCloseQuad (A y) d)) +
          Real.sqrt (fixedRowsFloor κ (vanishCloseQuad (A' y) e)))⁻¹ := by
    funext y
    have h₃ := hr (vanishCloseQuad (A y) d)
    have h₄ := hr (vanishCloseQuad (A' y) e)
    have h₅ := Real.sq_sqrt (fixedRowsFloor_pos hκ (vanishCloseQuad (A y) d)).le
    have h₆ := Real.sq_sqrt (fixedRowsFloor_pos hκ (vanishCloseQuad (A' y) e)).le
    have h₇ := fixedRowsFloor_eq hκ (hAd y)
    have h₈ := fixedRowsFloor_eq hκ (hAe y)
    rw [← div_eq_mul_inv, eq_div_iff (add_pos h₃ h₄).ne', fixedRowsRoot, fixedRowsRoot]
    linear_combination h₅ - h₆ + h₇ - h₈
  rw [e₀]
  refine (h₁.mul h₂).mono ?_
  have h₉ : ε + (2 * L + 2) * ‖d - e‖ ≤ (2 * |L| + 2) * (ε + ‖d - e‖) := by
    have := le_abs_self L
    have := abs_nonneg L
    nlinarith [mul_nonneg this hε, mul_le_mul_of_nonneg_right (le_abs_self L) hn]
  calc
    _ ≤ 2 ^ 8 * ((2 * |L| + 2) * (ε + ‖d - e‖)) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₉ (by positivity)) hC
    _ = _ := by ring

end Root

end NLW
