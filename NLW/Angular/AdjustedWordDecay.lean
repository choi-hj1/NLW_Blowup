module

public import NLW.Angular.AdjustedEquation
public import NLW.Angular.HigherDecay
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.AdjustedDecay
import NLW.Angular.AdjustedHigher
import NLW.Angular.TimeWordDecay
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-! # Rapid time decay and the forced equation for the adjusted spherical heat solution -/

public section

open Function Set
open scoped ContDiff

namespace NLW

private theorem exists_uniform_word_majorant (L : ℕ) (A : List (Fin 3 × Fin 3) → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : List (Fin 3 × Fin 3), w.length ≤ L → A w ≤ B := by
  let ι := Σ k : Fin (L + 1), Fin k.val → Fin 3 × Fin 3
  let values : ι → ℝ := fun q ↦ A (List.ofFn q.2)
  obtain ⟨B, hB⟩ := (Set.finite_range values).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun w hw ↦ ?_⟩
  let q : ι := ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩
  have hq : values q = A w := by
    change A (List.ofFn w.get) = A w
    rw [List.ofFn_get]
  have hA : A w ≤ B := hB ⟨q, hq⟩
  exact hA.trans (le_max_right _ _)

/-- A smooth datum has a uniform bound for all scaled angular words of a fixed
maximum length on the unit sphere. -/
theorem exists_uniform_abs_scaledAngularWord_le_on_sphere {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (J : ℝ) (L : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : List (Fin 3 × Fin 3), w.length ≤ L → ∀ y : UnitSphere,
      |scaledAngularWord J w F (y : Space)| ≤ B := by
  have hword (w : List (Fin 3 × Fin 3)) :
      ∃ B : ℝ, ∀ y : UnitSphere, |scaledAngularWord J w F (y : Space)| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Space) 1).bddAbove_image
      (contDiff_scaledAngularWord J w hF).continuous.abs.continuousOn
    exact ⟨B, fun y ↦ hB (mem_image_of_mem _ y.property)⟩
  choose A hA using hword
  obtain ⟨B, hB, hbound⟩ := exists_uniform_word_majorant L A
  exact ⟨B, hB, fun w hw y ↦ (hA w y).trans (hbound w hw)⟩

/-- A smooth real source with rapid joint jets gives rapid decay of every time
derivative of every scaled word of the adjusted spherical heat solution on scale
`D₁²`. The estimate includes the initial time, with derivatives taken within
the closed forward half-line. -/
theorem HasRapidTimeJets.exists_abs_iteratedDerivWithin_scaledSphereWord_angularHeatAdjusted_le
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ} {J D₁ a : ℝ}
    (h : HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hJ : 1 ≤ J) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 1 ≤ D₁ ^ 2)
    (hext : ∀ z : UnitSphere, Uₐ (z : Space) =
      angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z)
    (m j : ℕ) (w : List (Fin 3 × Fin 3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |iteratedDerivWithin m
        (fun s ↦ scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ s) y) (Ici a) t| ≤
        M * ((1 + t / (D₁ ^ 2)) ^ j)⁻¹ := by
  have hJ₀ := zero_lt_one.trans_le hJ
  have hdec : HasScaledSphereSourceDecay J a 1 f := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      h.hasScaledSphereSourceDecay hJ₀ ha zero_lt_one Complex.reCLM
  obtain ⟨A, hA, hsource⟩ := h.exists_uniform_iteratedDerivWithin_scaledSphereWord_le
    hf hJ₀ ha zero_lt_one m (w.length + 2 * (m + 1)) (j + 2)
  obtain ⟨B, _, htarget⟩ := exists_uniform_abs_scaledAngularWord_le_on_sphere
    hF J (w.length + 2 * (m + 1))
  let K := max A B
  have hK : 0 ≤ K := hA.trans (le_max_left _ _)
  have hsource' (k : ℕ) (hk : k ≤ m) (v : List (Fin 3 × Fin 3))
      (hv : v.length ≤ w.length + 2 * (m + 1)) (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |iteratedDerivWithin k
        (fun s ↦ scaledSphereWord J v (fun z ↦ f s (z : Space)) y) (Ici a) t| ≤
        K * ((1 + t) ^ (j + 2))⁻¹ := by
    have ht₀ := ha.trans ht
    simpa only [div_one] using (hsource k hk v hv t ht y).trans
      (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
  have htarget' (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 2 * (m + 1))
      (y : UnitSphere) : |scaledAngularWord J v F (y : Space)| ≤ K :=
    (htarget v hv y).trans (le_max_right _ _)
  cases m with
  | zero =>
    obtain ⟨C, hC, hbound⟩ := exists_angularHeatAdjusted_word_decay j
    refine ⟨C * (D₁ ^ 2) * K, mul_nonneg (mul_nonneg hC (sq_nonneg _)) hK, ?_⟩
    intro t ht y
    rw [iteratedDerivWithin_zero]
    refine (hbound hf hF hUₐ hJ₀ ha ha₁ hb hK hdec hext w
      (fun z ↦ htarget' w (by omega) z) (fun v hv s hs z ↦ ?_) t ht y).1
    have hslice : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
    simpa only [iteratedDerivWithin_zero, scaledSphereWord_restrict J v hslice] using
      hsource' 0 le_rfl v (by omega) s hs z
  | succ n =>
    obtain ⟨C, hC, hbound⟩ :=
      exists_abs_iteratedDerivWithin_succ_scaledSphereWord_angularHeatAdjusted_le n j
    exact ⟨C * K, mul_nonneg hC hK, fun t ht y ↦
      hbound hf hF hUₐ hJ₀ ha ha₁ hb hdec hext w
        (fun v hv z ↦ htarget' v (by omega) z)
        (fun k hk v hv s hs z ↦ hsource' k hk v (by omega) s hs z) t ht y⟩

/-- The adjusted spherical heat solution of a smooth source with rapid joint
jets solves the forced heat equation with its intrinsic spherical Laplacian,
including the right derivative at the initial time. -/
theorem HasRapidTimeJets.hasDerivWithinAt_angularHeatAdjusted_eq_sphereLaplacian
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ} {J D₁ a t : ℝ}
    (h : HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (ht : a ≤ t) (y : UnitSphere) :
    HasDerivWithinAt (fun s ↦ angularHeatAdjusted J D₁ a f F Uₐ s y)
      (f t (y : Space) + (1 / (2 * J)) ^ 2 *
        sphereLaplacian (angularHeatAdjusted J D₁ a f F Uₐ t) y) (Ici a) t := by
  have hdec : HasScaledSphereSourceDecay 1 a 1 f := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      h.hasScaledSphereSourceDecay zero_lt_one ha zero_lt_one Complex.reCLM
  choose A _ hA using hdec.exists_heatSourceDecay hf zero_lt_one ha zero_lt_one hb
  obtain ⟨K, hK, hmajorant⟩ := exists_uniform_word_majorant 2 A
  have hword (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ 2) :
      HasHeatSourceDecay K a (D₁ ^ 2) (fun s ↦ scaledAngularWord 1 w (f s)) := by
    intro s hs z
    have hle := mul_le_mul_of_nonneg_right (hmajorant w hw)
      (by positivity : 0 ≤ ((1 + s / (D₁ ^ 2)) ^ 2)⁻¹)
    exact ⟨(hA w s hs z).1.trans hle, (hA w s hs z).2.trans hle⟩
  refine NLW.hasDerivWithinAt_angularHeatAdjusted_eq_sphereLaplacian hf hF hUₐ hK ha hb ht
    (hword [] (by decide)) (fun i j ↦ ?_) (fun i j ↦ ?_) y
  · simpa only [scaledAngularWord, inv_one, one_mul] using hword [(i, j)] (Nat.le_succ 1)
  · simpa only [scaledAngularWord, inv_one, one_mul] using hword [(i, j), (i, j)] le_rfl

end NLW
