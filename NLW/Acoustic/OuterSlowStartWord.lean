module

public import NLW.Acoustic.OuterExactQuietWords
public import NLW.Acoustic.OuterSlowGlue
public import NLW.Acoustic.OuterSlowMixedWord
import all NLW.Acoustic.OuterSlowMixedWord
import NLW.Angular.LowTransfer
import NLW.Angular.MixedLaplacian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rotation words of functions of the chart position

Section 3.3, the normal charts, and Section 4.5, for the proof of (4.34). On the sphere of radius `Q
≥ 1` the rotations divided by `Q` of a function which is read in a projection chart from a function
`φ` of the chart position are bounded by the derivatives of `φ`. The constant does not depend on `Q`
and on the chart.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)
local notation "Phys" => AcousticPhysicalSectionPoint

private theorem eq_or_cyclic (i j : Fin 3) : i = j ∨ j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- A word in all planes is a word in the three cyclic rotations, up to a factor of absolute value at most one. -/
theorem outerSlowStart_word_cyclic (Q : ℝ) (w : Word) : ∃ (c : ℝ) (r : List (Fin 3)), |c| ≤ 1 ∧
    r.length = w.length ∧ ∀ f : Space → ℝ,
      scaledAngularWord Q w f = fun x ↦ c * scaledAngularWord Q (outerSlowRotationPlanes r) f x := by
  induction w with
  | nil => exact ⟨1, [], abs_one.le, rfl, fun f ↦ funext fun x ↦ (one_mul _).symm⟩
  | cons ij w ih =>
    obtain ⟨i, j⟩ := ij
    obtain ⟨c, r, hc, hr, h⟩ := ih
    have hd (a b : Fin 3) (f : Space → ℝ) (x : Space) : angularDerivative a b (fun x ↦ c * f x) x =
        c * angularDerivative a b f x := by
      unfold angularDerivative
      have h₁ : fderiv ℝ (fun x ↦ c * f x) x = c • fderiv ℝ f x := congrFun (fderiv_const_smul_field (f := f) c) x
      rw [h₁]
      rfl
    rcases eq_or_cyclic i j with rfl | rfl | rfl
    · refine ⟨0, i :: r, by rw [abs_zero]; exact zero_le_one, by simp [hr], fun f ↦ funext fun x ↦ ?_⟩
      simp only [scaledAngularWord, angularDerivative, sub_self, map_zero, mul_zero, zero_mul]
    · refine ⟨c, i :: r, hc, by simp [hr], fun f ↦ funext fun x ↦ ?_⟩
      change Q⁻¹ * angularDerivative i (i + 1) (scaledAngularWord Q w f) x = c * (Q⁻¹ * angularDerivative i (i + 1)
        (scaledAngularWord Q (outerSlowRotationPlanes r) f) x)
      rw [h f, hd]
      ring
    · refine ⟨-c, j :: r, by rwa [abs_neg], by simp [hr], fun f ↦ funext fun x ↦ ?_⟩
      change Q⁻¹ * angularDerivative (j + 1) j (scaledAngularWord Q w f) x = -c * (Q⁻¹ * angularDerivative j (j + 1)
        (scaledAngularWord Q (outerSlowRotationPlanes r) f) x)
      have hs (g : Space → ℝ) : angularDerivative (j + 1) j g x = -angularDerivative j (j + 1) g x := by
        unfold angularDerivative
        rw [← map_neg, neg_sub]
      rw [h f, hd, hs]
      ring

/-- Rotation words at a point of the sphere depend on the values on the sphere near the point. -/
theorem outerSlowStart_word_congr {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {y : UnitSphere}
    (h : ∀ᶠ z : UnitSphere in 𝓝 y, f (z : Space) = g (z : Space)) (Q : ℝ) (w : Word) :
    scaledAngularWord Q w f y = scaledAngularWord Q w g y := by
  rw [← congrFun (scaledSphereWord_restrict Q w hf) y, ← congrFun (scaledSphereWord_restrict Q w hg) y]
  exact (scaledSphereWord_congr_nhds h Q w).self_of_nhds

/-- Functions which are smooth near a point have the germ of a smooth function. -/
private theorem exists_germ {φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ φ x) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ =ᶠ[𝓝 z] φ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  let χ : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun x ↦ χ x * φ x, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ Metric.ball z r
    · exact χ.contDiffAt.mul (hball x hx)
    · have h₁ : x ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        intro h₂
        have h₃ : dist x z ≤ r / 2 := h₂
        exact hx (Metric.mem_ball.mpr (by linarith))
      have h₂ : (fun x ↦ χ x * φ x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h₁] with x' hx'
        rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h₂
  · filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hx]
    exact one_mul _

/-- The rotations divided by `Q ≥ 1` of a smooth function `g`, which near the direction `y` on the sphere is read from a
function `φ` of the position in the projection chart about `p`, are bounded by the derivatives of `φ`, through any
order `n`. The constant depends on `n` only. -/
theorem exists_outerSlowStart_chart_word_le (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {p : UnitSphere} {Q b : ℝ}
    {φ : ℝ × ℝ → ℝ} {g : Space → ℝ} {y : UnitSphere}, 1 ≤ Q → 0 ≤ b → ContDiff ℝ ∞ g →
      (∀ᶠ z : UnitSphere in 𝓝 y, g (z : Space) = φ (frameProjection p (Q • (z : Space)))) →
      (∀ᶠ x in 𝓝 (frameProjection p (Q • (y : Space))), ContDiffAt ℝ ∞ φ x) →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j φ (frameProjection p (Q • (y : Space)))‖ ≤ b) →
        ∀ w : Word, w.length ≤ n → |scaledAngularWord Q w g y| ≤ C * b := by
  obtain ⟨C, hC, hword⟩ := exists_outerExactQuiet_word_le n 0
  refine ⟨C, hC, fun {p Q b φ g y} hQ hb hg hread hφ hjet w hw ↦ ?_⟩
  obtain ⟨ψ, hψ, hψe⟩ := exists_germ hφ
  let L : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let P : Space → ℝ × ℝ := fun x ↦ frameProjection p (Q • x)
  have hP : ContDiff ℝ ∞ P :=
    (contDiff_outerExactQuietPoint p Q 1 0).fst.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ fun x : Space ↦ ((0, ((0, 0), x)) : Phys))
  have hG : ContDiff ℝ ∞ fun x ↦ ψ (P x) := hψ.comp hP
  have hcoe : Continuous fun z : UnitSphere ↦ P z := hP.continuous.comp continuous_subtypeVal
  rw [outerSlowStart_word_congr hg hG (by
    filter_upwards [hread, hcoe.continuousAt.eventually hψe] with z h₁ h₂
    exact h₁.trans h₂.symm) Q w]
  obtain ⟨c, r, hc, hr, hcyc⟩ := outerSlowStart_word_cyclic Q w
  have h₁ := congrFun (hcyc fun x ↦ ψ (P x)) y
  rw [h₁, abs_mul]
  have hG' : ContDiff ℝ ∞ fun q : ℝ × Space ↦ ψ (P q.2) := hG.comp contDiff_snd
  have h₂ := rotation_word (J := Q) hG' r ((0, ((0, 0), (y : Space))) : Phys)
  have hz : outerExactQuietPoint p (1 * Q) 1 0 ((0, ((0, 0), (y : Space))) : Phys) =
      (P y, (2 * Real.pi) • ((0, 0) : ℝ × ℝ) + ((0 : ℝ) / 1) • P y) := by
    unfold outerExactQuietPoint
    rw [one_mul]
  have hjet' : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ ψ x.1)
      (outerExactQuietPoint p (1 * Q) 1 0 ((0, ((0, 0), (y : Space))) : Phys))‖ ≤ b := fun j hj ↦ by
    have h₃ : iteratedFDeriv ℝ j (ψ ∘ L) (outerExactQuietPoint p (1 * Q) 1 0 ((0, ((0, 0), (y : Space))) : Phys)) =
        (iteratedFDeriv ℝ j ψ (P y)).compContinuousLinearMap fun _ ↦ L := by
      rw [hz]
      exact L.iteratedFDeriv_comp_right hψ _ (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ j (ψ ∘ L) _‖ ≤ b
    rw [h₃]
    refine ((iteratedFDeriv ℝ j ψ (P y)).norm_compContinuousLinearMap_le _).trans ?_
    have h₄ : ∏ _i : Fin j, ‖L‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun _ _ ↦ ContinuousLinearMap.norm_fst_le ℝ (ℝ × ℝ) (ℝ × ℝ)
    refine (mul_le_of_le_one_right (norm_nonneg _) h₄).trans ?_
    rw [(hψe.iteratedFDeriv ℝ j).self_of_nhds]
    exact hjet j hj
  have h₃ := hword (p := p) (ε := 1) (J := Q) (b := b) (f := fun x ↦ ψ x.1) (z := ((0, ((0, 0), (y : Space))) : Phys))
    one_pos le_rfl hQ hb (mem_sphere_zero_iff_norm.mp y.2).le
    (Eventually.of_forall fun x ↦ (hψ.comp contDiff_fst).contDiffAt) hjet' (outerSlowRotationLetters r)
      (by simpa [outerSlowRotationLetters, hr] using hw)
  have h₄ : (fun z : Phys ↦ ψ (outerExactQuietPoint p (1 * Q) 1 0 z).1) = fun z : Phys ↦ ψ (P z.2.2) := by
    funext z
    unfold outerExactQuietPoint
    rw [one_mul]
  rw [h₄, h₂] at h₃
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h₃

end NLW
