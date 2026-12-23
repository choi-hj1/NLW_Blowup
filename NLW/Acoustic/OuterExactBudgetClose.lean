module

public import NLW.Acoustic.OuterExactJetFrame
public import NLW.Acoustic.OuterDampingJetClose
import all NLW.Acoustic.OuterExactJetFrame
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterExactModelCurrent
import NLW.Acoustic.OuterDampingSecondJet
import NLW.Acoustic.BaseFamilyOuterGraphBackground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signs and sizes along a graph pass to close functions

Section 6.4, Theorem 2. The bounds of the first derivatives of a graph with a gap hold with a
smaller gap for every function whose words of order at most one at fixed height are close at the
point.

The results summarized here hold under the hypotheses of `DampingBudget.outerExact_of_words`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

private theorem abs_jetCoeff_le (Ω : Angles) (p y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap p r) (i : Fin 4) (j : MixedLetter) :
    |outerExactJetCoeff Ω p i j y| ≤ 1 + ‖Ω‖ := by
  have hΩ : 0 ≤ ‖Ω‖ := norm_nonneg _
  rcases j with _ | k | l
  · change |if i = 0 then (1 : ℝ) else 0| ≤ _
    split_ifs
    · rw [abs_one]
      linarith only [hΩ]
    · rw [abs_zero]
      positivity
  · change |if i = 1 then (if k = 0 then Ω.1 else Ω.2) else 0| ≤ _
    have h₁ : |Ω.1| ≤ ‖Ω‖ := norm_fst_le Ω
    have h₂ : |Ω.2| ≤ ‖Ω‖ := norm_snd_le Ω
    split_ifs
    · linarith only [h₁]
    · linarith only [h₂]
    · rw [abs_zero]
      positivity
  · refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun m ↦ ?_) i) i
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      positivity
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      positivity
    · exact (abs_acousticCapRotationCoordinates_le p y hy m l).trans (le_add_of_nonneg_right hΩ)

/-- Section 6.4, Theorem 2: the signs and sizes of the first derivatives with a gap `ς` for `F₂`
hold with the gap `ς'` for `F₁`, if the words of order at most one of `F₁ - F₂` at the point are at
most `σ` and `ς' + 24 ε⁻¹ (1 + ‖Ω‖) σ ≤ ς`. Here `0 < ε ≤ 1`, `0 ≤ α ≤ 1`, the radius
`nullSphereRadius (α * L)` is `ε J`, and `F₁`, `F₂` are of class `C¹`. -/
theorem DampingBudget.outerExact_of_words {ε α L J c₀ C₀ A ς ς' σ : ℝ} {Ω θ : Angles} {κ : ℝ}
    {y : UnitSphere} {F₁ F₂ : Phys → ℝ} (h : DampingBudget ε α L c₀ C₀ A ς Ω F₂ θ κ y) (hα : 0 ≤ α)
    (hα₁ : α ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : nullSphereRadius (α * L) = ε * J)
    (h₁ : ContDiff ℝ 1 F₁) (h₂ : ContDiff ℝ 1 F₂)
    (hw : ∀ v : List MixedLetter, v.length ≤ 1 →
      ‖dampingAmbientWord J (fun x ↦ F₁ x - F₂ x) v (κ, (θ, (y : Space)))‖ ≤ σ)
    (hς : ς' + 24 * (ε⁻¹ * (1 + ‖Ω‖) * σ) ≤ ς) : DampingBudget ε α L c₀ C₀ A ς' Ω F₁ θ κ y := by
  have hcap : (y : Space) ∈ acousticSphericalCap y (1 / 2) := pole_mem_acousticSphericalCap y (by norm_num)
  let q : Phys := (κ, (θ, (y : Space)))
  have hd₁ := h₁.differentiable (by simp) q
  have hd₂ := h₂.differentiable (by simp) q
  let e := acousticCapBasis y y hcap
  have he₀ : e 0 = (y : Space) := acousticCapBasis_apply y y hcap 0
  have hσ : 0 ≤ σ := (norm_nonneg _).trans (hw [] (Nat.zero_le _))
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  let D := acousticPhysicalProfileDifferential ε J Ω (fun x ↦ F₁ x - F₂ x) q
  -- The scaled first derivatives of the difference.
  have hDi (i : Fin 4) : |D (acousticCapPhysicalDirections y (y : Space) i)| ≤ 6 * (ε⁻¹ * (1 + ‖Ω‖) * σ) := by
    have hsum := outerExactDifferential_eq (ε := ε) (J := J) (Ω := Ω) (f := fun x ↦ F₁ x - F₂ x) κ θ y hcap i
    change |acousticPhysicalProfileDifferential ε J Ω (fun x ↦ F₁ x - F₂ x) (κ, (θ, (y : Space))) _| ≤ _
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε⁻¹ * (1 + ‖Ω‖) * σ)
      fun j _ ↦ ?_).trans_eq ?_)
    · rw [abs_mul, abs_mul]
      have hs : |outerExactJetScale ε i| ≤ ε⁻¹ := by
        unfold outerExactJetScale
        split_ifs
        · rwa [abs_one]
        · rw [abs_of_nonneg (inv_nonneg.mpr hε.le)]
      exact mul_le_mul (mul_le_mul hs (abs_jetCoeff_le Ω y y hcap i j) (abs_nonneg _) (by positivity))
        (hw [j] le_rfl) (abs_nonneg _) (by positivity)
    · rw [Finset.sum_const, nsmul_eq_mul]
      norm_num [Finset.card_univ]
  have hfirst {F : Phys → ℝ} (hF : DifferentiableAt ℝ F q) :
      acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun s ↦ F (dampingOrbit ε Ω θ s)) 0 κ y e) =
          acousticCapComparisonFirst y y (acousticPhysicalProfileDifferential ε J Ω F q) :=
    (acousticCapComparisonFirst_eq_scaledAcousticGraphJet hR Ω θ y y hcap F hF).symm
  refine h.of_first_close (ϱ := 12 * (ε⁻¹ * (1 + ‖Ω‖) * σ)) hα hα₁ hd₁ hd₂ he₀ ?_ (by linarith only [hς])
  rw [hfirst hd₁, hfirst hd₂]
  have hsub (v : AcousticPhysicalDirection) : acousticPhysicalProfileDifferential ε J Ω F₁ q v -
      acousticPhysicalProfileDifferential ε J Ω F₂ q v = D v := by
    have hf : fderiv ℝ (fun x ↦ F₁ x - F₂ x) q = fderiv ℝ F₁ q - fderiv ℝ F₂ q := fderiv_fun_sub hd₁ hd₂
    simp only [D, acousticPhysicalProfileDifferential, hf, ContinuousLinearMap.comp_apply, sub_apply]
  have hS : 0 ≤ ε⁻¹ * (1 + ‖Ω‖) * σ := by positivity
  let u := acousticCapPhysicalDirections y (y : Space)
  have hval : acousticCapComparisonFirst y y (acousticPhysicalProfileDifferential ε J Ω F₁ q) -
      acousticCapComparisonFirst y y (acousticPhysicalProfileDifferential ε J Ω F₂ q) =
        (2 * D (u 0), D (u 1), D (u 2), D (u 3)) := by
    refine Prod.ext ?_ (Prod.ext (hsub _) (Prod.ext (hsub _) (hsub _)))
    exact ((mul_sub _ _ _).symm).trans (congrArg (2 * ·) (hsub _))
  rw [hval]
  have h6 (i : Fin 4) : ‖D (u i)‖ ≤ 12 * (ε⁻¹ * (1 + ‖Ω‖) * σ) :=
    (hDi i).trans (by linarith only [hS])
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨h6 1, norm_prod_le_iff.mpr ⟨h6 2, h6 3⟩⟩⟩
  change ‖2 * D (u 0)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_two]
  have := hDi 0
  rw [Real.norm_eq_abs]
  linarith only [this]

end NLW
