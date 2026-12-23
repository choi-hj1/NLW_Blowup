module

public import NLW.Acoustic.OuterChartDataLocal
import NLW.Acoustic.OuterPhaseExpandTwo
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Chart derivatives in physical directions

Section 4.4 and the proof of Theorem 2. A physical derivative at a fixed time of the graphs has a
slow component of size one and an angular component of size `ε⁻¹`. For the potential difference `g`
the angular derivatives are combinations of the scaled gradient `p = ∇_ω g` and of `ε ∂_ω g`, since
`𝒦` is invertible, so that no power of `ε` is lost in the first derivatives.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- A component of a pair. -/
private def comp (a : ℝ × ℝ) (v : Fin 2) : ℝ := if v = 0 then a.1 else a.2

private theorem abs_comp_le (a : ℝ × ℝ) (v : Fin 2) : |comp a v| ≤ ‖a‖ := by
  unfold comp
  split_ifs
  · exact norm_fst_le a
  · exact norm_snd_le a

variable {ε : ℝ} {z : OuterChartPoint}

/-- One derivative in a direction whose slow component is at most `M` and whose angular component is
at most `M / ε`, from the bounds `X` of the four coordinate derivatives, for `0 < ε ≤ 1`. -/
theorem outerPhaseExpand_chart_first {f : OuterChartPoint → ℝ} {X M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hX : ∀ j, |outerChartSpace j f z| ≤ X) {V : InwardTraceParameters} (h₁ : ‖V.1‖ ≤ M)
    (h₂ : ε * ‖V.2‖ ≤ M) : |fderiv ℝ f z (0, V)| ≤ 4 * (M / ε * X) := by
  have hX₀ : 0 ≤ X := (abs_nonneg _).trans (hX (Sum.inr 0))
  have hM : 0 ≤ M := (norm_nonneg _).trans h₁
  have hMε : M ≤ M / ε := by
    rw [le_div_iff₀ hε]
    exact mul_le_of_le_one_right hM hε₁
  have h₂' : ‖V.2‖ ≤ M / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    exact h₂
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hcoeff (j : BootLetter) : |outerCoeff V j| ≤ M / ε := by
    rcases j with i | i
    · change |(if i = 0 then V.2.1 else V.2.2) / (2 * Real.pi)| ≤ _
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le hπ)]
      exact (div_le_self (abs_nonneg _) hπ).trans ((abs_comp_le V.2 i).trans h₂')
    · exact (abs_comp_le V.1 i).trans (h₁.trans hMε)
  change |outerDir V f z| ≤ _
  rw [outerDir_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
    (b := ∑ _j : BootLetter, M / ε * X) (le_of_eq ?_))
  · rw [abs_mul]
    exact mul_le_mul (hcoeff j) (hX j) (abs_nonneg _) (hM.trans hMε)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Fintype.card_sum]

/-- The derivative of a directional derivative. -/
private theorem second_eq {f : OuterChartPoint → ℝ} (hf : ContDiffAt ℝ 2 f z) (e e' : OuterChartPoint) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q e) z e' = fderiv ℝ (fderiv ℝ f) z e' e := by
  have h : HasFDerivAt (fun q ↦ fderiv ℝ f q e)
      ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z
      (OuterPhaseExpandTwo.diff_fderiv hf).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Two derivatives in directions whose slow components are at most `M`, `M'` and whose angular
components are at most `M / ε`, `M' / ε`, from the bounds `X` of the second coordinate derivatives.
-/
theorem outerPhaseExpand_chart_second {f : OuterChartPoint → ℝ} {X M M' : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hf : ContDiffAt ℝ 2 f z) (hX : ∀ i j, |outerChartSpace i (outerChartSpace j f) z| ≤ X)
    {V V' : InwardTraceParameters} (h₁ : ‖V.1‖ ≤ M) (h₂ : ε * ‖V.2‖ ≤ M) (h₁' : ‖V'.1‖ ≤ M')
    (h₂' : ε * ‖V'.2‖ ≤ M') :
    |fderiv ℝ (fderiv ℝ f) z (0, V') (0, V)| ≤ 16 * (M / ε * (M' / ε) * X) := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hj (j : BootLetter) : |outerChartSpace j (fun q ↦ fderiv ℝ f q (0, V')) z| ≤ 4 * (M' / ε * X) := by
    have h₃ := outerPhaseExpand_chart_first (f := outerChartSpace j f) hε hε₁ (fun i ↦ hX i j) h₁' h₂'
    have h₄ : fderiv ℝ (outerChartSpace j f) z (0, V') =
        outerChartSpace j (fun q ↦ fderiv ℝ f q (0, V')) z := by
      change fderiv ℝ (fun q ↦ fderiv ℝ f q (0, outerChartDirection j)) z (0, V') =
        fderiv ℝ (fun q ↦ fderiv ℝ f q (0, V')) z (0, outerChartDirection j)
      rw [second_eq hf, second_eq hf]
      exact hs _ _
    rwa [h₄] at h₃
  have h₃ := outerPhaseExpand_chart_first (f := fun q ↦ fderiv ℝ f q (0, V')) hε hε₁ hj h₁ h₂
  rw [second_eq hf, hs] at h₃
  exact h₃.trans_eq (by ring)

section Difference

variable {F : OuterFrame} {ρ : ℝ} {Ω : Set OuterChartPoint} {g : OuterChartPoint → ℝ}
  {p : Fin 2 → OuterChartPoint → ℝ}

/-- The angular derivatives of `g` from its scaled gradient, for a frame with `𝒦 = ρ ∂_Θ`, `ρ ≠ 0`.
-/
private theorem dir_eq (hε : ε ≠ 0) (hρ : ρ ≠ 0)
    (hF : ∀ v, F.fast v = if v = 0 then (ρ, 0) else (0, ρ))
    (hp : ∀ v, p v z = outerDir (F.Y ε v) g z / ε) (V : InwardTraceParameters) :
    fderiv ℝ g z (0, V) = ∑ v : Fin 2, ((comp V.1 v - ρ⁻¹ * (ε * comp V.2 v)) *
      outerChartSpace (Sum.inr v) g z + ρ⁻¹ * (ε * comp V.2 v) * p v z) := by
  have h₀ : ((0 : ℝ), F.Y ε 0) = ((0 : ℝ), ((ε, (0 : ℝ)), (ρ, (0 : ℝ)))) := by
    simp [OuterFrame.Y, hF]
  have h₁ : ((0 : ℝ), F.Y ε 1) = ((0 : ℝ), (((0 : ℝ), ε), ((0 : ℝ), ρ))) := by
    simp [OuterFrame.Y, hF]
  have hV : ((0 : ℝ), V) = (V.1.1 - ρ⁻¹ * (ε * V.2.1)) • ((0 : ℝ), outerChartDirection (Sum.inr 0)) +
      (V.1.2 - ρ⁻¹ * (ε * V.2.2)) • ((0 : ℝ), outerChartDirection (Sum.inr 1)) +
        ((ρ⁻¹ * V.2.1) • ((0 : ℝ), F.Y ε 0) + (ρ⁻¹ * V.2.2) • ((0 : ℝ), F.Y ε 1)) := by
    rw [h₀, h₁]
    rcases V with ⟨⟨a, b⟩, c, d⟩
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · simp
    · simp [outerChartDirection]
      ring
    · simp [outerChartDirection]
      ring
    · simp [outerChartDirection]
      field_simp
    · simp [outerChartDirection]
      field_simp
  rw [hV, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, Fin.sum_univ_two, hp, hp]
  change _ * outerChartSpace (Sum.inr 0) g z + _ * outerChartSpace (Sum.inr 1) g z +
    (_ * outerDir (F.Y ε 0) g z + _ * outerDir (F.Y ε 1) g z) = _
  simp only [comp, Fin.isValue, one_ne_zero, ite_true, ite_false]
  field_simp
  ring

/-- The first two derivatives of the potential difference `g` in physical directions at a point of
the open set `Ω`, where `g` is smooth and `p v` is the component `v` of `∇_ω g`, for `0 < ε ≤ 1` and
a frame with `𝒦 = ρ ∂_Θ`, `ρ > 0`. The number `X` bounds the slow derivatives of `g` of the orders
one and two, and `p` and its first coordinate derivatives. -/
theorem outerPhaseExpand_difference_dir (hε : 0 < ε) (hε₁ : ε ≤ 1) (hρ : 0 < ρ)
    (hF : ∀ v, F.fast v = if v = 0 then (ρ, 0) else (0, ρ)) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hp : ∀ q ∈ Ω, ∀ v, p v q = outerDir (F.Y ε v) g q / ε) (hpd : ∀ v, ContDiff ℝ ∞ (p v))
    (hz : z ∈ Ω) {X : ℝ} (hg₁ : ∀ v : Fin 2, |outerChartSpace (Sum.inr v) g z| ≤ X)
    (hg₂ : ∀ v k : Fin 2, |outerChartSpace (Sum.inr v) (outerChartSpace (Sum.inr k) g) z| ≤ X)
    (hp₀ : ∀ v, |p v z| ≤ X) (hp₁ : ∀ v j, |outerChartSpace j (p v) z| ≤ X)
    {V V' : InwardTraceParameters} {M M' : ℝ} (h₁ : ‖V.1‖ ≤ M) (h₂ : ε * ‖V.2‖ ≤ M) (h₁' : ‖V'.1‖ ≤ M')
    (h₂' : ε * ‖V'.2‖ ≤ M') :
    |fderiv ℝ g z (0, V)| ≤ 4 * (1 + ρ⁻¹) * M * X ∧
      |fderiv ℝ (fderiv ℝ g) z (0, V') (0, V)| ≤ 16 * (1 + ρ⁻¹) ^ 2 * (M * M') * (X / ε) := by
  have hX₀ : 0 ≤ X := (abs_nonneg _).trans (hp₀ 0)
  have hM : 0 ≤ M := (norm_nonneg _).trans h₁
  have hM' : 0 ≤ M' := (norm_nonneg _).trans h₁'
  have hρi : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  set r := 1 + ρ⁻¹ with hr
  have hr₁ : 1 ≤ r := le_add_of_nonneg_right hρi
  have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
  -- The coefficients of the slow derivatives and of the scaled gradient.
  have hB {b : ℝ × ℝ} {m : ℝ} (hb : ε * ‖b‖ ≤ m) (v : Fin 2) : |ρ⁻¹ * (ε * comp b v)| ≤ ρ⁻¹ * m := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρi, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (abs_comp_le b v) hε.le).trans hb) hρi
  have hA {V : InwardTraceParameters} {m : ℝ} (ha : ‖V.1‖ ≤ m) (hb : ε * ‖V.2‖ ≤ m) (v : Fin 2) :
      |comp V.1 v - ρ⁻¹ * (ε * comp V.2 v)| ≤ r * m := by
    refine (abs_sub _ _).trans ((add_le_add ((abs_comp_le V.1 v).trans ha) (hB hb v)).trans_eq ?_)
    ring
  have hB' {b : ℝ × ℝ} {m : ℝ} (hb : ε * ‖b‖ ≤ m) (hm : 0 ≤ m) (v : Fin 2) :
      |ρ⁻¹ * (ε * comp b v)| ≤ r * m :=
    (hB hb v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hm)
  have hsum {A B S P : Fin 2 → ℝ} {a s q : ℝ} (hA : ∀ v, |A v| ≤ a) (hB : ∀ v, |B v| ≤ a)
      (hS : ∀ v, |S v| ≤ s) (hP : ∀ v, |P v| ≤ q) :
      |∑ v, (A v * S v + B v * P v)| ≤ 2 * (a * s + a * q) := by
    have ha : 0 ≤ a := (abs_nonneg _).trans (hA 0)
    have h₃ (v : Fin 2) : |A v * S v + B v * P v| ≤ a * s + a * q := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hA v) (hS v) (abs_nonneg _) ha)
        (mul_le_mul (hB v) (hP v) (abs_nonneg _) ha)
    rw [Fin.sum_univ_two, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₃ 0) (h₃ 1))
  have hfirst {V : InwardTraceParameters} {m : ℝ} (ha : ‖V.1‖ ≤ m) (hb : ε * ‖V.2‖ ≤ m) :
      |fderiv ℝ g z (0, V)| ≤ 4 * r * m * X := by
    rw [dir_eq hε.ne' hρ.ne' hF (hp z hz)]
    exact (hsum (hA ha hb) (hB' hb ((norm_nonneg _).trans ha)) hg₁ hp₀).trans_eq (by ring)
  refine ⟨hfirst h₁ h₂, ?_⟩
  have hg2 : ContDiffAt ℝ 2 g z := (hg.contDiffAt (hΩ.mem_nhds hz)).of_le (by simp)
  have hs := hg2.isSymmSndFDerivAt (by simp)
  have hspace (j : BootLetter) : DifferentiableAt ℝ (outerChartSpace j g) z :=
    ((OuterPhaseExpandTwo.diff_fderiv hg2).clm_apply (differentiableAt_const _))
  -- The first derivative in the direction `V` near the point, and its derivative.
  have hnear (V : InwardTraceParameters) : (fun q ↦ fderiv ℝ g q (0, V)) =ᶠ[𝓝 z] fun q ↦
      ∑ v : Fin 2, ((comp V.1 v - ρ⁻¹ * (ε * comp V.2 v)) * outerChartSpace (Sum.inr v) g q +
        ρ⁻¹ * (ε * comp V.2 v) * p v q) := by
    filter_upwards [hΩ.mem_nhds hz] with q hq
    exact dir_eq hε.ne' hρ.ne' hF (hp q hq) V
  have hder (V : InwardTraceParameters) (e : OuterChartPoint) :
      fderiv ℝ (fun q ↦ fderiv ℝ g q (0, V)) z e = ∑ v : Fin 2, ((comp V.1 v - ρ⁻¹ * (ε * comp V.2 v)) *
        fderiv ℝ (outerChartSpace (Sum.inr v) g) z e + ρ⁻¹ * (ε * comp V.2 v) * fderiv ℝ (p v) z e) := by
    have h₃ : HasFDerivAt (fun q ↦ ∑ v : Fin 2, ((comp V.1 v - ρ⁻¹ * (ε * comp V.2 v)) *
        outerChartSpace (Sum.inr v) g q + ρ⁻¹ * (ε * comp V.2 v) * p v q))
        (∑ v : Fin 2, ((comp V.1 v - ρ⁻¹ * (ε * comp V.2 v)) •
          fderiv ℝ (outerChartSpace (Sum.inr v) g) z +
            (ρ⁻¹ * (ε * comp V.2 v)) • fderiv ℝ (p v) z)) z :=
      HasFDerivAt.fun_sum fun v _ ↦ ((hspace (Sum.inr v)).hasFDerivAt.const_mul _).add
        (((hpd v).differentiable (by simp) z).hasFDerivAt.const_mul _)
    rw [(hnear V).fderiv_eq, h₃.fderiv, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  -- The derivative of a slow derivative.
  have hslow (v : Fin 2) : |fderiv ℝ (outerChartSpace (Sum.inr v) g) z (0, V')| ≤ 4 * r * M' * X := by
    have h₃ : fderiv ℝ (outerChartSpace (Sum.inr v) g) z (0, V') =
        fderiv ℝ (fun q ↦ fderiv ℝ g q (0, V')) z (0, outerChartDirection (Sum.inr v)) := by
      change fderiv ℝ (fun q ↦ fderiv ℝ g q (0, outerChartDirection (Sum.inr v))) z (0, V') = _
      rw [second_eq hg2, second_eq hg2]
      exact hs _ _
    rw [h₃, hder]
    exact (hsum (hA h₁' h₂') (hB' h₂' hM') (fun k ↦ hg₂ v k) fun k ↦ hp₁ k (Sum.inr v)).trans_eq (by ring)
  have hgrad (v : Fin 2) : |fderiv ℝ (p v) z (0, V')| ≤ 4 * (M' / ε * X) :=
    outerPhaseExpand_chart_first hε hε₁ (hp₁ v) h₁' h₂'
  rw [← second_eq hg2, hder]
  refine (hsum (hA h₁ h₂) (hB' h₂ hM) hslow hgrad).trans ?_
  have hXε : X ≤ X / ε := by
    rw [le_div_iff₀ hε]
    exact mul_le_of_le_one_right hX₀ hε₁
  calc 2 * (r * M * (4 * r * M' * X) + r * M * (4 * (M' / ε * X))) =
        8 * r ^ 2 * (M * M') * X + 8 * (r * 1) * (M * M') * (X / ε) := by ring
    _ ≤ 8 * r ^ 2 * (M * M') * (X / ε) + 8 * (r * r) * (M * M') * (X / ε) := by gcongr
    _ = _ := by ring

end Difference

end NLW
