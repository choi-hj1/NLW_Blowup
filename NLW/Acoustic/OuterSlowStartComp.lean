module

public import NLW.Acoustic.OuterSlowStartWord
public import NLW.Acoustic.OuterChartRefClass
import all NLW.Acoustic.OuterSlowMixedWord
import NLW.Acoustic.OuterChartRefTransfer
import NLW.Acoustic.OuterDampingPrefix
import NLW.Angular.LayerRoot
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rotation words of a function of a nearly constant function

Section 4.5, for the proof of (4.34). If a function on the sphere is constant up to a small number
`η` in all words through a fixed order, then so is every smooth function of it. This is applied to
the leading part `R̂₀` of the layer as a function of `Γ`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

private theorem exists_abs_le {f : ℝ → ℝ} (hf : Continuous f) (K : ℝ) : ∃ C ≥ (0 : ℝ), ∀ x, |x| ≤ K → |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x (abs_le.mp hx)).trans (le_max_left _ _)⟩

/-- The words of `f ∘ g` through order `M` for a smooth function `f` of one variable, if `g` is bounded by `K` at a point and
its words of positive order through `M` are at most `K η` there, with `0 ≤ η ≤ 1`. The constant depends on `M`, `f`
and `K`. -/
theorem exists_outerSlowStart_comp_tame (M : ℕ) : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ K ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ {J η : ℝ} {g : Phys → ℝ} {q : Phys}, 0 ≤ η → η ≤ 1 → ContDiff ℝ ∞ g → |g q| ≤ K →
      (∀ w : List MixedLetter, 0 < w.length → w.length ≤ M → |dampingAmbientWord J g w q| ≤ K * η) →
        OuterChartRefTame J 1 1 η M C (fun z ↦ f (g z)) q := by
  induction M with
  | zero =>
    intro f hf K hK
    obtain ⟨C, hC, hb⟩ := exists_abs_le hf.continuous K
    refine ⟨C, hC, fun {J η g q} _ _ hg hgq _ ↦ ⟨Eventually.of_forall fun z ↦ (hf.comp hg).contDiffAt, hb _ hgq,
      fun w hw hw' ↦ absurd hw (by omega)⟩⟩
  | succ M ih =>
    intro f hf K hK
    have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    obtain ⟨C₀, hC₀, hb⟩ := exists_abs_le hf.continuous K
    obtain ⟨C₁, hC₁, h₁⟩ := ih hf' K hK
    refine ⟨C₀ + 2 ^ M * (C₁ * K), by positivity, fun {J η g q} hη hη₁ hg hgq hw ↦ ?_⟩
    have hfg : ContDiff ℝ ∞ fun z ↦ f (g z) := hf.comp hg
    refine OuterChartRefTame.of_letters (C' := 2 ^ M * (C₁ * (K * η))) one_pos one_pos hfg
      ((hb _ hgq).trans (le_add_of_nonneg_right (by positivity))) (fun l ↦ ?_) (by
        have h₀ : 0 ≤ C₀ * η := mul_nonneg hC₀ hη
        linarith only [h₀])
    have hd := (h₁ (J := J) hη hη₁ hg hgq fun w h₀ h ↦ hw w h₀ (h.trans (Nat.le_succ M)))
    have hd' : OuterChartRefTame J 1 1 1 M C₁ (fun z ↦ deriv f (g z)) q :=
      ⟨hd.smooth, hd.value, fun w h₀ h ↦ (hd.word w h₀ h).trans (mul_le_mul_of_nonneg_left hη₁ hC₁)⟩
    have hl : OuterChartRefTame J 1 1 1 M (K * η) (dampingAmbientWord J g [l]) q := by
      refine ⟨Eventually.of_forall fun z ↦ (contDiff_outerExactWord hg [l]).contDiffAt, hw [l] (by simp) (by simp),
        fun w h₀ h ↦ ?_⟩
      rw [mixedWordWeight_one_one, one_mul, mul_one, ← outerExactWord_append]
      exact hw _ (by simp) (by simpa using h)
    refine (hd'.mul hl one_pos one_pos zero_le_one le_rfl).congr (Eventually.of_forall fun z ↦ ?_)
    change mixedWordWeight 1 1 [l] * fderiv ℝ (fun z ↦ f (g z)) z (dampingVelocity J l z) =
      deriv f (g z) * fderiv ℝ g z (dampingVelocity J l z)
    have h₂ := (hf.differentiable (by simp) (g z)).hasDerivAt.comp_hasFDerivAt z
      (hg.differentiable (by simp) z).hasFDerivAt
    have h₃ : fderiv ℝ (fun z ↦ f (g z)) z = deriv f (g z) • fderiv ℝ g z := h₂.fderiv
    rw [mixedWordWeight_one_one, one_mul, h₃]
    rfl

/-- A constant does not change the words of positive length. -/
theorem outerSlowStart_word_sub_const (Q c : ℝ) {w : Word} (hw : w ≠ []) (f : Space → ℝ) :
    scaledAngularWord Q w (fun x ↦ f x - c) = scaledAngularWord Q w f := by
  induction w with
  | nil => exact absurd rfl hw
  | cons ij w ih =>
    funext x
    change Q⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord Q w fun x ↦ f x - c) x =
      Q⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord Q w f) x
    by_cases h : w = []
    · subst h
      unfold angularDerivative
      change Q⁻¹ * fderiv ℝ (fun x ↦ f x - c) x _ = Q⁻¹ * fderiv ℝ f x _
      rw [fderiv_sub_const]
    · rw [ih h]

/-- The mixed words of a function of the point of the sphere from its rotation words. -/
private theorem damping_word_le {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) {Q B : ℝ} (hB : 0 ≤ B) {M : ℕ} {y : UnitSphere}
    (h : ∀ w : Word, 0 < w.length → w.length ≤ M → |scaledAngularWord Q w g y| ≤ B) (w : List MixedLetter)
    (hw₀ : 0 < w.length) (hw : w.length ≤ M) :
    |dampingAmbientWord Q (fun z : Phys ↦ g z.2.2) w (0, ((0, 0), (y : Space)))| ≤ B := by
  have hg' : ContDiff ℝ ∞ fun p : ℝ × Space ↦ g p.2 := hg.comp contDiff_snd
  rcases outerSlowWord_eq (J := Q) hg' w with h₀ | ⟨n, r, hn, -, h₁⟩
  · rw [show dampingAmbientWord Q (fun z : Phys ↦ g z.2.2) w = fun _ ↦ 0 from h₀, abs_zero]
    exact hB
  · have h₂ := h₁ 0 (0, 0) y
    change dampingAmbientWord Q (fun z : Phys ↦ g z.2.2) w (0, ((0, 0), (y : Space))) = iteratedDeriv n
      (fun _ ↦ scaledSphereWord Q (outerSlowRotationPlanes r) (fun x ↦ g x) y) 0 at h₂
    rw [h₂]
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · rw [iteratedDeriv_zero, congrFun (scaledSphereWord_restrict Q _ hg) y]
      have hr : (outerSlowRotationPlanes r).length = w.length := by
        simpa [outerSlowRotationPlanes] using hn
      exact h _ (hr ▸ hw₀) (hr ▸ hw)
    · rw [iteratedDeriv_const, ite_eq_right hn₀.ne', abs_zero]
      exact hB

/-- Section 4.5, for the proof of (4.34): if the words through order `M` of `g - a` are at most `K
η` at a point of the sphere, with `|a| ≤ K` and `0 ≤ η ≤ 1`, then those of `f ∘ g - f a` are at most
`C η`, for every smooth function `f` of one variable. The constant depends on `M`, `f` and `K`. -/
theorem exists_outerSlowStart_comp_le (M : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {K : ℝ} (hK : 0 ≤ K) : ∃ C ≥ (0 : ℝ),
    ∀ {Q η a : ℝ} {g : Space → ℝ} {y : UnitSphere}, 0 ≤ η → η ≤ 1 → ContDiff ℝ ∞ g → |a| ≤ K →
      (∀ w : Word, w.length ≤ M → |scaledAngularWord Q w (fun x ↦ g x - a) y| ≤ K * η) →
        ∀ w : Word, w.length ≤ M → |scaledAngularWord Q w (fun x ↦ f (g x) - f a) y| ≤ C * η := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_outerSlowStart_comp_tame M hf (2 * K) (by positivity)
  obtain ⟨L, hL, hL'⟩ := exists_abs_le (contDiff_infty_iff_deriv.mp hf).2.continuous (2 * K)
  refine ⟨C₁ + L * K, by positivity, fun {Q η a g y} hη hη₁ hg ha hw w hwM ↦ ?_⟩
  have hKη : K * η ≤ K := mul_le_of_le_one_right hK hη₁
  have hy : |g y - a| ≤ K * η := hw [] (Nat.zero_le _)
  have hgy : |g y| ≤ 2 * K := by
    have := abs_add_le (g y - a) a
    rw [sub_add_cancel] at this
    linarith only [this, hy, ha, hKη]
  rcases eq_or_ne w [] with rfl | hw₀
  · change |f (g y) - f a| ≤ _
    have h₂ := (convex_Icc (-(2 * K)) (2 * K)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (C := L)
      (fun x _ ↦ hf.differentiable (by simp) x) (fun x hx ↦ hL' x (abs_le.mpr hx))
      (abs_le.mp (ha.trans (by linarith only [hK]))) (abs_le.mp hgy)
    refine h₂.trans ((mul_le_mul_of_nonneg_left hy hL).trans ?_)
    have h₃ := mul_nonneg hC₁ hη
    linarith only [h₃]
  · rw [outerSlowStart_word_sub_const Q _ hw₀]
    have hg' : ContDiff ℝ ∞ fun z : Phys ↦ g z.2.2 := hg.comp contDiff_snd.snd
    have h₂ := h₁ (J := Q) (g := fun z : Phys ↦ g z.2.2) (q := (0, ((0, 0), (y : Space)))) hη hη₁ hg' hgy
      (damping_word_le hg (by positivity) fun w h₀ h ↦ by
        have h₃ := hw w h
        rw [outerSlowStart_word_sub_const Q _ (List.ne_nil_of_length_pos h₀)] at h₃
        refine h₃.trans (mul_le_mul_of_nonneg_right (by linarith only [hK]) hη))
    obtain ⟨c, r, hc, hr, hcyc⟩ := outerSlowStart_word_cyclic Q w
    rw [hcyc, abs_mul]
    have hfg : ContDiff ℝ ∞ fun p : ℝ × Space ↦ f (g p.2) := hf.comp (hg.comp contDiff_snd)
    have h₃ := rotation_word (J := Q) hfg r (0, ((0, 0), (y : Space)))
    have hr' : (outerSlowRotationLetters r).length = w.length := by simpa [outerSlowRotationLetters] using hr
    have h₄ := h₂.word (outerSlowRotationLetters r) (hr' ▸ List.length_pos_of_ne_nil hw₀) (hr' ▸ hwM)
    rw [mixedWordWeight_one_one, one_mul] at h₄
    rw [show dampingAmbientWord Q (fun z : Phys ↦ f (g z.2.2)) (outerSlowRotationLetters r) _ = _ from h₃] at h₄
    refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h₄.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hη

/-- The leading velocity `R̂₀(Γ, r)` of the layer as a function of `Γ` has a smooth extension from
`[c, ∞)` to the line, for `c > 0`. -/
theorem exists_outerSlowStart_root {c : ℝ} (hc : 0 < c) (r : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, c ≤ x → f x = layerRoot x r := by
  let χ : ℝ → ℝ := fun x ↦ c / 2 + (x - c / 2) * Real.smoothTransition ((x - c / 2) / (c / 2))
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hpos (x : ℝ) : 0 < χ x := by
    by_cases h : x ≤ c / 2
    · have h₁ : Real.smoothTransition ((x - c / 2) / (c / 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      change 0 < c / 2 + (x - c / 2) * Real.smoothTransition ((x - c / 2) / (c / 2))
      rw [h₁, mul_zero, add_zero]
      positivity
    · have h₁ : 0 ≤ (x - c / 2) * Real.smoothTransition ((x - c / 2) / (c / 2)) :=
        mul_nonneg (by linarith [not_le.mp h]) (Real.smoothTransition.nonneg _)
      change 0 < c / 2 + _
      linarith
  refine ⟨fun x ↦ layerRoot (χ x) r, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ layerRoot p.1 p.2) (f := fun x : ℝ ↦ (χ x, r)) x
      (contDiffAt_layer_root (hpos x)) (hχ.contDiffAt.prodMk contDiffAt_const)
  · have h₁ : Real.smoothTransition ((x - c / 2) / (c / 2)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))
    change layerRoot (c / 2 + (x - c / 2) * Real.smoothTransition ((x - c / 2) / (c / 2))) r = _
    rw [h₁, mul_one, add_sub_cancel]

end NLW
