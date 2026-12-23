module

public import NLW.Acoustic.OuterSlowStartSide
import all NLW.Acoustic.OuterExactModelCurrent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The slow solution and its data on a graph shortly after the start

Section 6.3 (the comparison on overlaps). A slow solution starts at the slow time `a₀` from the
traces `Ri`, `Gi`. Let a potential have these traces on the graph `s = a₀` up to `τ`. Then on a
graph `s = a` with `a - a₀ ≤ δ` this potential and the slow potential, and their height derivatives,
are equal up to `τ` and a multiple of `δ`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The change of a function along the graphs in the evolution parameter. -/
private theorem along_graph {J B t₀ a : ℝ} {height f : Phys → ℝ} (hh : ContDiff ℝ 1 height) (hf : ContDiff ℝ 1 f) {x : Angles × Space}
    (hab : t₀ ≤ a) (hs : ∀ t ∈ Icc t₀ a, |dampingAmbientWord J height [none] (t, x)| ≤ 2)
    (hB : ∀ t ∈ Icc t₀ a, |dampingAmbientWord J f [none] (height (t, x), x)| ≤ B) :
    |f (height (a, x), x) - f (height (t₀, x), x)| ≤ 2 * B * (a - t₀) := by
  let u : Phys → ℝ := fun z ↦ f (outerExactLift height z)
  have hu : Differentiable ℝ u := (hf.comp (contDiff_outerExactLift (k := 1) hh)).differentiable (by simp)
  have hd (t : ℝ) : HasDerivAt (fun t ↦ u (t, x)) (dampingAmbientWord J u [none] (t, x)) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ ((t, x) : Phys)) (1, 0) t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ ((t, x) : Phys)) t (hu (t, x)).hasFDerivAt h₁
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := t₀) (b := a) (C := 2 * B)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t ht ↦ by
      have h₁ : dampingAmbientWord J u [none] (t, x) = dampingAmbientWord J height [none] (t, x) *
          dampingAmbientWord J f [none] (height (t, x), x) := lift_time hh hf (t, x)
      rw [h₁, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hs t (Ico_subset_Icc_self ht)) (hB t (Ico_subset_Icc_self ht)) (abs_nonneg _) zero_le_two) a ⟨hab, le_rfl⟩
  exact h

variable {ε c₀ ℓ J a₀ b₀ Γ C₀ R₀ : ℝ} {k n : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ}

/-- The change of the slow potential and of the slow velocity from their traces at a direction where the slow velocity is
between `0` and `2`, for `a₀ > 0`, `ε² ≤ a₀` and `Γ ≥ 0`. -/
theorem OuterSlowSolution.outerSlowStart_increment (h : OuterSlowSolution ε c₀ ℓ J a₀ b₀ k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ J a₀ b₀ n D V P) (ha : 0 < a₀) (ha' : ε ^ 2 ≤ a₀) (hΓ : 0 ≤ Γ) {y : UnitSphere} (hy : y ∈ D)
    (hV : ∀ s ∈ Icc a₀ b₀, |V (s, (y : Space)) - 1| ≤ 1) {s : ℝ} (hs : s ∈ Icc a₀ b₀) :
    |P (s, (y : Space)) - Gi y| ≤ s - a₀ ∧ |V (s, (y : Space)) - Ri y| ≤ 9 * Γ / 4 * (s - a₀) := by
  have hab : a₀ < b₀ ∨ a₀ = b₀ := lt_or_eq_of_le (hs.1.trans hs.2)
  constructor
  · have h₁ := norm_image_sub_le_of_norm_deriv_le_segment' (a := a₀) (b := b₀) (C := 1)
      (f := fun s ↦ P (s, (y : Space))) (f' := fun s ↦ -(1 / 2 : ℝ) * V (s, (y : Space)))
      (fun t ht ↦ h.potential_rate t ht y hy) (fun t ht ↦ by
        have h₂ := abs_le.mp (hV t (Ico_subset_Icc_self ht))
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith only [h₂.2], by linarith only [h₂.1]⟩) s hs
    rw [h.potential_initial y hy, one_mul] at h₁
    exact h₁
  · rcases hab with hab | hab
    · have h₁ := norm_image_sub_le_of_norm_deriv_le_segment' (a := a₀) (b := b₀) (C := 9 * Γ / 4)
        (f := fun s ↦ V (s, (y : Space))) (f' := derivWithin (fun s ↦ V (s, (y : Space))) (Icc a₀ b₀)) (fun t ht ↦ by
          obtain ⟨q, hq, -⟩ := h.equation t ht y hy
          rw [hq.derivWithin (uniqueDiffOn_Icc hab t ht)]
          exact hq) (fun t ht ↦ by
          have ht' := Ico_subset_Icc_self ht
          obtain ⟨q, hq, -⟩ := h.equation t ht' y hy
          have hqb := hb.rate t ht' y hy q hq
          have ht₀ : 0 < t := ha.trans_le ht'.1
          rw [hq.derivWithin (uniqueDiffOn_Icc hab t ht'), Real.norm_eq_abs]
          have h₂ : 0 ≤ Γ / 4 * ε ^ 2 / t := by positivity
          have h₃ : 9 * Γ / 4 * ε ^ 2 / t ≤ 9 * Γ / 4 := by
            rw [div_le_iff₀ ht₀]
            exact mul_le_mul_of_nonneg_left (ha'.trans ht'.1) (by positivity)
          rw [abs_of_nonneg (h₂.trans hqb.1)]
          exact hqb.2.trans h₃) s hs
      rw [h.velocity_initial y hy] at h₁
      exact h₁
    · have h₁ : s = a₀ := le_antisymm (hs.2.trans hab.ge) hs.1
      rw [h₁, h.velocity_initial y hy, sub_self, sub_self, abs_zero, mul_zero]

/-- The difference of a potential `G` and of a function `Gs` which is the slow potential near the point of the graph
`s = a`, with the height derivative, at the point over `(θ, y)`. Assumed are the traces of `G` on the graph `s = a₀` up
to `τ`; `a₀ ≤ a ≤ a₀ + δ`; the slow time of the point in `(a₀, a₀ + δ]`; the speed of the graphs at most `2`; and the
bound `B` of the first two height derivatives of `G` on the graphs between. The bound of the difference and of its height
derivative is `(2 B + 1 + 9 Γ / 4) δ + τ`. -/
theorem OuterSlowSolution.outerSlowStart_close (h : OuterSlowSolution ε c₀ ℓ (ε * J) a₀ b₀ k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a₀ b₀ n D V P) (hk : 1 ≤ k) (hD : IsOpen D) (ha : 0 < a₀) (ha' : ε ^ 2 ≤ a₀) (hΓ : 0 ≤ Γ)
    {height G Gs : Phys → ℝ} (hh : ContDiff ℝ ∞ height) (hG : ContDiff ℝ 2 G) (hGs : ContDiff ℝ 2 Gs) {a δ τ B : ℝ} {θ : Angles}
    {y : UnitSphere} (hy : y ∈ D) (hV : ∀ s ∈ Icc a₀ b₀, |V (s, (y : Space)) - 1| ≤ 1) (hB₀ : 0 ≤ B) (haa : a₀ ≤ a) (haδ : a - a₀ ≤ δ)
    (hκ : roundSlowPacketTime ε c₀ (height (a, (θ, (y : Space)))) ∈ Ioo a₀ b₀)
    (hκδ : roundSlowPacketTime ε c₀ (height (a, (θ, (y : Space)))) - a₀ ≤ δ)
    (hs : ∀ t ∈ Icc a₀ a, |dampingAmbientWord J height [none] (t, (θ, (y : Space)))| ≤ 2)
    (hB : ∀ t ∈ Icc a₀ a, |dampingAmbientWord J G [none] (height (t, (θ, (y : Space))), (θ, (y : Space)))| ≤ B ∧
      |dampingAmbientWord J G [none, none] (height (t, (θ, (y : Space))), (θ, (y : Space)))| ≤ B)
    (he : OuterSlowStartNear ε c₀ P Gs (height (a, (θ, (y : Space)))) θ y)
    (h₁ : |G (height (a₀, (θ, (y : Space))), (θ, (y : Space))) - Gi y| ≤ τ)
    (h₂ : |2 * fderiv ℝ G (height (a₀, (θ, (y : Space))), (θ, (y : Space))) (1, (0, 0), 0) - Ri y| ≤ τ) :
    |G (height (a, (θ, (y : Space))), (θ, (y : Space))) - Gs (height (a, (θ, (y : Space))), (θ, (y : Space)))| ≤
        (2 * B + 1 + 9 * Γ / 4) * δ + τ ∧
      |dampingAmbientWord J (fun z ↦ G z - Gs z) [none] (height (a, (θ, (y : Space))), (θ, (y : Space)))| ≤
        (2 * B + 1 + 9 * Γ / 4) * δ + τ := by
  have hδ : 0 ≤ δ := (sub_nonneg.mpr haa).trans haδ
  have hτ : 0 ≤ τ := (abs_nonneg _).trans h₁
  obtain ⟨hP, hW⟩ := h.outerSlowStart_increment hb ha ha' hΓ hy hV (Ioo_subset_Icc_self hκ)
  have hBδ : 2 * B * (a - a₀) ≤ 2 * B * δ := mul_le_mul_of_nonneg_left haδ (by positivity)
  have hΓδ : 9 * Γ / 4 * (roundSlowPacketTime ε c₀ (height (a, (θ, (y : Space)))) - a₀) ≤ 9 * Γ / 4 * δ :=
    mul_le_mul_of_nonneg_left hκδ (by positivity)
  have hΓδ₀ : 0 ≤ 9 * Γ / 4 * δ := by positivity
  have hh₁ : ContDiff ℝ 1 height := hh.of_le (by simp)
  constructor
  · have h₃ := along_graph hh₁ (hG.of_le (by norm_num)) (x := (θ, (y : Space))) haa hs fun t ht ↦ (hB t ht).1
    have h₄ : Gs (height (a, (θ, (y : Space))), (θ, (y : Space))) = P (roundSlowPacketTime ε c₀ (height (a, (θ, (y : Space)))), (y : Space)) :=
      he.self_of_nhds (mem_sphere_zero_iff_norm.mp y.2)
    rw [h₄]
    have h₅ := abs_le.mp h₃
    have h₆ := abs_le.mp h₁
    have h₇ := abs_le.mp hP
    exact abs_le.mpr ⟨by linarith only [h₅.1, h₆.1, h₇.2, hBδ, hκδ, hΓδ₀], by linarith only [h₅.2, h₆.2, h₇.1, hBδ, hκδ, hΓδ₀]⟩
  · have hw : ContDiff ℝ 1 (dampingAmbientWord J G [none]) := contDiff_dampingAmbientWord (n := 1) J hG [none] (by simp)
    have h₃ := along_graph hh₁ hw (x := (θ, (y : Space))) haa hs fun t ht ↦ (hB t ht).2
    obtain ⟨h₄, -, -⟩ := h.outerSlowStart_point hb hk hD ha hΓ (0 : Angles) hGs hy hκ he J
    have h₅ : dampingAmbientWord J (fun z ↦ G z - Gs z) [none] (height (a, (θ, (y : Space))), (θ, (y : Space))) =
        dampingAmbientWord J G [none] (height (a, (θ, (y : Space))), (θ, (y : Space))) -
          dampingAmbientWord J Gs [none] (height (a, (θ, (y : Space))), (θ, (y : Space))) :=
      congrFun (dampingAmbientWord_sub J (k := 2) hG hGs [none] (by simp)) _
    rw [h₅]
    change |2 * dampingAmbientWord J G [none] (height (a₀, (θ, (y : Space))), (θ, (y : Space))) - Ri y| ≤ τ at h₂
    have h₆ := abs_le.mp h₃
    have h₇ := abs_le.mp h₂
    have h₈ := abs_le.mp hW
    exact abs_le.mpr ⟨by linarith only [h₄, h₆.1, h₇.1, h₈.2, hBδ, hΓδ, hΓδ₀, hδ, hτ],
      by linarith only [h₄, h₆.2, h₇.2, h₈.1, hBδ, hΓδ, hΓδ₀, hδ, hτ]⟩

end NLW
