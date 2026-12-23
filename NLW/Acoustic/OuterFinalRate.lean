module

public import NLW.Acoustic.OuterFinalPrimitive
public import NLW.Acoustic.OuterExactGraph
public import NLW.Acoustic.SeedTaperActual
import all NLW.Acoustic.OuterExactGraph
import NLW.Acoustic.OuterExpansionPrimitive
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rate of the graphs of the actual histories

Section 4.1, (4.6), (4.8): `∂_s B = -1 + O(ε)`. The bound for `ε` depends on the angular parameters,
the extension of the outgoing profile and the bounds of the envelopes only.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

/-- The rate of a smooth height which is on the sphere, for `s₁ < s < 3 / 2`, the graph height of a history with a correction `e`: for all small `ε` it is within `1 / 2` of `-1`. The
correction and `ε² ∂_s e` are at most `ε⁻¹` for `s₁ < s ≤ ε²`; for `s₁ ≥ ε²` this condition is empty. -/
theorem SeedTaperHistory.exists_outerFinal_rate {N Λ : ℕ} (hN₁ : 1 ≤ N) (hΛ₁ : 0 < Λ) {η : ℝ} (hη : 0 < η)
    (hadm : OuterGlobalCapAdmissible N Λ η) {Be : ℕ → ℝ} (hBe : ∀ j, 0 ≤ Be j) : ∃ ε₁ > (0 : ℝ),
      ∀ {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), H.HasTraces Be → ∀ u : H.Index, u.eps ≤ ε₁ →
      ∀ {s₁ c₀ : ℝ} {Hs : Angles × Space → ℝ} {e height : Phys → ℝ}, ContDiff ℝ ∞ Hs → ContDiff ℝ ∞ e → ContDiff ℝ ∞ height →
      (∀ s, s₁ < s → s ≤ u.eps ^ 2 → ∀ (θ : Angles) (y : UnitSphere), |e (s, (θ, (y : Space)))| ≤ (u.eps)⁻¹ ∧
        |u.eps ^ 2 * fderiv ℝ e (s, (θ, (y : Space))) (1, (0, 0), 0)| ≤ (u.eps)⁻¹) →
      (∀ t ∈ Ioo s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps c₀
        (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∀ t ∈ Ioo s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        |fderiv ℝ height (t, (θ, (y : Space))) (1, (0, 0), 0) + 1| ≤ 1 / 2 := by
  obtain ⟨M, hM, hprim⟩ := exists_outerFinal_primitive_bound hη hadm hN₁ hΛ₁ (hBe 1)
  obtain ⟨D, hD₀, hD⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨(2 * (M + D + 1))⁻¹, by positivity, ?_⟩
  intro hN hΛ aStar d r H hB u hu s₁ c₀ Hs e height hHs he hh heb heq t ht θ y
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have henv (k y) : ‖fderiv ℝ ((H.packet u).envelope k) y‖ ≤ Be 1 := by
    have h := hB.envelope u k 1 y
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h
  have hQ : ContDiff ℝ ∞ (outerGlobalPrimitive (H.packet u) u.eps η hη) := contDiff_outerGlobalPrimitive _ hη hadm hN₁ hΛ₁ _
  have h₁ := abs_outerExactGraphHeight_time_le (c₀ := c₀) hQ hHs he hε (inv_pos.mpr hε).le hD (t, (θ, (y : Space)))
    (hprim (H.packet u) henv u.eps hε hε₁ _).2 (fun h ↦ (heb t ht.1 h θ y).1) (fun h ↦ (heb t ht.1 h θ y).2)
  have hgs : ContDiff ℝ ∞ (outerExactGraphHeight u.eps c₀ (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e) :=
    (contDiff_baseFamilyOuterHeight u.eps c₀ hQ hHs).sub
      (contDiff_const.mul (((contDiff_outerExactGraphCutoff u.eps).comp contDiff_fst).mul he))
  have hline : HasDerivAt (fun s : ℝ ↦ ((s, (θ, (y : Space))) : Phys)) (1, (0, 0), 0) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (θ, (y : Space)))
  have h₂ := (hh.differentiable (by simp) (t, (θ, (y : Space)))).hasFDerivAt.comp_hasDerivAt t hline
  have h₃ := (hgs.differentiable (by simp) (t, (θ, (y : Space)))).hasFDerivAt.comp_hasDerivAt t hline
  have h₄ : fderiv ℝ height (t, (θ, (y : Space))) (1, (0, 0), 0) = fderiv ℝ (outerExactGraphHeight u.eps c₀
      (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e) (t, (θ, (y : Space))) (1, (0, 0), 0) := by
    refine h₂.unique (h₃.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact heq s hs θ y
  rw [h₄]
  refine h₁.trans ?_
  have h₅ : u.eps * M + u.eps ^ 2 * ((D + 1) * (u.eps)⁻¹) = u.eps * (M + D + 1) := by
    field_simp
    ring
  rw [h₅]
  have h₆ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ M + D + 1)
  refine h₆.trans_eq ?_
  field_simp

end NLW
