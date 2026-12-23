module

public import NLW.Acoustic.OuterPhaseTerm
public import NLW.Acoustic.OuterPhasePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive part of the radial coefficient

Theorem 2, the first inequality of (2.11). The radial derivative of the phase is that of the radial
part up to `C ε` times the decay of the waves and small terms, so that `κ - 1 / R ≤ C₁ ε` also for
large `κ`, where a factor `κ²` is lost. -/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε K c Λ M δ η' κ : ℝ} {s : Finset ι} {Φ : ι → Profile × ℝ → ℝ}
  {ϑ : ι → Profile → ℝ} {F E : Profile → ℝ} {g : ℝ → ℝ} {n : UnitSphere}

/-- The derivative in `κ` of a profile which near the point is a radial function, the leading
primitive `ε² Σ Φᵢ(q, ϑᵢ(q))` and a remainder `E`. The difference to the radial part is at most
`4 c δ ε` from the fast derivatives, `4 M K ε²` from the slow ones and the derivative `η'` of the
remainder. -/
theorem abs_outerPhase_radial_sub_le (hε : 0 < ε) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hK : 0 ≤ K) (hg : DifferentiableAt ℝ g κ)
    (hΦ : ∀ i ∈ s, OuterPhaseTermBound J ε K (Φ i) (ϑ i) (0, κ, (n : Space)))
    (hw : OuterPhaseWaveSize c Λ M δ s fun i ↦ outerPhaseWaveAt J ε (Φ i) (ϑ i) (0, κ, (n : Space)))
    (hE : DifferentiableAt ℝ E (0, κ, (n : Space)))
    (hE' : |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ η')
    (hF : F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ g q.2.1 +
      ∑ i ∈ s, ε ^ 2 * outerPhaseProfile (Φ i) (ϑ i) q + E q) :
    |fderiv ℝ F (0, κ, (n : Space)) (0, 1, 0) - deriv g κ| ≤
      4 * c * δ * ε + 4 * M * K * ε ^ 2 + η' := by
  set p : Profile := (0, κ, (n : Space)) with hp
  let π : Profile →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  have h₁ : HasFDerivAt (fun q : Profile ↦ g q.2.1) (deriv g κ • π) p :=
    HasDerivAt.comp_hasFDerivAt p (f := fun q : Profile ↦ q.2.1) hg.hasDerivAt π.hasFDerivAt
  have hterm (i : ι) (hi : i ∈ s) : HasFDerivAt (fun q ↦ ε ^ 2 * outerPhaseProfile (Φ i) (ϑ i) q)
      (ε ^ 2 • fderiv ℝ (outerPhaseProfile (Φ i) (ϑ i)) p) p :=
    (((hΦ i hi).profile.comp p (contDiffAt_id.prodMk (hΦ i hi).phase)).differentiableAt
      (by simp)).hasFDerivAt.const_mul (ε ^ 2)
  have h₂ := ((h₁.add (HasFDerivAt.fun_sum hterm)).add hE.hasFDerivAt).congr_of_eventuallyEq hF
  have h₃ : fderiv ℝ F p (0, 1, 0) - deriv g κ =
      ∑ i ∈ s, ε ^ 2 * fderiv ℝ (outerPhaseProfile (Φ i) (ϑ i)) p (0, 1, 0) + fderiv ℝ E p (0, 1, 0) := by
    rw [h₂.fderiv, add_apply, add_apply, sum_apply]
    change deriv g κ * 1 + _ + _ - deriv g κ = _
    rw [mul_one, add_assoc, add_sub_cancel_left]
    rfl
  have hΛ₂ : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have h₄ : ∀ i ∈ s, |ε ^ 2 * fderiv ℝ (outerPhaseProfile (Φ i) (ϑ i)) p (0, 1, 0)| ≤
      c * δ * ε / M + K * ε ^ 2 := fun i hi ↦ by
    have hb := hΦ i hi
    set w := outerPhaseWaveAt J ε (Φ i) (ϑ i) p with hwi
    have e₁ : ε ^ 2 * fderiv ℝ (outerPhaseProfile (Φ i) (ϑ i)) p (0, 1, 0) =
        ε * (w.radial * w.first) + ε ^ 2 * fderiv ℝ (Φ i) (p, ϑ i p) ((0, 1, 0), 0) := by
      rw [fderiv_outerPhaseProfile (hb.profile.differentiableAt (by simp))
        (hb.phase.differentiableAt (by simp))]
      change _ = ε * (ε * fderiv ℝ (ϑ i) p (0, 1, 0) * fderiv ℝ (Φ i) (p, ϑ i p) (0, 1)) + _
      ring
    have e₂ : |w.radial * w.first| ≤ c * δ / M := by
      rw [abs_mul]
      refine ((mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)).trans
        (hw.velocity i hi)).trans ?_
      exact div_le_div_of_nonneg_left (mul_nonneg hc hδ) hM (le_mul_of_one_le_left hM.le hΛ₂)
    have e₃ : |fderiv ℝ (Φ i) (p, ϑ i p) ((0, 1, 0), 0)| ≤ K := by
      have h := hb.slow 0 1 0
      simpa using h
    rw [e₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul ε, abs_mul (ε ^ 2), abs_of_pos hε, abs_of_pos (pow_pos hε 2)]
    have e₄ := mul_le_mul_of_nonneg_left e₂ hε.le
    have e₅ := mul_le_mul_of_nonneg_left e₃ (pow_pos hε 2).le
    have e₆ : ε * (c * δ / M) = c * δ * ε / M := by ring
    linarith only [e₄, e₅, e₆]
  have h₅ : |∑ i ∈ s, ε ^ 2 * fderiv ℝ (outerPhaseProfile (Φ i) (ϑ i)) p (0, 1, 0)| ≤
      4 * c * δ * ε + 4 * M * K * ε ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h₄).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (s.card : ℝ) * (c * δ * ε / M + K * ε ^ 2) ≤ 4 * M * (c * δ * ε / M + K * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hw.card (by positivity)
      _ = _ := by field_simp
  rw [h₃]
  exact (abs_add_le _ _).trans (add_le_add h₅ hE')

/-- The first inequality of (2.11) on the inward side, `κ > 0`, where `R` is at least `1 / (2 κ)`.
The radial part satisfies `κ (2 κ g' - 1) ≤ a ε`, the decay of the waves `κ² δ ≤ 2`, and the small
terms `κ² M K ε ≤ 1` and `κ² η' ≤ ε`. The constant is `2 a + 32 c + 20`. -/
theorem outerPhase_defect_inward {a : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hR : 1 / (2 * κ) ≤ phaseGraphRadial F (0, κ, (n : Space)))
    (hF : |fderiv ℝ F (0, κ, (n : Space)) (0, 1, 0) - deriv g κ| ≤
      4 * c * δ * ε + 4 * M * K * ε ^ 2 + η')
    (hg : κ * (2 * κ * deriv g κ - 1) ≤ a * ε) (hδ : κ ^ 2 * δ ≤ 2) (hK : κ ^ 2 * (M * K * ε) ≤ 1)
    (hη : κ ^ 2 * η' ≤ ε) :
    max (κ - 1 / phaseGraphRadial F (0, κ, (n : Space))) 0 ≤ (2 * a + 32 * c + 20) * ε := by
  refine outerPhase_coefficient_far hκ hR (by positivity) ?_
  rw [le_div_iff₀ (by positivity)]
  have h₁ := (abs_le.mp hF).2
  change (κ * (2 * fderiv ℝ F (0, κ, (n : Space)) (0, 1, 0)) - 1) * (2 * κ) ≤ _
  have h₂ : κ ^ 2 * (fderiv ℝ F (0, κ, (n : Space)) (0, 1, 0) - deriv g κ) ≤
      κ ^ 2 * (4 * c * δ * ε + 4 * M * K * ε ^ 2 + η') := mul_le_mul_of_nonneg_left h₁ (sq_nonneg κ)
  have h₃ : κ ^ 2 * δ * (4 * c * ε) ≤ 2 * (4 * c * ε) := mul_le_mul_of_nonneg_right hδ (by positivity)
  have h₄ : κ ^ 2 * (M * K * ε) * (4 * ε) ≤ 1 * (4 * ε) := mul_le_mul_of_nonneg_right hK (by positivity)
  linarith only [h₂, h₃, h₄, hg, hη]

/-- The first inequality of (2.11) for `κ ≤ 1` and `R ≥ 1 / 2`: the radial part satisfies `2 g' ≤ 1
+ a ε`, the waves have `δ ≤ 2`, and the small terms are at most `M K ε ≤ 1` and `η' ≤ ε`.
-/
theorem outerPhase_defect_outgoing {a : ℝ} (hε : 0 < ε) (hκ : κ ≤ 1) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hR : 1 / 2 ≤ phaseGraphRadial F (0, κ, (n : Space)))
    (hF : |fderiv ℝ F (0, κ, (n : Space)) (0, 1, 0) - deriv g κ| ≤
      4 * c * δ * ε + 4 * M * K * ε ^ 2 + η')
    (hg : 2 * deriv g κ ≤ 1 + a * ε) (hδ : δ ≤ 2) (hK : M * K * ε ≤ 1) (hη : η' ≤ ε) :
    max (κ - 1 / phaseGraphRadial F (0, κ, (n : Space))) 0 ≤ (3 * (a + 16 * c + 10)) * ε := by
  refine outerPhase_coefficient_near (a := a + 16 * c + 10) (by positivity) hε.le hR ?_ ?_ le_rfl
  · have h₁ := (abs_le.mp hF).2
    change 2 * fderiv ℝ F (0, κ, (n : Space)) (0, 1, 0) ≤ _
    have h₂ : δ * (4 * c * ε) ≤ 2 * (4 * c * ε) := mul_le_mul_of_nonneg_right hδ (by positivity)
    have h₃ : M * K * ε * (4 * ε) ≤ 1 * (4 * ε) := mul_le_mul_of_nonneg_right hK (by positivity)
    linarith only [h₁, h₂, h₃, hg, hη]
  · have : 0 ≤ (a + 16 * c + 10) * ε := by positivity
    linarith only [this, hκ]

end NLW
