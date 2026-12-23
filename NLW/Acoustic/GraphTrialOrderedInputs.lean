module

public import NLW.Acoustic.GraphTrialScaledInputs
import NLW.Radial.CutScale
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Base inputs (A) with the parameters chosen in the paper order

**Order of the parameters in the paper.**

* (2.5): the paper takes `L = ε²L₀`, `κ₊ = ε^{-1/32}` and only those `ε` for which `p = 1 + 2L
  e^{1/ε}` is an odd integer. Here, for a fixed `ℓ > 0` (the constant `L₀`) and small `ε > 0`, one
  takes `L = ε²ℓ`, `p` a nearest odd integer to `1 + 2L e^{1/ε}` and `K = ε^{-1/32}`. Thus `p` and
  `α = 2/(p-1)` are *functions of* `ε`, not independent parameters.
* Proposition 6.1: the phase inside the cone is an exact solution for `0 ≤ δ ≤ δ_*`, obtained by a
  contraction for small `ε` and then small `δ_*`.
* Corollary 6.4 and Theorem 2: this solution extends across the light cone, for all sufficiently
  small `ε` with (2.5).
* Theorem 2: the bound `δ_*` is chosen after `ε` and `p`, and there are solutions `ψ_δ` of `ℬ_δ(ψ_δ)
  = 0` for `0 ≤ δ ≤ δ_*`.
* Table 1, row 8: after `ε` one chooses the bounds `δ_*` and `γ_*`, and then `0 < δ ≤ δ_*` with
  `200δ ≤ γ_*`.

So the order is `ℓ`, then `B` and the budget constants, then `ε` small (which fixes
`p, α, L, K`), and only then `δ ∈ (0, δ_*(ε)]`.

**Averaging obstruction (remark).** Averaging the divergence form of the frozen equation
over the torus of the two time angles on a fixed interior annulus and subtracting the
undamped radial background leaves `δ · c = O(α ε B)` with `c > 0` from the background. Hence
a correction with budget `B` at departure size `ε` can exist only for `δ = O(α ε B)`; the
hypotheses cannot hold in the order `∀ δ > 0, ∀ B, ∀ᶠ ε → 0`. This is a remark, which is not
formalized and not used.

**Results.**

* `eventually_graphJoinBaseInputs_of_orderedScaledCorrection`: for all small `ε` the rounded odd
  exponent `p = p(ε)` exceeds the fixed endpoint threshold `conditionalBlowupThreshold`, and *then*,
  for every `δ` and every scaled correction datum at this `(ε, δ)`, the group (A) predicate
  `GraphJoinBaseInputs` holds. No smallness of `δ` is needed by the packaging; the `δ`-dependence is
  entirely in the existence of the correction data (Proposition 6.1 and Corollary 6.4), which is
  quantified after `ε`.
* `eventually_exists_deltaStar_graphJoinBaseInputs`: the same with the literal shape
  "there is `δ_* > 0` such that for all `δ ∈ (0, δ_*)`".
* `zero_correction_budget`: satisfiability test at `δ = 0`: the zero correction meets the
  interior correction budget for every `B ≥ 0`; together with
  `seedRadialPotential_background_outer_budget` this checks the budgets of the undamped
  background.

**Consistency of the order with the endpoint.** The threshold `p₀ =
conditionalBlowupThreshold` comes from `exists_forward_blowup_of_periodic_graph_base_punctured`
whose statement is `∃ p₀, … ∀ p ≥ p₀, … ∀ δ > 0, …`: `p₀` is independent of `δ`, `ε` and
of all base data. Since `p(ε) → ∞`, the condition `p₀ ≤ p` is one more smallness condition
on `ε`, proved here. There is no circular dependence between `p`, `ε` and `δ`.
-/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The scaled outer reserve tends to zero: `(εK)² C₀² + ε (εK) 4A² → 0`. -/
theorem tendsto_orderedInputs_outerReserve (C₀ A : ℝ) :
    Tendsto (fun ε : ℝ ↦ (ε * radialCut ε) ^ 2 * C₀ ^ 2 +
      ε * (ε * radialCut ε) * (4 * A ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := ((tendsto_mul_radialCut_zero.pow 2).mul_const (C₀ ^ 2)).add
    ((he.mul tendsto_mul_radialCut_zero).mul_const (4 * A ^ 2))
  convert h using 2
  ring

/-- The fixed endpoint threshold is positive. -/
theorem conditionalBlowupThreshold_pos : (0 : ℝ) < conditionalBlowupThreshold := by
  have h := seven_le_conditionalBlowupThreshold
  exact_mod_cast (show 0 < conditionalBlowupThreshold by omega)

/-- **Group (A) with the paper order of parameters** (Table 1, Proposition 6.1 and Corollary 6.4).
Fix `ℓ > 0`, the correction budget `B ≥ 0` and the scaled outer budget constants `c₀ > 0`, `C₀ ≥ 0`,
`A`. For all sufficiently small `ε > 0`, the rounded odd exponent `p` of (2.5) is at least the
endpoint threshold `conditionalBlowupThreshold`, the regular radial background `g` exists, and
afterwards, for every `δ` and every scaled correction datum at this `(ε, δ)`, the glued base
satisfies `GraphJoinBaseInputs` on the full-cone ball. -/
theorem eventually_graphJoinBaseInputs_of_orderedScaledCorrection {ℓ B c₀ C₀ A : ℝ}
    (hℓ : 0 < ℓ) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ p : ℕ, Odd p ∧ conditionalBlowupThreshold ≤ p ∧
        |(p : ℝ) - (1 + 2 * (ε ^ 2 * ℓ) * Real.exp (1 / ε))| ≤ 1 ∧
        ∃ v g : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Odd v ∧
          (∀ x ≠ 0, HasDerivAt v (radialField (2 / ((p : ℝ) - 1)) x (v x)) x) ∧
          ContDiff ℝ ∞ g ∧ Function.Even g ∧ deriv g = v ∧
          ∀ (δ L₁ L₂ : ℝ) (Ω : Angles) (H d : ℝ → ℝ) (fb : Slow → ℝ)
            (Gc F : Angles × ℝ × Space → ℝ),
            GluedSeedScaledCorrectionData (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) ε δ
              B c₀ C₀ A L₁ L₂ Ω H d (seedRadialPotential (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) g)
              (hyperboloidReferenceHeight g) fb Gc F →
            ∃ η, GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ
              (fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ)) η
              (graphTrialGluedBase (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) ε
                (hyperboloidReferenceHeight g) fb Gc) := by
  have hp0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 2 / (conditionalBlowupThreshold : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos two_pos conditionalBlowupThreshold_pos))
  filter_upwards [eventually_exists_graphTrialSeedBackground (m := 1) (M := 0) (A := 0)
      hℓ hB one_pos, eventually_rounded_radial_scale_le_pow hℓ 2,
    tendsto_radialCut_atTop.eventually_ge_atTop 1,
    (tendsto_orderedInputs_outerReserve C₀ A).eventually (Iio_mem_nhds hc₀), hp0]
    with ε hbg hpow hK1 hres hεp
  obtain ⟨p, hodd, hp5, hround, hε, hα, -, hαε, hL, hK, hαL, hscale, hsmall, hbudget, -,
    v, g, hv, hvo, hode, -, hg, hge, hgv, -, -, -, hGb, hgap, -⟩ := hbg
  have hp5' : (5 : ℝ) < p := by exact_mod_cast hp5
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp5']
  have hround' : |1 / (2 / ((p : ℝ) - 1)) - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 := by
    rw [one_div_div]
    obtain ⟨h1, h2⟩ := abs_le.mp hround
    rw [abs_le]
    constructor <;> linarith only [h1, h2]
  have hα2 := hpow _ hα hround'
  have hlt : (2 : ℝ) / ((p : ℝ) - 1) < 2 / (conditionalBlowupThreshold : ℝ) :=
    hαε.trans_lt hεp
  have hlt' := (div_lt_div_iff_of_pos_left two_pos hp1 conditionalBlowupThreshold_pos).mp hlt
  have hle : (conditionalBlowupThreshold : ℝ) ≤ p := by linarith only [hlt']
  have hm : 0 < c₀ / max 1 (radialCut ε) := div_pos hc₀ (one_pos.trans_le (le_max_left _ _))
  have houter : 2 / ((p : ℝ) - 1) * (radialCut ε * C₀ ^ 2 + 4 * A ^ 2) ≤
      c₀ / max 1 (radialCut ε) := by
    rw [max_eq_right hK1, le_div_iff₀ hK]
    have hnn : 0 ≤ (radialCut ε * C₀ ^ 2 + 4 * A ^ 2) * radialCut ε := by positivity
    have hres' : (ε * radialCut ε) ^ 2 * C₀ ^ 2 + ε * (ε * radialCut ε) * (4 * A ^ 2) < c₀ :=
      hres
    calc 2 / ((p : ℝ) - 1) * (radialCut ε * C₀ ^ 2 + 4 * A ^ 2) * radialCut ε
        = 2 / ((p : ℝ) - 1) * ((radialCut ε * C₀ ^ 2 + 4 * A ^ 2) * radialCut ε) := by ring
      _ ≤ ε ^ 2 * ((radialCut ε * C₀ ^ 2 + 4 * A ^ 2) * radialCut ε) :=
        mul_le_mul_of_nonneg_right hα2 hnn
      _ = (ε * radialCut ε) ^ 2 * C₀ ^ 2 + ε * (ε * radialCut ε) * (4 * A ^ 2) := by ring
      _ ≤ c₀ := hres'.le
  refine ⟨p, hodd, by exact_mod_cast hle, hround, v, g, hv, hvo, hode, hg, hge, hgv, ?_⟩
  intro δ L₁ L₂ Ω H d fb Gc F h
  have h1 := h.toGluedSeedCorrectionData hc₀.le hC₀
  exact (gluedSeedData_of_correction hα hL hαL hK hscale hε hB hsmall hbudget hm houter hC₀
    hg hge hGb hgap h1).graphJoinBaseInputs_fullCone

/-- The literal ordered form: for all small `ε` (fixing `p`, `g`) there is `δ_* > 0` such that for
every `δ ∈ (0, δ_*)` and every scaled correction datum at `(ε, δ)`, group (A) holds. Here `δ_* = 1`;
the true restriction `δ ≤ δ_*(ε)` of Theorem 2 is a restriction on the *existence* of correction
data, not on the packaging. -/
theorem eventually_exists_deltaStar_graphJoinBaseInputs {ℓ B c₀ C₀ A : ℝ}
    (hℓ : 0 < ℓ) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ p : ℕ, Odd p ∧ conditionalBlowupThreshold ≤ p ∧
        ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Even g ∧
          ∃ δstar : ℝ, 0 < δstar ∧ ∀ δ ∈ Ioo 0 δstar,
          ∀ (L₁ L₂ : ℝ) (Ω : Angles) (H d : ℝ → ℝ) (fb : Slow → ℝ)
            (Gc F : Angles × ℝ × Space → ℝ),
            GluedSeedScaledCorrectionData (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) ε δ
              B c₀ C₀ A L₁ L₂ Ω H d (seedRadialPotential (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) g)
              (hyperboloidReferenceHeight g) fb Gc F →
            ∃ η, GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ
              (fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ)) η
              (graphTrialGluedBase (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) ε
                (hyperboloidReferenceHeight g) fb Gc) := by
  filter_upwards [eventually_graphJoinBaseInputs_of_orderedScaledCorrection
    (A := A) hℓ hB hc₀ hC₀] with ε hε
  obtain ⟨p, hodd, hp, -, -, g, -, -, -, hg, hge, -, hmain⟩ := hε
  exact ⟨p, hodd, hp, g, hg, hge, 1, one_pos, fun δ _ ↦ hmain δ⟩

/-- **Satisfiability test at `δ = 0`** (Section 6.1). The zero correction meets the interior
correction budget of `GluedSeedScaledCorrectionData` for every `B ≥ 0`. -/
theorem zero_correction_budget {α L K ε B : ℝ} {Ω : Angles} (hB : 0 ≤ B) :
    ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ (0 : Slow → ℝ) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B := by
  intro θ y _ corr x
  have hc : corr = fun _ ↦ 0 := rfl
  have hgrad : gradient (fun u : Space ↦ corr (0, u)) x = 0 := by
    simp only [hc, gradient, fderiv_const_apply, map_zero]
  have hnorm : ‖hyperboloidDualVector x 0‖ = 0 := by
    have h := norm_hyperboloidDualVector_sq x 0
    simp only [norm_zero, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, pow_eq_zero_iff] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [hgrad, hnorm]
    exact hB
  · rw [hc, fderiv_const_apply]
    simpa using hB

end NLW
