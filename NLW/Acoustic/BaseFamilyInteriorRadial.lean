module

public import NLW.Acoustic.GraphTrialSeedFamily
public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.Center
import all NLW.Acoustic.OddExponentParameter
import NLW.Radial.CutScale
import NLW.Radial.HyperboloidCartesian
import NLW.Radial.HyperboloidReference
import NLW.Radial.ScaleLimit
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Input 1 of `GraphJoinFourInputs` from a damping family, for a prescribed odd exponent

Section 3.2, (2.5), Proposition 6.1 and Corollary 6.4. The radial background exists for every `0 < α
< 1`, so the passage from a damping family of seeds to the base family limit and the base inputs
holds for every odd `p` within one of the real exponent parameter, for all small `ε`, and not only
for one exponent chosen by an existence theorem.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- Section 3.2, Proposition 6.1 and Corollary 6.4: for all small `ε` and every odd `p` within one
of the exponent parameter there is a regular radial background `g`, whose slope solves the radial
equation, such that every damping family of seeds over it gives the convergence
`GraphJoinBaseFamilyC48Limit` and the base inputs with one margin for all small damping. -/
theorem eventually_seedDampingFamily_inputs_of_odd {ℓ B c₀ C₀ A : ℝ}
    (hℓ : 0 < ℓ) (hB : 0 ≤ B) (hc₀ : 0 < c₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      let R := fullConeSimilarityRadius α L
      0 < α ∧ 0 < L ∧ α * L < 1 ∧ 0 < K ∧ α * L * K ≤ 1 / 2 ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Even g ∧
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) ∧
        ∀ (δ₁ L₁ L₂ : ℝ) (Ω : Angles) (H d : ℝ → ℝ → ℝ) (fb : ℝ → Slow → ℝ)
          (Gc F : ℝ → Angles × ℝ × Space → ℝ),
          SeedDampingFamily α L K ε δ₁ B c₀ C₀ A L₁ L₂ (conditionalBlowupRadius R) Ω g H d
            fb Gc F →
          1 < R ∧
          GraphJoinBaseFamilyC48Limit (ε⁻¹ • Ω) (conditionalBlowupRadius R)
            (seedDampingBase α L K ε g fb Gc) ∧
          ∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
            GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ R η
              (seedDampingBase α L K ε g fb Gc δ) := by
  have he : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hBlim : Tendsto (fun ε : ℝ ↦ ε * B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const B
  filter_upwards [self_mem_nhdsWithin, eventually_three_lt_radial_scale hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 2,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
    tendsto_radialCut_atTop.eventually_ge_atTop 1,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hBlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    (tendsto_orderedInputs_outerReserve C₀ A).eventually (Iio_mem_nhds hc₀)]
    with ε hε hlarge hpow hε₁ hK₁ hLK hεB hres
  intro p hp hround α L K R
  have hε' : 0 < ε := hε
  have hε₁' : ε < 1 := hε₁
  have hK₁' : 1 ≤ K := hK₁
  have hround' := hround
  unfold oddExponentParameter at hround'
  have hp5 : (5 : ℝ) < p := by linarith only [(abs_le.mp hround').1, hlarge]
  have hα : 0 < α := div_pos two_pos (by linarith only [hp5])
  have hαsq : α ≤ ε ^ 2 := (hpow p hp hround).trans
    (div_le_self (sq_nonneg ε) (by norm_num))
  have hsq : ε ^ 2 < 1 := pow_lt_one₀ hε'.le hε₁' two_ne_zero
  have hα₁ : α < 1 := hαsq.trans_lt hsq
  have hL : 0 < L := mul_pos (pow_pos hε' 2) hℓ
  have hK : 0 < K := radialCut_pos hε'
  have hLK' : L * K < 1 / 2 := hLK
  have hscale : α * L * K ≤ 1 / 2 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_pos hL hK).le hα₁.le).trans hLK'.le
  have hαL : α * L < 1 := by
    have h := le_mul_of_one_le_right (mul_pos hα hL).le hK₁'
    linarith only [h, hscale]
  have hεB' : ε * B < 1 / 3 := hεB
  have hbudget : α * ε * B ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hε'.le hB) hα₁.le).trans
      (hεB'.le.trans (by norm_num))
  have houter : α * (K * C₀ ^ 2 + 4 * A ^ 2) ≤ c₀ / max 1 K := by
    rw [max_eq_right hK₁', le_div_iff₀ hK]
    have hnn : 0 ≤ (K * C₀ ^ 2 + 4 * A ^ 2) * K := by positivity
    have hres' : (ε * K) ^ 2 * C₀ ^ 2 + ε * (ε * K) * (4 * A ^ 2) < c₀ := hres
    calc α * (K * C₀ ^ 2 + 4 * A ^ 2) * K
        = α * ((K * C₀ ^ 2 + 4 * A ^ 2) * K) := by ring
      _ ≤ ε ^ 2 * ((K * C₀ ^ 2 + 4 * A ^ 2) * K) := mul_le_mul_of_nonneg_right hαsq hnn
      _ = (ε * K) ^ 2 * C₀ ^ 2 + ε * (ε * K) * (4 * A ^ 2) := by ring
      _ ≤ c₀ := hres'.le
  obtain ⟨v, hv, hvo, hv0, -, hode, hrange⟩ := exists_regular_radial_slope hα hα₁
  obtain ⟨g, hg, hge, hgv, -, -⟩ := exists_normalized_even_primitive hv hvo 0
  refine ⟨hα, hL, hαL, hK, hscale, g, hg, hge, hgv.symm ▸ hode, ?_⟩
  intro δ₁ L₁ L₂ Ω H d fb Gc F hF
  obtain ⟨hlim, η, hη, hin⟩ := hF.familyInputs (p := p) rfl hεB'.le hbudget houter hg hge
    (fun κ _ ang ↦ seedRadialPotential_match hα hge κ ang)
    (hyperboloidReferenceHeight_interior_premises hg hge (by
      rw [hgv]
      exact fun t ht ↦ radial_slope_gap hα hα₁ hv0
        (fun x hx ↦ ⟨(hrange x hx).1, (hrange x hx).2.1⟩) ht))
  exact ⟨one_lt_fullConeSimilarityRadius hα hL hαL, hlim, η, hη, δ₁, hF.cap_pos, hin⟩

end NLW
