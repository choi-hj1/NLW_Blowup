module

public import NLW.Acoustic.RaySeedJetsMain
import NLW.Acoustic.RaySeedJetsChart
import NLW.Acoustic.BaseFamilySeedEstLocal
import NLW.Radial.CutScale
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the trial fields in the unit of the null sphere

Proposition 6.1, for the descriptions of the phase in Section 6.4. The function on the section of a
field read from the trial ball has small words through order two for all `low < κ ≤ K`, with the
rotations divided by the radius of the null sphere, under the hypotheses of
`exists_eventually_seedInnerFinal_field_le`. The words of all orders near `κ = 1` are in
`RaySeedJetsMain`. -/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

open JoinedParams in
/-- Proposition 6.1: there is a numerical exponent `c` with the following property. Let the
hypotheses `SeedTheory` of the solver hold with the radius `ε ^ Br` of the trial ball, `c + n ≤ Br`,
and with an order `m ≥ 5`. Let `low ≥ 9 / 10`, and let `rd` be a readout with the properties
`RaySeedReadout`. Then for all small `ε`, for odd `p` with `|p - oddExponentParameter ℓ ε| ≤ 1` and
`α = 2 / (p - 1)`, for every field `φ` read from the trial ball and at every point with height `low
< κ ≤ K`, time angles `θ` and unit direction `y`: the function `z ↦ φ (dampingBallMap α L z)` is of
class `C²` at the point, and its words of length at most two, with the rotations divided by the
radius `nullSphereRadius (α L)`, are there at most `ε ^ n`. The threshold for `ε` depends on `ℓ` and
on the bound `Ω₀` of the velocity. -/
theorem exists_eventually_seedInnerFinal_field_le : ∃ c : ℕ, ∀ (Ω₀ : ℝ) {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ {n Br : ℕ}, c + n ≤ Br → ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d b : ℝ}
        (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d b), 5 ≤ m →
        ∀ {low : ℝ}, 9 / 10 ≤ low →
        ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}, RaySeedReadout h low rd →
          ∀ φ ∈ dampingTrialFields h.solver rd, ∀ (θ : Angles) (y : UnitSphere) {κ : ℝ}, low < κ → κ ≤ q.K →
            let x : Phys := (κ, (θ, (y : Space)))
            ContDiffAt ℝ 2 (fun z : Phys ↦ φ (dampingBallMap q.α q.L z)) x ∧
              ∀ v : List AcousticMixedLetter, v.length ≤ 2 →
                |dampingAmbientWord (nullSphereRadius (q.α * q.L)) (fun z : Phys ↦ φ (dampingBallMap q.α q.L z))
                  v x| ≤ q.ε ^ n := by
  obtain ⟨c, h⟩ := exists_eventually_raySeed_trialJet_le
  obtain ⟨C, hC, hword⟩ := exists_raySeedJets_ball_word_le 2
  refine ⟨c + 1, fun Ω₀ ℓ hℓ ↦ ?_⟩
  filter_upwards [h Ω₀ hℓ, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop C,
    tendsto_radialCut_atTop.eventually (eventually_ge_atTop (3 : ℝ))] with ε h hCε hK₃
  rintro p hp hpr q rfl hqℓ hα hΩ n Br hBr P₁ m mid c' y₀ Ev Ed src chirp cap t t' d b hS hm low
    hlow rd hrd φ hφ θ y κ hκ hκK x
  have hαL : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hcap : q.α * q.L * (3 * radialCut q.ε) < 1 := q.cap
  have h₁ : q.α * q.L * 9 ≤ q.α * q.L * (3 * radialCut q.ε) :=
    mul_le_mul_of_nonneg_left (by linarith only [hK₃]) hαL.le
  have hαL₁ : q.α * q.L ≤ 1 / 8 := by linarith only [hcap, h₁, hαL]
  have hκ₁ : q.α * q.L * κ < 1 := by
    have h₂ : κ ≤ 3 * radialCut q.ε := hκK.trans (by
      change radialCut q.ε ≤ _
      linarith only [hK₃])
    exact (mul_le_mul_of_nonneg_left h₂ hαL.le).trans_lt hcap
  have hκ₀ : 0 < low := by linarith only [hlow]
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hx : ‖Real.sinh (radialXi q.α q.L κ) • (y : Space)‖ < Real.sinh (radialXi q.α q.L low) := by
    have h₂ : 0 ≤ Real.sinh (radialXi q.α q.L κ) := Real.sinh_nonneg_iff.mpr
      (radialXi_pos_of_mul_lt_one q.alpha_pos q.L_pos (hκ₀.trans hκ) hκ₁).le
    rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonneg h₂]
    exact Real.sinh_lt_sinh.2 (radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos hκ₀ hκ)
  have hjets := h p hp hpr q rfl hqℓ hα hΩ (n := n + 1)
    (by omega : c + (n + 1) ≤ Br) hS hm hlow hrd φ hφ θ _ hx
  obtain ⟨hreg, hw⟩ := hword q.alpha_pos q.L_pos hαL₁ (by linarith only [hlow, hκ]) hκ₁ le_rfl
    (hrd.contDiff_trial hφ) hjets
  refine ⟨hreg, fun v hv ↦ (hw v hv).trans ?_⟩
  calc C * q.ε ^ (n + 1) ≤ q.ε⁻¹ * q.ε ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hCε (pow_nonneg q.eps_pos.le _)
    _ = q.ε ^ n := by rw [pow_succ', inv_mul_cancel_left₀ q.eps_pos.ne']

end NLW
