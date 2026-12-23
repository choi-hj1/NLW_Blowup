module

public import NLW.Acoustic.SeedInnerFinalField
public import NLW.Acoustic.SeedFixedPointLow
public import NLW.Acoustic.SeedSourceActualMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The words of the trial fields for the parameters of a history

Proposition 6.1. For the parameters `q` which belong to a pair of an `ε` and an odd exponent of an
inward history, the fields read from the trial ball satisfy the two bounds which the inner part of
the outer comparison needs above the height `seedFixedPointLow M₁ C₀ ε`, under the hypotheses of
`exists_seedInnerFinal_trial`. -/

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
/-- Proposition 6.1, for the parameters of a history. For every order `k ≥ 2` there is an exponent
`c`, which depends on `k` only, with the following property. Fix the angular parameters with `ℓ > 0`
and the numbers `M₁, C₀ ≥ 0`, and put `low = seedFixedPointLow M₁ C₀ ε`. For all small `ε`,
uniformly in the history and in the odd exponent, let `q` be the parameters of the pair `u`. Let the
hypotheses `SeedTheory` of the solver hold with the radius `ε ^ Br` of the trial ball, `c + n ≤ Br`,
and with an order at least `k + 3`, and let `rd` be a readout of class `C^k` which is bounded by the
slots through order two and has the values of the smooth fields above the height `low`. Then for
every field `φ` read from the trial ball, over the sphere:

* for `low < κ ≤ 2` the function `z ↦ φ (dampingBallMap α L z)` is of class `C^k`, and its words
  through order `k`, with the rotations divided by `J`, are at most `ε ^ n`, where `ε J` is the
  radius of the sphere;
* for `low < κ ≤ K` it is of class `C²`, and its words through order two, with the rotations divided
  by the radius of the sphere, are at most `ε ^ 5`. -/
theorem exists_seedInnerFinal_trial (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℕ, ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar : ℝ},
    0 < seedTaperEll N Λ aStar → ∀ {M₁ C₀ : ℝ}, 0 ≤ M₁ → 0 ≤ C₀ → ∃ δ > (0 : ℝ), ∀ {d : ℝ} {r : ℕ}
      (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index), u.eps < δ → ∀ q : JoinedParams, H.SeedSourceMatch u q →
      ∀ {n Br : ℕ}, c + n ≤ Br → ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d' b : ℝ}
        (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d' b), k + 3 ≤ m →
      ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)},
        (∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L (seedFixedPointLow M₁ C₀ u.eps)) →
          graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z = (q.readBall v.1 : Slow → ℝ) z) →
        (∀ v, ContDiff ℝ k (graphTrialSeedLift (rd v))) →
        (∃ C : ℝ, ∀ v, ∀ i ≤ 2, ∀ z : Slow, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd v)) z‖ ≤ C * ‖v‖) →
      ∀ φ ∈ dampingTrialFields h.solver rd,
        let f : Phys → ℝ := fun z ↦ φ (dampingBallMap u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) z)
        (∀ {J : ℝ}, u.eps * J = u.radius → ∀ κ : ℝ, seedFixedPointLow M₁ C₀ u.eps < κ → κ ≤ 2 →
          ∀ (θ : Angles) (y : UnitSphere), ContDiffAt ℝ k f (κ, (θ, (y : Space))) ∧
            ∀ v : List AcousticMixedLetter, v.length ≤ k →
              |dampingAmbientWord J f v (κ, (θ, (y : Space)))| ≤ u.eps ^ n) ∧
        ∀ κ : ℝ, seedFixedPointLow M₁ C₀ u.eps < κ → κ ≤ radialCut u.eps → ∀ (θ : Angles) (y : UnitSphere),
          ContDiffAt ℝ 2 f (κ, (θ, (y : Space))) ∧ ∀ v : List AcousticMixedLetter, v.length ≤ 2 →
            |dampingAmbientWord u.radius f v (κ, (θ, (y : Space)))| ≤ u.eps ^ 5 := by
  obtain ⟨c₁, h₁⟩ := exists_eventually_raySeedJets_trial_word_le k
  obtain ⟨c₂, h₂⟩ := exists_eventually_seedInnerFinal_field_le
  refine ⟨c₁ + c₂ + 5, fun {N Λ hN hΛ aStar} hℓ {M₁ C₀} hM₁ hC₀ ↦ ?_⟩
  let Ω : Angles := (2 * Real.pi)⁻¹ • angularTime N
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((h₁ (|Ω.1| + |Ω.2|) hℓ).and
    ((h₂ (|Ω.1| + |Ω.2|) hℓ).and (eventually_seedFixedPointLow hM₁ hC₀)))
  refine ⟨δ, hδ, fun {d r} H u hu q hq {n Br} hBr {P₁ m mid c' y₀ Ev Ed src chirp cap t t' d' b} hS hm {rd} hval hreg hbd φ hφ ↦ ?_⟩
  obtain ⟨h₁, h₂, -, -, hlow, -⟩ := h ⟨u.eps_pos, hu⟩
  have hrd : RaySeedReadout hS (seedFixedPointLow M₁ C₀ u.eps) rd :=
    ⟨fun v ↦ (hreg v).of_le (by exact_mod_cast hk), hbd, hval⟩
  have hΩ : |q.Ω.1| + |q.Ω.2| ≤ |Ω.1| + |Ω.2| := by rw [hq.omega]
  intro f
  have hf : f = fun z : Phys ↦ φ (dampingBallMap q.α q.L z) := by rw [hq.alpha, hq.scale]
  rw [hf]
  constructor
  · intro J hJ κ hκ hκ₂ θ y
    have h₃ := h₁ u.exponent u.odd_exponent u.abs_exponent_sub_le q hq.eps hq.ell hq.alpha hΩ (n := n) (Br := Br)
      (by omega) hS hm hlow hrd hreg φ hφ (J := J) (by rw [hq.eps, hq.radius, hJ]) θ y hκ hκ₂
    rw [hq.eps] at h₃
    exact h₃
  · intro κ hκ hκK θ y
    have h₃ := h₂ u.exponent u.odd_exponent u.abs_exponent_sub_le q hq.eps hq.ell hq.alpha hΩ (n := 5) (Br := Br)
      (by omega) hS (by omega) hlow hrd φ hφ θ y hκ (by rw [hq.cut]; exact hκK)
    rw [hq.eps, hq.radius] at h₃
    exact h₃

end NLW
