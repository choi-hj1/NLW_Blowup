module

public import NLW.Acoustic.RaySeedActualReadout
public import NLW.Acoustic.JoinedLinearSeedRead
public import NLW.Acoustic.JoinedLinearSeedLocalBounds
public import NLW.Acoustic.GraphFullConeMargin

import NLW.Acoustic.BaseFamilySeedEstLocal
import NLW.Acoustic.BaseFamilySeedInputsField
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The jets of the ball fields of the actual seed

The contraction in the proof of Proposition 6.1. The ball fields of the seed are read from the trial
ball of radius `ε ^ Br` of the solver from the joined linear theory. Five derivatives in the
hyperbolic charts are bounded in the square mean by the localized norms with a polynomial loss, and
Sobolev embedding on the charts gives the jets of order at most two. Hence these jets have any
prescribed size `ε ^ n` if `Br` is large. The loss `ε ^ (-c)` is numerical, so that `Br` can be
chosen after `n`. No norm over the whole sphere is used, and the estimate holds up to `κ = 0.9`, so
the collar `3 K / 4 ≤ κ ≤ K` needs no separate argument.

* `exists_eventually_raySeed_smoothJet_le`: the jets of smooth joined fields.
* `RaySeedReadout`: the properties of the readout.
* `exists_eventually_raySeed_trialJet_le`: the jets of the trial fields for `κ > low`.
* `raySeed_ball_of_jet_le`: the form used along the rays.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- Section 6.1: there is an exponent `c` such that for all small `ε`, at every center `a` with `κ ≥
0.88`, the derivatives of order at most two of the function of a smooth joined field, in the
hyperbolic chart centered at `a`, are at most `ε ^ (-c)` times the localized norm of order `m ≥ 5`
of one center of the sphere. The exponent is numerical; the threshold for `ε` depends on `ℓ` and on
the bound `Ω₀` of the velocity. -/
theorem exists_eventually_raySeed_smoothJet_le : ∃ c : ℕ, ∀ (Ω₀ : ℝ) {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ (y₀ : UnitSphere) (θ : Angles) (a : Space), ‖a‖ ≤ q.seedCoreRadius → ∃ y : UnitSphere,
          ∀ {m : ℕ}, 5 ≤ m → ∀ z : q.fieldSpace, ∀ i ≤ 2,
            ‖seedHyperbolicJet i (q.readBall z.1 : Slow → ℝ) θ a‖ ≤
              q.ε⁻¹ ^ c * q.fieldNorm (some y) (q.fieldJet m (some y₀) z) := by
  obtain ⟨c, h⟩ := exists_eventually_seedLocalJetEnergy_le (2 + 3)
  obtain ⟨C, hC, hsob⟩ := exists_seedHyperbolicJet_le_localEnergy 2 (r := 1 / 60) (by norm_num)
  refine ⟨c + 1, fun Ω₀ ℓ hℓ ↦ ?_⟩
  filter_upwards [h Ω₀ hℓ, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop C] with ε h hCε
  rintro p hp hpr q rfl hqℓ hα hΩ y₀ θ a ha
  obtain ⟨y, hy⟩ := h p hp hpr q rfl hqℓ hα hΩ y₀ θ a ha
  refine ⟨y, fun {m} hm z i hi ↦ ?_⟩
  have hε₀ : 0 ≤ q.ε⁻¹ ^ c := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
  have hn : 0 ≤ q.fieldNorm (some y) (q.fieldJet m (some y₀) z) := q.slotNorm_nonneg _ _
  have hs : ContDiff ℝ (2 + 3 : ℕ) (q.readBall z.1 : Slow → ℝ) :=
    (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  refine (hsob _ hs θ a _ (mul_nonneg hε₀ hn) (hy hm z) i hi).trans ?_
  calc C * (q.ε⁻¹ ^ c * q.fieldNorm (some y) (q.fieldJet m (some y₀) z)) ≤
        q.ε⁻¹ * (q.ε⁻¹ ^ c * q.fieldNorm (some y) (q.fieldJet m (some y₀) z)) :=
        mul_le_mul_of_nonneg_right hCε (mul_nonneg hε₀ hn)
    _ = _ := by rw [pow_succ]; ring

open JoinedParams in
/-- The properties of a linear readout `rd` of the intermediate slots which are used for the jets of
the trial fields. It has two continuous derivatives, they are bounded everywhere by the slots with
some constant, and it is the function of the ball coordinates on the smooth joined fields for
`κ ≥ low`. The bound makes `rd` continuous. Without it the first and the last property say nothing
about the fields of the trial ball which are not jets of smooth joined fields. -/
structure RaySeedReadout {q : JoinedParams} {P₁ : Smooth} {m mid c : ℕ} {y₀ : UnitSphere}
    {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
    {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}
    (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b) (low : ℝ)
    (rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)) : Prop where
  smooth : ∀ u, ContDiff ℝ 2 (graphTrialSeedLift (rd u))
  bounded : ∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z,
    ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖
  value : ∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low) →
    graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z =
      (q.readBall v.1 : Slow → ℝ) z

open JoinedParams in
/-- The trial fields are twice continuously differentiable. -/
theorem RaySeedReadout.contDiff_trial {q : JoinedParams} {P₁ : Smooth} {m mid c : ℕ}
    {y₀ : UnitSphere}
    {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
    {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}
    {h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b} {low : ℝ}
    {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)} (hrd : RaySeedReadout h low rd)
    {φ : Slow → ℝ} (hφ : φ ∈ dampingTrialFields h.solver rd) : ContDiff ℝ 2 φ := by
  obtain ⟨u, -, rfl⟩ := hφ
  exact hrd.smooth _

open JoinedParams in
/-- **The jets of the trial fields** (Proposition 6.1). There is a numerical exponent `c` with the
following property. Let the hypotheses `SeedTheory` of the solver hold with the radius `ε ^ Br` of
the trial ball, `c + n ≤ Br`, and with an order `m ≥ 5`. Let `low ≥ 9 / 10`, and let `rd` be a
readout with the properties `RaySeedReadout`. Then for all small `ε`, for every field `φ` read from
the trial ball and at every point `(θ, x)` with `κ > low`, the derivatives of `φ` of order at most
two in the hyperbolic chart centered at `x` are at most `ε ^ n`. The threshold for `ε` depends on
`ℓ` and on the bound `Ω₀` of the velocity, and not on `n`, `Br` or the constant of the readout. -/
theorem exists_eventually_raySeed_trialJet_le : ∃ c : ℕ, ∀ (Ω₀ : ℝ) {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ {n Br : ℕ}, c + n ≤ Br → ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d b : ℝ}
        (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d b), 5 ≤ m →
        ∀ {low : ℝ}, 9 / 10 ≤ low →
        ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}, RaySeedReadout h low rd →
          ∀ φ ∈ dampingTrialFields h.solver rd, ∀ (θ : Angles) (x : Space),
            ‖x‖ < Real.sinh (radialXi q.α q.L low) → ∀ i ≤ 2,
              ‖seedHyperbolicJet i φ θ x‖ ≤ q.ε ^ n := by
  obtain ⟨c, h⟩ := exists_eventually_raySeed_smoothJet_le
  refine ⟨c, fun Ω₀ ℓ hℓ ↦ ?_⟩
  filter_upwards [h Ω₀ hℓ] with ε hε
  rintro p hp hpr q rfl hqℓ hα hΩ n Br hBr P₁ m mid c' y₀ Ev Ed src chirp cap t t' d b h hm low hlow
    rd hrd φ ⟨u, hu, rfl⟩ θ x hx i hi
  obtain ⟨C, hbound⟩ := hrd.bounded
  have hxc : ‖x‖ ≤ q.seedCoreRadius := hx.le.trans (Real.sinh_le_sinh.2
    (radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos (by norm_num) (by linarith only [hlow])).le)
  obtain ⟨y₁, hy₁⟩ := hε p hp hpr q rfl hqℓ hα hΩ y₀ θ x hxc
  have hD : 0 ≤ q.ε⁻¹ ^ c := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
  refine (raySeed_hyperbolicJet_le_of_mem_ball h.solver (val := q.seedValue) (i₀ := y₁) hD
    hrd.smooth hbound (fun v z hz ↦ (hrd.value v z hz).trans
      (congrFun (q.lift_seedValue v) z).symm) hx (fun v j hj ↦ ?_) hu hi).trans ?_
  · rw [q.lift_seedValue]
    exact hy₁ hm v j hj
  · change q.ε⁻¹ ^ c * q.ε ^ Br ≤ q.ε ^ n
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hBr
    rw [inv_pow, add_assoc, pow_add, inv_mul_cancel_left₀ (pow_ne_zero c q.eps_pos.ne')]
    exact pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le (Nat.le_add_right n j)

/-- **The field `ball` of `RayGeomSeed`** for one field `φ` on the ball. If `φ` is `C²` and its
derivatives of order at most two in the hyperbolic charts are at most `σ` at all points with
`κ > low`, where `low < κ₁`, then the value and the first two derivatives of `seedBallChart` are at
most `σ` at all points of the similarity ball `κ ≥ κ₁`. -/
theorem raySeed_ball_of_jet_le {α L low κ₁ σ : ℝ} (hα : 0 < α) (hL : 0 < L) (hlow : 0 < low)
    (hlow₁ : low < κ₁) {φ : Slow → ℝ} (hφ : ContDiff ℝ 2 φ)
    (h : ∀ (θ : Angles) (x : Space), ‖x‖ < Real.sinh (radialXi α L low) → ∀ i ≤ 2,
      ‖seedHyperbolicJet i φ θ x‖ ≤ σ) (θ : Angles) (y : Space)
    (hy : ‖y‖ ≤ interiorSimilarityRadius α L κ₁) :
    let x := similarityToHyperboloid y
    let F := seedBallChart φ θ x
    |φ (θ, x)| ≤ σ ∧ ContDiffAt ℝ 2 φ (θ, x) ∧ ‖fderiv ℝ F 0‖ ≤ σ ∧
      ‖fderiv ℝ (fderiv ℝ F) 0‖ ≤ σ :=
  raySeed_ballChart_bounds hφ (h θ _ ((norm_similarityToHyperboloid_le_sinh hα hL
    (hlow.trans hlow₁) hy).trans_lt
      (Real.sinh_lt_sinh.2 (radialXi_lt_of_kappa_lt hα hL hlow hlow₁))))

end NLW
