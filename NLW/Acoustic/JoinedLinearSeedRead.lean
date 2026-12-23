module

public import NLW.Acoustic.JoinedLinearSeedCore
public import NLW.Acoustic.JoinedLinearSeedSolver
public import NLW.Acoustic.JoinedLinearShiftedRead
public import NLW.Radial.JoinedLinearBridgeOuter

import NLW.Radial.JoinedLinearBallActual
import NLW.Radial.JoinedLinearBridgeTorus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical correction of a joined field and the estimates on the smooth core

Section 6.1. The physical correction of a smooth joined field is its function of the ball
coordinates, on both sides of the interface. The estimates on the smooth core which are used in the
composition for Input 1 of `GraphJoinFourInputs` follow, given the hypotheses `SeedTheory` and a
regular periodic approximation, from two bounds of local square integrals. The first, of four
derivatives, has a polynomial loss and the localized norm of a center which may depend on the point.
The second, of `k + 3` derivatives, is the one in the intermediate norm, with any constant. The
budgets of the first derivatives hold for small `ε`, because the radius of the trial ball is a high
power of `ε`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

namespace JoinedParams

variable (q : JoinedParams)

/-- The physical correction of a smooth joined field, on the torus of period one. -/
@[expose] def seedValue : q.fieldSpace →ₗ[ℝ] (Torus × Space → ℝ) where
  toFun z x := (q.readBall z.1 : Slow → ℝ) (joinedLinearTorusRep x.1, x.2)
  map_add' z w := funext fun x => congrArg
    (fun f : joinedSmoothAlgebra Slow => (f : Slow → ℝ) (joinedLinearTorusRep x.1, x.2))
      (map_add q.readBall z.1 w.1)
  map_smul' c z := funext fun x => congrArg
    (fun f : joinedSmoothAlgebra Slow => (f : Slow → ℝ) (joinedLinearTorusRep x.1, x.2))
      (map_smul q.readBall c z.1)

/-- On the universal cover the physical correction is the function of the ball coordinates. -/
theorem lift_seedValue (z : q.fieldSpace) :
    graphTrialSeedLift (q.seedValue z) = (q.readBall z.1 : Slow → ℝ) := by
  funext y
  exact joinedLinearBallPeriodic_eq_of_mk_eq (q.readBall_mem_periodic z.2) _ _ _
    (joinedLinearTorusMk_rep (joinedLinearTorusMk y.1))

theorem contDiff_lift_seedValue (z : q.fieldSpace) (k : ℕ∞) :
    ContDiff ℝ k (graphTrialSeedLift (q.seedValue z)) := by
  rw [lift_seedValue]
  exact (joinedSmoothAlgebra_contDiff _).of_le (by exact_mod_cast le_top)

/-- Section 6.1, the bounds of the physical correction of smooth joined fields in the hyperbolic
charts of radius `1 / 60` with centers `|c| ≤ ρ`. At each point the square integral of four
derivatives is bounded by the localized norm of order `m` of one center `y`, with the constant `D`.
The square integral of `k + 3` derivatives is bounded by the norm of order `mid` of the center `y₀`,
with any constant. The structure records these two bounds. `exists_eventually_seedLocalBounds`
proves them for small `ε`, `m ≥ 4`, `mid ≥ k + 3`, `ρ = q.seedCoreRadius` and `D = ε ^ (-c₄)`. -/
structure SeedLocalBounds (q : JoinedParams) (m mid k : ℕ) (y₀ : UnitSphere) (ρ D : ℝ) : Prop where
  low : ∀ (θ : Angles) (c : Space), ‖c‖ ≤ ρ → ∃ y : UnitSphere, ∀ z : q.fieldSpace,
    seedLocalJetEnergy (1 + 3) (q.readBall z.1 : Slow → ℝ) θ c (1 / 60) ≤
      ENNReal.ofReal ((D * q.fieldNorm (some y) (q.fieldJet m (some y₀) z)) ^ 2)
  high : ∃ D' ≥ (0 : ℝ), ∀ (θ : Angles) (c : Space), ‖c‖ ≤ ρ → ∀ z : q.fieldSpace,
    seedLocalJetEnergy (k + 3) (q.readBall z.1 : Slow → ℝ) θ c (1 / 60) ≤
      ENNReal.ofReal ((D' * ‖q.fieldJet mid (some y₀) z‖) ^ 2)

end JoinedParams

open JoinedParams in
/-- Section 6.1: the estimates on the smooth core for the solver of the joined linear theory. Let
`B, Bo > 0`, let `c₄` be the exponent of the loss in the local bounds, and let the radius of the
trial ball be `ε ^ Br` with `c₄ + 2 ≤ Br`. For all small `ε` the local bounds with `D = ε ^ (-c₄)`
give the estimates through the order `k`, if the approximation `P` is regular and periodic. The
threshold for `ε` depends on `B, Bo` only. -/
theorem eventually_seedCoreEstimatesOrder {B Bo : ℝ} (hB : 0 < B) (hBo : 0 < Bo) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q : JoinedParams, q.ε = ε → ‖q.Ω‖ ≤ 1 → ∀ {c₄ Br k : ℕ}, c₄ + 2 ≤ Br →
      dampingCoreOrder ≤ k → ∀ {P₁ : Smooth} {m mid c : ℕ} {y₀ : UnitSphere}
      {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
      {src chirp : q.SupSource m y₀} {cap t t' d b : ℝ}
      (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d b)
      {low ρ : ℝ} {P : Cover → ℝ}, 1 / 2 ≤ low → low < q.K → Real.sinh (radialXi q.α q.L low) ≤ ρ →
      SeedLocalBounds q m mid k y₀ ρ (q.ε⁻¹ ^ c₄) →
      (∀ x : Cover, x.2.1 ∈ Ioo low q.K → x.2.2 ≠ 0 → ContDiffAt ℝ k P x) →
      (∀ i : Fin 2, ∀ x : Cover, P (x.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, x.2) = P x) →
      SeedCoreEstimatesOrder k (q.fieldJet m (some y₀)) h.solver q.α q.L q.K q.ε low ρ B Bo q.Ω P
        q.seedValue := by
  obtain ⟨C, hC, hcore⟩ := exists_joinedLinearSeed_coreEstimatesOrder (r := 1 / 60) (by norm_num)
  have hBB : 0 < min B Bo := lt_min hB hBo
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min B Bo / (5 * (C + 1)) by positivity)] with ε hε
  rintro q rfl hΩ c₄ Br k hBr hk P₁ m mid c y₀ Ev Ed src chirp cap t t' d b h low ρ P hlow hlowK hρ hloc hP
    hPper
  have hε₀ := q.eps_pos
  have hε₁ := q.eps_lt_one.le
  have hK := q.one_le_K
  have hαL : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hcap : q.α * q.L * (3 * q.K) < 1 := q.cap
  have hαL₂ : q.α * q.L ≤ 1 / 2 := by nlinarith
  have hbudget : (4 + ‖q.ε⁻¹ • q.Ω‖) * (C * q.ε⁻¹ ^ c₄) * q.ε ^ Br ≤ min B Bo := by
    have h₁ : ‖q.ε⁻¹ • q.Ω‖ ≤ q.ε⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε₀.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 hε₀.le) hΩ
    have h₂ : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε₀).2 hε₁
    have h₃ : q.ε⁻¹ ^ c₄ * q.ε ^ Br ≤ q.ε ^ 2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hBr
      rw [inv_pow, add_assoc, pow_add, inv_mul_cancel_left₀ (pow_ne_zero c₄ hε₀.ne')]
      exact pow_le_pow_of_le_one hε₀.le hε₁ (Nat.le_add_right 2 j)
    have h₄ : 0 ≤ q.ε⁻¹ ^ c₄ * q.ε ^ Br := by positivity
    calc
      _ = (4 + ‖q.ε⁻¹ • q.Ω‖) * C * (q.ε⁻¹ ^ c₄ * q.ε ^ Br) := by ring
      _ ≤ (5 * q.ε⁻¹) * (C + 1) * q.ε ^ 2 := by
        refine mul_le_mul (mul_le_mul (by linarith) (by linarith) hC (by positivity)) h₃ h₄
          (by positivity)
      _ = 5 * (C + 1) * q.ε := by
        field_simp
      _ ≤ _ := by
        have h₅ := (lt_div_iff₀ (show 0 < 5 * (C + 1) by positivity)).1 hε.2
        linarith
  have hcut : q.α * q.L * (3 / 2 * q.K) ≤ 1 := by nlinarith
  have hD : 0 ≤ q.ε⁻¹ ^ c₄ := by positivity
  refine hcore hk (jet := q.fieldJet m (some y₀)) (f := h.solver) (val := q.seedValue) (ε := q.ε)
    (Ω := q.Ω) (D := q.ε⁻¹ ^ c₄) q.alpha_pos q.L_pos hαL₂ hlow hlowK hcut hρ hD hloc.high.choose_spec.1 (hbudget.trans (min_le_left _ _))
      (hbudget.trans (min_le_right _ _)) (fun z => q.contDiff_lift_seedValue z (k + 3 : ℕ))
        (fun θ x hx => ?_) (fun θ x hx z => ?_) hP hPper
  · obtain ⟨y, hy⟩ := hloc.low θ x hx
    refine ⟨y, fun z => ?_⟩
    rw [q.lift_seedValue]
    exact hy z
  · rw [q.lift_seedValue]
    refine (hloc.high.choose_spec.2 θ x hx z).trans_eq ?_
    have h₁ : h.solver.mid (q.fieldJet m (some y₀) z) = q.fieldJet mid (some y₀) z :=
      q.lowerFieldSlots_jet h.mid_le (some y₀) z
    rw [h₁]

end NLW
