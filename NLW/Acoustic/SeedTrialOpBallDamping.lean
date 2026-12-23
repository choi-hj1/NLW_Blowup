module

public import NLW.Acoustic.SeedTrialOpDamping
public import NLW.Acoustic.BaseFamilySeedEstSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The damping term of the ball operator in the global frame

Proof of Lemma 6.2, the terms with `δ` in the ball. On the ball the damping of a trial field is a
first-order operator in the frame `∂_τ, E_1, E_2, E_3`. Its coefficients and their derivatives in
the recentered charts are polynomially bounded, with polynomial Lipschitz constants in the trial
field, for trial fields whose first derivatives have derivatives at most one. No factor `δ` is
included.
-/

public section

set_option linter.concreteInstances false

open Filter Finset Set
open scoped BigOperators ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The coefficient of `X_k` in the damping term of the ball for the trial field `v`. -/
@[expose] noncomputable def seedTrialOpBallDamping (α ε : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ) (k : Option (Fin 3)) (z : Slow) : ℝ :=
  seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1 (seedTrialOpBallBase g b z)
    (seedTrialOpBallFirst ε Ω b v z) (seedTrialOpUnitFirst k)

/-- The first jet as a combination of unit jets. -/
theorem seedTrialOpBallFirst_eq_sum (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {u : Slow → ℝ} (hu : ContDiff ℝ 1 u) (z : Slow) : seedTrialOpBallFirst ε Ω b u z =
      ∑ k, seedTrialOpDeriv ε Ω b k u z • seedTrialOpUnitFirst k := by
  rw [seedTrialOpBallFirst_eq ε Ω b hu z, Fintype.sum_option]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [seedTrialOpUnitFirst, Prod.fst_sum]
  · simp [seedTrialOpUnitFirst, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Proof of Lemma 6.2, the terms with `δ` in the ball: the damping term of the ball prescription is
the first-order operator with the coefficients `seedTrialOpBallDamping`. -/
theorem seedEstBallDamping_eq_sum (α ε : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ) {u : Slow → ℝ} (hu : ContDiff ℝ 1 u)
    (z : Slow) : seedEstBallDamping α ε Ω g b v u z =
      ∑ k, seedTrialOpBallDamping α ε Ω g b v k z * seedTrialOpDeriv ε Ω b k u z := by
  change seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1 (seedTrialOpBallBase g b z)
    (seedTrialOpBallFirst ε Ω b v z) (seedTrialOpBallFirst ε Ω b u z) = _
  rw [seedTrialOpBallFirst_eq_sum ε Ω b hu z, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Near a point with nondegenerate segments the coefficient of the damping in the chart is
the one of the rotated test jet. -/
private theorem damping_boost {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    {v : Slow → ℝ} (hv : ContDiff ℝ 1 v) {α ε : ℝ} {Ω : Angles}
    {b : OrthonormalBasis (Fin 3) ℝ Space} {x : Space} {z₀ : Slow}
    (h : ∀ᶠ z : Slow in 𝓝 z₀, ∀ t ∈ Icc (0 : ℝ) 1,
      seedSlope (seedJetSegment (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpChartFirst ε Ω b x v z) (α * ε / 2) t) ≠ 0 ∧
      seedSpacelike (seedJetSegment (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x)
        (0, z.2)) (seedTrialOpChartFirst ε Ω b x v z) (α * ε / 2) t) ≠ 0) (k : Option (Fin 3)) :
    seedBoostField x (seedTrialOpBallDamping α ε Ω g b v k) =ᶠ[𝓝 z₀] fun z =>
      seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1
        (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpChartFirst ε Ω b x v z)
        (seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2) (seedTrialOpUnitFirst k)) := by
  filter_upwards [h] with z hz
  obtain ⟨hO, h₁, h₂, -⟩ := seedTrialOp_jets_turn hg hge hv ε Ω b x z
  rw [h₁, h₂] at hz ⊢
  refine (interiorSeedChirpCoefficient_rotate hO _ (fun t ht => ?_) (fun t ht => ?_) 1 1).symm
  · have h := (hz t ht).1
    rwa [seedJetSegment_rotate] at h
  · have h := (hz t ht).2
    rwa [seedJetSegment_rotate, seedSpacelike_rotate hO] at h

/-- Proof of Lemma 6.2, the terms with `δ` in the ball: the coefficients of the damping on the ball.
The exponent `N` depends only on `m`. For all small `ε`, every admissible exponent `p`, every point
with `ρ ≤ ρ_+ + 1`, every weight, and trial fields whose first derivatives have derivatives through
order `m` at most one (times the weight) in the chart recentered at the point, the derivatives of
the coefficients through order `m` are at most `ε ^ (-N)`, and those of their change with the trial
field at most `ε ^ (-N)` times the bound `η` for the change. -/
theorem exists_seedTrialOpBallDamping_pair (m : ℕ) : ∃ N : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (Ω : Angles), ‖Ω‖ ≤ Ω₀ →
        ∀ v w : Slow → ℝ, ContDiff ℝ (m + 1 : ℕ) v → ContDiff ℝ (m + 1 : ℕ) w →
        ∀ (θ : Angles) (x : Space), Real.arsinh ‖x‖ ≤ radialXi α L (radialCut ε) + 1 →
        ∀ [SeedTrialOpWeight], SeedTrialOpChartJets m 1 ε Ω b v θ x →
        SeedTrialOpChartJets m 1 ε Ω b w θ x →
        ∀ η : ℝ, SeedTrialOpChartJets m η ε Ω b (v - w) θ x →
        ∀ k, SeedTrialOpPair m ε⁻¹ η N
          (seedBoostField x (seedTrialOpBallDamping α ε Ω g b v k))
          (seedBoostField x (seedTrialOpBallDamping α ε Ω g b w k)) (θ, 0) := by
  obtain ⟨k₀, hsetup⟩ := exists_seedTrialOp_setup m
  obtain ⟨N₁, C₁, hturn⟩ := exists_seedTrialOpTurn_jet m
  obtain ⟨N₃, hrot⟩ := exists_seedTrialOpArg_rotate (D := Slow) m N₁ 1
  obtain ⟨N, hN⟩ := exists_interiorSeedChirpCoefficient_pair (n := 3) (E := Slow) m (k₀ + N₃)
  refine ⟨N, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [hsetup C₁ ℓ Ω₀ hℓ] with ε hs₀
  intro p hp hround α L g hg hge hode b Ω hΩ v w hv hw θ x hx _ hv1 hw1 η hη k
  obtain ⟨hbig, -, hs₁⟩ := hs₀ p hp hround
  obtain ⟨hs, hP, hF, hgv, hgw⟩ := hs₁ g hg hge hode b Ω hΩ v w hv hw θ x hx hv1 hw1 η hη
  have h1 : 1 ≤ ε⁻¹ := hs.one_le
  have h3 : 3 ≤ ε⁻¹ := by simpa using hs.card
  have hv' : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hw' : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hO (a c : Fin 3) : SeedTrialOpJet m (fun z : Slow => seedTrialOpTurnMatrix b x z.2 a c) (θ, 0)
      (ε⁻¹ ^ N₁) :=
    (hturn ε⁻¹ hbig x (b a) (b c) (b.norm_eq_one a).le (b.norm_eq_one c).le θ).weighted
  have hle : ε⁻¹ ^ N₃ ≤ ε⁻¹ ^ (k₀ + N₃) := pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
  have hA := hrot hs.threshold h3 hO (seedTrialOpArg_unitFirst m hs.two_le 0 (θ, 0)
    (y := fun _ : Slow => 0) (fun _ => SeedTrialOpJet.const (by simp)) k)
  have hT : SeedTrialOpTest m (k₀ + N₃) ε⁻¹ _ _ ((θ, 0) : Slow) :=
    ⟨hA.time.mono hle, fun i => (hA.space i).mono hle, fun i j => (hA.hess i j).mono hle,
      fun i => (hA.mixed i).mono hle, hA.second.mono hle⟩
  have hP' := hP.mono h1 (Nat.le_add_right k₀ N₃)
  have hF' := hF.mono h1 hs.eta (Nat.le_add_right k₀ N₃)
  have hs' := hF'.time.symm
  have hr := (hN hs hP' hF' hgv hgw hT).eta_mono hs.nonneg (mul_le_of_le_one_left hs.eta hs.eps_le)
  exact hr.congr (damping_boost hg hge hv' (eventually_seedTrialOp_segment_ne hs hP' hF' hgv) k)
    (damping_boost hg hge hw' (eventually_seedTrialOp_segment_ne hs hP'
      ⟨hF'.time.symm, fun i => (hF'.space i).symm⟩ hgw) k)

end NLW
