module

public import NLW.Radial.BallEllipticOrder

import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # The source norm depends only on the source in the domain

Section 5.5 (the elliptic part of (5.44)). The square integrals of the derivatives of a field over a
hyperbolic ball depend only on the values of the field on a larger ball. This is used for a field
which agrees with the joined field in the region `{κ > b K}` and is continued outside with a cutoff.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The cylinder over the open hyperbolic ball of radius `R`. -/
@[expose] def ballCylinder (R : ℝ) : Set Cell := {z | Real.arsinh ‖z.2‖ < R}

theorem isOpen_ballCylinder (R : ℝ) : IsOpen (ballCylinder R) :=
  isOpen_lt (Real.continuous_arsinh.comp (continuous_norm.comp continuous_snd)) continuous_const

/-- A derivation of the algebra of smooth functions is local. -/
theorem derivation_eq_zero_on {U : Set Cell} (hU : IsOpen U) (D : Derivation ℝ Ball Ball) {u : Ball}
    (hu : ∀ z ∈ U, (u : Cell → ℝ) z = 0) : ∀ z ∈ U, (D u : Cell → ℝ) z = 0 := by
  intro z hz
  obtain ⟨χ, hχ, -, hχs, -, hχz⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hz)
  let X : Ball := ⟨χ, mem_joinedSmoothAlgebra hχs⟩
  have h₁ : X * u = 0 := by
    refine Subtype.ext <| funext fun y => ?_
    change χ y * (u : Cell → ℝ) y = 0
    by_cases hy : y ∈ U
    · rw [hu y hy, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hχ h), zero_mul]
  have h₂ := congrArg D h₁
  rw [Derivation.leibniz, map_zero] at h₂
  have h₃ := congrFun (congrArg (Subtype.val : Ball → Cell → ℝ) h₂) z
  change χ z * (D u : Cell → ℝ) z + (u : Cell → ℝ) z * (D X : Cell → ℝ) z = 0 at h₃
  rwa [hχz, one_mul, hu z hz, zero_mul, add_zero] at h₃

/-- Words of derivations are local. -/
theorem ballFieldWord_eq_zero_on {J : Type*} {U : Set Cell} (hU : IsOpen U)
    (Y : J → Derivation ℝ Ball Ball) (b : List J) {u : Ball} (hu : ∀ z ∈ U, (u : Cell → ℝ) z = 0) :
    ∀ z ∈ U, (ballFieldWord Y b u : Cell → ℝ) z = 0 := by
  induction b with
  | nil => exact hu
  | cons j b ih => exact derivation_eq_zero_on hU (Y j) ih

variable {σ : Measure (ℝ × ℝ)} {w : Space → ℝ} {R R₁ : ℝ}

/-- The square integral of the derivatives over a ball depends only on the values of
the field on a larger ball. -/
theorem ballJetIntegral_congr (hR : R < R₁) (j : ℕ) {u u' : Ball}
    (h : ∀ z ∈ ballCylinder R₁, (u : Cell → ℝ) z = (u' : Cell → ℝ) z) :
    ballJetIntegral σ w R j u = ballJetIntegral σ w R j u' := by
  refine lintegral_congr fun θ => setLIntegral_congr_fun
    (measurableSet_hyperbolicChartClosedBall 0 R) fun x hx => ?_
  have hx' : Real.arsinh ‖x‖ < R₁ := by
    have h₁ : hyperbolicChartDist x 0 ≤ R := hx
    rw [hyperbolicChartDist, joinedHyperboloidBoost_zero] at h₁
    exact h₁.trans_lt hR
  have h₀ : joinedHyperboloidBoost 0 (-x) = x := by
    simp [joinedHyperboloidBoost, joinedHyperboloidTime]
  have h₁ : ballBoost x (ballSlice u θ) =ᶠ[𝓝 0] ballBoost x (ballSlice u' θ) := by
    have hc : Continuous fun y : Space => Real.arsinh ‖joinedHyperboloidBoost y (-x)‖ :=
      Real.continuous_arsinh.comp (contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.norm
    have h₂ : ∀ᶠ y in 𝓝 (0 : Space), Real.arsinh ‖joinedHyperboloidBoost y (-x)‖ < R₁ :=
      hc.continuousAt.eventually (gt_mem_nhds (by dsimp only; rw [h₀]; exact hx'))
    filter_upwards [h₂] with y hy
    exact h (θ, joinedHyperboloidBoost y (-x)) hy
  have h₂ (k : ℕ) : ballIntrinsicJet k (ballSlice u θ) x = ballIntrinsicJet k (ballSlice u' θ) x :=
    (h₁.iteratedFDeriv ℝ k).eq_of_nhds
  simp only [ballJetSq, h₂]

/-- The source norm over a ball depends only on the values of the source on a larger
ball. -/
theorem ballSourceIntegral_congr {J : Type*} [Fintype J] (hR : R < R₁) (Y : J → Derivation ℝ Ball Ball)
    (m : ℕ) {u u' : Ball} (h : ∀ z ∈ ballCylinder R₁, (u : Cell → ℝ) z = (u' : Cell → ℝ) z) :
    ballSourceIntegral σ w R Y m u = ballSourceIntegral σ w R Y m u' := by
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
    ballJetIntegral_congr hR _ fun z hz => ?_
  have h₁ := ballFieldWord_eq_zero_on (isOpen_ballCylinder R₁) Y (List.ofFn b) (u := u - u')
    (fun z hz => sub_eq_zero.mpr (h z hz)) z hz
  rw [map_sub] at h₁
  exact sub_eq_zero.mp h₁

end NLW
