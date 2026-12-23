module

public import NLW.Acoustic.ShiftedSolvesActualLimit
public import NLW.Acoustic.ShiftedSolvesActualLocal
public import NLW.Acoustic.TiltedShiftedForward
import Mathlib.Tactic.Linarith

/-! # Shifted solves at fixed parameters from the joined linear theory

Theorem 3(i). The identity between the shifted operator of a graph and the joined operator is stated
for a sequence of small operators with smooth coefficients: their small parts converge in norm, and
on a cylinder their functions converge to the shifted operator times a prefactor. With the inverses
of Proposition 5.3 for the limits and with a tilted time function whose initial levels lie in this
cylinder, it gives the shifted solves of the orders `3 ≤ n ≤ 200` of a base with
`GraphJoinBaseInputs`, for a periodic `P₁` which vanishes for `κ > K / 2`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

namespace JoinedParams

variable (q : JoinedParams)

/-- Theorem 3(i): the shifted operator of the graph `graph` with the damping `δ` and the shift `γ`
is, on the cylinder of radius `ρ` of the hyperboloidal coordinates and up to a prefactor `θ`, a
joined operator with the large coefficient `P₁` and a small part.

There are small operators `E k` with smooth coefficients, all of size `η` in the order `M`, whose
small parts converge in norm from the fields of order `32` to the slots of order zero. The
prefactor is periodic, of class `C^r`, and has no zero on the cylinder. For each smooth joined
field the functions of the joined operators converge, at each point of the cylinder, to the
prefactor times the shifted operator of the function of the field. This is a definition, not an
assertion. -/
@[expose] def ShiftedOperatorIdentity (P₁ : Smooth) (M r : ℕ) (η ρ α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (graph : Slow → ℝ) : Prop :=
  ∃ (E : ℕ → JoinedSmallOperator) (A : q.Field 32 none →L[ℝ] q.SourceSlots 0 none) (θ : Slow → ℝ),
    (∀ k, (E k).Small q M η) ∧ Tendsto (fun k => q.smallField (E k) none) atTop (𝓝 A) ∧
    ContDiff ℝ r θ ∧ Periodic θ ((1, 0), 0) ∧ Periodic θ ((0, 1), 0) ∧
    (∀ y : Slow, ‖y.2‖ < ρ → θ y ≠ 0) ∧
    ∀ z ∈ q.fieldSpace, ∀ y : Slow, ‖y.2‖ < ρ →
      Tendsto (fun k => q.readSource (q.smoothOperator P₁ (E k) 0 0 z) y) atTop
        (𝓝 (θ y * shiftedInteriorChartOperator α δ γ (q.ε⁻¹ • q.Ω) e
          (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (q.readField z) y))

variable {q}

/-- The identity depends only on the germs of the graph at the points of the cylinder, and it may be
restricted to a smaller cylinder. -/
theorem ShiftedOperatorIdentity.congr {P₁ : Smooth} {M r : ℕ} {η ρ ρ' α δ γ : ℝ}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {graph graph' : Slow → ℝ}
    (h : q.ShiftedOperatorIdentity P₁ M r η ρ α δ γ e graph) (hρ : ρ' ≤ ρ)
    (hg : ∀ y : Slow, ‖y.2‖ < ρ' → graph' =ᶠ[𝓝 y] graph) :
    q.ShiftedOperatorIdentity P₁ M r η ρ' α δ γ e graph' := by
  obtain ⟨E, A, θ, hE, hA, hθ, hθ₀, hθ₁, hθ0, hop⟩ := h
  refine ⟨E, A, θ, hE, hA, hθ, hθ₀, hθ₁, fun y hy => hθ0 y (hy.trans_le hρ), fun z hz y hy => ?_⟩
  rw [shiftedInteriorChartOperator_graph_congr (hg y hy)]
  exact hop z hz y (hy.trans_le hρ)

/-- Theorem 3(i): the shifted solves of a base with `GraphJoinBaseInputs` at fixed parameters.
Assumed are, for each order `3 ≤ n ≤ 200`, the identity of the shifted operator with a joined
operator on the cylinder of radius `ρ`; the inverses of Proposition 5.3 of the order `M` for all
limits of small operators of size `η`; and a time function `τ` with the geometry `TiltedRadii`,
whose levels are spacelike and whose ball of radius `S` has a hyperboloidal radius smaller than `ρ`.
Here `p` is at least the blowup threshold, and `P₁` is periodic and vanishes for `κ > K / 2`. -/
theorem graphJoinShiftedSolves_of_identity {p : ℕ} (hp : conditionalBlowupThreshold ≤ p)
    {R δ εb r₀ ρ₀ S' S σ a a' μ₀ ρ η : ℝ} {base τ : Slow → ℝ} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hbase : GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ R εb base)
    (hgeom : TiltedRadii τ r₀ ρ₀ S' S σ a a') (hμ₀ : 0 < μ₀)
    (hspace : ShiftedCloseGraphSpacelike (2 / ((p : ℝ) - 1)) δ (q.ε⁻¹ • q.Ω) base τ r₀ a R μ₀)
    (hρ : hyperboloidRadiusOf S < ρ) {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) {M c : ℕ}
    (hM : trialPhaseBallOrder 2 + 14 ≤ M)
    (hid : ∀ n : Order, q.ShiftedOperatorIdentity P₁ M (trialPhaseBallOrder (n.val - 1) + 14) η ρ
      (2 / ((p : ℝ) - 1)) δ (((n.val - 1 : ℕ) : ℝ) * δ) e (hyperboloidBaseGraph base))
    (hsolve : ∀ E : ℕ → JoinedSmallOperator, (∀ k, (E k).Small q M η) →
      ∀ A : q.Field 32 none →L[ℝ] q.SourceSlots 0 none,
        Tendsto (fun k => q.smallField (E k) none) atTop (𝓝 A) →
          Nonempty (JoinedLinearAt q P₁ M c none A)) :
    GraphJoinShiftedSolves p (q.ε⁻¹ • q.Ω) 1 1 δ R base := by
  choose E A θ hE hA hθ hθ₀ hθ₁ hθ0 hop using hid
  have T (n : Order) : JoinedLinearAt q P₁ M c none (A n) := (hsolve (E n) (hE n) (A n) (hA n)).some
  have hp₁ : 1 < p := lt_of_lt_of_le (by norm_num) (seven_le_conditionalBlowupThreshold.trans hp)
  have hS : 0 ≤ hyperboloidRadiusOf S := by
    obtain ⟨h₀, h₁, h₂, h₃, -⟩ := hgeom.radii
    exact div_nonneg (((h₀.trans h₁).trans h₂).trans h₃).le (Real.sqrt_nonneg _)
  have hρ₀ : 0 ≤ ρ := hS.trans hρ.le
  have hρR : ρ < ρ + 1 := lt_add_one ρ
  obtain ⟨G, hG, hwords⟩ := q.exists_periodicLocalSolve_of_inverse hp₁ base e hbase hρ₀ hρR
    (M := M) (fun n => by
      have hn := n.2
      refine le_trans ?_ hM
      unfold trialPhaseBallOrder trialWaveBallOrder
      omega)
    (fun n j => (T n).solve j)
    (fun n => q.limitOperator hP hP' (fun k => (hE n k).outer_periodic)
      (fun k => (hE n k).ball_periodic) (hA n))
    (fun n h => q.limitOperator_solve hP hP' _ _ (hA n) (T n) h)
    (fun n j h32 hj h => (T n).solve_lower j h32 hj h) θ hθ hθ₀ hθ₁ hθ0 fun n z => by
      have h := q.sourceRead_limitOperator hP hP' (fun k => (hE n k).outer_periodic)
        (fun k => (hE n k).ball_periodic) (hA n) hρR.le z (hop n z.1 z.2)
      rwa [q.readField_eq_readBall z.2] at h
  exact GraphJoinBaseInputs.shiftedSolves_of_tiltedInterior hp (q.ε⁻¹ • q.Ω) base τ e hbase hgeom
    hμ₀ hspace hρ hρR G hG hwords

end JoinedParams

end NLW
