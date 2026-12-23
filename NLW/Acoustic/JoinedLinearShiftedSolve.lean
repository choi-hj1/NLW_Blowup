module

public import NLW.Acoustic.JoinedLinearShiftedGeneral
public import NLW.Radial.JoinedLinearDefsSolve
public import NLW.Radial.JoinedLinearDefsLanding
import Mathlib.Tactic.Linarith

/-! # Local solvers of the shifted periodic problem from the joined linear theorem

Section 6.5, Theorem 3(i), from Proposition 5.3 in the form of the structure `JoinedLinear` with
weight one. The file applies the theorem of `NLW.Acoustic.JoinedLinearShiftedGeneral` to the joined
operators with smooth periodic coefficients. Besides the data of the base and of the prefactors, it
assumes the inverses `JoinedLinear q P₁ (E n) M c none` and the identity `hop` between the shifted
operator of the graph and the joined operator on the cylinder of radius `ρ`. Since the coefficients
of `E n` are smooth, for graphs of finite regularity the general theorem, with a bounded operator `T
n`, is the one to use. -/

public section

open Filter Function MeasureTheory Set TemperedDistribution
open scoped ContDiff ENNReal Topology SchwartzMap

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

namespace JoinedParams

variable (q : JoinedParams)

section Operator

variable {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
  (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
  {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
  (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))

/-- The joined operator from the fields of order `32` to the sources of order zero. -/
noncomputable def lowOperator : q.Field 32 none →L[ℝ] q.Source 0 none :=
  q.lowerSource (Nat.zero_le (32 - 1)) none ∘L
    (q.operator P₁ E 32 none).codRestrict (q.Source (32 - 1) none)
      fun u => q.operator_mem_source hP hP' hE hE' (by norm_num) none u

theorem eps_mul_abs_zero_le : q.ε * |(0 : ℝ)| ≤ 2 / 5 * q.K := by
  rw [abs_zero, mul_zero]
  linarith [q.K_pos]

theorem lowOperator_jet (z : q.fieldSpace) : q.lowOperator hP hP' hE hE'
    (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 32 none) z) =
      joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet 0 none)
        ⟨q.smoothOperator P₁ E 0 0 z, q.smoothOperator_mem_sourceSpace hP hP' hE hE'
          q.eps_mul_abs_zero_le 0 z⟩ := by
  refine Subtype.ext ?_
  change q.lowerSourceSlots (Nat.zero_le (32 - 1)) none (q.operator P₁ E 32 none
    (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 32 none) z)) =
      q.sourceJet 0 none (q.smoothOperator P₁ E 0 0 z)
  rw [q.operator_fieldJet P₁ E (by norm_num) none z]
  exact q.lowerSourceSlots_jet _ none _

theorem lowOperator_solve {M c : ℕ} (hlin : JoinedLinear q P₁ E M c none) (h : q.Source 32 none) :
    q.lowOperator hP hP' hE hE' (hlin.solve 32 h) = q.lowerSource (Nat.zero_le 32) none h := by
  refine Subtype.ext ?_
  change q.lowerSourceSlots (Nat.zero_le (32 - 1)) none
    (q.operator P₁ E 32 none (hlin.solve 32 h)) =
    q.lowerSourceSlots (Nat.zero_le 32) none h
  rw [hlin.solve_eq 32 le_rfl hlin.le_order h, coe_lowerSource]
  exact PiLp.ext fun j => match j with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

end Operator

/-- Section 6.5, Theorem 3(i): the two premises on the interior solver of
`GraphJoinBaseInputs.shiftedSolves_of_tiltedInterior` from the joined linear theorem.

Assumed are the inverses `hlin` of Proposition 5.3 with weight one, of an order `M` which is at
least `14` more than the order of the phase, for a periodic `P₁` supported in `κ ≤ K / 2` and
periodic coefficients `E n`, and the identity `hop`: on the cylinder of radius `ρ` the shifted
operator of order `n` of the function of a smooth joined field, times a periodic prefactor `θ n` of
finite regularity without zeros there, is the function of the joined operator of the field. The base
has `GraphJoinBaseInputs` and `p` is at least `conditionalBlowupThreshold`. The solvers are bounded
on `L²` for the fixed `ε`; no bound uniform in `ε` or in the shift is claimed. -/
theorem exists_periodicLocalSolve_of_joinedLinear {p : ℕ} (hp : conditionalBlowupThreshold ≤ p)
    {R δ εb ρ R₀ : ℝ} (base : Slow → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hbase : GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ R εb base) (hρ : 0 ≤ ρ) (hρR₀ : ρ < R₀)
    {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    (E : Order → JoinedSmallOperator) (hE : ∀ n, (E n).OuterForall (· ∈ smallPeriodic))
    (hE' : ∀ n, (E n).BallForall (· ∈ joinedLinearBallPeriodic)) {M c : ℕ}
    (hlin : ∀ n, JoinedLinear q P₁ (E n) M c none)
    (hM : ∀ n : Order, trialPhaseBallOrder (n.val - 1) + 14 ≤ M)
    (θ : Order → Slow → ℝ)
    (hθ : ∀ n : Order, ContDiff ℝ (trialPhaseBallOrder (n.val - 1) + 14 : ℕ) (θ n))
    (hθ₀ : ∀ n, Periodic (θ n) ((1, 0), 0)) (hθ₁ : ∀ n, Periodic (θ n) ((0, 1), 0))
    (hθ0 : ∀ n (y : Slow), ‖y.2‖ < ρ → θ n y ≠ 0)
    (hop : ∀ (n : Order), ∀ z ∈ q.fieldSpace, ∀ y : Slow, ‖y.2‖ < ρ →
      θ n y * shiftedInteriorChartOperator (2 / ((p : ℝ) - 1)) δ (((n.val - 1 : ℕ) : ℝ) * δ)
        (q.ε⁻¹ • q.Ω) e
          (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η (hyperboloidBaseGraph base))
          (q.readField z) y = q.readSource (q.smoothOperator P₁ (E n) 0 0 z) y) :
    let rate := q.ε⁻¹ • q.Ω
    let g₀ := hyperboloidBaseGraph base
    let m := fun n : Order => trialPhaseBallOrder (n.val - 1)
    let dirs := shiftedPeriodicEnergyDirection rate e
    let W : Set Slow := univ ×ˢ Metric.ball (0 : Space) ρ
    let U := conditionalBlowupSlowEquiv ⁻¹' W
    let periods : Set Slow := (fun t : Angles => (t, (0 : Space))) '' {(1, 0), (0, 1)}
    let src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀) :=
      fun _ b => shiftedCloseSource R₀ (shiftedOrderChartWeightedSource rate e g₀ b)
    let A : Order → PeriodicEnergyCoefficients Index R₀ :=
      fun n i j => (hbase.memLp_shiftedCloseGraphArray e ρ R₀ n i j).toLp _
    ∃ G : Order → Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ]
        (periodicDirichletEnergy dirs R₀ : Type _),
      (∀ n s, ∀ v ∈ periodicLocalTests ρ R₀,
        periodicEnergyForm dirs R₀ (A n) (G n s) (periodicDirichletCoreInclusion dirs R₀ v) =
          periodicEnergySourceTest dirs R₀ s (periodicDirichletCoreInclusion dirs R₀ v)) ∧
      ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ x ∈ U, ∃ (V : Set Coord) (v : Lp ℂ 2 volume)
          (basis : OrthonormalBasis (Fin 5) ℝ Coord)
          (D : Option (Fin 4) → Coord) (idx : Fin 5 → Option (Fin 4)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          v =ᵐ[volume.restrict V] (fun y =>
            (((G n (src n b)).val none) (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ w, w.length ≤ m n + 11 →
            MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ))) := by
  have hp₁ : 1 < p := lt_of_lt_of_le (by norm_num) (seven_le_conditionalBlowupThreshold.trans hp)
  refine q.exists_periodicLocalSolve_of_inverse hp₁ base e hbase hρ hρR₀ hM
    (fun n j => (hlin n).solve j) (fun n => q.lowOperator hP hP' (hE n) (hE' n))
      (fun n h => q.lowOperator_solve hP hP' (hE n) (hE' n) (hlin n) h)
        (fun n j h32 hj h => (hlin n).solve_lower j h32 hj h) θ hθ hθ₀ hθ₁ hθ0 fun n z => ?_
  let w : q.sourceSpace := ⟨q.smoothOperator P₁ (E n) 0 0 z,
    q.smoothOperator_mem_sourceSpace hP hP' (hE n) (hE' n) q.eps_mul_abs_zero_le 0 z⟩
  rw [q.lowOperator_jet hP hP' (hE n) (hE' n) z, q.sourceRead_jet]
  have h₁ := ae_restrict_of_ae_restrict_of_subset
    (prod_mono subset_rfl (Metric.ball_subset_ball hρR₀.le))
      (ae_cylinder_of_ae_periodicEnergyMeasure (q.sourceReadSmooth_cover R₀ w))
  filter_upwards [h₁, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_ball)] with y hy hy'
  rw [← q.readField_eq_readBall z.2, hop n z.1 z.2 y (mem_ball_zero_iff.1 hy'.2)]
  exact (hy y rfl).symm

end JoinedParams

end NLW
