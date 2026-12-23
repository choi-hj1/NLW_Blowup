module

public import NLW.Acoustic.JoinedLinearShiftedClosure
public import NLW.Acoustic.JoinedLinearShiftedWords
public import NLW.Acoustic.JoinedLinearShiftedLoad
import NLW.Acoustic.JoinedLinearShiftedHigher
import NLW.Acoustic.ShiftedCartesianAssembly
import NLW.Acoustic.ShiftedCloseInterior
import Mathlib.Tactic.Linarith

/-! # Local solvers of the shifted periodic problem from joined inverses

Section 6.5, Theorem 3(i). This is a conditional theorem. The graph is the hyperboloid graph of a
base with `GraphJoinBaseInputs`. For each order `n` let `S n j` be bounded maps on the sources of
order `j` and `T n` a bounded map with `T n (S n 32 h)` equal to `h` at order zero, the `S n j`, `32
≤ j ≤ M`, compatible with lowering the order. Assume that on the cylinder of radius `ρ` the shifted
operator of order `n` of a smooth joined field, times the prefactor `θ n`, is the function of `T n`
of the field, where `θ n` is periodic, of finite regularity and without zeros there. Then there are
bounded solvers of the periodic problem on the ball of radius `R₀ > ρ` which satisfy the weak
equation for the tests supported in the cylinder of radius `ρ`, and whose solutions for the loads
with `TrialSlowJets` have weak derivatives of order at most `trialPhaseBallOrder (n - 1) + 11`.
These are the two premises on the interior solver of
`GraphJoinBaseInputs.shiftedSolves_of_tiltedInterior`. The operator `T n` is any bounded map, so
that its coefficients may have finite regularity. -/

public section

open Filter Function MeasureTheory Set TemperedDistribution
open scoped ContDiff ENNReal Topology SchwartzMap

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

/-- The number of derivatives of the local solution used by the continuation, with a margin. -/
private theorem order_budget (n : Order) : 32 ≤ trialPhaseBallOrder (n.val - 1) + 14 ∧
    trialPhaseBallOrder (n.val - 1) + 14 ≤ trialWaveBallOrder n.val ∧
      trialPhaseBallOrder (n.val - 1) + 14 + 1 ≤ trialWaveBallOrder 2 + 3 := by
  have hn := n.2
  unfold trialPhaseBallOrder trialWaveBallOrder
  omega

namespace JoinedParams

variable (q : JoinedParams)

/-- Section 6.5, Theorem 3(i): the two premises on the interior solver of
`GraphJoinBaseInputs.shiftedSolves_of_tiltedInterior`, from inverses `S n j` of bounded joined
operators `T n` with the equation at order `32` (`hS`) and the compatibility of the orders (`hlow`),
and from the identity `hop` between the shifted operator and `T n` on the cylinder of radius `ρ`,
with periodic prefactors `θ n` of finite regularity which do not vanish there. The base has
`GraphJoinBaseInputs`, `1 < p`, and `M` is at least `trialPhaseBallOrder (n - 1) + 14`. -/
theorem exists_periodicLocalSolve_of_inverse {p : ℕ} (hp : 1 < p) {R δ εb ρ R₀ : ℝ}
    (base : Slow → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hbase : GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ R εb base) (hρ : 0 ≤ ρ) (hρR₀ : ρ < R₀)
    {M : ℕ} (hMn : ∀ n : Order, trialPhaseBallOrder (n.val - 1) + 14 ≤ M)
    (S : Order → ∀ j : ℕ, q.Source j none →L[ℝ] q.Field j none)
    (T : Order → q.Field 32 none →L[ℝ] q.Source 0 none)
    (hS : ∀ n h, T n (S n 32 h) = q.lowerSource (Nat.zero_le 32) none h)
    (hlow : ∀ n j, 32 ≤ j → j ≤ M → ∀ h, q.lowerField (Nat.zero_le j) none (S n j h) =
      S n 0 (q.lowerSource (Nat.zero_le j) none h))
    (θ : Order → Slow → ℝ)
    (hθ : ∀ n : Order, ContDiff ℝ (trialPhaseBallOrder (n.val - 1) + 14 : ℕ) (θ n))
    (hθ₀ : ∀ n, Periodic (θ n) ((1, 0), 0)) (hθ₁ : ∀ n, Periodic (θ n) ((0, 1), 0))
    (hθ0 : ∀ n (y : Slow), ‖y.2‖ < ρ → θ n y ≠ 0)
    (hop : ∀ (n : Order) (z : q.fieldSpace), ∀ᵐ y ∂(volume : Measure Slow).restrict
      (univ ×ˢ Metric.ball (0 : Space) ρ),
        θ n y * shiftedInteriorChartOperator (2 / ((p : ℝ) - 1)) δ
          (((n.val - 1 : ℕ) : ℝ) * δ) (q.ε⁻¹ • q.Ω) e
            (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η (hyperboloidBaseGraph base))
              (q.readBall z.1 : Slow → ℝ) y =
            q.sourceRead R₀ (T n (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 32 none) z))
              (periodicEnergyCover y)) :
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
  intro rate g₀ m dirs W U periods src A
  obtain ⟨hgC, hg₀, hg₁, hW, hw⟩ := hbase.hyperboloidGraph e
  have hα : (2 / ((p : ℝ) - 1)) ≠ 0 :=
    div_ne_zero two_ne_zero (sub_ne_zero.2 (by exact_mod_cast hp.ne'))
  have hg2 : ContDiff ℝ 2 g₀ := hgC.of_le
    (by exact_mod_cast (show 2 ≤ trialWaveBallOrder 2 + 3 by omega))
  have hJ : ContDiff ℝ 1 (shiftedInteriorChartGraphFirst e
      fun η => graphTrialBallSlowSlice rate η g₀) := by
    exact_mod_cast contDiff_chartGraphFirst (k := 1) (rate := rate) e (by exact_mod_cast hg2)
  -- the prefactors with the cutoff
  let θ' (n : Order) : Slow → ℝ := fun y => (cellCutoff ρ R₀ : Slow → ℝ) y * θ n y
  have hθ' (n : Order) : ContDiff ℝ (trialPhaseBallOrder (n.val - 1) + 14 : ℕ) (θ' n) :=
    (contDiff_infty.1 (joinedSmoothAlgebra_contDiff (cellCutoff ρ R₀)) _).mul (hθ n)
  have hcut {c : Angles} (y : Slow) : (cellCutoff ρ R₀ : Slow → ℝ) (y + (c, 0)) =
      (cellCutoff ρ R₀ : Slow → ℝ) y := cellCutoff_congr ρ R₀ (add_zero y.2)
  have hθ'₀ (n : Order) : Periodic (θ' n) ((1, 0), 0) := fun y => by
    change (cellCutoff ρ R₀ : Slow → ℝ) _ * θ n _ = _
    rw [hcut, hθ₀ n y]
  have hθ'₁ (n : Order) : Periodic (θ' n) ((0, 1), 0) := fun y => by
    change (cellCutoff ρ R₀ : Slow → ℝ) _ * θ n _ = _
    rw [hcut, hθ₁ n y]
  choose C hC using fun n : Order =>
    (isCompact_closedCell R₀).exists_bound_of_continuousOn (hθ' n).continuous.continuousOn
  let G (n : Order) : Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ] periodicDirichletEnergy dirs R₀ :=
    q.localSolver hρ hρR₀ e (S n 0) (hθ' n).continuous.measurable (hC n)
  refine ⟨G, fun n s v hv => ?_, fun n b B _ hb x hx => ?_⟩
  · exact q.localSolver_weak hρ hρR₀ e hα hg2 hg₀ hg₁ (contDiff_seedTensor_comp _ hJ hW hw) hW hw
      (A n) (fun i j => hbase.array_cover e hρR₀.le n i j) (S n 0) (S n 32) (T n) (hS n)
        (hlow n 32 le_rfl ((order_budget n).1.trans (hMn n))) (hθ n).continuous (hθ₀ n) (hθ₁ n)
          (hθ0 n) (hop n) _ (hC n) (hθ'₀ n) (hθ'₁ n) (fun y hy => by
            change (cellCutoff ρ R₀ : Slow → ℝ) y * θ n y = θ n y
            rw [cellCutoff_eq_one hρ hρR₀ hy.le, one_mul]) s hv
  · obtain ⟨h32, hwave, hgraph⟩ := order_budget n
    let F := shiftedOrderChartWeightedSource rate e g₀ b
    have hF : ContDiff ℝ (trialPhaseBallOrder (n.val - 1) + 14 : ℕ) F :=
      contDiff_weightedSource e (hgC.of_le (by exact_mod_cast hgraph))
        (hb.contDiff.of_le (by exact_mod_cast hwave)) hw
    have hF₀ : Periodic F ((1, 0), 0) :=
      weightedSource_periodic e hg₀ (hb.periodic _ ⟨(1, 0), by simp, rfl⟩)
    have hF₁ : Periodic F ((0, 1), 0) :=
      weightedSource_periodic e hg₁ (hb.periodic _ ⟨(0, 1), by simp, rfl⟩)
    obtain ⟨h, hh⟩ := q.exists_source_of_contDiff (j := trialPhaseBallOrder (n.val - 1) + 14)
      (G := fun y => θ' n y * F y) ((hθ' n).mul hF)
        (fun y => congrArg₂ (· * ·) (hθ'₀ n y) (hF₀ y))
          (fun y => congrArg₂ (· * ·) (hθ'₁ n y) (hF₁ y)) (r := (ρ + R₀) / 2) (R := R₀)
            (by linarith) (by linarith) fun y hy => by
              change (cellCutoff ρ R₀ : Slow → ℝ) y * θ n y * F y = 0
              rw [cellCutoff_eq_zero hρ hρR₀ hy, zero_mul, zero_mul]
    have hsol : G n (src n b) = q.readback hρ hρR₀ e (q.lowerField
        (Nat.zero_le (trialPhaseBallOrder (n.val - 1) + 14)) none
          (S n (trialPhaseBallOrder (n.val - 1) + 14) h)) := by
      change q.localSolver hρ hρR₀ e (S n 0) _ (hC n) (shiftedCloseSource R₀ F) = _
      rw [q.localSolver_apply hρ hρR₀ e,
        cellMultiplier_source (hθ' n).continuous (hC n) hF.continuous,
        ← hh, hlow n _ h32 (hMn n)]
    obtain ⟨V, v, hV, hxV, hVU, hv, hword⟩ := q.exists_words_readback hρ hρR₀ e
      (S n (trialPhaseBallOrder (n.val - 1) + 14) h) hx
    refine ⟨V, v, EuclideanSpace.basisFun (Fin 5) ℝ, wordDirection, finSuccEquiv 4, hV, hxV, hVU,
      ?_, fun j => ?_, fun w hw => hword w (hw.trans (Nat.add_le_add_left (by norm_num) _))⟩
    · rw [hsol]
      exact hv
    · exact (wordDirection_finSuccEquiv j).symm

end JoinedParams

end NLW
