module

public import NLW.Acoustic.JoinedLinearLineParts
public import NLW.Acoustic.TimeLineOutwardExtTransport
public import NLW.Radial.JoinedLinearDefsTame
import all NLW.Acoustic.AcousticTubeLimit
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Directional jets of smooth functions on the torus

Section 6.5, Theorem 3(ii). The four physical fields `∂_τ` and `∂_y` commute, hence their words are
monomials. The derivatives of order at most `k` of a smooth periodic function form a directional jet
on the torus times the unit ball, and a jet with the Dirichlet condition if the function vanishes on
the unit sphere.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance joinedLinearLineMulti_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable

variable (q : JoinedParams)

theorem linePhys_comm (i j : Fin 4) (g : Ball) :
    q.linePhys i (q.linePhys j g) = q.linePhys j (q.linePhys i g) := by
  have h (i j : Fin 4) (y : Cell) : (q.linePhys i (q.linePhys j g) : Cell → ℝ) y =
      fderiv ℝ (fderiv ℝ (g : Cell → ℝ)) y (q.lineStep i) (q.lineStep j) := by
    have h₁ : (q.linePhys j g : Cell → ℝ) = fun y => fderiv ℝ (g : Cell → ℝ) y (q.lineStep j) :=
      funext fun y => linePhys_eq_fderiv q j g y
    have h₂ : DifferentiableAt ℝ (fderiv ℝ (g : Cell → ℝ)) y :=
      ((joinedSmoothAlgebra_contDiff g).fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
    rw [linePhys_eq_fderiv, h₁, fderiv_clm_apply h₂ (differentiableAt_const _)]
    simp
  refine Subtype.ext (funext fun y => ?_)
  rw [h i j, h j i]
  exact ((joinedSmoothAlgebra_contDiff g).contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- The monomial `∂_τ^{a₀} ∂₁^{a₁} ∂₂^{a₂} ∂₃^{a₃}`. -/
@[expose] noncomputable def lineMulti (a : Fin 4 → ℕ) : Module.End ℝ Ball :=
  (q.linePhys 0).toLinearMap ^ a 0 * ((q.linePhys 1).toLinearMap ^ a 1 *
    ((q.linePhys 2).toLinearMap ^ a 2 * (q.linePhys 3).toLinearMap ^ a 3))

private theorem commute_phys (i j : Fin 4) :
    Commute (q.linePhys i).toLinearMap (q.linePhys j).toLinearMap :=
  LinearMap.ext fun g => linePhys_comm q i j g

private theorem move {M : Type*} [Monoid M] {x y : M} (h : Commute x y) (z : M) :
    y * (x * z) = x * (y * z) := by
  rw [← mul_assoc, ← h.eq, mul_assoc]

theorem lineMulti_zero (g : Ball) : lineMulti q 0 g = g := rfl

/-- One more derivative in the direction `i`. -/
theorem lineMulti_succ {a c : Fin 4 → ℕ} {i : Fin 4} (hi : c i = a i + 1)
    (h : ∀ j, j ≠ i → c j = a j) (g : Ball) : lineMulti q c g = q.linePhys i (lineMulti q a g) := by
  have hc (i j : Fin 4) (n : ℕ) := (commute_phys q i j).pow_right n
  have key : lineMulti q c = (q.linePhys i).toLinearMap * lineMulti q a := by
    unfold lineMulti
    fin_cases i
    · rw [show c 0 = a 0 + 1 from hi, h 1 (by decide), h 2 (by decide), h 3 (by decide), pow_succ',
        mul_assoc]
      rfl
    · rw [show c 1 = a 1 + 1 from hi, h 0 (by decide), h 2 (by decide), h 3 (by decide), pow_succ',
        mul_assoc]
      exact move (hc 1 0 _) _
    · rw [show c 2 = a 2 + 1 from hi, h 0 (by decide), h 1 (by decide), h 3 (by decide), pow_succ',
        mul_assoc, move (hc 2 1 _)]
      exact move (hc 2 0 _) _
    · rw [show c 3 = a 3 + 1 from hi, h 0 (by decide), h 1 (by decide), h 2 (by decide), pow_succ',
        move (hc 3 2 _), move (hc 3 1 _)]
      exact move (hc 3 0 _) _
  rw [key]
  rfl

/-- Every word in the four fields is a monomial. -/
theorem derivationWord_eq_lineMulti (b : List (Fin 4)) (g : Ball) :
    derivationWord q.linePhys b g = lineMulti q (fun i => b.count i) g := by
  induction b with
  | nil =>
    change g = lineMulti q (fun i => ([] : List (Fin 4)).count i) g
    simp only [List.count_nil]
    exact (lineMulti_zero q g).symm
  | cons i b ih =>
    change q.linePhys i (derivationWord q.linePhys b g) = _
    rw [ih]
    exact (lineMulti_succ q (by rw [List.count_cons_self])
      (fun j hj => List.count_cons_of_ne (Ne.symm hj)) g).symm

theorem lineMulti_mem_periodic (a : Fin 4 → ℕ) {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    lineMulti q a g ∈ joinedLinearBallPeriodic := by
  have h (i : Fin 4) (n : ℕ) {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
      ((q.linePhys i).toLinearMap ^ n) g ∈ joinedLinearBallPeriodic := by
    induction n with
    | zero => exact hg
    | succ n ih =>
      rw [pow_succ']
      exact linePhys_mem_periodic q i ih
  exact h 0 _ (h 1 _ (h 2 _ (h 3 _ hg)))

section Jet

variable {q}

theorem lineMulti_successor {k : ℕ} {a c : AcousticMultiIndex k} {i : Fin 4}
    (h : a.IsSuccessor c i) (g : Ball) :
    lineMulti q (fun j => (c.1 j : ℕ)) g = q.linePhys i (lineMulti q (fun j => (a.1 j : ℕ)) g) :=
  lineMulti_succ q (by rw [h i, ite_eq_left rfl]) (fun j hj => by rw [h j, ite_eq_right hj, add_zero]) g

/-- The finite measure on the torus times the unit ball. -/
private theorem isFinite_ball : IsFiniteMeasure ((volume : Measure Circle₂).prod
    ((volume : Measure Space).restrict (Metric.ball 0 1))) := by
  have hfm : IsFiniteMeasure ((volume : Measure Space).restrict (Metric.ball 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  infer_instance

/-- A continuous function is square integrable on the torus times the unit ball. -/
theorem memLp_lineTorus {f : Circle₂ × Space → ℝ} (hf : Continuous f) :
    MemLp f 2 ((volume : Measure Circle₂).prod
      ((volume : Measure Space).restrict (Metric.ball 0 1))) := by
  have := isFinite_ball
  obtain ⟨M, hM⟩ := ((isCompact_univ (X := Circle₂)).prod
    (isCompact_closedBall (0 : Space) 1)).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  have hm : ∀ᵐ p ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict
      (Metric.ball 0 1)), p.2 ∈ Metric.ball (0 : Space) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  filter_upwards [hm] with p hp
  exact hM p ⟨mem_univ _, Metric.ball_subset_closedBall hp⟩

/-- The directional jet of order `k` of a smooth periodic function on the torus times the unit
ball. -/
@[expose] noncomputable def lineTorusJet (q : JoinedParams) (k : ℕ) {g : Ball}
    (hg : g ∈ joinedLinearBallPeriodic) : TimeLineOutwardExtTorusJet k (Metric.ball (0 : Space) 1) :=
  WithLp.toLp 2 fun a => (memLp_lineTorus (continuous_lineTorusFun
    (lineMulti_mem_periodic q (fun j => (a.1 j : ℕ)) hg))).toLp

theorem lineTorusJet_coe (k : ℕ) {g : Ball} (hg : g ∈ joinedLinearBallPeriodic)
    (a : AcousticMultiIndex k) : ∀ᵐ p ∂(volume : Measure Circle₂).prod
      ((volume : Measure Space).restrict (Metric.ball 0 1)),
        lineTorusJet q k hg a p = lineTorusFun (lineMulti q (fun j => (a.1 j : ℕ)) g) p :=
  MemLp.coeFn_toLp (memLp_lineTorus (continuous_lineTorusFun
    (lineMulti_mem_periodic q (fun j => (a.1 j : ℕ)) hg)))

/-- The derivatives of a smooth periodic function are weak derivatives. -/
theorem hasPartialOn_lineTorusJet (k : ℕ) {g : Ball} (hg : g ∈ joinedLinearBallPeriodic)
    {O : Set Space} {a c : AcousticMultiIndex k} {i : Fin 4} (h : a.IsSuccessor c i)
    (hO : O ⊆ Metric.ball 0 1 ∨ ∀ y : Cell, ‖y.2‖ = 1 →
      (lineMulti q (fun j => (a.1 j : ℕ)) g : Cell → ℝ) y = 0) :
    HasTimeLineOutwardExtPartialOn q.lineDirection O i (lineTorusJet q k hg a)
      (lineTorusJet q k hg c) := by
  intro ψ hψ hc hs
  have h₁ := hasPartialOn_linePhys (q := q) (lineMulti_mem_periodic q (fun j => (a.1 j : ℕ)) hg) hO i
    hψ hc hs
  rw [← lineMulti_successor h] at h₁
  refine Eq.trans (integral_congr_ae ?_) (h₁.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [lineTorusJet_coe (q := q) k hg a] with p hp
    rw [hp]
  · filter_upwards [lineTorusJet_coe (q := q) k hg c] with p hp
    rw [hp]

/-- The jet of a smooth periodic function which vanishes on the unit sphere has the Dirichlet
condition. -/
theorem isDirichletJet_lineTorusJet (k : ℕ) {g : Ball} (hg : g ∈ joinedLinearBallPeriodic)
    (h0 : ∀ y : Cell, ‖y.2‖ = 1 → (g : Cell → ℝ) y = 0) :
    IsTimeLineOutwardExtDirichletJet q.lineDirection (lineTorusJet q k hg) :=
  ⟨fun _ _ _ h => hasPartialOn_lineTorusJet k hg h (Or.inl subset_rfl),
    fun _ _ _ h => hasPartialOn_lineTorusJet k hg h (Or.inr fun y hy => h0 y hy)⟩

/-- The square of the norm of a class in `L²` as an integral. -/
theorem line_ofReal_norm_toLp_sq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f : Z → ℝ}
    (hf : MemLp f 2 μ) : ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  have h : ‖hf.toLp f‖ₑ = eLpNorm f 2 μ := Lp.eNorm_toLp hf
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, h,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The square of the norm of a directional jet as an integral over the period cell. -/
theorem lineTorusConstant_mul_norm_sq (k : ℕ) {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    lineTorusConstant * ENNReal.ofReal (‖lineTorusJet q k hg‖ ^ 2) =
      ∫⁻ y, ∑ a : AcousticMultiIndex k, ENNReal.ofReal
        ((lineMulti q (fun j => (a.1 j : ℕ)) g : Cell → ℝ) y ^ 2)
          ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) := by
  have hc (a : AcousticMultiIndex k) := continuous_lineTorusFun
    (lineMulti_mem_periodic q (fun j => (a.1 j : ℕ)) hg)
  have hm (a : AcousticMultiIndex k) : Measurable fun p : Circle₂ × Space => ENNReal.ofReal
      (lineTorusFun (lineMulti q (fun j => (a.1 j : ℕ)) g) p ^ 2) :=
    ((hc a).pow 2).measurable.ennreal_ofReal
  have h₁ : ENNReal.ofReal (‖lineTorusJet q k hg‖ ^ 2) =
      ∫⁻ p, ∑ a : AcousticMultiIndex k, ENNReal.ofReal
        (lineTorusFun (lineMulti q (fun j => (a.1 j : ℕ)) g) p ^ 2)
          ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict (Metric.ball 0 1)) := by
    rw [lintegral_finsetSum _ fun a _ => hm a, PiLp.norm_sq_eq_of_L2,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun a _ => line_ofReal_norm_toLp_sq (memLp_lineTorus (hc a))
  rw [h₁, ← lintegral_lineTorusPoint _ (Finset.measurable_sum _ fun a _ => hm a)]
  refine lintegral_congr fun y => Finset.sum_congr rfl fun a _ => ?_
  rw [lineTorusFun_point (lineMulti_mem_periodic q (fun j => (a.1 j : ℕ)) hg)]

end Jet

end NLW
