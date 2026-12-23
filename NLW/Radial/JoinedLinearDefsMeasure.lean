module

public import NLW.Radial.JoinedLinearDefsMaps
public import NLW.Radial.JoinedLinearDefsSlots
public import NLW.Radial.OuterWeightGradient
public import NLW.Radial.SmallProductCell
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted measures of the joined norms

Section 5.1, (5.11). The norms `𝒳_m` and `𝒴_m` are taken with the weights `ρ` and `ρ_c` for every
center `ω_*` and with the weight one. A center is an element of `Option UnitSphere`, and `none` is
the weight one. The measure on the ball is the hyperbolic volume of the ball `ξ ≤ ξ(x_c)` times a
period cell of the torus. The measure on the outer interval is `dx` times the period cell times the
area of the sphere of radius `J / ε`. For fixed `ε` any two weights are comparable, so the slots
with one weight are read in the measure of every other weight.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

theorem joinedBallCutoff_mem_Icc (s : ℝ) : joinedBallCutoff s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨L, h⟩ := isControlledBallCutoff_joinedBallCutoff
  exact ⟨h.nonneg s, (h.monotone (le_max_left s 2)).trans_eq (h.one _ (le_max_right s 2))⟩

/-- A measure with a density is bounded by the measure with a comparable density. -/
theorem joinedLinear_withDensity_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {w w' : X → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, w x ≤ C * w' x) :
    μ.withDensity (fun x => ENNReal.ofReal (w x)) ≤
      ENNReal.ofReal C • μ.withDensity fun x => ENNReal.ofReal (w' x) := by
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (h.mono fun x hx => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hx

namespace JoinedParams

variable (q : JoinedParams)

/-- The weight on the ball: one, or the localized weight `ρ` with the given center. -/
@[expose] noncomputable def ballWeight : Option UnitSphere → Space → ℝ
  | none => fun _ => 1
  | some y => hyperbolicBallRho q.ε q.N₀ joinedBallCutoff y

/-- The weight on the outer interval: one, or the localized weight `ρ_c`. -/
@[expose] noncomputable def outerWeight : Option UnitSphere → Cell → ℝ
  | none => fun _ => 1
  | some y => fun z => radialOuterRho q.ε q.ℓ q.α q.N₀ y z.2

/-- The torus cell times the hyperbolic ball `ξ ≤ ξ(x_c)`, without weight. -/
@[expose] noncomputable def ballBaseMeasure : Measure Cell :=
  ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).prod
    (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 q.xiCut))

/-- The weighted measure on the ball. -/
@[expose] noncomputable def ballMeasure (i : Option UnitSphere) : Measure Cell :=
  q.ballBaseMeasure.withDensity fun y => ENNReal.ofReal (q.ballWeight i y.2)

/-- The weighted measure on the outer interval. -/
@[expose] noncomputable def outerMeasure (i : Option UnitSphere) : Measure Outer :=
  joinedOuterMeasure q.left q.right (smallCellMeasure q.S) fun z => q.outerWeight i z.2

/-- The constant which compares any two weights. -/
@[expose] noncomputable def weightRatio : ℝ := 1 + 4 * Real.exp (2 * q.xiCut)

theorem one_le_weightRatio : 1 ≤ q.weightRatio :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.exp_pos _).le)

theorem weightRatio_pos : 0 < q.weightRatio := zero_lt_one.trans_le q.one_le_weightRatio

theorem ballWeight_pos (i : Option UnitSphere) (Y : Space) : 0 < q.ballWeight i Y := by
  cases i with
  | none => exact one_pos
  | some y => exact hyperbolicBallRho_pos _ _ (fun s => (joinedBallCutoff_mem_Icc s).1) _ _

theorem outerWeight_pos (i : Option UnitSphere) (z : Cell) : 0 < q.outerWeight i z := by
  cases i with
  | none => exact one_pos
  | some y => exact radialOuterRho_pos _ _ _ _ _ _

theorem continuous_outerWeight (i : Option UnitSphere) : Continuous (q.outerWeight i) := by
  cases i with
  | none => exact continuous_const
  | some y => exact (contDiff_radialOuterRho _ _ _ _ _).continuous.comp continuous_snd

private theorem inv_one_add_le_one {a : ℝ} (ha : 0 ≤ a) : (1 + a)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right ha)

theorem ballWeight_le_one (i : Option UnitSphere) (Y : Space) : q.ballWeight i Y ≤ 1 := by
  cases i with
  | none => exact le_rfl
  | some y =>
    refine inv_one_add_le_one (mul_nonneg (mul_nonneg (mul_nonneg ?_
      (joinedBallCutoff_mem_Icc _).1) (Real.exp_pos _).le) (sq_nonneg _))
    exact pow_nonneg q.eps_pos.le _

theorem outerWeight_le_one (i : Option UnitSphere) (z : Cell) : q.outerWeight i z ≤ 1 := by
  cases i with
  | none => exact le_rfl
  | some y => exact inv_one_add_le_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem norm_sub_sq_le {x y : Space} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) : ‖x - y‖ ^ 2 ≤ 4 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (add_le_add hx hy.le)) 2).trans
    (by norm_num)

private theorem one_le_mul_inv {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c) : 1 ≤ (1 + c) * (1 + a)⁻¹ := by
  rw [← div_eq_mul_inv, one_le_div (by linarith)]
  linarith

/-- On the ball `ξ ≤ ξ(x_c)` every weight is bounded below. -/
theorem one_le_mul_ballWeight (i : Option UnitSphere) {Y : Space}
    (hY : Y ∈ hyperbolicChartClosedBall 0 q.xiCut) : 1 ≤ q.weightRatio * q.ballWeight i Y := by
  cases i with
  | none =>
    change 1 ≤ q.weightRatio * 1
    rw [mul_one]
    exact q.one_le_weightRatio
  | some y =>
    have hr : Real.arsinh ‖Y‖ ≤ q.xiCut := by
      have h : hyperbolicChartDist Y 0 ≤ q.xiCut := hY
      rwa [hyperbolicChartDist, joinedHyperboloidBoost_zero] at h
    have hr₀ : 0 ≤ Real.arsinh ‖Y‖ := Real.arsinh_nonneg_iff.2 (norm_nonneg _)
    have hc := joinedBallCutoff_mem_Icc (Real.arsinh ‖Y‖)
    have he : 0 ≤ q.ε ^ (2 * q.N₀) := pow_nonneg q.eps_pos.le _
    have he₁ : q.ε ^ (2 * q.N₀) ≤ 1 := pow_le_one₀ q.eps_pos.le q.eps_lt_one.le
    have hexp : Real.exp ((2 - 2 * q.ε ^ 3) * Real.arsinh ‖Y‖) ≤ Real.exp (2 * q.xiCut) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg (pow_pos q.eps_pos 3).le hr₀]
    have hn : ‖‖Y‖⁻¹ • Y - (y : Space)‖ ^ 2 ≤ 4 := by
      refine norm_sub_sq_le ?_ (mem_sphere_zero_iff_norm.1 y.2)
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    refine one_le_mul_inv (mul_nonneg (mul_nonneg (mul_nonneg he hc.1) (Real.exp_pos _).le)
      (sq_nonneg _)) ?_
    rw [mul_comm (4 : ℝ)]
    refine mul_le_mul ?_ hn (sq_nonneg _) (Real.exp_pos _).le
    refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans hexp
    exact (mul_le_of_le_one_left hc.1 he₁).trans hc.2

/-- On the unit sphere every weight is bounded below. -/
theorem one_le_mul_outerWeight (i : Option UnitSphere) {z : Cell} (hz : ‖z.2‖ = 1) :
    1 ≤ q.weightRatio * q.outerWeight i z := by
  cases i with
  | none =>
    change 1 ≤ q.weightRatio * 1
    rw [mul_one]
    exact q.one_le_weightRatio
  | some y =>
    have he : 0 ≤ q.ε ^ q.N₀ := pow_nonneg q.eps_pos.le _
    have he₁ : q.ε ^ q.N₀ ≤ 1 := pow_le_one₀ q.eps_pos.le q.eps_lt_one.le
    refine one_le_mul_inv (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    rw [mul_comm (4 : ℝ)]
    refine mul_le_mul ?_ (norm_sub_sq_le hz.le (mem_sphere_zero_iff_norm.1 y.2)) (sq_nonneg _)
      (Real.exp_pos _).le
    rw [mul_pow, ← Real.exp_natCast_mul]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ he he₁)).trans
      (Real.exp_le_exp.2 ?_)
    have h₁ := mul_nonneg (pow_pos q.eps_pos 3).le q.xiCut_pos.le
    change ((2 : ℕ) : ℝ) * ((1 - q.ε ^ 3) * q.xiCut) ≤ 2 * q.xiCut
    push_cast
    linarith

section Finite

private theorem chartVolume_ball_lt_top (R : ℝ) :
    hyperbolicChartVolume (hyperbolicChartClosedBall 0 R) < (⊤ : ℝ≥0∞) := by
  have h : hyperbolicChartVolume ≤ (volume : Measure Space) := by
    rw [hyperbolicChartVolume]
    refine (withDensity_mono (g := 1) (ae_of_all _ fun x => ?_)).trans_eq withDensity_one
    rw [Pi.one_apply, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ?_)
    rw [joinedHyperboloidTime]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])
  exact (h _).trans_lt (isCompact_hyperbolicChartClosedBall 0 R).measure_lt_top

instance JoinedLinearDefsMeasure.isFiniteMeasure_ballBaseMeasure :
    IsFiniteMeasure q.ballBaseMeasure := by
  have : IsFiniteMeasure (hyperbolicChartVolume.restrict
      (hyperbolicChartClosedBall 0 q.xiCut)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact chartVolume_ball_lt_top _⟩
  unfold ballBaseMeasure
  infer_instance

theorem ballBaseMeasure_ae_mem : ∀ᵐ y ∂q.ballBaseMeasure,
    y ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ hyperbolicChartClosedBall 0 q.xiCut := by
  have : IsFiniteMeasure (hyperbolicChartVolume.restrict
      (hyperbolicChartClosedBall 0 q.xiCut)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact chartVolume_ball_lt_top _⟩
  have h₁ : ∀ᵐ y ∂q.ballBaseMeasure, y.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine Measure.quasiMeasurePreserving_fst.ae ?_
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have h₂ : ∀ᵐ y ∂q.ballBaseMeasure, y.2 ∈ hyperbolicChartClosedBall 0 q.xiCut :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_hyperbolicChartClosedBall 0 _))
  filter_upwards [h₁, h₂] with y hy hy'
  exact ⟨hy, hy'⟩

instance JoinedLinearDefsMeasure.isFiniteMeasure_ballMeasure (i : Option UnitSphere) :
    IsFiniteMeasure (q.ballMeasure i) := by
  have h : q.ballMeasure i ≤ q.ballBaseMeasure := by
    refine (withDensity_mono (g := 1) (ae_of_all _ fun x => ?_)).trans_eq withDensity_one
    rw [Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (q.ballWeight_le_one i _)
  exact isFiniteMeasure_of_le _ h

/-- Smooth functions on the ball are square integrable. -/
theorem ballMeasure_memLp (i : Option UnitSphere) (f : Ball) :
    MemLp (f : Cell → ℝ) 2 (q.ballMeasure i) :=
  joinedSmoothAlgebra_memLp (μ := q.ballMeasure i) ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_hyperbolicChartClosedBall 0 q.xiCut))
      ((withDensity_absolutelyContinuous _ _).ae_le q.ballBaseMeasure_ae_mem) f

/-- Smooth functions on the outer interval are square integrable. -/
theorem outerMeasure_memLp (i : Option UnitSphere) (f : Smooth) :
    MemLp (f : Outer → ℝ) 2 (q.outerMeasure i) :=
  joinedOuterMeasure_memLp isCompact_smallCellSet (ae_smallCellMeasure q.S)
    ((q.continuous_outerWeight i).comp continuous_snd) f

/-- The measures on the ball with two weights are comparable. -/
theorem ballMeasure_le (i i₀ : Option UnitSphere) :
    q.ballMeasure i ≤ ENNReal.ofReal q.weightRatio • q.ballMeasure i₀ :=
  joinedLinear_withDensity_le q.weightRatio_pos.le (q.ballBaseMeasure_ae_mem.mono fun _ hy =>
    (q.ballWeight_le_one i _).trans (q.one_le_mul_ballWeight i₀ hy.2))

/-- The measures on the outer interval with two weights are comparable. -/
theorem outerMeasure_le (i i₀ : Option UnitSphere) :
    q.outerMeasure i ≤ ENNReal.ofReal q.weightRatio • q.outerMeasure i₀ := by
  refine joinedLinear_withDensity_le q.weightRatio_pos.le (ae_restrict_of_ae ?_)
  have h : ∀ᵐ z ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), z.2 ∈ smallCellSet :=
    Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S)
  exact h.mono fun z hz => (q.outerWeight_le_one i _).trans
    (q.one_le_mul_outerWeight i₀ (mem_sphere_zero_iff_norm.1 hz.2))

end Finite

end JoinedParams

end NLW
