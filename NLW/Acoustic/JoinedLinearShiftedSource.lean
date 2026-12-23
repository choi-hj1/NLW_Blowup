module

public import NLW.Acoustic.JoinedLinearShiftedCore
public import NLW.Acoustic.JoinedLinearShiftedBound
import NLW.Radial.JoinedLinearBallVolume
import NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A joined source as a square integrable function on the periodic cell

Section 5.1, (5.2), and Section 6.5. A joined source `(h, H)` defines one function of the ball
coordinates: it is `h` for `κ ≥ K` and `(d_b ε² / (4 κ))⁻¹ H` at the corresponding point for `κ <
K`. For smooth joined sources this function is smooth and periodic. The file extends the map to a
bounded map from the sources of order zero with weight one to the square integrable functions on the
periodic cell with `|Y| ≤ R`. Its norm depends on `ε`. -/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

section Regular

theorem contDiffAt_sourceFactorAt {Y : Space} (hY : Y ≠ 0) : ContDiffAt ℝ ∞ q.sourceFactorAt Y :=
  (contDiffAt_comp_radius q.contDiffOn_amplitudeAt hY).mul
    (contDiffAt_const.div (contDiffAt_const.mul (q.contDiffAt_ballKappa hY))
      (mul_pos four_pos (q.ballKappa_pos Y)).ne')

/-- The inverse of the source factor, cut off near the center. -/
@[expose] noncomputable def sourceFactorInverse : Ball :=
  q.cutBall (fun y => (q.sourceFactorAt y.2)⁻¹) fun y hy =>
    ((q.contDiffAt_sourceFactorAt hy).inv (q.sourceFactorAt_pos _).ne').comp y contDiffAt_snd

/-- The function of a smooth joined source, as a linear map into the smooth functions on the
ball. -/
@[expose] noncomputable def readSourceBall : Ball × Smooth →ₗ[ℝ] Ball :=
  LinearMap.mulLeft ℝ q.ballOuterCutoff ∘ₗ LinearMap.fst ℝ Ball Smooth +
    LinearMap.mulLeft ℝ ((1 - q.ballOuterCutoff) * q.sourceFactorInverse) ∘ₗ q.outerPull ∘ₗ
      LinearMap.snd ℝ Ball Smooth

private theorem readSourceBall_value (h : Ball × Smooth) (y : Cell) :
    (q.readSourceBall h : Cell → ℝ) y = (q.ballOuterCutoff : Cell → ℝ) y * (h.1 : Cell → ℝ) y +
      (1 - (q.ballOuterCutoff : Cell → ℝ) y) * (q.sourceFactorInverse : Cell → ℝ) y *
        (q.outerPull h.2 : Cell → ℝ) y := rfl

private theorem cutoff_eq (y : Cell) : (q.ballOuterCutoff : Cell → ℝ) y =
    1 - joinedShellErrorCutoff q.K (q.ballKappa y.2) := rfl

private theorem sourceFactorInverse_eq {y : Cell} (h : q.ballKappa y.2 ≤ 3 / 2 * q.K) :
    (q.sourceFactorInverse : Cell → ℝ) y = (q.sourceFactorAt y.2)⁻¹ := by
  change (q.farCutoff : Cell → ℝ) y * _ = _
  rw [q.farCutoff_eq_one h, one_mul]

/-- On the overlap the outer component of a joined source read in the ball coordinates is the
component on the ball. -/
private theorem outer_eq_ball {h : Ball × Smooth} (hh : h ∈ q.sourceSpace) {y : Cell}
    (h₁ : 9 / 10 * q.K < q.ballKappa y.2) (h₂ : q.ballKappa y.2 < 3 / 2 * q.K) :
    (q.sourceFactorAt y.2)⁻¹ * (h.2 : Outer → ℝ) (q.readPoint y) = (h.1 : Cell → ℝ) y := by
  have hK := q.K_pos
  have hY : y.2 ≠ 0 := by
    intro h
    rw [h] at h₂
    linarith [q.three_mul_K_lt_ballKappa_zero]
  have hx : 1 + q.ε * q.ballOuter y.2 = q.ballKappa y.2 := by
    rw [ballOuter, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have hmem : q.ballOuter y.2 ∈ q.overlap := q.mem_overlap.2 (by rw [hx]; exact ⟨h₁, h₂⟩)
  have hxi := q.xi_ballOuter (Y := y.2) (by linarith) (by linarith)
  have hnorm : ‖(q.readPoint y).2.2‖ = 1 := by
    change ‖‖y.2‖⁻¹ • y.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hY)]
  have hagree := hh.2.2 (q.readPoint y) hmem hnorm
  have hpoint : ((q.readPoint y).2.1 + q.phase (q.readPoint y).1 • q.Ω,
      q.radius (q.readPoint y).1 • (q.readPoint y).2.2) = y := by
    refine Prod.ext ?_ ?_
    · change y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω +
        q.phaseAt (q.xi (q.ballOuter y.2)) • q.Ω = y.1
      rw [hxi, sub_add_cancel]
    · change Real.sinh (q.xi (q.ballOuter y.2)) • ‖y.2‖⁻¹ • y.2 = y.2
      rw [hxi, hyperbolicRadius, Real.sinh_arsinh, smul_inv_smul₀ (norm_ne_zero_iff.2 hY)]
  have hfac : q.sourceFactor (q.readPoint y).1 = q.sourceFactorAt y.2 := by
    change q.amplitudeAt (q.xi (q.ballOuter y.2)) *
      (q.ε ^ 2 / (4 * q.kappa (q.ballOuter y.2))) = _
    rw [hxi, q.kappa_eq (by rw [hx]; linarith) (by rw [hx]; linarith), hx]
    rfl
  rw [hagree, sourceTransition_apply, hpoint, hfac,
    inv_mul_cancel_left₀ (q.sourceFactorAt_pos _).ne']

/-- The function of a smooth joined source is smooth: it is the value of the linear map
`readSourceBall`. -/
theorem readSource_eq_ball {h : Ball × Smooth} (hh : h ∈ q.sourceSpace) :
    q.readSource h = (q.readSourceBall h : Cell → ℝ) := by
  have hK := q.K_pos
  funext y
  rw [readSourceBall_value]
  unfold readSource
  split_ifs with hκ
  · rcases lt_or_ge (q.ballKappa y.2) (3 / 2 * q.K) with h' | h'
    · rw [q.sourceFactorInverse_eq h'.le, q.outerPull_eq _ h'.le, mul_assoc,
        q.outer_eq_ball hh (by linarith) h']
      ring
    · rw [cutoff_eq, joinedShellErrorCutoff_eq_zero hK (by linarith)]
      ring
  · rw [not_le] at hκ
    rw [cutoff_eq, joinedShellErrorCutoff_eq_one hK (by linarith),
      q.sourceFactorInverse_eq (by linarith), q.outerPull_eq _ (by linarith)]
    ring

theorem readSourceBall_mem_periodic {h : Ball × Smooth} (hh : h ∈ q.sourceSpace) :
    q.readSourceBall h ∈ joinedLinearBallPeriodic := by
  have h₁ : q.ballOuterCutoff ∈ joinedLinearBallPeriodic :=
    mem_ballPeriodic_of_radial fun y y' h => by rw [cutoff_eq, cutoff_eq, h]
  have h₂ : q.sourceFactorInverse ∈ joinedLinearBallPeriodic :=
    mem_ballPeriodic_of_radial fun y y' h => by
      change (q.farCutoff : Cell → ℝ) y * (q.sourceFactorAt y.2)⁻¹ =
        (q.farCutoff : Cell → ℝ) y' * (q.sourceFactorAt y'.2)⁻¹
      rw [q.farCutoff_congr h, h]
  exact add_mem (mul_mem h₁ hh.1) (mul_mem (mul_mem (sub_mem (one_mem _) h₁) h₂)
    (q.outerPull_mem_periodic hh.2.1))

end Regular

section Bound

private theorem exists_factor_bound (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Cell,
    ‖y.2‖ ∈ Ioc q.interfaceRadius b → |(q.sourceFactorAt y.2)⁻¹| ≤ C := by
  let S : Set Space := {Y | q.interfaceRadius ≤ ‖Y‖ ∧ ‖Y‖ ≤ b}
  have hS : IsCompact S := by
    have h := isCompact_closedBall (0 : Space) b
    rw [show Metric.closedBall (0 : Space) b = {Y : Space | ‖Y‖ ≤ b} from
      Set.ext fun Y => mem_closedBall_zero_iff] at h
    exact h.inter_left (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn (fun Y => (q.sourceFactorAt Y)⁻¹) S := fun Y hY =>
    ((q.contDiffAt_sourceFactorAt (norm_pos_iff.1 (q.interfaceRadius_pos.trans_le hY.1))).inv
      (q.sourceFactorAt_pos _).ne').continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  exact ⟨|C|, abs_nonneg _, fun y hy => (hC y.2 ⟨hy.1.le, hy.2⟩).trans (le_abs_self C)⟩

/-- The square integral of the function of a smooth joined source over a period cell and a ball is
at most a constant times the squared norm of order zero of the source with weight one. -/
theorem exists_lintegral_readSource_le (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : q.sourceSpace,
    ∫⁻ y in cellBall b, ENNReal.ofReal (q.readSource h.1 y ^ 2) ∂joinedCellVolume ≤
      ENNReal.ofReal (C * ‖q.smoothSourceJet 0 none h‖ ^ 2) := by
  let r := q.interfaceRadius
  obtain ⟨C₂, hC₂, h₂⟩ := q.exists_factor_bound b
  obtain ⟨D₁, hD₁, hint₁⟩ := q.exists_lintegral_ball_le
  obtain ⟨D₂, hD₂, hint₂⟩ := q.exists_lintegral_readPoint_le b
  obtain ⟨B₁, hB₁, hslot₁⟩ := exists_lintegral_smallJet_le joinedLinearBallLetter
    (q.ballMeasure_memLp none) 0
  obtain ⟨B₂, hB₂, hslot₂⟩ := exists_lintegral_smallJet_le q.outerLetter
    (q.outerMeasure_memLp none) 0
  refine ⟨D₁ * B₁ + C₂ ^ 2 * (D₂ * B₂), by positivity, fun h => ?_⟩
  set M := ‖q.smoothSourceJet 0 none h‖ with hM
  have hsub : cellBall b ⊆ {y : Cell | ‖y.2‖ ≤ r} ∪ {y : Cell | ‖y.2‖ ∈ Ioc r b} :=
    fun y hy => (le_or_gt ‖y.2‖ r).imp id fun h => ⟨h, hy⟩
  have hinner : ∫⁻ y in {y : Cell | ‖y.2‖ ≤ r}, ENNReal.ofReal (q.readSource h.1 y ^ 2)
      ∂joinedCellVolume ≤ ENNReal.ofReal (D₁ * B₁ * M ^ 2) := by
    have hm : Measurable fun y : Cell => ENNReal.ofReal
        (smallJet (joinedLinearPoint y) joinedLinearBallLetter 0 h.1.1 ^ 2) :=
      ((continuous_shiftedSmallJet_point _ 0 _).pow 2).measurable.ennreal_ofReal
    refine le_trans (le_of_eq ?_) ((hint₁ _ hm).trans ((mul_le_mul_right
      (hslot₁ h.1.1 M fun w => ?_) _).trans_eq ?_))
    · refine setLIntegral_congr_fun (measurable_snd.norm measurableSet_Iic) fun y hy => ?_
      have hκ : q.K ≤ q.ballKappa y.2 := not_lt.1 fun h =>
        absurd ((q.ballKappa_lt_iff y.2).1 h) (not_lt.2 hy)
      change ENNReal.ofReal (q.readSource h.1 y ^ 2) =
        ENNReal.ofReal (|(h.1.1 : Cell → ℝ) y| ^ 2)
      rw [sq_abs, readSource, ite_eq_left hκ]
    · exact norm_slot_le (q.smoothSourceJet 0 none h) (Sum.inl w)
    · rw [← ENNReal.ofReal_mul hD₁, mul_assoc]
  have houter : ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc r b}, ENNReal.ofReal (q.readSource h.1 y ^ 2)
      ∂joinedCellVolume ≤ ENNReal.ofReal (C₂ ^ 2 * (D₂ * B₂) * M ^ 2) := by
    let G := fun w : Outer => ENNReal.ofReal
      (smallJet (joinedLinearPoint w) q.outerLetter 0 h.1.2 ^ 2)
    have hm : Measurable G := ((continuous_shiftedSmallJet_point _ 0 _).pow 2).measurable.ennreal_ofReal
    have hper : IsCellPeriodic (fun (p : ℝ × Space) Θ => G (p.1, Θ, p.2)) :=
      isCellPeriodic_outer fun i w => by
        change ENNReal.ofReal (_ ^ 2) = ENNReal.ofReal (_ ^ 2)
        rw [q.smallJet_outer_periodic h.2.2.1]
    calc
      _ ≤ ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc r b}, ENNReal.ofReal (C₂ ^ 2) * G (q.readPoint y)
          ∂joinedCellVolume := by
        refine setLIntegral_mono' (measurable_snd.norm measurableSet_Ioc) fun y hy => ?_
        have hκ : ¬ q.K ≤ q.ballKappa y.2 := not_le.2 ((q.ballKappa_lt_iff y.2).2 hy.1)
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, readSource, ite_eq_right hκ, ← sq_abs]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (h₂ y hy) (abs_nonneg _)
      _ ≤ ENNReal.ofReal (C₂ ^ 2) * (ENNReal.ofReal D₂ * ENNReal.ofReal (B₂ * M ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right ((hint₂ G hm hper).trans
          (mul_le_mul_right (hslot₂ _ M fun w => ?_) _)) _
        exact norm_slot_le (q.smoothSourceJet 0 none h) (Sum.inr w)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hD₂.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
        ring_nf
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add hinner houter).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end Bound

section Extension

variable (R : ℝ)

/-- The class on the periodic cell of the function of a smooth joined source. -/
noncomputable def sourceReadSmooth : q.sourceSpace →ₗ[ℝ] Lp ℝ 2 (periodicEnergyMeasure R) where
  toFun h := (memLp_shiftedClosePeriodicDescent
    (joinedSmoothAlgebra_contDiff (q.readSourceBall h.1)).continuous R).toLp _
  map_add' g h := by
    have hs : q.readSourceBall (g + h).1 = q.readSourceBall g.1 + q.readSourceBall h.1 :=
      map_add q.readSourceBall g.1 h.1
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
    change (q.readSourceBall (g + h).1 : Cell → ℝ) _ = _
    rw [hs]
    rfl
  map_smul' c h := by
    have hs : q.readSourceBall (c • h).1 = c • q.readSourceBall h.1 :=
      map_smul q.readSourceBall c h.1
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
    change (q.readSourceBall (c • h).1 : Cell → ℝ) _ = _
    rw [hs]
    rfl

theorem exists_norm_sourceReadSmooth_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : q.sourceSpace,
    ‖q.sourceReadSmooth R h‖ ≤ C * ‖q.smoothSourceJet 0 none h‖ := by
  obtain ⟨C, hC, h⟩ := q.exists_lintegral_readSource_le R
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun g => ?_⟩
  have hp := periodic_of_mem_ballPeriodic (q.readSourceBall_mem_periodic g.2)
  refine norm_toLp_le_of_cover (memLp_shiftedClosePeriodicDescent
    (joinedSmoothAlgebra_contDiff (q.readSourceBall g.1)).continuous R)
      (f := q.readSource g.1) (fun y => ?_) (by positivity) ?_
  · rw [q.readSource_eq_ball g.2]
    exact shiftedClosePeriodicDescent_cover hp.1 hp.2 y
  · rw [mul_pow, Real.sq_sqrt hC]
    exact h g

/-- The square integrable function on the periodic cell with `|Y| ≤ R` of a joined source of order
zero. -/
noncomputable def sourceRead : q.Source 0 none →L[ℝ] Lp ℝ 2 (periodicEnergyMeasure R) :=
  joinedLinearExtend (V := q.sourceSpace) (q.smoothSourceJet 0 none) (q.sourceReadSmooth R)

theorem sourceRead_jet (h : q.sourceSpace) : q.sourceRead R
    (joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet 0 none) h) =
      q.sourceReadSmooth R h := by
  obtain ⟨C, -, hC⟩ := q.exists_norm_sourceReadSmooth_le R
  exact joinedLinearExtend_jet (V := q.sourceSpace) hC h

/-- On a smooth joined source the class of `sourceRead` lifts to the function `readSource`. -/
theorem sourceReadSmooth_cover (h : q.sourceSpace) :
    ∀ᵐ z ∂periodicEnergyMeasure R, ∀ y : Cell, periodicEnergyCover y = z →
      (q.sourceReadSmooth R h : OuterTorus × Space → ℝ) z = q.readSource h.1 y := by
  have hp := periodic_of_mem_ballPeriodic (q.readSourceBall_mem_periodic h.2)
  filter_upwards [(memLp_shiftedClosePeriodicDescent
    (joinedSmoothAlgebra_contDiff (q.readSourceBall h.1)).continuous R).coeFn_toLp] with z hz y hy
  refine hz.trans ?_
  rw [← hy, q.readSource_eq_ball h.2]
  exact shiftedClosePeriodicDescent_cover hp.1 hp.2 y

end Extension

end JoinedParams

end NLW
