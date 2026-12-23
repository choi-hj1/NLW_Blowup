module

public import NLW.Acoustic.JoinedLinearShiftedVolume
public import NLW.Radial.JoinedLinearDefsNorm
import NLW.Radial.JoinedLinearBallVolume
import NLW.Radial.JoinedLinearBridgeEnergy
import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cartesian derivatives of a joined field in `L²`

Sections 5.1 and 6.5. For fixed `ε`, a fixed smooth cutoff and a fixed radius `b`, the square
integral over a period cell and the ball `|Y| ≤ b` of the Cartesian derivatives of order at most `k`
of the function of a smooth joined field, times the cutoff, is bounded by a constant times the
square of its norm of order `k` with weight one. The region may extend beyond the interface, where
the outer function enters. The constant may depend on the whole parameter structure `q` (including
`Ω`), the cutoff, `k` and `b`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Jets

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E))

theorem continuous_shiftedSmallJet_point (k : ℕ) (f : joinedSmoothAlgebra E) :
    Continuous fun z => smallJet (joinedLinearPoint z) D k f := by
  have h (f : joinedSmoothAlgebra E) : Continuous fun z => joinedLinearPoint z f :=
    (joinedSmoothAlgebra_contDiff f).continuous.abs
  induction k generalizing f with
  | zero => exact h f
  | succ k ih => exact (h f).add (continuous_finsetSum _ fun i _ => ih (D i f))

variable [MeasurableSpace E] {μ : Measure E}
  (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)

/-- The square integral of a smooth function is the square of its `L²` norm. -/
theorem lintegral_smooth_sq (f : joinedSmoothAlgebra E) :
    ∫⁻ z, ENNReal.ofReal ((f : E → ℝ) z ^ 2) ∂μ = ENNReal.ofReal (‖joinedSmoothToLp hμ f‖ ^ 2) := by
  have h := joinedWeightedSeminorm_sq hμ f
  rw [← ofReal_integral_eq_lintegral_ofReal (hμ f).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _), ← h]
  rfl

/-- The square integral of all derivatives of order at most `k` is bounded by the squares of the
`L²` norms of the words. -/
theorem exists_lintegral_smallJet_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : joinedSmoothAlgebra E) (M : ℝ),
      (∀ w : JoinedLinearWord I k, ‖joinedSmoothToLp hμ (w.map D f)‖ ≤ M) →
        ∫⁻ z, ENNReal.ofReal (smallJet (joinedLinearPoint z) D k f ^ 2) ∂μ ≤
          ENNReal.ofReal (C * M ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_joinedLinearJet_le_words D k
  let n : ℝ := (Finset.univ : Finset (JoinedLinearWord I k)).card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨C ^ 2 * n * n, by positivity, fun f M hM => ?_⟩
  have h₁ (z : E) : smallJet (joinedLinearPoint z) D k f ^ 2 ≤
      C ^ 2 * n * ∑ w : JoinedLinearWord I k, (w.map D f : E → ℝ) z ^ 2 := by
    refine (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) (h z f) 2).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
    have h₂ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (JoinedLinearWord I k))
      (fun _ => (1 : ℝ)) fun w => |(w.map D f : E → ℝ) z|
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] using h₂
  have hsum : ∫⁻ z, ∑ w : JoinedLinearWord I k, ENNReal.ofReal ((w.map D f : E → ℝ) z ^ 2) ∂μ =
      ∑ w : JoinedLinearWord I k, ENNReal.ofReal (‖joinedSmoothToLp hμ (w.map D f)‖ ^ 2) := by
    rw [lintegral_finsetSum' _ fun w _ =>
      ((hμ (w.map D f)).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal]
    exact Finset.sum_congr rfl fun w _ => lintegral_smooth_sq hμ _
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (C ^ 2 * n) *
        ∑ w : JoinedLinearWord I k, ENNReal.ofReal ((w.map D f : E → ℝ) z ^ 2) ∂μ := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (h₁ z)
    _ ≤ ENNReal.ofReal (C ^ 2 * n) * ∑ _w : JoinedLinearWord I k, ENNReal.ofReal (M ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsum]
      exact mul_le_mul_right (Finset.sum_le_sum fun w _ => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hM w) 2)) _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

end Jets

namespace JoinedParams

variable (q : JoinedParams)

section Periodic

/-- The derivatives of a periodic function in the outer letters are periodic. -/
theorem smallJet_outer_periodic {F : Smooth} (hF : F ∈ smallPeriodic) (k : ℕ) (i : Fin 2)
    (z : Outer) : smallJet (joinedLinearPoint (z + smallTorusUnit i)) q.outerLetter k F =
      smallJet (joinedLinearPoint z) q.outerLetter k F := by
  have h {F : Smooth} (hF : F ∈ smallPeriodic) : joinedLinearPoint (z + smallTorusUnit i) F =
      joinedLinearPoint z F := congrArg abs (hF i z)
  induction k generalizing F with
  | zero => exact h hF
  | succ k ih =>
    refine congrArg₂ (· + ·) (h hF) (Finset.sum_congr rfl fun l _ => ih ?_)
    match l with
    | none => exact radial_mem_smallPeriodic hF
    | some l => exact letter_mem_smallPeriodic q.S l hF

/-- A function of the outer variables which is invariant under the two unit translations of the
torus is periodic in the form used for integrals. -/
theorem isCellPeriodic_outer {Y : Type*} {g : Outer → Y}
    (hg : ∀ i z, g (z + smallTorusUnit i) = g z) :
    IsCellPeriodic (fun (p : ℝ × Space) Θ => g (p.1, Θ, p.2)) := fun p r s => by
  have h₀ := hg 0 (p.1, (r, s), p.2)
  have h₁ := hg 1 (p.1, (r, s), p.2)
  constructor
  · simpa [smallTorusUnit] using h₀
  · simpa [smallTorusUnit] using h₁

end Periodic

/-- The part of a period cell with `|Y|` at most the radius of the interface is bounded by the
measure of the ball slots with weight one. -/
theorem exists_lintegral_ball_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Cell → ℝ≥0∞, Measurable h →
    ∫⁻ y in {y : Cell | ‖y.2‖ ≤ q.interfaceRadius}, h y ∂joinedCellVolume ≤
      ENNReal.ofReal C * ∫⁻ y, h y ∂q.ballMeasure none := by
  let B : Set Space := hyperbolicChartClosedBall 0 q.xiCut
  have hB : MeasurableSet B := measurableSet_hyperbolicChartClosedBall _ _
  have hset : {y : Cell | ‖y.2‖ ≤ q.interfaceRadius} = univ ×ˢ B := by
    ext y
    exact ⟨fun h => ⟨mem_univ _, mem_hyperbolicChartClosedBall_zero.2 h⟩,
      fun h => mem_hyperbolicChartClosedBall_zero.1 h.2⟩
  let C := Real.sqrt (1 + q.interfaceRadius ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC, fun h hm => ?_⟩
  let G := fun Y : Space => ∫⁻ Θ, h (Θ, Y) ∂smallTorusMeasure
  have hG : Measurable G := hm.lintegral_prod_left'
  have hS : SFinite (hyperbolicChartVolume.restrict B) := by
    unfold hyperbolicChartVolume
    infer_instance
  have hT : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ := by
    have h : Continuous joinedHyperboloidTime := by
      unfold joinedHyperboloidTime
      exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
    exact h.measurable.inv.ennreal_ofReal
  have h₁ : ∫⁻ y in {y : Cell | ‖y.2‖ ≤ q.interfaceRadius}, h y ∂joinedCellVolume =
      ∫⁻ Y in B, G Y := by
    rw [hset, joinedCellVolume, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm' _ hm]
  have h₂ : ∫⁻ y, h y ∂q.ballMeasure none =
      ∫⁻ Y in B, ENNReal.ofReal (joinedHyperboloidTime Y)⁻¹ * G Y := by
    have h₃ : q.ballMeasure none = q.ballBaseMeasure := by
      change Measure.withDensity _ (fun _ => ENNReal.ofReal (1 : ℝ)) = _
      rw [ENNReal.ofReal_one]
      exact withDensity_one
    rw [h₃]
    refine (lintegral_prod_symm' _ hm).trans ?_
    change ∫⁻ Y in B, G Y ∂hyperbolicChartVolume = _
    rw [hyperbolicChartVolume, restrict_withDensity hB,
      lintegral_withDensity_eq_lintegral_mul _ hT hG]
    rfl
  rw [h₁, h₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hB fun Y hY => ?_
  have hY' : ‖Y‖ ≤ q.interfaceRadius := mem_hyperbolicChartClosedBall_zero.1 hY
  have ht : 0 < joinedHyperboloidTime Y := Real.sqrt_pos.2 (by positivity)
  have hle : joinedHyperboloidTime Y ≤ C := Real.sqrt_le_sqrt (by
    have := pow_le_pow_left₀ (norm_nonneg Y) hY' 2
    linarith)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
  refine le_mul_of_one_le_left' ?_
  rw [ENNReal.one_le_ofReal, ← div_eq_mul_inv]
  exact (one_le_div ht).2 hle

/-- The part of a period cell between the interface and the radius `b`. -/
@[expose] noncomputable def shellSet (b : ℝ) : Set Cell :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {Y : Space | q.interfaceRadius ≤ ‖Y‖ ∧ ‖Y‖ ≤ b}

theorem mem_ballSet {y : Cell} : y ∈ q.ballSet ↔
    y.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ ‖y.2‖ ≤ q.interfaceRadius :=
  and_congr_right fun _ => mem_hyperbolicChartClosedBall_zero

theorem isCompact_shellSet (b : ℝ) : IsCompact (q.shellSet b) := by
  have h := isCompact_closedBall (0 : Space) b
  rw [show Metric.closedBall (0 : Space) b = {Y : Space | ‖Y‖ ≤ b} from
    Set.ext fun Y => mem_closedBall_zero_iff] at h
  exact (isCompact_Icc.prod isCompact_Icc).prod
    (h.inter_left (isClosed_le continuous_const continuous_norm))

theorem K_le_of_mem_ballSet {y : Cell} (hy : y ∈ q.ballSet) : q.K ≤ q.ballKappa y.2 :=
  not_lt.1 fun h => absurd ((q.ballKappa_lt_iff y.2).1 h) (not_lt.2 (q.mem_ballSet.1 hy).2)

theorem le_K_of_mem_shellSet {b : ℝ} {y : Cell} (hy : y ∈ q.shellSet b) :
    q.ballKappa y.2 ≤ q.K := by
  rcases (show q.interfaceRadius ≤ ‖y.2‖ from hy.2.1).eq_or_lt with h | h
  · refine le_of_eq ?_
    have h₁ : q.ballOuter y.2 = q.right := by
      rw [ballOuter_eq_outerOf, ← h]
      exact q.outerOf_interface
    have h₂ := (div_left_inj₀ q.eps_pos.ne').1 h₁
    linarith
  · exact ((q.ballKappa_lt_iff y.2).2 h).le

private theorem sq_sum_le_card {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using h

/-- The square integral of a sum over finitely many components. -/
private theorem exists_lintegral_components_le {E I κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] [Fintype κ] [MeasurableSpace E] [BorelSpace E]
    (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) {μ : Measure E}
    (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : κ → joinedSmoothAlgebra E) (M : ℝ),
        (∀ (c : κ) (w : JoinedLinearWord I k), ‖joinedSmoothToLp hμ (w.map D (f c))‖ ≤ M) →
          ∫⁻ z, ENNReal.ofReal ((∑ c, smallJet (joinedLinearPoint z) D k (f c)) ^ 2) ∂μ ≤
            ENNReal.ofReal (C * M ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_smallJet_le D hμ k
  let n : ℝ := (Finset.univ : Finset κ).card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨n * (n * C), by positivity, fun f M hM => ?_⟩
  have hm (c : κ) : Measurable fun z => ENNReal.ofReal
      (smallJet (joinedLinearPoint z) D k (f c) ^ 2) :=
    ((continuous_shiftedSmallJet_point D k (f c)).pow 2).measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal n * ∑ c, ENNReal.ofReal
        (smallJet (joinedLinearPoint z) D k (f c) ^ 2) ∂μ := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul hn]
      exact ENNReal.ofReal_le_ofReal (sq_sum_le_card _ _)
    _ ≤ ENNReal.ofReal n * ∑ _c : κ, ENNReal.ofReal (C * M ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun c _ => hm c]
      exact mul_le_mul_right (Finset.sum_le_sum fun c _ => h (f c) M (hM c)) _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hn, mul_assoc, mul_assoc]

/-- A quantity which at each point of the ball region is bounded by the derivatives of order at
most `k` of the components of `f`, and at each point of the shell by those of the components of `F`
at the corresponding point, each up to a constant, has square integral over a period cell and the
ball `|Y| ≤ b` at most a constant times the squared norm of order `k`, weight one, of `(f, F)`. -/
theorem exists_lintegral_le_of_bound {k : ℕ} {b : ℝ} {T : q.fieldSpace → Cell → ℝ}
    (hT : ∀ z y, 0 ≤ T z y)
    (h₁ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ q.ballSet, ∀ z : q.fieldSpace,
      T z y ≤ C * q.ballFieldJet k y z.1.1)
    (h₂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ q.shellSet b, ∀ z : q.fieldSpace,
      T z y ≤ C * q.outerFieldJet k (q.readPoint y) z.1.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace, ∫⁻ y in {y : Cell | ‖y.2‖ ≤ b}, ENNReal.ofReal (T z y ^ 2)
      ∂joinedCellVolume ≤ ENNReal.ofReal (C * ‖q.fieldJet k none z‖ ^ 2) := by
  let r := q.interfaceRadius
  have hcell : ∀ᵐ y ∂joinedCellVolume, y.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine Measure.quasiMeasurePreserving_fst.ae ?_
    rw [smallTorusMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  obtain ⟨D₁, hD₁, hint₁⟩ := q.exists_lintegral_ball_le
  obtain ⟨D₂, hD₂, hint₂⟩ := q.exists_lintegral_readPoint_le b
  obtain ⟨B₁, hB₁, hslot₁⟩ := exists_lintegral_components_le (κ := Option (Option (Fin 3)))
    joinedLinearBallLetter (q.ballMeasure_memLp none) k
  obtain ⟨B₂, hB₂, hslot₂⟩ := exists_lintegral_components_le (κ := Option (Option (Option (Fin 3))))
    q.outerLetter (q.outerMeasure_memLp none) k
  refine ⟨C₁ ^ 2 * (D₁ * B₁) + C₂ ^ 2 * (D₂ * B₂), by positivity, fun z => ?_⟩
  set M := ‖q.fieldJet k none z‖ with hMdef
  let g := fun y : Cell => ENNReal.ofReal (T z y ^ 2)
  have hsub : {y : Cell | ‖y.2‖ ≤ b} ⊆ {y : Cell | ‖y.2‖ ≤ r} ∪ {y : Cell | ‖y.2‖ ∈ Ioc r b} :=
    fun y hy => (le_or_gt ‖y.2‖ r).imp id fun h => ⟨h, hy⟩
  have hinner : ∫⁻ y in {y : Cell | ‖y.2‖ ≤ r}, g y ∂joinedCellVolume ≤
      ENNReal.ofReal (C₁ ^ 2 * (D₁ * B₁) * M ^ 2) := by
    let G := fun y : Cell => ENNReal.ofReal (q.ballFieldJet k y z.1.1 ^ 2)
    have hm : Measurable G := ((continuous_finsetSum _ fun c _ =>
      continuous_shiftedSmallJet_point joinedLinearBallLetter k (q.ballComponent c z.1.1)).pow
        2).measurable.ennreal_ofReal
    calc
      _ ≤ ∫⁻ y in {y : Cell | ‖y.2‖ ≤ r}, ENNReal.ofReal (C₁ ^ 2) * G y ∂joinedCellVolume := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hcell,
          ae_restrict_mem (measurable_snd.norm measurableSet_Iic)] with y hy hy'
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hT _ _)
          (h₁ y (q.mem_ballSet.2 ⟨hy, hy'⟩) z) 2)
      _ ≤ ENNReal.ofReal (C₁ ^ 2) * (ENNReal.ofReal D₁ * ENNReal.ofReal (B₁ * M ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right ((hint₁ G hm).trans
          (mul_le_mul_right (hslot₁ (fun c => q.ballComponent c z.1.1) M fun c w => ?_) _)) _
        exact norm_slot_le (q.fieldJet k none z) (Sum.inl (w, c))
      _ = _ := by
        rw [← ENNReal.ofReal_mul hD₁, ← ENNReal.ofReal_mul (sq_nonneg _)]
        ring_nf
  have houter : ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc r b}, g y ∂joinedCellVolume ≤
      ENNReal.ofReal (C₂ ^ 2 * (D₂ * B₂) * M ^ 2) := by
    let G := fun w : Outer => ENNReal.ofReal (q.outerFieldJet k w z.1.2 ^ 2)
    have hm : Measurable G := ((continuous_finsetSum _ fun c _ =>
      continuous_shiftedSmallJet_point q.outerLetter k (q.outerComponent c z.1.2)).pow
        2).measurable.ennreal_ofReal
    have hcomp (c : Option (Option (Option (Fin 3)))) :
        q.outerComponent c z.1.2 ∈ smallPeriodic := by
      match c with
      | none => exact z.2.2.1
      | some none => exact radial_mem_smallPeriodic z.2.2.1
      | some (some none) => exact time_mem_smallPeriodic z.2.2.1
      | some (some (some i)) => exact letter_mem_smallPeriodic q.S (Sum.inr i) z.2.2.1
    have hper : IsCellPeriodic (fun (p : ℝ × Space) Θ => G (p.1, Θ, p.2)) :=
      isCellPeriodic_outer fun i w => by
        change ENNReal.ofReal ((∑ c, _) ^ 2) = ENNReal.ofReal ((∑ c, _) ^ 2)
        simp only [q.smallJet_outer_periodic (hcomp _)]
    calc
      _ ≤ ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc r b}, ENNReal.ofReal (C₂ ^ 2) * G (q.readPoint y)
          ∂joinedCellVolume := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hcell,
          ae_restrict_mem (measurable_snd.norm measurableSet_Ioc)] with y hy hy'
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hT _ _)
          (h₂ y ⟨hy, (mem_Ioc.1 hy').1.le, (mem_Ioc.1 hy').2⟩ z) 2)
      _ ≤ ENNReal.ofReal (C₂ ^ 2) * (ENNReal.ofReal D₂ * ENNReal.ofReal (B₂ * M ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right ((hint₂ G hm hper).trans
          (mul_le_mul_right (hslot₂ (fun c => q.outerComponent c z.1.2) M fun c w => ?_) _)) _
        exact norm_slot_le (q.fieldJet k none z) (Sum.inr (w, c))
      _ = _ := by
        rw [← ENNReal.ofReal_mul hD₂.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
        ring_nf
  calc
    _ ≤ ∫⁻ y in {y : Cell | ‖y.2‖ ≤ r} ∪ {y : Cell | ‖y.2‖ ∈ Ioc r b}, g y ∂joinedCellVolume :=
      lintegral_mono_set hsub
    _ ≤ _ := (lintegral_union_le _ _ _).trans (add_le_add hinner houter)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- The Cartesian derivatives of order at most `k` of the function of a smooth joined field, times
a fixed smooth function, have square integral over a period cell and the ball `|Y| ≤ b` at most a
constant times the squared norm of order `k` of the field with weight one. -/
theorem exists_lintegral_read_le (a : Ball) (k : ℕ) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace,
    ∫⁻ y in {y : Cell | ‖y.2‖ ≤ b}, ENNReal.ofReal
        (smallJet (joinedLinearPoint y) cartesianLetter k (a * q.readBall z.1) ^ 2)
          ∂joinedCellVolume ≤ ENNReal.ofReal (C * ‖q.fieldJet k none z‖ ^ 2) := by
  refine q.exists_lintegral_le_of_bound (fun _ _ => smallJet_nonneg _ _ _ _) ?_ ?_
  · obtain ⟨C, hC, h⟩ := boundAt_read_inner q.isCompact_ballSet
      (fun y hy => q.K_le_of_mem_ballSet hy) a k
    refine ⟨C, hC, fun y hy z => (h y hy z).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact single_le_sum (f := fun c => smallJet (joinedLinearPoint y) joinedLinearBallLetter k
      (q.ballComponent c z.1.1)) (fun _ _ => smallJet_nonneg _ _ _ _)
        (Finset.mem_univ (none : Option (Option (Fin 3))))
  · obtain ⟨C, hC, h⟩ := boundAt_read_outer (q.isCompact_shellSet b)
      (fun y hy => q.le_K_of_mem_shellSet hy) a k
    refine ⟨C, hC, fun y hy z => (h y hy z).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact single_le_sum (f := fun c => smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter k
      (q.outerComponent c z.1.2)) (fun _ _ => smallJet_nonneg _ _ _ _)
        (Finset.mem_univ (none : Option (Option (Option (Fin 3)))))

end JoinedParams

end NLW
