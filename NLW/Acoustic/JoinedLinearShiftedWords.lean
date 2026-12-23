module

public import NLW.Acoustic.JoinedLinearShiftedReadback
public import NLW.Acoustic.ShiftedCloseWordsPeriodic
import all NLW.Acoustic.ShiftedNormalRegularity
import all NLW.Acoustic.ShiftedPointwiseEquation
import all NLW.Acoustic.ShiftedCloseWordsPeriodic
import NLW.Acoustic.JoinedLinearShiftedApprox
import NLW.Acoustic.JoinedLinearShiftedWeak
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Weak derivatives of the readback of a joined field of high order

Section 5 and Section 6.5, Theorem 3(i). The readback of a joined field of order `k` has, near each
point of the cylinder of radius `ρ`, a square integrable localization whose weak derivatives of
order at most `k` in the five coordinate directions are square integrable. The field is a limit of
smooth joined fields in the norm of order `k` with weight one, and the Cartesian derivatives of
their readbacks are bounded in `L²` on compact sets.
-/

public section

open Filter Finset Function MeasureTheory Set TemperedDistribution
open scoped ContDiff ENNReal InnerProductSpace Topology SchwartzMap

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

section Directions

/-- The Cartesian letter of a coordinate direction. -/
private def wordLetter : Option (Fin 4) → Letters
  | none => Sum.inl 0
  | some 0 => Sum.inl 1
  | some 1 => Sum.inr 0
  | some 2 => Sum.inr 1
  | some 3 => Sum.inr 2

/-- The direction of a Cartesian letter. -/
private noncomputable def letterDirection : Letters → Cell
  | Sum.inl i => joinedLinearTorusUnit i
  | Sum.inr j => (0, ballFrame j)

/-- The five coordinate directions, as the family used for the weak words. -/
noncomputable def wordDirection (i : Option (Fin 4)) : Coord :=
  EuclideanSpace.basisFun (Fin 5) ℝ ((finSuccEquiv 4).symm i)

theorem wordDirection_finSuccEquiv (j : Fin 5) :
    wordDirection (finSuccEquiv 4 j) = EuclideanSpace.basisFun (Fin 5) ℝ j := by
  rw [wordDirection, Equiv.symm_apply_apply]

private theorem slow_wordDirection (i : Option (Fin 4)) :
    conditionalBlowupSlowEquiv (wordDirection i) = letterDirection (wordLetter i) := by
  rw [wordDirection, conditionalBlowupSlowEquiv_apply]
  match i with
  | none =>
    refine Prod.ext (Prod.ext ?_ ?_) (PiLp.ext fun k => ?_)
    · simp [wordLetter, letterDirection, joinedLinearTorusUnit]
    · simp [wordLetter, letterDirection, joinedLinearTorusUnit]
    · fin_cases k <;> simp [wordLetter, letterDirection, joinedLinearTorusUnit]
  | some i =>
    refine Prod.ext (Prod.ext ?_ ?_) (PiLp.ext fun k => ?_)
    · fin_cases i <;> simp [wordLetter, letterDirection, joinedLinearTorusUnit]
    · fin_cases i <;> simp [wordLetter, letterDirection, joinedLinearTorusUnit]
    · fin_cases i <;> fin_cases k <;>
        simp [wordLetter, letterDirection, joinedLinearTorusUnit, ballFrame]

private theorem cartesianLetter_eq (l : Letters) (u : Ball) (y : Cell) :
    (cartesianLetter l u : Cell → ℝ) y = fderiv ℝ (u : Cell → ℝ) y (letterDirection l) := by
  match l with
  | Sum.inl i =>
    change fderiv ℝ (u : Cell → ℝ) y (joinedLinearTorusUnit i + 0) = _
    rw [add_zero]
    rfl
  | Sum.inr j =>
    change fderiv ℝ (u : Cell → ℝ) y ((0, ballFrame j) + 0) = _
    rw [add_zero]
    rfl

/-- The coordinate derivatives of a smooth function on the ball in the Euclidean coordinates. -/
private theorem coefficientWord_eq (p : List (Option (Fin 4))) (u : Ball) :
    shiftedCoefficientWord wordDirection p
        (fun y : Coord => (((u : Cell → ℝ) (conditionalBlowupSlowEquiv y) : ℝ) : ℂ)) =
      fun y => (((derivationWord cartesianLetter (p.map wordLetter) u : Ball) : Cell → ℝ)
        (conditionalBlowupSlowEquiv y) : ℂ) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    funext x
    change fderiv ℝ (shiftedCoefficientWord wordDirection p _) x (wordDirection i) = _
    rw [ih]
    let v : Ball := derivationWord cartesianLetter (p.map wordLetter) u
    have hv : HasFDerivAt (v : Cell → ℝ) (fderiv ℝ (v : Cell → ℝ) (conditionalBlowupSlowEquiv x))
        (conditionalBlowupSlowEquiv x) :=
      ((joinedSmoothAlgebra_contDiff v).differentiable (by simp) _).hasFDerivAt
    have h := Complex.ofRealCLM.hasFDerivAt.comp x
      (hv.comp x conditionalBlowupSlowEquiv.hasFDerivAt)
    refine (congrArg (fun L : Coord →L[ℝ] ℂ => L (wordDirection i)) h.fderiv).trans ?_
    change ((fderiv ℝ (v : Cell → ℝ) (conditionalBlowupSlowEquiv x)
      (conditionalBlowupSlowEquiv (wordDirection i)) : ℝ) : ℂ) = _
    rw [slow_wordDirection, ← cartesianLetter_eq]
    rfl

private theorem abs_word_le {k : ℕ} {b : List Letters} (hb : b.length ≤ k) (u : Ball) (y : Cell) :
    |(derivationWord cartesianLetter b u : Cell → ℝ) y| ≤
      smallJet (joinedLinearPoint y) cartesianLetter k u := by
  have h := JoinedLinearWord.abs_map_le cartesianLetter (k := k)
    ⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩ y u
  have h' : JoinedLinearWord.map cartesianLetter (⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩ :
      JoinedLinearWord Letters k) u = derivationWord cartesianLetter b u := by
    change derivationWord cartesianLetter (List.ofFn b.get) u = _
    rw [List.ofFn_get]
  rwa [h'] at h

private theorem smallJet_periodic {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) (k : ℕ) (i : Fin 2)
    (y : Cell) : smallJet (joinedLinearPoint (y + joinedLinearTorusUnit i)) cartesianLetter k u =
      smallJet (joinedLinearPoint y) cartesianLetter k u := by
  have h {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) :
      joinedLinearPoint (y + joinedLinearTorusUnit i) u = joinedLinearPoint y u :=
    congrArg abs (hu i y)
  induction k generalizing u with
  | zero => exact h hu
  | succ k ih =>
    refine congrArg₂ (· + ·) (h hu) (Finset.sum_congr rfl fun l _ => ih fun j z => ?_)
    have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := (u : Cell → ℝ)) (x := z)
      (joinedLinearTorusUnit j)
    have hf : (fun y => (u : Cell → ℝ) (y + joinedLinearTorusUnit j)) = u := funext (hu j)
    rw [cartesianLetter_eq, cartesianLetter_eq, ← hd, hf]

end Directions

section Compact

private theorem lintegral_finset_union_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ≥0∞) (s : ι → Set X) (t : Finset ι) :
    ∫⁻ y in ⋃ i ∈ t, s i, f y ∂μ ≤ ∑ i ∈ t, ∫⁻ y in s i, f y ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- The square integral over a compact set of the Euclidean coordinates of a periodic function is
bounded by its square integral over the period cell. -/
private theorem exists_lintegral_compact_le {R : ℝ} {K : Set Coord} (hK : IsCompact K)
    (hKR : ∀ y ∈ K, ‖(conditionalBlowupSlowEquiv y).2‖ ≤ R) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ G : Cell → ℝ, Continuous G → Periodic G ((1, 0), 0) → Periodic G ((0, 1), 0) →
        ∫⁻ y in K, ENNReal.ofReal (G (conditionalBlowupSlowEquiv y)) ≤
          C * ∫⁻ y in cellBall R, ENNReal.ofReal (G y) ∂joinedCellVolume := by
  let e := conditionalBlowupSlowEquiv
  let a (x : Coord) : ℝ × ℝ := ((e x).1.1 - 1 / 2, (e x).1.2 - 1 / 2)
  let O (x : Coord) : Set Coord := {y | (e y).1 ∈ angleBox (a x)}
  have hO (x : Coord) : IsOpen (O x) :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.comp e.continuous)
  have hmem (x : Coord) : x ∈ O x := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [a] <;> linarith
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO fun x _ => mem_iUnion.2 ⟨x, hmem x⟩
  choose c hc hmp using fun x : Coord => exists_measurePreserving_coordBox (a x) R
  refine ⟨∑ x ∈ t, c x, ENNReal.sum_ne_top.2 fun x _ => hc x, fun G hG h₀ h₁ => ?_⟩
  let G' := shiftedClosePeriodicDescent G
  have hm : Measurable fun z => ENNReal.ofReal (G' z) :=
    (measurable_shiftedClosePeriodicDescent hG.measurable).ennreal_ofReal
  have hcov (y : Cell) : ENNReal.ofReal (G y) = ENNReal.ofReal (G' (periodicEnergyCover y)) := by
    change _ = ENNReal.ofReal (shiftedClosePeriodicDescent G (periodicEnergyCover y))
    rw [shiftedClosePeriodicDescent_cover h₀ h₁]
  have hcell : ∫⁻ y in cellBall R, ENNReal.ofReal (G y) ∂joinedCellVolume =
      ∫⁻ z, ENNReal.ofReal (G' z) ∂periodicEnergyMeasure R := by
    simp only [hcov]
    exact (measurePreserving_cellCover R).lintegral_comp hm
  have hsub : K ⊆ ⋃ x ∈ t, e ⁻¹' energyBox (a x) R := fun y hy => by
    obtain ⟨x, hx, hy'⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨x, hx, hy', mem_closedBall_zero_iff.2 (hKR y hy)⟩
  calc
    _ ≤ ∫⁻ y in ⋃ x ∈ t, e ⁻¹' energyBox (a x) R, ENNReal.ofReal (G (e y)) :=
      lintegral_mono_set hsub
    _ ≤ ∑ x ∈ t, ∫⁻ y in e ⁻¹' energyBox (a x) R, ENNReal.ofReal (G (e y)) :=
      lintegral_finset_union_le _ _ _
    _ = ∑ x ∈ t, c x * ∫⁻ z, ENNReal.ofReal (G' z) ∂periodicEnergyMeasure R := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hcov]
      rw [(hmp x).lintegral_comp hm, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by rw [← Finset.sum_mul, hcell]

end Compact

namespace JoinedParams

variable (q : JoinedParams) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : ρ < R)
  (e : OrthonormalBasis (Fin 3) ℝ Space)

/-- The coordinate derivatives of the readback of a smooth joined field are bounded in `L²` of a
compact subset of the cylinder by the norm of the field. -/
private theorem exists_eLpNorm_word_le {K : Set Coord} (hK : IsCompact K)
    (hKR : ∀ y ∈ K, ‖(conditionalBlowupSlowEquiv y).2‖ ≤ R) (k : ℕ) (B : ℝ) :
    ∃ M : NNReal, ∀ (p : List (Option (Fin 4))), p.length ≤ k → ∀ z : q.fieldSpace,
      ‖q.fieldJet k none z‖ ≤ B → eLpNorm (shiftedCoefficientWord wordDirection p
        (fun y : Coord => ((((q.readCore hρ hR z : cellCore R) : Ball) : Cell → ℝ)
          (conditionalBlowupSlowEquiv y) : ℂ))) 2 (volume.restrict K) ≤ M := by
  obtain ⟨C, hC, hcell⟩ := q.exists_lintegral_read_le (cellCutoff ρ R) k R
  obtain ⟨D, hD, hcomp⟩ := exists_lintegral_compact_le hK hKR
  let T : ℝ≥0∞ := (D * ENNReal.ofReal (C * B ^ 2)) ^ (1 / 2 : ℝ)
  have hT : T ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
  refine ⟨T.toNNReal, fun p hp z hz => ?_⟩
  rw [ENNReal.coe_toNNReal hT, coefficientWord_eq]
  let u : Ball := (q.readCore hρ hR z : cellCore R)
  let G : Cell → ℝ := fun y => smallJet (joinedLinearPoint y) cartesianLetter k u ^ 2
  have hG : Continuous G := (continuous_shiftedSmallJet_point cartesianLetter k u).pow 2
  have hu : u ∈ joinedLinearBallPeriodic := (q.readCore hρ hR z).2.1
  have hint : ∫⁻ y in K, ENNReal.ofReal (G (conditionalBlowupSlowEquiv y)) ≤
      D * ENNReal.ofReal (C * B ^ 2) := by
    refine (hcomp G hG (fun y => congrArg (· ^ 2) (smallJet_periodic hu k 0 y))
      (fun y => congrArg (· ^ 2) (smallJet_periodic hu k 1 y))).trans (mul_le_mul_right ?_ D)
    refine le_trans ?_ ((hcell z).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hC)))
    have hu' : u = cellCutoff ρ R * q.readBall z.1 := q.coe_readCore hρ hR z
    change ∫⁻ y in cellBall R, ENNReal.ofReal
      (smallJet (joinedLinearPoint y) cartesianLetter k u ^ 2) ∂joinedCellVolume ≤ _
    rw [hu']
    exact le_rfl
  have hcont : Continuous fun y : Coord => (((derivationWord cartesianLetter (p.map wordLetter) u :
      Ball) : Cell → ℝ) (conditionalBlowupSlowEquiv y) : ℂ) :=
    Complex.continuous_ofReal.comp ((joinedSmoothAlgebra_contDiff _).continuous.comp
      conditionalBlowupSlowEquiv.continuous)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hcont.aestronglyMeasurable, ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ((lintegral_mono fun y => ?_).trans hint) (by norm_num)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
    Complex.norm_real, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
    (abs_word_le (by rwa [List.length_map]) u _) 2)

/-- Section 6.5, Theorem 3(i): near each point of the cylinder of radius `ρ` the readback of a
joined field of order `k` has a square integrable localization whose weak derivatives of order at
most `k` in the five coordinate directions are square integrable. -/
theorem exists_words_readback {k : ℕ} (U : q.Field k none) {x : Coord}
    (hx : x ∈ conditionalBlowupSlowEquiv ⁻¹' (univ ×ˢ Metric.ball (0 : Space) ρ)) :
    ∃ (V : Set Coord) (v : Lp ℂ 2 (volume : Measure Coord)), IsOpen V ∧ x ∈ V ∧
      V ⊆ conditionalBlowupSlowEquiv ⁻¹' (univ ×ˢ Metric.ball (0 : Space) ρ) ∧
      v =ᵐ[volume.restrict V] (fun y =>
        (((q.readback hρ hR e (q.lowerField (Nat.zero_le k) none U)).val none
          (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℝ) : ℂ)) ∧
      ∀ w : List (Option (Fin 4)), w.length ≤ k →
        MemSobolev 0 2 (shiftedWeakWord wordDirection w (v : 𝓢'(Coord, ℂ))) := by
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1
    ((denseRange_joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet k none)) U)
  choose z hz using hs
  let P : q.Field k none → Lp ℝ 2 (periodicEnergyMeasure R) := fun U =>
    (q.readback hρ hR e (q.lowerField (Nat.zero_le k) none U)).val none
  have hP : Continuous P := (PiLp.continuous_apply 2 _ none).comp
    (continuous_subtypeVal.comp ((q.readback hρ hR e).continuous.comp
      (q.lowerField (Nat.zero_le k) none).continuous))
  have hPlim : Tendsto (fun n => P (s n)) atTop (𝓝 (P U)) := (hP.tendsto U).comp hlim
  have hsub : (univ : Set (ℝ × ℝ)) ×ˢ Metric.ball (0 : Space) ρ ⊆
      univ ×ˢ Metric.ball (0 : Space) R := prod_mono subset_rfl (Metric.ball_subset_ball hR.le)
  refine exists_localWords_of_weakLimit_periodic (l := atTop) wordDirection
    (isOpen_univ.prod Metric.isOpen_ball) hsub (fun n => P (s n)) (P U)
      (fun t => tendsto_const_nhds.inner hPlim)
        (fun n => (((q.readCore hρ hR (z n) : cellCore R) : Ball) : Cell → ℝ))
          (fun n => ((joinedSmoothAlgebra_contDiff _).of_le
            (by exact_mod_cast le_top)).contDiffOn) (fun n => ?_) (fun K hKV hK p hp => ?_) hx
  · have hval : P (s n) = (periodicDirichletCoreInclusion (q.energyDirection e) R
        (cellCoreEquiv R (q.readCore hρ hR (z n)))).val none := by
      have hlow : q.lowerField (Nat.zero_le k) none (s n) =
          joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 0 none) (z n) := by
        rw [← hz n]
        exact Subtype.ext (q.lowerFieldSlots_jet (Nat.zero_le k) none (z n))
      change (q.readback hρ hR e (q.lowerField (Nat.zero_le k) none (s n))).val none = _
      rw [hlow, q.readback_jet hρ hR e, q.readbackSmooth_apply hρ hR e]
    rw [hval]
    refine ae_restrict_of_ae_restrict_of_subset hsub ?_
    filter_upwards [ae_eq_cylinder_of_ae_eq_periodicEnergyMeasure (coreInclusion_none
      (q.energyDirection e) (cellCoreEquiv R (q.readCore hρ hR (z n))))] with y hy
    rw [hy, cellCoreEquiv_cover]
  · obtain ⟨M, hM⟩ := q.exists_eLpNorm_word_le hρ hR hK
      (fun y hy => (mem_ball_zero_iff.1 (hKV hy).2).le.trans hR.le) k (‖U‖ + 1)
    refine ⟨M, ?_⟩
    filter_upwards [hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖U‖))] with n hn
    refine hM p hp (z n) ?_
    rw [← hz n] at hn
    exact hn.le

end JoinedParams

end NLW
