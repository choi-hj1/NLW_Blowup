module

public import NLW.Acoustic.OuterChartDataTrace
public import NLW.Acoustic.OuterChartDataLift

import NLW.Angular.InwardExteriorTiltJets
import NLW.Angular.InwardSignMean
import NLW.Angular.OutgoingApproximation
import NLW.Angular.OutgoingMixedResidual
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Free traces with prescribed values at a reference radius

Section 4.3, (4.18): a function on the angle torus of zero mean, depending smoothly on the slow
position, is the value of a free trace. The value is prescribed at the reference radius `κ = 1 - ε²`
instead of `κ = 1`. Each mode changes by a constant factor of modulus one, so that the coefficients
keep their bounds.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- Periodicity in the two angles of a function of the slow position and the angles. -/
structure OuterChartAnglePeriodic (f : InwardTraceParameters → ℝ) : Prop where
  first : ∀ y t, Function.Periodic (fun s ↦ f (y, (s, t))) (2 * Real.pi)
  second : ∀ y s, Function.Periodic (fun t ↦ f (y, (s, t))) (2 * Real.pi)

/-- The torus mean of a function of the slow position and the angles. -/
@[expose] noncomputable def outerChartAngleMean (f : InwardTraceParameters → ℝ) (y : ℝ × ℝ) : ℝ :=
  angularMean fun θ ↦ f (y, θ)

/-- The coefficients of the free trace which has the value `f` at the reference
radius `1 - ε²`. The natural number `J` is the denominator of the time frequencies. -/
@[expose] noncomputable def outerChartRefCoeff (J Λ : ℕ) (e : ℝ) (f : InwardTraceParameters → ℝ)
    (y : ℝ × ℝ) (m : OutgoingLabel) : ℂ :=
  Complex.exp ((((∫ t in (1 : ℝ)..1 - e ^ 2, outgoingTraceRoot J Λ m t) / e : ℝ) : ℂ) *
    Complex.I) * outgoingPotentialTraceCoeff (fun θ ↦ f (y, θ)) m

private theorem norm_factor (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I r

/-- The free trace takes the prescribed value at the reference radius. -/
theorem outerChartTrace_ref (J Λ : ℕ) (e : ℝ) {f : InwardTraceParameters → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : OuterChartAnglePeriodic f) {y : ℝ × ℝ}
    (hm : outerChartAngleMean f y = 0) (θ : ℝ × ℝ) :
    outerChartTrace J Λ e (outerChartRefCoeff J Λ e f) (-e, y, θ) = f (y, θ) := by
  have h₁ := outgoing_trace_series_one_eq_of_zero_mean (f := fun θ ↦ f (y, θ))
    (hf.comp (contDiff_const.prodMk contDiff_id)) (hp.first y) (hp.second y) hm J Λ e θ
  have h₂ : outgoingTraceSeries J Λ e (1 + e * -e) θ (outerChartRefCoeff J Λ e f y) =
      outgoingTraceSeries J Λ e 1 θ (outgoingPotentialTraceCoeff fun θ ↦ f (y, θ)) := by
    refine tsum_congr fun m ↦ ?_
    have hr : 1 + e * -e = 1 - e ^ 2 := by ring
    rw [hr, outerChartRefCoeff, ← mul_assoc, outgoing_trace_mode_one, outgoingTraceMode,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  unfold outerChartTrace
  dsimp only
  rw [h₂, h₁, Complex.ofReal_re]

variable {P : Type*} {f : P → InwardTraceParameters → ℝ}

/-- The summable weight of the labels in the coefficient bounds. -/
@[expose] noncomputable def outerChartLabelWeight (m : OutgoingLabel) : ℝ :=
  (1 + quadHeight m.val)⁻¹ ^ 8

theorem outerChartLabelWeight_nonneg (m : OutgoingLabel) : 0 ≤ outerChartLabelWeight m :=
  pow_nonneg (inv_nonneg.mpr (by unfold quadHeight; positivity)) _

theorem summable_outerChartLabelWeight : Summable outerChartLabelWeight := by
  let J : OutgoingLabel → WaveLattice := fun m ↦ (m.val, 0)
  have hJ : Function.Injective J := fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
  have h := summable_inv_lattice_weight_pow_eight.comp_injective hJ
  refine h.congr fun m ↦ ?_
  simp only [Function.comp_def, J, latticeWeight, quad_height_zero, add_zero]
  rfl

/-- Coefficients which are smooth in the slow position. -/
theorem contDiff_outerChartRefCoeff (J Λ : ℕ) (e : ℝ) {f : InwardTraceParameters → ℝ}
    (hf : ContDiff ℝ ∞ f) (m : OutgoingLabel) :
    ContDiff ℝ ∞ fun y ↦ outerChartRefCoeff J Λ e f y m :=
  contDiff_const.mul (contDiff_torusTiltCoeff
    (F := fun z ↦ (f z : ℂ)) (Complex.ofRealCLM.contDiff.comp hf) m.val)

/-- Traces prescribed by a family with uniformly bounded derivatives have
coefficients with uniform rapid decrease, with an explicit weight. -/
theorem exists_outerChartRefCoeff_le (J Λ : ℕ) (e : P → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ m, ∃ C, ∀ i z, ‖iteratedFDeriv ℝ m (f i) z‖ ≤ C)
    (hp : ∀ i, OuterChartAnglePeriodic (f i)) : ∃ B : ℕ → ℕ → ℝ, (∀ j d, 0 ≤ B j d) ∧
      ∀ i j d m y, (1 + quadHeight m.val) ^ d *
        ‖iteratedFDeriv ℝ j (fun z ↦ outerChartRefCoeff J Λ (e i) (f i) z m) y‖ ≤
          B j d * outerChartLabelWeight m := by
  choose C hC using hb
  let B : ℕ → ℕ → ℝ := fun j d ↦ ∑ m ∈ Finset.range (j + (d + 8) + (d + 8) + 1), |C m|
  have hB (j d : ℕ) : 0 ≤ B j d := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hle {j d m : ℕ} (hm : m ≤ j + (d + 8) + (d + 8)) (i : P) (z) :
      ‖iteratedFDeriv ℝ m (f i) z‖ ≤ B j d :=
    ((hC m i z).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun m ↦ |C m|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  let F : P → InwardTraceParameters → ℂ := fun i z ↦ (f i z : ℂ)
  have hF (i : P) : ContDiff ℝ ∞ (F i) := Complex.ofRealCLM.contDiff.comp (hs i)
  have hFn (i : P) (m : ℕ) (z) : ‖iteratedFDeriv ℝ m (F i) z‖ ≤ ‖iteratedFDeriv ℝ m (f i) z‖ := by
    have h := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (f := f i) (x := z)
      ((hs i).contDiffAt.of_le (show (m : ℕ∞ω) ≤ ∞ by simp)) (le_refl _)
    refine h.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (Complex.ofRealCLM_norm).le
  have key (i : P) (j d : ℕ) := outgoing_potential_trace_coeff_jet_majorant (hs i)
    (fun y t ↦ (hp i).first y t) (fun y s ↦ (hp i).second y s) j d (hB j d)
    fun y r hr u hu θ _ v ↦ by
      refine (norm_torusTiltAngularJet_iteratedFDeriv_le_general (hF i) y θ j r u v).trans
        (mul_le_mul_of_nonneg_right ((hFn i _ _).trans (hle ?_ i _))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      simp only [mem_insert_iff, mem_singleton_iff] at hr hu
      omega
  have hc (i : P) (m : OutgoingLabel) :
      ContDiff ℝ ∞ fun y ↦ outgoingPotentialTraceCoeff (fun θ ↦ f i (y, θ)) m :=
    contDiff_torusTiltCoeff (hF i) m.val
  refine ⟨fun j d ↦ (2 : ℝ) ^ (3 * (d + 8)) * B j d,
    fun j d ↦ mul_nonneg (by positivity) (hB j d), fun i j d m y ↦ ?_⟩
  let a := Complex.exp ((((∫ t in (1 : ℝ)..1 - e i ^ 2, outgoingTraceRoot J Λ m t) / e i : ℝ) :
    ℂ) * Complex.I)
  have ha : ‖a‖ = 1 := norm_factor _
  have h₀ : (fun z ↦ outerChartRefCoeff J Λ (e i) (f i) z m) =
      fun z ↦ a • outgoingPotentialTraceCoeff (fun θ ↦ f i (z, θ)) m := rfl
  have h₁ := iteratedFDeriv_const_smul_apply' (i := j) (a := a) (x := y)
    ((hc i m).contDiffAt.of_le (show (j : ℕ∞ω) ≤ ∞ by simp))
  rw [h₀, h₁, norm_smul, ha, one_mul]
  exact (key i j d).2 m y

/-- Traces prescribed by a family with uniformly bounded derivatives satisfy
the uniform bounds for traces. -/
theorem outerChartTraces_ref (J Λ : ℕ) (e : P → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ m, ∃ C, ∀ i z, ‖iteratedFDeriv ℝ m (f i) z‖ ≤ C)
    (hp : ∀ i, OuterChartAnglePeriodic (f i)) :
    OuterChartTraces fun i ↦ outerChartRefCoeff J Λ (e i) (f i) := by
  obtain ⟨B, hB, h⟩ := exists_outerChartRefCoeff_le J Λ e hs hb hp
  exact ⟨fun i m ↦ contDiff_outerChartRefCoeff J Λ (e i) (hs i) m,
    fun j d m ↦ B j d * outerChartLabelWeight m,
    fun j d ↦ summable_outerChartLabelWeight.mul_left _,
    fun j d m ↦ mul_nonneg (hB j d) (outerChartLabelWeight_nonneg m), h⟩

end NLW
