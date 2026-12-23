module

public import NLW.Acoustic.PhysicalGraphMetric
public import NLW.Acoustic.PhysicalGraphJacobian
public import NLW.Acoustic.GraphClosure
import NLW.Physical.Mixed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Canonical mass and trial density on the physical graph -/

public section

open Filter Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

/-- The physical mass evaluated on the graph, with physical time scale
`T = exp (-(a + ψ))`. -/
@[expose] noncomputable def physicalGraphMass (ψ : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  Real.exp (z.1 + ψ z) * (Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z)

/-- The trial density after extracting its scalar time weight, at power `p`. -/
@[expose] noncomputable def physicalGraphSigma (p : ℕ) (ψ : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  trialDensitySigma (2 / ((p : ℝ) - 1)) (ψ z)
    (Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z) (phaseGraphSlope 1 ψ z)

/-- The positive exponential cancels the physical time scale in the graph mass. -/
theorem exp_neg_mul_physicalGraphMass (ψ : ℝ × Space → ℝ) (z : ℝ × Space) :
    Real.exp (-(z.1 + ψ z)) * physicalGraphMass ψ z =
      Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z := by
  rw [physicalGraphMass, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- A strict gap between the time numerator and spatial gradient norm gives a
lower bound on the Lorentzian radicand by the square of that gap. -/
theorem sq_le_physicalGraphRadicand_of_timelike_gap {ψ : ℝ × Space → ℝ}
    {z : ℝ × Space} {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫) :
    ε ^ 2 ≤ physicalGraphRadicand ψ z := by
  dsimp only at hgap
  unfold physicalGraphRadicand
  have hn := norm_nonneg (gradient (fun y => ψ (z.1, y)) z.2)
  have hsq := pow_le_pow_left₀ (add_nonneg hn hε) hgap 2
  nlinarith only [hsq, mul_nonneg hn hε]

/-- The graph slope is smooth wherever the graph displacement is smooth. -/
theorem contDiffAt_physical_graph_slope {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : ContDiffAt ℝ ∞ ψ z) : ContDiffAt ℝ ∞ (phaseGraphSlope 1 ψ) z :=
  contDiffAt_const.add (contDiffAt_const.mul
    ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const))

/-- The Lorentzian radicand depends smoothly on the graph displacement's first jet. -/
theorem contDiffAt_physicalGraphRadicand {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : ContDiffAt ℝ ∞ ψ z) : ContDiffAt ℝ ∞ (physicalGraphRadicand ψ) z := by
  rcases z with ⟨a, y⟩
  have hg := contDiffAt_spatial_gradient (u := Function.curry ψ) (t := a) (x := y) hψ
  exact ((contDiffAt_const.sub (hg.inner ℝ contDiffAt_snd)).pow 2).sub (hg.norm_sq ℝ)

/-- A positive radicand and slope give smooth canonical mass and trial density. -/
theorem contDiffAt_physicalGraphMass_sigma (p : ℕ) {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hgap : 0 < physicalGraphRadicand ψ z)
    (hw : 0 < phaseGraphSlope 1 ψ z) :
    ContDiffAt ℝ ∞ (physicalGraphMass ψ) z ∧ ContDiffAt ℝ ∞ (physicalGraphSigma p ψ) z := by
  have hslope := contDiffAt_physical_graph_slope hψ
  have htm := ((contDiffAt_physicalGraphRadicand hψ).sqrt hgap.ne').div hslope hw.ne'
  have htmPos := div_pos (Real.sqrt_pos.2 hgap) hw
  refine ⟨(contDiffAt_fst.add hψ).exp.mul htm, ?_⟩
  exact (((contDiffAt_const.mul hψ).exp).mul (htm.rpow_const_of_ne htmPos.ne')).mul hslope

/-- Explicit lower bounds on the time-rescaled mass and trial density. The
two-sided slope bound controls the reciprocal in the mass and the Jacobian in
the density. -/
theorem physicalGraphMass_sigma_lower {p : ℕ} (hp : 1 < p)
    {ψ : ℝ × Space → ℝ} {z : ℝ × Space} {B η wMin wMax : ℝ}
    (hη : 0 < η) (hwMin : 0 < wMin) (hB : |ψ z| ≤ B)
    (hgap : η ≤ physicalGraphRadicand ψ z)
    (hlo : wMin ≤ phaseGraphSlope 1 ψ z) (hhi : phaseGraphSlope 1 ψ z ≤ wMax) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let k := Real.sqrt η / wMax
    k ≤ Real.exp (-(z.1 + ψ z)) * physicalGraphMass ψ z ∧
      Real.exp (-|-2 * (1 - α)| * B) * k ^ (2 + 2 * α) * wMin ≤ physicalGraphSigma p ψ z := by
  dsimp only
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let k := Real.sqrt η / wMax
  have hw := hwMin.trans_le hlo
  have hW := hw.trans_le hhi
  have hk : 0 < k := div_pos (Real.sqrt_pos.2 hη) hW
  have htm : k ≤ Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z :=
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hw hhi).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hgap) hw.le)
  refine ⟨(exp_neg_mul_physicalGraphMass ψ z).symm ▸ htm, ?_⟩
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hα : 0 ≤ α := div_nonneg (by norm_num) (sub_nonneg.mpr hp'.le)
  have he : 0 ≤ 2 + 2 * α := add_nonneg (by norm_num) (mul_nonneg (by norm_num) hα)
  have hψexp : Real.exp (-|-2 * (1 - α)| * B) ≤ Real.exp (-2 * (1 - α) * ψ z) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_le]
    calc
      -(-2 * (1 - α) * ψ z) ≤ |(-2 * (1 - α)) * ψ z| := neg_le_abs _
      _ = |-2 * (1 - α)| * |ψ z| := abs_mul _ _
      _ ≤ |-2 * (1 - α)| * B := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  change Real.exp (-|-2 * (1 - α)| * B) * k ^ (2 + 2 * α) * wMin ≤
    Real.exp (-2 * (1 - α) * ψ z) *
      (Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z) ^ (2 + 2 * α) *
      phaseGraphSlope 1 ψ z
  exact mul_le_mul
    (mul_le_mul hψexp (Real.rpow_le_rpow hk.le htm he) (Real.rpow_nonneg hk.le _) (Real.exp_nonneg _))
    hlo hwMin.le (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hk.le.trans htm) _))

/-- On the physical inverse chart the canonical mass pulls back to the
positive square root of the phase's Lorentzian square. -/
theorem physicalGraphPullback_mass_eq {ψ phase : ℝ × Space → ℝ} {a₀ s₀ R t : ℝ} {x : Space}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hw : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, 0 < 1 + fderiv ℝ ψ z (1, 0))
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hinverse : ∀ q ∈ physicalGraphTail s₀ R,
      physicalGraphCoordinates phase q ∈ Ioi a₀ ×ˢ Metric.ball 0 R ∧
      physicalGraphMap ψ (physicalGraphCoordinates phase q) = q)
    (htx : (t, x) ∈ physicalGraphTail s₀ R) :
    physicalGraphPullback phase (physicalGraphMass ψ) t x =
      Real.sqrt (phaseLorentzSquare (fun u v => phase (u, v)) t x) := by
  have hgraph (q) (hq : q ∈ physicalGraphTail s₀ R) :
      phase q + ψ (physicalGraphCoordinates phase q) = -Real.log (-q.1) := by
    have h := congrArg Prod.fst (congrArg physicalToSimilarity (hinverse q hq).2)
    change (physicalToSimilarity (similarityToPhysical _)).1 = (physicalToSimilarity q).1 at h
    rw [physicalToSimilarity_similarityToPhysical] at h
    exact h
  have hmetric := physical_graph_tail_metric hψ hw hphase
    (fun q hq => ⟨(hinverse q hq).1, hgraph q hq⟩) htx
  have ht : 0 < -t := neg_pos.mpr htx.2.1
  have hT' : Real.exp (-(phase (t, x) + ψ (physicalGraphCoordinates phase (t, x)))) = -t := by
    rw [hgraph _ htx, neg_neg, Real.exp_log ht]
  have hscaled := exp_neg_mul_physicalGraphMass ψ (physicalGraphCoordinates phase (t, x))
  change Real.exp (-(phase (t, x) + ψ (physicalGraphCoordinates phase (t, x)))) * _ = _ at hscaled
  rw [hT'] at hscaled
  exact mul_left_cancel₀ ht.ne' (hscaled.trans hmetric.2.2.symm)

/-- The actual physical volume Jacobian times the squared mass and amplitude factors as the time
weight `h ^ (-2 * α) * exp (-2 * (1 - α - α * δ) * z.1)` times the canonical density `σ`, as in the
proof of Proposition 2.1. -/
theorem physicalGraph_trial_density {p : ℕ} {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    {h δ : ℝ} (hh : 0 < h) (hψ : DifferentiableAt ℝ ψ z)
    (hgap : 0 < physicalGraphRadicand ψ z) (hw : 0 < phaseGraphSlope 1 ψ z) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let m := physicalGraphMass ψ z
    let A := physicalAmplitude p (Function.curry (physicalGraphMass ψ))
      (fun a _ => acousticScale h δ a) z.1 z.2
    m ^ 2 * A ^ 2 * |LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap| =
      h ^ (-2 * α) * Real.exp (-2 * (1 - α - α * δ) * z.1) * physicalGraphSigma p ψ z := by
  have hm : 0 < physicalGraphMass ψ z :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hgap) hw)
  have hw' : 0 < 1 + fderiv ℝ ψ z (1, 0) := by
    simpa only [phaseGraphSlope, one_mul] using hw
  simpa only [physicalAmplitude, Function.curry, Prod.mk.eta, exp_neg_mul_physicalGraphMass,
    physicalGraphSigma, phaseGraphSlope, one_mul] using
    (physical_graph_trial_density_eq (α := 2 / ((p : ℝ) - 1)) (δ := δ) hh hm hψ hw')

/-- The canonical profiles supply the smoothness and common positive lower
bound used by the graph closure argument. The mass bound is on `Tm` and the
density bound also controls the inverse square root used on the correction. -/
theorem physicalGraph_profiles_for_closure {p : ℕ} (hp : 1 < p)
    {ψ : ℝ × Space → ℝ} {a₀ R B ε wMin wMax : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hε : 0 < ε) (hwMin : 0 < wMin) (hwMax : 0 < wMax)
    (hB : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, |ψ z| ≤ B)
    (hgap : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R,
      let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R,
      wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax) :
    ContDiffOn ℝ ∞ (physicalGraphMass ψ) (Ioi a₀ ×ˢ Metric.ball 0 R) ∧
      ContDiffOn ℝ ∞ (physicalGraphSigma p ψ) (Ioi a₀ ×ˢ Metric.ball 0 R) ∧
      ∃ c > 0, (∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R,
        c ≤ Real.exp (-(z.1 + ψ z)) * physicalGraphMass ψ z) ∧
        (∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, c ≤ physicalGraphSigma p ψ z) := by
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let k := Real.sqrt (ε ^ 2) / wMax
  let cσ := Real.exp (-|-2 * (1 - α)| * B) * k ^ (2 + 2 * α) * wMin
  have hη : 0 < ε ^ 2 := pow_pos hε 2
  have hrad (z) (hz : z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) R) :
      ε ^ 2 ≤ physicalGraphRadicand ψ z :=
    sq_le_physicalGraphRadicand_of_timelike_gap hε.le (hgap z hz)
  have hk : 0 < k := div_pos (Real.sqrt_pos.2 hη) hwMax
  have hcσ : 0 < cσ := mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hk _)) hwMin
  have hopen : IsOpen (Ioi a₀ ×ˢ Metric.ball (0 : Space) R) :=
    isOpen_Ioi.prod Metric.isOpen_ball
  have hsmooth (z) (hz : z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) R) :=
    contDiffAt_physicalGraphMass_sigma p (hopen.contDiffOn_iff.mp hψ hz)
      (hη.trans_le (hrad z hz)) (hwMin.trans_le (hw z hz).1)
  refine ⟨fun z hz => (hsmooth z hz).1.contDiffWithinAt,
    fun z hz => (hsmooth z hz).2.contDiffWithinAt, min k cσ, lt_min hk hcσ, ?_, ?_⟩
  · intro z hz
    exact (min_le_left k cσ).trans
      (physicalGraphMass_sigma_lower hp hη hwMin (hB z hz) (hrad z hz) (hw z hz).1 (hw z hz).2).1
  · intro z hz
    exact (min_le_right k cσ).trans
      (physicalGraphMass_sigma_lower hp hη hwMin (hB z hz) (hrad z hz) (hw z hz).1 (hw z hz).2).2

/-- The weighted pointwise correction bound of the smooth solution gives the
axis estimate in graph closure after expanding `H = h exp (-δ a)`. -/
theorem graph_closure_q_bound_of_weighted {a h δ C q : ℝ} (hh : 0 < h)
    (hq : |q| ≤ C * acousticScale h δ a ^ (-20 : ℝ) * Real.exp (-100 * δ * a)) :
    |q| ≤ C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a) := by
  calc
    |q| ≤ C * acousticScale h δ a ^ (-20 : ℝ) * Real.exp (-100 * δ * a) := hq
    _ = C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a) := by
      rw [acousticScale, Real.mul_rpow hh.le (Real.exp_nonneg _), ← Real.exp_mul,
        ← mul_assoc C, mul_assoc (C * h ^ (-20 : ℝ)), ← Real.exp_add]
      congr 2
      ring

/-- The canonical amplitude has an explicit lower bound with growth rate
`α (1 + δ)`, where `α = 2 / (p - 1)`. -/
theorem physicalGraph_amplitude_lower {p : ℕ} (hp : 1 < p)
    {ψ : ℝ × Space → ℝ} {z : ℝ × Space} {B η wMax h δ : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hB : |ψ z| ≤ B)
    (hgap : η ≤ physicalGraphRadicand ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hhi : phaseGraphSlope 1 ψ z ≤ wMax) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    (Real.sqrt η / wMax * Real.exp (-B) / h) ^ α *
        Real.exp (α * (1 + δ) * z.1) ≤
      physicalAmplitude p (Function.curry (physicalGraphMass ψ))
        (fun a _ => acousticScale h δ a) z.1 z.2 := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hα : 0 ≤ 2 / ((p : ℝ) - 1) := div_nonneg (by norm_num) (sub_nonneg.mpr hp'.le)
  have hshift : |z.1 + ψ z - z.1| ≤ B := by
    rwa [add_sub_cancel_left]
  have hmass :=
    (physicalGraphMass_sigma_lower hp hη hw hB hgap le_rfl hhi).1
  exact corrected_axis_amplitude_lower_bound
    (div_pos (Real.sqrt_pos.2 hη) (hw.trans_le hhi)) hh hα hshift hmass

/-- The error inside the canonical amplitude tends to zero along the axis.
The trial error has order `H²`, and the weighted correction yields the
decay rate `80δ` after taking out `H⁻²⁰`. -/
theorem tendsto_physicalGraph_axis_error {p : ℕ} (hp : 1 < p)
    {ψ V q : ℝ × Space → ℝ} {P : ℝ → ℝ} {a₀ B η wMin wMax h δ C : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hη : 0 < η) (hwMin : 0 < wMin)
    (hB : ∀ a > a₀, |ψ (a, 0)| ≤ B)
    (hgap : ∀ a > a₀, η ≤ physicalGraphRadicand ψ (a, 0))
    (hw : ∀ a > a₀, wMin ≤ phaseGraphSlope 1 ψ (a, 0) ∧
      phaseGraphSlope 1 ψ (a, 0) ≤ wMax)
    (hV : ∀ a > a₀, |V (a, 0) - P (1 / (δ * acousticScale h δ a))| ≤
      C * acousticScale h δ a ^ 2)
    (hq : ∀ a > a₀, |q (a, 0)| ≤
      C * acousticScale h δ a ^ (-20 : ℝ) * Real.exp (-100 * δ * a)) :
    Tendsto (fun a => V (a, 0) + physicalGraphSigma p ψ (a, 0) ^ (-1 / 2 : ℝ) * q (a, 0) -
      P (1 / (δ * acousticScale h δ a))) atTop (nhds 0) := by
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let k := Real.sqrt η / wMax
  let c := Real.exp (-|-2 * (1 - α)| * B) * k ^ (2 + 2 * α) * wMin
  have hwMax : 0 < wMax :=
    (hwMin.trans_le (hw (a₀ + 1) (lt_add_one a₀)).1).trans_le
      (hw (a₀ + 1) (lt_add_one a₀)).2
  have hk : 0 < k := div_pos (Real.sqrt_pos.2 hη) hwMax
  have hc : 0 < c := mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hk _)) hwMin
  have hdecay {b : ℝ} (hb : 0 < b) :
      Tendsto (fun a : ℝ => Real.exp (-b * a)) atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb))
  have hscale : Tendsto (fun a => h * Real.exp (-δ * a)) atTop (nhds 0) := by
    simpa only [mul_zero] using (hdecay hδ).const_mul h
  have htrial : Tendsto (fun a => C * (h * Real.exp (-δ * a)) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
      (hscale.pow 2).const_mul C
  have hcor : Tendsto (fun a => C * c ^ (-1 / 2 : ℝ) *
      (h ^ (-20 : ℝ) * Real.exp (-80 * δ * a))) atTop (nhds 0) := by
    have h80 : 0 < 80 * δ := mul_pos (by norm_num) hδ
    simpa only [neg_mul, mul_zero] using
      ((hdecay h80).const_mul (h ^ (-20 : ℝ))).const_mul (C * c ^ (-1 / 2 : ℝ))
  have hsum : Tendsto (fun a => C * (h * Real.exp (-δ * a)) ^ 2 +
      C * c ^ (-1 / 2 : ℝ) * (h ^ (-20 : ℝ) * Real.exp (-80 * δ * a))) atTop (nhds 0) := by
    simpa only [add_zero] using htrial.add hcor
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum)
  · filter_upwards [eventually_gt_atTop a₀] with a ha
    have hcσ : c ≤ physicalGraphSigma p ψ (a, 0) :=
      (physicalGraphMass_sigma_lower hp hη hwMin (hB a ha) (hgap a ha)
        (hw a ha).1 (hw a ha).2).2
    rw [Real.norm_eq_abs]
    exact corrected_axis_error_bound hc hcσ (hV a ha) (graph_closure_q_bound_of_weighted hh (hq a ha))

end NLW
